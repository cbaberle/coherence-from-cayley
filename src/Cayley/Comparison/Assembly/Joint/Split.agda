{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- At the joint, a cone over the faces of dimension at most 2 is an explicit
-- cone over the vertices and edges with, for each triangle, a label and the
-- data through it.
--
-- The big cone is Assembly.Cones zero's (data Xs, Fs, φs of degrees ≤ 2, top
-- degree m > 2): labels t', paths p', and level-0 cells only (the Cayley
-- side's cells at level 0 are the unit, so the cone's cells are the
-- ⊤-model's level-0 top part).  Its split:
--
--   labels, paths   Assembly.Labels at M = 1: the labels of the faces θ of
--                   dimension 2 with their layer-0 paths q, and the
--                   labels t, p of the faces of dimension ≤ 1;
--   level-0 cells   the top part split by second object
--                   (Assembly.SecondObject, at a variable level and then at
--                   zero: secG); the words not through the triangles are
--                   empty (offContr: their ranks would go below the
--                   vertices), so that part is contractible; the words
--                   through the triangles are, by (R2) at the second object
--                   (R2T), the product over θ of the ⊤⊤-models' parts Θ
--                   (Joint.FaceModel);
--   lower part      t, p as S₁'s cone over [m] (Joint.LowerCone.cEm), and
--                   the faces as thinnings (Assembly.Labels.ThΔ).
--
--   splitM : Bg.Cone r λ'
--              ≃ Σ (c : S₁'s cone over [m]).
--                  (θ : Th 3 (m+1)) → Σ x. DS c θ x
--   DS c θ x = BS c θ (Ftx x , φtx x),  BS c θ up = BJ (ThΔ θ) (cEm⁻¹ c) up
--   BJ θ (t , p) (u , pu) = Σ (q : Qθ θ t u). Θ θ t p u pu q
--
-- cEm⁻¹ is opaque (RT, stated for any equivalence): at two elaborations
-- of the same point, the checker evaluated the round trip cEm⁻¹ (cEm w).
--
-- Dθ reads x only through the values of the top face maps at x (Ftx,
-- φtx: its cone), by construction.  The one hypothesis is R2T, at every
-- point (t, p, w, π); the cone's own (R1) r and its cells λ' are inputs
-- (they are not read at level 0).
------------------------------------------------------------------------

module Cayley.Comparison.Assembly.Joint.Split where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences using (Σ-fib ; Σ-base ; Π-base ; ×-equiv)
open import Cayley.Instances.SemiSimplicialTypes using (_<_ ; z<s ; s<s ; fzero ; fsuc ; Δ₊)
open import Cayley.Comparison.CayleySide.TruncatedData using (Ob ; <-irrefl)
open import Cayley.Comparison.DependentSide.Thinnings using (Th)
open import Cayley.Correctness.Translation.Words using (ℕᵉ ; zero ; suc)
import Cayley.Comparison.Assembly.ConeGraphs as ConeGraphs
import Cayley.Comparison.Assembly.Cones as SC
import Cayley.Comparison.Assembly.PeelingHypotheses as H
import Cayley.Comparison.Assembly.Labels as Labels
import Cayley.Comparison.Assembly.Joint.LowerCone as LowerCone
import Cayley.Comparison.Assembly.Joint.FaceModel as JT
open import Cayley.Comparison.Assembly.PeelingInstance using (finDec ; module TopModel)
open import Cayley.Comparison.Assembly.SecondObject using (module Sec)
open import Cayley.Comparison.Assembly.PeelingTails using (contr⊤ ; ×⊤)

------------------------------------------------------------------------
-- Generic.

Σ⊤l : {B : ⊤ → Set} → Σ ⊤ B ≃ B tt
Σ⊤l = (λ z → snd z) , qinv→isEquiv (λ b → tt , b) (λ _ → refl) (λ _ → refl)

assocL : {A : Set} {B : A → Set} {E : (a : A) → B a → Set}
       → Σ A (λ a → Σ (B a) (E a)) ≃ Σ (Σ A B) (λ ab → E (fst ab) (snd ab))
assocL = (λ { (a , b , c) → (a , b) , c }) , qinv→isEquiv (λ { ((a , b) , c) → a , b , c }) (λ _ → refl) (λ _ → refl)

-- The inverse of an equivalence, opaque, with its round trip: compared
-- at two elaborations of the same point, cEm⁻¹ (cEm w) was evaluated,
-- past 13 GB; stated generically, nothing is evaluated.
module RT {A B : Set} (e : A ≃ B) where
  opaque
    toA : B ≃ A
    toA = ≃-sym e

    toA-β : (a : A) → fst toA (fst e a) ≡ a
    toA-β a = inv-η e a

------------------------------------------------------------------------
-- At big data of degrees ≤ 2 and a top degree m > 2.

module AtData (m : ℕ) (hm : H.M zero < m) (Xs : H.Sp.ObS zero → Set) (Fs : H.Sp.SmallF zero Xs)
              (φs : H.Sp.Smallφ zero Xs Fs) where

  module LB = Labels (suc zero) m hm Xs Fs φs
  module Bg = H.CN.AtL zero m hm Xs Fs φs
  module TC = LowerCone m LB.hn LB.X LB.F LB.φ
  module T2 = LowerCone (suc (suc zero)) (s<s z<s) LB.X LB.F LB.φ
  module TM2 = TopModel (suc zero) (suc (suc zero)) (s<s z<s) LB.X LB.F LB.φ

  -- The graph of the big cone, as Assembly.Cones zero spells it.
  ObB : Set
  ObB = Ob (suc (SC.M zero))

  GrB : ObB → ObB → Set
  GrB = ConeGraphs.Gr (SC.M zero) m

  -- The values of the top face maps at a triangle: its cone (as
  -- Assembly.ConePeeling.AtData's Ftx, φtx).
  Ftx : Xs fzero → TM2.Ftop
  Ftx x b h = Fs fzero (fsuc b) h tt x

  φtx : (x : Xs fzero) → TM2.φtop (Ftx x)
  φtx x b c g f = happly (happly (φs fzero (fsuc b) (fsuc c) g f) tt) x

  -- The ⊤⊤-models.
  module TT (θ : Δ₊ (suc (suc zero)) m) = JT.AtTheta m θ LB.X LB.F LB.φ

  -- The data through θ with label x, over c's labels t, p.
  Dθ : Δ₊ (suc (suc zero)) m → Σ LB.TS.Ftop LB.TS.φtop → Xs fzero → Set
  Dθ θ tp x = TT.BJ θ (fst tp) (snd tp) (Ftx x , φtx x)

  -- The same over S₁'s cones over [m], at faces of [m] as thinnings,
  -- over any values of the cone of θ's label (BS), and at x's (DS).
  -- S₁'s cones in stage-A form (cEm⁻¹), opaque (RT).
  module RTm = RT TC.cEm
  module RT2 = RT T2.cEm

  BS : TC.ConeS₁ → Th (suc (suc (suc zero))) (suc m) → Σ TM2.Ftop TM2.φtop → Set
  BS c θ up = TT.BJ (fst LB.ThΔ θ) (fst (fst RTm.toA c)) (snd (fst RTm.toA c)) up

  DS : TC.ConeS₁ → Th (suc (suc (suc zero))) (suc m) → Xs fzero → Set
  DS c θ x = BS c θ (Ftx x , φtx x)

  -- The big cone's level-0 top part, by second object.
  module S2B (t' : Bg.Ftop) (p' : Bg.φtop t') =
    Sec ObB GrB (ConeGraphs.Gr-comp (SC.M zero) m) Bg.Q⊤ (Bg.FT t') (Bg.φT t' p') finDec fzero (fsuc fzero)

  -- At a variable level, the cone's top part is Sec's (the spellings
  -- compare at once there; at zero they would be unfolded).
  secG : (t' : Bg.Ftop) (p' : Bg.φtop t') (i : ℕᵉ) (g : Bg.B⊤.G (suc i)) (π : Bg.AtTop.T⊤.Pc t' p' i (Bg.B⊤.pr i g))
       → Bg.AtTop.T⊤.Top t' p' i g π ≃ (S2B.Top2 t' p' i g π × S2B.TopR t' p' i g π)
  secG t' p' i g π = S2B.sec2 t' p' i g π

  ----------------------------------------------------------------------
  -- The words not through the triangles: none.

  module NL = ConeGraphs.NoLongs (SC.M zero) m hm

  private
    lt0 : {a : ℕ} → a < zero → ⊥
    lt0 ()

    lt1 : {a b : ℕ} → a < b → b < suc zero → ⊥
    lt1 p (s<s ())
    lt1 () z<s

    bad : (y : ObB) → (y ≡ fsuc fzero → ⊥) → (b c : ObB) → GrB b c → GrB y b → GrB fzero y → ⊥
    bad fzero                          ne b c g f h = <-irrefl (NL.rank-< fzero fzero h)
    bad (fsuc fzero)                   ne b c g f h = ne refl
    bad (fsuc (fsuc fzero))            ne b c g f h = lt1 (NL.rank-< b c g) (NL.rank-< (fsuc (fsuc fzero)) b f)
    bad (fsuc (fsuc (fsuc fzero)))     ne b c g f h = lt0 (NL.rank-< (fsuc (fsuc (fsuc fzero))) b f)
    bad (fsuc (fsuc (fsuc (fsuc ())))) ne b c g f h

  offContr : {P : (y : ObB) → (y ≡ fsuc fzero → ⊥) → (b c : ObB) → GrB b c → GrB y b → GrB fzero y → Set}
           → isContr ((y : ObB) (ne : y ≡ fsuc fzero → ⊥) (b c : ObB) (g : GrB b c) (f : GrB y b) (h : GrB fzero y)
                      → P y ne b c g f h)
  offContr = (λ y ne b c g f h → ⊥-elim (bad y ne b c g f h))
           , (λ k → funext (λ y → funext (λ ne → funext (λ b → funext (λ c → funext (λ g → funext (λ f →
                      funext (λ h → ⊥-elim (bad y ne b c g f h)))))))))

  ----------------------------------------------------------------------
  -- (R2) at the second object, level 0: the big cone's words through
  -- the triangles are the product over θ of the ⊤⊤-models' (at θ's
  -- label and layer-0 paths, from w).

  WT : LB.TS.Ftop → Set
  WT t = (θ : Δ₊ (suc (suc zero)) m) → Σ (Xs fzero) (LB.Qθ θ t)

  R2T : Set
  R2T = (t : LB.TS.Ftop) (p : LB.TS.φtop t) (w : WT t) (π : ⊤)
      → S2B.Top2 (fst (fst LB.labE (t , p , w))) (snd (fst LB.labE (t , p , w))) zero Bg.g⊤ π
      ≃ ((θ : Δ₊ (suc (suc zero)) m) → TT.ΘJ θ t p (Ftx (fst (w θ))) (φtx (fst (w θ))) (snd (w θ)))

  ----------------------------------------------------------------------
  -- The split, given the cone's (R1) r, its lower cells λ', and R2T.

  module In (r : (t' : Bg.Ftop) (p' : Bg.φtop t') → Bg.AtTop.R1c t' p') (λ' : Bg.TS.Pc zero Bg.gs) (r2 : R2T) where

    -- The point below level 0 (the unit).
    π₀ : (t' : Bg.Ftop) (p' : Bg.φtop t') → Bg.AtTop.T⊤.Pc t' p' zero (Bg.B⊤.pr zero Bg.g⊤)
    π₀ t' p' = inv (Bg.AtTop.PC.E t' p' zero (Bg.B⊤.pr zero Bg.g⊤) Bg.gs (fst (r t' p'))) (λ' , tt)

    -- The cells: the top part at level 0, through the triangles.
    cells2 : (t' : Bg.Ftop) (p' : Bg.φtop t')
           → Bg.AtTop.Cells t' p' (r t' p') λ' ≃ S2B.Top2 t' p' zero Bg.g⊤ (π₀ t' p')
    cells2 t' p' =
        Σ⊤l {B = λ τ → Bg.AtTop.T⊤.Top t' p' zero Bg.g⊤
                         (inv (Bg.AtTop.PC.E t' p' zero (Bg.B⊤.pr zero Bg.g⊤) Bg.gs (fst (r t' p'))) (λ' , τ))}
      ● secG t' p' zero Bg.g⊤ (π₀ t' p')
      ● ×-equiv ≃-refl (contr⊤ offContr)
      ● ×⊤

    cellsAt : (s : LB.LabS)
            → Bg.AtTop.Cells (fst (fst LB.labE s)) (snd (fst LB.labE s)) (r (fst (fst LB.labE s)) (snd (fst LB.labE s))) λ'
            ≃ ((θ : Δ₊ (suc (suc zero)) m) → TT.ΘJ θ (fst s) (fst (snd s)) (Ftx (fst (snd (snd s) θ))) (φtx (fst (snd (snd s) θ)))
                                                    (snd (snd (snd s) θ)))
    cellsAt (t , p , w) =
        cells2 (fst (fst LB.labE (t , p , w))) (snd (fst LB.labE (t , p , w)))
      ● r2 t p w (π₀ (fst (fst LB.labE (t , p , w))) (snd (fst LB.labE (t , p , w))))

    rearr : Σ LB.LabS (λ s → (θ : Δ₊ (suc (suc zero)) m)
                         → TT.ΘJ θ (fst s) (fst (snd s)) (Ftx (fst (snd (snd s) θ))) (φtx (fst (snd (snd s) θ))) (snd (snd (snd s) θ)))
          ≃ Σ (Σ LB.TS.Ftop LB.TS.φtop) (λ tp → (θ : Δ₊ (suc (suc zero)) m) → Σ (Xs fzero) (Dθ θ tp))
    rearr = (λ { ((t , p , w) , f) → (t , p) , (λ θ → fst (w θ) , snd (w θ) , f θ) })
          , qinv→isEquiv (λ { ((t , p) , g) → (t , p , (λ θ → fst (g θ) , fst (snd (g θ)))) , (λ θ → snd (snd (g θ))) })
                         (λ _ → refl) (λ _ → refl)

    -- The split with the faces of dimension 2 of [m] as Δ₊.
    splitΔ : Bg.Cone r λ' ≃ Σ (Σ LB.TS.Ftop LB.TS.φtop) (λ tp → (θ : Δ₊ (suc (suc zero)) m) → Σ (Xs fzero) (Dθ θ tp))
    splitΔ = assocL
           ● ≃-sym (Σ-base LB.labE (λ tp → Bg.AtTop.Cells (fst tp) (snd tp) (r (fst tp) (snd tp)) λ'))
           ● Σ-fib cellsAt
           ● rearr

    splitM : Bg.Cone r λ' ≃ Σ TC.ConeS₁ (λ c → (θ : Th (suc (suc (suc zero))) (suc m)) → Σ (Xs fzero) (DS c θ))
    splitM = splitΔ
           ● ≃-sym (Σ-base RTm.toA (λ tp → (θ : Δ₊ (suc (suc zero)) m) → Σ (Xs fzero) (Dθ θ tp)))
           ● Σ-fib (λ c → Π-base LB.ThΔ (λ δ → Σ (Xs fzero) (Dθ δ (fst RTm.toA c))))

------------------------------------------------------------------------
-- The hypothesis, at every point.

R2J : Set₁
R2J = (m : ℕ) (hm : H.M zero < m) (Xs : H.Sp.ObS zero → Set) (Fs : H.Sp.SmallF zero Xs) (φs : H.Sp.Smallφ zero Xs Fs)
    → AtData.R2T m hm Xs Fs φs
