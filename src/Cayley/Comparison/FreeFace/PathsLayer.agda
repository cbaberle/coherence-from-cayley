{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- (H1) at the paths, at every level: given the labels, the paths of a face's
-- label cone and the squares through the face form a based path space.
--
-- At a face θ, with labels t and paths p of the small cone, and a label tz
-- of θ with its layer-0 paths q, Θ's level 0 at the label's paths pz
-- (Assembly.LayeredRelation's L0, that is Assembly.FaceRelation's Lev0 at
-- the top) is the ⊤⊤-model's level-0 cells at the words top → θ → b → c
-- (Assembly.SecondObject's Top2 zero), whatever the hypotheses hT, W, rz:
-- Lev0 reads them only through its recursion to level 0, where Topm is Top2
-- at the base point projected to level 1 (Lev0E, under opaque unfolding of
-- Assembly.FaceRelation's Topm).  Then, as at the joint (Joint.FreeFace.ΘE),
-- with the source associator α₁ of any base point in place of Gr|θ's:
--
--   y₀       sym (q c (f g)) ∙ ap (t c) α₁ ∙ p b c g (θ f) ∙ ap (F g) (q b
--            f), which does not read pz;
--   top2E    Top2 zero g₀ tt ≃ Π b c g f. y₀ … ≡ pz b c g f (ΠF2 for the
--            empty words, Π⊤ for the letter ι, FCcontr for the fat cone,
--            Joint.Square.sqThinE and πstar≡ for the square);
--   pathsPF  (L0.AtD.AtC.AtK) PathForm (φtop tz) (λ pz → L0 tz pz q), with I
--            the words (b, c, g, f) and y₀ at the projected base point g⊤
--            (spelled without the values, so that it does not read pz).
--            FreeFace.OverParts.h1-pf plugs it into
--            Assembly.ConeStepFields's H1h.
------------------------------------------------------------------------

module Cayley.Comparison.FreeFace.PathsLayer where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences using (Π-fib ; Π-contr ; pre∙)
open import Cayley.Instances.SemiSimplicialTypes using (_<_ ; fzero ; fsuc ; Δ₊ ; Δ₊-comp)
open import Cayley.Comparison.CayleySide.TruncatedData using (Ob)
import Cayley.Comparison.CayleySide.TruncatedTypes as SL
import Cayley.Recursion.Step as RCo
open import Cayley.Correctness.Translation.Words using (ℕᵉ ; zero ; suc)
import Cayley.Comparison.Assembly.FaceGraphs as FaceGraphs
import Cayley.Comparison.Assembly.FaceModels as FaceModels
open import Cayley.Comparison.Assembly.PeelingInstance using (module Base ; finDec)
open import Cayley.Comparison.Assembly.SecondObject using (module Sec)
open import Cayley.Comparison.Assembly.Joint.Square using (module SqG ; H2ff ; Π-isContr ; empty-isContr ; Π⊤ ; FCcontr ; post∙E)
open import Cayley.Comparison.Assembly.Joint.FreeFace using (ΠF2)
open import Cayley.Comparison.Assembly.SupportForms using (PathForm)
import Cayley.Comparison.Assembly.ConePeeling as ConePeeling
import Cayley.Comparison.Assembly.FaceRelation as KTh
import Cayley.Comparison.Assembly.LayeredRelationWhole as KAl

------------------------------------------------------------------------
-- Generic.

symE : {A : Set} {x y : A} → (x ≡ y) ≃ (y ≡ x)
symE = sym , qinv→isEquiv sym ss ss
  where
    ss : {A : Set} {x y : A} (r : x ≡ y) → sym (sym r) ≡ r
    ss refl = refl

-- A Π over four binders, as a Π over their Σ.
Π4Σ : {A : Set} {B : A → Set} {C : (a : A) → B a → Set} {D : (a : A) (b : B a) → C a b → Set}
      {E : (a : A) (b : B a) (c : C a b) → D a b c → Set}
    → ((a : A) (b : B a) (c : C a b) (d : D a b c) → E a b c d)
    ≃ ((i : Σ A (λ a → Σ (B a) (λ b → Σ (C a b) (D a b))))
       → E (fst i) (fst (snd i)) (fst (snd (snd i))) (snd (snd (snd i))))
Π4Σ = (λ k i → k (fst i) (fst (snd i)) (fst (snd (snd i))) (snd (snd (snd i))))
    , qinv→isEquiv (λ k a b c d → k (a , b , c , d)) (λ _ → refl) (λ _ → refl)

------------------------------------------------------------------------
-- The ⊤⊤-model's level-0 cells at the words through θ.

module Leaf (k : ℕᵉ) where

  module TTk = FaceModels k
  open TTk using (M)

  module AtΘ (n : ℕ) (θ : Δ₊ (suc M) n) (X : Ob M → Set)
             (F : (a b : Ob M) → SL.Δ≤ M a b → RCo.Fam (Ob M) (λ a _ → X a) a b)
             (φ : (a b c : Ob M) (g : SL.Δ≤ M b c) (f : SL.Δ≤ M a b)
                → F a c (SL.Δ≤-comp M a b c g f) ≡ RCo.famcomp (Ob M) (λ a _ → X a) a b c (F b c g) (F a b f)) where

    open TTk.AtTheta n θ X F φ
    open FaceGraphs M n θ using (Grθ ; Grθ-comp ; Grθ-isSet ; δGrθ ; noLongGrθ ; noTop)

    module BT = Base (Ob (suc (suc M))) Grθ Grθ-comp QTT

    -- the Cayley side's base point (AtValues.gTT), spelled without the
    -- values.
    g⊤ : BT.G (suc (suc k))
    g⊤ = TTk.ATT.Over.γδ Grθ Grθ-comp Grθ-isSet δGrθ (noLongGrθ (suc (suc M)) (TTk.<-suc (suc (suc M))))
       , TTk.ITT.strictΓ ⊤ QTT , TTk.ITT.strictω ⊤ QTT tt

    -- A base point projected to level 1.
    pj : (i : ℕᵉ) → BT.G (suc i) → BT.G (suc zero)
    pj zero    g = g
    pj (suc i) g = pj i (BT.pr (suc i) g)

    -- The fixed end, at the source associator of a base point g₀.
    y₀ : (t : Lab) (p : LabP t) (u : LabT) (q : Qθ t u) (g₀ : BT.G (suc zero))
         (b c : Ob M) (g : SL.Δ≤ M b c) (f : G1.Gr fzero (fsuc b))
       → u c (G1.Gr-comp fzero (fsuc b) (fsuc c) g f) ≡ F b c g tt (u b f)
    y₀ t p u q g₀ b c g f =
      sym (q c (Δ₊-comp f g))
      ∙ (ap (t c) (snd (fst g₀) (fsuc fzero) (fsuc (fsuc b)) (fsuc (fsuc c)) g f fzero tt)
         ∙ (p b c g (Δ₊-comp θ f) ∙ ap (F b c g tt) (q b f)))

    module AtV (t : Lab) (p : LabP t) (u : LabT) (pu : LabTP u) (q : Qθ t u) where

      module AV = AtValues t p u pu q
      module SQ = SqG Grθ Grθ-comp QTT AV.FTT AV.φTT
      module S2 = Sec (Ob (suc (suc M))) Grθ Grθ-comp QTT AV.FTT AV.φTT finDec fzero (fsuc fzero)

      -- Each square at the thin cone: a path from y₀ to pu's value.
      idxE : (g₀ : BT.G (suc zero)) (b c : Ob M) (g : SL.Δ≤ M b c) (f : G1.Gr fzero (fsuc b))
           → SQ.sqThin (snd (fst g₀)) (fsuc fzero) (fsuc (fsuc b)) (fsuc (fsuc c)) g f fzero tt tt
           ≃ (y₀ t p u q g₀ b c g f ≡ pu b c g f)
      idxE g₀ b c g f =
          SQ.sqThinE (snd (fst g₀)) (fsuc fzero) (fsuc (fsuc b)) (fsuc (fsuc c)) g f fzero tt tt
        ● pre∙ (sym (H2ff (λ (_ : ⊤) (_ : ⊤) → pu b c g f) tt tt))
        ● post∙E (SQ.πstar≡ (snd (fst g₀)) (fsuc fzero) (fsuc (fsuc b)) (fsuc (fsuc c)) g f fzero tt tt
                    (H2ff (λ (_ : ⊤) (_ : ⊤) → q c (Δ₊-comp f g)) tt tt)
                    (H2ff (λ (_ : ⊤) (_ : ⊤) → p b c g (Δ₊-comp θ f)) tt tt)
                    (H2ff (λ (_ : ⊤) (_ : ⊤) → q b f) tt tt)
                    refl)
        ● symE

      top2E : (g₀ : BT.G (suc zero))
            → S2.Top2 zero g₀ tt
            ≃ ((b c : Ob M) (g : SL.Δ≤ M b c) (f : G1.Gr fzero (fsuc b)) → y₀ t p u q g₀ b c g f ≡ pu b c g f)
      top2E g₀ =
          ΠF2 (Π-isContr (λ c → Π-isContr (λ g → empty-isContr (λ f → f))))
              (Π-isContr (λ c → Π-isContr (λ g → empty-isContr (λ f → noTop fzero f))))
        ● Π-fib (λ b →
              ΠF2 (empty-isContr (λ g → g)) (empty-isContr (λ g → noTop (fsuc b) g))
            ● Π-fib (λ c → Π-fib (λ g → Π-fib (λ f →
                  Π⊤
                ● Π-contr (FCcontr (F b c g) (AV.FTT (fsuc fzero) (fsuc (fsuc b)) f) (AV.FTT fzero (fsuc fzero) tt))
                ● idxE g₀ b c g f))))

------------------------------------------------------------------------
-- Θ's level 0 at the top is Top2 zero at the projected base point.

module L0 (k : ℕᵉ) where

  open ConePeeling k using (M)
  module LF = Leaf k

  module AtD (n : ℕ) (hn' : suc M < n) (X' : Ob (suc M) → Set)
    (F' : (a b : Ob (suc M)) → SL.Δ≤ (suc M) a b → RCo.Fam (Ob (suc M)) (λ a _ → X' a) a b)
    (φ' : (a b c : Ob (suc M)) (g : SL.Δ≤ (suc M) b c) (f : SL.Δ≤ (suc M) a b)
        → F' a c (SL.Δ≤-comp (suc M) a b c g f)
        ≡ RCo.famcomp (Ob (suc M)) (λ a _ → X' a) a b c (F' b c g) (F' a b f))
    (hM : M < suc M) where

    module KD = KTh.AtD k n hn' X' F' φ' hM
    module A = KD.A

    module AtC (t : A.Sm.Ftop) (p : A.Sm.φtop t) (ρs : A.Sm.AtTop.R1c t p) (λs : A.Sm.TS.Pc k A.Sm.gs) where

      module C = KD.AtC t p ρs λs

      module AtG (θ : Δ₊ (suc M) n) (tz : A.Tp.Ftop) (pz : A.Tp.φtop tz)
                 (q : LF.TTk.AtTheta.Qθ n θ A.X A.F A.φ t tz) (rz : A.Tp.AtTop.R1c tz pz) where

        module G = C.ThG θ tz pz q rz
        module LΘ = LF.AtΘ n θ A.X A.F A.φ

        opaque
          unfolding KTh.AtD.AtC.ThG.Topm

          Lev0E : (i : ℕᵉ) (gb : A.Tp.B⊤.G i) (gs : A.Tp.BS.G i) (h : G.U.PC.R1 i gb gs) (λ' : A.Tp.TS.Pc i gs)
                  (g : G.V.BTT.G (suc i)) (hV : G.PT.R1 i (G.V.BTT.pr i g) gb) (gc : C.P.Sml.G i) (μ : C.P.Sml.P i gc)
                  (w : G.Stp i ((g , gb , hV , gc) , gs , h , λ'))
                → G.Lev0 i gb gs h λ' g hV gc μ w ≃ LΘ.AtV.S2.Top2 t p tz pz q zero (LΘ.pj i g) tt
          Lev0E zero    gb gs h λ' g hV gc μ w       = ≃-refl
          Lev0E (suc i) gb gs h λ' g hV gc μ (w , s) =
            Lev0E i (A.Tp.B⊤.pr i gb) (A.Tp.BS.pr i gs) (fst h) (fst (fst (A.Tp.TS.stc i gs) λ'))
                    (G.V.BTT.pr (suc i) g) (fst hV) (C.P.Sml.pr i gc) (fst (fst (C.P.Sml.st i gc) μ)) w

      -- (H1) at the paths layer, at Assembly.LayeredRelationWhole's K: a
      -- based path space. Assembly.LayeredRelationWhole's names are applied,
      -- not copied: copying Assembly.LayeredRelationWhole.AtD and its
      -- submodules took over 30 s.

      module AtK (θ : Δ₊ (suc M) n)
                 (rB : (tz : A.Tp.Ftop) (pz : A.Tp.φtop tz) → A.Tp.AtTop.R1c tz pz)
                 (hTG : (tz : A.Tp.Ftop) (pz : A.Tp.φtop tz) (q : LF.TTk.AtTheta.Qθ n θ A.X A.F A.φ t tz)
                      → C.ThG.R1T θ tz pz q (rB tz pz))
                 (WG : (tz : A.Tp.Ftop) (pz : A.Tp.φtop tz) (q : LF.TTk.AtTheta.Qθ n θ A.X A.F A.φ t tz)
                     → C.ThG.StT θ tz pz q (rB tz pz) (hTG tz pz q))
                 (μ : Σ (C.P.Sml.P k C.P.Sml.top) (C.P.Sml.A k C.P.Sml.top)) where

        -- The words b → c through θ, and the paths of the label there.
        I : Set
        I = Σ (Ob M) (λ b → Σ (Ob M) (λ c → Σ (SL.Δ≤ M b c) (λ g → A.G1.Gr fzero (fsuc b))))

        Yt : (tz : A.Tp.Ftop) → I → Set
        Yt tz (b , c , g , f) = tz c (A.G1.Gr-comp fzero (fsuc b) (fsuc c) g f) ≡ A.F b c g tt (tz b f)

        -- The fixed ends, at the base point of the ⊤⊤-models.
        y₀t : (tz : A.Tp.Ftop) (q : LF.TTk.AtTheta.Qθ n θ A.X A.F A.φ t tz) (i : I) → Yt tz i
        y₀t tz q (b , c , g , f) =
          LF.AtΘ.y₀ n θ A.X A.F A.φ t p tz q
                    (LF.AtΘ.pj n θ A.X A.F A.φ k (LF.AtΘ.BT.pr n θ A.X A.F A.φ (suc k) (LF.AtΘ.g⊤ n θ A.X A.F A.φ))) b c g f

        pathsPF : (tz : A.Tp.Ftop) (q : LF.TTk.AtTheta.Qθ n θ A.X A.F A.φ t tz)
                → PathForm (A.Tp.φtop tz) (λ pz → KAl.AtD.AtC.KAll.Tz.L0 k n hn' X' F' φ' hM t p ρs λs θ rB hTG WG μ tz pz q)
        pathsPF tz q = I , Yt tz , y₀t tz q , Π4Σ , eB
          where
            eB : (pz : A.Tp.φtop tz) → KAl.AtD.AtC.KAll.Tz.L0 k n hn' X' F' φ' hM t p ρs λs θ rB hTG WG μ tz pz q
                                     ≃ ((i : I) → y₀t tz q i ≡ fst Π4Σ pz i)
            eB pz = AtG.Lev0E θ tz pz q (rB tz pz) k
                      (A.Tp.B⊤.pr k A.Tp.g⊤) A.Tp.gs (fst (rB tz pz)) λs
                      (C.ThG.V.BTT.pr θ tz pz q (rB tz pz) (suc k) (C.ThG.V.gTT θ tz pz q (rB tz pz)))
                      (fst (hTG tz pz q)) C.P.Sml.top (fst μ) (fst (WG tz pz q))
                  ● LF.AtΘ.AtV.top2E n θ A.X A.F A.φ t p tz pz q
                      (LF.AtΘ.pj n θ A.X A.F A.φ k (LF.AtΘ.BT.pr n θ A.X A.F A.φ (suc k) (LF.AtΘ.g⊤ n θ A.X A.F A.φ)))
                  ● Π4Σ
