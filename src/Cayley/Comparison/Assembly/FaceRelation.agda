{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- The data through a face form a layered relation over the cells of the cone
-- of that face's label, for every choice of labels and paths.
--
-- Assembly.ConePeeling treats only the labels Ftx x, φtx x of an actual
-- simplex x.  To contract the face, the cone must vary, so here the labels
-- tz and paths pz are arbitrary.
--
--   ThG θ tz pz q rz  Assembly.ConePeeling.AtTP.Th with x generalised to
--                   (tz, pz), at the label cone's (R1) rz: the same
--                   definitions, with the base projection pr (and the first
--                   peel's (R1) R1T) transparent, the families opaque.  At
--                   (Ftx x, φtx x) its definitions are
--                   Assembly.ConePeeling's, judgmentally after unfolding
--                   (Assembly.LayeredRelationInstance).
--   Stp, rl         (R1) for the second peel (Assembly.ConeSplit's h⊤, r⊤)
--                   as a tower over the points of the label cone's ⊤-model
--                   that lie over the cone's own lower cells λ': at level i,
--                   Q' i carries the label cone's lower base gs, its (R1) h
--                   and λ', and Stp quantifies only over the top parts τ :
--                   U.PC.Tops i gb gs h λ', at the point uOf τ = inv (U.PC.E
--                   i gb gs h) (λ' , τ).  rl reads level i at τ only through
--                   τ's projection to level i.  At the top, qT' := (qT,
--                   Tp.gs, fst rz, λs), and StT quantifies over the τ over
--                   λs.  (Over every point u the tower would be false from
--                   level 1 on: the ⊤⊤-side rest part reads u's lower-rooted
--                   cells, and Sml.A reads λs.)
--   Θu              Θ at the label cone's cells c over λs (the point
--                   uTop c = inv (U.cellsE rz) (λs , c)); it reads the
--                   tower at fst c.
--   KT, relE        the relation over Assembly.Layers.Lay.layT (the label
--                   cone's cells below the top level, one layer per level):
--                   the layer of the cell at level i carries Θ's level i + 1
--                   at the top part τS built from the partial cone; relE:
--                   with Θ's level 0 (Lev0) in front, its Rel is Θ's levels
--                   0 … i (Tops⁺) at τAt π, by Σ-base along the forward maps
--                   (no transport).
--   Top.KC, relC    (Assembly.LayeredRelation) the same over layC (with the
--                   top cell, carrying Θ's last level): Σ Lev0 (Rel KC π) ≃
--                   Θu at the cells fst (layCE π).
--
-- The top part τ at level i + 1 projects to the top part at level i on
-- the nose, and uOf commutes with the projections judgmentally (the
-- ⊤-model's levels are Σ-types, stc = ≃-refl), which is why this is
-- written at the instance, not over an abstract telescope.
------------------------------------------------------------------------

open import Cayley.Correctness.Translation.Words using (ℕᵉ ; zero ; suc)

module Cayley.Comparison.Assembly.FaceRelation (k : ℕᵉ) where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences using (Σ-fib ; Σ-base)
open import Cayley.Instances.SemiSimplicialTypes using (_<_ ; fzero ; fsuc ; Δ₊)
open import Cayley.Comparison.CayleySide.TruncatedData using (Ob)
open import Cayley.Correctness.Translation.Levels using (⌈_⌉)
import Cayley.Comparison.CayleySide.TruncatedTypes as SL
import Cayley.Recursion.Step as RCo
import Cayley.Comparison.Assembly.FaceGraphs as FaceGraphs
import Cayley.Comparison.Assembly.FaceModels as FaceModels
import Cayley.Comparison.Assembly.ConePeeling as ConePeeling
open import Cayley.Comparison.Assembly.PeelingInstance using (finDec)
open import Cayley.Comparison.Assembly.Peeling using (module Peel)
open import Cayley.Comparison.Assembly.SecondObject using (module Sec)
open import Cayley.Comparison.Assembly.PeelingTails using (module Tail)
open import Cayley.Comparison.Assembly.Layers using (snocE ; snocR ; snocRE ; module Lay)
open import Cayley.Comparison.DependentSide.Layers using (Pt ; RelT ; Rel)

open ConePeeling k using (M)

module TTk = FaceModels k

assocΣ : {A : Set} {B : A → Set} {C : (a : A) → B a → Set}
       → Σ A (λ a → Σ (B a) (C a)) ≃ Σ (Σ A B) (λ ab → C (fst ab) (snd ab))
assocΣ = (λ { (a , b , c) → (a , b) , c }) , qinv→isEquiv (λ { ((a , b) , c) → a , b , c }) (λ _ → refl) (λ _ → refl)

module AtD (n : ℕ) (hn' : suc M < n) (X' : Ob (suc M) → Set)
  (F' : (a b : Ob (suc M)) → SL.Δ≤ (suc M) a b → RCo.Fam (Ob (suc M)) (λ a _ → X' a) a b)
  (φ' : (a b c : Ob (suc M)) (g : SL.Δ≤ (suc M) b c) (f : SL.Δ≤ (suc M) a b)
      → F' a c (SL.Δ≤-comp (suc M) a b c g f)
      ≡ RCo.famcomp (Ob (suc M)) (λ a _ → X' a) a b c (F' b c g) (F' a b f))
  (hM : M < suc M) where

  module A = ConePeeling.AtData k n hn' X' F' φ' hM

  module AtC (t : A.Sm.Ftop) (p : A.Sm.φtop t) (ρs : A.Sm.AtTop.R1c t p) (λs : A.Sm.TS.Pc k A.Sm.gs) where

    module P = A.AtTP t p ρs λs

    module ThG (θ : Δ₊ (suc M) n) (tz : A.Tp.Ftop) (pz : A.Tp.φtop tz) (q : TTk.AtTheta.Qθ n θ A.X A.F A.φ t tz)
               (rz : A.Tp.AtTop.R1c tz pz) where

      module U = A.Tp.AtTop tz pz
      module V = TTk.AtTheta.AtValues n θ A.X A.F A.φ t p tz pz q
      module PT = Peel V.BTT.G V.BTT.pr A.Tp.B⊤.G A.Tp.B⊤.pr V.TTT.Pc V.TTT.Ac V.TTT.stc V.TTT.zc
                       U.T⊤.Pc U.T⊤.Ac U.T⊤.stc U.T⊤.zc V.TTT.Top V.TTT.Rest V.TTT.spl
      module S2 = Sec (Ob (suc (suc M))) (FaceGraphs.Grθ M n θ) (FaceGraphs.Grθ-comp M n θ) (TTk.AtTheta.QTT n θ A.X A.F A.φ) V.FTT V.φTT
                      finDec fzero (fsuc fzero)
      module LY = Lay A.Tp.B⊤.G A.Tp.B⊤.pr A.Tp.BS.G A.Tp.BS.pr U.T⊤.Pc U.T⊤.Ac U.T⊤.stc U.T⊤.zc
                      A.Tp.TS.Pc A.Tp.TS.Ac A.Tp.TS.stc A.Tp.TS.zc U.T⊤.Top U.T⊤.Rest U.T⊤.spl

      -- The first peel's (R1).
      R1T : Set
      R1T = PT.R1 (suc k) (V.BTT.pr (suc k) V.gTT) A.Tp.g⊤

      ------------------------------------------------------------------
      -- The top telescope after the first peel (Assembly.ConePeeling's Th.Mod).

      G : ℕᵉ → Set
      G i = Σ (V.BTT.G (suc i)) (λ g → Σ (A.Tp.B⊤.G i) (λ gs → Σ (PT.R1 i (V.BTT.pr i g) gs) (λ _ → U.T⊤.Pc i gs)))

      pr : (i : ℕᵉ) → G (suc i) → G i
      pr i (g , gs , h , λ') = V.BTT.pr (suc i) g , A.Tp.B⊤.pr i gs , fst h , fst λ'

      opaque
        Pm : (i : ℕᵉ) → G i → Set
        Pm i (g , gs , h , λ') = PT.Tops i (V.BTT.pr i g) gs h λ'

        pt : (i : ℕᵉ) (g : G i) → Pm i g → V.TTT.Pc i (V.BTT.pr i (fst g))
        pt i (g , gs , h , λ') τ = inv (PT.E i (V.BTT.pr i g) gs h) (λ' , τ)

        Am : (i : ℕᵉ) (g : G i) → Pm i g → Set
        Am i g τ = V.TTT.Top i (fst g) (pt i g τ)

        stm : (i : ℕᵉ) (g : G (suc i)) → Pm (suc i) g ≃ Σ (Pm i (pr i g)) (Am i (pr i g))
        stm i g = ≃-refl

        zm : (g : G zero) → Pm zero g ≃ ⊤
        zm g = ≃-refl

        Topm Restm : (i : ℕᵉ) (g : G i) → Pm i g → Set
        Topm  i g τ = S2.Top2 i (fst g) (pt i g τ)
        Restm i g τ = S2.TopR i (fst g) (pt i g τ)

        splm : (i : ℕᵉ) (g : G i) (τ : Pm i g) → Am i g τ ≃ (Topm i g τ × Restm i g τ)
        splm i g τ = S2.sec2 i (fst g) (pt i g τ)

      module T = Tail G pr P.Sml.G P.Sml.pr Pm Am stm zm P.Sml.P P.Sml.A P.Sml.st P.Sml.z Topm Restm splm

      ------------------------------------------------------------------
      -- (R1) for the second peel as a tower over the label cone's points
      -- over its own lower cells.

      Q : ℕᵉ → Set
      Q i = Σ (V.BTT.G (suc i)) (λ g → Σ (A.Tp.B⊤.G i) (λ gs → Σ (PT.R1 i (V.BTT.pr i g) gs) (λ _ → P.Sml.G i)))

      prQ : (i : ℕᵉ) → Q (suc i) → Q i
      prQ i (g , gs , h , gc) = V.BTT.pr (suc i) g , A.Tp.B⊤.pr i gs , fst h , P.Sml.pr i gc

      bs : (i : ℕᵉ) (q : Q i) → U.T⊤.Pc i (fst (snd q)) → G i
      bs i (g , gs , h , gc) u = g , gs , h , u

      gcQ : (i : ℕᵉ) → Q i → P.Sml.G i
      gcQ i (g , gs , h , gc) = gc

      -- Q with the label cone's lower base gs, its (R1) h, and its lower
      -- cells λ'.  The points of the label cone's ⊤-model at level i that
      -- the tower reads are those over λ', through the U-peel: uOf τ, at
      -- their top parts τ.
      Q' : ℕᵉ → Set
      Q' i = Σ (Q i) (λ q → Σ (A.Tp.BS.G i) (λ gs → Σ (U.PC.R1 i (fst (snd q)) gs) (λ _ → A.Tp.TS.Pc i gs)))

      prQ' : (i : ℕᵉ) → Q' (suc i) → Q' i
      prQ' i (q , gs , h , λ') = prQ i q , A.Tp.BS.pr i gs , fst h , fst (fst (A.Tp.TS.stc i gs) λ')

      Tu : (i : ℕᵉ) → Q' i → Set
      Tu i (q , gs , h , λ') = U.PC.Tops i (fst (snd q)) gs h λ'

      uOf : (i : ℕᵉ) (q : Q' i) → Tu i q → U.T⊤.Pc i (fst (snd (fst q)))
      uOf i (q , gs , h , λ') τ = inv (U.PC.E i (fst (snd q)) gs h) (λ' , τ)

      mutual
        Stp : (i : ℕᵉ) → Q' i → Set
        Stp zero    q = ⊤
        Stp (suc i) q = Σ (Stp i (prQ' i q)) (λ w → (τ : Tu i (prQ' i q))
                          → T.RL i (bs i (fst (prQ' i q)) (uOf i (prQ' i q) τ)) (gcQ i (fst (prQ' i q))) (rl i (prQ' i q) w τ))

        rl : (i : ℕᵉ) (q : Q' i) → Stp i q → (τ : Tu i q) → T.R1 i (bs i (fst q) (uOf i q τ)) (gcQ i (fst q))
        rl zero    q w       τ = tt
        rl (suc i) q (w , s) τ = rl i (prQ' i q) w (fst τ) , s (fst τ)

      -- The top: the parameters at level k, the top base, and (R1) for
      -- the second peel below level k and at level k (h⊤, r⊤), over the
      -- label cone's own lower data (Tp.gs, fst rz, λs).
      qT : R1T → Q k
      qT hT = V.BTT.pr (suc k) V.gTT , A.Tp.B⊤.pr k A.Tp.g⊤ , fst hT , P.Sml.top

      qT' : R1T → Q' k
      qT' hT = qT hT , A.Tp.gs , fst rz , λs

      topG : R1T → U.T⊤.Pc (suc k) A.Tp.g⊤ → G (suc k)
      topG hT u = V.gTT , A.Tp.g⊤ , hT , u

      StT : R1T → Set
      StT hT = Σ (Stp k (qT' hT)) (λ w → (τ : Tu k (qT' hT))
                                       → T.RL k (bs k (qT hT) (uOf k (qT' hT) τ)) P.Sml.top (rl k (qT' hT) w τ))

      -- The point of the label cone's ⊤-model at its cells c over λs.
      -- Its projection to level k is uOf (fst c), judgmentally.
      uTop : U.Cells rz λs → U.T⊤.Pc (suc k) A.Tp.g⊤
      uTop c = inv (U.cellsE rz) (λs , c)

      -- Θ (Assembly.ConePeeling's Th.Θ) at the label cone's cells c.
      Θu : (hT : R1T) → StT hT → U.Cells rz λs → Σ (P.Sml.P k P.Sml.top) (P.Sml.A k P.Sml.top) → Set
      Θu hT W c μ = T.Final k (topG hT (uTop c)) P.Sml.top (rl k (qT' hT) (fst W) (fst c)) (snd W (fst c)) μ

      ------------------------------------------------------------------
      -- Θ's levels over the partial cones.

      ThF : (i : ℕᵉ) (q : Q' i) (w : Stp i q) (μ : P.Sml.P i (gcQ i (fst q))) (τ : Tu i q)
          → T.Tops i (bs i (fst q) (uOf i q τ)) (gcQ i (fst q)) (rl i q w τ) μ → Set
      ThF i q w μ τ σ = Topm i (bs i (fst q) (uOf i q τ)) (inv (T.E i (bs i (fst q) (uOf i q τ)) (gcQ i (fst q)) (rl i q w τ)) (μ , σ))

      Tops⁺ : (i : ℕᵉ) (q : Q' i) (w : Stp i q) (μ : P.Sml.P i (gcQ i (fst q))) (τ : Tu i q) → Set
      Tops⁺ i q w μ τ = Σ (T.Tops i (bs i (fst q) (uOf i q τ)) (gcQ i (fst q)) (rl i q w τ) μ) (ThF i q w μ τ)

      -- The top part, and the point, at level i of a partial cone.
      τAt : (i : ℕᵉ) (gb : A.Tp.B⊤.G i) (gs : A.Tp.BS.G i) (h : U.PC.R1 i gb gs) (λ' : A.Tp.TS.Pc i gs)
          → Pt ⌈ i ⌉ (LY.layT i gb gs h λ') → U.PC.Tops i gb gs h λ'
      τAt i gb gs h λ' π = fst (LY.layE i gb gs h λ') π

      uAt : (i : ℕᵉ) (gb : A.Tp.B⊤.G i) (gs : A.Tp.BS.G i) (h : U.PC.R1 i gb gs) (λ' : A.Tp.TS.Pc i gs)
          → Pt ⌈ i ⌉ (LY.layT i gb gs h λ') → U.T⊤.Pc i gb
      uAt i gb gs h λ' π = inv (U.PC.E i gb gs h) (λ' , τAt i gb gs h λ' π)

      -- The top part at level i + 1 from a partial cone and a cell at level i.
      τS : (i : ℕᵉ) (gb : A.Tp.B⊤.G (suc i)) (gs : A.Tp.BS.G (suc i)) (h : U.PC.R1 (suc i) gb gs) (λ' : A.Tp.TS.Pc (suc i) gs)
           (π : Pt ⌈ i ⌉ (LY.layT i (A.Tp.B⊤.pr i gb) (A.Tp.BS.pr i gs) (fst h) (fst (fst (A.Tp.TS.stc i gs) λ'))))
         → U.T⊤.Top i gb (uAt i (A.Tp.B⊤.pr i gb) (A.Tp.BS.pr i gs) (fst h) (fst (fst (A.Tp.TS.stc i gs) λ')) π)
         → U.PC.Tops (suc i) gb gs h λ'
      τS i gb gs h λ' π a = τAt i (A.Tp.B⊤.pr i gb) (A.Tp.BS.pr i gs) (fst h) (fst (fst (A.Tp.TS.stc i gs) λ')) π , a

      -- Θ's level 0, at the parameters projected to level 0.
      Lev0 : (i : ℕᵉ) (gb : A.Tp.B⊤.G i) (gs : A.Tp.BS.G i) (h : U.PC.R1 i gb gs) (λ' : A.Tp.TS.Pc i gs)
             (g : V.BTT.G (suc i)) (hV : PT.R1 i (V.BTT.pr i g) gb) (gc : P.Sml.G i) (μ : P.Sml.P i gc)
           → Stp i ((g , gb , hV , gc) , gs , h , λ') → Set
      Lev0 zero    gb gs h λ' g hV gc μ w       = ThF zero ((g , gb , hV , gc) , gs , h , λ') w μ (τAt zero gb gs h λ' tt) tt
      Lev0 (suc i) gb gs h λ' g hV gc μ (w , s) =
        Lev0 i (A.Tp.B⊤.pr i gb) (A.Tp.BS.pr i gs) (fst h) (fst (fst (A.Tp.TS.stc i gs) λ'))
               (V.BTT.pr (suc i) g) (fst hV) (P.Sml.pr i gc) (fst (fst (P.Sml.st i gc) μ)) w

      mutual
        KT : (i : ℕᵉ) (gb : A.Tp.B⊤.G i) (gs : A.Tp.BS.G i) (h : U.PC.R1 i gb gs) (λ' : A.Tp.TS.Pc i gs)
             (g : V.BTT.G (suc i)) (hV : PT.R1 i (V.BTT.pr i g) gb) (gc : P.Sml.G i) (μ : P.Sml.P i gc)
             (w : Stp i ((g , gb , hV , gc) , gs , h , λ')) → Lev0 i gb gs h λ' g hV gc μ w → RelT ⌈ i ⌉ (LY.layT i gb gs h λ')
        KT zero    gb gs h λ' g hV gc μ w       r₁ = tt₁
        KT (suc i) gb gs h λ' g hV gc μ (w , s) r₁ =
          snocR ⌈ i ⌉ (LY.layT i (A.Tp.B⊤.pr i gb) (A.Tp.BS.pr i gs) (fst h) (fst (fst (A.Tp.TS.stc i gs) λ')))
                (λ π → U.T⊤.Top i gb (inv (U.PC.E i (A.Tp.B⊤.pr i gb) (A.Tp.BS.pr i gs) (fst h))
                                          (fst (fst (A.Tp.TS.stc i gs) λ') ,
                                           fst (LY.layE i (A.Tp.B⊤.pr i gb) (A.Tp.BS.pr i gs) (fst h) (fst (fst (A.Tp.TS.stc i gs) λ'))) π)))
                (KT i (A.Tp.B⊤.pr i gb) (A.Tp.BS.pr i gs) (fst h) (fst (fst (A.Tp.TS.stc i gs) λ'))
                      (V.BTT.pr (suc i) g) (fst hV) (P.Sml.pr i gc) (fst (fst (P.Sml.st i gc) μ)) w r₁)
                (λ π ρ a → ThF (suc i) ((g , gb , hV , gc) , gs , h , λ') (w , s) μ (τS i gb gs h λ' π a)
                               (fst (relE i (A.Tp.B⊤.pr i gb) (A.Tp.BS.pr i gs) (fst h) (fst (fst (A.Tp.TS.stc i gs) λ'))
                                           (V.BTT.pr (suc i) g) (fst hV) (P.Sml.pr i gc) (fst (fst (P.Sml.st i gc) μ)) w π)
                                    (r₁ , ρ)))

        relE : (i : ℕᵉ) (gb : A.Tp.B⊤.G i) (gs : A.Tp.BS.G i) (h : U.PC.R1 i gb gs) (λ' : A.Tp.TS.Pc i gs)
               (g : V.BTT.G (suc i)) (hV : PT.R1 i (V.BTT.pr i g) gb) (gc : P.Sml.G i) (μ : P.Sml.P i gc)
               (w : Stp i ((g , gb , hV , gc) , gs , h , λ')) (π : Pt ⌈ i ⌉ (LY.layT i gb gs h λ'))
             → Σ (Lev0 i gb gs h λ' g hV gc μ w) (λ r₁ → Rel ⌈ i ⌉ (LY.layT i gb gs h λ') (KT i gb gs h λ' g hV gc μ w r₁) π)
             ≃ Tops⁺ i ((g , gb , hV , gc) , gs , h , λ') w μ (τAt i gb gs h λ' π)
        relE zero    gb gs h λ' g hV gc μ w       π =
          (λ { (r₁ , _) → tt , r₁ }) , qinv→isEquiv (λ { (_ , r₁) → r₁ , tt }) (λ _ → refl) (λ _ → refl)
        relE (suc i) gb gs h λ' g hV gc μ (w , s) π =
            Σ-fib (λ r₁ → snocRE ⌈ i ⌉ (LY.layT i (A.Tp.B⊤.pr i gb) (A.Tp.BS.pr i gs) (fst h) (fst (fst (A.Tp.TS.stc i gs) λ')))
                                 (λ π → U.T⊤.Top i gb (inv (U.PC.E i (A.Tp.B⊤.pr i gb) (A.Tp.BS.pr i gs) (fst h))
                                                           (fst (fst (A.Tp.TS.stc i gs) λ') ,
                                                            fst (LY.layE i (A.Tp.B⊤.pr i gb) (A.Tp.BS.pr i gs) (fst h) (fst (fst (A.Tp.TS.stc i gs) λ'))) π)))
                                 (KT i (A.Tp.B⊤.pr i gb) (A.Tp.BS.pr i gs) (fst h) (fst (fst (A.Tp.TS.stc i gs) λ'))
                                       (V.BTT.pr (suc i) g) (fst hV) (P.Sml.pr i gc) (fst (fst (P.Sml.st i gc) μ)) w r₁)
                                 (λ π ρ a → ThF (suc i) ((g , gb , hV , gc) , gs , h , λ') (w , s) μ (τS i gb gs h λ' π a)
                                                (fst (relE i (A.Tp.B⊤.pr i gb) (A.Tp.BS.pr i gs) (fst h) (fst (fst (A.Tp.TS.stc i gs) λ'))
                                                            (V.BTT.pr (suc i) g) (fst hV) (P.Sml.pr i gc) (fst (fst (P.Sml.st i gc) μ)) w π)
                                                     (r₁ , ρ)))
                                 π)
          ● assocΣ
          ● Σ-base (relE i (A.Tp.B⊤.pr i gb) (A.Tp.BS.pr i gs) (fst h) (fst (fst (A.Tp.TS.stc i gs) λ'))
                         (V.BTT.pr (suc i) g) (fst hV) (P.Sml.pr i gc) (fst (fst (P.Sml.st i gc) μ)) w
                         (fst (fst (snocE ⌈ i ⌉ (LY.layT i (A.Tp.B⊤.pr i gb) (A.Tp.BS.pr i gs) (fst h) (fst (fst (A.Tp.TS.stc i gs) λ')))
                                              (λ π → U.T⊤.Top i gb (inv (U.PC.E i (A.Tp.B⊤.pr i gb) (A.Tp.BS.pr i gs) (fst h))
                                                                        (fst (fst (A.Tp.TS.stc i gs) λ') ,
                                                                         fst (LY.layE i (A.Tp.B⊤.pr i gb) (A.Tp.BS.pr i gs) (fst h) (fst (fst (A.Tp.TS.stc i gs) λ'))) π))))
                                    π)))
                   (ThF (suc i) ((g , gb , hV , gc) , gs , h , λ') (w , s) μ (τAt (suc i) gb gs h λ' π))
