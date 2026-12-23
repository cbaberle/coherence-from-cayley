{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- The layered relation at a face, extended to the last level of cells, has a
-- free face in every layer of cells, given (H1).
--
-- (H1) enters as the statement that, at each level, the family over a cell's
-- value is a product of lifts at parameters that do not mention the value.
--
--   ThT θ tz pz q rz  at a face θ, a label (tz, pz) with its layer-0 paths
--                  q, and the label cone's (R1) rz
--                  (Assembly.FaceRelation.ThG);
--   Top.KC, relC   the cells' relation with Θ's last level on top
--                  (Assembly.FaceRelation's KT, then the top cell): with Θ's
--                  level 0 (L0) in front, Rel KC π ≃ Θu at the label cone's
--                  cells cC π = fst (layCE π).  Θ's last level at a partial
--                  cone π and a top cell a reads the second peel's tower W
--                  (Assembly.FaceRelation.StT) at the top part τAt π over
--                  λs, so only at points over the label cone's own lower
--                  cells;
--   Sup            that form of (H1), for a predicate SF i with its
--                  contractibility (Assembly.SupportForms: products of
--                  Support.FreeFaceProperty.Lift at Level i): H1Tw at the
--                  levels below the top, TopS.H1T with the top cell; then
--                  the free-face property for KT and KC;
--   KAll           (in Assembly.LayeredRelationWhole) at a face θ, over the
--                  whole cone of the label (all labels tz, paths pz, cells):
--                  K, the data DG θ z through θ at a cone z
--                  (Assembly.ConeSplit's D, at z instead of at the cone of a
--                  top simplex), and dEG : DG z ≃ Rel K (lay z).
------------------------------------------------------------------------

open import Cayley.Correctness.Translation.Words using (ℕᵉ ; zero ; suc)

module Cayley.Comparison.Assembly.LayeredRelation (k : ℕᵉ) where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences using (Σ-fib ; Σ-base)
open import Cayley.Instances.SemiSimplicialTypes using (_<_ ; Δ₊)
open import Cayley.Comparison.CayleySide.TruncatedData using (Ob)
open import Cayley.Correctness.Translation.Levels using (⌈_⌉)
import Cayley.Comparison.CayleySide.TruncatedTypes as SL
import Cayley.Recursion.Step as RCo
open import Cayley.Comparison.Assembly.Layers using (snocE ; snocR ; snocRE ; snocFF)
open import Cayley.Comparison.DependentSide.Layers using (Pt ; RelT ; Rel ; FFL)
import Cayley.Comparison.Assembly.ConePeeling as ConePeeling
import Cayley.Comparison.Assembly.FaceRelation as KTh
open ConePeeling k using (M)
open KTh k using (module TTk ; assocΣ)

module AtD (n : ℕ) (hn' : suc M < n) (X' : Ob (suc M) → Set)
  (F' : (a b : Ob (suc M)) → SL.Δ≤ (suc M) a b → RCo.Fam (Ob (suc M)) (λ a _ → X' a) a b)
  (φ' : (a b c : Ob (suc M)) (g : SL.Δ≤ (suc M) b c) (f : SL.Δ≤ (suc M) a b)
      → F' a c (SL.Δ≤-comp (suc M) a b c g f)
      ≡ RCo.famcomp (Ob (suc M)) (λ a _ → X' a) a b c (F' b c g) (F' a b f))
  (hM : M < suc M) where

  module KD = KTh.AtD k n hn' X' F' φ' hM
  module A = KD.A

  module AtC (t : A.Sm.Ftop) (p : A.Sm.φtop t) (ρs : A.Sm.AtTop.R1c t p) (λs : A.Sm.TS.Pc k A.Sm.gs) where

    module C0 = KD.AtC t p ρs λs
    module P = C0.P

    -- The face's cells c (Assembly.ConeSplit's μ, read through Sml.cellsS).
    Cμ : Set
    Cμ = Σ (P.Sml.P k P.Sml.top) (P.Sml.A k P.Sml.top)

    module ThT (θ : Δ₊ (suc M) n) (tz : A.Tp.Ftop) (pz : A.Tp.φtop tz) (q : TTk.AtTheta.Qθ n θ A.X A.F A.φ t tz)
               (rz : A.Tp.AtTop.R1c tz pz) where

      module G = C0.ThG θ tz pz q rz

      ------------------------------------------------------------------
      -- The cells with the top cell, over a top base: KC and relC.

      module Top (hT : G.R1T) (W : G.StT hT) (μ : Cμ) where

        L0 : Set
        L0 = G.Lev0 k (A.Tp.B⊤.pr k A.Tp.g⊤) A.Tp.gs (fst rz) λs (G.V.BTT.pr (suc k) G.V.gTT) (fst hT) P.Sml.top (fst μ) (fst W)

        LT : Set
        LT = Pt ⌈ k ⌉ (G.LY.layT k (A.Tp.B⊤.pr k A.Tp.g⊤) A.Tp.gs (fst rz) λs)

        -- The top cell's type over a partial cone.
        AL : LT → Set
        AL π = G.U.T⊤.Top k A.Tp.g⊤ (inv (G.U.PC.E k (A.Tp.B⊤.pr k A.Tp.g⊤) A.Tp.gs (fst rz))
                                         (λs , fst (G.LY.layE k (A.Tp.B⊤.pr k A.Tp.g⊤) A.Tp.gs (fst rz) λs) π))

        -- The label cone's cells from a partial cone and a top cell.
        cT : (π : LT) → AL π → G.U.Cells rz λs
        cT π a = G.τAt k (A.Tp.B⊤.pr k A.Tp.g⊤) A.Tp.gs (fst rz) λs π , a

        -- Θ's last level, over the lower levels τ.
        RLτ : (π : LT) (a : AL π) → G.Tops⁺ k (G.qT' hT) (fst W) (fst μ) (G.τAt k (A.Tp.B⊤.pr k A.Tp.g⊤) A.Tp.gs (fst rz) λs π) → Set
        RLτ π a τ = G.Topm (suc k) (G.topG hT (G.uTop (cT π a)))
                           (inv (G.T.E1' k (G.topG hT (G.uTop (cT π a))) P.Sml.top (G.rl k (G.qT' hT) (fst W) (fst (cT π a))) (snd W (fst (cT π a))))
                                (μ , τ))

        KTk : L0 → RelT ⌈ k ⌉ (G.LY.layT k (A.Tp.B⊤.pr k A.Tp.g⊤) A.Tp.gs (fst rz) λs)
        KTk r₁ = G.KT k (A.Tp.B⊤.pr k A.Tp.g⊤) A.Tp.gs (fst rz) λs (G.V.BTT.pr (suc k) G.V.gTT) (fst hT) P.Sml.top (fst μ) (fst W) r₁

        relEk : (π : LT) → Σ L0 (λ r₁ → Rel ⌈ k ⌉ (G.LY.layT k (A.Tp.B⊤.pr k A.Tp.g⊤) A.Tp.gs (fst rz) λs) (KTk r₁) π)
              ≃ G.Tops⁺ k (G.qT' hT) (fst W) (fst μ) (G.τAt k (A.Tp.B⊤.pr k A.Tp.g⊤) A.Tp.gs (fst rz) λs π)
        relEk π = G.relE k (A.Tp.B⊤.pr k A.Tp.g⊤) A.Tp.gs (fst rz) λs (G.V.BTT.pr (suc k) G.V.gTT) (fst hT) P.Sml.top (fst μ) (fst W) π

        RL' : (r₁ : L0) (π : LT) → Rel ⌈ k ⌉ (G.LY.layT k (A.Tp.B⊤.pr k A.Tp.g⊤) A.Tp.gs (fst rz) λs) (KTk r₁) π → AL π → Set
        RL' r₁ π ρ a = RLτ π a (fst (relEk π) (r₁ , ρ))

        KC : L0 → RelT (suc ⌈ k ⌉) (G.LY.layC k A.Tp.g⊤ A.Tp.gs (fst rz) λs)
        KC r₁ = snocR ⌈ k ⌉ (G.LY.layT k (A.Tp.B⊤.pr k A.Tp.g⊤) A.Tp.gs (fst rz) λs) AL (KTk r₁) (RL' r₁)

        -- The label cone's cells at a point of layC.
        cC : Pt (suc ⌈ k ⌉) (G.LY.layC k A.Tp.g⊤ A.Tp.gs (fst rz) λs) → G.U.Cells rz λs
        cC π = fst (G.LY.layCE k A.Tp.g⊤ A.Tp.gs (fst rz) λs) π

        relC : (π : Pt (suc ⌈ k ⌉) (G.LY.layC k A.Tp.g⊤ A.Tp.gs (fst rz) λs))
             → Σ L0 (λ r₁ → Rel (suc ⌈ k ⌉) (G.LY.layC k A.Tp.g⊤ A.Tp.gs (fst rz) λs) (KC r₁) π) ≃ G.Θu hT W (cC π) μ
        relC π =
            Σ-fib (λ r₁ → snocRE ⌈ k ⌉ (G.LY.layT k (A.Tp.B⊤.pr k A.Tp.g⊤) A.Tp.gs (fst rz) λs) AL (KTk r₁) (RL' r₁) π)
          ● assocΣ
          ● Σ-base (relEk (fst (fst (snocE ⌈ k ⌉ (G.LY.layT k (A.Tp.B⊤.pr k A.Tp.g⊤) A.Tp.gs (fst rz) λs) AL) π)))
                   (λ τ → G.Topm (suc k) (G.topG hT (G.uTop (cC π)))
                                 (inv (G.T.E1' k (G.topG hT (G.uTop (cC π))) P.Sml.top (G.rl k (G.qT' hT) (fst W) (fst (cC π))) (snd W (fst (cC π))))
                                      (μ , τ)))

      ------------------------------------------------------------------
      -- (H1) in support form, and (FF) for the cells' layers.

      module Sup (SF : ℕᵉ → (B : Set) → (B → Set) → Set₁)
                 (sfC : (i : ℕᵉ) {B : Set} {R : B → Set} → SF i B R → isContr (Σ B R)) where

        H1Tw : (i : ℕᵉ) (gb : A.Tp.B⊤.G i) (gs : A.Tp.BS.G i) (h : G.U.PC.R1 i gb gs) (λ' : A.Tp.TS.Pc i gs)
               (g : G.V.BTT.G (suc i)) (hV : G.PT.R1 i (G.V.BTT.pr i g) gb) (gc : P.Sml.G i) (μ : P.Sml.P i gc)
             → G.Stp i ((g , gb , hV , gc) , gs , h , λ') → Set₁
        H1Tw zero    gb gs h λ' g hV gc μ w       = ⊤₁
        H1Tw (suc i) gb gs h λ' g hV gc μ (w , s) =
          H1Tw i (A.Tp.B⊤.pr i gb) (A.Tp.BS.pr i gs) (fst h) (fst (fst (A.Tp.TS.stc i gs) λ'))
                 (G.V.BTT.pr (suc i) g) (fst hV) (P.Sml.pr i gc) (fst (fst (P.Sml.st i gc) μ)) w
          × ((π : Pt ⌈ i ⌉ (G.LY.layT i (A.Tp.B⊤.pr i gb) (A.Tp.BS.pr i gs) (fst h) (fst (fst (A.Tp.TS.stc i gs) λ'))))
             (τ : G.Tops⁺ i ((G.V.BTT.pr (suc i) g , A.Tp.B⊤.pr i gb , fst hV , P.Sml.pr i gc) ,
                             A.Tp.BS.pr i gs , fst h , fst (fst (A.Tp.TS.stc i gs) λ'))
                          w (fst (fst (P.Sml.st i gc) μ))
                          (G.τAt i (A.Tp.B⊤.pr i gb) (A.Tp.BS.pr i gs) (fst h) (fst (fst (A.Tp.TS.stc i gs) λ')) π))
             → SF i (G.U.T⊤.Top i gb (G.uAt i (A.Tp.B⊤.pr i gb) (A.Tp.BS.pr i gs) (fst h) (fst (fst (A.Tp.TS.stc i gs) λ')) π))
                    (λ a → G.ThF (suc i) ((g , gb , hV , gc) , gs , h , λ') (w , s) μ (G.τS i gb gs h λ' π a) τ))

        ffT : (i : ℕᵉ) (gb : A.Tp.B⊤.G i) (gs : A.Tp.BS.G i) (h : G.U.PC.R1 i gb gs) (λ' : A.Tp.TS.Pc i gs)
              (g : G.V.BTT.G (suc i)) (hV : G.PT.R1 i (G.V.BTT.pr i g) gb) (gc : P.Sml.G i) (μ : P.Sml.P i gc)
              (w : G.Stp i ((g , gb , hV , gc) , gs , h , λ')) (r₁ : G.Lev0 i gb gs h λ' g hV gc μ w)
            → H1Tw i gb gs h λ' g hV gc μ w → FFL ⌈ i ⌉ (G.LY.layT i gb gs h λ') (G.KT i gb gs h λ' g hV gc μ w r₁)
        ffT zero    gb gs h λ' g hV gc μ w       r₁ hy        = tt
        ffT (suc i) gb gs h λ' g hV gc μ (w , s) r₁ (hy , hs) =
          snocFF ⌈ i ⌉ (G.LY.layT i (A.Tp.B⊤.pr i gb) (A.Tp.BS.pr i gs) (fst h) (fst (fst (A.Tp.TS.stc i gs) λ')))
                 (λ π → G.U.T⊤.Top i gb (G.uAt i (A.Tp.B⊤.pr i gb) (A.Tp.BS.pr i gs) (fst h) (fst (fst (A.Tp.TS.stc i gs) λ')) π))
                 (G.KT i (A.Tp.B⊤.pr i gb) (A.Tp.BS.pr i gs) (fst h) (fst (fst (A.Tp.TS.stc i gs) λ'))
                       (G.V.BTT.pr (suc i) g) (fst hV) (P.Sml.pr i gc) (fst (fst (P.Sml.st i gc) μ)) w r₁)
                 (λ π ρ a → G.ThF (suc i) ((g , gb , hV , gc) , gs , h , λ') (w , s) μ (G.τS i gb gs h λ' π a)
                                  (fst (G.relE i (A.Tp.B⊤.pr i gb) (A.Tp.BS.pr i gs) (fst h) (fst (fst (A.Tp.TS.stc i gs) λ'))
                                               (G.V.BTT.pr (suc i) g) (fst hV) (P.Sml.pr i gc) (fst (fst (P.Sml.st i gc) μ)) w π)
                                       (r₁ , ρ)))
                 (λ π ρ → sfC i (hs π (fst (G.relE i (A.Tp.B⊤.pr i gb) (A.Tp.BS.pr i gs) (fst h) (fst (fst (A.Tp.TS.stc i gs) λ'))
                                                      (G.V.BTT.pr (suc i) g) (fst hV) (P.Sml.pr i gc) (fst (fst (P.Sml.st i gc) μ)) w π)
                                              (r₁ , ρ))))
                 (ffT i (A.Tp.B⊤.pr i gb) (A.Tp.BS.pr i gs) (fst h) (fst (fst (A.Tp.TS.stc i gs) λ'))
                      (G.V.BTT.pr (suc i) g) (fst hV) (P.Sml.pr i gc) (fst (fst (P.Sml.st i gc) μ)) w r₁ hy)

        -- (H1) at the top: below the top cell, and at it.
        module TopS (hT : G.R1T) (W : G.StT hT) (μ : Cμ) where
          open Top hT W μ using (L0 ; LT ; AL ; RLτ ; KTk ; relEk ; RL' ; KC)

          H1T : Set₁
          H1T = H1Tw k (A.Tp.B⊤.pr k A.Tp.g⊤) A.Tp.gs (fst rz) λs (G.V.BTT.pr (suc k) G.V.gTT) (fst hT) P.Sml.top (fst μ) (fst W)
              × ((π : LT) (τ : G.Tops⁺ k (G.qT' hT) (fst W) (fst μ) (G.τAt k (A.Tp.B⊤.pr k A.Tp.g⊤) A.Tp.gs (fst rz) λs π))
                 → SF k (AL π) (λ a → RLτ π a τ))

          ffC : (r₁ : L0) → H1T → FFL (suc ⌈ k ⌉) (G.LY.layC k A.Tp.g⊤ A.Tp.gs (fst rz) λs) (KC r₁)
          ffC r₁ (hy , hl) =
            snocFF ⌈ k ⌉ (G.LY.layT k (A.Tp.B⊤.pr k A.Tp.g⊤) A.Tp.gs (fst rz) λs) AL (KTk r₁) (RL' r₁)
                   (λ π ρ → sfC k (hl π (fst (relEk π) (r₁ , ρ))))
                   (ffT k (A.Tp.B⊤.pr k A.Tp.g⊤) A.Tp.gs (fst rz) λs (G.V.BTT.pr (suc k) G.V.gTT) (fst hT) P.Sml.top (fst μ) (fst W) r₁ hy)
