{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- At the edges {0,2} and {0,3} of chains 1 and 2, the third face and the
-- apex faces move the given relations along the same paths.
--
-- The two faces at such an edge carry separate definitions of the same data,
-- so the paths are compared pointwise (ContextWedges.Step23).
--
--   Q02·k   e·LT·k ≡ e₃k·012 Ek·012             (the edge {0,2});
--   Q03·k   e₃k·023 Ek·023 ≡ e₃k·013 Ek·013     (the edge {0,3});
--
-- for chains k = 1, 2, with hR := refl pointwise (both relations reduce
-- to refl once Ek reduces to reflᶠ) and hC by matching the two arguments
-- refl.
------------------------------------------------------------------------

module Cayley.Comparison.Cube.Links.Step07 where

open import Cayley.Foundations.Prelude
open import Cayley.Instances.SemiSimplicialTypes using (_<_ ; fzero ; Δ₊)
open import Cayley.Comparison.CayleySide.TruncatedData using (Ob)
open import Cayley.Correctness.Translation.Words using () renaming (ℕᵉ to ℕʷ)
import Cayley.Comparison.CayleySide.TruncatedTypes as SL
import Cayley.Recursion.Step as RCo
import Cayley.Comparison.Assembly.ConePeeling as ConePeeling
import Cayley.Comparison.Assembly.ConeGraphs as ConeGraphs
open import Cayley.Comparison.Assembly.PeelingInstance using (module Models)
import Cayley.Comparison.Cube.GivenTriangles.Step06 as LM
open import Cayley.Comparison.Cube.ContextWedges.Step23 using (module EPt)
open import Cayley.Comparison.Model.Nerve.Coercions using (module Pkg)

module Sp (k : ℕʷ) where

  open ConePeeling k using (M)

  module AtD (n : ℕ) (hn' : suc M < n) (X' : Ob (suc M) → Set)
    (F' : (a b : Ob (suc M)) → SL.Δ≤ (suc M) a b → RCo.Fam (Ob (suc M)) (λ a _ → X' a) a b)
    (φ' : (a b c : Ob (suc M)) (g : SL.Δ≤ (suc M) b c) (f : SL.Δ≤ (suc M) a b)
        → F' a c (SL.Δ≤-comp (suc M) a b c g f)
        ≡ RCo.famcomp (Ob (suc M)) (λ a _ → X' a) a b c (F' b c g) (F' a b f)) where

    hM : M < suc M
    hM = Models.<-suc M M

    module AtL (t : ConePeeling.AtData.Sm.Ftop k n hn' X' F' φ' hM)
               (p : ConePeeling.AtData.Sm.φtop k n hn' X' F' φ' hM t)
               (w : (θ : Δ₊ (suc M) n) → Σ (X' fzero) (ConePeeling.AtData.Qθ k n hn' X' F' φ' hM θ t))
               (θ : Δ₊ (suc M) n)
               (nIc : (a : Ob (suc M)) → ConeGraphs.Gr M n a fzero → ⊥)
               (nIU : (a : Ob (suc M)) → ConeGraphs.Gr M (suc M) a fzero → ⊥)
               (nIT : (a : Ob (suc (suc M))) → ConeGraphs.Gr (suc M) n a fzero → ⊥) where

      ----------------------------------------------------------------
      -- Chain 1: the edge {0,3} (023's e02 against 013's e02).

      hR03·1 : EPt.RelPt (LM.Sp.AtD.AtL.HL k n hn' X' F' φ' t p w θ nIc nIU nIT) (LM.Sp.AtD.AtL.HT' k n hn' X' F' φ' t p w θ nIc nIU nIT) (LM.Sp.AtD.AtL.mL k n hn' X' F' φ' t p w θ nIc nIU nIT) (LM.Sp.AtD.AtL.mT' k n hn' X' F' φ' t p w θ nIc nIU nIT) (λ a → (LM.Sp.AtD.AtL.ιθ k n hn' X' F' φ' t p w θ nIc nIU nIT) ((LM.Sp.AtD.AtL.ιLT k n hn' X' F' φ' t p w θ nIc nIU nIT) a)) {(LM.Sp.AtD.AtL.gSLT' k n hn' X' F' φ' t p w θ nIc nIU nIT)} {(Pkg.trSc (LM.Sp.AtD.AtL.X1 k n hn' X' F' φ' t p w θ nIc nIU nIT) (LM.Sp.AtD.AtL.Hv1 k n hn' X' F' φ' t p w θ nIc nIU nIT) (LM.Sp.AtD.AtL.mv1 k n hn' X' F' φ' t p w θ nIc nIU nIT) (LM.Sp.AtD.AtL.E1·023 k n hn' X' F' φ' t p w θ nIc nIU nIT) (LM.Sp.AtD.AtL.pS₃1·023 k n hn' X' F' φ' t p w θ nIc nIU nIT))} (LM.Sp.AtD.AtL.R₃1·023 k n hn' X' F' φ' t p w θ nIc nIU nIT (LM.Sp.AtD.AtL.E1·023 k n hn' X' F' φ' t p w θ nIc nIU nIT)) (LM.Sp.AtD.AtL.R₃1·013 k n hn' X' F' φ' t p w θ nIc nIU nIT (LM.Sp.AtD.AtL.E1·013 k n hn' X' F' φ' t p w θ nIc nIU nIT))
      hR03·1 a b u u' = refl

      hC03·1 : EPt.CloPt (LM.Sp.AtD.AtL.HL k n hn' X' F' φ' t p w θ nIc nIU nIT) (LM.Sp.AtD.AtL.HT' k n hn' X' F' φ' t p w θ nIc nIU nIT) (LM.Sp.AtD.AtL.mL k n hn' X' F' φ' t p w θ nIc nIU nIT) (LM.Sp.AtD.AtL.mT' k n hn' X' F' φ' t p w θ nIc nIU nIT) (λ a → (LM.Sp.AtD.AtL.ιθ k n hn' X' F' φ' t p w θ nIc nIU nIT) ((LM.Sp.AtD.AtL.ιLT k n hn' X' F' φ' t p w θ nIc nIU nIT) a)) (LM.Sp.AtD.AtL.gSLT' k n hn' X' F' φ' t p w θ nIc nIU nIT) (LM.Sp.AtD.AtL.gSmLT' k n hn' X' F' φ' t p w θ nIc nIU nIT) (Pkg.trSc (LM.Sp.AtD.AtL.X1 k n hn' X' F' φ' t p w θ nIc nIU nIT) (LM.Sp.AtD.AtL.Hv1 k n hn' X' F' φ' t p w θ nIc nIU nIT) (LM.Sp.AtD.AtL.mv1 k n hn' X' F' φ' t p w θ nIc nIU nIT) (LM.Sp.AtD.AtL.E1·023 k n hn' X' F' φ' t p w θ nIc nIU nIT) (LM.Sp.AtD.AtL.pS₃1·023 k n hn' X' F' φ' t p w θ nIc nIU nIT)) (Pkg.trSmc (LM.Sp.AtD.AtL.X1 k n hn' X' F' φ' t p w θ nIc nIU nIT) (LM.Sp.AtD.AtL.Hv1 k n hn' X' F' φ' t p w θ nIc nIU nIT) (LM.Sp.AtD.AtL.mv1 k n hn' X' F' φ' t p w θ nIc nIU nIT) (LM.Sp.AtD.AtL.E1·023 k n hn' X' F' φ' t p w θ nIc nIU nIT) (LM.Sp.AtD.AtL.pS₃1·023 k n hn' X' F' φ' t p w θ nIc nIU nIT) (LM.Sp.AtD.AtL.pSm₃1·023 k n hn' X' F' φ' t p w θ nIc nIU nIT)) (LM.Sp.AtD.AtL.R₃1·023 k n hn' X' F' φ' t p w θ nIc nIU nIT (LM.Sp.AtD.AtL.E1·023 k n hn' X' F' φ' t p w θ nIc nIU nIT)) (LM.Sp.AtD.AtL.R₃1·013 k n hn' X' F' φ' t p w θ nIc nIU nIT (LM.Sp.AtD.AtL.E1·013 k n hn' X' F' φ' t p w θ nIc nIU nIT)) hR03·1 (LM.Sp.AtD.AtL.C₃1·023 k n hn' X' F' φ' t p w θ nIc nIU nIT (LM.Sp.AtD.AtL.E1·023 k n hn' X' F' φ' t p w θ nIc nIU nIT)) (LM.Sp.AtD.AtL.C₃1·013 k n hn' X' F' φ' t p w θ nIc nIU nIT (LM.Sp.AtD.AtL.E1·013 k n hn' X' F' φ' t p w θ nIc nIU nIT))
      hC03·1 a b c refl refl = refl

      Q03·1 : (LM.Sp.AtD.AtL.e₃1·023 k n hn' X' F' φ' t p w θ nIc nIU nIT (LM.Sp.AtD.AtL.E1·023 k n hn' X' F' φ' t p w θ nIc nIU nIT)) ≡ (LM.Sp.AtD.AtL.e₃1·013 k n hn' X' F' φ' t p w θ nIc nIU nIT (LM.Sp.AtD.AtL.E1·013 k n hn' X' F' φ' t p w θ nIc nIU nIT))
      Q03·1 = EPt.ePathPt (LM.Sp.AtD.AtL.HL k n hn' X' F' φ' t p w θ nIc nIU nIT) (LM.Sp.AtD.AtL.HT' k n hn' X' F' φ' t p w θ nIc nIU nIT) (LM.Sp.AtD.AtL.mL k n hn' X' F' φ' t p w θ nIc nIU nIT) (LM.Sp.AtD.AtL.mT' k n hn' X' F' φ' t p w θ nIc nIU nIT) (λ a → (LM.Sp.AtD.AtL.ιθ k n hn' X' F' φ' t p w θ nIc nIU nIT) ((LM.Sp.AtD.AtL.ιLT k n hn' X' F' φ' t p w θ nIc nIU nIT) a)) (LM.Sp.AtD.AtL.gSLT' k n hn' X' F' φ' t p w θ nIc nIU nIT) (LM.Sp.AtD.AtL.gSmLT' k n hn' X' F' φ' t p w θ nIc nIU nIT) (Pkg.trSc (LM.Sp.AtD.AtL.X1 k n hn' X' F' φ' t p w θ nIc nIU nIT) (LM.Sp.AtD.AtL.Hv1 k n hn' X' F' φ' t p w θ nIc nIU nIT) (LM.Sp.AtD.AtL.mv1 k n hn' X' F' φ' t p w θ nIc nIU nIT) (LM.Sp.AtD.AtL.E1·023 k n hn' X' F' φ' t p w θ nIc nIU nIT) (LM.Sp.AtD.AtL.pS₃1·023 k n hn' X' F' φ' t p w θ nIc nIU nIT)) (Pkg.trSmc (LM.Sp.AtD.AtL.X1 k n hn' X' F' φ' t p w θ nIc nIU nIT) (LM.Sp.AtD.AtL.Hv1 k n hn' X' F' φ' t p w θ nIc nIU nIT) (LM.Sp.AtD.AtL.mv1 k n hn' X' F' φ' t p w θ nIc nIU nIT) (LM.Sp.AtD.AtL.E1·023 k n hn' X' F' φ' t p w θ nIc nIU nIT) (LM.Sp.AtD.AtL.pS₃1·023 k n hn' X' F' φ' t p w θ nIc nIU nIT) (LM.Sp.AtD.AtL.pSm₃1·023 k n hn' X' F' φ' t p w θ nIc nIU nIT)) (LM.Sp.AtD.AtL.R₃1·023 k n hn' X' F' φ' t p w θ nIc nIU nIT (LM.Sp.AtD.AtL.E1·023 k n hn' X' F' φ' t p w θ nIc nIU nIT)) (LM.Sp.AtD.AtL.C₃1·023 k n hn' X' F' φ' t p w θ nIc nIU nIT (LM.Sp.AtD.AtL.E1·023 k n hn' X' F' φ' t p w θ nIc nIU nIT)) (LM.Sp.AtD.AtL.R₃1·013 k n hn' X' F' φ' t p w θ nIc nIU nIT (LM.Sp.AtD.AtL.E1·013 k n hn' X' F' φ' t p w θ nIc nIU nIT)) (LM.Sp.AtD.AtL.C₃1·013 k n hn' X' F' φ' t p w θ nIc nIU nIT (LM.Sp.AtD.AtL.E1·013 k n hn' X' F' φ' t p w θ nIc nIU nIT)) hR03·1 hC03·1

      ----------------------------------------------------------------
      -- Chain 1: the edge {0,2} (023's e01 against 012's e02).

      hR02·1 : EPt.RelPt (LM.Sp.AtD.AtL.HL k n hn' X' F' φ' t p w θ nIc nIU nIT) (LM.Sp.AtD.AtL.HT k n hn' X' F' φ' t p w θ nIc nIU nIT) (LM.Sp.AtD.AtL.mL k n hn' X' F' φ' t p w θ nIc nIU nIT) (LM.Sp.AtD.AtL.mT k n hn' X' F' φ' t p w θ nIc nIU nIT) (LM.Sp.AtD.AtL.ιLT k n hn' X' F' φ' t p w θ nIc nIU nIT) {(LM.Sp.AtD.AtL.gS·LT·1 k n hn' X' F' φ' t p w θ nIc nIU nIT)} {(LM.Sp.AtD.AtL.pS·LT·1 k n hn' X' F' φ' t p w θ nIc nIU nIT)} (LM.Sp.AtD.AtL.R·LT·1 k n hn' X' F' φ' t p w θ nIc nIU nIT) (LM.Sp.AtD.AtL.R₃1·012 k n hn' X' F' φ' t p w θ nIc nIU nIT (LM.Sp.AtD.AtL.E1·012 k n hn' X' F' φ' t p w θ nIc nIU nIT))
      hR02·1 a b u u' = refl

      hC02·1 : EPt.CloPt (LM.Sp.AtD.AtL.HL k n hn' X' F' φ' t p w θ nIc nIU nIT) (LM.Sp.AtD.AtL.HT k n hn' X' F' φ' t p w θ nIc nIU nIT) (LM.Sp.AtD.AtL.mL k n hn' X' F' φ' t p w θ nIc nIU nIT) (LM.Sp.AtD.AtL.mT k n hn' X' F' φ' t p w θ nIc nIU nIT) (LM.Sp.AtD.AtL.ιLT k n hn' X' F' φ' t p w θ nIc nIU nIT) (LM.Sp.AtD.AtL.gS·LT·1 k n hn' X' F' φ' t p w θ nIc nIU nIT) (LM.Sp.AtD.AtL.gSm·LT·1 k n hn' X' F' φ' t p w θ nIc nIU nIT) (LM.Sp.AtD.AtL.pS·LT·1 k n hn' X' F' φ' t p w θ nIc nIU nIT) (LM.Sp.AtD.AtL.pSm·LT·1 k n hn' X' F' φ' t p w θ nIc nIU nIT) (LM.Sp.AtD.AtL.R·LT·1 k n hn' X' F' φ' t p w θ nIc nIU nIT) (LM.Sp.AtD.AtL.R₃1·012 k n hn' X' F' φ' t p w θ nIc nIU nIT (LM.Sp.AtD.AtL.E1·012 k n hn' X' F' φ' t p w θ nIc nIU nIT)) hR02·1 (LM.Sp.AtD.AtL.C·LT·1 k n hn' X' F' φ' t p w θ nIc nIU nIT) (LM.Sp.AtD.AtL.C₃1·012 k n hn' X' F' φ' t p w θ nIc nIU nIT (LM.Sp.AtD.AtL.E1·012 k n hn' X' F' φ' t p w θ nIc nIU nIT))
      hC02·1 a b c refl refl = refl

      Q02·1 : (LM.Sp.AtD.AtL.e·LT·1 k n hn' X' F' φ' t p w θ nIc nIU nIT) ≡ (LM.Sp.AtD.AtL.e₃1·012 k n hn' X' F' φ' t p w θ nIc nIU nIT (LM.Sp.AtD.AtL.E1·012 k n hn' X' F' φ' t p w θ nIc nIU nIT))
      Q02·1 = EPt.ePathPt (LM.Sp.AtD.AtL.HL k n hn' X' F' φ' t p w θ nIc nIU nIT) (LM.Sp.AtD.AtL.HT k n hn' X' F' φ' t p w θ nIc nIU nIT) (LM.Sp.AtD.AtL.mL k n hn' X' F' φ' t p w θ nIc nIU nIT) (LM.Sp.AtD.AtL.mT k n hn' X' F' φ' t p w θ nIc nIU nIT) (LM.Sp.AtD.AtL.ιLT k n hn' X' F' φ' t p w θ nIc nIU nIT) (LM.Sp.AtD.AtL.gS·LT·1 k n hn' X' F' φ' t p w θ nIc nIU nIT) (LM.Sp.AtD.AtL.gSm·LT·1 k n hn' X' F' φ' t p w θ nIc nIU nIT) (LM.Sp.AtD.AtL.pS·LT·1 k n hn' X' F' φ' t p w θ nIc nIU nIT) (LM.Sp.AtD.AtL.pSm·LT·1 k n hn' X' F' φ' t p w θ nIc nIU nIT) (LM.Sp.AtD.AtL.R·LT·1 k n hn' X' F' φ' t p w θ nIc nIU nIT) (LM.Sp.AtD.AtL.C·LT·1 k n hn' X' F' φ' t p w θ nIc nIU nIT) (LM.Sp.AtD.AtL.R₃1·012 k n hn' X' F' φ' t p w θ nIc nIU nIT (LM.Sp.AtD.AtL.E1·012 k n hn' X' F' φ' t p w θ nIc nIU nIT)) (LM.Sp.AtD.AtL.C₃1·012 k n hn' X' F' φ' t p w θ nIc nIU nIT (LM.Sp.AtD.AtL.E1·012 k n hn' X' F' φ' t p w θ nIc nIU nIT)) hR02·1 hC02·1

      ----------------------------------------------------------------
      -- Chain 2: the edge {0,3} (023's e02 against 013's e02).

      hR03·2 : EPt.RelPt (LM.Sp.AtD.AtL.HL k n hn' X' F' φ' t p w θ nIc nIU nIT) (LM.Sp.AtD.AtL.HT' k n hn' X' F' φ' t p w θ nIc nIU nIT) (LM.Sp.AtD.AtL.mL k n hn' X' F' φ' t p w θ nIc nIU nIT) (LM.Sp.AtD.AtL.mT' k n hn' X' F' φ' t p w θ nIc nIU nIT) (λ a → (LM.Sp.AtD.AtL.ιθ k n hn' X' F' φ' t p w θ nIc nIU nIT) ((LM.Sp.AtD.AtL.ιLT k n hn' X' F' φ' t p w θ nIc nIU nIT) a)) {(LM.Sp.AtD.AtL.gSLT' k n hn' X' F' φ' t p w θ nIc nIU nIT)} {(Pkg.trSc (LM.Sp.AtD.AtL.X2 k n hn' X' F' φ' t p w θ nIc nIU nIT) (LM.Sp.AtD.AtL.Hv2 k n hn' X' F' φ' t p w θ nIc nIU nIT) (LM.Sp.AtD.AtL.mv2 k n hn' X' F' φ' t p w θ nIc nIU nIT) (LM.Sp.AtD.AtL.E2·023 k n hn' X' F' φ' t p w θ nIc nIU nIT) (LM.Sp.AtD.AtL.pS₃2·023 k n hn' X' F' φ' t p w θ nIc nIU nIT))} (LM.Sp.AtD.AtL.R₃2·023 k n hn' X' F' φ' t p w θ nIc nIU nIT (LM.Sp.AtD.AtL.E2·023 k n hn' X' F' φ' t p w θ nIc nIU nIT)) (LM.Sp.AtD.AtL.R₃2·013 k n hn' X' F' φ' t p w θ nIc nIU nIT (LM.Sp.AtD.AtL.E2·013 k n hn' X' F' φ' t p w θ nIc nIU nIT))
      hR03·2 a b u u' = refl

      hC03·2 : EPt.CloPt (LM.Sp.AtD.AtL.HL k n hn' X' F' φ' t p w θ nIc nIU nIT) (LM.Sp.AtD.AtL.HT' k n hn' X' F' φ' t p w θ nIc nIU nIT) (LM.Sp.AtD.AtL.mL k n hn' X' F' φ' t p w θ nIc nIU nIT) (LM.Sp.AtD.AtL.mT' k n hn' X' F' φ' t p w θ nIc nIU nIT) (λ a → (LM.Sp.AtD.AtL.ιθ k n hn' X' F' φ' t p w θ nIc nIU nIT) ((LM.Sp.AtD.AtL.ιLT k n hn' X' F' φ' t p w θ nIc nIU nIT) a)) (LM.Sp.AtD.AtL.gSLT' k n hn' X' F' φ' t p w θ nIc nIU nIT) (LM.Sp.AtD.AtL.gSmLT' k n hn' X' F' φ' t p w θ nIc nIU nIT) (Pkg.trSc (LM.Sp.AtD.AtL.X2 k n hn' X' F' φ' t p w θ nIc nIU nIT) (LM.Sp.AtD.AtL.Hv2 k n hn' X' F' φ' t p w θ nIc nIU nIT) (LM.Sp.AtD.AtL.mv2 k n hn' X' F' φ' t p w θ nIc nIU nIT) (LM.Sp.AtD.AtL.E2·023 k n hn' X' F' φ' t p w θ nIc nIU nIT) (LM.Sp.AtD.AtL.pS₃2·023 k n hn' X' F' φ' t p w θ nIc nIU nIT)) (Pkg.trSmc (LM.Sp.AtD.AtL.X2 k n hn' X' F' φ' t p w θ nIc nIU nIT) (LM.Sp.AtD.AtL.Hv2 k n hn' X' F' φ' t p w θ nIc nIU nIT) (LM.Sp.AtD.AtL.mv2 k n hn' X' F' φ' t p w θ nIc nIU nIT) (LM.Sp.AtD.AtL.E2·023 k n hn' X' F' φ' t p w θ nIc nIU nIT) (LM.Sp.AtD.AtL.pS₃2·023 k n hn' X' F' φ' t p w θ nIc nIU nIT) (LM.Sp.AtD.AtL.pSm₃2·023 k n hn' X' F' φ' t p w θ nIc nIU nIT)) (LM.Sp.AtD.AtL.R₃2·023 k n hn' X' F' φ' t p w θ nIc nIU nIT (LM.Sp.AtD.AtL.E2·023 k n hn' X' F' φ' t p w θ nIc nIU nIT)) (LM.Sp.AtD.AtL.R₃2·013 k n hn' X' F' φ' t p w θ nIc nIU nIT (LM.Sp.AtD.AtL.E2·013 k n hn' X' F' φ' t p w θ nIc nIU nIT)) hR03·2 (LM.Sp.AtD.AtL.C₃2·023 k n hn' X' F' φ' t p w θ nIc nIU nIT (LM.Sp.AtD.AtL.E2·023 k n hn' X' F' φ' t p w θ nIc nIU nIT)) (LM.Sp.AtD.AtL.C₃2·013 k n hn' X' F' φ' t p w θ nIc nIU nIT (LM.Sp.AtD.AtL.E2·013 k n hn' X' F' φ' t p w θ nIc nIU nIT))
      hC03·2 a b c refl refl = refl

      Q03·2 : (LM.Sp.AtD.AtL.e₃2·023 k n hn' X' F' φ' t p w θ nIc nIU nIT (LM.Sp.AtD.AtL.E2·023 k n hn' X' F' φ' t p w θ nIc nIU nIT)) ≡ (LM.Sp.AtD.AtL.e₃2·013 k n hn' X' F' φ' t p w θ nIc nIU nIT (LM.Sp.AtD.AtL.E2·013 k n hn' X' F' φ' t p w θ nIc nIU nIT))
      Q03·2 = EPt.ePathPt (LM.Sp.AtD.AtL.HL k n hn' X' F' φ' t p w θ nIc nIU nIT) (LM.Sp.AtD.AtL.HT' k n hn' X' F' φ' t p w θ nIc nIU nIT) (LM.Sp.AtD.AtL.mL k n hn' X' F' φ' t p w θ nIc nIU nIT) (LM.Sp.AtD.AtL.mT' k n hn' X' F' φ' t p w θ nIc nIU nIT) (λ a → (LM.Sp.AtD.AtL.ιθ k n hn' X' F' φ' t p w θ nIc nIU nIT) ((LM.Sp.AtD.AtL.ιLT k n hn' X' F' φ' t p w θ nIc nIU nIT) a)) (LM.Sp.AtD.AtL.gSLT' k n hn' X' F' φ' t p w θ nIc nIU nIT) (LM.Sp.AtD.AtL.gSmLT' k n hn' X' F' φ' t p w θ nIc nIU nIT) (Pkg.trSc (LM.Sp.AtD.AtL.X2 k n hn' X' F' φ' t p w θ nIc nIU nIT) (LM.Sp.AtD.AtL.Hv2 k n hn' X' F' φ' t p w θ nIc nIU nIT) (LM.Sp.AtD.AtL.mv2 k n hn' X' F' φ' t p w θ nIc nIU nIT) (LM.Sp.AtD.AtL.E2·023 k n hn' X' F' φ' t p w θ nIc nIU nIT) (LM.Sp.AtD.AtL.pS₃2·023 k n hn' X' F' φ' t p w θ nIc nIU nIT)) (Pkg.trSmc (LM.Sp.AtD.AtL.X2 k n hn' X' F' φ' t p w θ nIc nIU nIT) (LM.Sp.AtD.AtL.Hv2 k n hn' X' F' φ' t p w θ nIc nIU nIT) (LM.Sp.AtD.AtL.mv2 k n hn' X' F' φ' t p w θ nIc nIU nIT) (LM.Sp.AtD.AtL.E2·023 k n hn' X' F' φ' t p w θ nIc nIU nIT) (LM.Sp.AtD.AtL.pS₃2·023 k n hn' X' F' φ' t p w θ nIc nIU nIT) (LM.Sp.AtD.AtL.pSm₃2·023 k n hn' X' F' φ' t p w θ nIc nIU nIT)) (LM.Sp.AtD.AtL.R₃2·023 k n hn' X' F' φ' t p w θ nIc nIU nIT (LM.Sp.AtD.AtL.E2·023 k n hn' X' F' φ' t p w θ nIc nIU nIT)) (LM.Sp.AtD.AtL.C₃2·023 k n hn' X' F' φ' t p w θ nIc nIU nIT (LM.Sp.AtD.AtL.E2·023 k n hn' X' F' φ' t p w θ nIc nIU nIT)) (LM.Sp.AtD.AtL.R₃2·013 k n hn' X' F' φ' t p w θ nIc nIU nIT (LM.Sp.AtD.AtL.E2·013 k n hn' X' F' φ' t p w θ nIc nIU nIT)) (LM.Sp.AtD.AtL.C₃2·013 k n hn' X' F' φ' t p w θ nIc nIU nIT (LM.Sp.AtD.AtL.E2·013 k n hn' X' F' φ' t p w θ nIc nIU nIT)) hR03·2 hC03·2

      ----------------------------------------------------------------
      -- Chain 2: the edge {0,2} (023's e01 against 012's e02).

      hR02·2 : EPt.RelPt (LM.Sp.AtD.AtL.HL k n hn' X' F' φ' t p w θ nIc nIU nIT) (LM.Sp.AtD.AtL.HT k n hn' X' F' φ' t p w θ nIc nIU nIT) (LM.Sp.AtD.AtL.mL k n hn' X' F' φ' t p w θ nIc nIU nIT) (LM.Sp.AtD.AtL.mT k n hn' X' F' φ' t p w θ nIc nIU nIT) (LM.Sp.AtD.AtL.ιLT k n hn' X' F' φ' t p w θ nIc nIU nIT) {(LM.Sp.AtD.AtL.gS·LT·2 k n hn' X' F' φ' t p w θ nIc nIU nIT)} {(LM.Sp.AtD.AtL.pS·LT·2 k n hn' X' F' φ' t p w θ nIc nIU nIT)} (LM.Sp.AtD.AtL.R·LT·2 k n hn' X' F' φ' t p w θ nIc nIU nIT) (LM.Sp.AtD.AtL.R₃2·012 k n hn' X' F' φ' t p w θ nIc nIU nIT (LM.Sp.AtD.AtL.E2·012 k n hn' X' F' φ' t p w θ nIc nIU nIT))
      hR02·2 a b u u' = refl

      hC02·2 : EPt.CloPt (LM.Sp.AtD.AtL.HL k n hn' X' F' φ' t p w θ nIc nIU nIT) (LM.Sp.AtD.AtL.HT k n hn' X' F' φ' t p w θ nIc nIU nIT) (LM.Sp.AtD.AtL.mL k n hn' X' F' φ' t p w θ nIc nIU nIT) (LM.Sp.AtD.AtL.mT k n hn' X' F' φ' t p w θ nIc nIU nIT) (LM.Sp.AtD.AtL.ιLT k n hn' X' F' φ' t p w θ nIc nIU nIT) (LM.Sp.AtD.AtL.gS·LT·2 k n hn' X' F' φ' t p w θ nIc nIU nIT) (LM.Sp.AtD.AtL.gSm·LT·2 k n hn' X' F' φ' t p w θ nIc nIU nIT) (LM.Sp.AtD.AtL.pS·LT·2 k n hn' X' F' φ' t p w θ nIc nIU nIT) (LM.Sp.AtD.AtL.pSm·LT·2 k n hn' X' F' φ' t p w θ nIc nIU nIT) (LM.Sp.AtD.AtL.R·LT·2 k n hn' X' F' φ' t p w θ nIc nIU nIT) (LM.Sp.AtD.AtL.R₃2·012 k n hn' X' F' φ' t p w θ nIc nIU nIT (LM.Sp.AtD.AtL.E2·012 k n hn' X' F' φ' t p w θ nIc nIU nIT)) hR02·2 (LM.Sp.AtD.AtL.C·LT·2 k n hn' X' F' φ' t p w θ nIc nIU nIT) (LM.Sp.AtD.AtL.C₃2·012 k n hn' X' F' φ' t p w θ nIc nIU nIT (LM.Sp.AtD.AtL.E2·012 k n hn' X' F' φ' t p w θ nIc nIU nIT))
      hC02·2 a b c refl refl = refl

      Q02·2 : (LM.Sp.AtD.AtL.e·LT·2 k n hn' X' F' φ' t p w θ nIc nIU nIT) ≡ (LM.Sp.AtD.AtL.e₃2·012 k n hn' X' F' φ' t p w θ nIc nIU nIT (LM.Sp.AtD.AtL.E2·012 k n hn' X' F' φ' t p w θ nIc nIU nIT))
      Q02·2 = EPt.ePathPt (LM.Sp.AtD.AtL.HL k n hn' X' F' φ' t p w θ nIc nIU nIT) (LM.Sp.AtD.AtL.HT k n hn' X' F' φ' t p w θ nIc nIU nIT) (LM.Sp.AtD.AtL.mL k n hn' X' F' φ' t p w θ nIc nIU nIT) (LM.Sp.AtD.AtL.mT k n hn' X' F' φ' t p w θ nIc nIU nIT) (LM.Sp.AtD.AtL.ιLT k n hn' X' F' φ' t p w θ nIc nIU nIT) (LM.Sp.AtD.AtL.gS·LT·2 k n hn' X' F' φ' t p w θ nIc nIU nIT) (LM.Sp.AtD.AtL.gSm·LT·2 k n hn' X' F' φ' t p w θ nIc nIU nIT) (LM.Sp.AtD.AtL.pS·LT·2 k n hn' X' F' φ' t p w θ nIc nIU nIT) (LM.Sp.AtD.AtL.pSm·LT·2 k n hn' X' F' φ' t p w θ nIc nIU nIT) (LM.Sp.AtD.AtL.R·LT·2 k n hn' X' F' φ' t p w θ nIc nIU nIT) (LM.Sp.AtD.AtL.C·LT·2 k n hn' X' F' φ' t p w θ nIc nIU nIT) (LM.Sp.AtD.AtL.R₃2·012 k n hn' X' F' φ' t p w θ nIc nIU nIT (LM.Sp.AtD.AtL.E2·012 k n hn' X' F' φ' t p w θ nIc nIU nIT)) (LM.Sp.AtD.AtL.C₃2·012 k n hn' X' F' φ' t p w θ nIc nIU nIT (LM.Sp.AtD.AtL.E2·012 k n hn' X' F' φ' t p w θ nIc nIU nIT)) hR02·2 hC02·2
