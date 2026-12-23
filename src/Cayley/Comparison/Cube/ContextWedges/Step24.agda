{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- At the edge {1,3} of chains 1 and 2, the two faces that share it move the
-- given relation along the same path.
--
-- At this edge the base and the second apex face read the same relation,
-- from c or U to T′, by separate definitions.
--
-- For chain 1, the base (c, T, T′) reaches the edge (c, T′) as its composite
-- edge (GivenTriangles.Step03's e₃c), and the face {0,1,3} reaches it as an
-- edge of the chain (GivenTriangles.Step02's e·cT′).  Then:
--
--   hR13c, hC13c   RelPt and CloPt (ContextWedges.Step23.EPt) between the
--                  two edge data, by their shared case split (refl where
--                  there is a letter, ⊥-elim elsewhere);
--   Q13c           e₃c E1·123 ≡ e·cT′, by EPt.ePathPt;
--   hR13U, hC13U, Q13U   the same at chain 2 (T_U against UT′):
--                  e₃U E2·123 ≡ e·UT′.
------------------------------------------------------------------------

module Cayley.Comparison.Cube.ContextWedges.Step24 where

open import Cayley.Foundations.Prelude
open import Cayley.Instances.SemiSimplicialTypes using (_<_ ; fzero ; fsuc ; Δ₊)
open import Cayley.Comparison.CayleySide.TruncatedData using (Ob)
open import Cayley.Correctness.Translation.Words using () renaming (ℕᵉ to ℕʷ)
import Cayley.Comparison.CayleySide.TruncatedTypes as SL
import Cayley.Recursion.Step as RCo
import Cayley.Comparison.Assembly.ConePeeling as ConePeeling
import Cayley.Comparison.Assembly.ConeGraphs as ConeGraphs
open import Cayley.Comparison.Assembly.PeelingInstance using (module Models)
import Cayley.Comparison.Cube.GivenTriangles.Step03 as CC2
import Cayley.Comparison.Cube.GivenTriangles.Step02 as EM
open import Cayley.Comparison.Cube.ContextWedges.Step23 using (module EPt)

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
      -- Chain 1: the edge {1,3}.

      hR13c : EPt.RelPt (EM.Sp.AtD.AtL.Hc k n hn' X' F' φ' t p w θ nIc nIU nIT) (EM.Sp.AtD.AtL.HT' k n hn' X' F' φ' t p w θ nIc nIU nIT) (EM.Sp.AtD.AtL.mc k n hn' X' F' φ' t p w θ nIc nIU nIT) (EM.Sp.AtD.AtL.mT' k n hn' X' F' φ' t p w θ nIc nIU nIT) (EM.Sp.AtD.AtL.ιcT' k n hn' X' F' φ' t p w θ nIc nIU nIT) {(EM.Sp.AtD.AtL.gS·cT′ k n hn' X' F' φ' t p w θ nIc nIU nIT)} {(EM.Sp.AtD.AtL.pS·cT′ k n hn' X' F' φ' t p w θ nIc nIU nIT)} (CC2.Sp.AtD.AtL.R₃c k n hn' X' F' φ' t p w θ nIc nIU nIT (CC2.Sp.AtD.AtL.E1·123 k n hn' X' F' φ' t p w θ nIc nIU nIT)) (EM.Sp.AtD.AtL.R·cT′ k n hn' X' F' φ' t p w θ nIc nIU nIT)
      hR13c (fzero , w₁)  (fzero , w₂)  u u' = ⊥-elim (nIc fzero (fst u))
      hR13c (fzero , w₁)  (fsuc b , w₂) u u' = refl
      hR13c (fsuc a , w₁) (fzero , w₂)  u u' = ⊥-elim (nIc (fsuc a) (fst u))
      hR13c (fsuc a , w₁) (fsuc b , w₂) u u' = refl

      hC13c : EPt.CloPt (EM.Sp.AtD.AtL.Hc k n hn' X' F' φ' t p w θ nIc nIU nIT) (EM.Sp.AtD.AtL.HT' k n hn' X' F' φ' t p w θ nIc nIU nIT) (EM.Sp.AtD.AtL.mc k n hn' X' F' φ' t p w θ nIc nIU nIT) (EM.Sp.AtD.AtL.mT' k n hn' X' F' φ' t p w θ nIc nIU nIT) (EM.Sp.AtD.AtL.ιcT' k n hn' X' F' φ' t p w θ nIc nIU nIT) (EM.Sp.AtD.AtL.gS·cT′ k n hn' X' F' φ' t p w θ nIc nIU nIT) (EM.Sp.AtD.AtL.gSm·cT′ k n hn' X' F' φ' t p w θ nIc nIU nIT) (EM.Sp.AtD.AtL.pS·cT′ k n hn' X' F' φ' t p w θ nIc nIU nIT) (EM.Sp.AtD.AtL.pSm·cT′ k n hn' X' F' φ' t p w θ nIc nIU nIT) (CC2.Sp.AtD.AtL.R₃c k n hn' X' F' φ' t p w θ nIc nIU nIT (CC2.Sp.AtD.AtL.E1·123 k n hn' X' F' φ' t p w θ nIc nIU nIT)) (EM.Sp.AtD.AtL.R·cT′ k n hn' X' F' φ' t p w θ nIc nIU nIT) hR13c (CC2.Sp.AtD.AtL.C₃c k n hn' X' F' φ' t p w θ nIc nIU nIT (CC2.Sp.AtD.AtL.E1·123 k n hn' X' F' φ' t p w θ nIc nIU nIT)) (EM.Sp.AtD.AtL.C·cT′ k n hn' X' F' φ' t p w θ nIc nIU nIT)
      hC13c a b (fzero , w₃) {g'} s₁ s₂ = ⊥-elim (nIc (fst b) (fst g'))
      hC13c a (fzero , w₂) (fsuc c , w₃) {f' = f'} s₁ s₂ = ⊥-elim (nIc (fst a) (fst f'))
      hC13c (fzero , w₁)  (fsuc b , w₂) (fsuc c , w₃) refl refl = refl
      hC13c (fsuc a , w₁) (fsuc b , w₂) (fsuc c , w₃) refl refl = refl

      Q13c : (CC2.Sp.AtD.AtL.e₃c k n hn' X' F' φ' t p w θ nIc nIU nIT (CC2.Sp.AtD.AtL.E1·123 k n hn' X' F' φ' t p w θ nIc nIU nIT)) ≡ (EM.Sp.AtD.AtL.e·cT′ k n hn' X' F' φ' t p w θ nIc nIU nIT)
      Q13c = EPt.ePathPt (EM.Sp.AtD.AtL.Hc k n hn' X' F' φ' t p w θ nIc nIU nIT) (EM.Sp.AtD.AtL.HT' k n hn' X' F' φ' t p w θ nIc nIU nIT) (EM.Sp.AtD.AtL.mc k n hn' X' F' φ' t p w θ nIc nIU nIT) (EM.Sp.AtD.AtL.mT' k n hn' X' F' φ' t p w θ nIc nIU nIT) (EM.Sp.AtD.AtL.ιcT' k n hn' X' F' φ' t p w θ nIc nIU nIT) (EM.Sp.AtD.AtL.gS·cT′ k n hn' X' F' φ' t p w θ nIc nIU nIT) (EM.Sp.AtD.AtL.gSm·cT′ k n hn' X' F' φ' t p w θ nIc nIU nIT) (EM.Sp.AtD.AtL.pS·cT′ k n hn' X' F' φ' t p w θ nIc nIU nIT) (EM.Sp.AtD.AtL.pSm·cT′ k n hn' X' F' φ' t p w θ nIc nIU nIT) (CC2.Sp.AtD.AtL.R₃c k n hn' X' F' φ' t p w θ nIc nIU nIT (CC2.Sp.AtD.AtL.E1·123 k n hn' X' F' φ' t p w θ nIc nIU nIT)) (CC2.Sp.AtD.AtL.C₃c k n hn' X' F' φ' t p w θ nIc nIU nIT (CC2.Sp.AtD.AtL.E1·123 k n hn' X' F' φ' t p w θ nIc nIU nIT)) (EM.Sp.AtD.AtL.R·cT′ k n hn' X' F' φ' t p w θ nIc nIU nIT) (EM.Sp.AtD.AtL.C·cT′ k n hn' X' F' φ' t p w θ nIc nIU nIT) hR13c hC13c

      ----------------------------------------------------------------
      -- Chain 2: the edge {1,3}.

      hR13U : EPt.RelPt (EM.Sp.AtD.AtL.HU k n hn' X' F' φ' t p w θ nIc nIU nIT) (EM.Sp.AtD.AtL.HT' k n hn' X' F' φ' t p w θ nIc nIU nIT) (EM.Sp.AtD.AtL.mU k n hn' X' F' φ' t p w θ nIc nIU nIT) (EM.Sp.AtD.AtL.mT' k n hn' X' F' φ' t p w θ nIc nIU nIT) (EM.Sp.AtD.AtL.ιUT' k n hn' X' F' φ' t p w θ nIc nIU nIT) {(EM.Sp.AtD.AtL.gS·UT′ k n hn' X' F' φ' t p w θ nIc nIU nIT)} {(EM.Sp.AtD.AtL.pS·UT′ k n hn' X' F' φ' t p w θ nIc nIU nIT)} (CC2.Sp.AtD.AtL.R₃U k n hn' X' F' φ' t p w θ nIc nIU nIT (CC2.Sp.AtD.AtL.E2·123 k n hn' X' F' φ' t p w θ nIc nIU nIT)) (EM.Sp.AtD.AtL.R·UT′ k n hn' X' F' φ' t p w θ nIc nIU nIT)
      hR13U (fzero , w₁)  (fzero , w₂)  u u' = ⊥-elim (nIU fzero (fst u))
      hR13U (fzero , w₁)  (fsuc b , w₂) u u' = refl
      hR13U (fsuc a , w₁) (fzero , w₂)  u u' = ⊥-elim (nIU (fsuc a) (fst u))
      hR13U (fsuc a , w₁) (fsuc b , w₂) u u' = refl

      hC13U : EPt.CloPt (EM.Sp.AtD.AtL.HU k n hn' X' F' φ' t p w θ nIc nIU nIT) (EM.Sp.AtD.AtL.HT' k n hn' X' F' φ' t p w θ nIc nIU nIT) (EM.Sp.AtD.AtL.mU k n hn' X' F' φ' t p w θ nIc nIU nIT) (EM.Sp.AtD.AtL.mT' k n hn' X' F' φ' t p w θ nIc nIU nIT) (EM.Sp.AtD.AtL.ιUT' k n hn' X' F' φ' t p w θ nIc nIU nIT) (EM.Sp.AtD.AtL.gS·UT′ k n hn' X' F' φ' t p w θ nIc nIU nIT) (EM.Sp.AtD.AtL.gSm·UT′ k n hn' X' F' φ' t p w θ nIc nIU nIT) (EM.Sp.AtD.AtL.pS·UT′ k n hn' X' F' φ' t p w θ nIc nIU nIT) (EM.Sp.AtD.AtL.pSm·UT′ k n hn' X' F' φ' t p w θ nIc nIU nIT) (CC2.Sp.AtD.AtL.R₃U k n hn' X' F' φ' t p w θ nIc nIU nIT (CC2.Sp.AtD.AtL.E2·123 k n hn' X' F' φ' t p w θ nIc nIU nIT)) (EM.Sp.AtD.AtL.R·UT′ k n hn' X' F' φ' t p w θ nIc nIU nIT) hR13U (CC2.Sp.AtD.AtL.C₃U k n hn' X' F' φ' t p w θ nIc nIU nIT (CC2.Sp.AtD.AtL.E2·123 k n hn' X' F' φ' t p w θ nIc nIU nIT)) (EM.Sp.AtD.AtL.C·UT′ k n hn' X' F' φ' t p w θ nIc nIU nIT)
      hC13U a b (fzero , w₃) {g'} s₁ s₂ = ⊥-elim (nIU (fst b) (fst g'))
      hC13U a (fzero , w₂) (fsuc c , w₃) {f' = f'} s₁ s₂ = ⊥-elim (nIU (fst a) (fst f'))
      hC13U (fzero , w₁)  (fsuc b , w₂) (fsuc c , w₃) refl refl = refl
      hC13U (fsuc a , w₁) (fsuc b , w₂) (fsuc c , w₃) refl refl = refl

      Q13U : (CC2.Sp.AtD.AtL.e₃U k n hn' X' F' φ' t p w θ nIc nIU nIT (CC2.Sp.AtD.AtL.E2·123 k n hn' X' F' φ' t p w θ nIc nIU nIT)) ≡ (EM.Sp.AtD.AtL.e·UT′ k n hn' X' F' φ' t p w θ nIc nIU nIT)
      Q13U = EPt.ePathPt (EM.Sp.AtD.AtL.HU k n hn' X' F' φ' t p w θ nIc nIU nIT) (EM.Sp.AtD.AtL.HT' k n hn' X' F' φ' t p w θ nIc nIU nIT) (EM.Sp.AtD.AtL.mU k n hn' X' F' φ' t p w θ nIc nIU nIT) (EM.Sp.AtD.AtL.mT' k n hn' X' F' φ' t p w θ nIc nIU nIT) (EM.Sp.AtD.AtL.ιUT' k n hn' X' F' φ' t p w θ nIc nIU nIT) (EM.Sp.AtD.AtL.gS·UT′ k n hn' X' F' φ' t p w θ nIc nIU nIT) (EM.Sp.AtD.AtL.gSm·UT′ k n hn' X' F' φ' t p w θ nIc nIU nIT) (EM.Sp.AtD.AtL.pS·UT′ k n hn' X' F' φ' t p w θ nIc nIU nIT) (EM.Sp.AtD.AtL.pSm·UT′ k n hn' X' F' φ' t p w θ nIc nIU nIT) (CC2.Sp.AtD.AtL.R₃U k n hn' X' F' φ' t p w θ nIc nIU nIT (CC2.Sp.AtD.AtL.E2·123 k n hn' X' F' φ' t p w θ nIc nIU nIT)) (CC2.Sp.AtD.AtL.C₃U k n hn' X' F' φ' t p w θ nIc nIU nIT (CC2.Sp.AtD.AtL.E2·123 k n hn' X' F' φ' t p w θ nIc nIU nIT)) (EM.Sp.AtD.AtL.R·UT′ k n hn' X' F' φ' t p w θ nIc nIU nIT) (EM.Sp.AtD.AtL.C·UT′ k n hn' X' F' φ' t p w θ nIc nIU nIT) hR13U hC13U
