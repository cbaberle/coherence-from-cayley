{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- The state of Tower.State at every face θ at once, with its step.
--
-- The two levels of data in the tower are related at all faces together,
-- since the top part of the big cone is a product over the faces.
--
--   InvAll Γ …  Π θ of Tower.State's Inv at θ, abstract (inA, outA): as
--               TopParts.Invariant's InvAll, so that two of them compare by
--               their arguments, without unfolding Inv;
--   outA-inA    the round trip, pointwise, by refl inside the block;
--   inv0All     at the empty context;
--   nOf         N_θ's context relation at θ;
--   stepAll     one cell type up at every face: Tower.State.StepAt.step at
--               θ, with the Top2 leaves and the face transfers P1, P2 given
--               at every face; its N_θ is (nOf I θ, …) on the nose.
--
-- The proof that nothing maps into the top object is a function nI of
-- the top simplex, read at x_θ := fst (w θ) at each face, so that the
-- final instance can pass the (R1) towers' own proofs (bound in
-- RestParts.Main.r1N's where block, hence depending on x_θ's cone).
------------------------------------------------------------------------

module Cayley.Comparison.Cube.Tower.StateAllFaces where

open import Cayley.Foundations.Prelude
open import Cayley.Instances.SemiSimplicialTypes using (_<_ ; fzero ; Δ₊)
open import Cayley.Comparison.CayleySide.TruncatedData using (Ob)
open import Cayley.Correctness.Syntax.Base using (module Syntax)
open Syntax
open import Cayley.Correctness.Translation.Words using (ℕᵉ ; _▷W_ ; ΠW)
open import Cayley.Correctness.Translation.CellShapes using (Tw)
import Cayley.Comparison.CayleySide.TruncatedTypes as SL
import Cayley.Recursion.Step as RCo
import Cayley.Comparison.Assembly.ConePeeling as ConePeeling
import Cayley.Comparison.Assembly.ConeGraphs as ConeGraphs
import Cayley.Comparison.Cube.Agreement.Main as Ag
import Cayley.Comparison.Cube.Tower.State as S

module Sp (k : ℕᵉ) where

  open ConePeeling k using (M)

  module AtD (n : ℕ) (hn' : suc M < n) (X' : Ob (suc M) → Set)
    (F' : (a b : Ob (suc M)) → SL.Δ≤ (suc M) a b → RCo.Fam (Ob (suc M)) (λ a _ → X' a) a b)
    (φ' : (a b c : Ob (suc M)) (g : SL.Δ≤ (suc M) b c) (f : SL.Δ≤ (suc M) a b)
        → F' a c (SL.Δ≤-comp (suc M) a b c g f)
        ≡ RCo.famcomp (Ob (suc M)) (λ a _ → X' a) a b c (F' b c g) (F' a b f)) where

    module AtW (t : ConePeeling.AtData.Sm.Ftop k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ'))
               (p : ConePeeling.AtData.Sm.φtop k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t)
               (w : (θ : Δ₊ (suc M) n) → Σ (X' fzero) (ConePeeling.AtData.Qθ k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') θ t))
               (nIc : (a : Ob (suc M)) → ConeGraphs.Gr M n a fzero → ⊥)
               (nI : X' fzero → (a : Ob (suc M)) → ConeGraphs.Gr M (suc M) a fzero → ⊥)
               (nIT : (a : Ob (suc (suc M))) → ConeGraphs.Gr (suc M) n a fzero → ⊥) where

      Θ : Set
      Θ = Δ₊ (suc M) n

      ----------------------------------------------------------------
      -- Tower.State's names at a face.

      C₂ C₃ Cc CU CL : Θ → Con → Set
      C₂ θ = S.Sp.AtD.AtL.C₂ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT
      C₃ θ = S.Sp.AtD.AtL.C₃ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT
      Cc θ = S.Sp.AtD.AtL.Cc k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT
      CU θ = S.Sp.AtD.AtL.CU k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT
      CL θ = S.Sp.AtD.AtL.CL k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT

      Ec2 : (θ : Θ) (Γ : Con) → Cc θ Γ → C₂ θ Γ → Set
      Ec2 θ = S.Sp.AtD.AtL.Ec2 k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT

      Ec3 : (θ : Θ) (Γ : Con) → Cc θ Γ → C₃ θ Γ → Set
      Ec3 θ = S.Sp.AtD.AtL.Ec3 k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT

      EU2 : (θ : Θ) (Γ : Con) → CU θ Γ → C₂ θ Γ → Set
      EU2 θ = S.Sp.AtD.AtL.EU2 k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT

      EU3 : (θ : Θ) (Γ : Con) → CU θ Γ → C₃ θ Γ → Set
      EU3 θ = S.Sp.AtD.AtL.EU3 k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT

      EL2 : (θ : Θ) (Γ : Con) → CL θ Γ → C₂ θ Γ → Set
      EL2 θ = S.Sp.AtD.AtL.EL2 k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT

      EL3 : (θ : Θ) (Γ : Con) → CL θ Γ → C₃ θ Γ → Set
      EL3 θ = S.Sp.AtD.AtL.EL3 k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT

      ----------------------------------------------------------------
      -- The state at every face.

      abstract
        InvAll : (Γ : Con) (γ₂ : (θ : Θ) → C₂ θ Γ) (γ₃ : (θ : Θ) → C₃ θ Γ) (γc : (θ : Θ) → Cc θ Γ)
                 (γU : (θ : Θ) → CU θ Γ) (γL : (θ : Θ) → CL θ Γ)
                 (γc2 : (θ : Θ) → Ec2 θ Γ (γc θ) (γ₂ θ)) (γc3 : (θ : Θ) → Ec3 θ Γ (γc θ) (γ₃ θ))
                 (γU2 : (θ : Θ) → EU2 θ Γ (γU θ) (γ₂ θ)) (γU3 : (θ : Θ) → EU3 θ Γ (γU θ) (γ₃ θ))
                 (γL2 : (θ : Θ) → EL2 θ Γ (γL θ) (γ₂ θ)) (γL3 : (θ : Θ) → EL3 θ Γ (γL θ) (γ₃ θ)) → Set
        InvAll Γ γ₂ γ₃ γc γU γL γc2 γc3 γU2 γU3 γL2 γL3 =
          (θ : Θ) → S.Sp.AtD.AtL.Inv k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT Γ (γ₂ θ) (γ₃ θ) (γc θ) (γU θ) (γL θ) (γc2 θ) (γc3 θ) (γU2 θ) (γU3 θ) (γL2 θ) (γL3 θ)

        inA : {Γ : Con} {γ₂ : (θ : Θ) → C₂ θ Γ} {γ₃ : (θ : Θ) → C₃ θ Γ} {γc : (θ : Θ) → Cc θ Γ}
              {γU : (θ : Θ) → CU θ Γ} {γL : (θ : Θ) → CL θ Γ}
              {γc2 : (θ : Θ) → Ec2 θ Γ (γc θ) (γ₂ θ)} {γc3 : (θ : Θ) → Ec3 θ Γ (γc θ) (γ₃ θ)}
              {γU2 : (θ : Θ) → EU2 θ Γ (γU θ) (γ₂ θ)} {γU3 : (θ : Θ) → EU3 θ Γ (γU θ) (γ₃ θ)}
              {γL2 : (θ : Θ) → EL2 θ Γ (γL θ) (γ₂ θ)} {γL3 : (θ : Θ) → EL3 θ Γ (γL θ) (γ₃ θ)}
            → ((θ : Θ) → S.Sp.AtD.AtL.Inv k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT Γ (γ₂ θ) (γ₃ θ) (γc θ) (γU θ) (γL θ) (γc2 θ) (γc3 θ) (γU2 θ) (γU3 θ) (γL2 θ) (γL3 θ))
            → InvAll Γ γ₂ γ₃ γc γU γL γc2 γc3 γU2 γU3 γL2 γL3
        inA f = f

        outA : {Γ : Con} {γ₂ : (θ : Θ) → C₂ θ Γ} {γ₃ : (θ : Θ) → C₃ θ Γ} {γc : (θ : Θ) → Cc θ Γ}
               {γU : (θ : Θ) → CU θ Γ} {γL : (θ : Θ) → CL θ Γ}
               {γc2 : (θ : Θ) → Ec2 θ Γ (γc θ) (γ₂ θ)} {γc3 : (θ : Θ) → Ec3 θ Γ (γc θ) (γ₃ θ)}
               {γU2 : (θ : Θ) → EU2 θ Γ (γU θ) (γ₂ θ)} {γU3 : (θ : Θ) → EU3 θ Γ (γU θ) (γ₃ θ)}
               {γL2 : (θ : Θ) → EL2 θ Γ (γL θ) (γ₂ θ)} {γL3 : (θ : Θ) → EL3 θ Γ (γL θ) (γ₃ θ)}
             → InvAll Γ γ₂ γ₃ γc γU γL γc2 γc3 γU2 γU3 γL2 γL3
             → (θ : Θ) → S.Sp.AtD.AtL.Inv k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT Γ (γ₂ θ) (γ₃ θ) (γc θ) (γU θ) (γL θ) (γc2 θ) (γc3 θ) (γU2 θ) (γU3 θ) (γL2 θ) (γL3 θ)
        outA I = I

        outA-inA : {Γ : Con} {γ₂ : (θ : Θ) → C₂ θ Γ} {γ₃ : (θ : Θ) → C₃ θ Γ} {γc : (θ : Θ) → Cc θ Γ}
              {γU : (θ : Θ) → CU θ Γ} {γL : (θ : Θ) → CL θ Γ}
              {γc2 : (θ : Θ) → Ec2 θ Γ (γc θ) (γ₂ θ)} {γc3 : (θ : Θ) → Ec3 θ Γ (γc θ) (γ₃ θ)}
              {γU2 : (θ : Θ) → EU2 θ Γ (γU θ) (γ₂ θ)} {γU3 : (θ : Θ) → EU3 θ Γ (γU θ) (γ₃ θ)}
              {γL2 : (θ : Θ) → EL2 θ Γ (γL θ) (γ₂ θ)} {γL3 : (θ : Θ) → EL3 θ Γ (γL θ) (γ₃ θ)}
                   (f : (θ : Θ) → S.Sp.AtD.AtL.Inv k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT Γ (γ₂ θ) (γ₃ θ) (γc θ) (γU θ) (γL θ) (γc2 θ) (γc3 θ) (γU2 θ) (γU3 θ) (γL2 θ) (γL3 θ))
                   (θ : Θ) → outA {Γ} {γ₂} {γ₃} {γc} {γU} {γL} {γc2} {γc3} {γU2} {γU3} {γL2} {γL3} (inA f) θ ≡ f θ
        outA-inA f θ = refl

      -- N_θ at a face.
      nOf : {Γ : Con} {γ₂ : (θ : Θ) → C₂ θ Γ} {γ₃ : (θ : Θ) → C₃ θ Γ} {γc : (θ : Θ) → Cc θ Γ}
              {γU : (θ : Θ) → CU θ Γ} {γL : (θ : Θ) → CL θ Γ}
              {γc2 : (θ : Θ) → Ec2 θ Γ (γc θ) (γ₂ θ)} {γc3 : (θ : Θ) → Ec3 θ Γ (γc θ) (γ₃ θ)}
              {γU2 : (θ : Θ) → EU2 θ Γ (γU θ) (γ₂ θ)} {γU3 : (θ : Θ) → EU3 θ Γ (γU θ) (γ₃ θ)}
              {γL2 : (θ : Θ) → EL2 θ Γ (γL θ) (γ₂ θ)} {γL3 : (θ : Θ) → EL3 θ Γ (γL θ) (γ₃ θ)}
          → InvAll Γ γ₂ γ₃ γc γU γL γc2 γc3 γU2 γU3 γL2 γL3 → (θ : Θ) → S.Sp.AtD.AtL.NAt k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT Γ (γ₂ θ) (γ₃ θ)
      nOf I θ = fst (outA I θ)

      inv0All : InvAll ε (λ θ → tt) (λ θ → tt) (λ θ → tt) (λ θ → tt) (λ θ → tt)
                         (λ θ → tt) (λ θ → tt) (λ θ → tt) (λ θ → tt) (λ θ → tt) (λ θ → tt)
      inv0All = inA (λ θ → S.Sp.AtD.AtL.inv0 k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT)

      ----------------------------------------------------------------
      -- One cell type up, at every face.

      module StepAll (j : ℕᵉ) {Γ : Con} (B : Ty (Γ ▷W j)) {r : Obj (Γ ▷W j)} (bt : Tw r B)
        {γ₂ : (θ : Θ) → C₂ θ Γ} {γ₃ : (θ : Θ) → C₃ θ Γ} {γc : (θ : Θ) → Cc θ Γ}
        {γU : (θ : Θ) → CU θ Γ} {γL : (θ : Θ) → CL θ Γ}
        {γc2 : (θ : Θ) → Ec2 θ Γ (γc θ) (γ₂ θ)} {γc3 : (θ : Θ) → Ec3 θ Γ (γc θ) (γ₃ θ)}
        {γU2 : (θ : Θ) → EU2 θ Γ (γU θ) (γ₂ θ)} {γU3 : (θ : Θ) → EU3 θ Γ (γU θ) (γ₃ θ)}
        {γL2 : (θ : Θ) → EL2 θ Γ (γL θ) (γ₂ θ)} {γL3 : (θ : Θ) → EL3 θ Γ (γL θ) (γ₃ θ)}
        (I : InvAll Γ γ₂ γ₃ γc γU γL γc2 γc3 γU2 γU3 γL2 γL3)
        (cT : (θ : Θ) → S.Sp.AtD.AtL.V₂ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT (ΠW j B) (γ₂ θ)) (cT' : (θ : Θ) → S.Sp.AtD.AtL.V₃ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT (ΠW j B) (γ₃ θ))
        (cc : (θ : Θ) → S.Sp.AtD.AtL.Vc k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT (ΠW j B) (γc θ)) (cU : (θ : Θ) → S.Sp.AtD.AtL.VU k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT (ΠW j B) (γU θ))
        (cL : (θ : Θ) → S.Sp.AtD.AtL.VL k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT (ΠW j B) (γL θ))
        (δc2 : (θ : Θ) → Ec2 θ (Γ ▷ ΠW j B) (γc θ , cc θ) (γ₂ θ , cT θ))
        (δc3 : (θ : Θ) → Ec3 θ (Γ ▷ ΠW j B) (γc θ , cc θ) (γ₃ θ , cT' θ))
        (δU2 : (θ : Θ) → EU2 θ (Γ ▷ ΠW j B) (γU θ , cU θ) (γ₂ θ , cT θ))
        (δU3 : (θ : Θ) → EU3 θ (Γ ▷ ΠW j B) (γU θ , cU θ) (γ₃ θ , cT' θ))
        (δL2 : (θ : Θ) → EL2 θ (Γ ▷ ΠW j B) (γL θ , cL θ) (γ₂ θ , cT θ))
        (δL3 : (θ : Θ) → EL3 θ (Γ ▷ ΠW j B) (γL θ , cL θ) (γ₃ θ , cT' θ))
        (pc2 : (θ : Θ) → γc2 θ ≡ fst (δc2 θ)) (pc3 : (θ : Θ) → γc3 θ ≡ fst (δc3 θ))
        (pU2 : (θ : Θ) → γU2 θ ≡ fst (δU2 θ)) (pU3 : (θ : Θ) → γU3 θ ≡ fst (δU3 θ))
        (pL2 : (θ : Θ) → γL2 θ ≡ fst (δL2 θ)) (pL3 : (θ : Θ) → γL3 θ ≡ fst (δL3 θ)) where

        -- StepAt's types at θ.
        Top2T P1T P2T : Θ → Set
        Top2T θ = S.Sp.AtD.AtL.StepAt.Top2T k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT j B bt (outA I θ) (cT θ) (cT' θ) (cc θ) (cU θ) (cL θ)
                    (δc2 θ) (δc3 θ) (δU2 θ) (δU3 θ) (δL2 θ) (δL3 θ) (pc2 θ) (pc3 θ) (pU2 θ) (pU3 θ) (pL2 θ) (pL3 θ)
        P1T θ = S.Sp.AtD.AtL.StepAt.P1T k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT j B bt (outA I θ) (cT θ) (cT' θ) (cc θ) (cU θ) (cL θ)
                    (δc2 θ) (δc3 θ) (δU2 θ) (δU3 θ) (δL2 θ) (δL3 θ) (pc2 θ) (pc3 θ) (pU2 θ) (pU3 θ) (pL2 θ) (pL3 θ)
        P2T θ = S.Sp.AtD.AtL.StepAt.P2T k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT j B bt (outA I θ) (cT θ) (cT' θ) (cc θ) (cU θ) (cL θ)
                    (δc2 θ) (δc3 θ) (δU2 θ) (δU3 θ) (δL2 θ) (δL3 θ) (pc2 θ) (pc3 θ) (pU2 θ) (pU3 θ) (pL2 θ) (pL3 θ)

        -- The step at each face.
        stepF : ((θ : Θ) → Top2T θ) → ((θ : Θ) → P1T θ) → ((θ : Θ) → P2T θ) → (θ : Θ)
              → S.Sp.AtD.AtL.Inv k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT (Γ ▷ ΠW j B) (γ₂ θ , cT θ) (γ₃ θ , cT' θ) (γc θ , cc θ) (γU θ , cU θ) (γL θ , cL θ)
                  (δc2 θ) (δc3 θ) (δU2 θ) (δU3 θ) (δL2 θ) (δL3 θ)
        stepF top2 P1 P2 θ =
          S.Sp.AtD.AtL.StepAt.step k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT j B bt (outA I θ) (cT θ) (cT' θ) (cc θ) (cU θ) (cL θ)
            (δc2 θ) (δc3 θ) (δU2 θ) (δU3 θ) (δL2 θ) (δL3 θ) (pc2 θ) (pc3 θ) (pU2 θ) (pU3 θ) (pL2 θ) (pL3 θ)
            (top2 θ) (P1 θ) (P2 θ)

        stepAll : ((θ : Θ) → Top2T θ) → ((θ : Θ) → P1T θ) → ((θ : Θ) → P2T θ)
                → InvAll (Γ ▷ ΠW j B) (λ θ → γ₂ θ , cT θ) (λ θ → γ₃ θ , cT' θ) (λ θ → γc θ , cc θ) (λ θ → γU θ , cU θ)
                         (λ θ → γL θ , cL θ) δc2 δc3 δU2 δU3 δL2 δL3
        stepAll top2 P1 P2 = inA (stepF top2 P1 P2)
