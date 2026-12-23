{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- What the induction needs to know about normal forms at the collage: when a
-- point is in normal form, and its two ends.
--
-- At the collage GIG F p of an identity-on-objects F : H → K, with the
-- normal-form composition μ F m m' φ p of ΘInv (Level2.Base), a point γp of
-- the signature context Γₖ k is in normal form over a target point γ₂ and
-- partial relational data u (source points with relational points over γ₂,
-- to the extent that p holds) when NFC k … p γp γ₂ u holds.  NFC is the
-- evidence of NormalForms.Statement at the signature contexts.  The
-- interface needs three things of it:
--
--   * NFC itself, to state that the section of the explicit base at p is
--     the normal form of (γ₂ , λ _ → (γ₁ , γᵣ)) (NFsec in
--     Induction.Interface);
--   * NFC₀: at k = 0 the signature context is ε, and every point is in
--     normal form (the base case);
--   * pr⊤, pr⊥: at the two ends, the collage projections GI-⊤ and GI-⊥,
--     which are strictly functorial out of μ (λ … → refl, as in
--     Level3.Base0), relate a normal-form point to its source point and to
--     its target point.  These are the strict relational data of the ends
--     of the explicit base (Ends in Induction.Interface; Level3.Base0 and
--     Level3.Base2 at levels 1 and 2).
--
-- NFI is polymorphic in the type of objects, so that one proof serves the
-- interface at every type of objects.
------------------------------------------------------------------------

module Cayley.Correctness.NormalForms.Interface where

open import Cayley.Foundations.Prelude
open import Cayley.Collage.Base using (module Graphs)
import Cayley.Recursion.Step as RC
import Cayley.LowLevels.Level1 as L1
import Cayley.LowLevels.Level3.IdentityPrinciple1 as LS
import Cayley.LowLevels.Level3.Base0 as LB
import Cayley.Correctness.Evaluation.ExplicitTower as T
open import Cayley.Correctness.Translation.Levels using (Γₖ)
open import Cayley.Correctness.Translation.Words using (ℕᵉ ; zero)
open import Cayley.Correctness.Syntax.RelationalModel using (module RelModel)

-- Partial relational data over a target point of Γₖ k.
Part : {Ob : Set} (k : ℕᵉ) {H K : Ob → Ob → Set} (F : Graphs.GMap Ob H K)
       (m : RC.Comp Ob H) (m' : RC.Comp Ob K) (φ : L1.isFunctor Ob F m m') (p : hProp)
     → T.Ctx Ob k K m' → Set
Part {Ob} k {H} {K} F m m' φ p γ₂ =
  ⟨ p ⟩ → Σ (T.Ctx Ob k H m) (λ γ₁ → RelModel.⟦_⟧Cᴿ H K m m' F φ (Γₖ k) γ₁ γ₂)

record NFI : SSet₁ where
  field
    NFC : {Ob : Set} (k : ℕᵉ) {H K : Ob → Ob → Set} (F : Graphs.GMap Ob H K)
          (m : RC.Comp Ob H) (m' : RC.Comp Ob K) (φ : L1.isFunctor Ob F m m') (p : hProp)
        → T.Ctx Ob k (Graphs.GIG Ob F p) (T.μ Ob F m m' φ p)
        → (γ₂ : T.Ctx Ob k K m') → Part k F m m' φ p γ₂ → Set

    NFC₀ : {Ob : Set} {H K : Ob → Ob → Set} (F : Graphs.GMap Ob H K)
           (m : RC.Comp Ob H) (m' : RC.Comp Ob K) (φ : L1.isFunctor Ob F m m') (p : hProp)
           (u : Part zero F m m' φ p tt)
         → NFC zero F m m' φ p tt tt u

    pr⊤ : {Ob : Set} (k : ℕᵉ) {H K : Ob → Ob → Set} (F : Graphs.GMap Ob H K)
          (m : RC.Comp Ob H) (m' : RC.Comp Ob K) (φ : L1.isFunctor Ob F m m')
          {γp : T.Ctx Ob k (Graphs.GIG Ob F ⊤ₚ) (T.μ Ob F m m' φ ⊤ₚ)} {γ₂ : T.Ctx Ob k K m'}
          {u : Part k F m m' φ ⊤ₚ γ₂}
        → NFC k F m m' φ ⊤ₚ γp γ₂ u
        → RelModel.⟦_⟧Cᴿ (Graphs.GIG Ob F ⊤ₚ) H (T.μ Ob F m m' φ ⊤ₚ) m (LS.fE Ob (LB.Eᵀ Ob F))
                         (λ a b c g f → refl) (Γₖ k) γp (fst (u tt))

    pr⊥ : {Ob : Set} (k : ℕᵉ) {H K : Ob → Ob → Set} (F : Graphs.GMap Ob H K)
          (m : RC.Comp Ob H) (m' : RC.Comp Ob K) (φ : L1.isFunctor Ob F m m')
          {γp : T.Ctx Ob k (Graphs.GIG Ob F ⊥ₚ) (T.μ Ob F m m' φ ⊥ₚ)} {γ₂ : T.Ctx Ob k K m'}
          {u : Part k F m m' φ ⊥ₚ γ₂}
        → NFC k F m m' φ ⊥ₚ γp γ₂ u
        → RelModel.⟦_⟧Cᴿ (Graphs.GIG Ob F ⊥ₚ) K (T.μ Ob F m m' φ ⊥ₚ) m' (LS.fE Ob (LB.Eᴮ Ob F))
                         (λ a b c g f → refl) (Γₖ k) γp γ₂
