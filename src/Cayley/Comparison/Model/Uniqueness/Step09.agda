{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- If values over a face are determined by the face without its first vertex,
-- then restriction to that face is an embedding.
--
-- Identity types use this: UC for an identity type needs the embedding
-- property for the type below.
--
--   UC→Emb∂   UC at (σ, γ) gives Emb∂ at (σ, γ).
------------------------------------------------------------------------

module Cayley.Comparison.Model.Uniqueness.Step09 where

open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; suc ; Thᵉ)
open import Cayley.Comparison.Model.Contexts
open import Cayley.Comparison.Model.Uniqueness.Statement
open import Cayley.Comparison.Model.Uniqueness.Step02 using (equiv→emb)

------------------------------------------------------------------------
-- UC gives Emb∂.

UC→Emb∂ : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw k d) (T : DTw k Γ) {n : ℕᵉ} (σ : Thᵉ (suc (suc n)) (suc d)) (γ : CS k Γ σ)
        → UCat k Γ T σ γ → Emb∂ k Γ T σ γ
UC→Emb∂ k Γ T σ γ = equiv→emb (∂ k Γ T σ γ)
