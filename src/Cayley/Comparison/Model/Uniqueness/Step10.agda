{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- Conversion of types preserves UC, the property that a value over a face is
-- determined by its restriction to the face without the first vertex.
--
-- The same holds for the property that this restriction is an embedding.
--
--   cvS-equiv   the action cvS (cv-sym e) of a reversed conversion on
--               sections over any face is an equivalence.  isEquiv's two
--               halves need no new law: cvS e is a left inverse
--               (cvS-sym e), and cvS (cv-sym (cv-sym e)) a right inverse
--               (cvS-sym (cv-sym e));
--   UC-cv, Emb-cv
--               UCat and Emb∂ of A at (σ, γ) give the same of B,
--               for e : Cv k Γ A B.  cvS-nat (cv-sym e) at the face
--               (δ₀ or ν₀) is the commuting square of
--               Model.Uniqueness.Step02.transfer / transferE, with cvS
--               (cv-sym e) on both sides.
------------------------------------------------------------------------

module Cayley.Comparison.Model.Uniqueness.Step10 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; suc ; Thᵉ ; _⊙ᵉ_)
open import Cayley.Comparison.Model.Contexts
open import Cayley.Comparison.Model.Conversions.Base using (Cv ; cvS ; cvS-nat ; cv-sym ; cvS-sym)
open import Cayley.Comparison.Model.Uniqueness.Statement
open import Cayley.Comparison.Model.Uniqueness.Step02 using (transfer ; transferE)

------------------------------------------------------------------------
-- The action of a reversed conversion is an equivalence.

cvS-equiv : (k : ℕᵉ) {d : ℕᵉ} {Γ : CTw k d} {A B : DTw k Γ} (e : Cv k Γ A B) {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d))
            (s : CS k Γ σ) → isEquiv (cvS k (cv-sym k e) σ s)
cvS-equiv k e σ s =
    (cvS k e σ s , λ q → inn (cvS-sym k e σ s q))
  , (cvS k (cv-sym k (cv-sym k e)) σ s , λ q → inn (cvS-sym k (cv-sym k e) σ s q))

------------------------------------------------------------------------
-- Transfer along a conversion, at any face τ of σ.

module AlongCv (k : ℕᵉ) {d : ℕᵉ} {Γ : CTw k d} {A B : DTw k Γ} (e : Cv k Γ A B) {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d))
               (γ : CS k Γ σ) {l : ℕᵉ} (τ : Thᵉ (suc l) (suc m)) where

  e' : Cv k Γ B A
  e' = cv-sym k e

  sq : (x : DSk k Γ B σ γ)
     → cvS k e' (σ ⊙ᵉ τ) (res k Γ σ τ γ) (dres k Γ B σ τ γ x) ≡ dres k Γ A σ τ γ (cvS k e' σ γ x)
  sq x = inn (cvS-nat k e' σ τ γ x)

  eq-cv : isEquiv (dres k Γ A σ τ γ) → isEquiv (dres k Γ B σ τ γ)
  eq-cv = transfer (dres k Γ B σ τ γ) (dres k Γ A σ τ γ) (cvS k e' σ γ) (cvS k e' (σ ⊙ᵉ τ) (res k Γ σ τ γ))
                   (cvS-equiv k e σ γ) (cvS-equiv k e (σ ⊙ᵉ τ) (res k Γ σ τ γ)) sq

  emb-cv : isEmb (dres k Γ A σ τ γ) → isEmb (dres k Γ B σ τ γ)
  emb-cv = transferE (dres k Γ B σ τ γ) (dres k Γ A σ τ γ) (cvS k e' σ γ) (cvS k e' (σ ⊙ᵉ τ) (res k Γ σ τ γ))
                     (cvS-equiv k e σ γ) (cvS-equiv k e (σ ⊙ᵉ τ) (res k Γ σ τ γ)) sq

UC-cv : (k : ℕᵉ) {d : ℕᵉ} {Γ : CTw k d} {A B : DTw k Γ} (e : Cv k Γ A B) {n : ℕᵉ} (σ : Thᵉ (suc (suc n)) (suc d))
        (γ : CS k Γ σ) → UCat k Γ A σ γ → UCat k Γ B σ γ
UC-cv k e {n} σ γ = AlongCv.eq-cv k e σ γ (δ₀ n)

Emb-cv : (k : ℕᵉ) {d : ℕᵉ} {Γ : CTw k d} {A B : DTw k Γ} (e : Cv k Γ A B) {n : ℕᵉ} (σ : Thᵉ (suc (suc n)) (suc d))
         (γ : CS k Γ σ) → Emb∂ k Γ A σ γ → Emb∂ k Γ B σ γ
Emb-cv k e {n} σ γ = AlongCv.emb-cv k e σ γ (δ₀ n)
