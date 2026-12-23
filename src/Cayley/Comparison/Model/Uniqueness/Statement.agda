{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- Two uniqueness properties: a value over a face is determined by its first
-- vertex (FC), or by its restriction to the face without that vertex (UC).
--
-- The first vertex of a face comes from the start of the chain, the smallest
-- model; the maps go 0 → … → d.
-- Everything is local to one face σ and one closure γ of the context, so
-- no dimension bound is needed here: a caller uses FCat and UCat at faces
-- of dimension < K, where DSk K is the type of full sections.
--
--   Sec σ γ        T's sections over σ at γ: DSk K Γ T σ γ;
--   ν₀ m, pr₀      the first vertex of an m-face, and restriction to it;
--   δ₀ n, ∂        the base face of an (n+1)-face (its first vertex
--                  omitted), and restriction to it;
--   FCat σ γ       "first-vertex contractible" at σ: pr₀ is an equivalence
--                  (Sec σ γ → the label type at σ's first vertex);
--   UCat σ γ       "apex contractible" at σ (dimension ≥ 1): ∂ is an
--                  equivalence;
--   Emb∂ σ γ       ∂ is an embedding (ap ∂ is an equivalence).
--
-- Also small lemmas used in the following modules: inn (outer to inner
-- equality), coe-equiv, equiv-post (cancelling an outer coercion), none-⊙,
-- and top-⊙ (the empty thinning absorbs, and the full one is a unit).
------------------------------------------------------------------------

module Cayley.Comparison.Model.Uniqueness.Statement where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; _≡ᵉ_ ; reflᵉ ; apᵉ ; _≡ᶠ_ ; reflᶠ ; coeᶠ ; Thᵉ ; done ; keep ; skip ; _⊙ᵉ_)
open import Cayley.Comparison.Model.JOnTuples using (topᵉ)
open import Cayley.Comparison.Model.Contexts

------------------------------------------------------------------------
-- Generic lemmas.

inn : {ℓ : Level} {A : Set ℓ} {x y : A} → x ≡ᶠ y → x ≡ y
inn reflᶠ = refl

coe-equiv : {A B : Set} (p : A ≡ᶠ B) → isEquiv (coeᶠ p)
coe-equiv reflᶠ = qinv→isEquiv (λ x → x) (λ _ → refl) (λ _ → refl)

-- An outer coercion after or before a map does not change equivalence.
equiv-post : {A B C : Set} (p : A ≡ᶠ B) (f : C → A) → isEquiv (λ c → coeᶠ p (f c)) → isEquiv f
equiv-post reflᶠ f e = e

-- The same for embeddings.
isEmb : {A B : Set} → (A → B) → Set
isEmb {A} f = (x x' : A) → isEquiv (ap f {x} {x'})

------------------------------------------------------------------------
-- Faces.

none : (n : ℕᵉ) → Thᵉ zero n
none zero    = done
none (suc n) = skip (none n)

-- The first vertex of an m-face.
ν₀ : (m : ℕᵉ) → Thᵉ (suc zero) (suc m)
ν₀ m = keep (none m)

-- The base face of an (n+1)-face: its first vertex omitted.
δ₀ : (n : ℕᵉ) → Thᵉ (suc n) (suc (suc n))
δ₀ n = skip (topᵉ (suc n))

none-⊙ : {m n : ℕᵉ} (s : Thᵉ m n) → s ⊙ᵉ none m ≡ᵉ none n
none-⊙ done     = reflᵉ
none-⊙ (keep s) = apᵉ skip (none-⊙ s)
none-⊙ (skip s) = apᵉ skip (none-⊙ s)

top-⊙ : {m n : ℕᵉ} (s : Thᵉ m n) → topᵉ n ⊙ᵉ s ≡ᵉ s
top-⊙ done     = reflᵉ
top-⊙ (keep s) = apᵉ keep (top-⊙ s)
top-⊙ (skip s) = apᵉ skip (top-⊙ s)

------------------------------------------------------------------------
-- Sections over a face, restriction, FC and UC.

module _ (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw k d) (T : DTw k Γ) where

  Sec : {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) → CS k Γ σ → Set
  Sec σ γ = DSk k Γ T σ γ

  pr₀ : {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (γ : CS k Γ σ) → Sec σ γ → Sec (σ ⊙ᵉ ν₀ m) (res k Γ σ (ν₀ m) γ)
  pr₀ {m} σ γ = dres k Γ T σ (ν₀ m) γ

  ∂ : {n : ℕᵉ} (σ : Thᵉ (suc (suc n)) (suc d)) (γ : CS k Γ σ) → Sec σ γ → Sec (σ ⊙ᵉ δ₀ n) (res k Γ σ (δ₀ n) γ)
  ∂ {n} σ γ = dres k Γ T σ (δ₀ n) γ

  FCat : {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) → CS k Γ σ → Set
  FCat σ γ = isEquiv (pr₀ σ γ)

  UCat : {n : ℕᵉ} (σ : Thᵉ (suc (suc n)) (suc d)) → CS k Γ σ → Set
  UCat σ γ = isEquiv (∂ σ γ)

  Emb∂ : {n : ℕᵉ} (σ : Thᵉ (suc (suc n)) (suc d)) → CS k Γ σ → Set
  Emb∂ σ γ = isEmb (∂ σ γ)
