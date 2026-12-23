{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- Over a face where values are determined by the first vertex, restriction
-- to the face without it is an embedding, if it is one over the edge {0,1}.
--
-- For any type T over any context, at a face σ of dimension ≥ 1 over γ:
--
--   Faces          restriction along equal faces (reface) and along a
--                  composite (comp, from dres-⊙) differ from the direct
--                  one by an outer coercion: both equivalences;
--   ε₀₁, ν₁        the edge {0,1} of σ and its vertex 1; the edge's own
--                  base face is its vertex 1, so Emb∂ at the edge says
--                  "the letter map μ₀₁ (vertex 0 ↦ vertex 1 on the edge's
--                  sections) is an embedding";
--   edge-equiv     FC at σ and at the edge make restriction to the edge
--                  an equivalence;
--   Emb∂-FC        FC at σ, at the edge and at the base face, and Emb∂ at
--                  the edge, give Emb∂ at σ: ∂ followed by the base face's
--                  (equivalence) vertex projection is restriction to
--                  vertex 1, which is μ₀₁ after the edge equivalence.
------------------------------------------------------------------------

module Cayley.Comparison.Model.Uniqueness.Step07 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; _≡ᵉ_ ; reflᵉ ; apᵉ ; _≡ᶠ_ ; reflᶠ ; Thᵉ ; done ; keep ; skip ;
                               _⊙ᵉ_ ; ⊙ᵉ-assoc)
open import Cayley.Comparison.Model.OuterTransport using (symᵉ ; trᵉ ; trF)
open import Cayley.Comparison.Model.Contexts
open import Cayley.Comparison.Model.Uniqueness.Step01 using (isEquiv-htpy)
open import Cayley.Comparison.Model.Uniqueness.Statement
open import Cayley.Comparison.Model.Uniqueness.Step02

------------------------------------------------------------------------
-- trF along any path is an equivalence.

trF-equiv' : {I : SSet} {S : I → Set} (F : (i : I) → S i → Set) {i j : I} (e : i ≡ᵉ j) {s : S i} {t : S j}
             (p : trᵉ S e s ≡ᶠ t) → isEquiv (trF F e p)
trF-equiv' F reflᵉ reflᶠ = qinv→isEquiv (λ x → x) (λ _ → refl) (λ _ → refl)

------------------------------------------------------------------------
-- Restriction along equal faces and along composites.

module Faces (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw k d) (T : DTw k Γ) {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (s : CS k Γ σ) where

  reface : {l : ℕᵉ} {ρ₁ ρ₂ : Thᵉ (suc l) (suc m)} → ρ₁ ≡ᵉ ρ₂
         → DSk k Γ T (σ ⊙ᵉ ρ₁) (res k Γ σ ρ₁ s) → DSk k Γ T (σ ⊙ᵉ ρ₂) (res k Γ σ ρ₂ s)
  reface reflᵉ y = y

  reface-equiv : {l : ℕᵉ} {ρ₁ ρ₂ : Thᵉ (suc l) (suc m)} (e : ρ₁ ≡ᵉ ρ₂) → isEquiv (reface e)
  reface-equiv reflᵉ = qinv→isEquiv (λ x → x) (λ _ → refl) (λ _ → refl)

  reface-sq : {l : ℕᵉ} {ρ₁ ρ₂ : Thᵉ (suc l) (suc m)} (e : ρ₁ ≡ᵉ ρ₂) (q : DSk k Γ T σ s)
            → reface e (dres k Γ T σ ρ₁ s q) ≡ dres k Γ T σ ρ₂ s q
  reface-sq reflᵉ q = refl

  comp : {l n : ℕᵉ} (τ : Thᵉ (suc l) (suc m)) (υ : Thᵉ (suc n) (suc l))
       → DSk k Γ T (σ ⊙ᵉ (τ ⊙ᵉ υ)) (res k Γ σ (τ ⊙ᵉ υ) s) → DSk k Γ T ((σ ⊙ᵉ τ) ⊙ᵉ υ) (res k Γ (σ ⊙ᵉ τ) υ (res k Γ σ τ s))
  comp τ υ = trF {S = λ i → CS k Γ i} (λ i c → DSk k Γ T i c) (symᵉ (⊙ᵉ-assoc σ τ υ)) (res-⊙ k Γ σ τ υ s)

  comp-equiv : {l n : ℕᵉ} (τ : Thᵉ (suc l) (suc m)) (υ : Thᵉ (suc n) (suc l)) → isEquiv (comp τ υ)
  comp-equiv τ υ = trF-equiv' {S = λ i → CS k Γ i} (λ i c → DSk k Γ T i c) (symᵉ (⊙ᵉ-assoc σ τ υ)) (res-⊙ k Γ σ τ υ s)

  comp-sq : {l n : ℕᵉ} (τ : Thᵉ (suc l) (suc m)) (υ : Thᵉ (suc n) (suc l)) (q : DSk k Γ T σ s)
          → comp τ υ (dres k Γ T σ (τ ⊙ᵉ υ) s q) ≡ dres k Γ T (σ ⊙ᵉ τ) υ (res k Γ σ τ s) (dres k Γ T σ τ s q)
  comp-sq τ υ q = inn (dres-⊙ k Γ T σ τ υ s q)

------------------------------------------------------------------------
-- The edge {0,1} of an (n+1)-face, and its vertex 1.

ε₀₁ : (n : ℕᵉ) → Thᵉ (suc (suc zero)) (suc (suc n))
ε₀₁ n = keep (keep (none n))

ν₁ : (n : ℕᵉ) → Thᵉ (suc zero) (suc (suc n))
ν₁ n = skip (keep (none n))

none-done : (n : ℕᵉ) → none n ⊙ᵉ done ≡ᵉ none n
none-done n = none-⊙ (none n)

-- The three face equations.
e-δν : (n : ℕᵉ) → δ₀ n ⊙ᵉ ν₀ n ≡ᵉ ν₁ n
e-δν n = apᵉ (λ t → skip (keep t)) (top-⊙ (none n))

e-εν₀ : (n : ℕᵉ) → ε₀₁ n ⊙ᵉ ν₀ (suc zero) ≡ᵉ ν₀ (suc n)
e-εν₀ n = apᵉ (λ t → keep (skip t)) (none-done n)

e-εδ : (n : ℕᵉ) → ε₀₁ n ⊙ᵉ δ₀ zero ≡ᵉ ν₁ n
e-εδ n = apᵉ (λ t → skip (keep t)) (none-done n)

------------------------------------------------------------------------
-- Emb∂ from FC and the edge embedding, for any type.

module EmbFC (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw k d) (T : DTw k Γ) {n : ℕᵉ} (σ : Thᵉ (suc (suc n)) (suc d)) (γ : CS k Γ σ) where

  open Faces k Γ T σ γ

  rε = dres k Γ T σ (ε₀₁ n) γ
  γε = res k Γ σ (ε₀₁ n) γ
  γδ = res k Γ σ (δ₀ n) γ

  -- FC at σ and at the edge: restriction to the edge is an equivalence.
  edge-equiv : FCat k Γ T σ γ → FCat k Γ T (σ ⊙ᵉ ε₀₁ n) γε → isEquiv rε
  edge-equiv fσ fε =
    equiv-cancelˡ rε (pr₀ k Γ T (σ ⊙ᵉ ε₀₁ n) γε) fε
      (isEquiv-htpy (λ q → pr₀ k Γ T (σ ⊙ᵉ ε₀₁ n) γε (rε q)) (λ q → comp (ε₀₁ n) (ν₀ (suc zero)) (r₁ q))
                    (λ q → sym (comp-sq (ε₀₁ n) (ν₀ (suc zero)) q))
                    (equiv-∘ r₁ (comp (ε₀₁ n) (ν₀ (suc zero))) r₁-equiv (comp-equiv (ε₀₁ n) (ν₀ (suc zero)))))
    where
      -- restriction to the edge's vertex 0 is σ's vertex projection, re-faced
      r₁ = dres k Γ T σ (ε₀₁ n ⊙ᵉ ν₀ (suc zero)) γ
      r₁-equiv : isEquiv r₁
      r₁-equiv = transfer r₁ (pr₀ k Γ T σ γ) (λ q → q) (reface (e-εν₀ n))
                          (qinv→isEquiv (λ q → q) (λ _ → refl) (λ _ → refl)) (reface-equiv (e-εν₀ n))
                          (reface-sq (e-εν₀ n)) fσ

  -- The main lemma.
  Emb∂-FC : FCat k Γ T σ γ → FCat k Γ T (σ ⊙ᵉ ε₀₁ n) γε → FCat k Γ T (σ ⊙ᵉ δ₀ n) γδ
          → Emb∂ k Γ T (σ ⊙ᵉ ε₀₁ n) γε → Emb∂ k Γ T σ γ
  Emb∂-FC fσ fε fδ mε =
    emb-cancelˡ (∂ k Γ T σ γ) (pr₀ k Γ T (σ ⊙ᵉ δ₀ n) γδ) fδ
      (emb-htpy _ (λ q → bδ (dres k Γ T σ (ν₁ n) γ q)) Hδ
        (emb-∘ (dres k Γ T σ (ν₁ n) γ) bδ
          (emb-htpy _ (λ q → bε (∂ k Γ T (σ ⊙ᵉ ε₀₁ n) γε (rε q))) Hε'
            (emb-∘ (λ q → ∂ k Γ T (σ ⊙ᵉ ε₀₁ n) γε (rε q)) bε
                   (emb-∘ rε (∂ k Γ T (σ ⊙ᵉ ε₀₁ n) γε) (equiv→emb rε (edge-equiv fσ fε)) mε)
                   (equiv→emb bε bε-equiv)))
          (equiv→emb bδ bδ-equiv)))
    where
      -- σ's vertex 1, through the base face.
      bδ : _ → _
      bδ y = comp (δ₀ n) (ν₀ n) (reface (symᵉ (e-δν n)) y)
      bδ-equiv : isEquiv bδ
      bδ-equiv = equiv-∘ (reface (symᵉ (e-δν n))) (comp (δ₀ n) (ν₀ n)) (reface-equiv (symᵉ (e-δν n))) (comp-equiv (δ₀ n) (ν₀ n))
      Hδ : (q : DSk k Γ T σ γ) → pr₀ k Γ T (σ ⊙ᵉ δ₀ n) γδ (∂ k Γ T σ γ q) ≡ bδ (dres k Γ T σ (ν₁ n) γ q)
      Hδ q = sym (comp-sq (δ₀ n) (ν₀ n) q) ∙ ap (comp (δ₀ n) (ν₀ n)) (sym (reface-sq (symᵉ (e-δν n)) q))
      -- σ's vertex 1, through the edge: inverse of the edge's coercions.
      bε : _ → _
      bε y = reface (e-εδ n) (inv (comp (ε₀₁ n) (δ₀ zero) , comp-equiv (ε₀₁ n) (δ₀ zero)) y)
      bε-equiv : isEquiv bε
      bε-equiv = equiv-∘ _ (reface (e-εδ n)) (snd (≃-sym (comp (ε₀₁ n) (δ₀ zero) , comp-equiv (ε₀₁ n) (δ₀ zero))))
                         (reface-equiv (e-εδ n))
      Hε' : (q : DSk k Γ T σ γ) → dres k Γ T σ (ν₁ n) γ q ≡ bε (∂ k Γ T (σ ⊙ᵉ ε₀₁ n) γε (rε q))
      Hε' q = sym (reface-sq (e-εδ n) q)
            ∙ ap (reface (e-εδ n))
                 (sym (inv-η (comp (ε₀₁ n) (δ₀ zero) , comp-equiv (ε₀₁ n) (δ₀ zero)) (dres k Γ T σ (ε₀₁ n ⊙ᵉ δ₀ zero) γ q))
                  ∙ ap (inv (comp (ε₀₁ n) (δ₀ zero) , comp-equiv (ε₀₁ n) (δ₀ zero))) (comp-sq (ε₀₁ n) (δ₀ zero) q))
