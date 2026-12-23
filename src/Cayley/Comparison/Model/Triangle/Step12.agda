{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- The identity types and the arrow type of the ternary relation respect
-- outer equality in all their arguments.
--
--   Rel≅, Tri≅      binary and ternary families at related indices;
--   PO3C            NatTri's PO3 (the triangle label of Id and IdV, in
--                   the model by construction) at related data;
--   homTC           HomT's homT at related arguments (the triangle label
--                   of hom, in the model by construction).
--
-- Every argument is related by ≅ᶠ and matched through hᶠ reflᶠ reflᶠ,
-- families after their equalities.
------------------------------------------------------------------------

module Cayley.Comparison.Model.Triangle.Step12 where

open import Agda.Builtin.Sigma
open import Agda.Builtin.Equality
open import Agda.Primitive
open import Cayley.Comparison.DependentSide.Tower using (_≡ᶠ_ ; reflᶠ)
open import Cayley.Correctness.Syntax.RelationalModel using (PathOver2)
open import Cayley.Comparison.Naturality.Triangles.Generic using (Tri ; PO3)
open import Cayley.Comparison.Naturality.Triangles.Letters using (module HomT)
open import Cayley.Comparison.Model.Nerve.Coercions using (TlmTy)
open import Cayley.Comparison.Model.Triangle.Generic

Rel≅ : {A₁ A₁' A₂ A₂' : Set} → (A₁ → A₂ → Set) → (A₁' → A₂' → Set) → SSet₁
Rel≅ {A₁} {A₁'} {A₂} {A₂'} R R' = (a₁ : A₁) (a₁' : A₁') (a₂ : A₂) (a₂' : A₂') → a₁ ≅ᶠ a₁' → a₂ ≅ᶠ a₂' → R a₁ a₂ ≡ᶠ R' a₁' a₂'

Tri≅ : {A₁ A₁' A₂ A₂' A₃ A₃' : Set} {A₁₂ : A₁ → A₂ → Set} {A₂₃ : A₂ → A₃ → Set} {A₁₃ : A₁ → A₃ → Set}
       {A₁₂' : A₁' → A₂' → Set} {A₂₃' : A₂' → A₃' → Set} {A₁₃' : A₁' → A₃' → Set}
     → Tri A₁₂ A₂₃ A₁₃ → Tri A₁₂' A₂₃' A₁₃' → SSet₁
Tri≅ {A₁} {A₁'} {A₂} {A₂'} {A₃} {A₃'} {A₁₂} {A₂₃} {A₁₃} {A₁₂'} {A₂₃'} {A₁₃'} T T' =
  (a₁ : A₁) (a₁' : A₁') (a₂ : A₂) (a₂' : A₂') (a₃ : A₃) (a₃' : A₃')
  (a₁₂ : A₁₂ a₁ a₂) (a₁₂' : A₁₂' a₁' a₂') (a₂₃ : A₂₃ a₂ a₃) (a₂₃' : A₂₃' a₂' a₃') (a₁₃ : A₁₃ a₁ a₃) (a₁₃' : A₁₃' a₁' a₃')
  → a₁ ≅ᶠ a₁' → a₂ ≅ᶠ a₂' → a₃ ≅ᶠ a₃' → a₁₂ ≅ᶠ a₁₂' → a₂₃ ≅ᶠ a₂₃' → a₁₃ ≅ᶠ a₁₃'
  → T a₁ a₂ a₃ a₁₂ a₂₃ a₁₃ ≡ᶠ T' a₁' a₂' a₃' a₁₂' a₂₃' a₁₃'

private
  rel≡ : {A₁ A₂ : Set} {R R' : A₁ → A₂ → Set} → Rel≅ R R' → R ≡ᶠ R'
  rel≡ Q = funextᶠ (λ a₁ → funextᶠ (λ a₂ → Q a₁ a₁ a₂ a₂ ≅refl ≅refl))

  tri≡ : {A₁ A₂ A₃ : Set} {A₁₂ : A₁ → A₂ → Set} {A₂₃ : A₂ → A₃ → Set} {A₁₃ : A₁ → A₃ → Set}
         {T T' : Tri A₁₂ A₂₃ A₁₃} → Tri≅ T T' → T ≡ᶠ T'
  tri≡ Q = funextᶠ λ a₁ → funextᶠ λ a₂ → funextᶠ λ a₃ → funextᶠ λ a₁₂ → funextᶠ λ a₂₃ → funextᶠ λ a₁₃ →
           Q a₁ a₁ a₂ a₂ a₃ a₃ a₁₂ a₁₂ a₂₃ a₂₃ a₁₃ a₁₃ ≅refl ≅refl ≅refl ≅refl ≅refl ≅refl

  po3 : {A₁ A₂ A₃ : Set} {A₁₂ : A₁ → A₂ → Set} {A₂₃ : A₂ → A₃ → Set} {A₁₃ : A₁ → A₃ → Set}
        {Aᵀ Aᵀ' : Tri A₁₂ A₂₃ A₁₃} → Aᵀ ≡ᶠ Aᵀ'
      → {a₁ b₁ : A₁} {a₂ b₂ : A₂} {a₃ b₃ : A₃} {a₁₂ : A₁₂ a₁ a₂} {b₁₂ : A₁₂ b₁ b₂} {a₂₃ : A₂₃ a₂ a₃} {b₂₃ : A₂₃ b₂ b₃}
        {a₁₃ : A₁₃ a₁ a₃} {b₁₃ : A₁₃ b₁ b₃}
        {p₁ p₁' : a₁ ≡ b₁} {p₂ p₂' : a₂ ≡ b₂} {p₃ p₃' : a₃ ≡ b₃}
        {p₁₂ : PathOver2 A₁₂ p₁ p₂ a₁₂ b₁₂} {p₁₂' : PathOver2 A₁₂ p₁' p₂' a₁₂ b₁₂}
        {p₂₃ : PathOver2 A₂₃ p₂ p₃ a₂₃ b₂₃} {p₂₃' : PathOver2 A₂₃ p₂' p₃' a₂₃ b₂₃}
        {p₁₃ : PathOver2 A₁₃ p₁ p₃ a₁₃ b₁₃} {p₁₃' : PathOver2 A₁₃ p₁' p₃' a₁₃ b₁₃}
        {r : Aᵀ a₁ a₂ a₃ a₁₂ a₂₃ a₁₃} {r' : Aᵀ' a₁ a₂ a₃ a₁₂ a₂₃ a₁₃}
        {s : Aᵀ b₁ b₂ b₃ b₁₂ b₂₃ b₁₃} {s' : Aᵀ' b₁ b₂ b₃ b₁₂ b₂₃ b₁₃}
      → p₁ ≅ᶠ p₁' → p₂ ≅ᶠ p₂' → p₃ ≅ᶠ p₃' → p₁₂ ≅ᶠ p₁₂' → p₂₃ ≅ᶠ p₂₃' → p₁₃ ≅ᶠ p₁₃' → r ≅ᶠ r' → s ≅ᶠ s'
      → PO3 Aᵀ p₁ p₂ p₃ p₁₂ p₂₃ p₁₃ r s ≡ᶠ PO3 Aᵀ' p₁' p₂' p₃' p₁₂' p₂₃' p₁₃' r' s'
  po3 reflᶠ (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ)
      (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) = reflᶠ

-- PO3 at related data.
PO3C : {A₁ A₁' A₂ A₂' A₃ A₃' : Set} → A₁ ≡ᶠ A₁' → A₂ ≡ᶠ A₂' → A₃ ≡ᶠ A₃'
     → {A₁₂ : A₁ → A₂ → Set} {A₂₃ : A₂ → A₃ → Set} {A₁₃ : A₁ → A₃ → Set}
       {A₁₂' : A₁' → A₂' → Set} {A₂₃' : A₂' → A₃' → Set} {A₁₃' : A₁' → A₃' → Set}
     → Rel≅ A₁₂ A₁₂' → Rel≅ A₂₃ A₂₃' → Rel≅ A₁₃ A₁₃'
     → {Aᵀ : Tri A₁₂ A₂₃ A₁₃} {Aᵀ' : Tri A₁₂' A₂₃' A₁₃'} → Tri≅ Aᵀ Aᵀ'
     → {a₁ b₁ : A₁} {a₂ b₂ : A₂} {a₃ b₃ : A₃} {a₁' b₁' : A₁'} {a₂' b₂' : A₂'} {a₃' b₃' : A₃'}
     → a₁ ≅ᶠ a₁' → b₁ ≅ᶠ b₁' → a₂ ≅ᶠ a₂' → b₂ ≅ᶠ b₂' → a₃ ≅ᶠ a₃' → b₃ ≅ᶠ b₃'
     → {a₁₂ : A₁₂ a₁ a₂} {b₁₂ : A₁₂ b₁ b₂} {a₂₃ : A₂₃ a₂ a₃} {b₂₃ : A₂₃ b₂ b₃} {a₁₃ : A₁₃ a₁ a₃} {b₁₃ : A₁₃ b₁ b₃}
       {a₁₂' : A₁₂' a₁' a₂'} {b₁₂' : A₁₂' b₁' b₂'} {a₂₃' : A₂₃' a₂' a₃'} {b₂₃' : A₂₃' b₂' b₃'}
       {a₁₃' : A₁₃' a₁' a₃'} {b₁₃' : A₁₃' b₁' b₃'}
     → a₁₂ ≅ᶠ a₁₂' → b₁₂ ≅ᶠ b₁₂' → a₂₃ ≅ᶠ a₂₃' → b₂₃ ≅ᶠ b₂₃' → a₁₃ ≅ᶠ a₁₃' → b₁₃ ≅ᶠ b₁₃'
     → {p₁ : a₁ ≡ b₁} {p₂ : a₂ ≡ b₂} {p₃ : a₃ ≡ b₃} {p₁' : a₁' ≡ b₁'} {p₂' : a₂' ≡ b₂'} {p₃' : a₃' ≡ b₃'}
       {p₁₂ : PathOver2 A₁₂ p₁ p₂ a₁₂ b₁₂} {p₂₃ : PathOver2 A₂₃ p₂ p₃ a₂₃ b₂₃} {p₁₃ : PathOver2 A₁₃ p₁ p₃ a₁₃ b₁₃}
       {p₁₂' : PathOver2 A₁₂' p₁' p₂' a₁₂' b₁₂'} {p₂₃' : PathOver2 A₂₃' p₂' p₃' a₂₃' b₂₃'} {p₁₃' : PathOver2 A₁₃' p₁' p₃' a₁₃' b₁₃'}
     → p₁ ≅ᶠ p₁' → p₂ ≅ᶠ p₂' → p₃ ≅ᶠ p₃' → p₁₂ ≅ᶠ p₁₂' → p₂₃ ≅ᶠ p₂₃' → p₁₃ ≅ᶠ p₁₃'
     → {r : Aᵀ a₁ a₂ a₃ a₁₂ a₂₃ a₁₃} {s : Aᵀ b₁ b₂ b₃ b₁₂ b₂₃ b₁₃}
       {r' : Aᵀ' a₁' a₂' a₃' a₁₂' a₂₃' a₁₃'} {s' : Aᵀ' b₁' b₂' b₃' b₁₂' b₂₃' b₁₃'}
     → r ≅ᶠ r' → s ≅ᶠ s'
     → PO3 Aᵀ p₁ p₂ p₃ p₁₂ p₂₃ p₁₃ r s ≡ᶠ PO3 Aᵀ' p₁' p₂' p₃' p₁₂' p₂₃' p₁₃' r' s'
PO3C reflᶠ reflᶠ reflᶠ Q₁₂ Q₂₃ Q₁₃ Qᵀ (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ)
     e₁₂ f₁₂ e₂₃ f₂₃ e₁₃ f₁₃ q₁ q₂ q₃ q₁₂ q₂₃ q₁₃ rr ss with rel≡ Q₁₂ | rel≡ Q₂₃ | rel≡ Q₁₃
PO3C reflᶠ reflᶠ reflᶠ Q₁₂ Q₂₃ Q₁₃ Qᵀ (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ)
     (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ)
     q₁ q₂ q₃ q₁₂ q₂₃ q₁₃ rr ss | reflᶠ | reflᶠ | reflᶠ = po3 (tri≡ Qᵀ) q₁ q₂ q₃ q₁₂ q₂₃ q₁₃ rr ss

-- homT at related arguments.
module HomTC {Ob₁ Ob₂ Ob₃ : Set} (ι₁ : Ob₁ → Ob₂) (ι₂ : Ob₂ → Ob₃)
             (H₁ : Ob₁ → Ob₁ → Set) (H₂ : Ob₂ → Ob₂ → Set) (H₃ : Ob₃ → Ob₃ → Set)
             (m₁ : (a b c : Ob₁) → H₁ b c → H₁ a b → H₁ a c) (m₂ : (a b c : Ob₂) → H₂ b c → H₂ a b → H₂ a c)
             (m₃ : (a b c : Ob₃) → H₃ b c → H₃ a b → H₃ a c)
             (S₁ : (a b : Ob₁) → H₁ a b → H₂ (ι₁ a) (ι₁ b) → Set)
             (Sm₁ : (a b c : Ob₁) {g' : H₁ b c} {g : H₂ (ι₁ b) (ι₁ c)} {f' : H₁ a b} {f : H₂ (ι₁ a) (ι₁ b)}
                  → S₁ b c g' g → S₁ a b f' f → S₁ a c (m₁ a b c g' f') (m₂ (ι₁ a) (ι₁ b) (ι₁ c) g f))
             (S₂ : (a b : Ob₂) → H₂ a b → H₃ (ι₂ a) (ι₂ b) → Set)
             (Sm₂ : (a b c : Ob₂) {g' : H₂ b c} {g : H₃ (ι₂ b) (ι₂ c)} {f' : H₂ a b} {f : H₃ (ι₂ a) (ι₂ b)}
                  → S₂ b c g' g → S₂ a b f' f → S₂ a c (m₂ a b c g' f') (m₃ (ι₂ a) (ι₂ b) (ι₂ c) g f))
             (S₁₃ : (a b : Ob₁) → H₁ a b → H₃ (ι₂ (ι₁ a)) (ι₂ (ι₁ b)) → Set)
             (Sm₁₃ : (a b c : Ob₁) {g' : H₁ b c} {g : H₃ (ι₂ (ι₁ b)) (ι₂ (ι₁ c))} {f' : H₁ a b} {f : H₃ (ι₂ (ι₁ a)) (ι₂ (ι₁ b))}
                   → S₁₃ b c g' g → S₁₃ a b f' f → S₁₃ a c (m₁ a b c g' f') (m₃ (ι₂ (ι₁ a)) (ι₂ (ι₁ b)) (ι₂ (ι₁ c)) g f))
             (Tl : (a b : Ob₁) → Tri (S₁ a b) (S₂ (ι₁ a) (ι₁ b)) (S₁₃ a b))
             (Tlm : TlmTy ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl) where

  open HomT ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm using (homT ; TriO ; module N₁₂ ; module N₂₃ ; module N₁₃)

  -- Object points are related by ≡ᶠ (their types are fixed); paths,
  -- object triangles, letters and letter relations by ≅ᶠ.
  homTC : {x₁ x₁' y₁ y₁' : Ob₁} {x₂ x₂' y₂ y₂' : Ob₂} {x₃ x₃' y₃ y₃' : Ob₃}
          → x₁ ≡ᶠ x₁' → x₂ ≡ᶠ x₂' → x₃ ≡ᶠ x₃' → y₁ ≡ᶠ y₁' → y₂ ≡ᶠ y₂' → y₃ ≡ᶠ y₃'
          → {px₁₂ : ι₁ x₁ ≡ x₂} {px₂₃ : ι₂ x₂ ≡ x₃} {px₁₃ : ι₂ (ι₁ x₁) ≡ x₃}
            {px₁₂' : ι₁ x₁' ≡ x₂'} {px₂₃' : ι₂ x₂' ≡ x₃'} {px₁₃' : ι₂ (ι₁ x₁') ≡ x₃'}
          → px₁₂ ≅ᶠ px₁₂' → px₂₃ ≅ᶠ px₂₃' → px₁₃ ≅ᶠ px₁₃'
          → {tx : TriO px₁₂ px₂₃ px₁₃} {tx' : TriO px₁₂' px₂₃' px₁₃'} → tx ≅ᶠ tx'
          → {py₁₂ : ι₁ y₁ ≡ y₂} {py₂₃ : ι₂ y₂ ≡ y₃} {py₁₃ : ι₂ (ι₁ y₁) ≡ y₃}
            {py₁₂' : ι₁ y₁' ≡ y₂'} {py₂₃' : ι₂ y₂' ≡ y₃'} {py₁₃' : ι₂ (ι₁ y₁') ≡ y₃'}
          → py₁₂ ≅ᶠ py₁₂' → py₂₃ ≅ᶠ py₂₃' → py₁₃ ≅ᶠ py₁₃'
          → {ty : TriO py₁₂ py₂₃ py₁₃} {ty' : TriO py₁₂' py₂₃' py₁₃'} → ty ≅ᶠ ty'
          → {u₁ : H₁ x₁ y₁} {u₂ : H₂ x₂ y₂} {u₃ : H₃ x₃ y₃} {u₁' : H₁ x₁' y₁'} {u₂' : H₂ x₂' y₂'} {u₃' : H₃ x₃' y₃'}
          → u₁ ≅ᶠ u₁' → u₂ ≅ᶠ u₂' → u₃ ≅ᶠ u₃'
          → {h₁₂ : N₁₂.homN px₁₂ py₁₂ u₁ u₂} {h₂₃ : N₂₃.homN px₂₃ py₂₃ u₂ u₃} {h₁₃ : N₁₃.homN px₁₃ py₁₃ u₁ u₃}
            {h₁₂' : N₁₂.homN px₁₂' py₁₂' u₁' u₂'} {h₂₃' : N₂₃.homN px₂₃' py₂₃' u₂' u₃'} {h₁₃' : N₁₃.homN px₁₃' py₁₃' u₁' u₃'}
          → h₁₂ ≅ᶠ h₁₂' → h₂₃ ≅ᶠ h₂₃' → h₁₃ ≅ᶠ h₁₃'
          → homT px₁₂ px₂₃ px₁₃ tx py₁₂ py₂₃ py₁₃ ty u₁ u₂ u₃ h₁₂ h₂₃ h₁₃
            ≡ᶠ homT px₁₂' px₂₃' px₁₃' tx' py₁₂' py₂₃' py₁₃' ty' u₁' u₂' u₃' h₁₂' h₂₃' h₁₃'
  homTC reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ)
        (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ)
        (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) = reflᶠ
