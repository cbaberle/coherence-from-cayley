{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- The ternary relation at J: from triangles over the type, the point, the
-- motive, and the base case, a triangle over the three naturality
-- witnesses of a J-term.
--
-- JcT is opaque, with the unary and binary witnesses in its type, and has
-- a refl β-law (JcTβ), so that no motive is unfolded where the conversion
-- JN is used (Triangles.JNaturality).
------------------------------------------------------------------------

module Cayley.Comparison.Naturality.Triangles.J where

open import Agda.Primitive
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
open import Agda.Builtin.Unit
open import Cayley.Correctness.Syntax.Base
open import Cayley.Correctness.Syntax.RelationalModel
open import Cayley.Comparison.Naturality.Triangles.Generic

-- The binary based path space of a point.
BPR : {X₁ X₂ : Set} {Xᵣ : X₁ → X₂ → Set} {F₁ : X₁ → Set} {F₂ : X₂ → Set} (R : RelF Xᵣ F₁ F₂)
      {a₁ : (x : X₁) → F₁ x} {a₂ : (x : X₂) → F₂ x} → TmR Xᵣ R a₁ a₂
    → Σ (Σ X₁ F₁) (λ p → a₁ (fst p) ≡ snd p) → Σ (Σ X₂ F₂) (λ p → a₂ (fst p) ≡ snd p) → Set
BPR {Xᵣ = Xᵣ} R aᵣ = ΣR (ΣR Xᵣ R) (λ x₁ x₂ xᵣ q₁ q₂ → PathOver2 (R (fst x₁) (fst x₂) (fst xᵣ)) q₁ q₂ (aᵣ (fst x₁) (fst x₂) (fst xᵣ)) (snd xᵣ))

-- The ternary J-witness (the model's Jc clause), opaque, with the unary
-- and binary witnesses (Interp's and NatI's Jc clauses) in its type, so
-- that the JN clause compares JcT applications by their arguments.
module _ {Γ₁ Γ₂ Γ₃ : Set} {Γ₁₂ : Γ₁ → Γ₂ → Set} {Γ₂₃ : Γ₂ → Γ₃ → Set} {Γ₁₃ : Γ₁ → Γ₃ → Set} {Γᵀ : Tri Γ₁₂ Γ₂₃ Γ₁₃} where

  opaque
    JcT :
      {FA₁ : Γ₁ → Set} {FA₂ : Γ₂ → Set} {FA₃ : Γ₃ → Set} {RA₁₂ : RelF Γ₁₂ FA₁ FA₂} {RA₂₃ : RelF Γ₂₃ FA₂ FA₃} {RA₁₃ : RelF Γ₁₃ FA₁ FA₃} (TA : TriF Γᵀ FA₁ FA₂ FA₃ RA₁₂ RA₂₃ RA₁₃)
      {a₁ : (γ : Γ₁) → FA₁ γ} {a₂ : (γ : Γ₂) → FA₂ γ} {a₃ : (γ : Γ₃) → FA₃ γ} {a₁₂ : TmR Γ₁₂ RA₁₂ a₁ a₂} {a₂₃ : TmR Γ₂₃ RA₂₃ a₂ a₃} {a₁₃ : TmR Γ₁₃ RA₁₃ a₁ a₃} (aᵀ : TmT Γᵀ TA a₁ a₂ a₃ a₁₂ a₂₃ a₁₃)
      {FC₁ : Σ (Σ Γ₁ FA₁) (λ p → a₁ (fst p) ≡ snd p) → Set} {FC₂ : Σ (Σ Γ₂ FA₂) (λ p → a₂ (fst p) ≡ snd p) → Set} {FC₃ : Σ (Σ Γ₃ FA₃) (λ p → a₃ (fst p) ≡ snd p) → Set} (RC₁₂ : RelF (BPR RA₁₂ a₁₂) FC₁ FC₂) (RC₂₃ : RelF (BPR RA₂₃ a₂₃) FC₂ FC₃) (RC₁₃ : RelF (BPR RA₁₃ a₁₃) FC₁ FC₃) (TC : TriF (BPT Γᵀ TA aᵀ) FC₁ FC₂ FC₃ RC₁₂ RC₂₃ RC₁₃)
      {FD₁ : Γ₁ → Set} {FD₂ : Γ₂ → Set} {FD₃ : Γ₃ → Set} {RD₁₂ : RelF Γ₁₂ FD₁ FD₂} {RD₂₃ : RelF Γ₂₃ FD₂ FD₃} {RD₁₃ : RelF Γ₁₃ FD₁ FD₃} {TD : TriF Γᵀ FD₁ FD₂ FD₃ RD₁₂ RD₂₃ RD₁₃}
      (e₀₁ : FD₁ ≡ᶠ (λ γ → FC₁ ((γ , a₁ γ) , refl))) (e₀₂ : FD₂ ≡ᶠ (λ γ → FC₂ ((γ , a₂ γ) , refl))) (e₀₃ : FD₃ ≡ᶠ (λ γ → FC₃ ((γ , a₃ γ) , refl)))
      (e₀₁₂ : RD₁₂ ≡ᶠ rx e₀₁ e₀₂ (λ γ₁ γ₂ γ₁₂ → RC₁₂ ((γ₁ , a₁ γ₁) , refl) ((γ₂ , a₂ γ₂) , refl) ((γ₁₂ , a₁₂ γ₁ γ₂ γ₁₂) , refl)))
      (e₀₂₃ : RD₂₃ ≡ᶠ rx e₀₂ e₀₃ (λ γ₂ γ₃ γ₂₃ → RC₂₃ ((γ₂ , a₂ γ₂) , refl) ((γ₃ , a₃ γ₃) , refl) ((γ₂₃ , a₂₃ γ₂ γ₃ γ₂₃) , refl)))
      (e₀₁₃ : RD₁₃ ≡ᶠ rx e₀₁ e₀₃ (λ γ₁ γ₃ γ₁₃ → RC₁₃ ((γ₁ , a₁ γ₁) , refl) ((γ₃ , a₃ γ₃) , refl) ((γ₁₃ , a₁₃ γ₁ γ₃ γ₁₃) , refl)))
      (e₀ᵀ : TD ≡ᶠ rxT e₀₁ e₀₂ e₀₃ e₀₁₂ e₀₂₃ e₀₁₃ (λ γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃ γᵀ → TC ((γ₁ , a₁ γ₁) , refl) ((γ₂ , a₂ γ₂) , refl) ((γ₃ , a₃ γ₃) , refl) ((γ₁₂ , a₁₂ γ₁ γ₂ γ₁₂) , refl) ((γ₂₃ , a₂₃ γ₂ γ₃ γ₂₃) , refl) ((γ₁₃ , a₁₃ γ₁ γ₃ γ₁₃) , refl) ((γᵀ , aᵀ γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃ γᵀ) , refl)))
      {d₁ : (γ : Γ₁) → FD₁ γ} {d₂ : (γ : Γ₂) → FD₂ γ} {d₃ : (γ : Γ₃) → FD₃ γ} {d₁₂ : TmR Γ₁₂ RD₁₂ d₁ d₂} {d₂₃ : TmR Γ₂₃ RD₂₃ d₂ d₃} {d₁₃ : TmR Γ₁₃ RD₁₃ d₁ d₃} (dᵀ : TmT Γᵀ TD d₁ d₂ d₃ d₁₂ d₂₃ d₁₃)
      → TmT (BPT Γᵀ TA aᵀ) TC
            (λ ρ → Jstd (λ z r → FC₁ ((fst (fst ρ) , z) , r)) (coeᶠ (hap e₀₁ (fst (fst ρ))) (d₁ (fst (fst ρ)))) (snd ρ))
            (λ ρ → Jstd (λ z r → FC₂ ((fst (fst ρ) , z) , r)) (coeᶠ (hap e₀₂ (fst (fst ρ))) (d₂ (fst (fst ρ)))) (snd ρ))
            (λ ρ → Jstd (λ z r → FC₃ ((fst (fst ρ) , z) , r)) (coeᶠ (hap e₀₃ (fst (fst ρ))) (d₃ (fst (fst ρ)))) (snd ρ))
            (λ ρ₁ ρ₂ ρ₁₂ → JR (RA₁₂ (fst (fst ρ₁)) (fst (fst ρ₂)) (fst (fst ρ₁₂))) (a₁₂ (fst (fst ρ₁)) (fst (fst ρ₂)) (fst (fst ρ₁₂))) (λ z r → FC₁ ((fst (fst ρ₁) , z) , r)) (λ z r → FC₂ ((fst (fst ρ₂) , z) , r)) (λ z₁ z₂ z₁₂ r₁ r₂ r₁₂ c₁ c₂ → RC₁₂ ((fst (fst ρ₁) , z₁) , r₁) ((fst (fst ρ₂) , z₂) , r₂) ((fst (fst ρ₁₂) , z₁₂) , r₁₂) c₁ c₂) (coeᶠ (hap5 e₀₁₂ (fst (fst ρ₁)) (fst (fst ρ₂)) (fst (fst ρ₁₂)) (d₁ (fst (fst ρ₁))) (d₂ (fst (fst ρ₂)))) (d₁₂ (fst (fst ρ₁)) (fst (fst ρ₂)) (fst (fst ρ₁₂)))) (snd ρ₁) (snd ρ₂) (snd ρ₁₂))
            (λ ρ₂ ρ₃ ρ₂₃ → JR (RA₂₃ (fst (fst ρ₂)) (fst (fst ρ₃)) (fst (fst ρ₂₃))) (a₂₃ (fst (fst ρ₂)) (fst (fst ρ₃)) (fst (fst ρ₂₃))) (λ z r → FC₂ ((fst (fst ρ₂) , z) , r)) (λ z r → FC₃ ((fst (fst ρ₃) , z) , r)) (λ z₂ z₃ z₂₃ r₂ r₃ r₂₃ c₂ c₃ → RC₂₃ ((fst (fst ρ₂) , z₂) , r₂) ((fst (fst ρ₃) , z₃) , r₃) ((fst (fst ρ₂₃) , z₂₃) , r₂₃) c₂ c₃) (coeᶠ (hap5 e₀₂₃ (fst (fst ρ₂)) (fst (fst ρ₃)) (fst (fst ρ₂₃)) (d₂ (fst (fst ρ₂))) (d₃ (fst (fst ρ₃)))) (d₂₃ (fst (fst ρ₂)) (fst (fst ρ₃)) (fst (fst ρ₂₃)))) (snd ρ₂) (snd ρ₃) (snd ρ₂₃))
            (λ ρ₁ ρ₃ ρ₁₃ → JR (RA₁₃ (fst (fst ρ₁)) (fst (fst ρ₃)) (fst (fst ρ₁₃))) (a₁₃ (fst (fst ρ₁)) (fst (fst ρ₃)) (fst (fst ρ₁₃))) (λ z r → FC₁ ((fst (fst ρ₁) , z) , r)) (λ z r → FC₃ ((fst (fst ρ₃) , z) , r)) (λ z₁ z₃ z₁₃ r₁ r₃ r₁₃ c₁ c₃ → RC₁₃ ((fst (fst ρ₁) , z₁) , r₁) ((fst (fst ρ₃) , z₃) , r₃) ((fst (fst ρ₁₃) , z₁₃) , r₁₃) c₁ c₃) (coeᶠ (hap5 e₀₁₃ (fst (fst ρ₁)) (fst (fst ρ₃)) (fst (fst ρ₁₃)) (d₁ (fst (fst ρ₁))) (d₃ (fst (fst ρ₃)))) (d₁₃ (fst (fst ρ₁)) (fst (fst ρ₃)) (fst (fst ρ₁₃)))) (snd ρ₁) (snd ρ₃) (snd ρ₁₃))
    JcT TA aᵀ {FC₁ = FC₁} {FC₂ = FC₂} {FC₃ = FC₃} RC₁₂ RC₂₃ RC₁₃ TC e₀₁ e₀₂ e₀₃ e₀₁₂ e₀₂₃ e₀₁₃ e₀ᵀ {d₁ = d₁} {d₂ = d₂} {d₃ = d₃} {d₁₂ = d₁₂} {d₂₃ = d₂₃} {d₁₃ = d₁₃} dᵀ ρ₁ ρ₂ ρ₃ ρ₁₂ ρ₂₃ ρ₁₃ ρᵀ =
      JT (TA (fst (fst ρ₁)) (fst (fst ρ₂)) (fst (fst ρ₃)) (fst (fst ρ₁₂)) (fst (fst ρ₂₃)) (fst (fst ρ₁₃)) (fst (fst ρᵀ))) (aᵀ (fst (fst ρ₁)) (fst (fst ρ₂)) (fst (fst ρ₃)) (fst (fst ρ₁₂)) (fst (fst ρ₂₃)) (fst (fst ρ₁₃)) (fst (fst ρᵀ))) (λ z r → FC₁ ((fst (fst ρ₁) , z) , r)) (λ z r → FC₂ ((fst (fst ρ₂) , z) , r)) (λ z r → FC₃ ((fst (fst ρ₃) , z) , r)) (λ z₁ z₂ z₁₂ r₁ r₂ r₁₂ c₁ c₂ → RC₁₂ ((fst (fst ρ₁) , z₁) , r₁) ((fst (fst ρ₂) , z₂) , r₂) ((fst (fst ρ₁₂) , z₁₂) , r₁₂) c₁ c₂) (λ z₂ z₃ z₂₃ r₂ r₃ r₂₃ c₂ c₃ → RC₂₃ ((fst (fst ρ₂) , z₂) , r₂) ((fst (fst ρ₃) , z₃) , r₃) ((fst (fst ρ₂₃) , z₂₃) , r₂₃) c₂ c₃) (λ z₁ z₃ z₁₃ r₁ r₃ r₁₃ c₁ c₃ → RC₁₃ ((fst (fst ρ₁) , z₁) , r₁) ((fst (fst ρ₃) , z₃) , r₃) ((fst (fst ρ₁₃) , z₁₃) , r₁₃) c₁ c₃) (λ z₁ z₂ z₃ z₁₂ z₂₃ z₁₃ zᵀ r₁ r₂ r₃ r₁₂ r₂₃ r₁₃ rᵀ c₁ c₂ c₃ c₁₂ c₂₃ c₁₃ → TC ((fst (fst ρ₁) , z₁) , r₁) ((fst (fst ρ₂) , z₂) , r₂) ((fst (fst ρ₃) , z₃) , r₃) ((fst (fst ρ₁₂) , z₁₂) , r₁₂) ((fst (fst ρ₂₃) , z₂₃) , r₂₃) ((fst (fst ρ₁₃) , z₁₃) , r₁₃) ((fst (fst ρᵀ) , zᵀ) , rᵀ) c₁ c₂ c₃ c₁₂ c₂₃ c₁₃) (coeᶠ (hapT e₀ᵀ (fst (fst ρ₁)) (fst (fst ρ₂)) (fst (fst ρ₃)) (fst (fst ρ₁₂)) (fst (fst ρ₂₃)) (fst (fst ρ₁₃)) (fst (fst ρᵀ)) (d₁ (fst (fst ρ₁))) (d₂ (fst (fst ρ₂))) (d₃ (fst (fst ρ₃))) (d₁₂ (fst (fst ρ₁)) (fst (fst ρ₂)) (fst (fst ρ₁₂))) (d₂₃ (fst (fst ρ₂)) (fst (fst ρ₃)) (fst (fst ρ₂₃))) (d₁₃ (fst (fst ρ₁)) (fst (fst ρ₃)) (fst (fst ρ₁₃)))) (dᵀ (fst (fst ρ₁)) (fst (fst ρ₂)) (fst (fst ρ₃)) (fst (fst ρ₁₂)) (fst (fst ρ₂₃)) (fst (fst ρ₁₃)) (fst (fst ρᵀ)))) (snd ρ₁) (snd ρ₂) (snd ρ₃) (snd ρ₁₂) (snd ρ₂₃) (snd ρ₁₃) (snd ρᵀ)

    -- At reflV a, JcT is the base case.
    JcTβ :
      {FA₁ : Γ₁ → Set} {FA₂ : Γ₂ → Set} {FA₃ : Γ₃ → Set} {RA₁₂ : RelF Γ₁₂ FA₁ FA₂} {RA₂₃ : RelF Γ₂₃ FA₂ FA₃} {RA₁₃ : RelF Γ₁₃ FA₁ FA₃} (TA : TriF Γᵀ FA₁ FA₂ FA₃ RA₁₂ RA₂₃ RA₁₃)
      {a₁ : (γ : Γ₁) → FA₁ γ} {a₂ : (γ : Γ₂) → FA₂ γ} {a₃ : (γ : Γ₃) → FA₃ γ} {a₁₂ : TmR Γ₁₂ RA₁₂ a₁ a₂} {a₂₃ : TmR Γ₂₃ RA₂₃ a₂ a₃} {a₁₃ : TmR Γ₁₃ RA₁₃ a₁ a₃} (aᵀ : TmT Γᵀ TA a₁ a₂ a₃ a₁₂ a₂₃ a₁₃)
      {FC₁ : Σ (Σ Γ₁ FA₁) (λ p → a₁ (fst p) ≡ snd p) → Set} {FC₂ : Σ (Σ Γ₂ FA₂) (λ p → a₂ (fst p) ≡ snd p) → Set} {FC₃ : Σ (Σ Γ₃ FA₃) (λ p → a₃ (fst p) ≡ snd p) → Set} (RC₁₂ : RelF (BPR RA₁₂ a₁₂) FC₁ FC₂) (RC₂₃ : RelF (BPR RA₂₃ a₂₃) FC₂ FC₃) (RC₁₃ : RelF (BPR RA₁₃ a₁₃) FC₁ FC₃) (TC : TriF (BPT Γᵀ TA aᵀ) FC₁ FC₂ FC₃ RC₁₂ RC₂₃ RC₁₃)
      {FD₁ : Γ₁ → Set} {FD₂ : Γ₂ → Set} {FD₃ : Γ₃ → Set} {RD₁₂ : RelF Γ₁₂ FD₁ FD₂} {RD₂₃ : RelF Γ₂₃ FD₂ FD₃} {RD₁₃ : RelF Γ₁₃ FD₁ FD₃} {TD : TriF Γᵀ FD₁ FD₂ FD₃ RD₁₂ RD₂₃ RD₁₃}
      (e₀₁ : FD₁ ≡ᶠ (λ γ → FC₁ ((γ , a₁ γ) , refl))) (e₀₂ : FD₂ ≡ᶠ (λ γ → FC₂ ((γ , a₂ γ) , refl))) (e₀₃ : FD₃ ≡ᶠ (λ γ → FC₃ ((γ , a₃ γ) , refl)))
      (e₀₁₂ : RD₁₂ ≡ᶠ rx e₀₁ e₀₂ (λ γ₁ γ₂ γ₁₂ → RC₁₂ ((γ₁ , a₁ γ₁) , refl) ((γ₂ , a₂ γ₂) , refl) ((γ₁₂ , a₁₂ γ₁ γ₂ γ₁₂) , refl)))
      (e₀₂₃ : RD₂₃ ≡ᶠ rx e₀₂ e₀₃ (λ γ₂ γ₃ γ₂₃ → RC₂₃ ((γ₂ , a₂ γ₂) , refl) ((γ₃ , a₃ γ₃) , refl) ((γ₂₃ , a₂₃ γ₂ γ₃ γ₂₃) , refl)))
      (e₀₁₃ : RD₁₃ ≡ᶠ rx e₀₁ e₀₃ (λ γ₁ γ₃ γ₁₃ → RC₁₃ ((γ₁ , a₁ γ₁) , refl) ((γ₃ , a₃ γ₃) , refl) ((γ₁₃ , a₁₃ γ₁ γ₃ γ₁₃) , refl)))
      (e₀ᵀ : TD ≡ᶠ rxT e₀₁ e₀₂ e₀₃ e₀₁₂ e₀₂₃ e₀₁₃ (λ γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃ γᵀ → TC ((γ₁ , a₁ γ₁) , refl) ((γ₂ , a₂ γ₂) , refl) ((γ₃ , a₃ γ₃) , refl) ((γ₁₂ , a₁₂ γ₁ γ₂ γ₁₂) , refl) ((γ₂₃ , a₂₃ γ₂ γ₃ γ₂₃) , refl) ((γ₁₃ , a₁₃ γ₁ γ₃ γ₁₃) , refl) ((γᵀ , aᵀ γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃ γᵀ) , refl)))
      {d₁ : (γ : Γ₁) → FD₁ γ} {d₂ : (γ : Γ₂) → FD₂ γ} {d₃ : (γ : Γ₃) → FD₃ γ} {d₁₂ : TmR Γ₁₂ RD₁₂ d₁ d₂} {d₂₃ : TmR Γ₂₃ RD₂₃ d₂ d₃} {d₁₃ : TmR Γ₁₃ RD₁₃ d₁ d₃} (dᵀ : TmT Γᵀ TD d₁ d₂ d₃ d₁₂ d₂₃ d₁₃)
      → (λ γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃ γᵀ → JcT TA aᵀ RC₁₂ RC₂₃ RC₁₃ TC e₀₁ e₀₂ e₀₃ e₀₁₂ e₀₂₃ e₀₁₃ e₀ᵀ dᵀ ((γ₁ , a₁ γ₁) , refl) ((γ₂ , a₂ γ₂) , refl) ((γ₃ , a₃ γ₃) , refl) ((γ₁₂ , a₁₂ γ₁ γ₂ γ₁₂) , refl) ((γ₂₃ , a₂₃ γ₂ γ₃ γ₂₃) , refl) ((γ₁₃ , a₁₃ γ₁ γ₃ γ₁₃) , refl) ((γᵀ , aᵀ γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃ γᵀ) , refl))
        ≡ᶠ (λ γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃ γᵀ → coeᶠ (hapT e₀ᵀ γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃ γᵀ (d₁ γ₁) (d₂ γ₂) (d₃ γ₃) (d₁₂ γ₁ γ₂ γ₁₂) (d₂₃ γ₂ γ₃ γ₂₃) (d₁₃ γ₁ γ₃ γ₁₃)) (dᵀ γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃ γᵀ))
    JcTβ TA aᵀ RC₁₂ RC₂₃ RC₁₃ TC e₀₁ e₀₂ e₀₃ e₀₁₂ e₀₂₃ e₀₁₃ e₀ᵀ dᵀ = reflᶠ
