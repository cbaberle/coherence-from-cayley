{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- The ternary relation respects J along a morphism of based path spaces,
-- the conversion JN of the outer language.
--
-- This is Syntax.RelationalModel's JNR with seven sides (JNG3).  Every
-- model's equalities are arguments, matched on reflᶠ (outer K).  Three
-- things that JNR spells out are named here:
--
--   τ     the morphism of based path spaces, (s ∘ wk ∘ wk , X) , Y;
--   j, j' the J-witnesses over Γ and over Δ (the models' Jc clauses);
--   W     the six lower conclusions.
--
-- Each of τ, j, and j' comes with an outer equation (Eτ, Ej, Ej') to its
-- standard form, which the model proves by reflᶠ, and the later types
-- mention only the names.  Spelled out, the standard forms nest (Y's
-- family contains X's coercions, and the motive's contains Y's), and at
-- the model's arguments the conclusion is a term of the order of 10⁸
-- nodes.
--
-- The last hypothesis, W₁₃, is implicit on purpose.  When all the
-- remaining arguments are explicit, Agda compares the conclusion with the
-- goal at each of them, and copies the conclusion every time.  Xᵀ and Yᵀ
-- give the families of rxT, which take minutes to infer.
------------------------------------------------------------------------

module Cayley.Comparison.Naturality.Triangles.JNaturality where

open import Agda.Primitive
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
open import Agda.Builtin.Unit
open import Cayley.Correctness.Syntax.Base
open import Cayley.Correctness.Syntax.RelationalModel
open import Cayley.Comparison.Naturality.Triangles.Generic
open import Cayley.Comparison.Naturality.Triangles.J

module _ {Δ₁ Δ₂ Δ₃ Γ₁ Γ₂ Γ₃ : Set} {Δ₁₂ : Δ₁ → Δ₂ → Set} {Δ₂₃ : Δ₂ → Δ₃ → Set} {Δ₁₃ : Δ₁ → Δ₃ → Set}
         {Γ₁₂ : Γ₁ → Γ₂ → Set} {Γ₂₃ : Γ₂ → Γ₃ → Set} {Γ₁₃ : Γ₁ → Γ₃ → Set} {Δᵀ : Tri Δ₁₂ Δ₂₃ Δ₁₃} {Γᵀ : Tri Γ₁₂ Γ₂₃ Γ₁₃} where

  opaque
    unfolding JcT
    JNG3 :
      -- the morphism of contexts
      (s₁ : Δ₁ → Γ₁) (s₂ : Δ₂ → Γ₂) (s₃ : Δ₃ → Γ₃) (s₁₂ : SubR Δ₁₂ Γ₁₂ s₁ s₂) (s₂₃ : SubR Δ₂₃ Γ₂₃ s₂ s₃) (s₁₃ : SubR Δ₁₃ Γ₁₃ s₁ s₃) (sᵀ : SubT Δᵀ Γᵀ s₁ s₂ s₃ s₁₂ s₂₃ s₁₃)
      -- the type, point, motive and base case over Γ
      {FA₁ : Γ₁ → Set} {FA₂ : Γ₂ → Set} {FA₃ : Γ₃ → Set} {RA₁₂ : RelF Γ₁₂ FA₁ FA₂} {RA₂₃ : RelF Γ₂₃ FA₂ FA₃} {RA₁₃ : RelF Γ₁₃ FA₁ FA₃}
      {TA : TriF Γᵀ FA₁ FA₂ FA₃ RA₁₂ RA₂₃ RA₁₃} {a₁ : (γ : Γ₁) → FA₁ γ} {a₂ : (γ : Γ₂) → FA₂ γ} {a₃ : (γ : Γ₃) → FA₃ γ} {a₁₂ : TmR Γ₁₂ RA₁₂ a₁ a₂}
      {a₂₃ : TmR Γ₂₃ RA₂₃ a₂ a₃} {a₁₃ : TmR Γ₁₃ RA₁₃ a₁ a₃} (aᵀ : TmT Γᵀ TA a₁ a₂ a₃ a₁₂ a₂₃ a₁₃) {FC₁ : Σ (Σ Γ₁ FA₁) (λ p → a₁ (fst p) ≡ snd p) → Set}
      {FC₂ : Σ (Σ Γ₂ FA₂) (λ p → a₂ (fst p) ≡ snd p) → Set} {FC₃ : Σ (Σ Γ₃ FA₃) (λ p → a₃ (fst p) ≡ snd p) → Set} {RC₁₂ : RelF (BPR RA₁₂ a₁₂) FC₁ FC₂}
      {RC₂₃ : RelF (BPR RA₂₃ a₂₃) FC₂ FC₃} {RC₁₃ : RelF (BPR RA₁₃ a₁₃) FC₁ FC₃} {TC : TriF (BPT Γᵀ TA aᵀ) FC₁ FC₂ FC₃ RC₁₂ RC₂₃ RC₁₃} {FD₁ : Γ₁ → Set} {FD₂ : Γ₂ → Set}
      {FD₃ : Γ₃ → Set} {RD₁₂ : RelF Γ₁₂ FD₁ FD₂} {RD₂₃ : RelF Γ₂₃ FD₂ FD₃} {RD₁₃ : RelF Γ₁₃ FD₁ FD₃} {TD : TriF Γᵀ FD₁ FD₂ FD₃ RD₁₂ RD₂₃ RD₁₃}
      (e₀₁ : FD₁ ≡ᶠ (λ γ → FC₁ ((γ , a₁ γ) , refl))) (e₀₂ : FD₂ ≡ᶠ (λ γ → FC₂ ((γ , a₂ γ) , refl))) (e₀₃ : FD₃ ≡ᶠ (λ γ → FC₃ ((γ , a₃ γ) , refl)))
      (e₀₁₂ : RD₁₂ ≡ᶠ rx e₀₁ e₀₂ (λ γ₁ γ₂ γ₁₂ → RC₁₂ ((γ₁ , a₁ γ₁) , refl) ((γ₂ , a₂ γ₂) , refl) ((γ₁₂ , a₁₂ γ₁ γ₂ γ₁₂) , refl)))
      (e₀₂₃ : RD₂₃ ≡ᶠ rx e₀₂ e₀₃ (λ γ₂ γ₃ γ₂₃ → RC₂₃ ((γ₂ , a₂ γ₂) , refl) ((γ₃ , a₃ γ₃) , refl) ((γ₂₃ , a₂₃ γ₂ γ₃ γ₂₃) , refl)))
      (e₀₁₃ : RD₁₃ ≡ᶠ rx e₀₁ e₀₃ (λ γ₁ γ₃ γ₁₃ → RC₁₃ ((γ₁ , a₁ γ₁) , refl) ((γ₃ , a₃ γ₃) , refl) ((γ₁₃ , a₁₃ γ₁ γ₃ γ₁₃) , refl)))
      (e₀ᵀ : TD ≡ᶠ rxT e₀₁ e₀₂ e₀₃ e₀₁₂ e₀₂₃ e₀₁₃ (λ γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃ γᵀ → TC ((γ₁ , a₁ γ₁) , refl) ((γ₂ , a₂ γ₂) , refl) ((γ₃ , a₃ γ₃) , refl) ((γ₁₂ , a₁₂ γ₁ γ₂ γ₁₂) , refl) ((γ₂₃ , a₂₃ γ₂ γ₃ γ₂₃) , refl) ((γ₁₃ , a₁₃ γ₁ γ₃ γ₁₃) , refl) ((γᵀ , aᵀ γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃ γᵀ) , refl)))
      {d₁ : (γ : Γ₁) → FD₁ γ} {d₂ : (γ : Γ₂) → FD₂ γ} {d₃ : (γ : Γ₃) → FD₃ γ} {d₁₂ : TmR Γ₁₂ RD₁₂ d₁ d₂} {d₂₃ : TmR Γ₂₃ RD₂₃ d₂ d₃} {d₁₃ : TmR Γ₁₃ RD₁₃ d₁ d₃}
      (dᵀ : TmT Γᵀ TD d₁ d₂ d₃ d₁₂ d₂₃ d₁₃)
      -- the same over Δ
      {FA₁' : Δ₁ → Set} {FA₂' : Δ₂ → Set} {FA₃' : Δ₃ → Set} {RA₁₂' : RelF Δ₁₂ FA₁' FA₂'} {RA₂₃' : RelF Δ₂₃ FA₂' FA₃'} {RA₁₃' : RelF Δ₁₃ FA₁' FA₃'}
      {TA' : TriF Δᵀ FA₁' FA₂' FA₃' RA₁₂' RA₂₃' RA₁₃'} {a₁' : (δ : Δ₁) → FA₁' δ} {a₂' : (δ : Δ₂) → FA₂' δ} {a₃' : (δ : Δ₃) → FA₃' δ} {a₁₂' : TmR Δ₁₂ RA₁₂' a₁' a₂'}
      {a₂₃' : TmR Δ₂₃ RA₂₃' a₂' a₃'} {a₁₃' : TmR Δ₁₃ RA₁₃' a₁' a₃'} {aᵀ' : TmT Δᵀ TA' a₁' a₂' a₃' a₁₂' a₂₃' a₁₃'} {FC₁' : Σ (Σ Δ₁ FA₁') (λ p → a₁' (fst p) ≡ snd p) → Set}
      {FC₂' : Σ (Σ Δ₂ FA₂') (λ p → a₂' (fst p) ≡ snd p) → Set} {FC₃' : Σ (Σ Δ₃ FA₃') (λ p → a₃' (fst p) ≡ snd p) → Set} {RC₁₂' : RelF (BPR RA₁₂' a₁₂') FC₁' FC₂'}
      {RC₂₃' : RelF (BPR RA₂₃' a₂₃') FC₂' FC₃'} {RC₁₃' : RelF (BPR RA₁₃' a₁₃') FC₁' FC₃'} {TC' : TriF (BPT Δᵀ TA' aᵀ') FC₁' FC₂' FC₃' RC₁₂' RC₂₃' RC₁₃'} {FD₁' : Δ₁ → Set}
      {FD₂' : Δ₂ → Set} {FD₃' : Δ₃ → Set} {RD₁₂' : RelF Δ₁₂ FD₁' FD₂'} {RD₂₃' : RelF Δ₂₃ FD₂' FD₃'} {RD₁₃' : RelF Δ₁₃ FD₁' FD₃'}
      {TD' : TriF Δᵀ FD₁' FD₂' FD₃' RD₁₂' RD₂₃' RD₁₃'} (e₀₁' : FD₁' ≡ᶠ (λ δ → FC₁' ((δ , a₁' δ) , refl))) (e₀₂' : FD₂' ≡ᶠ (λ δ → FC₂' ((δ , a₂' δ) , refl)))
      (e₀₃' : FD₃' ≡ᶠ (λ δ → FC₃' ((δ , a₃' δ) , refl)))
      (e₀₁₂' : RD₁₂' ≡ᶠ rx e₀₁' e₀₂' (λ δ₁ δ₂ δ₁₂ → RC₁₂' ((δ₁ , a₁' δ₁) , refl) ((δ₂ , a₂' δ₂) , refl) ((δ₁₂ , a₁₂' δ₁ δ₂ δ₁₂) , refl)))
      (e₀₂₃' : RD₂₃' ≡ᶠ rx e₀₂' e₀₃' (λ δ₂ δ₃ δ₂₃ → RC₂₃' ((δ₂ , a₂' δ₂) , refl) ((δ₃ , a₃' δ₃) , refl) ((δ₂₃ , a₂₃' δ₂ δ₃ δ₂₃) , refl)))
      (e₀₁₃' : RD₁₃' ≡ᶠ rx e₀₁' e₀₃' (λ δ₁ δ₃ δ₁₃ → RC₁₃' ((δ₁ , a₁' δ₁) , refl) ((δ₃ , a₃' δ₃) , refl) ((δ₁₃ , a₁₃' δ₁ δ₃ δ₁₃) , refl)))
      (e₀ᵀ' : TD' ≡ᶠ rxT e₀₁' e₀₂' e₀₃' e₀₁₂' e₀₂₃' e₀₁₃' (λ δ₁ δ₂ δ₃ δ₁₂ δ₂₃ δ₁₃ δᵀ → TC' ((δ₁ , a₁' δ₁) , refl) ((δ₂ , a₂' δ₂) , refl) ((δ₃ , a₃' δ₃) , refl) ((δ₁₂ , a₁₂' δ₁ δ₂ δ₁₂) , refl) ((δ₂₃ , a₂₃' δ₂ δ₃ δ₂₃) , refl) ((δ₁₃ , a₁₃' δ₁ δ₃ δ₁₃) , refl) ((δᵀ , aᵀ' δ₁ δ₂ δ₃ δ₁₂ δ₂₃ δ₁₃ δᵀ) , refl)))
      {d₁' : (δ : Δ₁) → FD₁' δ} {d₂' : (δ : Δ₂) → FD₂' δ} {d₃' : (δ : Δ₃) → FD₃' δ} {d₁₂' : TmR Δ₁₂ RD₁₂' d₁' d₂'} {d₂₃' : TmR Δ₂₃ RD₂₃' d₂' d₃'}
      {d₁₃' : TmR Δ₁₃ RD₁₃' d₁' d₃'} {dᵀ' : TmT Δᵀ TD' d₁' d₂' d₃' d₁₂' d₂₃' d₁₃'}
      -- the morphism of the types and points
      (eA₁ : FA₁' ≡ᶠ (λ δ → FA₁ (s₁ δ))) (eA₂ : FA₂' ≡ᶠ (λ δ → FA₂ (s₂ δ))) (eA₃ : FA₃' ≡ᶠ (λ δ → FA₃ (s₃ δ)))
      (eA₁₂ : RA₁₂' ≡ᶠ rx eA₁ eA₂ (λ δ₁ δ₂ δ₁₂ → RA₁₂ (s₁ δ₁) (s₂ δ₂) (s₁₂ δ₁ δ₂ δ₁₂))) (eA₂₃ : RA₂₃' ≡ᶠ rx eA₂ eA₃ (λ δ₂ δ₃ δ₂₃ → RA₂₃ (s₂ δ₂) (s₃ δ₃) (s₂₃ δ₂ δ₃ δ₂₃)))
      (eA₁₃ : RA₁₃' ≡ᶠ rx eA₁ eA₃ (λ δ₁ δ₃ δ₁₃ → RA₁₃ (s₁ δ₁) (s₃ δ₃) (s₁₃ δ₁ δ₃ δ₁₃)))
      (eAᵀ : TA' ≡ᶠ rxT eA₁ eA₂ eA₃ eA₁₂ eA₂₃ eA₁₃ (λ δ₁ δ₂ δ₃ δ₁₂ δ₂₃ δ₁₃ δᵀ → TA (s₁ δ₁) (s₂ δ₂) (s₃ δ₃) (s₁₂ δ₁ δ₂ δ₁₂) (s₂₃ δ₂ δ₃ δ₂₃) (s₁₃ δ₁ δ₃ δ₁₃) (sᵀ δ₁ δ₂ δ₃ δ₁₂ δ₂₃ δ₁₃ δᵀ)))
      (ea₁ : (λ δ → coeᶠ (hap eA₁ δ) (a₁' δ)) ≡ᶠ (λ δ → a₁ (s₁ δ))) (ea₂ : (λ δ → coeᶠ (hap eA₂ δ) (a₂' δ)) ≡ᶠ (λ δ → a₂ (s₂ δ)))
      (ea₃ : (λ δ → coeᶠ (hap eA₃ δ) (a₃' δ)) ≡ᶠ (λ δ → a₃ (s₃ δ)))
      (ea₁₂ : coeT {Xᵣ = Δ₁₂} {R = λ δ₁ δ₂ δ₁₂ → RA₁₂ (s₁ δ₁) (s₂ δ₂) (s₁₂ δ₁ δ₂ δ₁₂)} ea₁ ea₂ (λ δ₁ δ₂ δ₁₂ → coeᶠ (hap5 eA₁₂ δ₁ δ₂ δ₁₂ (a₁' δ₁) (a₂' δ₂)) (a₁₂' δ₁ δ₂ δ₁₂)) ≡ᶠ (λ δ₁ δ₂ δ₁₂ → a₁₂ (s₁ δ₁) (s₂ δ₂) (s₁₂ δ₁ δ₂ δ₁₂)))
      (ea₂₃ : coeT {Xᵣ = Δ₂₃} {R = λ δ₂ δ₃ δ₂₃ → RA₂₃ (s₂ δ₂) (s₃ δ₃) (s₂₃ δ₂ δ₃ δ₂₃)} ea₂ ea₃ (λ δ₂ δ₃ δ₂₃ → coeᶠ (hap5 eA₂₃ δ₂ δ₃ δ₂₃ (a₂' δ₂) (a₃' δ₃)) (a₂₃' δ₂ δ₃ δ₂₃)) ≡ᶠ (λ δ₂ δ₃ δ₂₃ → a₂₃ (s₂ δ₂) (s₃ δ₃) (s₂₃ δ₂ δ₃ δ₂₃)))
      (ea₁₃ : coeT {Xᵣ = Δ₁₃} {R = λ δ₁ δ₃ δ₁₃ → RA₁₃ (s₁ δ₁) (s₃ δ₃) (s₁₃ δ₁ δ₃ δ₁₃)} ea₁ ea₃ (λ δ₁ δ₃ δ₁₃ → coeᶠ (hap5 eA₁₃ δ₁ δ₃ δ₁₃ (a₁' δ₁) (a₃' δ₃)) (a₁₃' δ₁ δ₃ δ₁₃)) ≡ᶠ (λ δ₁ δ₃ δ₁₃ → a₁₃ (s₁ δ₁) (s₃ δ₃) (s₁₃ δ₁ δ₃ δ₁₃)))
      (eaᵀ : coeTT {Xᵀ = Δᵀ} {T = λ δ₁ δ₂ δ₃ δ₁₂ δ₂₃ δ₁₃ δᵀ → TA (s₁ δ₁) (s₂ δ₂) (s₃ δ₃) (s₁₂ δ₁ δ₂ δ₁₂) (s₂₃ δ₂ δ₃ δ₂₃) (s₁₃ δ₁ δ₃ δ₁₃) (sᵀ δ₁ δ₂ δ₃ δ₁₂ δ₂₃ δ₁₃ δᵀ)} ea₁ ea₂ ea₃ ea₁₂ ea₂₃ ea₁₃ (λ δ₁ δ₂ δ₃ δ₁₂ δ₂₃ δ₁₃ δᵀ → coeᶠ (hapT eAᵀ δ₁ δ₂ δ₃ δ₁₂ δ₂₃ δ₁₃ δᵀ (a₁' δ₁) (a₂' δ₂) (a₃' δ₃) (a₁₂' δ₁ δ₂ δ₁₂) (a₂₃' δ₂ δ₃ δ₂₃) (a₁₃' δ₁ δ₃ δ₁₃)) (aᵀ' δ₁ δ₂ δ₃ δ₁₂ δ₂₃ δ₁₃ δᵀ)) ≡ᶠ (λ δ₁ δ₂ δ₃ δ₁₂ δ₂₃ δ₁₃ δᵀ → aᵀ (s₁ δ₁) (s₂ δ₂) (s₃ δ₃) (s₁₂ δ₁ δ₂ δ₁₂) (s₂₃ δ₂ δ₃ δ₂₃) (s₁₃ δ₁ δ₃ δ₁₃) (sᵀ δ₁ δ₂ δ₃ δ₁₂ δ₂₃ δ₁₃ δᵀ)))
      -- its components on the based path spaces
      (X₁ : (λ (ρ : Σ (Σ Δ₁ FA₁') (λ p → a₁' (fst p) ≡ snd p)) → FA₁' (fst (fst ρ))) ≡ᶠ (λ ρ → FA₁ (s₁ (fst (fst ρ)))))
      (X₂ : (λ (ρ : Σ (Σ Δ₂ FA₂') (λ p → a₂' (fst p) ≡ snd p)) → FA₂' (fst (fst ρ))) ≡ᶠ (λ ρ → FA₂ (s₂ (fst (fst ρ)))))
      (X₃ : (λ (ρ : Σ (Σ Δ₃ FA₃') (λ p → a₃' (fst p) ≡ snd p)) → FA₃' (fst (fst ρ))) ≡ᶠ (λ ρ → FA₃ (s₃ (fst (fst ρ)))))
      (X₁₂ : _≡ᶠ_ {A = RelF (BPR RA₁₂' a₁₂') (λ ρ → FA₁' (fst (fst ρ))) (λ ρ → FA₂' (fst (fst ρ)))} (λ ρ₁ ρ₂ ρ₁₂ → RA₁₂' (fst (fst ρ₁)) (fst (fst ρ₂)) (fst (fst ρ₁₂))) (rx X₁ X₂ (λ ρ₁ ρ₂ ρ₁₂ → RA₁₂ (s₁ (fst (fst ρ₁))) (s₂ (fst (fst ρ₂))) (s₁₂ (fst (fst ρ₁)) (fst (fst ρ₂)) (fst (fst ρ₁₂))))))
      (X₂₃ : _≡ᶠ_ {A = RelF (BPR RA₂₃' a₂₃') (λ ρ → FA₂' (fst (fst ρ))) (λ ρ → FA₃' (fst (fst ρ)))} (λ ρ₂ ρ₃ ρ₂₃ → RA₂₃' (fst (fst ρ₂)) (fst (fst ρ₃)) (fst (fst ρ₂₃))) (rx X₂ X₃ (λ ρ₂ ρ₃ ρ₂₃ → RA₂₃ (s₂ (fst (fst ρ₂))) (s₃ (fst (fst ρ₃))) (s₂₃ (fst (fst ρ₂)) (fst (fst ρ₃)) (fst (fst ρ₂₃))))))
      (X₁₃ : _≡ᶠ_ {A = RelF (BPR RA₁₃' a₁₃') (λ ρ → FA₁' (fst (fst ρ))) (λ ρ → FA₃' (fst (fst ρ)))} (λ ρ₁ ρ₃ ρ₁₃ → RA₁₃' (fst (fst ρ₁)) (fst (fst ρ₃)) (fst (fst ρ₁₃))) (rx X₁ X₃ (λ ρ₁ ρ₃ ρ₁₃ → RA₁₃ (s₁ (fst (fst ρ₁))) (s₃ (fst (fst ρ₃))) (s₁₃ (fst (fst ρ₁)) (fst (fst ρ₃)) (fst (fst ρ₁₃))))))
      (Xᵀ : _≡ᶠ_ {A = TriF (BPT Δᵀ TA' aᵀ') (λ ρ → FA₁' (fst (fst ρ))) (λ ρ → FA₂' (fst (fst ρ))) (λ ρ → FA₃' (fst (fst ρ))) (λ ρ₁ ρ₂ ρ₁₂ → RA₁₂' (fst (fst ρ₁)) (fst (fst ρ₂)) (fst (fst ρ₁₂))) (λ ρ₂ ρ₃ ρ₂₃ → RA₂₃' (fst (fst ρ₂)) (fst (fst ρ₃)) (fst (fst ρ₂₃))) (λ ρ₁ ρ₃ ρ₁₃ → RA₁₃' (fst (fst ρ₁)) (fst (fst ρ₃)) (fst (fst ρ₁₃)))} (λ ρ₁ ρ₂ ρ₃ ρ₁₂ ρ₂₃ ρ₁₃ ρᵀ → TA' (fst (fst ρ₁)) (fst (fst ρ₂)) (fst (fst ρ₃)) (fst (fst ρ₁₂)) (fst (fst ρ₂₃)) (fst (fst ρ₁₃)) (fst (fst ρᵀ))) (rxT {Xᵀ = BPT Δᵀ TA' aᵀ'} {F₁ = λ ρ → FA₁' (fst (fst ρ))} {G₁ = λ ρ → FA₁ (s₁ (fst (fst ρ)))} {F₂ = λ ρ → FA₂' (fst (fst ρ))} {G₂ = λ ρ → FA₂ (s₂ (fst (fst ρ)))} {F₃ = λ ρ → FA₃' (fst (fst ρ))} {G₃ = λ ρ → FA₃ (s₃ (fst (fst ρ)))} {R₁₂ = λ ρ₁ ρ₂ ρ₁₂ → RA₁₂' (fst (fst ρ₁)) (fst (fst ρ₂)) (fst (fst ρ₁₂))} {R₂₃ = λ ρ₂ ρ₃ ρ₂₃ → RA₂₃' (fst (fst ρ₂)) (fst (fst ρ₃)) (fst (fst ρ₂₃))} {R₁₃ = λ ρ₁ ρ₃ ρ₁₃ → RA₁₃' (fst (fst ρ₁)) (fst (fst ρ₃)) (fst (fst ρ₁₃))} {R₁₂' = λ ρ₁ ρ₂ ρ₁₂ → RA₁₂ (s₁ (fst (fst ρ₁))) (s₂ (fst (fst ρ₂))) (s₁₂ (fst (fst ρ₁)) (fst (fst ρ₂)) (fst (fst ρ₁₂)))} {R₂₃' = λ ρ₂ ρ₃ ρ₂₃ → RA₂₃ (s₂ (fst (fst ρ₂))) (s₃ (fst (fst ρ₃))) (s₂₃ (fst (fst ρ₂)) (fst (fst ρ₃)) (fst (fst ρ₂₃)))} {R₁₃' = λ ρ₁ ρ₃ ρ₁₃ → RA₁₃ (s₁ (fst (fst ρ₁))) (s₃ (fst (fst ρ₃))) (s₁₃ (fst (fst ρ₁)) (fst (fst ρ₃)) (fst (fst ρ₁₃)))} X₁ X₂ X₃ X₁₂ X₂₃ X₁₃ (λ ρ₁ ρ₂ ρ₃ ρ₁₂ ρ₂₃ ρ₁₃ ρᵀ → TA (s₁ (fst (fst ρ₁))) (s₂ (fst (fst ρ₂))) (s₃ (fst (fst ρ₃))) (s₁₂ (fst (fst ρ₁)) (fst (fst ρ₂)) (fst (fst ρ₁₂))) (s₂₃ (fst (fst ρ₂)) (fst (fst ρ₃)) (fst (fst ρ₂₃))) (s₁₃ (fst (fst ρ₁)) (fst (fst ρ₃)) (fst (fst ρ₁₃))) (sᵀ (fst (fst ρ₁)) (fst (fst ρ₂)) (fst (fst ρ₃)) (fst (fst ρ₁₂)) (fst (fst ρ₂₃)) (fst (fst ρ₁₃)) (fst (fst ρᵀ))))))
      (Y₁ : (λ (ρ : Σ (Σ Δ₁ FA₁') (λ p → a₁' (fst p) ≡ snd p)) → a₁' (fst (fst ρ)) ≡ snd (fst ρ)) ≡ᶠ (λ ρ → a₁ (s₁ (fst (fst ρ))) ≡ coeᶠ (hap X₁ ρ) (snd (fst ρ))))
      (Y₂ : (λ (ρ : Σ (Σ Δ₂ FA₂') (λ p → a₂' (fst p) ≡ snd p)) → a₂' (fst (fst ρ)) ≡ snd (fst ρ)) ≡ᶠ (λ ρ → a₂ (s₂ (fst (fst ρ))) ≡ coeᶠ (hap X₂ ρ) (snd (fst ρ))))
      (Y₃ : (λ (ρ : Σ (Σ Δ₃ FA₃') (λ p → a₃' (fst p) ≡ snd p)) → a₃' (fst (fst ρ)) ≡ snd (fst ρ)) ≡ᶠ (λ ρ → a₃ (s₃ (fst (fst ρ))) ≡ coeᶠ (hap X₃ ρ) (snd (fst ρ))))
      (Y₁₂ : _≡ᶠ_ {A = RelF (BPR RA₁₂' a₁₂') (λ ρ → a₁' (fst (fst ρ)) ≡ snd (fst ρ)) (λ ρ → a₂' (fst (fst ρ)) ≡ snd (fst ρ))} (λ ρ₁ ρ₂ ρ₁₂ q₁ q₂ → PathOver2 (RA₁₂' (fst (fst ρ₁)) (fst (fst ρ₂)) (fst (fst ρ₁₂))) q₁ q₂ (a₁₂' (fst (fst ρ₁)) (fst (fst ρ₂)) (fst (fst ρ₁₂))) (snd (fst ρ₁₂))) (rx Y₁ Y₂ (λ ρ₁ ρ₂ ρ₁₂ q₁ q₂ → PathOver2 (RA₁₂ (s₁ (fst (fst ρ₁))) (s₂ (fst (fst ρ₂))) (s₁₂ (fst (fst ρ₁)) (fst (fst ρ₂)) (fst (fst ρ₁₂)))) q₁ q₂ (a₁₂ (s₁ (fst (fst ρ₁))) (s₂ (fst (fst ρ₂))) (s₁₂ (fst (fst ρ₁)) (fst (fst ρ₂)) (fst (fst ρ₁₂)))) (coeᶠ (hap5 X₁₂ ρ₁ ρ₂ ρ₁₂ (snd (fst ρ₁)) (snd (fst ρ₂))) (snd (fst ρ₁₂))))))
      (Y₂₃ : _≡ᶠ_ {A = RelF (BPR RA₂₃' a₂₃') (λ ρ → a₂' (fst (fst ρ)) ≡ snd (fst ρ)) (λ ρ → a₃' (fst (fst ρ)) ≡ snd (fst ρ))} (λ ρ₂ ρ₃ ρ₂₃ q₂ q₃ → PathOver2 (RA₂₃' (fst (fst ρ₂)) (fst (fst ρ₃)) (fst (fst ρ₂₃))) q₂ q₃ (a₂₃' (fst (fst ρ₂)) (fst (fst ρ₃)) (fst (fst ρ₂₃))) (snd (fst ρ₂₃))) (rx Y₂ Y₃ (λ ρ₂ ρ₃ ρ₂₃ q₂ q₃ → PathOver2 (RA₂₃ (s₂ (fst (fst ρ₂))) (s₃ (fst (fst ρ₃))) (s₂₃ (fst (fst ρ₂)) (fst (fst ρ₃)) (fst (fst ρ₂₃)))) q₂ q₃ (a₂₃ (s₂ (fst (fst ρ₂))) (s₃ (fst (fst ρ₃))) (s₂₃ (fst (fst ρ₂)) (fst (fst ρ₃)) (fst (fst ρ₂₃)))) (coeᶠ (hap5 X₂₃ ρ₂ ρ₃ ρ₂₃ (snd (fst ρ₂)) (snd (fst ρ₃))) (snd (fst ρ₂₃))))))
      (Y₁₃ : _≡ᶠ_ {A = RelF (BPR RA₁₃' a₁₃') (λ ρ → a₁' (fst (fst ρ)) ≡ snd (fst ρ)) (λ ρ → a₃' (fst (fst ρ)) ≡ snd (fst ρ))} (λ ρ₁ ρ₃ ρ₁₃ q₁ q₃ → PathOver2 (RA₁₃' (fst (fst ρ₁)) (fst (fst ρ₃)) (fst (fst ρ₁₃))) q₁ q₃ (a₁₃' (fst (fst ρ₁)) (fst (fst ρ₃)) (fst (fst ρ₁₃))) (snd (fst ρ₁₃))) (rx Y₁ Y₃ (λ ρ₁ ρ₃ ρ₁₃ q₁ q₃ → PathOver2 (RA₁₃ (s₁ (fst (fst ρ₁))) (s₃ (fst (fst ρ₃))) (s₁₃ (fst (fst ρ₁)) (fst (fst ρ₃)) (fst (fst ρ₁₃)))) q₁ q₃ (a₁₃ (s₁ (fst (fst ρ₁))) (s₃ (fst (fst ρ₃))) (s₁₃ (fst (fst ρ₁)) (fst (fst ρ₃)) (fst (fst ρ₁₃)))) (coeᶠ (hap5 X₁₃ ρ₁ ρ₃ ρ₁₃ (snd (fst ρ₁)) (snd (fst ρ₃))) (snd (fst ρ₁₃))))))
      (Yᵀ : _≡ᶠ_ {A = TriF (BPT Δᵀ TA' aᵀ') (λ ρ → a₁' (fst (fst ρ)) ≡ snd (fst ρ)) (λ ρ → a₂' (fst (fst ρ)) ≡ snd (fst ρ)) (λ ρ → a₃' (fst (fst ρ)) ≡ snd (fst ρ)) (λ ρ₁ ρ₂ ρ₁₂ q₁ q₂ → PathOver2 (RA₁₂' (fst (fst ρ₁)) (fst (fst ρ₂)) (fst (fst ρ₁₂))) q₁ q₂ (a₁₂' (fst (fst ρ₁)) (fst (fst ρ₂)) (fst (fst ρ₁₂))) (snd (fst ρ₁₂))) (λ ρ₂ ρ₃ ρ₂₃ q₂ q₃ → PathOver2 (RA₂₃' (fst (fst ρ₂)) (fst (fst ρ₃)) (fst (fst ρ₂₃))) q₂ q₃ (a₂₃' (fst (fst ρ₂)) (fst (fst ρ₃)) (fst (fst ρ₂₃))) (snd (fst ρ₂₃))) (λ ρ₁ ρ₃ ρ₁₃ q₁ q₃ → PathOver2 (RA₁₃' (fst (fst ρ₁)) (fst (fst ρ₃)) (fst (fst ρ₁₃))) q₁ q₃ (a₁₃' (fst (fst ρ₁)) (fst (fst ρ₃)) (fst (fst ρ₁₃))) (snd (fst ρ₁₃)))} (λ ρ₁ ρ₂ ρ₃ ρ₁₂ ρ₂₃ ρ₁₃ ρᵀ q₁ q₂ q₃ q₁₂ q₂₃ q₁₃ → PO3 (TA' (fst (fst ρ₁)) (fst (fst ρ₂)) (fst (fst ρ₃)) (fst (fst ρ₁₂)) (fst (fst ρ₂₃)) (fst (fst ρ₁₃)) (fst (fst ρᵀ))) q₁ q₂ q₃ q₁₂ q₂₃ q₁₃ (aᵀ' (fst (fst ρ₁)) (fst (fst ρ₂)) (fst (fst ρ₃)) (fst (fst ρ₁₂)) (fst (fst ρ₂₃)) (fst (fst ρ₁₃)) (fst (fst ρᵀ))) (snd (fst ρᵀ))) (rxT {Xᵀ = BPT Δᵀ TA' aᵀ'} {F₁ = λ ρ → a₁' (fst (fst ρ)) ≡ snd (fst ρ)} {G₁ = λ ρ → a₁ (s₁ (fst (fst ρ))) ≡ coeᶠ (hap X₁ ρ) (snd (fst ρ))} {F₂ = λ ρ → a₂' (fst (fst ρ)) ≡ snd (fst ρ)} {G₂ = λ ρ → a₂ (s₂ (fst (fst ρ))) ≡ coeᶠ (hap X₂ ρ) (snd (fst ρ))} {F₃ = λ ρ → a₃' (fst (fst ρ)) ≡ snd (fst ρ)} {G₃ = λ ρ → a₃ (s₃ (fst (fst ρ))) ≡ coeᶠ (hap X₃ ρ) (snd (fst ρ))} {R₁₂ = λ ρ₁ ρ₂ ρ₁₂ q₁ q₂ → PathOver2 (RA₁₂' (fst (fst ρ₁)) (fst (fst ρ₂)) (fst (fst ρ₁₂))) q₁ q₂ (a₁₂' (fst (fst ρ₁)) (fst (fst ρ₂)) (fst (fst ρ₁₂))) (snd (fst ρ₁₂))} {R₂₃ = λ ρ₂ ρ₃ ρ₂₃ q₂ q₃ → PathOver2 (RA₂₃' (fst (fst ρ₂)) (fst (fst ρ₃)) (fst (fst ρ₂₃))) q₂ q₃ (a₂₃' (fst (fst ρ₂)) (fst (fst ρ₃)) (fst (fst ρ₂₃))) (snd (fst ρ₂₃))} {R₁₃ = λ ρ₁ ρ₃ ρ₁₃ q₁ q₃ → PathOver2 (RA₁₃' (fst (fst ρ₁)) (fst (fst ρ₃)) (fst (fst ρ₁₃))) q₁ q₃ (a₁₃' (fst (fst ρ₁)) (fst (fst ρ₃)) (fst (fst ρ₁₃))) (snd (fst ρ₁₃))} {R₁₂' = λ ρ₁ ρ₂ ρ₁₂ q₁ q₂ → PathOver2 (RA₁₂ (s₁ (fst (fst ρ₁))) (s₂ (fst (fst ρ₂))) (s₁₂ (fst (fst ρ₁)) (fst (fst ρ₂)) (fst (fst ρ₁₂)))) q₁ q₂ (a₁₂ (s₁ (fst (fst ρ₁))) (s₂ (fst (fst ρ₂))) (s₁₂ (fst (fst ρ₁)) (fst (fst ρ₂)) (fst (fst ρ₁₂)))) (coeᶠ (hap5 X₁₂ ρ₁ ρ₂ ρ₁₂ (snd (fst ρ₁)) (snd (fst ρ₂))) (snd (fst ρ₁₂)))} {R₂₃' = λ ρ₂ ρ₃ ρ₂₃ q₂ q₃ → PathOver2 (RA₂₃ (s₂ (fst (fst ρ₂))) (s₃ (fst (fst ρ₃))) (s₂₃ (fst (fst ρ₂)) (fst (fst ρ₃)) (fst (fst ρ₂₃)))) q₂ q₃ (a₂₃ (s₂ (fst (fst ρ₂))) (s₃ (fst (fst ρ₃))) (s₂₃ (fst (fst ρ₂)) (fst (fst ρ₃)) (fst (fst ρ₂₃)))) (coeᶠ (hap5 X₂₃ ρ₂ ρ₃ ρ₂₃ (snd (fst ρ₂)) (snd (fst ρ₃))) (snd (fst ρ₂₃)))} {R₁₃' = λ ρ₁ ρ₃ ρ₁₃ q₁ q₃ → PathOver2 (RA₁₃ (s₁ (fst (fst ρ₁))) (s₃ (fst (fst ρ₃))) (s₁₃ (fst (fst ρ₁)) (fst (fst ρ₃)) (fst (fst ρ₁₃)))) q₁ q₃ (a₁₃ (s₁ (fst (fst ρ₁))) (s₃ (fst (fst ρ₃))) (s₁₃ (fst (fst ρ₁)) (fst (fst ρ₃)) (fst (fst ρ₁₃)))) (coeᶠ (hap5 X₁₃ ρ₁ ρ₃ ρ₁₃ (snd (fst ρ₁)) (snd (fst ρ₃))) (snd (fst ρ₁₃)))} Y₁ Y₂ Y₃ Y₁₂ Y₂₃ Y₁₃ (λ ρ₁ ρ₂ ρ₃ ρ₁₂ ρ₂₃ ρ₁₃ ρᵀ q₁ q₂ q₃ q₁₂ q₂₃ q₁₃ → PO3 (TA (s₁ (fst (fst ρ₁))) (s₂ (fst (fst ρ₂))) (s₃ (fst (fst ρ₃))) (s₁₂ (fst (fst ρ₁)) (fst (fst ρ₂)) (fst (fst ρ₁₂))) (s₂₃ (fst (fst ρ₂)) (fst (fst ρ₃)) (fst (fst ρ₂₃))) (s₁₃ (fst (fst ρ₁)) (fst (fst ρ₃)) (fst (fst ρ₁₃))) (sᵀ (fst (fst ρ₁)) (fst (fst ρ₂)) (fst (fst ρ₃)) (fst (fst ρ₁₂)) (fst (fst ρ₂₃)) (fst (fst ρ₁₃)) (fst (fst ρᵀ)))) q₁ q₂ q₃ q₁₂ q₂₃ q₁₃ (aᵀ (s₁ (fst (fst ρ₁))) (s₂ (fst (fst ρ₂))) (s₃ (fst (fst ρ₃))) (s₁₂ (fst (fst ρ₁)) (fst (fst ρ₂)) (fst (fst ρ₁₂))) (s₂₃ (fst (fst ρ₂)) (fst (fst ρ₃)) (fst (fst ρ₂₃))) (s₁₃ (fst (fst ρ₁)) (fst (fst ρ₃)) (fst (fst ρ₁₃))) (sᵀ (fst (fst ρ₁)) (fst (fst ρ₂)) (fst (fst ρ₃)) (fst (fst ρ₁₂)) (fst (fst ρ₂₃)) (fst (fst ρ₁₃)) (fst (fst ρᵀ)))) (coeᶠ (hapT Xᵀ ρ₁ ρ₂ ρ₃ ρ₁₂ ρ₂₃ ρ₁₃ ρᵀ (snd (fst ρ₁)) (snd (fst ρ₂)) (snd (fst ρ₃)) (snd (fst ρ₁₂)) (snd (fst ρ₂₃)) (snd (fst ρ₁₃))) (snd (fst ρᵀ))))))
      -- the morphism of based path spaces, with its standard form
      {τ₁ : Σ (Σ Δ₁ FA₁') (λ p → a₁' (fst p) ≡ snd p) → Σ (Σ Γ₁ FA₁) (λ p → a₁ (fst p) ≡ snd p)}
      {τ₂ : Σ (Σ Δ₂ FA₂') (λ p → a₂' (fst p) ≡ snd p) → Σ (Σ Γ₂ FA₂) (λ p → a₂ (fst p) ≡ snd p)}
      {τ₃ : Σ (Σ Δ₃ FA₃') (λ p → a₃' (fst p) ≡ snd p) → Σ (Σ Γ₃ FA₃) (λ p → a₃ (fst p) ≡ snd p)} {τ₁₂ : SubR (BPR RA₁₂' a₁₂') (BPR RA₁₂ a₁₂) τ₁ τ₂}
      {τ₂₃ : SubR (BPR RA₂₃' a₂₃') (BPR RA₂₃ a₂₃) τ₂ τ₃} {τ₁₃ : SubR (BPR RA₁₃' a₁₃') (BPR RA₁₃ a₁₃) τ₁ τ₃}
      {τᵀ : SubT (BPT Δᵀ TA' aᵀ') (BPT Γᵀ TA aᵀ) τ₁ τ₂ τ₃ τ₁₂ τ₂₃ τ₁₃} (Eτ₁ : τ₁ ≡ᶠ (λ ρ → (s₁ (fst (fst ρ)) , coeᶠ (hap X₁ ρ) (snd (fst ρ))) , coeᶠ (hap Y₁ ρ) (snd ρ)))
      (Eτ₂ : τ₂ ≡ᶠ (λ ρ → (s₂ (fst (fst ρ)) , coeᶠ (hap X₂ ρ) (snd (fst ρ))) , coeᶠ (hap Y₂ ρ) (snd ρ)))
      (Eτ₃ : τ₃ ≡ᶠ (λ ρ → (s₃ (fst (fst ρ)) , coeᶠ (hap X₃ ρ) (snd (fst ρ))) , coeᶠ (hap Y₃ ρ) (snd ρ)))
      (Eτ₁₂ : coeS {Xᵣ = BPR RA₁₂' a₁₂'} {Yᵣ = BPR RA₁₂ a₁₂} Eτ₁ Eτ₂ τ₁₂ ≡ᶠ (λ ρ₁ ρ₂ ρ₁₂ → (s₁₂ (fst (fst ρ₁)) (fst (fst ρ₂)) (fst (fst ρ₁₂)) , coeᶠ (hap5 X₁₂ ρ₁ ρ₂ ρ₁₂ (snd (fst ρ₁)) (snd (fst ρ₂))) (snd (fst ρ₁₂))) , coeᶠ (hap5 Y₁₂ ρ₁ ρ₂ ρ₁₂ (snd ρ₁) (snd ρ₂)) (snd ρ₁₂)))
      (Eτ₂₃ : coeS {Xᵣ = BPR RA₂₃' a₂₃'} {Yᵣ = BPR RA₂₃ a₂₃} Eτ₂ Eτ₃ τ₂₃ ≡ᶠ (λ ρ₂ ρ₃ ρ₂₃ → (s₂₃ (fst (fst ρ₂)) (fst (fst ρ₃)) (fst (fst ρ₂₃)) , coeᶠ (hap5 X₂₃ ρ₂ ρ₃ ρ₂₃ (snd (fst ρ₂)) (snd (fst ρ₃))) (snd (fst ρ₂₃))) , coeᶠ (hap5 Y₂₃ ρ₂ ρ₃ ρ₂₃ (snd ρ₂) (snd ρ₃)) (snd ρ₂₃)))
      (Eτ₁₃ : coeS {Xᵣ = BPR RA₁₃' a₁₃'} {Yᵣ = BPR RA₁₃ a₁₃} Eτ₁ Eτ₃ τ₁₃ ≡ᶠ (λ ρ₁ ρ₃ ρ₁₃ → (s₁₃ (fst (fst ρ₁)) (fst (fst ρ₃)) (fst (fst ρ₁₃)) , coeᶠ (hap5 X₁₃ ρ₁ ρ₃ ρ₁₃ (snd (fst ρ₁)) (snd (fst ρ₃))) (snd (fst ρ₁₃))) , coeᶠ (hap5 Y₁₃ ρ₁ ρ₃ ρ₁₃ (snd ρ₁) (snd ρ₃)) (snd ρ₁₃)))
      (Eτᵀ : coeST {Xᵀ = BPT Δᵀ TA' aᵀ'} {Yᵀ = BPT Γᵀ TA aᵀ} Eτ₁ Eτ₂ Eτ₃ Eτ₁₂ Eτ₂₃ Eτ₁₃ τᵀ ≡ᶠ (λ ρ₁ ρ₂ ρ₃ ρ₁₂ ρ₂₃ ρ₁₃ ρᵀ → (sᵀ (fst (fst ρ₁)) (fst (fst ρ₂)) (fst (fst ρ₃)) (fst (fst ρ₁₂)) (fst (fst ρ₂₃)) (fst (fst ρ₁₃)) (fst (fst ρᵀ)) , (coeᶠ (hapT Xᵀ ρ₁ ρ₂ ρ₃ ρ₁₂ ρ₂₃ ρ₁₃ ρᵀ (snd (fst ρ₁)) (snd (fst ρ₂)) (snd (fst ρ₃)) (snd (fst ρ₁₂)) (snd (fst ρ₂₃)) (snd (fst ρ₁₃))) (snd (fst ρᵀ)))) , coeᶠ (hapT Yᵀ ρ₁ ρ₂ ρ₃ ρ₁₂ ρ₂₃ ρ₁₃ ρᵀ (snd ρ₁) (snd ρ₂) (snd ρ₃) (snd ρ₁₂) (snd ρ₂₃) (snd ρ₁₃)) (snd ρᵀ)))
      -- the morphism of motives and base cases
      (eC₁ : FC₁' ≡ᶠ (λ ρ → FC₁ (τ₁ ρ))) (eC₂ : FC₂' ≡ᶠ (λ ρ → FC₂ (τ₂ ρ))) (eC₃ : FC₃' ≡ᶠ (λ ρ → FC₃ (τ₃ ρ)))
      (eC₁₂ : RC₁₂' ≡ᶠ rx eC₁ eC₂ (λ ρ₁ ρ₂ ρ₁₂ → RC₁₂ (τ₁ ρ₁) (τ₂ ρ₂) (τ₁₂ ρ₁ ρ₂ ρ₁₂))) (eC₂₃ : RC₂₃' ≡ᶠ rx eC₂ eC₃ (λ ρ₂ ρ₃ ρ₂₃ → RC₂₃ (τ₂ ρ₂) (τ₃ ρ₃) (τ₂₃ ρ₂ ρ₃ ρ₂₃)))
      (eC₁₃ : RC₁₃' ≡ᶠ rx eC₁ eC₃ (λ ρ₁ ρ₃ ρ₁₃ → RC₁₃ (τ₁ ρ₁) (τ₃ ρ₃) (τ₁₃ ρ₁ ρ₃ ρ₁₃)))
      (eCᵀ : TC' ≡ᶠ rxT eC₁ eC₂ eC₃ eC₁₂ eC₂₃ eC₁₃ (λ ρ₁ ρ₂ ρ₃ ρ₁₂ ρ₂₃ ρ₁₃ ρᵀ → TC (τ₁ ρ₁) (τ₂ ρ₂) (τ₃ ρ₃) (τ₁₂ ρ₁ ρ₂ ρ₁₂) (τ₂₃ ρ₂ ρ₃ ρ₂₃) (τ₁₃ ρ₁ ρ₃ ρ₁₃) (τᵀ ρ₁ ρ₂ ρ₃ ρ₁₂ ρ₂₃ ρ₁₃ ρᵀ)))
      (eD₁ : FD₁' ≡ᶠ (λ δ → FD₁ (s₁ δ))) (eD₂ : FD₂' ≡ᶠ (λ δ → FD₂ (s₂ δ))) (eD₃ : FD₃' ≡ᶠ (λ δ → FD₃ (s₃ δ)))
      (eD₁₂ : RD₁₂' ≡ᶠ rx eD₁ eD₂ (λ δ₁ δ₂ δ₁₂ → RD₁₂ (s₁ δ₁) (s₂ δ₂) (s₁₂ δ₁ δ₂ δ₁₂))) (eD₂₃ : RD₂₃' ≡ᶠ rx eD₂ eD₃ (λ δ₂ δ₃ δ₂₃ → RD₂₃ (s₂ δ₂) (s₃ δ₃) (s₂₃ δ₂ δ₃ δ₂₃)))
      (eD₁₃ : RD₁₃' ≡ᶠ rx eD₁ eD₃ (λ δ₁ δ₃ δ₁₃ → RD₁₃ (s₁ δ₁) (s₃ δ₃) (s₁₃ δ₁ δ₃ δ₁₃)))
      (eDᵀ : TD' ≡ᶠ rxT eD₁ eD₂ eD₃ eD₁₂ eD₂₃ eD₁₃ (λ δ₁ δ₂ δ₃ δ₁₂ δ₂₃ δ₁₃ δᵀ → TD (s₁ δ₁) (s₂ δ₂) (s₃ δ₃) (s₁₂ δ₁ δ₂ δ₁₂) (s₂₃ δ₂ δ₃ δ₂₃) (s₁₃ δ₁ δ₃ δ₁₃) (sᵀ δ₁ δ₂ δ₃ δ₁₂ δ₂₃ δ₁₃ δᵀ)))
      (ed₁ : (λ δ → coeᶠ (hap eD₁ δ) (d₁' δ)) ≡ᶠ (λ δ → d₁ (s₁ δ))) (ed₂ : (λ δ → coeᶠ (hap eD₂ δ) (d₂' δ)) ≡ᶠ (λ δ → d₂ (s₂ δ)))
      (ed₃ : (λ δ → coeᶠ (hap eD₃ δ) (d₃' δ)) ≡ᶠ (λ δ → d₃ (s₃ δ)))
      (ed₁₂ : coeT {Xᵣ = Δ₁₂} {R = λ δ₁ δ₂ δ₁₂ → RD₁₂ (s₁ δ₁) (s₂ δ₂) (s₁₂ δ₁ δ₂ δ₁₂)} ed₁ ed₂ (λ δ₁ δ₂ δ₁₂ → coeᶠ (hap5 eD₁₂ δ₁ δ₂ δ₁₂ (d₁' δ₁) (d₂' δ₂)) (d₁₂' δ₁ δ₂ δ₁₂)) ≡ᶠ (λ δ₁ δ₂ δ₁₂ → d₁₂ (s₁ δ₁) (s₂ δ₂) (s₁₂ δ₁ δ₂ δ₁₂)))
      (ed₂₃ : coeT {Xᵣ = Δ₂₃} {R = λ δ₂ δ₃ δ₂₃ → RD₂₃ (s₂ δ₂) (s₃ δ₃) (s₂₃ δ₂ δ₃ δ₂₃)} ed₂ ed₃ (λ δ₂ δ₃ δ₂₃ → coeᶠ (hap5 eD₂₃ δ₂ δ₃ δ₂₃ (d₂' δ₂) (d₃' δ₃)) (d₂₃' δ₂ δ₃ δ₂₃)) ≡ᶠ (λ δ₂ δ₃ δ₂₃ → d₂₃ (s₂ δ₂) (s₃ δ₃) (s₂₃ δ₂ δ₃ δ₂₃)))
      (ed₁₃ : coeT {Xᵣ = Δ₁₃} {R = λ δ₁ δ₃ δ₁₃ → RD₁₃ (s₁ δ₁) (s₃ δ₃) (s₁₃ δ₁ δ₃ δ₁₃)} ed₁ ed₃ (λ δ₁ δ₃ δ₁₃ → coeᶠ (hap5 eD₁₃ δ₁ δ₃ δ₁₃ (d₁' δ₁) (d₃' δ₃)) (d₁₃' δ₁ δ₃ δ₁₃)) ≡ᶠ (λ δ₁ δ₃ δ₁₃ → d₁₃ (s₁ δ₁) (s₃ δ₃) (s₁₃ δ₁ δ₃ δ₁₃)))
      (edᵀ : coeTT {Xᵀ = Δᵀ} {T = λ δ₁ δ₂ δ₃ δ₁₂ δ₂₃ δ₁₃ δᵀ → TD (s₁ δ₁) (s₂ δ₂) (s₃ δ₃) (s₁₂ δ₁ δ₂ δ₁₂) (s₂₃ δ₂ δ₃ δ₂₃) (s₁₃ δ₁ δ₃ δ₁₃) (sᵀ δ₁ δ₂ δ₃ δ₁₂ δ₂₃ δ₁₃ δᵀ)} ed₁ ed₂ ed₃ ed₁₂ ed₂₃ ed₁₃ (λ δ₁ δ₂ δ₃ δ₁₂ δ₂₃ δ₁₃ δᵀ → coeᶠ (hapT eDᵀ δ₁ δ₂ δ₃ δ₁₂ δ₂₃ δ₁₃ δᵀ (d₁' δ₁) (d₂' δ₂) (d₃' δ₃) (d₁₂' δ₁ δ₂ δ₁₂) (d₂₃' δ₂ δ₃ δ₂₃) (d₁₃' δ₁ δ₃ δ₁₃)) (dᵀ' δ₁ δ₂ δ₃ δ₁₂ δ₂₃ δ₁₃ δᵀ)) ≡ᶠ (λ δ₁ δ₂ δ₃ δ₁₂ δ₂₃ δ₁₃ δᵀ → dᵀ (s₁ δ₁) (s₂ δ₂) (s₃ δ₃) (s₁₂ δ₁ δ₂ δ₁₂) (s₂₃ δ₂ δ₃ δ₂₃) (s₁₃ δ₁ δ₃ δ₁₃) (sᵀ δ₁ δ₂ δ₃ δ₁₂ δ₂₃ δ₁₃ δᵀ)))
      -- the J-witnesses over Γ, with their standard form
      {j₁ : (ρ : Σ (Σ Γ₁ FA₁) (λ p → a₁ (fst p) ≡ snd p)) → FC₁ ρ} {j₂ : (ρ : Σ (Σ Γ₂ FA₂) (λ p → a₂ (fst p) ≡ snd p)) → FC₂ ρ}
      {j₃ : (ρ : Σ (Σ Γ₃ FA₃) (λ p → a₃ (fst p) ≡ snd p)) → FC₃ ρ} {j₁₂ : TmR (BPR RA₁₂ a₁₂) RC₁₂ j₁ j₂} {j₂₃ : TmR (BPR RA₂₃ a₂₃) RC₂₃ j₂ j₃}
      {j₁₃ : TmR (BPR RA₁₃ a₁₃) RC₁₃ j₁ j₃} {jᵀ : TmT (BPT Γᵀ TA aᵀ) TC j₁ j₂ j₃ j₁₂ j₂₃ j₁₃}
      (Ej₁ : j₁ ≡ᶠ (λ ρ → Jstd (λ z r → FC₁ ((fst (fst ρ) , z) , r)) (coeᶠ (hap e₀₁ (fst (fst ρ))) (d₁ (fst (fst ρ)))) (snd ρ)))
      (Ej₂ : j₂ ≡ᶠ (λ ρ → Jstd (λ z r → FC₂ ((fst (fst ρ) , z) , r)) (coeᶠ (hap e₀₂ (fst (fst ρ))) (d₂ (fst (fst ρ)))) (snd ρ)))
      (Ej₃ : j₃ ≡ᶠ (λ ρ → Jstd (λ z r → FC₃ ((fst (fst ρ) , z) , r)) (coeᶠ (hap e₀₃ (fst (fst ρ))) (d₃ (fst (fst ρ)))) (snd ρ)))
      (Ej₁₂ : coeT {Xᵣ = BPR RA₁₂ a₁₂} {R = RC₁₂} Ej₁ Ej₂ j₁₂ ≡ᶠ (λ ρ₁ ρ₂ ρ₁₂ → JR (RA₁₂ (fst (fst ρ₁)) (fst (fst ρ₂)) (fst (fst ρ₁₂))) (a₁₂ (fst (fst ρ₁)) (fst (fst ρ₂)) (fst (fst ρ₁₂))) (λ z r → FC₁ ((fst (fst ρ₁) , z) , r)) (λ z r → FC₂ ((fst (fst ρ₂) , z) , r)) (λ z₁ z₂ z₁₂ r₁ r₂ r₁₂ c₁ c₂ → RC₁₂ ((fst (fst ρ₁) , z₁) , r₁) ((fst (fst ρ₂) , z₂) , r₂) ((fst (fst ρ₁₂) , z₁₂) , r₁₂) c₁ c₂) (coeᶠ (hap5 e₀₁₂ (fst (fst ρ₁)) (fst (fst ρ₂)) (fst (fst ρ₁₂)) (d₁ (fst (fst ρ₁))) (d₂ (fst (fst ρ₂)))) (d₁₂ (fst (fst ρ₁)) (fst (fst ρ₂)) (fst (fst ρ₁₂)))) (snd ρ₁) (snd ρ₂) (snd ρ₁₂)))
      (Ej₂₃ : coeT {Xᵣ = BPR RA₂₃ a₂₃} {R = RC₂₃} Ej₂ Ej₃ j₂₃ ≡ᶠ (λ ρ₂ ρ₃ ρ₂₃ → JR (RA₂₃ (fst (fst ρ₂)) (fst (fst ρ₃)) (fst (fst ρ₂₃))) (a₂₃ (fst (fst ρ₂)) (fst (fst ρ₃)) (fst (fst ρ₂₃))) (λ z r → FC₂ ((fst (fst ρ₂) , z) , r)) (λ z r → FC₃ ((fst (fst ρ₃) , z) , r)) (λ z₂ z₃ z₂₃ r₂ r₃ r₂₃ c₂ c₃ → RC₂₃ ((fst (fst ρ₂) , z₂) , r₂) ((fst (fst ρ₃) , z₃) , r₃) ((fst (fst ρ₂₃) , z₂₃) , r₂₃) c₂ c₃) (coeᶠ (hap5 e₀₂₃ (fst (fst ρ₂)) (fst (fst ρ₃)) (fst (fst ρ₂₃)) (d₂ (fst (fst ρ₂))) (d₃ (fst (fst ρ₃)))) (d₂₃ (fst (fst ρ₂)) (fst (fst ρ₃)) (fst (fst ρ₂₃)))) (snd ρ₂) (snd ρ₃) (snd ρ₂₃)))
      (Ej₁₃ : coeT {Xᵣ = BPR RA₁₃ a₁₃} {R = RC₁₃} Ej₁ Ej₃ j₁₃ ≡ᶠ (λ ρ₁ ρ₃ ρ₁₃ → JR (RA₁₃ (fst (fst ρ₁)) (fst (fst ρ₃)) (fst (fst ρ₁₃))) (a₁₃ (fst (fst ρ₁)) (fst (fst ρ₃)) (fst (fst ρ₁₃))) (λ z r → FC₁ ((fst (fst ρ₁) , z) , r)) (λ z r → FC₃ ((fst (fst ρ₃) , z) , r)) (λ z₁ z₃ z₁₃ r₁ r₃ r₁₃ c₁ c₃ → RC₁₃ ((fst (fst ρ₁) , z₁) , r₁) ((fst (fst ρ₃) , z₃) , r₃) ((fst (fst ρ₁₃) , z₁₃) , r₁₃) c₁ c₃) (coeᶠ (hap5 e₀₁₃ (fst (fst ρ₁)) (fst (fst ρ₃)) (fst (fst ρ₁₃)) (d₁ (fst (fst ρ₁))) (d₃ (fst (fst ρ₃)))) (d₁₃ (fst (fst ρ₁)) (fst (fst ρ₃)) (fst (fst ρ₁₃)))) (snd ρ₁) (snd ρ₃) (snd ρ₁₃)))
      (Ejᵀ : coeTT {Xᵀ = BPT Γᵀ TA aᵀ} {T = TC} Ej₁ Ej₂ Ej₃ Ej₁₂ Ej₂₃ Ej₁₃ jᵀ ≡ᶠ JcT TA aᵀ RC₁₂ RC₂₃ RC₁₃ TC e₀₁ e₀₂ e₀₃ e₀₁₂ e₀₂₃ e₀₁₃ e₀ᵀ dᵀ)
      -- the J-witnesses over Δ, with their standard form
      {j₁' : (ρ : Σ (Σ Δ₁ FA₁') (λ p → a₁' (fst p) ≡ snd p)) → FC₁' ρ} {j₂' : (ρ : Σ (Σ Δ₂ FA₂') (λ p → a₂' (fst p) ≡ snd p)) → FC₂' ρ}
      {j₃' : (ρ : Σ (Σ Δ₃ FA₃') (λ p → a₃' (fst p) ≡ snd p)) → FC₃' ρ} {j₁₂' : TmR (BPR RA₁₂' a₁₂') RC₁₂' j₁' j₂'} {j₂₃' : TmR (BPR RA₂₃' a₂₃') RC₂₃' j₂' j₃'}
      {j₁₃' : TmR (BPR RA₁₃' a₁₃') RC₁₃' j₁' j₃'} {jᵀ' : TmT (BPT Δᵀ TA' aᵀ') TC' j₁' j₂' j₃' j₁₂' j₂₃' j₁₃'}
      (Ej₁' : j₁' ≡ᶠ (λ ρ → Jstd (λ z r → FC₁' ((fst (fst ρ) , z) , r)) (coeᶠ (hap e₀₁' (fst (fst ρ))) (d₁' (fst (fst ρ)))) (snd ρ)))
      (Ej₂' : j₂' ≡ᶠ (λ ρ → Jstd (λ z r → FC₂' ((fst (fst ρ) , z) , r)) (coeᶠ (hap e₀₂' (fst (fst ρ))) (d₂' (fst (fst ρ)))) (snd ρ)))
      (Ej₃' : j₃' ≡ᶠ (λ ρ → Jstd (λ z r → FC₃' ((fst (fst ρ) , z) , r)) (coeᶠ (hap e₀₃' (fst (fst ρ))) (d₃' (fst (fst ρ)))) (snd ρ)))
      (Ej₁₂' : coeT {Xᵣ = BPR RA₁₂' a₁₂'} {R = RC₁₂'} Ej₁' Ej₂' j₁₂' ≡ᶠ (λ ρ₁ ρ₂ ρ₁₂ → JR (RA₁₂' (fst (fst ρ₁)) (fst (fst ρ₂)) (fst (fst ρ₁₂))) (a₁₂' (fst (fst ρ₁)) (fst (fst ρ₂)) (fst (fst ρ₁₂))) (λ z r → FC₁' ((fst (fst ρ₁) , z) , r)) (λ z r → FC₂' ((fst (fst ρ₂) , z) , r)) (λ z₁ z₂ z₁₂ r₁ r₂ r₁₂ c₁ c₂ → RC₁₂' ((fst (fst ρ₁) , z₁) , r₁) ((fst (fst ρ₂) , z₂) , r₂) ((fst (fst ρ₁₂) , z₁₂) , r₁₂) c₁ c₂) (coeᶠ (hap5 e₀₁₂' (fst (fst ρ₁)) (fst (fst ρ₂)) (fst (fst ρ₁₂)) (d₁' (fst (fst ρ₁))) (d₂' (fst (fst ρ₂)))) (d₁₂' (fst (fst ρ₁)) (fst (fst ρ₂)) (fst (fst ρ₁₂)))) (snd ρ₁) (snd ρ₂) (snd ρ₁₂)))
      (Ej₂₃' : coeT {Xᵣ = BPR RA₂₃' a₂₃'} {R = RC₂₃'} Ej₂' Ej₃' j₂₃' ≡ᶠ (λ ρ₂ ρ₃ ρ₂₃ → JR (RA₂₃' (fst (fst ρ₂)) (fst (fst ρ₃)) (fst (fst ρ₂₃))) (a₂₃' (fst (fst ρ₂)) (fst (fst ρ₃)) (fst (fst ρ₂₃))) (λ z r → FC₂' ((fst (fst ρ₂) , z) , r)) (λ z r → FC₃' ((fst (fst ρ₃) , z) , r)) (λ z₂ z₃ z₂₃ r₂ r₃ r₂₃ c₂ c₃ → RC₂₃' ((fst (fst ρ₂) , z₂) , r₂) ((fst (fst ρ₃) , z₃) , r₃) ((fst (fst ρ₂₃) , z₂₃) , r₂₃) c₂ c₃) (coeᶠ (hap5 e₀₂₃' (fst (fst ρ₂)) (fst (fst ρ₃)) (fst (fst ρ₂₃)) (d₂' (fst (fst ρ₂))) (d₃' (fst (fst ρ₃)))) (d₂₃' (fst (fst ρ₂)) (fst (fst ρ₃)) (fst (fst ρ₂₃)))) (snd ρ₂) (snd ρ₃) (snd ρ₂₃)))
      (Ej₁₃' : coeT {Xᵣ = BPR RA₁₃' a₁₃'} {R = RC₁₃'} Ej₁' Ej₃' j₁₃' ≡ᶠ (λ ρ₁ ρ₃ ρ₁₃ → JR (RA₁₃' (fst (fst ρ₁)) (fst (fst ρ₃)) (fst (fst ρ₁₃))) (a₁₃' (fst (fst ρ₁)) (fst (fst ρ₃)) (fst (fst ρ₁₃))) (λ z r → FC₁' ((fst (fst ρ₁) , z) , r)) (λ z r → FC₃' ((fst (fst ρ₃) , z) , r)) (λ z₁ z₃ z₁₃ r₁ r₃ r₁₃ c₁ c₃ → RC₁₃' ((fst (fst ρ₁) , z₁) , r₁) ((fst (fst ρ₃) , z₃) , r₃) ((fst (fst ρ₁₃) , z₁₃) , r₁₃) c₁ c₃) (coeᶠ (hap5 e₀₁₃' (fst (fst ρ₁)) (fst (fst ρ₃)) (fst (fst ρ₁₃)) (d₁' (fst (fst ρ₁))) (d₃' (fst (fst ρ₃)))) (d₁₃' (fst (fst ρ₁)) (fst (fst ρ₃)) (fst (fst ρ₁₃)))) (snd ρ₁) (snd ρ₃) (snd ρ₁₃)))
      (Ejᵀ' : coeTT {Xᵀ = BPT Δᵀ TA' aᵀ'} {T = TC'} Ej₁' Ej₂' Ej₃' Ej₁₂' Ej₂₃' Ej₁₃' jᵀ' ≡ᶠ JcT TA' aᵀ' RC₁₂' RC₂₃' RC₁₃' TC' e₀₁' e₀₂' e₀₃' e₀₁₂' e₀₂₃' e₀₁₃' e₀ᵀ' dᵀ')
      -- the lower conclusions
      (W₁ : (λ ρ → coeᶠ (hap eC₁ ρ) (j₁' ρ)) ≡ᶠ (λ ρ → j₁ (τ₁ ρ))) (W₂ : (λ ρ → coeᶠ (hap eC₂ ρ) (j₂' ρ)) ≡ᶠ (λ ρ → j₂ (τ₂ ρ)))
      (W₃ : (λ ρ → coeᶠ (hap eC₃ ρ) (j₃' ρ)) ≡ᶠ (λ ρ → j₃ (τ₃ ρ)))
      (W₁₂ : coeT {Xᵣ = BPR RA₁₂' a₁₂'} {R = λ ρ₁ ρ₂ ρ₁₂ → RC₁₂ (τ₁ ρ₁) (τ₂ ρ₂) (τ₁₂ ρ₁ ρ₂ ρ₁₂)} W₁ W₂ (λ ρ₁ ρ₂ ρ₁₂ → coeᶠ (hap5 eC₁₂ ρ₁ ρ₂ ρ₁₂ (j₁' ρ₁) (j₂' ρ₂)) (j₁₂' ρ₁ ρ₂ ρ₁₂)) ≡ᶠ (λ ρ₁ ρ₂ ρ₁₂ → j₁₂ (τ₁ ρ₁) (τ₂ ρ₂) (τ₁₂ ρ₁ ρ₂ ρ₁₂)))
      (W₂₃ : coeT {Xᵣ = BPR RA₂₃' a₂₃'} {R = λ ρ₂ ρ₃ ρ₂₃ → RC₂₃ (τ₂ ρ₂) (τ₃ ρ₃) (τ₂₃ ρ₂ ρ₃ ρ₂₃)} W₂ W₃ (λ ρ₂ ρ₃ ρ₂₃ → coeᶠ (hap5 eC₂₃ ρ₂ ρ₃ ρ₂₃ (j₂' ρ₂) (j₃' ρ₃)) (j₂₃' ρ₂ ρ₃ ρ₂₃)) ≡ᶠ (λ ρ₂ ρ₃ ρ₂₃ → j₂₃ (τ₂ ρ₂) (τ₃ ρ₃) (τ₂₃ ρ₂ ρ₃ ρ₂₃)))
      {W₁₃ : coeT {Xᵣ = BPR RA₁₃' a₁₃'} {R = λ ρ₁ ρ₃ ρ₁₃ → RC₁₃ (τ₁ ρ₁) (τ₃ ρ₃) (τ₁₃ ρ₁ ρ₃ ρ₁₃)} W₁ W₃ (λ ρ₁ ρ₃ ρ₁₃ → coeᶠ (hap5 eC₁₃ ρ₁ ρ₃ ρ₁₃ (j₁' ρ₁) (j₃' ρ₃)) (j₁₃' ρ₁ ρ₃ ρ₁₃)) ≡ᶠ (λ ρ₁ ρ₃ ρ₁₃ → j₁₃ (τ₁ ρ₁) (τ₃ ρ₃) (τ₁₃ ρ₁ ρ₃ ρ₁₃))}
      → coeTT {Xᵀ = BPT Δᵀ TA' aᵀ'} {T = λ ρ₁ ρ₂ ρ₃ ρ₁₂ ρ₂₃ ρ₁₃ ρᵀ → TC (τ₁ ρ₁) (τ₂ ρ₂) (τ₃ ρ₃) (τ₁₂ ρ₁ ρ₂ ρ₁₂) (τ₂₃ ρ₂ ρ₃ ρ₂₃) (τ₁₃ ρ₁ ρ₃ ρ₁₃) (τᵀ ρ₁ ρ₂ ρ₃ ρ₁₂ ρ₂₃ ρ₁₃ ρᵀ)} W₁ W₂ W₃ W₁₂ W₂₃ W₁₃
               (λ ρ₁ ρ₂ ρ₃ ρ₁₂ ρ₂₃ ρ₁₃ ρᵀ → coeᶠ (hapT eCᵀ ρ₁ ρ₂ ρ₃ ρ₁₂ ρ₂₃ ρ₁₃ ρᵀ (j₁' ρ₁) (j₂' ρ₂) (j₃' ρ₃) (j₁₂' ρ₁ ρ₂ ρ₁₂) (j₂₃' ρ₂ ρ₃ ρ₂₃) (j₁₃' ρ₁ ρ₃ ρ₁₃)) (jᵀ' ρ₁ ρ₂ ρ₃ ρ₁₂ ρ₂₃ ρ₁₃ ρᵀ))
        ≡ᶠ (λ ρ₁ ρ₂ ρ₃ ρ₁₂ ρ₂₃ ρ₁₃ ρᵀ → jᵀ (τ₁ ρ₁) (τ₂ ρ₂) (τ₃ ρ₃) (τ₁₂ ρ₁ ρ₂ ρ₁₂) (τ₂₃ ρ₂ ρ₃ ρ₂₃) (τ₁₃ ρ₁ ρ₃ ρ₁₃) (τᵀ ρ₁ ρ₂ ρ₃ ρ₁₂ ρ₂₃ ρ₁₃ ρᵀ))
    JNG3 s₁ s₂ s₃ s₁₂ s₂₃ s₁₃ sᵀ aᵀ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ dᵀ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ {W₁₃ = reflᶠ} = reflᶠ
