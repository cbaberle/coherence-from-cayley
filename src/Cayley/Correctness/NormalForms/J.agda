{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- Normal-form evidence respects the conversion that moves J along a morphism
-- of based path spaces.
--
-- This is JNE of Syntax.IdentityExtensionGeneric over six underlying models:
-- Δ is the source of the substitution σ, Γ its target; ρ ranges over Δ ▷ A'
-- ▷ IdV A' a'.  The image point's evidence is σ's, then the coercions along
-- X and Y.  All equalities are matched on reflᶠ (outer K), the composite
-- equalities that the underlying models assign to JN last; they are taken as
-- arguments.
--
-- Two points matter for the cost of the clause that uses this lemma (JN in
-- NormalForms.Model).  Every implicit argument of rx, exN, subN, and coeSN
-- is given, so that no family is inferred from a lambda.  And the images of
-- ρ along (σ ∘ (wk ∘ wk) , coe X (vz [ wk ]t)) and along
-- ((σ ∘ (wk ∘ wk) , coe X (vz [ wk ]t)) , coe Y vz) are variables (ι', ι),
-- with their values as hypotheses (Hι', Hι): the hypotheses that mention
-- them are then, at the model, syntactically the model's types, and the
-- comparison with the concrete images is made once, at Hι' and Hι, instead
-- of at every occurrence.
------------------------------------------------------------------------

module Cayley.Correctness.NormalForms.J where

open import Agda.Primitive
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
open import Agda.Builtin.Unit
open import Cayley.Correctness.Syntax.Base
open import Cayley.Correctness.Syntax.RelationalModel
open import Cayley.Correctness.NormalForms.Types

module _ {Δₚ Δ₁ Δ₂ Γₚ Γ₁ Γ₂ : Set}
         {Δ⊤ : Δₚ → Δ₁ → Set} {Δᵣ : Δ₁ → Δ₂ → Set} {Δ⊥ : Δₚ → Δ₂ → Set}
         {Γ⊤ : Γₚ → Γ₁ → Set} {Γᵣ : Γ₁ → Γ₂ → Set} {Γ⊥ : Γₚ → Γ₂ → Set}
         {Δₙ : TB Δ⊤ Δᵣ Δ⊥} {Γₙ : TB Γ⊤ Γᵣ Γ⊥} where

  JNN : (sₚ : Δₚ → Γₚ) (s₁ : Δ₁ → Γ₁) (s₂ : Δ₂ → Γ₂)
        (s⊤ : SubR Δ⊤ Γ⊤ sₚ s₁) (sᵣ : SubR Δᵣ Γᵣ s₁ s₂) (s⊥ : SubR Δ⊥ Γ⊥ sₚ s₂)
        (sₙ : SubN Δ⊤ Δᵣ Δ⊥ Γ⊤ Γᵣ Γ⊥ Δₙ Γₙ sₚ s₁ s₂ s⊤ sᵣ s⊥)
        -- the type, the point, the motive, the base type and the base case
        {FAₚ : Γₚ → Set} {FA₁ : Γ₁ → Set} {FA₂ : Γ₂ → Set}
        {RA⊤ : RelF Γ⊤ FAₚ FA₁} {RAᵣ : RelF Γᵣ FA₁ FA₂} {RA⊥ : RelF Γ⊥ FAₚ FA₂} {NA : NFF Γ⊤ Γᵣ Γ⊥ Γₙ RA⊤ RAᵣ RA⊥}
        {aₚ : (γ : Γₚ) → FAₚ γ} {a₁ : (γ : Γ₁) → FA₁ γ} {a₂ : (γ : Γ₂) → FA₂ γ}
        (a⊤ : TmR Γ⊤ RA⊤ aₚ a₁) (aᵣ : TmR Γᵣ RAᵣ a₁ a₂) (a⊥ : TmR Γ⊥ RA⊥ aₚ a₂) (aₙ : TmN NA aₚ a₁ a₂ a⊤ aᵣ a⊥)
        {FCₚ : Σ (Σ Γₚ FAₚ) (λ p → aₚ (fst p) ≡ snd p) → Set} {FC₁ : Σ (Σ Γ₁ FA₁) (λ p → a₁ (fst p) ≡ snd p) → Set}
        {FC₂ : Σ (Σ Γ₂ FA₂) (λ p → a₂ (fst p) ≡ snd p) → Set}
        {RC⊤ : RelF (ΣVR Γ⊤ RA⊤ a⊤) FCₚ FC₁} {RCᵣ : RelF (ΣVR Γᵣ RAᵣ aᵣ) FC₁ FC₂} {RC⊥ : RelF (ΣVR Γ⊥ RA⊥ a⊥) FCₚ FC₂}
        {NC : NFF (ΣVR Γ⊤ RA⊤ a⊤) (ΣVR Γᵣ RAᵣ aᵣ) (ΣVR Γ⊥ RA⊥ a⊥) (ΣVN Γₙ NA aₙ) RC⊤ RCᵣ RC⊥}
        {FDₚ : Γₚ → Set} {FD₁ : Γ₁ → Set} {FD₂ : Γ₂ → Set}
        {RD⊤ : RelF Γ⊤ FDₚ FD₁} {RDᵣ : RelF Γᵣ FD₁ FD₂} {RD⊥ : RelF Γ⊥ FDₚ FD₂} {ND : NFF Γ⊤ Γᵣ Γ⊥ Γₙ RD⊤ RDᵣ RD⊥}
        (e₀ₚ : FDₚ ≡ᶠ (λ γ → FCₚ ((γ , aₚ γ) , refl))) (e₀₁ : FD₁ ≡ᶠ (λ γ → FC₁ ((γ , a₁ γ) , refl)))
        (e₀₂ : FD₂ ≡ᶠ (λ γ → FC₂ ((γ , a₂ γ) , refl)))
        (e₀⊤ : RD⊤ ≡ᶠ rx {Xᵣ = Γ⊤} e₀ₚ e₀₁ (λ γₚ γ₁ γ⊤ → RC⊤ ((γₚ , aₚ γₚ) , refl) ((γ₁ , a₁ γ₁) , refl) ((γ⊤ , a⊤ γₚ γ₁ γ⊤) , refl)))
        (e₀ᵣ : RDᵣ ≡ᶠ rx {Xᵣ = Γᵣ} e₀₁ e₀₂ (λ γ₁ γ₂ γᵣ → RCᵣ ((γ₁ , a₁ γ₁) , refl) ((γ₂ , a₂ γ₂) , refl) ((γᵣ , aᵣ γ₁ γ₂ γᵣ) , refl)))
        (e₀⊥ : RD⊥ ≡ᶠ rx {Xᵣ = Γ⊥} e₀ₚ e₀₂ (λ γₚ γ₂ γ⊥ → RC⊥ ((γₚ , aₚ γₚ) , refl) ((γ₂ , a₂ γ₂) , refl) ((γ⊥ , a⊥ γₚ γ₂ γ⊥) , refl)))
        (e₀ₙ : ND ≡ᶠ exN {X⊤ = Γ⊤} {Xᵣ = Γᵣ} {X⊥ = Γ⊥} {Xₙ = Γₙ} e₀ₚ e₀₁ e₀₂ e₀⊤ e₀ᵣ e₀⊥
                         (subN {X⊤ = Γ⊤} {Xᵣ = Γᵣ} {X⊥ = Γ⊥} {Xₙ = Γₙ} {Y⊤ = ΣVR Γ⊤ RA⊤ a⊤} {Yᵣ = ΣVR Γᵣ RAᵣ aᵣ} {Y⊥ = ΣVR Γ⊥ RA⊥ a⊥} {Yₙ = ΣVN Γₙ NA aₙ} NC (λ γ → (γ , aₚ γ) , refl) (λ γ → (γ , a₁ γ) , refl) (λ γ → (γ , a₂ γ) , refl)
                                  (λ γₚ γ₁ γ⊤ → (γ⊤ , a⊤ γₚ γ₁ γ⊤) , refl) (λ γ₁ γ₂ γᵣ → (γᵣ , aᵣ γ₁ γ₂ γᵣ) , refl)
                                  (λ γₚ γ₂ γ⊥ → (γ⊥ , a⊥ γₚ γ₂ γ⊥) , refl)
                                  (λ γₚ γ₁ γ₂ γ⊤ γᵣ γ⊥ γₙ → (γₙ , aₙ γₚ γ₁ γ₂ γ⊤ γᵣ γ⊥ γₙ) , refl)))
        {dₚ : (γ : Γₚ) → FDₚ γ} {d₁ : (γ : Γ₁) → FD₁ γ} {d₂ : (γ : Γ₂) → FD₂ γ}
        (d⊤ : TmR Γ⊤ RD⊤ dₚ d₁) (dᵣ : TmR Γᵣ RDᵣ d₁ d₂) (d⊥ : TmR Γ⊥ RD⊥ dₚ d₂) (dₙ : TmN ND dₚ d₁ d₂ d⊤ dᵣ d⊥)
        -- the same over Δ
        {FAₚ' : Δₚ → Set} {FA₁' : Δ₁ → Set} {FA₂' : Δ₂ → Set}
        {RA⊤' : RelF Δ⊤ FAₚ' FA₁'} {RAᵣ' : RelF Δᵣ FA₁' FA₂'} {RA⊥' : RelF Δ⊥ FAₚ' FA₂'}
        {NA' : NFF Δ⊤ Δᵣ Δ⊥ Δₙ RA⊤' RAᵣ' RA⊥'}
        {aₚ' : (δ : Δₚ) → FAₚ' δ} {a₁' : (δ : Δ₁) → FA₁' δ} {a₂' : (δ : Δ₂) → FA₂' δ}
        {a⊤' : TmR Δ⊤ RA⊤' aₚ' a₁'} {aᵣ' : TmR Δᵣ RAᵣ' a₁' a₂'} {a⊥' : TmR Δ⊥ RA⊥' aₚ' a₂'}
        {aₙ' : TmN NA' aₚ' a₁' a₂' a⊤' aᵣ' a⊥'}
        {FCₚ' : Σ (Σ Δₚ FAₚ') (λ p → aₚ' (fst p) ≡ snd p) → Set} {FC₁' : Σ (Σ Δ₁ FA₁') (λ p → a₁' (fst p) ≡ snd p) → Set}
        {FC₂' : Σ (Σ Δ₂ FA₂') (λ p → a₂' (fst p) ≡ snd p) → Set}
        {RC⊤' : RelF (ΣVR Δ⊤ RA⊤' a⊤') FCₚ' FC₁'} {RCᵣ' : RelF (ΣVR Δᵣ RAᵣ' aᵣ') FC₁' FC₂'}
        {RC⊥' : RelF (ΣVR Δ⊥ RA⊥' a⊥') FCₚ' FC₂'}
        {NC' : NFF (ΣVR Δ⊤ RA⊤' a⊤') (ΣVR Δᵣ RAᵣ' aᵣ') (ΣVR Δ⊥ RA⊥' a⊥') (ΣVN Δₙ NA' aₙ') RC⊤' RCᵣ' RC⊥'}
        {FDₚ' : Δₚ → Set} {FD₁' : Δ₁ → Set} {FD₂' : Δ₂ → Set}
        {RD⊤' : RelF Δ⊤ FDₚ' FD₁'} {RDᵣ' : RelF Δᵣ FD₁' FD₂'} {RD⊥' : RelF Δ⊥ FDₚ' FD₂'}
        {ND' : NFF Δ⊤ Δᵣ Δ⊥ Δₙ RD⊤' RDᵣ' RD⊥'}
        (e₀ₚ' : FDₚ' ≡ᶠ (λ δ → FCₚ' ((δ , aₚ' δ) , refl))) (e₀₁' : FD₁' ≡ᶠ (λ δ → FC₁' ((δ , a₁' δ) , refl)))
        (e₀₂' : FD₂' ≡ᶠ (λ δ → FC₂' ((δ , a₂' δ) , refl)))
        (e₀⊤' : RD⊤' ≡ᶠ rx {Xᵣ = Δ⊤} e₀ₚ' e₀₁' (λ δₚ δ₁ δ⊤ → RC⊤' ((δₚ , aₚ' δₚ) , refl) ((δ₁ , a₁' δ₁) , refl) ((δ⊤ , a⊤' δₚ δ₁ δ⊤) , refl)))
        (e₀ᵣ' : RDᵣ' ≡ᶠ rx {Xᵣ = Δᵣ} e₀₁' e₀₂' (λ δ₁ δ₂ δᵣ → RCᵣ' ((δ₁ , a₁' δ₁) , refl) ((δ₂ , a₂' δ₂) , refl) ((δᵣ , aᵣ' δ₁ δ₂ δᵣ) , refl)))
        (e₀⊥' : RD⊥' ≡ᶠ rx {Xᵣ = Δ⊥} e₀ₚ' e₀₂' (λ δₚ δ₂ δ⊥ → RC⊥' ((δₚ , aₚ' δₚ) , refl) ((δ₂ , a₂' δ₂) , refl) ((δ⊥ , a⊥' δₚ δ₂ δ⊥) , refl)))
        (e₀ₙ' : ND' ≡ᶠ exN {X⊤ = Δ⊤} {Xᵣ = Δᵣ} {X⊥ = Δ⊥} {Xₙ = Δₙ} e₀ₚ' e₀₁' e₀₂' e₀⊤' e₀ᵣ' e₀⊥'
                           (subN {X⊤ = Δ⊤} {Xᵣ = Δᵣ} {X⊥ = Δ⊥} {Xₙ = Δₙ} {Y⊤ = ΣVR Δ⊤ RA⊤' a⊤'} {Yᵣ = ΣVR Δᵣ RAᵣ' aᵣ'} {Y⊥ = ΣVR Δ⊥ RA⊥' a⊥'} {Yₙ = ΣVN Δₙ NA' aₙ'} NC' (λ δ → (δ , aₚ' δ) , refl) (λ δ → (δ , a₁' δ) , refl) (λ δ → (δ , a₂' δ) , refl)
                                     (λ δₚ δ₁ δ⊤ → (δ⊤ , a⊤' δₚ δ₁ δ⊤) , refl) (λ δ₁ δ₂ δᵣ → (δᵣ , aᵣ' δ₁ δ₂ δᵣ) , refl)
                                     (λ δₚ δ₂ δ⊥ → (δ⊥ , a⊥' δₚ δ₂ δ⊥) , refl)
                                     (λ δₚ δ₁ δ₂ δ⊤ δᵣ δ⊥ δₙ → (δₙ , aₙ' δₚ δ₁ δ₂ δ⊤ δᵣ δ⊥ δₙ) , refl)))
        {dₚ' : (δ : Δₚ) → FDₚ' δ} {d₁' : (δ : Δ₁) → FD₁' δ} {d₂' : (δ : Δ₂) → FD₂' δ}
        {d⊤' : TmR Δ⊤ RD⊤' dₚ' d₁'} {dᵣ' : TmR Δᵣ RDᵣ' d₁' d₂'} {d⊥' : TmR Δ⊥ RD⊥' dₚ' d₂'}
        {dₙ' : TmN ND' dₚ' d₁' d₂' d⊤' dᵣ' d⊥'}
        -- the type along σ
        (eAₚ : FAₚ' ≡ᶠ (λ δ → FAₚ (sₚ δ))) (eA₁ : FA₁' ≡ᶠ (λ δ → FA₁ (s₁ δ))) (eA₂ : FA₂' ≡ᶠ (λ δ → FA₂ (s₂ δ)))
        (eA⊤ : RA⊤' ≡ᶠ rx {Xᵣ = Δ⊤} eAₚ eA₁ (λ δₚ δ₁ δ⊤ → RA⊤ (sₚ δₚ) (s₁ δ₁) (s⊤ δₚ δ₁ δ⊤)))
        (eAᵣ : RAᵣ' ≡ᶠ rx {Xᵣ = Δᵣ} eA₁ eA₂ (λ δ₁ δ₂ δᵣ → RAᵣ (s₁ δ₁) (s₂ δ₂) (sᵣ δ₁ δ₂ δᵣ)))
        (eA⊥ : RA⊥' ≡ᶠ rx {Xᵣ = Δ⊥} eAₚ eA₂ (λ δₚ δ₂ δ⊥ → RA⊥ (sₚ δₚ) (s₂ δ₂) (s⊥ δₚ δ₂ δ⊥)))
        (eAₙ : NA' ≡ᶠ exN {X⊤ = Δ⊤} {Xᵣ = Δᵣ} {X⊥ = Δ⊥} {Xₙ = Δₙ} eAₚ eA₁ eA₂ eA⊤ eAᵣ eA⊥ (subN {X⊤ = Δ⊤} {Xᵣ = Δᵣ} {X⊥ = Δ⊥} {Xₙ = Δₙ} {Y⊤ = Γ⊤} {Yᵣ = Γᵣ} {Y⊥ = Γ⊥} {Yₙ = Γₙ} NA sₚ s₁ s₂ s⊤ sᵣ s⊥ sₙ))
        -- the point along σ
        (eaₚ : (λ δ → coeᶠ (hap eAₚ δ) (aₚ' δ)) ≡ᶠ (λ δ → aₚ (sₚ δ)))
        (ea₁ : (λ δ → coeᶠ (hap eA₁ δ) (a₁' δ)) ≡ᶠ (λ δ → a₁ (s₁ δ)))
        (ea₂ : (λ δ → coeᶠ (hap eA₂ δ) (a₂' δ)) ≡ᶠ (λ δ → a₂ (s₂ δ)))
        (ea⊤ : coeT {Xᵣ = Δ⊤} {R = λ δₚ δ₁ δ⊤ → RA⊤ (sₚ δₚ) (s₁ δ₁) (s⊤ δₚ δ₁ δ⊤)} eaₚ ea₁
                    (λ δₚ δ₁ δ⊤ → coeᶠ (hap5 eA⊤ δₚ δ₁ δ⊤ (aₚ' δₚ) (a₁' δ₁)) (a⊤' δₚ δ₁ δ⊤))
               ≡ᶠ (λ δₚ δ₁ δ⊤ → a⊤ (sₚ δₚ) (s₁ δ₁) (s⊤ δₚ δ₁ δ⊤)))
        (eaᵣ : coeT {Xᵣ = Δᵣ} {R = λ δ₁ δ₂ δᵣ → RAᵣ (s₁ δ₁) (s₂ δ₂) (sᵣ δ₁ δ₂ δᵣ)} ea₁ ea₂
                    (λ δ₁ δ₂ δᵣ → coeᶠ (hap5 eAᵣ δ₁ δ₂ δᵣ (a₁' δ₁) (a₂' δ₂)) (aᵣ' δ₁ δ₂ δᵣ))
               ≡ᶠ (λ δ₁ δ₂ δᵣ → aᵣ (s₁ δ₁) (s₂ δ₂) (sᵣ δ₁ δ₂ δᵣ)))
        (ea⊥ : coeT {Xᵣ = Δ⊥} {R = λ δₚ δ₂ δ⊥ → RA⊥ (sₚ δₚ) (s₂ δ₂) (s⊥ δₚ δ₂ δ⊥)} eaₚ ea₂
                    (λ δₚ δ₂ δ⊥ → coeᶠ (hap5 eA⊥ δₚ δ₂ δ⊥ (aₚ' δₚ) (a₂' δ₂)) (a⊥' δₚ δ₂ δ⊥))
               ≡ᶠ (λ δₚ δ₂ δ⊥ → a⊥ (sₚ δₚ) (s₂ δ₂) (s⊥ δₚ δ₂ δ⊥)))
        (eaₙ : coeTN {N = subN {X⊤ = Δ⊤} {Xᵣ = Δᵣ} {X⊥ = Δ⊥} {Xₙ = Δₙ} {Y⊤ = Γ⊤} {Yᵣ = Γᵣ} {Y⊥ = Γ⊥} {Yₙ = Γₙ} NA sₚ s₁ s₂ s⊤ sᵣ s⊥ sₙ} eaₚ ea₁ ea₂ ea⊤ eaᵣ ea⊥
                     (λ δₚ δ₁ δ₂ δ⊤ δᵣ δ⊥ δₙ → coeᶠ (hapN eAₙ δₚ δ₁ δ₂ δ⊤ δᵣ δ⊥ δₙ (aₚ' δₚ) (a₁' δ₁) (a₂' δ₂)
                                                          (a⊤' δₚ δ₁ δ⊤) (aᵣ' δ₁ δ₂ δᵣ) (a⊥' δₚ δ₂ δ⊥))
                                                    (aₙ' δₚ δ₁ δ₂ δ⊤ δᵣ δ⊥ δₙ))
               ≡ᶠ (λ δₚ δ₁ δ₂ δ⊤ δᵣ δ⊥ δₙ → aₙ (sₚ δₚ) (s₁ δ₁) (s₂ δ₂) (s⊤ δₚ δ₁ δ⊤) (sᵣ δ₁ δ₂ δᵣ) (s⊥ δₚ δ₂ δ⊥)
                                                (sₙ δₚ δ₁ δ₂ δ⊤ δᵣ δ⊥ δₙ)))
        -- the variable's type (X)
        (eXₚ : (λ (ρ : Σ (Σ Δₚ FAₚ') (λ p → aₚ' (fst p) ≡ snd p)) → FAₚ' (fst (fst ρ))) ≡ᶠ (λ ρ → FAₚ (sₚ (fst (fst ρ)))))
        (eX₁ : (λ (ρ : Σ (Σ Δ₁ FA₁') (λ p → a₁' (fst p) ≡ snd p)) → FA₁' (fst (fst ρ))) ≡ᶠ (λ ρ → FA₁ (s₁ (fst (fst ρ)))))
        (eX₂ : (λ (ρ : Σ (Σ Δ₂ FA₂') (λ p → a₂' (fst p) ≡ snd p)) → FA₂' (fst (fst ρ))) ≡ᶠ (λ ρ → FA₂ (s₂ (fst (fst ρ)))))
        (eX⊤ : _≡ᶠ_ {A = RelF (ΣVR Δ⊤ RA⊤' a⊤') (λ ρ → FAₚ' (fst (fst ρ))) (λ ρ → FA₁' (fst (fst ρ)))}
                    (λ ρₚ ρ₁ ρ⊤ → RA⊤' (fst (fst ρₚ)) (fst (fst ρ₁)) (fst (fst ρ⊤)))
                    (rx {Xᵣ = ΣVR Δ⊤ RA⊤' a⊤'} eXₚ eX₁ (λ ρₚ ρ₁ ρ⊤ → RA⊤ (sₚ (fst (fst ρₚ))) (s₁ (fst (fst ρ₁))) (s⊤ (fst (fst ρₚ)) (fst (fst ρ₁)) (fst (fst ρ⊤))))))
        (eXᵣ : _≡ᶠ_ {A = RelF (ΣVR Δᵣ RAᵣ' aᵣ') (λ ρ → FA₁' (fst (fst ρ))) (λ ρ → FA₂' (fst (fst ρ)))}
                    (λ ρ₁ ρ₂ ρᵣ → RAᵣ' (fst (fst ρ₁)) (fst (fst ρ₂)) (fst (fst ρᵣ)))
                    (rx {Xᵣ = ΣVR Δᵣ RAᵣ' aᵣ'} eX₁ eX₂ (λ ρ₁ ρ₂ ρᵣ → RAᵣ (s₁ (fst (fst ρ₁))) (s₂ (fst (fst ρ₂))) (sᵣ (fst (fst ρ₁)) (fst (fst ρ₂)) (fst (fst ρᵣ))))))
        (eX⊥ : _≡ᶠ_ {A = RelF (ΣVR Δ⊥ RA⊥' a⊥') (λ ρ → FAₚ' (fst (fst ρ))) (λ ρ → FA₂' (fst (fst ρ)))}
                    (λ ρₚ ρ₂ ρ⊥ → RA⊥' (fst (fst ρₚ)) (fst (fst ρ₂)) (fst (fst ρ⊥)))
                    (rx {Xᵣ = ΣVR Δ⊥ RA⊥' a⊥'} eXₚ eX₂ (λ ρₚ ρ₂ ρ⊥ → RA⊥ (sₚ (fst (fst ρₚ))) (s₂ (fst (fst ρ₂))) (s⊥ (fst (fst ρₚ)) (fst (fst ρ₂)) (fst (fst ρ⊥))))))
        (eXₙ : subN {X⊤ = ΣVR Δ⊤ RA⊤' a⊤'} {Xᵣ = ΣVR Δᵣ RAᵣ' aᵣ'} {X⊥ = ΣVR Δ⊥ RA⊥' a⊥'} {Xₙ = ΣVN Δₙ NA' aₙ'} {Y⊤ = Δ⊤} {Yᵣ = Δᵣ} {Y⊥ = Δ⊥} {Yₙ = Δₙ} NA' (λ ρ → fst (fst ρ)) (λ ρ → fst (fst ρ)) (λ ρ → fst (fst ρ))
                    (λ _ _ ρ⊤ → fst (fst ρ⊤)) (λ _ _ ρᵣ → fst (fst ρᵣ)) (λ _ _ ρ⊥ → fst (fst ρ⊥)) (λ _ _ _ _ _ _ ρₙ → fst (fst ρₙ))
               ≡ᶠ exN {X⊤ = ΣVR Δ⊤ RA⊤' a⊤'} {Xᵣ = ΣVR Δᵣ RAᵣ' aᵣ'} {X⊥ = ΣVR Δ⊥ RA⊥' a⊥'} {Xₙ = ΣVN Δₙ NA' aₙ'} eXₚ eX₁ eX₂ eX⊤ eXᵣ eX⊥
                      (subN {X⊤ = ΣVR Δ⊤ RA⊤' a⊤'} {Xᵣ = ΣVR Δᵣ RAᵣ' aᵣ'} {X⊥ = ΣVR Δ⊥ RA⊥' a⊥'} {Xₙ = ΣVN Δₙ NA' aₙ'} {Y⊤ = Γ⊤} {Yᵣ = Γᵣ} {Y⊥ = Γ⊥} {Yₙ = Γₙ} NA (λ ρ → sₚ (fst (fst ρ))) (λ ρ → s₁ (fst (fst ρ))) (λ ρ → s₂ (fst (fst ρ)))
                            (λ ρₚ ρ₁ ρ⊤ → s⊤ (fst (fst ρₚ)) (fst (fst ρ₁)) (fst (fst ρ⊤)))
                            (λ ρ₁ ρ₂ ρᵣ → sᵣ (fst (fst ρ₁)) (fst (fst ρ₂)) (fst (fst ρᵣ)))
                            (λ ρₚ ρ₂ ρ⊥ → s⊥ (fst (fst ρₚ)) (fst (fst ρ₂)) (fst (fst ρ⊥)))
                            (λ ρₚ ρ₁ ρ₂ ρ⊤ ρᵣ ρ⊥ ρₙ → sₙ (fst (fst ρₚ)) (fst (fst ρ₁)) (fst (fst ρ₂))
                                                       (fst (fst ρ⊤)) (fst (fst ρᵣ)) (fst (fst ρ⊥)) (fst (fst ρₙ)))))
        -- the images of ρ along (σ ∘ (wk ∘ wk) , coe X (vz [ wk ]t)),
        -- abstracted (so that the hypotheses below are stated in the form the
        -- model produces), with their values
        {ι'ₚ : Σ (Σ Δₚ FAₚ') (λ p → aₚ' (fst p) ≡ snd p) → Σ Γₚ FAₚ} {ι'₁ : Σ (Σ Δ₁ FA₁') (λ p → a₁' (fst p) ≡ snd p) → Σ Γ₁ FA₁}
        {ι'₂ : Σ (Σ Δ₂ FA₂') (λ p → a₂' (fst p) ≡ snd p) → Σ Γ₂ FA₂}
        {ι'⊤ : SubR (ΣVR Δ⊤ RA⊤' a⊤') (ΣR Γ⊤ RA⊤) ι'ₚ ι'₁}
        {ι'ᵣ : SubR (ΣVR Δᵣ RAᵣ' aᵣ') (ΣR Γᵣ RAᵣ) ι'₁ ι'₂}
        {ι'⊥ : SubR (ΣVR Δ⊥ RA⊥' a⊥') (ΣR Γ⊥ RA⊥) ι'ₚ ι'₂}
        {ι'ₙ : SubN (ΣVR Δ⊤ RA⊤' a⊤') (ΣVR Δᵣ RAᵣ' aᵣ') (ΣVR Δ⊥ RA⊥' a⊥') (ΣR Γ⊤ RA⊤) (ΣR Γᵣ RAᵣ) (ΣR Γ⊥ RA⊥) (ΣVN Δₙ NA' aₙ') (ΣN Γₙ NA)
                 ι'ₚ ι'₁ ι'₂ ι'⊤ ι'ᵣ ι'⊥}
        (Hι'ₚ : ι'ₚ ≡ᶠ (λ ρ → sₚ (fst (fst ρ)) , coeᶠ (hap eXₚ ρ) (snd (fst ρ))))
        (Hι'₁ : ι'₁ ≡ᶠ (λ ρ → s₁ (fst (fst ρ)) , coeᶠ (hap eX₁ ρ) (snd (fst ρ))))
        (Hι'₂ : ι'₂ ≡ᶠ (λ ρ → s₂ (fst (fst ρ)) , coeᶠ (hap eX₂ ρ) (snd (fst ρ))))
        (Hι'⊤ : coeS {Xᵣ = ΣVR Δ⊤ RA⊤' a⊤'} {Yᵣ = ΣR Γ⊤ RA⊤} Hι'ₚ Hι'₁ ι'⊤
                  ≡ᶠ (λ ρₚ ρ₁ ρ⊤ → s⊤ (fst (fst ρₚ)) (fst (fst ρ₁)) (fst (fst ρ⊤))
                                        , coeᶠ (hap5 eX⊤ ρₚ ρ₁ ρ⊤ (snd (fst ρₚ)) (snd (fst ρ₁))) (snd (fst ρ⊤))))
        (Hι'ᵣ : coeS {Xᵣ = ΣVR Δᵣ RAᵣ' aᵣ'} {Yᵣ = ΣR Γᵣ RAᵣ} Hι'₁ Hι'₂ ι'ᵣ
                  ≡ᶠ (λ ρ₁ ρ₂ ρᵣ → sᵣ (fst (fst ρ₁)) (fst (fst ρ₂)) (fst (fst ρᵣ))
                                        , coeᶠ (hap5 eXᵣ ρ₁ ρ₂ ρᵣ (snd (fst ρ₁)) (snd (fst ρ₂))) (snd (fst ρᵣ))))
        (Hι'⊥ : coeS {Xᵣ = ΣVR Δ⊥ RA⊥' a⊥'} {Yᵣ = ΣR Γ⊥ RA⊥} Hι'ₚ Hι'₂ ι'⊥
                  ≡ᶠ (λ ρₚ ρ₂ ρ⊥ → s⊥ (fst (fst ρₚ)) (fst (fst ρ₂)) (fst (fst ρ⊥))
                                        , coeᶠ (hap5 eX⊥ ρₚ ρ₂ ρ⊥ (snd (fst ρₚ)) (snd (fst ρ₂))) (snd (fst ρ⊥))))
        (Hι'ₙ : coeSN {X⊤ = ΣVR Δ⊤ RA⊤' a⊤'} {Xᵣ = ΣVR Δᵣ RAᵣ' aᵣ'} {X⊥ = ΣVR Δ⊥ RA⊥' a⊥'} {Y⊤ = ΣR Γ⊤ RA⊤} {Yᵣ = ΣR Γᵣ RAᵣ} {Y⊥ = ΣR Γ⊥ RA⊥} {Xₙ = ΣVN Δₙ NA' aₙ'} {Yₙ = ΣN Γₙ NA}
                 Hι'ₚ Hι'₁ Hι'₂ Hι'⊤ Hι'ᵣ Hι'⊥ ι'ₙ
               ≡ᶠ (λ ρₚ ρ₁ ρ₂ ρ⊤ ρᵣ ρ⊥ ρₙ → sₙ (fst (fst ρₚ)) (fst (fst ρ₁)) (fst (fst ρ₂)) (fst (fst ρ⊤)) (fst (fst ρᵣ)) (fst (fst ρ⊥)) (fst (fst ρₙ))
                                       , coeᶠ (hapN eXₙ ρₚ ρ₁ ρ₂ ρ⊤ ρᵣ ρ⊥ ρₙ (snd (fst ρₚ)) (snd (fst ρ₁)) (snd (fst ρ₂)) (snd (fst ρ⊤)) (snd (fst ρᵣ)) (snd (fst ρ⊥)))
                                              (snd (fst ρₙ))))
        -- the path variable's type (Y)
        (eYₚ : (λ (ρ : Σ (Σ Δₚ FAₚ') (λ p → aₚ' (fst p) ≡ snd p)) → aₚ' (fst (fst ρ)) ≡ snd (fst ρ))
               ≡ᶠ (λ ρ → aₚ (fst (ι'ₚ ρ)) ≡ snd (ι'ₚ ρ)))
        (eY₁ : (λ (ρ : Σ (Σ Δ₁ FA₁') (λ p → a₁' (fst p) ≡ snd p)) → a₁' (fst (fst ρ)) ≡ snd (fst ρ))
               ≡ᶠ (λ ρ → a₁ (fst (ι'₁ ρ)) ≡ snd (ι'₁ ρ)))
        (eY₂ : (λ (ρ : Σ (Σ Δ₂ FA₂') (λ p → a₂' (fst p) ≡ snd p)) → a₂' (fst (fst ρ)) ≡ snd (fst ρ))
               ≡ᶠ (λ ρ → a₂ (fst (ι'₂ ρ)) ≡ snd (ι'₂ ρ)))
        (eY⊤ : _≡ᶠ_ {A = RelF (ΣVR Δ⊤ RA⊤' a⊤') (λ ρ → aₚ' (fst (fst ρ)) ≡ snd (fst ρ)) (λ ρ → a₁' (fst (fst ρ)) ≡ snd (fst ρ))}
                    (λ ρₚ ρ₁ ρ⊤ qₚ q₁ → PathOver2 (RA⊤' (fst (fst ρₚ)) (fst (fst ρ₁)) (fst (fst ρ⊤))) qₚ q₁
                                                  (a⊤' (fst (fst ρₚ)) (fst (fst ρ₁)) (fst (fst ρ⊤))) (snd (fst ρ⊤)))
                    (rx {Xᵣ = ΣVR Δ⊤ RA⊤' a⊤'} eYₚ eY₁ (λ ρₚ ρ₁ ρ⊤ qₚ q₁ →
                       PathOver2 (RA⊤ (fst (ι'ₚ ρₚ)) (fst (ι'₁ ρ₁)) (fst (ι'⊤ ρₚ ρ₁ ρ⊤))) qₚ q₁
                                 (a⊤ (fst (ι'ₚ ρₚ)) (fst (ι'₁ ρ₁)) (fst (ι'⊤ ρₚ ρ₁ ρ⊤))) (snd (ι'⊤ ρₚ ρ₁ ρ⊤)))))
        (eYᵣ : _≡ᶠ_ {A = RelF (ΣVR Δᵣ RAᵣ' aᵣ') (λ ρ → a₁' (fst (fst ρ)) ≡ snd (fst ρ)) (λ ρ → a₂' (fst (fst ρ)) ≡ snd (fst ρ))}
                    (λ ρ₁ ρ₂ ρᵣ q₁ q₂ → PathOver2 (RAᵣ' (fst (fst ρ₁)) (fst (fst ρ₂)) (fst (fst ρᵣ))) q₁ q₂
                                                  (aᵣ' (fst (fst ρ₁)) (fst (fst ρ₂)) (fst (fst ρᵣ))) (snd (fst ρᵣ)))
                    (rx {Xᵣ = ΣVR Δᵣ RAᵣ' aᵣ'} eY₁ eY₂ (λ ρ₁ ρ₂ ρᵣ q₁ q₂ →
                       PathOver2 (RAᵣ (fst (ι'₁ ρ₁)) (fst (ι'₂ ρ₂)) (fst (ι'ᵣ ρ₁ ρ₂ ρᵣ))) q₁ q₂
                                 (aᵣ (fst (ι'₁ ρ₁)) (fst (ι'₂ ρ₂)) (fst (ι'ᵣ ρ₁ ρ₂ ρᵣ))) (snd (ι'ᵣ ρ₁ ρ₂ ρᵣ)))))
        (eY⊥ : _≡ᶠ_ {A = RelF (ΣVR Δ⊥ RA⊥' a⊥') (λ ρ → aₚ' (fst (fst ρ)) ≡ snd (fst ρ)) (λ ρ → a₂' (fst (fst ρ)) ≡ snd (fst ρ))}
                    (λ ρₚ ρ₂ ρ⊥ qₚ q₂ → PathOver2 (RA⊥' (fst (fst ρₚ)) (fst (fst ρ₂)) (fst (fst ρ⊥))) qₚ q₂
                                                  (a⊥' (fst (fst ρₚ)) (fst (fst ρ₂)) (fst (fst ρ⊥))) (snd (fst ρ⊥)))
                    (rx {Xᵣ = ΣVR Δ⊥ RA⊥' a⊥'} eYₚ eY₂ (λ ρₚ ρ₂ ρ⊥ qₚ q₂ →
                       PathOver2 (RA⊥ (fst (ι'ₚ ρₚ)) (fst (ι'₂ ρ₂)) (fst (ι'⊥ ρₚ ρ₂ ρ⊥))) qₚ q₂
                                 (a⊥ (fst (ι'ₚ ρₚ)) (fst (ι'₂ ρ₂)) (fst (ι'⊥ ρₚ ρ₂ ρ⊥))) (snd (ι'⊥ ρₚ ρ₂ ρ⊥)))))
        (eYₙ : subN {X⊤ = ΣVR Δ⊤ RA⊤' a⊤'} {Xᵣ = ΣVR Δᵣ RAᵣ' aᵣ'} {X⊥ = ΣVR Δ⊥ RA⊥' a⊥'} {Xₙ = ΣVN Δₙ NA' aₙ'} {Y⊤ = ΣR Δ⊤ RA⊤'} {Yᵣ = ΣR Δᵣ RAᵣ'} {Y⊥ = ΣR Δ⊥ RA⊥'} {Yₙ = ΣN Δₙ NA'} (IdVN Δₙ NA' aₙ') fst fst fst
                    (λ _ _ ρ⊤ → fst ρ⊤) (λ _ _ ρᵣ → fst ρᵣ) (λ _ _ ρ⊥ → fst ρ⊥) (λ _ _ _ _ _ _ ρₙ → fst ρₙ)
               ≡ᶠ exN {X⊤ = ΣVR Δ⊤ RA⊤' a⊤'} {Xᵣ = ΣVR Δᵣ RAᵣ' aᵣ'} {X⊥ = ΣVR Δ⊥ RA⊥' a⊥'} {Xₙ = ΣVN Δₙ NA' aₙ'} eYₚ eY₁ eY₂ eY⊤ eYᵣ eY⊥
                      (subN {X⊤ = ΣVR Δ⊤ RA⊤' a⊤'} {Xᵣ = ΣVR Δᵣ RAᵣ' aᵣ'} {X⊥ = ΣVR Δ⊥ RA⊥' a⊥'} {Xₙ = ΣVN Δₙ NA' aₙ'} {Y⊤ = ΣR Γ⊤ RA⊤} {Yᵣ = ΣR Γᵣ RAᵣ} {Y⊥ = ΣR Γ⊥ RA⊥} {Yₙ = ΣN Γₙ NA} (IdVN Γₙ NA aₙ) ι'ₚ ι'₁ ι'₂ ι'⊤ ι'ᵣ ι'⊥ ι'ₙ))
        -- the images of ρ along ((σ ∘ (wk ∘ wk) , coe X (vz [ wk ]t)) , coe Y
        -- vz), abstracted, with their values
        {ιₚ : Σ (Σ Δₚ FAₚ') (λ p → aₚ' (fst p) ≡ snd p) → Σ (Σ Γₚ FAₚ) (λ p → aₚ (fst p) ≡ snd p)}
        {ι₁ : Σ (Σ Δ₁ FA₁') (λ p → a₁' (fst p) ≡ snd p) → Σ (Σ Γ₁ FA₁) (λ p → a₁ (fst p) ≡ snd p)}
        {ι₂ : Σ (Σ Δ₂ FA₂') (λ p → a₂' (fst p) ≡ snd p) → Σ (Σ Γ₂ FA₂) (λ p → a₂ (fst p) ≡ snd p)}
        {ι⊤ : SubR (ΣVR Δ⊤ RA⊤' a⊤') (ΣVR Γ⊤ RA⊤ a⊤) ιₚ ι₁}
        {ιᵣ : SubR (ΣVR Δᵣ RAᵣ' aᵣ') (ΣVR Γᵣ RAᵣ aᵣ) ι₁ ι₂}
        {ι⊥ : SubR (ΣVR Δ⊥ RA⊥' a⊥') (ΣVR Γ⊥ RA⊥ a⊥) ιₚ ι₂}
        {ιₙ : SubN (ΣVR Δ⊤ RA⊤' a⊤') (ΣVR Δᵣ RAᵣ' aᵣ') (ΣVR Δ⊥ RA⊥' a⊥') (ΣVR Γ⊤ RA⊤ a⊤) (ΣVR Γᵣ RAᵣ aᵣ) (ΣVR Γ⊥ RA⊥ a⊥) (ΣVN Δₙ NA' aₙ') (ΣVN Γₙ NA aₙ) ιₚ ι₁ ι₂ ι⊤ ιᵣ ι⊥}
        (Hιₚ : ιₚ ≡ᶠ (λ ρ → ι'ₚ ρ , coeᶠ (hap eYₚ ρ) (snd ρ)))
        (Hι₁ : ι₁ ≡ᶠ (λ ρ → ι'₁ ρ , coeᶠ (hap eY₁ ρ) (snd ρ)))
        (Hι₂ : ι₂ ≡ᶠ (λ ρ → ι'₂ ρ , coeᶠ (hap eY₂ ρ) (snd ρ)))
        (Hι⊤ : coeS {Xᵣ = ΣVR Δ⊤ RA⊤' a⊤'} {Yᵣ = ΣVR Γ⊤ RA⊤ a⊤} Hιₚ Hι₁ ι⊤
                 ≡ᶠ (λ ρₚ ρ₁ ρ⊤ → ι'⊤ ρₚ ρ₁ ρ⊤ , coeᶠ (hap5 eY⊤ ρₚ ρ₁ ρ⊤ (snd ρₚ) (snd ρ₁)) (snd ρ⊤)))
        (Hιᵣ : coeS {Xᵣ = ΣVR Δᵣ RAᵣ' aᵣ'} {Yᵣ = ΣVR Γᵣ RAᵣ aᵣ} Hι₁ Hι₂ ιᵣ
                 ≡ᶠ (λ ρ₁ ρ₂ ρᵣ → ι'ᵣ ρ₁ ρ₂ ρᵣ , coeᶠ (hap5 eYᵣ ρ₁ ρ₂ ρᵣ (snd ρ₁) (snd ρ₂)) (snd ρᵣ)))
        (Hι⊥ : coeS {Xᵣ = ΣVR Δ⊥ RA⊥' a⊥'} {Yᵣ = ΣVR Γ⊥ RA⊥ a⊥} Hιₚ Hι₂ ι⊥
                 ≡ᶠ (λ ρₚ ρ₂ ρ⊥ → ι'⊥ ρₚ ρ₂ ρ⊥ , coeᶠ (hap5 eY⊥ ρₚ ρ₂ ρ⊥ (snd ρₚ) (snd ρ₂)) (snd ρ⊥)))
        (Hιₙ : coeSN {X⊤ = ΣVR Δ⊤ RA⊤' a⊤'} {Xᵣ = ΣVR Δᵣ RAᵣ' aᵣ'} {X⊥ = ΣVR Δ⊥ RA⊥' a⊥'} {Y⊤ = ΣVR Γ⊤ RA⊤ a⊤} {Yᵣ = ΣVR Γᵣ RAᵣ aᵣ} {Y⊥ = ΣVR Γ⊥ RA⊥ a⊥} {Xₙ = ΣVN Δₙ NA' aₙ'} {Yₙ = ΣVN Γₙ NA aₙ} Hιₚ Hι₁ Hι₂ Hι⊤ Hιᵣ Hι⊥ ιₙ
               ≡ᶠ (λ ρₚ ρ₁ ρ₂ ρ⊤ ρᵣ ρ⊥ ρₙ → ι'ₙ ρₚ ρ₁ ρ₂ ρ⊤ ρᵣ ρ⊥ ρₙ
                                       , coeᶠ (hapN eYₙ ρₚ ρ₁ ρ₂ ρ⊤ ρᵣ ρ⊥ ρₙ (snd ρₚ) (snd ρ₁) (snd ρ₂) (snd ρ⊤) (snd ρᵣ) (snd ρ⊥)) (snd ρₙ)))
        -- the motive (C)
        (eCₚ : FCₚ' ≡ᶠ (λ ρ → FCₚ (ιₚ ρ)))
        (eC₁ : FC₁' ≡ᶠ (λ ρ → FC₁ (ι₁ ρ)))
        (eC₂ : FC₂' ≡ᶠ (λ ρ → FC₂ (ι₂ ρ)))
        (eC⊤ : RC⊤' ≡ᶠ rx {Xᵣ = ΣVR Δ⊤ RA⊤' a⊤'} eCₚ eC₁ (λ ρₚ ρ₁ ρ⊤ → RC⊤ (ιₚ ρₚ) (ι₁ ρ₁) (ι⊤ ρₚ ρ₁ ρ⊤)))
        (eCᵣ : RCᵣ' ≡ᶠ rx {Xᵣ = ΣVR Δᵣ RAᵣ' aᵣ'} eC₁ eC₂ (λ ρ₁ ρ₂ ρᵣ → RCᵣ (ι₁ ρ₁) (ι₂ ρ₂) (ιᵣ ρ₁ ρ₂ ρᵣ)))
        (eC⊥ : RC⊥' ≡ᶠ rx {Xᵣ = ΣVR Δ⊥ RA⊥' a⊥'} eCₚ eC₂ (λ ρₚ ρ₂ ρ⊥ → RC⊥ (ιₚ ρₚ) (ι₂ ρ₂) (ι⊥ ρₚ ρ₂ ρ⊥)))
        (eCₙ : NC' ≡ᶠ exN {X⊤ = ΣVR Δ⊤ RA⊤' a⊤'} {Xᵣ = ΣVR Δᵣ RAᵣ' aᵣ'} {X⊥ = ΣVR Δ⊥ RA⊥' a⊥'} {Xₙ = ΣVN Δₙ NA' aₙ'} eCₚ eC₁ eC₂ eC⊤ eCᵣ eC⊥ (subN {X⊤ = ΣVR Δ⊤ RA⊤' a⊤'} {Xᵣ = ΣVR Δᵣ RAᵣ' aᵣ'} {X⊥ = ΣVR Δ⊥ RA⊥' a⊥'} {Xₙ = ΣVN Δₙ NA' aₙ'} {Y⊤ = ΣVR Γ⊤ RA⊤ a⊤} {Yᵣ = ΣVR Γᵣ RAᵣ aᵣ} {Y⊥ = ΣVR Γ⊥ RA⊥ a⊥} {Yₙ = ΣVN Γₙ NA aₙ} NC ιₚ ι₁ ι₂ ι⊤ ιᵣ ι⊥ ιₙ))
        -- the base type and the base case along σ (D, d)
        (eDₚ : FDₚ' ≡ᶠ (λ δ → FDₚ (sₚ δ))) (eD₁ : FD₁' ≡ᶠ (λ δ → FD₁ (s₁ δ))) (eD₂ : FD₂' ≡ᶠ (λ δ → FD₂ (s₂ δ)))
        (eD⊤ : RD⊤' ≡ᶠ rx {Xᵣ = Δ⊤} eDₚ eD₁ (λ δₚ δ₁ δ⊤ → RD⊤ (sₚ δₚ) (s₁ δ₁) (s⊤ δₚ δ₁ δ⊤)))
        (eDᵣ : RDᵣ' ≡ᶠ rx {Xᵣ = Δᵣ} eD₁ eD₂ (λ δ₁ δ₂ δᵣ → RDᵣ (s₁ δ₁) (s₂ δ₂) (sᵣ δ₁ δ₂ δᵣ)))
        (eD⊥ : RD⊥' ≡ᶠ rx {Xᵣ = Δ⊥} eDₚ eD₂ (λ δₚ δ₂ δ⊥ → RD⊥ (sₚ δₚ) (s₂ δ₂) (s⊥ δₚ δ₂ δ⊥)))
        (eDₙ : ND' ≡ᶠ exN {X⊤ = Δ⊤} {Xᵣ = Δᵣ} {X⊥ = Δ⊥} {Xₙ = Δₙ} eDₚ eD₁ eD₂ eD⊤ eDᵣ eD⊥ (subN {X⊤ = Δ⊤} {Xᵣ = Δᵣ} {X⊥ = Δ⊥} {Xₙ = Δₙ} {Y⊤ = Γ⊤} {Yᵣ = Γᵣ} {Y⊥ = Γ⊥} {Yₙ = Γₙ} ND sₚ s₁ s₂ s⊤ sᵣ s⊥ sₙ))
        (edₚ : (λ δ → coeᶠ (hap eDₚ δ) (dₚ' δ)) ≡ᶠ (λ δ → dₚ (sₚ δ)))
        (ed₁ : (λ δ → coeᶠ (hap eD₁ δ) (d₁' δ)) ≡ᶠ (λ δ → d₁ (s₁ δ)))
        (ed₂ : (λ δ → coeᶠ (hap eD₂ δ) (d₂' δ)) ≡ᶠ (λ δ → d₂ (s₂ δ)))
        (ed⊤ : coeT {Xᵣ = Δ⊤} {R = λ δₚ δ₁ δ⊤ → RD⊤ (sₚ δₚ) (s₁ δ₁) (s⊤ δₚ δ₁ δ⊤)} edₚ ed₁
                    (λ δₚ δ₁ δ⊤ → coeᶠ (hap5 eD⊤ δₚ δ₁ δ⊤ (dₚ' δₚ) (d₁' δ₁)) (d⊤' δₚ δ₁ δ⊤))
               ≡ᶠ (λ δₚ δ₁ δ⊤ → d⊤ (sₚ δₚ) (s₁ δ₁) (s⊤ δₚ δ₁ δ⊤)))
        (edᵣ : coeT {Xᵣ = Δᵣ} {R = λ δ₁ δ₂ δᵣ → RDᵣ (s₁ δ₁) (s₂ δ₂) (sᵣ δ₁ δ₂ δᵣ)} ed₁ ed₂
                    (λ δ₁ δ₂ δᵣ → coeᶠ (hap5 eDᵣ δ₁ δ₂ δᵣ (d₁' δ₁) (d₂' δ₂)) (dᵣ' δ₁ δ₂ δᵣ))
               ≡ᶠ (λ δ₁ δ₂ δᵣ → dᵣ (s₁ δ₁) (s₂ δ₂) (sᵣ δ₁ δ₂ δᵣ)))
        (ed⊥ : coeT {Xᵣ = Δ⊥} {R = λ δₚ δ₂ δ⊥ → RD⊥ (sₚ δₚ) (s₂ δ₂) (s⊥ δₚ δ₂ δ⊥)} edₚ ed₂
                    (λ δₚ δ₂ δ⊥ → coeᶠ (hap5 eD⊥ δₚ δ₂ δ⊥ (dₚ' δₚ) (d₂' δ₂)) (d⊥' δₚ δ₂ δ⊥))
               ≡ᶠ (λ δₚ δ₂ δ⊥ → d⊥ (sₚ δₚ) (s₂ δ₂) (s⊥ δₚ δ₂ δ⊥)))
        (edₙ : coeTN {N = subN {X⊤ = Δ⊤} {Xᵣ = Δᵣ} {X⊥ = Δ⊥} {Xₙ = Δₙ} {Y⊤ = Γ⊤} {Yᵣ = Γᵣ} {Y⊥ = Γ⊥} {Yₙ = Γₙ} ND sₚ s₁ s₂ s⊤ sᵣ s⊥ sₙ} edₚ ed₁ ed₂ ed⊤ edᵣ ed⊥
                     (λ δₚ δ₁ δ₂ δ⊤ δᵣ δ⊥ δₙ → coeᶠ (hapN eDₙ δₚ δ₁ δ₂ δ⊤ δᵣ δ⊥ δₙ (dₚ' δₚ) (d₁' δ₁) (d₂' δ₂)
                                                          (d⊤' δₚ δ₁ δ⊤) (dᵣ' δ₁ δ₂ δᵣ) (d⊥' δₚ δ₂ δ⊥))
                                                    (dₙ' δₚ δ₁ δ₂ δ⊤ δᵣ δ⊥ δₙ))
               ≡ᶠ (λ δₚ δ₁ δ₂ δ⊤ δᵣ δ⊥ δₙ → dₙ (sₚ δₚ) (s₁ δ₁) (s₂ δ₂) (s⊤ δₚ δ₁ δ⊤) (sᵣ δ₁ δ₂ δᵣ) (s⊥ δₚ δ₂ δ⊥)
                                                (sₙ δₚ δ₁ δ₂ δ⊤ δᵣ δ⊥ δₙ)))
        -- the composite equalities of the underlying models
        (Wₚ : (λ ρ → coeᶠ (hap eCₚ ρ) (Jstd (λ z r → FCₚ' ((fst (fst ρ) , z) , r)) (coeᶠ (hap e₀ₚ' (fst (fst ρ))) (dₚ' (fst (fst ρ)))) (snd ρ)))
              ≡ᶠ (λ ρ → Jstd (λ z r → FCₚ ((fst (fst (ιₚ ρ)) , z) , r)) (coeᶠ (hap e₀ₚ (fst (fst (ιₚ ρ)))) (dₚ (fst (fst (ιₚ ρ))))) (snd (ιₚ ρ))))
        (W₁ : (λ ρ → coeᶠ (hap eC₁ ρ) (Jstd (λ z r → FC₁' ((fst (fst ρ) , z) , r)) (coeᶠ (hap e₀₁' (fst (fst ρ))) (d₁' (fst (fst ρ)))) (snd ρ)))
              ≡ᶠ (λ ρ → Jstd (λ z r → FC₁ ((fst (fst (ι₁ ρ)) , z) , r)) (coeᶠ (hap e₀₁ (fst (fst (ι₁ ρ)))) (d₁ (fst (fst (ι₁ ρ))))) (snd (ι₁ ρ))))
        (W₂ : (λ ρ → coeᶠ (hap eC₂ ρ) (Jstd (λ z r → FC₂' ((fst (fst ρ) , z) , r)) (coeᶠ (hap e₀₂' (fst (fst ρ))) (d₂' (fst (fst ρ)))) (snd ρ)))
              ≡ᶠ (λ ρ → Jstd (λ z r → FC₂ ((fst (fst (ι₂ ρ)) , z) , r)) (coeᶠ (hap e₀₂ (fst (fst (ι₂ ρ)))) (d₂ (fst (fst (ι₂ ρ))))) (snd (ι₂ ρ))))
        (W⊤ : coeT {Xᵣ = ΣVR Δ⊤ RA⊤' a⊤'} {R = λ ρₚ ρ₁ ρ⊤ → RC⊤ (ιₚ ρₚ) (ι₁ ρ₁) (ι⊤ ρₚ ρ₁ ρ⊤)}
                   Wₚ W₁
                   (λ ρₚ ρ₁ ρ⊤ → coeᶠ (hap5 eC⊤ ρₚ ρ₁ ρ⊤ _ _)
                      (JR (RA⊤' (fst (fst ρₚ)) (fst (fst ρ₁)) (fst (fst ρ⊤))) (a⊤' (fst (fst ρₚ)) (fst (fst ρ₁)) (fst (fst ρ⊤)))
                          (λ z r → FCₚ' ((fst (fst ρₚ) , z) , r)) (λ z r → FC₁' ((fst (fst ρ₁) , z) , r))
                          (λ z₁ z₂ zᵣ r₁ r₂ rᵣ c₁ c₂ → RC⊤' ((fst (fst ρₚ) , z₁) , r₁) ((fst (fst ρ₁) , z₂) , r₂) ((fst (fst ρ⊤) , zᵣ) , rᵣ) c₁ c₂)
                          (coeᶠ (hap5 e₀⊤' (fst (fst ρₚ)) (fst (fst ρ₁)) (fst (fst ρ⊤)) (dₚ' (fst (fst ρₚ))) (d₁' (fst (fst ρ₁))))
                                (d⊤' (fst (fst ρₚ)) (fst (fst ρ₁)) (fst (fst ρ⊤))))
                          (snd ρₚ) (snd ρ₁) (snd ρ⊤)))
              ≡ᶠ (λ ρₚ ρ₁ ρ⊤ →
                      JR (RA⊤ (fst (fst (ιₚ ρₚ))) (fst (fst (ι₁ ρ₁))) (fst (fst (ι⊤ ρₚ ρ₁ ρ⊤))))
                         (a⊤ (fst (fst (ιₚ ρₚ))) (fst (fst (ι₁ ρ₁))) (fst (fst (ι⊤ ρₚ ρ₁ ρ⊤))))
                         (λ z r → FCₚ ((fst (fst (ιₚ ρₚ)) , z) , r)) (λ z r → FC₁ ((fst (fst (ι₁ ρ₁)) , z) , r))
                         (λ z₁ z₂ zᵣ r₁ r₂ rᵣ c₁ c₂ → RC⊤ ((fst (fst (ιₚ ρₚ)) , z₁) , r₁) ((fst (fst (ι₁ ρ₁)) , z₂) , r₂)
                                                          ((fst (fst (ι⊤ ρₚ ρ₁ ρ⊤)) , zᵣ) , rᵣ) c₁ c₂)
                         (coeᶠ (hap5 e₀⊤ (fst (fst (ιₚ ρₚ))) (fst (fst (ι₁ ρ₁))) (fst (fst (ι⊤ ρₚ ρ₁ ρ⊤))) (dₚ (fst (fst (ιₚ ρₚ)))) (d₁ (fst (fst (ι₁ ρ₁)))))
                               (d⊤ (fst (fst (ιₚ ρₚ))) (fst (fst (ι₁ ρ₁))) (fst (fst (ι⊤ ρₚ ρ₁ ρ⊤)))))
                         (snd (ιₚ ρₚ)) (snd (ι₁ ρ₁)) (snd (ι⊤ ρₚ ρ₁ ρ⊤))))
        (Wᵣ : coeT {Xᵣ = ΣVR Δᵣ RAᵣ' aᵣ'} {R = λ ρ₁ ρ₂ ρᵣ → RCᵣ (ι₁ ρ₁) (ι₂ ρ₂) (ιᵣ ρ₁ ρ₂ ρᵣ)}
                   W₁ W₂
                   (λ ρ₁ ρ₂ ρᵣ → coeᶠ (hap5 eCᵣ ρ₁ ρ₂ ρᵣ _ _)
                      (JR (RAᵣ' (fst (fst ρ₁)) (fst (fst ρ₂)) (fst (fst ρᵣ))) (aᵣ' (fst (fst ρ₁)) (fst (fst ρ₂)) (fst (fst ρᵣ)))
                          (λ z r → FC₁' ((fst (fst ρ₁) , z) , r)) (λ z r → FC₂' ((fst (fst ρ₂) , z) , r))
                          (λ z₁ z₂ zᵣ r₁ r₂ rᵣ c₁ c₂ → RCᵣ' ((fst (fst ρ₁) , z₁) , r₁) ((fst (fst ρ₂) , z₂) , r₂) ((fst (fst ρᵣ) , zᵣ) , rᵣ) c₁ c₂)
                          (coeᶠ (hap5 e₀ᵣ' (fst (fst ρ₁)) (fst (fst ρ₂)) (fst (fst ρᵣ)) (d₁' (fst (fst ρ₁))) (d₂' (fst (fst ρ₂))))
                                (dᵣ' (fst (fst ρ₁)) (fst (fst ρ₂)) (fst (fst ρᵣ))))
                          (snd ρ₁) (snd ρ₂) (snd ρᵣ)))
              ≡ᶠ (λ ρ₁ ρ₂ ρᵣ →
                      JR (RAᵣ (fst (fst (ι₁ ρ₁))) (fst (fst (ι₂ ρ₂))) (fst (fst (ιᵣ ρ₁ ρ₂ ρᵣ))))
                         (aᵣ (fst (fst (ι₁ ρ₁))) (fst (fst (ι₂ ρ₂))) (fst (fst (ιᵣ ρ₁ ρ₂ ρᵣ))))
                         (λ z r → FC₁ ((fst (fst (ι₁ ρ₁)) , z) , r)) (λ z r → FC₂ ((fst (fst (ι₂ ρ₂)) , z) , r))
                         (λ z₁ z₂ zᵣ r₁ r₂ rᵣ c₁ c₂ → RCᵣ ((fst (fst (ι₁ ρ₁)) , z₁) , r₁) ((fst (fst (ι₂ ρ₂)) , z₂) , r₂)
                                                          ((fst (fst (ιᵣ ρ₁ ρ₂ ρᵣ)) , zᵣ) , rᵣ) c₁ c₂)
                         (coeᶠ (hap5 e₀ᵣ (fst (fst (ι₁ ρ₁))) (fst (fst (ι₂ ρ₂))) (fst (fst (ιᵣ ρ₁ ρ₂ ρᵣ))) (d₁ (fst (fst (ι₁ ρ₁)))) (d₂ (fst (fst (ι₂ ρ₂)))))
                               (dᵣ (fst (fst (ι₁ ρ₁))) (fst (fst (ι₂ ρ₂))) (fst (fst (ιᵣ ρ₁ ρ₂ ρᵣ)))))
                         (snd (ι₁ ρ₁)) (snd (ι₂ ρ₂)) (snd (ιᵣ ρ₁ ρ₂ ρᵣ))))
        (W⊥ : coeT {Xᵣ = ΣVR Δ⊥ RA⊥' a⊥'} {R = λ ρₚ ρ₂ ρ⊥ → RC⊥ (ιₚ ρₚ) (ι₂ ρ₂) (ι⊥ ρₚ ρ₂ ρ⊥)}
                   Wₚ W₂
                   (λ ρₚ ρ₂ ρ⊥ → coeᶠ (hap5 eC⊥ ρₚ ρ₂ ρ⊥ _ _)
                      (JR (RA⊥' (fst (fst ρₚ)) (fst (fst ρ₂)) (fst (fst ρ⊥))) (a⊥' (fst (fst ρₚ)) (fst (fst ρ₂)) (fst (fst ρ⊥)))
                          (λ z r → FCₚ' ((fst (fst ρₚ) , z) , r)) (λ z r → FC₂' ((fst (fst ρ₂) , z) , r))
                          (λ z₁ z₂ zᵣ r₁ r₂ rᵣ c₁ c₂ → RC⊥' ((fst (fst ρₚ) , z₁) , r₁) ((fst (fst ρ₂) , z₂) , r₂) ((fst (fst ρ⊥) , zᵣ) , rᵣ) c₁ c₂)
                          (coeᶠ (hap5 e₀⊥' (fst (fst ρₚ)) (fst (fst ρ₂)) (fst (fst ρ⊥)) (dₚ' (fst (fst ρₚ))) (d₂' (fst (fst ρ₂))))
                                (d⊥' (fst (fst ρₚ)) (fst (fst ρ₂)) (fst (fst ρ⊥))))
                          (snd ρₚ) (snd ρ₂) (snd ρ⊥)))
              ≡ᶠ (λ ρₚ ρ₂ ρ⊥ →
                      JR (RA⊥ (fst (fst (ιₚ ρₚ))) (fst (fst (ι₂ ρ₂))) (fst (fst (ι⊥ ρₚ ρ₂ ρ⊥))))
                         (a⊥ (fst (fst (ιₚ ρₚ))) (fst (fst (ι₂ ρ₂))) (fst (fst (ι⊥ ρₚ ρ₂ ρ⊥))))
                         (λ z r → FCₚ ((fst (fst (ιₚ ρₚ)) , z) , r)) (λ z r → FC₂ ((fst (fst (ι₂ ρ₂)) , z) , r))
                         (λ z₁ z₂ zᵣ r₁ r₂ rᵣ c₁ c₂ → RC⊥ ((fst (fst (ιₚ ρₚ)) , z₁) , r₁) ((fst (fst (ι₂ ρ₂)) , z₂) , r₂)
                                                          ((fst (fst (ι⊥ ρₚ ρ₂ ρ⊥)) , zᵣ) , rᵣ) c₁ c₂)
                         (coeᶠ (hap5 e₀⊥ (fst (fst (ιₚ ρₚ))) (fst (fst (ι₂ ρ₂))) (fst (fst (ι⊥ ρₚ ρ₂ ρ⊥))) (dₚ (fst (fst (ιₚ ρₚ)))) (d₂ (fst (fst (ι₂ ρ₂)))))
                               (d⊥ (fst (fst (ιₚ ρₚ))) (fst (fst (ι₂ ρ₂))) (fst (fst (ι⊥ ρₚ ρ₂ ρ⊥)))))
                         (snd (ιₚ ρₚ)) (snd (ι₂ ρ₂)) (snd (ι⊥ ρₚ ρ₂ ρ⊥))))
      → coeTN {Xₙ = ΣVN Δₙ NA' aₙ'}
              {N = subN {X⊤ = ΣVR Δ⊤ RA⊤' a⊤'} {Xᵣ = ΣVR Δᵣ RAᵣ' aᵣ'} {X⊥ = ΣVR Δ⊥ RA⊥' a⊥'} {Xₙ = ΣVN Δₙ NA' aₙ'} {Y⊤ = ΣVR Γ⊤ RA⊤ a⊤} {Yᵣ = ΣVR Γᵣ RAᵣ aᵣ} {Y⊥ = ΣVR Γ⊥ RA⊥ a⊥} {Yₙ = ΣVN Γₙ NA aₙ} NC ιₚ ι₁ ι₂ ι⊤ ιᵣ ι⊥ ιₙ}
              Wₚ W₁ W₂ W⊤ Wᵣ W⊥
              (λ ρₚ ρ₁ ρ₂ ρ⊤ ρᵣ ρ⊥ ρₙ → coeᶠ (hapN eCₙ ρₚ ρ₁ ρ₂ ρ⊤ ρᵣ ρ⊥ ρₙ _ _ _ _ _ _)
                 (Jᴺ (RA⊤' (fst (fst ρₚ)) (fst (fst ρ₁)) (fst (fst ρ⊤))) (RAᵣ' (fst (fst ρ₁)) (fst (fst ρ₂)) (fst (fst ρᵣ)))
                     (RA⊥' (fst (fst ρₚ)) (fst (fst ρ₂)) (fst (fst ρ⊥)))
                     (apn NA' (fst (fst ρₚ)) (fst (fst ρ₁)) (fst (fst ρ₂)) (fst (fst ρ⊤)) (fst (fst ρᵣ)) (fst (fst ρ⊥)) (fst (fst ρₙ)))
                     (aₙ' (fst (fst ρₚ)) (fst (fst ρ₁)) (fst (fst ρ₂)) (fst (fst ρ⊤)) (fst (fst ρᵣ)) (fst (fst ρ⊥)) (fst (fst ρₙ)))
                     (λ z r → FCₚ' ((fst (fst ρₚ) , z) , r)) (λ z r → FC₁' ((fst (fst ρ₁) , z) , r)) (λ z r → FC₂' ((fst (fst ρ₂) , z) , r))
                     (λ zₚ z₁ z⊤ qₚ q₁ q⊤ cₚ c₁ → RC⊤' ((fst (fst ρₚ) , zₚ) , qₚ) ((fst (fst ρ₁) , z₁) , q₁) ((fst (fst ρ⊤) , z⊤) , q⊤) cₚ c₁)
                     (λ z₁ z₂ zᵣ q₁ q₂ qᵣ c₁ c₂ → RCᵣ' ((fst (fst ρ₁) , z₁) , q₁) ((fst (fst ρ₂) , z₂) , q₂) ((fst (fst ρᵣ) , zᵣ) , qᵣ) c₁ c₂)
                     (λ zₚ z₂ z⊥ qₚ q₂ q⊥ cₚ c₂ → RC⊥' ((fst (fst ρₚ) , zₚ) , qₚ) ((fst (fst ρ₂) , z₂) , q₂) ((fst (fst ρ⊥) , z⊥) , q⊥) cₚ c₂)
                     (λ zₚ z₁ z₂ z⊤ zᵣ z⊥ zₙ qₚ q₁ q₂ q⊤ qᵣ q⊥ qₙ cₚ c₁ c₂ c⊤ cᵣ c⊥ →
                        apn NC' ((fst (fst ρₚ) , zₚ) , qₚ) ((fst (fst ρ₁) , z₁) , q₁) ((fst (fst ρ₂) , z₂) , q₂)
                                ((fst (fst ρ⊤) , z⊤) , q⊤) ((fst (fst ρᵣ) , zᵣ) , qᵣ) ((fst (fst ρ⊥) , z⊥) , q⊥) ((fst (fst ρₙ) , zₙ) , qₙ)
                                cₚ c₁ c₂ c⊤ cᵣ c⊥)
                     (coeᶠ (hapN e₀ₙ' (fst (fst ρₚ)) (fst (fst ρ₁)) (fst (fst ρ₂)) (fst (fst ρ⊤)) (fst (fst ρᵣ)) (fst (fst ρ⊥)) (fst (fst ρₙ))
                                 (dₚ' (fst (fst ρₚ))) (d₁' (fst (fst ρ₁))) (d₂' (fst (fst ρ₂)))
                                 (d⊤' (fst (fst ρₚ)) (fst (fst ρ₁)) (fst (fst ρ⊤))) (dᵣ' (fst (fst ρ₁)) (fst (fst ρ₂)) (fst (fst ρᵣ)))
                                 (d⊥' (fst (fst ρₚ)) (fst (fst ρ₂)) (fst (fst ρ⊥))))
                           (dₙ' (fst (fst ρₚ)) (fst (fst ρ₁)) (fst (fst ρ₂)) (fst (fst ρ⊤)) (fst (fst ρᵣ)) (fst (fst ρ⊥)) (fst (fst ρₙ))))
                     (snd (fst ρₙ)) (snd ρₚ) (snd ρ₁) (snd ρ₂) (snd ρ⊤) (snd ρᵣ) (snd ρ⊥) (snd ρₙ)))
        ≡ᶠ (λ ρₚ ρ₁ ρ₂ ρ⊤ ρᵣ ρ⊥ ρₙ →
              Jᴺ (RA⊤ (fst (fst (ιₚ ρₚ))) (fst (fst (ι₁ ρ₁))) (fst (fst (ι⊤ ρₚ ρ₁ ρ⊤))))
                 (RAᵣ (fst (fst (ι₁ ρ₁))) (fst (fst (ι₂ ρ₂))) (fst (fst (ιᵣ ρ₁ ρ₂ ρᵣ))))
                 (RA⊥ (fst (fst (ιₚ ρₚ))) (fst (fst (ι₂ ρ₂))) (fst (fst (ι⊥ ρₚ ρ₂ ρ⊥))))
                 (apn NA (fst (fst (ιₚ ρₚ))) (fst (fst (ι₁ ρ₁))) (fst (fst (ι₂ ρ₂))) (fst (fst (ι⊤ ρₚ ρ₁ ρ⊤))) (fst (fst (ιᵣ ρ₁ ρ₂ ρᵣ))) (fst (fst (ι⊥ ρₚ ρ₂ ρ⊥))) (fst (fst (ιₙ ρₚ ρ₁ ρ₂ ρ⊤ ρᵣ ρ⊥ ρₙ))))
                 (aₙ (fst (fst (ιₚ ρₚ))) (fst (fst (ι₁ ρ₁))) (fst (fst (ι₂ ρ₂))) (fst (fst (ι⊤ ρₚ ρ₁ ρ⊤))) (fst (fst (ιᵣ ρ₁ ρ₂ ρᵣ))) (fst (fst (ι⊥ ρₚ ρ₂ ρ⊥))) (fst (fst (ιₙ ρₚ ρ₁ ρ₂ ρ⊤ ρᵣ ρ⊥ ρₙ))))
                 (λ z r → FCₚ ((fst (fst (ιₚ ρₚ)) , z) , r)) (λ z r → FC₁ ((fst (fst (ι₁ ρ₁)) , z) , r))
                 (λ z r → FC₂ ((fst (fst (ι₂ ρ₂)) , z) , r))
                 (λ zₚ z₁ z⊤ qₚ q₁ q⊤ cₚ c₁ → RC⊤ ((fst (fst (ιₚ ρₚ)) , zₚ) , qₚ) ((fst (fst (ι₁ ρ₁)) , z₁) , q₁)
                                                  ((fst (fst (ι⊤ ρₚ ρ₁ ρ⊤)) , z⊤) , q⊤) cₚ c₁)
                 (λ z₁ z₂ zᵣ q₁ q₂ qᵣ c₁ c₂ → RCᵣ ((fst (fst (ι₁ ρ₁)) , z₁) , q₁) ((fst (fst (ι₂ ρ₂)) , z₂) , q₂)
                                                  ((fst (fst (ιᵣ ρ₁ ρ₂ ρᵣ)) , zᵣ) , qᵣ) c₁ c₂)
                 (λ zₚ z₂ z⊥ qₚ q₂ q⊥ cₚ c₂ → RC⊥ ((fst (fst (ιₚ ρₚ)) , zₚ) , qₚ) ((fst (fst (ι₂ ρ₂)) , z₂) , q₂)
                                                  ((fst (fst (ι⊥ ρₚ ρ₂ ρ⊥)) , z⊥) , q⊥) cₚ c₂)
                 (λ zₚ z₁ z₂ z⊤ zᵣ z⊥ zₙ qₚ q₁ q₂ q⊤ qᵣ q⊥ qₙ cₚ c₁ c₂ c⊤ cᵣ c⊥ →
                    apn NC ((fst (fst (ιₚ ρₚ)) , zₚ) , qₚ) ((fst (fst (ι₁ ρ₁)) , z₁) , q₁) ((fst (fst (ι₂ ρ₂)) , z₂) , q₂)
                           ((fst (fst (ι⊤ ρₚ ρ₁ ρ⊤)) , z⊤) , q⊤) ((fst (fst (ιᵣ ρ₁ ρ₂ ρᵣ)) , zᵣ) , qᵣ) ((fst (fst (ι⊥ ρₚ ρ₂ ρ⊥)) , z⊥) , q⊥)
                           ((fst (fst (ιₙ ρₚ ρ₁ ρ₂ ρ⊤ ρᵣ ρ⊥ ρₙ)) , zₙ) , qₙ)
                           cₚ c₁ c₂ c⊤ cᵣ c⊥)
                 (coeᶠ (hapN e₀ₙ (fst (fst (ιₚ ρₚ))) (fst (fst (ι₁ ρ₁))) (fst (fst (ι₂ ρ₂))) (fst (fst (ι⊤ ρₚ ρ₁ ρ⊤))) (fst (fst (ιᵣ ρ₁ ρ₂ ρᵣ))) (fst (fst (ι⊥ ρₚ ρ₂ ρ⊥))) (fst (fst (ιₙ ρₚ ρ₁ ρ₂ ρ⊤ ρᵣ ρ⊥ ρₙ)))
                             (dₚ (fst (fst (ιₚ ρₚ)))) (d₁ (fst (fst (ι₁ ρ₁)))) (d₂ (fst (fst (ι₂ ρ₂))))
                             (d⊤ (fst (fst (ιₚ ρₚ))) (fst (fst (ι₁ ρ₁))) (fst (fst (ι⊤ ρₚ ρ₁ ρ⊤)))) (dᵣ (fst (fst (ι₁ ρ₁))) (fst (fst (ι₂ ρ₂))) (fst (fst (ιᵣ ρ₁ ρ₂ ρᵣ))))
                             (d⊥ (fst (fst (ιₚ ρₚ))) (fst (fst (ι₂ ρ₂))) (fst (fst (ι⊥ ρₚ ρ₂ ρ⊥)))))
                       (dₙ (fst (fst (ιₚ ρₚ))) (fst (fst (ι₁ ρ₁))) (fst (fst (ι₂ ρ₂))) (fst (fst (ι⊤ ρₚ ρ₁ ρ⊤))) (fst (fst (ιᵣ ρ₁ ρ₂ ρᵣ))) (fst (fst (ι⊥ ρₚ ρ₂ ρ⊥))) (fst (fst (ιₙ ρₚ ρ₁ ρ₂ ρ⊤ ρᵣ ρ⊥ ρₙ)))))
                 (snd (fst (ιₙ ρₚ ρ₁ ρ₂ ρ⊤ ρᵣ ρ⊥ ρₙ)))
                 (snd (ιₚ ρₚ)) (snd (ι₁ ρ₁)) (snd (ι₂ ρ₂)) (snd (ι⊤ ρₚ ρ₁ ρ⊤)) (snd (ιᵣ ρ₁ ρ₂ ρᵣ)) (snd (ι⊥ ρₚ ρ₂ ρ⊥)) (snd (ιₙ ρₚ ρ₁ ρ₂ ρ⊤ ρᵣ ρ⊥ ρₙ)))
  JNN sₚ s₁ s₂ s⊤ sᵣ s⊥ sₙ a⊤ aᵣ a⊥ aₙ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ d⊤ dᵣ d⊥ dₙ reflᶠ reflᶠ reflᶠ
      reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ
      reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ
      reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ
      reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ
      reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ = reflᶠ
