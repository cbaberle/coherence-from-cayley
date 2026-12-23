{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- The five-sided relation respects J along a morphism of based path spaces,
-- the conversion JN of the outer language.
--
-- This is Syntax.RelationalModel's JNR with five sides: every model's
-- equalities are arguments, matched on reflᶠ (outer K), the conclusions of
-- the other four (W₁ W₂ Wᵣ Wω) last.  It has its own module because it is
-- the slowest of the generic lemmas.
------------------------------------------------------------------------

module Cayley.Comparison.Naturality.Elements.J where

open import Agda.Primitive
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
open import Agda.Builtin.Unit
open import Cayley.Correctness.Syntax.Base
open import Cayley.Correctness.Syntax.RelationalModel
open import Cayley.Correctness.Evaluation.StrictLifts using (PO ; PredF ; px ; hapΩ ; ΣΩ ; SubΩ ; TmΩ ; coeTΩ ; JΩ)
open import Cayley.Comparison.Naturality.Elements.Generic

-- The based path spaces of a type and a point, in each reading.
module _ {Γ₁ Γ₂ : Set} {Γᵣ : Γ₁ → Γ₂ → Set} where
  BPᵣ : {FA₁ : Γ₁ → Set} {FA₂ : Γ₂ → Set} (RA : RelF Γᵣ FA₁ FA₂) {a₁ : (γ : Γ₁) → FA₁ γ} {a₂ : (γ : Γ₂) → FA₂ γ}
      → TmR Γᵣ RA a₁ a₂ → Σ (Σ Γ₁ FA₁) (λ p → a₁ (fst p) ≡ snd p) → Σ (Σ Γ₂ FA₂) (λ p → a₂ (fst p) ≡ snd p) → Set
  BPᵣ RA aᵣ = ΣR (ΣR Γᵣ RA) (λ x₁ x₂ xᵣ q₁ q₂ → PathOver2 (RA (fst x₁) (fst x₂) (fst xᵣ)) q₁ q₂ (aᵣ (fst x₁) (fst x₂) (fst xᵣ)) (snd xᵣ))

module _ {Γ₂ : Set} {Γω : Γ₂ → Set} where
  BPω : {FA₂ : Γ₂ → Set} (ΩA : PredF Γω FA₂) {a₂ : (γ : Γ₂) → FA₂ γ} → TmΩ Γω ΩA a₂ → Σ (Σ Γ₂ FA₂) (λ p → a₂ (fst p) ≡ snd p) → Set
  BPω ΩA aω = ΣΩ (ΣΩ Γω ΩA) (λ x w q → PO (ΩA (fst x) (fst w)) q (aω (fst x) (fst w)) (snd w))

module _ {Γ∫ Γ₁ Γ₂ : Set} {Γᵣ : Γ₁ → Γ₂ → Set} {Γω : Γ₂ → Set} {Γ𝔅 : B5 Γ∫ Γ₁ Γ₂ Γᵣ Γω} where
  BP𝔅 : {FA∫ : Γ∫ → Set} {FA₁ : Γ₁ → Set} {FA₂ : Γ₂ → Set} {RA : RelF Γᵣ FA₁ FA₂} {ΩA : PredF Γω FA₂}
        (BA : RelB Γ𝔅 FA∫ FA₁ FA₂ RA ΩA)
        {a∫ : (γ : Γ∫) → FA∫ γ} {a₁ : (γ : Γ₁) → FA₁ γ} {a₂ : (γ : Γ₂) → FA₂ γ} {aᵣ : TmR Γᵣ RA a₁ a₂} {aω : TmΩ Γω ΩA a₂}
      → TmB Γ𝔅 BA a∫ a₁ a₂ aᵣ aω
      → B5 (Σ (Σ Γ∫ FA∫) (λ p → a∫ (fst p) ≡ snd p)) (Σ (Σ Γ₁ FA₁) (λ p → a₁ (fst p) ≡ snd p))
           (Σ (Σ Γ₂ FA₂) (λ p → a₂ (fst p) ≡ snd p)) (BPᵣ RA aᵣ) (BPω ΩA aω)
  BP𝔅 BA a𝔅 = ΣB (ΣB Γ𝔅 BA) (λ y∫ y₁ y₂ yᵣ yω y𝔅 q∫ q₁ q₂ qᵣ qω →
                 PO5 (BA (fst y∫) (fst y₁) (fst y₂) (fst yᵣ) (fst yω) (fst y𝔅)) q∫ q₁ q₂ qᵣ qω
                     (a𝔅 (fst y∫) (fst y₁) (fst y₂) (fst yᵣ) (fst yω) (fst y𝔅)) (snd y𝔅))

module _ {Δ∫ Δ₁ Δ₂ Γ∫ Γ₁ Γ₂ : Set} {Δᵣ : Δ₁ → Δ₂ → Set} {Δω : Δ₂ → Set} {Γᵣ : Γ₁ → Γ₂ → Set} {Γω : Γ₂ → Set}
         {Δ𝔅 : B5 Δ∫ Δ₁ Δ₂ Δᵣ Δω} {Γ𝔅 : B5 Γ∫ Γ₁ Γ₂ Γᵣ Γω} where

  JNB : (s∫ : Δ∫ → Γ∫) (s₁ : Δ₁ → Γ₁) (s₂ : Δ₂ → Γ₂) (sᵣ : SubR Δᵣ Γᵣ s₁ s₂) (sω : SubΩ Δω Γω s₂)
        (s𝔅 : SubB Δ𝔅 Γ𝔅 s∫ s₁ s₂ sᵣ sω)
        -- the type, point, motive and base case over Γ
        {FA∫ : Γ∫ → Set} {FA₁ : Γ₁ → Set} {FA₂ : Γ₂ → Set} {RA : RelF Γᵣ FA₁ FA₂} {ΩA : PredF Γω FA₂}
        {BA : RelB Γ𝔅 FA∫ FA₁ FA₂ RA ΩA}
        {a∫ : (γ : Γ∫) → FA∫ γ} {a₁ : (γ : Γ₁) → FA₁ γ} {a₂ : (γ : Γ₂) → FA₂ γ} {aᵣ : TmR Γᵣ RA a₁ a₂} {aω : TmΩ Γω ΩA a₂}
        (a𝔅 : TmB Γ𝔅 BA a∫ a₁ a₂ aᵣ aω)
        {FC∫ : Σ (Σ Γ∫ FA∫) (λ p → a∫ (fst p) ≡ snd p) → Set} {FC₁ : Σ (Σ Γ₁ FA₁) (λ p → a₁ (fst p) ≡ snd p) → Set}
        {FC₂ : Σ (Σ Γ₂ FA₂) (λ p → a₂ (fst p) ≡ snd p) → Set}
        {RC : RelF (BPᵣ RA aᵣ) FC₁ FC₂} {ΩC : PredF (BPω ΩA aω) FC₂} {BC : RelB (BP𝔅 BA a𝔅) FC∫ FC₁ FC₂ RC ΩC}
        {FD∫ : Γ∫ → Set} {FD₁ : Γ₁ → Set} {FD₂ : Γ₂ → Set} {RD : RelF Γᵣ FD₁ FD₂} {ΩD : PredF Γω FD₂}
        {BD : RelB Γ𝔅 FD∫ FD₁ FD₂ RD ΩD}
        (e₀∫ : FD∫ ≡ᶠ (λ γ → FC∫ ((γ , a∫ γ) , refl))) (e₀₁ : FD₁ ≡ᶠ (λ γ → FC₁ ((γ , a₁ γ) , refl)))
        (e₀₂ : FD₂ ≡ᶠ (λ γ → FC₂ ((γ , a₂ γ) , refl)))
        (e₀ᵣ : RD ≡ᶠ rx e₀₁ e₀₂ (λ γ₁ γ₂ γᵣ → RC ((γ₁ , a₁ γ₁) , refl) ((γ₂ , a₂ γ₂) , refl) ((γᵣ , aᵣ γ₁ γ₂ γᵣ) , refl)))
        (e₀ω : ΩD ≡ᶠ px e₀₂ (λ γ w → ΩC ((γ , a₂ γ) , refl) ((w , aω γ w) , refl)))
        (e₀𝔅 : BD ≡ᶠ rxB e₀∫ e₀₁ e₀₂ e₀ᵣ e₀ω
                         (λ γ∫ γ₁ γ₂ γᵣ γω γ𝔅 → BC ((γ∫ , a∫ γ∫) , refl) ((γ₁ , a₁ γ₁) , refl) ((γ₂ , a₂ γ₂) , refl)
                                                    ((γᵣ , aᵣ γ₁ γ₂ γᵣ) , refl) ((γω , aω γ₂ γω) , refl)
                                                    ((γ𝔅 , a𝔅 γ∫ γ₁ γ₂ γᵣ γω γ𝔅) , refl)))
        {d∫ : (γ : Γ∫) → FD∫ γ} {d₁ : (γ : Γ₁) → FD₁ γ} {d₂ : (γ : Γ₂) → FD₂ γ} {dᵣ : TmR Γᵣ RD d₁ d₂} {dω : TmΩ Γω ΩD d₂}
        (d𝔅 : TmB Γ𝔅 BD d∫ d₁ d₂ dᵣ dω)
        -- the same over Δ
        {FA∫' : Δ∫ → Set} {FA₁' : Δ₁ → Set} {FA₂' : Δ₂ → Set} {RA' : RelF Δᵣ FA₁' FA₂'} {ΩA' : PredF Δω FA₂'}
        {BA' : RelB Δ𝔅 FA∫' FA₁' FA₂' RA' ΩA'}
        {a∫' : (δ : Δ∫) → FA∫' δ} {a₁' : (δ : Δ₁) → FA₁' δ} {a₂' : (δ : Δ₂) → FA₂' δ} {aᵣ' : TmR Δᵣ RA' a₁' a₂'}
        {aω' : TmΩ Δω ΩA' a₂'} {a𝔅' : TmB Δ𝔅 BA' a∫' a₁' a₂' aᵣ' aω'}
        {FC∫' : Σ (Σ Δ∫ FA∫') (λ p → a∫' (fst p) ≡ snd p) → Set} {FC₁' : Σ (Σ Δ₁ FA₁') (λ p → a₁' (fst p) ≡ snd p) → Set}
        {FC₂' : Σ (Σ Δ₂ FA₂') (λ p → a₂' (fst p) ≡ snd p) → Set}
        {RC' : RelF (BPᵣ RA' aᵣ') FC₁' FC₂'} {ΩC' : PredF (BPω ΩA' aω') FC₂'} {BC' : RelB (BP𝔅 BA' a𝔅') FC∫' FC₁' FC₂' RC' ΩC'}
        {FD∫' : Δ∫ → Set} {FD₁' : Δ₁ → Set} {FD₂' : Δ₂ → Set} {RD' : RelF Δᵣ FD₁' FD₂'} {ΩD' : PredF Δω FD₂'}
        {BD' : RelB Δ𝔅 FD∫' FD₁' FD₂' RD' ΩD'}
        (e₀∫' : FD∫' ≡ᶠ (λ δ → FC∫' ((δ , a∫' δ) , refl))) (e₀₁' : FD₁' ≡ᶠ (λ δ → FC₁' ((δ , a₁' δ) , refl)))
        (e₀₂' : FD₂' ≡ᶠ (λ δ → FC₂' ((δ , a₂' δ) , refl)))
        (e₀ᵣ' : RD' ≡ᶠ rx e₀₁' e₀₂' (λ δ₁ δ₂ δᵣ → RC' ((δ₁ , a₁' δ₁) , refl) ((δ₂ , a₂' δ₂) , refl) ((δᵣ , aᵣ' δ₁ δ₂ δᵣ) , refl)))
        (e₀ω' : ΩD' ≡ᶠ px e₀₂' (λ δ w → ΩC' ((δ , a₂' δ) , refl) ((w , aω' δ w) , refl)))
        (e₀𝔅' : BD' ≡ᶠ rxB e₀∫' e₀₁' e₀₂' e₀ᵣ' e₀ω'
                           (λ δ∫ δ₁ δ₂ δᵣ δω δ𝔅 → BC' ((δ∫ , a∫' δ∫) , refl) ((δ₁ , a₁' δ₁) , refl) ((δ₂ , a₂' δ₂) , refl)
                                                      ((δᵣ , aᵣ' δ₁ δ₂ δᵣ) , refl) ((δω , aω' δ₂ δω) , refl)
                                                      ((δ𝔅 , a𝔅' δ∫ δ₁ δ₂ δᵣ δω δ𝔅) , refl)))
        {d∫' : (δ : Δ∫) → FD∫' δ} {d₁' : (δ : Δ₁) → FD₁' δ} {d₂' : (δ : Δ₂) → FD₂' δ} {dᵣ' : TmR Δᵣ RD' d₁' d₂'}
        {dω' : TmΩ Δω ΩD' d₂'} {d𝔅' : TmB Δ𝔅 BD' d∫' d₁' d₂' dᵣ' dω'}
        -- the type and the point along σ
        (eA∫ : FA∫' ≡ᶠ (λ δ → FA∫ (s∫ δ))) (eA₁ : FA₁' ≡ᶠ (λ δ → FA₁ (s₁ δ))) (eA₂ : FA₂' ≡ᶠ (λ δ → FA₂ (s₂ δ)))
        (eAᵣ : RA' ≡ᶠ rx eA₁ eA₂ (λ δ₁ δ₂ δᵣ → RA (s₁ δ₁) (s₂ δ₂) (sᵣ δ₁ δ₂ δᵣ)))
        (eAω : ΩA' ≡ᶠ px eA₂ (λ δ w → ΩA (s₂ δ) (sω δ w)))
        (eA𝔅 : BA' ≡ᶠ rxB eA∫ eA₁ eA₂ eAᵣ eAω
                         (λ δ∫ δ₁ δ₂ δᵣ δω δ𝔅 → BA (s∫ δ∫) (s₁ δ₁) (s₂ δ₂) (sᵣ δ₁ δ₂ δᵣ) (sω δ₂ δω) (s𝔅 δ∫ δ₁ δ₂ δᵣ δω δ𝔅)))
        (ea∫ : (λ δ → coeᶠ (hap eA∫ δ) (a∫' δ)) ≡ᶠ (λ δ → a∫ (s∫ δ))) (ea₁ : (λ δ → coeᶠ (hap eA₁ δ) (a₁' δ)) ≡ᶠ (λ δ → a₁ (s₁ δ)))
        (ea₂ : (λ δ → coeᶠ (hap eA₂ δ) (a₂' δ)) ≡ᶠ (λ δ → a₂ (s₂ δ)))
        (eaᵣ : coeT {Xᵣ = Δᵣ} {R = λ δ₁ δ₂ δᵣ → RA (s₁ δ₁) (s₂ δ₂) (sᵣ δ₁ δ₂ δᵣ)} ea₁ ea₂
                    (λ δ₁ δ₂ δᵣ → coeᶠ (hap5 eAᵣ δ₁ δ₂ δᵣ (a₁' δ₁) (a₂' δ₂)) (aᵣ' δ₁ δ₂ δᵣ))
               ≡ᶠ (λ δ₁ δ₂ δᵣ → aᵣ (s₁ δ₁) (s₂ δ₂) (sᵣ δ₁ δ₂ δᵣ)))
        (eaω : coeTΩ {Xω = Δω} {P = λ δ w → ΩA (s₂ δ) (sω δ w)} ea₂ (λ δ w → coeᶠ (hapΩ eAω δ w (a₂' δ)) (aω' δ w))
               ≡ᶠ (λ δ w → aω (s₂ δ) (sω δ w)))
        (ea𝔅 : coeTB {X𝔅 = Δ𝔅} {R = λ δ∫ δ₁ δ₂ δᵣ δω δ𝔅 → BA (s∫ δ∫) (s₁ δ₁) (s₂ δ₂) (sᵣ δ₁ δ₂ δᵣ) (sω δ₂ δω) (s𝔅 δ∫ δ₁ δ₂ δᵣ δω δ𝔅)}
                     ea∫ ea₁ ea₂ eaᵣ eaω
                     (λ δ∫ δ₁ δ₂ δᵣ δω δ𝔅 → coeᶠ (hapB eA𝔅 δ∫ δ₁ δ₂ δᵣ δω δ𝔅 (a∫' δ∫) (a₁' δ₁) (a₂' δ₂) (aᵣ' δ₁ δ₂ δᵣ) (aω' δ₂ δω))
                                                 (a𝔅' δ∫ δ₁ δ₂ δᵣ δω δ𝔅))
               ≡ᶠ (λ δ∫ δ₁ δ₂ δᵣ δω δ𝔅 → a𝔅 (s∫ δ∫) (s₁ δ₁) (s₂ δ₂) (sᵣ δ₁ δ₂ δᵣ) (sω δ₂ δω) (s𝔅 δ∫ δ₁ δ₂ δᵣ δω δ𝔅)))
        -- the variable and its path, along σ
        (X∫ : (λ (ρ : Σ (Σ Δ∫ FA∫') (λ p → a∫' (fst p) ≡ snd p)) → FA∫' (fst (fst ρ))) ≡ᶠ (λ ρ → FA∫ (s∫ (fst (fst ρ)))))
        (X₁ : (λ (ρ : Σ (Σ Δ₁ FA₁') (λ p → a₁' (fst p) ≡ snd p)) → FA₁' (fst (fst ρ))) ≡ᶠ (λ ρ → FA₁ (s₁ (fst (fst ρ)))))
        (X₂ : (λ (ρ : Σ (Σ Δ₂ FA₂') (λ p → a₂' (fst p) ≡ snd p)) → FA₂' (fst (fst ρ))) ≡ᶠ (λ ρ → FA₂ (s₂ (fst (fst ρ)))))
        (Xᵣ : _≡ᶠ_ {A = RelF (BPᵣ RA' aᵣ') (λ ρ → FA₁' (fst (fst ρ))) (λ ρ → FA₂' (fst (fst ρ)))}
                   (λ ρ₁ ρ₂ ρᵣ → RA' (fst (fst ρ₁)) (fst (fst ρ₂)) (fst (fst ρᵣ)))
                   (rx X₁ X₂ (λ ρ₁ ρ₂ ρᵣ → RA (s₁ (fst (fst ρ₁))) (s₂ (fst (fst ρ₂))) (sᵣ (fst (fst ρ₁)) (fst (fst ρ₂)) (fst (fst ρᵣ))))))
        (Xω : _≡ᶠ_ {A = PredF (BPω ΩA' aω') (λ ρ → FA₂' (fst (fst ρ)))}
                   (λ ρ w → ΩA' (fst (fst ρ)) (fst (fst w)))
                   (px X₂ (λ ρ w → ΩA (s₂ (fst (fst ρ))) (sω (fst (fst ρ)) (fst (fst w))))))
        (X𝔅 : _≡ᶠ_ {A = RelB (BP𝔅 BA' a𝔅') (λ ρ → FA∫' (fst (fst ρ))) (λ ρ → FA₁' (fst (fst ρ))) (λ ρ → FA₂' (fst (fst ρ)))
                             (λ ρ₁ ρ₂ ρᵣ → RA' (fst (fst ρ₁)) (fst (fst ρ₂)) (fst (fst ρᵣ))) (λ ρ w → ΩA' (fst (fst ρ)) (fst (fst w)))}
                   (λ ρ∫ ρ₁ ρ₂ ρᵣ ρω ρ𝔅 → BA' (fst (fst ρ∫)) (fst (fst ρ₁)) (fst (fst ρ₂)) (fst (fst ρᵣ)) (fst (fst ρω)) (fst (fst ρ𝔅)))
                   (rxB X∫ X₁ X₂ Xᵣ Xω
                        (λ ρ∫ ρ₁ ρ₂ ρᵣ ρω ρ𝔅 → BA (s∫ (fst (fst ρ∫))) (s₁ (fst (fst ρ₁))) (s₂ (fst (fst ρ₂)))
                                                   (sᵣ (fst (fst ρ₁)) (fst (fst ρ₂)) (fst (fst ρᵣ))) (sω (fst (fst ρ₂)) (fst (fst ρω)))
                                                   (s𝔅 (fst (fst ρ∫)) (fst (fst ρ₁)) (fst (fst ρ₂)) (fst (fst ρᵣ)) (fst (fst ρω)) (fst (fst ρ𝔅))))))
        (Y∫ : (λ (ρ : Σ (Σ Δ∫ FA∫') (λ p → a∫' (fst p) ≡ snd p)) → a∫' (fst (fst ρ)) ≡ snd (fst ρ))
              ≡ᶠ (λ ρ → a∫ (s∫ (fst (fst ρ))) ≡ coeᶠ (hap X∫ ρ) (snd (fst ρ))))
        (Y₁ : (λ (ρ : Σ (Σ Δ₁ FA₁') (λ p → a₁' (fst p) ≡ snd p)) → a₁' (fst (fst ρ)) ≡ snd (fst ρ))
              ≡ᶠ (λ ρ → a₁ (s₁ (fst (fst ρ))) ≡ coeᶠ (hap X₁ ρ) (snd (fst ρ))))
        (Y₂ : (λ (ρ : Σ (Σ Δ₂ FA₂') (λ p → a₂' (fst p) ≡ snd p)) → a₂' (fst (fst ρ)) ≡ snd (fst ρ))
              ≡ᶠ (λ ρ → a₂ (s₂ (fst (fst ρ))) ≡ coeᶠ (hap X₂ ρ) (snd (fst ρ))))
        (Yᵣ : _≡ᶠ_ {A = RelF (BPᵣ RA' aᵣ') (λ ρ → a₁' (fst (fst ρ)) ≡ snd (fst ρ)) (λ ρ → a₂' (fst (fst ρ)) ≡ snd (fst ρ))}
                   (λ ρ₁ ρ₂ ρᵣ q₁ q₂ → PathOver2 (RA' (fst (fst ρ₁)) (fst (fst ρ₂)) (fst (fst ρᵣ))) q₁ q₂
                                                 (aᵣ' (fst (fst ρ₁)) (fst (fst ρ₂)) (fst (fst ρᵣ))) (snd (fst ρᵣ)))
                   (rx Y₁ Y₂ (λ ρ₁ ρ₂ ρᵣ q₁ q₂ → PathOver2 (RA (s₁ (fst (fst ρ₁))) (s₂ (fst (fst ρ₂))) (sᵣ (fst (fst ρ₁)) (fst (fst ρ₂)) (fst (fst ρᵣ)))) q₁ q₂
                                                         (aᵣ (s₁ (fst (fst ρ₁))) (s₂ (fst (fst ρ₂))) (sᵣ (fst (fst ρ₁)) (fst (fst ρ₂)) (fst (fst ρᵣ))))
                                                         (coeᶠ (hap5 Xᵣ ρ₁ ρ₂ ρᵣ (snd (fst ρ₁)) (snd (fst ρ₂))) (snd (fst ρᵣ))))))
        (Yω : _≡ᶠ_ {A = PredF (BPω ΩA' aω') (λ ρ → a₂' (fst (fst ρ)) ≡ snd (fst ρ))}
                   (λ ρ w q → PO (ΩA' (fst (fst ρ)) (fst (fst w))) q (aω' (fst (fst ρ)) (fst (fst w))) (snd (fst w)))
                   (px Y₂ (λ ρ w q → PO (ΩA (s₂ (fst (fst ρ))) (sω (fst (fst ρ)) (fst (fst w)))) q
                                        (aω (s₂ (fst (fst ρ))) (sω (fst (fst ρ)) (fst (fst w))))
                                        (coeᶠ (hapΩ Xω ρ w (snd (fst ρ))) (snd (fst w))))))
        (Y𝔅 : _≡ᶠ_ {A = RelB (BP𝔅 BA' a𝔅') (λ ρ → a∫' (fst (fst ρ)) ≡ snd (fst ρ)) (λ ρ → a₁' (fst (fst ρ)) ≡ snd (fst ρ))
                             (λ ρ → a₂' (fst (fst ρ)) ≡ snd (fst ρ))
                             (λ ρ₁ ρ₂ ρᵣ q₁ q₂ → PathOver2 (RA' (fst (fst ρ₁)) (fst (fst ρ₂)) (fst (fst ρᵣ))) q₁ q₂
                                                           (aᵣ' (fst (fst ρ₁)) (fst (fst ρ₂)) (fst (fst ρᵣ))) (snd (fst ρᵣ)))
                             (λ ρ w q → PO (ΩA' (fst (fst ρ)) (fst (fst w))) q (aω' (fst (fst ρ)) (fst (fst w))) (snd (fst w)))}
                   (λ ρ∫ ρ₁ ρ₂ ρᵣ ρω ρ𝔅 q∫ q₁ q₂ qᵣ qω →
                      PO5 (BA' (fst (fst ρ∫)) (fst (fst ρ₁)) (fst (fst ρ₂)) (fst (fst ρᵣ)) (fst (fst ρω)) (fst (fst ρ𝔅))) q∫ q₁ q₂ qᵣ qω
                          (a𝔅' (fst (fst ρ∫)) (fst (fst ρ₁)) (fst (fst ρ₂)) (fst (fst ρᵣ)) (fst (fst ρω)) (fst (fst ρ𝔅))) (snd (fst ρ𝔅)))
                   (rxB Y∫ Y₁ Y₂ Yᵣ Yω
                        (λ ρ∫ ρ₁ ρ₂ ρᵣ ρω ρ𝔅 q∫ q₁ q₂ qᵣ qω →
                           PO5 (BA (s∫ (fst (fst ρ∫))) (s₁ (fst (fst ρ₁))) (s₂ (fst (fst ρ₂))) (sᵣ (fst (fst ρ₁)) (fst (fst ρ₂)) (fst (fst ρᵣ)))
                                   (sω (fst (fst ρ₂)) (fst (fst ρω))) (s𝔅 (fst (fst ρ∫)) (fst (fst ρ₁)) (fst (fst ρ₂)) (fst (fst ρᵣ)) (fst (fst ρω)) (fst (fst ρ𝔅))))
                               q∫ q₁ q₂ qᵣ qω
                               (a𝔅 (s∫ (fst (fst ρ∫))) (s₁ (fst (fst ρ₁))) (s₂ (fst (fst ρ₂))) (sᵣ (fst (fst ρ₁)) (fst (fst ρ₂)) (fst (fst ρᵣ)))
                                   (sω (fst (fst ρ₂)) (fst (fst ρω))) (s𝔅 (fst (fst ρ∫)) (fst (fst ρ₁)) (fst (fst ρ₂)) (fst (fst ρᵣ)) (fst (fst ρω)) (fst (fst ρ𝔅))))
                               (coeᶠ (hapB X𝔅 ρ∫ ρ₁ ρ₂ ρᵣ ρω ρ𝔅 (snd (fst ρ∫)) (snd (fst ρ₁)) (snd (fst ρ₂)) (snd (fst ρᵣ)) (snd (fst ρω)))
                                     (snd (fst ρ𝔅))))))
        -- the motive along σ
        (eC∫ : FC∫' ≡ᶠ (λ ρ → FC∫ ((s∫ (fst (fst ρ)) , coeᶠ (hap X∫ ρ) (snd (fst ρ))) , coeᶠ (hap Y∫ ρ) (snd ρ))))
        (eC₁ : FC₁' ≡ᶠ (λ ρ → FC₁ ((s₁ (fst (fst ρ)) , coeᶠ (hap X₁ ρ) (snd (fst ρ))) , coeᶠ (hap Y₁ ρ) (snd ρ))))
        (eC₂ : FC₂' ≡ᶠ (λ ρ → FC₂ ((s₂ (fst (fst ρ)) , coeᶠ (hap X₂ ρ) (snd (fst ρ))) , coeᶠ (hap Y₂ ρ) (snd ρ))))
        (eCᵣ : RC' ≡ᶠ rx eC₁ eC₂ (λ ρ₁ ρ₂ ρᵣ → RC ((s₁ (fst (fst ρ₁)) , coeᶠ (hap X₁ ρ₁) (snd (fst ρ₁))) , coeᶠ (hap Y₁ ρ₁) (snd ρ₁))
                                                  ((s₂ (fst (fst ρ₂)) , coeᶠ (hap X₂ ρ₂) (snd (fst ρ₂))) , coeᶠ (hap Y₂ ρ₂) (snd ρ₂))
                                                  ((sᵣ (fst (fst ρ₁)) (fst (fst ρ₂)) (fst (fst ρᵣ)) , coeᶠ (hap5 Xᵣ ρ₁ ρ₂ ρᵣ (snd (fst ρ₁)) (snd (fst ρ₂))) (snd (fst ρᵣ)))
                                                   , coeᶠ (hap5 Yᵣ ρ₁ ρ₂ ρᵣ (snd ρ₁) (snd ρ₂)) (snd ρᵣ))))
        (eCω : ΩC' ≡ᶠ px eC₂ (λ ρ w → ΩC ((s₂ (fst (fst ρ)) , coeᶠ (hap X₂ ρ) (snd (fst ρ))) , coeᶠ (hap Y₂ ρ) (snd ρ))
                                         ((sω (fst (fst ρ)) (fst (fst w)) , coeᶠ (hapΩ Xω ρ w (snd (fst ρ))) (snd (fst w)))
                                          , coeᶠ (hapΩ Yω ρ w (snd ρ)) (snd w))))
        (eC𝔅 : BC' ≡ᶠ rxB eC∫ eC₁ eC₂ eCᵣ eCω
                         (λ ρ∫ ρ₁ ρ₂ ρᵣ ρω ρ𝔅 →
                            BC ((s∫ (fst (fst ρ∫)) , coeᶠ (hap X∫ ρ∫) (snd (fst ρ∫))) , coeᶠ (hap Y∫ ρ∫) (snd ρ∫))
                               ((s₁ (fst (fst ρ₁)) , coeᶠ (hap X₁ ρ₁) (snd (fst ρ₁))) , coeᶠ (hap Y₁ ρ₁) (snd ρ₁))
                               ((s₂ (fst (fst ρ₂)) , coeᶠ (hap X₂ ρ₂) (snd (fst ρ₂))) , coeᶠ (hap Y₂ ρ₂) (snd ρ₂))
                               ((sᵣ (fst (fst ρ₁)) (fst (fst ρ₂)) (fst (fst ρᵣ)) , coeᶠ (hap5 Xᵣ ρ₁ ρ₂ ρᵣ (snd (fst ρ₁)) (snd (fst ρ₂))) (snd (fst ρᵣ)))
                                , coeᶠ (hap5 Yᵣ ρ₁ ρ₂ ρᵣ (snd ρ₁) (snd ρ₂)) (snd ρᵣ))
                               ((sω (fst (fst ρ₂)) (fst (fst ρω)) , coeᶠ (hapΩ Xω ρ₂ ρω (snd (fst ρ₂))) (snd (fst ρω)))
                                , coeᶠ (hapΩ Yω ρ₂ ρω (snd ρ₂)) (snd ρω))
                               ((s𝔅 (fst (fst ρ∫)) (fst (fst ρ₁)) (fst (fst ρ₂)) (fst (fst ρᵣ)) (fst (fst ρω)) (fst (fst ρ𝔅))
                                 , coeᶠ (hapB X𝔅 ρ∫ ρ₁ ρ₂ ρᵣ ρω ρ𝔅 (snd (fst ρ∫)) (snd (fst ρ₁)) (snd (fst ρ₂)) (snd (fst ρᵣ)) (snd (fst ρω)))
                                        (snd (fst ρ𝔅)))
                                , coeᶠ (hapB Y𝔅 ρ∫ ρ₁ ρ₂ ρᵣ ρω ρ𝔅 (snd ρ∫) (snd ρ₁) (snd ρ₂) (snd ρᵣ) (snd ρω)) (snd ρ𝔅))))
        -- the base cases along σ
        (eD∫ : FD∫' ≡ᶠ (λ δ → FD∫ (s∫ δ))) (eD₁ : FD₁' ≡ᶠ (λ δ → FD₁ (s₁ δ))) (eD₂ : FD₂' ≡ᶠ (λ δ → FD₂ (s₂ δ)))
        (eDᵣ : RD' ≡ᶠ rx eD₁ eD₂ (λ δ₁ δ₂ δᵣ → RD (s₁ δ₁) (s₂ δ₂) (sᵣ δ₁ δ₂ δᵣ)))
        (eDω : ΩD' ≡ᶠ px eD₂ (λ δ w → ΩD (s₂ δ) (sω δ w)))
        (eD𝔅 : BD' ≡ᶠ rxB eD∫ eD₁ eD₂ eDᵣ eDω
                         (λ δ∫ δ₁ δ₂ δᵣ δω δ𝔅 → BD (s∫ δ∫) (s₁ δ₁) (s₂ δ₂) (sᵣ δ₁ δ₂ δᵣ) (sω δ₂ δω) (s𝔅 δ∫ δ₁ δ₂ δᵣ δω δ𝔅)))
        (ed∫ : (λ δ → coeᶠ (hap eD∫ δ) (d∫' δ)) ≡ᶠ (λ δ → d∫ (s∫ δ))) (ed₁ : (λ δ → coeᶠ (hap eD₁ δ) (d₁' δ)) ≡ᶠ (λ δ → d₁ (s₁ δ)))
        (ed₂ : (λ δ → coeᶠ (hap eD₂ δ) (d₂' δ)) ≡ᶠ (λ δ → d₂ (s₂ δ)))
        (edᵣ : coeT {Xᵣ = Δᵣ} {R = λ δ₁ δ₂ δᵣ → RD (s₁ δ₁) (s₂ δ₂) (sᵣ δ₁ δ₂ δᵣ)} ed₁ ed₂
                    (λ δ₁ δ₂ δᵣ → coeᶠ (hap5 eDᵣ δ₁ δ₂ δᵣ (d₁' δ₁) (d₂' δ₂)) (dᵣ' δ₁ δ₂ δᵣ))
               ≡ᶠ (λ δ₁ δ₂ δᵣ → dᵣ (s₁ δ₁) (s₂ δ₂) (sᵣ δ₁ δ₂ δᵣ)))
        (edω : coeTΩ {Xω = Δω} {P = λ δ w → ΩD (s₂ δ) (sω δ w)} ed₂ (λ δ w → coeᶠ (hapΩ eDω δ w (d₂' δ)) (dω' δ w))
               ≡ᶠ (λ δ w → dω (s₂ δ) (sω δ w)))
        (ed𝔅 : coeTB {X𝔅 = Δ𝔅} {R = λ δ∫ δ₁ δ₂ δᵣ δω δ𝔅 → BD (s∫ δ∫) (s₁ δ₁) (s₂ δ₂) (sᵣ δ₁ δ₂ δᵣ) (sω δ₂ δω) (s𝔅 δ∫ δ₁ δ₂ δᵣ δω δ𝔅)}
                     ed∫ ed₁ ed₂ edᵣ edω
                     (λ δ∫ δ₁ δ₂ δᵣ δω δ𝔅 → coeᶠ (hapB eD𝔅 δ∫ δ₁ δ₂ δᵣ δω δ𝔅 (d∫' δ∫) (d₁' δ₁) (d₂' δ₂) (dᵣ' δ₁ δ₂ δᵣ) (dω' δ₂ δω))
                                                 (d𝔅' δ∫ δ₁ δ₂ δᵣ δω δ𝔅))
               ≡ᶠ (λ δ∫ δ₁ δ₂ δᵣ δω δ𝔅 → d𝔅 (s∫ δ∫) (s₁ δ₁) (s₂ δ₂) (sᵣ δ₁ δ₂ δᵣ) (sω δ₂ δω) (s𝔅 δ∫ δ₁ δ₂ δᵣ δω δ𝔅)))
        -- the other models' JN
        (W∫ : (λ ρ → coeᶠ (hap eC∫ ρ) (Jstd (λ z r → FC∫' ((fst (fst ρ) , z) , r)) (coeᶠ (hap e₀∫' (fst (fst ρ))) (d∫' (fst (fst ρ)))) (snd ρ)))
              ≡ᶠ (λ ρ → Jstd (λ z r → FC∫ ((s∫ (fst (fst ρ)) , z) , r)) (coeᶠ (hap e₀∫ (s∫ (fst (fst ρ)))) (d∫ (s∫ (fst (fst ρ)))))
                             (coeᶠ (hap Y∫ ρ) (snd ρ))))
        (W₁ : (λ ρ → coeᶠ (hap eC₁ ρ) (Jstd (λ z r → FC₁' ((fst (fst ρ) , z) , r)) (coeᶠ (hap e₀₁' (fst (fst ρ))) (d₁' (fst (fst ρ)))) (snd ρ)))
              ≡ᶠ (λ ρ → Jstd (λ z r → FC₁ ((s₁ (fst (fst ρ)) , z) , r)) (coeᶠ (hap e₀₁ (s₁ (fst (fst ρ)))) (d₁ (s₁ (fst (fst ρ)))))
                             (coeᶠ (hap Y₁ ρ) (snd ρ))))
        (W₂ : (λ ρ → coeᶠ (hap eC₂ ρ) (Jstd (λ z r → FC₂' ((fst (fst ρ) , z) , r)) (coeᶠ (hap e₀₂' (fst (fst ρ))) (d₂' (fst (fst ρ)))) (snd ρ)))
              ≡ᶠ (λ ρ → Jstd (λ z r → FC₂ ((s₂ (fst (fst ρ)) , z) , r)) (coeᶠ (hap e₀₂ (s₂ (fst (fst ρ)))) (d₂ (s₂ (fst (fst ρ)))))
                             (coeᶠ (hap Y₂ ρ) (snd ρ))))
        (Wᵣ : coeT {Xᵣ = BPᵣ RA' aᵣ'}
                   {R = λ ρ₁ ρ₂ ρᵣ → RC ((s₁ (fst (fst ρ₁)) , coeᶠ (hap X₁ ρ₁) (snd (fst ρ₁))) , coeᶠ (hap Y₁ ρ₁) (snd ρ₁))
                                        ((s₂ (fst (fst ρ₂)) , coeᶠ (hap X₂ ρ₂) (snd (fst ρ₂))) , coeᶠ (hap Y₂ ρ₂) (snd ρ₂))
                                        ((sᵣ (fst (fst ρ₁)) (fst (fst ρ₂)) (fst (fst ρᵣ)) , coeᶠ (hap5 Xᵣ ρ₁ ρ₂ ρᵣ (snd (fst ρ₁)) (snd (fst ρ₂))) (snd (fst ρᵣ)))
                                         , coeᶠ (hap5 Yᵣ ρ₁ ρ₂ ρᵣ (snd ρ₁) (snd ρ₂)) (snd ρᵣ))}
                   W₁ W₂
                   (λ ρ₁ ρ₂ ρᵣ → coeᶠ (hap5 eCᵣ ρ₁ ρ₂ ρᵣ _ _)
                      (JR (RA' (fst (fst ρ₁)) (fst (fst ρ₂)) (fst (fst ρᵣ))) (aᵣ' (fst (fst ρ₁)) (fst (fst ρ₂)) (fst (fst ρᵣ)))
                          (λ z r → FC₁' ((fst (fst ρ₁) , z) , r)) (λ z r → FC₂' ((fst (fst ρ₂) , z) , r))
                          (λ z₁ z₂ zᵣ r₁ r₂ rᵣ c₁ c₂ → RC' ((fst (fst ρ₁) , z₁) , r₁) ((fst (fst ρ₂) , z₂) , r₂) ((fst (fst ρᵣ) , zᵣ) , rᵣ) c₁ c₂)
                          (coeᶠ (hap5 e₀ᵣ' (fst (fst ρ₁)) (fst (fst ρ₂)) (fst (fst ρᵣ)) (d₁' (fst (fst ρ₁))) (d₂' (fst (fst ρ₂))))
                                (dᵣ' (fst (fst ρ₁)) (fst (fst ρ₂)) (fst (fst ρᵣ))))
                          (snd ρ₁) (snd ρ₂) (snd ρᵣ)))
              ≡ᶠ (λ ρ₁ ρ₂ ρᵣ →
                      JR (RA (s₁ (fst (fst ρ₁))) (s₂ (fst (fst ρ₂))) (sᵣ (fst (fst ρ₁)) (fst (fst ρ₂)) (fst (fst ρᵣ))))
                         (aᵣ (s₁ (fst (fst ρ₁))) (s₂ (fst (fst ρ₂))) (sᵣ (fst (fst ρ₁)) (fst (fst ρ₂)) (fst (fst ρᵣ))))
                         (λ z r → FC₁ ((s₁ (fst (fst ρ₁)) , z) , r)) (λ z r → FC₂ ((s₂ (fst (fst ρ₂)) , z) , r))
                         (λ z₁ z₂ zᵣ r₁ r₂ rᵣ c₁ c₂ → RC ((s₁ (fst (fst ρ₁)) , z₁) , r₁) ((s₂ (fst (fst ρ₂)) , z₂) , r₂)
                                                          ((sᵣ (fst (fst ρ₁)) (fst (fst ρ₂)) (fst (fst ρᵣ)) , zᵣ) , rᵣ) c₁ c₂)
                         (coeᶠ (hap5 e₀ᵣ (s₁ (fst (fst ρ₁))) (s₂ (fst (fst ρ₂))) (sᵣ (fst (fst ρ₁)) (fst (fst ρ₂)) (fst (fst ρᵣ)))
                                     (d₁ (s₁ (fst (fst ρ₁)))) (d₂ (s₂ (fst (fst ρ₂)))))
                               (dᵣ (s₁ (fst (fst ρ₁))) (s₂ (fst (fst ρ₂))) (sᵣ (fst (fst ρ₁)) (fst (fst ρ₂)) (fst (fst ρᵣ)))))
                         (coeᶠ (hap Y₁ ρ₁) (snd ρ₁)) (coeᶠ (hap Y₂ ρ₂) (snd ρ₂)) (coeᶠ (hap5 Yᵣ ρ₁ ρ₂ ρᵣ (snd ρ₁) (snd ρ₂)) (snd ρᵣ))))
        (Wω : coeTΩ {Xω = BPω ΩA' aω'}
                    {P = λ ρ w → ΩC ((s₂ (fst (fst ρ)) , coeᶠ (hap X₂ ρ) (snd (fst ρ))) , coeᶠ (hap Y₂ ρ) (snd ρ))
                                    ((sω (fst (fst ρ)) (fst (fst w)) , coeᶠ (hapΩ Xω ρ w (snd (fst ρ))) (snd (fst w)))
                                     , coeᶠ (hapΩ Yω ρ w (snd ρ)) (snd w))}
                    W₂
                    (λ ρ w → coeᶠ (hapΩ eCω ρ w _)
                       (JΩ (ΩA' (fst (fst ρ)) (fst (fst w))) (aω' (fst (fst ρ)) (fst (fst w)))
                           (λ z r → FC₂' ((fst (fst ρ) , z) , r))
                           (λ z ž r ř c → ΩC' ((fst (fst ρ) , z) , r) ((fst (fst w) , ž) , ř) c)
                           (coeᶠ (hapΩ e₀ω' (fst (fst ρ)) (fst (fst w)) (d₂' (fst (fst ρ)))) (dω' (fst (fst ρ)) (fst (fst w))))
                           (snd ρ) (snd w)))
              ≡ᶠ (λ ρ w →
                    JΩ (ΩA (s₂ (fst (fst ρ))) (sω (fst (fst ρ)) (fst (fst w)))) (aω (s₂ (fst (fst ρ))) (sω (fst (fst ρ)) (fst (fst w))))
                       (λ z r → FC₂ ((s₂ (fst (fst ρ)) , z) , r))
                       (λ z ž r ř c → ΩC ((s₂ (fst (fst ρ)) , z) , r) ((sω (fst (fst ρ)) (fst (fst w)) , ž) , ř) c)
                       (coeᶠ (hapΩ e₀ω (s₂ (fst (fst ρ))) (sω (fst (fst ρ)) (fst (fst w))) (d₂ (s₂ (fst (fst ρ)))))
                             (dω (s₂ (fst (fst ρ))) (sω (fst (fst ρ)) (fst (fst w)))))
                       (coeᶠ (hap Y₂ ρ) (snd ρ)) (coeᶠ (hapΩ Yω ρ w (snd ρ)) (snd w))))
      → coeTB {X𝔅 = BP𝔅 BA' a𝔅'}
              {R = λ ρ∫ ρ₁ ρ₂ ρᵣ ρω ρ𝔅 →
                     BC ((s∫ (fst (fst ρ∫)) , coeᶠ (hap X∫ ρ∫) (snd (fst ρ∫))) , coeᶠ (hap Y∫ ρ∫) (snd ρ∫))
                        ((s₁ (fst (fst ρ₁)) , coeᶠ (hap X₁ ρ₁) (snd (fst ρ₁))) , coeᶠ (hap Y₁ ρ₁) (snd ρ₁))
                        ((s₂ (fst (fst ρ₂)) , coeᶠ (hap X₂ ρ₂) (snd (fst ρ₂))) , coeᶠ (hap Y₂ ρ₂) (snd ρ₂))
                        ((sᵣ (fst (fst ρ₁)) (fst (fst ρ₂)) (fst (fst ρᵣ)) , coeᶠ (hap5 Xᵣ ρ₁ ρ₂ ρᵣ (snd (fst ρ₁)) (snd (fst ρ₂))) (snd (fst ρᵣ)))
                         , coeᶠ (hap5 Yᵣ ρ₁ ρ₂ ρᵣ (snd ρ₁) (snd ρ₂)) (snd ρᵣ))
                        ((sω (fst (fst ρ₂)) (fst (fst ρω)) , coeᶠ (hapΩ Xω ρ₂ ρω (snd (fst ρ₂))) (snd (fst ρω)))
                         , coeᶠ (hapΩ Yω ρ₂ ρω (snd ρ₂)) (snd ρω))
                        ((s𝔅 (fst (fst ρ∫)) (fst (fst ρ₁)) (fst (fst ρ₂)) (fst (fst ρᵣ)) (fst (fst ρω)) (fst (fst ρ𝔅))
                          , coeᶠ (hapB X𝔅 ρ∫ ρ₁ ρ₂ ρᵣ ρω ρ𝔅 (snd (fst ρ∫)) (snd (fst ρ₁)) (snd (fst ρ₂)) (snd (fst ρᵣ)) (snd (fst ρω)))
                                 (snd (fst ρ𝔅)))
                         , coeᶠ (hapB Y𝔅 ρ∫ ρ₁ ρ₂ ρᵣ ρω ρ𝔅 (snd ρ∫) (snd ρ₁) (snd ρ₂) (snd ρᵣ) (snd ρω)) (snd ρ𝔅))}
              W∫ W₁ W₂ Wᵣ Wω
              (λ ρ∫ ρ₁ ρ₂ ρᵣ ρω ρ𝔅 → coeᶠ (hapB eC𝔅 ρ∫ ρ₁ ρ₂ ρᵣ ρω ρ𝔅 _ _ _ _ _)
                 (JB (BA' (fst (fst ρ∫)) (fst (fst ρ₁)) (fst (fst ρ₂)) (fst (fst ρᵣ)) (fst (fst ρω)) (fst (fst ρ𝔅)))
                     (a𝔅' (fst (fst ρ∫)) (fst (fst ρ₁)) (fst (fst ρ₂)) (fst (fst ρᵣ)) (fst (fst ρω)) (fst (fst ρ𝔅)))
                     (λ z r → FC∫' ((fst (fst ρ∫) , z) , r)) (λ z r → FC₁' ((fst (fst ρ₁) , z) , r)) (λ z r → FC₂' ((fst (fst ρ₂) , z) , r))
                     (λ z₁ z₂ zᵣ r₁ r₂ rᵣ c₁ c₂ → RC' ((fst (fst ρ₁) , z₁) , r₁) ((fst (fst ρ₂) , z₂) , r₂) ((fst (fst ρᵣ) , zᵣ) , rᵣ) c₁ c₂)
                     (λ z ž r ř c → ΩC' ((fst (fst ρ₂) , z) , r) ((fst (fst ρω) , ž) , ř) c)
                     (λ z∫ z₁ z₂ zᵣ zω z𝔅 r∫ r₁ r₂ rᵣ rω r𝔅 c∫ c₁ c₂ cᵣ cω →
                        BC' ((fst (fst ρ∫) , z∫) , r∫) ((fst (fst ρ₁) , z₁) , r₁) ((fst (fst ρ₂) , z₂) , r₂) ((fst (fst ρᵣ) , zᵣ) , rᵣ)
                            ((fst (fst ρω) , zω) , rω) ((fst (fst ρ𝔅) , z𝔅) , r𝔅) c∫ c₁ c₂ cᵣ cω)
                     (coeᶠ (hapB e₀𝔅' (fst (fst ρ∫)) (fst (fst ρ₁)) (fst (fst ρ₂)) (fst (fst ρᵣ)) (fst (fst ρω)) (fst (fst ρ𝔅))
                                 (d∫' (fst (fst ρ∫))) (d₁' (fst (fst ρ₁))) (d₂' (fst (fst ρ₂))) (dᵣ' (fst (fst ρ₁)) (fst (fst ρ₂)) (fst (fst ρᵣ)))
                                 (dω' (fst (fst ρ₂)) (fst (fst ρω))))
                           (d𝔅' (fst (fst ρ∫)) (fst (fst ρ₁)) (fst (fst ρ₂)) (fst (fst ρᵣ)) (fst (fst ρω)) (fst (fst ρ𝔅))))
                     (snd ρ∫) (snd ρ₁) (snd ρ₂) (snd ρᵣ) (snd ρω) (snd ρ𝔅)))
        ≡ᶠ (λ ρ∫ ρ₁ ρ₂ ρᵣ ρω ρ𝔅 →
              JB (BA (s∫ (fst (fst ρ∫))) (s₁ (fst (fst ρ₁))) (s₂ (fst (fst ρ₂))) (sᵣ (fst (fst ρ₁)) (fst (fst ρ₂)) (fst (fst ρᵣ)))
                     (sω (fst (fst ρ₂)) (fst (fst ρω))) (s𝔅 (fst (fst ρ∫)) (fst (fst ρ₁)) (fst (fst ρ₂)) (fst (fst ρᵣ)) (fst (fst ρω)) (fst (fst ρ𝔅))))
                 (a𝔅 (s∫ (fst (fst ρ∫))) (s₁ (fst (fst ρ₁))) (s₂ (fst (fst ρ₂))) (sᵣ (fst (fst ρ₁)) (fst (fst ρ₂)) (fst (fst ρᵣ)))
                     (sω (fst (fst ρ₂)) (fst (fst ρω))) (s𝔅 (fst (fst ρ∫)) (fst (fst ρ₁)) (fst (fst ρ₂)) (fst (fst ρᵣ)) (fst (fst ρω)) (fst (fst ρ𝔅))))
                 (λ z r → FC∫ ((s∫ (fst (fst ρ∫)) , z) , r)) (λ z r → FC₁ ((s₁ (fst (fst ρ₁)) , z) , r)) (λ z r → FC₂ ((s₂ (fst (fst ρ₂)) , z) , r))
                 (λ z₁ z₂ zᵣ r₁ r₂ rᵣ c₁ c₂ → RC ((s₁ (fst (fst ρ₁)) , z₁) , r₁) ((s₂ (fst (fst ρ₂)) , z₂) , r₂)
                                                  ((sᵣ (fst (fst ρ₁)) (fst (fst ρ₂)) (fst (fst ρᵣ)) , zᵣ) , rᵣ) c₁ c₂)
                 (λ z ž r ř c → ΩC ((s₂ (fst (fst ρ₂)) , z) , r) ((sω (fst (fst ρ₂)) (fst (fst ρω)) , ž) , ř) c)
                 (λ z∫ z₁ z₂ zᵣ zω z𝔅 r∫ r₁ r₂ rᵣ rω r𝔅 c∫ c₁ c₂ cᵣ cω →
                    BC ((s∫ (fst (fst ρ∫)) , z∫) , r∫) ((s₁ (fst (fst ρ₁)) , z₁) , r₁) ((s₂ (fst (fst ρ₂)) , z₂) , r₂)
                       ((sᵣ (fst (fst ρ₁)) (fst (fst ρ₂)) (fst (fst ρᵣ)) , zᵣ) , rᵣ) ((sω (fst (fst ρ₂)) (fst (fst ρω)) , zω) , rω)
                       ((s𝔅 (fst (fst ρ∫)) (fst (fst ρ₁)) (fst (fst ρ₂)) (fst (fst ρᵣ)) (fst (fst ρω)) (fst (fst ρ𝔅)) , z𝔅) , r𝔅)
                       c∫ c₁ c₂ cᵣ cω)
                 (coeᶠ (hapB e₀𝔅 (s∫ (fst (fst ρ∫))) (s₁ (fst (fst ρ₁))) (s₂ (fst (fst ρ₂))) (sᵣ (fst (fst ρ₁)) (fst (fst ρ₂)) (fst (fst ρᵣ)))
                             (sω (fst (fst ρ₂)) (fst (fst ρω)))
                             (s𝔅 (fst (fst ρ∫)) (fst (fst ρ₁)) (fst (fst ρ₂)) (fst (fst ρᵣ)) (fst (fst ρω)) (fst (fst ρ𝔅)))
                             (d∫ (s∫ (fst (fst ρ∫)))) (d₁ (s₁ (fst (fst ρ₁)))) (d₂ (s₂ (fst (fst ρ₂))))
                             (dᵣ (s₁ (fst (fst ρ₁))) (s₂ (fst (fst ρ₂))) (sᵣ (fst (fst ρ₁)) (fst (fst ρ₂)) (fst (fst ρᵣ))))
                             (dω (s₂ (fst (fst ρ₂))) (sω (fst (fst ρ₂)) (fst (fst ρω)))))
                       (d𝔅 (s∫ (fst (fst ρ∫))) (s₁ (fst (fst ρ₁))) (s₂ (fst (fst ρ₂))) (sᵣ (fst (fst ρ₁)) (fst (fst ρ₂)) (fst (fst ρᵣ)))
                           (sω (fst (fst ρ₂)) (fst (fst ρω)))
                           (s𝔅 (fst (fst ρ∫)) (fst (fst ρ₁)) (fst (fst ρ₂)) (fst (fst ρᵣ)) (fst (fst ρω)) (fst (fst ρ𝔅)))))
                 (coeᶠ (hap Y∫ ρ∫) (snd ρ∫)) (coeᶠ (hap Y₁ ρ₁) (snd ρ₁)) (coeᶠ (hap Y₂ ρ₂) (snd ρ₂))
                 (coeᶠ (hap5 Yᵣ ρ₁ ρ₂ ρᵣ (snd ρ₁) (snd ρ₂)) (snd ρᵣ)) (coeᶠ (hapΩ Yω ρ₂ ρω (snd ρ₂)) (snd ρω))
                 (coeᶠ (hapB Y𝔅 ρ∫ ρ₁ ρ₂ ρᵣ ρω ρ𝔅 (snd ρ∫) (snd ρ₁) (snd ρ₂) (snd ρᵣ) (snd ρω)) (snd ρ𝔅)))
  JNB s∫ s₁ s₂ sᵣ sω s𝔅 a𝔅 reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ d𝔅
      reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ = reflᶠ
