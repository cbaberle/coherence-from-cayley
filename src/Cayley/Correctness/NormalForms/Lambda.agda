{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- Normal-form evidence respects the conversions that move application along
-- a conversion of Π-types.
--
-- These are unlam-ΠC and unlamo-ΠoC.  The lemma unlamΠCN takes the
-- evidence's Π conversion as a hypothesis (Πeq: at the model, N≈ (ΠC d e))
-- instead of restating ΠCN, and its weakenings go through apfst, a typed
-- apᶠ, because inferring the implicit types of apᶠ is slow.
------------------------------------------------------------------------

module Cayley.Correctness.NormalForms.Lambda where

open import Agda.Primitive
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
open import Agda.Builtin.Unit
open import Cayley.Correctness.Syntax.Base
open import Cayley.Correctness.Syntax.RelationalModel
open import Cayley.Correctness.NormalForms.Types

apfst : {X : Set} {F G : X → Set} → F ≡ᶠ G → _≡ᶠ_ {A = Σ X F → Set} (λ ya → F (fst ya)) (λ ya → G (fst ya))
apfst {X} {F} p = apᶠ {A = X → Set} {B = Σ X F → Set} (λ K ya → K (fst ya)) p

module _ {Xₚ X₁ X₂ : Set} {X⊤ : Xₚ → X₁ → Set} {Xᵣ : X₁ → X₂ → Set} {X⊥ : Xₚ → X₂ → Set} {Xₙ : TB X⊤ Xᵣ X⊥} where

  unlamoΠoCN : {O : Set} {Gₚ Gₚ' : Σ Xₚ (λ _ → O) → Set} {G₁ G₁' : Σ X₁ (λ _ → O) → Set} {G₂ G₂' : Σ X₂ (λ _ → O) → Set}
               (Eₚ : Gₚ ≡ᶠ Gₚ') (E₁ : G₁ ≡ᶠ G₁') (E₂ : G₂ ≡ᶠ G₂')
               {RB⊤' : RelF (ΣR X⊤ (OR X⊤)) Gₚ' G₁'} {RBᵣ' : RelF (ΣR Xᵣ (OR Xᵣ)) G₁' G₂'} {RB⊥' : RelF (ΣR X⊥ (OR X⊥)) Gₚ' G₂'}
               {RB⊤ : RelF (ΣR X⊤ (OR X⊤)) Gₚ G₁} {RBᵣ : RelF (ΣR Xᵣ (OR Xᵣ)) G₁ G₂} {RB⊥ : RelF (ΣR X⊥ (OR X⊥)) Gₚ G₂}
               (E⊤ : RB⊤ ≡ᶠ rx Eₚ E₁ RB⊤') (Eᵣ : RBᵣ ≡ᶠ rx E₁ E₂ RBᵣ') (E⊥ : RB⊥ ≡ᶠ rx Eₚ E₂ RB⊥')
               {NB' : NFF (ΣR X⊤ (OR X⊤)) (ΣR Xᵣ (OR Xᵣ)) (ΣR X⊥ (OR X⊥)) (ΣNo Xₙ) RB⊤' RBᵣ' RB⊥'}
               {NB : NFF (ΣR X⊤ (OR X⊤)) (ΣR Xᵣ (OR Xᵣ)) (ΣR X⊥ (OR X⊥)) (ΣNo Xₙ) RB⊤ RBᵣ RB⊥}
               (Eₙ : NB ≡ᶠ exN Eₚ E₁ E₂ E⊤ Eᵣ E⊥ NB')
               {sₚ : (x : Xₚ) (o : O) → Gₚ (x , o)} {s₁ : (x : X₁) (o : O) → G₁ (x , o)} {s₂ : (x : X₂) (o : O) → G₂ (x , o)}
               {s⊤ : TmR X⊤ (λ xₚ x₁ x⊤ fₚ f₁ → (oₚ o₁ : O) (q : oₚ ≡ o₁) → RB⊤ (xₚ , oₚ) (x₁ , o₁) (x⊤ , q) (fₚ oₚ) (f₁ o₁)) sₚ s₁}
               {sᵣ : TmR Xᵣ (λ x₁ x₂ xᵣ f₁ f₂ → (o₁ o₂ : O) (q : o₁ ≡ o₂) → RBᵣ (x₁ , o₁) (x₂ , o₂) (xᵣ , q) (f₁ o₁) (f₂ o₂)) s₁ s₂}
               {s⊥ : TmR X⊥ (λ xₚ x₂ x⊥ fₚ f₂ → (oₚ o₂ : O) (q : oₚ ≡ o₂) → RB⊥ (xₚ , oₚ) (x₂ , o₂) (x⊥ , q) (fₚ oₚ) (f₂ o₂)) sₚ s₂}
               (sₙ : TmN (ΠoN NB) sₚ s₁ s₂ s⊤ sᵣ s⊥)
               (Wₚ : (λ xo → coeᶠ (hap (apᶠ (λ K x → (o : O) → K (x , o)) Eₚ) (fst xo)) (sₚ (fst xo)) (snd xo))
                     ≡ᶠ (λ xo → coeᶠ (hap Eₚ xo) (sₚ (fst xo) (snd xo))))
               (W₁ : (λ xo → coeᶠ (hap (apᶠ (λ K x → (o : O) → K (x , o)) E₁) (fst xo)) (s₁ (fst xo)) (snd xo))
                     ≡ᶠ (λ xo → coeᶠ (hap E₁ xo) (s₁ (fst xo) (snd xo))))
               (W₂ : (λ xo → coeᶠ (hap (apᶠ (λ K x → (o : O) → K (x , o)) E₂) (fst xo)) (s₂ (fst xo)) (snd xo))
                     ≡ᶠ (λ xo → coeᶠ (hap E₂ xo) (s₂ (fst xo) (snd xo))))
               (W⊤ : coeT {Xᵣ = ΣR X⊤ (OR X⊤)} {R = RB⊤'} Wₚ W₁
                          (λ xo₁ xo₂ xoᵣ → coeᶠ (hap5 (ΠoCR {Xᵣ = X⊤} Eₚ E₁ {RB = RB⊤} {RB' = RB⊤'} E⊤) (fst xo₁) (fst xo₂) (fst xoᵣ)
                                                      (sₚ (fst xo₁)) (s₁ (fst xo₂)))
                                                (s⊤ (fst xo₁) (fst xo₂) (fst xoᵣ)) (snd xo₁) (snd xo₂) (snd xoᵣ))
                     ≡ᶠ (λ xo₁ xo₂ xoᵣ → coeᶠ (hap5 E⊤ xo₁ xo₂ xoᵣ (sₚ (fst xo₁) (snd xo₁)) (s₁ (fst xo₂) (snd xo₂)))
                                              (s⊤ (fst xo₁) (fst xo₂) (fst xoᵣ) (snd xo₁) (snd xo₂) (snd xoᵣ))))
               (Wᵣ : coeT {Xᵣ = ΣR Xᵣ (OR Xᵣ)} {R = RBᵣ'} W₁ W₂
                          (λ xo₁ xo₂ xoᵣ → coeᶠ (hap5 (ΠoCR {Xᵣ = Xᵣ} E₁ E₂ {RB = RBᵣ} {RB' = RBᵣ'} Eᵣ) (fst xo₁) (fst xo₂) (fst xoᵣ)
                                                      (s₁ (fst xo₁)) (s₂ (fst xo₂)))
                                                (sᵣ (fst xo₁) (fst xo₂) (fst xoᵣ)) (snd xo₁) (snd xo₂) (snd xoᵣ))
                     ≡ᶠ (λ xo₁ xo₂ xoᵣ → coeᶠ (hap5 Eᵣ xo₁ xo₂ xoᵣ (s₁ (fst xo₁) (snd xo₁)) (s₂ (fst xo₂) (snd xo₂)))
                                              (sᵣ (fst xo₁) (fst xo₂) (fst xoᵣ) (snd xo₁) (snd xo₂) (snd xoᵣ))))
               (W⊥ : coeT {Xᵣ = ΣR X⊥ (OR X⊥)} {R = RB⊥'} Wₚ W₂
                          (λ xo₁ xo₂ xoᵣ → coeᶠ (hap5 (ΠoCR {Xᵣ = X⊥} Eₚ E₂ {RB = RB⊥} {RB' = RB⊥'} E⊥) (fst xo₁) (fst xo₂) (fst xoᵣ)
                                                      (sₚ (fst xo₁)) (s₂ (fst xo₂)))
                                                (s⊥ (fst xo₁) (fst xo₂) (fst xoᵣ)) (snd xo₁) (snd xo₂) (snd xoᵣ))
                     ≡ᶠ (λ xo₁ xo₂ xoᵣ → coeᶠ (hap5 E⊥ xo₁ xo₂ xoᵣ (sₚ (fst xo₁) (snd xo₁)) (s₂ (fst xo₂) (snd xo₂)))
                                              (s⊥ (fst xo₁) (fst xo₂) (fst xoᵣ) (snd xo₁) (snd xo₂) (snd xoᵣ))))
             → coeTN {N = NB'} Wₚ W₁ W₂ W⊤ Wᵣ W⊥
                     (λ yₚ y₁ y₂ y⊤ yᵣ y⊥ yₙ →
                        coeᶠ (hapN (ΠoCN Eₚ E₁ E₂ E⊤ Eᵣ E⊥ {NB = NB} {NB' = NB'} Eₙ)
                                   (fst yₚ) (fst y₁) (fst y₂) (fst y⊤) (fst yᵣ) (fst y⊥) (fst yₙ)
                                   (sₚ (fst yₚ)) (s₁ (fst y₁)) (s₂ (fst y₂))
                                   (s⊤ (fst yₚ) (fst y₁) (fst y⊤)) (sᵣ (fst y₁) (fst y₂) (fst yᵣ)) (s⊥ (fst yₚ) (fst y₂) (fst y⊥)))
                             (sₙ (fst yₚ) (fst y₁) (fst y₂) (fst y⊤) (fst yᵣ) (fst y⊥) (fst yₙ))
                             (snd yₚ) (snd y₁) (snd y₂) (snd y⊤) (snd yᵣ) (snd y⊥) (snd yₙ))
               ≡ᶠ (λ yₚ y₁ y₂ y⊤ yᵣ y⊥ yₙ →
                     coeᶠ (hapN Eₙ yₚ y₁ y₂ y⊤ yᵣ y⊥ yₙ (sₚ (fst yₚ) (snd yₚ)) (s₁ (fst y₁) (snd y₁)) (s₂ (fst y₂) (snd y₂))
                                (s⊤ (fst yₚ) (fst y₁) (fst y⊤) (snd yₚ) (snd y₁) (snd y⊤))
                                (sᵣ (fst y₁) (fst y₂) (fst yᵣ) (snd y₁) (snd y₂) (snd yᵣ))
                                (s⊥ (fst yₚ) (fst y₂) (fst y⊥) (snd yₚ) (snd y₂) (snd y⊥)))
                          (sₙ (fst yₚ) (fst y₁) (fst y₂) (fst y⊤) (fst yᵣ) (fst y⊥) (fst yₙ)
                              (snd yₚ) (snd y₁) (snd y₂) (snd y⊤) (snd yᵣ) (snd y⊥) (snd yₙ)))
  unlamoΠoCN reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ sₙ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ = reflᶠ

  -- unlam along a Π conversion (unlam-ΠC).
  unlamΠCN : {Fₚ Fₚ' : Xₚ → Set} {F₁ F₁' : X₁ → Set} {F₂ F₂' : X₂ → Set}
             {RA⊤ : RelF X⊤ Fₚ F₁} {RAᵣ : RelF Xᵣ F₁ F₂} {RA⊥ : RelF X⊥ Fₚ F₂}
             {RA⊤' : RelF X⊤ Fₚ' F₁'} {RAᵣ' : RelF Xᵣ F₁' F₂'} {RA⊥' : RelF X⊥ Fₚ' F₂'}
             (Dₚ : Fₚ ≡ᶠ Fₚ') (D₁ : F₁ ≡ᶠ F₁') (D₂ : F₂ ≡ᶠ F₂')
             (D⊤ : RA⊤ ≡ᶠ rx Dₚ D₁ RA⊤') (Dᵣ : RAᵣ ≡ᶠ rx D₁ D₂ RAᵣ') (D⊥ : RA⊥ ≡ᶠ rx Dₚ D₂ RA⊥')
             {NA : NFF X⊤ Xᵣ X⊥ Xₙ RA⊤ RAᵣ RA⊥} {NA' : NFF X⊤ Xᵣ X⊥ Xₙ RA⊤' RAᵣ' RA⊥'}
             (Dₙ : NA ≡ᶠ exN Dₚ D₁ D₂ D⊤ Dᵣ D⊥ NA')
             (SD'⊤ : _≡ᶠ_ {A = RelF (ΣR X⊤ RA⊤') (λ y → Fₚ' (fst y)) (λ y → F₁' (fst y))}
                          (λ yₚ y₁ y⊤ → RA⊤' (fst yₚ) (fst y₁) (fst y⊤))
                          (rx (apfst (symᶠ Dₚ)) (apfst (symᶠ D₁))
                              (λ yₚ y₁ y⊤ → RA⊤ (fst yₚ) (fst y₁) (fst y⊤))))
             (SD'ᵣ : _≡ᶠ_ {A = RelF (ΣR Xᵣ RAᵣ') (λ y → F₁' (fst y)) (λ y → F₂' (fst y))}
                          (λ y₁ y₂ yᵣ → RAᵣ' (fst y₁) (fst y₂) (fst yᵣ))
                          (rx (apfst (symᶠ D₁)) (apfst (symᶠ D₂))
                              (λ y₁ y₂ yᵣ → RAᵣ (fst y₁) (fst y₂) (fst yᵣ))))
             (SD'⊥ : _≡ᶠ_ {A = RelF (ΣR X⊥ RA⊥') (λ y → Fₚ' (fst y)) (λ y → F₂' (fst y))}
                          (λ yₚ y₂ y⊥ → RA⊥' (fst yₚ) (fst y₂) (fst y⊥))
                          (rx (apfst (symᶠ Dₚ)) (apfst (symᶠ D₂))
                              (λ yₚ y₂ y⊥ → RA⊥ (fst yₚ) (fst y₂) (fst y⊥))))
             (SD'ₙ : subN {Xₙ = ΣN Xₙ NA'} NA' fst fst fst (λ _ _ y⊤ → fst y⊤) (λ _ _ yᵣ → fst yᵣ) (λ _ _ y⊥ → fst y⊥)
                          (λ _ _ _ _ _ _ yₙ → fst yₙ)
                     ≡ᶠ exN (apfst (symᶠ Dₚ)) (apfst (symᶠ D₁))
                            (apfst (symᶠ D₂)) SD'⊤ SD'ᵣ SD'⊥
                            (subN {Xₙ = ΣN Xₙ NA'} NA fst fst fst (λ _ _ y⊤ → fst y⊤) (λ _ _ yᵣ → fst yᵣ) (λ _ _ y⊥ → fst y⊥)
                                  (λ _ _ _ _ _ _ yₙ → fst yₙ)))
             {Gₚ' : Σ Xₚ Fₚ' → Set} {G₁' : Σ X₁ F₁' → Set} {G₂' : Σ X₂ F₂' → Set}
             {Gₚ : Σ Xₚ Fₚ → Set} {G₁ : Σ X₁ F₁ → Set} {G₂ : Σ X₂ F₂ → Set}
             {RB⊤' : RelF (ΣR X⊤ RA⊤') Gₚ' G₁'} {RBᵣ' : RelF (ΣR Xᵣ RAᵣ') G₁' G₂'} {RB⊥' : RelF (ΣR X⊥ RA⊥') Gₚ' G₂'}
             {RB⊤ : RelF (ΣR X⊤ RA⊤) Gₚ G₁} {RBᵣ : RelF (ΣR Xᵣ RAᵣ) G₁ G₂} {RB⊥ : RelF (ΣR X⊥ RA⊥) Gₚ G₂}
             {NB : NFF (ΣR X⊤ RA⊤) (ΣR Xᵣ RAᵣ) (ΣR X⊥ RA⊥) (ΣN Xₙ NA) RB⊤ RBᵣ RB⊥}
             {NB' : NFF (ΣR X⊤ RA⊤') (ΣR Xᵣ RAᵣ') (ΣR X⊥ RA⊥') (ΣN Xₙ NA') RB⊤' RBᵣ' RB⊥'}
             (E'ₚ : (λ xa → Gₚ (fst xa , coeᶠ (hap (apfst (symᶠ Dₚ)) xa) (snd xa))) ≡ᶠ Gₚ')
             (E'₁ : (λ xa → G₁ (fst xa , coeᶠ (hap (apfst (symᶠ D₁)) xa) (snd xa))) ≡ᶠ G₁')
             (E'₂ : (λ xa → G₂ (fst xa , coeᶠ (hap (apfst (symᶠ D₂)) xa) (snd xa))) ≡ᶠ G₂')
             (E'⊤ : (λ xa xb xr → RB⊤ (fst xa , coeᶠ (hap (apfst (symᶠ Dₚ)) xa) (snd xa))
                                      (fst xb , coeᶠ (hap (apfst (symᶠ D₁)) xb) (snd xb))
                                      (fst xr , coeᶠ (hap5 SD'⊤ xa xb xr (snd xa) (snd xb)) (snd xr)))
                    ≡ᶠ rx {Xᵣ = ΣR X⊤ RA⊤'} E'ₚ E'₁ RB⊤')
             (E'ᵣ : (λ xa xb xr → RBᵣ (fst xa , coeᶠ (hap (apfst (symᶠ D₁)) xa) (snd xa))
                                      (fst xb , coeᶠ (hap (apfst (symᶠ D₂)) xb) (snd xb))
                                      (fst xr , coeᶠ (hap5 SD'ᵣ xa xb xr (snd xa) (snd xb)) (snd xr)))
                    ≡ᶠ rx {Xᵣ = ΣR Xᵣ RAᵣ'} E'₁ E'₂ RBᵣ')
             (E'⊥ : (λ xa xb xr → RB⊥ (fst xa , coeᶠ (hap (apfst (symᶠ Dₚ)) xa) (snd xa))
                                      (fst xb , coeᶠ (hap (apfst (symᶠ D₂)) xb) (snd xb))
                                      (fst xr , coeᶠ (hap5 SD'⊥ xa xb xr (snd xa) (snd xb)) (snd xr)))
                    ≡ᶠ rx {Xᵣ = ΣR X⊥ RA⊥'} E'ₚ E'₂ RB⊥')
             (E'ₙ : subN NB (λ xa → fst xa , coeᶠ (hap (apfst (symᶠ Dₚ)) xa) (snd xa))
                            (λ xa → fst xa , coeᶠ (hap (apfst (symᶠ D₁)) xa) (snd xa))
                            (λ xa → fst xa , coeᶠ (hap (apfst (symᶠ D₂)) xa) (snd xa))
                            (λ xa xb xr → fst xr , coeᶠ (hap5 SD'⊤ xa xb xr (snd xa) (snd xb)) (snd xr))
                            (λ xa xb xr → fst xr , coeᶠ (hap5 SD'ᵣ xa xb xr (snd xa) (snd xb)) (snd xr))
                            (λ xa xb xr → fst xr , coeᶠ (hap5 SD'⊥ xa xb xr (snd xa) (snd xb)) (snd xr))
                            (λ yₚ y₁ y₂ y⊤ yᵣ y⊥ yₙ → fst yₙ , coeᶠ (hapN SD'ₙ yₚ y₁ y₂ y⊤ yᵣ y⊥ yₙ
                                                                         (snd yₚ) (snd y₁) (snd y₂) (snd y⊤) (snd yᵣ) (snd y⊥))
                                                                   (snd yₙ))
                    ≡ᶠ exN E'ₚ E'₁ E'₂ E'⊤ E'ᵣ E'⊥ NB')
             (Qₚ : (λ x → (a : Fₚ x) → Gₚ (x , a)) ≡ᶠ (λ x → (a : Fₚ' x) → Gₚ' (x , a)))
             (Q₁ : (λ x → (a : F₁ x) → G₁ (x , a)) ≡ᶠ (λ x → (a : F₁' x) → G₁' (x , a)))
             (Q₂ : (λ x → (a : F₂ x) → G₂ (x , a)) ≡ᶠ (λ x → (a : F₂' x) → G₂' (x , a)))
             (Q⊤ : _≡ᶠ_ {A = RelF X⊤ (λ x → (a : Fₚ x) → Gₚ (x , a)) (λ x → (a : F₁ x) → G₁ (x , a))}
                        (λ xₚ x₁ x⊤ fₚ f₁ → (aₚ : Fₚ xₚ) (a₁ : F₁ x₁) (a⊤ : RA⊤ xₚ x₁ x⊤ aₚ a₁)
                                            → RB⊤ (xₚ , aₚ) (x₁ , a₁) (x⊤ , a⊤) (fₚ aₚ) (f₁ a₁))
                        (rx Qₚ Q₁ (λ xₚ x₁ x⊤ fₚ f₁ → (aₚ : Fₚ' xₚ) (a₁ : F₁' x₁) (a⊤ : RA⊤' xₚ x₁ x⊤ aₚ a₁)
                                                      → RB⊤' (xₚ , aₚ) (x₁ , a₁) (x⊤ , a⊤) (fₚ aₚ) (f₁ a₁))))
             (Qᵣ : _≡ᶠ_ {A = RelF Xᵣ (λ x → (a : F₁ x) → G₁ (x , a)) (λ x → (a : F₂ x) → G₂ (x , a))}
                        (λ x₁ x₂ xᵣ f₁ f₂ → (a₁ : F₁ x₁) (a₂ : F₂ x₂) (aᵣ : RAᵣ x₁ x₂ xᵣ a₁ a₂)
                                            → RBᵣ (x₁ , a₁) (x₂ , a₂) (xᵣ , aᵣ) (f₁ a₁) (f₂ a₂))
                        (rx Q₁ Q₂ (λ x₁ x₂ xᵣ f₁ f₂ → (a₁ : F₁' x₁) (a₂ : F₂' x₂) (aᵣ : RAᵣ' x₁ x₂ xᵣ a₁ a₂)
                                                      → RBᵣ' (x₁ , a₁) (x₂ , a₂) (xᵣ , aᵣ) (f₁ a₁) (f₂ a₂))))
             (Q⊥ : _≡ᶠ_ {A = RelF X⊥ (λ x → (a : Fₚ x) → Gₚ (x , a)) (λ x → (a : F₂ x) → G₂ (x , a))}
                        (λ xₚ x₂ x⊥ fₚ f₂ → (aₚ : Fₚ xₚ) (a₂ : F₂ x₂) (a⊥ : RA⊥ xₚ x₂ x⊥ aₚ a₂)
                                            → RB⊥ (xₚ , aₚ) (x₂ , a₂) (x⊥ , a⊥) (fₚ aₚ) (f₂ a₂))
                        (rx Qₚ Q₂ (λ xₚ x₂ x⊥ fₚ f₂ → (aₚ : Fₚ' xₚ) (a₂ : F₂' x₂) (a⊥ : RA⊥' xₚ x₂ x⊥ aₚ a₂)
                                                      → RB⊥' (xₚ , aₚ) (x₂ , a₂) (x⊥ , a⊥) (fₚ aₚ) (f₂ a₂))))
             -- the evidence's Π conversion (the model's N≈ (ΠC d e))
             (Πeq : ΠN NA NB ≡ᶠ exN Qₚ Q₁ Q₂ Q⊤ Qᵣ Q⊥ (ΠN NA' NB'))
             {sₚ : (x : Xₚ) (a : Fₚ x) → Gₚ (x , a)} {s₁ : (x : X₁) (a : F₁ x) → G₁ (x , a)} {s₂ : (x : X₂) (a : F₂ x) → G₂ (x , a)}
             {s⊤ : TmR X⊤ (λ xₚ x₁ x⊤ fₚ f₁ → (aₚ : Fₚ xₚ) (a₁ : F₁ x₁) (a⊤ : RA⊤ xₚ x₁ x⊤ aₚ a₁)
                                            → RB⊤ (xₚ , aₚ) (x₁ , a₁) (x⊤ , a⊤) (fₚ aₚ) (f₁ a₁)) sₚ s₁}
             {sᵣ : TmR Xᵣ (λ x₁ x₂ xᵣ f₁ f₂ → (a₁ : F₁ x₁) (a₂ : F₂ x₂) (aᵣ : RAᵣ x₁ x₂ xᵣ a₁ a₂)
                                            → RBᵣ (x₁ , a₁) (x₂ , a₂) (xᵣ , aᵣ) (f₁ a₁) (f₂ a₂)) s₁ s₂}
             {s⊥ : TmR X⊥ (λ xₚ x₂ x⊥ fₚ f₂ → (aₚ : Fₚ xₚ) (a₂ : F₂ x₂) (a⊥ : RA⊥ xₚ x₂ x⊥ aₚ a₂)
                                            → RB⊥ (xₚ , aₚ) (x₂ , a₂) (x⊥ , a⊥) (fₚ aₚ) (f₂ a₂)) sₚ s₂}
             (sₙ : TmN (ΠN NA NB) sₚ s₁ s₂ s⊤ sᵣ s⊥)
             (Wₚ : (λ xa → coeᶠ (hap Qₚ (fst xa)) (sₚ (fst xa)) (snd xa))
                   ≡ᶠ (λ xa → coeᶠ (hap E'ₚ xa) (sₚ (fst xa) (coeᶠ (hap (apfst (symᶠ Dₚ)) xa) (snd xa)))))
             (W₁ : (λ xa → coeᶠ (hap Q₁ (fst xa)) (s₁ (fst xa)) (snd xa))
                   ≡ᶠ (λ xa → coeᶠ (hap E'₁ xa) (s₁ (fst xa) (coeᶠ (hap (apfst (symᶠ D₁)) xa) (snd xa)))))
             (W₂ : (λ xa → coeᶠ (hap Q₂ (fst xa)) (s₂ (fst xa)) (snd xa))
                   ≡ᶠ (λ xa → coeᶠ (hap E'₂ xa) (s₂ (fst xa) (coeᶠ (hap (apfst (symᶠ D₂)) xa) (snd xa)))))
             (W⊤ : coeT {Xᵣ = ΣR X⊤ RA⊤'} {R = RB⊤'} Wₚ W₁
                        (λ xa xb xr → coeᶠ (hap5 Q⊤ (fst xa) (fst xb) (fst xr) (sₚ (fst xa)) (s₁ (fst xb)))
                                           (s⊤ (fst xa) (fst xb) (fst xr)) (snd xa) (snd xb) (snd xr))
                   ≡ᶠ (λ xa xb xr → coeᶠ (hap5 E'⊤ xa xb xr
                                               (sₚ (fst xa) (coeᶠ (hap (apfst (symᶠ Dₚ)) xa) (snd xa)))
                                               (s₁ (fst xb) (coeᶠ (hap (apfst (symᶠ D₁)) xb) (snd xb))))
                                         (s⊤ (fst xa) (fst xb) (fst xr)
                                             (coeᶠ (hap (apfst (symᶠ Dₚ)) xa) (snd xa))
                                             (coeᶠ (hap (apfst (symᶠ D₁)) xb) (snd xb))
                                             (coeᶠ (hap5 SD'⊤ xa xb xr (snd xa) (snd xb)) (snd xr)))))
             (Wᵣ : coeT {Xᵣ = ΣR Xᵣ RAᵣ'} {R = RBᵣ'} W₁ W₂
                        (λ xa xb xr → coeᶠ (hap5 Qᵣ (fst xa) (fst xb) (fst xr) (s₁ (fst xa)) (s₂ (fst xb)))
                                           (sᵣ (fst xa) (fst xb) (fst xr)) (snd xa) (snd xb) (snd xr))
                   ≡ᶠ (λ xa xb xr → coeᶠ (hap5 E'ᵣ xa xb xr
                                               (s₁ (fst xa) (coeᶠ (hap (apfst (symᶠ D₁)) xa) (snd xa)))
                                               (s₂ (fst xb) (coeᶠ (hap (apfst (symᶠ D₂)) xb) (snd xb))))
                                         (sᵣ (fst xa) (fst xb) (fst xr)
                                             (coeᶠ (hap (apfst (symᶠ D₁)) xa) (snd xa))
                                             (coeᶠ (hap (apfst (symᶠ D₂)) xb) (snd xb))
                                             (coeᶠ (hap5 SD'ᵣ xa xb xr (snd xa) (snd xb)) (snd xr)))))
             (W⊥ : coeT {Xᵣ = ΣR X⊥ RA⊥'} {R = RB⊥'} Wₚ W₂
                        (λ xa xb xr → coeᶠ (hap5 Q⊥ (fst xa) (fst xb) (fst xr) (sₚ (fst xa)) (s₂ (fst xb)))
                                           (s⊥ (fst xa) (fst xb) (fst xr)) (snd xa) (snd xb) (snd xr))
                   ≡ᶠ (λ xa xb xr → coeᶠ (hap5 E'⊥ xa xb xr
                                               (sₚ (fst xa) (coeᶠ (hap (apfst (symᶠ Dₚ)) xa) (snd xa)))
                                               (s₂ (fst xb) (coeᶠ (hap (apfst (symᶠ D₂)) xb) (snd xb))))
                                         (s⊥ (fst xa) (fst xb) (fst xr)
                                             (coeᶠ (hap (apfst (symᶠ Dₚ)) xa) (snd xa))
                                             (coeᶠ (hap (apfst (symᶠ D₂)) xb) (snd xb))
                                             (coeᶠ (hap5 SD'⊥ xa xb xr (snd xa) (snd xb)) (snd xr)))))
           → coeTN {N = NB'} Wₚ W₁ W₂ W⊤ Wᵣ W⊥
                   (λ yₚ y₁ y₂ y⊤ yᵣ y⊥ yₙ →
                      coeᶠ (hapN Πeq
                                 (fst yₚ) (fst y₁) (fst y₂) (fst y⊤) (fst yᵣ) (fst y⊥) (fst yₙ)
                                 (sₚ (fst yₚ)) (s₁ (fst y₁)) (s₂ (fst y₂))
                                 (s⊤ (fst yₚ) (fst y₁) (fst y⊤)) (sᵣ (fst y₁) (fst y₂) (fst yᵣ)) (s⊥ (fst yₚ) (fst y₂) (fst y⊥)))
                           (sₙ (fst yₚ) (fst y₁) (fst y₂) (fst y⊤) (fst yᵣ) (fst y⊥) (fst yₙ))
                           (snd yₚ) (snd y₁) (snd y₂) (snd y⊤) (snd yᵣ) (snd y⊥) (snd yₙ))
             ≡ᶠ (λ yₚ y₁ y₂ y⊤ yᵣ y⊥ yₙ →
                   coeᶠ (hapN E'ₙ yₚ y₁ y₂ y⊤ yᵣ y⊥ yₙ
                              (sₚ (fst yₚ) (coeᶠ (hap (apfst (symᶠ Dₚ)) yₚ) (snd yₚ)))
                              (s₁ (fst y₁) (coeᶠ (hap (apfst (symᶠ D₁)) y₁) (snd y₁)))
                              (s₂ (fst y₂) (coeᶠ (hap (apfst (symᶠ D₂)) y₂) (snd y₂)))
                              (s⊤ (fst yₚ) (fst y₁) (fst y⊤)
                                  (coeᶠ (hap (apfst (symᶠ Dₚ)) yₚ) (snd yₚ))
                                  (coeᶠ (hap (apfst (symᶠ D₁)) y₁) (snd y₁))
                                  (coeᶠ (hap5 SD'⊤ yₚ y₁ y⊤ (snd yₚ) (snd y₁)) (snd y⊤)))
                              (sᵣ (fst y₁) (fst y₂) (fst yᵣ)
                                  (coeᶠ (hap (apfst (symᶠ D₁)) y₁) (snd y₁))
                                  (coeᶠ (hap (apfst (symᶠ D₂)) y₂) (snd y₂))
                                  (coeᶠ (hap5 SD'ᵣ y₁ y₂ yᵣ (snd y₁) (snd y₂)) (snd yᵣ)))
                              (s⊥ (fst yₚ) (fst y₂) (fst y⊥)
                                  (coeᶠ (hap (apfst (symᶠ Dₚ)) yₚ) (snd yₚ))
                                  (coeᶠ (hap (apfst (symᶠ D₂)) y₂) (snd y₂))
                                  (coeᶠ (hap5 SD'⊥ yₚ y₂ y⊥ (snd yₚ) (snd y₂)) (snd y⊥))))
                        (sₙ (fst yₚ) (fst y₁) (fst y₂) (fst y⊤) (fst yᵣ) (fst y⊥) (fst yₙ)
                            (coeᶠ (hap (apfst (symᶠ Dₚ)) yₚ) (snd yₚ))
                            (coeᶠ (hap (apfst (symᶠ D₁)) y₁) (snd y₁))
                            (coeᶠ (hap (apfst (symᶠ D₂)) y₂) (snd y₂))
                            (coeᶠ (hap5 SD'⊤ yₚ y₁ y⊤ (snd yₚ) (snd y₁)) (snd y⊤))
                            (coeᶠ (hap5 SD'ᵣ y₁ y₂ yᵣ (snd y₁) (snd y₂)) (snd yᵣ))
                            (coeᶠ (hap5 SD'⊥ yₚ y₂ y⊥ (snd yₚ) (snd y₂)) (snd y⊥))
                            (coeᶠ (hapN SD'ₙ yₚ y₁ y₂ y⊤ yᵣ y⊥ yₙ (snd yₚ) (snd y₁) (snd y₂) (snd y⊤) (snd yᵣ) (snd y⊥))
                                  (snd yₙ))))
  unlamΠCN reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ
           reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ sₙ
           reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ = reflᶠ
