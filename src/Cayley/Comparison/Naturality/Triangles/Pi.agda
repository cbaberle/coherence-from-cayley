{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- The ternary relation respects Π-types along conversions of the domain and
-- the codomain, and it respects unlam along them.
--
-- These are the conversions ΠC and unlam-ΠC of the outer language, for the
-- ternary relation of Triangles.Generic: Syntax.RelationalModel's ΠCR and
-- unlamΠCR with seven sides.  They have their own module because lemmas that
-- match on many equalities are slow to check out of proportion to their
-- size.
------------------------------------------------------------------------

module Cayley.Comparison.Naturality.Triangles.Pi where

open import Agda.Primitive
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
open import Agda.Builtin.Unit
open import Cayley.Correctness.Syntax.Base
open import Cayley.Correctness.Syntax.RelationalModel
open import Cayley.Comparison.Naturality.Triangles.Generic

module _ {X₁ X₂ X₃ : Set} {X₁₂ : X₁ → X₂ → Set} {X₂₃ : X₂ → X₃ → Set} {X₁₃ : X₁ → X₃ → Set} {Xᵀ : Tri X₁₂ X₂₃ X₁₃} where

  ΠCR3 : {F₁ F₁' : X₁ → Set} {F₂ F₂' : X₂ → Set} {F₃ F₃' : X₃ → Set} (D₁ : F₁ ≡ᶠ F₁') (D₂ : F₂ ≡ᶠ F₂') (D₃ : F₃ ≡ᶠ F₃')
         {RA₁₂ : RelF X₁₂ F₁ F₂} {RA₂₃ : RelF X₂₃ F₂ F₃} {RA₁₃ : RelF X₁₃ F₁ F₃}
         {RA₁₂' : RelF X₁₂ F₁' F₂'} {RA₂₃' : RelF X₂₃ F₂' F₃'} {RA₁₃' : RelF X₁₃ F₁' F₃'}
         (D₁₂ : RA₁₂ ≡ᶠ rx D₁ D₂ RA₁₂') (D₂₃ : RA₂₃ ≡ᶠ rx D₂ D₃ RA₂₃') (D₁₃ : RA₁₃ ≡ᶠ rx D₁ D₃ RA₁₃')
         {TA : TriF Xᵀ F₁ F₂ F₃ RA₁₂ RA₂₃ RA₁₃} {TA' : TriF Xᵀ F₁' F₂' F₃' RA₁₂' RA₂₃' RA₁₃'} (Dᵀ : TA ≡ᶠ rxT D₁ D₂ D₃ D₁₂ D₂₃ D₁₃ TA')
         -- the coercion of the bound variable (the models' []≈ d at wk)
         (SD₁₂ : _≡ᶠ_ {A = RelF (ΣR X₁₂ RA₁₂) (λ y → F₁ (fst y)) (λ y → F₂ (fst y))} (λ y₁ y₂ y₁₂ → RA₁₂ (fst y₁) (fst y₂) (fst y₁₂))
                      (rx (apᶠ (λ K ya → K (fst ya)) D₁) (apᶠ (λ K ya → K (fst ya)) D₂) (λ y₁ y₂ y₁₂ → RA₁₂' (fst y₁) (fst y₂) (fst y₁₂))))
         (SD₂₃ : _≡ᶠ_ {A = RelF (ΣR X₂₃ RA₂₃) (λ y → F₂ (fst y)) (λ y → F₃ (fst y))} (λ y₂ y₃ y₂₃ → RA₂₃ (fst y₂) (fst y₃) (fst y₂₃))
                      (rx (apᶠ (λ K ya → K (fst ya)) D₂) (apᶠ (λ K ya → K (fst ya)) D₃) (λ y₂ y₃ y₂₃ → RA₂₃' (fst y₂) (fst y₃) (fst y₂₃))))
         (SD₁₃ : _≡ᶠ_ {A = RelF (ΣR X₁₃ RA₁₃) (λ y → F₁ (fst y)) (λ y → F₃ (fst y))} (λ y₁ y₃ y₁₃ → RA₁₃ (fst y₁) (fst y₃) (fst y₁₃))
                      (rx (apᶠ (λ K ya → K (fst ya)) D₁) (apᶠ (λ K ya → K (fst ya)) D₃) (λ y₁ y₃ y₁₃ → RA₁₃' (fst y₁) (fst y₃) (fst y₁₃))))
         (SDᵀ : (λ y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ → TA (fst y₁) (fst y₂) (fst y₃) (fst y₁₂) (fst y₂₃) (fst y₁₃) (fst yᵀ))
                ≡ᶠ rxT {Xᵀ = ΣT Xᵀ TA} (apᶠ (λ K ya → K (fst ya)) D₁) (apᶠ (λ K ya → K (fst ya)) D₂) (apᶠ (λ K ya → K (fst ya)) D₃) SD₁₂ SD₂₃ SD₁₃
                       (λ y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ → TA' (fst y₁) (fst y₂) (fst y₃) (fst y₁₂) (fst y₂₃) (fst y₁₃) (fst yᵀ)))
         {G₁ : Σ X₁ F₁ → Set} {G₁' : Σ X₁ F₁' → Set} {G₂ : Σ X₂ F₂ → Set} {G₂' : Σ X₂ F₂' → Set} {G₃ : Σ X₃ F₃ → Set} {G₃' : Σ X₃ F₃' → Set}
         (E₁ : G₁ ≡ᶠ (λ xa → G₁' (fst xa , coeᶠ (hap (apᶠ (λ K ya → K (fst ya)) D₁) xa) (snd xa))))
         (E₂ : G₂ ≡ᶠ (λ xa → G₂' (fst xa , coeᶠ (hap (apᶠ (λ K ya → K (fst ya)) D₂) xa) (snd xa))))
         (E₃ : G₃ ≡ᶠ (λ xa → G₃' (fst xa , coeᶠ (hap (apᶠ (λ K ya → K (fst ya)) D₃) xa) (snd xa))))
         {RB₁₂ : RelF (ΣR X₁₂ RA₁₂) G₁ G₂} {RB₁₂' : RelF (ΣR X₁₂ RA₁₂') G₁' G₂'}
         {RB₂₃ : RelF (ΣR X₂₃ RA₂₃) G₂ G₃} {RB₂₃' : RelF (ΣR X₂₃ RA₂₃') G₂' G₃'}
         {RB₁₃ : RelF (ΣR X₁₃ RA₁₃) G₁ G₃} {RB₁₃' : RelF (ΣR X₁₃ RA₁₃') G₁' G₃'}
         (E₁₂ : RB₁₂ ≡ᶠ rx {Xᵣ = ΣR X₁₂ RA₁₂} E₁ E₂ (λ xa₁ xa₂ xa₁₂ → RB₁₂' (fst xa₁ , coeᶠ (hap (apᶠ (λ K ya → K (fst ya)) D₁) xa₁) (snd xa₁))
                                                     (fst xa₂ , coeᶠ (hap (apᶠ (λ K ya → K (fst ya)) D₂) xa₂) (snd xa₂))
                                                     (fst xa₁₂ , coeᶠ (hap5 SD₁₂ xa₁ xa₂ xa₁₂ (snd xa₁) (snd xa₂)) (snd xa₁₂))))
         (E₂₃ : RB₂₃ ≡ᶠ rx {Xᵣ = ΣR X₂₃ RA₂₃} E₂ E₃ (λ xa₂ xa₃ xa₂₃ → RB₂₃' (fst xa₂ , coeᶠ (hap (apᶠ (λ K ya → K (fst ya)) D₂) xa₂) (snd xa₂))
                                                     (fst xa₃ , coeᶠ (hap (apᶠ (λ K ya → K (fst ya)) D₃) xa₃) (snd xa₃))
                                                     (fst xa₂₃ , coeᶠ (hap5 SD₂₃ xa₂ xa₃ xa₂₃ (snd xa₂) (snd xa₃)) (snd xa₂₃))))
         (E₁₃ : RB₁₃ ≡ᶠ rx {Xᵣ = ΣR X₁₃ RA₁₃} E₁ E₃ (λ xa₁ xa₃ xa₁₃ → RB₁₃' (fst xa₁ , coeᶠ (hap (apᶠ (λ K ya → K (fst ya)) D₁) xa₁) (snd xa₁))
                                                     (fst xa₃ , coeᶠ (hap (apᶠ (λ K ya → K (fst ya)) D₃) xa₃) (snd xa₃))
                                                     (fst xa₁₃ , coeᶠ (hap5 SD₁₃ xa₁ xa₃ xa₁₃ (snd xa₁) (snd xa₃)) (snd xa₁₃))))
         {TB : TriF (ΣT Xᵀ TA) G₁ G₂ G₃ RB₁₂ RB₂₃ RB₁₃} {TB' : TriF (ΣT Xᵀ TA') G₁' G₂' G₃' RB₁₂' RB₂₃' RB₁₃'}
         (Eᵀ : TB ≡ᶠ rxT {Xᵀ = ΣT Xᵀ TA} E₁ E₂ E₃ E₁₂ E₂₃ E₁₃
                         (λ y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ →
                            TB' (fst y₁ , coeᶠ (hap (apᶠ (λ K ya → K (fst ya)) D₁) y₁) (snd y₁))
                                (fst y₂ , coeᶠ (hap (apᶠ (λ K ya → K (fst ya)) D₂) y₂) (snd y₂))
                                (fst y₃ , coeᶠ (hap (apᶠ (λ K ya → K (fst ya)) D₃) y₃) (snd y₃))
                                (fst y₁₂ , coeᶠ (hap5 SD₁₂ y₁ y₂ y₁₂ (snd y₁) (snd y₂)) (snd y₁₂))
                                (fst y₂₃ , coeᶠ (hap5 SD₂₃ y₂ y₃ y₂₃ (snd y₂) (snd y₃)) (snd y₂₃))
                                (fst y₁₃ , coeᶠ (hap5 SD₁₃ y₁ y₃ y₁₃ (snd y₁) (snd y₃)) (snd y₁₃))
                                (fst yᵀ , coeᶠ (hapT SDᵀ y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ (snd y₁) (snd y₂) (snd y₃) (snd y₁₂) (snd y₂₃) (snd y₁₃)) (snd yᵀ))))
         (Q₁ : (λ x → (a : F₁ x) → G₁ (x , a)) ≡ᶠ (λ x → (a : F₁' x) → G₁' (x , a)))
         (Q₂ : (λ x → (a : F₂ x) → G₂ (x , a)) ≡ᶠ (λ x → (a : F₂' x) → G₂' (x , a)))
         (Q₃ : (λ x → (a : F₃ x) → G₃ (x , a)) ≡ᶠ (λ x → (a : F₃' x) → G₃' (x , a)))
         (Q₁₂ : ΠR' RA₁₂ RB₁₂ ≡ᶠ rx Q₁ Q₂ (ΠR' RA₁₂' RB₁₂')) (Q₂₃ : ΠR' RA₂₃ RB₂₃ ≡ᶠ rx Q₂ Q₃ (ΠR' RA₂₃' RB₂₃'))
         (Q₁₃ : ΠR' RA₁₃ RB₁₃ ≡ᶠ rx Q₁ Q₃ (ΠR' RA₁₃' RB₁₃'))
       → ΠTᶠ TA TB ≡ᶠ rxT Q₁ Q₂ Q₃ Q₁₂ Q₂₃ Q₁₃ (ΠTᶠ TA' TB')
  ΠCR3 reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ
       reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ = reflᶠ

  -- unlam along a Π conversion (unlam-ΠC).
  unlamΠCR3 : {F₁ F₁' : X₁ → Set} {F₂ F₂' : X₂ → Set} {F₃ F₃' : X₃ → Set} (D₁ : F₁ ≡ᶠ F₁') (D₂ : F₂ ≡ᶠ F₂') (D₃ : F₃ ≡ᶠ F₃')
              {RA₁₂' : RelF X₁₂ F₁' F₂'} {RA₂₃' : RelF X₂₃ F₂' F₃'} {RA₁₃' : RelF X₁₃ F₁' F₃'}
              {RA₁₂ : RelF X₁₂ F₁ F₂} {RA₂₃ : RelF X₂₃ F₂ F₃} {RA₁₃ : RelF X₁₃ F₁ F₃}
              (D₁₂ : RA₁₂ ≡ᶠ rx D₁ D₂ RA₁₂') (D₂₃ : RA₂₃ ≡ᶠ rx D₂ D₃ RA₂₃') (D₁₃ : RA₁₃ ≡ᶠ rx D₁ D₃ RA₁₃')
              {TA' : TriF Xᵀ F₁' F₂' F₃' RA₁₂' RA₂₃' RA₁₃'} {TA : TriF Xᵀ F₁ F₂ F₃ RA₁₂ RA₂₃ RA₁₃} (Dᵀ : TA ≡ᶠ rxT D₁ D₂ D₃ D₁₂ D₂₃ D₁₃ TA')
              (SD₁₂ : _≡ᶠ_ {A = RelF (ΣR X₁₂ RA₁₂) (λ y → F₁ (fst y)) (λ y → F₂ (fst y))} (λ y₁ y₂ y₁₂ → RA₁₂ (fst y₁) (fst y₂) (fst y₁₂))
                           (rx (apᶠ (λ K ya → K (fst ya)) D₁) (apᶠ (λ K ya → K (fst ya)) D₂) (λ y₁ y₂ y₁₂ → RA₁₂' (fst y₁) (fst y₂) (fst y₁₂))))
              (SD₂₃ : _≡ᶠ_ {A = RelF (ΣR X₂₃ RA₂₃) (λ y → F₂ (fst y)) (λ y → F₃ (fst y))} (λ y₂ y₃ y₂₃ → RA₂₃ (fst y₂) (fst y₃) (fst y₂₃))
                           (rx (apᶠ (λ K ya → K (fst ya)) D₂) (apᶠ (λ K ya → K (fst ya)) D₃) (λ y₂ y₃ y₂₃ → RA₂₃' (fst y₂) (fst y₃) (fst y₂₃))))
              (SD₁₃ : _≡ᶠ_ {A = RelF (ΣR X₁₃ RA₁₃) (λ y → F₁ (fst y)) (λ y → F₃ (fst y))} (λ y₁ y₃ y₁₃ → RA₁₃ (fst y₁) (fst y₃) (fst y₁₃))
                           (rx (apᶠ (λ K ya → K (fst ya)) D₁) (apᶠ (λ K ya → K (fst ya)) D₃) (λ y₁ y₃ y₁₃ → RA₁₃' (fst y₁) (fst y₃) (fst y₁₃))))
              (SDᵀ : (λ y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ → TA (fst y₁) (fst y₂) (fst y₃) (fst y₁₂) (fst y₂₃) (fst y₁₃) (fst yᵀ))
                     ≡ᶠ rxT {Xᵀ = ΣT Xᵀ TA} (apᶠ (λ K ya → K (fst ya)) D₁) (apᶠ (λ K ya → K (fst ya)) D₂) (apᶠ (λ K ya → K (fst ya)) D₃)
                            SD₁₂ SD₂₃ SD₁₃ (λ y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ → TA' (fst y₁) (fst y₂) (fst y₃) (fst y₁₂) (fst y₂₃) (fst y₁₃) (fst yᵀ)))
              (SD₁₂' : _≡ᶠ_ {A = RelF (ΣR X₁₂ RA₁₂') (λ y → F₁' (fst y)) (λ y → F₂' (fst y))} (λ y₁ y₂ y₁₂ → RA₁₂' (fst y₁) (fst y₂) (fst y₁₂))
                            (rx (apᶠ (λ K ya → K (fst ya)) (symᶠ D₁)) (apᶠ (λ K ya → K (fst ya)) (symᶠ D₂)) (λ y₁ y₂ y₁₂ → RA₁₂ (fst y₁) (fst y₂) (fst y₁₂))))
              (SD₂₃' : _≡ᶠ_ {A = RelF (ΣR X₂₃ RA₂₃') (λ y → F₂' (fst y)) (λ y → F₃' (fst y))} (λ y₂ y₃ y₂₃ → RA₂₃' (fst y₂) (fst y₃) (fst y₂₃))
                            (rx (apᶠ (λ K ya → K (fst ya)) (symᶠ D₂)) (apᶠ (λ K ya → K (fst ya)) (symᶠ D₃)) (λ y₂ y₃ y₂₃ → RA₂₃ (fst y₂) (fst y₃) (fst y₂₃))))
              (SD₁₃' : _≡ᶠ_ {A = RelF (ΣR X₁₃ RA₁₃') (λ y → F₁' (fst y)) (λ y → F₃' (fst y))} (λ y₁ y₃ y₁₃ → RA₁₃' (fst y₁) (fst y₃) (fst y₁₃))
                            (rx (apᶠ (λ K ya → K (fst ya)) (symᶠ D₁)) (apᶠ (λ K ya → K (fst ya)) (symᶠ D₃)) (λ y₁ y₃ y₁₃ → RA₁₃ (fst y₁) (fst y₃) (fst y₁₃))))
              (SDᵀ' : (λ y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ → TA' (fst y₁) (fst y₂) (fst y₃) (fst y₁₂) (fst y₂₃) (fst y₁₃) (fst yᵀ))
                      ≡ᶠ rxT {Xᵀ = ΣT Xᵀ TA'} (apᶠ (λ K ya → K (fst ya)) (symᶠ D₁)) (apᶠ (λ K ya → K (fst ya)) (symᶠ D₂))
                             (apᶠ (λ K ya → K (fst ya)) (symᶠ D₃)) SD₁₂' SD₂₃' SD₁₃'
                             (λ y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ → TA (fst y₁) (fst y₂) (fst y₃) (fst y₁₂) (fst y₂₃) (fst y₁₃) (fst yᵀ)))
              {G₁' : Σ X₁ F₁' → Set} {G₂' : Σ X₂ F₂' → Set} {G₃' : Σ X₃ F₃' → Set} {G₁ : Σ X₁ F₁ → Set} {G₂ : Σ X₂ F₂ → Set} {G₃ : Σ X₃ F₃ → Set}
              (E₁ : G₁ ≡ᶠ (λ xa → G₁' (fst xa , coeᶠ (hap (apᶠ (λ K ya → K (fst ya)) D₁) xa) (snd xa))))
              (E₂ : G₂ ≡ᶠ (λ xa → G₂' (fst xa , coeᶠ (hap (apᶠ (λ K ya → K (fst ya)) D₂) xa) (snd xa))))
              (E₃ : G₃ ≡ᶠ (λ xa → G₃' (fst xa , coeᶠ (hap (apᶠ (λ K ya → K (fst ya)) D₃) xa) (snd xa))))
              {RB₁₂' : RelF (ΣR X₁₂ RA₁₂') G₁' G₂'} {RB₂₃' : RelF (ΣR X₂₃ RA₂₃') G₂' G₃'} {RB₁₃' : RelF (ΣR X₁₃ RA₁₃') G₁' G₃'}
              {RB₁₂ : RelF (ΣR X₁₂ RA₁₂) G₁ G₂} {RB₂₃ : RelF (ΣR X₂₃ RA₂₃) G₂ G₃} {RB₁₃ : RelF (ΣR X₁₃ RA₁₃) G₁ G₃}
              (E₁₂ : RB₁₂ ≡ᶠ rx {Xᵣ = ΣR X₁₂ RA₁₂} E₁ E₂ (λ xa₁ xa₂ xa₁₂ → RB₁₂' (fst xa₁ , coeᶠ (hap (apᶠ (λ K ya → K (fst ya)) D₁) xa₁) (snd xa₁))
                                                          (fst xa₂ , coeᶠ (hap (apᶠ (λ K ya → K (fst ya)) D₂) xa₂) (snd xa₂))
                                                          (fst xa₁₂ , coeᶠ (hap5 SD₁₂ xa₁ xa₂ xa₁₂ (snd xa₁) (snd xa₂)) (snd xa₁₂))))
              (E₂₃ : RB₂₃ ≡ᶠ rx {Xᵣ = ΣR X₂₃ RA₂₃} E₂ E₃ (λ xa₂ xa₃ xa₂₃ → RB₂₃' (fst xa₂ , coeᶠ (hap (apᶠ (λ K ya → K (fst ya)) D₂) xa₂) (snd xa₂))
                                                          (fst xa₃ , coeᶠ (hap (apᶠ (λ K ya → K (fst ya)) D₃) xa₃) (snd xa₃))
                                                          (fst xa₂₃ , coeᶠ (hap5 SD₂₃ xa₂ xa₃ xa₂₃ (snd xa₂) (snd xa₃)) (snd xa₂₃))))
              (E₁₃ : RB₁₃ ≡ᶠ rx {Xᵣ = ΣR X₁₃ RA₁₃} E₁ E₃ (λ xa₁ xa₃ xa₁₃ → RB₁₃' (fst xa₁ , coeᶠ (hap (apᶠ (λ K ya → K (fst ya)) D₁) xa₁) (snd xa₁))
                                                          (fst xa₃ , coeᶠ (hap (apᶠ (λ K ya → K (fst ya)) D₃) xa₃) (snd xa₃))
                                                          (fst xa₁₃ , coeᶠ (hap5 SD₁₃ xa₁ xa₃ xa₁₃ (snd xa₁) (snd xa₃)) (snd xa₁₃))))
              {TB' : TriF (ΣT Xᵀ TA') G₁' G₂' G₃' RB₁₂' RB₂₃' RB₁₃'} {TB : TriF (ΣT Xᵀ TA) G₁ G₂ G₃ RB₁₂ RB₂₃ RB₁₃}
              (Eᵀ : TB ≡ᶠ rxT {Xᵀ = ΣT Xᵀ TA} E₁ E₂ E₃ E₁₂ E₂₃ E₁₃
                              (λ y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ →
                                 TB' (fst y₁ , coeᶠ (hap (apᶠ (λ K ya → K (fst ya)) D₁) y₁) (snd y₁))
                                     (fst y₂ , coeᶠ (hap (apᶠ (λ K ya → K (fst ya)) D₂) y₂) (snd y₂))
                                     (fst y₃ , coeᶠ (hap (apᶠ (λ K ya → K (fst ya)) D₃) y₃) (snd y₃))
                                     (fst y₁₂ , coeᶠ (hap5 SD₁₂ y₁ y₂ y₁₂ (snd y₁) (snd y₂)) (snd y₁₂))
                                     (fst y₂₃ , coeᶠ (hap5 SD₂₃ y₂ y₃ y₂₃ (snd y₂) (snd y₃)) (snd y₂₃))
                                     (fst y₁₃ , coeᶠ (hap5 SD₁₃ y₁ y₃ y₁₃ (snd y₁) (snd y₃)) (snd y₁₃))
                                     (fst yᵀ , coeᶠ (hapT SDᵀ y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ (snd y₁) (snd y₂) (snd y₃) (snd y₁₂) (snd y₂₃) (snd y₁₃)) (snd yᵀ))))
              (E'₁ : (λ xa → G₁ (fst xa , coeᶠ (hap (apᶠ (λ K ya → K (fst ya)) (symᶠ D₁)) xa) (snd xa))) ≡ᶠ G₁')
              (E'₂ : (λ xa → G₂ (fst xa , coeᶠ (hap (apᶠ (λ K ya → K (fst ya)) (symᶠ D₂)) xa) (snd xa))) ≡ᶠ G₂')
              (E'₃ : (λ xa → G₃ (fst xa , coeᶠ (hap (apᶠ (λ K ya → K (fst ya)) (symᶠ D₃)) xa) (snd xa))) ≡ᶠ G₃')
              (E'₁₂ : (λ xa₁ xa₂ xa₁₂ → RB₁₂ (fst xa₁ , coeᶠ (hap (apᶠ (λ K ya → K (fst ya)) (symᶠ D₁)) xa₁) (snd xa₁))
                                             (fst xa₂ , coeᶠ (hap (apᶠ (λ K ya → K (fst ya)) (symᶠ D₂)) xa₂) (snd xa₂))
                                             (fst xa₁₂ , coeᶠ (hap5 SD₁₂' xa₁ xa₂ xa₁₂ (snd xa₁) (snd xa₂)) (snd xa₁₂)))
                      ≡ᶠ rx {Xᵣ = ΣR X₁₂ RA₁₂'} E'₁ E'₂ RB₁₂')
              (E'₂₃ : (λ xa₂ xa₃ xa₂₃ → RB₂₃ (fst xa₂ , coeᶠ (hap (apᶠ (λ K ya → K (fst ya)) (symᶠ D₂)) xa₂) (snd xa₂))
                                             (fst xa₃ , coeᶠ (hap (apᶠ (λ K ya → K (fst ya)) (symᶠ D₃)) xa₃) (snd xa₃))
                                             (fst xa₂₃ , coeᶠ (hap5 SD₂₃' xa₂ xa₃ xa₂₃ (snd xa₂) (snd xa₃)) (snd xa₂₃)))
                      ≡ᶠ rx {Xᵣ = ΣR X₂₃ RA₂₃'} E'₂ E'₃ RB₂₃')
              (E'₁₃ : (λ xa₁ xa₃ xa₁₃ → RB₁₃ (fst xa₁ , coeᶠ (hap (apᶠ (λ K ya → K (fst ya)) (symᶠ D₁)) xa₁) (snd xa₁))
                                             (fst xa₃ , coeᶠ (hap (apᶠ (λ K ya → K (fst ya)) (symᶠ D₃)) xa₃) (snd xa₃))
                                             (fst xa₁₃ , coeᶠ (hap5 SD₁₃' xa₁ xa₃ xa₁₃ (snd xa₁) (snd xa₃)) (snd xa₁₃)))
                      ≡ᶠ rx {Xᵣ = ΣR X₁₃ RA₁₃'} E'₁ E'₃ RB₁₃')
              (E'ᵀ : (λ y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ →
                        TB (fst y₁ , coeᶠ (hap (apᶠ (λ K ya → K (fst ya)) (symᶠ D₁)) y₁) (snd y₁))
                           (fst y₂ , coeᶠ (hap (apᶠ (λ K ya → K (fst ya)) (symᶠ D₂)) y₂) (snd y₂))
                           (fst y₃ , coeᶠ (hap (apᶠ (λ K ya → K (fst ya)) (symᶠ D₃)) y₃) (snd y₃))
                           (fst y₁₂ , coeᶠ (hap5 SD₁₂' y₁ y₂ y₁₂ (snd y₁) (snd y₂)) (snd y₁₂))
                           (fst y₂₃ , coeᶠ (hap5 SD₂₃' y₂ y₃ y₂₃ (snd y₂) (snd y₃)) (snd y₂₃))
                           (fst y₁₃ , coeᶠ (hap5 SD₁₃' y₁ y₃ y₁₃ (snd y₁) (snd y₃)) (snd y₁₃))
                           (fst yᵀ , coeᶠ (hapT SDᵀ' y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ (snd y₁) (snd y₂) (snd y₃) (snd y₁₂) (snd y₂₃) (snd y₁₃)) (snd yᵀ)))
                     ≡ᶠ rxT {Xᵀ = ΣT Xᵀ TA'} E'₁ E'₂ E'₃ E'₁₂ E'₂₃ E'₁₃ TB')
              (Q₁ : (λ x → (a : F₁ x) → G₁ (x , a)) ≡ᶠ (λ x → (a : F₁' x) → G₁' (x , a)))
              (Q₂ : (λ x → (a : F₂ x) → G₂ (x , a)) ≡ᶠ (λ x → (a : F₂' x) → G₂' (x , a)))
              (Q₃ : (λ x → (a : F₃ x) → G₃ (x , a)) ≡ᶠ (λ x → (a : F₃' x) → G₃' (x , a)))
              (Q₁₂ : ΠR' RA₁₂ RB₁₂ ≡ᶠ rx Q₁ Q₂ (ΠR' RA₁₂' RB₁₂')) (Q₂₃ : ΠR' RA₂₃ RB₂₃ ≡ᶠ rx Q₂ Q₃ (ΠR' RA₂₃' RB₂₃'))
              (Q₁₃ : ΠR' RA₁₃ RB₁₃ ≡ᶠ rx Q₁ Q₃ (ΠR' RA₁₃' RB₁₃'))
              (Qᵀ : ΠTᶠ TA TB ≡ᶠ rxT Q₁ Q₂ Q₃ Q₁₂ Q₂₃ Q₁₃ (ΠTᶠ TA' TB'))
              {s₁ : (x : X₁) (a : F₁ x) → G₁ (x , a)} {s₂ : (x : X₂) (a : F₂ x) → G₂ (x , a)} {s₃ : (x : X₃) (a : F₃ x) → G₃ (x , a)}
              {s₁₂ : TmR X₁₂ (ΠR' RA₁₂ RB₁₂) s₁ s₂} {s₂₃ : TmR X₂₃ (ΠR' RA₂₃ RB₂₃) s₂ s₃} {s₁₃ : TmR X₁₃ (ΠR' RA₁₃ RB₁₃) s₁ s₃}
              (sᵀ : TmT Xᵀ (ΠTᶠ TA TB) s₁ s₂ s₃ s₁₂ s₂₃ s₁₃)
              (W₁ : (λ xa → coeᶠ (hap Q₁ (fst xa)) (s₁ (fst xa)) (snd xa))
                    ≡ᶠ (λ xa → coeᶠ (hap E'₁ xa) (s₁ (fst xa) (coeᶠ (hap (apᶠ (λ K ya → K (fst ya)) (symᶠ D₁)) xa) (snd xa)))))
              (W₂ : (λ xa → coeᶠ (hap Q₂ (fst xa)) (s₂ (fst xa)) (snd xa))
                    ≡ᶠ (λ xa → coeᶠ (hap E'₂ xa) (s₂ (fst xa) (coeᶠ (hap (apᶠ (λ K ya → K (fst ya)) (symᶠ D₂)) xa) (snd xa)))))
              (W₃ : (λ xa → coeᶠ (hap Q₃ (fst xa)) (s₃ (fst xa)) (snd xa))
                    ≡ᶠ (λ xa → coeᶠ (hap E'₃ xa) (s₃ (fst xa) (coeᶠ (hap (apᶠ (λ K ya → K (fst ya)) (symᶠ D₃)) xa) (snd xa)))))
              (W₁₂ : coeT {Xᵣ = ΣR X₁₂ RA₁₂'} {R = RB₁₂'} W₁ W₂
                          (λ xa₁ xa₂ xa₁₂ → coeᶠ (hap5 Q₁₂ (fst xa₁) (fst xa₂) (fst xa₁₂) (s₁ (fst xa₁)) (s₂ (fst xa₂)))
                                                 (s₁₂ (fst xa₁) (fst xa₂) (fst xa₁₂)) (snd xa₁) (snd xa₂) (snd xa₁₂))
                     ≡ᶠ (λ xa₁ xa₂ xa₁₂ → coeᶠ (hap5 E'₁₂ xa₁ xa₂ xa₁₂
                                                    (s₁ (fst xa₁) (coeᶠ (hap (apᶠ (λ K ya → K (fst ya)) (symᶠ D₁)) xa₁) (snd xa₁)))
                                                    (s₂ (fst xa₂) (coeᶠ (hap (apᶠ (λ K ya → K (fst ya)) (symᶠ D₂)) xa₂) (snd xa₂))))
                                               (s₁₂ (fst xa₁) (fst xa₂) (fst xa₁₂) _ _ (coeᶠ (hap5 SD₁₂' xa₁ xa₂ xa₁₂ (snd xa₁) (snd xa₂)) (snd xa₁₂)))))
              (W₂₃ : coeT {Xᵣ = ΣR X₂₃ RA₂₃'} {R = RB₂₃'} W₂ W₃
                          (λ xa₂ xa₃ xa₂₃ → coeᶠ (hap5 Q₂₃ (fst xa₂) (fst xa₃) (fst xa₂₃) (s₂ (fst xa₂)) (s₃ (fst xa₃)))
                                                 (s₂₃ (fst xa₂) (fst xa₃) (fst xa₂₃)) (snd xa₂) (snd xa₃) (snd xa₂₃))
                     ≡ᶠ (λ xa₂ xa₃ xa₂₃ → coeᶠ (hap5 E'₂₃ xa₂ xa₃ xa₂₃
                                                    (s₂ (fst xa₂) (coeᶠ (hap (apᶠ (λ K ya → K (fst ya)) (symᶠ D₂)) xa₂) (snd xa₂)))
                                                    (s₃ (fst xa₃) (coeᶠ (hap (apᶠ (λ K ya → K (fst ya)) (symᶠ D₃)) xa₃) (snd xa₃))))
                                               (s₂₃ (fst xa₂) (fst xa₃) (fst xa₂₃) _ _ (coeᶠ (hap5 SD₂₃' xa₂ xa₃ xa₂₃ (snd xa₂) (snd xa₃)) (snd xa₂₃)))))
              (W₁₃ : coeT {Xᵣ = ΣR X₁₃ RA₁₃'} {R = RB₁₃'} W₁ W₃
                          (λ xa₁ xa₃ xa₁₃ → coeᶠ (hap5 Q₁₃ (fst xa₁) (fst xa₃) (fst xa₁₃) (s₁ (fst xa₁)) (s₃ (fst xa₃)))
                                                 (s₁₃ (fst xa₁) (fst xa₃) (fst xa₁₃)) (snd xa₁) (snd xa₃) (snd xa₁₃))
                     ≡ᶠ (λ xa₁ xa₃ xa₁₃ → coeᶠ (hap5 E'₁₃ xa₁ xa₃ xa₁₃
                                                    (s₁ (fst xa₁) (coeᶠ (hap (apᶠ (λ K ya → K (fst ya)) (symᶠ D₁)) xa₁) (snd xa₁)))
                                                    (s₃ (fst xa₃) (coeᶠ (hap (apᶠ (λ K ya → K (fst ya)) (symᶠ D₃)) xa₃) (snd xa₃))))
                                               (s₁₃ (fst xa₁) (fst xa₃) (fst xa₁₃) _ _ (coeᶠ (hap5 SD₁₃' xa₁ xa₃ xa₁₃ (snd xa₁) (snd xa₃)) (snd xa₁₃)))))
            → coeTT {Xᵀ = ΣT Xᵀ TA'} {T = TB'} W₁ W₂ W₃ W₁₂ W₂₃ W₁₃
                    (λ y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ →
                       coeᶠ (hapT Qᵀ (fst y₁) (fst y₂) (fst y₃) (fst y₁₂) (fst y₂₃) (fst y₁₃) (fst yᵀ) (s₁ (fst y₁)) (s₂ (fst y₂)) (s₃ (fst y₃))
                                  (s₁₂ (fst y₁) (fst y₂) (fst y₁₂)) (s₂₃ (fst y₂) (fst y₃) (fst y₂₃)) (s₁₃ (fst y₁) (fst y₃) (fst y₁₃)))
                            (sᵀ (fst y₁) (fst y₂) (fst y₃) (fst y₁₂) (fst y₂₃) (fst y₁₃) (fst yᵀ))
                            (snd y₁) (snd y₂) (snd y₃) (snd y₁₂) (snd y₂₃) (snd y₁₃) (snd yᵀ))
              ≡ᶠ (λ y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ →
                    coeᶠ (hapT E'ᵀ y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ
                               (s₁ (fst y₁) (coeᶠ (hap (apᶠ (λ K ya → K (fst ya)) (symᶠ D₁)) y₁) (snd y₁)))
                               (s₂ (fst y₂) (coeᶠ (hap (apᶠ (λ K ya → K (fst ya)) (symᶠ D₂)) y₂) (snd y₂)))
                               (s₃ (fst y₃) (coeᶠ (hap (apᶠ (λ K ya → K (fst ya)) (symᶠ D₃)) y₃) (snd y₃)))
                               (s₁₂ (fst y₁) (fst y₂) (fst y₁₂) _ _ (coeᶠ (hap5 SD₁₂' y₁ y₂ y₁₂ (snd y₁) (snd y₂)) (snd y₁₂)))
                               (s₂₃ (fst y₂) (fst y₃) (fst y₂₃) _ _ (coeᶠ (hap5 SD₂₃' y₂ y₃ y₂₃ (snd y₂) (snd y₃)) (snd y₂₃)))
                               (s₁₃ (fst y₁) (fst y₃) (fst y₁₃) _ _ (coeᶠ (hap5 SD₁₃' y₁ y₃ y₁₃ (snd y₁) (snd y₃)) (snd y₁₃))))
                         (sᵀ (fst y₁) (fst y₂) (fst y₃) (fst y₁₂) (fst y₂₃) (fst y₁₃) (fst yᵀ) _ _ _ _ _ _
                             (coeᶠ (hapT SDᵀ' y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ (snd y₁) (snd y₂) (snd y₃) (snd y₁₂) (snd y₂₃) (snd y₁₃)) (snd yᵀ))))
  unlamΠCR3 reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ
            reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ sᵀ
            reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ = reflᶠ
