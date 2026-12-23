{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- At objects the ternary relation is a triangle of paths, and it respects
-- quantification over objects and the conversions that mention objects.
--
-- Over ι₁ : Ob₁ → Ob₂ and ι₂ : Ob₂ → Ob₃, the three binary object relations
-- are ι₁ o₁ ≡ o₂, ι₂ o₂ ≡ o₃, and ι₂ (ι₁ o₁) ≡ o₃ (Naturality.Relation), and
-- the ternary one is a triangle of these paths (TriO, refl ≡ r at refl
-- refl).  Here are object extension (ΣTo), families of related objects (ObT,
-- coeOT), the shape of the Πo clause (ΠoTᶠ), and Naturality.Relation's
-- lemmas that mention objects, with seven sides (as in Triangles.Generic).
------------------------------------------------------------------------

module Cayley.Comparison.Naturality.Triangles.Objects where

open import Agda.Primitive
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
open import Agda.Builtin.Unit
open import Cayley.Correctness.Syntax.Base
open import Cayley.Correctness.Syntax.RelationalModel
open import Cayley.Comparison.Naturality.Relation using (module ObjN)
open import Cayley.Comparison.Naturality.Triangles.Generic

-- The shape of a binary Πo clause along a map of objects.
ΠoR : {Ob' Ob : Set} (ι : Ob' → Ob) {X₁ X₂ : Set} {Xᵣ : X₁ → X₂ → Set} {G₁ : Σ X₁ (λ _ → Ob') → Set} {G₂ : Σ X₂ (λ _ → Ob) → Set}
    → RelF (ΣR Xᵣ (λ _ _ _ o₁ o₂ → ι o₁ ≡ o₂)) G₁ G₂ → RelF Xᵣ (λ x → (o : Ob') → G₁ (x , o)) (λ x → (o : Ob) → G₂ (x , o))
ΠoR {Ob'} {Ob} ι RB x₁ x₂ xᵣ f₁ f₂ = (o₁ : Ob') (o₂ : Ob) (p : ι o₁ ≡ o₂) → RB (x₁ , o₁) (x₂ , o₂) (xᵣ , p) (f₁ o₁) (f₂ o₂)

module ObjT {Ob₁ Ob₂ Ob₃ : Set} (ι₁ : Ob₁ → Ob₂) (ι₂ : Ob₂ → Ob₃) where

  TriO : {o₁ : Ob₁} {o₂ : Ob₂} {o₃ : Ob₃} → ι₁ o₁ ≡ o₂ → ι₂ o₂ ≡ o₃ → ι₂ (ι₁ o₁) ≡ o₃ → Set
  TriO refl refl r = refl ≡ r

  module _ {X₁ X₂ X₃ : Set} {X₁₂ : X₁ → X₂ → Set} {X₂₃ : X₂ → X₃ → Set} {X₁₃ : X₁ → X₃ → Set} where

    ΣTo : Tri X₁₂ X₂₃ X₁₃ → Tri (ΣR X₁₂ (λ _ _ _ o₁ o₂ → ι₁ o₁ ≡ o₂)) (ΣR X₂₃ (λ _ _ _ o₂ o₃ → ι₂ o₂ ≡ o₃))
                               (ΣR X₁₃ (λ _ _ _ o₁ o₃ → ι₂ (ι₁ o₁) ≡ o₃))
    ΣTo Xᵀ = ΣT Xᵀ (λ _ _ _ _ _ _ _ o₁ o₂ o₃ p₁₂ p₂₃ p₁₃ → TriO p₁₂ p₂₃ p₁₃)

    ObT : Tri X₁₂ X₂₃ X₁₃ → (f₁ : X₁ → Ob₁) (f₂ : X₂ → Ob₂) (f₃ : X₃ → Ob₃)
        → ObjN.ObN ι₁ {Xᵣ = X₁₂} f₁ f₂ → ObjN.ObN ι₂ {Xᵣ = X₂₃} f₂ f₃ → ObjN.ObN (λ a → ι₂ (ι₁ a)) {Xᵣ = X₁₃} f₁ f₃ → Set
    ObT Xᵀ f₁ f₂ f₃ u₁₂ u₂₃ u₁₃ =
      (x₁ : X₁) (x₂ : X₂) (x₃ : X₃) (x₁₂ : X₁₂ x₁ x₂) (x₂₃ : X₂₃ x₂ x₃) (x₁₃ : X₁₃ x₁ x₃) → Xᵀ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃
      → TriO (u₁₂ x₁ x₂ x₁₂) (u₂₃ x₂ x₃ x₂₃) (u₁₃ x₁ x₃ x₁₃)

    coeOT : {Xᵀ : Tri X₁₂ X₂₃ X₁₃} {f₁ g₁ : X₁ → Ob₁} {f₂ g₂ : X₂ → Ob₂} {f₃ g₃ : X₃ → Ob₃}
            {u₁₂ : ObjN.ObN ι₁ {Xᵣ = X₁₂} f₁ f₂} {v₁₂ : ObjN.ObN ι₁ {Xᵣ = X₁₂} g₁ g₂}
            {u₂₃ : ObjN.ObN ι₂ {Xᵣ = X₂₃} f₂ f₃} {v₂₃ : ObjN.ObN ι₂ {Xᵣ = X₂₃} g₂ g₃}
            {u₁₃ : ObjN.ObN (λ a → ι₂ (ι₁ a)) {Xᵣ = X₁₃} f₁ f₃} {v₁₃ : ObjN.ObN (λ a → ι₂ (ι₁ a)) {Xᵣ = X₁₃} g₁ g₃}
            (p₁ : f₁ ≡ᶠ g₁) (p₂ : f₂ ≡ᶠ g₂) (p₃ : f₃ ≡ᶠ g₃) (P₁₂ : ObjN.coeON ι₁ p₁ p₂ u₁₂ ≡ᶠ v₁₂)
            (P₂₃ : ObjN.coeON ι₂ p₂ p₃ u₂₃ ≡ᶠ v₂₃) (P₁₃ : ObjN.coeON (λ a → ι₂ (ι₁ a)) p₁ p₃ u₁₃ ≡ᶠ v₁₃)
          → ObT Xᵀ f₁ f₂ f₃ u₁₂ u₂₃ u₁₃ → ObT Xᵀ g₁ g₂ g₃ v₁₂ v₂₃ v₁₃
    coeOT reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ h = h

  module _ {X₁ X₂ X₃ : Set} {X₁₂ : X₁ → X₂ → Set} {X₂₃ : X₂ → X₃ → Set} {X₁₃ : X₁ → X₃ → Set} {Xᵀ : Tri X₁₂ X₂₃ X₁₃} where

    ΠoTᶠ : {G₁ : Σ X₁ (λ _ → Ob₁) → Set} {G₂ : Σ X₂ (λ _ → Ob₂) → Set} {G₃ : Σ X₃ (λ _ → Ob₃) → Set}
           {RB₁₂ : RelF (ΣR X₁₂ (λ _ _ _ o₁ o₂ → ι₁ o₁ ≡ o₂)) G₁ G₂} {RB₂₃ : RelF (ΣR X₂₃ (λ _ _ _ o₂ o₃ → ι₂ o₂ ≡ o₃)) G₂ G₃}
           {RB₁₃ : RelF (ΣR X₁₃ (λ _ _ _ o₁ o₃ → ι₂ (ι₁ o₁) ≡ o₃)) G₁ G₃}
         → TriF (ΣTo Xᵀ) G₁ G₂ G₃ RB₁₂ RB₂₃ RB₁₃
         → TriF Xᵀ (λ x → (o : Ob₁) → G₁ (x , o)) (λ x → (o : Ob₂) → G₂ (x , o)) (λ x → (o : Ob₃) → G₃ (x , o))
                (ΠoR ι₁ RB₁₂) (ΠoR ι₂ RB₂₃) (ΠoR (λ a → ι₂ (ι₁ a)) RB₁₃)
    ΠoTᶠ TB x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ f₁ f₂ f₃ f₁₂ f₂₃ f₁₃ =
      (o₁ : Ob₁) (o₂ : Ob₂) (o₃ : Ob₃) (p₁₂ : ι₁ o₁ ≡ o₂) (p₂₃ : ι₂ o₂ ≡ o₃) (p₁₃ : ι₂ (ι₁ o₁) ≡ o₃) (pᵀ : TriO p₁₂ p₂₃ p₁₃)
      → TB (x₁ , o₁) (x₂ , o₂) (x₃ , o₃) (x₁₂ , p₁₂) (x₂₃ , p₂₃) (x₁₃ , p₁₃) (xᵀ , pᵀ) (f₁ o₁) (f₂ o₂) (f₃ o₃)
           (f₁₂ o₁ o₂ p₁₂) (f₂₃ o₂ o₃ p₂₃) (f₁₃ o₁ o₃ p₁₃)

    ΠoCN3 : {G₁ G₁' : Σ X₁ (λ _ → Ob₁) → Set} {G₂ G₂' : Σ X₂ (λ _ → Ob₂) → Set} {G₃ G₃' : Σ X₃ (λ _ → Ob₃) → Set}
            (E₁ : G₁ ≡ᶠ G₁') (E₂ : G₂ ≡ᶠ G₂') (E₃ : G₃ ≡ᶠ G₃')
            {RB₁₂ : RelF (ΣR X₁₂ (λ _ _ _ o₁ o₂ → ι₁ o₁ ≡ o₂)) G₁ G₂} {RB₁₂' : RelF (ΣR X₁₂ (λ _ _ _ o₁ o₂ → ι₁ o₁ ≡ o₂)) G₁' G₂'}
            {RB₂₃ : RelF (ΣR X₂₃ (λ _ _ _ o₂ o₃ → ι₂ o₂ ≡ o₃)) G₂ G₃} {RB₂₃' : RelF (ΣR X₂₃ (λ _ _ _ o₂ o₃ → ι₂ o₂ ≡ o₃)) G₂' G₃'}
            {RB₁₃ : RelF (ΣR X₁₃ (λ _ _ _ o₁ o₃ → ι₂ (ι₁ o₁) ≡ o₃)) G₁ G₃} {RB₁₃' : RelF (ΣR X₁₃ (λ _ _ _ o₁ o₃ → ι₂ (ι₁ o₁) ≡ o₃)) G₁' G₃'}
            (E₁₂ : RB₁₂ ≡ᶠ rx E₁ E₂ RB₁₂') (E₂₃ : RB₂₃ ≡ᶠ rx E₂ E₃ RB₂₃') (E₁₃ : RB₁₃ ≡ᶠ rx E₁ E₃ RB₁₃')
            {TB : TriF (ΣTo Xᵀ) G₁ G₂ G₃ RB₁₂ RB₂₃ RB₁₃} {TB' : TriF (ΣTo Xᵀ) G₁' G₂' G₃' RB₁₂' RB₂₃' RB₁₃'}
            (Eᵀ : TB ≡ᶠ rxT E₁ E₂ E₃ E₁₂ E₂₃ E₁₃ TB')
            (Q₁₂ : ΠoR ι₁ RB₁₂ ≡ᶠ rx (apᶠ (λ K x → (o : Ob₁) → K (x , o)) E₁) (apᶠ (λ K x → (o : Ob₂) → K (x , o)) E₂) (ΠoR ι₁ RB₁₂'))
            (Q₂₃ : ΠoR ι₂ RB₂₃ ≡ᶠ rx (apᶠ (λ K x → (o : Ob₂) → K (x , o)) E₂) (apᶠ (λ K x → (o : Ob₃) → K (x , o)) E₃) (ΠoR ι₂ RB₂₃'))
            (Q₁₃ : ΠoR (λ a → ι₂ (ι₁ a)) RB₁₃
                   ≡ᶠ rx (apᶠ (λ K x → (o : Ob₁) → K (x , o)) E₁) (apᶠ (λ K x → (o : Ob₃) → K (x , o)) E₃) (ΠoR (λ a → ι₂ (ι₁ a)) RB₁₃'))
          → ΠoTᶠ TB ≡ᶠ rxT (apᶠ (λ K x → (o : Ob₁) → K (x , o)) E₁) (apᶠ (λ K x → (o : Ob₂) → K (x , o)) E₂)
                           (apᶠ (λ K x → (o : Ob₃) → K (x , o)) E₃) Q₁₂ Q₂₃ Q₁₃ (ΠoTᶠ TB')
    ΠoCN3 reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ = reflᶠ

    lamoCN3 : {G₁ : Σ X₁ (λ _ → Ob₁) → Set} {G₂ : Σ X₂ (λ _ → Ob₂) → Set} {G₃ : Σ X₃ (λ _ → Ob₃) → Set}
              {RB₁₂ : RelF (ΣR X₁₂ (λ _ _ _ o₁ o₂ → ι₁ o₁ ≡ o₂)) G₁ G₂} {RB₂₃ : RelF (ΣR X₂₃ (λ _ _ _ o₂ o₃ → ι₂ o₂ ≡ o₃)) G₂ G₃}
              {RB₁₃ : RelF (ΣR X₁₃ (λ _ _ _ o₁ o₃ → ι₂ (ι₁ o₁) ≡ o₃)) G₁ G₃} {TB : TriF (ΣTo Xᵀ) G₁ G₂ G₃ RB₁₂ RB₂₃ RB₁₃}
              {t₁ t₁' : (xo : Σ X₁ (λ _ → Ob₁)) → G₁ xo} {t₂ t₂' : (xo : Σ X₂ (λ _ → Ob₂)) → G₂ xo} {t₃ t₃' : (xo : Σ X₃ (λ _ → Ob₃)) → G₃ xo}
              (T₁ : t₁ ≡ᶠ t₁') (T₂ : t₂ ≡ᶠ t₂') (T₃ : t₃ ≡ᶠ t₃')
              {t₁₂ : TmR _ RB₁₂ t₁ t₂} {t₁₂' : TmR _ RB₁₂ t₁' t₂'} {t₂₃ : TmR _ RB₂₃ t₂ t₃} {t₂₃' : TmR _ RB₂₃ t₂' t₃'}
              {t₁₃ : TmR _ RB₁₃ t₁ t₃} {t₁₃' : TmR _ RB₁₃ t₁' t₃'}
              (T₁₂ : coeT {R = RB₁₂} T₁ T₂ t₁₂ ≡ᶠ t₁₂') (T₂₃ : coeT {R = RB₂₃} T₂ T₃ t₂₃ ≡ᶠ t₂₃') (T₁₃ : coeT {R = RB₁₃} T₁ T₃ t₁₃ ≡ᶠ t₁₃')
              {tᵀ : TmT (ΣTo Xᵀ) TB t₁ t₂ t₃ t₁₂ t₂₃ t₁₃} {tᵀ' : TmT (ΣTo Xᵀ) TB t₁' t₂' t₃' t₁₂' t₂₃' t₁₃'}
              (Tᵀ : coeTT {T = TB} T₁ T₂ T₃ T₁₂ T₂₃ T₁₃ tᵀ ≡ᶠ tᵀ')
              (W₁₂ : coeT {Xᵣ = X₁₂} {R = ΠoR ι₁ RB₁₂} (apᶠ (λ f γ o → f (γ , o)) T₁) (apᶠ (λ f γ o → f (γ , o)) T₂)
                          (λ x₁ x₂ x₁₂ o₁ o₂ p → t₁₂ (x₁ , o₁) (x₂ , o₂) (x₁₂ , p)) ≡ᶠ (λ x₁ x₂ x₁₂ o₁ o₂ p → t₁₂' (x₁ , o₁) (x₂ , o₂) (x₁₂ , p)))
              (W₂₃ : coeT {Xᵣ = X₂₃} {R = ΠoR ι₂ RB₂₃} (apᶠ (λ f γ o → f (γ , o)) T₂) (apᶠ (λ f γ o → f (γ , o)) T₃)
                          (λ x₂ x₃ x₂₃ o₂ o₃ p → t₂₃ (x₂ , o₂) (x₃ , o₃) (x₂₃ , p)) ≡ᶠ (λ x₂ x₃ x₂₃ o₂ o₃ p → t₂₃' (x₂ , o₂) (x₃ , o₃) (x₂₃ , p)))
              (W₁₃ : coeT {Xᵣ = X₁₃} {R = ΠoR (λ a → ι₂ (ι₁ a)) RB₁₃} (apᶠ (λ f γ o → f (γ , o)) T₁) (apᶠ (λ f γ o → f (γ , o)) T₃)
                          (λ x₁ x₃ x₁₃ o₁ o₃ p → t₁₃ (x₁ , o₁) (x₃ , o₃) (x₁₃ , p)) ≡ᶠ (λ x₁ x₃ x₁₃ o₁ o₃ p → t₁₃' (x₁ , o₁) (x₃ , o₃) (x₁₃ , p)))
            → coeTT {Xᵀ = Xᵀ} {T = ΠoTᶠ TB} (apᶠ (λ f γ o → f (γ , o)) T₁) (apᶠ (λ f γ o → f (γ , o)) T₂) (apᶠ (λ f γ o → f (γ , o)) T₃)
                    W₁₂ W₂₃ W₁₃
                    (λ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ o₁ o₂ o₃ p₁₂ p₂₃ p₁₃ pᵀ → tᵀ (x₁ , o₁) (x₂ , o₂) (x₃ , o₃) (x₁₂ , p₁₂) (x₂₃ , p₂₃) (x₁₃ , p₁₃) (xᵀ , pᵀ))
              ≡ᶠ (λ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ o₁ o₂ o₃ p₁₂ p₂₃ p₁₃ pᵀ → tᵀ' (x₁ , o₁) (x₂ , o₂) (x₃ , o₃) (x₁₂ , p₁₂) (x₂₃ , p₂₃) (x₁₃ , p₁₃) (xᵀ , pᵀ))
    lamoCN3 reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ = reflᶠ

    unlamoCN3 : {G₁ : Σ X₁ (λ _ → Ob₁) → Set} {G₂ : Σ X₂ (λ _ → Ob₂) → Set} {G₃ : Σ X₃ (λ _ → Ob₃) → Set}
                {RB₁₂ : RelF (ΣR X₁₂ (λ _ _ _ o₁ o₂ → ι₁ o₁ ≡ o₂)) G₁ G₂} {RB₂₃ : RelF (ΣR X₂₃ (λ _ _ _ o₂ o₃ → ι₂ o₂ ≡ o₃)) G₂ G₃}
                {RB₁₃ : RelF (ΣR X₁₃ (λ _ _ _ o₁ o₃ → ι₂ (ι₁ o₁) ≡ o₃)) G₁ G₃} {TB : TriF (ΣTo Xᵀ) G₁ G₂ G₃ RB₁₂ RB₂₃ RB₁₃}
                {t₁ t₁' : (x : X₁) (o : Ob₁) → G₁ (x , o)} {t₂ t₂' : (x : X₂) (o : Ob₂) → G₂ (x , o)} {t₃ t₃' : (x : X₃) (o : Ob₃) → G₃ (x , o)}
                (T₁ : t₁ ≡ᶠ t₁') (T₂ : t₂ ≡ᶠ t₂') (T₃ : t₃ ≡ᶠ t₃')
                {t₁₂ : TmR X₁₂ (ΠoR ι₁ RB₁₂) t₁ t₂} {t₁₂' : TmR X₁₂ (ΠoR ι₁ RB₁₂) t₁' t₂'}
                {t₂₃ : TmR X₂₃ (ΠoR ι₂ RB₂₃) t₂ t₃} {t₂₃' : TmR X₂₃ (ΠoR ι₂ RB₂₃) t₂' t₃'}
                {t₁₃ : TmR X₁₃ (ΠoR (λ a → ι₂ (ι₁ a)) RB₁₃) t₁ t₃} {t₁₃' : TmR X₁₃ (ΠoR (λ a → ι₂ (ι₁ a)) RB₁₃) t₁' t₃'}
                (T₁₂ : coeT {R = ΠoR ι₁ RB₁₂} T₁ T₂ t₁₂ ≡ᶠ t₁₂') (T₂₃ : coeT {R = ΠoR ι₂ RB₂₃} T₂ T₃ t₂₃ ≡ᶠ t₂₃')
                (T₁₃ : coeT {R = ΠoR (λ a → ι₂ (ι₁ a)) RB₁₃} T₁ T₃ t₁₃ ≡ᶠ t₁₃')
                {tᵀ : TmT Xᵀ (ΠoTᶠ TB) t₁ t₂ t₃ t₁₂ t₂₃ t₁₃} {tᵀ' : TmT Xᵀ (ΠoTᶠ TB) t₁' t₂' t₃' t₁₂' t₂₃' t₁₃'}
                (Tᵀ : coeTT {T = ΠoTᶠ TB} T₁ T₂ T₃ T₁₂ T₂₃ T₁₃ tᵀ ≡ᶠ tᵀ')
                (W₁₂ : coeT {R = RB₁₂} (apᶠ (λ f γ → f (fst γ) (snd γ)) T₁) (apᶠ (λ f γ → f (fst γ) (snd γ)) T₂)
                            (λ xo₁ xo₂ xo₁₂ → t₁₂ (fst xo₁) (fst xo₂) (fst xo₁₂) (snd xo₁) (snd xo₂) (snd xo₁₂))
                       ≡ᶠ (λ xo₁ xo₂ xo₁₂ → t₁₂' (fst xo₁) (fst xo₂) (fst xo₁₂) (snd xo₁) (snd xo₂) (snd xo₁₂)))
                (W₂₃ : coeT {R = RB₂₃} (apᶠ (λ f γ → f (fst γ) (snd γ)) T₂) (apᶠ (λ f γ → f (fst γ) (snd γ)) T₃)
                            (λ xo₂ xo₃ xo₂₃ → t₂₃ (fst xo₂) (fst xo₃) (fst xo₂₃) (snd xo₂) (snd xo₃) (snd xo₂₃))
                       ≡ᶠ (λ xo₂ xo₃ xo₂₃ → t₂₃' (fst xo₂) (fst xo₃) (fst xo₂₃) (snd xo₂) (snd xo₃) (snd xo₂₃)))
                (W₁₃ : coeT {R = RB₁₃} (apᶠ (λ f γ → f (fst γ) (snd γ)) T₁) (apᶠ (λ f γ → f (fst γ) (snd γ)) T₃)
                            (λ xo₁ xo₃ xo₁₃ → t₁₃ (fst xo₁) (fst xo₃) (fst xo₁₃) (snd xo₁) (snd xo₃) (snd xo₁₃))
                       ≡ᶠ (λ xo₁ xo₃ xo₁₃ → t₁₃' (fst xo₁) (fst xo₃) (fst xo₁₃) (snd xo₁) (snd xo₃) (snd xo₁₃)))
              → coeTT {Xᵀ = ΣTo Xᵀ} {T = TB} (apᶠ (λ f γ → f (fst γ) (snd γ)) T₁) (apᶠ (λ f γ → f (fst γ) (snd γ)) T₂)
                      (apᶠ (λ f γ → f (fst γ) (snd γ)) T₃) W₁₂ W₂₃ W₁₃
                      (λ y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ → tᵀ (fst y₁) (fst y₂) (fst y₃) (fst y₁₂) (fst y₂₃) (fst y₁₃) (fst yᵀ)
                                                      (snd y₁) (snd y₂) (snd y₃) (snd y₁₂) (snd y₂₃) (snd y₁₃) (snd yᵀ))
                ≡ᶠ (λ y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ → tᵀ' (fst y₁) (fst y₂) (fst y₃) (fst y₁₂) (fst y₂₃) (fst y₁₃) (fst yᵀ)
                                                     (snd y₁) (snd y₂) (snd y₃) (snd y₁₂) (snd y₂₃) (snd y₁₃) (snd yᵀ))
    unlamoCN3 reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ = reflᶠ

    unlamoΠoCN3 : {G₁ G₁' : Σ X₁ (λ _ → Ob₁) → Set} {G₂ G₂' : Σ X₂ (λ _ → Ob₂) → Set} {G₃ G₃' : Σ X₃ (λ _ → Ob₃) → Set}
                  (E₁ : G₁ ≡ᶠ G₁') (E₂ : G₂ ≡ᶠ G₂') (E₃ : G₃ ≡ᶠ G₃')
                  {RB₁₂' : RelF (ΣR X₁₂ (λ _ _ _ o₁ o₂ → ι₁ o₁ ≡ o₂)) G₁' G₂'} {RB₁₂ : RelF (ΣR X₁₂ (λ _ _ _ o₁ o₂ → ι₁ o₁ ≡ o₂)) G₁ G₂}
                  {RB₂₃' : RelF (ΣR X₂₃ (λ _ _ _ o₂ o₃ → ι₂ o₂ ≡ o₃)) G₂' G₃'} {RB₂₃ : RelF (ΣR X₂₃ (λ _ _ _ o₂ o₃ → ι₂ o₂ ≡ o₃)) G₂ G₃}
                  {RB₁₃' : RelF (ΣR X₁₃ (λ _ _ _ o₁ o₃ → ι₂ (ι₁ o₁) ≡ o₃)) G₁' G₃'} {RB₁₃ : RelF (ΣR X₁₃ (λ _ _ _ o₁ o₃ → ι₂ (ι₁ o₁) ≡ o₃)) G₁ G₃}
                  (E₁₂ : RB₁₂ ≡ᶠ rx E₁ E₂ RB₁₂') (E₂₃ : RB₂₃ ≡ᶠ rx E₂ E₃ RB₂₃') (E₁₃ : RB₁₃ ≡ᶠ rx E₁ E₃ RB₁₃')
                  {TB' : TriF (ΣTo Xᵀ) G₁' G₂' G₃' RB₁₂' RB₂₃' RB₁₃'} {TB : TriF (ΣTo Xᵀ) G₁ G₂ G₃ RB₁₂ RB₂₃ RB₁₃}
                  (Eᵀ : TB ≡ᶠ rxT E₁ E₂ E₃ E₁₂ E₂₃ E₁₃ TB')
                  -- the coercions along ΠoC e (the lower models', and the
                  -- ternary one)
                  (Q₁₂ : ΠoR ι₁ RB₁₂ ≡ᶠ rx (apᶠ (λ K x → (o : Ob₁) → K (x , o)) E₁) (apᶠ (λ K x → (o : Ob₂) → K (x , o)) E₂) (ΠoR ι₁ RB₁₂'))
                  (Q₂₃ : ΠoR ι₂ RB₂₃ ≡ᶠ rx (apᶠ (λ K x → (o : Ob₂) → K (x , o)) E₂) (apᶠ (λ K x → (o : Ob₃) → K (x , o)) E₃) (ΠoR ι₂ RB₂₃'))
                  (Q₁₃ : ΠoR (λ a → ι₂ (ι₁ a)) RB₁₃
                         ≡ᶠ rx (apᶠ (λ K x → (o : Ob₁) → K (x , o)) E₁) (apᶠ (λ K x → (o : Ob₃) → K (x , o)) E₃) (ΠoR (λ a → ι₂ (ι₁ a)) RB₁₃'))
                  (Qᵀ : ΠoTᶠ TB ≡ᶠ rxT (apᶠ (λ K x → (o : Ob₁) → K (x , o)) E₁) (apᶠ (λ K x → (o : Ob₂) → K (x , o)) E₂)
                                       (apᶠ (λ K x → (o : Ob₃) → K (x , o)) E₃) Q₁₂ Q₂₃ Q₁₃ (ΠoTᶠ TB'))
                  {s₁ : (x : X₁) (o : Ob₁) → G₁ (x , o)} {s₂ : (x : X₂) (o : Ob₂) → G₂ (x , o)} {s₃ : (x : X₃) (o : Ob₃) → G₃ (x , o)}
                  {s₁₂ : TmR X₁₂ (ΠoR ι₁ RB₁₂) s₁ s₂} {s₂₃ : TmR X₂₃ (ΠoR ι₂ RB₂₃) s₂ s₃} {s₁₃ : TmR X₁₃ (ΠoR (λ a → ι₂ (ι₁ a)) RB₁₃) s₁ s₃}
                  (sᵀ : TmT Xᵀ (ΠoTᶠ TB) s₁ s₂ s₃ s₁₂ s₂₃ s₁₃)
                  (W₁ : (λ xo → coeᶠ (hap (apᶠ (λ K x → (o : Ob₁) → K (x , o)) E₁) (fst xo)) (s₁ (fst xo)) (snd xo))
                        ≡ᶠ (λ xo → coeᶠ (hap E₁ xo) (s₁ (fst xo) (snd xo))))
                  (W₂ : (λ xo → coeᶠ (hap (apᶠ (λ K x → (o : Ob₂) → K (x , o)) E₂) (fst xo)) (s₂ (fst xo)) (snd xo))
                        ≡ᶠ (λ xo → coeᶠ (hap E₂ xo) (s₂ (fst xo) (snd xo))))
                  (W₃ : (λ xo → coeᶠ (hap (apᶠ (λ K x → (o : Ob₃) → K (x , o)) E₃) (fst xo)) (s₃ (fst xo)) (snd xo))
                        ≡ᶠ (λ xo → coeᶠ (hap E₃ xo) (s₃ (fst xo) (snd xo))))
                  (W₁₂ : coeT {R = RB₁₂'} W₁ W₂
                              (λ xo₁ xo₂ xo₁₂ → coeᶠ (hap5 Q₁₂ (fst xo₁) (fst xo₂) (fst xo₁₂) (s₁ (fst xo₁)) (s₂ (fst xo₂)))
                                                     (s₁₂ (fst xo₁) (fst xo₂) (fst xo₁₂)) (snd xo₁) (snd xo₂) (snd xo₁₂))
                         ≡ᶠ (λ xo₁ xo₂ xo₁₂ → coeᶠ (hap5 E₁₂ xo₁ xo₂ xo₁₂ (s₁ (fst xo₁) (snd xo₁)) (s₂ (fst xo₂) (snd xo₂)))
                                                   (s₁₂ (fst xo₁) (fst xo₂) (fst xo₁₂) (snd xo₁) (snd xo₂) (snd xo₁₂))))
                  (W₂₃ : coeT {R = RB₂₃'} W₂ W₃
                              (λ xo₂ xo₃ xo₂₃ → coeᶠ (hap5 Q₂₃ (fst xo₂) (fst xo₃) (fst xo₂₃) (s₂ (fst xo₂)) (s₃ (fst xo₃)))
                                                     (s₂₃ (fst xo₂) (fst xo₃) (fst xo₂₃)) (snd xo₂) (snd xo₃) (snd xo₂₃))
                         ≡ᶠ (λ xo₂ xo₃ xo₂₃ → coeᶠ (hap5 E₂₃ xo₂ xo₃ xo₂₃ (s₂ (fst xo₂) (snd xo₂)) (s₃ (fst xo₃) (snd xo₃)))
                                                   (s₂₃ (fst xo₂) (fst xo₃) (fst xo₂₃) (snd xo₂) (snd xo₃) (snd xo₂₃))))
                  (W₁₃ : coeT {R = RB₁₃'} W₁ W₃
                              (λ xo₁ xo₃ xo₁₃ → coeᶠ (hap5 Q₁₃ (fst xo₁) (fst xo₃) (fst xo₁₃) (s₁ (fst xo₁)) (s₃ (fst xo₃)))
                                                     (s₁₃ (fst xo₁) (fst xo₃) (fst xo₁₃)) (snd xo₁) (snd xo₃) (snd xo₁₃))
                         ≡ᶠ (λ xo₁ xo₃ xo₁₃ → coeᶠ (hap5 E₁₃ xo₁ xo₃ xo₁₃ (s₁ (fst xo₁) (snd xo₁)) (s₃ (fst xo₃) (snd xo₃)))
                                                   (s₁₃ (fst xo₁) (fst xo₃) (fst xo₁₃) (snd xo₁) (snd xo₃) (snd xo₁₃))))
                → coeTT {Xᵀ = ΣTo Xᵀ} {T = TB'} W₁ W₂ W₃ W₁₂ W₂₃ W₁₃
                        (λ y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ →
                           coeᶠ (hapT Qᵀ (fst y₁) (fst y₂) (fst y₃) (fst y₁₂) (fst y₂₃) (fst y₁₃) (fst yᵀ) (s₁ (fst y₁)) (s₂ (fst y₂)) (s₃ (fst y₃))
                                      (s₁₂ (fst y₁) (fst y₂) (fst y₁₂)) (s₂₃ (fst y₂) (fst y₃) (fst y₂₃)) (s₁₃ (fst y₁) (fst y₃) (fst y₁₃)))
                                (sᵀ (fst y₁) (fst y₂) (fst y₃) (fst y₁₂) (fst y₂₃) (fst y₁₃) (fst yᵀ))
                                (snd y₁) (snd y₂) (snd y₃) (snd y₁₂) (snd y₂₃) (snd y₁₃) (snd yᵀ))
                  ≡ᶠ (λ y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ →
                        coeᶠ (hapT Eᵀ y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ (s₁ (fst y₁) (snd y₁)) (s₂ (fst y₂) (snd y₂)) (s₃ (fst y₃) (snd y₃))
                                   (s₁₂ (fst y₁) (fst y₂) (fst y₁₂) (snd y₁) (snd y₂) (snd y₁₂))
                                   (s₂₃ (fst y₂) (fst y₃) (fst y₂₃) (snd y₂) (snd y₃) (snd y₂₃))
                                   (s₁₃ (fst y₁) (fst y₃) (fst y₁₃) (snd y₁) (snd y₃) (snd y₁₃)))
                             (sᵀ (fst y₁) (fst y₂) (fst y₃) (fst y₁₂) (fst y₂₃) (fst y₁₃) (fst yᵀ)
                                 (snd y₁) (snd y₂) (snd y₃) (snd y₁₂) (snd y₂₃) (snd y₁₃) (snd yᵀ)))
    unlamoΠoCN3 reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ sᵀ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ = reflᶠ

  -- Object paths along substitutions (Y: the domain, X: the codomain).
  module _ {Y₁ Y₂ Y₃ X₁ X₂ X₃ : Set} {Y₁₂ : Y₁ → Y₂ → Set} {Y₂₃ : Y₂ → Y₃ → Set} {Y₁₃ : Y₁ → Y₃ → Set}
           {X₁₂ : X₁ → X₂ → Set} {X₂₃ : X₂ → X₃ → Set} {X₁₃ : X₁ → X₃ → Set} {Yᵀ : Tri Y₁₂ Y₂₃ Y₁₃} {Xᵀ : Tri X₁₂ X₂₃ X₁₃} where

    oApT : (t₁ : Y₁ → X₁) (t₂ : Y₂ → X₂) (t₃ : Y₃ → X₃) (t₁₂ : SubR Y₁₂ X₁₂ t₁ t₂) (t₂₃ : SubR Y₂₃ X₂₃ t₂ t₃) (t₁₃ : SubR Y₁₃ X₁₃ t₁ t₃)
           (tᵀ : SubT Yᵀ Xᵀ t₁ t₂ t₃ t₁₂ t₂₃ t₁₃)
           {f₁ g₁ : X₁ → Ob₁} {f₂ g₂ : X₂ → Ob₂} {f₃ g₃ : X₃ → Ob₃} (p₁ : f₁ ≡ᶠ g₁) (p₂ : f₂ ≡ᶠ g₂) (p₃ : f₃ ≡ᶠ g₃)
           {u₁₂ : ObjN.ObN ι₁ {Xᵣ = X₁₂} f₁ f₂} {v₁₂ : ObjN.ObN ι₁ {Xᵣ = X₁₂} g₁ g₂}
           {u₂₃ : ObjN.ObN ι₂ {Xᵣ = X₂₃} f₂ f₃} {v₂₃ : ObjN.ObN ι₂ {Xᵣ = X₂₃} g₂ g₃}
           {u₁₃ : ObjN.ObN (λ a → ι₂ (ι₁ a)) {Xᵣ = X₁₃} f₁ f₃} {v₁₃ : ObjN.ObN (λ a → ι₂ (ι₁ a)) {Xᵣ = X₁₃} g₁ g₃}
           (E₁₂ : ObjN.coeON ι₁ p₁ p₂ u₁₂ ≡ᶠ v₁₂) (E₂₃ : ObjN.coeON ι₂ p₂ p₃ u₂₃ ≡ᶠ v₂₃) (E₁₃ : ObjN.coeON (λ a → ι₂ (ι₁ a)) p₁ p₃ u₁₃ ≡ᶠ v₁₃)
           {uᵀ : ObT Xᵀ f₁ f₂ f₃ u₁₂ u₂₃ u₁₃} {vᵀ : ObT Xᵀ g₁ g₂ g₃ v₁₂ v₂₃ v₁₃} (Eᵀ : coeOT p₁ p₂ p₃ E₁₂ E₂₃ E₁₃ uᵀ ≡ᶠ vᵀ)
           (F₁₂ : ObjN.coeON ι₁ {Xᵣ = Y₁₂} (apᶠ (λ f y → f (t₁ y)) p₁) (apᶠ (λ f y → f (t₂ y)) p₂) (λ y₁ y₂ y₁₂ → u₁₂ (t₁ y₁) (t₂ y₂) (t₁₂ y₁ y₂ y₁₂))
                  ≡ᶠ (λ y₁ y₂ y₁₂ → v₁₂ (t₁ y₁) (t₂ y₂) (t₁₂ y₁ y₂ y₁₂)))
           (F₂₃ : ObjN.coeON ι₂ {Xᵣ = Y₂₃} (apᶠ (λ f y → f (t₂ y)) p₂) (apᶠ (λ f y → f (t₃ y)) p₃) (λ y₂ y₃ y₂₃ → u₂₃ (t₂ y₂) (t₃ y₃) (t₂₃ y₂ y₃ y₂₃))
                  ≡ᶠ (λ y₂ y₃ y₂₃ → v₂₃ (t₂ y₂) (t₃ y₃) (t₂₃ y₂ y₃ y₂₃)))
           (F₁₃ : ObjN.coeON (λ a → ι₂ (ι₁ a)) {Xᵣ = Y₁₃} (apᶠ (λ f y → f (t₁ y)) p₁) (apᶠ (λ f y → f (t₃ y)) p₃)
                             (λ y₁ y₃ y₁₃ → u₁₃ (t₁ y₁) (t₃ y₃) (t₁₃ y₁ y₃ y₁₃))
                  ≡ᶠ (λ y₁ y₃ y₁₃ → v₁₃ (t₁ y₁) (t₃ y₃) (t₁₃ y₁ y₃ y₁₃)))
         → coeOT {Xᵀ = Yᵀ} (apᶠ (λ f y → f (t₁ y)) p₁) (apᶠ (λ f y → f (t₂ y)) p₂) (apᶠ (λ f y → f (t₃ y)) p₃) F₁₂ F₂₃ F₁₃
                 (λ y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ → uᵀ (t₁ y₁) (t₂ y₂) (t₃ y₃) (t₁₂ y₁ y₂ y₁₂) (t₂₃ y₂ y₃ y₂₃) (t₁₃ y₁ y₃ y₁₃) (tᵀ y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ))
           ≡ᶠ (λ y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ → vᵀ (t₁ y₁) (t₂ y₂) (t₃ y₃) (t₁₂ y₁ y₂ y₁₂) (t₂₃ y₂ y₃ y₂₃) (t₁₃ y₁ y₃ y₁₃) (tᵀ y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ))
    oApT t₁ t₂ t₃ t₁₂ t₂₃ t₁₃ tᵀ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ = reflᶠ

    oTrT : (t₁ : Y₁ → X₁) (t₂ : Y₂ → X₂) (t₃ : Y₃ → X₃) (t₁₂ : SubR Y₁₂ X₁₂ t₁ t₂) (t₂₃ : SubR Y₂₃ X₂₃ t₂ t₃) (t₁₃ : SubR Y₁₃ X₁₃ t₁ t₃)
           (tᵀ : SubT Yᵀ Xᵀ t₁ t₂ t₃ t₁₂ t₂₃ t₁₃)
           {f₁ g₁ : X₁ → Ob₁} {f₂ g₂ : X₂ → Ob₂} {f₃ g₃ : X₃ → Ob₃} (p₁ : f₁ ≡ᶠ g₁) (p₂ : f₂ ≡ᶠ g₂) (p₃ : f₃ ≡ᶠ g₃)
           {h₁ : Y₁ → Ob₁} {h₂ : Y₂ → Ob₂} {h₃ : Y₃ → Ob₃}
           (q₁ : (λ y → g₁ (t₁ y)) ≡ᶠ h₁) (q₂ : (λ y → g₂ (t₂ y)) ≡ᶠ h₂) (q₃ : (λ y → g₃ (t₃ y)) ≡ᶠ h₃)
           {u₁₂ : ObjN.ObN ι₁ {Xᵣ = X₁₂} f₁ f₂} {v₁₂ : ObjN.ObN ι₁ {Xᵣ = X₁₂} g₁ g₂} {w₁₂ : ObjN.ObN ι₁ {Xᵣ = Y₁₂} h₁ h₂}
           {u₂₃ : ObjN.ObN ι₂ {Xᵣ = X₂₃} f₂ f₃} {v₂₃ : ObjN.ObN ι₂ {Xᵣ = X₂₃} g₂ g₃} {w₂₃ : ObjN.ObN ι₂ {Xᵣ = Y₂₃} h₂ h₃}
           {u₁₃ : ObjN.ObN (λ a → ι₂ (ι₁ a)) {Xᵣ = X₁₃} f₁ f₃} {v₁₃ : ObjN.ObN (λ a → ι₂ (ι₁ a)) {Xᵣ = X₁₃} g₁ g₃}
           {w₁₃ : ObjN.ObN (λ a → ι₂ (ι₁ a)) {Xᵣ = Y₁₃} h₁ h₃}
           (E₁₂ : ObjN.coeON ι₁ p₁ p₂ u₁₂ ≡ᶠ v₁₂) (E₂₃ : ObjN.coeON ι₂ p₂ p₃ u₂₃ ≡ᶠ v₂₃) (E₁₃ : ObjN.coeON (λ a → ι₂ (ι₁ a)) p₁ p₃ u₁₃ ≡ᶠ v₁₃)
           (F₁₂ : ObjN.coeON ι₁ q₁ q₂ (λ y₁ y₂ y₁₂ → v₁₂ (t₁ y₁) (t₂ y₂) (t₁₂ y₁ y₂ y₁₂)) ≡ᶠ w₁₂)
           (F₂₃ : ObjN.coeON ι₂ q₂ q₃ (λ y₂ y₃ y₂₃ → v₂₃ (t₂ y₂) (t₃ y₃) (t₂₃ y₂ y₃ y₂₃)) ≡ᶠ w₂₃)
           (F₁₃ : ObjN.coeON (λ a → ι₂ (ι₁ a)) q₁ q₃ (λ y₁ y₃ y₁₃ → v₁₃ (t₁ y₁) (t₃ y₃) (t₁₃ y₁ y₃ y₁₃)) ≡ᶠ w₁₃)
           (G₁₂ : ObjN.coeON ι₁ (trᶠ (apᶠ (λ f y → f (t₁ y)) p₁) q₁) (trᶠ (apᶠ (λ f y → f (t₂ y)) p₂) q₂)
                             (λ y₁ y₂ y₁₂ → u₁₂ (t₁ y₁) (t₂ y₂) (t₁₂ y₁ y₂ y₁₂)) ≡ᶠ w₁₂)
           (G₂₃ : ObjN.coeON ι₂ (trᶠ (apᶠ (λ f y → f (t₂ y)) p₂) q₂) (trᶠ (apᶠ (λ f y → f (t₃ y)) p₃) q₃)
                             (λ y₂ y₃ y₂₃ → u₂₃ (t₂ y₂) (t₃ y₃) (t₂₃ y₂ y₃ y₂₃)) ≡ᶠ w₂₃)
           (G₁₃ : ObjN.coeON (λ a → ι₂ (ι₁ a)) (trᶠ (apᶠ (λ f y → f (t₁ y)) p₁) q₁) (trᶠ (apᶠ (λ f y → f (t₃ y)) p₃) q₃)
                             (λ y₁ y₃ y₁₃ → u₁₃ (t₁ y₁) (t₃ y₃) (t₁₃ y₁ y₃ y₁₃)) ≡ᶠ w₁₃)
           {uᵀ : ObT Xᵀ f₁ f₂ f₃ u₁₂ u₂₃ u₁₃} {vᵀ : ObT Xᵀ g₁ g₂ g₃ v₁₂ v₂₃ v₁₃} {wᵀ : ObT Yᵀ h₁ h₂ h₃ w₁₂ w₂₃ w₁₃}
         → coeOT p₁ p₂ p₃ E₁₂ E₂₃ E₁₃ uᵀ ≡ᶠ vᵀ
         → coeOT q₁ q₂ q₃ F₁₂ F₂₃ F₁₃ (λ y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ → vᵀ (t₁ y₁) (t₂ y₂) (t₃ y₃) (t₁₂ y₁ y₂ y₁₂) (t₂₃ y₂ y₃ y₂₃) (t₁₃ y₁ y₃ y₁₃) (tᵀ y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ)) ≡ᶠ wᵀ
         → coeOT (trᶠ (apᶠ (λ f y → f (t₁ y)) p₁) q₁) (trᶠ (apᶠ (λ f y → f (t₂ y)) p₂) q₂) (trᶠ (apᶠ (λ f y → f (t₃ y)) p₃) q₃) G₁₂ G₂₃ G₁₃
                 (λ y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ → uᵀ (t₁ y₁) (t₂ y₂) (t₃ y₃) (t₁₂ y₁ y₂ y₁₂) (t₂₃ y₂ y₃ y₂₃) (t₁₃ y₁ y₃ y₁₃) (tᵀ y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ)) ≡ᶠ wᵀ
    oTrT t₁ t₂ t₃ t₁₂ t₂₃ t₁₃ tᵀ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ = reflᶠ

  -- Object extension of substitutions (X: the domain, Y: the codomain).
  module _ {X₁ X₂ X₃ Y₁ Y₂ Y₃ : Set} {X₁₂ : X₁ → X₂ → Set} {X₂₃ : X₂ → X₃ → Set} {X₁₃ : X₁ → X₃ → Set}
           {Y₁₂ : Y₁ → Y₂ → Set} {Y₂₃ : Y₂ → Y₃ → Set} {Y₁₃ : Y₁ → Y₃ → Set} {Xᵀ : Tri X₁₂ X₂₃ X₁₃} {Yᵀ : Tri Y₁₂ Y₂₃ Y₁₃} where

    ,oCN3 : {f₁ g₁ : X₁ → Y₁} {f₂ g₂ : X₂ → Y₂} {f₃ g₃ : X₃ → Y₃} (P₁ : f₁ ≡ᶠ g₁) (P₂ : f₂ ≡ᶠ g₂) (P₃ : f₃ ≡ᶠ g₃)
            {σ₁₂ : SubR X₁₂ Y₁₂ f₁ f₂} {τ₁₂ : SubR X₁₂ Y₁₂ g₁ g₂} {σ₂₃ : SubR X₂₃ Y₂₃ f₂ f₃} {τ₂₃ : SubR X₂₃ Y₂₃ g₂ g₃}
            {σ₁₃ : SubR X₁₃ Y₁₃ f₁ f₃} {τ₁₃ : SubR X₁₃ Y₁₃ g₁ g₃}
            (E₁₂ : coeS {Xᵣ = X₁₂} {Yᵣ = Y₁₂} P₁ P₂ σ₁₂ ≡ᶠ τ₁₂) (E₂₃ : coeS {Xᵣ = X₂₃} {Yᵣ = Y₂₃} P₂ P₃ σ₂₃ ≡ᶠ τ₂₃)
            (E₁₃ : coeS {Xᵣ = X₁₃} {Yᵣ = Y₁₃} P₁ P₃ σ₁₃ ≡ᶠ τ₁₃)
            {σᵀ : SubT Xᵀ Yᵀ f₁ f₂ f₃ σ₁₂ σ₂₃ σ₁₃} {τᵀ : SubT Xᵀ Yᵀ g₁ g₂ g₃ τ₁₂ τ₂₃ τ₁₃}
            (Eᵀ : coeST {Xᵀ = Xᵀ} {Yᵀ = Yᵀ} P₁ P₂ P₃ E₁₂ E₂₃ E₁₃ σᵀ ≡ᶠ τᵀ)
            {a₁ : X₁ → Ob₁} {a₂ : X₂ → Ob₂} {a₃ : X₃ → Ob₃}
            {a₁₂ : ObjN.ObN ι₁ {Xᵣ = X₁₂} a₁ a₂} {a₂₃ : ObjN.ObN ι₂ {Xᵣ = X₂₃} a₂ a₃} {a₁₃ : ObjN.ObN (λ a → ι₂ (ι₁ a)) {Xᵣ = X₁₃} a₁ a₃}
            (aᵀ : ObT Xᵀ a₁ a₂ a₃ a₁₂ a₂₃ a₁₃)
            (F₁₂ : coeS {Xᵣ = X₁₂} {Yᵣ = ΣR Y₁₂ (λ _ _ _ o₁ o₂ → ι₁ o₁ ≡ o₂)} (apᶠ (λ f γ → f γ , a₁ γ) P₁) (apᶠ (λ f γ → f γ , a₂ γ) P₂)
                        (λ δ₁ δ₂ δ₁₂ → σ₁₂ δ₁ δ₂ δ₁₂ , a₁₂ δ₁ δ₂ δ₁₂) ≡ᶠ (λ δ₁ δ₂ δ₁₂ → τ₁₂ δ₁ δ₂ δ₁₂ , a₁₂ δ₁ δ₂ δ₁₂))
            (F₂₃ : coeS {Xᵣ = X₂₃} {Yᵣ = ΣR Y₂₃ (λ _ _ _ o₂ o₃ → ι₂ o₂ ≡ o₃)} (apᶠ (λ f γ → f γ , a₂ γ) P₂) (apᶠ (λ f γ → f γ , a₃ γ) P₃)
                        (λ δ₂ δ₃ δ₂₃ → σ₂₃ δ₂ δ₃ δ₂₃ , a₂₃ δ₂ δ₃ δ₂₃) ≡ᶠ (λ δ₂ δ₃ δ₂₃ → τ₂₃ δ₂ δ₃ δ₂₃ , a₂₃ δ₂ δ₃ δ₂₃))
            (F₁₃ : coeS {Xᵣ = X₁₃} {Yᵣ = ΣR Y₁₃ (λ _ _ _ o₁ o₃ → ι₂ (ι₁ o₁) ≡ o₃)} (apᶠ (λ f γ → f γ , a₁ γ) P₁) (apᶠ (λ f γ → f γ , a₃ γ) P₃)
                        (λ δ₁ δ₃ δ₁₃ → σ₁₃ δ₁ δ₃ δ₁₃ , a₁₃ δ₁ δ₃ δ₁₃) ≡ᶠ (λ δ₁ δ₃ δ₁₃ → τ₁₃ δ₁ δ₃ δ₁₃ , a₁₃ δ₁ δ₃ δ₁₃))
          → coeST {Xᵀ = Xᵀ} {Yᵀ = ΣTo Yᵀ} (apᶠ (λ f γ → f γ , a₁ γ) P₁) (apᶠ (λ f γ → f γ , a₂ γ) P₂) (apᶠ (λ f γ → f γ , a₃ γ) P₃) F₁₂ F₂₃ F₁₃
                  (λ δ₁ δ₂ δ₃ δ₁₂ δ₂₃ δ₁₃ δᵀ → σᵀ δ₁ δ₂ δ₃ δ₁₂ δ₂₃ δ₁₃ δᵀ , aᵀ δ₁ δ₂ δ₃ δ₁₂ δ₂₃ δ₁₃ δᵀ)
            ≡ᶠ (λ δ₁ δ₂ δ₃ δ₁₂ δ₂₃ δ₁₃ δᵀ → τᵀ δ₁ δ₂ δ₃ δ₁₂ δ₂₃ δ₁₃ δᵀ , aᵀ δ₁ δ₂ δ₃ δ₁₂ δ₂₃ δ₁₃ δᵀ)
    ,oCN3 reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ aᵀ reflᶠ reflᶠ reflᶠ = reflᶠ

    ,o∘N3 : {u₁ v₁ : X₁ → Ob₁} {u₂ v₂ : X₂ → Ob₂} {u₃ v₃ : X₃ → Ob₃}
            (h₁ : X₁ → Y₁) (h₂ : X₂ → Y₂) (h₃ : X₃ → Y₃) (h₁₂ : SubR X₁₂ Y₁₂ h₁ h₂) (h₂₃ : SubR X₂₃ Y₂₃ h₂ h₃) (h₁₃ : SubR X₁₃ Y₁₃ h₁ h₃)
            (hᵀ : SubT Xᵀ Yᵀ h₁ h₂ h₃ h₁₂ h₂₃ h₁₃)
            (p₁ : u₁ ≡ᶠ v₁) (p₂ : u₂ ≡ᶠ v₂) (p₃ : u₃ ≡ᶠ v₃)
            {u₁₂ : ObjN.ObN ι₁ {Xᵣ = X₁₂} u₁ u₂} {v₁₂ : ObjN.ObN ι₁ {Xᵣ = X₁₂} v₁ v₂}
            {u₂₃ : ObjN.ObN ι₂ {Xᵣ = X₂₃} u₂ u₃} {v₂₃ : ObjN.ObN ι₂ {Xᵣ = X₂₃} v₂ v₃}
            {u₁₃ : ObjN.ObN (λ a → ι₂ (ι₁ a)) {Xᵣ = X₁₃} u₁ u₃} {v₁₃ : ObjN.ObN (λ a → ι₂ (ι₁ a)) {Xᵣ = X₁₃} v₁ v₃}
            (U₁₂ : ObjN.coeON ι₁ p₁ p₂ u₁₂ ≡ᶠ v₁₂) (U₂₃ : ObjN.coeON ι₂ p₂ p₃ u₂₃ ≡ᶠ v₂₃) (U₁₃ : ObjN.coeON (λ a → ι₂ (ι₁ a)) p₁ p₃ u₁₃ ≡ᶠ v₁₃)
            {uᵀ : ObT Xᵀ u₁ u₂ u₃ u₁₂ u₂₃ u₁₃} {vᵀ : ObT Xᵀ v₁ v₂ v₃ v₁₂ v₂₃ v₁₃} (Uᵀ : coeOT p₁ p₂ p₃ U₁₂ U₂₃ U₁₃ uᵀ ≡ᶠ vᵀ)
            (F₁₂ : coeS {Xᵣ = X₁₂} {Yᵣ = ΣR Y₁₂ (λ _ _ _ o₁ o₂ → ι₁ o₁ ≡ o₂)} (apᶠ (λ f γ → h₁ γ , f γ) p₁) (apᶠ (λ f γ → h₂ γ , f γ) p₂)
                        (λ δ₁ δ₂ δ₁₂ → h₁₂ δ₁ δ₂ δ₁₂ , u₁₂ δ₁ δ₂ δ₁₂) ≡ᶠ (λ δ₁ δ₂ δ₁₂ → h₁₂ δ₁ δ₂ δ₁₂ , v₁₂ δ₁ δ₂ δ₁₂))
            (F₂₃ : coeS {Xᵣ = X₂₃} {Yᵣ = ΣR Y₂₃ (λ _ _ _ o₂ o₃ → ι₂ o₂ ≡ o₃)} (apᶠ (λ f γ → h₂ γ , f γ) p₂) (apᶠ (λ f γ → h₃ γ , f γ) p₃)
                        (λ δ₂ δ₃ δ₂₃ → h₂₃ δ₂ δ₃ δ₂₃ , u₂₃ δ₂ δ₃ δ₂₃) ≡ᶠ (λ δ₂ δ₃ δ₂₃ → h₂₃ δ₂ δ₃ δ₂₃ , v₂₃ δ₂ δ₃ δ₂₃))
            (F₁₃ : coeS {Xᵣ = X₁₃} {Yᵣ = ΣR Y₁₃ (λ _ _ _ o₁ o₃ → ι₂ (ι₁ o₁) ≡ o₃)} (apᶠ (λ f γ → h₁ γ , f γ) p₁) (apᶠ (λ f γ → h₃ γ , f γ) p₃)
                        (λ δ₁ δ₃ δ₁₃ → h₁₃ δ₁ δ₃ δ₁₃ , u₁₃ δ₁ δ₃ δ₁₃) ≡ᶠ (λ δ₁ δ₃ δ₁₃ → h₁₃ δ₁ δ₃ δ₁₃ , v₁₃ δ₁ δ₃ δ₁₃))
          → coeST {Xᵀ = Xᵀ} {Yᵀ = ΣTo Yᵀ} (apᶠ (λ f γ → h₁ γ , f γ) p₁) (apᶠ (λ f γ → h₂ γ , f γ) p₂) (apᶠ (λ f γ → h₃ γ , f γ) p₃) F₁₂ F₂₃ F₁₃
                  (λ δ₁ δ₂ δ₃ δ₁₂ δ₂₃ δ₁₃ δᵀ → hᵀ δ₁ δ₂ δ₃ δ₁₂ δ₂₃ δ₁₃ δᵀ , uᵀ δ₁ δ₂ δ₃ δ₁₂ δ₂₃ δ₁₃ δᵀ)
            ≡ᶠ (λ δ₁ δ₂ δ₃ δ₁₂ δ₂₃ δ₁₃ δᵀ → hᵀ δ₁ δ₂ δ₃ δ₁₂ δ₂₃ δ₁₃ δᵀ , vᵀ δ₁ δ₂ δ₃ δ₁₂ δ₂₃ δ₁₃ δᵀ)
    ,o∘N3 h₁ h₂ h₃ h₁₂ h₂₃ h₁₃ hᵀ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ = reflᶠ
