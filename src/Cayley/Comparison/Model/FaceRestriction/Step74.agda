{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- The labels of a type over a twice extended context respect outer equality
-- of the two new components of a point.
--
--   sigCo        a pair is equal to another if its two components are
--                coercions of the other's;
--   dcoX→coe     two boundaries related to a third (DCoX), over equal
--                closures, are coercions of each other;
--   clPath       a path of closures of Γ ▷ A ▷ P from paths of the A- and
--                P-parts;
--   auxG         the labels of a type C over Γ ▷ A ▷ P along such paths;
--                stated over abstract towers, so that no closed-level
--                instance is pattern-matched.
------------------------------------------------------------------------

module Cayley.Comparison.Model.FaceRestriction.Step74 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; suc ; _≡ᶠ_ ; reflᶠ ; symᶠ ; apᶠ ; coeᶠ ; Thᵉ)
open import Cayley.Comparison.Model.OuterSigma using (fstᵉ ; sndᵉ)
open import Cayley.Comparison.Model.Contexts using (LvlR ; CTw ; CS ; DTw ; DSk)
open import Cayley.Comparison.Model.Terms using (ext)
open import Cayley.Comparison.Model.Reindexing using (CoeOf ; cmk)
open import Cayley.Comparison.Model.FaceRestriction.Step05 using (DCoX ; dcoX-same)

------------------------------------------------------------------------
-- Generic helpers.

-- A pair from coercions within one type.
sigCo : {X : Set} {B : X → Set} {a a' : X} {b : B a} {b' : B a'} → CoeOf a a' → CoeOf b b'
      → _≡ᶠ_ {A = Σ X B} (a , b) (a' , b')
sigCo (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ) = reflᶠ

-- Skeleta related to one skeleton over equal closures are coercions.
dcoX→coe : (k : ℕᵉ) {d₁ d₂ : ℕᵉ} {Γ : CTw k d₁} {Δ : CTw k d₂} {A : DTw k Γ} {B : DTw k Δ} {m : ℕᵉ}
           {σ₁ : Thᵉ (suc m) (suc d₁)} {σ₂ : Thᵉ (suc m) (suc d₂)} {s s₂ : CS k Γ σ₁} {s' : CS k Δ σ₂} (e : s ≡ᶠ s₂)
           {u : DSk k Γ A σ₁ s} {v : DSk k Γ A σ₁ s₂} {w : DSk k Δ B σ₂ s'}
         → DCoX k {Γ = Γ} {Δ} {A} {B} {m} {σ₁} {σ₂} {s} {s'} u w → DCoX k {Γ = Γ} {Δ} {A} {B} {m} {σ₁} {σ₂} {s₂} {s'} v w
         → CoeOf v u
dcoX→coe k reflᶠ {u} {v} {w} hu hv = cmk reflᶠ (symᶠ (dcoX-same k u v w hu hv))

-- A path of closures of Γ ▷ A ▷ Pp from paths of the A- and Pp-parts.
clPath : (k : ℕᵉ) {d : ℕᵉ} {Γ : CTw (suc k) d} {A : DTw (suc k) Γ} (Pp : DTw (suc k) (ext (suc k) Γ A)) {m : ℕᵉ}
         {ρ : Thᵉ (suc m) (suc d)} {s : CS (suc k) Γ ρ} {q₁ q₂ : DSk (suc k) Γ A ρ s} (eq : q₁ ≡ᶠ q₂)
         {r₁ : DSk (suc k) (ext (suc k) Γ A) Pp ρ (s , q₁)} {r₂ : DSk (suc k) (ext (suc k) Γ A) Pp ρ (s , q₂)}
       → coeᶠ (apᶠ (DSk (suc k) (ext (suc k) Γ A) Pp ρ) (apᶠ (λ z → _,_ {B = DSk (suc k) Γ A ρ} s z) eq)) r₁ ≡ᶠ r₂
       → _≡ᶠ_ {A = CS (suc k) (ext (suc k) (ext (suc k) Γ A) Pp) ρ} ((s , q₁) , r₁) ((s , q₂) , r₂)
clPath k Pp reflᶠ reflᶠ = reflᶠ

-- C's labels over Γ ▷ A ▷ Pp along paths of the A- and Pp-parts of the
-- closure and coercions of the label's parts and the boundary.
auxG : (k : ℕᵉ) {d : ℕᵉ} {Γ : CTw (suc (suc k)) d} {A : DTw (suc (suc k)) Γ} {Pp : DTw (suc (suc k)) (ext (suc (suc k)) Γ A)}
       (C : DTw (suc (suc k)) (ext (suc (suc k)) (ext (suc (suc k)) Γ A) Pp)) {ρ : Thᵉ (suc (suc k)) (suc d)} {s : CS (suc k) (fstᵉ Γ) ρ}
       {q₁ : DSk (suc k) (fstᵉ Γ) (fstᵉ A) ρ s} {r₁ : DSk (suc k) (ext (suc k) (fstᵉ Γ) (fstᵉ A)) (fstᵉ Pp) ρ (s , q₁)}
       {γ : LvlR.CL (sndᵉ Γ) ρ s} {y₁ : sndᵉ A ρ s γ q₁} {p₁ : sndᵉ Pp ρ (s , q₁) (γ , y₁) r₁}
       {K₁ : DSk (suc k) (ext (suc k) (ext (suc k) (fstᵉ Γ) (fstᵉ A)) (fstᵉ Pp)) (fstᵉ C) ρ ((s , q₁) , r₁)}
       (q₂ : DSk (suc k) (fstᵉ Γ) (fstᵉ A) ρ s) (eq : q₁ ≡ᶠ q₂) (r₂ : DSk (suc k) (ext (suc k) (fstᵉ Γ) (fstᵉ A)) (fstᵉ Pp) ρ (s , q₂))
     → coeᶠ (apᶠ (DSk (suc k) (ext (suc k) (fstᵉ Γ) (fstᵉ A)) (fstᵉ Pp) ρ) (apᶠ (λ z → _,_ {B = DSk (suc k) (fstᵉ Γ) (fstᵉ A) ρ} s z) eq)) r₁ ≡ᶠ r₂
     → (y₂ : sndᵉ A ρ s γ q₂) (p₂ : sndᵉ Pp ρ (s , q₂) (γ , y₂) r₂)
       (K₂ : DSk (suc k) (ext (suc k) (ext (suc k) (fstᵉ Γ) (fstᵉ A)) (fstᵉ Pp)) (fstᵉ C) ρ ((s , q₂) , r₂))
     → CoeOf y₂ y₁ → CoeOf p₂ p₁ → CoeOf K₂ K₁
     → sndᵉ C ρ ((s , q₁) , r₁) ((γ , y₁) , p₁) K₁ ≡ᶠ sndᵉ C ρ ((s , q₂) , r₂) ((γ , y₂) , p₂) K₂
auxG k C q₂ reflᶠ r₂ reflᶠ y₂ p₂ K₂ (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ) = reflᶠ
