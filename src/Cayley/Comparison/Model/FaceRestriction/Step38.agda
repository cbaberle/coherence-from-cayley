{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- Three tools for terms along a face: reflexivity at a coerced point,
-- application of functions at triangles, and restriction of equal terms.
--
--   c-refl         refl at a coercion of a point is a coercion of refl
--                  at the point (for the rfl clause);
--   appD-Rτ₂       FaceRestriction.Step37's appD-Rτ one level up (K = 2):
--                  the application of a function coerced along ΠD-Rτ, at ρD₂
--                  r, is a coercion of the application at r.  As
--                  Conversions.Step19.appD-cv: the lower layer by
--                  P1.appD-Rτ, the top layer by appThW-coe (the hybrid
--                  binder order is the same on both sides), the argument
--                  tuple by tabE;
--   rSC₁₋₃         restriction of sections respects the simplicial model's
--                  term relation: each label of RτS t is a coercion of t's
--                  at τ ⊙ σ (FaceRestriction.Step22's RτSₖ-lab), so one
--                  c-same per label against the given relation at τ ⊙ σ.
------------------------------------------------------------------------

module Cayley.Comparison.Model.FaceRestriction.Step38 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; _≡ᶠ_ ; reflᶠ ; symᶠ ; apᶠ ; coeᶠ ; Thᵉ ; _⊙ᵉ_ ; ΠTh ; ix ; tab)
open import Cayley.Comparison.Model.OuterTransport using (_∙ᶠ_)
open import Cayley.Comparison.Model.OuterSigma using (_,ᵉ_ ; fstᵉ ; sndᵉ)
open import Cayley.Comparison.Model.Contexts using (LvlR ; CTw ; CS ; DTw ; DSk)
open import Cayley.Comparison.Model.Terms using (DSec)
open import Cayley.Comparison.Model.Reindexing using (CoeOf ; cmk ; c-co ; c-∘ ; c-same)
open import Cayley.Comparison.Model.Pi using (ΠThW ; appThW ; ΠD ; appD)
open import Cayley.Comparison.Model.Conversions.Relations using (Teq)
open import Cayley.Comparison.Model.Conversions.Step19 using (ΠThW-cong ; appThW-coe ; c-ap2)
open import Cayley.Comparison.Model.Conversions.Step05 using (teqL)
open import Cayley.Comparison.Model.FaceRestriction.Restriction using (module Restr)
open import Cayley.Comparison.Model.FaceRestriction.Step03 using (N1 ; N2 ; N3 ; module RI)
open import Cayley.Comparison.Model.FaceRestriction.Step37 using (module VD)
open import Cayley.Comparison.Model.FaceRestriction.Step06 using (module RS)
open import Cayley.Comparison.Model.FaceRestriction.Step22 using (module RT)

------------------------------------------------------------------------
-- refl at related points.

c-refl : {A B : Set} {x : A} {y : B} → CoeOf y x → CoeOf (refl {x = y}) (refl {x = x})
c-refl (cmk reflᶠ reflᶠ) = cmk reflᶠ reflᶠ

module TZ {d d' : ℕᵉ} (τ : Thᵉ (suc d') (suc d)) where
  open Restr τ
  open RI τ
  open VD τ
  open RS τ
  open RT τ

  ----------------------------------------------------------------------
  -- appD along ΠD-Rτ at K = 2.

  module P2X (Γ : CTw N2 d) (A : DTw N2 Γ) where
    private
      Γ₀ = fstᵉ Γ
      A₀ = fstᵉ A
      module G = LvlR (sndᵉ Γ)
    open P2 Γ A

    appD-Rτ₂ : {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d')) (s : CS N2 (Rτ₂ Γ) σ)
               {T' : DSk N2 (Rτ₂ Γ) (RτD₂ Γ A) σ s → Set} {T : DSk N2 Γ A (τ ⊙ᵉ σ) s → Set}
               (h : (r : DSk N2 (Rτ₂ Γ) (RτD₂ Γ A) σ s) → T' r ≡ᶠ T (D2.ρD₂ Γ A σ s r))
               (F : ΠD N2 (Rτ₂ Γ) (RτD₂ Γ A) σ s T') (r : DSk N2 (Rτ₂ Γ) (RτD₂ Γ A) σ s)
             → CoeOf (appD N2 Γ A (τ ⊙ᵉ σ) s {T} (coeᶠ (ΠD-Rτ σ s {T'} {T} h) F) (D2.ρD₂ Γ A σ s r))
                     (appD N2 (Rτ₂ Γ) (RτD₂ Γ A) σ s {T'} F r)
    appD-Rτ₂ {m} σ s {T'} {T} h F (q , Q) =
      c-∘ (c-ap2 (λ Gf Z → appThW {N2} {suc m} {Pᴼ σ s q'} {λ Q' → T (q' , Q')} Gf Z)
                 (symᶠ inner≡) (symᶠ (tabE σ s q Q)))
          (appThW-coe N2 (suc m) {Pᴿ σ s q} {Pᴼ σ s q'} (E σ s q) {λ Q₀ → T' (q , Q₀)} {λ Q₀ → T (q' , Q₀)} (h₂ q) G₀ Q)
      where
        s₀ : CS N1 (Rτ₁ Γ₀) σ
        s₀ = G.dec (τ ⊙ᵉ σ) s
        q' : DSk N1 Γ₀ A₀ (τ ⊙ᵉ σ) s₀
        q' = D1.ρD₁ Γ₀ A₀ σ s₀ q
        T'₀ : DSk N1 (Rτ₁ Γ₀) (RτD₁ Γ₀ A₀) σ s₀ → Set
        T'₀ q₀ = ΠThW N2 (suc m) (Pᴿ σ s q₀) (λ Q₀ → T' (q₀ , Q₀))
        T₀ : DSk N1 Γ₀ A₀ (τ ⊙ᵉ σ) s₀ → Set
        T₀ q₀ = ΠThW N2 (suc m) (Pᴼ σ s q₀) (λ Q₀ → T (q₀ , Q₀))
        h₂ : (q₀ : DSk N1 (Rτ₁ Γ₀) (RτD₁ Γ₀ A₀) σ s₀) (Q₀ : ΠTh N2 (suc m) (Pᴿ σ s q₀))
           → T' (q₀ , Q₀) ≡ᶠ T (D1.ρD₁ Γ₀ A₀ σ s₀ q₀ ,
                                tab {N2} {suc m} {Pᴼ σ s (D1.ρD₁ Γ₀ A₀ σ s₀ q₀)}
                                    (λ υ → coeᶠ (E σ s q₀ υ) (ix {N2} {suc m} {Pᴿ σ s q₀} Q₀ υ)))
        h₂ q₀ Q₀ = h (q₀ , Q₀) ∙ᶠ apᶠ (λ Z → T (D1.ρD₁ Γ₀ A₀ σ s₀ q₀ , Z)) (tabE σ s q₀ Q₀)
        h₁ : (q₀ : DSk N1 (Rτ₁ Γ₀) (RτD₁ Γ₀ A₀) σ s₀) → T'₀ q₀ ≡ᶠ T₀ (D1.ρD₁ Γ₀ A₀ σ s₀ q₀)
        h₁ q₀ = ΠThW-cong N2 (suc m) {Pᴿ σ s q₀} {Pᴼ σ s (D1.ρD₁ Γ₀ A₀ σ s₀ q₀)} (E σ s q₀)
                          {λ Q₀ → T' (q₀ , Q₀)} {λ Q₀ → T (D1.ρD₁ Γ₀ A₀ σ s₀ q₀ , Q₀)} (h₂ q₀)
        G₀ : T'₀ q
        G₀ = appD N1 (Rτ₁ Γ₀) (RτD₁ Γ₀ A₀) σ s₀ {T'₀} F q
        inner≡ : appD N1 Γ₀ A₀ (τ ⊙ᵉ σ) s₀ {T₀} (coeᶠ (P1.ΠD-Rτ Γ₀ A₀ σ s₀ {T'₀} {T₀} h₁) F) q' ≡ᶠ coeᶠ (h₁ q) G₀
        inner≡ = c-same (P1.appD-Rτ Γ₀ A₀ σ s₀ {T'₀} {T₀} h₁ F q) (c-co (h₁ q) G₀)

  ----------------------------------------------------------------------
  -- Restriction of sections respects Teq.

  rSC₁ : (Γ : CTw N1 d) (A : DTw N1 Γ) {t t' : DSec N1 Γ A} → Teq N1 {Γ = Γ} {A} t t'
       → Teq N1 {Γ = Rτ₁ Γ} {RτD₁ Γ A} (RτS₁ Γ A t) (RτS₁ Γ A t')
  rSC₁ Γ A {t} {t'} h = record {} ,ᵉ (λ σ s x → c-same (c-co _ _) (teqL zero {Γ = Γ} {A} {t} {t'} h (τ ⊙ᵉ σ) s x))

  rSC₂ : (Γ : CTw N2 d) (A : DTw N2 Γ) {t t' : DSec N2 Γ A} → Teq N2 {Γ = Γ} {A} t t'
       → Teq N2 {Γ = Rτ₂ Γ} {RτD₂ Γ A} (RτS₂ Γ A t) (RτS₂ Γ A t')
  rSC₂ Γ A {t} {t'} h = rSC₁ (fstᵉ Γ) (fstᵉ A) {fstᵉ t} {fstᵉ t'} (fstᵉ h) ,ᵉ
    (λ σ s x → c-same (c-∘ (c-co _ _) (RτS₂-lab Γ A t σ s x))
                      (c-∘ (RτS₂-lab Γ A t' σ s x) (teqL N1 {Γ = Γ} {A} {t} {t'} h (τ ⊙ᵉ σ) s x)))

  rSC₃ : (Γ : CTw N3 d) (A : DTw N3 Γ) {t t' : DSec N3 Γ A} → Teq N3 {Γ = Γ} {A} t t'
       → Teq N3 {Γ = Rτ₃ Γ} {RτD₃ Γ A} (RτS₃ Γ A t) (RτS₃ Γ A t')
  rSC₃ Γ A {t} {t'} h = rSC₂ (fstᵉ Γ) (fstᵉ A) {fstᵉ t} {fstᵉ t'} (fstᵉ h) ,ᵉ
    (λ σ s x → c-same (c-∘ (c-co _ _) (RτS₃-lab Γ A t σ s x))
                      (c-∘ (RτS₃-lab Γ A t' σ s x) (teqL N2 {Γ = Γ} {A} {t} {t'} h (τ ⊙ᵉ σ) s x)))
