{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- Restriction of a type to a face commutes with substitution into the type,
-- at vertices and edges.
--
-- The two types are not equal on the nose; they are related by the model's
-- conversion Cv, which its type formers and substitution respect.  For a
-- face τ, a map f : Δ → Γ, and a type B over Γ:
--
--   rrx₂ f B : Cv (Rτ₂ Δ) (RτD₂ (B [f])) ((RτD₂ B) [Rτm₂ f])
--
-- Level 0 by reflᶠ.  Level 1: the two boundary values (φ after ρD₁, ρD₁
-- after φ and cvS) are pairs whose vertex labels are coercions of one
-- label (RxStep.φL-c, CvStep.cvL-c, D1.hY-c), compared by c-same.
------------------------------------------------------------------------

module Cayley.Comparison.Model.FaceRestriction.Step20 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; Thᵉ ; _⊙ᵉ_ ; ⊙ᵉ-assoc ; _≡ᶠ_ ; reflᶠ ; apᶠ ; ix ; tab ; ix-tab ; tab-cong)
open import Cayley.Comparison.Model.OuterSigma using (ttᵉ ; _,ᵉ_ ; fstᵉ ; sndᵉ)
open import Cayley.Comparison.Model.Contexts using (CTw ; CS ; DTw ; DSk ; module LvlR)
open import Cayley.Comparison.Model.Reindexing using (CMap ; rx ; φ ; φ-nat ; module RxStep ; module LvlM ; c-∘ ; c-eq ; c-same)
open import Cayley.Comparison.Model.Conversions.Base using (Cv ; cvS ; cvS-nat ; module CvStep)
open import Cayley.Comparison.Model.FaceRestriction.Restriction using (module Restr)

module RX {d d' : ℕᵉ} (τ : Thᵉ (suc d') (suc d)) where
  open Restr τ

  module _ {Δ Γ : CTw (suc (suc zero)) d} (f : CMap (suc (suc zero)) Δ Γ) (B : DTw (suc (suc zero)) Γ) where
    private
      Δ₀ = fstᵉ Δ
      Γ₀ = fstᵉ Γ
      f₀ = fstᵉ f
      B₀ = fstᵉ B
      R₁ = rx (suc zero) f₀ B₀
      module RS = RxStep zero {d} (rx zero {d}) (φ zero {d}) (φ-nat zero {d}) {Δ₀} {Γ₀} f₀ B₀
      module RSᴿ = RxStep zero {d'} (rx zero {d'}) (φ zero {d'}) (φ-nat zero {d'}) {Rτ₁ Δ₀} {Rτ₁ Γ₀} (Rτm₁ f₀) (RτD₁ Γ₀ B₀)
      module CS = CvStep zero {d'} (Cv zero {d'}) (cvS zero {d'}) (cvS-nat zero {d'}) {Γ = Rτ₁ Δ₀} (RτD₁ Δ₀ R₁)
                         (rx (suc zero) (Rτm₁ f₀) (RτD₁ Γ₀ B₀)) ttᵉ (λ σ s x q → reflᶠ)
      module LΔ = LvlR (sndᵉ Δ₀)
      module LΓ = LvlR (sndᵉ Γ₀)

    e₀ : Cv (suc zero) (Rτ₁ Δ₀) (RτD₁ Δ₀ R₁) (rx (suc zero) (Rτm₁ f₀) (RτD₁ Γ₀ B₀))
    e₀ = ttᵉ ,ᵉ (λ σ s x q → reflᶠ)

    P : {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d')) (s : CS (suc zero) (Rτ₁ Δ₀) σ) (q : DSk (suc zero) (Rτ₁ Δ₀) (RτD₁ Δ₀ R₁) σ s)
      → φ (suc zero) {d} {Δ₀} {Γ₀} f₀ B₀ (τ ⊙ᵉ σ) s (D1.ρD₁ Δ₀ R₁ σ s q)
        ≡ᶠ D1.ρD₁ Γ₀ B₀ σ (LvlM.mS (sndᵉ f₀) (τ ⊙ᵉ σ) s)
             (φ (suc zero) {d'} {Rτ₁ Δ₀} {Rτ₁ Γ₀} (Rτm₁ f₀) (RτD₁ Γ₀ B₀) σ s
                (cvS (suc zero) {d'} {Rτ₁ Δ₀} {RτD₁ Δ₀ R₁} {rx (suc zero) (Rτm₁ f₀) (RτD₁ Γ₀ B₀)} e₀ σ s q))
    P {m} σ s (q₀ , Q) =
      apᶠ (λ t → (tt , t)) (tab-cong {suc zero} {suc m} {RS.GΓ (τ ⊙ᵉ σ) s' tt} lhs rhs (λ υ → c-same (C₁ υ) (C₂ υ)))
      where
        s' = LvlM.mS (sndᵉ f₀) (τ ⊙ᵉ σ) s
        Fᴿ : Thᵉ (suc zero) (suc m) → Set
        Fᴿ = CS.FA' σ s q₀
        hYs : (υ' : Thᵉ (suc zero) (suc m)) → RS.QF (τ ⊙ᵉ σ) s tt υ'
        hYs υ' = D1.hY Δ₀ R₁ (⊙ᵉ-assoc τ σ υ') (LΔ.lab (τ ⊙ᵉ σ) s υ') (ix {suc zero} {suc m} {Fᴿ} Q υ')
        cvLs : (υ' : Thᵉ (suc zero) (suc m)) → CS.FB' σ s tt υ'
        cvLs υ' = CS.cvL σ s q₀ υ' (ix {suc zero} {suc m} {Fᴿ} Q υ')
        Q₂ = tab {suc zero} {suc m} {CS.FB' σ s tt} cvLs
        φLs : (υ' : Thᵉ (suc zero) (suc m)) → RSᴿ.GΓ σ s' tt υ'
        φLs υ' = RSᴿ.φL σ s tt υ' (ix {suc zero} {suc m} {RSᴿ.QF σ s tt} Q₂ υ')
        lhs : (υ : Thᵉ (suc zero) (suc m)) → RS.GΓ (τ ⊙ᵉ σ) s' tt υ
        lhs υ = RS.φL (τ ⊙ᵉ σ) s tt υ (ix {suc zero} {suc m} {RS.QF (τ ⊙ᵉ σ) s tt} (tab {suc zero} {suc m} {RS.QF (τ ⊙ᵉ σ) s tt} hYs) υ)
        rhs : (υ : Thᵉ (suc zero) (suc m)) → RS.GΓ (τ ⊙ᵉ σ) s' tt υ
        rhs υ = D1.hY Γ₀ B₀ (⊙ᵉ-assoc τ σ υ) (LΓ.lab (τ ⊙ᵉ σ) s' υ)
                      (ix {suc zero} {suc m} {RSᴿ.GΓ σ s' tt} (tab {suc zero} {suc m} {RSᴿ.GΓ σ s' tt} φLs) υ)
        C₁ = λ (υ : Thᵉ (suc zero) (suc m)) →
          c-∘ (RS.φL-c (τ ⊙ᵉ σ) s tt υ (ix {suc zero} {suc m} {RS.QF (τ ⊙ᵉ σ) s tt} (tab {suc zero} {suc m} {RS.QF (τ ⊙ᵉ σ) s tt} hYs) υ))
              (c-eq (ix-tab {suc zero} {suc m} {RS.QF (τ ⊙ᵉ σ) s tt} hYs υ)
                    (D1.hY-c Δ₀ R₁ (⊙ᵉ-assoc τ σ υ) (LΔ.lab (τ ⊙ᵉ σ) s υ) (ix {suc zero} {suc m} {Fᴿ} Q υ)))
        C₂ = λ (υ : Thᵉ (suc zero) (suc m)) →
          c-∘ (D1.hY-c Γ₀ B₀ (⊙ᵉ-assoc τ σ υ) (LΓ.lab (τ ⊙ᵉ σ) s' υ)
                       (ix {suc zero} {suc m} {RSᴿ.GΓ σ s' tt} (tab {suc zero} {suc m} {RSᴿ.GΓ σ s' tt} φLs) υ))
              (c-eq (ix-tab {suc zero} {suc m} {RSᴿ.GΓ σ s' tt} φLs υ)
                    (c-∘ (RSᴿ.φL-c σ s tt υ (ix {suc zero} {suc m} {RSᴿ.QF σ s tt} Q₂ υ))
                         (c-eq (ix-tab {suc zero} {suc m} {CS.FB' σ s tt} cvLs υ)
                               (CS.cvL-c σ s q₀ υ (ix {suc zero} {suc m} {Fᴿ} Q υ)))))

    rrx₂ : Cv (suc (suc zero)) (Rτ₂ Δ) (RτD₂ Δ (rx (suc (suc zero)) f B)) (rx (suc (suc zero)) (Rτm₂ f) (RτD₂ Γ B))
    rrx₂ = e₀ ,ᵉ (λ σ s x q → apᶠ (sndᵉ B (τ ⊙ᵉ σ) (LvlM.mS (sndᵉ f₀) (τ ⊙ᵉ σ) s) (LvlM.mL (sndᵉ f) (τ ⊙ᵉ σ) s x)) (P σ s q))
