{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- Restriction of boundaries to a face commutes with substitution, for
-- boundaries that include triangles.
--
-- Step28 and Step29 compare points at level 3 and so need this, which is the
-- equation inside Step21 one level up.
--
-- FaceRestriction.Step21's rrx₃ f B : Cv (Rτ₃ Δ) (RτD₃ (B [f])) ((RτD₃ B)
-- [Rτm₃ f]) has P₂ as its label component: the level-2 boundaries φ ∘ ρD₂
-- and ρD₂ ∘ φ ∘ cvS agree.  The lifting clause (FaceRestriction.Step28)
-- compares skeleta at level 3, so it needs the same equation one level up:
--
--   P₃ f B σ s q : φ f B (τ ⊙ σ) s (ρD₃ q)
--                  ≡ᶠ ρD₃ (φ (Rτm₃ f) (RτD₃ B) σ s (cvS rrx₃ σ s q))
--
-- in DSk 3, exactly as P₂: pairᶠ of the lower part (first₃: P₂ under the
-- coercion along mS-dec, natCoe moving ρD₂ past it), then coe-tab / tab-cong
-- with one c-same per triangle label: both sides are coercions of the one
-- label of q (φL-c, cvL-c, ix-tab, and FaceRestriction.Step03's D3.hY-c).
------------------------------------------------------------------------

module Cayley.Comparison.Model.FaceRestriction.Step27 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; suc ; Thᵉ ; _⊙ᵉ_ ; ⊙ᵉ-assoc ; _≡ᶠ_ ; symᶠ ; apᶠ ; coeᶠ ; ΠTh ; ix ; tab ; ix-tab ; tab-cong)
open import Cayley.Comparison.Model.OuterTransport using (_∙ᶠ_)
open import Cayley.Comparison.Model.OuterSigma using (fstᵉ ; sndᵉ)
open import Cayley.Comparison.Model.OuterPairs using (pairᶠ ; coe-tab)
open import Cayley.Comparison.Model.Contexts using (CTw ; CS ; DTw ; DSk ; module LvlR ; natCoe)
open import Cayley.Comparison.Model.Reindexing using (CMap ; rx ; φ ; φ-nat ; module RxStep ; module LvlM ; CoeOf ; c-co ; c-∘ ; c-eq ; c-same)
open import Cayley.Comparison.Model.Conversions.Base using (Cv ; cvS ; cvS-nat ; module CvStep)
open import Cayley.Comparison.Model.FaceRestriction.Restriction using (module Restr)
open import Cayley.Comparison.Model.FaceRestriction.Step03 using (N2 ; N3 ; module RI)
open import Cayley.Comparison.Model.FaceRestriction.Step21 using (module RX3)

module RU0 {d d' : ℕᵉ} (τ : Thᵉ (suc d') (suc d)) where
  open Restr τ
  open RI τ

  module _ {Δ Γ : CTw N3 d} (f : CMap N3 Δ Γ) (B : DTw N3 Γ) where
    private
      Δ₀ = fstᵉ Δ
      Γ₀ = fstᵉ Γ
      f₀ = fstᵉ f
      B₀ = fstᵉ B
      R₃ = rx N3 f B
      R₂ = rx N2 f₀ B₀
      e₃ = RX3.rrx₃ τ {Δ} {Γ} f B
      e₂ = fstᵉ e₃
      module RS = RxStep N2 {d} (rx N2 {d}) (φ N2 {d}) (φ-nat N2 {d}) {Δ} {Γ} f B
      module RSᴿ = RxStep N2 {d'} (rx N2 {d'}) (φ N2 {d'}) (φ-nat N2 {d'}) {Rτ₃ Δ} {Rτ₃ Γ} (Rτm₃ f) (RτD₃ Γ B)
      module CS = CvStep N2 {d'} (Cv N2 {d'}) (λ {Γ'} {A'} {B'} → cvS N2 {d'} {Γ'} {A'} {B'})
                         (λ {Γ'} {A'} {B'} → cvS-nat N2 {d'} {Γ'} {A'} {B'}) {Γ = Rτ₃ Δ} (RτD₃ Δ R₃)
                         (rx N3 (Rτm₃ f) (RτD₃ Γ B)) e₂ (sndᵉ e₃)
      cv₂ = cvS N2 {d'} {Rτ₂ Δ₀} {RτD₂ Δ₀ R₂} {rx N2 (Rτm₂ f₀) (RτD₂ Γ₀ B₀)} e₂
      module LΔ = LvlR (sndᵉ Δ)
      module LΓ = LvlR (sndᵉ Γ)
      module M = LvlM (sndᵉ f)

    first₃ : {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d')) (s : CS N3 (Rτ₃ Δ) σ)
             (q₂ : DSk N2 (Rτ₂ Δ₀) (RτD₂ Δ₀ R₂) σ (LΔ.dec (τ ⊙ᵉ σ) s))
           → RS.φ₁ (τ ⊙ᵉ σ) s (D2.ρD₂ Δ₀ R₂ σ (LΔ.dec (τ ⊙ᵉ σ) s) q₂)
             ≡ᶠ D2.ρD₂ Γ₀ B₀ σ (LΓ.dec (τ ⊙ᵉ σ) (M.mS (τ ⊙ᵉ σ) s)) (RSᴿ.φ₁ σ s (cv₂ σ (LΔ.dec (τ ⊙ᵉ σ) s) q₂))
    first₃ σ s q₂ =
      apᶠ (coeᶠ (apᶠ (DSk N2 Γ₀ B₀ (τ ⊙ᵉ σ)) (symᶠ Md))) (RX3.P₂ τ {Δ} {Γ} f B σ c q₂)
      ∙ᶠ symᶠ (natCoe (DSk N2 (Rτ₂ Γ₀) (RτD₂ Γ₀ B₀) σ) (DSk N2 Γ₀ B₀ (τ ⊙ᵉ σ)) (D2.ρD₂ Γ₀ B₀ σ) (symᶠ Md)
                      (φ N2 (Rτm₂ f₀) (RτD₂ Γ₀ B₀) σ c (cv₂ σ c q₂)))
      where
        c = LΔ.dec (τ ⊙ᵉ σ) s
        Md = M.mS-dec (τ ⊙ᵉ σ) s

    P₃ : {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d')) (s : CS N3 (Rτ₃ Δ) σ) (q : DSk N3 (Rτ₃ Δ) (RτD₃ Δ R₃) σ s)
       → φ N3 {d} {Δ} {Γ} f B (τ ⊙ᵉ σ) s (D3.ρD₃ Δ R₃ σ s q)
         ≡ᶠ D3.ρD₃ Γ B σ (M.mS (τ ⊙ᵉ σ) s)
              (φ N3 {d'} {Rτ₃ Δ} {Rτ₃ Γ} (Rτm₃ f) (RτD₃ Γ B) σ s
                 (cvS N3 {d'} {Rτ₃ Δ} {RτD₃ Δ R₃} {rx N3 (Rτm₃ f) (RτD₃ Γ B)} e₃ σ s q))
    P₃ {m} σ s (q₂ , Q) =
      pairᶠ {B = λ r → ΠTh N3 (suc m) (RS.GΓ (τ ⊙ᵉ σ) s' r)} first
            (coe-tab (RS.GΓ (τ ⊙ᵉ σ) s') first lhs
             ∙ᶠ tab-cong {N3} {suc m} {RS.GΓ (τ ⊙ᵉ σ) s' r₁}
                         (λ υ → coeᶠ (apᶠ (λ r → RS.GΓ (τ ⊙ᵉ σ) s' r υ) first) (lhs υ)) rhs
                         (λ υ → c-same (C₁ υ) (C₂ υ)))
      where
        s' = M.mS (τ ⊙ᵉ σ) s
        c = LΔ.dec (τ ⊙ᵉ σ) s
        a = D2.ρD₂ Δ₀ R₂ σ c q₂
        q₂' = cv₂ σ c q₂
        a' = RSᴿ.φ₁ σ s q₂'
        r₁ = D2.ρD₂ Γ₀ B₀ σ (LΓ.dec (τ ⊙ᵉ σ) s') a'
        first : RS.φ₁ (τ ⊙ᵉ σ) s a ≡ᶠ r₁
        first = first₃ σ s q₂
        w : (υ : Thᵉ N3 (suc m)) → CS.FA' σ s q₂ υ
        w υ = ix {N3} {suc m} {CS.FA' σ s q₂} Q υ
        -- the left-hand side's triangle labels
        hYs : (υ : Thᵉ N3 (suc m)) → RS.QF (τ ⊙ᵉ σ) s a υ
        hYs υ = D3.hY Δ R₃ (⊙ᵉ-assoc τ σ υ) (LΔ.lab (τ ⊙ᵉ σ) s υ) _ (N2.ρD₂-nat Δ₀ R₂ σ υ c q₂) (w υ)
        lhs : (υ : Thᵉ N3 (suc m)) → RS.GΓ (τ ⊙ᵉ σ) s' (RS.φ₁ (τ ⊙ᵉ σ) s a) υ
        lhs υ = RS.φL (τ ⊙ᵉ σ) s a υ (ix {N3} {suc m} {RS.QF (τ ⊙ᵉ σ) s a} (tab {N3} {suc m} {RS.QF (τ ⊙ᵉ σ) s a} hYs) υ)
        -- the right-hand side's triangle labels
        cvLs : (υ : Thᵉ N3 (suc m)) → CS.FB' σ s q₂' υ
        cvLs υ = CS.cvL σ s q₂ υ (w υ)
        Q₂ = tab {N3} {suc m} {CS.FB' σ s q₂'} cvLs
        φLs : (υ : Thᵉ N3 (suc m)) → RSᴿ.GΓ σ s' a' υ
        φLs υ = RSᴿ.φL σ s q₂' υ (ix {N3} {suc m} {RSᴿ.QF σ s q₂'} Q₂ υ)
        rhs : (υ : Thᵉ N3 (suc m)) → RS.GΓ (τ ⊙ᵉ σ) s' r₁ υ
        rhs υ = D3.hY Γ B (⊙ᵉ-assoc τ σ υ) (LΓ.lab (τ ⊙ᵉ σ) s' υ) _ (N2.ρD₂-nat Γ₀ B₀ σ υ (LΓ.dec (τ ⊙ᵉ σ) s') a')
                      (ix {N3} {suc m} {RSᴿ.GΓ σ s' a'} (tab {N3} {suc m} {RSᴿ.GΓ σ s' a'} φLs) υ)
        C₁ : (υ : Thᵉ N3 (suc m)) → CoeOf (coeᶠ (apᶠ (λ r → RS.GΓ (τ ⊙ᵉ σ) s' r υ) first) (lhs υ)) (w υ)
        C₁ υ =
          c-∘ (c-co (apᶠ (λ r → RS.GΓ (τ ⊙ᵉ σ) s' r υ) first) (lhs υ))
              (c-∘ (RS.φL-c (τ ⊙ᵉ σ) s a υ (ix {N3} {suc m} {RS.QF (τ ⊙ᵉ σ) s a} (tab {N3} {suc m} {RS.QF (τ ⊙ᵉ σ) s a} hYs) υ))
                   (c-eq (ix-tab {N3} {suc m} {RS.QF (τ ⊙ᵉ σ) s a} hYs υ)
                         (D3.hY-c Δ R₃ (⊙ᵉ-assoc τ σ υ) (LΔ.lab (τ ⊙ᵉ σ) s υ) _ (N2.ρD₂-nat Δ₀ R₂ σ υ c q₂) (w υ))))
        C₂ : (υ : Thᵉ N3 (suc m)) → CoeOf (rhs υ) (w υ)
        C₂ υ =
          c-∘ (D3.hY-c Γ B (⊙ᵉ-assoc τ σ υ) (LΓ.lab (τ ⊙ᵉ σ) s' υ) _ (N2.ρD₂-nat Γ₀ B₀ σ υ (LΓ.dec (τ ⊙ᵉ σ) s') a')
                       (ix {N3} {suc m} {RSᴿ.GΓ σ s' a'} (tab {N3} {suc m} {RSᴿ.GΓ σ s' a'} φLs) υ))
              (c-eq (ix-tab {N3} {suc m} {RSᴿ.GΓ σ s' a'} φLs υ)
                    (c-∘ (RSᴿ.φL-c σ s q₂' υ (ix {N3} {suc m} {RSᴿ.QF σ s q₂'} Q₂ υ))
                         (c-eq (ix-tab {N3} {suc m} {CS.FB' σ s q₂'} cvLs υ)
                               (CS.cvL-c σ s q₂ υ (w υ)))))
