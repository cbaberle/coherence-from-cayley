{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- Restriction of a type to a face commutes with substitution into the type,
-- triangles included.
--
-- For a face τ, a map f : Δ → Γ, and a type B over Γ:
--
--   rrx₃ f B : Cv (Rτ₃ Δ) (RτD₃ (B [f])) ((RτD₃ B) [Rτm₃ f])
--
-- Levels 0 and 1 are FaceRestriction.Step20's rrx₂.  Level 2 is P₂, an outer
-- equality of boundaries in DSk 2 (the boundary φ after ρD₂ against
-- ρD₂ after φ and cvS), proved as CvStep.cvNS is: pairᶠ of the lower part
-- (first₂: FaceRestriction.Step20.P under the coercion along mS-dec, with
-- natCoe moving ρD₁ past that coercion), then coe-tab / tab-cong with one
-- c-same per edge label: both sides are coercions of the one label of q
-- (φL-c, cvL-c, ix-tab, and hY₂-c, which says that
-- FaceRestriction.Restriction's D2.hY, the transport along ⊙ᵉ-assoc and
-- ρD₁-nat, is a coercion).
--
-- Two checking notes.  CvStep at k = 1 is instantiated with explicit
-- implicit lambdas for cvS and cvS-nat, and cvS N1 is given its
-- implicits (cv₁): Cv N1 Γ A B reduces and mentions only CL of Γ, so
-- inferred implicits leave Γ's lab and lab-res unsolved.  And
-- --lossy-unification is needed: without it the comparison of P₂'s
-- stated boundaries with the restated ones (where-abbreviations, module
-- copies) unfolds φ N2 and dres N1 and does not finish in 100 s; with
-- it the module checks in about a second.
------------------------------------------------------------------------

module Cayley.Comparison.Model.FaceRestriction.Step21 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; _≡ᵉ_ ; reflᵉ ; Thᵉ ; _⊙ᵉ_ ; ⊙ᵉ-assoc ; _≡ᶠ_ ; reflᶠ ; symᶠ ;
                               apᶠ ; coeᶠ ; ΠTh ; ix ; tab ; ix-tab ; tab-cong)
open import Cayley.Comparison.Model.OuterTransport using (trᵉ ; trF ; _∙ᶠ_)
open import Cayley.Comparison.Model.OuterSigma using (_,ᵉ_ ; fstᵉ ; sndᵉ)
open import Cayley.Comparison.Model.OuterPairs using (pairᶠ ; coe-tab)
open import Cayley.Comparison.Model.Contexts using (CTw ; CS ; DTw ; DSk ; module LvlR ; natCoe)
open import Cayley.Comparison.Model.Reindexing using (CMap ; rx ; φ ; φ-nat ; module RxStep ; module LvlM ; CoeOf ; cmk ; c-co ; c-∘ ; c-eq ; c-same)
open import Cayley.Comparison.Model.Conversions.Base using (Cv ; cvS ; cvS-nat ; module CvStep)
open import Cayley.Comparison.Model.FaceRestriction.Restriction using (module Restr)
open import Cayley.Comparison.Model.FaceRestriction.Step20 using (module RX)

private
  N1 N2 N3 : ℕᵉ
  N1 = suc zero
  N2 = suc N1
  N3 = suc N2

module RX3 {d d' : ℕᵉ} (τ : Thᵉ (suc d') (suc d)) where
  open Restr τ

  -- FL3R's D2.hY is a coercion.
  hY₂-c : (Γ : CTw N2 d) (Y : DTw N2 Γ) {i j : Thᵉ N2 (suc d)} (a : i ≡ᵉ j) {x : CS N1 (fstᵉ Γ) i}
          (l : LvlR.CL (sndᵉ Γ) i x) {q₂ : DSk N1 (fstᵉ Γ) (fstᵉ Y) i x}
          (q₁ : DSk N1 (fstᵉ Γ) (fstᵉ Y) j (trᵉ (λ i → CS N1 (fstᵉ Γ) i) a x))
          (p : trF {S = λ i → CS N1 (fstᵉ Γ) i} (λ i c → DSk N1 (fstᵉ Γ) (fstᵉ Y) i c) a reflᶠ q₂ ≡ᶠ q₁)
          (z : sndᵉ Y j (trᵉ (λ i → CS N1 (fstᵉ Γ) i) a x) (Ls.hLB (sndᵉ Γ) a l) q₁)
        → CoeOf (D2.hY Γ Y a l q₁ p z) z
  hY₂-c Γ Y reflᵉ l q₁ reflᶠ z = cmk reflᶠ reflᶠ

  module _ {Δ Γ : CTw N3 d} (f : CMap N3 Δ Γ) (B : DTw N3 Γ) where
    private
      Δ₀ = fstᵉ Δ
      Γ₀ = fstᵉ Γ
      f₀ = fstᵉ f
      B₀ = fstᵉ B
      Δ₀₀ = fstᵉ Δ₀
      Γ₀₀ = fstᵉ Γ₀
      f₀₀ = fstᵉ f₀
      B₀₀ = fstᵉ B₀
      R₂ = rx N2 f₀ B₀
      R₁ = rx N1 f₀₀ B₀₀
      e₂ = RX.rrx₂ τ {Δ₀} {Γ₀} f₀ B₀
      module RS = RxStep N1 {d} (rx N1 {d}) (φ N1 {d}) (φ-nat N1 {d}) {Δ₀} {Γ₀} f₀ B₀
      module RSᴿ = RxStep N1 {d'} (rx N1 {d'}) (φ N1 {d'}) (φ-nat N1 {d'}) {Rτ₂ Δ₀} {Rτ₂ Γ₀} (Rτm₂ f₀) (RτD₂ Γ₀ B₀)
      module CS = CvStep N1 {d'} (Cv N1 {d'}) (λ {Γ'} {A'} {B'} → cvS N1 {d'} {Γ'} {A'} {B'})
                         (λ {Γ'} {A'} {B'} → cvS-nat N1 {d'} {Γ'} {A'} {B'}) {Γ = Rτ₂ Δ₀} (RτD₂ Δ₀ R₂)
                         (rx N2 (Rτm₂ f₀) (RτD₂ Γ₀ B₀)) (fstᵉ e₂) (sndᵉ e₂)
      cv₁ = cvS N1 {d'} {Rτ₁ Δ₀₀} {RτD₁ Δ₀₀ R₁} {rx N1 (Rτm₁ f₀₀) (RτD₁ Γ₀₀ B₀₀)} (fstᵉ e₂)
      module LΔ = LvlR (sndᵉ Δ₀)
      module LΓ = LvlR (sndᵉ Γ₀)
      module M = LvlM (sndᵉ f₀)

    first₂ : {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d')) (s : CS N2 (Rτ₂ Δ₀) σ)
             (q₁ : DSk N1 (Rτ₁ Δ₀₀) (RτD₁ Δ₀₀ R₁) σ (LΔ.dec (τ ⊙ᵉ σ) s))
           → RS.φ₁ (τ ⊙ᵉ σ) s (D1.ρD₁ Δ₀₀ R₁ σ (LΔ.dec (τ ⊙ᵉ σ) s) q₁)
             ≡ᶠ D1.ρD₁ Γ₀₀ B₀₀ σ (LΓ.dec (τ ⊙ᵉ σ) (M.mS (τ ⊙ᵉ σ) s)) (RSᴿ.φ₁ σ s (cv₁ σ (LΔ.dec (τ ⊙ᵉ σ) s) q₁))
    first₂ σ s q₁ =
      apᶠ (coeᶠ (apᶠ (DSk N1 Γ₀₀ B₀₀ (τ ⊙ᵉ σ)) (symᶠ Md))) (RX.P τ {Δ₀} {Γ₀} f₀ B₀ σ c q₁)
      ∙ᶠ symᶠ (natCoe (DSk N1 (Rτ₁ Γ₀₀) (RτD₁ Γ₀₀ B₀₀) σ) (DSk N1 Γ₀₀ B₀₀ (τ ⊙ᵉ σ)) (D1.ρD₁ Γ₀₀ B₀₀ σ) (symᶠ Md)
                      (φ N1 (Rτm₁ f₀₀) (RτD₁ Γ₀₀ B₀₀) σ c (cv₁ σ c q₁)))
      where
        c = LΔ.dec (τ ⊙ᵉ σ) s
        Md = M.mS-dec (τ ⊙ᵉ σ) s

    P₂ : {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d')) (s : CS N2 (Rτ₂ Δ₀) σ) (q : DSk N2 (Rτ₂ Δ₀) (RτD₂ Δ₀ R₂) σ s)
       → φ N2 {d} {Δ₀} {Γ₀} f₀ B₀ (τ ⊙ᵉ σ) s (D2.ρD₂ Δ₀ R₂ σ s q)
         ≡ᶠ D2.ρD₂ Γ₀ B₀ σ (M.mS (τ ⊙ᵉ σ) s)
              (φ N2 {d'} {Rτ₂ Δ₀} {Rτ₂ Γ₀} (Rτm₂ f₀) (RτD₂ Γ₀ B₀) σ s
                 (cvS N2 {d'} {Rτ₂ Δ₀} {RτD₂ Δ₀ R₂} {rx N2 (Rτm₂ f₀) (RτD₂ Γ₀ B₀)} e₂ σ s q))
    P₂ {m} σ s (q₁ , Q) =
      pairᶠ {B = λ r → ΠTh N2 (suc m) (RS.GΓ (τ ⊙ᵉ σ) s' r)} first
            (coe-tab (RS.GΓ (τ ⊙ᵉ σ) s') first lhs
             ∙ᶠ tab-cong {N2} {suc m} {RS.GΓ (τ ⊙ᵉ σ) s' r₁}
                         (λ υ → coeᶠ (apᶠ (λ r → RS.GΓ (τ ⊙ᵉ σ) s' r υ) first) (lhs υ)) rhs
                         (λ υ → c-same (C₁ υ) (C₂ υ)))
      where
        s' = M.mS (τ ⊙ᵉ σ) s
        c = LΔ.dec (τ ⊙ᵉ σ) s
        Md = M.mS-dec (τ ⊙ᵉ σ) s
        a = D1.ρD₁ Δ₀₀ R₁ σ c q₁
        q₁' = cv₁ σ c q₁
        a' = RSᴿ.φ₁ σ s q₁'
        r₁ = D1.ρD₁ Γ₀₀ B₀₀ σ (LΓ.dec (τ ⊙ᵉ σ) s') a'
        first : RS.φ₁ (τ ⊙ᵉ σ) s a ≡ᶠ r₁
        first = first₂ σ s q₁
        w : (υ : Thᵉ N2 (suc m)) → CS.FA' σ s q₁ υ
        w υ = ix {N2} {suc m} {CS.FA' σ s q₁} Q υ
        -- the left-hand side's edge labels
        hYs : (υ : Thᵉ N2 (suc m)) → RS.QF (τ ⊙ᵉ σ) s a υ
        hYs υ = D2.hY Δ₀ R₂ (⊙ᵉ-assoc τ σ υ) (LΔ.lab (τ ⊙ᵉ σ) s υ) _ (D1.ρD₁-nat Δ₀₀ R₁ σ υ c q₁) (w υ)
        lhs : (υ : Thᵉ N2 (suc m)) → RS.GΓ (τ ⊙ᵉ σ) s' (RS.φ₁ (τ ⊙ᵉ σ) s a) υ
        lhs υ = RS.φL (τ ⊙ᵉ σ) s a υ (ix {N2} {suc m} {RS.QF (τ ⊙ᵉ σ) s a} (tab {N2} {suc m} {RS.QF (τ ⊙ᵉ σ) s a} hYs) υ)
        -- the right-hand side's edge labels
        cvLs : (υ : Thᵉ N2 (suc m)) → CS.FB' σ s q₁' υ
        cvLs υ = CS.cvL σ s q₁ υ (w υ)
        Q₂ = tab {N2} {suc m} {CS.FB' σ s q₁'} cvLs
        φLs : (υ : Thᵉ N2 (suc m)) → RSᴿ.GΓ σ s' a' υ
        φLs υ = RSᴿ.φL σ s q₁' υ (ix {N2} {suc m} {RSᴿ.QF σ s q₁'} Q₂ υ)
        rhs : (υ : Thᵉ N2 (suc m)) → RS.GΓ (τ ⊙ᵉ σ) s' r₁ υ
        rhs υ = D2.hY Γ₀ B₀ (⊙ᵉ-assoc τ σ υ) (LΓ.lab (τ ⊙ᵉ σ) s' υ) _ (D1.ρD₁-nat Γ₀₀ B₀₀ σ υ (LΓ.dec (τ ⊙ᵉ σ) s') a')
                      (ix {N2} {suc m} {RSᴿ.GΓ σ s' a'} (tab {N2} {suc m} {RSᴿ.GΓ σ s' a'} φLs) υ)
        C₁ : (υ : Thᵉ N2 (suc m)) → CoeOf (coeᶠ (apᶠ (λ r → RS.GΓ (τ ⊙ᵉ σ) s' r υ) first) (lhs υ)) (w υ)
        C₁ υ =
          c-∘ (c-co (apᶠ (λ r → RS.GΓ (τ ⊙ᵉ σ) s' r υ) first) (lhs υ))
              (c-∘ (RS.φL-c (τ ⊙ᵉ σ) s a υ (ix {N2} {suc m} {RS.QF (τ ⊙ᵉ σ) s a} (tab {N2} {suc m} {RS.QF (τ ⊙ᵉ σ) s a} hYs) υ))
                   (c-eq (ix-tab {N2} {suc m} {RS.QF (τ ⊙ᵉ σ) s a} hYs υ)
                         (hY₂-c Δ₀ R₂ (⊙ᵉ-assoc τ σ υ) (LΔ.lab (τ ⊙ᵉ σ) s υ) _ (D1.ρD₁-nat Δ₀₀ R₁ σ υ c q₁) (w υ))))
        C₂ : (υ : Thᵉ N2 (suc m)) → CoeOf (rhs υ) (w υ)
        C₂ υ =
          c-∘ (hY₂-c Γ₀ B₀ (⊙ᵉ-assoc τ σ υ) (LΓ.lab (τ ⊙ᵉ σ) s' υ) _ (D1.ρD₁-nat Γ₀₀ B₀₀ σ υ (LΓ.dec (τ ⊙ᵉ σ) s') a')
                     (ix {N2} {suc m} {RSᴿ.GΓ σ s' a'} (tab {N2} {suc m} {RSᴿ.GΓ σ s' a'} φLs) υ))
              (c-eq (ix-tab {N2} {suc m} {RSᴿ.GΓ σ s' a'} φLs υ)
                    (c-∘ (RSᴿ.φL-c σ s q₁' υ (ix {N2} {suc m} {RSᴿ.QF σ s q₁'} Q₂ υ))
                         (c-eq (ix-tab {N2} {suc m} {CS.FB' σ s q₁'} cvLs υ)
                               (CS.cvL-c σ s q₁ υ (w υ)))))

    rrx₃ : Cv N3 (Rτ₃ Δ) (RτD₃ Δ (rx N3 f B)) (rx N3 (Rτm₃ f) (RτD₃ Γ B))
    rrx₃ = e₂ ,ᵉ (λ σ s x q → apᶠ (sndᵉ B (τ ⊙ᵉ σ) (M.mS (τ ⊙ᵉ σ) s) (LvlM.mL (sndᵉ f) (τ ⊙ᵉ σ) s x)) (P₂ σ s q))
