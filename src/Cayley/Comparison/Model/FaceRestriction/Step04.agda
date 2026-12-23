{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- Restriction to a face commutes with products of contexts, with the empty
-- context, and with the maps into them.
--
-- All the equalities of maps are the model's ≈s.
--
--   ι×ₖ Γ₁ Γ₂     CMap (Rτ Γ₁ × Rτ Γ₂) (Rτ (Γ₁ × Γ₂)): both skeleta are
--                 pairs over CS (τ ⊙ᵉ σ), the label families are the same
--                 product, so the map is the identity on skeleta and labels.
--                 mS-res: a transport of a pair is the pair of transports
--                 (trᵉ-×); mS-dec by reflᶠ; mL-lab by one c-same (both sides
--                 are coercions of the pair of the components' labels:
--                 hLB-c, hLB0-c, c-×);
--   rprₖ f g      ι× ∘ ⟨Rτm f , Rτm g⟩ ≈s Rτm ⟨f , g⟩   (reflᶠ);
--   ιεₖ, ιε⁻¹ₖ    CMap ε (Rτ ε) and back: every skeleton and label of
--                 ε is ⊤, so everything is reflᶠ by η;
--   ιε∘ₖ, ιε∘'ₖ   the round trips;
--   rm!ₖ Γ        ιε ∘ !m (Rτ Γ) ≈s Rτm (!m Γ)            (reflᶠ).
--
-- Rτ (Γ₁ × Γ₂) and Rτ Γ₁ × Rτ Γ₂ are not judgmentally equal over an
-- abstract face σ: the restriction of a pair moves the pair along
-- ⊙ᵉ-assoc τ σ υ, the product of restrictions moves each component.
-- Likewise Rτ ε and ε differ in their coherence fields.
------------------------------------------------------------------------

module Cayley.Comparison.Model.FaceRestriction.Step04 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; _≡ᵉ_ ; reflᵉ ; Thᵉ ; _⊙ᵉ_ ; ⊙ᵉ-assoc ; _≡ᶠ_ ; reflᶠ ; symᶠ)
open import Cayley.Comparison.Model.OuterTransport using (trᵉ)
open import Cayley.Comparison.Model.OuterSigma using (_,ᵉ_ ; fstᵉ ; sndᵉ)
open import Cayley.Comparison.Model.Contexts using (CTw ; CS ; LvlR)
open import Cayley.Comparison.Model.Terms using (ε)
open import Cayley.Comparison.Model.Reindexing using (CMap ; CoeOf ; cmk ; c-∘ ; c-same ; c-trF ; !m)
open import Cayley.Comparison.Model.SectionMaps using (prod ; prL ; pr)
open import Cayley.Comparison.Model.MapComposition using (idm ; cm∘)
open import Cayley.Comparison.Model.Conversions.Relations using (Seq)
open import Cayley.Comparison.Model.FaceRestriction.Restriction using (module Restr)

private
  N1 N2 N3 : ℕᵉ
  N1 = suc zero
  N2 = suc N1
  N3 = suc N2

------------------------------------------------------------------------
-- Generic lemmas.

-- A transport of a pair is the pair of transports.
trᵉ-× : {I : SSet} (A B : I → Set) {i j : I} (a : i ≡ᵉ j) (x : A i) (y : B i)
      → trᵉ (λ i → A i × B i) a (x , y) ≡ᶠ (trᵉ A a x , trᵉ B a y)
trᵉ-× A B reflᵉ x y = reflᶠ

-- A pair of coercions is a coercion of the pair.
c-× : {A A' B B' : Set} {x : A} {x' : A'} {y : B} {y' : B'} → CoeOf x' x → CoeOf y' y → CoeOf {A × B} {A' × B'} (x' , y') (x , y)
c-× (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ) = cmk reflᶠ reflᶠ

module RP {d d' : ℕᵉ} (τ : Thᵉ (suc d') (suc d)) where
  open Restr τ

  -- FL3R's label transports are coercions.
  hLB-c : {k : ℕᵉ} {S : {m : ℕᵉ} → Thᵉ (suc m) (suc d) → Set}
          {r : {m l : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (υ : Thᵉ (suc l) (suc m)) → S σ → S (σ ⊙ᵉ υ)}
          (L : LvlR k S r) {i j : Thᵉ (suc k) (suc d)} (a : i ≡ᵉ j) {x : S i} (z : LvlR.CL L i x)
        → CoeOf (Ls.hLB L a z) z
  hLB-c L reflᵉ z = cmk reflᶠ reflᶠ

  hLB0-c : (L : LvlR zero {d} (λ _ → ⊤) (λ _ _ _ → tt)) {i j : Thᵉ (suc zero) (suc d)} (a : i ≡ᵉ j) (z : LvlR.CL L i tt)
         → CoeOf (L0.hLB L a z) z
  hLB0-c L reflᵉ z = cmk reflᶠ reflᶠ

  ----------------------------------------------------------------------
  -- Products: ι× and its inverse.

  ι×₁ : (Γ₁ Γ₂ : CTw N1 d) → CMap N1 (prod N1 (Rτ₁ Γ₁) (Rτ₁ Γ₂)) (Rτ₁ (prod N1 Γ₁ Γ₂))
  ι×₁ Γ₁ Γ₂ = record {} ,ᵉ record
    { mS     = λ σ s → s
    ; mS-res = λ σ υ s → symᶠ (trᵉ-× (λ i → LvlR.CS' (sndᵉ Γ₁) i) (λ i → LvlR.CS' (sndᵉ Γ₂) i) (⊙ᵉ-assoc τ σ υ) _ _)
    ; mS-dec = λ σ s → reflᶠ
    ; mL     = λ σ c x → x
    ; mL-lab = λ σ s υ p →
        c-same (c-∘ (c-trF {S = λ _ → ⊤} (λ i c → LvlR.CL (prL zero Γ₁ Γ₂) (τ ⊙ᵉ i) c) reflᵉ p _)
                    (c-× (hLB0-c (sndᵉ Γ₁) (⊙ᵉ-assoc τ σ υ) _) (hLB0-c (sndᵉ Γ₂) (⊙ᵉ-assoc τ σ υ) _)))
               (hLB0-c (prL zero Γ₁ Γ₂) (⊙ᵉ-assoc τ σ υ) _) }

  ι×₂ : (Γ₁ Γ₂ : CTw N2 d) → CMap N2 (prod N2 (Rτ₂ Γ₁) (Rτ₂ Γ₂)) (Rτ₂ (prod N2 Γ₁ Γ₂))
  ι×₂ Γ₁ Γ₂ = ι×₁ (fstᵉ Γ₁) (fstᵉ Γ₂) ,ᵉ record
    { mS     = λ σ s → s
    ; mS-res = λ σ υ s → symᶠ (trᵉ-× (λ i → LvlR.CS' (sndᵉ Γ₁) i) (λ i → LvlR.CS' (sndᵉ Γ₂) i) (⊙ᵉ-assoc τ σ υ) _ _)
    ; mS-dec = λ σ s → reflᶠ
    ; mL     = λ σ c x → x
    ; mL-lab = λ σ s υ p →
        c-same (c-∘ (c-trF {S = λ i → CS N1 (prod N1 (fstᵉ Γ₁) (fstᵉ Γ₂)) (τ ⊙ᵉ i)}
                           (λ i c → LvlR.CL (prL N1 Γ₁ Γ₂) (τ ⊙ᵉ i) c) reflᵉ p _)
                    (c-× (hLB-c (sndᵉ Γ₁) (⊙ᵉ-assoc τ σ υ) _) (hLB-c (sndᵉ Γ₂) (⊙ᵉ-assoc τ σ υ) _)))
               (hLB-c (prL N1 Γ₁ Γ₂) (⊙ᵉ-assoc τ σ υ) _) }

  ι×₃ : (Γ₁ Γ₂ : CTw N3 d) → CMap N3 (prod N3 (Rτ₃ Γ₁) (Rτ₃ Γ₂)) (Rτ₃ (prod N3 Γ₁ Γ₂))
  ι×₃ Γ₁ Γ₂ = ι×₂ (fstᵉ Γ₁) (fstᵉ Γ₂) ,ᵉ record
    { mS     = λ σ s → s
    ; mS-res = λ σ υ s → symᶠ (trᵉ-× (λ i → LvlR.CS' (sndᵉ Γ₁) i) (λ i → LvlR.CS' (sndᵉ Γ₂) i) (⊙ᵉ-assoc τ σ υ) _ _)
    ; mS-dec = λ σ s → reflᶠ
    ; mL     = λ σ c x → x
    ; mL-lab = λ σ s υ p →
        c-same (c-∘ (c-trF {S = λ i → CS N2 (prod N2 (fstᵉ Γ₁) (fstᵉ Γ₂)) (τ ⊙ᵉ i)}
                           (λ i c → LvlR.CL (prL N2 Γ₁ Γ₂) (τ ⊙ᵉ i) c) reflᵉ p _)
                    (c-× (hLB-c (sndᵉ Γ₁) (⊙ᵉ-assoc τ σ υ) _) (hLB-c (sndᵉ Γ₂) (⊙ᵉ-assoc τ σ υ) _)))
               (hLB-c (prL N2 Γ₁ Γ₂) (⊙ᵉ-assoc τ σ υ) _) }

  ----------------------------------------------------------------------
  -- The pairing of maps.

  rpr₁ : {Ξ Γ₁ Γ₂ : CTw N1 d} (f : CMap N1 Ξ Γ₁) (g : CMap N1 Ξ Γ₂)
       → Seq N1 (cm∘ N1 (ι×₁ Γ₁ Γ₂) (pr N1 (Rτm₁ f) (Rτm₁ g))) (Rτm₁ (pr N1 f g))
  rpr₁ f g = record {} ,ᵉ record { mSp = λ σ s → reflᶠ ; mLp = λ σ s x → reflᶠ }

  rpr₂ : {Ξ Γ₁ Γ₂ : CTw N2 d} (f : CMap N2 Ξ Γ₁) (g : CMap N2 Ξ Γ₂)
       → Seq N2 (cm∘ N2 (ι×₂ Γ₁ Γ₂) (pr N2 (Rτm₂ f) (Rτm₂ g))) (Rτm₂ (pr N2 f g))
  rpr₂ f g = rpr₁ (fstᵉ f) (fstᵉ g) ,ᵉ record { mSp = λ σ s → reflᶠ ; mLp = λ σ s x → reflᶠ }

  rpr₃ : {Ξ Γ₁ Γ₂ : CTw N3 d} (f : CMap N3 Ξ Γ₁) (g : CMap N3 Ξ Γ₂)
       → Seq N3 (cm∘ N3 (ι×₃ Γ₁ Γ₂) (pr N3 (Rτm₃ f) (Rτm₃ g))) (Rτm₃ (pr N3 f g))
  rpr₃ f g = rpr₂ (fstᵉ f) (fstᵉ g) ,ᵉ record { mSp = λ σ s → reflᶠ ; mLp = λ σ s x → reflᶠ }

  ----------------------------------------------------------------------
  -- The empty context.

  ιε₁ : CMap N1 (ε N1 {d'}) (Rτ₁ (ε N1 {d}))
  ιε₁ = record {} ,ᵉ record { mS = λ σ s → tt ; mS-res = λ σ υ s → reflᶠ ; mS-dec = λ σ s → reflᶠ
                            ; mL = λ σ s x → tt ; mL-lab = λ σ s υ p → reflᶠ }

  ιε₂ : CMap N2 (ε N2 {d'}) (Rτ₂ (ε N2 {d}))
  ιε₂ = ιε₁ ,ᵉ record { mS = λ σ s → tt ; mS-res = λ σ υ s → reflᶠ ; mS-dec = λ σ s → reflᶠ
                      ; mL = λ σ s x → tt ; mL-lab = λ σ s υ p → reflᶠ }

  ιε₃ : CMap N3 (ε N3 {d'}) (Rτ₃ (ε N3 {d}))
  ιε₃ = ιε₂ ,ᵉ record { mS = λ σ s → tt ; mS-res = λ σ υ s → reflᶠ ; mS-dec = λ σ s → reflᶠ
                      ; mL = λ σ s x → tt ; mL-lab = λ σ s υ p → reflᶠ }

  ιε⁻¹₁ : CMap N1 (Rτ₁ (ε N1 {d})) (ε N1 {d'})
  ιε⁻¹₁ = record {} ,ᵉ record { mS = λ σ s → tt ; mS-res = λ σ υ s → reflᶠ ; mS-dec = λ σ s → reflᶠ
                              ; mL = λ σ s x → tt ; mL-lab = λ σ s υ p → reflᶠ }

  ιε⁻¹₂ : CMap N2 (Rτ₂ (ε N2 {d})) (ε N2 {d'})
  ιε⁻¹₂ = ιε⁻¹₁ ,ᵉ record { mS = λ σ s → tt ; mS-res = λ σ υ s → reflᶠ ; mS-dec = λ σ s → reflᶠ
                          ; mL = λ σ s x → tt ; mL-lab = λ σ s υ p → reflᶠ }

  ιε⁻¹₃ : CMap N3 (Rτ₃ (ε N3 {d})) (ε N3 {d'})
  ιε⁻¹₃ = ιε⁻¹₂ ,ᵉ record { mS = λ σ s → tt ; mS-res = λ σ υ s → reflᶠ ; mS-dec = λ σ s → reflᶠ
                          ; mL = λ σ s x → tt ; mL-lab = λ σ s υ p → reflᶠ }

  ιε∘₃ : Seq N3 (cm∘ N3 ιε⁻¹₃ ιε₃) (idm N3 (ε N3 {d'}))
  ιε∘₃ = ((record {} ,ᵉ record { mSp = λ σ s → reflᶠ ; mLp = λ σ s x → reflᶠ })
              ,ᵉ record { mSp = λ σ s → reflᶠ ; mLp = λ σ s x → reflᶠ })
              ,ᵉ record { mSp = λ σ s → reflᶠ ; mLp = λ σ s x → reflᶠ }

  ιε∘'₃ : Seq N3 (cm∘ N3 ιε₃ ιε⁻¹₃) (idm N3 (Rτ₃ (ε N3 {d})))
  ιε∘'₃ = ((record {} ,ᵉ record { mSp = λ σ s → reflᶠ ; mLp = λ σ s x → reflᶠ })
              ,ᵉ record { mSp = λ σ s → reflᶠ ; mLp = λ σ s x → reflᶠ })
              ,ᵉ record { mSp = λ σ s → reflᶠ ; mLp = λ σ s x → reflᶠ }

  -- The terminal map.
  rm!₁ : (Γ : CTw N1 d) → Seq N1 (cm∘ N1 ιε₁ (!m N1 (Rτ₁ Γ))) (Rτm₁ (!m N1 Γ))
  rm!₁ Γ = record {} ,ᵉ record { mSp = λ σ s → reflᶠ ; mLp = λ σ s x → reflᶠ }

  rm!₂ : (Γ : CTw N2 d) → Seq N2 (cm∘ N2 ιε₂ (!m N2 (Rτ₂ Γ))) (Rτm₂ (!m N2 Γ))
  rm!₂ Γ = rm!₁ (fstᵉ Γ) ,ᵉ record { mSp = λ σ s → reflᶠ ; mLp = λ σ s x → reflᶠ }

  rm!₃ : (Γ : CTw N3 d) → Seq N3 (cm∘ N3 ιε₃ (!m N3 (Rτ₃ Γ))) (Rτm₃ (!m N3 Γ))
  rm!₃ Γ = rm!₂ (fstᵉ Γ) ,ᵉ record { mSp = λ σ s → reflᶠ ; mLp = λ σ s x → reflᶠ }
