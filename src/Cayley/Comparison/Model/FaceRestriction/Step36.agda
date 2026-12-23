{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- Restriction to a face commutes with identities and composites of maps, and
-- respects equality of maps.
--
-- For a face τ, at levels 1 to 3:
--
--   rm∘₁₋₃ f g    Rτm (f ∘ g) ≈s Rτm f ∘ Rτm g    (cm∘)
--   rmid₁₋₃ Γ     Rτm id ≈s id                     (idm)
--   rseq₁₋₃ h     f ≈s g → Rτm f ≈s Rτm g
--
-- Seq compares only the skeleton maps and the label maps.  Rτm moves
-- both along τ ⊙ᵉ σ without transporting anything, and cm∘ and idm
-- compute at closed levels (∘L, idL, cmS by cases on the level), so
-- in rm∘ and rmid every skeleton path and every label path is reflᶠ,
-- at every level.  In rseq the paths are h's at τ ⊙ᵉ σ, with one
-- change of index family under trF at reflᵉ (trF-re).
------------------------------------------------------------------------

module Cayley.Comparison.Model.FaceRestriction.Step36 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; reflᵉ ; Thᵉ ; _⊙ᵉ_ ; _≡ᶠ_ ; reflᶠ)
open import Cayley.Comparison.Model.OuterTransport using (trF ; _∙ᶠ_)
open import Cayley.Comparison.Model.OuterSigma using (_,ᵉ_ ; fstᵉ ; sndᵉ)
open import Cayley.Comparison.Model.Contexts using (CTw ; CS ; module LvlR)
open import Cayley.Comparison.Model.Reindexing using (CMap)
open import Cayley.Comparison.Model.MapComposition using (idm ; cm∘)
open import Cayley.Comparison.Model.Conversions.Relations using (Seq ; LvlEq)
open import Cayley.Comparison.Model.FaceRestriction.Restriction using (module Restr)

private
  N1 N2 N3 : ℕᵉ
  N1 = suc zero
  N2 = suc N1
  N3 = suc N2

-- trF at reflᵉ along a reindexed family is trF along the family.
trF-re : {I J : SSet} (h : J → I) {S : I → Set} (F : (i : I) → S i → Set) {X : J} {u₁ u₂ : S (h X)}
         (p : u₁ ≡ᶠ u₂) (z : F (h X) u₁)
       → trF {S = λ j → S (h j)} (λ j x → F (h j) x) {X} reflᵉ p z ≡ᶠ trF {S = S} F {h X} reflᵉ p z
trF-re h F reflᶠ z = reflᶠ

module RM {d d' : ℕᵉ} (τ : Thᵉ (suc d') (suc d)) where
  open Restr τ

  ----------------------------------------------------------------------
  -- Composition.

  rm∘₁ : {Θ Δ Γ : CTw N1 d} (f : CMap N1 Δ Γ) (g : CMap N1 Θ Δ) → Seq N1 (Rτm₁ (cm∘ N1 f g)) (cm∘ N1 (Rτm₁ f) (Rτm₁ g))
  rm∘₁ f g = record {} ,ᵉ record { mSp = λ σ s → reflᶠ ; mLp = λ σ s x → reflᶠ }

  rm∘₂ : {Θ Δ Γ : CTw N2 d} (f : CMap N2 Δ Γ) (g : CMap N2 Θ Δ) → Seq N2 (Rτm₂ (cm∘ N2 f g)) (cm∘ N2 (Rτm₂ f) (Rτm₂ g))
  rm∘₂ f g = rm∘₁ (fstᵉ f) (fstᵉ g) ,ᵉ record { mSp = λ σ s → reflᶠ ; mLp = λ σ s x → reflᶠ }

  rm∘₃ : {Θ Δ Γ : CTw N3 d} (f : CMap N3 Δ Γ) (g : CMap N3 Θ Δ) → Seq N3 (Rτm₃ (cm∘ N3 f g)) (cm∘ N3 (Rτm₃ f) (Rτm₃ g))
  rm∘₃ f g = rm∘₂ (fstᵉ f) (fstᵉ g) ,ᵉ record { mSp = λ σ s → reflᶠ ; mLp = λ σ s x → reflᶠ }

  ----------------------------------------------------------------------
  -- The identity.

  rmid₁ : (Γ : CTw N1 d) → Seq N1 (Rτm₁ (idm N1 Γ)) (idm N1 (Rτ₁ Γ))
  rmid₁ Γ = record {} ,ᵉ record { mSp = λ σ s → reflᶠ ; mLp = λ σ s x → reflᶠ }

  rmid₂ : (Γ : CTw N2 d) → Seq N2 (Rτm₂ (idm N2 Γ)) (idm N2 (Rτ₂ Γ))
  rmid₂ Γ = rmid₁ (fstᵉ Γ) ,ᵉ record { mSp = λ σ s → reflᶠ ; mLp = λ σ s x → reflᶠ }

  rmid₃ : (Γ : CTw N3 d) → Seq N3 (Rτm₃ (idm N3 Γ)) (idm N3 (Rτ₃ Γ))
  rmid₃ Γ = rmid₂ (fstᵉ Γ) ,ᵉ record { mSp = λ σ s → reflᶠ ; mLp = λ σ s x → reflᶠ }

  ----------------------------------------------------------------------
  -- The map relation.

  rseq₁ : {Δ Γ : CTw N1 d} {f g : CMap N1 Δ Γ} → Seq N1 f g → Seq N1 (Rτm₁ f) (Rτm₁ g)
  rseq₁ {Γ = Γ} h = record {} ,ᵉ record
    { mSp = λ σ s → LvlEq.mSp (sndᵉ h) (τ ⊙ᵉ σ) s
    ; mLp = λ σ s x → trF-re (τ ⊙ᵉ_) {S = λ i → CS zero (fstᵉ Γ) i} (λ i c → LvlR.CL (sndᵉ Γ) i c) reflᶠ _
                      ∙ᶠ LvlEq.mLp (sndᵉ h) (τ ⊙ᵉ σ) s x }

  rseq₂ : {Δ Γ : CTw N2 d} {f g : CMap N2 Δ Γ} → Seq N2 f g → Seq N2 (Rτm₂ f) (Rτm₂ g)
  rseq₂ {Γ = Γ} h = rseq₁ (fstᵉ h) ,ᵉ record
    { mSp = λ σ s → LvlEq.mSp (sndᵉ h) (τ ⊙ᵉ σ) s
    ; mLp = λ σ s x → trF-re (τ ⊙ᵉ_) {S = λ i → CS N1 (fstᵉ Γ) i} (λ i c → LvlR.CL (sndᵉ Γ) i c) _ _
                      ∙ᶠ LvlEq.mLp (sndᵉ h) (τ ⊙ᵉ σ) s x }

  rseq₃ : {Δ Γ : CTw N3 d} {f g : CMap N3 Δ Γ} → Seq N3 f g → Seq N3 (Rτm₃ f) (Rτm₃ g)
  rseq₃ {Γ = Γ} h = rseq₂ (fstᵉ h) ,ᵉ record
    { mSp = λ σ s → LvlEq.mSp (sndᵉ h) (τ ⊙ᵉ σ) s
    ; mLp = λ σ s x → trF-re (τ ⊙ᵉ_) {S = λ i → CS N2 (fstᵉ Γ) i} (λ i c → LvlR.CL (sndᵉ Γ) i c) _ _
                      ∙ᶠ LvlEq.mLp (sndᵉ h) (τ ⊙ᵉ σ) s x }
