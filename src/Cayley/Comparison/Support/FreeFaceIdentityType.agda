{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- In the strict lifts Ω, the translated identity type at a free path is a
-- path over, whose far end is transported back along that path.
--
-- This is the Ω counterpart of Evaluation.RelationalIdentityType.
--
-- IdTr.IdT T s t ŝ t̂ is an identity type whose right side is t̂ transported
-- back along the path variable (IdTr.tπ), a J at the inverse of the path
-- (IdTr.symπ), itself a J.  At a free point (ω , q̌) of X ▷ Id A' s t, Ω
-- reads it as a path over, from Ωt ŝ to Ω's transport of Ωt t̂ back along (q
-- , q̌) (Support.FreeFaceGeneric.trΩback, through invΩ):
--
--   IdT-βΩ : ΩT (IdT …) (ω , q̌) P
--              ≡ᶠ PO (ΩT T (ω , Ωt s ω)) P'
--                    (Ωt ŝ ω) (trΩback … q q̌ (Ωt t̂ ω))
--
-- Stated with reflᶠ under unfolding of IdT and lazyᶠ, this took 31 s and
-- 15.8 GB, because the conversion checker evaluates the coercions inside tπ.
-- So, as in Evaluation.RelationalIdentityType, the coercions are named and
-- opaque (IdTN), discarded by K (coe≅ᶠ), and the J's compared by their
-- congruence (JΩ≅); the values of the named coercions are reflᶠ under
-- unfolding (Fτ, F₀, Fσ, Fd, Tπ).
------------------------------------------------------------------------

module Cayley.Comparison.Support.FreeFaceIdentityType where

open import Cayley.Foundations.Prelude hiding (⟨_⟩)
open import Cayley.Correctness.Syntax.Base
open Syntax
open import Cayley.Correctness.Syntax.Conversions
open import Cayley.Correctness.Translation.Generic using (module IdTr ; PathTo)
open import Cayley.Correctness.Evaluation.K4Template using (symJ ; trJ)
open import Cayley.Correctness.Evaluation.Generic using (module Ev ; _≅ᶠ_ ; hᶠ ; coe≅ᶠ ; ≅ᶠ-tr)
open import Cayley.Correctness.Evaluation.RelationalIdentityType using (module IdTN)
open import Cayley.Correctness.Evaluation.StrictLifts using (module OmegaF ; PO ; JΩ ; hapΩ)
open import Cayley.Comparison.Support.FreeFaceGeneric using (invΩ ; trΩback)
import Cayley.Recursion.Step as RCo

-- JΩ's congruence in its base case and its path, by K.
JΩ≅ : {A : Set} (P : A → Set) {a : A} (ǎ : P a) (C : (z : A) → a ≡ z → Set)
      (Cω : (z : A) (ž : P z) (r : a ≡ z) → PO P r ǎ ž → C z r → Set)
      {d d' : C a refl} {ď : Cω a ǎ refl refl d} {ď' : Cω a ǎ refl refl d'}
      {z : A} {ž : P z} {r r' : a ≡ z} {ř : PO P r ǎ ž} {ř' : PO P r' ǎ ž}
    → d ≡ᶠ d' → ď ≅ᶠ ď' → r ≡ᶠ r' → ř ≅ᶠ ř'
    → JΩ P ǎ C Cω ď r ř ≅ᶠ JΩ P ǎ C Cω ď' r' ř'
JΩ≅ P ǎ C Cω reflᶠ (hᶠ reflᶠ reflᶠ) reflᶠ (hᶠ reflᶠ reflᶠ) = hᶠ reflᶠ reflᶠ

-- A path over, with its path read through two coercions and its end
-- moved along a heterogeneous equality (K).
PO-tr : {A : Set} (P : A → Set) {a b b' : A} (e : b ≡ᶠ b') {S : Set} (W : S ≡ᶠ (a ≡ b)) (E : S ≡ᶠ (a ≡ b'))
        (Pt : S) (u : P a) {v : P b} {v' : P b'} → v ≅ᶠ v'
      → PO P (coeᶠ W Pt) u v ≡ᶠ PO P (coeᶠ E Pt) u v'
PO-tr P reflᶠ reflᶠ reflᶠ Pt u (hᶠ reflᶠ reflᶠ) = reflᶠ

module _ {Ob : Set} (Q : Ob → ⊤ → Set) where

  open OmegaF Q tt

  ≡ˢ→≅Ω : {Γ : Con} {A : Ty Γ} {t t' : Tm Γ A} → t ≡ˢ t' → {γ : I₂.⟦ Γ ⟧C} (ω : ΩC Γ γ) → Ωt t ω ≅ᶠ Ωt t' ω
  ≡ˢ→≅Ω reflˢ ω = hᶠ reflᶠ reflᶠ

  module IdTΩ {X : Con} {A' : Ty X} (T : Ty (X ▷ A')) (s t : Tm X A')
              (ŝ : Tm X (T [ ⟨ s ⟩ ]T)) (t̂ : Tm X (T [ ⟨ t ⟩ ]T))
              {γ : I₂.⟦ X ⟧C} (ω : ΩC X γ) {q : I₂.⟦ s ⟧t γ ≡ I₂.⟦ t ⟧t γ}
              (q̌ : PO (ΩT A' ω) q (Ωt s ω) (Ωt t ω)) where

    open IdTN T s t

    -- The values of the named coercions.
    opaque
      unfolding lazyᶠ Eτ E₀ PTa Eτ' Ed
      Fτ : I₂.⟦ coe Eτ vz ⟧t (γ , q) ≡ᶠ q
      Fτ = reflᶠ
      F₀ : I₂.⟦ coe E₀ (rfl s) ⟧t γ ≡ᶠ refl
      F₀ = reflᶠ
      Fσ : I₂.⟦ coe Eτ' symπN ⟧t (γ , q) ≡ᶠ symJ q
      Fσ = reflᶠ
      Fd : I₂.⟦ coe Ed t̂ ⟧t γ ≡ᶠ I₂.⟦ t̂ ⟧t γ
      Fd = reflᶠ

    opaque
      unfolding lazyᶠ
      Tπ : I₂.⟦ IdTr.tπ T s t ŝ t̂ ⟧t (γ , q) ≡ᶠ trJ (λ z → I₂.⟦ T ⟧T (γ , z)) (symJ q) (I₂.⟦ t̂ ⟧t γ)
      Tπ = reflᶠ

    -- The inverse, in Ω.
    symπΩ : Ωt (coe Eτ' symπN) (ω , q̌) ≅ᶠ invΩ (ΩT A' ω) q q̌
    symπΩ =
      ≅ᶠ-tr (coe≅ᶠ (hapΩ (Ω≈ Eτ') (γ , q) (ω , q̌) (I₂.⟦ symπN ⟧t (γ , q))) (Ωt symπN (ω , q̌)))
      (≅ᶠ-tr (coe≅ᶠ (hapΩ (Ω≈ PTa) (γ , q) (ω , q̌) (I₂.⟦ J (PathTo s s) (coe E₀ (rfl s)) [ τN ]t ⟧t (γ , q)))
                    (Ωt (J (PathTo s s) (coe E₀ (rfl s)) [ τN ]t) (ω , q̌)))
             (JΩ≅ (ΩT A' ω) (Ωt s ω) _ _ F₀ (coe≅ᶠ (hapΩ (Ω≈ E₀) γ ω refl) refl) Fτ
                  (coe≅ᶠ (hapΩ (Ω≈ Eτ) (γ , q) (ω , q̌) q) q̌)))

    -- The transport back, in Ω.
    tπΩ : Ωt (IdTr.tπ T s t ŝ t̂) (ω , q̌)
          ≅ᶠ trΩback (ΩT A' ω) (λ z → I₂.⟦ T ⟧T (γ , z)) (λ z ž a → ΩT T (ω , ž) a) q q̌ (Ωt t̂ ω)
    tπΩ =
      ≅ᶠ-tr (≡ˢ→≅Ω (tπ-def ŝ t̂) (ω , q̌))
      (≅ᶠ-tr (coe≅ᶠ (hapΩ (Ω≈ Eπ) (γ , q) (ω , q̌) (I₂.⟦ J (T [ wk ]T) (coe Ed t̂) [ τ'N ]t ⟧t (γ , q)))
                    (Ωt (J (T [ wk ]T) (coe Ed t̂) [ τ'N ]t) (ω , q̌)))
             (JΩ≅ (ΩT A' ω) (Ωt t ω) _ _ Fd (coe≅ᶠ (hapΩ (Ω≈ Ed) γ ω (I₂.⟦ t̂ ⟧t γ)) (Ωt t̂ ω)) Fσ symπΩ))

    -- The translated identity type, in Ω.
    opaque
      unfolding IdTr.IdT
      IdT-βΩ : (P : I₂.⟦ IdTr.IdT T s t ŝ t̂ ⟧T (γ , q))
             → ΩT (IdTr.IdT T s t ŝ t̂) (ω , q̌) P
               ≡ᶠ PO (λ a → ΩT T (ω , Ωt s ω) a)
                     (coeᶠ (Ev.IdT-β (RCo.Fam Ob Q) (RCo.famcomp Ob Q) T s t ŝ t̂ γ q) P) (Ωt ŝ ω)
                     (trΩback (ΩT A' ω) (λ z → I₂.⟦ T ⟧T (γ , z)) (λ z ž a → ΩT T (ω , ž) a) q q̌ (Ωt t̂ ω))
      IdT-βΩ P = PO-tr (λ a → ΩT T (ω , Ωt s ω) a) Tπ reflᶠ (Ev.IdT-β (RCo.Fam Ob Q) (RCo.famcomp Ob Q) T s t ŝ t̂ γ q)
                       P (Ωt ŝ ω) tπΩ
