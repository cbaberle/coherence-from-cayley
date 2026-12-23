{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- The lower data that a closure gives, when it is read back, depend only on
-- its vertex and edge labels, not on its top cell.
--
-- Lower data are the values at the base edge and the L-horn.  The canonical
-- side of the coherence condition is such a reading.
--
-- CoherenceState.Step04's canLowᶠ reads a closure at a face through the
-- self-reading of Readings.Step02.  Here:
--
--   SelfS C s    Self's lower components, at a lower closure s (Self's
--                formulas verbatim, with s for dec sc);
--   ΦL C s       them as a point of CoherenceState.Step03.G.BC;
--   Σ6           a path in BC from its six components (three outer
--                paths of vertices, three heterogeneous paths of edges).
------------------------------------------------------------------------

module Cayley.Comparison.Cube.Links.Step01 where

open import Cayley.Foundations.Prelude hiding (id ; _∘_)
open import Cayley.Comparison.DependentSide.Tower using (_≡ᶠ_ ; reflᶠ ; coeᶠ)
open import Cayley.Comparison.Model.Nerve.Base using (module NvIx)
open NvIx
open import Cayley.Comparison.Model.Nerve.Coercions using (TlmTy)
open import Cayley.Comparison.Naturality.Triangles.Generic using (Tri)
open import Cayley.Comparison.Model.Triangle.Generic using (_≅ᶠ_ ; hᶠ ; coe≅)
open import Cayley.Comparison.Model.Triangle.Model using (v0 ; v1 ; v2)
open import Cayley.Comparison.Model.Triangle.Statement using (module FL2)
import Cayley.Comparison.Cube.CoherenceState.Step03 as TT0

-- A path of a six-component Σ (BC's shape) from its components.
Σ6 : {C₂ C₃ C₁ : Set} {C₂₃ : C₂ → C₃ → Set} {C₁₂ : C₁ → C₂ → Set} {C₁₃ : C₁ → C₃ → Set}
     {a₂ a₂' : C₂} {a₃ a₃' : C₃} {a₂₃ : C₂₃ a₂ a₃} {a₂₃' : C₂₃ a₂' a₃'}
     {a₁ a₁' : C₁} {a₁₂ : C₁₂ a₁ a₂} {a₁₂' : C₁₂ a₁' a₂'} {a₁₃ : C₁₃ a₁ a₃} {a₁₃' : C₁₃ a₁' a₃'}
   → a₂ ≡ᶠ a₂' → a₃ ≡ᶠ a₃' → a₂₃ ≅ᶠ a₂₃' → a₁ ≡ᶠ a₁' → a₁₂ ≅ᶠ a₁₂' → a₁₃ ≅ᶠ a₁₃'
   → _≡ᶠ_ {A = Σ C₂ (λ b₂ → Σ C₃ (λ b₃ → Σ (C₂₃ b₂ b₃) (λ _ → Σ C₁ (λ b₁ → Σ (C₁₂ b₁ b₂) (λ _ → C₁₃ b₁ b₃)))))}
          (a₂ , a₃ , a₂₃ , a₁ , a₁₂ , a₁₃) (a₂' , a₃' , a₂₃' , a₁' , a₁₂' , a₁₃')
Σ6 reflᶠ reflᶠ (hᶠ reflᶠ reflᶠ) reflᶠ (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) = reflᶠ

module L {Ob₁ Ob₂ Ob₃ : Set} (ι₁ : Ob₁ → Ob₂) (ι₂ : Ob₂ → Ob₃)
          (H₁ : Ob₁ → Ob₁ → Set) (H₂ : Ob₂ → Ob₂ → Set) (H₃ : Ob₃ → Ob₃ → Set)
          (μ₁ : (a b c : Ob₁) → H₁ b c → H₁ a b → H₁ a c) (μ₂ : (a b c : Ob₂) → H₂ b c → H₂ a b → H₂ a c)
          (μ₃ : (a b c : Ob₃) → H₃ b c → H₃ a b → H₃ a c)
          (S₁ : (a b : Ob₁) → H₁ a b → H₂ (ι₁ a) (ι₁ b) → Set)
          (Sm₁ : (a b c : Ob₁) {g' : H₁ b c} {g : H₂ (ι₁ b) (ι₁ c)} {f' : H₁ a b} {f : H₂ (ι₁ a) (ι₁ b)}
               → S₁ b c g' g → S₁ a b f' f → S₁ a c (μ₁ a b c g' f') (μ₂ (ι₁ a) (ι₁ b) (ι₁ c) g f))
          (S₂ : (a b : Ob₂) → H₂ a b → H₃ (ι₂ a) (ι₂ b) → Set)
          (Sm₂ : (a b c : Ob₂) {g' : H₂ b c} {g : H₃ (ι₂ b) (ι₂ c)} {f' : H₂ a b} {f : H₃ (ι₂ a) (ι₂ b)}
               → S₂ b c g' g → S₂ a b f' f → S₂ a c (μ₂ a b c g' f') (μ₃ (ι₂ a) (ι₂ b) (ι₂ c) g f))
          (S₁₃ : (a b : Ob₁) → H₁ a b → H₃ (ι₂ (ι₁ a)) (ι₂ (ι₁ b)) → Set)
          (Sm₁₃ : (a b c : Ob₁) {g' : H₁ b c} {g : H₃ (ι₂ (ι₁ b)) (ι₂ (ι₁ c))} {f' : H₁ a b} {f : H₃ (ι₂ (ι₁ a)) (ι₂ (ι₁ b))}
                → S₁₃ b c g' g → S₁₃ a b f' f → S₁₃ a c (μ₁ a b c g' f') (μ₃ (ι₂ (ι₁ a)) (ι₂ (ι₁ b)) (ι₂ (ι₁ c)) g f))
          (Tl : (a b : Ob₁) → Tri (S₁ a b) (S₂ (ι₁ a) (ι₁ b)) (S₁₃ a b))
          (Tlm : TlmTy ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl) where
  open FL2 ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm
  module G = TT0.G ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm

  -- Self's lower components at a lower closure s
  module SelfS {Γ : Cx} (C : FLC Γ) (s : C2s Γ) where

    g₁ : c₁ Γ
    g₁ = coeᶠ (E01.c0₁ (c01 C)) (vl Γ s v0)
    g₂ : c₂ Γ
    g₂ = coeᶠ (E01.c0₂ (c01 C)) (vl Γ s v1)
    g₃ : c₃ Γ
    g₃ = coeᶠ (E12.c0₂ (c12 C)) (vl Γ s v2)

    r₁′ : vl Γ s v0 ≅ᶠ g₁
    r₁′ = coe≅ (E01.c0₁ (c01 C)) (vl Γ s v0)
    r₂′ : vl Γ s v1 ≅ᶠ g₂
    r₂′ = coe≅ (E01.c0₂ (c01 C)) (vl Γ s v1)
    r₃′ : vl Γ s v2 ≅ᶠ g₃
    r₃′ = coe≅ (E12.c0₂ (c12 C)) (vl Γ s v2)

    P12 = E01.c1 (c01 C) (rs Γ s e01) g₁ g₂ (ρ01₁ {Γ} {s} r₁′) (ρ01₂ {Γ} {s} r₂′)
    P23 = E12.c1 (c12 C) (rs Γ s e12) g₂ g₃ (ρ12₁ {Γ} {s} r₂′) (ρ12₂ {Γ} {s} r₃′)
    P13 = E02.c1 (c02 C) (rs Γ s e02) g₁ g₃ (ρ02₁ {Γ} {s} r₁′) (ρ02₂ {Γ} {s} r₃′)

    g₁₂ : c₁₂ Γ g₁ g₂
    g₁₂ = coeᶠ P12 (el Γ s e01)
    g₂₃ : c₂₃ Γ g₂ g₃
    g₂₃ = coeᶠ P23 (el Γ s e12)
    g₁₃ : c₁₃ Γ g₁ g₃
    g₁₃ = coeᶠ P13 (el Γ s e02)

  ΦL : {Γ : Cx} (C : FLC Γ) → C2s Γ → G.BC Γ
  ΦL C s = (SelfS.g₂ C s , SelfS.g₃ C s , SelfS.g₂₃ C s , SelfS.g₁ C s , SelfS.g₁₂ C s , SelfS.g₁₃ C s)
