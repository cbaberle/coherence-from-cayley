{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- At the triangle, the type of objects, extension by an object, and object
-- variables mean the same in the model as in the ternary relation.
--
-- They are instances of the ordinary clauses at the type O [!] of objects.
--
--   flO            the object tower over ε: at the triangle O's label is
--                  TriO on the boundary's edge paths, so TriOC at the
--                  related boundary;
--   flO!, fl▷o, flwko
--                  O [!Γ] (fl[] flO flεS), ▷ and wk at it;
--   ob2            the triangle component of a map into 𝕆 (≅snd over
--                  the split of the mapped closure);
--   floz, flos, floso
--                  oz is ↑ of !, os x and oso x are x ∘ wk.
--
-- σ ,o a is Triangle.Step30's and σ ↑o Triangle.Step31's (split off for
-- their cost).
-- The edge parts are Triangle.Step04's.
------------------------------------------------------------------------

module Cayley.Comparison.Model.Triangle.Step14 where

open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
open import Agda.Builtin.Unit
open import Cayley.Comparison.DependentSide.Tower using (_≡ᶠ_ ; reflᶠ)
open import Cayley.Comparison.Model.Nerve.Base using (module NvIx)
open NvIx
open import Cayley.Comparison.Model.Nerve.Coercions using (TlmTy)
open import Cayley.Comparison.Naturality.Triangles.Generic using (Tri)
open import Cayley.Comparison.Model.Triangle.Generic
open import Cayley.Comparison.Model.Triangle.Statement
open import Cayley.Comparison.Model.Triangle.Step06 using (module FL2S1)
open import Cayley.Comparison.Model.Triangle.Step13 using (module FL2SU)
import Cayley.Comparison.Model.Triangle.Step04 as EO

module FL2Ob {Ob₁ Ob₂ Ob₃ : Set} (ι₁ : Ob₁ → Ob₂) (ι₂ : Ob₂ → Ob₃)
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
  open FL2S1 ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm using (fl[] ; flwk ; flεS ; fl∘ ; mCR)
  open FL2SU ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm using (fl↑)
  module O01 = EO.FLOb ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm e01
  module O12 = EO.FLOb ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm e12
  module O02 = EO.FLOb ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm e02

  -- TriO at related edge paths (over equal vertex objects).
  TriOC : {x₁ x₁' : Ob₁} {x₂ x₂' : Ob₂} {x₃ x₃' : Ob₃} → x₁ ≡ᶠ x₁' → x₂ ≡ᶠ x₂' → x₃ ≡ᶠ x₃'
        → {p₁₂ : ι₁ x₁ ≡ x₂} {p₂₃ : ι₂ x₂ ≡ x₃} {p₁₃ : ι₂ (ι₁ x₁) ≡ x₃}
          {p₁₂' : ι₁ x₁' ≡ x₂'} {p₂₃' : ι₂ x₂' ≡ x₃'} {p₁₃' : ι₂ (ι₁ x₁') ≡ x₃'}
        → p₁₂ ≅ᶠ p₁₂' → p₂₃ ≅ᶠ p₂₃' → p₁₃ ≅ᶠ p₁₃' → TriO p₁₂ p₂₃ p₁₃ ≡ᶠ TriO p₁₂' p₂₃' p₁₃'
  TriOC reflᶠ reflᶠ reflᶠ (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) = reflᶠ

  flO : FLT Oˢ
  flO = record
    { t01 = O01.flO
    ; t12 = O12.flO
    ; t02 = O02.flO
    ; t2  = λ s x q γᵀ R rxx V → TriOC (≅≡ (u₁ V)) (≅≡ (u₂ V)) (≅≡ (u₃ V)) (u₁₂ V) (u₂₃ V) (u₁₃ V) }

  ----------------------------------------------------------------------
  -- O [!Γ] and the binders over it.

  flO! : {Γ : Cx} → FLT (O!ˢ Γ)
  flO! {Γ} = fl[] {Γ} {εˢ} {Oˢ} {εSˢ {Γ}} flO (flεS {Γ})

  fl▷o : {Γ : Cx} → FLC Γ → FLC (Γ ▷oˢ)
  fl▷o {Γ} C = fl▷ {Γ} {O!ˢ Γ} C (flO! {Γ})

  flwko : {Γ : Cx} → FLC Γ → FLS (wkoˢ {Γ})
  flwko {Γ} C = flwk {Γ} {O!ˢ Γ} C (flO! {Γ})

  ----------------------------------------------------------------------
  -- The triangle component of a map into 𝕆.

  ob2 : {Δ : Cx} {τ : SubS Δ 𝕆ˢ} → FLS τ → (s : C2s Δ) (x : C2x Δ s)
        {δ₁ : c₁ Δ} {δ₂ : c₂ Δ} {δ₃ : c₃ Δ} {δ₁₂ : c₁₂ Δ δ₁ δ₂} {δ₂₃ : c₂₃ Δ δ₂ δ₃} {δ₁₃ : c₁₃ Δ δ₁ δ₃}
        (δᵀ : cT Δ δ₁ δ₂ δ₃ δ₁₂ δ₂₃ δ₁₃)
      → CR Δ s δ₁ δ₂ δ₃ δ₁₂ δ₂₃ δ₁₃ → x ≅ᶠ δᵀ
      → snd (Sm2 τ s x) ≅ᶠ snd (sT τ δ₁ δ₂ δ₃ δ₁₂ δ₂₃ δ₁₃ δᵀ)
  ob2 {Δ} {τ} F s x δᵀ R rxx =
    ≅snd (c2 flε (fst (Sm2s τ s)) RΓ) (λ x' γᵀ' r' → t2 flO (fst (Sm2s τ s)) x' (snd (Sm2s τ s)) γᵀ' RΓ r' VA)
         (s2 F s x δᵀ R rxx)
    where
      R' = mCR {Δ} {𝕆ˢ} {τ} F s R
      RΓ = Split.RΓ {εˢ} {Oˢ} flε flO {fst (Sm2s τ s)} {snd (Sm2s τ s)} R'
      VA = Split.VA {εˢ} {Oˢ} flε flO {fst (Sm2s τ s)} {snd (Sm2s τ s)} R'

  ----------------------------------------------------------------------
  -- oz, os, oso.

  floz : {Γ : Cx} → FLC Γ → FLO (ozˢ {Γ})
  floz {Γ} C = fl↑ {Γ} {εˢ} {Oˢ} {εSˢ {Γ}} C flε flO (flεS {Γ})

  flos : {Γ : Cx} {A : TyS Γ} {x : ObjS Γ} → FLC Γ → FLT A → FLO x → FLO (osˢ {Γ} {A} x)
  flos {Γ} {A} {x} C TA Fx = fl∘ {Γ ▷ˢ A} {Γ} {𝕆ˢ} {toSub x} {wkˢ {Γ} {A}} Fx (flwk {Γ} {A} C TA)

  floso : {Γ : Cx} {x : ObjS Γ} → FLC Γ → FLO x → FLO (osoˢ {Γ} x)
  floso {Γ} {x} C Fx = flos {Γ} {O!ˢ Γ} {x} C (flO! {Γ}) Fx
