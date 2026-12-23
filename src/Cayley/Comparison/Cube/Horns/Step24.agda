{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- For the lower data of a triangle of graphs, the glued reading over an
-- extended context projects to the glued reading over the context.
--
-- This is Step23 at the actual reading (Links.Step03.L.HG.F), at a variable
-- context and type.
--
--   p₁ … p₁₃, splF   the first components of values and of lower data
--               over a context Γ⁺ outer-equal to Γ ▷ˢ A (as in
--               CoherenceState.Step10's canExt‴: one conversion of contexts
--               at the chain, not one per value);
--   FπV         splF of HG.F at Γ⁺ is HG.F at Γ, given the three edge
--               readings' compatibilities (outer, the edge values
--               heterogeneous) and, at each vertex, a vertex reading ν⁺
--               over ν and an arbitrary inner path read through it
--               (Horns.Step23.vk, Tup.Fπ),
--               and it is strongly IsO at strongly IsO vertex
--               paths (Rd's two fields).
------------------------------------------------------------------------

module Cayley.Comparison.Cube.Horns.Step24 where

open import Cayley.Foundations.Prelude hiding (id ; _∘_)
open import Cayley.Comparison.DependentSide.Tower using (_≡ᶠ_)
open import Cayley.Comparison.Model.Nerve.Base using (module NvIx)
open NvIx
open import Cayley.Comparison.Model.Nerve.Coercions using (TlmTy)
open import Cayley.Comparison.Naturality.Triangles.Generic using (Tri)
open import Cayley.Comparison.Model.Triangle.Generic using (_≅ᶠ_)
open import Cayley.Comparison.Model.Triangle.Statement using (module FL2)
open import Cayley.Comparison.Model.Uniqueness.Statement using (inn)
import Cayley.Comparison.Cube.CoherenceState.Step03 as TT0
import Cayley.Comparison.Cube.Links.Step03 as LR0
import Cayley.Comparison.Cube.Horns.Step23 as GN4
open import Cayley.Comparison.Model.Triangle.Generic using (_≅ᶠ_)
open import Cayley.Comparison.Cube.ContextWedges.Step18 using (IsOs ; isos-inn ; isos-∙ ; isos-sym ; isos-ap)
open import Cayley.Comparison.Cube.CoherenceState.Step10 using (_≡¹_ ; refl¹)

-- a path with its IsOs closure at three hypotheses
record Rd {A : Set} (x y : A) (P Q R : SSet) : SSet where
  constructor mkRd
  field
    path : x ≡ y
    iso  : P → Q → R → IsOs path
open Rd public
-- At FL₂'s abstract data (Links.Step03.L's sixteen).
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
  module R = LR0.L ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm
  module G = TT0.G ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm

  -- first components of values, and of lower data, one level up
  p₁ : {Γ Γ⁺ : Cx} {A : TyS Γ} (E : Γ⁺ ≡¹ (Γ ▷ˢ A)) → c₁ Γ⁺ → c₁ Γ
  p₁ refl¹ u = fst u
  p₂ : {Γ Γ⁺ : Cx} {A : TyS Γ} (E : Γ⁺ ≡¹ (Γ ▷ˢ A)) → c₂ Γ⁺ → c₂ Γ
  p₂ refl¹ u = fst u
  p₃ : {Γ Γ⁺ : Cx} {A : TyS Γ} (E : Γ⁺ ≡¹ (Γ ▷ˢ A)) → c₃ Γ⁺ → c₃ Γ
  p₃ refl¹ u = fst u
  p₁₂ : {Γ Γ⁺ : Cx} {A : TyS Γ} (E : Γ⁺ ≡¹ (Γ ▷ˢ A)) {x : c₁ Γ⁺} {y : c₂ Γ⁺} → c₁₂ Γ⁺ x y → c₁₂ Γ (p₁ E x) (p₂ E y)
  p₁₂ refl¹ u = fst u
  p₂₃ : {Γ Γ⁺ : Cx} {A : TyS Γ} (E : Γ⁺ ≡¹ (Γ ▷ˢ A)) {x : c₂ Γ⁺} {y : c₃ Γ⁺} → c₂₃ Γ⁺ x y → c₂₃ Γ (p₂ E x) (p₃ E y)
  p₂₃ refl¹ u = fst u
  p₁₃ : {Γ Γ⁺ : Cx} {A : TyS Γ} (E : Γ⁺ ≡¹ (Γ ▷ˢ A)) {x : c₁ Γ⁺} {y : c₃ Γ⁺} → c₁₃ Γ⁺ x y → c₁₃ Γ (p₁ E x) (p₃ E y)
  p₁₃ refl¹ u = fst u

  splF : {Γ Γ⁺ : Cx} {A : TyS Γ} (E : Γ⁺ ≡¹ (Γ ▷ˢ A)) → G.BC Γ⁺ → G.BC Γ
  splF E (γ₂ , γ₃ , γ₂₃ , γ₁ , γ₁₂ , γ₁₃) = p₂ E γ₂ , p₃ E γ₃ , p₂₃ E γ₂₃ , p₁ E γ₁ , p₁₂ E γ₁₂ , p₁₃ E γ₁₃

  -- the path, with its IsOs closure (one statement, so that a chain
  -- converts its ends once)
  FπV : {Γ Γ⁺ : Cx} {A : TyS Γ} (E : Γ⁺ ≡¹ (Γ ▷ˢ A)) (C : FLC Γ) (C⁺ : FLC Γ⁺)
         (d01⁺ : R.D01 Γ⁺) (d02⁺ : R.D02 Γ⁺) (d12⁺ : R.D12 Γ⁺) (d01 : R.D01 Γ) (d02 : R.D02 Γ) (d12 : R.D12 Γ)
         (pc0 : p₂ E (R.HG.c0 {Γ⁺} C⁺ d12⁺) ≡ᶠ R.HG.c0 {Γ} C d12)
         (pc1 : p₃ E (R.HG.c1 {Γ⁺} C⁺ d12⁺) ≡ᶠ R.HG.c1 {Γ} C d12)
         (peC : p₂₃ E (R.HG.eC {Γ⁺} C⁺ d12⁺) ≅ᶠ R.HG.eC {Γ} C d12)
         (pa0 : p₁ E (R.HG.a0 {Γ⁺} C⁺ d01⁺) ≡ᶠ R.HG.a0 {Γ} C d01)
         (pa1 : p₂ E (R.HG.a1 {Γ⁺} C⁺ d01⁺) ≡ᶠ R.HG.a1 {Γ} C d01)
         (peA : p₁₂ E (R.HG.eA {Γ⁺} C⁺ d01⁺) ≅ᶠ R.HG.eA {Γ} C d01)
         (pb0 : p₁ E (R.HG.b0 {Γ⁺} C⁺ d02⁺) ≡ᶠ R.HG.b0 {Γ} C d02)
         (pb1 : p₃ E (R.HG.b1 {Γ⁺} C⁺ d02⁺) ≡ᶠ R.HG.b1 {Γ} C d02)
         (peB : p₁₃ E (R.HG.eB {Γ⁺} C⁺ d02⁺) ≅ᶠ R.HG.eB {Γ} C d02)
         {U0⁺ U0 : Set} (pu0 : U0⁺ → U0) (ν0⁺ : U0⁺ → c₁ Γ⁺) (ν0 : U0 → c₁ Γ) (n0 : (u : U0⁺) → p₁ E (ν0⁺ u) ≡ᶠ ν0 (pu0 u))
         {x0 y0 : U0⁺} (h0 : y0 ≡ x0) (l0⁺ : R.HG.b0 {Γ⁺} C⁺ d02⁺ ≡ᶠ ν0⁺ x0) (r0⁺ : R.HG.a0 {Γ⁺} C⁺ d01⁺ ≡ᶠ ν0⁺ y0)
         (l0 : R.HG.b0 {Γ} C d02 ≡ᶠ ν0 (pu0 x0)) (r0 : R.HG.a0 {Γ} C d01 ≡ᶠ ν0 (pu0 y0))
         {U2⁺ U2 : Set} (pu2 : U2⁺ → U2) (ν2⁺ : U2⁺ → c₂ Γ⁺) (ν2 : U2 → c₂ Γ) (n2 : (u : U2⁺) → p₂ E (ν2⁺ u) ≡ᶠ ν2 (pu2 u))
         {x2 y2 : U2⁺} (h2 : x2 ≡ y2) (l2⁺ : R.HG.a1 {Γ⁺} C⁺ d01⁺ ≡ᶠ ν2⁺ x2) (r2⁺ : R.HG.c0 {Γ⁺} C⁺ d12⁺ ≡ᶠ ν2⁺ y2)
         (l2 : R.HG.a1 {Γ} C d01 ≡ᶠ ν2 (pu2 x2)) (r2 : R.HG.c0 {Γ} C d12 ≡ᶠ ν2 (pu2 y2))
         {U3⁺ U3 : Set} (pu3 : U3⁺ → U3) (ν3⁺ : U3⁺ → c₃ Γ⁺) (ν3 : U3 → c₃ Γ) (n3 : (u : U3⁺) → p₃ E (ν3⁺ u) ≡ᶠ ν3 (pu3 u))
         {x3 y3 : U3⁺} (h3 : x3 ≡ y3) (l3⁺ : R.HG.b1 {Γ⁺} C⁺ d02⁺ ≡ᶠ ν3⁺ x3) (r3⁺ : R.HG.c1 {Γ⁺} C⁺ d12⁺ ≡ᶠ ν3⁺ y3)
         (l3 : R.HG.b1 {Γ} C d02 ≡ᶠ ν3 (pu3 x3)) (r3 : R.HG.c1 {Γ} C d12 ≡ᶠ ν3 (pu3 y3))
      → Rd (splF E (R.HG.F {Γ⁺} C⁺ (d01⁺ , d02⁺ , d12⁺ , (inn l0⁺ ∙ ap ν0⁺ (sym h0) ∙ sym (inn r0⁺)) , (inn l2⁺ ∙ ap ν2⁺ h2 ∙ sym (inn r2⁺)) , (inn l3⁺ ∙ ap ν3⁺ h3 ∙ sym (inn r3⁺)))))
           (R.HG.F {Γ} C (d01 , d02 , d12 , (inn l0 ∙ ap ν0 (sym (ap pu0 h0)) ∙ sym (inn r0)) , (inn l2 ∙ ap ν2 (ap pu2 h2) ∙ sym (inn r2)) , (inn l3 ∙ ap ν3 (ap pu3 h3) ∙ sym (inn r3))))
           (IsOs h0) (IsOs h2) (IsOs h3)
  FπV {Γ} {_} {A} refl¹ C C⁺ d01⁺ d02⁺ d12⁺ d01 d02 d12 pc0 pc1 peC pa0 pa1 peA pb0 pb1 peB pu0 ν0⁺ ν0 n0 h0 l0⁺ r0⁺ l0 r0 pu2 ν2⁺ ν2 n2 h2 l2⁺ r2⁺ l2 r2 pu3 ν3⁺ ν3 n3 h3 l3⁺ r3⁺ l3 r3 = mkRd
    (GN4.Tup.Fπ {C₂₃ = c₂₃ Γ} {C₁₂ = c₁₂ Γ} {C₁₃ = c₁₃ Γ} {D₁ = t₁ A} {D₂ = t₂ A} {D₃ = t₃ A} {D₂₃ = t₂₃ A} {D₁₂ = t₁₂ A} {D₁₃ = t₁₃ A}
      {eC⁺ = R.HG.eC {Γ ▷ˢ A} C⁺ d12⁺} {eA⁺ = R.HG.eA {Γ ▷ˢ A} C⁺ d01⁺} {eB⁺ = R.HG.eB {Γ ▷ˢ A} C⁺ d02⁺} {eC = R.HG.eC {Γ} C d12} {eA = R.HG.eA {Γ} C d01} {eB = R.HG.eB {Γ} C d02}
      pc0 pc1 peC pa0 pa1 peA pb0 pb1 peB (inn l0⁺ ∙ ap ν0⁺ (sym h0) ∙ sym (inn r0⁺)) (inn l2⁺ ∙ ap ν2⁺ h2 ∙ sym (inn r2⁺)) (inn l3⁺ ∙ ap ν3⁺ h3 ∙ sym (inn r3⁺))
      (GN4.vk′ pu0 ν0⁺ ν0 n0 pb0 pa0 h0 l0⁺ r0⁺ l0 r0) (GN4.vk pu2 ν2⁺ ν2 n2 pa1 pc0 h2 l2⁺ r2⁺ l2 r2) (GN4.vk pu3 ν3⁺ ν3 n3 pb1 pc1 h3 l3⁺ r3⁺ l3 r3))
    (λ i0 i2 i3 → GN4.Tup.Fπ-isos {C₂₃ = c₂₃ Γ} {C₁₂ = c₁₂ Γ} {C₁₃ = c₁₃ Γ} {D₁ = t₁ A} {D₂ = t₂ A} {D₃ = t₃ A} {D₂₃ = t₂₃ A} {D₁₂ = t₁₂ A} {D₁₃ = t₁₃ A}
      {eC⁺ = R.HG.eC {Γ ▷ˢ A} C⁺ d12⁺} {eA⁺ = R.HG.eA {Γ ▷ˢ A} C⁺ d01⁺} {eB⁺ = R.HG.eB {Γ ▷ˢ A} C⁺ d02⁺} {eC = R.HG.eC {Γ} C d12} {eA = R.HG.eA {Γ} C d01} {eB = R.HG.eB {Γ} C d02}
      pc0 pc1 peC pa0 pa1 peA pb0 pb1 peB
      (isos-∙ (isos-inn l0⁺) (isos-∙ (isos-ap ν0⁺ (isos-sym i0)) (isos-sym (isos-inn r0⁺)))) (isos-∙ (isos-inn l2⁺) (isos-∙ (isos-ap ν2⁺ i2) (isos-sym (isos-inn r2⁺)))) (isos-∙ (isos-inn l3⁺) (isos-∙ (isos-ap ν3⁺ i3) (isos-sym (isos-inn r3⁺))))
      (GN4.vk′-isos pu0 ν0⁺ ν0 n0 pb0 pa0 i0 l0⁺ r0⁺ l0 r0) (GN4.vk-isos pu2 ν2⁺ ν2 n2 pa1 pc0 i2 l2⁺ r2⁺ l2 r2) (GN4.vk-isos pu3 ν3⁺ ν3 n3 pb1 pc1 i3 l3⁺ r3⁺ l3 r3))
