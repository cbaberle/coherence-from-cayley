{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- At the triangle, the lifting of a substitution along a type means the same
-- in the model as in the ternary relation.
--
-- The clause is separate from Step06 for its cost, about 2 minutes and 22
-- GB: the model's σ ↑ is compared with the pairs ⟨mS σ , φ⟩ and ⟨mL σ , id⟩.
------------------------------------------------------------------------

module Cayley.Comparison.Model.Triangle.Step13 where

open import Agda.Builtin.Sigma
open import Cayley.Comparison.Model.Nerve.Base using (module NvIx)
open NvIx
open import Cayley.Comparison.Model.Nerve.Coercions using (TlmTy)
open import Cayley.Comparison.Naturality.Triangles.Generic using (Tri)
open import Cayley.Comparison.Model.Triangle.Generic
open import Cayley.Comparison.Model.Triangle.Statement
open import Cayley.Comparison.Model.Triangle.Step06

module FL2SU {Ob₁ Ob₂ Ob₃ : Set} (ι₁ : Ob₁ → Ob₂) (ι₂ : Ob₂ → Ob₃)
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
  open FL2S1 ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm

  -- σ ↑: the closure map is ⟨mS σ , φ⟩, the label map ⟨mL σ , id⟩.
  fl↑ : {Δ Γ : Cx} {A : TyS Γ} {σ : SubS Δ Γ} → FLC Δ → FLC Γ → FLT A → FLS σ → FLS (_↑ˢ {A = A} σ)
  fl↑ {Δ} {Γ} {A} {σ} CΔ CΓ TA F = record
    { s01 = S01.fl↑ (c01 CΔ) (c01 CΓ) (t01 TA) (s01 F)
    ; s12 = S12.fl↑ (c12 CΔ) (c12 CΓ) (t12 TA) (s12 F)
    ; s02 = S02.fl↑ (c02 CΔ) (c02 CΓ) (t02 TA) (s02 F)
    ; s2  = λ { (s , q) x δᵀ R rxx →
        let TAσ = fl[] {A = A} {σ = σ} TA F
            RΔ  = Split.RΓ CΔ TAσ R
            VAσ = Split.VA CΔ TAσ R
            P'  = c2 CΔ s RΔ
            Q'  = λ x' γᵀ' r' → t2 TAσ s x' q γᵀ' RΔ r' VAσ
        in
        ≅pair (c2 CΓ (Sm2s σ s) (mCR F s RΔ))
              (λ x' γᵀ' r' → t2 TA (Sm2s σ s) x' (φq σ A s q) γᵀ' (mCR F s RΔ) r' (mVR σ A s q VAσ))
              (s2 F s (fst x) (fst δᵀ) RΔ (≅fst P' Q' rxx)) (≅snd P' Q' rxx) } }
