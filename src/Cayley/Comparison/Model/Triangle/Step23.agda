{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- The readings of the language in the model over a triangle and in the
-- naturality relations, paired, and the clause of J stated for them.
--
-- FL₂ is the agreement at the triangle (Triangle.Statement).
--
-- The readings ⟪_⟫ pair the d = 2 model's interpretation
-- (Interpretation.Base.IntM.Interp at Triangle.Model.Md.M, in Rd over its
-- parameters comp, compC, compN, JNᴹ) with Syntax.Base.Interp's three,
-- NatI's three (HomT's N₁₂, N₂₃, N₁₃) and NatTri's.  Each Syntax.Base
-- constructor's reading is its d = 2 semantic constructor
-- (Triangle.Statement; coe through Triangle.Step09.coeˢ, composition through
-- Triangle.Step01.compˢ, lamo and unlamo through lamˢ/unlamˢ at O!ˢ)
-- judgmentally; Triangle.Step32–Step35 use this clause by clause.
--
--   JHyp   FL₂'s J clause at the readings: for every Jc C eD d of
--          Syntax.Base, FL₂ of Γ, A, a, C, D and d give FL₂ of ⟪ Jc C eD d
--          ⟫t.  Triangle.Step24 discharges it by Triangle.Step22's clause
--          for Triangle.Step19.Jˢ: ⟪ Jc C eD d ⟫t is Jˢ ⟪ a ⟫t ⟪ C ⟫T MI.⟦
--          eD ⟧≈ I₁.⟦ eD ⟧≈ … NT.⟦ eD ⟧≈ᵀ ⟪ d ⟫t judgmentally, as ⟪ coe e t
--          ⟫t is coeˢ's.
--
-- NatTri is applied only at this closed triangle.
------------------------------------------------------------------------

module Cayley.Comparison.Model.Triangle.Step23 where

open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
open import Agda.Builtin.Unit
open import Cayley.Comparison.Model.Nerve.Coercions using (TlmTy)
open import Cayley.Comparison.Naturality.Triangles.Generic using (Tri)
open import Cayley.Comparison.Naturality.Triangles.Main using (module NatTri)
open import Cayley.Correctness.Syntax.Base using (module Syntax ; module Interp)
open import Cayley.Comparison.Model.Triangle.Statement

module FL2SynR {Ob₁ Ob₂ Ob₃ : Set} (ι₁ : Ob₁ → Ob₂) (ι₂ : Ob₂ → Ob₃)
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

  open Syntax
  open FL2 ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm
  module NT = NatTri ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm
  module N₁₂ = NT.N₁₂
  module N₂₃ = NT.N₂₃
  module N₁₃ = NT.N₁₃
  module I₁ = Interp H₁ μ₁
  module I₂ = Interp H₂ μ₂
  module I₃ = Interp H₃ μ₃

  module Rd (comp : M.CompTy) (compC : M.CompCTy comp) (compN : M.CompNTy comp) (JNᴹ : M.JNTy) where

    module MI = M.Interp comp compC compN JNᴹ

    --------------------------------------------------------------------
    -- The readings.

    ⟪_⟫C : Con → Cx
    ⟪ Γ ⟫C = cx MI.⟦ Γ ⟧C I₁.⟦ Γ ⟧C I₂.⟦ Γ ⟧C I₃.⟦ Γ ⟧C N₁₂.⟦ Γ ⟧Cᴺ N₂₃.⟦ Γ ⟧Cᴺ N₁₃.⟦ Γ ⟧Cᴺ NT.⟦ Γ ⟧Cᵀ

    ⟪_⟫T : {Γ : Con} → Ty Γ → TyS ⟪ Γ ⟫C
    ⟪ A ⟫T = ty MI.⟦ A ⟧T I₁.⟦ A ⟧T I₂.⟦ A ⟧T I₃.⟦ A ⟧T
                (λ γ₁ γ₂ γᵣ → N₁₂.⟦ A ⟧Tᴺ {γ₁} {γ₂} γᵣ) (λ γ₂ γ₃ γᵣ → N₂₃.⟦ A ⟧Tᴺ {γ₂} {γ₃} γᵣ)
                (λ γ₁ γ₃ γᵣ → N₁₃.⟦ A ⟧Tᴺ {γ₁} {γ₃} γᵣ)
                (λ γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃ γᵀ → NT.⟦ A ⟧Tᵀ {γ₁} {γ₂} {γ₃} {γ₁₂} {γ₂₃} {γ₁₃} γᵀ)

    ⟪_⟫o : {Γ : Con} → Obj Γ → ObjS ⟪ Γ ⟫C
    ⟪ x ⟫o = ob MI.⟦ x ⟧o I₁.⟦ x ⟧o I₂.⟦ x ⟧o I₃.⟦ x ⟧o
                (λ γ₁ γ₂ γᵣ → N₁₂.⟦ x ⟧oᴺ {γ₁} {γ₂} γᵣ) (λ γ₂ γ₃ γᵣ → N₂₃.⟦ x ⟧oᴺ {γ₂} {γ₃} γᵣ)
                (λ γ₁ γ₃ γᵣ → N₁₃.⟦ x ⟧oᴺ {γ₁} {γ₃} γᵣ)
                (λ γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃ γᵀ → NT.⟦ x ⟧oᵀ {γ₁} {γ₂} {γ₃} {γ₁₂} {γ₂₃} {γ₁₃} γᵀ)

    ⟪_⟫S : {Δ Γ : Con} → Sub Δ Γ → SubS ⟪ Δ ⟫C ⟪ Γ ⟫C
    ⟪ σ ⟫S = sb MI.⟦ σ ⟧S I₁.⟦ σ ⟧S I₂.⟦ σ ⟧S I₃.⟦ σ ⟧S
                (λ δ₁ δ₂ δᵣ → N₁₂.⟦ σ ⟧Sᴺ {δ₁} {δ₂} δᵣ) (λ δ₂ δ₃ δᵣ → N₂₃.⟦ σ ⟧Sᴺ {δ₂} {δ₃} δᵣ)
                (λ δ₁ δ₃ δᵣ → N₁₃.⟦ σ ⟧Sᴺ {δ₁} {δ₃} δᵣ)
                (λ δ₁ δ₂ δ₃ δ₁₂ δ₂₃ δ₁₃ δᵀ → NT.⟦ σ ⟧Sᵀ {δ₁} {δ₂} {δ₃} {δ₁₂} {δ₂₃} {δ₁₃} δᵀ)

    ⟪_⟫t : {Γ : Con} {A : Ty Γ} → Tm Γ A → TmS ⟪ Γ ⟫C ⟪ A ⟫T
    ⟪ t ⟫t = tmˢ MI.⟦ t ⟧t I₁.⟦ t ⟧t I₂.⟦ t ⟧t I₃.⟦ t ⟧t
                (λ γ₁ γ₂ γᵣ → N₁₂.⟦ t ⟧tᴺ {γ₁} {γ₂} γᵣ) (λ γ₂ γ₃ γᵣ → N₂₃.⟦ t ⟧tᴺ {γ₂} {γ₃} γᵣ)
                (λ γ₁ γ₃ γᵣ → N₁₃.⟦ t ⟧tᴺ {γ₁} {γ₃} γᵣ)
                (λ γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃ γᵀ → NT.⟦ t ⟧tᵀ {γ₁} {γ₂} {γ₃} {γ₁₂} {γ₂₃} {γ₁₃} γᵀ)

    --------------------------------------------------------------------
    -- The J clause, at the readings.

    JHyp : SSet₁
    JHyp = {Γ : Con} {A : Ty Γ} {a : Tm Γ A} (C : Ty (Γ ▷ A ▷ IdV A a)) {D : Ty Γ}
           (eD : D ≈ C [ reflV a ]T) (d : Tm Γ D)
         → FLC ⟪ Γ ⟫C → FLT (⟪_⟫T {Γ} A) → FLTm (⟪_⟫t {Γ} {A} a)
         → FLT (⟪_⟫T {Γ ▷ A ▷ IdV A a} C) → FLT (⟪_⟫T {Γ} D) → FLTm (⟪_⟫t {Γ} {D} d)
         → FLTm (⟪_⟫t {Γ ▷ A ▷ IdV A a} {C} (Jc {Γ} {A} {a} C {D} eD d))
