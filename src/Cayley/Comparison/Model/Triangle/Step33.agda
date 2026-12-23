{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- Agreement at the triangle for the substitutions of the language: the
-- clauses of Main's recursion for them.
--
-- FL₂ is the agreement at the triangle (Triangle.Statement).
--
-- Each lemma is an FL₂ clause at the readings (Triangle.Step23), with
-- every implicit argument given (unification against a semantic
-- constructor would solve the records' fields one by one); its type is
-- the clause's up to the judgmental reading of the Syntax.Base constructor.
------------------------------------------------------------------------

module Cayley.Comparison.Model.Triangle.Step33 where

open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
open import Agda.Builtin.Unit
open import Cayley.Comparison.Model.Nerve.Base using (module NvIx)
open NvIx
open import Cayley.Comparison.Model.Nerve.Coercions using (TlmTy)
open import Cayley.Comparison.Naturality.Triangles.Generic using (Tri)
open import Cayley.Correctness.Syntax.Base using (module Syntax)
open import Cayley.Comparison.Model.Triangle.Statement
open import Cayley.Comparison.Model.Triangle.Step23 using (module FL2SynR)
open import Cayley.Comparison.Model.Triangle.Step06 using (module FL2S1)
open import Cayley.Comparison.Model.Triangle.Step13 using (module FL2SU)
open import Cayley.Comparison.Model.Triangle.Step17 using (module FL2Id)
open import Cayley.Comparison.Model.Triangle.Step14 using (module FL2Ob)
open import Cayley.Comparison.Model.Triangle.Step30 using (module FL2ObA)
open import Cayley.Comparison.Model.Triangle.Step31 using (module FL2ObU)

module FL2SynI2 {Ob₁ Ob₂ Ob₃ : Set} (ι₁ : Ob₁ → Ob₂) (ι₂ : Ob₂ → Ob₃)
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
  open FL2S1 ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm using (flwk ; flεS ; flid ; fl∘ ; fl,)
  open FL2SU ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm using (fl↑)
  open FL2Id ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm using (flreflV)
  open FL2Ob ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm using (flwko)
  open FL2ObA ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm using (fl,o)
  open FL2ObU ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm using (fl↑o)

  module Rd (comp : M.CompTy) (compC : M.CompCTy comp) (compN : M.CompNTy comp) (JNᴹ : M.JNTy) where

    open FL2SynR.Rd ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm comp compC compN JNᴹ

    iid : (Γ : Con) → FLS (⟪_⟫S {Γ} {Γ} id)
    iid Γ = flid {⟪ Γ ⟫C}

    iεS : (Δ : Con) → FLS (⟪_⟫S {Δ} {ε} ε)
    iεS Δ = flεS {⟪ Δ ⟫C}

    i∘ : {Θ Δ Γ : Con} (σ : Sub Δ Γ) (τ : Sub Θ Δ) → FLS (⟪_⟫S {Δ} {Γ} σ) → FLS (⟪_⟫S {Θ} {Δ} τ)
       → FLS (⟪_⟫S {Θ} {Γ} (σ ∘ τ))
    i∘ {Θ} {Δ} {Γ} σ τ F G = fl∘ {⟪ Θ ⟫C} {⟪ Δ ⟫C} {⟪ Γ ⟫C} {⟪_⟫S {Δ} {Γ} σ} {⟪_⟫S {Θ} {Δ} τ} F G

    iwk : (Γ : Con) (A : Ty Γ) → FLC ⟪ Γ ⟫C → FLT (⟪_⟫T {Γ} A) → FLS (⟪_⟫S {Γ ▷ A} {Γ} (wk {Γ} {A}))
    iwk Γ A C T = flwk {⟪ Γ ⟫C} {⟪_⟫T {Γ} A} C T

    iwko : (Γ : Con) → FLC ⟪ Γ ⟫C → FLS (⟪_⟫S {Γ ▷o} {Γ} (wko {Γ}))
    iwko Γ C = flwko {⟪ Γ ⟫C} C

    i, : {Γ Δ : Con} (A : Ty Γ) (σ : Sub Δ Γ) (t : Tm Δ (A [ σ ]T)) → FLC ⟪ Γ ⟫C → FLT (⟪_⟫T {Γ} A)
       → FLS (⟪_⟫S {Δ} {Γ} σ) → FLTm (⟪_⟫t {Δ} {A [ σ ]T} t) → FLS (⟪_⟫S {Δ} {Γ ▷ A} (_,_ {Γ} {Δ} {A} σ t))
    i, {Γ} {Δ} A σ t C T F Ft = fl, {⟪ Δ ⟫C} {⟪ Γ ⟫C} {⟪_⟫T {Γ} A} {⟪_⟫S {Δ} {Γ} σ} {⟪_⟫t {Δ} {A [ σ ]T} t} C T F Ft

    i,o : {Γ Δ : Con} (σ : Sub Δ Γ) (a : Obj Δ) → FLC ⟪ Γ ⟫C → FLS (⟪_⟫S {Δ} {Γ} σ) → FLO (⟪_⟫o {Δ} a)
        → FLS (⟪_⟫S {Δ} {Γ ▷o} (σ ,o a))
    i,o {Γ} {Δ} σ a C F Fa = fl,o {⟪ Γ ⟫C} {⟪ Δ ⟫C} {⟪_⟫S {Δ} {Γ} σ} {⟪_⟫o {Δ} a} C F Fa

    i↑ : {Γ Δ : Con} (A : Ty Γ) (σ : Sub Δ Γ) → FLC ⟪ Δ ⟫C → FLC ⟪ Γ ⟫C → FLT (⟪_⟫T {Γ} A)
       → FLS (⟪_⟫S {Δ} {Γ} σ) → FLS (⟪_⟫S {Δ ▷ A [ σ ]T} {Γ ▷ A} (_↑ {Γ} {Δ} {A} σ))
    i↑ {Γ} {Δ} A σ CΔ CΓ T F = fl↑ {⟪ Δ ⟫C} {⟪ Γ ⟫C} {⟪_⟫T {Γ} A} {⟪_⟫S {Δ} {Γ} σ} CΔ CΓ T F

    i↑o : {Γ Δ : Con} (σ : Sub Δ Γ) → FLC ⟪ Γ ⟫C → FLC ⟪ Δ ⟫C → FLS (⟪_⟫S {Δ} {Γ} σ)
        → FLS (⟪_⟫S {Δ ▷o} {Γ ▷o} (σ ↑o))
    i↑o {Γ} {Δ} σ CΓ CΔ F = fl↑o {⟪ Γ ⟫C} {⟪ Δ ⟫C} {⟪_⟫S {Δ} {Γ} σ} CΓ CΔ F

    ireflV : {Γ : Con} (A : Ty Γ) (a : Tm Γ A) → FLC ⟪ Γ ⟫C → FLT (⟪_⟫T {Γ} A) → FLTm (⟪_⟫t {Γ} {A} a)
           → FLS (⟪_⟫S {Γ} {Γ ▷ A ▷ IdV A a} (reflV a))
    ireflV {Γ} A a C T Fa = flreflV {⟪ Γ ⟫C} {⟪_⟫T {Γ} A} {⟪_⟫t {Γ} {A} a} C T Fa
