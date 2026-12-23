{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- Agreement at the triangle for the contexts, types, and objects of the
-- language: the clauses of Main's recursion for them.
--
-- ioso is the slow one, about 22 s: the model reads oso as osoM, the paired
-- datum as osM at O!ˢ, and the two are compared by unfolding.  FL₂ is the
-- agreement at the triangle (Triangle.Statement).
--
-- Each lemma is an FL₂ clause at the readings (Triangle.Step23), with
-- every implicit argument given (unification against a semantic
-- constructor would solve the records' fields one by one); its type is
-- the clause's up to the judgmental reading of the Syntax.Base constructor.
------------------------------------------------------------------------

module Cayley.Comparison.Model.Triangle.Step32 where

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
open import Cayley.Comparison.Model.Triangle.Step16 using (module FL2IV)
open import Cayley.Comparison.Model.Triangle.Step17 using (module FL2Id)
open import Cayley.Comparison.Model.Triangle.Step14 using (module FL2Ob)
open import Cayley.Comparison.Model.Triangle.Step15 using (module FL2Hm)
open import Cayley.Comparison.Model.Triangle.Step26 using (module FL2Pi)

module FL2SynI1 {Ob₁ Ob₂ Ob₃ : Set} (ι₁ : Ob₁ → Ob₂) (ι₂ : Ob₂ → Ob₃)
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
  open FL2S1 ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm using (fl[])
  open FL2IV ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm using (flIdV)
  open FL2Id ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm using (flId)
  open FL2Ob ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm using (flO! ; fl▷o ; floz ; flos ; floso)
  open FL2Hm ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm using (flhom)
  open FL2Pi ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm using (flΠ ; flΠo)

  module Rd (comp : M.CompTy) (compC : M.CompCTy comp) (compN : M.CompNTy comp) (JNᴹ : M.JNTy) where

    open FL2SynR.Rd ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm comp compC compN JNᴹ

    iε : FLC ⟪ ε ⟫C
    iε = flε

    i▷ : (Γ : Con) (A : Ty Γ) → FLC ⟪ Γ ⟫C → FLT (⟪_⟫T {Γ} A) → FLC ⟪ Γ ▷ A ⟫C
    i▷ Γ A C T = fl▷ {⟪ Γ ⟫C} {⟪_⟫T {Γ} A} C T

    i▷o : (Γ : Con) → FLC ⟪ Γ ⟫C → FLC ⟪ Γ ▷o ⟫C
    i▷o Γ C = fl▷o {⟪ Γ ⟫C} C

    ihom : {Γ : Con} (a b : Obj Γ) → FLO (⟪_⟫o {Γ} a) → FLO (⟪_⟫o {Γ} b) → FLT (⟪_⟫T {Γ} (hom a b))
    ihom {Γ} a b Fa Fb = flhom {⟪ Γ ⟫C} {⟪_⟫o {Γ} a} {⟪_⟫o {Γ} b} Fa Fb

    iId : {Γ : Con} (A : Ty Γ) (s t : Tm Γ A) → FLC ⟪ Γ ⟫C → FLT (⟪_⟫T {Γ} A)
        → FLTm (⟪_⟫t {Γ} {A} s) → FLTm (⟪_⟫t {Γ} {A} t) → FLT (⟪_⟫T {Γ} (Id A s t))
    iId {Γ} A s t C T Fs Ft = flId {⟪ Γ ⟫C} {⟪_⟫T {Γ} A} {⟪_⟫t {Γ} {A} s} {⟪_⟫t {Γ} {A} t} C T Fs Ft

    iIdV : {Γ : Con} (A : Ty Γ) (a : Tm Γ A) → FLC ⟪ Γ ⟫C → FLT (⟪_⟫T {Γ} A)
         → FLTm (⟪_⟫t {Γ} {A} a) → FLT (⟪_⟫T {Γ ▷ A} (IdV A a))
    iIdV {Γ} A a C T Fa = flIdV {⟪ Γ ⟫C} {⟪_⟫T {Γ} A} {⟪_⟫t {Γ} {A} a} C T Fa

    iΠ : {Γ : Con} (A : Ty Γ) (B : Ty (Γ ▷ A)) → FLC ⟪ Γ ⟫C → FLT (⟪_⟫T {Γ} A)
       → FLT (⟪_⟫T {Γ ▷ A} B) → FLT (⟪_⟫T {Γ} (Π A B))
    iΠ {Γ} A B C TA TB = flΠ {⟪ Γ ⟫C} {⟪_⟫T {Γ} A} {⟪_⟫T {Γ ▷ A} B} C TA TB

    iΠo : {Γ : Con} (B : Ty (Γ ▷o)) → FLC ⟪ Γ ⟫C → FLT (⟪_⟫T {Γ ▷o} B) → FLT (⟪_⟫T {Γ} (Πo B))
    iΠo {Γ} B C TB = flΠo {⟪ Γ ⟫C} {⟪_⟫T {Γ ▷o} B} C (flO! {⟪ Γ ⟫C}) TB

    i[]T : {Δ Γ : Con} (A : Ty Γ) (σ : Sub Δ Γ) → FLT (⟪_⟫T {Γ} A) → FLS (⟪_⟫S {Δ} {Γ} σ)
         → FLT (⟪_⟫T {Δ} (A [ σ ]T))
    i[]T {Δ} {Γ} A σ T F = fl[] {⟪ Δ ⟫C} {⟪ Γ ⟫C} {⟪_⟫T {Γ} A} {⟪_⟫S {Δ} {Γ} σ} T F

    ioz : (Γ : Con) → FLC ⟪ Γ ⟫C → FLO (⟪_⟫o {Γ ▷o} oz)
    ioz Γ C = floz {⟪ Γ ⟫C} C

    ios : {Γ : Con} (A : Ty Γ) (x : Obj Γ) → FLC ⟪ Γ ⟫C → FLT (⟪_⟫T {Γ} A) → FLO (⟪_⟫o {Γ} x)
        → FLO (⟪_⟫o {Γ ▷ A} (os x))
    ios {Γ} A x C T Fx = flos {⟪ Γ ⟫C} {⟪_⟫T {Γ} A} {⟪_⟫o {Γ} x} C T Fx

    ioso : {Γ : Con} (x : Obj Γ) → FLC ⟪ Γ ⟫C → FLO (⟪_⟫o {Γ} x) → FLO (⟪_⟫o {Γ ▷o} (oso x))
    ioso {Γ} x C Fx = floso {⟪ Γ ⟫C} {⟪_⟫o {Γ} x} C Fx
