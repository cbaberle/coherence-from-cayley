{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- Agreement at the triangle for all terms of the language but coercions and
-- composites (and J, which is Step24): the clauses of Main's recursion.
--
-- FL₂ is the agreement at the triangle (Triangle.Statement).
--
-- Each lemma is an FL₂ clause at the readings (Triangle.Step23), with
-- every implicit argument given (unification against a semantic
-- constructor would solve the records' fields one by one); its type is
-- the clause's up to the judgmental reading of the Syntax.Base constructor.
------------------------------------------------------------------------

module Cayley.Comparison.Model.Triangle.Step34 where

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
open import Cayley.Comparison.Model.Triangle.Step17 using (module FL2Id)
open import Cayley.Comparison.Model.Triangle.Step27 using (module FL2Lam)
open import Cayley.Comparison.Model.Triangle.Step28 using (module FL2LamU)
open import Cayley.Comparison.Model.Triangle.Step29 using (module FL2LamO)

module FL2SynI3 {Ob₁ Ob₂ Ob₃ : Set} (ι₁ : Ob₁ → Ob₂) (ι₂ : Ob₂ → Ob₃)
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
  open FL2S1 ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm using (flvz ; fltx)
  open FL2Id ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm using (flrfl)
  open FL2Lam ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm using (fllam)
  open FL2LamU ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm using (flunlam)
  open FL2LamO ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm using (fllamo ; flunlamo)

  module Rd (comp : M.CompTy) (compC : M.CompCTy comp) (compN : M.CompNTy comp) (JNᴹ : M.JNTy) where

    open FL2SynR.Rd ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm comp compC compN JNᴹ

    ivz : (Γ : Con) (A : Ty Γ) → FLC ⟪ Γ ⟫C → FLT (⟪_⟫T {Γ} A) → FLTm (⟪_⟫t {Γ ▷ A} {A [ wk ]T} (vz {Γ} {A}))
    ivz Γ A C T = flvz {⟪ Γ ⟫C} {⟪_⟫T {Γ} A} C T

    i[]t : {Δ Γ : Con} {A : Ty Γ} (t : Tm Γ A) (σ : Sub Δ Γ) → FLTm (⟪_⟫t {Γ} {A} t) → FLS (⟪_⟫S {Δ} {Γ} σ)
         → FLTm (⟪_⟫t {Δ} {A [ σ ]T} (t [ σ ]t))
    i[]t {Δ} {Γ} {A} t σ Ft F = fltx {⟪ Δ ⟫C} {⟪ Γ ⟫C} {⟪_⟫T {Γ} A} {⟪_⟫t {Γ} {A} t} {⟪_⟫S {Δ} {Γ} σ} Ft F

    ilam : {Γ : Con} (A : Ty Γ) (B : Ty (Γ ▷ A)) (t : Tm (Γ ▷ A) B) → FLC ⟪ Γ ⟫C → FLT (⟪_⟫T {Γ} A)
         → FLT (⟪_⟫T {Γ ▷ A} B) → FLTm (⟪_⟫t {Γ ▷ A} {B} t) → FLTm (⟪_⟫t {Γ} {Π A B} (lam t))
    ilam {Γ} A B t C TA TB Ft = fllam {⟪ Γ ⟫C} {⟪_⟫T {Γ} A} {⟪_⟫T {Γ ▷ A} B} {⟪_⟫t {Γ ▷ A} {B} t} C TA TB Ft

    iunlam : {Γ : Con} (A : Ty Γ) (B : Ty (Γ ▷ A)) (t : Tm Γ (Π A B)) → FLC ⟪ Γ ⟫C → FLT (⟪_⟫T {Γ} A)
           → FLT (⟪_⟫T {Γ ▷ A} B) → FLTm (⟪_⟫t {Γ} {Π A B} t) → FLTm (⟪_⟫t {Γ ▷ A} {B} (unlam t))
    iunlam {Γ} A B t C TA TB Ft = flunlam {⟪ Γ ⟫C} {⟪_⟫T {Γ} A} {⟪_⟫T {Γ ▷ A} B} {⟪_⟫t {Γ} {Π A B} t} C TA TB Ft

    ilamo : {Γ : Con} (B : Ty (Γ ▷o)) (t : Tm (Γ ▷o) B) → FLC ⟪ Γ ⟫C → FLT (⟪_⟫T {Γ ▷o} B)
          → FLTm (⟪_⟫t {Γ ▷o} {B} t) → FLTm (⟪_⟫t {Γ} {Πo B} (lamo t))
    ilamo {Γ} B t C TB Ft = fllamo {⟪ Γ ⟫C} {⟪_⟫T {Γ ▷o} B} {⟪_⟫t {Γ ▷o} {B} t} C TB Ft

    iunlamo : {Γ : Con} (B : Ty (Γ ▷o)) (t : Tm Γ (Πo B)) → FLC ⟪ Γ ⟫C → FLT (⟪_⟫T {Γ ▷o} B)
            → FLTm (⟪_⟫t {Γ} {Πo B} t) → FLTm (⟪_⟫t {Γ ▷o} {B} (unlamo t))
    iunlamo {Γ} B t C TB Ft = flunlamo {⟪ Γ ⟫C} {⟪_⟫T {Γ ▷o} B} {⟪_⟫t {Γ} {Πo B} t} C TB Ft

    irfl : {Γ : Con} (A : Ty Γ) (a : Tm Γ A) → FLC ⟪ Γ ⟫C → FLT (⟪_⟫T {Γ} A) → FLTm (⟪_⟫t {Γ} {A} a)
         → FLTm (⟪_⟫t {Γ} {Id A a a} (rfl a))
    irfl {Γ} A a C T Fa = flrfl {⟪ Γ ⟫C} {⟪_⟫T {Γ} A} {⟪_⟫t {Γ} {A} a} C T Fa
