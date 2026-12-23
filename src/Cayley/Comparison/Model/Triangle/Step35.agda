{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- Agreement at the triangle for coercions and composites: the clauses of
-- Main's recursion for them, over the hypotheses on composition.
--
-- FL₂ is the agreement at the triangle (Triangle.Statement).
--
-- Each lemma is an FL₂ clause at the readings (Triangle.Step23), with
-- every implicit argument given (unification against a semantic
-- constructor would solve the records' fields one by one); its type is
-- the clause's up to the judgmental reading of the Syntax.Base constructor.
------------------------------------------------------------------------

module Cayley.Comparison.Model.Triangle.Step35 where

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
open import Cayley.Correctness.Syntax.Base using (module Interp)
open import Cayley.Comparison.Naturality.Triangles.Main using (module NatTri)
open import Cayley.Comparison.Model.Triangle.Step14 using (module FL2Ob)
open import Cayley.Comparison.Model.Triangle.Step09 using (module FL2Cv)
open import Cayley.Comparison.Model.Triangle.Step01 using (module FL2Cmp)
open import Cayley.Comparison.Model.Triangle.Step08 using (module FL2CmpA)
import Cayley.Comparison.Model.Triangle.Step05 as CE

module FL2SynI4 {Ob₁ Ob₂ Ob₃ : Set} (ι₁ : Ob₁ → Ob₂) (ι₂ : Ob₂ → Ob₃)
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
  open FL2Ob ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm using (flO)
  open FL2Cv ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm using (flcoe)
  open FL2Cmp ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm using (CompLab2)
  open FL2CmpA ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm using (fl·)
  module C01 = CE.FL2CmE ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm e01
  module C12 = CE.FL2CmE ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm e12
  module C02 = CE.FL2CmE ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm e02

  module Rd (comp : M.CompTy) (compC : M.CompCTy comp) (compN : M.CompNTy comp) (JNᴹ : M.JNTy) where

    open FL2SynR.Rd ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm comp compC compN JNᴹ

    module NT = NatTri ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm
    module I₁ = Interp H₁ μ₁
    module I₂ = Interp H₂ μ₂
    module I₃ = Interp H₃ μ₃

    icoe : {Γ : Con} {A B : Ty Γ} (e : A ≈ B) (t : Tm Γ A) → FLTm (⟪_⟫t {Γ} {A} t) → FLTm (⟪_⟫t {Γ} {B} (coe e t))
    icoe {Γ} {A} {B} e t Ft =
      flcoe {⟪ Γ ⟫C} {⟪_⟫T {Γ} A} {⟪_⟫T {Γ} B} {MI.⟦ e ⟧≈} {I₁.⟦ e ⟧≈} {I₂.⟦ e ⟧≈} {I₃.⟦ e ⟧≈}
            {NT.N₁₂.⟦ e ⟧≈ᴺ} {NT.N₂₃.⟦ e ⟧≈ᴺ} {NT.N₁₃.⟦ e ⟧≈ᴺ} {NT.⟦ e ⟧≈ᵀ} {⟪_⟫t {Γ} {A} t} Ft

    i· : (CL01 : C01.CompLabE comp) (CL12 : C12.CompLabE comp) (CL02 : C02.CompLabE comp) (CL : CompLab2 comp)
         {Γ : Con} (a b c : Obj Γ) (s : Tm Γ (hom b c)) (t : Tm Γ (hom a b))
       → FLO (⟪_⟫o {Γ} a) → FLO (⟪_⟫o {Γ} b) → FLO (⟪_⟫o {Γ} c)
       → FLTm (⟪_⟫t {Γ} {hom b c} s) → FLTm (⟪_⟫t {Γ} {hom a b} t) → FLTm (⟪_⟫t {Γ} {hom a c} (s · t))
    i· CL01 CL12 CL02 CL {Γ} a b c s t Fa Fb Fc Fs Ft =
      fl· comp CL01 CL12 CL02 CL flO {⟪ Γ ⟫C} {⟪_⟫o {Γ} a} {⟪_⟫o {Γ} b} {⟪_⟫o {Γ} c}
          {⟪_⟫t {Γ} {hom b c} s} {⟪_⟫t {Γ} {hom a b} t} Fa Fb Fc Fs Ft
