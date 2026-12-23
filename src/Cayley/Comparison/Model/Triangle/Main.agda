{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- At a triangle, the simplicial model is the ternary naturality relation,
-- for every context, type, object, substitution, and term, given hypotheses
-- on composition and J.
--
-- This agreement is called FL₂; FL₁ is the one at an edge, with the binary
-- naturality relation.  The proof is one recursion over the language, whose
-- clauses are Steps 32 to 35.  Letters.TriangleComposition.Main supplies the
-- hypotheses.
--
-- Over the readings ⟪_⟫ of Triangle.Step23 (the d = 2 model's
-- interpretation paired with Syntax.Base.Interp's three, NatI's three and
-- NatTri's), each clause is the instance lemma of Triangle.Step32–Step35 (an
-- FL₂ clause at the readings, every implicit given), so the recursion itself
-- only compares syntactically equal types.  Every recursive call is on a
-- constructor argument.
--
-- Parameters: NatTri's sixteen; the model interpretation's (comp,
-- compC, compN, JNᴹ; module Rd); and, in Rd.Rec, the composition
-- hypotheses (Triangle.Step05.CompLabE at e01, e12, e02,
-- Triangle.Step01.CompLab2) and the J clause at the readings
-- (Triangle.Step23's JHyp, discharged in Triangle.Step24).
--
-- NatTri is applied only at this closed triangle.
------------------------------------------------------------------------

module Cayley.Comparison.Model.Triangle.Main where

open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
open import Agda.Builtin.Unit
open import Cayley.Comparison.Model.Nerve.Base using (module NvIx)
open NvIx
open import Cayley.Comparison.Model.Nerve.Coercions using (TlmTy)
open import Cayley.Comparison.Naturality.Triangles.Generic using (Tri)
open import Cayley.Correctness.Syntax.Base using (module Syntax)
open import Cayley.Comparison.Model.Triangle.Statement
open import Cayley.Comparison.Model.Triangle.Step01 using (module FL2Cmp)
import Cayley.Comparison.Model.Triangle.Step05 as CE
open import Cayley.Comparison.Model.Triangle.Step23 using (module FL2SynR)
open import Cayley.Comparison.Model.Triangle.Step32 using (module FL2SynI1)
open import Cayley.Comparison.Model.Triangle.Step33 using (module FL2SynI2)
open import Cayley.Comparison.Model.Triangle.Step34 using (module FL2SynI3)
open import Cayley.Comparison.Model.Triangle.Step35 using (module FL2SynI4)

module FL2Syn {Ob₁ Ob₂ Ob₃ : Set} (ι₁ : Ob₁ → Ob₂) (ι₂ : Ob₂ → Ob₃)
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
  open FL2Cmp ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm using (CompLab2)
  module C01 = CE.FL2CmE ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm e01
  module C12 = CE.FL2CmE ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm e12
  module C02 = CE.FL2CmE ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm e02

  module Rd (comp : M.CompTy) (compC : M.CompCTy comp) (compN : M.CompNTy comp) (JNᴹ : M.JNTy) where

    open FL2SynR.Rd ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm comp compC compN JNᴹ public
    open FL2SynI1.Rd ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm comp compC compN JNᴹ
    open FL2SynI2.Rd ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm comp compC compN JNᴹ
    open FL2SynI3.Rd ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm comp compC compN JNᴹ
    open FL2SynI4.Rd ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm comp compC compN JNᴹ

    --------------------------------------------------------------------
    -- FL₂, by recursion on Syntax.Base.

    module Rec (CL01 : C01.CompLabE comp) (CL12 : C12.CompLabE comp) (CL02 : C02.CompLabE comp)
               (CL : CompLab2 comp) (flJ : JHyp) where

      flC : (Γ : Con) → FLC ⟪ Γ ⟫C
      flT : {Γ : Con} (A : Ty Γ) → FLT ⟪ A ⟫T
      flo : {Γ : Con} (x : Obj Γ) → FLO ⟪ x ⟫o
      flS : {Δ Γ : Con} (σ : Sub Δ Γ) → FLS ⟪ σ ⟫S
      flt : {Γ : Con} {A : Ty Γ} (t : Tm Γ A) → FLTm ⟪ t ⟫t

      flC ε       = iε
      flC (Γ ▷ A) = i▷ Γ A (flC Γ) (flT A)
      flC (Γ ▷o)  = i▷o Γ (flC Γ)

      flT (hom a b)          = ihom a b (flo a) (flo b)
      flT (Id {Γ} A s t)     = iId A s t (flC Γ) (flT A) (flt s) (flt t)
      flT (IdV {Γ} A a)      = iIdV A a (flC Γ) (flT A) (flt a)
      flT (Π {Γ} A B)        = iΠ A B (flC Γ) (flT A) (flT B)
      flT (Πo {Γ} B)         = iΠo B (flC Γ) (flT B)
      flT (A [ σ ]T)         = i[]T A σ (flT A) (flS σ)

      flo (oz {Γ})           = ioz Γ (flC Γ)
      flo (os {Γ} {A} x)     = ios A x (flC Γ) (flT A) (flo x)
      flo (oso {Γ} x)        = ioso x (flC Γ) (flo x)

      flS (id {Γ})                   = iid Γ
      flS (ε {Δ})                    = iεS Δ
      flS (σ ∘ τ)                  = i∘ σ τ (flS σ) (flS τ)
      flS (wk {Γ} {A})             = iwk Γ A (flC Γ) (flT A)
      flS (wko {Γ})                = iwko Γ (flC Γ)
      flS (_,_ {Γ} {Δ} {A} σ t)    = i, A σ t (flC Γ) (flT A) (flS σ) (flt t)
      flS (_,o_ {Γ} {Δ} σ a)       = i,o σ a (flC Γ) (flS σ) (flo a)
      flS (_↑ {Γ} {Δ} {A} σ)       = i↑ A σ (flC Δ) (flC Γ) (flT A) (flS σ)
      flS (_↑o {Γ} {Δ} σ)          = i↑o σ (flC Γ) (flC Δ) (flS σ)
      flS (reflV {Γ} {A} a)        = ireflV A a (flC Γ) (flT A) (flt a)

      flt (vz {Γ} {A})             = ivz Γ A (flC Γ) (flT A)
      flt (t [ σ ]t)               = i[]t t σ (flt t) (flS σ)
      flt (lam {Γ} {A} {B} t)      = ilam A B t (flC Γ) (flT A) (flT B) (flt t)
      flt (unlam {Γ} {A} {B} t)    = iunlam A B t (flC Γ) (flT A) (flT B) (flt t)
      flt (lamo {Γ} {B} t)         = ilamo B t (flC Γ) (flT B) (flt t)
      flt (unlamo {Γ} {B} t)       = iunlamo B t (flC Γ) (flT B) (flt t)
      flt (rfl {Γ} {A} a)          = irfl A a (flC Γ) (flT A) (flt a)
      flt (Jc {Γ} {A} {a} C {D} eD d) = flJ {Γ} {A} {a} C {D} eD d (flC Γ) (flT A) (flt a) (flT C) (flT D) (flt d)
      flt (coe {Γ} {A} {B} e t)    = icoe e t (flt t)
      flt (_·_ {Γ} {a} {b} {c} s t) = i· CL01 CL12 CL02 CL a b c s t (flo a) (flo b) (flo c) (flt s) (flt t)
