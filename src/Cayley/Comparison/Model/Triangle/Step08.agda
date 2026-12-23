{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- At the triangle, composition of terms means the same in the model as in
-- the ternary relation, given the hypotheses of Step01 and Step05.
--
-- FL₁ and FL₂ are the agreement at an edge and at the triangle
-- (Triangle.Statement).
--
--   fl·   FL₂ for compˢ comp a b c s t (Triangle.Step01) from FL₂ of a, b,
--         c, s, t, given the hypotheses on the model's composition
--         family over semantic data: CompLabE at the three edges
--         (Triangle.Step05, FL₁'s edge clause there) and CompLab2 at the
--         triangle (Triangle.Step07.fl·2), and FL₂ of the object type O
--         (Triangle.Step14).
------------------------------------------------------------------------

module Cayley.Comparison.Model.Triangle.Step08 where

open import Cayley.Comparison.Model.Nerve.Base using (module NvIx)
open NvIx
open import Cayley.Comparison.Model.Nerve.Coercions using (TlmTy)
open import Cayley.Comparison.Naturality.Triangles.Generic using (Tri)
open import Cayley.Comparison.Model.Triangle.Statement
open import Cayley.Comparison.Model.Triangle.Step01
open import Cayley.Comparison.Model.Triangle.Step07
import Cayley.Comparison.Model.Triangle.Step05 as CE

module FL2CmpA {Ob₁ Ob₂ Ob₃ : Set} (ι₁ : Ob₁ → Ob₂) (ι₂ : Ob₂ → Ob₃)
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
  open FL2Cmp ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm
  open FL2CmpT ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm using (fl·2)
  module C01 = CE.FL2CmE ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm e01
  module C12 = CE.FL2CmE ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm e12
  module C02 = CE.FL2CmE ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm e02

  module _ (comp : M.CompTy) (CL01 : C01.CompLabE comp) (CL12 : C12.CompLabE comp) (CL02 : C02.CompLabE comp)
           (CL : CompLab2 comp) (TO : FLT Oˢ) where

    fl· : {Γ : Cx} {a b c : ObjS Γ} {s : TmS Γ (homˢ b c)} {t : TmS Γ (homˢ a b)}
        → FLO a → FLO b → FLO c → FLTm s → FLTm t → FLTm (compˢ comp a b c s t)
    fl· {Γ} {a} {b} {c} {s} {t} Fa Fb Fc Fs Ft = record
      { m01 = C01.fl· comp CL01 {π01 Γ} {πo01 a} {πo01 b} {πo01 c} {πm01 s} {πm01 t} (s01 Fa) (s01 Fb) (s01 Fc) (m01 Fs) (m01 Ft)
      ; m12 = C12.fl· comp CL12 {π12 Γ} {πo12 a} {πo12 b} {πo12 c} {πm12 s} {πm12 t} (s12 Fa) (s12 Fb) (s12 Fc) (m12 Fs) (m12 Ft)
      ; m02 = C02.fl· comp CL02 {π02 Γ} {πo02 a} {πo02 b} {πo02 c} {πm02 s} {πm02 t} (s02 Fa) (s02 Fb) (s02 Fc) (m02 Fs) (m02 Ft)
      ; m2  = fl·2 comp CL TO {Γ} {a} {b} {c} {s} {t} Fa Fb Fc Fs Ft }
