{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- At the triangle, identity types and reflexivity mean the same in the model
-- as in the ternary relation.
--
--   flsm      ⟨id , a⟩: its triangle labels are (x , a's label) on the
--             nose (Model.IdentityTypes.smL), so ≅pair over Γ ▷ A at the
--             boundary dsk a s, whose vertex values are a's and whose edge
--             values are coercions of a's (SM.smQc);
--   flreflT, flrfl
--             refl's triangle label is refl at a's, coerced along RE
--             (Model.Reflexivity), so coe≅ then reflC;
--   flId      Id A s t = IdV A s [⟨t⟩] on the nose: fl[] of flIdV and flsm;
--   flreflV   reflV = ⟨⟨id , a⟩ , refl⟩: fl, as at the edge.
--
-- The edge parts are Triangle.Step10's.
------------------------------------------------------------------------

module Cayley.Comparison.Model.Triangle.Step17 where

open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
open import Agda.Builtin.Unit
open import Cayley.Comparison.Model.OuterSigma using (fstᵉ)
open import Cayley.Comparison.Model.IdentityTypes using (module SM)
open import Cayley.Comparison.Model.Nerve.Base using (module NvIx)
open NvIx
open import Cayley.Comparison.Model.Nerve.Coercions using (TlmTy)
open import Cayley.Comparison.Naturality.Triangles.Generic using (Tri)
open import Cayley.Comparison.Model.Triangle.Generic
open import Cayley.Comparison.Model.Triangle.Model using (v0 ; v1 ; v2 ; σ₂)
open import Cayley.Comparison.Model.Triangle.Statement
open import Cayley.Comparison.Model.Triangle.Step06 using (module FL2S1)
open import Cayley.Comparison.Model.Triangle.Step16 using (module FL2IV)
import Cayley.Comparison.Model.Triangle.Step10 as EI

module FL2Id {Ob₁ Ob₂ Ob₃ : Set} (ι₁ : Ob₁ → Ob₂) (ι₂ : Ob₂ → Ob₃)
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
  open FL2S1 ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm using (fl[] ; fl,)
  open FL2IV ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm using (flIdV) public
  module I01 = EI.FLI ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm e01
  module I12 = EI.FLI ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm e12
  module I02 = EI.FLI ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm e02

  flsm : {Γ : Cx} {A : TyS Γ} {a : TmS Γ A} → FLC Γ → FLT A → FLTm a → FLS (smˢ a)
  flsm {Γ} {A} {a} C T Fa = record
    { s01 = I01.flsm (c01 C) (t01 T) (m01 Fa)
    ; s12 = I12.flsm (c12 C) (t12 T) (m12 Fa)
    ; s02 = I02.flsm (c02 C) (t02 T) (m02 Fa)
    ; s2  = λ s x {δ₁} {δ₂} {δ₃} {δ₁₂} {δ₂₃} {δ₁₃} δᵀ R rxx →
        let VD = vr (E01.m0₁ (m01 Fa) (vl Γ s v0) δ₁ (r₁ R)) (E01.m0₂ (m01 Fa) (vl Γ s v1) δ₂ (r₂ R))
                    (E12.m0₂ (m12 Fa) (vl Γ s v2) δ₃ (r₃ R))
                    (≅tr (≅sym (co≅ (SM.smQc ₑ1 (fstᵉ (cM Γ)) (fstᵉ (tM A)) (fstᵉ (mM a)) σ₂ s e01)))
                         (E01.m1 (m01 Fa) (rs Γ s e01) (el Γ s e01) δ₁₂ (ρ01₁ {Γ} {s} (r₁ R)) (ρ01₂ {Γ} {s} (r₂ R)) (r₁₂ R)))
                    (≅tr (≅sym (co≅ (SM.smQc ₑ1 (fstᵉ (cM Γ)) (fstᵉ (tM A)) (fstᵉ (mM a)) σ₂ s e12)))
                         (E12.m1 (m12 Fa) (rs Γ s e12) (el Γ s e12) δ₂₃ (ρ12₁ {Γ} {s} (r₂ R)) (ρ12₂ {Γ} {s} (r₃ R)) (r₂₃ R)))
                    (≅tr (≅sym (co≅ (SM.smQc ₑ1 (fstᵉ (cM Γ)) (fstᵉ (tM A)) (fstᵉ (mM a)) σ₂ s e02)))
                         (E02.m1 (m02 Fa) (rs Γ s e02) (el Γ s e02) δ₁₃ (ρ02₁ {Γ} {s} (r₁ R)) (ρ02₂ {Γ} {s} (r₃ R)) (r₁₃ R)))
        in ≅pair (c2 C s R) (λ x' γᵀ' r' → t2 T s x' _ γᵀ' R r' VD) rxx (m2 Fa s x δᵀ R rxx) }

  flreflT : {Γ : Cx} {A : TyS Γ} {a : TmS Γ A} → FLC Γ → FLT A → FLTm a → FLTm (reflTˢ a)
  flreflT {Γ} {A} {a} C T Fa = record
    { m01 = I01.flreflT (c01 C) (t01 T) (m01 Fa)
    ; m12 = I12.flreflT (c12 C) (t12 T) (m12 Fa)
    ; m02 = I02.flreflT (c02 C) (t02 T) (m02 Fa)
    ; m2  = λ s x γᵀ R rxx → ≅tr (≅sym (coe≅ _ _)) (reflC (tyᶠ (m2 Fa s x γᵀ R rxx)) (m2 Fa s x γᵀ R rxx)) }

  flrfl : {Γ : Cx} {A : TyS Γ} {a : TmS Γ A} → FLC Γ → FLT A → FLTm a → FLTm (rflˢ a)
  flrfl {Γ} {A} {a} C T Fa = record
    { m01 = I01.flrfl (c01 C) (t01 T) (m01 Fa)
    ; m12 = I12.flrfl (c12 C) (t12 T) (m12 Fa)
    ; m02 = I02.flrfl (c02 C) (t02 T) (m02 Fa)
    ; m2  = λ s x γᵀ R rxx → ≅tr (≅sym (coe≅ _ _)) (reflC (tyᶠ (m2 Fa s x γᵀ R rxx)) (m2 Fa s x γᵀ R rxx)) }

  flId : {Γ : Cx} {A : TyS Γ} {s t : TmS Γ A} → FLC Γ → FLT A → FLTm s → FLTm t → FLT (Idˢ A s t)
  flId {Γ} {A} {s} {t} C T Fs Ft = fl[] {Γ} {Γ ▷ˢ A} {IdVˢ A s} {smˢ t} (flIdV C T Fs) (flsm C T Ft)

  flreflV : {Γ : Cx} {A : TyS Γ} {a : TmS Γ A} → FLC Γ → FLT A → FLTm a → FLS (reflVˢ a)
  flreflV {Γ} {A} {a} C T Fa =
    fl, {Γ} {Γ ▷ˢ A} {IdVˢ A a} {smˢ a} {reflTˢ a} (fl▷ C T) (flIdV C T Fa) (flsm C T Fa) (flreflT C T Fa)
