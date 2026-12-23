{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- At an edge, identity types, reflexivity, and types of based paths mean the
-- same in the model as in the naturality relation.
--
-- At an edge, the model's label of an identity type is, by construction, the
-- path-over of the naturality relation.  The clauses are rfl, IdV, the
-- section map ⟨id , a⟩ (sm), and its reflexivity term (reflT).
--
-- sm's labels are (x , a's label) on the nose (Model.IdentityTypes.smL);
-- reflT's are coercions of refl along RE (Model.Reflexivity), so both
-- clauses are reflC after one coe≅.
------------------------------------------------------------------------

module Cayley.Comparison.Model.Triangle.Step10 where

open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
open import Agda.Builtin.Unit
open import Cayley.Comparison.DependentSide.Tower using ()
open import Cayley.Comparison.Model.Nerve.Base using (module NvIx)
open NvIx
open import Cayley.Comparison.Model.Nerve.Coercions using (TlmTy)
open import Cayley.Comparison.Naturality.Triangles.Generic using (Tri)
open import Cayley.Comparison.DependentSide.Tower using (Thᵉ)
open import Cayley.Comparison.Model.Triangle.Generic
open import Cayley.Comparison.Model.Triangle.EdgeStatement
open import Cayley.Comparison.Model.Triangle.Step03

module FLI {Ob₁ Ob₂ Ob₃ : Set} (ι₁ : Ob₁ → Ob₂) (ι₂ : Ob₂ → Ob₃)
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
          (Tlm : TlmTy ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl)
          (ed : Thᵉ ₑ2 ₑ3) where

  open FL ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm ed
  open FLS1 ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm ed

  flrfl : {Γ : Cx} {A : TyS Γ} {a : TmS Γ A} → FLC Γ → FLT A → FLTm a → FLTm (rflˢ a)
  flrfl {Γ} {A} {a} C T Fa = record
    { m0₁ = λ x γ r → reflC (t0₁ T x γ r) (m0₁ Fa x γ r)
    ; m0₂ = λ x γ r → reflC (t0₂ T x γ r) (m0₂ Fa x γ r)
    ; m1  = λ c x γᵣ r₁ r₂ rxx → reflC (t1 T c x _ _ γᵣ _ _ r₁ r₂ rxx (m0₁ Fa _ _ r₁) (m0₂ Fa _ _ r₂)) (m1 Fa c x γᵣ r₁ r₂ rxx) }

  flIdV : {Γ : Cx} {A : TyS Γ} {a : TmS Γ A} → FLC Γ → FLT A → FLTm a → FLT (IdVˢ A a)
  flIdV {Γ} {A} {a} C T Fa = record
    { t0₁ = λ { (x , z) (γ , z') r → ≡C (t0₁ T x γ (≅fst (c0₁ C) (t0₁ T) r)) (m0₁ Fa x γ (≅fst (c0₁ C) (t0₁ T) r)) (≅snd (c0₁ C) (t0₁ T) r) }
    ; t0₂ = λ { (x , z) (γ , z') r → ≡C (t0₂ T x γ (≅fst (c0₂ C) (t0₂ T) r)) (m0₂ Fa x γ (≅fst (c0₂ C) (t0₂ T) r)) (≅snd (c0₂ C) (t0₂ T) r) }
    ; t1  = λ { (c , (_ , (z₁ , (z₂ , _)))) (x , zᵣ) p₁ p₂ {γ₁ , z₁'} {γ₂ , z₂'} (γᵣ , zᵣ') q₁ q₂ r₁ r₂ rxx rp₁ rp₂ →
        let e₁ = ≅fst (c0₁ C) (t0₁ T) r₁
            e₂ = ≅fst (c0₂ C) (t0₂ T) r₂
            ex = ≅fst (c1 C c γ₁ γ₂ e₁ e₂) (λ x' γᵣ'' r' → t1 T c x' z₁ z₂ γᵣ'' z₁' z₂' e₁ e₂ r' (≅snd (c0₁ C) (t0₁ T) r₁) (≅snd (c0₂ C) (t0₂ T) r₂)) rxx
        in
        PO2C (t0₁ T _ _ e₁) (t0₂ T _ _ e₂) (λ a₁ a₁' a₂ a₂' ra₁ ra₂ → t1 T c x a₁ a₂ γᵣ a₁' a₂' e₁ e₂ ex ra₁ ra₂)
             (m0₁ Fa _ _ e₁) (≅snd (c0₁ C) (t0₁ T) r₁) (m0₂ Fa _ _ e₂) (≅snd (c0₂ C) (t0₂ T) r₂) rp₁ rp₂
             (m1 Fa c x γᵣ e₁ e₂ ex)
             (≅snd (c1 C c γ₁ γ₂ e₁ e₂) (λ x' γᵣ'' r' → t1 T c x' z₁ z₂ γᵣ'' z₁' z₂' e₁ e₂ r' (≅snd (c0₁ C) (t0₁ T) r₁) (≅snd (c0₂ C) (t0₂ T) r₂)) rxx) } }

  ------------------------------------------------------------------
  -- ⟨id , a⟩, refl, and reflV.

  flsm : {Γ : Cx} {A : TyS Γ} {a : TmS Γ A} → FLC Γ → FLT A → FLTm a → FLS (smˢ a)
  flsm {Γ} {A} {a} C T Fa = record
    { s0₁ = λ y δ r → ≅pair (c0₁ C) (t0₁ T) r (m0₁ Fa y δ r)
    ; s0₂ = λ y δ r → ≅pair (c0₂ C) (t0₂ T) r (m0₂ Fa y δ r)
    ; s1  = λ s x {δ₁} {δ₂} δᵣ r₁ r₂ rxx →
        ≅pair (c1 C s δ₁ δ₂ r₁ r₂)
              (λ x' γᵣ' r' → t1 T s x' _ _ γᵣ' (m₁ a δ₁) (m₂ a δ₂) r₁ r₂ r' (m0₁ Fa _ _ r₁) (m0₂ Fa _ _ r₂))
              rxx (m1 Fa s x δᵣ r₁ r₂ rxx) }

  flreflT : {Γ : Cx} {A : TyS Γ} {a : TmS Γ A} → FLC Γ → FLT A → FLTm a → FLTm (reflTˢ a)
  flreflT {Γ} {A} {a} C T Fa = record
    { m0₁ = λ x γ r → ≅tr (≅sym (coe≅ _ _)) (reflC (t0₁ T x γ r) (m0₁ Fa x γ r))
    ; m0₂ = λ x γ r → ≅tr (≅sym (coe≅ _ _)) (reflC (t0₂ T x γ r) (m0₂ Fa x γ r))
    ; m1  = λ c x γᵣ r₁ r₂ rxx →
        ≅tr (≅sym (coe≅ _ _)) (reflC (t1 T c x _ _ γᵣ _ _ r₁ r₂ rxx (m0₁ Fa _ _ r₁) (m0₂ Fa _ _ r₂)) (m1 Fa c x γᵣ r₁ r₂ rxx)) }
