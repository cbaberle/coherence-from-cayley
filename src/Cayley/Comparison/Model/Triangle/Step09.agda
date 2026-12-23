{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- At the triangle, coercion along a conversion means the same in the model
-- as in the ternary relation.
--
--   coeˢ     the d = 2 semantic constructor (not in Triangle.Statement): the
--            model's coe, Interp's three, NatI's three (as
--            Triangle.EdgeStatement's coeˢ at each edge, so the projections
--            π01, π12, π02 are judgmental) and NatTri's (Triangles.Main: the
--            value coerced along hapT of the triangle equation, over rxT);
--   flcoe    the conversions are never inspected: the model coerces the
--            term's labels, Interp, NatI and NatTri along Syntax.Base's
--            outer equality (coeS≅).  The edge parts are Triangle.Step02's.
------------------------------------------------------------------------

module Cayley.Comparison.Model.Triangle.Step09 where

open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
open import Agda.Builtin.Unit
open import Cayley.Comparison.Model.Nerve.Base using (module NvIx)
open NvIx
open import Cayley.Comparison.Model.Nerve.Coercions using (TlmTy)
open import Cayley.Comparison.Naturality.Triangles.Generic using (Tri ; rxT ; hapT)
open import Cayley.Correctness.Syntax.RelationalModel using (hap5) renaming (rx to rxR)
import Cayley.Correctness.Syntax.Base as Sy
open import Cayley.Comparison.Model.Triangle.Generic
open import Cayley.Comparison.Model.Triangle.Statement
import Cayley.Comparison.Model.Triangle.Step02 as EL

module FL2Cv {Ob₁ Ob₂ Ob₃ : Set} (ι₁ : Ob₁ → Ob₂) (ι₂ : Ob₂ → Ob₃)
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
  module L01 = EL.FLL ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm e01
  module L12 = EL.FLL ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm e12
  module L02 = EL.FLL ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm e02

  coeˢ : {Γ : Cx} {A B : TyS Γ} (e : M._≈ᴹ_ {cM Γ} (tM A) (tM B))
         (e₁ : t₁ A Sy.≡ᶠ t₁ B) (e₂ : t₂ A Sy.≡ᶠ t₂ B) (e₃ : t₃ A Sy.≡ᶠ t₃ B)
         (e₁₂ : t₁₂ A Sy.≡ᶠ rxR e₁ e₂ (t₁₂ B)) (e₂₃ : t₂₃ A Sy.≡ᶠ rxR e₂ e₃ (t₂₃ B)) (e₁₃ : t₁₃ A Sy.≡ᶠ rxR e₁ e₃ (t₁₃ B))
         (eᵀ : tT A Sy.≡ᶠ rxT e₁ e₂ e₃ e₁₂ e₂₃ e₁₃ (tT B))
       → TmS Γ A → TmS Γ B
  coeˢ {Γ} {A} {B} e e₁ e₂ e₃ e₁₂ e₂₃ e₁₃ eᵀ t =
    tmˢ (M.coeᴹ {cM Γ} {tM A} {tM B} e (mM t))
        (λ γ → Sy.coeᶠ (Sy.hap e₁ γ) (m₁ t γ)) (λ γ → Sy.coeᶠ (Sy.hap e₂ γ) (m₂ t γ)) (λ γ → Sy.coeᶠ (Sy.hap e₃ γ) (m₃ t γ))
        (λ γ₁ γ₂ γᵣ → Sy.coeᶠ (hap5 e₁₂ γ₁ γ₂ γᵣ (m₁ t γ₁) (m₂ t γ₂)) (m₁₂ t γ₁ γ₂ γᵣ))
        (λ γ₁ γ₂ γᵣ → Sy.coeᶠ (hap5 e₂₃ γ₁ γ₂ γᵣ (m₂ t γ₁) (m₃ t γ₂)) (m₂₃ t γ₁ γ₂ γᵣ))
        (λ γ₁ γ₂ γᵣ → Sy.coeᶠ (hap5 e₁₃ γ₁ γ₂ γᵣ (m₁ t γ₁) (m₃ t γ₂)) (m₁₃ t γ₁ γ₂ γᵣ))
        (λ γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃ γᵀ →
           Sy.coeᶠ (hapT eᵀ γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃ γᵀ (m₁ t γ₁) (m₂ t γ₂) (m₃ t γ₃)
                         (m₁₂ t γ₁ γ₂ γ₁₂) (m₂₃ t γ₂ γ₃ γ₂₃) (m₁₃ t γ₁ γ₃ γ₁₃))
                   (mT t γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃ γᵀ))

  flcoe : {Γ : Cx} {A B : TyS Γ} {e : M._≈ᴹ_ {cM Γ} (tM A) (tM B)}
          {e₁ : t₁ A Sy.≡ᶠ t₁ B} {e₂ : t₂ A Sy.≡ᶠ t₂ B} {e₃ : t₃ A Sy.≡ᶠ t₃ B}
          {e₁₂ : t₁₂ A Sy.≡ᶠ rxR e₁ e₂ (t₁₂ B)} {e₂₃ : t₂₃ A Sy.≡ᶠ rxR e₂ e₃ (t₂₃ B)} {e₁₃ : t₁₃ A Sy.≡ᶠ rxR e₁ e₃ (t₁₃ B)}
          {eᵀ : tT A Sy.≡ᶠ rxT e₁ e₂ e₃ e₁₂ e₂₃ e₁₃ (tT B)} {t : TmS Γ A}
        → FLTm t → FLTm (coeˢ {Γ} {A} {B} e e₁ e₂ e₃ e₁₂ e₂₃ e₁₃ eᵀ t)
  flcoe {Γ} {A} {B} {e} {e₁} {e₂} {e₃} {e₁₂} {e₂₃} {e₁₃} {eᵀ} {t} Ft = record
    { m01 = L01.flcoe {π01 Γ} {πT01 A} {πT01 B} {e} {e₁} {e₂} {e₁₂} {πm01 t} (m01 Ft)
    ; m12 = L12.flcoe {π12 Γ} {πT12 A} {πT12 B} {e} {e₂} {e₃} {e₂₃} {πm12 t} (m12 Ft)
    ; m02 = L02.flcoe {π02 Γ} {πT02 A} {πT02 B} {e} {e₁} {e₃} {e₁₃} {πm02 t} (m02 Ft)
    ; m2  = λ s x γᵀ R rxx →
        ≅tr (≅sym (coe≅ _ _)) (≅tr (≅sym (coe≅ _ _)) (≅tr (m2 Ft s x γᵀ R rxx) (coeS≅ _ _))) }
