{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- At an edge, coercion along a conversion, λ-abstraction, and its inverse
-- mean the same in the model as in the naturality relation.
--
-- For coercions, the conversions are never inspected: the model coerces the
-- term's labels, the interpretation and the naturality relation coerce along
-- the outer equality of Syntax.Base (coeS≅).  λ and its inverse are ≅lam and
-- ≅app at related domains.
------------------------------------------------------------------------

module Cayley.Comparison.Model.Triangle.Step02 where

open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
open import Agda.Builtin.Unit
open import Cayley.Comparison.DependentSide.Tower using ()
open import Cayley.Correctness.Syntax.RelationalModel using () renaming (rx to rxR)
import Cayley.Correctness.Syntax.Base as Sy
open import Cayley.Comparison.Model.Nerve.Base using (module NvIx)
open NvIx
open import Cayley.Comparison.Model.Nerve.Coercions using (TlmTy)
open import Cayley.Comparison.Naturality.Triangles.Generic using (Tri)
open import Cayley.Comparison.DependentSide.Tower using (Thᵉ)
open import Cayley.Comparison.Model.Triangle.Generic
open import Cayley.Comparison.Model.Triangle.EdgeStatement

module FLL {Ob₁ Ob₂ Ob₃ : Set} (ι₁ : Ob₁ → Ob₂) (ι₂ : Ob₂ → Ob₃)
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

  flcoe : {Γ : Cx} {A B : TyS Γ} {e : M._≈ᴹ_ {cM Γ} (tM A) (tM B)} {e₁ : t₁ A Sy.≡ᶠ t₁ B} {e₂ : t₂ A Sy.≡ᶠ t₂ B}
          {eᴺ : tR A Sy.≡ᶠ rxR e₁ e₂ (tR B)} {t : TmS Γ A} → FLTm t → FLTm (coeˢ {Γ} {A} {B} e e₁ e₂ eᴺ t)
  flcoe Ft = record
    { m0₁ = λ x γ r → ≅tr (≅sym (coe≅ _ _)) (≅tr (m0₁ Ft x γ r) (coeS≅ _ _))
    ; m0₂ = λ x γ r → ≅tr (≅sym (coe≅ _ _)) (≅tr (m0₂ Ft x γ r) (coeS≅ _ _))
    ; m1  = λ s x γᵣ r₁ r₂ rxx → ≅tr (≅sym (coe≅ _ _)) (≅tr (≅sym (coe≅ _ _)) (≅tr (m1 Ft s x γᵣ r₁ r₂ rxx) (coeS≅ _ _))) }

  fllam : {Γ : Cx} {A : TyS Γ} {B : TyS (Γ ▷ˢ A)} {t : TmS (Γ ▷ˢ A) B} → FLC Γ → FLT A → FLT B → FLTm t
        → FLTm (lamˢ {Γ} {A} {B} t)
  fllam {Γ} {A} {B} {t} C TA TB Ft = record
    { m0₁ = λ x γ r → ≅lam (t0₁ TA x γ r) (λ a a' ra → t0₁ TB (x , a) (γ , a') (≅pair (c0₁ C) (t0₁ TA) r ra))
                           (λ a a' ra → m0₁ Ft (x , a) (γ , a') (≅pair (c0₁ C) (t0₁ TA) r ra))
    ; m0₂ = λ x γ r → ≅lam (t0₂ TA x γ r) (λ a a' ra → t0₂ TB (x , a) (γ , a') (≅pair (c0₂ C) (t0₂ TA) r ra))
                           (λ a a' ra → m0₂ Ft (x , a) (γ , a') (≅pair (c0₂ C) (t0₂ TA) r ra))
    ; m1  = λ s x {γ₁} {γ₂} γᵣ r₁ r₂ rxx →
        let e₁ = λ {a₁} {b₁} (ra₁ : a₁ ≅ᶠ b₁) → ≅pair (c0₁ C) (t0₁ TA) r₁ ra₁
            e₂ = λ {a₂} {b₂} (ra₂ : a₂ ≅ᶠ b₂) → ≅pair (c0₂ C) (t0₂ TA) r₂ ra₂
            eₓ = λ a₁ a₂ b₁ b₂ ra₁ ra₂ {aᵣ} {bᵣ} (raᵣ : aᵣ ≅ᶠ bᵣ) →
                   ≅pair (c1 C s γ₁ γ₂ r₁ r₂) (λ x' γᵣ' rx' → t1 TA s x' a₁ a₂ γᵣ' b₁ b₂ r₁ r₂ rx' ra₁ ra₂) rxx raᵣ
            f₁ = λ a₁ → Tm0 t v₁ (lb₁ Γ s , a₁)
            f₂ = λ a₂ → Tm0 t v₂ (lb₂ Γ s , a₂)
            g₁ = λ b₁ → m₁ t (γ₁ , b₁)
            g₂ = λ b₂ → m₂ t (γ₂ , b₂)
        in
        ≅lam (t0₁ TA _ _ r₁)
             (λ a₁ b₁ ra₁ → ΠC (t0₂ TA _ _ r₂) λ a₂ b₂ ra₂ → ΠC (t1 TA s x a₁ a₂ γᵣ b₁ b₂ r₁ r₂ rxx ra₁ ra₂) λ aᵣ bᵣ raᵣ →
                t1 TB (s , (tt , (a₁ , (a₂ , tt)))) (x , aᵣ) (f₁ a₁) (f₂ a₂) (γᵣ , bᵣ) (g₁ b₁) (g₂ b₂)
                   (e₁ ra₁) (e₂ ra₂) (eₓ a₁ a₂ b₁ b₂ ra₁ ra₂ raᵣ)
                   (m0₁ Ft _ _ (e₁ ra₁)) (m0₂ Ft _ _ (e₂ ra₂)))
             λ a₁ b₁ ra₁ →
        ≅lam (t0₂ TA _ _ r₂)
             (λ a₂ b₂ ra₂ → ΠC (t1 TA s x a₁ a₂ γᵣ b₁ b₂ r₁ r₂ rxx ra₁ ra₂) λ aᵣ bᵣ raᵣ →
                t1 TB (s , (tt , (a₁ , (a₂ , tt)))) (x , aᵣ) (f₁ a₁) (f₂ a₂) (γᵣ , bᵣ) (g₁ b₁) (g₂ b₂)
                   (e₁ ra₁) (e₂ ra₂) (eₓ a₁ a₂ b₁ b₂ ra₁ ra₂ raᵣ)
                   (m0₁ Ft _ _ (e₁ ra₁)) (m0₂ Ft _ _ (e₂ ra₂)))
             λ a₂ b₂ ra₂ →
        ≅lam (t1 TA s x a₁ a₂ γᵣ b₁ b₂ r₁ r₂ rxx ra₁ ra₂)
             (λ aᵣ bᵣ raᵣ → t1 TB (s , (tt , (a₁ , (a₂ , tt)))) (x , aᵣ) (f₁ a₁) (f₂ a₂) (γᵣ , bᵣ) (g₁ b₁) (g₂ b₂)
                   (e₁ ra₁) (e₂ ra₂) (eₓ a₁ a₂ b₁ b₂ ra₁ ra₂ raᵣ)
                   (m0₁ Ft _ _ (e₁ ra₁)) (m0₂ Ft _ _ (e₂ ra₂)))
             λ aᵣ bᵣ raᵣ → m1 Ft (s , (tt , (a₁ , (a₂ , tt)))) (x , aᵣ) (γᵣ , bᵣ) (e₁ ra₁) (e₂ ra₂) (eₓ a₁ a₂ b₁ b₂ ra₁ ra₂ raᵣ) }

  flunlam : {Γ : Cx} {A : TyS Γ} {B : TyS (Γ ▷ˢ A)} {t : TmS Γ (Πˢ A B)} → FLC Γ → FLT A → FLT B → FLTm t
          → FLTm (unlamˢ {Γ} {A} {B} t)
  flunlam {Γ} {A} {B} {t} C TA TB Ft = record
    { m0₁ = λ { (x , a) (γ , b) r →
        let rx = ≅fst (c0₁ C) (t0₁ TA) r ; ra = ≅snd (c0₁ C) (t0₁ TA) r in
        ≅app (t0₁ TA x γ rx) (λ a a' ra' → t0₁ TB (x , a) (γ , a') (≅pair (c0₁ C) (t0₁ TA) rx ra')) (m0₁ Ft x γ rx) ra }
    ; m0₂ = λ { (x , a) (γ , b) r →
        let rx = ≅fst (c0₂ C) (t0₂ TA) r ; ra = ≅snd (c0₂ C) (t0₂ TA) r in
        ≅app (t0₂ TA x γ rx) (λ a a' ra' → t0₂ TB (x , a) (γ , a') (≅pair (c0₂ C) (t0₂ TA) rx ra')) (m0₂ Ft x γ rx) ra }
    ; m1  = λ { (s , (_ , (a₁ , (a₂ , _)))) (x , aᵣ) {γ₁ , b₁} {γ₂ , b₂} (γᵣ , bᵣ) r₁ r₂ rxx →
        let e₁ = ≅fst (c0₁ C) (t0₁ TA) r₁ ; e₂ = ≅fst (c0₂ C) (t0₂ TA) r₂
            ea₁ = ≅snd (c0₁ C) (t0₁ TA) r₁ ; ea₂ = ≅snd (c0₂ C) (t0₂ TA) r₂
            P = c1 C s γ₁ γ₂ e₁ e₂
            Q = λ x' γᵣ' rx' → t1 TA s x' a₁ a₂ γᵣ' b₁ b₂ e₁ e₂ rx' ea₁ ea₂
            ex = ≅fst P Q rxx ; eaᵣ = ≅snd P Q rxx
            f₁ = Tm0 t v₁ (lb₁ Γ s) ; f₂ = Tm0 t v₂ (lb₂ Γ s)
            g₁ = m₁ t γ₁ ; g₂ = m₂ t γ₂
            eB = λ {c₁} {d₁} {c₂} {d₂} (rc₁ : c₁ ≅ᶠ d₁) (rc₂ : c₂ ≅ᶠ d₂) {cᵣ} {dᵣ} (rcᵣ : cᵣ ≅ᶠ dᵣ) →
                   t1 TB (s , (tt , (c₁ , (c₂ , tt)))) (x , cᵣ) (f₁ c₁) (f₂ c₂) (γᵣ , dᵣ) (g₁ d₁) (g₂ d₂)
                      (≅pair (c0₁ C) (t0₁ TA) e₁ rc₁) (≅pair (c0₂ C) (t0₂ TA) e₂ rc₂)
                      (≅pair P (λ x' γᵣ' rx' → t1 TA s x' c₁ c₂ γᵣ' d₁ d₂ e₁ e₂ rx' rc₁ rc₂) ex rcᵣ)
                      (≅app (t0₁ TA _ _ e₁) (λ a a' ra' → t0₁ TB (lb₁ Γ s , a) (γ₁ , a') (≅pair (c0₁ C) (t0₁ TA) e₁ ra')) (m0₁ Ft _ _ e₁) rc₁)
                      (≅app (t0₂ TA _ _ e₂) (λ a a' ra' → t0₂ TB (lb₂ Γ s , a) (γ₂ , a') (≅pair (c0₂ C) (t0₂ TA) e₂ ra')) (m0₂ Ft _ _ e₂) rc₂)
        in
        ≅app (t1 TA s x a₁ a₂ γᵣ b₁ b₂ e₁ e₂ ex ea₁ ea₂) (λ cᵣ dᵣ rcᵣ → eB ea₁ ea₂ rcᵣ)
          (≅app (t0₂ TA _ _ e₂) (λ c₂ d₂ rc₂ → ΠC (t1 TA s x a₁ c₂ γᵣ b₁ d₂ e₁ e₂ ex ea₁ rc₂) λ cᵣ dᵣ rcᵣ → eB ea₁ rc₂ rcᵣ)
            (≅app (t0₁ TA _ _ e₁) (λ c₁ d₁ rc₁ → ΠC (t0₂ TA _ _ e₂) λ c₂ d₂ rc₂ →
                                      ΠC (t1 TA s x c₁ c₂ γᵣ d₁ d₂ e₁ e₂ ex rc₁ rc₂) λ cᵣ dᵣ rcᵣ → eB rc₁ rc₂ rcᵣ)
                  (m1 Ft s x γᵣ e₁ e₂ ex) ea₁) ea₂) eaᵣ } }
