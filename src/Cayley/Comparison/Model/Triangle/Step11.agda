{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- At an edge, J means the same in the model as in the naturality relation.
--
-- At the vertices the label is the interpretation's Jstd, at the edge the
-- naturality relation's JR (Model.J).  The clause is JstdC and JRC
-- (Triangle.Generic) at related arguments; the bases are coercions of the
-- given term's labels on both sides, and the conversions are never
-- inspected.
------------------------------------------------------------------------

module Cayley.Comparison.Model.Triangle.Step11 where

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
open import Cayley.Comparison.Model.Triangle.Step03
open import Cayley.Comparison.Model.Triangle.Step10

module FLJ {Ob₁ Ob₂ Ob₃ : Set} (ι₁ : Ob₁ → Ob₂) (ι₂ : Ob₂ → Ob₃)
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
  open FLI ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm ed

  flJc : {Γ : Cx} {A : TyS Γ} {a : TmS Γ A} {C : TyS ((Γ ▷ˢ A) ▷ˢ IdVˢ A a)} {D : TyS Γ}
         {e : M._≈ᴹ_ {cM Γ} (tM D) (tM (C [ reflVˢ a ]ˢ))} {e₁ : t₁ D Sy.≡ᶠ t₁ (C [ reflVˢ a ]ˢ)}
         {e₂ : t₂ D Sy.≡ᶠ t₂ (C [ reflVˢ a ]ˢ)} {eᴺ : tR D Sy.≡ᶠ rxR e₁ e₂ (tR (C [ reflVˢ a ]ˢ))} {d : TmS Γ D}
       → FLC Γ → FLT A → FLTm a → FLT C → FLTm d → FLTm (Jˢ a C e e₁ e₂ eᴺ d)
  flJc {Γ} {A} {a} {C} {D} {eC} {eC₁} {eC₂} {eCᴺ} {d} CΓ TA Fa TC Fd = record { m0₁ = m0₁' ; m0₂ = m0₂' ; m1 = m1' }
    where
      J = Jˢ a C eC eC₁ eC₂ eCᴺ d
      ΓAV = (Γ ▷ˢ A) ▷ˢ IdVˢ A a
      TIV = flIdV CΓ TA Fa
      CΓA = fl▷ CΓ TA
      m0₁' : (x : C0 ΓAV v₁) (γ : c₁ ΓAV) → x ≅ᶠ γ → Tm0 J v₁ x ≅ᶠ m₁ J γ
      m0₁' ((x₀ , z) , q) ((γ , z') , q') r =
        let rA = ≅fst (c0₁ CΓA) (t0₁ TIV) r
            e₀ = ≅fst (c0₁ CΓ) (t0₁ TA) rA
        in JstdC (t0₁ TA _ _ e₀) (m0₁ Fa _ _ e₀) (λ y y' ey p p' ep → t0₁ TC ((x₀ , y) , p) ((γ , y') , p') (≅pair (c0₁ CΓA) (t0₁ TIV) (≅pair (c0₁ CΓ) (t0₁ TA) e₀ ey) ep))
                 (≅tr (≅sym (coe≅ _ _)) (≅tr (m0₁ Fd x₀ γ e₀) (coeS≅ _ _)))
                 (≅snd (c0₁ CΓ) (t0₁ TA) rA) (≅snd (c0₁ CΓA) (t0₁ TIV) r)
      m0₂' : (x : C0 ΓAV v₂) (γ : c₂ ΓAV) → x ≅ᶠ γ → Tm0 J v₂ x ≅ᶠ m₂ J γ
      m0₂' ((x₀ , z) , q) ((γ , z') , q') r =
        let rA = ≅fst (c0₂ CΓA) (t0₂ TIV) r
            e₀ = ≅fst (c0₂ CΓ) (t0₂ TA) rA
        in JstdC (t0₂ TA _ _ e₀) (m0₂ Fa _ _ e₀) (λ y y' ey p p' ep → t0₂ TC ((x₀ , y) , p) ((γ , y') , p') (≅pair (c0₂ CΓA) (t0₂ TIV) (≅pair (c0₂ CΓ) (t0₂ TA) e₀ ey) ep))
                 (≅tr (≅sym (coe≅ _ _)) (≅tr (m0₂ Fd x₀ γ e₀) (coeS≅ _ _)))
                 (≅snd (c0₂ CΓ) (t0₂ TA) rA) (≅snd (c0₂ CΓA) (t0₂ TIV) r)
      m1' : (s : C1s ΓAV) (x : C1x ΓAV s) {γ₁ : c₁ ΓAV} {γ₂ : c₂ ΓAV} (γᵣ : cR ΓAV γ₁ γ₂)
          → lb₁ ΓAV s ≅ᶠ γ₁ → lb₂ ΓAV s ≅ᶠ γ₂ → x ≅ᶠ γᵣ → Tm1 J s x ≅ᶠ mR J γ₁ γ₂ γᵣ
      m1' ((c , (_ , (z₁ , (z₂ , _)))) , (_ , (q₁ , (q₂ , _)))) ((x₀ , zᵣ) , qᵣ) {(g₁ , z₁') , q₁'} {(g₂ , z₂') , q₂'}
          ((γᵣ₀ , zᵣ') , qᵣ') r₁ r₂ rxx =
        JRC (t0₁ TA _ _ e₁) (t0₂ TA _ _ e₂) (λ a₁ a₁' a₂ a₂' ra₁ ra₂ → t1 TA c x₀ a₁ a₂ γᵣ₀ a₁' a₂' e₁ e₂ ex₀ ra₁ ra₂)
            (m0₁ Fa _ _ e₁) (m0₂ Fa _ _ e₂) (m1 Fa c x₀ γᵣ₀ e₁ e₂ ex₀)
            (λ y y' ey p p' ep → t0₁ TC ((lb₁ Γ c , y) , p) ((g₁ , y') , p') (≅pair (c0₁ CΓA) (t0₁ TIV) (≅pair (c0₁ CΓ) (t0₁ TA) e₁ ey) ep))
            (λ y y' ey p p' ep → t0₂ TC ((lb₂ Γ c , y) , p) ((g₂ , y') , p') (≅pair (c0₂ CΓA) (t0₂ TIV) (≅pair (c0₂ CΓ) (t0₂ TA) e₂ ey) ep))
            (λ y₁ y₁' ey₁ y₂ y₂' ey₂ yᵣ yᵣ' eyᵣ p₁ p₁' ep₁ p₂ p₂' ep₂ pᵣ pᵣ' epᵣ k₁ k₁' ek₁ k₂ k₂' ek₂ →
               t1 TC ((c , (tt , (y₁ , (y₂ , tt)))) , (tt , (p₁ , (p₂ , tt)))) ((x₀ , yᵣ) , pᵣ) k₁ k₂ ((γᵣ₀ , yᵣ') , pᵣ') k₁' k₂'
                  (≅pair (c0₁ CΓA) (t0₁ TIV) (≅pair (c0₁ CΓ) (t0₁ TA) e₁ ey₁) ep₁)
                  (≅pair (c0₂ CΓA) (t0₂ TIV) (≅pair (c0₂ CΓ) (t0₂ TA) e₂ ey₂) ep₂)
                  (≅pair (c1 CΓA (c , (tt , (y₁ , (y₂ , tt)))) (g₁ , y₁') (g₂ , y₂')
                              (≅pair (c0₁ CΓ) (t0₁ TA) e₁ ey₁) (≅pair (c0₂ CΓ) (t0₂ TA) e₂ ey₂))
                         (λ x' γ' r' → t1 TIV (c , (tt , (y₁ , (y₂ , tt)))) x' p₁ p₂ γ' p₁' p₂'
                                          (≅pair (c0₁ CΓ) (t0₁ TA) e₁ ey₁) (≅pair (c0₂ CΓ) (t0₂ TA) e₂ ey₂) r' ep₁ ep₂)
                         (≅pair (c1 CΓ c g₁ g₂ e₁ e₂) (λ x' γ' r' → t1 TA c x' y₁ y₂ γ' y₁' y₂' e₁ e₂ r' ey₁ ey₂) ex₀ eyᵣ) epᵣ)
                  ek₁ ek₂)
            (≅tr (≅sym (coe≅ _ _)) (≅tr (m0₁ Fd _ _ e₁) (coeS≅ _ _)))
            (≅tr (≅sym (coe≅ _ _)) (≅tr (m0₂ Fd _ _ e₂) (coeS≅ _ _)))
            (≅tr (≅sym (coe≅ _ _)) (≅tr (≅sym (coe≅ _ _)) (≅tr (m1 Fd c x₀ γᵣ₀ e₁ e₂ ex₀) (coeS≅ _ _))))
            ez₁ ez₂ ezᵣ (≅snd (c0₁ CΓA) (t0₁ TIV) r₁) (≅snd (c0₂ CΓA) (t0₂ TIV) r₂) eqᵣ
        where
          rA₁ = ≅fst (c0₁ CΓA) (t0₁ TIV) r₁
          rA₂ = ≅fst (c0₂ CΓA) (t0₂ TIV) r₂
          e₁ = ≅fst (c0₁ CΓ) (t0₁ TA) rA₁
          e₂ = ≅fst (c0₂ CΓ) (t0₂ TA) rA₂
          ez₁ = ≅snd (c0₁ CΓ) (t0₁ TA) rA₁
          ez₂ = ≅snd (c0₂ CΓ) (t0₂ TA) rA₂
          PA = c1 CΓA (c , (tt , (z₁ , (z₂ , tt)))) (g₁ , z₁') (g₂ , z₂') rA₁ rA₂
          QA = λ x' γ' r' → t1 TIV (c , (tt , (z₁ , (z₂ , tt)))) x' q₁ q₂ γ' q₁' q₂' rA₁ rA₂ r'
                                (≅snd (c0₁ CΓA) (t0₁ TIV) r₁) (≅snd (c0₂ CΓA) (t0₂ TIV) r₂)
          rxA = ≅fst PA QA rxx
          P0 = c1 CΓ c g₁ g₂ e₁ e₂
          Q0 = λ x' γ' r' → t1 TA c x' z₁ z₂ γ' z₁' z₂' e₁ e₂ r' ez₁ ez₂
          ex₀ = ≅fst P0 Q0 rxA
          ezᵣ = ≅snd P0 Q0 rxA
          eqᵣ = ≅snd PA QA rxx
