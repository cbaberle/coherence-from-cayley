{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- At an edge, applying the label of a Π-boundary in the model is applying
-- the naturality relation's function.
--
-- FL₁ and FL₂ are the agreement at an edge and at the triangle
-- (Triangle.Statement).
--
--   appΠ1   if the edge label fe of a Π A B boundary is related to a
--           semantic edge value ge (over related vertex values f₁ ≅ g₁,
--           f₂ ≅ g₂, related closures), then fe a₁ a₂ aᵣ ≅ ge b₁ b₂ bᵣ
--           at related arguments: three ≅app at the domains t0₁, t0₂,
--           t1 of A, the codomain being FL₁'s t1 of B (as in FL₁'s Π
--           clause).  FL₂'s Π clause (Triangle.Step26) uses it at e01, e12
--           and e02 for the edge values of app∗, whose edge layer applies
--           the boundary's edge labels to the restricted A-boundary.
------------------------------------------------------------------------

module Cayley.Comparison.Model.Triangle.Step25 where

open import Agda.Builtin.Sigma
open import Agda.Builtin.Unit
open import Cayley.Comparison.DependentSide.Tower using (_≡ᶠ_ ; Thᵉ)
open import Cayley.Comparison.Model.Nerve.Base using (module NvIx)
open NvIx
open import Cayley.Comparison.Model.Nerve.Coercions using (TlmTy)
open import Cayley.Comparison.Naturality.Triangles.Generic using (Tri)
open import Cayley.Comparison.Model.Triangle.Generic
open import Cayley.Comparison.Model.Triangle.EdgeStatement

module FL2PiE {Ob₁ Ob₂ Ob₃ : Set} (ι₁ : Ob₁ → Ob₂) (ι₂ : Ob₂ → Ob₃)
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

  module _ {Γ : Cx} {A : TyS Γ} {B : TyS (Γ ▷ˢ A)} (C : FLC Γ) (TA : FLT A) (TB : FLT B)
           (s : C1s Γ) (x : C1x Γ s) {f₁ : T0 (Πˢ A B) v₁ (lb₁ Γ s)} {f₂ : T0 (Πˢ A B) v₂ (lb₂ Γ s)}
           {γ₁ : c₁ Γ} {γ₂ : c₂ Γ} (γᵣ : cR Γ γ₁ γ₂) {g₁ : t₁ (Πˢ A B) γ₁} {g₂ : t₂ (Πˢ A B) γ₂}
           (r₁ : lb₁ Γ s ≅ᶠ γ₁) (r₂ : lb₂ Γ s ≅ᶠ γ₂) (rx : x ≅ᶠ γᵣ) (rf₁ : f₁ ≅ᶠ g₁) (rf₂ : f₂ ≅ᶠ g₂) where

    -- The codomain: FL₁'s t1 of B at the extended closure.
    Cod : (a : T0 A v₁ (lb₁ Γ s)) (a' : T0 A v₂ (lb₂ Γ s)) (aᵣ : T1 A s x a a')
          (b : t₁ A γ₁) (b' : t₂ A γ₂) (bᵣ : tR A γ₁ γ₂ γᵣ b b')
        → a ≅ᶠ b → a' ≅ᶠ b' → aᵣ ≅ᶠ bᵣ
        → T1 B (s , (tt , (a , (a' , tt)))) (x , aᵣ) (f₁ a) (f₂ a') ≡ᶠ tR B (γ₁ , b) (γ₂ , b') (γᵣ , bᵣ) (g₁ b) (g₂ b')
    Cod a a' aᵣ b b' bᵣ ra ra' raᵣ =
      t1 TB (s , (tt , (a , (a' , tt)))) (x , aᵣ) (f₁ a) (f₂ a') (γᵣ , bᵣ) (g₁ b) (g₂ b')
         (≅pair (c0₁ C) (t0₁ TA) r₁ ra) (≅pair (c0₂ C) (t0₂ TA) r₂ ra')
         (≅pair (c1 C s γ₁ γ₂ r₁ r₂) (λ x' γ' rx' → t1 TA s x' a a' γ' b b' r₁ r₂ rx' ra ra') rx raᵣ)
         (≅app (t0₁ TA _ _ r₁) (λ a₀ b₀ r → t0₁ TB (lb₁ Γ s , a₀) (γ₁ , b₀) (≅pair (c0₁ C) (t0₁ TA) r₁ r)) rf₁ ra)
         (≅app (t0₂ TA _ _ r₂) (λ a₀ b₀ r → t0₂ TB (lb₂ Γ s , a₀) (γ₂ , b₀) (≅pair (c0₂ C) (t0₂ TA) r₂ r)) rf₂ ra')

    appΠ1 : {fe : T1 (Πˢ A B) s x f₁ f₂} {ge : tR (Πˢ A B) γ₁ γ₂ γᵣ g₁ g₂} → fe ≅ᶠ ge
          → {a₁ : T0 A v₁ (lb₁ Γ s)} {b₁ : t₁ A γ₁} (ra₁ : a₁ ≅ᶠ b₁) {a₂ : T0 A v₂ (lb₂ Γ s)} {b₂ : t₂ A γ₂} (ra₂ : a₂ ≅ᶠ b₂)
            {aᵣ : T1 A s x a₁ a₂} {bᵣ : tR A γ₁ γ₂ γᵣ b₁ b₂} → aᵣ ≅ᶠ bᵣ
          → fe a₁ a₂ aᵣ ≅ᶠ ge b₁ b₂ bᵣ
    appΠ1 rfe {a₁} {b₁} ra₁ {a₂} {b₂} ra₂ raᵣ =
      ≅app (t1 TA s x a₁ a₂ γᵣ b₁ b₂ r₁ r₂ rx ra₁ ra₂) (λ aᵣ bᵣ r → Cod a₁ a₂ aᵣ b₁ b₂ bᵣ ra₁ ra₂ r)
           (≅app (t0₂ TA _ _ r₂)
                 (λ a b ra → ΠC (t1 TA s x a₁ a γᵣ b₁ b r₁ r₂ rx ra₁ ra) (λ aᵣ bᵣ r → Cod a₁ a aᵣ b₁ b bᵣ ra₁ ra r))
                 (≅app (t0₁ TA _ _ r₁)
                       (λ a b ra → ΠC (t0₂ TA _ _ r₂) (λ a' b' ra' →
                                   ΠC (t1 TA s x a a' γᵣ b b' r₁ r₂ rx ra ra') (λ aᵣ bᵣ r → Cod a a' aᵣ b b' bᵣ ra ra' r)))
                       rfe ra₁)
                 ra₂)
           raᵣ
