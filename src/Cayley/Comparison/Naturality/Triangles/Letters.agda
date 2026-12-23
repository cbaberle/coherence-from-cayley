{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- The ternary relation at arrows: a relation on triangles of arrows, closed
-- under composition, lying over the three relations of arrows.
--
-- The data are three graphs with compositions, maps of objects ι₁ : Ob₁ →
-- Ob₂ and ι₂ : Ob₂ → Ob₃, letter relations S₁ (along ι₁), S₂ (along ι₂), and
-- S₁₃ (along ι₂ ∘ ι₁), each closed under composition, and a ternary relation
-- Tl over them, also closed under composition (Tlm).  None of them needs to
-- be functional or full.  Here are the hom clause (homT: Tl at refl object
-- paths), composition (compT: Tlm), and the lemmas for the conversions that
-- mention hom (hom[], ·C, ·[]), with seven sides.
------------------------------------------------------------------------

module Cayley.Comparison.Naturality.Triangles.Letters where

open import Agda.Primitive
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
open import Agda.Builtin.Unit
open import Cayley.Correctness.Syntax.Base
open import Cayley.Correctness.Syntax.RelationalModel
open import Cayley.Comparison.Naturality.Relation
open import Cayley.Comparison.Naturality.Triangles.Generic
open import Cayley.Comparison.Naturality.Triangles.Objects

module HomT {Ob₁ Ob₂ Ob₃ : Set} (ι₁ : Ob₁ → Ob₂) (ι₂ : Ob₂ → Ob₃)
            (H₁ : Ob₁ → Ob₁ → Set) (H₂ : Ob₂ → Ob₂ → Set) (H₃ : Ob₃ → Ob₃ → Set)
            (m₁ : (a b c : Ob₁) → H₁ b c → H₁ a b → H₁ a c) (m₂ : (a b c : Ob₂) → H₂ b c → H₂ a b → H₂ a c)
            (m₃ : (a b c : Ob₃) → H₃ b c → H₃ a b → H₃ a c)
            (S₁ : (a b : Ob₁) → H₁ a b → H₂ (ι₁ a) (ι₁ b) → Set)
            (Sm₁ : (a b c : Ob₁) {g' : H₁ b c} {g : H₂ (ι₁ b) (ι₁ c)} {f' : H₁ a b} {f : H₂ (ι₁ a) (ι₁ b)}
                 → S₁ b c g' g → S₁ a b f' f → S₁ a c (m₁ a b c g' f') (m₂ (ι₁ a) (ι₁ b) (ι₁ c) g f))
            (S₂ : (a b : Ob₂) → H₂ a b → H₃ (ι₂ a) (ι₂ b) → Set)
            (Sm₂ : (a b c : Ob₂) {g' : H₂ b c} {g : H₃ (ι₂ b) (ι₂ c)} {f' : H₂ a b} {f : H₃ (ι₂ a) (ι₂ b)}
                 → S₂ b c g' g → S₂ a b f' f → S₂ a c (m₂ a b c g' f') (m₃ (ι₂ a) (ι₂ b) (ι₂ c) g f))
            (S₁₃ : (a b : Ob₁) → H₁ a b → H₃ (ι₂ (ι₁ a)) (ι₂ (ι₁ b)) → Set)
            (Sm₁₃ : (a b c : Ob₁) {g' : H₁ b c} {g : H₃ (ι₂ (ι₁ b)) (ι₂ (ι₁ c))} {f' : H₁ a b} {f : H₃ (ι₂ (ι₁ a)) (ι₂ (ι₁ b))}
                  → S₁₃ b c g' g → S₁₃ a b f' f → S₁₃ a c (m₁ a b c g' f') (m₃ (ι₂ (ι₁ a)) (ι₂ (ι₁ b)) (ι₂ (ι₁ c)) g f))
            (Tl : (a b : Ob₁) → Tri (S₁ a b) (S₂ (ι₁ a) (ι₁ b)) (S₁₃ a b))
            (Tlm : (a b c : Ob₁) {g₁ : H₁ b c} {g₂ : H₂ (ι₁ b) (ι₁ c)} {g₃ : H₃ (ι₂ (ι₁ b)) (ι₂ (ι₁ c))}
                   {f₁ : H₁ a b} {f₂ : H₂ (ι₁ a) (ι₁ b)} {f₃ : H₃ (ι₂ (ι₁ a)) (ι₂ (ι₁ b))}
                   {g₁₂ : S₁ b c g₁ g₂} {g₂₃ : S₂ (ι₁ b) (ι₁ c) g₂ g₃} {g₁₃ : S₁₃ b c g₁ g₃}
                   {f₁₂ : S₁ a b f₁ f₂} {f₂₃ : S₂ (ι₁ a) (ι₁ b) f₂ f₃} {f₁₃ : S₁₃ a b f₁ f₃}
                 → Tl b c g₁ g₂ g₃ g₁₂ g₂₃ g₁₃ → Tl a b f₁ f₂ f₃ f₁₂ f₂₃ f₁₃
                 → Tl a c (m₁ a b c g₁ f₁) (m₂ (ι₁ a) (ι₁ b) (ι₁ c) g₂ f₂) (m₃ (ι₂ (ι₁ a)) (ι₂ (ι₁ b)) (ι₂ (ι₁ c)) g₃ f₃)
                         (Sm₁ a b c g₁₂ f₁₂) (Sm₂ (ι₁ a) (ι₁ b) (ι₁ c) g₂₃ f₂₃) (Sm₁₃ a b c g₁₃ f₁₃)) where

  open ObjT ι₁ ι₂ public
  module N₁₂ = NatI ι₁ H₁ H₂ m₁ m₂ S₁ Sm₁
  module N₂₃ = NatI ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂
  module N₁₃ = NatI (λ a → ι₂ (ι₁ a)) H₁ H₃ m₁ m₃ S₁₃ Sm₁₃

  -- The ternary letter relation, at triangles of object paths.
  homT : {x₁ y₁ : Ob₁} {x₂ y₂ : Ob₂} {x₃ y₃ : Ob₃}
         (px₁₂ : ι₁ x₁ ≡ x₂) (px₂₃ : ι₂ x₂ ≡ x₃) (px₁₃ : ι₂ (ι₁ x₁) ≡ x₃) → TriO px₁₂ px₂₃ px₁₃
       → (py₁₂ : ι₁ y₁ ≡ y₂) (py₂₃ : ι₂ y₂ ≡ y₃) (py₁₃ : ι₂ (ι₁ y₁) ≡ y₃) → TriO py₁₂ py₂₃ py₁₃
       → Tri (N₁₂.homN px₁₂ py₁₂) (N₂₃.homN px₂₃ py₂₃) (N₁₃.homN px₁₃ py₁₃)
  homT {x} {y} refl refl _ refl refl refl _ refl = Tl x y

  -- Closure under composition, at triangles of object paths.
  compT : {a₁ b₁ c₁ : Ob₁} {a₂ b₂ c₂ : Ob₂} {a₃ b₃ c₃ : Ob₃}
          (pa₁₂ : ι₁ a₁ ≡ a₂) (pa₂₃ : ι₂ a₂ ≡ a₃) (pa₁₃ : ι₂ (ι₁ a₁) ≡ a₃) (paᵀ : TriO pa₁₂ pa₂₃ pa₁₃)
          (pb₁₂ : ι₁ b₁ ≡ b₂) (pb₂₃ : ι₂ b₂ ≡ b₃) (pb₁₃ : ι₂ (ι₁ b₁) ≡ b₃) (pbᵀ : TriO pb₁₂ pb₂₃ pb₁₃)
          (pc₁₂ : ι₁ c₁ ≡ c₂) (pc₂₃ : ι₂ c₂ ≡ c₃) (pc₁₃ : ι₂ (ι₁ c₁) ≡ c₃) (pcᵀ : TriO pc₁₂ pc₂₃ pc₁₃)
          {s₁ : H₁ b₁ c₁} {s₂ : H₂ b₂ c₂} {s₃ : H₃ b₃ c₃} {t₁ : H₁ a₁ b₁} {t₂ : H₂ a₂ b₂} {t₃ : H₃ a₃ b₃}
          {s₁₂ : N₁₂.homN pb₁₂ pc₁₂ s₁ s₂} {s₂₃ : N₂₃.homN pb₂₃ pc₂₃ s₂ s₃} {s₁₃ : N₁₃.homN pb₁₃ pc₁₃ s₁ s₃} {t₁₂ : N₁₂.homN pa₁₂ pb₁₂ t₁ t₂} {t₂₃ : N₂₃.homN pa₂₃ pb₂₃ t₂ t₃} {t₁₃ : N₁₃.homN pa₁₃ pb₁₃ t₁ t₃}
        → homT pb₁₂ pb₂₃ pb₁₃ pbᵀ pc₁₂ pc₂₃ pc₁₃ pcᵀ s₁ s₂ s₃ s₁₂ s₂₃ s₁₃ → homT pa₁₂ pa₂₃ pa₁₃ paᵀ pb₁₂ pb₂₃ pb₁₃ pbᵀ t₁ t₂ t₃ t₁₂ t₂₃ t₁₃
        → homT pa₁₂ pa₂₃ pa₁₃ paᵀ pc₁₂ pc₂₃ pc₁₃ pcᵀ (m₁ a₁ b₁ c₁ s₁ t₁) (m₂ a₂ b₂ c₂ s₂ t₂) (m₃ a₃ b₃ c₃ s₃ t₃)
               (N₁₂.compN pa₁₂ pb₁₂ pc₁₂ s₁₂ t₁₂) (N₂₃.compN pa₂₃ pb₂₃ pc₂₃ s₂₃ t₂₃) (N₁₃.compN pa₁₃ pb₁₃ pc₁₃ s₁₃ t₁₃)
  compT {a} {b} {c} refl refl _ refl refl refl _ refl refl refl _ refl sᵀ tᵀ = Tlm a b c sᵀ tᵀ

  module _ {X₁ X₂ X₃ : Set} {X₁₂ : X₁ → X₂ → Set} {X₂₃ : X₂ → X₃ → Set} {X₁₃ : X₁ → X₃ → Set} {Xᵀ : Tri X₁₂ X₂₃ X₁₃} where

    hsT : {fa₁ ga₁ : X₁ → Ob₁} {fa₂ ga₂ : X₂ → Ob₂} {fa₃ ga₃ : X₃ → Ob₃} {fb₁ gb₁ : X₁ → Ob₁} {fb₂ gb₂ : X₂ → Ob₂} {fb₃ gb₃ : X₃ → Ob₃}
          (pa₁ : fa₁ ≡ᶠ ga₁) (pa₂ : fa₂ ≡ᶠ ga₂) (pa₃ : fa₃ ≡ᶠ ga₃) (pb₁ : fb₁ ≡ᶠ gb₁) (pb₂ : fb₂ ≡ᶠ gb₂) (pb₃ : fb₃ ≡ᶠ gb₃)
          {ua₁₂ : ObjN.ObN ι₁ {Xᵣ = X₁₂} fa₁ fa₂} {va₁₂ : ObjN.ObN ι₁ {Xᵣ = X₁₂} ga₁ ga₂} {ua₂₃ : ObjN.ObN ι₂ {Xᵣ = X₂₃} fa₂ fa₃} {va₂₃ : ObjN.ObN ι₂ {Xᵣ = X₂₃} ga₂ ga₃} {ua₁₃ : ObjN.ObN (λ a → ι₂ (ι₁ a)) {Xᵣ = X₁₃} fa₁ fa₃} {va₁₃ : ObjN.ObN (λ a → ι₂ (ι₁ a)) {Xᵣ = X₁₃} ga₁ ga₃}
          {ub₁₂ : ObjN.ObN ι₁ {Xᵣ = X₁₂} fb₁ fb₂} {vb₁₂ : ObjN.ObN ι₁ {Xᵣ = X₁₂} gb₁ gb₂} {ub₂₃ : ObjN.ObN ι₂ {Xᵣ = X₂₃} fb₂ fb₃} {vb₂₃ : ObjN.ObN ι₂ {Xᵣ = X₂₃} gb₂ gb₃} {ub₁₃ : ObjN.ObN (λ a → ι₂ (ι₁ a)) {Xᵣ = X₁₃} fb₁ fb₃} {vb₁₃ : ObjN.ObN (λ a → ι₂ (ι₁ a)) {Xᵣ = X₁₃} gb₁ gb₃}
          (Ua₁₂ : ObjN.coeON ι₁ pa₁ pa₂ ua₁₂ ≡ᶠ va₁₂) (Ua₂₃ : ObjN.coeON ι₂ pa₂ pa₃ ua₂₃ ≡ᶠ va₂₃) (Ua₁₃ : ObjN.coeON (λ a → ι₂ (ι₁ a)) pa₁ pa₃ ua₁₃ ≡ᶠ va₁₃)
          (Ub₁₂ : ObjN.coeON ι₁ pb₁ pb₂ ub₁₂ ≡ᶠ vb₁₂) (Ub₂₃ : ObjN.coeON ι₂ pb₂ pb₃ ub₂₃ ≡ᶠ vb₂₃) (Ub₁₃ : ObjN.coeON (λ a → ι₂ (ι₁ a)) pb₁ pb₃ ub₁₃ ≡ᶠ vb₁₃)
          {uaᵀ : ObT Xᵀ fa₁ fa₂ fa₃ ua₁₂ ua₂₃ ua₁₃} {vaᵀ : ObT Xᵀ ga₁ ga₂ ga₃ va₁₂ va₂₃ va₁₃} (Uaᵀ : coeOT pa₁ pa₂ pa₃ Ua₁₂ Ua₂₃ Ua₁₃ uaᵀ ≡ᶠ vaᵀ)
          {ubᵀ : ObT Xᵀ fb₁ fb₂ fb₃ ub₁₂ ub₂₃ ub₁₃} {vbᵀ : ObT Xᵀ gb₁ gb₂ gb₃ vb₁₂ vb₂₃ vb₁₃} (Ubᵀ : coeOT pb₁ pb₂ pb₃ Ub₁₂ Ub₂₃ Ub₁₃ ubᵀ ≡ᶠ vbᵀ)
          (P₁ : (λ x → H₁ (fa₁ x) (fb₁ x)) ≡ᶠ (λ x → H₁ (ga₁ x) (gb₁ x))) (P₂ : (λ x → H₂ (fa₂ x) (fb₂ x)) ≡ᶠ (λ x → H₂ (ga₂ x) (gb₂ x))) (P₃ : (λ x → H₃ (fa₃ x) (fb₃ x)) ≡ᶠ (λ x → H₃ (ga₃ x) (gb₃ x)))
          (Q₁₂ : _≡ᶠ_ {A = RelF X₁₂ (λ x → H₁ (fa₁ x) (fb₁ x)) (λ x → H₂ (fa₂ x) (fb₂ x))} (λ x₁ x₂ x₁₂ → N₁₂.homN (ua₁₂ x₁ x₂ x₁₂) (ub₁₂ x₁ x₂ x₁₂)) (rx P₁ P₂ (λ x₁ x₂ x₁₂ → N₁₂.homN (va₁₂ x₁ x₂ x₁₂) (vb₁₂ x₁ x₂ x₁₂))))
          (Q₂₃ : _≡ᶠ_ {A = RelF X₂₃ (λ x → H₂ (fa₂ x) (fb₂ x)) (λ x → H₃ (fa₃ x) (fb₃ x))} (λ x₂ x₃ x₂₃ → N₂₃.homN (ua₂₃ x₂ x₃ x₂₃) (ub₂₃ x₂ x₃ x₂₃)) (rx P₂ P₃ (λ x₂ x₃ x₂₃ → N₂₃.homN (va₂₃ x₂ x₃ x₂₃) (vb₂₃ x₂ x₃ x₂₃))))
          (Q₁₃ : _≡ᶠ_ {A = RelF X₁₃ (λ x → H₁ (fa₁ x) (fb₁ x)) (λ x → H₃ (fa₃ x) (fb₃ x))} (λ x₁ x₃ x₁₃ → N₁₃.homN (ua₁₃ x₁ x₃ x₁₃) (ub₁₃ x₁ x₃ x₁₃)) (rx P₁ P₃ (λ x₁ x₃ x₁₃ → N₁₃.homN (va₁₃ x₁ x₃ x₁₃) (vb₁₃ x₁ x₃ x₁₃))))
        → (λ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ → homT (ua₁₂ x₁ x₂ x₁₂) (ua₂₃ x₂ x₃ x₂₃) (ua₁₃ x₁ x₃ x₁₃) (uaᵀ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ) (ub₁₂ x₁ x₂ x₁₂) (ub₂₃ x₂ x₃ x₂₃) (ub₁₃ x₁ x₃ x₁₃) (ubᵀ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ))
          ≡ᶠ rxT P₁ P₂ P₃ Q₁₂ Q₂₃ Q₁₃ (λ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ → homT (va₁₂ x₁ x₂ x₁₂) (va₂₃ x₂ x₃ x₂₃) (va₁₃ x₁ x₃ x₁₃) (vaᵀ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ) (vb₁₂ x₁ x₂ x₁₂) (vb₂₃ x₂ x₃ x₂₃) (vb₁₃ x₁ x₃ x₁₃) (vbᵀ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ))
    hsT reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ = reflᶠ

    ·CT : {fa₁ fb₁ fc₁ : X₁ → Ob₁} {fa₂ fb₂ fc₂ : X₂ → Ob₂} {fa₃ fb₃ fc₃ : X₃ → Ob₃}
          (ua₁₂ : ObjN.ObN ι₁ {Xᵣ = X₁₂} fa₁ fa₂) (ua₂₃ : ObjN.ObN ι₂ {Xᵣ = X₂₃} fa₂ fa₃) (ua₁₃ : ObjN.ObN (λ a → ι₂ (ι₁ a)) {Xᵣ = X₁₃} fa₁ fa₃) (uaᵀ : ObT Xᵀ fa₁ fa₂ fa₃ ua₁₂ ua₂₃ ua₁₃)
          (ub₁₂ : ObjN.ObN ι₁ {Xᵣ = X₁₂} fb₁ fb₂) (ub₂₃ : ObjN.ObN ι₂ {Xᵣ = X₂₃} fb₂ fb₃) (ub₁₃ : ObjN.ObN (λ a → ι₂ (ι₁ a)) {Xᵣ = X₁₃} fb₁ fb₃) (ubᵀ : ObT Xᵀ fb₁ fb₂ fb₃ ub₁₂ ub₂₃ ub₁₃)
          (uc₁₂ : ObjN.ObN ι₁ {Xᵣ = X₁₂} fc₁ fc₂) (uc₂₃ : ObjN.ObN ι₂ {Xᵣ = X₂₃} fc₂ fc₃) (uc₁₃ : ObjN.ObN (λ a → ι₂ (ι₁ a)) {Xᵣ = X₁₃} fc₁ fc₃) (ucᵀ : ObT Xᵀ fc₁ fc₂ fc₃ uc₁₂ uc₂₃ uc₁₃)
          {s₁ s₁' : (x : X₁) → H₁ (fb₁ x) (fc₁ x)} {s₂ s₂' : (x : X₂) → H₂ (fb₂ x) (fc₂ x)} {s₃ s₃' : (x : X₃) → H₃ (fb₃ x) (fc₃ x)} (S₁ : s₁ ≡ᶠ s₁') (S₂ : s₂ ≡ᶠ s₂') (S₃ : s₃ ≡ᶠ s₃')
          {s₁₂ : TmR X₁₂ (λ x₁ x₂ x₁₂ → N₁₂.homN (ub₁₂ x₁ x₂ x₁₂) (uc₁₂ x₁ x₂ x₁₂)) s₁ s₂} {s₁₂' : TmR X₁₂ (λ x₁ x₂ x₁₂ → N₁₂.homN (ub₁₂ x₁ x₂ x₁₂) (uc₁₂ x₁ x₂ x₁₂)) s₁' s₂'} {s₂₃ : TmR X₂₃ (λ x₂ x₃ x₂₃ → N₂₃.homN (ub₂₃ x₂ x₃ x₂₃) (uc₂₃ x₂ x₃ x₂₃)) s₂ s₃} {s₂₃' : TmR X₂₃ (λ x₂ x₃ x₂₃ → N₂₃.homN (ub₂₃ x₂ x₃ x₂₃) (uc₂₃ x₂ x₃ x₂₃)) s₂' s₃'} {s₁₃ : TmR X₁₃ (λ x₁ x₃ x₁₃ → N₁₃.homN (ub₁₃ x₁ x₃ x₁₃) (uc₁₃ x₁ x₃ x₁₃)) s₁ s₃} {s₁₃' : TmR X₁₃ (λ x₁ x₃ x₁₃ → N₁₃.homN (ub₁₃ x₁ x₃ x₁₃) (uc₁₃ x₁ x₃ x₁₃)) s₁' s₃'}
          (S₁₂ : coeT {Xᵣ = X₁₂} {R = λ x₁ x₂ x₁₂ → N₁₂.homN (ub₁₂ x₁ x₂ x₁₂) (uc₁₂ x₁ x₂ x₁₂)} S₁ S₂ s₁₂ ≡ᶠ s₁₂') (S₂₃ : coeT {Xᵣ = X₂₃} {R = λ x₂ x₃ x₂₃ → N₂₃.homN (ub₂₃ x₂ x₃ x₂₃) (uc₂₃ x₂ x₃ x₂₃)} S₂ S₃ s₂₃ ≡ᶠ s₂₃') (S₁₃ : coeT {Xᵣ = X₁₃} {R = λ x₁ x₃ x₁₃ → N₁₃.homN (ub₁₃ x₁ x₃ x₁₃) (uc₁₃ x₁ x₃ x₁₃)} S₁ S₃ s₁₃ ≡ᶠ s₁₃')
          {sᵀ : TmT Xᵀ (λ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ → homT (ub₁₂ x₁ x₂ x₁₂) (ub₂₃ x₂ x₃ x₂₃) (ub₁₃ x₁ x₃ x₁₃) (ubᵀ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ) (uc₁₂ x₁ x₂ x₁₂) (uc₂₃ x₂ x₃ x₂₃) (uc₁₃ x₁ x₃ x₁₃) (ucᵀ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ)) s₁ s₂ s₃ s₁₂ s₂₃ s₁₃} {sᵀ' : TmT Xᵀ (λ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ → homT (ub₁₂ x₁ x₂ x₁₂) (ub₂₃ x₂ x₃ x₂₃) (ub₁₃ x₁ x₃ x₁₃) (ubᵀ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ) (uc₁₂ x₁ x₂ x₁₂) (uc₂₃ x₂ x₃ x₂₃) (uc₁₃ x₁ x₃ x₁₃) (ucᵀ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ)) s₁' s₂' s₃' s₁₂' s₂₃' s₁₃'}
          (Sᵀ : coeTT {T = λ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ → homT (ub₁₂ x₁ x₂ x₁₂) (ub₂₃ x₂ x₃ x₂₃) (ub₁₃ x₁ x₃ x₁₃) (ubᵀ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ) (uc₁₂ x₁ x₂ x₁₂) (uc₂₃ x₂ x₃ x₂₃) (uc₁₃ x₁ x₃ x₁₃) (ucᵀ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ)} S₁ S₂ S₃ S₁₂ S₂₃ S₁₃ sᵀ ≡ᶠ sᵀ')
          {t₁ t₁' : (x : X₁) → H₁ (fa₁ x) (fb₁ x)} {t₂ t₂' : (x : X₂) → H₂ (fa₂ x) (fb₂ x)} {t₃ t₃' : (x : X₃) → H₃ (fa₃ x) (fb₃ x)} (T₁ : t₁ ≡ᶠ t₁') (T₂ : t₂ ≡ᶠ t₂') (T₃ : t₃ ≡ᶠ t₃')
          {t₁₂ : TmR X₁₂ (λ x₁ x₂ x₁₂ → N₁₂.homN (ua₁₂ x₁ x₂ x₁₂) (ub₁₂ x₁ x₂ x₁₂)) t₁ t₂} {t₁₂' : TmR X₁₂ (λ x₁ x₂ x₁₂ → N₁₂.homN (ua₁₂ x₁ x₂ x₁₂) (ub₁₂ x₁ x₂ x₁₂)) t₁' t₂'} {t₂₃ : TmR X₂₃ (λ x₂ x₃ x₂₃ → N₂₃.homN (ua₂₃ x₂ x₃ x₂₃) (ub₂₃ x₂ x₃ x₂₃)) t₂ t₃} {t₂₃' : TmR X₂₃ (λ x₂ x₃ x₂₃ → N₂₃.homN (ua₂₃ x₂ x₃ x₂₃) (ub₂₃ x₂ x₃ x₂₃)) t₂' t₃'} {t₁₃ : TmR X₁₃ (λ x₁ x₃ x₁₃ → N₁₃.homN (ua₁₃ x₁ x₃ x₁₃) (ub₁₃ x₁ x₃ x₁₃)) t₁ t₃} {t₁₃' : TmR X₁₃ (λ x₁ x₃ x₁₃ → N₁₃.homN (ua₁₃ x₁ x₃ x₁₃) (ub₁₃ x₁ x₃ x₁₃)) t₁' t₃'}
          (T₁₂ : coeT {Xᵣ = X₁₂} {R = λ x₁ x₂ x₁₂ → N₁₂.homN (ua₁₂ x₁ x₂ x₁₂) (ub₁₂ x₁ x₂ x₁₂)} T₁ T₂ t₁₂ ≡ᶠ t₁₂') (T₂₃ : coeT {Xᵣ = X₂₃} {R = λ x₂ x₃ x₂₃ → N₂₃.homN (ua₂₃ x₂ x₃ x₂₃) (ub₂₃ x₂ x₃ x₂₃)} T₂ T₃ t₂₃ ≡ᶠ t₂₃') (T₁₃ : coeT {Xᵣ = X₁₃} {R = λ x₁ x₃ x₁₃ → N₁₃.homN (ua₁₃ x₁ x₃ x₁₃) (ub₁₃ x₁ x₃ x₁₃)} T₁ T₃ t₁₃ ≡ᶠ t₁₃')
          {tᵀ : TmT Xᵀ (λ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ → homT (ua₁₂ x₁ x₂ x₁₂) (ua₂₃ x₂ x₃ x₂₃) (ua₁₃ x₁ x₃ x₁₃) (uaᵀ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ) (ub₁₂ x₁ x₂ x₁₂) (ub₂₃ x₂ x₃ x₂₃) (ub₁₃ x₁ x₃ x₁₃) (ubᵀ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ)) t₁ t₂ t₃ t₁₂ t₂₃ t₁₃} {tᵀ' : TmT Xᵀ (λ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ → homT (ua₁₂ x₁ x₂ x₁₂) (ua₂₃ x₂ x₃ x₂₃) (ua₁₃ x₁ x₃ x₁₃) (uaᵀ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ) (ub₁₂ x₁ x₂ x₁₂) (ub₂₃ x₂ x₃ x₂₃) (ub₁₃ x₁ x₃ x₁₃) (ubᵀ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ)) t₁' t₂' t₃' t₁₂' t₂₃' t₁₃'}
          (Tᵀ : coeTT {T = λ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ → homT (ua₁₂ x₁ x₂ x₁₂) (ua₂₃ x₂ x₃ x₂₃) (ua₁₃ x₁ x₃ x₁₃) (uaᵀ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ) (ub₁₂ x₁ x₂ x₁₂) (ub₂₃ x₂ x₃ x₂₃) (ub₁₃ x₁ x₃ x₁₃) (ubᵀ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ)} T₁ T₂ T₃ T₁₂ T₂₃ T₁₃ tᵀ ≡ᶠ tᵀ')
          (W₁ : (λ γ → m₁ (fa₁ γ) (fb₁ γ) (fc₁ γ) (s₁ γ) (t₁ γ)) ≡ᶠ (λ γ → m₁ (fa₁ γ) (fb₁ γ) (fc₁ γ) (s₁' γ) (t₁' γ))) (W₂ : (λ γ → m₂ (fa₂ γ) (fb₂ γ) (fc₂ γ) (s₂ γ) (t₂ γ)) ≡ᶠ (λ γ → m₂ (fa₂ γ) (fb₂ γ) (fc₂ γ) (s₂' γ) (t₂' γ))) (W₃ : (λ γ → m₃ (fa₃ γ) (fb₃ γ) (fc₃ γ) (s₃ γ) (t₃ γ)) ≡ᶠ (λ γ → m₃ (fa₃ γ) (fb₃ γ) (fc₃ γ) (s₃' γ) (t₃' γ)))
          (W₁₂ : coeT {Xᵣ = X₁₂} {R = λ x₁ x₂ x₁₂ → N₁₂.homN (ua₁₂ x₁ x₂ x₁₂) (uc₁₂ x₁ x₂ x₁₂)} W₁ W₂ (λ x₁ x₂ x₁₂ → N₁₂.compN (ua₁₂ x₁ x₂ x₁₂) (ub₁₂ x₁ x₂ x₁₂) (uc₁₂ x₁ x₂ x₁₂) (s₁₂ x₁ x₂ x₁₂) (t₁₂ x₁ x₂ x₁₂)) ≡ᶠ (λ x₁ x₂ x₁₂ → N₁₂.compN (ua₁₂ x₁ x₂ x₁₂) (ub₁₂ x₁ x₂ x₁₂) (uc₁₂ x₁ x₂ x₁₂) (s₁₂' x₁ x₂ x₁₂) (t₁₂' x₁ x₂ x₁₂)))
          (W₂₃ : coeT {Xᵣ = X₂₃} {R = λ x₂ x₃ x₂₃ → N₂₃.homN (ua₂₃ x₂ x₃ x₂₃) (uc₂₃ x₂ x₃ x₂₃)} W₂ W₃ (λ x₂ x₃ x₂₃ → N₂₃.compN (ua₂₃ x₂ x₃ x₂₃) (ub₂₃ x₂ x₃ x₂₃) (uc₂₃ x₂ x₃ x₂₃) (s₂₃ x₂ x₃ x₂₃) (t₂₃ x₂ x₃ x₂₃)) ≡ᶠ (λ x₂ x₃ x₂₃ → N₂₃.compN (ua₂₃ x₂ x₃ x₂₃) (ub₂₃ x₂ x₃ x₂₃) (uc₂₃ x₂ x₃ x₂₃) (s₂₃' x₂ x₃ x₂₃) (t₂₃' x₂ x₃ x₂₃)))
          (W₁₃ : coeT {Xᵣ = X₁₃} {R = λ x₁ x₃ x₁₃ → N₁₃.homN (ua₁₃ x₁ x₃ x₁₃) (uc₁₃ x₁ x₃ x₁₃)} W₁ W₃ (λ x₁ x₃ x₁₃ → N₁₃.compN (ua₁₃ x₁ x₃ x₁₃) (ub₁₃ x₁ x₃ x₁₃) (uc₁₃ x₁ x₃ x₁₃) (s₁₃ x₁ x₃ x₁₃) (t₁₃ x₁ x₃ x₁₃)) ≡ᶠ (λ x₁ x₃ x₁₃ → N₁₃.compN (ua₁₃ x₁ x₃ x₁₃) (ub₁₃ x₁ x₃ x₁₃) (uc₁₃ x₁ x₃ x₁₃) (s₁₃' x₁ x₃ x₁₃) (t₁₃' x₁ x₃ x₁₃)))
        → coeTT {T = λ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ → homT (ua₁₂ x₁ x₂ x₁₂) (ua₂₃ x₂ x₃ x₂₃) (ua₁₃ x₁ x₃ x₁₃) (uaᵀ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ) (uc₁₂ x₁ x₂ x₁₂) (uc₂₃ x₂ x₃ x₂₃) (uc₁₃ x₁ x₃ x₁₃) (ucᵀ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ)} W₁ W₂ W₃ W₁₂ W₂₃ W₁₃
                (λ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ → compT (ua₁₂ x₁ x₂ x₁₂) (ua₂₃ x₂ x₃ x₂₃) (ua₁₃ x₁ x₃ x₁₃) (uaᵀ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ) (ub₁₂ x₁ x₂ x₁₂) (ub₂₃ x₂ x₃ x₂₃) (ub₁₃ x₁ x₃ x₁₃) (ubᵀ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ) (uc₁₂ x₁ x₂ x₁₂) (uc₂₃ x₂ x₃ x₂₃) (uc₁₃ x₁ x₃ x₁₃) (ucᵀ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ) (sᵀ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ) (tᵀ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ))
          ≡ᶠ (λ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ → compT (ua₁₂ x₁ x₂ x₁₂) (ua₂₃ x₂ x₃ x₂₃) (ua₁₃ x₁ x₃ x₁₃) (uaᵀ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ) (ub₁₂ x₁ x₂ x₁₂) (ub₂₃ x₂ x₃ x₂₃) (ub₁₃ x₁ x₃ x₁₃) (ubᵀ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ) (uc₁₂ x₁ x₂ x₁₂) (uc₂₃ x₂ x₃ x₂₃) (uc₁₃ x₁ x₃ x₁₃) (ucᵀ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ) (sᵀ' x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ) (tᵀ' x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ))
    ·CT ua₁₂ ua₂₃ ua₁₃ uaᵀ ub₁₂ ub₂₃ ub₁₃ ubᵀ uc₁₂ uc₂₃ uc₁₃ ucᵀ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ = reflᶠ

    ·[]T : {fa₁ ga₁ : X₁ → Ob₁} {fa₂ ga₂ : X₂ → Ob₂} {fa₃ ga₃ : X₃ → Ob₃} {fb₁ gb₁ : X₁ → Ob₁} {fb₂ gb₂ : X₂ → Ob₂} {fb₃ gb₃ : X₃ → Ob₃} {fc₁ gc₁ : X₁ → Ob₁} {fc₂ gc₂ : X₂ → Ob₂} {fc₃ gc₃ : X₃ → Ob₃}
           (pa₁ : fa₁ ≡ᶠ ga₁) (pa₂ : fa₂ ≡ᶠ ga₂) (pa₃ : fa₃ ≡ᶠ ga₃) (pb₁ : fb₁ ≡ᶠ gb₁) (pb₂ : fb₂ ≡ᶠ gb₂) (pb₃ : fb₃ ≡ᶠ gb₃) (pc₁ : fc₁ ≡ᶠ gc₁) (pc₂ : fc₂ ≡ᶠ gc₂) (pc₃ : fc₃ ≡ᶠ gc₃)
           {ua₁₂ : ObjN.ObN ι₁ {Xᵣ = X₁₂} fa₁ fa₂} {va₁₂ : ObjN.ObN ι₁ {Xᵣ = X₁₂} ga₁ ga₂} {ua₂₃ : ObjN.ObN ι₂ {Xᵣ = X₂₃} fa₂ fa₃} {va₂₃ : ObjN.ObN ι₂ {Xᵣ = X₂₃} ga₂ ga₃} {ua₁₃ : ObjN.ObN (λ a → ι₂ (ι₁ a)) {Xᵣ = X₁₃} fa₁ fa₃} {va₁₃ : ObjN.ObN (λ a → ι₂ (ι₁ a)) {Xᵣ = X₁₃} ga₁ ga₃}
           {ub₁₂ : ObjN.ObN ι₁ {Xᵣ = X₁₂} fb₁ fb₂} {vb₁₂ : ObjN.ObN ι₁ {Xᵣ = X₁₂} gb₁ gb₂} {ub₂₃ : ObjN.ObN ι₂ {Xᵣ = X₂₃} fb₂ fb₃} {vb₂₃ : ObjN.ObN ι₂ {Xᵣ = X₂₃} gb₂ gb₃} {ub₁₃ : ObjN.ObN (λ a → ι₂ (ι₁ a)) {Xᵣ = X₁₃} fb₁ fb₃} {vb₁₃ : ObjN.ObN (λ a → ι₂ (ι₁ a)) {Xᵣ = X₁₃} gb₁ gb₃}
           {uc₁₂ : ObjN.ObN ι₁ {Xᵣ = X₁₂} fc₁ fc₂} {vc₁₂ : ObjN.ObN ι₁ {Xᵣ = X₁₂} gc₁ gc₂} {uc₂₃ : ObjN.ObN ι₂ {Xᵣ = X₂₃} fc₂ fc₃} {vc₂₃ : ObjN.ObN ι₂ {Xᵣ = X₂₃} gc₂ gc₃} {uc₁₃ : ObjN.ObN (λ a → ι₂ (ι₁ a)) {Xᵣ = X₁₃} fc₁ fc₃} {vc₁₃ : ObjN.ObN (λ a → ι₂ (ι₁ a)) {Xᵣ = X₁₃} gc₁ gc₃}
           (Ua₁₂ : ObjN.coeON ι₁ pa₁ pa₂ ua₁₂ ≡ᶠ va₁₂) (Ua₂₃ : ObjN.coeON ι₂ pa₂ pa₃ ua₂₃ ≡ᶠ va₂₃) (Ua₁₃ : ObjN.coeON (λ a → ι₂ (ι₁ a)) pa₁ pa₃ ua₁₃ ≡ᶠ va₁₃)
           (Ub₁₂ : ObjN.coeON ι₁ pb₁ pb₂ ub₁₂ ≡ᶠ vb₁₂) (Ub₂₃ : ObjN.coeON ι₂ pb₂ pb₃ ub₂₃ ≡ᶠ vb₂₃) (Ub₁₃ : ObjN.coeON (λ a → ι₂ (ι₁ a)) pb₁ pb₃ ub₁₃ ≡ᶠ vb₁₃)
           (Uc₁₂ : ObjN.coeON ι₁ pc₁ pc₂ uc₁₂ ≡ᶠ vc₁₂) (Uc₂₃ : ObjN.coeON ι₂ pc₂ pc₃ uc₂₃ ≡ᶠ vc₂₃) (Uc₁₃ : ObjN.coeON (λ a → ι₂ (ι₁ a)) pc₁ pc₃ uc₁₃ ≡ᶠ vc₁₃)
           {uaᵀ : ObT Xᵀ fa₁ fa₂ fa₃ ua₁₂ ua₂₃ ua₁₃} {vaᵀ : ObT Xᵀ ga₁ ga₂ ga₃ va₁₂ va₂₃ va₁₃} (Uaᵀ : coeOT pa₁ pa₂ pa₃ Ua₁₂ Ua₂₃ Ua₁₃ uaᵀ ≡ᶠ vaᵀ)
           {ubᵀ : ObT Xᵀ fb₁ fb₂ fb₃ ub₁₂ ub₂₃ ub₁₃} {vbᵀ : ObT Xᵀ gb₁ gb₂ gb₃ vb₁₂ vb₂₃ vb₁₃} (Ubᵀ : coeOT pb₁ pb₂ pb₃ Ub₁₂ Ub₂₃ Ub₁₃ ubᵀ ≡ᶠ vbᵀ)
           {ucᵀ : ObT Xᵀ fc₁ fc₂ fc₃ uc₁₂ uc₂₃ uc₁₃} {vcᵀ : ObT Xᵀ gc₁ gc₂ gc₃ vc₁₂ vc₂₃ vc₁₃} (Ucᵀ : coeOT pc₁ pc₂ pc₃ Uc₁₂ Uc₂₃ Uc₁₃ ucᵀ ≡ᶠ vcᵀ)
           (Hab₁ : (λ z → H₁ (fa₁ z) (fb₁ z)) ≡ᶠ (λ z → H₁ (ga₁ z) (gb₁ z))) (Hab₂ : (λ z → H₂ (fa₂ z) (fb₂ z)) ≡ᶠ (λ z → H₂ (ga₂ z) (gb₂ z))) (Hab₃ : (λ z → H₃ (fa₃ z) (fb₃ z)) ≡ᶠ (λ z → H₃ (ga₃ z) (gb₃ z)))
           (Hbc₁ : (λ z → H₁ (fb₁ z) (fc₁ z)) ≡ᶠ (λ z → H₁ (gb₁ z) (gc₁ z))) (Hbc₂ : (λ z → H₂ (fb₂ z) (fc₂ z)) ≡ᶠ (λ z → H₂ (gb₂ z) (gc₂ z))) (Hbc₃ : (λ z → H₃ (fb₃ z) (fc₃ z)) ≡ᶠ (λ z → H₃ (gb₃ z) (gc₃ z)))
           (Hac₁ : (λ z → H₁ (fa₁ z) (fc₁ z)) ≡ᶠ (λ z → H₁ (ga₁ z) (gc₁ z))) (Hac₂ : (λ z → H₂ (fa₂ z) (fc₂ z)) ≡ᶠ (λ z → H₂ (ga₂ z) (gc₂ z))) (Hac₃ : (λ z → H₃ (fa₃ z) (fc₃ z)) ≡ᶠ (λ z → H₃ (ga₃ z) (gc₃ z)))
           (Dab₁₂ : _≡ᶠ_ {A = RelF X₁₂ (λ z → H₁ (fa₁ z) (fb₁ z)) (λ z → H₂ (fa₂ z) (fb₂ z))} (λ x₁ x₂ x₁₂ → N₁₂.homN (ua₁₂ x₁ x₂ x₁₂) (ub₁₂ x₁ x₂ x₁₂)) (rx Hab₁ Hab₂ (λ x₁ x₂ x₁₂ → N₁₂.homN (va₁₂ x₁ x₂ x₁₂) (vb₁₂ x₁ x₂ x₁₂))))
           (Dab₂₃ : _≡ᶠ_ {A = RelF X₂₃ (λ z → H₂ (fa₂ z) (fb₂ z)) (λ z → H₃ (fa₃ z) (fb₃ z))} (λ x₂ x₃ x₂₃ → N₂₃.homN (ua₂₃ x₂ x₃ x₂₃) (ub₂₃ x₂ x₃ x₂₃)) (rx Hab₂ Hab₃ (λ x₂ x₃ x₂₃ → N₂₃.homN (va₂₃ x₂ x₃ x₂₃) (vb₂₃ x₂ x₃ x₂₃))))
           (Dab₁₃ : _≡ᶠ_ {A = RelF X₁₃ (λ z → H₁ (fa₁ z) (fb₁ z)) (λ z → H₃ (fa₃ z) (fb₃ z))} (λ x₁ x₃ x₁₃ → N₁₃.homN (ua₁₃ x₁ x₃ x₁₃) (ub₁₃ x₁ x₃ x₁₃)) (rx Hab₁ Hab₃ (λ x₁ x₃ x₁₃ → N₁₃.homN (va₁₃ x₁ x₃ x₁₃) (vb₁₃ x₁ x₃ x₁₃))))
           (Dbc₁₂ : _≡ᶠ_ {A = RelF X₁₂ (λ z → H₁ (fb₁ z) (fc₁ z)) (λ z → H₂ (fb₂ z) (fc₂ z))} (λ x₁ x₂ x₁₂ → N₁₂.homN (ub₁₂ x₁ x₂ x₁₂) (uc₁₂ x₁ x₂ x₁₂)) (rx Hbc₁ Hbc₂ (λ x₁ x₂ x₁₂ → N₁₂.homN (vb₁₂ x₁ x₂ x₁₂) (vc₁₂ x₁ x₂ x₁₂))))
           (Dbc₂₃ : _≡ᶠ_ {A = RelF X₂₃ (λ z → H₂ (fb₂ z) (fc₂ z)) (λ z → H₃ (fb₃ z) (fc₃ z))} (λ x₂ x₃ x₂₃ → N₂₃.homN (ub₂₃ x₂ x₃ x₂₃) (uc₂₃ x₂ x₃ x₂₃)) (rx Hbc₂ Hbc₃ (λ x₂ x₃ x₂₃ → N₂₃.homN (vb₂₃ x₂ x₃ x₂₃) (vc₂₃ x₂ x₃ x₂₃))))
           (Dbc₁₃ : _≡ᶠ_ {A = RelF X₁₃ (λ z → H₁ (fb₁ z) (fc₁ z)) (λ z → H₃ (fb₃ z) (fc₃ z))} (λ x₁ x₃ x₁₃ → N₁₃.homN (ub₁₃ x₁ x₃ x₁₃) (uc₁₃ x₁ x₃ x₁₃)) (rx Hbc₁ Hbc₃ (λ x₁ x₃ x₁₃ → N₁₃.homN (vb₁₃ x₁ x₃ x₁₃) (vc₁₃ x₁ x₃ x₁₃))))
           (Dac₁₂ : _≡ᶠ_ {A = RelF X₁₂ (λ z → H₁ (fa₁ z) (fc₁ z)) (λ z → H₂ (fa₂ z) (fc₂ z))} (λ x₁ x₂ x₁₂ → N₁₂.homN (ua₁₂ x₁ x₂ x₁₂) (uc₁₂ x₁ x₂ x₁₂)) (rx Hac₁ Hac₂ (λ x₁ x₂ x₁₂ → N₁₂.homN (va₁₂ x₁ x₂ x₁₂) (vc₁₂ x₁ x₂ x₁₂))))
           (Dac₂₃ : _≡ᶠ_ {A = RelF X₂₃ (λ z → H₂ (fa₂ z) (fc₂ z)) (λ z → H₃ (fa₃ z) (fc₃ z))} (λ x₂ x₃ x₂₃ → N₂₃.homN (ua₂₃ x₂ x₃ x₂₃) (uc₂₃ x₂ x₃ x₂₃)) (rx Hac₂ Hac₃ (λ x₂ x₃ x₂₃ → N₂₃.homN (va₂₃ x₂ x₃ x₂₃) (vc₂₃ x₂ x₃ x₂₃))))
           (Dac₁₃ : _≡ᶠ_ {A = RelF X₁₃ (λ z → H₁ (fa₁ z) (fc₁ z)) (λ z → H₃ (fa₃ z) (fc₃ z))} (λ x₁ x₃ x₁₃ → N₁₃.homN (ua₁₃ x₁ x₃ x₁₃) (uc₁₃ x₁ x₃ x₁₃)) (rx Hac₁ Hac₃ (λ x₁ x₃ x₁₃ → N₁₃.homN (va₁₃ x₁ x₃ x₁₃) (vc₁₃ x₁ x₃ x₁₃))))
           (Dac₁₂' : _≡ᶠ_ {A = RelF X₁₂ (λ z → H₁ (ga₁ z) (gc₁ z)) (λ z → H₂ (ga₂ z) (gc₂ z))} (λ x₁ x₂ x₁₂ → N₁₂.homN (va₁₂ x₁ x₂ x₁₂) (vc₁₂ x₁ x₂ x₁₂)) (rx (symᶠ Hac₁) (symᶠ Hac₂) (λ x₁ x₂ x₁₂ → N₁₂.homN (ua₁₂ x₁ x₂ x₁₂) (uc₁₂ x₁ x₂ x₁₂))))
           (Dac₂₃' : _≡ᶠ_ {A = RelF X₂₃ (λ z → H₂ (ga₂ z) (gc₂ z)) (λ z → H₃ (ga₃ z) (gc₃ z))} (λ x₂ x₃ x₂₃ → N₂₃.homN (va₂₃ x₂ x₃ x₂₃) (vc₂₃ x₂ x₃ x₂₃)) (rx (symᶠ Hac₂) (symᶠ Hac₃) (λ x₂ x₃ x₂₃ → N₂₃.homN (ua₂₃ x₂ x₃ x₂₃) (uc₂₃ x₂ x₃ x₂₃))))
           (Dac₁₃' : _≡ᶠ_ {A = RelF X₁₃ (λ z → H₁ (ga₁ z) (gc₁ z)) (λ z → H₃ (ga₃ z) (gc₃ z))} (λ x₁ x₃ x₁₃ → N₁₃.homN (va₁₃ x₁ x₃ x₁₃) (vc₁₃ x₁ x₃ x₁₃)) (rx (symᶠ Hac₁) (symᶠ Hac₃) (λ x₁ x₃ x₁₃ → N₁₃.homN (ua₁₃ x₁ x₃ x₁₃) (uc₁₃ x₁ x₃ x₁₃))))
           {s₁ : (x : X₁) → H₁ (fb₁ x) (fc₁ x)} {s₂ : (x : X₂) → H₂ (fb₂ x) (fc₂ x)} {s₃ : (x : X₃) → H₃ (fb₃ x) (fc₃ x)} {s₁₂ : TmR X₁₂ (λ x₁ x₂ x₁₂ → N₁₂.homN (ub₁₂ x₁ x₂ x₁₂) (uc₁₂ x₁ x₂ x₁₂)) s₁ s₂} {s₂₃ : TmR X₂₃ (λ x₂ x₃ x₂₃ → N₂₃.homN (ub₂₃ x₂ x₃ x₂₃) (uc₂₃ x₂ x₃ x₂₃)) s₂ s₃} {s₁₃ : TmR X₁₃ (λ x₁ x₃ x₁₃ → N₁₃.homN (ub₁₃ x₁ x₃ x₁₃) (uc₁₃ x₁ x₃ x₁₃)) s₁ s₃}
           (sᵀ : TmT Xᵀ (λ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ → homT (ub₁₂ x₁ x₂ x₁₂) (ub₂₃ x₂ x₃ x₂₃) (ub₁₃ x₁ x₃ x₁₃) (ubᵀ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ) (uc₁₂ x₁ x₂ x₁₂) (uc₂₃ x₂ x₃ x₂₃) (uc₁₃ x₁ x₃ x₁₃) (ucᵀ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ)) s₁ s₂ s₃ s₁₂ s₂₃ s₁₃)
           {t₁ : (x : X₁) → H₁ (fa₁ x) (fb₁ x)} {t₂ : (x : X₂) → H₂ (fa₂ x) (fb₂ x)} {t₃ : (x : X₃) → H₃ (fa₃ x) (fb₃ x)} {t₁₂ : TmR X₁₂ (λ x₁ x₂ x₁₂ → N₁₂.homN (ua₁₂ x₁ x₂ x₁₂) (ub₁₂ x₁ x₂ x₁₂)) t₁ t₂} {t₂₃ : TmR X₂₃ (λ x₂ x₃ x₂₃ → N₂₃.homN (ua₂₃ x₂ x₃ x₂₃) (ub₂₃ x₂ x₃ x₂₃)) t₂ t₃} {t₁₃ : TmR X₁₃ (λ x₁ x₃ x₁₃ → N₁₃.homN (ua₁₃ x₁ x₃ x₁₃) (ub₁₃ x₁ x₃ x₁₃)) t₁ t₃}
           (tᵀ : TmT Xᵀ (λ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ → homT (ua₁₂ x₁ x₂ x₁₂) (ua₂₃ x₂ x₃ x₂₃) (ua₁₃ x₁ x₃ x₁₃) (uaᵀ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ) (ub₁₂ x₁ x₂ x₁₂) (ub₂₃ x₂ x₃ x₂₃) (ub₁₃ x₁ x₃ x₁₃) (ubᵀ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ)) t₁ t₂ t₃ t₁₂ t₂₃ t₁₃)
           (W₁ : (λ γ → m₁ (fa₁ γ) (fb₁ γ) (fc₁ γ) (s₁ γ) (t₁ γ)) ≡ᶠ (λ γ → coeᶠ (hap (symᶠ Hac₁) γ) (m₁ (ga₁ γ) (gb₁ γ) (gc₁ γ) (coeᶠ (hap Hbc₁ γ) (s₁ γ)) (coeᶠ (hap Hab₁ γ) (t₁ γ))))) (W₂ : (λ γ → m₂ (fa₂ γ) (fb₂ γ) (fc₂ γ) (s₂ γ) (t₂ γ)) ≡ᶠ (λ γ → coeᶠ (hap (symᶠ Hac₂) γ) (m₂ (ga₂ γ) (gb₂ γ) (gc₂ γ) (coeᶠ (hap Hbc₂ γ) (s₂ γ)) (coeᶠ (hap Hab₂ γ) (t₂ γ))))) (W₃ : (λ γ → m₃ (fa₃ γ) (fb₃ γ) (fc₃ γ) (s₃ γ) (t₃ γ)) ≡ᶠ (λ γ → coeᶠ (hap (symᶠ Hac₃) γ) (m₃ (ga₃ γ) (gb₃ γ) (gc₃ γ) (coeᶠ (hap Hbc₃ γ) (s₃ γ)) (coeᶠ (hap Hab₃ γ) (t₃ γ)))))
           (W₁₂ : coeT {Xᵣ = X₁₂} {R = λ x₁ x₂ x₁₂ → N₁₂.homN (ua₁₂ x₁ x₂ x₁₂) (uc₁₂ x₁ x₂ x₁₂)} W₁ W₂ (λ x₁ x₂ x₁₂ → N₁₂.compN (ua₁₂ x₁ x₂ x₁₂) (ub₁₂ x₁ x₂ x₁₂) (uc₁₂ x₁ x₂ x₁₂) (s₁₂ x₁ x₂ x₁₂) (t₁₂ x₁ x₂ x₁₂)) ≡ᶠ (λ x₁ x₂ x₁₂ → coeᶠ (hap5 Dac₁₂' x₁ x₂ x₁₂ (m₁ (ga₁ x₁) (gb₁ x₁) (gc₁ x₁) (coeᶠ (hap Hbc₁ x₁) (s₁ x₁)) (coeᶠ (hap Hab₁ x₁) (t₁ x₁))) (m₂ (ga₂ x₂) (gb₂ x₂) (gc₂ x₂) (coeᶠ (hap Hbc₂ x₂) (s₂ x₂)) (coeᶠ (hap Hab₂ x₂) (t₂ x₂)))) (N₁₂.compN (va₁₂ x₁ x₂ x₁₂) (vb₁₂ x₁ x₂ x₁₂) (vc₁₂ x₁ x₂ x₁₂) (coeᶠ (hap5 Dbc₁₂ x₁ x₂ x₁₂ (s₁ x₁) (s₂ x₂)) (s₁₂ x₁ x₂ x₁₂)) (coeᶠ (hap5 Dab₁₂ x₁ x₂ x₁₂ (t₁ x₁) (t₂ x₂)) (t₁₂ x₁ x₂ x₁₂)))))
           (W₂₃ : coeT {Xᵣ = X₂₃} {R = λ x₂ x₃ x₂₃ → N₂₃.homN (ua₂₃ x₂ x₃ x₂₃) (uc₂₃ x₂ x₃ x₂₃)} W₂ W₃ (λ x₂ x₃ x₂₃ → N₂₃.compN (ua₂₃ x₂ x₃ x₂₃) (ub₂₃ x₂ x₃ x₂₃) (uc₂₃ x₂ x₃ x₂₃) (s₂₃ x₂ x₃ x₂₃) (t₂₃ x₂ x₃ x₂₃)) ≡ᶠ (λ x₂ x₃ x₂₃ → coeᶠ (hap5 Dac₂₃' x₂ x₃ x₂₃ (m₂ (ga₂ x₂) (gb₂ x₂) (gc₂ x₂) (coeᶠ (hap Hbc₂ x₂) (s₂ x₂)) (coeᶠ (hap Hab₂ x₂) (t₂ x₂))) (m₃ (ga₃ x₃) (gb₃ x₃) (gc₃ x₃) (coeᶠ (hap Hbc₃ x₃) (s₃ x₃)) (coeᶠ (hap Hab₃ x₃) (t₃ x₃)))) (N₂₃.compN (va₂₃ x₂ x₃ x₂₃) (vb₂₃ x₂ x₃ x₂₃) (vc₂₃ x₂ x₃ x₂₃) (coeᶠ (hap5 Dbc₂₃ x₂ x₃ x₂₃ (s₂ x₂) (s₃ x₃)) (s₂₃ x₂ x₃ x₂₃)) (coeᶠ (hap5 Dab₂₃ x₂ x₃ x₂₃ (t₂ x₂) (t₃ x₃)) (t₂₃ x₂ x₃ x₂₃)))))
           (W₁₃ : coeT {Xᵣ = X₁₃} {R = λ x₁ x₃ x₁₃ → N₁₃.homN (ua₁₃ x₁ x₃ x₁₃) (uc₁₃ x₁ x₃ x₁₃)} W₁ W₃ (λ x₁ x₃ x₁₃ → N₁₃.compN (ua₁₃ x₁ x₃ x₁₃) (ub₁₃ x₁ x₃ x₁₃) (uc₁₃ x₁ x₃ x₁₃) (s₁₃ x₁ x₃ x₁₃) (t₁₃ x₁ x₃ x₁₃)) ≡ᶠ (λ x₁ x₃ x₁₃ → coeᶠ (hap5 Dac₁₃' x₁ x₃ x₁₃ (m₁ (ga₁ x₁) (gb₁ x₁) (gc₁ x₁) (coeᶠ (hap Hbc₁ x₁) (s₁ x₁)) (coeᶠ (hap Hab₁ x₁) (t₁ x₁))) (m₃ (ga₃ x₃) (gb₃ x₃) (gc₃ x₃) (coeᶠ (hap Hbc₃ x₃) (s₃ x₃)) (coeᶠ (hap Hab₃ x₃) (t₃ x₃)))) (N₁₃.compN (va₁₃ x₁ x₃ x₁₃) (vb₁₃ x₁ x₃ x₁₃) (vc₁₃ x₁ x₃ x₁₃) (coeᶠ (hap5 Dbc₁₃ x₁ x₃ x₁₃ (s₁ x₁) (s₃ x₃)) (s₁₃ x₁ x₃ x₁₃)) (coeᶠ (hap5 Dab₁₃ x₁ x₃ x₁₃ (t₁ x₁) (t₃ x₃)) (t₁₃ x₁ x₃ x₁₃)))))
         → coeTT {T = λ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ → homT (ua₁₂ x₁ x₂ x₁₂) (ua₂₃ x₂ x₃ x₂₃) (ua₁₃ x₁ x₃ x₁₃) (uaᵀ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ) (uc₁₂ x₁ x₂ x₁₂) (uc₂₃ x₂ x₃ x₂₃) (uc₁₃ x₁ x₃ x₁₃) (ucᵀ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ)} W₁ W₂ W₃ W₁₂ W₂₃ W₁₃
                 (λ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ → compT (ua₁₂ x₁ x₂ x₁₂) (ua₂₃ x₂ x₃ x₂₃) (ua₁₃ x₁ x₃ x₁₃) (uaᵀ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ) (ub₁₂ x₁ x₂ x₁₂) (ub₂₃ x₂ x₃ x₂₃) (ub₁₃ x₁ x₃ x₁₃) (ubᵀ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ) (uc₁₂ x₁ x₂ x₁₂) (uc₂₃ x₂ x₃ x₂₃) (uc₁₃ x₁ x₃ x₁₃) (ucᵀ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ) (sᵀ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ) (tᵀ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ))
           ≡ᶠ (λ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ → coeᶠ (hapT (symR3 Hac₁ Hac₂ Hac₃ Dac₁₂ Dac₂₃ Dac₁₃ Dac₁₂' Dac₂₃' Dac₁₃' {TA = λ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ → homT (ua₁₂ x₁ x₂ x₁₂) (ua₂₃ x₂ x₃ x₂₃) (ua₁₃ x₁ x₃ x₁₃) (uaᵀ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ) (uc₁₂ x₁ x₂ x₁₂) (uc₂₃ x₂ x₃ x₂₃) (uc₁₃ x₁ x₃ x₁₃) (ucᵀ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ)} {TB = λ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ → homT (va₁₂ x₁ x₂ x₁₂) (va₂₃ x₂ x₃ x₂₃) (va₁₃ x₁ x₃ x₁₃) (vaᵀ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ) (vc₁₂ x₁ x₂ x₁₂) (vc₂₃ x₂ x₃ x₂₃) (vc₁₃ x₁ x₃ x₁₃) (vcᵀ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ)} (hsT pa₁ pa₂ pa₃ pc₁ pc₂ pc₃ Ua₁₂ Ua₂₃ Ua₁₃ Uc₁₂ Uc₂₃ Uc₁₃ Uaᵀ Ucᵀ Hac₁ Hac₂ Hac₃ Dac₁₂ Dac₂₃ Dac₁₃)) x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ (m₁ (ga₁ x₁) (gb₁ x₁) (gc₁ x₁) (coeᶠ (hap Hbc₁ x₁) (s₁ x₁)) (coeᶠ (hap Hab₁ x₁) (t₁ x₁))) (m₂ (ga₂ x₂) (gb₂ x₂) (gc₂ x₂) (coeᶠ (hap Hbc₂ x₂) (s₂ x₂)) (coeᶠ (hap Hab₂ x₂) (t₂ x₂))) (m₃ (ga₃ x₃) (gb₃ x₃) (gc₃ x₃) (coeᶠ (hap Hbc₃ x₃) (s₃ x₃)) (coeᶠ (hap Hab₃ x₃) (t₃ x₃))) (N₁₂.compN (va₁₂ x₁ x₂ x₁₂) (vb₁₂ x₁ x₂ x₁₂) (vc₁₂ x₁ x₂ x₁₂) (coeᶠ (hap5 Dbc₁₂ x₁ x₂ x₁₂ (s₁ x₁) (s₂ x₂)) (s₁₂ x₁ x₂ x₁₂)) (coeᶠ (hap5 Dab₁₂ x₁ x₂ x₁₂ (t₁ x₁) (t₂ x₂)) (t₁₂ x₁ x₂ x₁₂))) (N₂₃.compN (va₂₃ x₂ x₃ x₂₃) (vb₂₃ x₂ x₃ x₂₃) (vc₂₃ x₂ x₃ x₂₃) (coeᶠ (hap5 Dbc₂₃ x₂ x₃ x₂₃ (s₂ x₂) (s₃ x₃)) (s₂₃ x₂ x₃ x₂₃)) (coeᶠ (hap5 Dab₂₃ x₂ x₃ x₂₃ (t₂ x₂) (t₃ x₃)) (t₂₃ x₂ x₃ x₂₃))) (N₁₃.compN (va₁₃ x₁ x₃ x₁₃) (vb₁₃ x₁ x₃ x₁₃) (vc₁₃ x₁ x₃ x₁₃) (coeᶠ (hap5 Dbc₁₃ x₁ x₃ x₁₃ (s₁ x₁) (s₃ x₃)) (s₁₃ x₁ x₃ x₁₃)) (coeᶠ (hap5 Dab₁₃ x₁ x₃ x₁₃ (t₁ x₁) (t₃ x₃)) (t₁₃ x₁ x₃ x₁₃))))
                 (compT (va₁₂ x₁ x₂ x₁₂) (va₂₃ x₂ x₃ x₂₃) (va₁₃ x₁ x₃ x₁₃) (vaᵀ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ) (vb₁₂ x₁ x₂ x₁₂) (vb₂₃ x₂ x₃ x₂₃) (vb₁₃ x₁ x₃ x₁₃) (vbᵀ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ) (vc₁₂ x₁ x₂ x₁₂) (vc₂₃ x₂ x₃ x₂₃) (vc₁₃ x₁ x₃ x₁₃) (vcᵀ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ)
                        (coeᶠ (hapT (hsT pb₁ pb₂ pb₃ pc₁ pc₂ pc₃ Ub₁₂ Ub₂₃ Ub₁₃ Uc₁₂ Uc₂₃ Uc₁₃ Ubᵀ Ucᵀ Hbc₁ Hbc₂ Hbc₃ Dbc₁₂ Dbc₂₃ Dbc₁₃) x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ (s₁ x₁) (s₂ x₂) (s₃ x₃) (s₁₂ x₁ x₂ x₁₂) (s₂₃ x₂ x₃ x₂₃) (s₁₃ x₁ x₃ x₁₃)) (sᵀ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ))
                        (coeᶠ (hapT (hsT pa₁ pa₂ pa₃ pb₁ pb₂ pb₃ Ua₁₂ Ua₂₃ Ua₁₃ Ub₁₂ Ub₂₃ Ub₁₃ Uaᵀ Ubᵀ Hab₁ Hab₂ Hab₃ Dab₁₂ Dab₂₃ Dab₁₃) x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ (t₁ x₁) (t₂ x₂) (t₃ x₃) (t₁₂ x₁ x₂ x₁₂) (t₂₃ x₂ x₃ x₂₃) (t₁₃ x₁ x₃ x₁₃)) (tᵀ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ xᵀ))))
    ·[]T reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ sᵀ tᵀ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ = reflᶠ
