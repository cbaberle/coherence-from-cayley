{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- At the collage of a map F : H → K, a value over an arrow type is in normal
-- form when its fibre part is the given relational value.
--
-- Fix F : H → K, compositions m, m', a functoriality witness φ, and
-- p : hProp.  The collage is GIG F p with the normal-form composition μ of
-- Level2.Base; its composite is (m' , λ π → (m , φ ∙ ap₂ m' …)) on the nose.
-- There are three relational models (Syntax.RelationalModel):
--
--   Rr  the source H to the target K along F, φ (the relational
--       translation of the paper);
--   R⊥  the collage to the target along the codomain projection fst,
--       strictly functorial (λ … → refl);
--   R⊤  at π : ⟨ p ⟩, the collage to the source along the strict
--       projection w ↦ fst (snd w π) (λ … → refl).
--
-- At hom, the normal-form evidence at π is a triangle: over the object paths
-- (with a 2-cell q⊥ ≡ q⊤ ∙ qᵣ for each object), the collage's fibre path at
-- π is the source relation, over the two projections (TriH: at refl
-- relational values, snd (snd aₚ π) ≡ aᵣ).  compN: the composite's triangle
-- from the factors' (μ's fibre path is φ pasted, as Rr's compR).  hsN, ·CN,
-- ·[]N: the generic lemmas for the conversions hom[], ·C and ·[] (those of
-- Syntax.IdentityExtensionGeneric, over the triangle).
------------------------------------------------------------------------

module Cayley.Correctness.NormalForms.Collage where

open import Agda.Primitive
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
open import Agda.Builtin.Unit
open import Cayley.Foundations.Prelude using (_∙_ ; hProp ; ⟨_⟩)
open import Cayley.Correctness.Syntax.Base
open import Cayley.Correctness.Syntax.RelationalModel
open import Cayley.Correctness.NormalForms.Types
open import Cayley.Collage.Base using (module Graphs)
import Cayley.Recursion.Step as RC
import Cayley.LowLevels.Level1 as L1
import Cayley.Correctness.Evaluation.ExplicitTower as T

module Base {Ob : Set} {H K : Ob → Ob → Set} (F : (a b : Ob) → H a b → K a b)
            (m : RC.Comp Ob H) (m' : RC.Comp Ob K) (φ : L1.isFunctor Ob F m m') (p : hProp) where

  G : Ob → Ob → Set
  G = Graphs.GIG Ob F p

  μp : RC.Comp Ob G
  μp = T.μ Ob F m m' φ p

  module Rr = RelModel H K m m' F φ
  module R⊥ = RelModel G K μp m' (λ a b w → fst w) (λ a b c g f → refl)
  module Ip = R⊥.I₁
  module I₁ = Rr.I₁
  module I₂ = Rr.I₂

  module At (π : ⟨ p ⟩) where

    module R⊤ = RelModel G H μp m (λ a b w → fst (snd w π)) (λ a b c g f → refl)

    ----------------------------------------------------------------------
    -- hom and composition.

    -- The triangle at hom, at refl object paths: the collage's fibre path
    -- at π is the source relation, over the two projections.
    TriH : {x y : Ob} (aₚ : G x y) {a₁ : H x y} {a₂ : K x y}
         → fst (snd aₚ π) ≡ a₁ → F x y a₁ ≡ a₂ → fst aₚ ≡ a₂ → Set
    TriH aₚ refl aᵣ refl = snd (snd aₚ π) ≡ aᵣ

    HomN : {xₚ x₁ x₂ yₚ y₁ y₂ : Ob} {pa⊤ : xₚ ≡ x₁} {paᵣ : x₁ ≡ x₂} {pa⊥ : xₚ ≡ x₂}
           {pb⊤ : yₚ ≡ y₁} {pbᵣ : y₁ ≡ y₂} {pb⊥ : yₚ ≡ y₂}
         → pa⊥ ≡ pa⊤ ∙ paᵣ → pb⊥ ≡ pb⊤ ∙ pbᵣ
         → {aₚ : G xₚ yₚ} {a₁ : H x₁ y₁} {a₂ : K x₂ y₂}
         → R⊤.homR pa⊤ pb⊤ aₚ a₁ → Rr.homR paᵣ pbᵣ a₁ a₂ → R⊥.homR pa⊥ pb⊥ aₚ a₂ → Set
    HomN {pa⊤ = refl} {refl} {pb⊤ = refl} {refl} refl refl {aₚ} r⊤ rᵣ r⊥ = TriH aₚ r⊤ rᵣ r⊥

    homN : {Xₚ X₁ X₂ : Set} {X⊤ : Xₚ → X₁ → Set} {Xᵣ : X₁ → X₂ → Set} {X⊥ : Xₚ → X₂ → Set} {Xₙ : TB X⊤ Xᵣ X⊥}
           {faₚ fbₚ : Xₚ → Ob} {fa₁ fb₁ : X₁ → Ob} {fa₂ fb₂ : X₂ → Ob}
           {ua⊤ : ObR {Xᵣ = X⊤} faₚ fa₁} {uaᵣ : ObR {Xᵣ = Xᵣ} fa₁ fa₂} {ua⊥ : ObR {Xᵣ = X⊥} faₚ fa₂}
           {ub⊤ : ObR {Xᵣ = X⊤} fbₚ fb₁} {ubᵣ : ObR {Xᵣ = Xᵣ} fb₁ fb₂} {ub⊥ : ObR {Xᵣ = X⊥} fbₚ fb₂}
           (ea : ObN {Xₙ = Xₙ} ua⊤ uaᵣ ua⊥) (eb : ObN {Xₙ = Xₙ} ub⊤ ubᵣ ub⊥)
         → NFF X⊤ Xᵣ X⊥ Xₙ {λ x → G (faₚ x) (fbₚ x)} {λ x → H (fa₁ x) (fb₁ x)} {λ x → K (fa₂ x) (fb₂ x)}
               (λ xₚ x₁ x⊤ → R⊤.homR (ua⊤ xₚ x₁ x⊤) (ub⊤ xₚ x₁ x⊤))
               (λ x₁ x₂ xᵣ → Rr.homR (uaᵣ x₁ x₂ xᵣ) (ubᵣ x₁ x₂ xᵣ))
               (λ xₚ x₂ x⊥ → R⊥.homR (ua⊥ xₚ x₂ x⊥) (ub⊥ xₚ x₂ x⊥))
    apn (homN ea eb) xₚ x₁ x₂ x⊤ xᵣ x⊥ xₙ aₚ a₁ a₂ a⊤ aᵣ a⊥ =
      HomN (ea xₚ x₁ x₂ x⊤ xᵣ x⊥ xₙ) (eb xₚ x₁ x₂ x⊤ xᵣ x⊥ xₙ) a⊤ aᵣ a⊥

    -- The composite's triangle, from the factors'.
    compN : {aₚ a₁ a₂ bₚ b₁ b₂ cₚ c₁ c₂ : Ob}
            {pa⊤ : aₚ ≡ a₁} {paᵣ : a₁ ≡ a₂} {pa⊥ : aₚ ≡ a₂} {pb⊤ : bₚ ≡ b₁} {pbᵣ : b₁ ≡ b₂} {pb⊥ : bₚ ≡ b₂}
            {pc⊤ : cₚ ≡ c₁} {pcᵣ : c₁ ≡ c₂} {pc⊥ : cₚ ≡ c₂}
            (ea : pa⊥ ≡ pa⊤ ∙ paᵣ) (eb : pb⊥ ≡ pb⊤ ∙ pbᵣ) (ec : pc⊥ ≡ pc⊤ ∙ pcᵣ)
            {sₚ : G bₚ cₚ} {s₁ : H b₁ c₁} {s₂ : K b₂ c₂} {tₚ : G aₚ bₚ} {t₁ : H a₁ b₁} {t₂ : K a₂ b₂}
            {s⊤ : R⊤.homR pb⊤ pc⊤ sₚ s₁} {sᵣ : Rr.homR pbᵣ pcᵣ s₁ s₂} {s⊥ : R⊥.homR pb⊥ pc⊥ sₚ s₂}
            {t⊤ : R⊤.homR pa⊤ pb⊤ tₚ t₁} {tᵣ : Rr.homR paᵣ pbᵣ t₁ t₂} {t⊥ : R⊥.homR pa⊥ pb⊥ tₚ t₂}
          → HomN eb ec s⊤ sᵣ s⊥ → HomN ea eb t⊤ tᵣ t⊥
          → HomN ea ec (R⊤.compR pa⊤ pb⊤ pc⊤ s⊤ t⊤) (Rr.compR paᵣ pbᵣ pcᵣ sᵣ tᵣ) (R⊥.compR pa⊥ pb⊥ pc⊥ s⊥ t⊥)
    compN {pa⊤ = refl} {refl} {pb⊤ = refl} {refl} {pc⊤ = refl} {refl} refl refl refl
          {s⊤ = refl} {s⊥ = refl} {t⊤ = refl} {t⊥ = refl} refl refl = refl

    -- The hom relation along object substitution.
    hsN : {Xₚ X₁ X₂ : Set} {X⊤ : Xₚ → X₁ → Set} {Xᵣ : X₁ → X₂ → Set} {X⊥ : Xₚ → X₂ → Set} {Xₙ : TB X⊤ Xᵣ X⊥}
          {faₚ gaₚ fbₚ gbₚ : Xₚ → Ob} {fa₁ ga₁ fb₁ gb₁ : X₁ → Ob} {fa₂ ga₂ fb₂ gb₂ : X₂ → Ob}
          (paₚ : faₚ ≡ᶠ gaₚ) (pa₁ : fa₁ ≡ᶠ ga₁) (pa₂ : fa₂ ≡ᶠ ga₂)
          (pbₚ : fbₚ ≡ᶠ gbₚ) (pb₁ : fb₁ ≡ᶠ gb₁) (pb₂ : fb₂ ≡ᶠ gb₂)
          {ua⊤ : ObR {Xᵣ = X⊤} faₚ fa₁} {uaᵣ : ObR {Xᵣ = Xᵣ} fa₁ fa₂} {ua⊥ : ObR {Xᵣ = X⊥} faₚ fa₂}
          {va⊤ : ObR {Xᵣ = X⊤} gaₚ ga₁} {vaᵣ : ObR {Xᵣ = Xᵣ} ga₁ ga₂} {va⊥ : ObR {Xᵣ = X⊥} gaₚ ga₂}
          {ub⊤ : ObR {Xᵣ = X⊤} fbₚ fb₁} {ubᵣ : ObR {Xᵣ = Xᵣ} fb₁ fb₂} {ub⊥ : ObR {Xᵣ = X⊥} fbₚ fb₂}
          {vb⊤ : ObR {Xᵣ = X⊤} gbₚ gb₁} {vbᵣ : ObR {Xᵣ = Xᵣ} gb₁ gb₂} {vb⊥ : ObR {Xᵣ = X⊥} gbₚ gb₂}
          (Ua⊤ : coeO paₚ pa₁ ua⊤ ≡ᶠ va⊤) (Uaᵣ : coeO pa₁ pa₂ uaᵣ ≡ᶠ vaᵣ) (Ua⊥ : coeO paₚ pa₂ ua⊥ ≡ᶠ va⊥)
          (Ub⊤ : coeO pbₚ pb₁ ub⊤ ≡ᶠ vb⊤) (Ubᵣ : coeO pb₁ pb₂ ubᵣ ≡ᶠ vbᵣ) (Ub⊥ : coeO pbₚ pb₂ ub⊥ ≡ᶠ vb⊥)
          {uaₙ : ObN {Xₙ = Xₙ} ua⊤ uaᵣ ua⊥} {vaₙ : ObN {Xₙ = Xₙ} va⊤ vaᵣ va⊥}
          {ubₙ : ObN {Xₙ = Xₙ} ub⊤ ubᵣ ub⊥} {vbₙ : ObN {Xₙ = Xₙ} vb⊤ vbᵣ vb⊥}
          (UEa : coeON {Xₙ = Xₙ} paₚ pa₁ pa₂ Ua⊤ Uaᵣ Ua⊥ uaₙ ≡ᶠ vaₙ) (UEb : coeON {Xₙ = Xₙ} pbₚ pb₁ pb₂ Ub⊤ Ubᵣ Ub⊥ ubₙ ≡ᶠ vbₙ)
          (Pₚ : (λ x → G (faₚ x) (fbₚ x)) ≡ᶠ (λ x → G (gaₚ x) (gbₚ x)))
          (P₁ : (λ x → H (fa₁ x) (fb₁ x)) ≡ᶠ (λ x → H (ga₁ x) (gb₁ x)))
          (P₂ : (λ x → K (fa₂ x) (fb₂ x)) ≡ᶠ (λ x → K (ga₂ x) (gb₂ x)))
          (P⊤ : _≡ᶠ_ {A = RelF X⊤ (λ x → G (faₚ x) (fbₚ x)) (λ x → H (fa₁ x) (fb₁ x))}
                     (λ xₚ x₁ x⊤ → R⊤.homR (ua⊤ xₚ x₁ x⊤) (ub⊤ xₚ x₁ x⊤))
                     (rx Pₚ P₁ (λ xₚ x₁ x⊤ → R⊤.homR (va⊤ xₚ x₁ x⊤) (vb⊤ xₚ x₁ x⊤))))
          (Pᵣ : _≡ᶠ_ {A = RelF Xᵣ (λ x → H (fa₁ x) (fb₁ x)) (λ x → K (fa₂ x) (fb₂ x))}
                     (λ x₁ x₂ xᵣ → Rr.homR (uaᵣ x₁ x₂ xᵣ) (ubᵣ x₁ x₂ xᵣ))
                     (rx P₁ P₂ (λ x₁ x₂ xᵣ → Rr.homR (vaᵣ x₁ x₂ xᵣ) (vbᵣ x₁ x₂ xᵣ))))
          (P⊥ : _≡ᶠ_ {A = RelF X⊥ (λ x → G (faₚ x) (fbₚ x)) (λ x → K (fa₂ x) (fb₂ x))}
                     (λ xₚ x₂ x⊥ → R⊥.homR (ua⊥ xₚ x₂ x⊥) (ub⊥ xₚ x₂ x⊥))
                     (rx Pₚ P₂ (λ xₚ x₂ x⊥ → R⊥.homR (va⊥ xₚ x₂ x⊥) (vb⊥ xₚ x₂ x⊥))))
        → homN {Xₙ = Xₙ} {ua⊤ = ua⊤} {uaᵣ = uaᵣ} {ua⊥ = ua⊥} {ub⊤ = ub⊤} {ubᵣ = ubᵣ} {ub⊥ = ub⊥} uaₙ ubₙ
          ≡ᶠ exN Pₚ P₁ P₂ P⊤ Pᵣ P⊥ (homN {Xₙ = Xₙ} {ua⊤ = va⊤} {uaᵣ = vaᵣ} {ua⊥ = va⊥} {ub⊤ = vb⊤} {ubᵣ = vbᵣ} {ub⊥ = vb⊥} vaₙ vbₙ)
    hsN reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ
        reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ = reflᶠ

    -- Composition along a conversion of each factor (·C).
    ·CN : {Xₚ X₁ X₂ : Set} {X⊤ : Xₚ → X₁ → Set} {Xᵣ : X₁ → X₂ → Set} {X⊥ : Xₚ → X₂ → Set} {Xₙ : TB X⊤ Xᵣ X⊥}
          {faₚ fbₚ fcₚ : Xₚ → Ob} {fa₁ fb₁ fc₁ : X₁ → Ob} {fa₂ fb₂ fc₂ : X₂ → Ob}
          (ua⊤ : ObR {Xᵣ = X⊤} faₚ fa₁) (uaᵣ : ObR {Xᵣ = Xᵣ} fa₁ fa₂) (ua⊥ : ObR {Xᵣ = X⊥} faₚ fa₂)
          (ub⊤ : ObR {Xᵣ = X⊤} fbₚ fb₁) (ubᵣ : ObR {Xᵣ = Xᵣ} fb₁ fb₂) (ub⊥ : ObR {Xᵣ = X⊥} fbₚ fb₂)
          (uc⊤ : ObR {Xᵣ = X⊤} fcₚ fc₁) (ucᵣ : ObR {Xᵣ = Xᵣ} fc₁ fc₂) (uc⊥ : ObR {Xᵣ = X⊥} fcₚ fc₂)
          (uaₙ : ObN {Xₙ = Xₙ} ua⊤ uaᵣ ua⊥) (ubₙ : ObN {Xₙ = Xₙ} ub⊤ ubᵣ ub⊥) (ucₙ : ObN {Xₙ = Xₙ} uc⊤ ucᵣ uc⊥)
          {sₚ sₚ' : (x : Xₚ) → G (fbₚ x) (fcₚ x)} {s₁ s₁' : (x : X₁) → H (fb₁ x) (fc₁ x)} {s₂ s₂' : (x : X₂) → K (fb₂ x) (fc₂ x)}
          (Sₚ : sₚ ≡ᶠ sₚ') (S₁ : s₁ ≡ᶠ s₁') (S₂ : s₂ ≡ᶠ s₂')
          {s⊤ : TmR X⊤ (λ xₚ x₁ x⊤ → R⊤.homR (ub⊤ xₚ x₁ x⊤) (uc⊤ xₚ x₁ x⊤)) sₚ s₁}
          {sᵣ : TmR Xᵣ (λ x₁ x₂ xᵣ → Rr.homR (ubᵣ x₁ x₂ xᵣ) (ucᵣ x₁ x₂ xᵣ)) s₁ s₂}
          {s⊥ : TmR X⊥ (λ xₚ x₂ x⊥ → R⊥.homR (ub⊥ xₚ x₂ x⊥) (uc⊥ xₚ x₂ x⊥)) sₚ s₂}
          {s⊤' : TmR X⊤ (λ xₚ x₁ x⊤ → R⊤.homR (ub⊤ xₚ x₁ x⊤) (uc⊤ xₚ x₁ x⊤)) sₚ' s₁'}
          {sᵣ' : TmR Xᵣ (λ x₁ x₂ xᵣ → Rr.homR (ubᵣ x₁ x₂ xᵣ) (ucᵣ x₁ x₂ xᵣ)) s₁' s₂'}
          {s⊥' : TmR X⊥ (λ xₚ x₂ x⊥ → R⊥.homR (ub⊥ xₚ x₂ x⊥) (uc⊥ xₚ x₂ x⊥)) sₚ' s₂'}
          (S⊤ : coeT {Xᵣ = X⊤} {R = λ xₚ x₁ x⊤ → R⊤.homR (ub⊤ xₚ x₁ x⊤) (uc⊤ xₚ x₁ x⊤)} Sₚ S₁ s⊤ ≡ᶠ s⊤')
          (Sᵣ : coeT {Xᵣ = Xᵣ} {R = λ x₁ x₂ xᵣ → Rr.homR (ubᵣ x₁ x₂ xᵣ) (ucᵣ x₁ x₂ xᵣ)} S₁ S₂ sᵣ ≡ᶠ sᵣ')
          (S⊥ : coeT {Xᵣ = X⊥} {R = λ xₚ x₂ x⊥ → R⊥.homR (ub⊥ xₚ x₂ x⊥) (uc⊥ xₚ x₂ x⊥)} Sₚ S₂ s⊥ ≡ᶠ s⊥')
          {sₙ : TmN (homN {Xₙ = Xₙ} {ua⊤ = ub⊤} {uaᵣ = ubᵣ} {ua⊥ = ub⊥} {ub⊤ = uc⊤} {ubᵣ = ucᵣ} {ub⊥ = uc⊥} ubₙ ucₙ)
                    sₚ s₁ s₂ s⊤ sᵣ s⊥}
          {sₙ' : TmN (homN {Xₙ = Xₙ} {ua⊤ = ub⊤} {uaᵣ = ubᵣ} {ua⊥ = ub⊥} {ub⊤ = uc⊤} {ubᵣ = ucᵣ} {ub⊥ = uc⊥} ubₙ ucₙ)
                     sₚ' s₁' s₂' s⊤' sᵣ' s⊥'}
          (Sₙ : coeTN {N = homN {Xₙ = Xₙ} {ua⊤ = ub⊤} {uaᵣ = ubᵣ} {ua⊥ = ub⊥} {ub⊤ = uc⊤} {ubᵣ = ucᵣ} {ub⊥ = uc⊥} ubₙ ucₙ}
                      Sₚ S₁ S₂ S⊤ Sᵣ S⊥ sₙ ≡ᶠ sₙ')
          {tₚ tₚ' : (x : Xₚ) → G (faₚ x) (fbₚ x)} {t₁ t₁' : (x : X₁) → H (fa₁ x) (fb₁ x)} {t₂ t₂' : (x : X₂) → K (fa₂ x) (fb₂ x)}
          (Tₚ : tₚ ≡ᶠ tₚ') (T₁ : t₁ ≡ᶠ t₁') (T₂ : t₂ ≡ᶠ t₂')
          {t⊤ : TmR X⊤ (λ xₚ x₁ x⊤ → R⊤.homR (ua⊤ xₚ x₁ x⊤) (ub⊤ xₚ x₁ x⊤)) tₚ t₁}
          {tᵣ : TmR Xᵣ (λ x₁ x₂ xᵣ → Rr.homR (uaᵣ x₁ x₂ xᵣ) (ubᵣ x₁ x₂ xᵣ)) t₁ t₂}
          {t⊥ : TmR X⊥ (λ xₚ x₂ x⊥ → R⊥.homR (ua⊥ xₚ x₂ x⊥) (ub⊥ xₚ x₂ x⊥)) tₚ t₂}
          {t⊤' : TmR X⊤ (λ xₚ x₁ x⊤ → R⊤.homR (ua⊤ xₚ x₁ x⊤) (ub⊤ xₚ x₁ x⊤)) tₚ' t₁'}
          {tᵣ' : TmR Xᵣ (λ x₁ x₂ xᵣ → Rr.homR (uaᵣ x₁ x₂ xᵣ) (ubᵣ x₁ x₂ xᵣ)) t₁' t₂'}
          {t⊥' : TmR X⊥ (λ xₚ x₂ x⊥ → R⊥.homR (ua⊥ xₚ x₂ x⊥) (ub⊥ xₚ x₂ x⊥)) tₚ' t₂'}
          (T⊤ : coeT {Xᵣ = X⊤} {R = λ xₚ x₁ x⊤ → R⊤.homR (ua⊤ xₚ x₁ x⊤) (ub⊤ xₚ x₁ x⊤)} Tₚ T₁ t⊤ ≡ᶠ t⊤')
          (Tᵣ : coeT {Xᵣ = Xᵣ} {R = λ x₁ x₂ xᵣ → Rr.homR (uaᵣ x₁ x₂ xᵣ) (ubᵣ x₁ x₂ xᵣ)} T₁ T₂ tᵣ ≡ᶠ tᵣ')
          (T⊥ : coeT {Xᵣ = X⊥} {R = λ xₚ x₂ x⊥ → R⊥.homR (ua⊥ xₚ x₂ x⊥) (ub⊥ xₚ x₂ x⊥)} Tₚ T₂ t⊥ ≡ᶠ t⊥')
          {tₙ : TmN (homN {Xₙ = Xₙ} {ua⊤ = ua⊤} {uaᵣ = uaᵣ} {ua⊥ = ua⊥} {ub⊤ = ub⊤} {ubᵣ = ubᵣ} {ub⊥ = ub⊥} uaₙ ubₙ)
                    tₚ t₁ t₂ t⊤ tᵣ t⊥}
          {tₙ' : TmN (homN {Xₙ = Xₙ} {ua⊤ = ua⊤} {uaᵣ = uaᵣ} {ua⊥ = ua⊥} {ub⊤ = ub⊤} {ubᵣ = ubᵣ} {ub⊥ = ub⊥} uaₙ ubₙ)
                     tₚ' t₁' t₂' t⊤' tᵣ' t⊥'}
          (Tₙ : coeTN {N = homN {Xₙ = Xₙ} {ua⊤ = ua⊤} {uaᵣ = uaᵣ} {ua⊥ = ua⊥} {ub⊤ = ub⊤} {ubᵣ = ubᵣ} {ub⊥ = ub⊥} uaₙ ubₙ}
                      Tₚ T₁ T₂ T⊤ Tᵣ T⊥ tₙ ≡ᶠ tₙ')
          (Wₚ : (λ γ → μp (faₚ γ) (fbₚ γ) (fcₚ γ) (sₚ γ) (tₚ γ)) ≡ᶠ (λ γ → μp (faₚ γ) (fbₚ γ) (fcₚ γ) (sₚ' γ) (tₚ' γ)))
          (W₁ : (λ γ → m (fa₁ γ) (fb₁ γ) (fc₁ γ) (s₁ γ) (t₁ γ)) ≡ᶠ (λ γ → m (fa₁ γ) (fb₁ γ) (fc₁ γ) (s₁' γ) (t₁' γ)))
          (W₂ : (λ γ → m' (fa₂ γ) (fb₂ γ) (fc₂ γ) (s₂ γ) (t₂ γ)) ≡ᶠ (λ γ → m' (fa₂ γ) (fb₂ γ) (fc₂ γ) (s₂' γ) (t₂' γ)))
          (W⊤ : coeT {Xᵣ = X⊤} {R = λ xₚ x₁ x⊤ → R⊤.homR (ua⊤ xₚ x₁ x⊤) (uc⊤ xₚ x₁ x⊤)} Wₚ W₁
                     (λ xₚ x₁ x⊤ → R⊤.compR (ua⊤ xₚ x₁ x⊤) (ub⊤ xₚ x₁ x⊤) (uc⊤ xₚ x₁ x⊤) (s⊤ xₚ x₁ x⊤) (t⊤ xₚ x₁ x⊤))
                ≡ᶠ (λ xₚ x₁ x⊤ → R⊤.compR (ua⊤ xₚ x₁ x⊤) (ub⊤ xₚ x₁ x⊤) (uc⊤ xₚ x₁ x⊤) (s⊤' xₚ x₁ x⊤) (t⊤' xₚ x₁ x⊤)))
          (Wᵣ : coeT {Xᵣ = Xᵣ} {R = λ x₁ x₂ xᵣ → Rr.homR (uaᵣ x₁ x₂ xᵣ) (ucᵣ x₁ x₂ xᵣ)} W₁ W₂
                     (λ x₁ x₂ xᵣ → Rr.compR (uaᵣ x₁ x₂ xᵣ) (ubᵣ x₁ x₂ xᵣ) (ucᵣ x₁ x₂ xᵣ) (sᵣ x₁ x₂ xᵣ) (tᵣ x₁ x₂ xᵣ))
                ≡ᶠ (λ x₁ x₂ xᵣ → Rr.compR (uaᵣ x₁ x₂ xᵣ) (ubᵣ x₁ x₂ xᵣ) (ucᵣ x₁ x₂ xᵣ) (sᵣ' x₁ x₂ xᵣ) (tᵣ' x₁ x₂ xᵣ)))
          (W⊥ : coeT {Xᵣ = X⊥} {R = λ xₚ x₂ x⊥ → R⊥.homR (ua⊥ xₚ x₂ x⊥) (uc⊥ xₚ x₂ x⊥)} Wₚ W₂
                     (λ xₚ x₂ x⊥ → R⊥.compR (ua⊥ xₚ x₂ x⊥) (ub⊥ xₚ x₂ x⊥) (uc⊥ xₚ x₂ x⊥) (s⊥ xₚ x₂ x⊥) (t⊥ xₚ x₂ x⊥))
                ≡ᶠ (λ xₚ x₂ x⊥ → R⊥.compR (ua⊥ xₚ x₂ x⊥) (ub⊥ xₚ x₂ x⊥) (uc⊥ xₚ x₂ x⊥) (s⊥' xₚ x₂ x⊥) (t⊥' xₚ x₂ x⊥)))
        → coeTN {N = homN {Xₙ = Xₙ} {ua⊤ = ua⊤} {uaᵣ = uaᵣ} {ua⊥ = ua⊥} {ub⊤ = uc⊤} {ubᵣ = ucᵣ} {ub⊥ = uc⊥} uaₙ ucₙ}
                Wₚ W₁ W₂ W⊤ Wᵣ W⊥
                (λ xₚ x₁ x₂ x⊤ xᵣ x⊥ xₙ → compN {pa⊤ = ua⊤ xₚ x₁ x⊤} {paᵣ = uaᵣ x₁ x₂ xᵣ} {pa⊥ = ua⊥ xₚ x₂ x⊥}
                                      {pb⊤ = ub⊤ xₚ x₁ x⊤} {pbᵣ = ubᵣ x₁ x₂ xᵣ} {pb⊥ = ub⊥ xₚ x₂ x⊥}
                                      {pc⊤ = uc⊤ xₚ x₁ x⊤} {pcᵣ = ucᵣ x₁ x₂ xᵣ} {pc⊥ = uc⊥ xₚ x₂ x⊥}
                                      (uaₙ xₚ x₁ x₂ x⊤ xᵣ x⊥ xₙ) (ubₙ xₚ x₁ x₂ x⊤ xᵣ x⊥ xₙ) (ucₙ xₚ x₁ x₂ x⊤ xᵣ x⊥ xₙ)
                                      {s⊤ = s⊤ xₚ x₁ x⊤} {sᵣ = sᵣ x₁ x₂ xᵣ} {s⊥ = s⊥ xₚ x₂ x⊥}
                                      {t⊤ = t⊤ xₚ x₁ x⊤} {tᵣ = tᵣ x₁ x₂ xᵣ} {t⊥ = t⊥ xₚ x₂ x⊥}
                                      (sₙ xₚ x₁ x₂ x⊤ xᵣ x⊥ xₙ) (tₙ xₚ x₁ x₂ x⊤ xᵣ x⊥ xₙ))
          ≡ᶠ (λ xₚ x₁ x₂ x⊤ xᵣ x⊥ xₙ → compN {pa⊤ = ua⊤ xₚ x₁ x⊤} {paᵣ = uaᵣ x₁ x₂ xᵣ} {pa⊥ = ua⊥ xₚ x₂ x⊥}
                                      {pb⊤ = ub⊤ xₚ x₁ x⊤} {pbᵣ = ubᵣ x₁ x₂ xᵣ} {pb⊥ = ub⊥ xₚ x₂ x⊥}
                                      {pc⊤ = uc⊤ xₚ x₁ x⊤} {pcᵣ = ucᵣ x₁ x₂ xᵣ} {pc⊥ = uc⊥ xₚ x₂ x⊥}
                                      (uaₙ xₚ x₁ x₂ x⊤ xᵣ x⊥ xₙ) (ubₙ xₚ x₁ x₂ x⊤ xᵣ x⊥ xₙ) (ucₙ xₚ x₁ x₂ x⊤ xᵣ x⊥ xₙ)
                                      {s⊤ = s⊤' xₚ x₁ x⊤} {sᵣ = sᵣ' x₁ x₂ xᵣ} {s⊥ = s⊥' xₚ x₂ x⊥}
                                      {t⊤ = t⊤' xₚ x₁ x⊤} {tᵣ = tᵣ' x₁ x₂ xᵣ} {t⊥ = t⊥' xₚ x₂ x⊥}
                                      (sₙ' xₚ x₁ x₂ x⊤ xᵣ x⊥ xₙ) (tₙ' xₚ x₁ x₂ x⊤ xᵣ x⊥ xₙ))
    ·CN ua⊤ uaᵣ ua⊥ ub⊤ ubᵣ ub⊥ uc⊤ ucᵣ uc⊥ uaₙ ubₙ ucₙ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ
        reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ = reflᶠ

    -- Composition under substitution (·[]): the triangle of the composite
    -- of the substituted factors, along hom[] at each factor.
    ·[]N : {Xₚ X₁ X₂ : Set} {X⊤ : Xₚ → X₁ → Set} {Xᵣ : X₁ → X₂ → Set} {X⊥ : Xₚ → X₂ → Set} {Xₙ : TB X⊤ Xᵣ X⊥}
           {faₚ gaₚ fbₚ gbₚ fcₚ gcₚ : Xₚ → Ob} {fa₁ ga₁ fb₁ gb₁ fc₁ gc₁ : X₁ → Ob} {fa₂ ga₂ fb₂ gb₂ fc₂ gc₂ : X₂ → Ob}
           (paₚ : faₚ ≡ᶠ gaₚ) (pa₁ : fa₁ ≡ᶠ ga₁) (pa₂ : fa₂ ≡ᶠ ga₂) (pbₚ : fbₚ ≡ᶠ gbₚ) (pb₁ : fb₁ ≡ᶠ gb₁) (pb₂ : fb₂ ≡ᶠ gb₂)
           (pcₚ : fcₚ ≡ᶠ gcₚ) (pc₁ : fc₁ ≡ᶠ gc₁) (pc₂ : fc₂ ≡ᶠ gc₂)
           {ua⊤ : ObR {Xᵣ = X⊤} faₚ fa₁} {uaᵣ : ObR {Xᵣ = Xᵣ} fa₁ fa₂} {ua⊥ : ObR {Xᵣ = X⊥} faₚ fa₂}
           {va⊤ : ObR {Xᵣ = X⊤} gaₚ ga₁} {vaᵣ : ObR {Xᵣ = Xᵣ} ga₁ ga₂} {va⊥ : ObR {Xᵣ = X⊥} gaₚ ga₂}
           {ub⊤ : ObR {Xᵣ = X⊤} fbₚ fb₁} {ubᵣ : ObR {Xᵣ = Xᵣ} fb₁ fb₂} {ub⊥ : ObR {Xᵣ = X⊥} fbₚ fb₂}
           {vb⊤ : ObR {Xᵣ = X⊤} gbₚ gb₁} {vbᵣ : ObR {Xᵣ = Xᵣ} gb₁ gb₂} {vb⊥ : ObR {Xᵣ = X⊥} gbₚ gb₂}
           {uc⊤ : ObR {Xᵣ = X⊤} fcₚ fc₁} {ucᵣ : ObR {Xᵣ = Xᵣ} fc₁ fc₂} {uc⊥ : ObR {Xᵣ = X⊥} fcₚ fc₂}
           {vc⊤ : ObR {Xᵣ = X⊤} gcₚ gc₁} {vcᵣ : ObR {Xᵣ = Xᵣ} gc₁ gc₂} {vc⊥ : ObR {Xᵣ = X⊥} gcₚ gc₂}
           (Ua⊤ : coeO paₚ pa₁ ua⊤ ≡ᶠ va⊤) (Uaᵣ : coeO pa₁ pa₂ uaᵣ ≡ᶠ vaᵣ) (Ua⊥ : coeO paₚ pa₂ ua⊥ ≡ᶠ va⊥)
           (Ub⊤ : coeO pbₚ pb₁ ub⊤ ≡ᶠ vb⊤) (Ubᵣ : coeO pb₁ pb₂ ubᵣ ≡ᶠ vbᵣ) (Ub⊥ : coeO pbₚ pb₂ ub⊥ ≡ᶠ vb⊥)
           (Uc⊤ : coeO pcₚ pc₁ uc⊤ ≡ᶠ vc⊤) (Ucᵣ : coeO pc₁ pc₂ ucᵣ ≡ᶠ vcᵣ) (Uc⊥ : coeO pcₚ pc₂ uc⊥ ≡ᶠ vc⊥)
           {uaₙ : ObN {Xₙ = Xₙ} ua⊤ uaᵣ ua⊥} {vaₙ : ObN {Xₙ = Xₙ} va⊤ vaᵣ va⊥} {ubₙ : ObN {Xₙ = Xₙ} ub⊤ ubᵣ ub⊥} {vbₙ : ObN {Xₙ = Xₙ} vb⊤ vbᵣ vb⊥} {ucₙ : ObN {Xₙ = Xₙ} uc⊤ ucᵣ uc⊥} {vcₙ : ObN {Xₙ = Xₙ} vc⊤ vcᵣ vc⊥}
           (UEa : coeON {Xₙ = Xₙ} paₚ pa₁ pa₂ Ua⊤ Uaᵣ Ua⊥ uaₙ ≡ᶠ vaₙ) (UEb : coeON {Xₙ = Xₙ} pbₚ pb₁ pb₂ Ub⊤ Ubᵣ Ub⊥ ubₙ ≡ᶠ vbₙ)
           (UEc : coeON {Xₙ = Xₙ} pcₚ pc₁ pc₂ Uc⊤ Ucᵣ Uc⊥ ucₙ ≡ᶠ vcₙ)
           (Habₚ : (λ x → G (faₚ x) (fbₚ x)) ≡ᶠ (λ x → G (gaₚ x) (gbₚ x)))
           (Hab₁ : (λ x → H (fa₁ x) (fb₁ x)) ≡ᶠ (λ x → H (ga₁ x) (gb₁ x)))
           (Hab₂ : (λ x → K (fa₂ x) (fb₂ x)) ≡ᶠ (λ x → K (ga₂ x) (gb₂ x)))
           (Hbcₚ : (λ x → G (fbₚ x) (fcₚ x)) ≡ᶠ (λ x → G (gbₚ x) (gcₚ x)))
           (Hbc₁ : (λ x → H (fb₁ x) (fc₁ x)) ≡ᶠ (λ x → H (gb₁ x) (gc₁ x)))
           (Hbc₂ : (λ x → K (fb₂ x) (fc₂ x)) ≡ᶠ (λ x → K (gb₂ x) (gc₂ x)))
           (Hacₚ : (λ x → G (faₚ x) (fcₚ x)) ≡ᶠ (λ x → G (gaₚ x) (gcₚ x)))
           (Hac₁ : (λ x → H (fa₁ x) (fc₁ x)) ≡ᶠ (λ x → H (ga₁ x) (gc₁ x)))
           (Hac₂ : (λ x → K (fa₂ x) (fc₂ x)) ≡ᶠ (λ x → K (ga₂ x) (gc₂ x)))
           {sₚ : (x : Xₚ) → G (fbₚ x) (fcₚ x)} {s₁ : (x : X₁) → H (fb₁ x) (fc₁ x)} {s₂ : (x : X₂) → K (fb₂ x) (fc₂ x)}
           {s⊤ : TmR X⊤ (λ xₚ x₁ x⊤ → R⊤.homR (ub⊤ xₚ x₁ x⊤) (uc⊤ xₚ x₁ x⊤)) sₚ s₁}
           {sᵣ : TmR Xᵣ (λ x₁ x₂ xᵣ → Rr.homR (ubᵣ x₁ x₂ xᵣ) (ucᵣ x₁ x₂ xᵣ)) s₁ s₂}
           {s⊥ : TmR X⊥ (λ xₚ x₂ x⊥ → R⊥.homR (ub⊥ xₚ x₂ x⊥) (uc⊥ xₚ x₂ x⊥)) sₚ s₂}
           (sₙ : TmN (homN {Xₙ = Xₙ} {ua⊤ = ub⊤} {uaᵣ = ubᵣ} {ua⊥ = ub⊥} {ub⊤ = uc⊤} {ubᵣ = ucᵣ} {ub⊥ = uc⊥} ubₙ ucₙ) sₚ s₁ s₂ s⊤ sᵣ s⊥)
           {tₚ : (x : Xₚ) → G (faₚ x) (fbₚ x)} {t₁ : (x : X₁) → H (fa₁ x) (fb₁ x)} {t₂ : (x : X₂) → K (fa₂ x) (fb₂ x)}
           {t⊤ : TmR X⊤ (λ xₚ x₁ x⊤ → R⊤.homR (ua⊤ xₚ x₁ x⊤) (ub⊤ xₚ x₁ x⊤)) tₚ t₁}
           {tᵣ : TmR Xᵣ (λ x₁ x₂ xᵣ → Rr.homR (uaᵣ x₁ x₂ xᵣ) (ubᵣ x₁ x₂ xᵣ)) t₁ t₂}
           {t⊥ : TmR X⊥ (λ xₚ x₂ x⊥ → R⊥.homR (ua⊥ xₚ x₂ x⊥) (ub⊥ xₚ x₂ x⊥)) tₚ t₂}
           (tₙ : TmN (homN {Xₙ = Xₙ} {ua⊤ = ua⊤} {uaᵣ = uaᵣ} {ua⊥ = ua⊥} {ub⊤ = ub⊤} {ubᵣ = ubᵣ} {ub⊥ = ub⊥} uaₙ ubₙ) tₚ t₁ t₂ t⊤ tᵣ t⊥)
           (Wₚ : (λ γ → μp (faₚ γ) (fbₚ γ) (fcₚ γ) (sₚ γ) (tₚ γ))
                 ≡ᶠ (λ γ → coeᶠ (hap (symᶠ Hacₚ) γ) (μp (gaₚ γ) (gbₚ γ) (gcₚ γ) (coeᶠ (hap Hbcₚ γ) (sₚ γ)) (coeᶠ (hap Habₚ γ) (tₚ γ)))))
           (W₁ : (λ γ → m (fa₁ γ) (fb₁ γ) (fc₁ γ) (s₁ γ) (t₁ γ))
                 ≡ᶠ (λ γ → coeᶠ (hap (symᶠ Hac₁) γ) (m (ga₁ γ) (gb₁ γ) (gc₁ γ) (coeᶠ (hap Hbc₁ γ) (s₁ γ)) (coeᶠ (hap Hab₁ γ) (t₁ γ)))))
           (W₂ : (λ γ → m' (fa₂ γ) (fb₂ γ) (fc₂ γ) (s₂ γ) (t₂ γ))
                 ≡ᶠ (λ γ → coeᶠ (hap (symᶠ Hac₂) γ) (m' (ga₂ γ) (gb₂ γ) (gc₂ γ) (coeᶠ (hap Hbc₂ γ) (s₂ γ)) (coeᶠ (hap Hab₂ γ) (t₂ γ)))))
           (W⊤ : coeT {Xᵣ = X⊤} {R = λ xₚ x₁ x⊤ → R⊤.homR (ua⊤ xₚ x₁ x⊤) (uc⊤ xₚ x₁ x⊤)} Wₚ W₁
                      (λ xₚ x₁ x⊤ → R⊤.compR (ua⊤ xₚ x₁ x⊤) (ub⊤ xₚ x₁ x⊤) (uc⊤ xₚ x₁ x⊤) (s⊤ xₚ x₁ x⊤) (t⊤ xₚ x₁ x⊤))
                 ≡ᶠ (λ xₚ x₁ x⊤ → coeᶠ (hap5 (symR {Xᵣ = X⊤} Hacₚ Hac₁ {RA = λ yₚ y₁ y⊤ → R⊤.homR (ua⊤ yₚ y₁ y⊤) (uc⊤ yₚ y₁ y⊤)}
                                                      {RB = λ yₚ y₁ y⊤ → R⊤.homR (va⊤ yₚ y₁ y⊤) (vc⊤ yₚ y₁ y⊤)}
                                                      (R⊤.hsR paₚ pa₁ pcₚ pc₁ Ua⊤ Uc⊤ Hacₚ Hac₁)) xₚ x₁ x⊤
                                              (μp (gaₚ xₚ) (gbₚ xₚ) (gcₚ xₚ) (coeᶠ (hap Hbcₚ xₚ) (sₚ xₚ)) (coeᶠ (hap Habₚ xₚ) (tₚ xₚ))) (m (ga₁ x₁) (gb₁ x₁) (gc₁ x₁) (coeᶠ (hap Hbc₁ x₁) (s₁ x₁)) (coeᶠ (hap Hab₁ x₁) (t₁ x₁))))
                                        (R⊤.compR (va⊤ xₚ x₁ x⊤) (vb⊤ xₚ x₁ x⊤) (vc⊤ xₚ x₁ x⊤) (coeᶠ (hap5 (R⊤.hsR pbₚ pb₁ pcₚ pc₁ Ub⊤ Uc⊤ Hbcₚ Hbc₁) xₚ x₁ x⊤ (sₚ xₚ) (s₁ x₁)) (s⊤ xₚ x₁ x⊤)) (coeᶠ (hap5 (R⊤.hsR paₚ pa₁ pbₚ pb₁ Ua⊤ Ub⊤ Habₚ Hab₁) xₚ x₁ x⊤ (tₚ xₚ) (t₁ x₁)) (t⊤ xₚ x₁ x⊤)))))
           (Wᵣ : coeT {Xᵣ = Xᵣ} {R = λ x₁ x₂ xᵣ → Rr.homR (uaᵣ x₁ x₂ xᵣ) (ucᵣ x₁ x₂ xᵣ)} W₁ W₂
                      (λ x₁ x₂ xᵣ → Rr.compR (uaᵣ x₁ x₂ xᵣ) (ubᵣ x₁ x₂ xᵣ) (ucᵣ x₁ x₂ xᵣ) (sᵣ x₁ x₂ xᵣ) (tᵣ x₁ x₂ xᵣ))
                 ≡ᶠ (λ x₁ x₂ xᵣ → coeᶠ (hap5 (symR {Xᵣ = Xᵣ} Hac₁ Hac₂ {RA = λ y₁ y₂ yᵣ → Rr.homR (uaᵣ y₁ y₂ yᵣ) (ucᵣ y₁ y₂ yᵣ)}
                                                      {RB = λ y₁ y₂ yᵣ → Rr.homR (vaᵣ y₁ y₂ yᵣ) (vcᵣ y₁ y₂ yᵣ)}
                                                      (Rr.hsR pa₁ pa₂ pc₁ pc₂ Uaᵣ Ucᵣ Hac₁ Hac₂)) x₁ x₂ xᵣ
                                              (m (ga₁ x₁) (gb₁ x₁) (gc₁ x₁) (coeᶠ (hap Hbc₁ x₁) (s₁ x₁)) (coeᶠ (hap Hab₁ x₁) (t₁ x₁))) (m' (ga₂ x₂) (gb₂ x₂) (gc₂ x₂) (coeᶠ (hap Hbc₂ x₂) (s₂ x₂)) (coeᶠ (hap Hab₂ x₂) (t₂ x₂))))
                                        (Rr.compR (vaᵣ x₁ x₂ xᵣ) (vbᵣ x₁ x₂ xᵣ) (vcᵣ x₁ x₂ xᵣ) (coeᶠ (hap5 (Rr.hsR pb₁ pb₂ pc₁ pc₂ Ubᵣ Ucᵣ Hbc₁ Hbc₂) x₁ x₂ xᵣ (s₁ x₁) (s₂ x₂)) (sᵣ x₁ x₂ xᵣ)) (coeᶠ (hap5 (Rr.hsR pa₁ pa₂ pb₁ pb₂ Uaᵣ Ubᵣ Hab₁ Hab₂) x₁ x₂ xᵣ (t₁ x₁) (t₂ x₂)) (tᵣ x₁ x₂ xᵣ)))))
           (W⊥ : coeT {Xᵣ = X⊥} {R = λ xₚ x₂ x⊥ → R⊥.homR (ua⊥ xₚ x₂ x⊥) (uc⊥ xₚ x₂ x⊥)} Wₚ W₂
                      (λ xₚ x₂ x⊥ → R⊥.compR (ua⊥ xₚ x₂ x⊥) (ub⊥ xₚ x₂ x⊥) (uc⊥ xₚ x₂ x⊥) (s⊥ xₚ x₂ x⊥) (t⊥ xₚ x₂ x⊥))
                 ≡ᶠ (λ xₚ x₂ x⊥ → coeᶠ (hap5 (symR {Xᵣ = X⊥} Hacₚ Hac₂ {RA = λ yₚ y₂ y⊥ → R⊥.homR (ua⊥ yₚ y₂ y⊥) (uc⊥ yₚ y₂ y⊥)}
                                                      {RB = λ yₚ y₂ y⊥ → R⊥.homR (va⊥ yₚ y₂ y⊥) (vc⊥ yₚ y₂ y⊥)}
                                                      (R⊥.hsR paₚ pa₂ pcₚ pc₂ Ua⊥ Uc⊥ Hacₚ Hac₂)) xₚ x₂ x⊥
                                              (μp (gaₚ xₚ) (gbₚ xₚ) (gcₚ xₚ) (coeᶠ (hap Hbcₚ xₚ) (sₚ xₚ)) (coeᶠ (hap Habₚ xₚ) (tₚ xₚ))) (m' (ga₂ x₂) (gb₂ x₂) (gc₂ x₂) (coeᶠ (hap Hbc₂ x₂) (s₂ x₂)) (coeᶠ (hap Hab₂ x₂) (t₂ x₂))))
                                        (R⊥.compR (va⊥ xₚ x₂ x⊥) (vb⊥ xₚ x₂ x⊥) (vc⊥ xₚ x₂ x⊥) (coeᶠ (hap5 (R⊥.hsR pbₚ pb₂ pcₚ pc₂ Ub⊥ Uc⊥ Hbcₚ Hbc₂) xₚ x₂ x⊥ (sₚ xₚ) (s₂ x₂)) (s⊥ xₚ x₂ x⊥)) (coeᶠ (hap5 (R⊥.hsR paₚ pa₂ pbₚ pb₂ Ua⊥ Ub⊥ Habₚ Hab₂) xₚ x₂ x⊥ (tₚ xₚ) (t₂ x₂)) (t⊥ xₚ x₂ x⊥)))))
         → coeTN {N = homN {Xₙ = Xₙ} {ua⊤ = ua⊤} {uaᵣ = uaᵣ} {ua⊥ = ua⊥} {ub⊤ = uc⊤} {ubᵣ = ucᵣ} {ub⊥ = uc⊥} uaₙ ucₙ} Wₚ W₁ W₂ W⊤ Wᵣ W⊥
                 (λ xₚ x₁ x₂ x⊤ xᵣ x⊥ xₙ → compN {pa⊤ = ua⊤ xₚ x₁ x⊤} {paᵣ = uaᵣ x₁ x₂ xᵣ} {pa⊥ = ua⊥ xₚ x₂ x⊥}
                        {pb⊤ = ub⊤ xₚ x₁ x⊤} {pbᵣ = ubᵣ x₁ x₂ xᵣ} {pb⊥ = ub⊥ xₚ x₂ x⊥}
                        {pc⊤ = uc⊤ xₚ x₁ x⊤} {pcᵣ = ucᵣ x₁ x₂ xᵣ} {pc⊥ = uc⊥ xₚ x₂ x⊥}
                        (uaₙ xₚ x₁ x₂ x⊤ xᵣ x⊥ xₙ) (ubₙ xₚ x₁ x₂ x⊤ xᵣ x⊥ xₙ) (ucₙ xₚ x₁ x₂ x⊤ xᵣ x⊥ xₙ)
                        {s⊤ = s⊤ xₚ x₁ x⊤} {sᵣ = sᵣ x₁ x₂ xᵣ} {s⊥ = s⊥ xₚ x₂ x⊥}
                        {t⊤ = t⊤ xₚ x₁ x⊤} {tᵣ = tᵣ x₁ x₂ xᵣ} {t⊥ = t⊥ xₚ x₂ x⊥}
                        (sₙ xₚ x₁ x₂ x⊤ xᵣ x⊥ xₙ) (tₙ xₚ x₁ x₂ x⊤ xᵣ x⊥ xₙ))
           ≡ᶠ (λ xₚ x₁ x₂ x⊤ xᵣ x⊥ xₙ →
                 coeᶠ (hapN (symN {RA⊤ = λ xₚ x₁ x⊤ → R⊤.homR (ua⊤ xₚ x₁ x⊤) (uc⊤ xₚ x₁ x⊤)} {RAᵣ = λ x₁ x₂ xᵣ → Rr.homR (uaᵣ x₁ x₂ xᵣ) (ucᵣ x₁ x₂ xᵣ)}
                                 {RA⊥ = λ xₚ x₂ x⊥ → R⊥.homR (ua⊥ xₚ x₂ x⊥) (uc⊥ xₚ x₂ x⊥)}
                                 {RB⊤ = λ xₚ x₁ x⊤ → R⊤.homR (va⊤ xₚ x₁ x⊤) (vc⊤ xₚ x₁ x⊤)} {RBᵣ = λ x₁ x₂ xᵣ → Rr.homR (vaᵣ x₁ x₂ xᵣ) (vcᵣ x₁ x₂ xᵣ)}
                                 {RB⊥ = λ xₚ x₂ x⊥ → R⊥.homR (va⊥ xₚ x₂ x⊥) (vc⊥ xₚ x₂ x⊥)}
                                 Hacₚ Hac₁ Hac₂ (R⊤.hsR paₚ pa₁ pcₚ pc₁ Ua⊤ Uc⊤ Hacₚ Hac₁)
                                 (Rr.hsR pa₁ pa₂ pc₁ pc₂ Uaᵣ Ucᵣ Hac₁ Hac₂) (R⊥.hsR paₚ pa₂ pcₚ pc₂ Ua⊥ Uc⊥ Hacₚ Hac₂)
                                 {NA = homN {Xₙ = Xₙ} {ua⊤ = ua⊤} {uaᵣ = uaᵣ} {ua⊥ = ua⊥} {ub⊤ = uc⊤} {ubᵣ = ucᵣ} {ub⊥ = uc⊥} uaₙ ucₙ} {NB = homN {Xₙ = Xₙ} {ua⊤ = va⊤} {uaᵣ = vaᵣ} {ua⊥ = va⊥} {ub⊤ = vc⊤} {ubᵣ = vcᵣ} {ub⊥ = vc⊥} vaₙ vcₙ}
                                 (hsN {Xₙ = Xₙ} paₚ pa₁ pa₂ pcₚ pc₁ pc₂ Ua⊤ Uaᵣ Ua⊥ Uc⊤ Ucᵣ Uc⊥
                                      {uaₙ = uaₙ} {vaₙ = vaₙ} {ubₙ = ucₙ} {vbₙ = vcₙ} UEa UEc
                                      Hacₚ Hac₁ Hac₂ (R⊤.hsR paₚ pa₁ pcₚ pc₁ Ua⊤ Uc⊤ Hacₚ Hac₁)
                                      (Rr.hsR pa₁ pa₂ pc₁ pc₂ Uaᵣ Ucᵣ Hac₁ Hac₂) (R⊥.hsR paₚ pa₂ pcₚ pc₂ Ua⊥ Uc⊥ Hacₚ Hac₂)))
                            xₚ x₁ x₂ x⊤ xᵣ x⊥ xₙ (μp (gaₚ xₚ) (gbₚ xₚ) (gcₚ xₚ) (coeᶠ (hap Hbcₚ xₚ) (sₚ xₚ)) (coeᶠ (hap Habₚ xₚ) (tₚ xₚ))) (m (ga₁ x₁) (gb₁ x₁) (gc₁ x₁) (coeᶠ (hap Hbc₁ x₁) (s₁ x₁)) (coeᶠ (hap Hab₁ x₁) (t₁ x₁))) (m' (ga₂ x₂) (gb₂ x₂) (gc₂ x₂) (coeᶠ (hap Hbc₂ x₂) (s₂ x₂)) (coeᶠ (hap Hab₂ x₂) (t₂ x₂)))
                            (R⊤.compR (va⊤ xₚ x₁ x⊤) (vb⊤ xₚ x₁ x⊤) (vc⊤ xₚ x₁ x⊤) (coeᶠ (hap5 (R⊤.hsR pbₚ pb₁ pcₚ pc₁ Ub⊤ Uc⊤ Hbcₚ Hbc₁) xₚ x₁ x⊤ (sₚ xₚ) (s₁ x₁)) (s⊤ xₚ x₁ x⊤)) (coeᶠ (hap5 (R⊤.hsR paₚ pa₁ pbₚ pb₁ Ua⊤ Ub⊤ Habₚ Hab₁) xₚ x₁ x⊤ (tₚ xₚ) (t₁ x₁)) (t⊤ xₚ x₁ x⊤)))
                            (Rr.compR (vaᵣ x₁ x₂ xᵣ) (vbᵣ x₁ x₂ xᵣ) (vcᵣ x₁ x₂ xᵣ) (coeᶠ (hap5 (Rr.hsR pb₁ pb₂ pc₁ pc₂ Ubᵣ Ucᵣ Hbc₁ Hbc₂) x₁ x₂ xᵣ (s₁ x₁) (s₂ x₂)) (sᵣ x₁ x₂ xᵣ)) (coeᶠ (hap5 (Rr.hsR pa₁ pa₂ pb₁ pb₂ Uaᵣ Ubᵣ Hab₁ Hab₂) x₁ x₂ xᵣ (t₁ x₁) (t₂ x₂)) (tᵣ x₁ x₂ xᵣ)))
                            (R⊥.compR (va⊥ xₚ x₂ x⊥) (vb⊥ xₚ x₂ x⊥) (vc⊥ xₚ x₂ x⊥) (coeᶠ (hap5 (R⊥.hsR pbₚ pb₂ pcₚ pc₂ Ub⊥ Uc⊥ Hbcₚ Hbc₂) xₚ x₂ x⊥ (sₚ xₚ) (s₂ x₂)) (s⊥ xₚ x₂ x⊥)) (coeᶠ (hap5 (R⊥.hsR paₚ pa₂ pbₚ pb₂ Ua⊥ Ub⊥ Habₚ Hab₂) xₚ x₂ x⊥ (tₚ xₚ) (t₂ x₂)) (t⊥ xₚ x₂ x⊥))))
                      (compN {pa⊤ = va⊤ xₚ x₁ x⊤} {paᵣ = vaᵣ x₁ x₂ xᵣ} {pa⊥ = va⊥ xₚ x₂ x⊥}
                        {pb⊤ = vb⊤ xₚ x₁ x⊤} {pbᵣ = vbᵣ x₁ x₂ xᵣ} {pb⊥ = vb⊥ xₚ x₂ x⊥}
                        {pc⊤ = vc⊤ xₚ x₁ x⊤} {pcᵣ = vcᵣ x₁ x₂ xᵣ} {pc⊥ = vc⊥ xₚ x₂ x⊥}
                        (vaₙ xₚ x₁ x₂ x⊤ xᵣ x⊥ xₙ) (vbₙ xₚ x₁ x₂ x⊤ xᵣ x⊥ xₙ) (vcₙ xₚ x₁ x₂ x⊤ xᵣ x⊥ xₙ)
                        {s⊤ = coeᶠ (hap5 (R⊤.hsR pbₚ pb₁ pcₚ pc₁ Ub⊤ Uc⊤ Hbcₚ Hbc₁) xₚ x₁ x⊤ (sₚ xₚ) (s₁ x₁)) (s⊤ xₚ x₁ x⊤)} {sᵣ = coeᶠ (hap5 (Rr.hsR pb₁ pb₂ pc₁ pc₂ Ubᵣ Ucᵣ Hbc₁ Hbc₂) x₁ x₂ xᵣ (s₁ x₁) (s₂ x₂)) (sᵣ x₁ x₂ xᵣ)} {s⊥ = coeᶠ (hap5 (R⊥.hsR pbₚ pb₂ pcₚ pc₂ Ub⊥ Uc⊥ Hbcₚ Hbc₂) xₚ x₂ x⊥ (sₚ xₚ) (s₂ x₂)) (s⊥ xₚ x₂ x⊥)}
                        {t⊤ = coeᶠ (hap5 (R⊤.hsR paₚ pa₁ pbₚ pb₁ Ua⊤ Ub⊤ Habₚ Hab₁) xₚ x₁ x⊤ (tₚ xₚ) (t₁ x₁)) (t⊤ xₚ x₁ x⊤)} {tᵣ = coeᶠ (hap5 (Rr.hsR pa₁ pa₂ pb₁ pb₂ Uaᵣ Ubᵣ Hab₁ Hab₂) x₁ x₂ xᵣ (t₁ x₁) (t₂ x₂)) (tᵣ x₁ x₂ xᵣ)} {t⊥ = coeᶠ (hap5 (R⊥.hsR paₚ pa₂ pbₚ pb₂ Ua⊥ Ub⊥ Habₚ Hab₂) xₚ x₂ x⊥ (tₚ xₚ) (t₂ x₂)) (t⊥ xₚ x₂ x⊥)}
                        (coeᶠ (hapN (hsN {Xₙ = Xₙ} pbₚ pb₁ pb₂ pcₚ pc₁ pc₂ Ub⊤ Ubᵣ Ub⊥ Uc⊤ Ucᵣ Uc⊥
                                      {uaₙ = ubₙ} {vaₙ = vbₙ} {ubₙ = ucₙ} {vbₙ = vcₙ} UEb UEc
                                      Hbcₚ Hbc₁ Hbc₂ (R⊤.hsR pbₚ pb₁ pcₚ pc₁ Ub⊤ Uc⊤ Hbcₚ Hbc₁)
                                      (Rr.hsR pb₁ pb₂ pc₁ pc₂ Ubᵣ Ucᵣ Hbc₁ Hbc₂) (R⊥.hsR pbₚ pb₂ pcₚ pc₂ Ub⊥ Uc⊥ Hbcₚ Hbc₂)) xₚ x₁ x₂ x⊤ xᵣ x⊥ xₙ
                                   (sₚ xₚ) (s₁ x₁) (s₂ x₂) (s⊤ xₚ x₁ x⊤) (sᵣ x₁ x₂ xᵣ) (s⊥ xₚ x₂ x⊥))
                             (sₙ xₚ x₁ x₂ x⊤ xᵣ x⊥ xₙ)) (coeᶠ (hapN (hsN {Xₙ = Xₙ} paₚ pa₁ pa₂ pbₚ pb₁ pb₂ Ua⊤ Uaᵣ Ua⊥ Ub⊤ Ubᵣ Ub⊥
                                      {uaₙ = uaₙ} {vaₙ = vaₙ} {ubₙ = ubₙ} {vbₙ = vbₙ} UEa UEb
                                      Habₚ Hab₁ Hab₂ (R⊤.hsR paₚ pa₁ pbₚ pb₁ Ua⊤ Ub⊤ Habₚ Hab₁)
                                      (Rr.hsR pa₁ pa₂ pb₁ pb₂ Uaᵣ Ubᵣ Hab₁ Hab₂) (R⊥.hsR paₚ pa₂ pbₚ pb₂ Ua⊥ Ub⊥ Habₚ Hab₂)) xₚ x₁ x₂ x⊤ xᵣ x⊥ xₙ
                                   (tₚ xₚ) (t₁ x₁) (t₂ x₂) (t⊤ xₚ x₁ x⊤) (tᵣ x₁ x₂ xᵣ) (t⊥ xₚ x₂ x⊥))
                             (tₙ xₚ x₁ x₂ x⊤ xᵣ x⊥ xₙ))))
    ·[]N reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ
         reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ
         sₙ tₙ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ = reflᶠ
