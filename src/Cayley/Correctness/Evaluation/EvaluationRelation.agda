{-# OPTIONS --two-level --without-K --lossy-unification --termination-depth=2 #-}

------------------------------------------------------------------------
-- The evaluation relation says when a translated value is the value of a
-- relational one at the worlds, and every term and conversion of the
-- language preserves it.
--
-- It is a logical relation with three sides:
--
--   * the relational model along the Cayley map L m into the strict
--     structure on Yon H (Syntax.RelationalModel);
--   * Ω, the strict structure's Cayley lifts at the base world y
--     (Evaluation.StrictLifts);
--   * the interpretation of the Cayley translation 𝒞
--     (Translation.Translation), over the worlds.
--
-- Its parts:
--
--   EvC Γ δ γ₂ γᵣ ω  the translated point δ (at its world) is an
--                    evaluation of the relational point γᵣ, whose Ω lift
--                    is ω; at ε the base associator is hA m φ and the
--                    base world is y (EvW); at an object binder the
--                    source and Ω worlds of the object agree (WO);
--   EvW, EvO         the base world, and the agreement of the source and
--                    Ω worlds of every object;
--   EvT A e aᵣ ǎ â   the translated value â is an evaluation of aᵣ, whose
--                    Ω lift is ǎ:
--     hom   happly (happly uᵣ y) ŵa ∙ ǔ ≡ û, once the objects, the
--           coercion of the translated hom, the base world and the
--           worlds of the two objects are matched (EvHomΩ);
--     Id    paths over (p₁, p₂, pᵣ, p̌, p̂) in the relation, between the
--           fundamental lemma at the two ends (POE);
--     IdV   likewise, from the fundamental lemma at the base point to
--           the variable's evidence;
--     Π, Πo related arguments (their Ω lifts, their evaluations; for
--           objects, the worlds and their agreement) to related results;
--   EvS σ            substitutions preserve it (an object extension takes
--                    its world agreement from EvO, along ΩoL);
--   FL t             the fundamental lemma: every term relates its three
--                    interpretations;
--   Ev≈, Ev≈s, Ev≈t  conversions respect it.
--
-- Conversions are matched on reflᶠ (outer K).  Evaluation.StrictLifts
-- interprets the same conversions by reflᶠ as Syntax.RelationalModel does,
-- so the facts about Ω go the same way as the relational ones.  The lemmas
-- that do not mention the relation are in Evaluation.EvaluationRelationBase,
-- which this module re-exports.  Only the five about coercions (cP₁ … cP̂)
-- and rvR stay here: from another module they would concern another copy of
-- the interpretation, and comparing the two copies unfolds both.
--
-- How the check is kept small.  All the clauses are mutually recursive,
-- and for each unknown that it solves Agda reads the bodies already
-- checked, so Ev≈t, which has the most unknowns, comes as early as
-- possible.  The conversions reflV≈ and JN have clauses that only apply
-- lemmas (EvRV, EvJN); these take the conversion whole, through a view, so
-- that the recursion is still structural.  Implicit points and transports
-- are given by name (I₁.⟦ 𝒞S σ ⟧S ρ₁, subE, subT̂): left to unification
-- they are found in unfolded form, and copied at every use.
------------------------------------------------------------------------

module Cayley.Correctness.Evaluation.EvaluationRelation where

open import Agda.Primitive
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
open import Agda.Builtin.Unit
open import Cayley.Correctness.Syntax.Base
open Syntax
open Check using (Assocᴸ ; vh)
open import Cayley.Correctness.Syntax.Conversions using (reflˢ ; apˢ ; symˢ)
open import Cayley.Correctness.Translation.Translation
open import Cayley.Correctness.Evaluation.K4Template using (symJ ; trJ)
open import Cayley.Correctness.Syntax.RelationalModel
open import Cayley.Correctness.Evaluation.StrictLifts using (PO ; hapΩ ; module Omega)
open import Cayley.Correctness.Evaluation.GenericConstructors using (module EvG)
open import Cayley.Correctness.Evaluation.OuterFunext using (funextᶠ ; funext≅ᶠ)
open import Cayley.Correctness.Evaluation.Generic using (module Ev ; _≅ᶠ_ ; hᶠ ; coe≅ᶠ ; ≅ᶠ-sym ; ≅ᶠ-tr ; ≅→≡ᶠ ; ≡→≅ᶠ)
import Cayley.Recursion.Step as RCo

open import Cayley.Correctness.Evaluation.EvaluationRelationBase public
open _×₁_ using (π₁ ; π₂)

module _ {Ob : Set} (H : Ob → Ob → Set) (m : (a b c : Ob) → H b c → H a b → H a c)
         (φ : (a b c : Ob) (g : H b c) (f : H a b)
            → RCo.L Ob m a c (m a b c g f)
              ≡ RCo.famcomp Ob (RCo.YonP Ob H) a b c (RCo.L Ob m b c g) (RCo.L Ob m a b f))
         (y : Ob) where

  open RelModel {Ob} H (RCo.Yon Ob H) m (RCo.famcomp Ob (RCo.YonP Ob H)) (RCo.L Ob m) φ
  open Omega H y using (ΩC ; Ωo ; ΩT ; ΩS ; Ωt ; ΩoL ; Ω≈ ; Ω≈s ; Ω≈t)

  cP₁ : {Γ : Con} {A B : Ty Γ} (eq : A ≈ B) (t : Tm Γ A) (x : I₁.⟦ Γ ⟧C) → I₁.⟦ t ⟧t x ≅ᶠ I₁.⟦ coe eq t ⟧t x
  cP₁ eq t x = ≅ᶠ-sym (coe≅ᶠ (hap I₁.⟦ eq ⟧≈ x) (I₁.⟦ t ⟧t x))

  cP₂ : {Γ : Con} {A B : Ty Γ} (eq : A ≈ B) (t : Tm Γ A) (y : I₂.⟦ Γ ⟧C) → I₂.⟦ t ⟧t y ≅ᶠ I₂.⟦ coe eq t ⟧t y
  cP₂ eq t y = ≅ᶠ-sym (coe≅ᶠ (hap I₂.⟦ eq ⟧≈ y) (I₂.⟦ t ⟧t y))

  cPᵣ : {Γ : Con} {A B : Ty Γ} (eq : A ≈ B) (t : Tm Γ A) {x : I₁.⟦ Γ ⟧C} {y : I₂.⟦ Γ ⟧C} (γᵣ : ⟦ Γ ⟧Cᴿ x y)
      → ⟦ t ⟧tᴿ γᵣ ≅ᶠ ⟦ coe eq t ⟧tᴿ γᵣ
  cPᵣ eq t {x} {y} γᵣ = ≅ᶠ-sym (coe≅ᶠ (hap5 ⟦ eq ⟧≈ᴿ x y γᵣ (I₁.⟦ t ⟧t x) (I₂.⟦ t ⟧t y)) (⟦ t ⟧tᴿ γᵣ))

  cP̂ : {Γ : Con} {A B : Ty Γ} (eq : A ≈ B) (t : Tm Γ A) (δ : I₁.⟦ 𝒞C Γ ⟧C)
     → I₁.⟦ 𝒞t t ⟧t δ ≅ᶠ I₁.⟦ 𝒞t (coe eq t) ⟧t δ
  cP̂ {Γ} {A} {B} eq t δ = ≅ᶠ-sym (EvG.coeG-β H m eq t (𝒞p Γ) (𝒞T A) (𝒞T B) (𝒞≈ eq) (𝒞t t) δ)

  cPω : {Γ : Con} {A B : Ty Γ} (eq : A ≈ B) (t : Tm Γ A) {γ₂ : I₂.⟦ Γ ⟧C} (ω : ΩC Γ γ₂) → Ωt t ω ≅ᶠ Ωt (coe eq t) ω
  cPω eq t {γ₂} ω = ≅ᶠ-sym (coe≅ᶠ (hapΩ (Ω≈ eq) γ₂ ω (I₂.⟦ t ⟧t γ₂)) (Ωt t ω))

  -- The same component, as the translated rfl a read along E (reflV≈).
  rvR : {Γ : Con} {A : Ty Γ} (a : Tm Γ A) (E : Id A a a ≈ IdV A a [ id , coe (sym≈ [id]) a ]T) (δ : I₁.⟦ 𝒞C Γ ⟧C)
      → coeᶠ (rvC H m φ y a δ) (snd (rvPt H m φ y a δ)) ≅ᶠ I₁.⟦ 𝒞t (coe E (rfl a)) ⟧t δ
  rvR {Γ} {A} a E δ =
    ≅ᶠ-tr (coe≅ᶠ (rvC H m φ y a δ) (snd (rvPt H m φ y a δ)))
          (≅ᶠ-tr (PTsnd H m φ y a δ)
                 (≅ᶠ-tr (coe≅ᶠ (symᶠ (PV H m φ y a δ)) refl)
                        (≅ᶠ-tr (≅ᶠ-sym (EvG.rflG-β H m a (𝒞p Γ) (𝒞T A) (𝒞t a) δ)) (cP̂ E (rfl a) δ))))

  EvC : (Γ : Con) (δ : I₁.⟦ 𝒞C Γ ⟧C) (γ₂ : I₂.⟦ Γ ⟧C) → ⟦ Γ ⟧Cᴿ (I₁.⟦ 𝒞p Γ ⟧S δ) γ₂ → ΩC Γ γ₂ → Set
  EvW : {Γ : Con} {δ : I₁.⟦ 𝒞C Γ ⟧C} {γ₂ : I₂.⟦ Γ ⟧C} {γᵣ : ⟦ Γ ⟧Cᴿ (I₁.⟦ 𝒞p Γ ⟧S δ) γ₂} {ω : ΩC Γ γ₂}
      → EvC Γ δ γ₂ γᵣ ω → I₁.⟦ 𝒞y Γ ⟧o δ ≡ y
  EvO : {Γ : Con} (x : Obj Γ) {δ : I₁.⟦ 𝒞C Γ ⟧C} {γ₂ : I₂.⟦ Γ ⟧C} {γᵣ : ⟦ Γ ⟧Cᴿ (I₁.⟦ 𝒞p Γ ⟧S δ) γ₂} {ω : ΩC Γ γ₂}
        (e : EvC Γ δ γ₂ γᵣ ω)
      → WO3 {H = H} (hapS (I₁.oL x (𝒞p Γ)) δ) (EvW e) (⟦ x ⟧oᴿ γᵣ) (I₁.⟦ 𝒞w x ⟧t δ) (Ωo x ω)
  EvT : {Γ : Con} (A : Ty Γ) {δ : I₁.⟦ 𝒞C Γ ⟧C} {γ₂ : I₂.⟦ Γ ⟧C} {γᵣ : ⟦ Γ ⟧Cᴿ (I₁.⟦ 𝒞p Γ ⟧S δ) γ₂} {ω : ΩC Γ γ₂}
      → EvC Γ δ γ₂ γᵣ ω → {a₁ : I₁.⟦ A ⟧T (I₁.⟦ 𝒞p Γ ⟧S δ)} {a₂ : I₂.⟦ A ⟧T γ₂}
      → ⟦ A ⟧Tᴿ γᵣ a₁ a₂ → ΩT A ω a₂ → I₁.⟦ 𝒞T A ⟧T (δ , a₁) → Set
  EvS : {Δ Γ : Con} (σ : Sub Δ Γ) {δ : I₁.⟦ 𝒞C Δ ⟧C} {γ₂ : I₂.⟦ Δ ⟧C} {γᵣ : ⟦ Δ ⟧Cᴿ (I₁.⟦ 𝒞p Δ ⟧S δ) γ₂} {ω : ΩC Δ γ₂}
      → EvC Δ δ γ₂ γᵣ ω
      → EvC Γ (I₁.⟦ 𝒞S σ ⟧S δ) (I₂.⟦ σ ⟧S γ₂) (coeCᴿ H m φ y (symᶠ (hapS I₁.⟦ nat σ ⟧≈s δ)) (⟦ σ ⟧Sᴿ γᵣ)) (ΩS σ ω)
  EvT≡ : {Γ : Con} (A : Ty Γ) {δ : I₁.⟦ 𝒞C Γ ⟧C} {γ₂ : I₂.⟦ Γ ⟧C} {γᵣ : ⟦ Γ ⟧Cᴿ (I₁.⟦ 𝒞p Γ ⟧S δ) γ₂} {ω : ΩC Γ γ₂}
         (e : EvC Γ δ γ₂ γᵣ ω) {a₁ a₁' : I₁.⟦ A ⟧T (I₁.⟦ 𝒞p Γ ⟧S δ)} {a₂ a₂' : I₂.⟦ A ⟧T γ₂}
         {aᵣ : ⟦ A ⟧Tᴿ γᵣ a₁ a₂} {aᵣ' : ⟦ A ⟧Tᴿ γᵣ a₁' a₂'} {ǎ : ΩT A ω a₂} {ǎ' : ΩT A ω a₂'}
         {â : I₁.⟦ 𝒞T A ⟧T (δ , a₁)} {â' : I₁.⟦ 𝒞T A ⟧T (δ , a₁')}
       → a₁ ≡ᶠ a₁' → a₂ ≡ᶠ a₂' → aᵣ ≅ᶠ aᵣ' → ǎ ≅ᶠ ǎ' → â ≅ᶠ â' → EvT A e aᵣ ǎ â ≡ᶠ EvT A e aᵣ' ǎ' â'
  EvT≅ : {Γ : Con} (A : Ty Γ) {δ δ' : I₁.⟦ 𝒞C Γ ⟧C} {γ₂ γ₂' : I₂.⟦ Γ ⟧C}
         {γᵣ : ⟦ Γ ⟧Cᴿ (I₁.⟦ 𝒞p Γ ⟧S δ) γ₂} {γᵣ' : ⟦ Γ ⟧Cᴿ (I₁.⟦ 𝒞p Γ ⟧S δ') γ₂'} {ω : ΩC Γ γ₂} {ω' : ΩC Γ γ₂'}
         {e : EvC Γ δ γ₂ γᵣ ω} {e' : EvC Γ δ' γ₂' γᵣ' ω'}
         {a₁ : I₁.⟦ A ⟧T (I₁.⟦ 𝒞p Γ ⟧S δ)} {a₁' : I₁.⟦ A ⟧T (I₁.⟦ 𝒞p Γ ⟧S δ')} {a₂ : I₂.⟦ A ⟧T γ₂} {a₂' : I₂.⟦ A ⟧T γ₂'}
         {aᵣ : ⟦ A ⟧Tᴿ γᵣ a₁ a₂} {aᵣ' : ⟦ A ⟧Tᴿ γᵣ' a₁' a₂'} {ǎ : ΩT A ω a₂} {ǎ' : ΩT A ω' a₂'}
         {â : I₁.⟦ 𝒞T A ⟧T (δ , a₁)} {â' : I₁.⟦ 𝒞T A ⟧T (δ' , a₁')}
       → δ ≡ᶠ δ' → γ₂ ≡ᶠ γ₂' → γᵣ ≅ᶠ γᵣ' → ω ≅ᶠ ω' → e ≅ᶠ e' → a₁ ≅ᶠ a₁' → a₂ ≅ᶠ a₂' → aᵣ ≅ᶠ aᵣ' → ǎ ≅ᶠ ǎ' → â ≅ᶠ â'
       → EvT A e aᵣ ǎ â ≡ᶠ EvT A e' aᵣ' ǎ' â'
  Ev≈ : {Γ : Con} {A B : Ty Γ} (eq : A ≈ B) {δ : I₁.⟦ 𝒞C Γ ⟧C} {γ₂ : I₂.⟦ Γ ⟧C} {γᵣ : ⟦ Γ ⟧Cᴿ (I₁.⟦ 𝒞p Γ ⟧S δ) γ₂} {ω : ΩC Γ γ₂}
        (e : EvC Γ δ γ₂ γᵣ ω) {a₁ : I₁.⟦ A ⟧T (I₁.⟦ 𝒞p Γ ⟧S δ)} {a₂ : I₂.⟦ A ⟧T γ₂}
        {b₁ : I₁.⟦ B ⟧T (I₁.⟦ 𝒞p Γ ⟧S δ)} {b₂ : I₂.⟦ B ⟧T γ₂}
        {aᵣ : ⟦ A ⟧Tᴿ γᵣ a₁ a₂} {bᵣ : ⟦ B ⟧Tᴿ γᵣ b₁ b₂} {ǎ : ΩT A ω a₂} {b̌ : ΩT B ω b₂}
        {â : I₁.⟦ 𝒞T A ⟧T (δ , a₁)} {b̂ : I₁.⟦ 𝒞T B ⟧T (δ , b₁)}
      → a₁ ≅ᶠ b₁ → a₂ ≅ᶠ b₂ → aᵣ ≅ᶠ bᵣ → ǎ ≅ᶠ b̌ → â ≅ᶠ b̂ → EvT A e aᵣ ǎ â ≡ᶠ EvT B e bᵣ b̌ b̂
  -- The coercion of the fundamental lemma at coe eq t, and its instance at
  -- a substituted conversion, which calls Ev≈ on the conversion itself
  -- (so that a reduced form names only small arguments).
  coeP : {Γ : Con} {A B : Ty Γ} (eq : A ≈ B) (t : Tm Γ A) {δ : I₁.⟦ 𝒞C Γ ⟧C} {γ₂ : I₂.⟦ Γ ⟧C}
         {γᵣ : ⟦ Γ ⟧Cᴿ (I₁.⟦ 𝒞p Γ ⟧S δ) γ₂} {ω : ΩC Γ γ₂} (e : EvC Γ δ γ₂ γᵣ ω)
       → EvT A e (⟦ t ⟧tᴿ γᵣ) (Ωt t ω) (I₁.⟦ 𝒞t t ⟧t δ) ≡ᶠ EvT B e (⟦ coe eq t ⟧tᴿ γᵣ) (Ωt (coe eq t) ω) (I₁.⟦ 𝒞t (coe eq t) ⟧t δ)
  coeSubP : {Γ Δ : Con} {A B : Ty Γ} (eq : A ≈ B) (σ : Sub Δ Γ) (t : Tm Δ (A [ σ ]T)) {δ : I₁.⟦ 𝒞C Δ ⟧C}
            {γ₂ : I₂.⟦ Δ ⟧C} {γᵣ : ⟦ Δ ⟧Cᴿ (I₁.⟦ 𝒞p Δ ⟧S δ) γ₂} {ω : ΩC Δ γ₂} (e : EvC Δ δ γ₂ γᵣ ω)
          → EvT A (EvS σ e)
                (trRel H m φ y A (symᶠ (hapS I₁.⟦ nat σ ⟧≈s δ)) (subE H m φ y σ A δ (I₁.⟦ t ⟧t (I₁.⟦ 𝒞p Δ ⟧S δ))) (⟦ t ⟧tᴿ γᵣ))
                (Ωt t ω) (I₁.⟦ 𝒞t t ⟧t δ)
            ≡ᶠ EvT B (EvS σ e)
                (trRel H m φ y B (symᶠ (hapS I₁.⟦ nat σ ⟧≈s δ))
                       (subE H m φ y σ B δ (I₁.⟦ coe ([]≈ {σ = σ} eq) t ⟧t (I₁.⟦ 𝒞p Δ ⟧S δ))) (⟦ coe ([]≈ {σ = σ} eq) t ⟧tᴿ γᵣ))
                (Ωt (coe ([]≈ {σ = σ} eq) t) ω) (I₁.⟦ 𝒞t (coe ([]≈ {σ = σ} eq) t) ⟧t δ)
  -- The conversion [∘], stated in reduced form (so that a reduct naming it
  -- makes only small calls).
  Ev≈∘ : {Γ Δ Θ : Con} (A : Ty Γ) (σ : Sub Δ Γ) (τ : Sub Θ Δ) {δ : I₁.⟦ 𝒞C Θ ⟧C} {γ₂ : I₂.⟦ Θ ⟧C}
         {γᵣ : ⟦ Θ ⟧Cᴿ (I₁.⟦ 𝒞p Θ ⟧S δ) γ₂} {ω : ΩC Θ γ₂} (e : EvC Θ δ γ₂ γᵣ ω)
         {a₁ : I₁.⟦ A [ σ ]T [ τ ]T ⟧T (I₁.⟦ 𝒞p Θ ⟧S δ)} {a₂ : I₂.⟦ A [ σ ]T [ τ ]T ⟧T γ₂}
         {b₁ : I₁.⟦ A [ σ ∘ τ ]T ⟧T (I₁.⟦ 𝒞p Θ ⟧S δ)} {b₂ : I₂.⟦ A [ σ ∘ τ ]T ⟧T γ₂}
         {aᵣ : ⟦ A [ σ ]T [ τ ]T ⟧Tᴿ γᵣ a₁ a₂} {bᵣ : ⟦ A [ σ ∘ τ ]T ⟧Tᴿ γᵣ b₁ b₂}
         {ǎ : ΩT (A [ σ ]T [ τ ]T) ω a₂} {b̌ : ΩT (A [ σ ∘ τ ]T) ω b₂}
         {â : I₁.⟦ 𝒞T (A [ σ ]T [ τ ]T) ⟧T (δ , a₁)} {b̂ : I₁.⟦ 𝒞T (A [ σ ∘ τ ]T) ⟧T (δ , b₁)}
       → a₁ ≅ᶠ b₁ → a₂ ≅ᶠ b₂ → aᵣ ≅ᶠ bᵣ → ǎ ≅ᶠ b̌ → â ≅ᶠ b̂
       → EvT A (EvS σ (EvS τ e))
             (trRel H m φ y A (symᶠ (hapS I₁.⟦ nat σ ⟧≈s (I₁.⟦ 𝒞S τ ⟧S δ)))
                    (subE H m φ y σ A (I₁.⟦ 𝒞S τ ⟧S δ) (coeᶠ (subE H m φ y τ (A [ σ ]T) δ a₁) a₁))
                    (trRel H m φ y (A [ σ ]T) (symᶠ (hapS I₁.⟦ nat τ ⟧≈s δ)) (subE H m φ y τ (A [ σ ]T) δ a₁) aᵣ)) ǎ â
         ≡ᶠ EvT A (coeᶠ (apᶠ (λ r → EvC _ _ _ r (ΩS σ (ΩS τ ω)))
                             (ptEq H m φ y I₁.⟦ σ ⟧S (⟦ σ ⟧Sᴿ) (symᶠ (hapS I₁.⟦ nat τ ⟧≈s δ))
                                   (symᶠ (hapS I₁.⟦ nat σ ⟧≈s (I₁.⟦ 𝒞S τ ⟧S δ)))
                                   (symᶠ (hapS I₁.⟦ nat (σ ∘ τ) ⟧≈s δ)) (⟦ τ ⟧Sᴿ γᵣ)))
                        (EvS σ (EvS τ e)))
               (trRel H m φ y A (symᶠ (hapS I₁.⟦ nat (σ ∘ τ) ⟧≈s δ)) (subE H m φ y (σ ∘ τ) A δ b₁) bᵣ) b̌ b̂
  -- The evidence at the base (the associator and the base world).
  baseE : (Δ : Con) {δ : I₁.⟦ 𝒞C Δ ⟧C} {γ₂ : I₂.⟦ Δ ⟧C} {γᵣ : ⟦ Δ ⟧Cᴿ (I₁.⟦ 𝒞p Δ ⟧S δ) γ₂} {ω : ΩC Δ γ₂}
        → EvC Δ δ γ₂ γᵣ ω → EvC ε (I₁.⟦ 𝒞b Δ ⟧S δ) tt tt tt
  -- A composite's evidence is its parts' (K).
  EvS∘≅ : {Γ Δ Θ : Con} (σ : Sub Δ Γ) (τ : Sub Θ Δ) {δ : I₁.⟦ 𝒞C Θ ⟧C} {γ₂ : I₂.⟦ Θ ⟧C}
          {γᵣ : ⟦ Θ ⟧Cᴿ (I₁.⟦ 𝒞p Θ ⟧S δ) γ₂} {ω : ΩC Θ γ₂} (e : EvC Θ δ γ₂ γᵣ ω) → EvS (σ ∘ τ) e ≅ᶠ EvS σ (EvS τ e)
  -- Substitutions keep the evidence at the base, the base world, and the
  -- world agreement of the objects.
  baseES : {Δ Γ : Con} (σ : Sub Δ Γ) {δ : I₁.⟦ 𝒞C Δ ⟧C} {γ₂ : I₂.⟦ Δ ⟧C} {γᵣ : ⟦ Δ ⟧Cᴿ (I₁.⟦ 𝒞p Δ ⟧S δ) γ₂} {ω : ΩC Δ γ₂}
           (e : EvC Δ δ γ₂ γᵣ ω) → baseE Γ (EvS σ e) ≅ᶠ baseE Δ e
  EvWS : {Δ Γ : Con} (σ : Sub Δ Γ) {δ : I₁.⟦ 𝒞C Δ ⟧C} {γ₂ : I₂.⟦ Δ ⟧C} {γᵣ : ⟦ Δ ⟧Cᴿ (I₁.⟦ 𝒞p Δ ⟧S δ) γ₂} {ω : ΩC Δ γ₂}
         (e : EvC Δ δ γ₂ γᵣ ω) → EvW (EvS σ e) ≅ᶠ EvW e
  EvOL : {Δ Γ : Con} (x : Obj Γ) (σ : Sub Δ Γ) {δ : I₁.⟦ 𝒞C Δ ⟧C} {γ₂ : I₂.⟦ Δ ⟧C} {γᵣ : ⟦ Δ ⟧Cᴿ (I₁.⟦ 𝒞p Δ ⟧S δ) γ₂}
         {ω : ΩC Δ γ₂} (e : EvC Δ δ γ₂ γᵣ ω) → EvO x (EvS σ e) ≅ᶠ EvO (x [ σ ]o) e
  -- Evidence at an object extension from its components (K).
  EvCoT : {Γ : Con} {X X' : I₁.⟦ 𝒞C (Γ ▷o) ⟧C} {Y Y' : I₂.⟦ Γ ▷o ⟧C}
          {R : ⟦ Γ ▷o ⟧Cᴿ (I₁.⟦ 𝒞p (Γ ▷o) ⟧S X) Y} {R' : ⟦ Γ ▷o ⟧Cᴿ (I₁.⟦ 𝒞p (Γ ▷o) ⟧S X') Y'}
          {W : ΩC (Γ ▷o) Y} {W' : ΩC (Γ ▷o) Y'}
          (e : EvC (Γ ▷o) X Y R W) (e' : EvC (Γ ▷o) X' Y' R' W') → SSet₁
  EvCo≅ : {Γ : Con} {X X' : I₁.⟦ 𝒞C (Γ ▷o) ⟧C} {Y Y' : I₂.⟦ Γ ▷o ⟧C}
          {R : ⟦ Γ ▷o ⟧Cᴿ (I₁.⟦ 𝒞p (Γ ▷o) ⟧S X) Y} {R' : ⟦ Γ ▷o ⟧Cᴿ (I₁.⟦ 𝒞p (Γ ▷o) ⟧S X') Y'}
          {W : ΩC (Γ ▷o) Y} {W' : ΩC (Γ ▷o) Y'}
        → X ≡ᶠ X' → Y ≡ᶠ Y' → R ≅ᶠ R' → W ≅ᶠ W'
        → (e : EvC (Γ ▷o) X Y R W) (e' : EvC (Γ ▷o) X' Y' R' W') → EvCoT e e'
  -- Convertible substitutions have the same evidence (heterogeneously).
  Ev≈s : {Δ Γ : Con} {σ τ : Sub Δ Γ} (eq : σ ≈s τ) {δ : I₁.⟦ 𝒞C Δ ⟧C} {γ₂ : I₂.⟦ Δ ⟧C}
         {γᵣ : ⟦ Δ ⟧Cᴿ (I₁.⟦ 𝒞p Δ ⟧S δ) γ₂} {ω : ΩC Δ γ₂} (e : EvC Δ δ γ₂ γᵣ ω) → EvS σ e ≅ᶠ EvS τ e
  FL  : {Γ : Con} {A : Ty Γ} (t : Tm Γ A) {δ : I₁.⟦ 𝒞C Γ ⟧C} {γ₂ : I₂.⟦ Γ ⟧C} {γᵣ : ⟦ Γ ⟧Cᴿ (I₁.⟦ 𝒞p Γ ⟧S δ) γ₂}
        {ω : ΩC Γ γ₂} (e : EvC Γ δ γ₂ γᵣ ω) → EvT A e (⟦ t ⟧tᴿ γᵣ) (Ωt t ω) (I₁.⟦ 𝒞t t ⟧t δ)

  FL≅ : {Γ : Con} {A : Ty Γ} (t : Tm Γ A) {δ δ' : I₁.⟦ 𝒞C Γ ⟧C} {γ₂ γ₂' : I₂.⟦ Γ ⟧C}
        {γᵣ : ⟦ Γ ⟧Cᴿ (I₁.⟦ 𝒞p Γ ⟧S δ) γ₂} {γᵣ' : ⟦ Γ ⟧Cᴿ (I₁.⟦ 𝒞p Γ ⟧S δ') γ₂'} {ω : ΩC Γ γ₂} {ω' : ΩC Γ γ₂'}
        {e : EvC Γ δ γ₂ γᵣ ω} {e' : EvC Γ δ' γ₂' γᵣ' ω'}
      → δ ≡ᶠ δ' → γ₂ ≡ᶠ γ₂' → γᵣ ≅ᶠ γᵣ' → ω ≅ᶠ ω' → e ≅ᶠ e' → FL t e ≅ᶠ FL t e'
  -- The evidence at a point of the based path space given by genuine
  -- paths (the translated one read through IdVT-β), and the fundamental
  -- lemma at J there, by path induction (FLJ).  The evidence of reflV a,
  -- its comparison with the refl point's, and the base case at coe eD d
  -- are passed in by FL's clause, where reflV a and coe eD d are small.
  evJ : {Γ : Con} {A : Ty Γ} (a : Tm Γ A) {δ₀ : I₁.⟦ 𝒞C Γ ⟧C} {y₀ : I₂.⟦ Γ ⟧C} {γᵣ₀ : ⟦ Γ ⟧Cᴿ (I₁.⟦ 𝒞p Γ ⟧S δ₀) y₀}
        {ω₀ : ΩC Γ y₀} (e₀ : EvC Γ δ₀ y₀ γᵣ₀ ω₀) {z₁ : I₁.⟦ A ⟧T (I₁.⟦ 𝒞p Γ ⟧S δ₀)} {z₂ : I₂.⟦ A ⟧T y₀}
        {zᵣ : ⟦ A ⟧Tᴿ γᵣ₀ z₁ z₂} {ž : ΩT A ω₀ z₂} {ẑ : I₁.⟦ 𝒞T A ⟧T (δ₀ , z₁)}
        (eZ : EvT A e₀ zᵣ ž ẑ) (q₁ : I₁.⟦ a ⟧t (I₁.⟦ 𝒞p Γ ⟧S δ₀) ≡ z₁) (q₂ : I₂.⟦ a ⟧t y₀ ≡ z₂)
        (qᵣ : PathOver2 (⟦ A ⟧Tᴿ γᵣ₀) q₁ q₂ (⟦ a ⟧tᴿ γᵣ₀) zᵣ) (q̌ : PO (ΩT A ω₀) q₂ (Ωt a ω₀) ž)
        (q̂' : I₁.⟦ 𝒞t a ⟧t δ₀ ≡ trJ (λ z → I₁.⟦ 𝒞T A ⟧T (δ₀ , z)) (symJ q₁) ẑ)
        (eQ : POE (⟦ A ⟧Tᴿ γᵣ₀) (ΩT A ω₀) (λ z → I₁.⟦ 𝒞T A ⟧T (δ₀ , z)) (λ a₁ a₂ aᵣ ǎ â → EvT A e₀ aᵣ ǎ â) q₁ q₂ qᵣ q̌ q̂' (FL a e₀) eZ)
      → EvC (Γ ▷ A ▷ IdV A a) ((((δ₀ , z₁) , ẑ) , q₁) , coeᶠ (symᶠ (EvG.IdVT-β H m (𝒞T A) (a [ 𝒞p Γ ]t) (𝒞t a) δ₀ z₁ ẑ q₁)) q̂')
            ((y₀ , z₂) , q₂) ((γᵣ₀ , zᵣ) , qᵣ) ((ω₀ , ž) , q̌)
  -- FLJ's motive and base case, named, so that copies of FLJ's unfolding
  -- (in Jcβ's and JN's solved implicit arguments) stay small.
  FLJM : {Γ : Con} {A : Ty Γ} {a : Tm Γ A} (C : Ty (Γ ▷ A ▷ IdV A a)) {D : Ty Γ} (eD : D ≈ C [ reflV a ]T) (d : Tm Γ D)
         {δ₀ : I₁.⟦ 𝒞C Γ ⟧C} {y₀ : I₂.⟦ Γ ⟧C} {γᵣ₀ : ⟦ Γ ⟧Cᴿ (I₁.⟦ 𝒞p Γ ⟧S δ₀) y₀} {ω₀ : ΩC Γ y₀} (e₀ : EvC Γ δ₀ y₀ γᵣ₀ ω₀)
         (z₁ : I₁.⟦ A ⟧T (I₁.⟦ 𝒞p Γ ⟧S δ₀)) (z₂ : I₂.⟦ A ⟧T y₀) (zᵣ : ⟦ A ⟧Tᴿ γᵣ₀ z₁ z₂) (ž : ΩT A ω₀ z₂)
         (ẑ : I₁.⟦ 𝒞T A ⟧T (δ₀ , z₁))
         (eZ : EvT A e₀ zᵣ ž ẑ) (q₁ : I₁.⟦ a ⟧t (I₁.⟦ 𝒞p Γ ⟧S δ₀) ≡ z₁) (q₂ : I₂.⟦ a ⟧t y₀ ≡ z₂)
         (qᵣ : PathOver2 (⟦ A ⟧Tᴿ γᵣ₀) q₁ q₂ (⟦ a ⟧tᴿ γᵣ₀) zᵣ) (q̌ : PO (ΩT A ω₀) q₂ (Ωt a ω₀) ž)
         (q̂' : I₁.⟦ 𝒞t a ⟧t δ₀ ≡ trJ (λ z → I₁.⟦ 𝒞T A ⟧T (δ₀ , z)) (symJ q₁) ẑ)
       → POE (⟦ A ⟧Tᴿ γᵣ₀) (ΩT A ω₀) (λ z → I₁.⟦ 𝒞T A ⟧T (δ₀ , z)) (λ a₁ a₂ aᵣ ǎ â → EvT A e₀ aᵣ ǎ â) q₁ q₂ qᵣ q̌ q̂' (FL a e₀) eZ → Set
  FLJb : {Γ : Con} {A : Ty Γ} {a : Tm Γ A} (C : Ty (Γ ▷ A ▷ IdV A a)) {D : Ty Γ} (eD : D ≈ C [ reflV a ]T) (d : Tm Γ D)
         {δ₀ : I₁.⟦ 𝒞C Γ ⟧C} {y₀ : I₂.⟦ Γ ⟧C} {γᵣ₀ : ⟦ Γ ⟧Cᴿ (I₁.⟦ 𝒞p Γ ⟧S δ₀) y₀} {ω₀ : ΩC Γ y₀} (e₀ : EvC Γ δ₀ y₀ γᵣ₀ ω₀)
         (eR : EvC (Γ ▷ A ▷ IdV A a) (I₁.⟦ 𝒞S (reflV a) ⟧S δ₀) (I₂.⟦ reflV a ⟧S y₀)
                   (coeCᴿ H m φ y (symᶠ (hapS I₁.⟦ nat (reflV a) ⟧≈s δ₀)) (⟦ reflV a ⟧Sᴿ γᵣ₀)) (ΩS (reflV a) ω₀))
         (B₀ : EvT C eR (trRel H m φ y C (symᶠ (hapS I₁.⟦ nat (reflV a) ⟧≈s δ₀))
                               (subE H m φ y (reflV a) C δ₀ (I₁.⟦ coe eD d ⟧t (I₁.⟦ 𝒞p Γ ⟧S δ₀))) (⟦ coe eD d ⟧tᴿ γᵣ₀))
                        (Ωt (coe eD d) ω₀) (I₁.⟦ 𝒞t (coe eD d) ⟧t δ₀))
         (ER : eR ≅ᶠ evJ a e₀ (FL a e₀) refl refl refl refl refl refl)
       → FLJM C eD d e₀ (I₁.⟦ a ⟧t (I₁.⟦ 𝒞p Γ ⟧S δ₀)) (I₂.⟦ a ⟧t y₀) (⟦ a ⟧tᴿ γᵣ₀) (Ωt a ω₀) (I₁.⟦ 𝒞t a ⟧t δ₀) (FL a e₀)
              refl refl refl refl refl refl
  FLJ : {Γ : Con} {A : Ty Γ} {a : Tm Γ A} (C : Ty (Γ ▷ A ▷ IdV A a)) {D : Ty Γ} (eD : D ≈ C [ reflV a ]T) (d : Tm Γ D)
        {δ₀ : I₁.⟦ 𝒞C Γ ⟧C} {y₀ : I₂.⟦ Γ ⟧C} {γᵣ₀ : ⟦ Γ ⟧Cᴿ (I₁.⟦ 𝒞p Γ ⟧S δ₀) y₀} {ω₀ : ΩC Γ y₀} (e₀ : EvC Γ δ₀ y₀ γᵣ₀ ω₀)
        (eR : EvC (Γ ▷ A ▷ IdV A a) (I₁.⟦ 𝒞S (reflV a) ⟧S δ₀) (I₂.⟦ reflV a ⟧S y₀)
                  (coeCᴿ H m φ y (symᶠ (hapS I₁.⟦ nat (reflV a) ⟧≈s δ₀)) (⟦ reflV a ⟧Sᴿ γᵣ₀)) (ΩS (reflV a) ω₀))
        (B₀ : EvT C eR (trRel H m φ y C (symᶠ (hapS I₁.⟦ nat (reflV a) ⟧≈s δ₀))
                              (subE H m φ y (reflV a) C δ₀ (I₁.⟦ coe eD d ⟧t (I₁.⟦ 𝒞p Γ ⟧S δ₀))) (⟦ coe eD d ⟧tᴿ γᵣ₀))
                       (Ωt (coe eD d) ω₀) (I₁.⟦ 𝒞t (coe eD d) ⟧t δ₀))
        (ER : eR ≅ᶠ evJ a e₀ (FL a e₀) refl refl refl refl refl refl)
        {z₁ : I₁.⟦ A ⟧T (I₁.⟦ 𝒞p Γ ⟧S δ₀)} {z₂ : I₂.⟦ A ⟧T y₀} {zᵣ : ⟦ A ⟧Tᴿ γᵣ₀ z₁ z₂} {ž : ΩT A ω₀ z₂} {ẑ : I₁.⟦ 𝒞T A ⟧T (δ₀ , z₁)}
        (eZ : EvT A e₀ zᵣ ž ẑ) (q₁ : I₁.⟦ a ⟧t (I₁.⟦ 𝒞p Γ ⟧S δ₀) ≡ z₁) (q₂ : I₂.⟦ a ⟧t y₀ ≡ z₂)
        (qᵣ : PathOver2 (⟦ A ⟧Tᴿ γᵣ₀) q₁ q₂ (⟦ a ⟧tᴿ γᵣ₀) zᵣ) (q̌ : PO (ΩT A ω₀) q₂ (Ωt a ω₀) ž)
        (q̂' : I₁.⟦ 𝒞t a ⟧t δ₀ ≡ trJ (λ z → I₁.⟦ 𝒞T A ⟧T (δ₀ , z)) (symJ q₁) ẑ)
        (eQ : POE (⟦ A ⟧Tᴿ γᵣ₀) (ΩT A ω₀) (λ z → I₁.⟦ 𝒞T A ⟧T (δ₀ , z)) (λ a₁ a₂ aᵣ ǎ â → EvT A e₀ aᵣ ǎ â) q₁ q₂ qᵣ q̌ q̂' (FL a e₀) eZ)
      → EvT C {((((δ₀ , z₁) , ẑ) , q₁) , coeᶠ (symᶠ (EvG.IdVT-β H m (𝒞T A) (a [ 𝒞p Γ ]t) (𝒞t a) δ₀ z₁ ẑ q₁)) q̂')} {(y₀ , z₂) , q₂}
              {(γᵣ₀ , zᵣ) , qᵣ} {(ω₀ , ž) , q̌}
              (evJ a e₀ eZ q₁ q₂ qᵣ q̌ q̂' eQ) (⟦ Jc C eD d ⟧tᴿ ((γᵣ₀ , zᵣ) , qᵣ)) (Ωt (Jc C eD d) {(y₀ , z₂) , q₂} ((ω₀ , ž) , q̌))
              (I₁.⟦ 𝒞t (Jc C eD d) ⟧t ((((δ₀ , z₁) , ẑ) , q₁) , coeᶠ (symᶠ (EvG.IdVT-β H m (𝒞T A) (a [ 𝒞p Γ ]t) (𝒞t a) δ₀ z₁ ẑ q₁)) q̂'))
  -- FLJ in its translated path and evidence path.
  FLJ≅q : {Γ : Con} {A : Ty Γ} {a : Tm Γ A} (C : Ty (Γ ▷ A ▷ IdV A a)) {D : Ty Γ} (eD : D ≈ C [ reflV a ]T) (d : Tm Γ D)
          {δ₀ : I₁.⟦ 𝒞C Γ ⟧C} {y₀ : I₂.⟦ Γ ⟧C} {γᵣ₀ : ⟦ Γ ⟧Cᴿ (I₁.⟦ 𝒞p Γ ⟧S δ₀) y₀} {ω₀ : ΩC Γ y₀} (e₀ : EvC Γ δ₀ y₀ γᵣ₀ ω₀)
          (eR : EvC (Γ ▷ A ▷ IdV A a) (I₁.⟦ 𝒞S (reflV a) ⟧S δ₀) (I₂.⟦ reflV a ⟧S y₀)
                    (coeCᴿ H m φ y (symᶠ (hapS I₁.⟦ nat (reflV a) ⟧≈s δ₀)) (⟦ reflV a ⟧Sᴿ γᵣ₀)) (ΩS (reflV a) ω₀))
          (B₀ : EvT C eR (trRel H m φ y C (symᶠ (hapS I₁.⟦ nat (reflV a) ⟧≈s δ₀))
                                (subE H m φ y (reflV a) C δ₀ (I₁.⟦ coe eD d ⟧t (I₁.⟦ 𝒞p Γ ⟧S δ₀))) (⟦ coe eD d ⟧tᴿ γᵣ₀))
                         (Ωt (coe eD d) ω₀) (I₁.⟦ 𝒞t (coe eD d) ⟧t δ₀))
          (ER : eR ≅ᶠ evJ a e₀ (FL a e₀) refl refl refl refl refl refl)
          {z₁ : I₁.⟦ A ⟧T (I₁.⟦ 𝒞p Γ ⟧S δ₀)} {z₂ : I₂.⟦ A ⟧T y₀} {zᵣ : ⟦ A ⟧Tᴿ γᵣ₀ z₁ z₂} {ž : ΩT A ω₀ z₂} {ẑ : I₁.⟦ 𝒞T A ⟧T (δ₀ , z₁)}
          (eZ : EvT A e₀ zᵣ ž ẑ) (q₁ : I₁.⟦ a ⟧t (I₁.⟦ 𝒞p Γ ⟧S δ₀) ≡ z₁) (q₂ : I₂.⟦ a ⟧t y₀ ≡ z₂)
          (qᵣ : PathOver2 (⟦ A ⟧Tᴿ γᵣ₀) q₁ q₂ (⟦ a ⟧tᴿ γᵣ₀) zᵣ) (q̌ : PO (ΩT A ω₀) q₂ (Ωt a ω₀) ž)
          {q̂₁ q̂₂ : I₁.⟦ 𝒞t a ⟧t δ₀ ≡ trJ (λ z → I₁.⟦ 𝒞T A ⟧T (δ₀ , z)) (symJ q₁) ẑ}
          {eQ₁ : POE (⟦ A ⟧Tᴿ γᵣ₀) (ΩT A ω₀) (λ z → I₁.⟦ 𝒞T A ⟧T (δ₀ , z)) (λ a₁ a₂ aᵣ ǎ â → EvT A e₀ aᵣ ǎ â) q₁ q₂ qᵣ q̌ q̂₁ (FL a e₀) eZ}
          {eQ₂ : POE (⟦ A ⟧Tᴿ γᵣ₀) (ΩT A ω₀) (λ z → I₁.⟦ 𝒞T A ⟧T (δ₀ , z)) (λ a₁ a₂ aᵣ ǎ â → EvT A e₀ aᵣ ǎ â) q₁ q₂ qᵣ q̌ q̂₂ (FL a e₀) eZ}
        → q̂₁ ≡ᶠ q̂₂ → eQ₁ ≅ᶠ eQ₂
        → FLJ C eD d e₀ eR B₀ ER eZ q₁ q₂ qᵣ q̌ q̂₁ eQ₁ ≅ᶠ FLJ C eD d e₀ eR B₀ ER eZ q₁ q₂ qᵣ q̌ q̂₂ eQ₂
  -- FLJ at the refl paths is its base case (stated over variables, so that
  -- Jcβ's clause does not carry the base case's coercion).
  FLJβ : {Γ : Con} {A : Ty Γ} {a : Tm Γ A} (C : Ty (Γ ▷ A ▷ IdV A a)) {D : Ty Γ} (eD : D ≈ C [ reflV a ]T) (d : Tm Γ D)
         {δ₀ : I₁.⟦ 𝒞C Γ ⟧C} {y₀ : I₂.⟦ Γ ⟧C} {γᵣ₀ : ⟦ Γ ⟧Cᴿ (I₁.⟦ 𝒞p Γ ⟧S δ₀) y₀} {ω₀ : ΩC Γ y₀} (e₀ : EvC Γ δ₀ y₀ γᵣ₀ ω₀)
         (eR : EvC (Γ ▷ A ▷ IdV A a) (I₁.⟦ 𝒞S (reflV a) ⟧S δ₀) (I₂.⟦ reflV a ⟧S y₀)
                   (coeCᴿ H m φ y (symᶠ (hapS I₁.⟦ nat (reflV a) ⟧≈s δ₀)) (⟦ reflV a ⟧Sᴿ γᵣ₀)) (ΩS (reflV a) ω₀))
         (B₀ : EvT C eR (trRel H m φ y C (symᶠ (hapS I₁.⟦ nat (reflV a) ⟧≈s δ₀))
                               (subE H m φ y (reflV a) C δ₀ (I₁.⟦ coe eD d ⟧t (I₁.⟦ 𝒞p Γ ⟧S δ₀))) (⟦ coe eD d ⟧tᴿ γᵣ₀))
                        (Ωt (coe eD d) ω₀) (I₁.⟦ 𝒞t (coe eD d) ⟧t δ₀))
         (ER : eR ≅ᶠ evJ a e₀ (FL a e₀) refl refl refl refl refl refl)
       → FLJ C eD d e₀ eR B₀ ER (FL a e₀) refl refl refl refl refl refl ≅ᶠ B₀
  -- FL at a J-term, read as FLJ (JcFLJ), through the view JcV, over any
  -- point (FLv); JN applies it at a substituted point, so that FL is not
  -- unfolded there.  The clauses match the point as FL's own does.
  JcT : {Θ : Con} {T : Ty Θ} (t : Tm Θ T) → JcV t → {ρ₁ : I₁.⟦ 𝒞C Θ ⟧C} {ρ₂ : I₂.⟦ Θ ⟧C}
        {ρᵣ : ⟦ Θ ⟧Cᴿ (I₁.⟦ 𝒞p Θ ⟧S ρ₁) ρ₂} {ρω : ΩC Θ ρ₂} → EvC Θ ρ₁ ρ₂ ρᵣ ρω → Set
  JcFLJ : {Θ : Con} {T : Ty Θ} (t : Tm Θ T) (v : JcV t) {ρ₁ : I₁.⟦ 𝒞C Θ ⟧C} {ρ₂ : I₂.⟦ Θ ⟧C}
          {ρᵣ : ⟦ Θ ⟧Cᴿ (I₁.⟦ 𝒞p Θ ⟧S ρ₁) ρ₂} {ρω : ΩC Θ ρ₂} (E : EvC Θ ρ₁ ρ₂ ρᵣ ρω) → JcT t v E
  FLv : {Θ : Con} {T : Ty Θ} (t : Tm Θ T) (v : JcV t) {ρ₁ : I₁.⟦ 𝒞C Θ ⟧C} {ρ₂ : I₂.⟦ Θ ⟧C}
        {ρᵣ : ⟦ Θ ⟧Cᴿ (I₁.⟦ 𝒞p Θ ⟧S ρ₁) ρ₂} {ρω : ΩC Θ ρ₂} (E : EvC Θ ρ₁ ρ₂ ρᵣ ρω) → FL t E ≅ᶠ JcFLJ t v E
  -- JN's hypotheses about the type, the base point, and the base case, over
  -- variables (so that JN's clause only applies them).
  JNf3 : {Γ Δ : Con} {A : Ty Γ} {a : Tm Γ A} {A' : Ty Δ} {a' : Tm Δ A'} (σ : Sub Δ Γ) (eA : A' ≈ A [ σ ]T) {δ : I₁.⟦ 𝒞C Δ ⟧C} {y₀ : I₂.⟦ Δ ⟧C} {γᵣ : ⟦ Δ ⟧Cᴿ (I₁.⟦ 𝒞p Δ ⟧S δ) y₀}
       → (a₁ : I₁.⟦ A' ⟧T (I₁.⟦ 𝒞p Δ ⟧S δ)) (a₁' : I₁.⟦ A ⟧T (I₁.⟦ 𝒞p Γ ⟧S (I₁.⟦ 𝒞S σ ⟧S δ))) (a₂ : I₂.⟦ A' ⟧T y₀) (a₂' : I₂.⟦ A ⟧T (I₂.⟦ σ ⟧S y₀)) → a₁ ≅ᶠ a₁' → a₂ ≅ᶠ a₂'
       → ⟦ A' ⟧Tᴿ γᵣ a₁ a₂ ≡ᶠ ⟦ A ⟧Tᴿ (coeCᴿ H m φ y (symᶠ (hapS I₁.⟦ nat σ ⟧≈s δ)) (⟦ σ ⟧Sᴿ γᵣ)) a₁' a₂'
  JNf4 : {Γ Δ : Con} {A : Ty Γ} {a : Tm Γ A} {A' : Ty Δ} {a' : Tm Δ A'} (σ : Sub Δ Γ) (eA : A' ≈ A [ σ ]T) {δ : I₁.⟦ 𝒞C Δ ⟧C} {y₀ : I₂.⟦ Δ ⟧C} {γᵣ : ⟦ Δ ⟧Cᴿ (I₁.⟦ 𝒞p Δ ⟧S δ) y₀}
       → (a₁ : I₁.⟦ A' ⟧T (I₁.⟦ 𝒞p Δ ⟧S δ)) (a₁' : I₁.⟦ A ⟧T (I₁.⟦ 𝒞p Γ ⟧S (I₁.⟦ 𝒞S σ ⟧S δ))) → a₁ ≅ᶠ a₁' → I₁.⟦ 𝒞T A' ⟧T (δ , a₁) ≡ᶠ I₁.⟦ 𝒞T A ⟧T ((I₁.⟦ 𝒞S σ ⟧S δ) , a₁')
  JNf6 : {Γ Δ : Con} {A : Ty Γ} {a : Tm Γ A} {A' : Ty Δ} {a' : Tm Δ A'} (σ : Sub Δ Γ) (eA : A' ≈ A [ σ ]T) (ea : coe eA a' ≈t a [ σ ]t) {δ : I₁.⟦ 𝒞C Δ ⟧C} {y₀ : I₂.⟦ Δ ⟧C} {γᵣ : ⟦ Δ ⟧Cᴿ (I₁.⟦ 𝒞p Δ ⟧S δ) y₀}
       → I₁.⟦ a' ⟧t (I₁.⟦ 𝒞p Δ ⟧S δ) ≅ᶠ I₁.⟦ a ⟧t (I₁.⟦ 𝒞p Γ ⟧S (I₁.⟦ 𝒞S σ ⟧S δ))
  JNf7 : {Γ Δ : Con} {A : Ty Γ} {a : Tm Γ A} {A' : Ty Δ} {a' : Tm Δ A'} (σ : Sub Δ Γ) (eA : A' ≈ A [ σ ]T) (ea : coe eA a' ≈t a [ σ ]t) {δ : I₁.⟦ 𝒞C Δ ⟧C} {y₀ : I₂.⟦ Δ ⟧C} {γᵣ : ⟦ Δ ⟧Cᴿ (I₁.⟦ 𝒞p Δ ⟧S δ) y₀}
       → I₂.⟦ a' ⟧t y₀ ≅ᶠ I₂.⟦ a ⟧t (I₂.⟦ σ ⟧S y₀)
  JNf8 : {Γ Δ : Con} {A : Ty Γ} {a : Tm Γ A} {A' : Ty Δ} {a' : Tm Δ A'} (σ : Sub Δ Γ) (eA : A' ≈ A [ σ ]T) (ea : coe eA a' ≈t a [ σ ]t) {δ : I₁.⟦ 𝒞C Δ ⟧C} {y₀ : I₂.⟦ Δ ⟧C} {γᵣ : ⟦ Δ ⟧Cᴿ (I₁.⟦ 𝒞p Δ ⟧S δ) y₀}
       → ⟦ a' ⟧tᴿ γᵣ ≅ᶠ ⟦ a ⟧tᴿ (coeCᴿ H m φ y (symᶠ (hapS I₁.⟦ nat σ ⟧≈s δ)) (⟦ σ ⟧Sᴿ γᵣ))
  JNf9 : {Γ Δ : Con} {A : Ty Γ} {a : Tm Γ A} {A' : Ty Δ} {a' : Tm Δ A'} (σ : Sub Δ Γ) (eA : A' ≈ A [ σ ]T) (ea : coe eA a' ≈t a [ σ ]t) {δ : I₁.⟦ 𝒞C Δ ⟧C} {y₀ : I₂.⟦ Δ ⟧C} {γᵣ : ⟦ Δ ⟧Cᴿ (I₁.⟦ 𝒞p Δ ⟧S δ) y₀}
       → I₁.⟦ 𝒞t a' ⟧t δ ≅ᶠ I₁.⟦ 𝒞t a ⟧t (I₁.⟦ 𝒞S σ ⟧S δ)
  -- EvT at a substituted type, over a variable substitution (so that the
  -- point I₁.⟦ 𝒞S T ⟧S ρ₁ is never reduced at a concrete T), and
  -- evidence at a twice-extended context from its components (JN).
  EvTsub≅ : {Ψ Θ : Con} (C : Ty Θ) (T : Sub Ψ Θ) {ρ₁ : I₁.⟦ 𝒞C Ψ ⟧C} {ρ₂ : I₂.⟦ Ψ ⟧C} {ρᵣ : ⟦ Ψ ⟧Cᴿ (I₁.⟦ 𝒞p Ψ ⟧S ρ₁) ρ₂}
            {ρω : ΩC Ψ ρ₂} (E : EvC Ψ ρ₁ ρ₂ ρᵣ ρω)
            {a₁ : I₁.⟦ C [ T ]T ⟧T (I₁.⟦ 𝒞p Ψ ⟧S ρ₁)} {a₂ : I₂.⟦ C [ T ]T ⟧T ρ₂} {aᵣ : ⟦ C [ T ]T ⟧Tᴿ ρᵣ a₁ a₂}
            {ǎ : ΩT (C [ T ]T) ρω a₂} {â : I₁.⟦ 𝒞T (C [ T ]T) ⟧T (ρ₁ , a₁)}
            {δ' : I₁.⟦ 𝒞C Θ ⟧C} {γ₂' : I₂.⟦ Θ ⟧C} {γᵣ' : ⟦ Θ ⟧Cᴿ (I₁.⟦ 𝒞p Θ ⟧S δ') γ₂'} {ω' : ΩC Θ γ₂'} {e' : EvC Θ δ' γ₂' γᵣ' ω'}
            {a₁' : I₁.⟦ C ⟧T (I₁.⟦ 𝒞p Θ ⟧S δ')} {a₂' : I₂.⟦ C ⟧T γ₂'} {aᵣ' : ⟦ C ⟧Tᴿ γᵣ' a₁' a₂'} {ǎ' : ΩT C ω' a₂'}
            {â' : I₁.⟦ 𝒞T C ⟧T (δ' , a₁')}
          → I₁.⟦ 𝒞S T ⟧S ρ₁ ≡ᶠ δ' → I₂.⟦ T ⟧S ρ₂ ≡ᶠ γ₂'
          → coeCᴿ H m φ y (symᶠ (hapS I₁.⟦ nat T ⟧≈s ρ₁)) (⟦ T ⟧Sᴿ ρᵣ) ≅ᶠ γᵣ' → ΩS T ρω ≅ᶠ ω' → EvS T E ≅ᶠ e'
          → a₁ ≅ᶠ a₁' → a₂ ≅ᶠ a₂' → aᵣ ≅ᶠ aᵣ' → ǎ ≅ᶠ ǎ' → â ≅ᶠ â'
          → EvT (C [ T ]T) E aᵣ ǎ â ≡ᶠ EvT C e' aᵣ' ǎ' â'
  EvC3T : {Γ : Con} {A : Ty Γ} {B : Ty (Γ ▷ A)} {X X' : I₁.⟦ 𝒞C (Γ ▷ A ▷ B) ⟧C} {Y Y' : I₂.⟦ Γ ▷ A ▷ B ⟧C}
          {R : ⟦ Γ ▷ A ▷ B ⟧Cᴿ (I₁.⟦ 𝒞p (Γ ▷ A ▷ B) ⟧S X) Y} {R' : ⟦ Γ ▷ A ▷ B ⟧Cᴿ (I₁.⟦ 𝒞p (Γ ▷ A ▷ B) ⟧S X') Y'}
          {W : ΩC (Γ ▷ A ▷ B) Y} {W' : ΩC (Γ ▷ A ▷ B) Y'}
          (e : EvC (Γ ▷ A ▷ B) X Y R W) (e' : EvC (Γ ▷ A ▷ B) X' Y' R' W') → SSet₁
  EvC3≅ : {Γ : Con} {A : Ty Γ} {B : Ty (Γ ▷ A)} {X X' : I₁.⟦ 𝒞C (Γ ▷ A ▷ B) ⟧C} {Y Y' : I₂.⟦ Γ ▷ A ▷ B ⟧C}
          {R : ⟦ Γ ▷ A ▷ B ⟧Cᴿ (I₁.⟦ 𝒞p (Γ ▷ A ▷ B) ⟧S X) Y} {R' : ⟦ Γ ▷ A ▷ B ⟧Cᴿ (I₁.⟦ 𝒞p (Γ ▷ A ▷ B) ⟧S X') Y'}
          {W : ΩC (Γ ▷ A ▷ B) Y} {W' : ΩC (Γ ▷ A ▷ B) Y'}
        → X ≡ᶠ X' → Y ≡ᶠ Y' → R ≅ᶠ R' → W ≅ᶠ W'
        → (e : EvC (Γ ▷ A ▷ B) X Y R W) (e' : EvC (Γ ▷ A ▷ B) X' Y' R' W') → EvC3T e e'
  -- JN's comparison of two J-terms' evidence, by JEN, with its hypotheses
  -- as one type (JNHyps) computed from the views; both are over variables,
  -- so that JN's clause supplies arguments only.  The right-hand base is
  -- given separately (δ'', y'', γ'', ω'', e''), with its equations to the
  -- point's, so that the families are stated at a base of the caller's
  -- choosing.
  JNHyps : {Θ' : Con} {T' : Ty Θ'} (t' : Tm Θ' T') (v' : JcV t') {ρ₁' : I₁.⟦ 𝒞C Θ' ⟧C} {ρ₂' : I₂.⟦ Θ' ⟧C}
           {ρᵣ' : ⟦ Θ' ⟧Cᴿ (I₁.⟦ 𝒞p Θ' ⟧S ρ₁') ρ₂'} {ρω' : ΩC Θ' ρ₂'} (E' : EvC Θ' ρ₁' ρ₂' ρᵣ' ρω')
           {Θ : Con} {T : Ty Θ} (t : Tm Θ T) (v : JcV t) {ρ₁ : I₁.⟦ 𝒞C Θ ⟧C} {ρ₂ : I₂.⟦ Θ ⟧C}
           {ρᵣ : ⟦ Θ ⟧Cᴿ (I₁.⟦ 𝒞p Θ ⟧S ρ₁) ρ₂} {ρω : ΩC Θ ρ₂} (E : EvC Θ ρ₁ ρ₂ ρᵣ ρω)
           {δ'' : I₁.⟦ 𝒞C (vΓ v) ⟧C} {y'' : I₂.⟦ vΓ v ⟧C} {γ'' : ⟦ vΓ v ⟧Cᴿ (I₁.⟦ 𝒞p (vΓ v) ⟧S δ'') y''} {ω'' : ΩC (vΓ v) y''}
           (e'' : EvC (vΓ v) δ'' y'' γ'' ω'') → SSet₁
  FLJN : {Θ' : Con} {T' : Ty Θ'} (t' : Tm Θ' T') (v' : JcV t') {ρ₁' : I₁.⟦ 𝒞C Θ' ⟧C} {ρ₂' : I₂.⟦ Θ' ⟧C}
         {ρᵣ' : ⟦ Θ' ⟧Cᴿ (I₁.⟦ 𝒞p Θ' ⟧S ρ₁') ρ₂'} {ρω' : ΩC Θ' ρ₂'} (E' : EvC Θ' ρ₁' ρ₂' ρᵣ' ρω')
         {Θ : Con} {T : Ty Θ} (t : Tm Θ T) (v : JcV t) {ρ₁ : I₁.⟦ 𝒞C Θ ⟧C} {ρ₂ : I₂.⟦ Θ ⟧C}
         {ρᵣ : ⟦ Θ ⟧Cᴿ (I₁.⟦ 𝒞p Θ ⟧S ρ₁) ρ₂} {ρω : ΩC Θ ρ₂} (E : EvC Θ ρ₁ ρ₂ ρᵣ ρω)
         {δ'' : I₁.⟦ 𝒞C (vΓ v) ⟧C} {y'' : I₂.⟦ vΓ v ⟧C} {γ'' : ⟦ vΓ v ⟧Cᴿ (I₁.⟦ 𝒞p (vΓ v) ⟧S δ'') y''} {ω'' : ΩC (vΓ v) y''}
         (e'' : EvC (vΓ v) δ'' y'' γ'' ω'')
       → JNHyps t' v' E' t v E e'' → JcFLJ t' v' E' ≅ᶠ JcFLJ t v E
  -- Convertible terms have the same evidence (heterogeneously).
  Ev≈t : {Γ : Con} {A : Ty Γ} {s t : Tm Γ A} (eq : s ≈t t) {δ : I₁.⟦ 𝒞C Γ ⟧C} {γ₂ : I₂.⟦ Γ ⟧C}
         {γᵣ : ⟦ Γ ⟧Cᴿ (I₁.⟦ 𝒞p Γ ⟧S δ) γ₂} {ω : ΩC Γ γ₂} (e : EvC Γ δ γ₂ γᵣ ω) → FL s e ≅ᶠ FL t e

  -- A pair, with its point, value and translated value moved along
  -- outer equalities (K).
  pairEv : {Γ : Con} (A : Ty Γ) {δ' : I₁.⟦ 𝒞C Γ ⟧C} {γ₂' : I₂.⟦ Γ ⟧C} {a₂ : I₂.⟦ A ⟧T γ₂'} {ω' : ΩC Γ γ₂'} {ǎ : ΩT A ω' a₂}
           {x₁ : I₁.⟦ Γ ⟧C} {a₁ : I₁.⟦ A ⟧T x₁} (p : ⟦ Γ ⟧Cᴿ x₁ γ₂') (q : ⟦ A ⟧Tᴿ p a₁ a₂)
           {a₁' : I₁.⟦ A ⟧T (I₁.⟦ 𝒞p Γ ⟧S δ')} (W : _≡ᶠ_ {A = I₁.⟦ Γ ▷ A ⟧C} (x₁ , a₁) (I₁.⟦ 𝒞p Γ ⟧S δ' , a₁'))
           (W₀ : x₁ ≡ᶠ I₁.⟦ 𝒞p Γ ⟧S δ') (E : I₁.⟦ A ⟧T x₁ ≡ᶠ I₁.⟦ A ⟧T (I₁.⟦ 𝒞p Γ ⟧S δ')) (Eq : coeᶠ E a₁ ≡ᶠ a₁')
           {â : I₁.⟦ 𝒞T A ⟧T (δ' , coeᶠ E a₁)} {â' : I₁.⟦ 𝒞T A ⟧T (δ' , a₁')} (Ŝ : â ≅ᶠ â')
           (e₀ : EvC Γ δ' γ₂' (coeCᴿ H m φ y {Γ} W₀ p) ω') → EvT A e₀ (trRel H m φ y A W₀ E q) ǎ â
         → EvC (Γ ▷ A) ((δ' , a₁') , â') (γ₂' , a₂) (coeCᴿ H m φ y {Γ ▷ A} W (p , q)) (ω' , ǎ)

  pairEv≅ : {Γ : Con} (A : Ty Γ) {δ' : I₁.⟦ 𝒞C Γ ⟧C} {γ₂' : I₂.⟦ Γ ⟧C} {a₂ : I₂.⟦ A ⟧T γ₂'} {ω' : ΩC Γ γ₂'} {ǎ : ΩT A ω' a₂}
            {x₁ : I₁.⟦ Γ ⟧C} {a₁ : I₁.⟦ A ⟧T x₁} (p : ⟦ Γ ⟧Cᴿ x₁ γ₂') (q : ⟦ A ⟧Tᴿ p a₁ a₂)
            {a₁' : I₁.⟦ A ⟧T (I₁.⟦ 𝒞p Γ ⟧S δ')} (W : _≡ᶠ_ {A = I₁.⟦ Γ ▷ A ⟧C} (x₁ , a₁) (I₁.⟦ 𝒞p Γ ⟧S δ' , a₁'))
            (W₀ : x₁ ≡ᶠ I₁.⟦ 𝒞p Γ ⟧S δ') (E : I₁.⟦ A ⟧T x₁ ≡ᶠ I₁.⟦ A ⟧T (I₁.⟦ 𝒞p Γ ⟧S δ')) (Eq : coeᶠ E a₁ ≡ᶠ a₁')
            {â : I₁.⟦ 𝒞T A ⟧T (δ' , coeᶠ E a₁)} {â' : I₁.⟦ 𝒞T A ⟧T (δ' , a₁')} (Ŝ : â ≅ᶠ â')
            (e₀ : EvC Γ δ' γ₂' (coeCᴿ H m φ y {Γ} W₀ p) ω') (eA : EvT A e₀ (trRel H m φ y A W₀ E q) ǎ â)
          → pairEv A p q W W₀ E Eq Ŝ e₀ eA ≅ᶠ _,_ {B = λ e → EvT A e (trRel H m φ y A W₀ E q) ǎ â} e₀ eA

  -- The evidence of a pair substitution, given that of its term.
  pairEvS : {Δ Γ : Con} {A : Ty Γ} (σ : Sub Δ Γ) (t : Tm Δ (A [ σ ]T)) {δ : I₁.⟦ 𝒞C Δ ⟧C} {γ₂ : I₂.⟦ Δ ⟧C}
            {γᵣ : ⟦ Δ ⟧Cᴿ (I₁.⟦ 𝒞p Δ ⟧S δ) γ₂} {ω : ΩC Δ γ₂} (e : EvC Δ δ γ₂ γᵣ ω)
          → EvT (A [ σ ]T) e (⟦ t ⟧tᴿ γᵣ) (Ωt t ω) (I₁.⟦ 𝒞t t ⟧t δ)
          → EvC (Γ ▷ A) (I₁.⟦ 𝒞S (σ , t) ⟧S δ) (I₂.⟦ σ , t ⟧S γ₂)
                (coeCᴿ H m φ y {Γ ▷ A} (symᶠ (hapS I₁.⟦ nat (σ , t) ⟧≈s δ)) (⟦ σ , t ⟧Sᴿ γᵣ)) (ΩS (σ , t) ω)

  EvC ε δ γ₂ γᵣ ω = Σ (snd (fst δ) ≡ α₀ H m φ y) (λ _ → snd δ ≡ y)
  EvC (Γ ▷ A) ((δ , a₁) , â) (γ₂ , a₂) (γᵣ , aᵣ) (ω , ǎ) = Σ (EvC Γ δ γ₂ γᵣ ω) (λ e → EvT A e aᵣ ǎ â)
  EvC (Γ ▷o) ((δ , o₁) , ô₁) (γ₂ , o₂) (γᵣ , p) (ω , ô₂) = Σ (EvC Γ δ γ₂ γᵣ ω) (λ e → WO {H = H} (EvW e) p ô₁ ô₂)

  baseE ε e = e
  baseE (Δ ▷ A) (e , _) = baseE Δ e
  baseE (Δ ▷o) (e , _) = baseE Δ e

  EvW {ε} (_ , w) = w
  EvW {Γ ▷ A} {(δ , _) , _} {γ₂ , _} {γᵣ , _} {ω , _} (e , _) = EvW {Γ} {δ} {γ₂} {γᵣ} {ω} e
  EvW {Γ ▷o} {(δ , _) , _} {γ₂ , _} {γᵣ , _} {ω , _} (e , _) = EvW {Γ} {δ} {γ₂} {γᵣ} {ω} e

  EvO {Γ ▷o} oz (e , q) = q
  EvO {Γ ▷o} (oso x) (e , _) = WOC _ _ _ (EvO x e)
  EvO {Γ ▷ A} (os x) (e , _) = WOC _ _ _ (EvO x e)

  EvT {Γ} (hom a b) {δ} {γ₂} {γᵣ} {ω} e {u₁} {u₂} uᵣ ǔ û =
    EvHomΩ H m φ y (hapS (I₁.oL a (𝒞p Γ)) δ) (hapS (I₁.oL b (𝒞p Γ)) δ) _ _ _ û (⟦ a ⟧oᴿ γᵣ) (⟦ b ⟧oᴿ γᵣ) uᵣ
           (EvW e) (Ωo a ω) (Ωo b ω) (EvO a e) (EvO b e) ǔ
  EvT {Γ} (Id A s t) {δ} {γ₂} {γᵣ} {ω} e {p₁} {p₂} pᵣ p̌ p̂ =
    POE (⟦ A ⟧Tᴿ γᵣ) (ΩT A ω) (λ z → I₁.⟦ 𝒞T A ⟧T (δ , z)) (λ a₁ a₂ aᵣ ǎ â → EvT A e aᵣ ǎ â) p₁ p₂ pᵣ p̌
        (coeᶠ (Ev.IdT-β H m (𝒞T A) (s [ 𝒞p Γ ]t) (t [ 𝒞p Γ ]t) (𝒞t s) (𝒞t t) δ p₁) p̂)
        (FL s e) (FL t e)
  EvT {Γ ▷ A} (IdV A a) {(δ , y₁) , ŷ} {γ₂ , y₂} {γᵣ , yᵣ} {ω , y̌} (e , yᴱ) {q₁} {q₂} qᵣ q̌ q̂ =
    POE (⟦ A ⟧Tᴿ γᵣ) (ΩT A ω) (λ z → I₁.⟦ 𝒞T A ⟧T (δ , z)) (λ a₁ a₂ aᵣ ǎ â → EvT A e aᵣ ǎ â) q₁ q₂ qᵣ q̌
        (coeᶠ (EvG.IdVT-β H m (𝒞T A) (a [ 𝒞p Γ ]t) (𝒞t a) δ y₁ ŷ q₁) q̂)
        (FL a e) yᴱ
  EvT (Π A B) {δ} {ω = ω} e {f₁} {f₂} fᵣ f̌ f̂ =
    (a₁ : _) (a₂ : _) (aᵣ : ⟦ A ⟧Tᴿ _ a₁ a₂) (ǎ : ΩT A ω a₂) (â : I₁.⟦ 𝒞T A ⟧T (δ , a₁)) (eA : EvT A e aᵣ ǎ â)
    → EvT B {(δ , a₁) , â} (e , eA) (fᵣ a₁ a₂ aᵣ) (f̌ a₂ ǎ) (f̂ a₁ â)
  EvT (Πo B) {δ} e {f₁} {f₂} fᵣ f̌ f̂ =
    (o₁ o₂ : Ob) (p : o₁ ≡ o₂) (ô₁ : H (I₁.⟦ 𝒞y _ ⟧o δ) o₁) (ô₂ : H y o₂) (q : WO {H = H} (EvW e) p ô₁ ô₂)
    → EvT B {(δ , o₁) , ô₁} (e , q) (fᵣ o₁ o₂ p) (f̌ o₂ ô₂) (f̂ o₁ ô₁)
  EvT {Δ} (A [ σ ]T) {δ} e {a₁} aᵣ ǎ â =
    EvT A (EvS σ e) (trRel H m φ y A (symᶠ (hapS I₁.⟦ nat σ ⟧≈s δ)) (subE H m φ y σ A δ a₁) aᵣ) ǎ â

  pairEvFst≅ : {Γ : Con} (A : Ty Γ) {δ' : I₁.⟦ 𝒞C Γ ⟧C} {γ₂' : I₂.⟦ Γ ⟧C} {a₂ : I₂.⟦ A ⟧T γ₂'} {ω' : ΩC Γ γ₂'} {ǎ : ΩT A ω' a₂}
            {x₁ : I₁.⟦ Γ ⟧C} {a₁ : I₁.⟦ A ⟧T x₁} (p : ⟦ Γ ⟧Cᴿ x₁ γ₂') (q : ⟦ A ⟧Tᴿ p a₁ a₂)
            {a₁' : I₁.⟦ A ⟧T (I₁.⟦ 𝒞p Γ ⟧S δ')} (W : _≡ᶠ_ {A = I₁.⟦ Γ ▷ A ⟧C} (x₁ , a₁) (I₁.⟦ 𝒞p Γ ⟧S δ' , a₁'))
            (W₀ : x₁ ≡ᶠ I₁.⟦ 𝒞p Γ ⟧S δ') (E : I₁.⟦ A ⟧T x₁ ≡ᶠ I₁.⟦ A ⟧T (I₁.⟦ 𝒞p Γ ⟧S δ')) (Eq : coeᶠ E a₁ ≡ᶠ a₁')
            {â : I₁.⟦ 𝒞T A ⟧T (δ' , coeᶠ E a₁)} {â' : I₁.⟦ 𝒞T A ⟧T (δ' , a₁')} (Ŝ : â ≅ᶠ â')
            (e₀ : EvC Γ δ' γ₂' (coeCᴿ H m φ y {Γ} W₀ p) ω') (eA : EvT A e₀ (trRel H m φ y A W₀ E q) ǎ â)
          → fst (pairEv A p q W W₀ E Eq Ŝ e₀ eA) ≅ᶠ e₀
  -- A pair substitution's evidence is the pair of its parts' (K).
  pairEvS≅ : {Δ Γ : Con} {A : Ty Γ} (σ : Sub Δ Γ) (t : Tm Δ (A [ σ ]T)) {δ : I₁.⟦ 𝒞C Δ ⟧C} {γ₂ : I₂.⟦ Δ ⟧C}
             {γᵣ : ⟦ Δ ⟧Cᴿ (I₁.⟦ 𝒞p Δ ⟧S δ) γ₂} {ω : ΩC Δ γ₂} (e : EvC Δ δ γ₂ γᵣ ω)
             (x : EvT (A [ σ ]T) e (⟦ t ⟧tᴿ γᵣ) (Ωt t ω) (I₁.⟦ 𝒞t t ⟧t δ))
           → pairEvS σ t e x
             ≅ᶠ _,_ {B = λ e' → EvT A e' (trRel H m φ y A (symᶠ (hapS I₁.⟦ nat σ ⟧≈s δ)) (subE H m φ y σ A δ (I₁.⟦ t ⟧t (I₁.⟦ 𝒞p Δ ⟧S δ)))
                                                (⟦ t ⟧tᴿ γᵣ)) (Ωt t ω) (I₁.⟦ 𝒞t t ⟧t δ)}
                    (EvS σ e) x
  pairEvSFst≅ : {Δ Γ : Con} {A : Ty Γ} (σ : Sub Δ Γ) (t : Tm Δ (A [ σ ]T)) {δ : I₁.⟦ 𝒞C Δ ⟧C} {γ₂ : I₂.⟦ Δ ⟧C}
                {γᵣ : ⟦ Δ ⟧Cᴿ (I₁.⟦ 𝒞p Δ ⟧S δ) γ₂} {ω : ΩC Δ γ₂} (e : EvC Δ δ γ₂ γᵣ ω)
                (x : EvT (A [ σ ]T) e (⟦ t ⟧tᴿ γᵣ) (Ωt t ω) (I₁.⟦ 𝒞t t ⟧t δ))
              → fst (pairEvS σ t e x) ≅ᶠ EvS σ e
  pairEvSSnd≅ : {Δ Γ : Con} {A : Ty Γ} (σ : Sub Δ Γ) (t : Tm Δ (A [ σ ]T)) {δ : I₁.⟦ 𝒞C Δ ⟧C} {γ₂ : I₂.⟦ Δ ⟧C}
                {γᵣ : ⟦ Δ ⟧Cᴿ (I₁.⟦ 𝒞p Δ ⟧S δ) γ₂} {ω : ΩC Δ γ₂} (e : EvC Δ δ γ₂ γᵣ ω)
                (x : EvT (A [ σ ]T) e (⟦ t ⟧tᴿ γᵣ) (Ωt t ω) (I₁.⟦ 𝒞t t ⟧t δ))
              → snd (pairEvS σ t e x) ≅ᶠ x
  -- The fundamental lemma at a coercion and at a substitution, read
  -- through their transports (K).
  FLcoe≅ : {Γ : Con} {A B : Ty Γ} (eq : A ≈ B) (t : Tm Γ A) {δ : I₁.⟦ 𝒞C Γ ⟧C} {γ₂ : I₂.⟦ Γ ⟧C}
           {γᵣ : ⟦ Γ ⟧Cᴿ (I₁.⟦ 𝒞p Γ ⟧S δ) γ₂} {ω : ΩC Γ γ₂} (e : EvC Γ δ γ₂ γᵣ ω) → FL (coe eq t) e ≅ᶠ FL t e
  FL[]≅ : {Γ Δ : Con} {A : Ty Γ} (t : Tm Γ A) (σ : Sub Δ Γ) {δ : I₁.⟦ 𝒞C Δ ⟧C} {γ₂ : I₂.⟦ Δ ⟧C}
          {γᵣ : ⟦ Δ ⟧Cᴿ (I₁.⟦ 𝒞p Δ ⟧S δ) γ₂} {ω : ΩC Δ γ₂} (e : EvC Δ δ γ₂ γᵣ ω) → FL (t [ σ ]t) e ≅ᶠ FL t (EvS σ e)
  pairEvSnd≅ : {Γ : Con} (A : Ty Γ) {δ' : I₁.⟦ 𝒞C Γ ⟧C} {γ₂' : I₂.⟦ Γ ⟧C} {a₂ : I₂.⟦ A ⟧T γ₂'} {ω' : ΩC Γ γ₂'} {ǎ : ΩT A ω' a₂}
            {x₁ : I₁.⟦ Γ ⟧C} {a₁ : I₁.⟦ A ⟧T x₁} (p : ⟦ Γ ⟧Cᴿ x₁ γ₂') (q : ⟦ A ⟧Tᴿ p a₁ a₂)
            {a₁' : I₁.⟦ A ⟧T (I₁.⟦ 𝒞p Γ ⟧S δ')} (W : _≡ᶠ_ {A = I₁.⟦ Γ ▷ A ⟧C} (x₁ , a₁) (I₁.⟦ 𝒞p Γ ⟧S δ' , a₁'))
            (W₀ : x₁ ≡ᶠ I₁.⟦ 𝒞p Γ ⟧S δ') (E : I₁.⟦ A ⟧T x₁ ≡ᶠ I₁.⟦ A ⟧T (I₁.⟦ 𝒞p Γ ⟧S δ')) (Eq : coeᶠ E a₁ ≡ᶠ a₁')
            {â : I₁.⟦ 𝒞T A ⟧T (δ' , coeᶠ E a₁)} {â' : I₁.⟦ 𝒞T A ⟧T (δ' , a₁')} (Ŝ : â ≅ᶠ â')
            (e₀ : EvC Γ δ' γ₂' (coeCᴿ H m φ y {Γ} W₀ p) ω') (eA : EvT A e₀ (trRel H m φ y A W₀ E q) ǎ â)
          → snd (pairEv A p q W W₀ E Eq Ŝ e₀ eA) ≅ᶠ eA

  pairP₁ : {Γ : Con} (A : Ty Γ) {δ' : I₁.⟦ 𝒞C Γ ⟧C} {γ₂' : I₂.⟦ Γ ⟧C} {a₂ : I₂.⟦ A ⟧T γ₂'} {ω' : ΩC Γ γ₂'}
           {x₁ : I₁.⟦ Γ ⟧C} {a₁ : I₁.⟦ A ⟧T x₁} (p : ⟦ Γ ⟧Cᴿ x₁ γ₂') (q : ⟦ A ⟧Tᴿ p a₁ a₂)
           {a₁' : I₁.⟦ A ⟧T (I₁.⟦ 𝒞p Γ ⟧S δ')} (W : _≡ᶠ_ {A = I₁.⟦ Γ ▷ A ⟧C} (x₁ , a₁) (I₁.⟦ 𝒞p Γ ⟧S δ' , a₁'))
           (W₀ : x₁ ≡ᶠ I₁.⟦ 𝒞p Γ ⟧S δ')
         → EvC Γ δ' γ₂' (coeCᴿ H m φ y {Γ} W₀ p) ω' ≡ᶠ EvC Γ δ' γ₂' (fst (coeCᴿ H m φ y {Γ ▷ A} {γ₂ = γ₂' , a₂} W (p , q))) ω'
  pairP₁ A {ω' = ω'} p q W W₀ = apᶠ (λ r → EvC _ _ _ r ω') (fstCoeA H m φ y A W W₀ p q)

  pairP₂ : {Γ : Con} (A : Ty Γ) {δ' : I₁.⟦ 𝒞C Γ ⟧C} {γ₂' : I₂.⟦ Γ ⟧C} {a₂ : I₂.⟦ A ⟧T γ₂'} {ω' : ΩC Γ γ₂'} {ǎ : ΩT A ω' a₂}
           {x₁ : I₁.⟦ Γ ⟧C} {a₁ : I₁.⟦ A ⟧T x₁} (p : ⟦ Γ ⟧Cᴿ x₁ γ₂') (q : ⟦ A ⟧Tᴿ p a₁ a₂)
           {a₁' : I₁.⟦ A ⟧T (I₁.⟦ 𝒞p Γ ⟧S δ')} (W : _≡ᶠ_ {A = I₁.⟦ Γ ▷ A ⟧C} (x₁ , a₁) (I₁.⟦ 𝒞p Γ ⟧S δ' , a₁'))
           (W₀ : x₁ ≡ᶠ I₁.⟦ 𝒞p Γ ⟧S δ') (E : I₁.⟦ A ⟧T x₁ ≡ᶠ I₁.⟦ A ⟧T (I₁.⟦ 𝒞p Γ ⟧S δ')) (Eq : coeᶠ E a₁ ≡ᶠ a₁')
           {â : I₁.⟦ 𝒞T A ⟧T (δ' , coeᶠ E a₁)} {â' : I₁.⟦ 𝒞T A ⟧T (δ' , a₁')} (Ŝ : â ≅ᶠ â')
           (e₀ : EvC Γ δ' γ₂' (coeCᴿ H m φ y {Γ} W₀ p) ω')
         → EvT A e₀ (trRel H m φ y A W₀ E q) ǎ â
           ≡ᶠ EvT A (coeV (pairP₁ A p q W W₀) e₀) (snd (coeCᴿ H m φ y {Γ ▷ A} {γ₂ = γ₂' , a₂} W (p , q))) ǎ â'
  pairP₂ A p q W W₀ E Eq Ŝ e₀ =
    EvT≅ A reflᶠ reflᶠ (≡→≅ᶠ (fstCoeA H m φ y A W W₀ p q)) (hᶠ reflᶠ reflᶠ) (≅ᶠ-sym (coeV≅ (pairP₁ A p q W W₀) e₀)) (≡→≅ᶠ Eq)
         (hᶠ reflᶠ reflᶠ) (≅ᶠ-tr (≅ᶠ-sym (trRel≅ H m φ y A W₀ E q)) (≅ᶠ-sym (sndᴿ≅ H m φ y {A = A} W (p , q)))) (hᶠ reflᶠ reflᶠ) Ŝ

  pairEv A p q W W₀ E Eq Ŝ e₀ eA = coeV (pairP₁ A p q W W₀) e₀ , coeV (pairP₂ A p q W W₀ E Eq Ŝ e₀) eA

  pairEv≅ A p q W W₀ E Eq Ŝ e₀ eA =
    Σ≅D (symᶠ (pairP₁ A p q W W₀))
        (λ z z' Z → EvT≅ A reflᶠ reflᶠ (≡→≅ᶠ (symᶠ (fstCoeA H m φ y A W W₀ p q))) (hᶠ reflᶠ reflᶠ) Z (≡→≅ᶠ (symᶠ Eq)) (hᶠ reflᶠ reflᶠ)
                         (≅ᶠ-tr (sndᴿ≅ H m φ y {A = A} W (p , q)) (trRel≅ H m φ y A W₀ E q)) (hᶠ reflᶠ reflᶠ) (≅ᶠ-sym Ŝ))
        (coeV≅ _ e₀) (coeV≅ _ eA)
  pairEvFst≅ A p q W W₀ E Eq Ŝ e₀ eA = coeV≅ (pairP₁ A p q W W₀) e₀
  pairEvSnd≅ A p q W W₀ E Eq Ŝ e₀ eA = coeV≅ (pairP₂ A p q W W₀ E Eq Ŝ e₀) eA

  FL≅ t reflᶠ reflᶠ (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) = hᶠ reflᶠ reflᶠ

  EvT≡ A e reflᶠ reflᶠ (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) = reflᶠ

  EvT≅ A reflᶠ reflᶠ (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ)
       (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) = reflᶠ

  -- An object extension's evidence is its substitution's (K).  (Its world
  -- agreement is the object's, by reduction: coeV≅ _ (EvO a e), written at
  -- each use, so that the call of EvS (σ ,o a) in coeV≅'s solved types is
  -- measured against the caller's patterns; a lemma stated over variables
  -- σ, a would score it Unknown and break the block's termination.)
  EvS,o≅ : {Δ Γ : Con} (σ : Sub Δ Γ) (a : Obj Δ) {δ : I₁.⟦ 𝒞C Δ ⟧C} {γ₂ : I₂.⟦ Δ ⟧C}
           {γᵣ : ⟦ Δ ⟧Cᴿ (I₁.⟦ 𝒞p Δ ⟧S δ) γ₂} {ω : ΩC Δ γ₂} (e : EvC Δ δ γ₂ γᵣ ω) → fst (EvS (σ ,o a) e) ≅ᶠ EvS σ e

  -- The base world, read at the base.
  EvWb : (Γ : Con) {δ : I₁.⟦ 𝒞C Γ ⟧C} {γ₂ : I₂.⟦ Γ ⟧C} {γᵣ : ⟦ Γ ⟧Cᴿ (I₁.⟦ 𝒞p Γ ⟧S δ) γ₂} {ω : ΩC Γ γ₂}
         (e : EvC Γ δ γ₂ γᵣ ω) → snd (baseE Γ e) ≅ᶠ EvW e

  EvCoT e e' = fst e ≅ᶠ fst e' → snd e ≅ᶠ snd e' → e ≅ᶠ e'
  EvCo≅ reflᶠ reflᶠ (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (e₁ , e₂) (.e₁ , .e₂) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) = hᶠ reflᶠ reflᶠ

  -- Ev≈ at ΠoC, pointwise, over variable values (unlamo-ΠoC applies it at
  -- a term's values, so that the comparison is made once, generically).
  ΠoCpt : {Γ : Con} {B B' : Ty (Γ ▷o)} (eB : B ≈ B') {δ : I₁.⟦ 𝒞C Γ ⟧C} {γ₂ : I₂.⟦ Γ ⟧C} {γᵣ : ⟦ Γ ⟧Cᴿ (I₁.⟦ 𝒞p Γ ⟧S δ) γ₂}
          {ω : ΩC Γ γ₂} (e : EvC Γ δ γ₂ γᵣ ω) {f₁ : I₁.⟦ Πo B ⟧T (I₁.⟦ 𝒞p Γ ⟧S δ)} {f₂ : I₂.⟦ Πo B ⟧T γ₂}
          {g₁ : I₁.⟦ Πo B' ⟧T (I₁.⟦ 𝒞p Γ ⟧S δ)} {g₂ : I₂.⟦ Πo B' ⟧T γ₂}
          {fᵣ : ⟦ Πo B ⟧Tᴿ γᵣ f₁ f₂} {gᵣ : ⟦ Πo B' ⟧Tᴿ γᵣ g₁ g₂} {f̌ : ΩT (Πo B) ω f₂} {ǧ : ΩT (Πo B') ω g₂}
          {f̂ : I₁.⟦ 𝒞T (Πo B) ⟧T (δ , f₁)} {ĝ : I₁.⟦ 𝒞T (Πo B') ⟧T (δ , g₁)}
        → f₁ ≅ᶠ g₁ → f₂ ≅ᶠ g₂ → fᵣ ≅ᶠ gᵣ → f̌ ≅ᶠ ǧ → f̂ ≅ᶠ ĝ
        → (o₁ o₂ : Ob) (p : o₁ ≡ o₂) (ô₁ : H (I₁.⟦ 𝒞y Γ ⟧o δ) o₁) (ô₂ : H y o₂) (q : WO {H = H} (EvW e) p ô₁ ô₂)
        → EvT B {(δ , o₁) , ô₁} {γ₂ , o₂} {γᵣ , p} {ω , ô₂} (e , q) (fᵣ o₁ o₂ p) (f̌ o₂ ô₂) (f̂ o₁ ô₁)
          ≡ᶠ EvT B' {(δ , o₁) , ô₁} {γ₂ , o₂} {γᵣ , p} {ω , ô₂} (e , q) (gᵣ o₁ o₂ p) (ǧ o₂ ô₂) (ĝ o₁ ô₁)
  -- FL at unlamo u and at unlam u, applied, for any u (so that the
  -- β-step is taken at a variable; unlamo-ΠoC and unlam-ΠC instantiate it).
  FLunlamo≅ : {Γ : Con} {B : Ty (Γ ▷o)} (u : Tm Γ (Πo B)) {δ : I₁.⟦ 𝒞C Γ ⟧C} {γ₂ : I₂.⟦ Γ ⟧C}
              {γᵣ : ⟦ Γ ⟧Cᴿ (I₁.⟦ 𝒞p Γ ⟧S δ) γ₂} {ω : ΩC Γ γ₂} (e : EvC Γ δ γ₂ γᵣ ω)
              (o₁ o₂ : Ob) (p : o₁ ≡ o₂) (ô₁ : H (I₁.⟦ 𝒞y Γ ⟧o δ) o₁) (ô₂ : H y o₂) (q : WO {H = H} (EvW e) p ô₁ ô₂)
            → FL (unlamo u) {(δ , o₁) , ô₁} {γ₂ , o₂} {γᵣ , p} {ω , ô₂} (e , q) ≅ᶠ FL u e o₁ o₂ p ô₁ ô₂ q
  FLunlam≅ : {Γ : Con} {A : Ty Γ} {B : Ty (Γ ▷ A)} (u : Tm Γ (Π A B)) {δ : I₁.⟦ 𝒞C Γ ⟧C} {γ₂ : I₂.⟦ Γ ⟧C}
             {γᵣ : ⟦ Γ ⟧Cᴿ (I₁.⟦ 𝒞p Γ ⟧S δ) γ₂} {ω : ΩC Γ γ₂} (e : EvC Γ δ γ₂ γᵣ ω)
             {a₁ : I₁.⟦ A ⟧T (I₁.⟦ 𝒞p Γ ⟧S δ)} {a₂ : I₂.⟦ A ⟧T γ₂}
             {aᵣ : ⟦ A ⟧Tᴿ γᵣ a₁ a₂} {ǎ : ΩT A ω a₂} {â : I₁.⟦ 𝒞T A ⟧T (δ , a₁)} (eA : EvT A e aᵣ ǎ â)
           → FL (unlam u) {(δ , a₁) , â} {γ₂ , a₂} {γᵣ , aᵣ} {ω , ǎ} (e , eA) ≅ᶠ FL u e a₁ a₂ aᵣ ǎ â eA
  -- A coerced Πo-evidence along ΠoC, applied (for unlamo-ΠoC; stated over
  -- a variable term, so that the comparison is made once).
  unlamoΠoC≅ : {Γ : Con} {B B' : Ty (Γ ▷o)} (eB : B ≈ B') (t : Tm Γ (Πo B)) {δ : I₁.⟦ 𝒞C Γ ⟧C} {γ₂ : I₂.⟦ Γ ⟧C}
               {γᵣ : ⟦ Γ ⟧Cᴿ (I₁.⟦ 𝒞p Γ ⟧S δ) γ₂} {ω : ΩC Γ γ₂} (e : EvC Γ δ γ₂ γᵣ ω)
               (o₁ o₂ : Ob) (p : o₁ ≡ o₂) (ô₁ : H (I₁.⟦ 𝒞y Γ ⟧o δ) o₁) (ô₂ : H y o₂) (q : WO {H = H} (EvW e) p ô₁ ô₂)
             → FL (coe (ΠoC eB) t) e o₁ o₂ p ô₁ ô₂ q ≅ᶠ FL t e o₁ o₂ p ô₁ ô₂ q

  EvC3T e e' = fst (fst e) ≅ᶠ fst (fst e') → snd (fst e) ≅ᶠ snd (fst e') → snd e ≅ᶠ snd e' → e ≅ᶠ e'
  EvC3≅ reflᶠ reflᶠ (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) ((e₁ , e₂) , e₃) ((.e₁ , .e₂) , .e₃) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) = hᶠ reflᶠ reflᶠ

  -- FL at the variable, with its transports given (left to unification
  -- they are solved in unfolded form, and copied at every use).
  FLvz≅ : {Γ : Con} {A : Ty Γ} {ρ₁ : I₁.⟦ 𝒞C (Γ ▷ A) ⟧C} {ρ₂ : I₂.⟦ Γ ▷ A ⟧C} {ρᵣ : ⟦ Γ ▷ A ⟧Cᴿ (I₁.⟦ 𝒞p (Γ ▷ A) ⟧S ρ₁) ρ₂}
          {ρω : ΩC (Γ ▷ A) ρ₂} (E : EvC (Γ ▷ A) ρ₁ ρ₂ ρᵣ ρω) → FL (vz {Γ} {A}) E ≅ᶠ snd E
  -- The evidence of reflV a is the refl point's, and the base case of J,
  -- over reflV a: named, since FL at J-terms, JcFLJ, and Jcβ all use them;
  -- both take the J-term whole, through its view.
  evRT : {Θ : Con} {T : Ty Θ} (t : Tm Θ T) (v : JcV t) {δ₀ : I₁.⟦ 𝒞C (vΓ v) ⟧C} {y₀ : I₂.⟦ vΓ v ⟧C} {γᵣ₀ : ⟦ vΓ v ⟧Cᴿ (I₁.⟦ 𝒞p (vΓ v) ⟧S δ₀) y₀} {ω₀ : ΩC (vΓ v) y₀}
         (e₀ : EvC (vΓ v) δ₀ y₀ γᵣ₀ ω₀) → SSet₁
  evR≅ : {Θ : Con} {T : Ty Θ} (t : Tm Θ T) (v : JcV t) {δ₀ : I₁.⟦ 𝒞C (vΓ v) ⟧C} {y₀ : I₂.⟦ vΓ v ⟧C} {γᵣ₀ : ⟦ vΓ v ⟧Cᴿ (I₁.⟦ 𝒞p (vΓ v) ⟧S δ₀) y₀} {ω₀ : ΩC (vΓ v) y₀}
         (e₀ : EvC (vΓ v) δ₀ y₀ γᵣ₀ ω₀) → evRT t v e₀
  evRr : {Γ : Con} {A : Ty Γ} (a : Tm Γ A) {δ₀ : I₁.⟦ 𝒞C Γ ⟧C} {y₀ : I₂.⟦ Γ ⟧C} {γᵣ₀ : ⟦ Γ ⟧Cᴿ (I₁.⟦ 𝒞p Γ ⟧S δ₀) y₀} {ω₀ : ΩC Γ y₀}
         (e₀ : EvC Γ δ₀ y₀ γᵣ₀ ω₀)
       → EvT (IdV A a) {(δ₀ , I₁.⟦ a ⟧t (I₁.⟦ 𝒞p Γ ⟧S δ₀)) , I₁.⟦ 𝒞t a ⟧t δ₀} {y₀ , I₂.⟦ a ⟧t y₀} {γᵣ₀ , ⟦ a ⟧tᴿ γᵣ₀} {ω₀ , Ωt a ω₀}
             (e₀ , FL a e₀) {refl} {refl} refl refl (coeᶠ (rvC H m φ y a δ₀) (snd (rvPt H m φ y a δ₀)))
  FLBT : {Θ : Con} {T : Ty Θ} (t : Tm Θ T) (v : JcV t) {δ₀ : I₁.⟦ 𝒞C (vΓ v) ⟧C} {y₀ : I₂.⟦ vΓ v ⟧C} {γᵣ₀ : ⟦ vΓ v ⟧Cᴿ (I₁.⟦ 𝒞p (vΓ v) ⟧S δ₀) y₀} {ω₀ : ΩC (vΓ v) y₀}
         (e₀ : EvC (vΓ v) δ₀ y₀ γᵣ₀ ω₀) → Set
  FLB : {Θ : Con} {T : Ty Θ} (t : Tm Θ T) (v : JcV t) {δ₀ : I₁.⟦ 𝒞C (vΓ v) ⟧C} {y₀ : I₂.⟦ vΓ v ⟧C} {γᵣ₀ : ⟦ vΓ v ⟧Cᴿ (I₁.⟦ 𝒞p (vΓ v) ⟧S δ₀) y₀} {ω₀ : ΩC (vΓ v) y₀}
         (e₀ : EvC (vΓ v) δ₀ y₀ γᵣ₀ ω₀) → FLBT t v e₀

  -- Ev≈s at reflV≈.
  EvRV : {Δ Γ : Con} {σ τ : Sub Δ Γ} (eq : σ ≈s τ) (w : RVw eq) {δ : I₁.⟦ 𝒞C Δ ⟧C} {γ₂ : I₂.⟦ Δ ⟧C}
         {γᵣ : ⟦ Δ ⟧Cᴿ (I₁.⟦ 𝒞p Δ ⟧S δ) γ₂} {ω : ΩC Δ γ₂} (e : EvC Δ δ γ₂ γᵣ ω) → EvS σ e ≅ᶠ EvS τ e
  -- Convertible terms t' over Ψ and t [ T ]t, with t over Θ: the evidence
  -- types of their values agree, at points over Ψ and Θ related by T.
  -- EvTmor₃ is the case of a twice-extended Θ, with the evidence by
  -- components.  (JN uses it at J-terms, which it never unfolds.)
  EvTmor₃ : {Ψ Γ : Con} {A : Ty Γ} {B : Ty (Γ ▷ A)} {C' : Ty Ψ} (C : Ty (Γ ▷ A ▷ B)) (T : Sub Ψ (Γ ▷ A ▷ B)) (eC : C' ≈ C [ T ]T)
            (t' : Tm Ψ C') (t : Tm (Γ ▷ A ▷ B) C) (p : coe eC t' ≈t t [ T ]t)
            {ρ₁ : I₁.⟦ 𝒞C Ψ ⟧C} {ρ₂ : I₂.⟦ Ψ ⟧C} {ρᵣ : ⟦ Ψ ⟧Cᴿ (I₁.⟦ 𝒞p Ψ ⟧S ρ₁) ρ₂} {ρω : ΩC Ψ ρ₂} (E : EvC Ψ ρ₁ ρ₂ ρᵣ ρω)
            {δ' : I₁.⟦ 𝒞C (Γ ▷ A ▷ B) ⟧C} {γ₂' : I₂.⟦ Γ ▷ A ▷ B ⟧C} {γᵣ' : ⟦ Γ ▷ A ▷ B ⟧Cᴿ (I₁.⟦ 𝒞p (Γ ▷ A ▷ B) ⟧S δ') γ₂'}
            {ω' : ΩC (Γ ▷ A ▷ B) γ₂'} (e' : EvC (Γ ▷ A ▷ B) δ' γ₂' γᵣ' ω')
          → I₁.⟦ 𝒞S T ⟧S ρ₁ ≡ᶠ δ' → I₂.⟦ T ⟧S ρ₂ ≡ᶠ γ₂'
          → coeCᴿ H m φ y (symᶠ (hapS I₁.⟦ nat T ⟧≈s ρ₁)) (⟦ T ⟧Sᴿ ρᵣ) ≅ᶠ γᵣ' → ΩS T ρω ≅ᶠ ω'
          → fst (fst (EvS T E)) ≅ᶠ fst (fst e') → snd (fst (EvS T E)) ≅ᶠ snd (fst e') → snd (EvS T E) ≅ᶠ snd e'
          → EvT C' E (⟦ t' ⟧tᴿ ρᵣ) (Ωt t' ρω) (I₁.⟦ 𝒞t t' ⟧t ρ₁) ≡ᶠ EvT C e' (⟦ t ⟧tᴿ γᵣ') (Ωt t ω') (I₁.⟦ 𝒞t t ⟧t δ')
  -- JN's hypotheses that call the relation: the evidence of the morphism
  -- of based path spaces, by components (JNτ), the types over the base
  -- (JNV), and the motives (JNM); and Ev≈t at JN itself.
  -- The evidence of a substitution into a twice-extended context, by its
  -- three components: EvS₃T compares them with r₁, r₂, r₃, and EvS₃H
  -- compares the evidence of the substitution's three parts with them.
  -- Stated over variables: spelled out at JN's substitution, the types are
  -- ten times larger.
  EvS₃T : {Ψ Θ : Con} (T : Sub Ψ Θ) (v : TripV T) {ρ₁ : I₁.⟦ 𝒞C Ψ ⟧C} {ρ₂ : I₂.⟦ Ψ ⟧C} {ρᵣ : ⟦ Ψ ⟧Cᴿ (I₁.⟦ 𝒞p Ψ ⟧S ρ₁) ρ₂} {ρω : ΩC Ψ ρ₂}
         (E : EvC Ψ ρ₁ ρ₂ ρᵣ ρω)
          {R₁ R₂ R₃ : Set} (r₁ : R₁) (r₂ : R₂) (r₃ : R₃) → SSet₁
  EvS₃H : {Ψ Θ : Con} (T : Sub Ψ Θ) (v : TripV T) {ρ₁ : I₁.⟦ 𝒞C Ψ ⟧C} {ρ₂ : I₂.⟦ Ψ ⟧C} {ρᵣ : ⟦ Ψ ⟧Cᴿ (I₁.⟦ 𝒞p Ψ ⟧S ρ₁) ρ₂} {ρω : ΩC Ψ ρ₂}
         (E : EvC Ψ ρ₁ ρ₂ ρᵣ ρω)
          {R₁ R₂ R₃ : Set} (r₁ : R₁) (r₂ : R₂) (r₃ : R₃) → SSet₁
  EvS₃ : {Ψ Θ : Con} (T : Sub Ψ Θ) (v : TripV T) {ρ₁ : I₁.⟦ 𝒞C Ψ ⟧C} {ρ₂ : I₂.⟦ Ψ ⟧C} {ρᵣ : ⟦ Ψ ⟧Cᴿ (I₁.⟦ 𝒞p Ψ ⟧S ρ₁) ρ₂} {ρω : ΩC Ψ ρ₂}
         (E : EvC Ψ ρ₁ ρ₂ ρᵣ ρω)
         {R₁ R₂ R₃ : Set} {r₁ : R₁} {r₂ : R₂} {r₃ : R₃} → EvS₃H T v E r₁ r₂ r₃ → EvS₃T T v E r₁ r₂ r₃
  JNτT : {Ψ Θ : Con} (T : Sub Ψ Θ) (v : JTw T) {ρ₁ : I₁.⟦ 𝒞C Ψ ⟧C} {ρ₂ : I₂.⟦ Ψ ⟧C} {ρᵣ : ⟦ Ψ ⟧Cᴿ (I₁.⟦ 𝒞p Ψ ⟧S ρ₁) ρ₂} {ρω : ΩC Ψ ρ₂}
         (E : EvC Ψ ρ₁ ρ₂ ρᵣ ρω) → SSet₁
  JNτ : {Ψ Θ : Con} (T : Sub Ψ Θ) (v : JTw T) {ρ₁ : I₁.⟦ 𝒞C Ψ ⟧C} {ρ₂ : I₂.⟦ Ψ ⟧C} {ρᵣ : ⟦ Ψ ⟧Cᴿ (I₁.⟦ 𝒞p Ψ ⟧S ρ₁) ρ₂} {ρω : ΩC Ψ ρ₂}
         (E : EvC Ψ ρ₁ ρ₂ ρᵣ ρω) → JNτT T v E
  JNV : {Γ Δ : Con} {A : Ty Γ} {A' : Ty Δ} (σ : Sub Δ Γ) (eA : A' ≈ A [ σ ]T) {δ : I₁.⟦ 𝒞C Δ ⟧C} {y₀ : I₂.⟦ Δ ⟧C} {γᵣ : ⟦ Δ ⟧Cᴿ (I₁.⟦ 𝒞p Δ ⟧S δ) y₀} {ω : ΩC Δ y₀} (e : EvC Δ δ y₀ γᵣ ω)
         (a₁ : I₁.⟦ A' ⟧T (I₁.⟦ 𝒞p Δ ⟧S δ)) (a₁' : I₁.⟦ A ⟧T (I₁.⟦ 𝒞p Γ ⟧S (I₁.⟦ 𝒞S σ ⟧S δ))) (a₂ : I₂.⟦ A' ⟧T y₀) (a₂' : I₂.⟦ A ⟧T (I₂.⟦ σ ⟧S y₀))
         (aᵣ : ⟦ A' ⟧Tᴿ γᵣ a₁ a₂) (aᵣ' : ⟦ A ⟧Tᴿ (coeCᴿ H m φ y (symᶠ (hapS I₁.⟦ nat σ ⟧≈s δ)) (⟦ σ ⟧Sᴿ γᵣ)) a₁' a₂')
         (ǎ : ΩT A' ω a₂) (ǎ' : ΩT A (ΩS σ ω) a₂') (â : I₁.⟦ 𝒞T A' ⟧T (δ , a₁)) (â' : I₁.⟦ 𝒞T A ⟧T (I₁.⟦ 𝒞S σ ⟧S δ , a₁'))
       → a₁ ≅ᶠ a₁' → a₂ ≅ᶠ a₂' → aᵣ ≅ᶠ aᵣ' → ǎ ≅ᶠ ǎ' → â ≅ᶠ â' → EvT A' e aᵣ ǎ â ≡ᶠ EvT A (EvS σ e) aᵣ' ǎ' â'
  JNMT : {Θ : Con} {T : Ty Θ} {s t : Tm Θ T} (eq : s ≈t t) (w : JNw eq)
         {δ : I₁.⟦ 𝒞C (wΔ w) ⟧C} {y₀ : I₂.⟦ wΔ w ⟧C} {γᵣ : ⟦ wΔ w ⟧Cᴿ (I₁.⟦ 𝒞p (wΔ w) ⟧S δ) y₀} {ω : ΩC (wΔ w) y₀}
         (e : EvC (wΔ w) δ y₀ γᵣ ω) → SSet₁
  JNM : {Θ : Con} {T : Ty Θ} {s t : Tm Θ T} (eq : s ≈t t) (w : JNw eq)
         {δ : I₁.⟦ 𝒞C (wΔ w) ⟧C} {y₀ : I₂.⟦ wΔ w ⟧C} {γᵣ : ⟦ wΔ w ⟧Cᴿ (I₁.⟦ 𝒞p (wΔ w) ⟧S δ) y₀} {ω : ΩC (wΔ w) y₀}
         (e : EvC (wΔ w) δ y₀ γᵣ ω) → JNMT eq w e
  EvJN : {Γ : Con} {A : Ty Γ} {s t : Tm Γ A} (eq : s ≈t t) (w : JNw eq) {δ : I₁.⟦ 𝒞C Γ ⟧C} {γ₂ : I₂.⟦ Γ ⟧C}
         {γᵣ : ⟦ Γ ⟧Cᴿ (I₁.⟦ 𝒞p Γ ⟧S δ) γ₂} {ω : ΩC Γ γ₂} (e : EvC Γ δ γ₂ γᵣ ω) → FL s e ≅ᶠ FL t e

  EvS id e = e
  EvS {Δ} ε e = baseE Δ e
  EvS (σ ∘ τ) {δ} {γ₂} {γᵣ} {ω} e =
    coeᶠ (apᶠ (λ r → EvC _ _ _ r (ΩS σ (ΩS τ ω)))
              (ptEq H m φ y I₁.⟦ σ ⟧S (⟦ σ ⟧Sᴿ) (symᶠ (hapS I₁.⟦ nat τ ⟧≈s δ))
                    (symᶠ (hapS I₁.⟦ nat σ ⟧≈s (I₁.⟦ 𝒞S τ ⟧S δ)))
                    (symᶠ (hapS I₁.⟦ nat (σ ∘ τ) ⟧≈s δ)) (⟦ τ ⟧Sᴿ γᵣ)))
         (EvS σ (EvS τ e))
  EvS wk (e , _) = e
  EvS wko (e , _) = e
  EvS (σ , t) e = pairEvS σ t e (FL t e)
  EvS {Δ} {Γ ▷o} (σ ,o a) {δ} {γ₂} {γᵣ} {ω} e =
    coeᶠ (apᶠ (λ r → EvC _ _ _ r (ΩS σ ω)) (fstCoe H m φ y (symᶠ (hapS I₁.⟦ nat (σ ,o a) ⟧≈s δ)) (symᶠ (hapS I₁.⟦ nat σ ⟧≈s δ))
                                                   (⟦ σ ⟧Sᴿ γᵣ) (⟦ a ⟧oᴿ γᵣ)))
         (EvS σ e)
    , coeV (WO3≡ {H = H} (hapS (I₁.oL a (𝒞p Δ)) δ) (symᶠ (trᶠ (hapS (I₁.oL (𝒞y Γ) (𝒞S σ)) δ) (oEq H m φ y (yL σ) δ))) reflᶠ reflᶠ
                 (≅ᶠ-sym (≅ᶠ-tr (congE≅ (λ δ₁ γ₂₁ γᵣ₁ ω₁ e₁ → EvW {Γ} {δ₁} {γ₂₁} {γᵣ₁} {ω₁} e₁) reflᶠ reflᶠ
                                        (≡→≅ᶠ (symᶠ (fstCoe H m φ y (symᶠ (hapS I₁.⟦ nat (σ ,o a) ⟧≈s δ)) (symᶠ (hapS I₁.⟦ nat σ ⟧≈s δ))
                                                            (⟦ σ ⟧Sᴿ γᵣ) (⟦ a ⟧oᴿ γᵣ))))
                                        (hᶠ reflᶠ reflᶠ) (coe≅ᶠ _ (EvS σ e)))
                                (EvWS σ e)))
                 (≅ᶠ-sym (sndoᴿ≅ H m φ y (symᶠ (hapS I₁.⟦ nat (σ ,o a) ⟧≈s δ)) (⟦ σ ⟧Sᴿ γᵣ , ⟦ a ⟧oᴿ γᵣ)))
                 (≅ᶠ-sym (≅ᶠ-tr (coe≅ᶠ _ _) (substh≅ H m φ y (symˢ (yL σ)) reflˢ (𝒞w a) δ)))
                 (hᶠ reflᶠ reflᶠ))
           (EvO a e)
  EvS {Δ ▷ _} (_↑ {A = A} σ) {(δ , a₁) , â} {γ₂ , a₂} {γᵣ , aᵣ} {ω , ǎ} (e , eA) =
    pairEv A (⟦ σ ⟧Sᴿ γᵣ) aᵣ (symᶠ (hapS I₁.⟦ nat (_↑ {A = A} σ) ⟧≈s ((δ , a₁) , â)))
           (symᶠ (hapS I₁.⟦ nat σ ⟧≈s δ)) (hap I₁.⟦ []≈ {σ = wk {A = A [ σ ]T [ 𝒞p Δ ]T}} (N₀ σ {A = A}) ⟧≈ (δ , a₁))
           reflᶠ (hᶠ reflᶠ reflᶠ) (EvS σ e) eA
  EvS {Δ ▷o} {Γ ▷o} (σ ↑o) {(δ , o) , ô} {γ₂ , o₂} {γᵣ , p} {ω , ô₂} (e , q) =
    coeᶠ (apᶠ (λ r → EvC _ _ _ r (ΩS σ ω)) (fstCoe H m φ y (symᶠ (hapS I₁.⟦ nat (σ ↑o) ⟧≈s ((δ , o) , ô))) (symᶠ (hapS I₁.⟦ nat σ ⟧≈s δ))
                                                   (⟦ σ ⟧Sᴿ γᵣ) p))
         (EvS σ e)
    , coeV (WO3≡ {H = H} reflᶠ (symᶠ (trᶠ (hapS (I₁.oL (𝒞y Γ) (𝒞S σ)) δ) (oEq H m φ y (yL σ) δ))) reflᶠ reflᶠ
                 (≅ᶠ-sym (≅ᶠ-tr (congE≅ (λ δ₁ γ₂₁ γᵣ₁ ω₁ e₁ → EvW {Γ} {δ₁} {γ₂₁} {γᵣ₁} {ω₁} e₁) reflᶠ reflᶠ
                                        (≡→≅ᶠ (symᶠ (fstCoe H m φ y (symᶠ (hapS I₁.⟦ nat (σ ↑o) ⟧≈s ((δ , o) , ô))) (symᶠ (hapS I₁.⟦ nat σ ⟧≈s δ))
                                                            (⟦ σ ⟧Sᴿ γᵣ) p)))
                                        (hᶠ reflᶠ reflᶠ) (coe≅ᶠ _ (EvS σ e)))
                                (EvWS σ e)))
                 (≅ᶠ-sym (sndoᴿ≅ H m φ y (symᶠ (hapS I₁.⟦ nat (σ ↑o) ⟧≈s ((δ , o) , ô))) (⟦ σ ⟧Sᴿ γᵣ , p)))
                 (≅ᶠ-sym (≅ᶠ-tr (coe≅ᶠ _ _) (substh≅ H m φ y (apˢ (λ z → os (oso z)) (symˢ (yL σ))) reflˢ vh ((δ , o) , ô))))
                 (hᶠ reflᶠ reflᶠ))
           q
  EvS {Γ} (reflV {A = A} a) {δ} {γ₂} {γᵣ} {ω} e =
    pairEv (IdV A a) {δ' = (δ , I₁.⟦ a ⟧t (I₁.⟦ 𝒞p Γ ⟧S δ)) , I₁.⟦ 𝒞t a ⟧t δ} (γᵣ , ⟦ a ⟧tᴿ γᵣ) refl
           (symᶠ (hapS I₁.⟦ nat (reflV a) ⟧≈s δ)) reflᶠ reflᶠ (rvE H m φ y a δ) (coe≅ᶠ (rvC H m φ y a δ) (snd (rvPt H m φ y a δ))) (e , FL a e) (evRr a e)

  pairEvS {Δ} {A = A} σ t {δ} {γ₂} {γᵣ} e x =
    pairEv A (⟦ σ ⟧Sᴿ γᵣ) (⟦ t ⟧tᴿ γᵣ) (symᶠ (hapS I₁.⟦ nat (σ , t) ⟧≈s δ))
           (symᶠ (hapS I₁.⟦ nat σ ⟧≈s δ))
           (hap I₁.⟦ []≈ {σ = wk {A = A [ σ ]T [ 𝒞p Δ ]T}} (N₀ σ {A = A}) ⟧≈ (δ , I₁.⟦ t ⟧t (I₁.⟦ 𝒞p Δ ⟧S δ)))
           (coeIrr H m φ y _ (hap I₁.⟦ N₀ σ {A = A} ⟧≈ δ) (I₁.⟦ t ⟧t (I₁.⟦ 𝒞p Δ ⟧S δ))) (≅ᶠ-sym (coe≅ᶠ _ _)) (EvS σ e) x

  coeP ([]≈ {σ = σ} eq) t e = coeSubP eq σ t e
  coeP {Γ} ([∘] {A = A} {σ} {τ}) t {δ} {γ₂} {γᵣ} {ω} e =
    Ev≈∘ A σ τ e (cP₁ ([∘] {A = A} {σ} {τ}) t (I₁.⟦ 𝒞p Γ ⟧S δ)) (cP₂ ([∘] {A = A} {σ} {τ}) t γ₂)
         (cPᵣ ([∘] {A = A} {σ} {τ}) t γᵣ) (cPω ([∘] {A = A} {σ} {τ}) t ω) (cP̂ ([∘] {A = A} {σ} {τ}) t δ)
  coeP {Γ} eq t {δ} {γ₂} {γᵣ} {ω} e =
    Ev≈ eq e (cP₁ eq t (I₁.⟦ 𝒞p Γ ⟧S δ)) (cP₂ eq t γ₂) (cPᵣ eq t γᵣ) (cPω eq t ω) (cP̂ eq t δ)

  coeSubP {Γ} {Δ} {A} {B} eq σ t {δ} {γ₂} {γᵣ} {ω} e =
    Ev≈ eq (EvS σ e)
        (≅ᶠ-tr (coe≅ᶠ (subE H m φ y σ A δ a₁) a₁)
               (≅ᶠ-tr (≅ᶠ-sym (coe≅ᶠ (hap I₁.⟦ []≈ {σ = σ} eq ⟧≈ (I₁.⟦ 𝒞p Δ ⟧S δ)) a₁))
                      (≅ᶠ-sym (coe≅ᶠ (subE H m φ y σ B δ b₁) b₁))))
        (≅ᶠ-sym (coe≅ᶠ (hap I₂.⟦ []≈ {σ = σ} eq ⟧≈ γ₂) (I₂.⟦ t ⟧t γ₂)))
        (≅ᶠ-tr (≅ᶠ-sym (trRel≅ H m φ y A W (subE H m φ y σ A δ a₁) (⟦ t ⟧tᴿ γᵣ)))
               (≅ᶠ-tr (≅ᶠ-sym (coe≅ᶠ (hap5 ⟦ []≈ {σ = σ} eq ⟧≈ᴿ (I₁.⟦ 𝒞p Δ ⟧S δ) γ₂ γᵣ a₁ (I₂.⟦ t ⟧t γ₂)) (⟦ t ⟧tᴿ γᵣ)))
                      (trRel≅ H m φ y B W (subE H m φ y σ B δ b₁) _)))
        (cPω ([]≈ {σ = σ} eq) t ω)
        (≅ᶠ-sym (EvG.coeG-β H m ([]≈ {σ = σ} eq) t (𝒞p Δ) (𝒞T (A [ σ ]T)) (𝒞T (B [ σ ]T)) (𝒞≈ ([]≈ {σ = σ} eq)) (𝒞t t) δ))
    where
      a₁ = I₁.⟦ t ⟧t (I₁.⟦ 𝒞p Δ ⟧S δ)
      b₁ = coeᶠ (hap I₁.⟦ []≈ {σ = σ} eq ⟧≈ (I₁.⟦ 𝒞p Δ ⟧S δ)) a₁
      W : I₁.⟦ σ ⟧S (I₁.⟦ 𝒞p Δ ⟧S δ) ≡ᶠ I₁.⟦ 𝒞p Γ ⟧S (I₁.⟦ 𝒞S σ ⟧S δ)
      W = symᶠ (hapS I₁.⟦ nat σ ⟧≈s δ)

  evJ {Γ} {A} a {δ₀} {y₀} {γᵣ₀} {ω₀} e₀ {z₁} {z₂} {zᵣ} {ž} {ẑ} eZ q₁ q₂ qᵣ q̌ q̂' eQ =
    (e₀ , eZ) , coeᶠ (apᶠ (λ w → POE (⟦ A ⟧Tᴿ γᵣ₀) (ΩT A ω₀) (λ z → I₁.⟦ 𝒞T A ⟧T (δ₀ , z)) (λ a₁ a₂ aᵣ ǎ â → EvT A e₀ aᵣ ǎ â)
                                     q₁ q₂ qᵣ q̌ w (FL a e₀) eZ)
                          (symᶠ (coeSymK (EvG.IdVT-β H m (𝒞T A) (a [ 𝒞p Γ ]t) (𝒞t a) δ₀ z₁ ẑ q₁) q̂'))) eQ

  FLJM {Γ} {A} {a} C {D} eD d {δ₀} {y₀} {γᵣ₀} {ω₀} e₀ z₁ z₂ zᵣ ž ẑ eZ q₁ q₂ qᵣ q̌ q̂' eQ =
    EvT C {((((δ₀ , z₁) , ẑ) , q₁) , coeᶠ (symᶠ (EvG.IdVT-β H m (𝒞T A) (a [ 𝒞p Γ ]t) (𝒞t a) δ₀ z₁ ẑ q₁)) q̂')}
      {(y₀ , z₂) , q₂} {(γᵣ₀ , zᵣ) , qᵣ} {(ω₀ , ž) , q̌}
      (evJ a e₀ eZ q₁ q₂ qᵣ q̌ q̂' eQ) (⟦ Jc C eD d ⟧tᴿ ((γᵣ₀ , zᵣ) , qᵣ)) (Ωt (Jc C eD d) {(y₀ , z₂) , q₂} ((ω₀ , ž) , q̌))
      (I₁.⟦ 𝒞t (Jc C eD d) ⟧t ((((δ₀ , z₁) , ẑ) , q₁) , coeᶠ (symᶠ (EvG.IdVT-β H m (𝒞T A) (a [ 𝒞p Γ ]t) (𝒞t a) δ₀ z₁ ẑ q₁)) q̂'))

  JcT _ (jcV {Γ} {A} {a} {C} {D} eD d) {(((δ₀ , z₁) , ẑ) , q₁) , q̂} {(y₀ , z₂) , q₂} {(γᵣ₀ , zᵣ) , qᵣ} {(ω₀ , ž) , q̌} ((e₀ , eZ) , eQ) =
    FLJM C eD d e₀ z₁ z₂ zᵣ ž ẑ eZ q₁ q₂ qᵣ q̌ (coeᶠ (EvG.IdVT-β H m (𝒞T A) (a [ 𝒞p Γ ]t) (𝒞t a) δ₀ z₁ ẑ q₁) q̂) eQ

  JNHyps _ (jcV {Δ} {A'} {a'} {C'} {D'} eD' d') {(((δL , z₁L) , ẑL) , q₁L) , q̂L} {(yL , z₂L) , q₂L} {(γL , zᵣL) , qᵣL} {(ωL , žL) , q̌L} ((eL , eZL) , eQL)
         _ (jcV {Γ} {A} {a} {C} {D} eD d) {(((δR , z₁R) , ẑR) , q₁R) , q̂R} {(yR , z₂R) , q₂R} {(γR , zᵣR) , qᵣR} {(ωR , žR) , q̌R} ((eR , eZR) , eQR)
         {δ''} {y''} {γ''} {ω''} e'' =
    (δR ≅ᶠ δ'') ×₁
    (yR ≅ᶠ y'') ×₁
    (γR ≅ᶠ γ'') ×₁
    (ωR ≅ᶠ ω'') ×₁
    (eR ≅ᶠ e'') ×₁
    (I₁.⟦ A' ⟧T (I₁.⟦ 𝒞p Δ ⟧S δL) ≡ᶠ I₁.⟦ A ⟧T (I₁.⟦ 𝒞p Γ ⟧S δ'')) ×₁
    (I₂.⟦ A' ⟧T yL ≡ᶠ I₂.⟦ A ⟧T y'') ×₁
    ((a₁ : I₁.⟦ A' ⟧T (I₁.⟦ 𝒞p Δ ⟧S δL)) (a₁' : I₁.⟦ A ⟧T (I₁.⟦ 𝒞p Γ ⟧S δ'')) (a₂ : I₂.⟦ A' ⟧T yL) (a₂' : I₂.⟦ A ⟧T y'')
       → a₁ ≅ᶠ a₁' → a₂ ≅ᶠ a₂' → ⟦ A' ⟧Tᴿ γL a₁ a₂ ≡ᶠ ⟦ A ⟧Tᴿ γ'' a₁' a₂') ×₁
    ((a₂ : I₂.⟦ A' ⟧T yL) (a₂' : I₂.⟦ A ⟧T y'') → a₂ ≅ᶠ a₂' → ΩT A' ωL a₂ ≡ᶠ ΩT A ω'' a₂') ×₁
    ((a₁ : I₁.⟦ A' ⟧T (I₁.⟦ 𝒞p Δ ⟧S δL)) (a₁' : I₁.⟦ A ⟧T (I₁.⟦ 𝒞p Γ ⟧S δ'')) → a₁ ≅ᶠ a₁'
       → I₁.⟦ 𝒞T A' ⟧T (δL , a₁) ≡ᶠ I₁.⟦ 𝒞T A ⟧T (δ'' , a₁')) ×₁
    ((a₁ : I₁.⟦ A' ⟧T (I₁.⟦ 𝒞p Δ ⟧S δL)) (a₁' : I₁.⟦ A ⟧T (I₁.⟦ 𝒞p Γ ⟧S δ'')) (a₂ : I₂.⟦ A' ⟧T yL) (a₂' : I₂.⟦ A ⟧T y'')
       (aᵣ : ⟦ A' ⟧Tᴿ γL a₁ a₂) (aᵣ' : ⟦ A ⟧Tᴿ γ'' a₁' a₂') (ǎ : ΩT A' ωL a₂) (ǎ' : ΩT A ω'' a₂')
       (â : I₁.⟦ 𝒞T A' ⟧T (δL , a₁)) (â' : I₁.⟦ 𝒞T A ⟧T (δ'' , a₁'))
     → a₁ ≅ᶠ a₁' → a₂ ≅ᶠ a₂' → aᵣ ≅ᶠ aᵣ' → ǎ ≅ᶠ ǎ' → â ≅ᶠ â' → EvT A' eL aᵣ ǎ â ≡ᶠ EvT A e'' aᵣ' ǎ' â') ×₁
    (I₁.⟦ a' ⟧t (I₁.⟦ 𝒞p Δ ⟧S δL) ≅ᶠ I₁.⟦ a ⟧t (I₁.⟦ 𝒞p Γ ⟧S δ'')) ×₁
    (I₂.⟦ a' ⟧t yL ≅ᶠ I₂.⟦ a ⟧t y'') ×₁
    (⟦ a' ⟧tᴿ γL ≅ᶠ ⟦ a ⟧tᴿ γ'') ×₁
    (Ωt a' ωL ≅ᶠ Ωt a ω'') ×₁
    (I₁.⟦ 𝒞t a' ⟧t δL ≅ᶠ I₁.⟦ 𝒞t a ⟧t δ'') ×₁
    (FL a' eL ≅ᶠ FL a e'') ×₁
    ((z₁ : I₁.⟦ A' ⟧T (I₁.⟦ 𝒞p Δ ⟧S δL)) (z₁' : I₁.⟦ A ⟧T (I₁.⟦ 𝒞p Γ ⟧S δ'')) (z₂ : I₂.⟦ A' ⟧T yL) (z₂' : I₂.⟦ A ⟧T y'')
       (zᵣ : ⟦ A' ⟧Tᴿ γL z₁ z₂) (zᵣ' : ⟦ A ⟧Tᴿ γ'' z₁' z₂') (ž : ΩT A' ωL z₂) (ž' : ΩT A ω'' z₂')
       (ẑ : I₁.⟦ 𝒞T A' ⟧T (δL , z₁)) (ẑ' : I₁.⟦ 𝒞T A ⟧T (δ'' , z₁'))
       (eZ : EvT A' eL zᵣ ž ẑ) (eZ' : EvT A e'' zᵣ' ž' ẑ')
       (q₁ : I₁.⟦ a' ⟧t (I₁.⟦ 𝒞p Δ ⟧S δL) ≡ z₁) (q₁' : I₁.⟦ a ⟧t (I₁.⟦ 𝒞p Γ ⟧S δ'') ≡ z₁')
       (q₂ : I₂.⟦ a' ⟧t yL ≡ z₂) (q₂' : I₂.⟦ a ⟧t y'' ≡ z₂')
       (qᵣ : PathOver2 (⟦ A' ⟧Tᴿ γL) q₁ q₂ (⟦ a' ⟧tᴿ γL) zᵣ) (qᵣ' : PathOver2 (⟦ A ⟧Tᴿ γ'') q₁' q₂' (⟦ a ⟧tᴿ γ'') zᵣ')
       (q̌ : PO (ΩT A' ωL) q₂ (Ωt a' ωL) ž) (q̌' : PO (ΩT A ω'') q₂' (Ωt a ω'') ž')
       (q̂ : I₁.⟦ 𝒞t a' ⟧t δL ≡ trJ (λ z → I₁.⟦ 𝒞T A' ⟧T (δL , z)) (symJ q₁) ẑ)
       (q̂' : I₁.⟦ 𝒞t a ⟧t δ'' ≡ trJ (λ z → I₁.⟦ 𝒞T A ⟧T (δ'' , z)) (symJ q₁') ẑ')
       (eQ : POE (⟦ A' ⟧Tᴿ γL) (ΩT A' ωL) (λ z → I₁.⟦ 𝒞T A' ⟧T (δL , z)) (λ a₁ a₂ aᵣ ǎ â → EvT A' eL aᵣ ǎ â) q₁ q₂ qᵣ q̌ q̂ (FL a' eL) eZ)
       (eQ' : POE (⟦ A ⟧Tᴿ γ'') (ΩT A ω'') (λ z → I₁.⟦ 𝒞T A ⟧T (δ'' , z)) (λ a₁ a₂ aᵣ ǎ â → EvT A e'' aᵣ ǎ â) q₁' q₂' qᵣ' q̌' q̂' (FL a e'') eZ')
     → z₁ ≅ᶠ z₁' → z₂ ≅ᶠ z₂' → zᵣ ≅ᶠ zᵣ' → ž ≅ᶠ ž' → ẑ ≅ᶠ ẑ' → eZ ≅ᶠ eZ' → q₁ ≅ᶠ q₁' → q₂ ≅ᶠ q₂' → qᵣ ≅ᶠ qᵣ'
     → q̌ ≅ᶠ q̌' → q̂ ≅ᶠ q̂' → eQ ≅ᶠ eQ'
     → FLJM C' eD' d' eL z₁ z₂ zᵣ ž ẑ eZ q₁ q₂ qᵣ q̌ q̂ eQ ≡ᶠ FLJM C eD d e'' z₁' z₂' zᵣ' ž' ẑ' eZ' q₁' q₂' qᵣ' q̌' q̂' eQ') ×₁
    (FL d' eL ≅ᶠ FL d e'') ×₁
    (z₁L ≅ᶠ z₁R) ×₁
    (z₂L ≅ᶠ z₂R) ×₁
    (zᵣL ≅ᶠ zᵣR) ×₁
    (žL ≅ᶠ žR) ×₁
    (ẑL ≅ᶠ ẑR) ×₁
    (eZL ≅ᶠ eZR) ×₁
    (q₁L ≅ᶠ q₁R) ×₁
    (q₂L ≅ᶠ q₂R) ×₁
    (qᵣL ≅ᶠ qᵣR) ×₁
    (q̌L ≅ᶠ q̌R) ×₁
    (q̂L ≅ᶠ q̂R) ×₁
    (eQL ≅ᶠ eQR)

  FLBT _ (jcV {Γ} {A} {a} {C} {D} eD d) {δ₀} {y₀} {γᵣ₀} {ω₀} e₀ =
    EvT C (EvS (reflV a) e₀)
        (trRel H m φ y C (symᶠ (hapS I₁.⟦ nat (reflV a) ⟧≈s δ₀)) (subE H m φ y (reflV a) C δ₀ (I₁.⟦ coe eD d ⟧t (I₁.⟦ 𝒞p Γ ⟧S δ₀))) (⟦ coe eD d ⟧tᴿ γᵣ₀))
        (Ωt (coe eD d) ω₀) (I₁.⟦ 𝒞t (coe eD d) ⟧t δ₀)

  evRT _ (jcV {Γ} {A} {a} {C} {D} eD d) {δ₀} {y₀} {γᵣ₀} {ω₀} e₀ = EvS (reflV a) e₀ ≅ᶠ evJ a e₀ (FL a e₀) refl refl refl refl refl refl

  FL (vz {A = A}) {(δ , a₁) , â} {γ₂ , a₂} {γᵣ , aᵣ} {ω , ǎ} (e , eA) =
    EvTrG (λ z zᵣ ẑ → EvT A e {z} zᵣ ǎ ẑ) (symᶠ (coeIrr H m φ y (subE H m φ y wk A ((δ , a₁) , â) a₁) reflᶠ a₁))
          (trRel≅ H m φ y A (symᶠ (hapS I₁.⟦ nat (wk {A = A}) ⟧≈s ((δ , a₁) , â))) (subE H m φ y wk A ((δ , a₁) , â) a₁) aᵣ) (≅ᶠ-sym (vẑ≅ H m φ y A δ a₁ â)) eA
  FL (_[_]t {A = A} t σ) {δ} {γ₂} {γᵣ} {ω} e =
    EvTrG (λ z zᵣ ẑ → EvT A (EvS σ e) {z} zᵣ (Ωt t (ΩS σ ω)) ẑ) (natT₁ H m φ y t (symᶠ (hapS I₁.⟦ nat σ ⟧≈s δ)) (subE H m φ y σ A δ (I₁.⟦ t [ σ ]t ⟧t (I₁.⟦ 𝒞p _ ⟧S δ))))
          (natTᴿ H m φ y t (symᶠ (hapS I₁.⟦ nat σ ⟧≈s δ)) (subE H m φ y σ A δ (I₁.⟦ t [ σ ]t ⟧t (I₁.⟦ 𝒞p _ ⟧S δ))) (⟦ σ ⟧Sᴿ γᵣ))
          (≅ᶠ-sym (subT̂ H m φ y t σ δ reflᶠ)) (FL t (EvS σ e))
  FL (lam {B = B} t) {δ} {γ₂} {γᵣ} {ω} e = λ a₁ a₂ aᵣ ǎ â eA →
    EvTrG (λ z zᵣ ẑ → EvT B {(δ , a₁) , â} {γ₂ , a₂} {γᵣ , aᵣ} {ω , ǎ} (e , eA) {z} zᵣ (Ωt t {γ₂ , a₂} (ω , ǎ)) ẑ)
          reflᶠ (hᶠ reflᶠ reflᶠ) (≅ᶠ-sym (lamApp H m φ y t δ a₁ â)) (FL t (e , eA))
  FL {Γ ▷ A} (unlam {B = B} t) {(δ , a₁) , â} {γ₂ , a₂} {γᵣ , aᵣ} {ω , ǎ} (e , eA) =
    EvTrG (λ z zᵣ ẑ → EvT B {(δ , a₁) , â} {γ₂ , a₂} {γᵣ , aᵣ} {ω , ǎ} (e , eA) {z} zᵣ (Ωt t ω a₂ ǎ) ẑ) reflᶠ (hᶠ reflᶠ reflᶠ)
          (≅ᶠ-sym (EvG.unlamG-β H m t (𝒞p Γ) (𝒞T A) (𝒞T B) (𝒞t t) δ a₁ â)) (FL t e a₁ a₂ aᵣ ǎ â eA)
  FL (lamo {B = B} t) {δ} {γ₂} {γᵣ} {ω} e = λ o₁ o₂ p ô₁ ô₂ q →
    EvTrG (λ z zᵣ ẑ → EvT B {(δ , o₁) , ô₁} {γ₂ , o₂} {γᵣ , p} {ω , ô₂} (e , q) {z} zᵣ (Ωt t {γ₂ , o₂} (ω , ô₂)) ẑ)
          reflᶠ (hᶠ reflᶠ reflᶠ) (≅ᶠ-sym (lamoApp H m φ y t δ o₁ ô₁)) (FL t (e , q))
  FL {Γ ▷o} (unlamo {B = B} t) {(δ , o) , ô} {γ₂ , o₂} {γᵣ , p} {ω , ô₂} (e , q) =
    EvTrG (λ z zᵣ ẑ → EvT B {(δ , o) , ô} {γ₂ , o₂} {γᵣ , p} {ω , ô₂} (e , q) {z} zᵣ (Ωt t ω o₂ ô₂) ẑ) reflᶠ (hᶠ reflᶠ reflᶠ)
          (≅ᶠ-sym (EvG.unlamoG-β H m t (𝒞p Γ) (𝒞y Γ) (𝒞T B) (𝒞t t) δ o ô)) (FL t e o o₂ p ô ô₂ q)
  FL {Γ} (rfl {A = A} a) {δ} e =
    POERefl _ _ _ _ (coe≅→≡ (Ev.IdT-β H m (𝒞T A) (a [ 𝒞p Γ ]t) (a [ 𝒞p Γ ]t) (𝒞t a) (𝒞t a) δ refl)
                            (EvG.rflG-β H m a (𝒞p Γ) (𝒞T A) (𝒞t a) δ)) (FL a e)
  FL (Jc {Γ} {A} {a} C {D} eD d) {(((δ₀ , z₁) , ẑ) , q₁) , q̂} {(y₀ , z₂) , q₂} {(γᵣ₀ , zᵣ) , qᵣ} {(ω₀ , ž) , q̌} ((e₀ , eZ) , eQ) =
    coeV (EvT≅ C (apᶠ (λ w → (((δ₀ , z₁) , ẑ) , q₁) , w) (coeKSym Pq q̂)) reflᶠ (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ)
               (Σ≅ (e₀ , eZ) (funextᶠ λ e → apᶠ (λ w → EvT (IdV A a) e qᵣ q̌ w) (coeKSym Pq q̂))
                   (coe≅ᶠ (apᶠ (λ w → POE (⟦ A ⟧Tᴿ γᵣ₀) (ΩT A ω₀) (λ z → I₁.⟦ 𝒞T A ⟧T (δ₀ , z)) (λ a₁ a₂ aᵣ ǎ â → EvT A e₀ aᵣ ǎ â)
                                          q₁ q₂ qᵣ q̌ w (FL a e₀) eZ)
                               (symᶠ (coeSymK Pq (coeᶠ Pq q̂)))) eQ))
               (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ)
               (apd≅ (λ w → I₁.⟦ 𝒞t (Jc C eD d) ⟧t ((((δ₀ , z₁) , ẑ) , q₁) , w)) (coeKSym Pq q̂)))
         (FLJ C eD d e₀ (EvS (reflV a) e₀)
              (FLB (Jc C eD d) (jcV eD d) e₀) (evR≅ (Jc C eD d) (jcV eD d) e₀)
              eZ q₁ q₂ qᵣ q̌ (coeᶠ Pq q̂) eQ)
    where
      Pq = EvG.IdVT-β H m (𝒞T A) (a [ 𝒞p Γ ]t) (𝒞t a) δ₀ z₁ ẑ q₁
  FL (coe eq t) e = coeV (coeP eq t e) (FL t e)
  FL {Γ} (_·_ {a = a} {b} {c} s t) {δ} {γ₂} {γᵣ} {ω} e =
    mLemmaΩ H m φ y (hapS (I₁.oL a (𝒞p Γ)) δ) (hapS (I₁.oL b (𝒞p Γ)) δ) (hapS (I₁.oL c (𝒞p Γ)) δ) _ _ _ _ _ _ _ _ _ _
            (Ev.compT-β H m s t (𝒞p Γ) (𝒞y Γ) (𝒞b Γ) (𝒞w a) (𝒞w b) (𝒞w c) (𝒞t s) (𝒞t t) δ)
            (⟦ a ⟧oᴿ γᵣ) (⟦ b ⟧oᴿ γᵣ) (⟦ c ⟧oᴿ γᵣ) (⟦ s ⟧tᴿ γᵣ) (⟦ t ⟧tᴿ γᵣ) (fst (baseE Γ e))
            (EvW e) (Ωo a ω) (Ωo b ω) (Ωo c ω) (EvO a e) (EvO b e) (EvO c e) (Ωt s ω) (Ωt t ω) (FL s e) (FL t e)

  FLvz≅ {Γ} {A} {ρ₁} {ρ₂} {ρᵣ} {ρω} E =
    EvTrG≅ (λ z zᵣ ẑ → EvT A (fst E) {z} zᵣ (snd ρω) ẑ)
           (symᶠ (coeIrr H m φ y (subE H m φ y wk A ρ₁ (snd (fst ρ₁))) reflᶠ (snd (fst ρ₁))))
           (trRel≅ H m φ y A (symᶠ (hapS I₁.⟦ nat (wk {A = A}) ⟧≈s ρ₁)) (subE H m φ y wk A ρ₁ (snd (fst ρ₁))) (snd ρᵣ))
           (≅ᶠ-sym (vẑ≅ H m φ y A (fst (fst ρ₁)) (snd (fst ρ₁)) (snd ρ₁))) (snd E)

  FLB _ (jcV {Γ} {A} {a} {C} {D} eD d) {δ₀} {y₀} {γᵣ₀} {ω₀} e₀ =
    coeV {X = EvT D e₀ (⟦ d ⟧tᴿ γᵣ₀) (Ωt d ω₀) (I₁.⟦ 𝒞t d ⟧t δ₀)}
         {Y = EvT C (EvS (reflV a) e₀)
                  (trRel H m φ y C (symᶠ (hapS I₁.⟦ nat (reflV a) ⟧≈s δ₀))
                         (subE H m φ y (reflV a) C δ₀ (I₁.⟦ coe eD d ⟧t (I₁.⟦ 𝒞p Γ ⟧S δ₀))) (⟦ coe eD d ⟧tᴿ γᵣ₀))
                  (Ωt (coe eD d) ω₀) (I₁.⟦ 𝒞t (coe eD d) ⟧t δ₀)}
         (coeP eD d e₀) (FL d e₀)

  Ev≈t refl≈t e = hᶠ reflᶠ reflᶠ
  Ev≈t (sym≈t eq) e = ≅ᶠ-sym (Ev≈t eq e)
  Ev≈t (tr≈t eq eq') e = ≅ᶠ-tr (Ev≈t eq e) (Ev≈t eq' e)
  Ev≈t (coe-irr eq eq' {t}) e = ≅ᶠ-tr (FLcoe≅ eq t e) (≅ᶠ-sym (FLcoe≅ eq' t e))
  Ev≈t (coe-refl {t = t}) e = FLcoe≅ refl≈ t e
  Ev≈t (coe-coe {e = eq} {eq'} {t}) x =
    ≅ᶠ-tr (FLcoe≅ eq' (coe eq t) x) (≅ᶠ-tr (FLcoe≅ eq t x) (≅ᶠ-sym (FLcoe≅ (tr≈ eq eq') t x)))
  Ev≈t (coeC {e = eq} {t} {t'} p) x = ≅ᶠ-tr (FLcoe≅ eq t x) (≅ᶠ-tr (Ev≈t p x) (≅ᶠ-sym (FLcoe≅ eq t' x)))
  Ev≈t ([]tC {t = t} {t'} {σ} p) x = ≅ᶠ-tr (FL[]≅ t σ x) (≅ᶠ-tr (Ev≈t p (EvS σ x)) (≅ᶠ-sym (FL[]≅ t' σ x)))
  Ev≈t ([≈s]t {A = A} {t} {σ} {τ} eq) {δ} {γ₂} {γᵣ} {ω} x =
    ≅ᶠ-tr (FL[]≅ t σ x)
          (≅ᶠ-tr (congE≅ (λ δ₁ γ₂₁ γᵣ₁ ω₁ e₁ → FL t {δ₁} {γ₂₁} {γᵣ₁} {ω₁} e₁) (hapS I₁.⟦ 𝒞≈s eq ⟧≈s δ) (hapS I₂.⟦ eq ⟧≈s γ₂)
                         (ptR H m φ y eq γᵣ) (ptΩ H m φ y eq ω) (Ev≈s eq x))
                 (≅ᶠ-sym (≅ᶠ-tr (FLcoe≅ ([≈s] {A = A} (sym≈s eq)) (t [ τ ]t) x) (FL[]≅ t τ x))))
  Ev≈t ([id]t {A = A} {t}) x = ≅ᶠ-tr (FL[]≅ t id x) (≅ᶠ-sym (FLcoe≅ (sym≈ ([id] {A = A})) t x))
  Ev≈t ([∘]t {A = A} {t} {σ} {τ}) {δ} {γ₂} {γᵣ} x =
    ≅ᶠ-tr (FL[]≅ (t [ σ ]t) τ x)
          (≅ᶠ-tr (FL[]≅ t σ (EvS τ x))
                 (≅ᶠ-sym (≅ᶠ-tr (FLcoe≅ (sym≈ ([∘] {A = A} {σ} {τ})) (t [ σ ∘ τ ]t) x)
                                (≅ᶠ-tr (FL[]≅ t (σ ∘ τ) x)
                                       (congE≅ (λ δ₁ γ₂₁ γᵣ₁ ω₁ e₁ → FL t {δ₁} {γ₂₁} {γᵣ₁} {ω₁} e₁) reflᶠ reflᶠ
                                               (≅ᶠ-sym (≡→≅ᶠ (ptS H m φ y σ τ δ γᵣ))) (hᶠ reflᶠ reflᶠ) (EvS∘≅ σ τ x))))))
  Ev≈t (vz[,] {Γ} {Δ} {A} {σ} {t}) x =
    ≅ᶠ-tr (FL[]≅ (vz {Γ} {A}) (σ , t) x)
          (≅ᶠ-tr (FLvz≅ (EvS (σ , t) x))
                 (≅ᶠ-tr (pairEvSSnd≅ σ t x (FL t x))
                        (≅ᶠ-sym (FLcoe≅ (sym≈ (tr≈ ([∘] {A = A} {wk {A = A}} {σ , t}) ([≈s] {A = A} (wk∘, {A = A} {σ} {t})))) t x))))
  Ev≈t (coe[] {e = eq} {t} {σ}) x =
    ≅ᶠ-tr (FL[]≅ (coe eq t) σ x)
          (≅ᶠ-tr (FLcoe≅ eq t (EvS σ x))
                 (≅ᶠ-sym (≅ᶠ-tr (FLcoe≅ ([]≈ {σ = σ} eq) (t [ σ ]t) x) (FL[]≅ t σ x))))
  Ev≈t (unlam-lam {t = t}) {(δ , a₁) , â} {γ₂ , a₂} {γᵣ , aᵣ} {ω , ǎ} (e , eA) =
    ≅ᶠ-tr (EvTrG≅ _ _ _ _ (FL (lam t) e a₁ a₂ aᵣ ǎ â eA))
          (EvTrG≅ _ _ _ _ (FL t {(δ , a₁) , â} {γ₂ , a₂} {γᵣ , aᵣ} {ω , ǎ} (e , eA)))
  Ev≈t (lam-unlam {t = t}) {δ} {γ₂} {γᵣ} {ω} e =
    funext≅ᶠ λ a₁ → funext≅ᶠ λ a₂ → funext≅ᶠ λ aᵣ → funext≅ᶠ λ ǎ → funext≅ᶠ λ â → funext≅ᶠ λ eA →
      ≅ᶠ-tr (EvTrG≅ _ _ _ _ (FL (unlam t) {(δ , a₁) , â} {γ₂ , a₂} {γᵣ , aᵣ} {ω , ǎ} (e , eA)))
            (EvTrG≅ _ _ _ _ (FL t e a₁ a₂ aᵣ ǎ â eA))
  Ev≈t (unlamo-lamo {t = t}) {(δ , o) , ô} {γ₂ , o₂} {γᵣ , q} {ω , ô₂} (e , qq) =
    ≅ᶠ-tr (EvTrG≅ _ _ _ _ (FL (lamo t) e o o₂ q ô ô₂ qq))
          (EvTrG≅ _ _ _ _ (FL t {(δ , o) , ô} {γ₂ , o₂} {γᵣ , q} {ω , ô₂} (e , qq)))
  Ev≈t (lamo-unlamo {t = t}) {δ} {γ₂} {γᵣ} {ω} e =
    funext≅ᶠ λ o₁ → funext≅ᶠ λ o₂ → funext≅ᶠ λ q → funext≅ᶠ λ ô₁ → funext≅ᶠ λ ô₂ → funext≅ᶠ λ qq →
      ≅ᶠ-tr (EvTrG≅ _ _ _ _ (FL (unlamo t) {(δ , o₁) , ô₁} {γ₂ , o₂} {γᵣ , q} {ω , ô₂} (e , qq)))
            (EvTrG≅ _ _ _ _ (FL t e o₁ o₂ q ô₁ ô₂ qq))
  Ev≈t (lamC {t = t} {t'} p) {δ} {γ₂} {γᵣ} {ω} e =
    funext≅ᶠ λ a₁ → funext≅ᶠ λ a₂ → funext≅ᶠ λ aᵣ → funext≅ᶠ λ ǎ → funext≅ᶠ λ â → funext≅ᶠ λ eA →
      ≅ᶠ-tr (EvTrG≅ _ _ _ _ (FL t {(δ , a₁) , â} {γ₂ , a₂} {γᵣ , aᵣ} {ω , ǎ} (e , eA)))
            (≅ᶠ-tr (Ev≈t p {(δ , a₁) , â} {γ₂ , a₂} {γᵣ , aᵣ} {ω , ǎ} (e , eA))
                   (≅ᶠ-sym (EvTrG≅ _ _ _ _ (FL t' {(δ , a₁) , â} {γ₂ , a₂} {γᵣ , aᵣ} {ω , ǎ} (e , eA)))))
  Ev≈t (lamoC {t = t} {t'} p) {δ} {γ₂} {γᵣ} {ω} e =
    funext≅ᶠ λ o₁ → funext≅ᶠ λ o₂ → funext≅ᶠ λ q → funext≅ᶠ λ ô₁ → funext≅ᶠ λ ô₂ → funext≅ᶠ λ qq →
      ≅ᶠ-tr (EvTrG≅ _ _ _ _ (FL t {(δ , o₁) , ô₁} {γ₂ , o₂} {γᵣ , q} {ω , ô₂} (e , qq)))
            (≅ᶠ-tr (Ev≈t p {(δ , o₁) , ô₁} {γ₂ , o₂} {γᵣ , q} {ω , ô₂} (e , qq))
                   (≅ᶠ-sym (EvTrG≅ _ _ _ _ (FL t' {(δ , o₁) , ô₁} {γ₂ , o₂} {γᵣ , q} {ω , ô₂} (e , qq)))))
  Ev≈t (unlamC {Γ} {A} {B} {t} {t'} p) {(δ , a₁) , â} {γ₂ , a₂} {γᵣ , aᵣ} {ω , ǎ} (e , eA) =
    ≅ᶠ-tr (EvTrG≅ _ _ _ _ (FL t e a₁ a₂ aᵣ ǎ â eA))
          (≅ᶠ-tr (cong6≅ (λ (f₁ : I₁.⟦ Π A B ⟧T (I₁.⟦ 𝒞p Γ ⟧S δ)) (f₂ : I₂.⟦ Π A B ⟧T γ₂) (fᵣ : ⟦ Π A B ⟧Tᴿ γᵣ f₁ f₂)
                                  (f̌ : ΩT (Π A B) ω f₂) (f̂ : I₁.⟦ 𝒞T (Π A B) ⟧T (δ , f₁)) (F : EvT (Π A B) e {f₁} {f₂} fᵣ f̌ f̂)
                                → F a₁ a₂ aᵣ ǎ â eA)
                         (tv₁ H m φ y p (I₁.⟦ 𝒞p Γ ⟧S δ)) (tv₂ H m φ y p γ₂) (tvᴿ H m φ y p γᵣ) (tvΩ H m φ y p ω) (tv̂ H m φ y p δ) (Ev≈t p e))
                 (≅ᶠ-sym (EvTrG≅ _ _ _ _ (FL t' e a₁ a₂ aᵣ ǎ â eA))))
  Ev≈t (unlamoC {Γ} {B} {t} {t'} p) {(δ , o) , ô} {γ₂ , o₂} {γᵣ , q} {ω , ô₂} (e , qq) =
    ≅ᶠ-tr (EvTrG≅ _ _ _ _ (FL t e o o₂ q ô ô₂ qq))
          (≅ᶠ-tr (cong6≅ (λ (f₁ : I₁.⟦ Πo B ⟧T (I₁.⟦ 𝒞p Γ ⟧S δ)) (f₂ : I₂.⟦ Πo B ⟧T γ₂) (fᵣ : ⟦ Πo B ⟧Tᴿ γᵣ f₁ f₂)
                                  (f̌ : ΩT (Πo B) ω f₂) (f̂ : I₁.⟦ 𝒞T (Πo B) ⟧T (δ , f₁)) (F : EvT (Πo B) e {f₁} {f₂} fᵣ f̌ f̂)
                                → F o o₂ q ô ô₂ qq)
                         (tv₁ H m φ y p (I₁.⟦ 𝒞p Γ ⟧S δ)) (tv₂ H m φ y p γ₂) (tvᴿ H m φ y p γᵣ) (tvΩ H m φ y p ω) (tv̂ H m φ y p δ) (Ev≈t p e))
                 (≅ᶠ-sym (EvTrG≅ _ _ _ _ (FL t' e o o₂ q ô ô₂ qq))))
  Ev≈t (rfl[] {A = A} {a} {σ}) x =
    ≅ᶠ-tr (FL[]≅ (rfl a) σ x)
          (≅ᶠ-tr (POERefl≅ _ _ (≅ᶠ-sym (FL[]≅ a σ x)))
                 (≅ᶠ-sym (FLcoe≅ (sym≈ (Id[] {A = A} {a} {a} {σ})) (rfl (a [ σ ]t)) x)))
  Ev≈t (rflC {u = u} eq p) x =
    ≅ᶠ-tr (FLcoe≅ (IdC eq p p) (rfl u) x) (POERefl≅ _ _ (≅ᶠ-tr (≅ᶠ-sym (FLcoe≅ eq u x)) (Ev≈t p x)))
  Ev≈t (·C {Γ} {s = s} {s'} {t} {t'} p q) {δ} {γ₂} {γᵣ} {ω} e =
    mLemmaΩ≅ H m φ y (hapD I₁.⟦ p ⟧≈t (I₁.⟦ 𝒞p Γ ⟧S δ)) (hapD I₁.⟦ q ⟧≈t (I₁.⟦ 𝒞p Γ ⟧S δ)) (tv̂ H m φ y p δ) (tv̂ H m φ y q δ) (tv̂ H m φ y (·C p q) δ)
             (hapD I₂.⟦ p ⟧≈t γ₂) (hapD I₂.⟦ q ⟧≈t γ₂) (tvᴿ H m φ y p γᵣ) (tvᴿ H m φ y q γᵣ) (tvΩ H m φ y p ω) (tvΩ H m φ y q ω) (Ev≈t p e) (Ev≈t q e)
  Ev≈t (lam[] {Γ} {Δ} {A} {B} {t} {σ}) {δ} {γ₂} {γᵣ} {ω} x =
    ≅ᶠ-tr (FL[]≅ (lam t) σ x)
          (≅ᶠ-tr (funext≅D EA₁ λ a₁ a₁' Z₁ → funext≅D reflᶠ λ a₂ a₂' Z₂ →
                  funext≅D (relCoe H m φ y A W (⟦ σ ⟧Sᴿ γᵣ) Z₁ Z₂) λ aᵣ aᵣ' Zᵣ →
                  funext≅D (apᶠ (ΩT A (ΩS σ ω)) (≅→≡ᶠ Z₂)) λ ǎ ǎ' Ž →
                  funext≅D (ETy a₁ a₁' Z₁) λ â â' Ẑ → funext≅D (EQ Z₁ Z₂ Zᵣ Ž Ẑ) λ eA eA' Zᴱ →
                  ≅ᶠ-tr (EvTrG≅ _ _ _ _ (FL t {(δ' , a₁) , â} {I₂.⟦ σ ⟧S γ₂ , a₂} {coeCᴿ H m φ y W (⟦ σ ⟧Sᴿ γᵣ) , aᵣ} {ΩS σ ω , ǎ} (x' , eA)))
                  (≅ᶠ-tr (congE≅ (λ δ₁ γ₂₁ γᵣ₁ ω₁ e₁ → FL t {δ₁} {γ₂₁} {γᵣ₁} {ω₁} e₁)
                                 (pair2≡ δ' (≅→≡ᶠ (A1 Z₁)) Ẑ) (apᶠ (λ z → (I₂.⟦ σ ⟧S γ₂ , z)) (≅→≡ᶠ Z₂))
                                 (≅ᶠ-tr (pair≅ᴿ H m φ y A W (⟦ σ ⟧Sᴿ γᵣ) Z₁ Z₂ Zᵣ)
                                        (≅ᶠ-sym (coeCᴿ≅ H m φ y {Γ ▷ A} (W↑ a₁' â') (⟦ σ ⟧Sᴿ γᵣ , aᵣ'))))
                                 (cong2≅ (λ z (ž : ΩT A (ΩS σ ω) z) → _,_ {B = λ w → ΩT A w z} (ΩS σ ω) ž) Z₂ Ž)
                                 (≅ᶠ-tr (Σ≅ {B = λ e₀ → EvT A e₀ aᵣ ǎ â}
                                            {B' = λ e₀ → EvT A e₀ (trRel H m φ y A W (subE H m φ y σ A δ a₁') aᵣ') ǎ' â'}
                                            x' (funextᶠ λ e₀ → EQ' e₀ Z₁ Z₂ Zᵣ Ž Ẑ) Zᴱ)
                                        (≅ᶠ-sym (pairEv≅ A (⟦ σ ⟧Sᴿ γᵣ) aᵣ' (W↑ a₁' â') W (subE H m φ y σ A δ a₁') reflᶠ
                                                         (hᶠ reflᶠ reflᶠ) x' eA'))))
                         (≅ᶠ-sym (≅ᶠ-tr (EvTrG≅ _ _ _ _ (FL (t [ _↑ {A = A} σ ]t) {(δ , a₁') , â'} {γ₂ , a₂'} {γᵣ , aᵣ'} {ω , ǎ'} (x , eA')))
                                        (FL[]≅ t (_↑ {A = A} σ) {(δ , a₁') , â'} {γ₂ , a₂'} {γᵣ , aᵣ'} {ω , ǎ'} (x , eA'))))))
                 (≅ᶠ-sym (FLcoe≅ (sym≈ (Π[] {A = A} {B} {σ})) (lam (t [ _↑ {A = A} σ ]t)) x)))
    where
      δ' = I₁.⟦ 𝒞S σ ⟧S δ
      x' = EvS σ x
      W : I₁.⟦ σ ⟧S (I₁.⟦ 𝒞p Δ ⟧S δ) ≡ᶠ I₁.⟦ 𝒞p Γ ⟧S δ'
      W = symᶠ (hapS I₁.⟦ nat σ ⟧≈s δ)
      W↑ : (a₁' : I₁.⟦ A [ σ ]T ⟧T (I₁.⟦ 𝒞p Δ ⟧S δ)) (â' : I₁.⟦ 𝒞T (A [ σ ]T) ⟧T (δ , a₁'))
         → (I₁.⟦ σ ⟧S (I₁.⟦ 𝒞p Δ ⟧S δ) , a₁') ≡ᶠ I₁.⟦ 𝒞p (Γ ▷ A) ⟧S (I₁.⟦ 𝒞S (_↑ {A = A} σ) ⟧S ((δ , a₁') , â'))
      W↑ a₁' â' = symᶠ (hapS I₁.⟦ nat (_↑ {A = A} σ) ⟧≈s ((δ , a₁') , â'))
      EA₁ : I₁.⟦ A ⟧T (I₁.⟦ 𝒞p Γ ⟧S δ') ≡ᶠ I₁.⟦ A ⟧T (I₁.⟦ σ ⟧S (I₁.⟦ 𝒞p Δ ⟧S δ))
      EA₁ = apᶠ I₁.⟦ A ⟧T (symᶠ W)
      A1 : {a₁ : I₁.⟦ A ⟧T (I₁.⟦ 𝒞p Γ ⟧S δ')} {a₁' : I₁.⟦ A ⟧T (I₁.⟦ σ ⟧S (I₁.⟦ 𝒞p Δ ⟧S δ))}
         → a₁ ≅ᶠ a₁' → a₁ ≅ᶠ coeᶠ (subE H m φ y σ A δ a₁') a₁'
      A1 {a₁' = a₁'} Z₁ = ≅ᶠ-tr Z₁ (≅ᶠ-sym (coe≅ᶠ (subE H m φ y σ A δ a₁') a₁'))
      ETy : (a₁ : I₁.⟦ A ⟧T (I₁.⟦ 𝒞p Γ ⟧S δ')) (a₁' : I₁.⟦ A ⟧T (I₁.⟦ σ ⟧S (I₁.⟦ 𝒞p Δ ⟧S δ))) → a₁ ≅ᶠ a₁'
          → I₁.⟦ 𝒞T A ⟧T (δ' , a₁) ≡ᶠ I₁.⟦ 𝒞T A ⟧T (δ' , coeᶠ (subE H m φ y σ A δ a₁') a₁')
      ETy a₁ a₁' Z₁ = apᶠ (λ w → I₁.⟦ 𝒞T A ⟧T (δ' , w)) (≅→≡ᶠ (A1 Z₁))
      EQ' : (e₀ : EvC Γ δ' (I₂.⟦ σ ⟧S γ₂) (coeCᴿ H m φ y W (⟦ σ ⟧Sᴿ γᵣ)) (ΩS σ ω))
            {a₁ : I₁.⟦ A ⟧T (I₁.⟦ 𝒞p Γ ⟧S δ')} {a₁' : I₁.⟦ A ⟧T (I₁.⟦ σ ⟧S (I₁.⟦ 𝒞p Δ ⟧S δ))} {a₂ a₂' : I₂.⟦ A ⟧T (I₂.⟦ σ ⟧S γ₂)}
            {aᵣ : ⟦ A ⟧Tᴿ (coeCᴿ H m φ y W (⟦ σ ⟧Sᴿ γᵣ)) a₁ a₂} {aᵣ' : ⟦ A ⟧Tᴿ (⟦ σ ⟧Sᴿ γᵣ) a₁' a₂'}
            {ǎ : ΩT A (ΩS σ ω) a₂} {ǎ' : ΩT A (ΩS σ ω) a₂'}
            {â : I₁.⟦ 𝒞T A ⟧T (δ' , a₁)} {â' : I₁.⟦ 𝒞T A ⟧T (δ' , coeᶠ (subE H m φ y σ A δ a₁') a₁')}
          → a₁ ≅ᶠ a₁' → a₂ ≅ᶠ a₂' → aᵣ ≅ᶠ aᵣ' → ǎ ≅ᶠ ǎ' → â ≅ᶠ â'
          → EvT A e₀ aᵣ ǎ â ≡ᶠ EvT A e₀ (trRel H m φ y A W (subE H m φ y σ A δ a₁') aᵣ') ǎ' â'
      EQ' e₀ {a₁' = a₁'} {aᵣ' = aᵣ'} Z₁ Z₂ Zᵣ Ž Ẑ =
        EvT≅ A reflᶠ reflᶠ (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (A1 Z₁) Z₂
             (≅ᶠ-tr Zᵣ (trRel≅ H m φ y A W (subE H m φ y σ A δ a₁') aᵣ')) Ž Ẑ
      EQ = EQ' x'
  Ev≈t (lamo[] {Γ} {Δ} {B} {t} {σ}) {δ} {γ₂} {γᵣ} {ω} x =
    ≅ᶠ-tr (FL[]≅ (lamo t) σ x)
          (≅ᶠ-tr (funext≅D reflᶠ λ o₁ o₁' Z₁ → funext≅D reflᶠ λ o₂ o₂' Z₂ → funext≅D (≡cong Z₁ Z₂) λ p p' Zp →
                  funext≅D (EH Z₁) λ ô₁ ô₁' Ẑ → funext≅D (apᶠ (H y) (≅→≡ᶠ Z₂)) λ ô₂ ô₂' Ž →
                  funext≅D (WO3≡ {H = H} reflᶠ Y (≅→≡ᶠ Z₁) (≅→≡ᶠ Z₂) (EvWS σ x) Zp Ẑ Ž) λ q q' Zq →
                  ≅ᶠ-tr (EvTrG≅ _ _ _ _ (FL t {(δ' , o₁) , ô₁} {I₂.⟦ σ ⟧S γ₂ , o₂} {coeCᴿ H m φ y W (⟦ σ ⟧Sᴿ γᵣ) , p} {ΩS σ ω , ô₂} (EvS σ x , q)))
                  (≅ᶠ-tr (congE≅ (λ δ₁ γ₂₁ γᵣ₁ ω₁ e₁ → FL t {δ₁} {γ₂₁} {γᵣ₁} {ω₁} e₁)
                                 (pair2≡ δ' (≅→≡ᶠ Z₁) (ôEq ô₁' Ẑ)) (apᶠ (λ z → (I₂.⟦ σ ⟧S γ₂ , z)) (≅→≡ᶠ Z₂))
                                 (≅ᶠ-tr (pairo≅ᴿ H m φ y W (⟦ σ ⟧Sᴿ γᵣ) Z₁ Z₂ Zp)
                                        (≅ᶠ-sym (coeCᴿ≅ H m φ y {Γ ▷o} (W↑o o₁' ô₁') (⟦ σ ⟧Sᴿ γᵣ , p'))))
                                 (cong2≅ (λ z (ž : H y z) → _,_ {B = λ _ → H y z} (ΩS σ ω) ž) Z₂ Ž)
                                 (EvCo≅ (pair2≡ δ' (≅→≡ᶠ Z₁) (ôEq ô₁' Ẑ)) (apᶠ (λ z → (I₂.⟦ σ ⟧S γ₂ , z)) (≅→≡ᶠ Z₂))
                                        (≅ᶠ-tr (pairo≅ᴿ H m φ y W (⟦ σ ⟧Sᴿ γᵣ) Z₁ Z₂ Zp)
                                               (≅ᶠ-sym (coeCᴿ≅ H m φ y {Γ ▷o} (W↑o o₁' ô₁') (⟦ σ ⟧Sᴿ γᵣ , p'))))
                                        (cong2≅ (λ z (ž : H y z) → _,_ {B = λ _ → H y z} (ΩS σ ω) ž) Z₂ Ž)
                                        (EvS σ x , q) (EvS (σ ↑o) {(δ , o₁') , ô₁'} {γ₂ , o₂'} {γᵣ , p'} {ω , ô₂'} (x , q'))
                                        (≅ᶠ-sym (coe≅ᶠ _ _)) (≅ᶠ-tr Zq (≅ᶠ-sym (coeV≅ _ q')))))
                         (≅ᶠ-sym (≅ᶠ-tr (EvTrG≅ _ _ _ _ (FL (t [ σ ↑o ]t) {(δ , o₁') , ô₁'} {γ₂ , o₂'} {γᵣ , p'} {ω , ô₂'} (x , q')))
                                        (FL[]≅ t (σ ↑o) {(δ , o₁') , ô₁'} {γ₂ , o₂'} {γᵣ , p'} {ω , ô₂'} (x , q'))))))
                 (≅ᶠ-sym (FLcoe≅ (sym≈ (Πo[] {B = B} {σ})) (lamo (t [ σ ↑o ]t)) x)))
    where
      δ' = I₁.⟦ 𝒞S σ ⟧S δ
      W : I₁.⟦ σ ⟧S (I₁.⟦ 𝒞p Δ ⟧S δ) ≡ᶠ I₁.⟦ 𝒞p Γ ⟧S δ'
      W = symᶠ (hapS I₁.⟦ nat σ ⟧≈s δ)
      W↑o : (o : Ob) (ô : H (I₁.⟦ 𝒞y Δ ⟧o δ) o)
          → (I₁.⟦ σ ⟧S (I₁.⟦ 𝒞p Δ ⟧S δ) , o) ≡ᶠ I₁.⟦ 𝒞p (Γ ▷o) ⟧S (I₁.⟦ 𝒞S (σ ↑o) ⟧S ((δ , o) , ô))
      W↑o o ô = symᶠ (hapS I₁.⟦ nat (σ ↑o) ⟧≈s ((δ , o) , ô))
      Y : I₁.⟦ 𝒞y Γ ⟧o δ' ≡ᶠ I₁.⟦ 𝒞y Δ ⟧o δ
      Y = trᶠ (hapS (I₁.oL (𝒞y Γ) (𝒞S σ)) δ) (oEq H m φ y (yL σ) δ)
      EH : {o o' : Ob} → o ≅ᶠ o' → H (I₁.⟦ 𝒞y Γ ⟧o δ') o ≡ᶠ H (I₁.⟦ 𝒞y Δ ⟧o δ) o'
      EH Z = Hcong H m φ y Y (≅→≡ᶠ Z)
      ôEq : {o : Ob} {ô : H (I₁.⟦ 𝒞y Γ ⟧o δ') o} {o' : Ob} (ô' : H (I₁.⟦ 𝒞y Δ ⟧o δ) o') → ô ≅ᶠ ô'
          → ô ≅ᶠ snd (I₁.⟦ 𝒞S (σ ↑o) ⟧S ((δ , o') , ô'))
      ôEq {o' = o'} ô' Ẑ =
        ≅ᶠ-tr Ẑ (≅ᶠ-sym (≅ᶠ-tr (coe≅ᶠ _ _) (substh≅ H m φ y (apˢ (λ z → os (oso z)) (symˢ (yL σ))) reflˢ vh ((δ , o') , ô'))))
  Ev≈t (unlam[] {Γ} {Δ} {A} {B} {t} {σ}) {(δ , a₁) , â} {γ₂ , a₂} {γᵣ , aᵣ} {ω , ǎ} (e , eA) =
    ≅ᶠ-tr (FL[]≅ (unlam t) (_↑ {A = A} σ) (e , eA))
    (≅ᶠ-tr (EvTrG≅ _ _ _ _ _)
    (≅ᶠ-tr (cong11≅ (λ (δ₁ : I₁.⟦ 𝒞C Γ ⟧C) (γ₂₁ : I₂.⟦ Γ ⟧C) (γᵣ₁ : ⟦ Γ ⟧Cᴿ (I₁.⟦ 𝒞p Γ ⟧S δ₁) γ₂₁) (ω₁ : ΩC Γ γ₂₁)
                         (e₁ : EvC Γ δ₁ γ₂₁ γᵣ₁ ω₁)
                         (b₁ : I₁.⟦ A ⟧T (I₁.⟦ 𝒞p Γ ⟧S δ₁)) (b₂ : I₂.⟦ A ⟧T γ₂₁) (bᵣ : ⟦ A ⟧Tᴿ γᵣ₁ b₁ b₂) (b̌ : ΩT A ω₁ b₂)
                         (b̂ : I₁.⟦ 𝒞T A ⟧T (δ₁ , b₁)) (bE : EvT A e₁ bᵣ b̌ b̂) → FL t {δ₁} {γ₂₁} {γᵣ₁} {ω₁} e₁ b₁ b₂ bᵣ b̌ b̂ bE)
                   (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ)
                   (≅ᶠ-tr (fstᴿ≅ H m φ y {A = A} (W↑ a₁ â) (⟦ σ ⟧Sᴿ γᵣ , aᵣ)) (≅ᶠ-sym (coeCᴿ≅ H m φ y {Γ} W (⟦ σ ⟧Sᴿ γᵣ))))
                   (hᶠ reflᶠ reflᶠ)
                   (coeV≅ _ _) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ)
                   (≅ᶠ-tr (sndᴿ≅ H m φ y {A = A} (W↑ a₁ â) (⟦ σ ⟧Sᴿ γᵣ , aᵣ)) (trRel≅ H m φ y A W (subE H m φ y σ A δ a₁) aᵣ))
                   (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (coeV≅ _ _))
    (≅ᶠ-tr (app6≅ EA₁ (λ _ → reflᶠ) (λ Z₁ Z₂ → relCoe H m φ y A W (⟦ σ ⟧Sᴿ γᵣ) Z₁ Z₂) (λ _ Z₂ _ → apᶠ (ΩT A (ΩS σ ω)) (≅→≡ᶠ Z₂))
                  (λ Z₁ _ _ _ → ETy _ _ Z₁)
                  (λ Z₁ Z₂ Zᵣ Ž Ẑ → EQ Z₁ Z₂ Zᵣ Ž Ẑ)
                  (λ {y₁ : I₁.⟦ A ⟧T x'} {y₁' : I₁.⟦ A ⟧T (I₁.⟦ σ ⟧S x)} {y₂ y₂' : I₂.⟦ A ⟧T (I₂.⟦ σ ⟧S γ₂)}
                     {yᵣ : ⟦ A ⟧Tᴿ (coeCᴿ H m φ y W (⟦ σ ⟧Sᴿ γᵣ)) y₁ y₂} {yᵣ' : ⟦ A ⟧Tᴿ (⟦ σ ⟧Sᴿ γᵣ) y₁' y₂'}
                     {y̌ : ΩT A (ΩS σ ω) y₂} {y̌' : ΩT A (ΩS σ ω) y₂'}
                     {ŷ : I₁.⟦ 𝒞T A ⟧T (δ' , y₁)} {ŷ' : I₁.⟦ 𝒞T A ⟧T (δ' , coeᶠ (subE H m φ y σ A δ y₁') y₁')}
                     {yE : EvT A (EvS σ e) yᵣ y̌ ŷ} {yE' : EvT A (EvS σ e) (trRel H m φ y A W (subE H m φ y σ A δ y₁') yᵣ') y̌' ŷ'}
                     Z₁ Z₂ Zᵣ Ž Ẑ Zᴱ →
                   EvT≅ B (pair2≡ δ' (≅→≡ᶠ (A1 Z₁)) Ẑ) (apᶠ (λ z → (I₂.⟦ σ ⟧S γ₂ , z)) (≅→≡ᶠ Z₂))
                        (≅ᶠ-tr (pair≅ᴿ H m φ y A W (⟦ σ ⟧Sᴿ γᵣ) Z₁ Z₂ Zᵣ) (≅ᶠ-sym (coeCᴿ≅ H m φ y {Γ ▷ A} (W↑ y₁' ŷ') (⟦ σ ⟧Sᴿ γᵣ , yᵣ'))))
                        (cong2≅ (λ z (ž : ΩT A (ΩS σ ω) z) → _,_ {B = λ w → ΩT A w z} (ΩS σ ω) ž) Z₂ Ž)
                        (≅ᶠ-tr (Σ≅ {B = λ e₀ → EvT A e₀ yᵣ y̌ ŷ} {B' = λ e₀ → EvT A e₀ (trRel H m φ y A W (subE H m φ y σ A δ y₁') yᵣ') y̌' ŷ'}
                                   (EvS σ e) (funextᶠ λ e₀ → EQ' e₀ Z₁ Z₂ Zᵣ Ž Ẑ) Zᴱ)
                               (≅ᶠ-sym (pairEv≅ A (⟦ σ ⟧Sᴿ γᵣ) yᵣ' (W↑ y₁' ŷ') W (subE H m φ y σ A δ y₁') reflᶠ (hᶠ reflᶠ reflᶠ) (EvS σ e) yE')))
                        (≅ᶠ-tr (Vt y₁ y₁' Z₁)
                               (≅ᶠ-sym (coe≅ᶠ (subE H m φ y (_↑ {A = A} σ) B ((δ , y₁') , ŷ') (I₁.⟦ t ⟧t (I₁.⟦ σ ⟧S x) y₁'))
                                              (I₁.⟦ t ⟧t (I₁.⟦ σ ⟧S x) y₁'))))
                        (apd≅ (I₂.⟦ t ⟧t (I₂.⟦ σ ⟧S γ₂)) (≅→≡ᶠ Z₂))
                        (≅ᶠ-tr (cong5≅ (λ (z : I₁.⟦ Γ ⟧C) (γ : ⟦ Γ ⟧Cᴿ z (I₂.⟦ σ ⟧S γ₂)) (b₁ : I₁.⟦ A ⟧T z) (b₂ : I₂.⟦ A ⟧T (I₂.⟦ σ ⟧S γ₂))
                                           (bᵣ : ⟦ A ⟧Tᴿ γ b₁ b₂) → ⟦ t ⟧tᴿ γ b₁ b₂ bᵣ)
                                       (≡→≅ᶠ (symᶠ W)) (coeCᴿ≅ H m φ y {Γ} W (⟦ σ ⟧Sᴿ γᵣ)) Z₁ Z₂ Zᵣ)
                               (trRel≅ H m φ y B (W↑ y₁' ŷ') (subE H m φ y (_↑ {A = A} σ) B ((δ , y₁') , ŷ') (I₁.⟦ t ⟧t (I₁.⟦ σ ⟧S x) y₁'))
                                       (⟦ t ⟧tᴿ (⟦ σ ⟧Sᴿ γᵣ) y₁' y₂' yᵣ')))
                        (cong2≅ (Ωt t (ΩS σ ω)) Z₂ Ž)
                        (app≅ (ETy y₁ y₁' Z₁) (λ z z' Z → TBeq y₁ y₁' Z₁ z z' Z)
                              (app≅ EA₁ (λ v v' V → Π≅ (ETy v v' V) (λ z z' Z → TBeq v v' V z z' Z)) P̂t Z₁) Ẑ)
                  )
                  (≅ᶠ-tr (≅ᶠ-sym (FL[]≅ t σ e)) (≅ᶠ-sym (FLcoe≅ (Π[] {A = A} {B} {σ}) (t [ σ ]t) e)))
                  (coe≅ᶠ (subE H m φ y σ A δ a₁) a₁) (hᶠ reflᶠ reflᶠ) (≅ᶠ-sym (trRel≅ H m φ y A W (subE H m φ y σ A δ a₁) aᵣ))
                  (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ))
           (≅ᶠ-sym (EvTrG≅ _ _ _ _ _)))))
    where
      δ' = I₁.⟦ 𝒞S σ ⟧S δ
      x = I₁.⟦ 𝒞p Δ ⟧S δ
      x' = I₁.⟦ 𝒞p Γ ⟧S δ'
      W : I₁.⟦ σ ⟧S x ≡ᶠ x'
      W = symᶠ (hapS I₁.⟦ nat σ ⟧≈s δ)
      W↑ : (a₁' : I₁.⟦ A [ σ ]T ⟧T x) (â' : I₁.⟦ 𝒞T (A [ σ ]T) ⟧T (δ , a₁'))
         → (I₁.⟦ σ ⟧S x , a₁') ≡ᶠ I₁.⟦ 𝒞p (Γ ▷ A) ⟧S (I₁.⟦ 𝒞S (_↑ {A = A} σ) ⟧S ((δ , a₁') , â'))
      W↑ a₁' â' = symᶠ (hapS I₁.⟦ nat (_↑ {A = A} σ) ⟧≈s ((δ , a₁') , â'))
      EA₁ : I₁.⟦ A ⟧T x' ≡ᶠ I₁.⟦ A ⟧T (I₁.⟦ σ ⟧S x)
      EA₁ = apᶠ I₁.⟦ A ⟧T (symᶠ W)
      A1 : {v : I₁.⟦ A ⟧T x'} {v' : I₁.⟦ A ⟧T (I₁.⟦ σ ⟧S x)} → v ≅ᶠ v' → v ≅ᶠ coeᶠ (subE H m φ y σ A δ v') v'
      A1 {v' = v'} V = ≅ᶠ-tr V (≅ᶠ-sym (coe≅ᶠ (subE H m φ y σ A δ v') v'))
      ETy : (v : I₁.⟦ A ⟧T x') (v' : I₁.⟦ A ⟧T (I₁.⟦ σ ⟧S x)) → v ≅ᶠ v'
          → I₁.⟦ 𝒞T A ⟧T (δ' , v) ≡ᶠ I₁.⟦ 𝒞T A ⟧T (δ' , coeᶠ (subE H m φ y σ A δ v') v')
      ETy v v' V = apᶠ (λ w → I₁.⟦ 𝒞T A ⟧T (δ' , w)) (≅→≡ᶠ (A1 V))
      EQ' : (e₀ : EvC Γ δ' (I₂.⟦ σ ⟧S γ₂) (coeCᴿ H m φ y W (⟦ σ ⟧Sᴿ γᵣ)) (ΩS σ ω))
            {b₁ : I₁.⟦ A ⟧T x'} {b₁' : I₁.⟦ A ⟧T (I₁.⟦ σ ⟧S x)} {b₂ b₂' : I₂.⟦ A ⟧T (I₂.⟦ σ ⟧S γ₂)}
            {bᵣ : ⟦ A ⟧Tᴿ (coeCᴿ H m φ y W (⟦ σ ⟧Sᴿ γᵣ)) b₁ b₂} {bᵣ' : ⟦ A ⟧Tᴿ (⟦ σ ⟧Sᴿ γᵣ) b₁' b₂'}
            {b̌ : ΩT A (ΩS σ ω) b₂} {b̌' : ΩT A (ΩS σ ω) b₂'}
            {b̂ : I₁.⟦ 𝒞T A ⟧T (δ' , b₁)} {b̂' : I₁.⟦ 𝒞T A ⟧T (δ' , coeᶠ (subE H m φ y σ A δ b₁') b₁')}
          → b₁ ≅ᶠ b₁' → b₂ ≅ᶠ b₂' → bᵣ ≅ᶠ bᵣ' → b̌ ≅ᶠ b̌' → b̂ ≅ᶠ b̂'
          → EvT A e₀ bᵣ b̌ b̂ ≡ᶠ EvT A e₀ (trRel H m φ y A W (subE H m φ y σ A δ b₁') bᵣ') b̌' b̂'
      EQ' e₀ {b₁' = b₁'} {bᵣ' = bᵣ'} Z₁ Z₂ Zᵣ Ž Ẑ =
        EvT≅ A reflᶠ reflᶠ (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (A1 Z₁) Z₂
             (≅ᶠ-tr Zᵣ (trRel≅ H m φ y A W (subE H m φ y σ A δ b₁') bᵣ')) Ž Ẑ
      EQ = EQ' (EvS σ e)
      Vt : (v : I₁.⟦ A ⟧T x') (v' : I₁.⟦ A ⟧T (I₁.⟦ σ ⟧S x)) → v ≅ᶠ v' → I₁.⟦ t ⟧t x' v ≅ᶠ I₁.⟦ t ⟧t (I₁.⟦ σ ⟧S x) v'
      Vt v v' V = app≅ EA₁ (λ z z' Z → apᶠ I₁.⟦ B ⟧T (pairD≡ (symᶠ W) Z)) (tm₁Coe H m φ y t W) V
      TBeq : (v : I₁.⟦ A ⟧T x') (v' : I₁.⟦ A ⟧T (I₁.⟦ σ ⟧S x)) → v ≅ᶠ v'
           → (z : I₁.⟦ 𝒞T A ⟧T (δ' , v)) (z' : I₁.⟦ 𝒞T A ⟧T (δ' , coeᶠ (subE H m φ y σ A δ v') v')) → z ≅ᶠ z'
           → I₁.⟦ 𝒞T B ⟧T (((δ' , v) , z) , I₁.⟦ t ⟧t x' v)
             ≡ᶠ I₁.⟦ 𝒞T (B [ _↑ {A = A} σ ]T) ⟧T (((δ , v') , z') , I₁.⟦ t ⟧t (I₁.⟦ σ ⟧S x) v')
      TBeq v v' V z z' Z =
        apᶠ I₁.⟦ 𝒞T B ⟧T
            (pair3≡ δ' (≅→≡ᶠ (A1 V)) Z
                    (≅ᶠ-tr (Vt v v' V)
                           (≅ᶠ-sym (coe≅ᶠ (subE H m φ y (_↑ {A = A} σ) B ((δ , v') , z') (I₁.⟦ t ⟧t (I₁.⟦ σ ⟧S x) v'))
                                          (I₁.⟦ t ⟧t (I₁.⟦ σ ⟧S x) v')))))
      P̂t = ≅ᶠ-tr (≅ᶠ-sym (EvG.subG-β H m t σ (𝒞p Γ) (𝒞p Δ) (𝒞T (Π A B)) (𝒞S σ) (N₀ σ) (nat σ) (𝒞t t) δ))
                 (cP̂ (Π[] {A = A} {B} {σ}) (t [ σ ]t) δ)
  Ev≈t (unlamo[] {Γ} {Δ} {B} {t} {σ}) {(δ , o) , ô} {γ₂ , o₂} {γᵣ , p} {ω , ô₂} (e , qq) =
    ≅ᶠ-tr (FL[]≅ (unlamo t) (σ ↑o) {(δ , o) , ô} {γ₂ , o₂} {γᵣ , p} {ω , ô₂} (e , qq))
    (≅ᶠ-tr (EvTrG≅ _ _ _ _ _)
    (≅ᶠ-tr (cong11≅ (λ (δ₁ : I₁.⟦ 𝒞C Γ ⟧C) (γ₂₁ : I₂.⟦ Γ ⟧C) (γᵣ₁ : ⟦ Γ ⟧Cᴿ (I₁.⟦ 𝒞p Γ ⟧S δ₁) γ₂₁) (ω₁ : ΩC Γ γ₂₁)
                         (e₁ : EvC Γ δ₁ γ₂₁ γᵣ₁ ω₁)
                         (b₁ b₂ : Ob) (bp : b₁ ≡ b₂) (b̂ : H (I₁.⟦ 𝒞y Γ ⟧o δ₁) b₁) (b̌ : H y b₂) (bq : WO {H = H} (EvW e₁) bp b̂ b̌)
                       → FL t {δ₁} {γ₂₁} {γᵣ₁} {ω₁} e₁ b₁ b₂ bp b̂ b̌ bq)
                   (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ)
                   (≅ᶠ-sym (≡→≅ᶠ (fstCoe H m φ y (W↑o o ô) W (⟦ σ ⟧Sᴿ γᵣ) p)))
                   (hᶠ reflᶠ reflᶠ)
                   (coe≅ᶠ _ _) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ)
                   (sndoᴿ≅ H m φ y (W↑o o ô) (⟦ σ ⟧Sᴿ γᵣ , p))
                   (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ)
                   (≅ᶠ-tr (coeV≅ _ qq) (≅ᶠ-sym (coe≅ᶠ (symᶠ qT) qq))))
    (≅ᶠ-tr (app6≅ reflᶠ (λ _ → reflᶠ) (λ Z₁ Z₂ → ≡cong Z₁ Z₂) (λ Z₁ _ _ → EH Z₁) (λ _ Z₂ _ _ → apᶠ (H y) (≅→≡ᶠ Z₂))
                  (λ Z₁ Z₂ Zp Ẑ Ž → WO3≡ {H = H} reflᶠ Y (≅→≡ᶠ Z₁) (≅→≡ᶠ Z₂) (EvWS σ e) Zp Ẑ Ž)
                  (λ {y₁ y₁' y₂ y₂' : Ob} {yp : y₁ ≡ y₂} {yp' : y₁' ≡ y₂'}
                     {ŷ : H (I₁.⟦ 𝒞y Γ ⟧o δ') y₁} {ŷ' : H (I₁.⟦ 𝒞y Δ ⟧o δ) y₁'} {y̌ : H y y₂} {y̌' : H y y₂'}
                     {yq : WO {H = H} (EvW (EvS σ e)) yp ŷ y̌} {yq' : WO {H = H} (EvW e) yp' ŷ' y̌'}
                     Z₁ Z₂ Zp Ẑ Ž Zq →
                   EvT≅ B (pair2≡ δ' (≅→≡ᶠ Z₁) (ôEq ŷ' Ẑ)) (apᶠ (λ z → (I₂.⟦ σ ⟧S γ₂ , z)) (≅→≡ᶠ Z₂))
                        (≅ᶠ-tr (pairo≅ᴿ H m φ y W (⟦ σ ⟧Sᴿ γᵣ) Z₁ Z₂ Zp) (≅ᶠ-sym (coeCᴿ≅ H m φ y {Γ ▷o} (W↑o y₁' ŷ') (⟦ σ ⟧Sᴿ γᵣ , yp'))))
                        (cong2≅ (λ z (ž : H y z) → _,_ {B = λ _ → H y z} (ΩS σ ω) ž) Z₂ Ž)
                        (EvCo≅ (pair2≡ δ' (≅→≡ᶠ Z₁) (ôEq ŷ' Ẑ)) (apᶠ (λ z → (I₂.⟦ σ ⟧S γ₂ , z)) (≅→≡ᶠ Z₂))
                               (≅ᶠ-tr (pairo≅ᴿ H m φ y W (⟦ σ ⟧Sᴿ γᵣ) Z₁ Z₂ Zp) (≅ᶠ-sym (coeCᴿ≅ H m φ y {Γ ▷o} (W↑o y₁' ŷ') (⟦ σ ⟧Sᴿ γᵣ , yp'))))
                               (cong2≅ (λ z (ž : H y z) → _,_ {B = λ _ → H y z} (ΩS σ ω) ž) Z₂ Ž)
                               (EvS σ e , yq) (EvS (σ ↑o) {(δ , y₁') , ŷ'} {γ₂ , y₂'} {γᵣ , yp'} {ω , y̌'} (e , yq'))
                               (≅ᶠ-sym (coe≅ᶠ _ _)) (≅ᶠ-tr Zq (≅ᶠ-sym (coeV≅ _ yq'))))
                        (≅ᶠ-tr (Vto y₁ y₁' Z₁)
                               (≅ᶠ-sym (coe≅ᶠ (subE H m φ y (σ ↑o) B ((δ , y₁') , ŷ') (I₁.⟦ t ⟧t (I₁.⟦ σ ⟧S x) y₁'))
                                              (I₁.⟦ t ⟧t (I₁.⟦ σ ⟧S x) y₁'))))
                        (apd≅ (I₂.⟦ t ⟧t (I₂.⟦ σ ⟧S γ₂)) (≅→≡ᶠ Z₂))
                        (≅ᶠ-tr (cong5≅ (λ (z : I₁.⟦ Γ ⟧C) (γ : ⟦ Γ ⟧Cᴿ z (I₂.⟦ σ ⟧S γ₂)) (b₁ b₂ : Ob) (bp : b₁ ≡ b₂) → ⟦ t ⟧tᴿ γ b₁ b₂ bp)
                                       (≡→≅ᶠ (symᶠ W)) (coeCᴿ≅ H m φ y {Γ} W (⟦ σ ⟧Sᴿ γᵣ)) Z₁ Z₂ Zp)
                               (trRel≅ H m φ y B (W↑o y₁' ŷ') (subE H m φ y (σ ↑o) B ((δ , y₁') , ŷ') (I₁.⟦ t ⟧t (I₁.⟦ σ ⟧S x) y₁'))
                                       (⟦ t ⟧tᴿ (⟦ σ ⟧Sᴿ γᵣ) y₁' y₂' yp')))
                        (cong2≅ (Ωt t (ΩS σ ω)) Z₂ Ž)
                        (app≅ (EH Z₁) (λ z z' Z → TBeqo y₁ y₁' Z₁ z z' Z)
                              (app≅ reflᶠ (λ v v' V → Π≅ (EH V) (λ z z' Z → TBeqo v v' V z z' Z)) P̂to Z₁) Ẑ)
                  )
                  (≅ᶠ-tr (≅ᶠ-sym (FL[]≅ t σ e)) (≅ᶠ-sym (FLcoe≅ (Πo[] {B = B} {σ}) (t [ σ ]t) e)))
                  (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (ôs o ô) (hᶠ reflᶠ reflᶠ) (coe≅ᶠ (symᶠ qT) qq))
           (≅ᶠ-sym (EvTrG≅ _ _ _ _ _)))))
    where
      δ' = I₁.⟦ 𝒞S σ ⟧S δ
      x = I₁.⟦ 𝒞p Δ ⟧S δ
      x' = I₁.⟦ 𝒞p Γ ⟧S δ'
      W : I₁.⟦ σ ⟧S x ≡ᶠ x'
      W = symᶠ (hapS I₁.⟦ nat σ ⟧≈s δ)
      W↑o : (o' : Ob) (ô' : H (I₁.⟦ 𝒞y Δ ⟧o δ) o')
          → (I₁.⟦ σ ⟧S x , o') ≡ᶠ I₁.⟦ 𝒞p (Γ ▷o) ⟧S (I₁.⟦ 𝒞S (σ ↑o) ⟧S ((δ , o') , ô'))
      W↑o o' ô' = symᶠ (hapS I₁.⟦ nat (σ ↑o) ⟧≈s ((δ , o') , ô'))
      Y : I₁.⟦ 𝒞y Γ ⟧o δ' ≡ᶠ I₁.⟦ 𝒞y Δ ⟧o δ
      Y = trᶠ (hapS (I₁.oL (𝒞y Γ) (𝒞S σ)) δ) (oEq H m φ y (yL σ) δ)
      EH : {o₁ o₁' : Ob} → o₁ ≅ᶠ o₁' → H (I₁.⟦ 𝒞y Γ ⟧o δ') o₁ ≡ᶠ H (I₁.⟦ 𝒞y Δ ⟧o δ) o₁'
      EH Z = Hcong H m φ y Y (≅→≡ᶠ Z)
      ôs : (o' : Ob) (ô' : H (I₁.⟦ 𝒞y Δ ⟧o δ) o') → snd (I₁.⟦ 𝒞S (σ ↑o) ⟧S ((δ , o') , ô')) ≅ᶠ ô'
      ôs o' ô' = ≅ᶠ-tr (coe≅ᶠ _ _) (substh≅ H m φ y (apˢ (λ z → os (oso z)) (symˢ (yL σ))) reflˢ vh ((δ , o') , ô'))
      ôEq : {o₁ : Ob} {ô₁ : H (I₁.⟦ 𝒞y Γ ⟧o δ') o₁} {o' : Ob} (ô' : H (I₁.⟦ 𝒞y Δ ⟧o δ) o') → ô₁ ≅ᶠ ô'
          → ô₁ ≅ᶠ snd (I₁.⟦ 𝒞S (σ ↑o) ⟧S ((δ , o') , ô'))
      ôEq {o' = o'} ô' Ẑ = ≅ᶠ-tr Ẑ (≅ᶠ-sym (ôs o' ô'))
      Vto : (v v' : Ob) → v ≅ᶠ v' → I₁.⟦ t ⟧t x' v ≅ᶠ I₁.⟦ t ⟧t (I₁.⟦ σ ⟧S x) v'
      Vto v v' V = app≅ reflᶠ (λ z z' Z → apᶠ I₁.⟦ B ⟧T (pairD≡ (symᶠ W) Z)) (tm₁Coe H m φ y t W) V
      TBeqo : (v v' : Ob) → v ≅ᶠ v' → (z : H (I₁.⟦ 𝒞y Γ ⟧o δ') v) (z' : H (I₁.⟦ 𝒞y Δ ⟧o δ) v') → z ≅ᶠ z'
            → I₁.⟦ 𝒞T B ⟧T (((δ' , v) , z) , I₁.⟦ t ⟧t x' v)
              ≡ᶠ I₁.⟦ 𝒞T (B [ σ ↑o ]T) ⟧T (((δ , v') , z') , I₁.⟦ t ⟧t (I₁.⟦ σ ⟧S x) v')
      TBeqo v v' V z z' Z =
        apᶠ I₁.⟦ 𝒞T B ⟧T
            (pair3≡ δ' (≅→≡ᶠ V) (ôEq z' Z)
                    (≅ᶠ-tr (Vto v v' V)
                           (≅ᶠ-sym (coe≅ᶠ (subE H m φ y (σ ↑o) B ((δ , v') , z') (I₁.⟦ t ⟧t (I₁.⟦ σ ⟧S x) v'))
                                          (I₁.⟦ t ⟧t (I₁.⟦ σ ⟧S x) v')))))
      P̂to = ≅ᶠ-tr (≅ᶠ-sym (EvG.subG-β H m t σ (𝒞p Γ) (𝒞p Δ) (𝒞T (Πo B)) (𝒞S σ) (N₀ σ) (nat σ) (𝒞t t) δ))
                  (cP̂ (Πo[] {B = B} {σ}) (t [ σ ]t) δ)
      qT : WO {H = H} (EvW (EvS σ e)) p (snd (I₁.⟦ 𝒞S (σ ↑o) ⟧S ((δ , o) , ô))) ô₂ ≡ᶠ WO {H = H} (EvW e) p ô ô₂
      qT = WO3≡ {H = H} reflᶠ Y reflᶠ reflᶠ (EvWS σ e) (hᶠ reflᶠ reflᶠ) (ôs o ô) (hᶠ reflᶠ reflᶠ)
  Ev≈t (·[] {Γ} {Δ} {a} {b} {c} {s} {t} {σ}) {δ} {γ₂} {γᵣ} {ω} e =
    ≅ᶠ-tr (FL[]≅ (s · t) σ e)
    (≅ᶠ-tr (mLemmaΩG≅ H m φ y (o₁ a) (o₁ b) (o₁ c) (hapS (I₂.oL a σ) γ₂) (hapS (I₂.oL b σ) γ₂) (hapS (I₂.oL c σ) γ₂)
                      (trᶠ (hapS (I₁.oL (𝒞y Γ) (𝒞S σ)) δ) (oEq H m φ y (yL σ) δ))
                      (≅ᶠ-tr (tm₁Coe H m φ y s W) (cP₁ (hom[] {a = b} {b = c} {σ = σ}) (s [ σ ]t) x))
                      (≅ᶠ-tr (tm₁Coe H m φ y t W) (cP₁ (hom[] {a = a} {b = b} {σ = σ}) (t [ σ ]t) x))
                      (≅I H m φ y (wL σ a) δ) (≅I H m φ y (wL σ b) δ) (≅I H m φ y (wL σ c) δ)
                      (≅ᶠ-tr (≅ᶠ-sym (EvG.subG-β H m s σ (𝒞p Γ) (𝒞p Δ) (𝒞T (hom b c)) (𝒞S σ) (N₀ σ) (nat σ) (𝒞t s) δ))
                             (cP̂ (hom[] {a = b} {b = c} {σ = σ}) (s [ σ ]t) δ))
                      (≅ᶠ-tr (≅ᶠ-sym (EvG.subG-β H m t σ (𝒞p Γ) (𝒞p Δ) (𝒞T (hom a b)) (𝒞S σ) (N₀ σ) (nat σ) (𝒞t t) δ))
                             (cP̂ (hom[] {a = a} {b = b} {σ = σ}) (t [ σ ]t) δ))
                      (apᶠ (λ z → snd (fst z)) (hapS I₁.⟦ bL σ ⟧≈s δ))
                      (oᴿ a) (oᴿ b) (oᴿ c)
                      (cP₂ (hom[] {a = b} {b = c} {σ = σ}) (s [ σ ]t) γ₂)
                      (cP₂ (hom[] {a = a} {b = b} {σ = σ}) (t [ σ ]t) γ₂)
                      (≅ᶠ-tr (tmᴿCoe H m φ y s W (⟦ σ ⟧Sᴿ γᵣ)) (cPᵣ (hom[] {a = b} {b = c} {σ = σ}) (s [ σ ]t) γᵣ))
                      (≅ᶠ-tr (tmᴿCoe H m φ y t W (⟦ σ ⟧Sᴿ γᵣ)) (cPᵣ (hom[] {a = a} {b = b} {σ = σ}) (t [ σ ]t) γᵣ))
                      (fst≅Σ (λ i → snd (fst i) ≡ α₀ H m φ y) (λ i _ → snd i ≡ y) (hapS I₁.⟦ bL σ ⟧≈s δ) (baseES σ e))
                      (EvWS σ e) (oΩ≅ H m φ y a σ ω) (oΩ≅ H m φ y b σ ω) (oΩ≅ H m φ y c σ ω) (EvOL a σ e) (EvOL b σ e) (EvOL c σ e)
                      (cPω (hom[] {a = b} {b = c} {σ = σ}) (s [ σ ]t) ω)
                      (cPω (hom[] {a = a} {b = b} {σ = σ}) (t [ σ ]t) ω)
                      (≅ᶠ-tr (≅ᶠ-sym (FL[]≅ s σ e)) (≅ᶠ-sym (FLcoe≅ (hom[] {a = b} {b = c} {σ = σ}) (s [ σ ]t) e)))
                      (≅ᶠ-tr (≅ᶠ-sym (FL[]≅ t σ e)) (≅ᶠ-sym (FLcoe≅ (hom[] {a = a} {b = b} {σ = σ}) (t [ σ ]t) e))))
           (≅ᶠ-sym (FLcoe≅ (sym≈ (hom[] {a = a} {b = c} {σ = σ}))
                           (coe (hom[] {a = b} {b = c} {σ = σ}) (s [ σ ]t) · coe (hom[] {a = a} {b = b} {σ = σ}) (t [ σ ]t)) e)))
    where
      x = I₁.⟦ 𝒞p Δ ⟧S δ
      W : I₁.⟦ σ ⟧S x ≡ᶠ I₁.⟦ 𝒞p Γ ⟧S (I₁.⟦ 𝒞S σ ⟧S δ)
      W = symᶠ (hapS I₁.⟦ nat σ ⟧≈s δ)
      o₁ : (o : Obj Γ) → I₁.⟦ o ⟧o (I₁.⟦ 𝒞p Γ ⟧S (I₁.⟦ 𝒞S σ ⟧S δ)) ≡ᶠ I₁.⟦ o [ σ ]o ⟧o x
      o₁ o = trᶠ (apᶠ I₁.⟦ o ⟧o (symᶠ W)) (hapS (I₁.oL o σ) x)
      oᴿ : (o : Obj Γ) → ⟦ o ⟧oᴿ (coeCᴿ H m φ y W (⟦ σ ⟧Sᴿ γᵣ)) ≅ᶠ ⟦ o [ σ ]o ⟧oᴿ γᵣ
      oᴿ o = ≅ᶠ-tr (oᴿCoe H m φ y o W (⟦ σ ⟧Sᴿ γᵣ))
                   (≅ᶠ-tr (≅ᶠ-sym (coeO≅ (I₁.oL o σ) (I₂.oL o σ) (λ δ₁ δ₂ δᵣ → ⟦ o ⟧oᴿ (⟦ σ ⟧Sᴿ δᵣ)) x γ₂ γᵣ))
                          (≡→≅ᶠ (hap3 (oLᴿ o σ) x γ₂ γᵣ)))
  Ev≈t (Jcβ {Γ} {A} {a} {C} {D} {eD} {d}) {δ} {γ₂} {γᵣ} {ω} x =
    ≅ᶠ-tr (FL[]≅ (Jc C eD d) (reflV a) x)
    (≅ᶠ-tr (congE≅ (λ δ₁ γ₂₁ γᵣ₁ ω₁ e₁ → FL (Jc C eD d) {δ₁} {γ₂₁} {γᵣ₁} {ω₁} e₁) (PTrefl H m φ y a δ) reflᶠ
                   (coeCᴿ≅ H m φ y {Γ ▷ A ▷ IdV A a} (symᶠ (hapS I₁.⟦ nat (reflV a) ⟧≈s δ)) (⟦ reflV a ⟧Sᴿ γᵣ))
                   (hᶠ reflᶠ reflᶠ) (evR≅ (Jc C eD d) (jcV eD d) x))
    (≅ᶠ-tr (coeV≅ _ _)
    (≅ᶠ-tr (FLJ≅q C eD d _ _ _ _ _ refl refl refl refl (coeSymK (PV H m φ y a δ) refl) (coe≅ᶠ _ refl))
    (≅ᶠ-tr (FLJβ C eD d x _ _ _)
    (≅ᶠ-tr (coeV≅ (coeP eD d x) (FL d x)) (≅ᶠ-sym (FLcoe≅ eD d x)))))))
  Ev≈t (unlamo-ΠoC {Γ} {B} {B'} eB {s}) {(δ , o) , ô} {γ₂ , o₂} {γᵣ , p} {ω , ô₂} (e , qq) =
    ≅ᶠ-tr (FLunlamo≅ (coe (ΠoC eB) s) e o o₂ p ô ô₂ qq)
    (≅ᶠ-tr (unlamoΠoC≅ eB s e o o₂ p ô ô₂ qq)
    (≅ᶠ-tr (≅ᶠ-sym (FLunlamo≅ s e o o₂ p ô ô₂ qq))
           (≅ᶠ-sym (FLcoe≅ eB (unlamo s) {(δ , o) , ô} {γ₂ , o₂} {γᵣ , p} {ω , ô₂} (e , qq)))))
  -- unlam-ΠC: the coerced Π-evidence applied at the point (coeVΠ≅app6P,
  -- with the coercion abstract); its pointwise proof is written out here,
  -- as in Ev≈'s ΠC clause, so that its calls keep this clause's indices
  -- (a local function loses them), and the comparisons of
  -- the values are generic in the coerced values (F1, F2, Fᵣ, F̌, F̂), so
  -- that nothing unfolds the translation of ΠC.
  Ev≈t (unlam-ΠC {Γ} {A} {A'} {B} {B'} d eB e' {s}) {(δ , a₁') , â'} {γ₂ , a₂'} {γᵣ , aᵣ'} {ω , ǎ'} (e , eA') =
    ≅ᶠ-tr (FLunlam≅ (coe (ΠC d eB) s) e eA')
    (≅ᶠ-tr (coeVΠ≅app6P
               (coeP (ΠC d eB) s e) (hap I₁.⟦ d ⟧≈ x) (λ _ _ _ → hap I₂.⟦ d ⟧≈ γ₂)
               (λ _ _ Z₁ _ _ Z₂ → ERel Z₁ Z₂) (λ _ _ _ _ _ Z₂ _ _ _ → EΩ Z₂)
               (λ a₁ a₁' Z₁ _ _ _ _ _ _ _ _ _ → ETy a₁ a₁' Z₁)
               (λ _ _ Z₁ _ _ Z₂ _ _ Zᵣ _ _ Ž _ _ Ẑ → Ev≈ d e Z₁ Z₂ Zᵣ Ž Ẑ)
               (λ a₁ a₁' Z₁ a₂ a₂' Z₂ aᵣ aᵣ' Zᵣ ǎ ǎ' Ž â â' Ẑ eA eA' Zᴱ →
                  trᶠ {y = EvT B' (pairEvS (wk {A = A}) (coe ([]≈ {σ = wk {A = A}} d) (vz {Γ} {A})) (e , eA)
                                            (coeV (coeSubP d (wk {A = A}) (vz {Γ} {A}) (e , eA)) (FL (vz {Γ} {A}) (e , eA))))
                               (trRel H m φ y B' (Wρ a₁ â) (subE H m φ y ρ B' ((δ , a₁) , â) (coeᶠ (hap I₁.⟦ eB ⟧≈ (x , a₁)) (f₁ a₁)))
                                      (coeᶠ (hap5 ⟦ eB ⟧≈ᴿ (x , a₁) (γ₂ , a₂) (γᵣ , aᵣ) (f₁ a₁) (f₂ a₂)) (fᵣ a₁ a₂ aᵣ)))
                               (coeᶠ (hapΩ (Ω≈ eB) (γ₂ , a₂) (ω , ǎ) (f₂ a₂)) (f̌ a₂ ǎ))
                               (cT H m φ y eB ((δ , a₁) , â) (f₁ a₁) (f̂ a₁ â))}
                      (Ev≈ eB {(δ , a₁) , â} {γ₂ , a₂} {γᵣ , aᵣ} {ω , ǎ} (e , eA)
                           (≅ᶠ-sym (coe≅ᶠ (hap I₁.⟦ eB ⟧≈ (x , a₁)) (f₁ a₁)))
                           (≅ᶠ-sym (coe≅ᶠ (hap I₂.⟦ eB ⟧≈ (γ₂ , a₂)) (f₂ a₂)))
                           (≅ᶠ-sym (coe≅ᶠ (hap5 ⟦ eB ⟧≈ᴿ (x , a₁) (γ₂ , a₂) (γᵣ , aᵣ) (f₁ a₁) (f₂ a₂)) (fᵣ a₁ a₂ aᵣ)))
                           (≅ᶠ-sym (coe≅ᶠ (hapΩ (Ω≈ eB) (γ₂ , a₂) (ω , ǎ) (f₂ a₂)) (f̌ a₂ ǎ)))
                           (≅ᶠ-sym (cT≅ H m φ y eB ((δ , a₁) , â) (f₁ a₁) (f̂ a₁ â))))
                      (EvT≅ B' (δeqF a₁ a₁' Z₁ â â' Ẑ) (apᶠ (λ w → (γ₂ , w)) (c₂≡ Z₂))
                            (≅ᶠ-tr (coeCᴿ≅ H m φ y {Γ ▷ A'} (Wρ a₁ â) (⟦ ρ ⟧Sᴿ (γᵣ , aᵣ))) (pairᴿ≅' H m φ y A' γᵣ (c₁≡ Z₁) (c₂≡ Z₂) (cᵣ≅ Zᵣ)))
                            (cong2≅ (λ v (ṽ : ΩT A' ω v) → _,_ {B = λ w → ΩT A' w v} ω ṽ)
                                    (≅ᶠ-tr (coe≅ᶠ (hap I₂.⟦ []≈ {σ = wk {A = A}} d ⟧≈ (γ₂ , a₂)) a₂) Z₂) (≅ᶠ-tr (coe≅ᶠ _ ǎ) Ž))
                            (Σ≅D (apᶠ (λ r → EvC Γ δ γ₂ r ω) (≅→≡ᶠ (fstᴿ≅ H m φ y {A = A'} (Wρ a₁ â) (γᵣ , cᵣ a₁ a₂ aᵣ))))
                                 (λ z z' Z → EvT≅ A' reflᶠ reflᶠ (fstᴿ≅ H m φ y {A = A'} (Wρ a₁ â) (γᵣ , cᵣ a₁ a₂ aᵣ)) (hᶠ reflᶠ reflᶠ) Z
                                                  (≅ᶠ-tr (c₁≅ a₁ â) Z₁) (≅ᶠ-tr (coe≅ᶠ (hap I₂.⟦ []≈ {σ = wk {A = A}} d ⟧≈ (γ₂ , a₂)) a₂) Z₂)
                                                  (≅ᶠ-tr (sndᴿ≅ H m φ y {A = A'} (Wρ a₁ â) (γᵣ , cᵣ a₁ a₂ aᵣ)) (cᵣ≅ Zᵣ))
                                                  (≅ᶠ-tr (coe≅ᶠ _ ǎ) Ž) (≅ᶠ-tr (ĉ≅ a₁ â) Ẑ))
                                 (coeV≅ _ e) (≅ᶠ-tr (coeV≅ _ _) (≅ᶠ-tr (coeV≅ _ _) (≅ᶠ-tr (coeV≅ _ eA) Zᴱ))))
                            (≅ᶠ-tr (coe≅ᶠ (subE H m φ y ρ B' ((δ , a₁) , â) (coeᶠ (hap I₁.⟦ eB ⟧≈ (x , a₁)) (f₁ a₁))) _)
                                   (≅ᶠ-tr (coe≅ᶠ (hap I₁.⟦ eB ⟧≈ (x , a₁)) (f₁ a₁)) (F1 Pc₁ Z₁)))
                            (≅ᶠ-tr (coe≅ᶠ (hap I₂.⟦ eB ⟧≈ (γ₂ , a₂)) (f₂ a₂)) (F2 Pc₂ Z₂))
                            (≅ᶠ-tr (≅ᶠ-sym (trRel≅ H m φ y B' (Wρ a₁ â) (subE H m φ y ρ B' ((δ , a₁) , â) (coeᶠ (hap I₁.⟦ eB ⟧≈ (x , a₁)) (f₁ a₁))) _))
                                   (≅ᶠ-tr (coe≅ᶠ (hap5 ⟦ eB ⟧≈ᴿ (x , a₁) (γ₂ , a₂) (γᵣ , aᵣ) (f₁ a₁) (f₂ a₂)) (fᵣ a₁ a₂ aᵣ))
                                          (Fᵣ Pc₁ Pc₂ Pcᵣ Z₁ Z₂ Zᵣ)))
                            (≅ᶠ-tr (coe≅ᶠ (hapΩ (Ω≈ eB) (γ₂ , a₂) (ω , ǎ) (f₂ a₂)) (f̌ a₂ ǎ)) (F̌ Pc₂ Pcω Z₂ Ž))
                            (≅ᶠ-tr (cT≅ H m φ y eB ((δ , a₁) , â) (f₁ a₁) (f̂ a₁ â)) (F̂ Pc₁ Pĉ Z₁ Ẑ))))
               (FL s e) a₁' a₂' aᵣ' ǎ' â' eA' Zb₁ Zb₂ Zc Zǎ Zb̂ (coe≅ᶠ QE eA'))
    (≅ᶠ-tr (cong11≅ (λ (δ₁ : I₁.⟦ 𝒞C Γ ⟧C) (γ₂₁ : I₂.⟦ Γ ⟧C) (γᵣ₁ : ⟦ Γ ⟧Cᴿ (I₁.⟦ 𝒞p Γ ⟧S δ₁) γ₂₁) (ω₁ : ΩC Γ γ₂₁)
                         (e₁ : EvC Γ δ₁ γ₂₁ γᵣ₁ ω₁)
                         (b₁ : I₁.⟦ A ⟧T (I₁.⟦ 𝒞p Γ ⟧S δ₁)) (b₂ : I₂.⟦ A ⟧T γ₂₁) (bᵣ : ⟦ A ⟧Tᴿ γᵣ₁ b₁ b₂) (b̌ : ΩT A ω₁ b₂)
                         (b̂ : I₁.⟦ 𝒞T A ⟧T (δ₁ , b₁)) (bE : EvT A e₁ bᵣ b̌ b̂) → FL s {δ₁} {γ₂₁} {γᵣ₁} {ω₁} e₁ b₁ b₂ bᵣ b̌ b̂ bE)
                   (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ)
                   (≅ᶠ-sym (fstᴿ≅ H m φ y {A = A} _ _))
                   (hᶠ reflᶠ reflᶠ)
                   (≅ᶠ-sym (coeV≅ _ e))
                   (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ)
                   (≅ᶠ-tr Zc (≅ᶠ-sym (≅ᶠ-tr (sndᴿ≅ H m φ y {A = A} _ _)
                                             (≅ᶠ-sym (cPᵣ ([]≈ {σ = wk {A = A'}} (sym≈ d)) (vz {Γ} {A'}) (γᵣ , aᵣ'))))))
                   (hᶠ reflᶠ reflᶠ)
                   (hᶠ reflᶠ reflᶠ)
                   (≅ᶠ-tr (coe≅ᶠ QE eA')
                          (≅ᶠ-sym (≅ᶠ-tr (coeV≅ _ _)
                                         (≅ᶠ-tr (FLcoe≅ ([]≈ {σ = wk {A = A'}} (sym≈ d)) (vz {Γ} {A'}) (e , eA'))
                                                (EvTrG≅ _ _ _ _ _))))))
    (≅ᶠ-tr (≅ᶠ-sym (FLunlam≅ s _ _))
    (≅ᶠ-tr (≅ᶠ-sym (FL[]≅ (unlam s) (_,_ {A = A} (wk {A = A'}) (coe ([]≈ {σ = wk {A = A'}} (sym≈ d)) (vz {Γ} {A'}))) (e , eA')))
           (≅ᶠ-sym (FLcoe≅ e' (unlam s [ _,_ {A = A} (wk {A = A'}) (coe ([]≈ {σ = wk {A = A'}} (sym≈ d)) (vz {Γ} {A'})) ]t) (e , eA')))))))
    where
      x = I₁.⟦ 𝒞p Γ ⟧S δ
      ρ : Sub (Γ ▷ A) (Γ ▷ A')
      ρ = _,_ {A = A'} (wk {A = A}) (coe ([]≈ {σ = wk {A = A}} d) (vz {Γ} {A}))
      pt : (v : I₁.⟦ A ⟧T x) → I₁.⟦ 𝒞T A ⟧T (δ , v) → I₁.⟦ 𝒞C (Γ ▷ A) ⟧C
      pt v z = (δ , v) , z
      Wρ : (v : I₁.⟦ A ⟧T x) (z : I₁.⟦ 𝒞T A ⟧T (δ , v))
         → I₁.⟦ ρ ⟧S (I₁.⟦ 𝒞p (Γ ▷ A) ⟧S (pt v z)) ≡ᶠ I₁.⟦ 𝒞p (Γ ▷ A') ⟧S (I₁.⟦ 𝒞S ρ ⟧S (pt v z))
      Wρ v z = symᶠ (hapS I₁.⟦ nat ρ ⟧≈s (pt v z))
      c₁≡ : {v : I₁.⟦ A ⟧T x} {v' : I₁.⟦ A' ⟧T x} → v ≅ᶠ v' → coeᶠ (hap I₁.⟦ []≈ {σ = wk {A = A}} d ⟧≈ (x , v)) v ≡ᶠ v'
      c₁≡ {v} V = ≅→≡ᶠ (≅ᶠ-tr (coe≅ᶠ (hap I₁.⟦ []≈ {σ = wk {A = A}} d ⟧≈ (x , v)) v) V)
      c₂≡ : {z : I₂.⟦ A ⟧T γ₂} {z' : I₂.⟦ A' ⟧T γ₂} → z ≅ᶠ z' → coeᶠ (hap I₂.⟦ []≈ {σ = wk {A = A}} d ⟧≈ (γ₂ , z)) z ≡ᶠ z'
      c₂≡ {z} Z = ≅→≡ᶠ (≅ᶠ-tr (coe≅ᶠ (hap I₂.⟦ []≈ {σ = wk {A = A}} d ⟧≈ (γ₂ , z)) z) Z)
      cᵣ : (v : I₁.⟦ A ⟧T x) (z : I₂.⟦ A ⟧T γ₂) (w : ⟦ A ⟧Tᴿ γᵣ v z) → ⟦ A' ⟧Tᴿ γᵣ _ _
      cᵣ v z w = coeᶠ (hap5 ⟦ []≈ {σ = wk {A = A}} d ⟧≈ᴿ (x , v) (γ₂ , z) (γᵣ , w) v z) w
      cᵣ≅ : {v : I₁.⟦ A ⟧T x} {z : I₂.⟦ A ⟧T γ₂} {w : ⟦ A ⟧Tᴿ γᵣ v z} {v' : I₁.⟦ A' ⟧T x} {z' : I₂.⟦ A' ⟧T γ₂}
            {w' : ⟦ A' ⟧Tᴿ γᵣ v' z'} → w ≅ᶠ w' → cᵣ v z w ≅ᶠ w'
      cᵣ≅ {v} {z} {w} Wz = ≅ᶠ-tr (coe≅ᶠ (hap5 ⟦ []≈ {σ = wk {A = A}} d ⟧≈ᴿ (x , v) (γ₂ , z) (γᵣ , w) v z) w) Wz
      c₁≅ : (v : I₁.⟦ A ⟧T x) (z : I₁.⟦ 𝒞T A ⟧T (δ , v)) → snd (fst (I₁.⟦ 𝒞S ρ ⟧S (pt v z))) ≅ᶠ v
      c₁≅ v z = ≅ᶠ-tr (sndEq (hapS I₁.⟦ nat ρ ⟧≈s (pt v z))) (coe≅ᶠ (hap I₁.⟦ []≈ {σ = wk {A = A}} d ⟧≈ (x , v)) v)
      ĉ≅ : (v : I₁.⟦ A ⟧T x) (z : I₁.⟦ 𝒞T A ⟧T (δ , v)) → snd (I₁.⟦ 𝒞S ρ ⟧S (pt v z)) ≅ᶠ z
      ĉ≅ v z = ρĉ≅ H m φ y d δ v z
      δeqF : (v : I₁.⟦ A ⟧T x) (v' : I₁.⟦ A' ⟧T x) → v ≅ᶠ v' → (z : I₁.⟦ 𝒞T A ⟧T (δ , v)) (z' : I₁.⟦ 𝒞T A' ⟧T (δ , v'))
           → z ≅ᶠ z' → I₁.⟦ 𝒞S ρ ⟧S (pt v z) ≡ᶠ ((δ , v') , z')
      δeqF v v' V z z' Z = pair2≡ δ (≅→≡ᶠ (≅ᶠ-tr (c₁≅ v z) V)) (≅ᶠ-tr (ĉ≅ v z) Z)
      ERel : {a₁ : I₁.⟦ A ⟧T x} {a₁' : I₁.⟦ A' ⟧T x} {a₂ : I₂.⟦ A ⟧T γ₂} {a₂' : I₂.⟦ A' ⟧T γ₂}
           → a₁ ≅ᶠ a₁' → a₂ ≅ᶠ a₂' → ⟦ A ⟧Tᴿ γᵣ a₁ a₂ ≡ᶠ ⟦ A' ⟧Tᴿ γᵣ a₁' a₂'
      ERel {a₁} {_} {a₂} Z₁ Z₂ =
        trᶠ (hap5 ⟦ d ⟧≈ᴿ x γ₂ γᵣ a₁ a₂)
            (relEq≅ H m φ y A' reflᶠ (hᶠ reflᶠ reflᶠ) (≅ᶠ-tr (coe≅ᶠ (hap I₁.⟦ d ⟧≈ x) a₁) Z₁) (≅ᶠ-tr (coe≅ᶠ (hap I₂.⟦ d ⟧≈ γ₂) a₂) Z₂))
      EΩ : {z : I₂.⟦ A ⟧T γ₂} {z' : I₂.⟦ A' ⟧T γ₂} → z ≅ᶠ z' → ΩT A ω z ≡ᶠ ΩT A' ω z'
      EΩ {z} Z = trᶠ (hapΩ (Ω≈ d) γ₂ ω z) (apᶠ (ΩT A' ω) (≅→≡ᶠ (≅ᶠ-tr (coe≅ᶠ (hap I₂.⟦ d ⟧≈ γ₂) z) Z)))
      ETy : (a₁ : I₁.⟦ A ⟧T x) (a₁' : I₁.⟦ A' ⟧T x) → a₁ ≅ᶠ a₁' → I₁.⟦ 𝒞T A ⟧T (δ , a₁) ≡ᶠ I₁.⟦ 𝒞T A' ⟧T (δ , a₁')
      ETy a₁ a₁' Z₁ = trᶠ (cTy H m φ y d δ a₁) (apᶠ (λ w → I₁.⟦ 𝒞T A' ⟧T (δ , w)) (≅→≡ᶠ (≅ᶠ-tr (coe≅ᶠ (hap I₁.⟦ d ⟧≈ x) a₁) Z₁)))
      CB₁ : (v : I₁.⟦ A ⟧T x) (v' : I₁.⟦ A' ⟧T x) → v ≅ᶠ v' → I₁.⟦ B ⟧T (x , v) ≡ᶠ I₁.⟦ B' ⟧T (x , v')
      CB₁ v v' V = trᶠ (hap I₁.⟦ eB ⟧≈ (x , v)) (apᶠ (λ w → I₁.⟦ B' ⟧T (x , w)) (c₁≡ V))
      CB₂ : (z : I₂.⟦ A ⟧T γ₂) (z' : I₂.⟦ A' ⟧T γ₂) → z ≅ᶠ z' → I₂.⟦ B ⟧T (γ₂ , z) ≡ᶠ I₂.⟦ B' ⟧T (γ₂ , z')
      CB₂ z z' Z = trᶠ (hap I₂.⟦ eB ⟧≈ (γ₂ , z)) (apᶠ (λ w → I₂.⟦ B' ⟧T (γ₂ , w)) (c₂≡ Z))
      f₁ = I₁.⟦ s ⟧t (I₁.⟦ 𝒞p Γ ⟧S δ)
      f₂ = I₂.⟦ s ⟧t γ₂
      fᵣ = ⟦ s ⟧tᴿ γᵣ
      f̌ = Ωt s ω
      f̂ = I₁.⟦ 𝒞t s ⟧t δ
      Pc₁ = cP₁ (ΠC d eB) s (I₁.⟦ 𝒞p Γ ⟧S δ)
      Pc₂ = cP₂ (ΠC d eB) s γ₂
      Pcᵣ = cPᵣ (ΠC d eB) s γᵣ
      Pcω = cPω (ΠC d eB) s ω
      Pĉ = cP̂ (ΠC d eB) s δ
      -- The values' comparisons, generic in the coerced values (so that
      -- nothing here unfolds the translation of ΠC).
      F1 : {g₁ : I₁.⟦ Π A' B' ⟧T (I₁.⟦ 𝒞p Γ ⟧S δ)} → f₁ ≅ᶠ g₁ → {v : I₁.⟦ A ⟧T x} {v' : I₁.⟦ A' ⟧T x} → v ≅ᶠ v' → f₁ v ≅ᶠ g₁ v'
      F1 {g₁} P₁ V = app≅ {f = f₁} {g = g₁} (hap I₁.⟦ d ⟧≈ x) CB₁ P₁ V
      F2 : {g₂ : I₂.⟦ Π A' B' ⟧T γ₂} → f₂ ≅ᶠ g₂ → {z : I₂.⟦ A ⟧T γ₂} {z' : I₂.⟦ A' ⟧T γ₂} → z ≅ᶠ z' → f₂ z ≅ᶠ g₂ z'
      F2 {g₂} P₂ Z = app≅ {f = f₂} {g = g₂} (hap I₂.⟦ d ⟧≈ γ₂) CB₂ P₂ Z
      Fᵣ : {g₁ : I₁.⟦ Π A' B' ⟧T (I₁.⟦ 𝒞p Γ ⟧S δ)} {g₂ : I₂.⟦ Π A' B' ⟧T γ₂} {gᵣ : ⟦ Π A' B' ⟧Tᴿ γᵣ g₁ g₂}
         → f₁ ≅ᶠ g₁ → f₂ ≅ᶠ g₂ → fᵣ ≅ᶠ gᵣ
         → {a₁ : I₁.⟦ A ⟧T x} {a₁' : I₁.⟦ A' ⟧T x} {a₂ : I₂.⟦ A ⟧T γ₂} {a₂' : I₂.⟦ A' ⟧T γ₂}
           {aᵣ : ⟦ A ⟧Tᴿ γᵣ a₁ a₂} {aᵣ' : ⟦ A' ⟧Tᴿ γᵣ a₁' a₂'}
         → a₁ ≅ᶠ a₁' → a₂ ≅ᶠ a₂' → aᵣ ≅ᶠ aᵣ' → fᵣ a₁ a₂ aᵣ ≅ᶠ gᵣ a₁' a₂' aᵣ'
      Fᵣ {g₁} {g₂} {gᵣ} P₁ P₂ Pᵣ {a₁} {a₁'} {a₂} {a₂'} {aᵣ} {aᵣ'} Z₁ Z₂ Zᵣ =
          app≅ {f = fᵣ a₁ a₂} {g = gᵣ a₁' a₂'} (ERel Z₁ Z₂) (λ w w' Wz → CBᵣ w w' Z₁ Z₂ Wz)
               (app≅ {f = fᵣ a₁} {g = gᵣ a₁'} (hap I₂.⟦ d ⟧≈ γ₂)
                     (λ z z' Z → Π≅ (ERel Z₁ Z) λ w w' Wz → CBᵣ w w' Z₁ Z Wz)
                     (app≅ {f = fᵣ} {g = gᵣ} (hap I₁.⟦ d ⟧≈ x)
                           (λ v v' V → Π≅ (hap I₂.⟦ d ⟧≈ γ₂) λ z z' Z → Π≅ (ERel V Z) λ w w' Wz → CBᵣ w w' V Z Wz)
                           Pᵣ Z₁) Z₂) Zᵣ
        where
          CBᵣ : {v : I₁.⟦ A ⟧T x} {v' : I₁.⟦ A' ⟧T x} {z : I₂.⟦ A ⟧T γ₂} {z' : I₂.⟦ A' ⟧T γ₂}
                (w : ⟦ A ⟧Tᴿ γᵣ v z) (w' : ⟦ A' ⟧Tᴿ γᵣ v' z') → v ≅ᶠ v' → z ≅ᶠ z' → w ≅ᶠ w'
              → ⟦ B ⟧Tᴿ {x , v} {γ₂ , z} (γᵣ , w) (f₁ v) (f₂ z) ≡ᶠ ⟦ B' ⟧Tᴿ {x , v'} {γ₂ , z'} (γᵣ , w') (g₁ v') (g₂ z')
          CBᵣ {v} {_} {z} w w' V Z Wz =
            trᶠ (hap5 ⟦ eB ⟧≈ᴿ (x , v) (γ₂ , z) (γᵣ , w) (f₁ v) (f₂ z))
                (relEq≅₂ H m φ y B' (apᶠ (λ u → (x , u)) (c₁≡ V)) (apᶠ (λ u → (γ₂ , u)) (c₂≡ Z))
                         (pairᴿ≅' H m φ y A' γᵣ (c₁≡ V) (c₂≡ Z) (cᵣ≅ Wz))
                         (≅ᶠ-tr (coe≅ᶠ (hap I₁.⟦ eB ⟧≈ (x , v)) (f₁ v)) (F1 P₁ V))
                         (≅ᶠ-tr (coe≅ᶠ (hap I₂.⟦ eB ⟧≈ (γ₂ , z)) (f₂ z)) (F2 P₂ Z)))
      F̌ : {g₂ : I₂.⟦ Π A' B' ⟧T γ₂} {ǧ : ΩT (Π A' B') ω g₂} → f₂ ≅ᶠ g₂ → f̌ ≅ᶠ ǧ
         → {z : I₂.⟦ A ⟧T γ₂} {z' : I₂.⟦ A' ⟧T γ₂} {ž : ΩT A ω z} {ž' : ΩT A' ω z'} → z ≅ᶠ z' → ž ≅ᶠ ž' → f̌ z ž ≅ᶠ ǧ z' ž'
      F̌ {g₂} {ǧ} P₂ P̌ {z} {z'} {ž} {ž'} Z Ž =
          app≅ {f = f̌ z} {g = ǧ z'} (EΩ Z) (λ w w' Wz → CBω z z' Z w w' Wz)
               (app≅ {f = f̌} {g = ǧ} (hap I₂.⟦ d ⟧≈ γ₂) (λ v v' V → Π≅ (EΩ V) λ w w' Wz → CBω v v' V w w' Wz) P̌ Z) Ž
        where
          CBω : (v : I₂.⟦ A ⟧T γ₂) (v' : I₂.⟦ A' ⟧T γ₂) → v ≅ᶠ v' → (w : ΩT A ω v) (w' : ΩT A' ω v') → w ≅ᶠ w'
              → ΩT B {γ₂ , v} (ω , w) (f₂ v) ≡ᶠ ΩT B' {γ₂ , v'} (ω , w') (g₂ v')
          CBω v v' V w w' Wz =
            trᶠ (hapΩ (Ω≈ eB) (γ₂ , v) (ω , w) (f₂ v))
                (ΩTEq H m φ y B' (apᶠ (λ u → (γ₂ , u)) (c₂≡ V))
                      (cong2≅ (λ u (ũ : ΩT A' ω u) → _,_ {B = λ w₀ → ΩT A' w₀ u} ω ũ)
                              (≅ᶠ-tr (coe≅ᶠ (hap I₂.⟦ []≈ {σ = wk {A = A}} d ⟧≈ (γ₂ , v)) v) V) (≅ᶠ-tr (coe≅ᶠ _ w) Wz))
                      (≅ᶠ-tr (coe≅ᶠ (hap I₂.⟦ eB ⟧≈ (γ₂ , v)) (f₂ v)) (F2 P₂ V)))
      F̂ : {g₁ : I₁.⟦ Π A' B' ⟧T (I₁.⟦ 𝒞p Γ ⟧S δ)} {ĝ : I₁.⟦ 𝒞T (Π A' B') ⟧T (δ , g₁)} → f₁ ≅ᶠ g₁ → f̂ ≅ᶠ ĝ
         → {a₁ : I₁.⟦ A ⟧T x} {a₁' : I₁.⟦ A' ⟧T x} {â : I₁.⟦ 𝒞T A ⟧T (δ , a₁)} {â' : I₁.⟦ 𝒞T A' ⟧T (δ , a₁')}
         → a₁ ≅ᶠ a₁' → â ≅ᶠ â' → f̂ a₁ â ≅ᶠ ĝ a₁' â'
      F̂ {g₁} {ĝ} P₁ P̂ {a₁} {a₁'} {â} {â'} Z₁ Ẑ =
          app≅ {f = f̂ a₁} {g = ĝ a₁'} (ETy a₁ a₁' Z₁) (λ z z' Z → CB̂ a₁ a₁' Z₁ z z' Z)
               (app≅ {f = f̂} {g = ĝ} (hap I₁.⟦ d ⟧≈ x) (λ v v' V → Π≅ (ETy v v' V) λ z z' Z → CB̂ v v' V z z' Z) P̂ Z₁) Ẑ
        where
          CB̂ : (v : I₁.⟦ A ⟧T x) (v' : I₁.⟦ A' ⟧T x) → v ≅ᶠ v' → (z : I₁.⟦ 𝒞T A ⟧T (δ , v)) (z' : I₁.⟦ 𝒞T A' ⟧T (δ , v'))
             → z ≅ᶠ z' → I₁.⟦ 𝒞T B ⟧T (pt v z , f₁ v) ≡ᶠ I₁.⟦ 𝒞T B' ⟧T (((δ , v') , z') , g₁ v')
          CB̂ v v' V z z' Z =
            trᶠ (cTy H m φ y eB (pt v z) (f₁ v))
                (apᶠ I₁.⟦ 𝒞T B' ⟧T
                     (pairD≡ (δeqF v v' V z z' Z)
                             (≅ᶠ-tr (coe≅ᶠ (subE H m φ y ρ B' (pt v z) (coeᶠ (hap I₁.⟦ eB ⟧≈ (x , v)) (f₁ v))) _)
                                    (≅ᶠ-tr (coe≅ᶠ (hap I₁.⟦ eB ⟧≈ (x , v)) (f₁ v)) (F1 P₁ V)))))
      ρim = I₁.⟦ 𝒞S (_,_ {A = A} (wk {A = A'}) (coe ([]≈ {σ = wk {A = A'}} (sym≈ d)) (vz {Γ} {A'}))) ⟧S ((δ , a₁') , â')
      k₁ = snd (fst ρim)
      k₂ = I₂.⟦ coe ([]≈ {σ = wk {A = A'}} (sym≈ d)) (vz {Γ} {A'}) ⟧t (γ₂ , a₂')
      k̂ = snd ρim
      Zb₁ = ρc₁≅ H m φ y (sym≈ d) δ a₁' â'
      Zb₂ = coe≅ᶠ (hap I₂.⟦ []≈ {σ = wk {A = A'}} (sym≈ d) ⟧≈ (γ₂ , a₂')) a₂'
      Zb̂ = ρĉ≅ H m φ y (sym≈ d) δ a₁' â'
      Zǎ = ≅ᶠ-sym (cPω ([]≈ {σ = wk {A = A'}} (sym≈ d)) (vz {Γ} {A'}) {γ₂ , a₂'} (ω , ǎ'))
      kᵣ = coeᶠ (symᶠ (ERel Zb₁ Zb₂)) aᵣ'
      Zc = coe≅ᶠ (symᶠ (ERel Zb₁ Zb₂)) aᵣ'
      QE = symᶠ (Ev≈ d e Zb₁ Zb₂ Zc Zǎ Zb̂)
  Ev≈t (JN {e₀ = e₀} {d = d} {e₀' = e₀'} {d' = d'} {σ = σ} eA ea X Y eC eD ed) e = EvJN (JN {e₀ = e₀} {d = d} {e₀' = e₀'} {d' = d'} {σ = σ} eA ea X Y eC eD ed) (jnw {e₀ = e₀} {d = d} {e₀' = e₀'} {d' = d'} {σ = σ} eA ea X Y eC eD ed) e

  pairEvS≅ {Δ} {A = A} σ t {δ} {γ₂} {γᵣ} e x =
    pairEv≅ A (⟦ σ ⟧Sᴿ γᵣ) (⟦ t ⟧tᴿ γᵣ) (symᶠ (hapS I₁.⟦ nat (σ , t) ⟧≈s δ))
            (symᶠ (hapS I₁.⟦ nat σ ⟧≈s δ))
            (hap I₁.⟦ []≈ {σ = wk {A = A [ σ ]T [ 𝒞p Δ ]T}} (N₀ σ {A = A}) ⟧≈ (δ , I₁.⟦ t ⟧t (I₁.⟦ 𝒞p Δ ⟧S δ)))
            (coeIrr H m φ y _ (hap I₁.⟦ N₀ σ {A = A} ⟧≈ δ) (I₁.⟦ t ⟧t (I₁.⟦ 𝒞p Δ ⟧S δ))) (≅ᶠ-sym (coe≅ᶠ _ _)) (EvS σ e) x

  pairEvSFst≅ σ t e x = coeV≅ _ _

  pairEvSSnd≅ {Δ} {A = A} σ t {δ} {γ₂} {γᵣ} e x =
    pairEvSnd≅ A (⟦ σ ⟧Sᴿ γᵣ) (⟦ t ⟧tᴿ γᵣ) (symᶠ (hapS I₁.⟦ nat (σ , t) ⟧≈s δ))
               (symᶠ (hapS I₁.⟦ nat σ ⟧≈s δ))
               (hap I₁.⟦ []≈ {σ = wk {A = A [ σ ]T [ 𝒞p Δ ]T}} (N₀ σ {A = A}) ⟧≈ (δ , I₁.⟦ t ⟧t (I₁.⟦ 𝒞p Δ ⟧S δ)))
               (coeIrr H m φ y _ (hap I₁.⟦ N₀ σ {A = A} ⟧≈ δ) (I₁.⟦ t ⟧t (I₁.⟦ 𝒞p Δ ⟧S δ))) (≅ᶠ-sym (coe≅ᶠ _ _)) (EvS σ e) x

  EvS∘≅ {Γ} {Δ} σ τ {δ} {γ₂} {γᵣ} {ω} e = coe≅ᶠ (apᶠ (λ r → EvC Γ _ _ r (ΩS σ (ΩS τ ω))) (ptS H m φ y σ τ δ γᵣ)) (EvS σ (EvS τ e))

  EvS,o≅ σ a {δ} {γ₂} {γᵣ} {ω} e =
    coe≅ᶠ (apᶠ (λ r → EvC _ _ _ r (ΩS σ ω)) (fstCoe H m φ y (symᶠ (hapS I₁.⟦ nat (σ ,o a) ⟧≈s δ)) (symᶠ (hapS I₁.⟦ nat σ ⟧≈s δ))
                                                    (⟦ σ ⟧Sᴿ γᵣ) (⟦ a ⟧oᴿ γᵣ)))
          (EvS σ e)

  baseES id e = hᶠ reflᶠ reflᶠ
  baseES ε e = hᶠ reflᶠ reflᶠ
  baseES {Γ = Γ} (σ ∘ τ) {δ} {γ₂} {γᵣ} {ω} e =
    ≅ᶠ-tr (congE≅ (λ δ₁ γ₂₁ γᵣ₁ ω₁ e₁ → baseE Γ {δ₁} {γ₂₁} {γᵣ₁} {ω₁} e₁) reflᶠ reflᶠ (≅ᶠ-sym (≡→≅ᶠ (ptS H m φ y σ τ δ γᵣ)))
                  (hᶠ reflᶠ reflᶠ) (EvS∘≅ σ τ e))
          (≅ᶠ-tr (baseES σ (EvS τ e)) (baseES τ e))
  baseES wk (e , _) = hᶠ reflᶠ reflᶠ
  baseES wko (e , _) = hᶠ reflᶠ reflᶠ
  baseES {Γ = Γ ▷ A} (σ , t) {δ} {γ₂} {γᵣ} e =
    ≅ᶠ-tr (congE≅ (λ δ₁ γ₂₁ γᵣ₁ ω₁ e₁ → baseE Γ {δ₁} {γ₂₁} {γᵣ₁} {ω₁} e₁) reflᶠ reflᶠ
                  (≅ᶠ-tr (fstᴿ≅ H m φ y {A = A} (symᶠ (hapS I₁.⟦ nat (σ , t) ⟧≈s δ)) (⟦ σ ⟧Sᴿ γᵣ , ⟦ t ⟧tᴿ γᵣ))
                         (≅ᶠ-sym (coeCᴿ≅ H m φ y {Γ} (symᶠ (hapS I₁.⟦ nat σ ⟧≈s δ)) (⟦ σ ⟧Sᴿ γᵣ))))
                  (hᶠ reflᶠ reflᶠ)
                  (coeV≅ (pairP₁ A (⟦ σ ⟧Sᴿ γᵣ) (⟦ t ⟧tᴿ γᵣ) (symᶠ (hapS I₁.⟦ nat (σ , t) ⟧≈s δ))
                                 (symᶠ (hapS I₁.⟦ nat σ ⟧≈s δ)))
                         (EvS σ e)))
          (baseES σ e)
  baseES {Γ = Γ ▷o} (σ ,o a) {δ} {γ₂} {γᵣ} e =
    ≅ᶠ-tr (congE≅ (λ δ₁ γ₂₁ γᵣ₁ ω₁ e₁ → baseE Γ {δ₁} {γ₂₁} {γᵣ₁} {ω₁} e₁) reflᶠ reflᶠ
                  (≅ᶠ-sym (≡→≅ᶠ (fstCoe H m φ y (symᶠ (hapS I₁.⟦ nat (σ ,o a) ⟧≈s δ)) (symᶠ (hapS I₁.⟦ nat σ ⟧≈s δ))
                                        (⟦ σ ⟧Sᴿ γᵣ) (⟦ a ⟧oᴿ γᵣ))))
                  (hᶠ reflᶠ reflᶠ) (EvS,o≅ σ a e))
          (baseES σ e)
  baseES (_↑ {Γ} {A = A} σ) {(δ , a₁) , â} {γ₂ , a₂} {γᵣ , aᵣ} {ω , ǎ} (e , eA) =
    ≅ᶠ-tr (congE≅ (λ δ₁ γ₂₁ γᵣ₁ ω₁ e₁ → baseE Γ {δ₁} {γ₂₁} {γᵣ₁} {ω₁} e₁) reflᶠ reflᶠ
                  (≅ᶠ-tr (fstᴿ≅ H m φ y {A = A} (symᶠ (hapS I₁.⟦ nat (_↑ {A = A} σ) ⟧≈s ((δ , a₁) , â))) (⟦ σ ⟧Sᴿ γᵣ , aᵣ))
                         (≅ᶠ-sym (coeCᴿ≅ H m φ y {Γ} (symᶠ (hapS I₁.⟦ nat σ ⟧≈s δ)) (⟦ σ ⟧Sᴿ γᵣ))))
                  (hᶠ reflᶠ reflᶠ)
                  (coeV≅ (pairP₁ A (⟦ σ ⟧Sᴿ γᵣ) aᵣ (symᶠ (hapS I₁.⟦ nat (_↑ {A = A} σ) ⟧≈s ((δ , a₁) , â)))
                                 (symᶠ (hapS I₁.⟦ nat σ ⟧≈s δ)))
                         (EvS σ e)))
          (baseES σ e)
  baseES (_↑o {Γ} σ) {(δ , o) , ô} {γ₂ , o₂} {γᵣ , p} {ω , ô₂} (e , q) =
    ≅ᶠ-tr (congE≅ (λ δ₁ γ₂₁ γᵣ₁ ω₁ e₁ → baseE Γ {δ₁} {γ₂₁} {γᵣ₁} {ω₁} e₁) reflᶠ reflᶠ
                  (≅ᶠ-sym (≡→≅ᶠ (fstCoe H m φ y (symᶠ (hapS I₁.⟦ nat (σ ↑o) ⟧≈s ((δ , o) , ô))) (symᶠ (hapS I₁.⟦ nat σ ⟧≈s δ))
                                        (⟦ σ ⟧Sᴿ γᵣ) p)))
                  (hᶠ reflᶠ reflᶠ)
                  (coe≅ᶠ (apᶠ (λ r → EvC _ _ _ r (ΩS σ ω)) (fstCoe H m φ y (symᶠ (hapS I₁.⟦ nat (σ ↑o) ⟧≈s ((δ , o) , ô)))
                                                                    (symᶠ (hapS I₁.⟦ nat σ ⟧≈s δ)) (⟦ σ ⟧Sᴿ γᵣ) p))
                         (EvS σ e)))
          (baseES σ e)
  baseES {Γ} (reflV {A = A} a) {δ} {γ₂} {γᵣ} {ω} e =
    congE≅ (λ δ₁ γ₂₁ γᵣ₁ ω₁ e₁ → baseE (Γ ▷ A) {δ₁} {γ₂₁} {γᵣ₁} {ω₁} e₁) reflᶠ reflᶠ
           (fstᴿ≅ H m φ y {A = IdV A a} (symᶠ (hapS I₁.⟦ nat (reflV a) ⟧≈s δ)) ((γᵣ , ⟦ a ⟧tᴿ γᵣ) , refl))
           (hᶠ reflᶠ reflᶠ)
           (coeV≅ (pairP₁ (IdV A a) {δ' = (δ , I₁.⟦ a ⟧t (I₁.⟦ 𝒞p Γ ⟧S δ)) , I₁.⟦ 𝒞t a ⟧t δ} (γᵣ , ⟦ a ⟧tᴿ γᵣ) refl
                          (symᶠ (hapS I₁.⟦ nat (reflV a) ⟧≈s δ)) reflᶠ)
                  (e , FL a e))

  EvWb ε e = hᶠ reflᶠ reflᶠ
  EvWb (Γ ▷ A) (e , _) = EvWb Γ e
  EvWb (Γ ▷o) (e , _) = EvWb Γ e

  EvWS {Δ} {Γ} σ {δ} e =
    ≅ᶠ-tr (≅ᶠ-sym (EvWb Γ (EvS σ e)))
          (≅ᶠ-tr (snd≅Σ (λ i → snd (fst i) ≡ α₀ H m φ y) (λ i _ → snd i ≡ y) (hapS I₁.⟦ bL σ ⟧≈s δ) (baseES σ e))
                 (EvWb Δ e))

  EvOL x id e = hᶠ reflᶠ reflᶠ
  EvOL () ε e
  EvOL x (σ ∘ τ) {δ} {γ₂} {γᵣ} {ω} e =
    ≅ᶠ-tr (congE≅ (λ δ₁ γ₂₁ γᵣ₁ ω₁ e₁ → EvO x {δ₁} {γ₂₁} {γᵣ₁} {ω₁} e₁) reflᶠ reflᶠ (≅ᶠ-sym (≡→≅ᶠ (ptS H m φ y σ τ δ γᵣ)))
                  (hᶠ reflᶠ reflᶠ) (EvS∘≅ σ τ e))
          (≅ᶠ-tr (EvOL x σ (EvS τ e)) (EvOL (x [ σ ]o) τ e))
  EvOL x wk (e , _) = ≅ᶠ-sym (WOC≅ _ _ _ (EvO x e))
  EvOL x wko (e , _) = ≅ᶠ-sym (WOC≅ _ _ _ (EvO x e))
  EvOL {Δ} {Γ ▷ A} (os x) (σ , t) {δ} {γ₂} {γᵣ} {ω} e =
    ≅ᶠ-tr (WOC≅ _ _ _ (EvO x (fst (pairEvS σ t e (FL t e)))))
          (≅ᶠ-tr (congE≅ (λ δ₁ γ₂₁ γᵣ₁ ω₁ e₁ → EvO x {δ₁} {γ₂₁} {γᵣ₁} {ω₁} e₁) reflᶠ reflᶠ
                         (≅ᶠ-tr (fstᴿ≅ H m φ y {A = A} (symᶠ (hapS I₁.⟦ nat (σ , t) ⟧≈s δ)) (⟦ σ ⟧Sᴿ γᵣ , ⟦ t ⟧tᴿ γᵣ))
                                (≅ᶠ-sym (coeCᴿ≅ H m φ y {Γ} (symᶠ (hapS I₁.⟦ nat σ ⟧≈s δ)) (⟦ σ ⟧Sᴿ γᵣ))))
                         (hᶠ reflᶠ reflᶠ) (pairEvSFst≅ σ t e (FL t e)))
                 (EvOL x σ e))
  EvOL oz (σ ,o a) e = coeV≅ _ (EvO a e)
  EvOL {Δ} {Γ ▷o} (oso x) (σ ,o a) {δ} {γ₂} {γᵣ} {ω} e =
    ≅ᶠ-tr (WOC≅ _ _ _ (EvO x (fst (EvS (σ ,o a) e))))
          (≅ᶠ-tr (congE≅ (λ δ₁ γ₂₁ γᵣ₁ ω₁ e₁ → EvO x {δ₁} {γ₂₁} {γᵣ₁} {ω₁} e₁) reflᶠ reflᶠ
                         (≅ᶠ-sym (≡→≅ᶠ (fstCoe H m φ y (symᶠ (hapS I₁.⟦ nat (σ ,o a) ⟧≈s δ)) (symᶠ (hapS I₁.⟦ nat σ ⟧≈s δ))
                                               (⟦ σ ⟧Sᴿ γᵣ) (⟦ a ⟧oᴿ γᵣ))))
                         (hᶠ reflᶠ reflᶠ) (EvS,o≅ σ a e))
                 (EvOL x σ e))
  EvOL {Δ ▷ _} {Γ ▷ A} (os x) (σ ↑) {(δ , a₁) , â} {γ₂ , a₂} {γᵣ , aᵣ} {ω , ǎ} (e , eA) =
    ≅ᶠ-tr (WOC≅ _ _ _ (EvO x (fst (EvS (σ ↑) (e , eA)))))
          (≅ᶠ-tr (congE≅ (λ δ₁ γ₂₁ γᵣ₁ ω₁ e₁ → EvO x {δ₁} {γ₂₁} {γᵣ₁} {ω₁} e₁) reflᶠ reflᶠ
                         (≅ᶠ-tr (fstᴿ≅ H m φ y {A = A} (symᶠ (hapS I₁.⟦ nat (_↑ {A = A} σ) ⟧≈s ((δ , a₁) , â))) (⟦ σ ⟧Sᴿ γᵣ , aᵣ))
                                (≅ᶠ-sym (coeCᴿ≅ H m φ y {Γ} (symᶠ (hapS I₁.⟦ nat σ ⟧≈s δ)) (⟦ σ ⟧Sᴿ γᵣ))))
                         (hᶠ reflᶠ reflᶠ)
                         (coeV≅ (pairP₁ A (⟦ σ ⟧Sᴿ γᵣ) aᵣ (symᶠ (hapS I₁.⟦ nat (_↑ {A = A} σ) ⟧≈s ((δ , a₁) , â)))
                                        (symᶠ (hapS I₁.⟦ nat σ ⟧≈s δ)))
                                (EvS σ e)))
                 (≅ᶠ-tr (EvOL x σ e) (≅ᶠ-sym (WOC≅ _ _ _ (EvO (x [ σ ]o) e)))))
  EvOL {Δ ▷o} {Γ ▷o} oz (σ ↑o) {(δ , o) , ô} {γ₂ , o₂} {γᵣ , p} {ω , ô₂} (e , q) = coeV≅ _ q
  EvOL {Δ ▷o} {Γ ▷o} (oso x) (σ ↑o) {(δ , o) , ô} {γ₂ , o₂} {γᵣ , p} {ω , ô₂} (e , q) =
    ≅ᶠ-tr (WOC≅ _ _ _ (EvO x (fst (EvS (σ ↑o) (e , q)))))
          (≅ᶠ-tr (congE≅ (λ δ₁ γ₂₁ γᵣ₁ ω₁ e₁ → EvO x {δ₁} {γ₂₁} {γᵣ₁} {ω₁} e₁) reflᶠ reflᶠ
                         (≅ᶠ-sym (≡→≅ᶠ (fstCoe H m φ y (symᶠ (hapS I₁.⟦ nat (σ ↑o) ⟧≈s ((δ , o) , ô))) (symᶠ (hapS I₁.⟦ nat σ ⟧≈s δ))
                                               (⟦ σ ⟧Sᴿ γᵣ) p)))
                         (hᶠ reflᶠ reflᶠ)
                         (coe≅ᶠ (apᶠ (λ r → EvC _ _ _ r (ΩS σ ω)) (fstCoe H m φ y (symᶠ (hapS I₁.⟦ nat (σ ↑o) ⟧≈s ((δ , o) , ô)))
                                                                           (symᶠ (hapS I₁.⟦ nat σ ⟧≈s δ)) (⟦ σ ⟧Sᴿ γᵣ) p))
                                (EvS σ e)))
                 (≅ᶠ-tr (EvOL x σ e) (≅ᶠ-sym (WOC≅ _ _ _ (EvO (x [ σ ]o) e)))))
  EvOL {Γ} (os (os x)) (reflV {A = A} a) {δ} {γ₂} {γᵣ} {ω} e =
    ≅ᶠ-tr (WOC≅ _ _ _ (EvO (os x) (fst (EvS (reflV a) e))))
          (≅ᶠ-tr (congE≅ (λ δ₁ γ₂₁ γᵣ₁ ω₁ e₁ → EvO (os {A = A} x) {δ₁} {γ₂₁} {γᵣ₁} {ω₁} e₁) reflᶠ reflᶠ
                         (fstᴿ≅ H m φ y {A = IdV A a} (symᶠ (hapS I₁.⟦ nat (reflV a) ⟧≈s δ)) ((γᵣ , ⟦ a ⟧tᴿ γᵣ) , refl))
                         (hᶠ reflᶠ reflᶠ)
                         (coeV≅ (pairP₁ (IdV A a) {δ' = (δ , I₁.⟦ a ⟧t (I₁.⟦ 𝒞p Γ ⟧S δ)) , I₁.⟦ 𝒞t a ⟧t δ} (γᵣ , ⟦ a ⟧tᴿ γᵣ) refl
                                        (symᶠ (hapS I₁.⟦ nat (reflV a) ⟧≈s δ)) reflᶠ)
                                (e , FL a e)))
                 (WOC≅ _ _ _ (EvO x e)))

  Ev≈∘ A σ τ {δ} {γ₂} {γᵣ} {ω} e {a₁} {_} {b₁} {aᵣ = aᵣ} {bᵣ = bᵣ} P₁ P₂ Pᵣ Pω P̂ =
    EvT≅ A reflᶠ reflᶠ (≡→≅ᶠ PQ) (hᶠ reflᶠ reflᶠ)
         (≅ᶠ-sym (coe≅ᶠ (apᶠ (λ r → EvC _ _ _ r (ΩS σ (ΩS τ ω))) PQ) (EvS σ (EvS τ e))))
         (≅ᶠ-tr (coe≅ᶠ (subE H m φ y σ A (I₁.⟦ 𝒞S τ ⟧S δ) (coeᶠ (subE H m φ y τ (A [ σ ]T) δ a₁) a₁)) _)
                (≅ᶠ-tr (coe≅ᶠ (subE H m φ y τ (A [ σ ]T) δ a₁) a₁)
                       (≅ᶠ-tr P₁ (≅ᶠ-sym (coe≅ᶠ (subE H m φ y (σ ∘ τ) A δ b₁) b₁))))) P₂
         (≅ᶠ-tr (≅ᶠ-sym (≅ᶠ-tr (trRel≅ H m φ y (A [ σ ]T) _ _ aᵣ) (trRel≅ H m φ y A _ _ _)))
                (≅ᶠ-tr Pᵣ (trRel≅ H m φ y A _ _ bᵣ))) Pω P̂
    where
      PQ = ptEq H m φ y I₁.⟦ σ ⟧S (⟦ σ ⟧Sᴿ) (symᶠ (hapS I₁.⟦ nat τ ⟧≈s δ)) (symᶠ (hapS I₁.⟦ nat σ ⟧≈s (I₁.⟦ 𝒞S τ ⟧S δ)))
                (symᶠ (hapS I₁.⟦ nat (σ ∘ τ) ⟧≈s δ)) (⟦ τ ⟧Sᴿ γᵣ)
  Ev≈ {A = A} refl≈ e P₁ P₂ Pᵣ Pω P̂ = EvT≡ A e (≅→≡ᶠ P₁) (≅→≡ᶠ P₂) Pᵣ Pω P̂
  Ev≈ (sym≈ eq) e P₁ P₂ Pᵣ Pω P̂ = symᶠ (Ev≈ eq e (≅ᶠ-sym P₁) (≅ᶠ-sym P₂) (≅ᶠ-sym Pᵣ) (≅ᶠ-sym Pω) (≅ᶠ-sym P̂))
  Ev≈ {Γ} (tr≈ {B = B} eq eq') {δ} {γ₂} {γᵣ} {ω} e {a₁} {a₂} {aᵣ = aᵣ} {ǎ = ǎ} {â = â} P₁ P₂ Pᵣ Pω P̂ =
    trᶠ (Ev≈ eq e {b₁ = c₁} {c₂} {bᵣ = cᵣ} {b̌ = č} {b̂ = ĉ}
             (≅ᶠ-sym (coe≅ᶠ _ a₁)) (≅ᶠ-sym (coe≅ᶠ _ a₂)) (≅ᶠ-sym (coe≅ᶠ _ aᵣ)) (≅ᶠ-sym (coe≅ᶠ _ ǎ)) (≅ᶠ-sym (cT≅ H m φ y eq δ a₁ â)))
        (Ev≈ eq' e (≅ᶠ-tr (coe≅ᶠ _ a₁) P₁) (≅ᶠ-tr (coe≅ᶠ _ a₂) P₂) (≅ᶠ-tr (coe≅ᶠ _ aᵣ) Pᵣ) (≅ᶠ-tr (coe≅ᶠ _ ǎ) Pω)
                   (≅ᶠ-tr (cT≅ H m φ y eq δ a₁ â) P̂))
    where
      c₁ : I₁.⟦ B ⟧T (I₁.⟦ 𝒞p Γ ⟧S δ)
      c₁ = coeᶠ (hap I₁.⟦ eq ⟧≈ (I₁.⟦ 𝒞p Γ ⟧S δ)) a₁
      c₂ : I₂.⟦ B ⟧T γ₂
      c₂ = coeᶠ (hap I₂.⟦ eq ⟧≈ γ₂) a₂
      cᵣ : ⟦ B ⟧Tᴿ γᵣ c₁ c₂
      cᵣ = coeᶠ (hap5 ⟦ eq ⟧≈ᴿ (I₁.⟦ 𝒞p Γ ⟧S δ) γ₂ γᵣ a₁ a₂) aᵣ
      č : ΩT B ω c₂
      č = coeᶠ (hapΩ (Ω≈ eq) γ₂ ω a₂) ǎ
      ĉ : I₁.⟦ 𝒞T B ⟧T (δ , c₁)
      ĉ = cT H m φ y eq δ a₁ â
  Ev≈ ([]≈ {A = A} {B} {σ} eq) {δ} e {aᵣ = aᵣ} {bᵣ = bᵣ} P₁ P₂ Pᵣ Pω P̂ =
    Ev≈ eq (EvS σ e) (≅ᶠ-tr (coe≅ᶠ _ _) (≅ᶠ-tr P₁ (≅ᶠ-sym (coe≅ᶠ _ _)))) P₂
        (≅ᶠ-tr (≅ᶠ-sym (trRel≅ H m φ y A _ _ aᵣ)) (≅ᶠ-tr Pᵣ (trRel≅ H m φ y B _ _ bᵣ))) Pω P̂
  Ev≈ ([id] {A = A}) {δ} e {aᵣ = aᵣ} {bᵣ = bᵣ} P₁ P₂ Pᵣ Pω P̂ =
    EvT≅ A reflᶠ reflᶠ (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (≅ᶠ-tr (coe≅ᶠ _ _) P₁) P₂
         (≅ᶠ-tr (≅ᶠ-sym (trRel≅ H m φ y A _ _ aᵣ)) Pᵣ) Pω P̂
  Ev≈ ([∘] {A = A} {σ} {τ}) e P₁ P₂ Pᵣ Pω P̂ = Ev≈∘ A σ τ e P₁ P₂ Pᵣ Pω P̂
  Ev≈ {Δ} (Id[] {Γ} {A = A} {s} {t} {σ}) {δ} {γ₂} {γᵣ} {ω} e {p₁} {p₂} {q₁} {q₂} {pᵣ} {qᵣ} {p̌} {q̌} {p̂} {q̂} P₁ P₂ Pᵣ P̌ P̂ =
    POE≅ (apᶠ I₁.⟦ A ⟧T (symᶠ W)) reflᶠ
          (λ a₁ a₁' a₂ a₂' Z₁ Z₂ → relCoe H m φ y A W (⟦ σ ⟧Sᴿ γᵣ) Z₁ Z₂)
          (λ a₂ a₂' Z₂ → apᶠ (ΩT A (ΩS σ ω)) (≅→≡ᶠ Z₂))
          (λ a₁ a₁' Z₁ → apᶠ (λ w → I₁.⟦ 𝒞T A ⟧T (I₁.⟦ 𝒞S σ ⟧S δ , w))
                             (≅→≡ᶠ (≅ᶠ-tr Z₁ (≅ᶠ-sym (coe≅ᶠ (subE H m φ y σ A δ a₁') a₁')))))
          (λ a₁ a₁' a₂ a₂' aᵣ aᵣ' ǎ ǎ' â â' Z₁ Z₂ Zᵣ Ž Ẑ →
             EvT≅ A reflᶠ reflᶠ (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ)
                  (≅ᶠ-tr Z₁ (≅ᶠ-sym (coe≅ᶠ (subE H m φ y σ A δ a₁') a₁'))) Z₂
                  (≅ᶠ-tr Zᵣ (trRel≅ H m φ y A W (subE H m φ y σ A δ a₁') aᵣ')) Ž Ẑ)
          (tm₁Coe H m φ y s W) (tm₁Coe H m φ y t W) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ)
          (tmᴿCoe H m φ y s W (⟦ σ ⟧Sᴿ γᵣ)) (tmᴿCoe H m φ y t W (⟦ σ ⟧Sᴿ γᵣ))
          (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ)
          (≅ᶠ-sym (EvG.subG-β H m s σ (𝒞p Γ) (𝒞p Δ) (𝒞T A) (𝒞S σ) (N₀ σ) (nat σ) (𝒞t s) δ))
          (≅ᶠ-sym (EvG.subG-β H m t σ (𝒞p Γ) (𝒞p Δ) (𝒞T A) (𝒞S σ) (N₀ σ) (nat σ) (𝒞t t) δ))
          (≅ᶠ-tr (coe≅ᶠ (subE H m φ y σ (Id A s t) δ p₁) p₁) P₁) P₂
          (≅ᶠ-tr (≅ᶠ-sym (trRel≅ H m φ y (Id A s t) W (subE H m φ y σ (Id A s t) δ p₁) pᵣ)) Pᵣ)
          P̌
          (≅ᶠ-tr (coe≅ᶠ _ _) (≅ᶠ-tr P̂ (≅ᶠ-sym (coe≅ᶠ _ _))))
          (≅ᶠ-sym (EvTrG≅ (λ z zᵣ ẑ → EvT A (EvS σ e) {z} zᵣ (Ωt s (ΩS σ ω)) ẑ) _ _ _ (FL s (EvS σ e))))
          (≅ᶠ-sym (EvTrG≅ (λ z zᵣ ẑ → EvT A (EvS σ e) {z} zᵣ (Ωt t (ΩS σ ω)) ẑ) _ _ _ (FL t (EvS σ e))))
    where
      W : I₁.⟦ σ ⟧S (I₁.⟦ 𝒞p Δ ⟧S δ) ≡ᶠ I₁.⟦ 𝒞p Γ ⟧S (I₁.⟦ 𝒞S σ ⟧S δ)
      W = symᶠ (hapS I₁.⟦ nat σ ⟧≈s δ)
  Ev≈ {Δ} (hom[] {Γ} {a = a} {b} {σ}) {δ} {γ₂} {γᵣ} {ω} e {u₁} {_} {v₁} {aᵣ = uᵣ} {bᵣ = vᵣ} P₁ P₂ Pᵣ Pω P̂ =
    EvHomΩ≅ H m φ y _ _ _ _ _ _ (o₁ a) (o₁ b) (hapS (I₂.oL a σ) γ₂) (hapS (I₂.oL b σ) γ₂)
            (trᶠ (hapS (I₁.oL (𝒞y Γ) (𝒞S σ)) δ) (oEq H m φ y (yL σ) δ))
            (≅ᶠ-tr (coe≅ᶠ (subE H m φ y σ (hom a b) δ u₁) u₁) P₁) (≅I H m φ y (wL σ a) δ) (≅I H m φ y (wL σ b) δ) P̂
            (oᴿ a) (oᴿ b) P₂ (≅ᶠ-tr (≅ᶠ-sym (trRel≅ H m φ y (hom a b) W (subE H m φ y σ (hom a b) δ u₁) uᵣ)) Pᵣ)
            (EvWS σ e) (oΩ≅ H m φ y a σ ω) (oΩ≅ H m φ y b σ ω) (EvOL a σ e) (EvOL b σ e) Pω
    where
      W : I₁.⟦ σ ⟧S (I₁.⟦ 𝒞p Δ ⟧S δ) ≡ᶠ I₁.⟦ 𝒞p Γ ⟧S (I₁.⟦ 𝒞S σ ⟧S δ)
      W = symᶠ (hapS I₁.⟦ nat σ ⟧≈s δ)
      o₁ : (x : Obj Γ) → I₁.⟦ x ⟧o (I₁.⟦ 𝒞p Γ ⟧S (I₁.⟦ 𝒞S σ ⟧S δ)) ≡ᶠ I₁.⟦ x [ σ ]o ⟧o (I₁.⟦ 𝒞p Δ ⟧S δ)
      o₁ x = trᶠ (apᶠ I₁.⟦ x ⟧o (symᶠ W)) (hapS (I₁.oL x σ) (I₁.⟦ 𝒞p Δ ⟧S δ))
      oᴿ : (x : Obj Γ) → ⟦ x ⟧oᴿ (coeCᴿ H m φ y W (⟦ σ ⟧Sᴿ γᵣ)) ≅ᶠ ⟦ x [ σ ]o ⟧oᴿ γᵣ
      oᴿ x = ≅ᶠ-tr (oᴿCoe H m φ y x W (⟦ σ ⟧Sᴿ γᵣ))
                   (≅ᶠ-tr (≅ᶠ-sym (coeO≅ (I₁.oL x σ) (I₂.oL x σ) (λ δ₁ δ₂ δᵣ → ⟦ x ⟧oᴿ (⟦ σ ⟧Sᴿ δᵣ))
                                         (I₁.⟦ 𝒞p Δ ⟧S δ) γ₂ γᵣ))
                          (≡→≅ᶠ (hap3 (oLᴿ x σ) (I₁.⟦ 𝒞p Δ ⟧S δ) γ₂ γᵣ)))
  Ev≈ {Δ} (Π[] {Γ} {A = A} {B} {σ}) {δ} {γ₂} {γᵣ} {ω} e {f₁} {f₂} {_} {_} {fᵣ} {_} {f̌} {_} {f̂} {ĝ}
      (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) P̂ =
    Π≅ {B' = λ a₁' → (a₂' : _) (aᵣ' : _) (ǎ' : _) (â' : _) (eA' : EvT (A [ σ ]T) e aᵣ' ǎ' â')
                   → EvT B (EvS (_↑ {A = A} σ) {(δ , a₁') , â'} {γ₂ , a₂'} {γᵣ , aᵣ'} {ω , ǎ'} (e , eA'))
                         (trRel H m φ y B (W↑ a₁' â') (subE H m φ y (_↑ {A = A} σ) B ((δ , a₁') , â') (f₁ a₁')) (fᵣ a₁' a₂' aᵣ'))
                         (f̌ a₂' ǎ') (ĝ a₁' â')}
       EA₁ λ a₁ a₁' Z₁ → Π≅ reflᶠ λ a₂ a₂' Z₂ → Π≅ (relCoe H m φ y A W (⟦ σ ⟧Sᴿ γᵣ) Z₁ Z₂) λ aᵣ aᵣ' Zᵣ →
    Π≅ (apᶠ (ΩT A (ΩS σ ω)) (≅→≡ᶠ Z₂)) λ ǎ ǎ' Ž →
    Π≅ (ETy a₁ a₁' Z₁) λ â â' Ẑ → Π≅ (EQ Z₁ Z₂ Zᵣ Ž Ẑ) λ eA eA' Zᴱ →
    EvT≅ B (pair2≡ δ' (≅→≡ᶠ (A1 Z₁)) Ẑ) (apᶠ (λ z → (I₂.⟦ σ ⟧S γ₂ , z)) (≅→≡ᶠ Z₂))
         (≅ᶠ-tr (pair≅ᴿ H m φ y A W (⟦ σ ⟧Sᴿ γᵣ) Z₁ Z₂ Zᵣ) (≅ᶠ-sym (coeCᴿ≅ H m φ y {Γ ▷ A} (W↑ a₁' â') (⟦ σ ⟧Sᴿ γᵣ , aᵣ'))))
         (cong2≅ (λ z (ž : ΩT A (ΩS σ ω) z) → _,_ {B = λ w → ΩT A w z} (ΩS σ ω) ž) Z₂ Ž)
         (≅ᶠ-tr (Σ≅ {B = λ e₀ → EvT A e₀ aᵣ ǎ â} {B' = λ e₀ → EvT A e₀ (trRel H m φ y A W (subE H m φ y σ A δ a₁') aᵣ') ǎ' â'}
                    e' (funextᶠ λ e₀ → EQ' e₀ Z₁ Z₂ Zᵣ Ž Ẑ) Zᴱ)
                (≅ᶠ-sym (pairEv≅ A (⟦ σ ⟧Sᴿ γᵣ) aᵣ' (W↑ a₁' â') W (subE H m φ y σ A δ a₁') reflᶠ (hᶠ reflᶠ reflᶠ) e' eA')))
         (≅ᶠ-tr (coeAppW I₁.⟦ A ⟧T (λ x a → I₁.⟦ B ⟧T (x , a)) W (subE H m φ y σ (Π A B) δ f₁) f₁ Z₁)
                (≅ᶠ-sym (coe≅ᶠ (subE H m φ y (_↑ {A = A} σ) B ((δ , a₁') , â') (f₁ a₁')) (f₁ a₁'))))
         (apd≅ f₂ (≅→≡ᶠ Z₂))
         (≅ᶠ-tr (trRelΠ≅ H m φ y A B W (subE H m φ y σ (Π A B) δ f₁) fᵣ Z₁ Z₂ Zᵣ)
                (trRel≅ H m φ y B (W↑ a₁' â') (subE H m φ y (_↑ {A = A} σ) B ((δ , a₁') , â') (f₁ a₁')) (fᵣ a₁' a₂' aᵣ')))
         (cong2≅ f̌ Z₂ Ž)
         (app≅ {f = f̂ a₁} {g = ĝ a₁'} {x = â} {x' = â'} (ETy a₁ a₁' Z₁) (λ z z' Z → TBeq a₁ a₁' Z₁ z z' Z)
               (app≅ {f = f̂} {g = ĝ} {x = a₁} {x' = a₁'} EA₁
                     (λ v v' V → Π≅ (ETy v v' V) (λ z z' Z → TBeq v v' V z z' Z)) P̂ Z₁) Ẑ)
    where
      δ' = I₁.⟦ 𝒞S σ ⟧S δ
      e' = EvS σ e
      W : I₁.⟦ σ ⟧S (I₁.⟦ 𝒞p Δ ⟧S δ) ≡ᶠ I₁.⟦ 𝒞p Γ ⟧S δ'
      W = symᶠ (hapS I₁.⟦ nat σ ⟧≈s δ)
      W↑ : (a₁' : I₁.⟦ A [ σ ]T ⟧T (I₁.⟦ 𝒞p Δ ⟧S δ)) (â' : I₁.⟦ 𝒞T (A [ σ ]T) ⟧T (δ , a₁'))
         → (I₁.⟦ σ ⟧S (I₁.⟦ 𝒞p Δ ⟧S δ) , a₁') ≡ᶠ I₁.⟦ 𝒞p (Γ ▷ A) ⟧S (I₁.⟦ 𝒞S (_↑ {A = A} σ) ⟧S ((δ , a₁') , â'))
      W↑ a₁' â' = symᶠ (hapS I₁.⟦ nat (_↑ {A = A} σ) ⟧≈s ((δ , a₁') , â'))
      EA₁ : I₁.⟦ A ⟧T (I₁.⟦ 𝒞p Γ ⟧S δ') ≡ᶠ I₁.⟦ A ⟧T (I₁.⟦ σ ⟧S (I₁.⟦ 𝒞p Δ ⟧S δ))
      EA₁ = apᶠ I₁.⟦ A ⟧T (symᶠ W)
      A1 : {a₁ : I₁.⟦ A ⟧T (I₁.⟦ 𝒞p Γ ⟧S δ')} {a₁' : I₁.⟦ A ⟧T (I₁.⟦ σ ⟧S (I₁.⟦ 𝒞p Δ ⟧S δ))}
         → a₁ ≅ᶠ a₁' → a₁ ≅ᶠ coeᶠ (subE H m φ y σ A δ a₁') a₁'
      A1 {a₁' = a₁'} Z₁ = ≅ᶠ-tr Z₁ (≅ᶠ-sym (coe≅ᶠ (subE H m φ y σ A δ a₁') a₁'))
      ETy : (a₁ : I₁.⟦ A ⟧T (I₁.⟦ 𝒞p Γ ⟧S δ')) (a₁' : I₁.⟦ A ⟧T (I₁.⟦ σ ⟧S (I₁.⟦ 𝒞p Δ ⟧S δ))) → a₁ ≅ᶠ a₁'
          → I₁.⟦ 𝒞T A ⟧T (δ' , a₁) ≡ᶠ I₁.⟦ 𝒞T A ⟧T (δ' , coeᶠ (subE H m φ y σ A δ a₁') a₁')
      ETy a₁ a₁' Z₁ = apᶠ (λ w → I₁.⟦ 𝒞T A ⟧T (δ' , w)) (≅→≡ᶠ (A1 Z₁))
      EQ' : (e₀ : EvC Γ δ' (I₂.⟦ σ ⟧S γ₂) (coeCᴿ H m φ y W (⟦ σ ⟧Sᴿ γᵣ)) (ΩS σ ω))
            {a₁ : I₁.⟦ A ⟧T (I₁.⟦ 𝒞p Γ ⟧S δ')} {a₁' : I₁.⟦ A ⟧T (I₁.⟦ σ ⟧S (I₁.⟦ 𝒞p Δ ⟧S δ))} {a₂ a₂' : I₂.⟦ A ⟧T (I₂.⟦ σ ⟧S γ₂)}
            {aᵣ : ⟦ A ⟧Tᴿ (coeCᴿ H m φ y W (⟦ σ ⟧Sᴿ γᵣ)) a₁ a₂} {aᵣ' : ⟦ A ⟧Tᴿ (⟦ σ ⟧Sᴿ γᵣ) a₁' a₂'}
            {ǎ : ΩT A (ΩS σ ω) a₂} {ǎ' : ΩT A (ΩS σ ω) a₂'}
            {â : I₁.⟦ 𝒞T A ⟧T (δ' , a₁)} {â' : I₁.⟦ 𝒞T A ⟧T (δ' , coeᶠ (subE H m φ y σ A δ a₁') a₁')}
          → a₁ ≅ᶠ a₁' → a₂ ≅ᶠ a₂' → aᵣ ≅ᶠ aᵣ' → ǎ ≅ᶠ ǎ' → â ≅ᶠ â'
          → EvT A e₀ aᵣ ǎ â ≡ᶠ EvT A e₀ (trRel H m φ y A W (subE H m φ y σ A δ a₁') aᵣ') ǎ' â'
      EQ' e₀ {a₁' = a₁'} {aᵣ' = aᵣ'} Z₁ Z₂ Zᵣ Ž Ẑ =
        EvT≅ A reflᶠ reflᶠ (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (A1 Z₁) Z₂
             (≅ᶠ-tr Zᵣ (trRel≅ H m φ y A W (subE H m φ y σ A δ a₁') aᵣ')) Ž Ẑ
      EQ = EQ' e'
      TBeq : (v : I₁.⟦ A ⟧T (I₁.⟦ 𝒞p Γ ⟧S δ')) (v' : I₁.⟦ A ⟧T (I₁.⟦ σ ⟧S (I₁.⟦ 𝒞p Δ ⟧S δ))) → v ≅ᶠ v'
           → (z : I₁.⟦ 𝒞T A ⟧T (δ' , v)) (z' : I₁.⟦ 𝒞T A ⟧T (δ' , coeᶠ (subE H m φ y σ A δ v') v')) → z ≅ᶠ z'
           → I₁.⟦ 𝒞T B ⟧T (((δ' , v) , z) , coeᶠ (subE H m φ y σ (Π A B) δ f₁) f₁ v)
             ≡ᶠ I₁.⟦ 𝒞T (B [ _↑ {A = A} σ ]T) ⟧T (((δ , v') , z') , f₁ v')
      TBeq v v' V z z' Z =
        apᶠ I₁.⟦ 𝒞T B ⟧T
            (pair3≡ δ' (≅→≡ᶠ (A1 V)) Z
                    (≅ᶠ-tr (coeAppW I₁.⟦ A ⟧T (λ x a → I₁.⟦ B ⟧T (x , a)) W (subE H m φ y σ (Π A B) δ f₁) f₁ V)
                           (≅ᶠ-sym (coe≅ᶠ (subE H m φ y (_↑ {A = A} σ) B ((δ , v') , z') (f₁ v')) (f₁ v')))))
  Ev≈ {Δ} (Πo[] {Γ} {B = B} {σ}) {δ} {γ₂} {γᵣ} {ω} e {f₁} {f₂} {_} {_} {fᵣ} {_} {f̌} {_} {f̂} {ĝ}
      (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) P̂ =
    Π≅ {B' = λ o₁' → (o₂' : Ob) (p' : o₁' ≡ o₂') (ô₁' : H (I₁.⟦ 𝒞y Δ ⟧o δ) o₁') (ô₂' : H y o₂')
                     (q' : WO {H = H} (EvW e) p' ô₁' ô₂')
                   → EvT B (EvS (σ ↑o) {(δ , o₁') , ô₁'} {γ₂ , o₂'} {γᵣ , p'} {ω , ô₂'} (e , q'))
                         (trRel H m φ y B (W↑o o₁' ô₁') (subE H m φ y (σ ↑o) B ((δ , o₁') , ô₁') (f₁ o₁')) (fᵣ o₁' o₂' p'))
                         (f̌ o₂' ô₂') (ĝ o₁' ô₁')}
       reflᶠ λ o₁ o₁' Z₁ → Π≅ reflᶠ λ o₂ o₂' Z₂ → Π≅ (≡cong Z₁ Z₂) λ p p' Zp → Π≅ (EH Z₁) λ ô₁ ô₁' Ẑ →
    Π≅ (apᶠ (H y) (≅→≡ᶠ Z₂)) λ ô₂ ô₂' Ž →
    Π≅ (WO3≡ {H = H} reflᶠ Y (≅→≡ᶠ Z₁) (≅→≡ᶠ Z₂) (EvWS σ e) Zp Ẑ Ž) λ q q' Zq →
    EvT≅ B (pair2≡ δ' (≅→≡ᶠ Z₁) (ôEq ô₁' Ẑ)) (apᶠ (λ z → (I₂.⟦ σ ⟧S γ₂ , z)) (≅→≡ᶠ Z₂))
         (≅ᶠ-tr (pairo≅ᴿ H m φ y W (⟦ σ ⟧Sᴿ γᵣ) Z₁ Z₂ Zp) (≅ᶠ-sym (coeCᴿ≅ H m φ y {Γ ▷o} (W↑o o₁' ô₁') (⟦ σ ⟧Sᴿ γᵣ , p'))))
         (cong2≅ (λ z (ž : H y z) → _,_ {B = λ _ → H y z} (ΩS σ ω) ž) Z₂ Ž)
         (EvCo≅ (pair2≡ δ' (≅→≡ᶠ Z₁) (ôEq ô₁' Ẑ)) (apᶠ (λ z → (I₂.⟦ σ ⟧S γ₂ , z)) (≅→≡ᶠ Z₂))
                (≅ᶠ-tr (pairo≅ᴿ H m φ y W (⟦ σ ⟧Sᴿ γᵣ) Z₁ Z₂ Zp) (≅ᶠ-sym (coeCᴿ≅ H m φ y {Γ ▷o} (W↑o o₁' ô₁') (⟦ σ ⟧Sᴿ γᵣ , p'))))
                (cong2≅ (λ z (ž : H y z) → _,_ {B = λ _ → H y z} (ΩS σ ω) ž) Z₂ Ž)
                (EvS σ e , q) (EvS (σ ↑o) {(δ , o₁') , ô₁'} {γ₂ , o₂'} {γᵣ , p'} {ω , ô₂'} (e , q'))
                (≅ᶠ-sym (coe≅ᶠ _ _)) (≅ᶠ-tr Zq (≅ᶠ-sym (coeV≅ _ q'))))
         (≅ᶠ-tr (coeAppW (λ _ → Ob) (λ x o → I₁.⟦ B ⟧T (x , o)) W (subE H m φ y σ (Πo B) δ f₁) f₁ Z₁)
                (≅ᶠ-sym (coe≅ᶠ (subE H m φ y (σ ↑o) B ((δ , o₁') , ô₁') (f₁ o₁')) (f₁ o₁'))))
         (apd≅ f₂ (≅→≡ᶠ Z₂))
         (≅ᶠ-tr (trRelΠo≅ H m φ y B W (subE H m φ y σ (Πo B) δ f₁) fᵣ Z₁ Z₂ Zp)
                (trRel≅ H m φ y B (W↑o o₁' ô₁') (subE H m φ y (σ ↑o) B ((δ , o₁') , ô₁') (f₁ o₁')) (fᵣ o₁' o₂' p')))
         (cong2≅ f̌ Z₂ Ž)
         (app≅ {f = f̂ o₁} {g = ĝ o₁'} {x = ô₁} {x' = ô₁'} (EH Z₁) (λ z z' Z → TBeq o₁ o₁' Z₁ z z' Z)
               (app≅ {f = f̂} {g = ĝ} {x = o₁} {x' = o₁'} reflᶠ
                     (λ v v' V → Π≅ (EH V) (λ z z' Z → TBeq v v' V z z' Z)) P̂ Z₁) Ẑ)
    where
      δ' = I₁.⟦ 𝒞S σ ⟧S δ
      W : I₁.⟦ σ ⟧S (I₁.⟦ 𝒞p Δ ⟧S δ) ≡ᶠ I₁.⟦ 𝒞p Γ ⟧S δ'
      W = symᶠ (hapS I₁.⟦ nat σ ⟧≈s δ)
      W↑o : (o : Ob) (ô : H (I₁.⟦ 𝒞y Δ ⟧o δ) o)
          → (I₁.⟦ σ ⟧S (I₁.⟦ 𝒞p Δ ⟧S δ) , o) ≡ᶠ I₁.⟦ 𝒞p (Γ ▷o) ⟧S (I₁.⟦ 𝒞S (σ ↑o) ⟧S ((δ , o) , ô))
      W↑o o ô = symᶠ (hapS I₁.⟦ nat (σ ↑o) ⟧≈s ((δ , o) , ô))
      Y : I₁.⟦ 𝒞y Γ ⟧o δ' ≡ᶠ I₁.⟦ 𝒞y Δ ⟧o δ
      Y = trᶠ (hapS (I₁.oL (𝒞y Γ) (𝒞S σ)) δ) (oEq H m φ y (yL σ) δ)
      EH : {o o' : Ob} → o ≅ᶠ o' → H (I₁.⟦ 𝒞y Γ ⟧o δ') o ≡ᶠ H (I₁.⟦ 𝒞y Δ ⟧o δ) o'
      EH Z = Hcong H m φ y Y (≅→≡ᶠ Z)
      ôEq : {o : Ob} {ô : H (I₁.⟦ 𝒞y Γ ⟧o δ') o} {o' : Ob} (ô' : H (I₁.⟦ 𝒞y Δ ⟧o δ) o') → ô ≅ᶠ ô'
          → ô ≅ᶠ snd (I₁.⟦ 𝒞S (σ ↑o) ⟧S ((δ , o') , ô'))
      ôEq {o' = o'} ô' Ẑ =
        ≅ᶠ-tr Ẑ (≅ᶠ-sym (≅ᶠ-tr (coe≅ᶠ _ _) (substh≅ H m φ y (apˢ (λ z → os (oso z)) (symˢ (yL σ))) reflˢ vh ((δ , o') , ô'))))
      TBeq : (v v' : Ob) → v ≅ᶠ v' → (z : H (I₁.⟦ 𝒞y Γ ⟧o δ') v) (z' : H (I₁.⟦ 𝒞y Δ ⟧o δ) v') → z ≅ᶠ z'
           → I₁.⟦ 𝒞T B ⟧T (((δ' , v) , z) , coeᶠ (subE H m φ y σ (Πo B) δ f₁) f₁ v)
             ≡ᶠ I₁.⟦ 𝒞T (B [ σ ↑o ]T) ⟧T (((δ , v') , z') , f₁ v')
      TBeq v v' V z z' Z =
        apᶠ I₁.⟦ 𝒞T B ⟧T
            (pair3≡ δ' (≅→≡ᶠ V) (ôEq z' Z)
                    (≅ᶠ-tr (coeAppW (λ _ → Ob) (λ x o → I₁.⟦ B ⟧T (x , o)) W (subE H m φ y σ (Πo B) δ f₁) f₁ V)
                           (≅ᶠ-sym (coe≅ᶠ (subE H m φ y (σ ↑o) B ((δ , v') , z') (f₁ v')) (f₁ v')))))
  Ev≈ {Δ} (IdV[] {Γ} {A = A} {a} {σ}) {δ} {γ₂} {γᵣ} {ω} e {p₁} {p₂} {q₁} {q₂} {pᵣ} {qᵣ} {p̌} {q̌} {p̂} {q̂} P₁ P₂ Pᵣ P̌ P̂ =
    let PE = apᶠ (λ r → EvC Γ (I₁.⟦ 𝒞S (wk {A = A}) ⟧S δ') (I₂.⟦ (wk {A = A}) ⟧S (I₂.⟦ σ ⟧S γ₂)) r (fst (ΩS σ ω)))
                 (ptEq H m φ y {Γ ▷ A} {Γ} I₁.⟦ (wk {A = A}) ⟧S (⟦ (wk {A = A}) ⟧Sᴿ) (symᶠ (hapS I₁.⟦ nat σ ⟧≈s δ))
                                    (symᶠ (hapS I₁.⟦ nat (wk {A = A}) ⟧≈s δ')) W₂ (⟦ σ ⟧Sᴿ γᵣ))
        e₂ = coeᶠ PE (EvS (wk {A = A}) (EvS σ e))
        EEa = subE H m φ y ((wk {A = A}) ∘ σ) A δ (I₁.⟦ a [ (wk {A = A}) ∘ σ ]t ⟧t (I₁.⟦ 𝒞p Δ ⟧S δ))
        EEv = subE H m φ y σ (A [ (wk {A = A}) ]T) δ (I₁.⟦ (vz {Γ} {A}) [ σ ]t ⟧t (I₁.⟦ 𝒞p Δ ⟧S δ))
        Pa = natT₁ H m φ y a W₂ EEa
        Pᵣa = natTᴿ H m φ y a W₂ EEa (⟦ (wk {A = A}) ∘ σ ⟧Sᴿ γᵣ)
        P̂a = ≅ᶠ-sym (subT̂ H m φ y a (wk {A = A} ∘ σ) δ reflᶠ)
        Pv = natT₁ H m φ y (vz {Γ} {A}) W EEv
        Pᵣv = natTᴿ H m φ y (vz {Γ} {A}) W EEv (⟦ σ ⟧Sᴿ γᵣ)
        P̂v = ≅ᶠ-sym (subT̂ H m φ y (vz {Γ} {A}) σ δ reflᶠ)
        Fv = λ (z : I₁.⟦ A [ (wk {A = A}) ]T ⟧T (I₁.⟦ 𝒞p (Γ ▷ A) ⟧S δ'))
               (zᵣ : ⟦ A [ (wk {A = A}) ]T ⟧Tᴿ (coeCᴿ H m φ y {Γ ▷ A} W (⟦ σ ⟧Sᴿ γᵣ)) z (I₂.⟦ (vz {Γ} {A}) ⟧t (I₂.⟦ σ ⟧S γ₂)))
               (ẑ : I₁.⟦ 𝒞T (A [ (wk {A = A}) ]T) ⟧T (δ' , z))
             → EvT A (EvS (wk {A = A}) (EvS σ e)) {coeᶠ (subE H m φ y (wk {A = A}) A δ' z) z}
                   (trRel H m φ y A (symᶠ (hapS I₁.⟦ nat (wk {A = A}) ⟧≈s δ')) (subE H m φ y (wk {A = A}) A δ' z) zᵣ) (snd (ΩS σ ω)) ẑ
        tE₀ = EvTrG Fv {â' = I₁.⟦ 𝒞t ((vz {Γ} {A}) [ σ ]t) ⟧t δ} Pv Pᵣv P̂v (FL (vz {Γ} {A}) (EvS σ e))
        H∘ = Ev≈∘ A (wk {A = A}) σ e (cP₁ ([∘] {A = A} {(wk {A = A})} {σ}) (vz [ σ ]t) (I₁.⟦ 𝒞p Δ ⟧S δ))
                  (cP₂ ([∘] {A = A} {(wk {A = A})} {σ}) (vz [ σ ]t) γ₂) (cPᵣ ([∘] {A = A} {(wk {A = A})} {σ}) (vz [ σ ]t) γᵣ)
                  (cPω ([∘] {A = A} {(wk {A = A})} {σ}) (vz [ σ ]t) ω)
                  (cP̂ ([∘] {A = A} {(wk {A = A})} {σ}) (vz [ σ ]t) δ)
    in
    POE≅ {T' = λ z → I₁.⟦ 𝒞T (A [ (wk {A = A}) ∘ σ ]T) ⟧T (δ , z)}
          {Q' = λ a₁ a₂ aᵣ ǎ â → EvT A e₂ (trRel H m φ y A W₂ (subE H m φ y ((wk {A = A}) ∘ σ) A δ a₁) aᵣ) ǎ â}
          {p₁' = q₁} {p₂' = q₂} {pᵣ' = qᵣ} {p̌' = q̌}
          {p̂' = coeᶠ (Ev.IdT-β H m (𝒞T (A [ (wk {A = A}) ∘ σ ]T)) ((a [ (wk {A = A}) ∘ σ ]t) [ 𝒞p Δ ]t)
                                 ((coe ([∘] {A = A} {(wk {A = A})} {σ}) (vz [ σ ]t)) [ 𝒞p Δ ]t)
                                 (𝒞t (a [ (wk {A = A}) ∘ σ ]t)) (𝒞t (coe ([∘] {A = A} {(wk {A = A})} {σ}) (vz [ σ ]t))) δ q₁) q̂}
          {sᴱ' = EvTrG (λ z zᵣ ẑ → EvT A e₂ {z} zᵣ (Ωt a (fst (ΩS σ ω))) ẑ) {â' = I₁.⟦ 𝒞t (a [ (wk {A = A}) ∘ σ ]t) ⟧t δ}
                       Pa Pᵣa P̂a (FL a e₂)}
          {tᴱ' = coeV H∘ tE₀}
          (apᶠ I₁.⟦ A ⟧T (apᶠ fst (symᶠ W))) reflᶠ
          (λ a₁ a₁' a₂ a₂' Z₁ Z₂ → relEq≅ H m φ y A (apᶠ fst (symᶠ W)) (fstᴿ≅ H m φ y {A = A} W (⟦ σ ⟧Sᴿ γᵣ)) Z₁ Z₂)
          (λ a₂ a₂' Z₂ → apᶠ (ΩT A (fst (ΩS σ ω))) (≅→≡ᶠ Z₂))
          (λ a₁ a₁' Z₁ → apᶠ (λ z → I₁.⟦ 𝒞T A ⟧T (δ₀ , z))
                             (≅→≡ᶠ (≅ᶠ-tr Z₁ (≅ᶠ-sym (coe≅ᶠ (subE H m φ y ((wk {A = A}) ∘ σ) A δ a₁') a₁')))))
          (λ a₁ a₁' a₂ a₂' aᵣ aᵣ' ǎ ǎ' â â' Z₁ Z₂ Zᵣ Ž Ẑ →
             EvT≅ A reflᶠ reflᶠ γ≅ (hᶠ reflᶠ reflᶠ) (≅ᶠ-sym (coe≅ᶠ PE (EvS (wk {A = A}) (EvS σ e))))
                  (≅ᶠ-tr Z₁ (≅ᶠ-sym (coe≅ᶠ (subE H m φ y ((wk {A = A}) ∘ σ) A δ a₁') a₁'))) Z₂
                  (≅ᶠ-tr Zᵣ (trRel≅ H m φ y A W₂ (subE H m φ y ((wk {A = A}) ∘ σ) A δ a₁') aᵣ')) Ž Ẑ)
          (tm₁Coe H m φ y a (apᶠ fst W)) (≅ᶠ-tr (sndEq (symᶠ W)) (≅ᶠ-sym (coe≅ᶠ _ _)))
          (hᶠ reflᶠ reflᶠ) (≅ᶠ-sym (coe≅ᶠ _ _))
          (tmᴿ≅ H m φ y a (apᶠ fst (symᶠ W)) (fstᴿ≅ H m φ y {A = A} W (⟦ σ ⟧Sᴿ γᵣ))) (sndᴿ≅ H m φ y {A = A} W (⟦ σ ⟧Sᴿ γᵣ))
          (hᶠ reflᶠ reflᶠ) (cPω ([∘] {A = A} {(wk {A = A})} {σ}) (vz [ σ ]t) ω)
          (≅ᶠ-sym (EvG.subG-β H m a ((wk {A = A}) ∘ σ) (𝒞p Γ) (𝒞p Δ) (𝒞T A) (𝒞S ((wk {A = A}) ∘ σ)) (N₀ ((wk {A = A}) ∘ σ)) (nat ((wk {A = A}) ∘ σ)) (𝒞t a) δ))
          (≅ᶠ-sym (≅ᶠ-tr (EvG.coeG-β H m ([∘] {A = A} {(wk {A = A})} {σ}) (vz [ σ ]t) (𝒞p Δ) (𝒞T (A [ (wk {A = A}) ]T [ σ ]T))
                                       (𝒞T (A [ (wk {A = A}) ∘ σ ]T)) (𝒞≈ ([∘] {A = A} {(wk {A = A})} {σ})) (𝒞t (vz [ σ ]t)) δ)
                  (≅ᶠ-tr (EvG.subG-β H m (vz {Γ} {A}) σ (𝒞p (Γ ▷ A)) (𝒞p Δ) (𝒞T (A [ (wk {A = A}) ]T)) (𝒞S σ) (N₀ σ) (nat σ)
                                     (𝒞t (vz {Γ} {A})) δ)
                         (EvG.vzG-β H m A (𝒞p Γ) (𝒞T A) (N₀ (wk {A = A})) δ₀ (snd (fst δ')) (snd δ')))))
          (≅ᶠ-tr (coe≅ᶠ (subE H m φ y σ (IdV A a) δ p₁) p₁) P₁) P₂
          (≅ᶠ-tr (≅ᶠ-sym (trRel≅ H m φ y (IdV A a) W (subE H m φ y σ (IdV A a) δ p₁) pᵣ)) Pᵣ)
          P̌
          (≅ᶠ-tr (coe≅ᶠ _ _) (≅ᶠ-tr P̂ (≅ᶠ-sym (coe≅ᶠ _ _))))
          (≅ᶠ-tr {y = FL a e₂} (congE≅ (λ δ₁ γ₂₁ γᵣ₁ ω₁ e₁ → FL a {δ₁} {γ₂₁} {γᵣ₁} {ω₁} e₁) reflᶠ reflᶠ γ≅ (hᶠ reflᶠ reflᶠ)
                                       (≅ᶠ-sym (coe≅ᶠ PE (EvS (wk {A = A}) (EvS σ e)))))
                 (≅ᶠ-sym (EvTrG≅ (λ z zᵣ ẑ → EvT A e₂ {z} zᵣ (Ωt a (fst (ΩS σ ω))) ẑ) Pa Pᵣa P̂a (FL a e₂))))
          (≅ᶠ-sym (≅ᶠ-tr (coeV≅ H∘ tE₀)
                         (≅ᶠ-tr (EvTrG≅ Fv Pv Pᵣv P̂v (FL (vz {Γ} {A}) (EvS σ e)))
                                (FLvz≅ (EvS σ e)))))
    where
      δ' = I₁.⟦ 𝒞S σ ⟧S δ
      δ₀ = fst (fst δ')
      W : I₁.⟦ σ ⟧S (I₁.⟦ 𝒞p Δ ⟧S δ) ≡ᶠ I₁.⟦ 𝒞p (Γ ▷ A) ⟧S δ'
      W = symᶠ (hapS I₁.⟦ nat σ ⟧≈s δ)
      W₂ : I₁.⟦ wk {A = A} ∘ σ ⟧S (I₁.⟦ 𝒞p Δ ⟧S δ) ≡ᶠ I₁.⟦ 𝒞p Γ ⟧S (I₁.⟦ 𝒞S (wk {A = A} ∘ σ) ⟧S δ)
      W₂ = symᶠ (hapS I₁.⟦ nat (wk {A = A} ∘ σ) ⟧≈s δ)
      γ≅ : fst (coeCᴿ H m φ y {Γ ▷ A} W (⟦ σ ⟧Sᴿ γᵣ)) ≅ᶠ coeCᴿ H m φ y {Γ} W₂ (fst (⟦ σ ⟧Sᴿ γᵣ))
      γ≅ = ≅ᶠ-tr (fstᴿ≅ H m φ y {A = A} W (⟦ σ ⟧Sᴿ γᵣ)) (≅ᶠ-sym (coeCᴿ≅ H m φ y {Γ} W₂ (fst (⟦ σ ⟧Sᴿ γᵣ))))
  Ev≈ (IdV↑ {Γ} {Δ} {A = A} {a} {σ}) {(δ , y₁) , ŷ} {γ₂ , y₂} {γᵣ , yᵣ} {ω , y̌} (e₀ , yᴱ)
      {p₁} {p₂} {q₁} {q₂} {pᵣ} {qᵣ} {p̌} {q̌} {p̂} {q̂} P₁ P₂ Pᵣ P̌ P̂ =
    POE≅ (apᶠ I₁.⟦ A ⟧T (symᶠ W)) reflᶠ
          (λ a₁ a₁' a₂ a₂' Z₁ Z₂ → relEq≅ H m φ y A (apᶠ fst (symᶠ W↑)) (fstᴿ≅ H m φ y {A = A} W↑ (⟦ σ ⟧Sᴿ γᵣ , yᵣ)) Z₁ Z₂)
          (λ a₂ a₂' Z₂ → apᶠ (ΩT A (ΩS σ ω)) (≅→≡ᶠ Z₂))
          (λ a₁ a₁' Z₁ → apᶠ (λ w → I₁.⟦ 𝒞T A ⟧T (I₁.⟦ 𝒞S σ ⟧S δ , w))
                             (≅→≡ᶠ (≅ᶠ-tr Z₁ (≅ᶠ-sym (coe≅ᶠ (subE H m φ y σ A δ a₁') a₁')))))
          (λ a₁ a₁' a₂ a₂' aᵣ aᵣ' ǎ ǎ' â â' Z₁ Z₂ Zᵣ Ž Ẑ →
             EvT≅ A reflᶠ reflᶠ γ≅ (hᶠ reflᶠ reflᶠ) e≅
                  (≅ᶠ-tr Z₁ (≅ᶠ-sym (coe≅ᶠ (subE H m φ y σ A δ a₁') a₁'))) Z₂
                  (≅ᶠ-tr Zᵣ (trRel≅ H m φ y A W (subE H m φ y σ A δ a₁') aᵣ')) Ž Ẑ)
          (tm₁Coe H m φ y a W) (coe≅ᶠ (subE H m φ y σ A δ y₁) y₁) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ)
          (tmᴿ≅ H m φ y a (apᶠ fst (symᶠ W↑)) (fstᴿ≅ H m φ y {A = A} W↑ (⟦ σ ⟧Sᴿ γᵣ , yᵣ))) (sndᴿ≅ H m φ y {A = A} W↑ (⟦ σ ⟧Sᴿ γᵣ , yᵣ))
          (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ)
          (≅ᶠ-sym (EvG.subG-β H m a σ (𝒞p Γ) (𝒞p Δ) (𝒞T A) (𝒞S σ) (N₀ σ) (nat σ) (𝒞t a) δ))
          (hᶠ reflᶠ reflᶠ)
          (≅ᶠ-tr (coe≅ᶠ (subE H m φ y (_↑ {A = A} σ) (IdV A a) ((δ , y₁) , ŷ) p₁) p₁) P₁) P₂
          (≅ᶠ-tr (≅ᶠ-sym (trRel≅ H m φ y (IdV A a) W↑ (subE H m φ y (_↑ {A = A} σ) (IdV A a) ((δ , y₁) , ŷ) p₁) pᵣ)) Pᵣ)
          P̌
          (≅ᶠ-tr (coe≅ᶠ _ _) (≅ᶠ-tr P̂ (≅ᶠ-sym (coe≅ᶠ _ _))))
          (≅ᶠ-tr (FL≅ a reflᶠ reflᶠ γ≅ (hᶠ reflᶠ reflᶠ) e≅)
                 (≅ᶠ-sym (EvTrG≅ (λ z zᵣ ẑ → EvT A (EvS σ e₀) {z} zᵣ (Ωt a (ΩS σ ω)) ẑ) _ _ _ (FL a (EvS σ e₀)))))
          (pairEvSnd≅ A (⟦ σ ⟧Sᴿ γᵣ) yᵣ W↑ W (subE H m φ y σ A δ y₁) reflᶠ (hᶠ reflᶠ reflᶠ) (EvS σ e₀) yᴱ)
    where
      W : I₁.⟦ σ ⟧S (I₁.⟦ 𝒞p Δ ⟧S δ) ≡ᶠ I₁.⟦ 𝒞p Γ ⟧S (I₁.⟦ 𝒞S σ ⟧S δ)
      W = symᶠ (hapS I₁.⟦ nat σ ⟧≈s δ)
      W↑ : (I₁.⟦ σ ⟧S (I₁.⟦ 𝒞p Δ ⟧S δ) , y₁) ≡ᶠ I₁.⟦ 𝒞p (Γ ▷ A) ⟧S (I₁.⟦ 𝒞S (_↑ {A = A} σ) ⟧S ((δ , y₁) , ŷ))
      W↑ = symᶠ (hapS I₁.⟦ nat (_↑ {A = A} σ) ⟧≈s ((δ , y₁) , ŷ))
      γ≅ : fst (coeCᴿ H m φ y {Γ ▷ A} W↑ (⟦ σ ⟧Sᴿ γᵣ , yᵣ)) ≅ᶠ coeCᴿ H m φ y W (⟦ σ ⟧Sᴿ γᵣ)
      γ≅ = ≅ᶠ-tr (fstᴿ≅ H m φ y {A = A} W↑ (⟦ σ ⟧Sᴿ γᵣ , yᵣ)) (≅ᶠ-sym (coe≅ᶠ _ _))
      e≅ = pairEvFst≅ A (⟦ σ ⟧Sᴿ γᵣ) yᵣ W↑ W (subE H m φ y σ A δ y₁) reflᶠ (hᶠ reflᶠ reflᶠ) (EvS σ e₀) yᴱ
  Ev≈ {Γ} (ΠoC {B = B} {B'} eB) {δ} {γ₂} {γᵣ} {ω} e P₁ P₂ Pᵣ Pω P̂ =
    Π≡ λ o₁ → Π≡ λ o₂ → Π≡ λ p → Π≡ λ ô₁ → Π≡ λ ô₂ → Π≡ λ q → ΠoCpt eB e P₁ P₂ Pᵣ Pω P̂ o₁ o₂ p ô₁ ô₂ q
  Ev≈ {Γ} (ΠC {A = A} {A'} {B} {B'} d eB) {δ} {γ₂} {γᵣ} {ω} e {f₁} {f₂} {g₁} {g₂} {fᵣ} {gᵣ} {f̌} {ǧ} {f̂} {ĝ} P₁ P₂ Pᵣ P̌ P̂ =
    Π≅ (hap I₁.⟦ d ⟧≈ x) λ a₁ a₁' Z₁ → Π≅ (hap I₂.⟦ d ⟧≈ γ₂) λ a₂ a₂' Z₂ → Π≅ (ERel Z₁ Z₂) λ aᵣ aᵣ' Zᵣ →
    Π≅ (EΩ Z₂) λ ǎ ǎ' Ž →
    Π≅ (ETy a₁ a₁' Z₁) λ â â' Ẑ → Π≅ (Ev≈ d e Z₁ Z₂ Zᵣ Ž Ẑ) λ eA eA' Zᴱ →
    trᶠ {y = EvT B' (pairEvS (wk {A = A}) (coe ([]≈ {σ = wk {A = A}} d) (vz {Γ} {A})) (e , eA)
                              (coeV (coeSubP d (wk {A = A}) (vz {Γ} {A}) (e , eA)) (FL (vz {Γ} {A}) (e , eA))))
                 (trRel H m φ y B' (Wρ a₁ â) (subE H m φ y ρ B' ((δ , a₁) , â) (coeᶠ (hap I₁.⟦ eB ⟧≈ (x , a₁)) (f₁ a₁)))
                        (coeᶠ (hap5 ⟦ eB ⟧≈ᴿ (x , a₁) (γ₂ , a₂) (γᵣ , aᵣ) (f₁ a₁) (f₂ a₂)) (fᵣ a₁ a₂ aᵣ)))
                 (coeᶠ (hapΩ (Ω≈ eB) (γ₂ , a₂) (ω , ǎ) (f₂ a₂)) (f̌ a₂ ǎ))
                 (cT H m φ y eB ((δ , a₁) , â) (f₁ a₁) (f̂ a₁ â))}
        (Ev≈ eB {(δ , a₁) , â} {γ₂ , a₂} {γᵣ , aᵣ} {ω , ǎ} (e , eA)
             (≅ᶠ-sym (coe≅ᶠ (hap I₁.⟦ eB ⟧≈ (x , a₁)) (f₁ a₁)))
             (≅ᶠ-sym (coe≅ᶠ (hap I₂.⟦ eB ⟧≈ (γ₂ , a₂)) (f₂ a₂)))
             (≅ᶠ-sym (coe≅ᶠ (hap5 ⟦ eB ⟧≈ᴿ (x , a₁) (γ₂ , a₂) (γᵣ , aᵣ) (f₁ a₁) (f₂ a₂)) (fᵣ a₁ a₂ aᵣ)))
             (≅ᶠ-sym (coe≅ᶠ (hapΩ (Ω≈ eB) (γ₂ , a₂) (ω , ǎ) (f₂ a₂)) (f̌ a₂ ǎ)))
             (≅ᶠ-sym (cT≅ H m φ y eB ((δ , a₁) , â) (f₁ a₁) (f̂ a₁ â))))
        (EvT≅ B' (δeqF a₁ a₁' Z₁ â â' Ẑ) (apᶠ (λ w → (γ₂ , w)) (c₂≡ Z₂))
              (≅ᶠ-tr (coeCᴿ≅ H m φ y {Γ ▷ A'} (Wρ a₁ â) (⟦ ρ ⟧Sᴿ (γᵣ , aᵣ))) (pairᴿ≅' H m φ y A' γᵣ (c₁≡ Z₁) (c₂≡ Z₂) (cᵣ≅ Zᵣ)))
              (cong2≅ (λ v (ṽ : ΩT A' ω v) → _,_ {B = λ w → ΩT A' w v} ω ṽ)
                      (≅ᶠ-tr (coe≅ᶠ (hap I₂.⟦ []≈ {σ = wk {A = A}} d ⟧≈ (γ₂ , a₂)) a₂) Z₂) (≅ᶠ-tr (coe≅ᶠ _ ǎ) Ž))
              (Σ≅D (apᶠ (λ r → EvC Γ δ γ₂ r ω) (≅→≡ᶠ (fstᴿ≅ H m φ y {A = A'} (Wρ a₁ â) (γᵣ , cᵣ a₁ a₂ aᵣ))))
                   (λ z z' Z → EvT≅ A' reflᶠ reflᶠ (fstᴿ≅ H m φ y {A = A'} (Wρ a₁ â) (γᵣ , cᵣ a₁ a₂ aᵣ)) (hᶠ reflᶠ reflᶠ) Z
                                    (≅ᶠ-tr (c₁≅ a₁ â) Z₁) (≅ᶠ-tr (coe≅ᶠ (hap I₂.⟦ []≈ {σ = wk {A = A}} d ⟧≈ (γ₂ , a₂)) a₂) Z₂)
                                    (≅ᶠ-tr (sndᴿ≅ H m φ y {A = A'} (Wρ a₁ â) (γᵣ , cᵣ a₁ a₂ aᵣ)) (cᵣ≅ Zᵣ))
                                    (≅ᶠ-tr (coe≅ᶠ _ ǎ) Ž) (≅ᶠ-tr (ĉ≅ a₁ â) Ẑ))
                   (coeV≅ _ e) (≅ᶠ-tr (coeV≅ _ _) (≅ᶠ-tr (coeV≅ _ _) (≅ᶠ-tr (coeV≅ _ eA) Zᴱ))))
              (≅ᶠ-tr (coe≅ᶠ (subE H m φ y ρ B' ((δ , a₁) , â) (coeᶠ (hap I₁.⟦ eB ⟧≈ (x , a₁)) (f₁ a₁))) _)
                     (≅ᶠ-tr (coe≅ᶠ (hap I₁.⟦ eB ⟧≈ (x , a₁)) (f₁ a₁)) (f₁app Z₁)))
              (≅ᶠ-tr (coe≅ᶠ (hap I₂.⟦ eB ⟧≈ (γ₂ , a₂)) (f₂ a₂)) (f₂app Z₂))
              (≅ᶠ-tr (≅ᶠ-sym (trRel≅ H m φ y B' (Wρ a₁ â) (subE H m φ y ρ B' ((δ , a₁) , â) (coeᶠ (hap I₁.⟦ eB ⟧≈ (x , a₁)) (f₁ a₁))) _))
                     (≅ᶠ-tr (coe≅ᶠ (hap5 ⟦ eB ⟧≈ᴿ (x , a₁) (γ₂ , a₂) (γᵣ , aᵣ) (f₁ a₁) (f₂ a₂)) (fᵣ a₁ a₂ aᵣ))
                            (fᵣapp Z₁ Z₂ Zᵣ)))
              (≅ᶠ-tr (coe≅ᶠ (hapΩ (Ω≈ eB) (γ₂ , a₂) (ω , ǎ) (f₂ a₂)) (f̌ a₂ ǎ)) (f̌app Z₂ Ž))
              (≅ᶠ-tr (cT≅ H m φ y eB ((δ , a₁) , â) (f₁ a₁) (f̂ a₁ â)) (f̂app Z₁ Ẑ)))
    where
      x = I₁.⟦ 𝒞p Γ ⟧S δ
      ρ : Sub (Γ ▷ A) (Γ ▷ A')
      ρ = _,_ {A = A'} (wk {A = A}) (coe ([]≈ {σ = wk {A = A}} d) (vz {Γ} {A}))
      pt : (v : I₁.⟦ A ⟧T x) → I₁.⟦ 𝒞T A ⟧T (δ , v) → I₁.⟦ 𝒞C (Γ ▷ A) ⟧C
      pt v z = (δ , v) , z
      Wρ : (v : I₁.⟦ A ⟧T x) (z : I₁.⟦ 𝒞T A ⟧T (δ , v))
         → I₁.⟦ ρ ⟧S (I₁.⟦ 𝒞p (Γ ▷ A) ⟧S (pt v z)) ≡ᶠ I₁.⟦ 𝒞p (Γ ▷ A') ⟧S (I₁.⟦ 𝒞S ρ ⟧S (pt v z))
      Wρ v z = symᶠ (hapS I₁.⟦ nat ρ ⟧≈s (pt v z))
      c₁≡ : {v : I₁.⟦ A ⟧T x} {v' : I₁.⟦ A' ⟧T x} → v ≅ᶠ v' → coeᶠ (hap I₁.⟦ []≈ {σ = wk {A = A}} d ⟧≈ (x , v)) v ≡ᶠ v'
      c₁≡ {v} V = ≅→≡ᶠ (≅ᶠ-tr (coe≅ᶠ (hap I₁.⟦ []≈ {σ = wk {A = A}} d ⟧≈ (x , v)) v) V)
      c₂≡ : {z : I₂.⟦ A ⟧T γ₂} {z' : I₂.⟦ A' ⟧T γ₂} → z ≅ᶠ z' → coeᶠ (hap I₂.⟦ []≈ {σ = wk {A = A}} d ⟧≈ (γ₂ , z)) z ≡ᶠ z'
      c₂≡ {z} Z = ≅→≡ᶠ (≅ᶠ-tr (coe≅ᶠ (hap I₂.⟦ []≈ {σ = wk {A = A}} d ⟧≈ (γ₂ , z)) z) Z)
      cᵣ : (v : I₁.⟦ A ⟧T x) (z : I₂.⟦ A ⟧T γ₂) (w : ⟦ A ⟧Tᴿ γᵣ v z) → ⟦ A' ⟧Tᴿ γᵣ _ _
      cᵣ v z w = coeᶠ (hap5 ⟦ []≈ {σ = wk {A = A}} d ⟧≈ᴿ (x , v) (γ₂ , z) (γᵣ , w) v z) w
      cᵣ≅ : {v : I₁.⟦ A ⟧T x} {z : I₂.⟦ A ⟧T γ₂} {w : ⟦ A ⟧Tᴿ γᵣ v z} {v' : I₁.⟦ A' ⟧T x} {z' : I₂.⟦ A' ⟧T γ₂}
            {w' : ⟦ A' ⟧Tᴿ γᵣ v' z'} → w ≅ᶠ w' → cᵣ v z w ≅ᶠ w'
      cᵣ≅ {v} {z} {w} Wz = ≅ᶠ-tr (coe≅ᶠ (hap5 ⟦ []≈ {σ = wk {A = A}} d ⟧≈ᴿ (x , v) (γ₂ , z) (γᵣ , w) v z) w) Wz
      c₁≅ : (v : I₁.⟦ A ⟧T x) (z : I₁.⟦ 𝒞T A ⟧T (δ , v)) → snd (fst (I₁.⟦ 𝒞S ρ ⟧S (pt v z))) ≅ᶠ v
      c₁≅ v z = ≅ᶠ-tr (sndEq (hapS I₁.⟦ nat ρ ⟧≈s (pt v z))) (coe≅ᶠ (hap I₁.⟦ []≈ {σ = wk {A = A}} d ⟧≈ (x , v)) v)
      ĉ≅ : (v : I₁.⟦ A ⟧T x) (z : I₁.⟦ 𝒞T A ⟧T (δ , v)) → snd (I₁.⟦ 𝒞S ρ ⟧S (pt v z)) ≅ᶠ z
      ĉ≅ v z = ρĉ≅ H m φ y d δ v z
      δeqF : (v : I₁.⟦ A ⟧T x) (v' : I₁.⟦ A' ⟧T x) → v ≅ᶠ v' → (z : I₁.⟦ 𝒞T A ⟧T (δ , v)) (z' : I₁.⟦ 𝒞T A' ⟧T (δ , v'))
           → z ≅ᶠ z' → I₁.⟦ 𝒞S ρ ⟧S (pt v z) ≡ᶠ ((δ , v') , z')
      δeqF v v' V z z' Z = pair2≡ δ (≅→≡ᶠ (≅ᶠ-tr (c₁≅ v z) V)) (≅ᶠ-tr (ĉ≅ v z) Z)
      ERel : {a₁ : I₁.⟦ A ⟧T x} {a₁' : I₁.⟦ A' ⟧T x} {a₂ : I₂.⟦ A ⟧T γ₂} {a₂' : I₂.⟦ A' ⟧T γ₂}
           → a₁ ≅ᶠ a₁' → a₂ ≅ᶠ a₂' → ⟦ A ⟧Tᴿ γᵣ a₁ a₂ ≡ᶠ ⟦ A' ⟧Tᴿ γᵣ a₁' a₂'
      ERel {a₁} {_} {a₂} Z₁ Z₂ =
        trᶠ (hap5 ⟦ d ⟧≈ᴿ x γ₂ γᵣ a₁ a₂)
            (relEq≅ H m φ y A' reflᶠ (hᶠ reflᶠ reflᶠ) (≅ᶠ-tr (coe≅ᶠ (hap I₁.⟦ d ⟧≈ x) a₁) Z₁) (≅ᶠ-tr (coe≅ᶠ (hap I₂.⟦ d ⟧≈ γ₂) a₂) Z₂))
      EΩ : {z : I₂.⟦ A ⟧T γ₂} {z' : I₂.⟦ A' ⟧T γ₂} → z ≅ᶠ z' → ΩT A ω z ≡ᶠ ΩT A' ω z'
      EΩ {z} Z = trᶠ (hapΩ (Ω≈ d) γ₂ ω z) (apᶠ (ΩT A' ω) (≅→≡ᶠ (≅ᶠ-tr (coe≅ᶠ (hap I₂.⟦ d ⟧≈ γ₂) z) Z)))
      ETy : (a₁ : I₁.⟦ A ⟧T x) (a₁' : I₁.⟦ A' ⟧T x) → a₁ ≅ᶠ a₁' → I₁.⟦ 𝒞T A ⟧T (δ , a₁) ≡ᶠ I₁.⟦ 𝒞T A' ⟧T (δ , a₁')
      ETy a₁ a₁' Z₁ = trᶠ (cTy H m φ y d δ a₁) (apᶠ (λ w → I₁.⟦ 𝒞T A' ⟧T (δ , w)) (≅→≡ᶠ (≅ᶠ-tr (coe≅ᶠ (hap I₁.⟦ d ⟧≈ x) a₁) Z₁)))
      CB₁ : (v : I₁.⟦ A ⟧T x) (v' : I₁.⟦ A' ⟧T x) → v ≅ᶠ v' → I₁.⟦ B ⟧T (x , v) ≡ᶠ I₁.⟦ B' ⟧T (x , v')
      CB₁ v v' V = trᶠ (hap I₁.⟦ eB ⟧≈ (x , v)) (apᶠ (λ w → I₁.⟦ B' ⟧T (x , w)) (c₁≡ V))
      CB₂ : (z : I₂.⟦ A ⟧T γ₂) (z' : I₂.⟦ A' ⟧T γ₂) → z ≅ᶠ z' → I₂.⟦ B ⟧T (γ₂ , z) ≡ᶠ I₂.⟦ B' ⟧T (γ₂ , z')
      CB₂ z z' Z = trᶠ (hap I₂.⟦ eB ⟧≈ (γ₂ , z)) (apᶠ (λ w → I₂.⟦ B' ⟧T (γ₂ , w)) (c₂≡ Z))
      f₁app : {v : I₁.⟦ A ⟧T x} {v' : I₁.⟦ A' ⟧T x} → v ≅ᶠ v' → f₁ v ≅ᶠ g₁ v'
      f₁app V = app≅ {f = f₁} {g = g₁} (hap I₁.⟦ d ⟧≈ x) CB₁ P₁ V
      f₂app : {z : I₂.⟦ A ⟧T γ₂} {z' : I₂.⟦ A' ⟧T γ₂} → z ≅ᶠ z' → f₂ z ≅ᶠ g₂ z'
      f₂app Z = app≅ {f = f₂} {g = g₂} (hap I₂.⟦ d ⟧≈ γ₂) CB₂ P₂ Z
      CBᵣ : {v : I₁.⟦ A ⟧T x} {v' : I₁.⟦ A' ⟧T x} {z : I₂.⟦ A ⟧T γ₂} {z' : I₂.⟦ A' ⟧T γ₂}
            (w : ⟦ A ⟧Tᴿ γᵣ v z) (w' : ⟦ A' ⟧Tᴿ γᵣ v' z') → v ≅ᶠ v' → z ≅ᶠ z' → w ≅ᶠ w'
          → ⟦ B ⟧Tᴿ {x , v} {γ₂ , z} (γᵣ , w) (f₁ v) (f₂ z) ≡ᶠ ⟦ B' ⟧Tᴿ {x , v'} {γ₂ , z'} (γᵣ , w') (g₁ v') (g₂ z')
      CBᵣ {v} {_} {z} w w' V Z Wz =
        trᶠ (hap5 ⟦ eB ⟧≈ᴿ (x , v) (γ₂ , z) (γᵣ , w) (f₁ v) (f₂ z))
            (relEq≅₂ H m φ y B' (apᶠ (λ u → (x , u)) (c₁≡ V)) (apᶠ (λ u → (γ₂ , u)) (c₂≡ Z))
                     (pairᴿ≅' H m φ y A' γᵣ (c₁≡ V) (c₂≡ Z) (cᵣ≅ Wz))
                     (≅ᶠ-tr (coe≅ᶠ (hap I₁.⟦ eB ⟧≈ (x , v)) (f₁ v)) (f₁app V))
                     (≅ᶠ-tr (coe≅ᶠ (hap I₂.⟦ eB ⟧≈ (γ₂ , z)) (f₂ z)) (f₂app Z)))
      fᵣapp : {a₁ : I₁.⟦ A ⟧T x} {a₁' : I₁.⟦ A' ⟧T x} {a₂ : I₂.⟦ A ⟧T γ₂} {a₂' : I₂.⟦ A' ⟧T γ₂}
              {aᵣ : ⟦ A ⟧Tᴿ γᵣ a₁ a₂} {aᵣ' : ⟦ A' ⟧Tᴿ γᵣ a₁' a₂'}
            → a₁ ≅ᶠ a₁' → a₂ ≅ᶠ a₂' → aᵣ ≅ᶠ aᵣ' → fᵣ a₁ a₂ aᵣ ≅ᶠ gᵣ a₁' a₂' aᵣ'
      fᵣapp {a₁} {a₁'} {a₂} {a₂'} {aᵣ} {aᵣ'} Z₁ Z₂ Zᵣ =
        app≅ {f = fᵣ a₁ a₂} {g = gᵣ a₁' a₂'} (ERel Z₁ Z₂) (λ w w' Wz → CBᵣ w w' Z₁ Z₂ Wz)
             (app≅ {f = fᵣ a₁} {g = gᵣ a₁'} (hap I₂.⟦ d ⟧≈ γ₂)
                   (λ z z' Z → Π≅ (ERel Z₁ Z) λ w w' Wz → CBᵣ w w' Z₁ Z Wz)
                   (app≅ {f = fᵣ} {g = gᵣ} (hap I₁.⟦ d ⟧≈ x)
                         (λ v v' V → Π≅ (hap I₂.⟦ d ⟧≈ γ₂) λ z z' Z → Π≅ (ERel V Z) λ w w' Wz → CBᵣ w w' V Z Wz)
                         Pᵣ Z₁) Z₂) Zᵣ
      CBω : (z : I₂.⟦ A ⟧T γ₂) (z' : I₂.⟦ A' ⟧T γ₂) → z ≅ᶠ z' → (ž : ΩT A ω z) (ž' : ΩT A' ω z') → ž ≅ᶠ ž'
          → ΩT B {γ₂ , z} (ω , ž) (f₂ z) ≡ᶠ ΩT B' {γ₂ , z'} (ω , ž') (g₂ z')
      CBω z z' Z ž ž' Ž =
        trᶠ (hapΩ (Ω≈ eB) (γ₂ , z) (ω , ž) (f₂ z))
            (ΩTEq H m φ y B' (apᶠ (λ w → (γ₂ , w)) (c₂≡ Z))
                  (cong2≅ (λ v (ṽ : ΩT A' ω v) → _,_ {B = λ w → ΩT A' w v} ω ṽ)
                          (≅ᶠ-tr (coe≅ᶠ (hap I₂.⟦ []≈ {σ = wk {A = A}} d ⟧≈ (γ₂ , z)) z) Z) (≅ᶠ-tr (coe≅ᶠ _ ž) Ž))
                  (≅ᶠ-tr (coe≅ᶠ (hap I₂.⟦ eB ⟧≈ (γ₂ , z)) (f₂ z)) (f₂app Z)))
      f̌app : {z : I₂.⟦ A ⟧T γ₂} {z' : I₂.⟦ A' ⟧T γ₂} {ž : ΩT A ω z} {ž' : ΩT A' ω z'} → z ≅ᶠ z' → ž ≅ᶠ ž' → f̌ z ž ≅ᶠ ǧ z' ž'
      f̌app {z} {z'} {ž} {ž'} Z Ž =
        app≅ {f = f̌ z} {g = ǧ z'} (EΩ Z) (λ w w' Wz → CBω z z' Z w w' Wz)
             (app≅ {f = f̌} {g = ǧ} (hap I₂.⟦ d ⟧≈ γ₂) (λ v v' V → Π≅ (EΩ V) λ w w' Wz → CBω v v' V w w' Wz) P̌ Z) Ž
      CB̂ : (v : I₁.⟦ A ⟧T x) (v' : I₁.⟦ A' ⟧T x) → v ≅ᶠ v' → (z : I₁.⟦ 𝒞T A ⟧T (δ , v)) (z' : I₁.⟦ 𝒞T A' ⟧T (δ , v'))
         → z ≅ᶠ z' → I₁.⟦ 𝒞T B ⟧T (pt v z , f₁ v) ≡ᶠ I₁.⟦ 𝒞T B' ⟧T (((δ , v') , z') , g₁ v')
      CB̂ v v' V z z' Z =
        trᶠ (cTy H m φ y eB (pt v z) (f₁ v))
            (apᶠ I₁.⟦ 𝒞T B' ⟧T
                 (pairD≡ (δeqF v v' V z z' Z)
                         (≅ᶠ-tr (coe≅ᶠ (subE H m φ y ρ B' (pt v z) (coeᶠ (hap I₁.⟦ eB ⟧≈ (x , v)) (f₁ v))) _)
                                (≅ᶠ-tr (coe≅ᶠ (hap I₁.⟦ eB ⟧≈ (x , v)) (f₁ v)) (f₁app V)))))
      f̂app : {a₁ : I₁.⟦ A ⟧T x} {a₁' : I₁.⟦ A' ⟧T x} {â : I₁.⟦ 𝒞T A ⟧T (δ , a₁)} {â' : I₁.⟦ 𝒞T A' ⟧T (δ , a₁')}
           → a₁ ≅ᶠ a₁' → â ≅ᶠ â' → f̂ a₁ â ≅ᶠ ĝ a₁' â'
      f̂app {a₁} {a₁'} {â} {â'} Z₁ Ẑ =
        app≅ {f = f̂ a₁} {g = ĝ a₁'} (ETy a₁ a₁' Z₁) (λ z z' Z → CB̂ a₁ a₁' Z₁ z z' Z)
             (app≅ {f = f̂} {g = ĝ} (hap I₁.⟦ d ⟧≈ x) (λ v v' V → Π≅ (ETy v v' V) λ z z' Z → CB̂ v v' V z z' Z) P̂ Z₁) Ẑ
  Ev≈ ([≈s] {A = A} {σ} {τ} eq) {δ} {γ₂} {γᵣ} {ω} e {a₁} {a₂} {b₁} {b₂} {aᵣ} {bᵣ} P₁ P₂ Pᵣ Pω P̂ =
    EvT≅ A (hapS I₁.⟦ 𝒞≈s eq ⟧≈s δ) (hapS I₂.⟦ eq ⟧≈s γ₂) (ptR H m φ y eq γᵣ) (ptΩ H m φ y eq ω) (Ev≈s eq e)
         (≅ᶠ-tr (coe≅ᶠ (subE H m φ y σ A δ a₁) a₁) (≅ᶠ-tr P₁ (≅ᶠ-sym (coe≅ᶠ (subE H m φ y τ A δ b₁) b₁)))) P₂
         (≅ᶠ-tr (≅ᶠ-sym (trRel≅ H m φ y A (symᶠ (hapS I₁.⟦ nat σ ⟧≈s δ)) (subE H m φ y σ A δ a₁) aᵣ))
                (≅ᶠ-tr Pᵣ (trRel≅ H m φ y A (symᶠ (hapS I₁.⟦ nat τ ⟧≈s δ)) (subE H m φ y τ A δ b₁) bᵣ))) Pω P̂
  Ev≈ (IdC {Γ} {A} {B} {s} {t} {s'} {t'} eq es et) {δ} {γ₂} {γᵣ} {ω} e P₁ P₂ Pᵣ Pω P̂ =
    POE≅ (hap I₁.⟦ eq ⟧≈ x) (hap I₂.⟦ eq ⟧≈ γ₂)
          (λ a₁ a₁' a₂ a₂' Z₁ Z₂ → trᶠ (hap5 ⟦ eq ⟧≈ᴿ x γ₂ γᵣ a₁ a₂)
                                       (relEq≅ H m φ y B reflᶠ (hᶠ reflᶠ reflᶠ) (≅ᶠ-tr (coe≅ᶠ (hap I₁.⟦ eq ⟧≈ x) a₁) Z₁)
                                               (≅ᶠ-tr (coe≅ᶠ (hap I₂.⟦ eq ⟧≈ γ₂) a₂) Z₂)))
          (λ a₂ a₂' Z₂ → trᶠ (hapΩ (Ω≈ eq) γ₂ ω a₂)
                             (apᶠ (ΩT B ω) (≅→≡ᶠ (≅ᶠ-tr (coe≅ᶠ (hap I₂.⟦ eq ⟧≈ γ₂) a₂) Z₂))))
          (λ a₁ a₁' Z₁ → trᶠ (cTy H m φ y eq δ a₁)
                             (apᶠ (λ z → I₁.⟦ 𝒞T B ⟧T (δ , z)) (≅→≡ᶠ (≅ᶠ-tr (coe≅ᶠ (hap I₁.⟦ eq ⟧≈ x) a₁) Z₁))))
          (λ a₁ a₁' a₂ a₂' aᵣ aᵣ' ǎ ǎ' â â' Z₁ Z₂ Zᵣ Ž Ẑ → Ev≈ eq e Z₁ Z₂ Zᵣ Ž Ẑ)
          (≅ᶠ-tr (cP₁ eq s x) (tv₁ H m φ y es x)) (≅ᶠ-tr (cP₁ eq t x) (tv₁ H m φ y et x))
          (≅ᶠ-tr (cP₂ eq s γ₂) (tv₂ H m φ y es γ₂)) (≅ᶠ-tr (cP₂ eq t γ₂) (tv₂ H m φ y et γ₂))
          (≅ᶠ-tr (cPᵣ eq s γᵣ) (tvᴿ H m φ y es γᵣ)) (≅ᶠ-tr (cPᵣ eq t γᵣ) (tvᴿ H m φ y et γᵣ))
          (≅ᶠ-tr (cPω eq s ω) (tvΩ H m φ y es ω)) (≅ᶠ-tr (cPω eq t ω) (tvΩ H m φ y et ω))
          (≅ᶠ-tr (cP̂ eq s δ) (tv̂ H m φ y es δ)) (≅ᶠ-tr (cP̂ eq t δ) (tv̂ H m φ y et δ))
          P₁ P₂ Pᵣ Pω (≅ᶠ-tr (coe≅ᶠ _ _) (≅ᶠ-tr P̂ (≅ᶠ-sym (coe≅ᶠ _ _))))
          (≅ᶠ-tr (≅ᶠ-sym (FLcoe≅ eq s e)) (Ev≈t es e)) (≅ᶠ-tr (≅ᶠ-sym (FLcoe≅ eq t e)) (Ev≈t et e))
    where
      x = I₁.⟦ 𝒞p Γ ⟧S δ

  ΠoCpt {Γ} {B} {B'} eB {δ} {γ₂} {γᵣ} {ω} e {f₁} {f₂} {g₁} {g₂} {fᵣ} {gᵣ} {f̌} {ǧ} {f̂} {ĝ} P₁ P₂ Pᵣ P̌ P̂ o₁ o₂ p ô₁ ô₂ q =
    Ev≈ eB {(δ , o₁) , ô₁} {γ₂ , o₂} {γᵣ , p} {ω , ô₂} (e , q) (f₁≅ o₁) (f₂≅ o₂)
        (appS≅ (λ p → R≡ o₁ o₂ p) (appS≅ (λ o₂ → Π≡ λ p → R≡ o₁ o₂ p)
                                         (appS≅ (λ o₁ → Π≡ λ o₂ → Π≡ λ p → R≡ o₁ o₂ p) Pᵣ o₁) o₂) p)
        (appS≅ (λ ô → TΩ≡ o₂ ô) (appS≅ (λ o → Π≡ λ ô → TΩ≡ o ô) P̌ o₂) ô₂)
        (appS≅ (λ ô → T≡ o₁ ô) (appS≅ (λ o₁ → Π≡ λ ô → T≡ o₁ ô) P̂ o₁) ô₁)
    where
      x = I₁.⟦ 𝒞p Γ ⟧S δ
      f₁≅ : (o : Ob) → f₁ o ≅ᶠ g₁ o
      f₁≅ = appS≅ (λ o → hap I₁.⟦ eB ⟧≈ (x , o)) P₁
      f₂≅ : (o : Ob) → f₂ o ≅ᶠ g₂ o
      f₂≅ = appS≅ (λ o → hap I₂.⟦ eB ⟧≈ (γ₂ , o)) P₂
      R≡ : (o₁ o₂ : Ob) (p : o₁ ≡ o₂)
         → ⟦ B ⟧Tᴿ {x , o₁} {γ₂ , o₂} (γᵣ , p) (f₁ o₁) (f₂ o₂) ≡ᶠ ⟦ B' ⟧Tᴿ {x , o₁} {γ₂ , o₂} (γᵣ , p) (g₁ o₁) (g₂ o₂)
      R≡ o₁ o₂ p =
        trᶠ (hap5 ⟦ eB ⟧≈ᴿ (x , o₁) (γ₂ , o₂) (γᵣ , p) (f₁ o₁) (f₂ o₂))
            (relEq≅ H m φ y B' reflᶠ (hᶠ reflᶠ reflᶠ) (≅ᶠ-tr (coe≅ᶠ (hap I₁.⟦ eB ⟧≈ (x , o₁)) (f₁ o₁)) (f₁≅ o₁))
                    (≅ᶠ-tr (coe≅ᶠ (hap I₂.⟦ eB ⟧≈ (γ₂ , o₂)) (f₂ o₂)) (f₂≅ o₂)))
      TΩ≡ : (o : Ob) (ô : H y o) → ΩT B {γ₂ , o} (ω , ô) (f₂ o) ≡ᶠ ΩT B' {γ₂ , o} (ω , ô) (g₂ o)
      TΩ≡ o ô =
        trᶠ (hapΩ (Ω≈ eB) (γ₂ , o) (ω , ô) (f₂ o))
            (apᶠ (ΩT B' {γ₂ , o} (ω , ô)) (≅→≡ᶠ (≅ᶠ-tr (coe≅ᶠ (hap I₂.⟦ eB ⟧≈ (γ₂ , o)) (f₂ o)) (f₂≅ o))))
      T≡ : (o : Ob) (ô : H (I₁.⟦ 𝒞y Γ ⟧o δ) o)
         → I₁.⟦ 𝒞T B ⟧T (((δ , o) , ô) , f₁ o) ≡ᶠ I₁.⟦ 𝒞T B' ⟧T (((δ , o) , ô) , g₁ o)
      T≡ o ô =
        trᶠ (cTy H m φ y eB ((δ , o) , ô) (f₁ o))
            (apᶠ (λ z → I₁.⟦ 𝒞T B' ⟧T (((δ , o) , ô) , z))
                 (≅→≡ᶠ (≅ᶠ-tr (coe≅ᶠ (hap I₁.⟦ eB ⟧≈ (x , o)) (f₁ o)) (f₁≅ o))))

  FLunlam≅ u e eA = EvTrG≅ _ _ _ _ _

  FLunlamo≅ u e o₁ o₂ p ô₁ ô₂ q = EvTrG≅ _ _ _ _ _

  unlamoΠoC≅ {Γ} eB t {δ} {γ₂} {γᵣ} {ω} e o₁ o₂ p ô₁ ô₂ q =
    coeVΠ≡app6 (λ x₁ x₂ x₃ x₄ x₅ x₆ → ΠoCpt eB e (cP₁ (ΠoC eB) t (I₁.⟦ 𝒞p Γ ⟧S δ)) (cP₂ (ΠoC eB) t γ₂) (cPᵣ (ΠoC eB) t γᵣ)
                                            (cPω (ΠoC eB) t ω) (cP̂ (ΠoC eB) t δ) x₁ x₂ x₃ x₄ x₅ x₆)
               (FL t e) o₁ o₂ p ô₁ ô₂ q

  Ev≈s refl≈s e = hᶠ reflᶠ reflᶠ
  Ev≈s (sym≈s eq) e = ≅ᶠ-sym (Ev≈s eq e)
  Ev≈s (tr≈s eq eq') e = ≅ᶠ-tr (Ev≈s eq e) (Ev≈s eq' e)
  Ev≈s (∘C {σ = σ} {σ'} {τ} {τ'} eσ eτ) {δ} {γ₂} {γᵣ} {ω} e =
    ≅ᶠ-tr (EvS∘≅ σ τ e)
          (≅ᶠ-tr (Ev≈s eσ (EvS τ e))
                 (≅ᶠ-tr (congE≅ (λ δ₁ γ₂₁ γᵣ₁ ω₁ e₁ → EvS σ' {δ₁} {γ₂₁} {γᵣ₁} {ω₁} e₁)
                                (hapS I₁.⟦ 𝒞≈s eτ ⟧≈s δ) (hapS I₂.⟦ eτ ⟧≈s γ₂) (ptR H m φ y eτ γᵣ) (ptΩ H m φ y eτ ω) (Ev≈s eτ e))
                        (≅ᶠ-sym (EvS∘≅ σ' τ' e))))
  Ev≈s (id∘ {σ = σ}) e = EvS∘≅ id σ e
  Ev≈s (∘id {σ = σ}) e = EvS∘≅ σ id e
  Ev≈s (∘∘ {σ = σ} {τ} {ρ}) {δ} {γ₂} {γᵣ} e =
    ≅ᶠ-tr (EvS∘≅ (σ ∘ τ) ρ e)
          (≅ᶠ-tr (EvS∘≅ σ τ (EvS ρ e))
                 (≅ᶠ-sym (≅ᶠ-tr (EvS∘≅ σ (τ ∘ ρ) e)
                                (congE≅ (λ δ₁ γ₂₁ γᵣ₁ ω₁ e₁ → EvS σ {δ₁} {γ₂₁} {γᵣ₁} {ω₁} e₁) reflᶠ reflᶠ
                                        (≅ᶠ-sym (≡→≅ᶠ (ptS H m φ y τ ρ δ γᵣ))) (hᶠ reflᶠ reflᶠ) (EvS∘≅ τ ρ e)))))
  Ev≈s (wk∘, {A = A} {σ} {t}) {δ} {γ₂} {γᵣ} e =
    ≅ᶠ-tr (EvS∘≅ (wk {A = A}) (σ , t) e)
          (coeV≅ (pairP₁ A (⟦ σ ⟧Sᴿ γᵣ) (⟦ t ⟧tᴿ γᵣ) (symᶠ (hapS I₁.⟦ nat (σ , t) ⟧≈s δ)) (symᶠ (hapS I₁.⟦ nat σ ⟧≈s δ)))
                 (EvS σ e))
  Ev≈s (wko∘,o {σ = σ} {a}) e = ≅ᶠ-tr (EvS∘≅ wko (σ ,o a) e) (EvS,o≅ σ a e)
  Ev≈s (,o∘ {Γ} {Δ} {Θ} {σ = σ} {a} {τ}) {δ} {γ₂} {γᵣ} {ω} e =
    ≅ᶠ-tr (EvS∘≅ (σ ,o a) τ e)
          (EvCo≅ (hapS I₁.⟦ 𝒞≈s (,o∘ {σ = σ} {a} {τ}) ⟧≈s δ) (hapS I₂.⟦ ,o∘ {σ = σ} {a} {τ} ⟧≈s γ₂)
                 (≅ᶠ-tr (≡→≅ᶠ (ptS H m φ y (σ ,o a) τ δ γᵣ)) (ptR H m φ y (,o∘ {σ = σ} {a} {τ}) γᵣ))
                 (ptΩ H m φ y (,o∘ {σ = σ} {a} {τ}) ω)
                 (EvS (σ ,o a) (EvS τ e)) (EvS ((σ ∘ τ) ,o (a [ τ ]o)) e)
                 (≅ᶠ-tr (EvS,o≅ σ a (EvS τ e)) (≅ᶠ-sym (≅ᶠ-tr (EvS,o≅ (σ ∘ τ) (a [ τ ]o) e) (EvS∘≅ σ τ e))))
                 (≅ᶠ-tr (coeV≅ _ (EvO a (EvS τ e))) (≅ᶠ-tr (EvOL a τ e) (≅ᶠ-sym (coeV≅ _ (EvO (a [ τ ]o) e))))))
  Ev≈s (εη {σ = σ}) e = baseES σ e
  Ev≈s (,oC {σ = σ} {σ'} {a} eσ) {δ} {γ₂} {γᵣ} {ω} e =
    EvCo≅ (hapS I₁.⟦ 𝒞≈s (,oC {a = a} eσ) ⟧≈s δ) (hapS I₂.⟦ ,oC {a = a} eσ ⟧≈s γ₂) (ptR H m φ y (,oC {a = a} eσ) γᵣ)
          (ptΩ H m φ y (,oC {a = a} eσ) ω)
          (EvS (σ ,o a) e) (EvS (σ' ,o a) e)
          (≅ᶠ-tr (EvS,o≅ σ a e) (≅ᶠ-tr (Ev≈s eσ e) (≅ᶠ-sym (EvS,o≅ σ' a e))))
          (≅ᶠ-tr (coeV≅ _ (EvO a e)) (≅ᶠ-sym (coeV≅ _ (EvO a e))))
  Ev≈s (ηo {Γ}) {δ} {γ₂} {γᵣ} {ω} e =
    EvCo≅ (hapS I₁.⟦ 𝒞≈s (ηo {Γ}) ⟧≈s δ) (hapS I₂.⟦ ηo {Γ} ⟧≈s γ₂) (ptR H m φ y (ηo {Γ}) γᵣ) (ptΩ H m φ y (ηo {Γ}) ω)
          e (EvS ((wko {Γ}) ,o (oz {Γ})) e)
          (≅ᶠ-sym (EvS,o≅ (wko {Γ}) (oz {Γ}) e)) (≅ᶠ-sym (coeV≅ _ (EvO (oz {Γ}) e)))
  Ev≈s (↑o-def {Γ} {Δ} {σ}) {(δ , o) , ô} {γ₂ , o₂} {γᵣ , p} {ω , ô₂} (e , q) =
    EvCo≅ (hapS I₁.⟦ 𝒞≈s (↑o-def {Γ} {Δ} {σ}) ⟧≈s ((δ , o) , ô)) (hapS I₂.⟦ ↑o-def {Γ} {Δ} {σ} ⟧≈s (γ₂ , o₂))
          (ptR H m φ y (↑o-def {Γ} {Δ} {σ}) (γᵣ , p)) (ptΩ H m φ y (↑o-def {Γ} {Δ} {σ}) (ω , ô₂))
          (EvS (σ ↑o) (e , q)) (EvS ((σ ∘ wko {Δ}) ,o (oz {Δ})) (e , q))
          (≅ᶠ-tr (coe≅ᶠ (apᶠ (λ r → EvC _ _ _ r (ΩS σ ω)) (fstCoe H m φ y (symᶠ (hapS I₁.⟦ nat (σ ↑o) ⟧≈s ((δ , o) , ô)))
                                                                     (symᶠ (hapS I₁.⟦ nat σ ⟧≈s δ)) (⟦ σ ⟧Sᴿ γᵣ) p))
                        (EvS σ e))
                 (≅ᶠ-sym (≅ᶠ-tr (EvS,o≅ (σ ∘ wko {Δ}) (oz {Δ}) (e , q)) (EvS∘≅ σ (wko {Δ}) (e , q)))))
          (≅ᶠ-tr (coeV≅ _ q) (≅ᶠ-sym (coeV≅ _ (EvO (oz {Δ}) (e , q)))))
  Ev≈s (η {Γ} {A}) {(δ , a₁) , â} {γ₂ , a₂} {γᵣ , aᵣ} {ω , ǎ} (e , eA) =
    ≅ᶠ-sym (≅ᶠ-tr (pairEvS≅ (wk {A = A}) (vz {Γ} {A}) (e , eA) (FL (vz {Γ} {A}) (e , eA)))
                  (Σ≅D reflᶠ (λ z z' Z → EvT≅ A reflᶠ reflᶠ (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) Z
                                              (coe≅ᶠ (subE H m φ y (wk {A = A}) A ((δ , a₁) , â) a₁) a₁)
                                              (hᶠ reflᶠ reflᶠ)
                                              (≅ᶠ-sym (trRel≅ H m φ y A (symᶠ (hapS I₁.⟦ nat (wk {A = A}) ⟧≈s ((δ , a₁) , â)))
                                                              (subE H m φ y (wk {A = A}) A ((δ , a₁) , â) a₁) aᵣ))
                                              (hᶠ reflᶠ reflᶠ)
                                              (EvG.vzG-β H m A (𝒞p Γ) (𝒞T A) (N₀ (wk {A = A})) δ a₁ â))
                       (hᶠ reflᶠ reflᶠ) (FLvz≅ (e , eA))))
  Ev≈s (↑-def {Γ} {Δ} {A} {σ}) {(δ , a₁) , â} {γ₂ , a₂} {γᵣ , aᵣ} {ω , ǎ} (e , eA) =
    ≅ᶠ-tr (pairEv≅ A (⟦ σ ⟧Sᴿ γᵣ) aᵣ W↑ W₀ E↑ reflᶠ (hᶠ reflᶠ reflᶠ) (EvS σ e) eA)
          (≅ᶠ-tr (Σ≅D (apᶠ (λ r → EvC Γ (I₁.⟦ 𝒞S σ ⟧S δ) (I₂.⟦ σ ⟧S γ₂) r (ΩS σ ω)) (≅→≡ᶠ γ≅))
                      (λ z z' Z → EvT≅ A reflᶠ reflᶠ γ≅ (hᶠ reflᶠ reflᶠ) Z A₁≅
                                       (cP₂ ([∘] {A = A} {σ} {wk {A = A [ σ ]T}}) (vz {Δ} {A [ σ ]T}) (γ₂ , a₂)) Aᵣ≅ Ǎ≅ Â≅)
                      (≅ᶠ-sym (EvS∘≅ σ (wk {A = A [ σ ]T}) (e , eA)))
                      (≅ᶠ-sym (≅ᶠ-tr (coeV≅ (coeP ([∘] {A = A} {σ} {wk {A = A [ σ ]T}}) (vz {Δ} {A [ σ ]T}) (e , eA))
                                            (FL (vz {Δ} {A [ σ ]T}) (e , eA)))
                                     (FLvz≅ (e , eA)))))
                 (≅ᶠ-sym (pairEvS≅ (σ ∘ wk {A = A [ σ ]T}) (coe ([∘] {A = A} {σ} {wk {A = A [ σ ]T}}) (vz {Δ} {A [ σ ]T})) (e , eA)
                                   (FL (coe ([∘] {A = A} {σ} {wk {A = A [ σ ]T}}) (vz {Δ} {A [ σ ]T})) (e , eA)))))
    where
      x₁ = I₁.⟦ 𝒞p (Δ ▷ A [ σ ]T) ⟧S ((δ , a₁) , â)
      t₁ = I₁.⟦ coe ([∘] {A = A} {σ} {wk {A = A [ σ ]T}}) (vz {Δ} {A [ σ ]T}) ⟧t x₁
      W↑ = symᶠ (hapS I₁.⟦ nat (_↑ {A = A} σ) ⟧≈s ((δ , a₁) , â))
      W₀ = symᶠ (hapS I₁.⟦ nat σ ⟧≈s δ)
      W' = symᶠ (hapS I₁.⟦ nat (σ ∘ wk {A = A [ σ ]T}) ⟧≈s ((δ , a₁) , â))
      E↑ = hap I₁.⟦ []≈ {σ = wk {A = A [ σ ]T [ 𝒞p Δ ]T}} (N₀ σ {A = A}) ⟧≈ (δ , a₁)
      E' = subE H m φ y (σ ∘ wk {A = A [ σ ]T}) A ((δ , a₁) , â) t₁
      γ≅ = ≅ᶠ-tr (coeCᴿ≅ H m φ y {Γ} W₀ (⟦ σ ⟧Sᴿ γᵣ)) (≅ᶠ-sym (coeCᴿ≅ H m φ y {Γ} W' (⟦ σ ⟧Sᴿ γᵣ)))
      A₁≅ = ≅ᶠ-tr (coe≅ᶠ E↑ a₁) (≅ᶠ-tr (cP₁ ([∘] {A = A} {σ} {wk {A = A [ σ ]T}}) (vz {Δ} {A [ σ ]T}) x₁) (≅ᶠ-sym (coe≅ᶠ E' t₁)))
      Aᵣ≅ = ≅ᶠ-tr (≅ᶠ-sym (trRel≅ H m φ y A W₀ E↑ aᵣ))
                  (≅ᶠ-tr (cPᵣ ([∘] {A = A} {σ} {wk {A = A [ σ ]T}}) (vz {Δ} {A [ σ ]T}) (γᵣ , aᵣ))
                         (trRel≅ H m φ y A W' E' (⟦ coe ([∘] {A = A} {σ} {wk {A = A [ σ ]T}}) (vz {Δ} {A [ σ ]T}) ⟧tᴿ (γᵣ , aᵣ))))
      Ǎ≅ = cPω ([∘] {A = A} {σ} {wk {A = A [ σ ]T}}) (vz {Δ} {A [ σ ]T}) {γ₂ , a₂} (ω , ǎ)
      Â≅ = ≅ᶠ-tr (≅ᶠ-sym (EvG.vzG-β H m (A [ σ ]T) (𝒞p Δ) (𝒞T (A [ σ ]T)) (N₀ (wk {A = A [ σ ]T})) δ a₁ â))
                 (cP̂ ([∘] {A = A} {σ} {wk {A = A [ σ ]T}}) (vz {Δ} {A [ σ ]T}) ((δ , a₁) , â))
  Ev≈s (,∘ {Γ} {Δ} {Θ} {A} {σ} {t} {τ}) {δ} {γ₂} {γᵣ} {ω} e =
    ≅ᶠ-tr (EvS∘≅ (σ , t) τ e)
          (≅ᶠ-tr (pairEvS≅ σ t (EvS τ e) (FL t (EvS τ e)))
                 (≅ᶠ-tr (Σ≅D (apᶠ (λ r → EvC Γ _ _ r (ΩS σ (ΩS τ ω))) (ptS H m φ y σ τ δ γᵣ))
                             (λ z z' Z → EvT≅ A reflᶠ reflᶠ (≡→≅ᶠ (ptS H m φ y σ τ δ γᵣ)) (hᶠ reflᶠ reflᶠ) Z A₁≅
                                              (cP₂ ([∘] {A = A} {σ} {τ}) (t [ τ ]t) γ₂) Aᵣ≅
                                              (cPω ([∘] {A = A} {σ} {τ}) (t [ τ ]t) ω) Â≅)
                             (≅ᶠ-sym (EvS∘≅ σ τ e))
                             (≅ᶠ-sym (≅ᶠ-tr (coeV≅ (coeP ([∘] {A = A} {σ} {τ}) (t [ τ ]t) e) (FL (t [ τ ]t) e))
                                            (EvTrG≅ _ _ _ _ (FL t (EvS τ e))))))
                        (≅ᶠ-sym (pairEvS≅ (σ ∘ τ) (coe ([∘] {A = A} {σ} {τ}) (t [ τ ]t)) e
                                          (FL (coe ([∘] {A = A} {σ} {τ}) (t [ τ ]t)) e)))))
    where
      Wτ = symᶠ (hapS I₁.⟦ nat τ ⟧≈s δ)
      δτ = I₁.⟦ 𝒞S τ ⟧S δ
      v = I₁.⟦ t ⟧t (I₁.⟦ 𝒞p Δ ⟧S δτ)
      t₁ = I₁.⟦ coe ([∘] {A = A} {σ} {τ}) (t [ τ ]t) ⟧t (I₁.⟦ 𝒞p Θ ⟧S δ)
      Wσ' = symᶠ (hapS I₁.⟦ nat σ ⟧≈s δτ)
      Wστ = symᶠ (hapS I₁.⟦ nat (σ ∘ τ) ⟧≈s δ)
      A₁≅ = ≅ᶠ-tr (coe≅ᶠ (subE H m φ y σ A δτ v) v)
                  (≅ᶠ-tr (tm₁Coe H m φ y t Wτ)
                         (≅ᶠ-tr (cP₁ ([∘] {A = A} {σ} {τ}) (t [ τ ]t) (I₁.⟦ 𝒞p Θ ⟧S δ))
                                (≅ᶠ-sym (coe≅ᶠ (subE H m φ y (σ ∘ τ) A δ t₁) t₁))))
      Aᵣ≅ = ≅ᶠ-tr (≅ᶠ-sym (trRel≅ H m φ y A Wσ' (subE H m φ y σ A δτ v) (⟦ t ⟧tᴿ (coeCᴿ H m φ y {Δ} Wτ (⟦ τ ⟧Sᴿ γᵣ)))))
                  (≅ᶠ-tr (tmᴿ≅ H m φ y t (symᶠ Wτ) (coeCᴿ≅ H m φ y {Δ} Wτ (⟦ τ ⟧Sᴿ γᵣ)))
                         (≅ᶠ-tr (cPᵣ ([∘] {A = A} {σ} {τ}) (t [ τ ]t) γᵣ)
                                (trRel≅ H m φ y A Wστ (subE H m φ y (σ ∘ τ) A δ t₁) (⟦ coe ([∘] {A = A} {σ} {τ}) (t [ τ ]t) ⟧tᴿ γᵣ))))
      Â≅ = ≅ᶠ-tr (≅ᶠ-sym (EvG.subG-β H m t τ (𝒞p Δ) (𝒞p Θ) (𝒞T (A [ σ ]T)) (𝒞S τ) (N₀ τ) (nat τ) (𝒞t t) δ))
                 (cP̂ ([∘] {A = A} {σ} {τ}) (t [ τ ]t) δ)
  Ev≈s (,C {Γ} {Δ} {A} {σ} {σ'} {t} {t'} eσ et) {δ} {γ₂} {γᵣ} {ω} x =
    ≅ᶠ-tr (pairEvS≅ σ t x (FL t x))
          (≅ᶠ-tr (Σ≅D (ap4≅ (EvC Γ) (hapS I₁.⟦ 𝒞≈s eσ ⟧≈s δ) (hapS I₂.⟦ eσ ⟧≈s γ₂) (ptR H m φ y eσ γᵣ) (ptΩ H m φ y eσ ω))
                      (λ z z' Z → EvT≅ A (hapS I₁.⟦ 𝒞≈s eσ ⟧≈s δ) (hapS I₂.⟦ eσ ⟧≈s γ₂) (ptR H m φ y eσ γᵣ) (ptΩ H m φ y eσ ω) Z
                                       (≅ᶠ-tr (coe≅ᶠ (subE H m φ y σ A δ v) v)
                                              (≅ᶠ-tr (≅ᶠ-tr (cP₁ ([≈s] {A = A} eσ) t x₀) (tv₁ H m φ y et x₀))
                                                     (≅ᶠ-sym (coe≅ᶠ (subE H m φ y σ' A δ v') v'))))
                                       (≅ᶠ-tr (cP₂ ([≈s] {A = A} eσ) t γ₂) (tv₂ H m φ y et γ₂))
                                       (≅ᶠ-tr (≅ᶠ-sym (trRel≅ H m φ y A (symᶠ (hapS I₁.⟦ nat σ ⟧≈s δ)) (subE H m φ y σ A δ v) (⟦ t ⟧tᴿ γᵣ)))
                                              (≅ᶠ-tr (≅ᶠ-tr (cPᵣ ([≈s] {A = A} eσ) t γᵣ) (tvᴿ H m φ y et γᵣ))
                                                     (trRel≅ H m φ y A (symᶠ (hapS I₁.⟦ nat σ' ⟧≈s δ)) (subE H m φ y σ' A δ v') (⟦ t' ⟧tᴿ γᵣ))))
                                       (≅ᶠ-tr (cPω ([≈s] {A = A} eσ) t ω) (tvΩ H m φ y et ω))
                                       (≅ᶠ-tr (cP̂ ([≈s] {A = A} eσ) t δ) (tv̂ H m φ y et δ)))
                      (Ev≈s eσ x)
                      (≅ᶠ-tr {y = coeV (coeP ([≈s] {A = A} eσ) t x) (FL t x)}
                             (≅ᶠ-sym (coeV≅ (coeP ([≈s] {A = A} eσ) t x) (FL t x))) (Ev≈t et x)))
                 (≅ᶠ-sym (pairEvS≅ σ' t' x (FL t' x))))
    where
      x₀ = I₁.⟦ 𝒞p Δ ⟧S δ
      v = I₁.⟦ t ⟧t x₀
      v' = I₁.⟦ t' ⟧t x₀
  Ev≈s (reflV≈ {a = a} E) e = EvRV (reflV≈ {a = a} E) (rvw E) e

  FLcoe≅ eq t e = coeV≅ (coeP eq t e) (FL t e)
  FL[]≅ t σ e = EvTrG≅ _ _ _ _ (FL t (EvS σ e))

  FLJb {Γ} {A} {a} C {D} eD d {δ₀} {y₀} {γᵣ₀} {ω₀} e₀ eR B₀ ER =
    coeV (EvT≅ C (PTrefl H m φ y a δ₀) reflᶠ (coeCᴿ≅ H m φ y {Γ ▷ A ▷ IdV A a} (symᶠ (hapS I₁.⟦ nat (reflV a) ⟧≈s δ₀)) (⟦ reflV a ⟧Sᴿ γᵣ₀))
           (hᶠ reflᶠ reflᶠ) ER (coe≅ᶠ (subE H m φ y (reflV a) C δ₀ v₁) v₁) (hᶠ reflᶠ reflᶠ)
           (≅ᶠ-sym (trRel≅ H m φ y C (symᶠ (hapS I₁.⟦ nat (reflV a) ⟧≈s δ₀)) (subE H m φ y (reflV a) C δ₀ v₁) (⟦ coe eD d ⟧tᴿ γᵣ₀)))
           (hᶠ reflᶠ reflᶠ)
           (≅ᶠ-tr (≅ᶠ-sym (cP̂ eD d δ₀)) (≅ᶠ-sym (JGrefl H m φ y C eD d δ₀))))
     B₀
    where
      v₁ = I₁.⟦ coe eD d ⟧t (I₁.⟦ 𝒞p Γ ⟧S δ₀)

  FLJ {Γ} {A} {a} C {D} eD d {δ₀} {y₀} {γᵣ₀} {ω₀} e₀ eR B₀ ER =
    JE (⟦ A ⟧Tᴿ γᵣ₀) (ΩT A ω₀) (λ z → I₁.⟦ 𝒞T A ⟧T (δ₀ , z)) (λ a₁ a₂ aᵣ ǎ â → EvT A e₀ aᵣ ǎ â) (FL a e₀)
       (FLJM C eD d e₀) (FLJb C eD d e₀ eR B₀ ER)

  FLJ≅q C eD d e₀ eR B₀ ER eZ q₁ q₂ qᵣ q̌ reflᶠ (hᶠ reflᶠ reflᶠ) = hᶠ reflᶠ reflᶠ

  FLJβ C eD d e₀ eR B₀ ER = coeV≅ _ B₀

  JcFLJ _ (jcV {Γ} {A} {a} {C} {D} eD d) {(((δ₀ , z₁) , ẑ) , q₁) , q̂} {(y₀ , z₂) , q₂} {(γᵣ₀ , zᵣ) , qᵣ} {(ω₀ , ž) , q̌} ((e₀ , eZ) , eQ) =
    FLJ C eD d e₀ (EvS (reflV a) e₀)
          (FLB (Jc C eD d) (jcV eD d) e₀) (evR≅ (Jc C eD d) (jcV eD d) e₀)
          eZ q₁ q₂ qᵣ q̌ (coeᶠ (EvG.IdVT-β H m (𝒞T A) (a [ 𝒞p Γ ]t) (𝒞t a) δ₀ z₁ ẑ q₁) q̂) eQ

  FLv _ (jcV eD d) {(((δ₀ , z₁) , ẑ) , q₁) , q̂} {(y₀ , z₂) , q₂} {(γᵣ₀ , zᵣ) , qᵣ} {(ω₀ , ž) , q̌} ((e₀ , eZ) , eQ) = coeV≅ _ _

  FLJN _ (jcV {Δ} {A'} {a'} {C'} {D'} eD' d') {(((δL , z₁L) , ẑL) , q₁L) , q̂L} {(yL , z₂L) , q₂L} {(γL , zᵣL) , qᵣL} {(ωL , žL) , q̌L} ((eL , eZL) , eQL)
       _ (jcV {Γ} {A} {a} {C} {D} eD d) {(((δR , z₁R) , ẑR) , q₁R) , q̂R} {(yR , z₂R) , q₂R} {(γR , zᵣR) , qᵣR} {(ωR , žR) , q̌R} ((eR , eZR) , eQR)
       {δ''} {y''} {γ''} {ω''} e''
       (hᶠ reflᶠ reflᶠ ,₁ hᶠ reflᶠ reflᶠ ,₁ hᶠ reflᶠ reflᶠ ,₁ hᶠ reflᶠ reflᶠ ,₁ hᶠ reflᶠ reflᶠ ,₁ h1 ,₁ h2 ,₁ h3 ,₁ hW ,₁ h4 ,₁ h5 ,₁
        h6 ,₁ h7 ,₁ h8 ,₁ hš ,₁ h9 ,₁ h10 ,₁ h11 ,₁ h12 ,₁ h13 ,₁ h14 ,₁ h15 ,₁ hž ,₁ h16 ,₁ h17 ,₁ h18 ,₁ h19 ,₁ h20 ,₁ hq̌ ,₁
        h21 ,₁ h22) =
    JEN h1 h2 h3 hW h4 h5 h6 h7 h8 hš h9 h10 h11
        (≅ᶠ-tr (FLJβ C' eD' d' eL _ _ _) (≅ᶠ-tr (coeV≅ _ _) (≅ᶠ-tr h12 (≅ᶠ-sym (≅ᶠ-tr (FLJβ C eD d eR _ _ _) (coeV≅ _ _))))))
        h13 h14 h15 hž h16 h17 h18 h19 h20 hq̌ (≅ᶠ-tr (coe≅ᶠ _ _) (≅ᶠ-tr h21 (≅ᶠ-sym (coe≅ᶠ _ _)))) h22

  JNf3 {Γ} {Δ} {A} {a} {A'} {a'} σ eA {δ} {y₀} {γᵣ} a₁ a₁' a₂ a₂' Z₁ Z₂ =
    trᶠ (hap5 ⟦ eA ⟧≈ᴿ (I₁.⟦ 𝒞p Δ ⟧S δ) y₀ γᵣ a₁ a₂)
        (relEq≅ H m φ y _ (symᶠ (hapS I₁.⟦ nat σ ⟧≈s δ)) (≅ᶠ-sym (coeCᴿ≅ H m φ y (symᶠ (hapS I₁.⟦ nat σ ⟧≈s δ)) (⟦ σ ⟧Sᴿ γᵣ)))
                (≅ᶠ-tr (coe≅ᶠ (hap I₁.⟦ eA ⟧≈ (I₁.⟦ 𝒞p Δ ⟧S δ)) a₁) Z₁) (≅ᶠ-tr (coe≅ᶠ (hap I₂.⟦ eA ⟧≈ y₀) a₂) Z₂))
  JNf4 {Γ} {Δ} {A} {a} {A'} {a'} σ eA {δ} {y₀} {γᵣ} a₁ a₁' Z₁ =
    trᶠ (cTy H m φ y eA δ a₁)
        (apᶠ (λ w → I₁.⟦ 𝒞T A ⟧T ((I₁.⟦ 𝒞S σ ⟧S δ) , w))
             (≅→≡ᶠ (≅ᶠ-tr (coe≅ᶠ _ (coeᶠ (hap I₁.⟦ eA ⟧≈ (I₁.⟦ 𝒞p Δ ⟧S δ)) a₁)) (≅ᶠ-tr (coe≅ᶠ (hap I₁.⟦ eA ⟧≈ (I₁.⟦ 𝒞p Δ ⟧S δ)) a₁) Z₁))))
  JNf6 {Γ} {Δ} {A} {a} {A'} {a'} σ eA ea {δ} {y₀} {γᵣ} = ≅ᶠ-tr (cP₁ eA a' (I₁.⟦ 𝒞p Δ ⟧S δ)) (≅ᶠ-tr (tv₁ H m φ y ea (I₁.⟦ 𝒞p Δ ⟧S δ)) (apd≅ I₁.⟦ a ⟧t (symᶠ (hapS I₁.⟦ nat σ ⟧≈s δ))))
  JNf7 {Γ} {Δ} {A} {a} {A'} {a'} σ eA ea {δ} {y₀} {γᵣ} = ≅ᶠ-tr (cP₂ eA a' y₀) (tv₂ H m φ y ea y₀)
  JNf8 {Γ} {Δ} {A} {a} {A'} {a'} σ eA ea {δ} {y₀} {γᵣ} =
    ≅ᶠ-tr (cPᵣ eA a' γᵣ) (≅ᶠ-tr (tvᴿ H m φ y ea γᵣ)
          (≅ᶠ-tr (trRel≅ H m φ y A (symᶠ (hapS I₁.⟦ nat σ ⟧≈s δ)) (apᶠ I₁.⟦ A ⟧T (symᶠ (hapS I₁.⟦ nat σ ⟧≈s δ))) (⟦ a ⟧tᴿ (⟦ σ ⟧Sᴿ γᵣ)))
                 (≅ᶠ-sym (natTᴿ H m φ y a (symᶠ (hapS I₁.⟦ nat σ ⟧≈s δ)) (apᶠ I₁.⟦ A ⟧T (symᶠ (hapS I₁.⟦ nat σ ⟧≈s δ))) (⟦ σ ⟧Sᴿ γᵣ)))))
  JNf9 {Γ} {Δ} {A} {a} {A'} {a'} σ eA ea {δ} {y₀} {γᵣ} = ≅ᶠ-tr (cP̂ eA a' δ) (≅ᶠ-tr (tv̂ H m φ y ea δ) (coe≅ᶠ _ (I₁.⟦ 𝒞t a ⟧t (I₁.⟦ 𝒞S σ ⟧S δ))))
  EvTsub≅ C T E Pδ Py Pr Pω Pe A1 A2 Ar Aω Ah =
    EvT≅ C Pδ Py Pr Pω Pe (≅ᶠ-tr (coe≅ᶠ _ _) A1) A2 (≅ᶠ-tr (≅ᶠ-sym (trRel≅ H m φ y C _ _ _)) Ar) Aω Ah

  evRr {Γ} {A} a {δ₀} {y₀} {γᵣ₀} {ω₀} e₀ =
    POERefl (⟦ A ⟧Tᴿ γᵣ₀) (ΩT A ω₀) (λ z → I₁.⟦ 𝒞T A ⟧T (δ₀ , z)) (λ a₁ a₂ aᵣ ǎ â → EvT A e₀ aᵣ ǎ â) (rvQ H m φ y a δ₀) (FL a e₀)

  evR≅ _ (jcV {Γ} {A} {a} {C} {D} eD d) {δ₀} {y₀} {γᵣ₀} {ω₀} e₀ =
    ≅ᶠ-tr (pairEv≅ (IdV A a) (γᵣ₀ , ⟦ a ⟧tᴿ γᵣ₀) refl (symᶠ (hapS I₁.⟦ nat (reflV a) ⟧≈s δ₀)) reflᶠ reflᶠ
                   (rvE H m φ y a δ₀) (coe≅ᶠ (rvC H m φ y a δ₀) (snd (rvPt H m φ y a δ₀))) (e₀ , FL a e₀) (evRr a e₀))
          (Σ≅ (e₀ , FL a e₀)
              (funextᶠ λ e → apᶠ (λ w → EvT (IdV A a) e refl refl w) (≅→≡ᶠ (≅ᶠ-tr (coe≅ᶠ (rvC H m φ y a δ₀) (snd (rvPt H m φ y a δ₀))) (PTsnd H m φ y a δ₀))))
              (≅ᶠ-tr (POERefl≅r (⟦ A ⟧Tᴿ γᵣ₀) (ΩT A ω₀) (λ z → I₁.⟦ 𝒞T A ⟧T (δ₀ , z)) (λ a₁ a₂ aᵣ ǎ â → EvT A e₀ aᵣ ǎ â) (rvQ H m φ y a δ₀) (FL a e₀)) (≅ᶠ-sym (coe≅ᶠ _ refl))))

  EvTmor₃ {Ψ} C T eC t' t p {ρ₁} {ρ₂} {ρᵣ} {ρω} E e' Pδ Py Pr Pω pe pz pq =
    trᶠ {y = EvT C (EvS T E) (trRel H m φ y C (symᶠ (hapS I₁.⟦ nat T ⟧≈s ρ₁)) (subE H m φ y T C ρ₁ (I₁.⟦ t [ T ]t ⟧t (I₁.⟦ 𝒞p Ψ ⟧S ρ₁))) (⟦ t [ T ]t ⟧tᴿ ρᵣ))
                  (Ωt (t [ T ]t) ρω) (I₁.⟦ 𝒞t (t [ T ]t) ⟧t ρ₁)}
        (Ev≈ eC E (≅ᶠ-tr (cP₁ eC t' (I₁.⟦ 𝒞p Ψ ⟧S ρ₁)) (tv₁ H m φ y p (I₁.⟦ 𝒞p Ψ ⟧S ρ₁))) (≅ᶠ-tr (cP₂ eC t' ρ₂) (tv₂ H m φ y p ρ₂))
                  (≅ᶠ-tr (cPᵣ eC t' ρᵣ) (tvᴿ H m φ y p ρᵣ)) (≅ᶠ-tr (cPω eC t' ρω) (tvΩ H m φ y p ρω)) (≅ᶠ-tr (cP̂ eC t' ρ₁) (tv̂ H m φ y p ρ₁)))
        (EvTsub≅ C T E Pδ Py Pr Pω (EvC3≅ Pδ Py Pr Pω (EvS T E) e' pe pz pq)
                 (subT₁ H m φ y t T ρ₁ Pδ) (subT₂ H m φ y t T ρ₂ Py) (subTᴿ H m φ y t T ρ₁ ρᵣ Pδ Py Pr) (subTω H m φ y t T ρω Py Pω) (subT̂ H m φ y t T ρ₁ Pδ))

  EvS₃T _ (tripv τ s t) E r₁ r₂ r₃ =
    (fst (fst (EvS ((τ , s) , t) E)) ≅ᶠ r₁) ×₁ (snd (fst (EvS ((τ , s) , t) E)) ≅ᶠ r₂) ×₁ (snd (EvS ((τ , s) , t) E) ≅ᶠ r₃)

  EvS₃H _ (tripv τ s t) E r₁ r₂ r₃ = (EvS τ E ≅ᶠ r₁) ×₁ (FL s E ≅ᶠ r₂) ×₁ (FL t E ≅ᶠ r₃)

  EvS₃ _ (tripv {Ψ} {Γ} {A} {a} τ s t) {ρ₁} {ρ₂} {ρᵣ} {ρω} E h =
    (≅ᶠ-tr (fst≅Σ (λ r → EvC Γ (fst (fst (fst (fst (I₁.⟦ 𝒞S ((τ , s) , t) ⟧S ρ₁))))) (fst (fst (I₂.⟦ (τ , s) , t ⟧S ρ₂))) (fst r) (ΩS τ ρω))
                  (λ r w → EvT A w (snd r) (snd (fst (ΩS ((τ , s) , t) ρω))) (snd (fst (fst (I₁.⟦ 𝒞S ((τ , s) , t) ⟧S ρ₁)))))
                  (symᶠ (fstCoeA H m φ y (IdV A a) (symᶠ (hapS I₁.⟦ nat ((τ , s) , t) ⟧≈s ρ₁)) (symᶠ (hapS I₁.⟦ nat (τ , s) ⟧≈s ρ₁))
                           (⟦ τ , s ⟧Sᴿ ρᵣ) (⟦ t ⟧tᴿ ρᵣ)))
                  (pairEvSFst≅ (τ , s) t E (FL t E)))
           (≅ᶠ-tr (pairEvSFst≅ τ s E (FL s E)) (π₁ h))) ,₁
    (≅ᶠ-tr (snd≅Σ (λ r → EvC Γ (fst (fst (fst (fst (I₁.⟦ 𝒞S ((τ , s) , t) ⟧S ρ₁))))) (fst (fst (I₂.⟦ (τ , s) , t ⟧S ρ₂))) (fst r) (ΩS τ ρω))
                  (λ r w → EvT A w (snd r) (snd (fst (ΩS ((τ , s) , t) ρω))) (snd (fst (fst (I₁.⟦ 𝒞S ((τ , s) , t) ⟧S ρ₁)))))
                  (symᶠ (fstCoeA H m φ y (IdV A a) (symᶠ (hapS I₁.⟦ nat ((τ , s) , t) ⟧≈s ρ₁)) (symᶠ (hapS I₁.⟦ nat (τ , s) ⟧≈s ρ₁))
                           (⟦ τ , s ⟧Sᴿ ρᵣ) (⟦ t ⟧tᴿ ρᵣ)))
                  (pairEvSFst≅ (τ , s) t E (FL t E)))
           (≅ᶠ-tr (pairEvSSnd≅ τ s E (FL s E)) (π₁ (π₂ h)))) ,₁
    (≅ᶠ-tr (pairEvSSnd≅ (τ , s) t E (FL t E)) (π₂ (π₂ h)))

  JNτT _ (jtw {Γ} {Δ} {A} {a} {A'} {a'} σ X Y) {ρ₁} {ρ₂} {ρᵣ} {ρω} E =
    EvS₃T ((σ ∘ (wk ∘ wk) , coe X (vz [ wk ]t)) , coe Y vz) (tripv {a = a} (σ ∘ (wk ∘ wk)) (coe X (vz [ wk ]t)) (coe Y vz)) E (EvS σ (fst (fst E))) (snd (fst E)) (snd E)

  JNτ _ (jtw {Γ} {Δ} {A} {a} {A'} {a'} σ X Y) {ρ₁} {ρ₂} {ρᵣ} {ρω} E =
    EvS₃ ((σ ∘ (wk ∘ wk) , coe X (vz [ wk ]t)) , coe Y vz) (tripv {a = a} (σ ∘ (wk ∘ wk)) (coe X (vz [ wk ]t)) (coe Y vz)) E
      ((≅ᶠ-tr (EvS∘≅ σ (wk ∘ wk) E)
              (congE≅ (λ δ₁ γ₂₁ γᵣ₁ ω₁ e₁ → EvS σ {δ₁} {γ₂₁} {γᵣ₁} {ω₁} e₁) reflᶠ reflᶠ (coeCᴿ≅ H m φ y _ _) (hᶠ reflᶠ reflᶠ)
                      (EvS∘≅ (wk {A = A'}) (wk {A = IdV A' a'}) E))) ,₁
       (≅ᶠ-tr (FLcoe≅ X (vz [ wk ]t) E) (≅ᶠ-tr (FL[]≅ vz wk E) (FLvz≅ {A = A'} (EvS wk E)))) ,₁
       (≅ᶠ-tr (FLcoe≅ Y vz E) (FLvz≅ E)))

  JNV {Γ} {Δ} {A} {A'} σ eA {δ} {y₀} {γᵣ} {ω} e a₁ a₁' a₂ a₂' aᵣ aᵣ' ǎ ǎ' â â' Z₁ Z₂ Zᵣ Ž Ẑ =
    trᶠ {y = EvT A (EvS σ e) (trRel H m φ y A (symᶠ (hapS I₁.⟦ nat σ ⟧≈s δ)) (subE H m φ y σ A δ (coeᶠ (hap I₁.⟦ eA ⟧≈ (I₁.⟦ 𝒞p Δ ⟧S δ)) a₁))
                                           (coeᶠ (hap5 ⟦ eA ⟧≈ᴿ (I₁.⟦ 𝒞p Δ ⟧S δ) y₀ γᵣ a₁ a₂) aᵣ))
                  (coeᶠ (hapΩ (Ω≈ eA) y₀ ω a₂) ǎ) (coeᶠ (cTy H m φ y eA δ a₁) â)}
        (Ev≈ eA e (≅ᶠ-sym (coe≅ᶠ (hap I₁.⟦ eA ⟧≈ (I₁.⟦ 𝒞p Δ ⟧S δ)) a₁)) (≅ᶠ-sym (coe≅ᶠ (hap I₂.⟦ eA ⟧≈ y₀) a₂))
                  (≅ᶠ-sym (coe≅ᶠ (hap5 ⟦ eA ⟧≈ᴿ (I₁.⟦ 𝒞p Δ ⟧S δ) y₀ γᵣ a₁ a₂) aᵣ))
                  (≅ᶠ-sym (coe≅ᶠ (hapΩ (Ω≈ eA) y₀ ω a₂) ǎ))
                  (≅ᶠ-sym (coe≅ᶠ (cTy H m φ y eA δ a₁) â)))
        (EvT≅ A reflᶠ reflᶠ (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ)
              (≅ᶠ-tr (coe≅ᶠ _ (coeᶠ (hap I₁.⟦ eA ⟧≈ (I₁.⟦ 𝒞p Δ ⟧S δ)) a₁)) (≅ᶠ-tr (coe≅ᶠ (hap I₁.⟦ eA ⟧≈ (I₁.⟦ 𝒞p Δ ⟧S δ)) a₁) Z₁))
              (≅ᶠ-tr (coe≅ᶠ (hap I₂.⟦ eA ⟧≈ y₀) a₂) Z₂)
              (≅ᶠ-tr (≅ᶠ-sym (trRel≅ H m φ y A _ _ _)) (≅ᶠ-tr (coe≅ᶠ (hap5 ⟦ eA ⟧≈ᴿ (I₁.⟦ 𝒞p Δ ⟧S δ) y₀ γᵣ a₁ a₂) aᵣ) Zᵣ))
              (≅ᶠ-tr (coe≅ᶠ (hapΩ (Ω≈ eA) y₀ ω a₂) ǎ) Ž)
              (≅ᶠ-tr (coe≅ᶠ (cTy H m φ y eA δ a₁) â) Ẑ))

  JNMT _ (jnw {Γ} {Δ} {A} {a} {C} {D} {e₀} {d} {A'} {a'} {C'} {D'} {e₀'} {d'} {σ} eA ea X Y eC eD ed) {δ} {y₀} {γᵣ} {ω} e =
    (z₁ : I₁.⟦ A' ⟧T (I₁.⟦ 𝒞p Δ ⟧S δ)) (z₁' : I₁.⟦ A ⟧T (I₁.⟦ 𝒞p Γ ⟧S (I₁.⟦ 𝒞S σ ⟧S δ))) (z₂ : I₂.⟦ A' ⟧T y₀) (z₂' : I₂.⟦ A ⟧T (I₂.⟦ σ ⟧S y₀))
    (zᵣ : ⟦ A' ⟧Tᴿ γᵣ z₁ z₂) (zᵣ' : ⟦ A ⟧Tᴿ (coeCᴿ H m φ y (symᶠ (hapS I₁.⟦ nat σ ⟧≈s δ)) (⟦ σ ⟧Sᴿ γᵣ)) z₁' z₂') (ž : ΩT A' ω z₂) (ž' : ΩT A (ΩS σ ω) z₂')
    (ẑ : I₁.⟦ 𝒞T A' ⟧T (δ , z₁)) (ẑ' : I₁.⟦ 𝒞T A ⟧T (I₁.⟦ 𝒞S σ ⟧S δ , z₁'))
    (eZ : EvT A' e zᵣ ž ẑ) (eZ' : EvT A (EvS σ e) zᵣ' ž' ẑ')
    (q₁ : I₁.⟦ a' ⟧t (I₁.⟦ 𝒞p Δ ⟧S δ) ≡ z₁) (q₁' : I₁.⟦ a ⟧t (I₁.⟦ 𝒞p Γ ⟧S (I₁.⟦ 𝒞S σ ⟧S δ)) ≡ z₁')
    (q₂ : I₂.⟦ a' ⟧t y₀ ≡ z₂) (q₂' : I₂.⟦ a ⟧t (I₂.⟦ σ ⟧S y₀) ≡ z₂')
    (qᵣ : PathOver2 (⟦ A' ⟧Tᴿ γᵣ) q₁ q₂ (⟦ a' ⟧tᴿ γᵣ) zᵣ)
    (qᵣ' : PathOver2 (⟦ A ⟧Tᴿ (coeCᴿ H m φ y (symᶠ (hapS I₁.⟦ nat σ ⟧≈s δ)) (⟦ σ ⟧Sᴿ γᵣ))) q₁' q₂' (⟦ a ⟧tᴿ (coeCᴿ H m φ y (symᶠ (hapS I₁.⟦ nat σ ⟧≈s δ)) (⟦ σ ⟧Sᴿ γᵣ))) zᵣ')
    (q̌ : PO (ΩT A' ω) q₂ (Ωt a' ω) ž) (q̌' : PO (ΩT A (ΩS σ ω)) q₂' (Ωt a (ΩS σ ω)) ž')
    (q̂ : I₁.⟦ 𝒞t a' ⟧t δ ≡ trJ (λ z → I₁.⟦ 𝒞T A' ⟧T (δ , z)) (symJ q₁) ẑ)
    (q̂' : I₁.⟦ 𝒞t a ⟧t (I₁.⟦ 𝒞S σ ⟧S δ) ≡ trJ (λ z → I₁.⟦ 𝒞T A ⟧T (I₁.⟦ 𝒞S σ ⟧S δ , z)) (symJ q₁') ẑ')
    (eQ : POE (⟦ A' ⟧Tᴿ γᵣ) (ΩT A' ω) (λ z → I₁.⟦ 𝒞T A' ⟧T (δ , z)) (λ a₁ a₂ aᵣ ǎ â → EvT A' e aᵣ ǎ â) q₁ q₂ qᵣ q̌ q̂ (FL a' e) eZ)
    (eQ' : POE (⟦ A ⟧Tᴿ (coeCᴿ H m φ y (symᶠ (hapS I₁.⟦ nat σ ⟧≈s δ)) (⟦ σ ⟧Sᴿ γᵣ))) (ΩT A (ΩS σ ω)) (λ z → I₁.⟦ 𝒞T A ⟧T (I₁.⟦ 𝒞S σ ⟧S δ , z))
               (λ a₁ a₂ aᵣ ǎ â → EvT A (EvS σ e) aᵣ ǎ â) q₁' q₂' qᵣ' q̌' q̂' (FL a (EvS σ e)) eZ')
    → z₁ ≅ᶠ z₁' → z₂ ≅ᶠ z₂' → zᵣ ≅ᶠ zᵣ' → ž ≅ᶠ ž' → ẑ ≅ᶠ ẑ' → eZ ≅ᶠ eZ' → q₁ ≅ᶠ q₁' → q₂ ≅ᶠ q₂' → qᵣ ≅ᶠ qᵣ'
    → q̌ ≅ᶠ q̌' → q̂ ≅ᶠ q̂' → eQ ≅ᶠ eQ'
    → FLJM C' e₀' d' e z₁ z₂ zᵣ ž ẑ eZ q₁ q₂ qᵣ q̌ q̂ eQ ≡ᶠ FLJM C e₀ d (EvS σ e) z₁' z₂' zᵣ' ž' ẑ' eZ' q₁' q₂' qᵣ' q̌' q̂' eQ'

  JNM _ (jnw {Γ} {Δ} {A} {a} {C} {D} {e₀} {d} {A'} {a'} {C'} {D'} {e₀'} {d'} {σ} eA ea X Y eC eD ed) {δ} {y₀} {γᵣ} {ω} e
      z₁ z₁' z₂ z₂' zᵣ zᵣ' ž ž' ẑ ẑ' eZ eZ' q₁ q₁' q₂ q₂' qᵣ qᵣ' q̌ q̌' q̂ q̂' eQ eQ' Z₁ Z₂ Zᵣ Ž Ẑ ZE Q₁ Q₂ Qᵣ Q̌ Q̂ QE =
    EvTmor₃ C ((σ ∘ (wk ∘ wk) , coe X (vz [ wk ]t)) , coe Y vz) eC (Jc C' e₀' d') (Jc C e₀ d)
      (JN {e₀ = e₀} {d = d} {e₀' = e₀'} {d' = d'} {σ = σ} eA ea X Y eC eD ed)
      (evJ a' e eZ q₁ q₂ qᵣ q̌ q̂ eQ) (evJ a (EvS σ e) eZ' q₁' q₂' qᵣ' q̌' q̂' eQ')
      (JNEMδ H m φ y σ X Y {δ = δ} {y = y₀} {γᵣ = γᵣ} Z₁ Ẑ Q₁ Q̂) (JNEMy H m φ y σ X Y {δ = δ} {y = y₀} {γᵣ = γᵣ} Z₂ Q₂)
      (JNEMr H m φ y σ X Y {δ = δ} {y = y₀} {γᵣ = γᵣ} Z₁ Z₂ Zᵣ Ẑ Q₁ Q₂ Qᵣ Q̂)
      (JNEMω H m φ y σ X Y {y₀ = y₀} {ω = ω} Z₂ Q₂ Ž Q̌)
      (π₁ (JNτ ((σ ∘ (wk ∘ wk) , coe X (vz [ wk ]t)) , coe Y vz) (jtw {Γ} {Δ} {A} {a} {A'} {a'} σ X Y) (evJ a' e eZ q₁ q₂ qᵣ q̌ q̂ eQ)))
      (≅ᶠ-tr (π₁ (π₂ (JNτ ((σ ∘ (wk ∘ wk) , coe X (vz [ wk ]t)) , coe Y vz) (jtw {Γ} {Δ} {A} {a} {A'} {a'} σ X Y) (evJ a' e eZ q₁ q₂ qᵣ q̌ q̂ eQ)))) ZE)
      (≅ᶠ-tr (π₂ (π₂ (JNτ ((σ ∘ (wk ∘ wk) , coe X (vz [ wk ]t)) , coe Y vz) (jtw {Γ} {Δ} {A} {a} {A'} {a'} σ X Y) (evJ a' e eZ q₁ q₂ qᵣ q̌ q̂ eQ)))) (≅ᶠ-tr (coe≅ᶠ _ eQ) (≅ᶠ-tr QE (≅ᶠ-sym (coe≅ᶠ _ eQ')))))

  EvRV _ (rvw {Γ} {A} {a} E) {δ} {γ₂} {γᵣ} {ω} e =
    ≅ᶠ-tr (pairEv≅ (IdV A a) (γᵣ , ⟦ a ⟧tᴿ γᵣ) refl (symᶠ (hapS I₁.⟦ nat (reflV a) ⟧≈s δ)) reflᶠ reflᶠ
                   (rvE H m φ y a δ) (coe≅ᶠ (rvC H m φ y a δ) (snd (rvPt H m φ y a δ))) (e , FL a e) (evRr a e))
          (≅ᶠ-tr (Σ≅D {B = λ z → EvT (IdV A a) z refl refl (coeᶠ (rvC H m φ y a δ) (snd (rvPt H m φ y a δ)))}
                      {B' = λ z → EvT (IdV A a) z (trRel H m φ y (IdV A a) Wσ₁ (subE H m φ y (id , (coe (sym≈ ([id] {A = A})) a)) (IdV A a) δ v) (⟦ coe E (rfl a) ⟧tᴿ γᵣ)) (Ωt (coe E (rfl a)) ω)
                                      (I₁.⟦ 𝒞t (coe E (rfl a)) ⟧t δ)}
                      (ap4≅ (EvC (Γ ▷ A)) PT1 reflᶠ GR1 Ω1)
                      (λ z z' Z → EvT≅ (IdV A a) {a₁ = refl} {a₁' = coeᶠ (subE H m φ y (id , (coe (sym≈ ([id] {A = A})) a)) (IdV A a) δ v) v}
                                       {a₂ = refl} {a₂' = I₂.⟦ coe E (rfl a) ⟧t γ₂} {aᵣ = refl}
                                       {aᵣ' = trRel H m φ y (IdV A a) Wσ₁ (subE H m φ y (id , (coe (sym≈ ([id] {A = A})) a)) (IdV A a) δ v) (⟦ coe E (rfl a) ⟧tᴿ γᵣ)}
                                       {ǎ = refl} {ǎ' = Ωt (coe E (rfl a)) ω}
                                       {â = coeᶠ (rvC H m φ y a δ) (snd (rvPt H m φ y a δ))} {â' = I₁.⟦ 𝒞t (coe E (rfl a)) ⟧t δ} PT1 reflᶠ GR1 Ω1 Z
                                       (≅ᶠ-tr (cP₁ E (rfl a) x) (≅ᶠ-sym (coe≅ᶠ (subE H m φ y (id , (coe (sym≈ ([id] {A = A})) a)) (IdV A a) δ v) v)))
                                       (cP₂ E (rfl a) γ₂)
                                       (≅ᶠ-tr (cPᵣ E (rfl a) γᵣ)
                                              (trRel≅ H m φ y (IdV A a) Wσ₁ (subE H m φ y (id , (coe (sym≈ ([id] {A = A})) a)) (IdV A a) δ v) (⟦ coe E (rfl a) ⟧tᴿ γᵣ)))
                                       (cPω E (rfl a) ω)
                                       (rvR a E δ))
                      (≅ᶠ-sym (≅ᶠ-tr (pairEvS≅ id (coe (sym≈ ([id] {A = A})) a) e (FL (coe (sym≈ ([id] {A = A})) a) e))
                                     (Σ≅D reflᶠ
                                          (λ z z' Z → EvT≅ A reflᶠ reflᶠ (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) Z
                                                           (≅ᶠ-tr (coe≅ᶠ (subE H m φ y id A δ v₀) v₀) (≅ᶠ-sym (cP₁ (sym≈ ([id] {A = A})) a x)))
                                                           (≅ᶠ-sym (cP₂ (sym≈ ([id] {A = A})) a γ₂))
                                                           (≅ᶠ-tr (≅ᶠ-sym (trRel≅ H m φ y A Wid (subE H m φ y id A δ v₀) (⟦ (coe (sym≈ ([id] {A = A})) a) ⟧tᴿ γᵣ)))
                                                                  (≅ᶠ-sym (cPᵣ (sym≈ ([id] {A = A})) a γᵣ)))
                                                           (≅ᶠ-sym (cPω (sym≈ ([id] {A = A})) a ω))
                                                           (≅ᶠ-sym (cP̂ (sym≈ ([id] {A = A})) a δ)))
                                          (hᶠ reflᶠ reflᶠ) (FLcoe≅ (sym≈ ([id] {A = A})) a e))))
                      (≅ᶠ-tr (POERefl≅ _ _ (hᶠ reflᶠ reflᶠ)) (≅ᶠ-sym (FLcoe≅ E (rfl a) e))))
                 (≅ᶠ-sym (pairEvS≅ (id , (coe (sym≈ ([id] {A = A})) a)) (coe E (rfl a)) e (FL (coe E (rfl a)) e))))
    where
      x = I₁.⟦ 𝒞p Γ ⟧S δ
      v₀ = I₁.⟦ (coe (sym≈ ([id] {A = A})) a) ⟧t x
      v = I₁.⟦ coe E (rfl a) ⟧t x
      Wid = symᶠ (hapS I₁.⟦ nat (id {Γ}) ⟧≈s δ)
      Wσ₁ = symᶠ (hapS I₁.⟦ nat (id , (coe (sym≈ ([id] {A = A})) a)) ⟧≈s δ)
      PT1 = pair2≡ δ (≅→≡ᶠ (≅ᶠ-tr (cP₁ (sym≈ ([id] {A = A})) a x) (≅ᶠ-sym (coe≅ᶠ (subE H m φ y id A δ v₀) v₀))))
                     (≅ᶠ-tr (cP̂ (sym≈ ([id] {A = A})) a δ) (≅ᶠ-sym (coe≅ᶠ _ _)))
      GR1 = ≅ᶠ-tr (pair≅ᴿ H m φ y A reflᶠ γᵣ (cP₁ (sym≈ ([id] {A = A})) a x) (cP₂ (sym≈ ([id] {A = A})) a γ₂) (cPᵣ (sym≈ ([id] {A = A})) a γᵣ))
                  (≅ᶠ-sym (coeCᴿ≅ H m φ y {Γ ▷ A} Wσ₁ (⟦ id , (coe (sym≈ ([id] {A = A})) a) ⟧Sᴿ γᵣ)))
      pΩ : (z : I₂.⟦ A ⟧T γ₂) → ΩT A ω z → Σ (ΩC Γ γ₂) (λ w → ΩT A w z)
      pΩ z ž = ω , ž
      Ω1 = cong2≅ pΩ (cP₂ (sym≈ ([id] {A = A})) a γ₂) (cPω (sym≈ ([id] {A = A})) a ω)

  EvJN _ (jnw {Γ} {Δ} {A} {a} {C} {D} {e₀} {d} {A'} {a'} {C'} {D'} {e₀'} {d'} {σ} eA ea X Y eC eD ed)
       {(((δ , z₁) , ẑ) , q₁) , q̂} {(y₀ , z₂) , q₂} {(γᵣ , zᵣ) , qᵣ} {(ω , ž) , q̌} ((e , eZ) , eQ) =
    ≅ᶠ-tr (FLcoe≅ eC (Jc C' e₀' d') ((e , eZ) , eQ))
    (≅ᶠ-tr (≅ᶠ-tr (FLv (Jc C' e₀' d') (jcV e₀' d') ((e , eZ) , eQ))
    (≅ᶠ-tr (FLJN (Jc C' e₀' d') (jcV e₀' d') {ρ₁' = ((((δ , z₁) , ẑ) , q₁) , q̂)} {ρ₂' = ((y₀ , z₂) , q₂)} {ρᵣ' = ((γᵣ , zᵣ) , qᵣ)} {ρω' = ((ω , ž) , q̌)} ((e , eZ) , eQ)
                 (Jc C e₀ d) (jcV e₀ d) {ρ₁ = I₁.⟦ 𝒞S ((σ ∘ (wk ∘ wk) , coe X (vz [ wk ]t)) , coe Y vz) ⟧S ((((δ , z₁) , ẑ) , q₁) , q̂)} {ρ₂ = I₂.⟦ ((σ ∘ (wk ∘ wk) , coe X (vz [ wk ]t)) , coe Y vz) ⟧S ((y₀ , z₂) , q₂)}
                 {ρᵣ = coeCᴿ H m φ y (symᶠ (hapS I₁.⟦ nat ((σ ∘ (wk ∘ wk) , coe X (vz [ wk ]t)) , coe Y vz) ⟧≈s ((((δ , z₁) , ẑ) , q₁) , q̂))) (⟦ ((σ ∘ (wk ∘ wk) , coe X (vz [ wk ]t)) , coe Y vz) ⟧Sᴿ ((γᵣ , zᵣ) , qᵣ))} {ρω = ΩS ((σ ∘ (wk ∘ wk) , coe X (vz [ wk ]t)) , coe Y vz) {((y₀ , z₂) , q₂)} ((ω , ž) , q̌)} (EvS ((σ ∘ (wk ∘ wk) , coe X (vz [ wk ]t)) , coe Y vz) ((e , eZ) , eQ))
                 {I₁.⟦ 𝒞S σ ⟧S δ} {I₂.⟦ σ ⟧S y₀} {coeCᴿ H m φ y (symᶠ (hapS I₁.⟦ nat σ ⟧≈s δ)) (⟦ σ ⟧Sᴿ γᵣ)} {ΩS σ ω} (EvS σ e)
                 ((hᶠ reflᶠ reflᶠ) ,₁
                  (hᶠ reflᶠ reflᶠ) ,₁
                  (≡→≅ᶠ (τγ H m φ y {Γ} {Δ} {A} {a} {A'} {a'} σ X Y ((γᵣ , zᵣ) , qᵣ))) ,₁
                  (hᶠ reflᶠ reflᶠ) ,₁
                  (π₁ (JNτ ((σ ∘ (wk ∘ wk) , coe X (vz [ wk ]t)) , coe Y vz) (jtw {Γ} {Δ} {A} {a} {A'} {a'} σ X Y) ((e , eZ) , eQ))) ,₁
                  (trᶠ (hap I₁.⟦ eA ⟧≈ (I₁.⟦ 𝒞p Δ ⟧S δ)) (apᶠ I₁.⟦ A ⟧T (symᶠ (hapS I₁.⟦ nat σ ⟧≈s δ)))) ,₁
                  (hap I₂.⟦ eA ⟧≈ y₀) ,₁
                  (JNf3 {Γ} {Δ} {A} {a} {A'} {a'} σ eA {δ} {y₀} {γᵣ}) ,₁
                  (JNfΩ H m φ y σ eA ω) ,₁
                  (JNf4 {Γ} {Δ} {A} {a} {A'} {a'} σ eA {δ} {y₀} {γᵣ}) ,₁
                  (JNV σ eA e) ,₁
                  (JNf6 {Γ} {Δ} {A} {a} {A'} {a'} σ eA ea {δ} {y₀} {γᵣ}) ,₁
                  (JNf7 {Γ} {Δ} {A} {a} {A'} {a'} σ eA ea {δ} {y₀} {γᵣ}) ,₁
                  (JNf8 {Γ} {Δ} {A} {a} {A'} {a'} σ eA ea {δ} {y₀} {γᵣ}) ,₁
                  (≅ᶠ-tr (cPω eA a' ω) (tvΩ H m φ y ea ω)) ,₁
                  (JNf9 {Γ} {Δ} {A} {a} {A'} {a'} σ eA ea {δ} {y₀} {γᵣ}) ,₁
                  (≅ᶠ-tr (≅ᶠ-sym (FLcoe≅ eA a' e)) (≅ᶠ-tr (Ev≈t ea e) (FL[]≅ a σ e))) ,₁
                  (JNM (JN {e₀ = e₀} {d = d} {e₀' = e₀'} {d' = d'} {σ = σ} eA ea X Y eC eD ed)
                       (jnw {e₀ = e₀} {d = d} {e₀' = e₀'} {d' = d'} {σ = σ} eA ea X Y eC eD ed) e) ,₁
                  (≅ᶠ-tr (≅ᶠ-sym (FLcoe≅ eD d' e)) (≅ᶠ-tr (Ev≈t ed e) (FL[]≅ d σ e))) ,₁
                  (≅ᶠ-sym (τz₁ H m φ y {Γ} {Δ} {A} {a} {A'} {a'} σ X Y ((((δ , z₁) , ẑ) , q₁) , q̂))) ,₁
                  (≅ᶠ-sym (τz₂ H m φ y {Γ} {Δ} {A} {a} {A'} {a'} σ X Y ((y₀ , z₂) , q₂))) ,₁
                  (≅ᶠ-sym (τzᵣ H m φ y {Γ} {Δ} {A} {a} {A'} {a'} σ X Y ((γᵣ , zᵣ) , qᵣ))) ,₁
                  (≅ᶠ-sym (τž H m φ y {Γ} {Δ} {A} {a} {A'} {a'} σ X Y {((y₀ , z₂) , q₂)} ((ω , ž) , q̌))) ,₁
                  (≅ᶠ-sym (τẑ H m φ y {Γ} {Δ} {A} {a} {A'} {a'} σ X Y ((((δ , z₁) , ẑ) , q₁) , q̂))) ,₁
                  (≅ᶠ-sym (π₁ (π₂ (JNτ ((σ ∘ (wk ∘ wk) , coe X (vz [ wk ]t)) , coe Y vz) (jtw {Γ} {Δ} {A} {a} {A'} {a'} σ X Y) ((e , eZ) , eQ))))) ,₁
                  (≅ᶠ-sym (τq₁ H m φ y {Γ} {Δ} {A} {a} {A'} {a'} σ X Y ((((δ , z₁) , ẑ) , q₁) , q̂))) ,₁
                  (≅ᶠ-sym (τq₂ H m φ y {Γ} {Δ} {A} {a} {A'} {a'} σ X Y ((y₀ , z₂) , q₂))) ,₁
                  (≅ᶠ-sym (τqᵣ H m φ y {Γ} {Δ} {A} {a} {A'} {a'} σ X Y ((γᵣ , zᵣ) , qᵣ))) ,₁
                  (≅ᶠ-sym (τq̌ H m φ y {Γ} {Δ} {A} {a} {A'} {a'} σ X Y {((y₀ , z₂) , q₂)} ((ω , ž) , q̌))) ,₁
                  (≅ᶠ-sym (τq̂ H m φ y {Γ} {Δ} {A} {a} {A'} {a'} σ X Y ((((δ , z₁) , ẑ) , q₁) , q̂))) ,₁
                  (≅ᶠ-sym (π₂ (π₂ (JNτ ((σ ∘ (wk ∘ wk) , coe X (vz [ wk ]t)) , coe Y vz) (jtw {Γ} {Δ} {A} {a} {A'} {a'} σ X Y) ((e , eZ) , eQ)))))))
    (≅ᶠ-sym (FLv (Jc C e₀ d) (jcV e₀ d)
                 {ρ₁ = I₁.⟦ 𝒞S ((σ ∘ (wk ∘ wk) , coe X (vz [ wk ]t)) , coe Y vz) ⟧S ((((δ , z₁) , ẑ) , q₁) , q̂)} {ρ₂ = I₂.⟦ ((σ ∘ (wk ∘ wk) , coe X (vz [ wk ]t)) , coe Y vz) ⟧S ((y₀ , z₂) , q₂)}
                 {ρᵣ = coeCᴿ H m φ y (symᶠ (hapS I₁.⟦ nat ((σ ∘ (wk ∘ wk) , coe X (vz [ wk ]t)) , coe Y vz) ⟧≈s ((((δ , z₁) , ẑ) , q₁) , q̂))) (⟦ ((σ ∘ (wk ∘ wk) , coe X (vz [ wk ]t)) , coe Y vz) ⟧Sᴿ ((γᵣ , zᵣ) , qᵣ))} {ρω = ΩS ((σ ∘ (wk ∘ wk) , coe X (vz [ wk ]t)) , coe Y vz) {((y₀ , z₂) , q₂)} ((ω , ž) , q̌)}
                 (EvS ((σ ∘ (wk ∘ wk) , coe X (vz [ wk ]t)) , coe Y vz) ((e , eZ) , eQ))))))
           (≅ᶠ-sym (FL[]≅ (Jc C e₀ d) ((σ ∘ (wk ∘ wk) , coe X (vz [ wk ]t)) , coe Y vz) ((e , eZ) , eQ))))
