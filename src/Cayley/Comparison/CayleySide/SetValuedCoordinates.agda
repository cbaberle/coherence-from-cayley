{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- On a set-valued graph, the coordinates of a structure over a given
-- composition form a proposition, at every level.
--
-- So the comparison may choose the source cells freely: the homs of Δ≤ are
-- sets, and any cells over its composition will do.
--
--   * TwSet, TwProp: the interpretation of an identity tower over hom
--     (Translation.CellShapes.Tw) in a set-valued graph is a set, and a
--     proposition when its top is an identity type (IdTop);
--   * shape-IdTop: the Cayley translation of a tower
--     (Translation.CellShapes.shape) has an identity type on top, whatever
--     its input; so every body of the tower does (bodyIdTop, for
--     NormalForms.Main.bodyTw);
--   * ΠW-prop: Π over a word preserves propositions;
--   * Ctx-isProp: ⟦ Γₖ k ⟧C is a proposition, at every composition m
--     on a set-valued graph.
--
-- CayleySide.Main uses this to replace the source point γδ of the canonical
-- structure by any point over Δ≤-comp.
------------------------------------------------------------------------

module Cayley.Comparison.CayleySide.SetValuedCoordinates where

open import Cayley.Foundations.Prelude
open import Cayley.Correctness.Syntax.Base using (module Syntax ; module Interp)
open Syntax
open import Cayley.Correctness.Syntax.Conversions using (_≡ˢ_)
open import Cayley.Correctness.Translation.Translation using (𝒞C ; 𝒞y ; 𝒞p)
open import Cayley.Correctness.Translation.Words using (ℕᵉ ; zero ; suc ; _▷W_ ; ΠW)
open import Cayley.Correctness.Translation.Tower using (Lvl ; module Lvl ; tower)
open import Cayley.Correctness.Translation.Levels using (Γₖ ; Aₖ)
open import Cayley.Correctness.Translation.CellShapes using (Tw ; twHom ; twId ; twConv ; shape)
import Cayley.Correctness.NormalForms.Main as NC
open import Cayley.Comparison.CayleySide.RestrictionLemmas using (isSet ; prop→set ; setᶠ ; propᶠ ; Π-isProp ; Σ-isProp')

------------------------------------------------------------------------
-- Towers with an identity type on top.

data IdTop {Γ : Con} {r : Obj Γ} : {A : Ty Γ} → Tw r A → SSet where
  idTop   : {A : Ty Γ} (t : Tw r A) (s u : Tm Γ A) → IdTop (twId t s u)
  convTop : {A A' : Ty Γ} (e : A ≈ A') {t : Tw r A} → IdTop t → IdTop (twConv e t)

-- The translation of any tower has an identity type on top.
shape-IdTop : {X Y : Con} {r₀ : Obj X} {A : Ty X} (t : Tw r₀ A) (σ : Sub Y (𝒞C X)) (r : Obj Y)
              (yr : 𝒞y X [ σ ]o ≡ˢ r) (a : Tm Y (A [ 𝒞p X ]T [ σ ]T)) → IdTop (shape t σ r yr a)
shape-IdTop (twHom c d x)  σ r yr a = convTop _ (idTop _ _ _)
shape-IdTop (twId t s u)   σ r yr a = convTop _ (idTop _ _ _)
shape-IdTop (twConv e t)   σ r yr a = convTop _ (shape-IdTop t σ r yr _)

-- Every body of the tower has an identity type on top.
bodyIdTop : (n : ℕᵉ) → IdTop (NC.bodyTw n)
bodyIdTop zero    = idTop _ _ _
bodyIdTop (suc n) = shape-IdTop (NC.bodyTw n) _ _ _ _

------------------------------------------------------------------------
-- h-levels of the interpretation in a set-valued graph.

module _ {Ob : Set} (G : Ob → Ob → Set) (m : (a b c : Ob) → G b c → G a b → G a c)
         (hG : (a b : Ob) → isSet (G a b)) where

  open Interp G m

  TwSet : {Γ : Con} {r : Obj Γ} {A : Ty Γ} → Tw r A → (γ : ⟦ Γ ⟧C) → isSet (⟦ A ⟧T γ)
  TwSet (twHom c d _) γ = hG _ _
  TwSet (twId t s u)  γ = prop→set (TwSet t γ (⟦ s ⟧t γ) (⟦ u ⟧t γ))
  TwSet (twConv e t)  γ = setᶠ ⟦ e ⟧≈ (TwSet t) γ

  TwProp : {Γ : Con} {r : Obj Γ} {A : Ty Γ} (t : Tw r A) → IdTop t → (γ : ⟦ Γ ⟧C) → isProp (⟦ A ⟧T γ)
  TwProp .(twId t s u)  (idTop t s u)    γ = TwSet t γ (⟦ s ⟧t γ) (⟦ u ⟧t γ)
  TwProp .(twConv e _)  (convTop e {t} i) γ = propᶠ ⟦ e ⟧≈ (TwProp t i) γ

  ΠW-prop : (n : ℕᵉ) {Γ : Con} {B : Ty (Γ ▷W n)} → ((w : ⟦ Γ ▷W n ⟧C) → isProp (⟦ B ⟧T w))
          → (γ : ⟦ Γ ⟧C) → isProp (⟦ ΠW n B ⟧T γ)
  ΠW-prop zero    hB γ =
    Π-isProp λ a → Π-isProp λ b → Π-isProp λ c → Π-isProp λ g → Π-isProp λ f → hB _
  ΠW-prop (suc n) hB γ = ΠW-prop n (λ w → Π-isProp λ x → Π-isProp λ h → hB _) γ

  -- The cell types, and the signature contexts.
  cell-isProp : (k : ℕᵉ) (γ : ⟦ Γₖ k ⟧C) → isProp (⟦ Aₖ k ⟧T γ)
  cell-isProp k = ΠW-prop (Lvl.m (tower k)) (TwProp (NC.bodyTw k) (bodyIdTop k))

  Ctx-isProp : (k : ℕᵉ) → isProp (⟦ Γₖ k ⟧C)
  Ctx-isProp zero    x y = refl
  Ctx-isProp (suc k)     = Σ-isProp' (Ctx-isProp k) (cell-isProp k)
