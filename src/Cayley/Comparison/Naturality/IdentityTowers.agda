{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- If the relation of arrows is the graph of an equivalence on every
-- hom-type, then so is the naturality relation at every identity tower.
--
-- An identity tower is an iterated identity type over an arrow type; every
-- cell body is one.  The naturality relation (NatI, Naturality.Relation)
-- relates the readings I₁ and I₂ of the language in two graphs.  At a tower
-- t : Tw r A over related points γᴺ we build an equivalence between them:
--
--   NTw t γᴺ : I₁ A ≃ I₂ A,   ⟦ A ⟧Tᴺ γᴺ a₁ a₂ ≃ (NTw a₁ ≡ a₂),
--
-- by induction on the tower, as Elements.IdentityTowers.TwE (hom: the
-- hom-type's equivalence at refl object paths; Id: ap of the level below,
-- conjugated by the fundamental lemma at the two ends; conv: outer K).
-- For the inclusion of a full subgraph (letters equal on the nose) the
-- equivalence at hom is the identity: the tower read in the small graph is
-- the tower read in the big one at the image.
------------------------------------------------------------------------

module Cayley.Comparison.Naturality.IdentityTowers where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences using (apE)
open import Cayley.Correctness.Syntax.Base using (module Syntax ; _≡ᶠ_ ; reflᶠ)
open Syntax
open import Cayley.Correctness.Translation.CellShapes using (Tw ; twHom ; twId ; twConv)
open import Cayley.Correctness.Syntax.RelationalModel using (RelF ; rx ; PathOver2)
open import Cayley.Comparison.Naturality.Relation using (module NatI)

------------------------------------------------------------------------
-- Generic lemmas.

-- Conjugation of paths by paths at the two ends.
conjE : {A : Set} {x x' y y' : A} → x ≡ x' → y ≡ y' → (x ≡ y) ≃ (x' ≡ y')
conjE {x = x} refl refl = (λ q → q ∙ refl) , qinv→isEquiv (λ q → q) (λ q → ∙-unitʳ q) (λ q → ∙-unitʳ q)

conjE-β : {A : Set} {x x' y : A} (ρs : x ≡ x') (ρu : x ≡ y) → fst (conjE ρs ρu) refl ≡ sym ρs ∙ ρu
conjE-β refl refl = refl

-- Two paths with the same ends agree when their composite is refl.
loopE2 : {A : Set} {x y : A} (ρs ρu : x ≡ y) → (ρs ≡ ρu) ≃ (sym ρs ∙ ρu ≡ refl)
loopE2 refl ρu = (λ q → sym q) , qinv→isEquiv (λ q → sym q) symsym symsym
  where
    symsym : {A : Set} {a b : A} (q : a ≡ b) → sym (sym q) ≡ q
    symsym refl = refl

module IdTw2 {A₁ A₂ : Set} (R : A₁ → A₂ → Set) (e : A₁ ≃ A₂)
             (c : (a₁ : A₁) (a₂ : A₂) → R a₁ a₂ ≃ (fst e a₁ ≡ a₂)) where

  IdE2 : {s₁ u₁ : A₁} {s₂ u₂ : A₂} (rs : R s₁ s₂) (ru : R u₁ u₂) → (s₁ ≡ u₁) ≃ (s₂ ≡ u₂)
  IdE2 rs ru = apE e ● conjE (fst (c _ _) rs) (fst (c _ _) ru)

  IdC2 : {s₁ u₁ : A₁} {s₂ u₂ : A₂} (rs : R s₁ s₂) (ru : R u₁ u₂) (p₁ : s₁ ≡ u₁) (p₂ : s₂ ≡ u₂)
       → PathOver2 R p₁ p₂ rs ru ≃ (fst (IdE2 rs ru) p₁ ≡ p₂)
  IdC2 rs ru refl refl =
      apE (c _ _)
    ● loopE2 (fst (c _ _) rs) (fst (c _ _) ru)
    ● trE' (sym (conjE-β (fst (c _ _) rs) (fst (c _ _) ru)))
    where
      trE' : {B : Set} {b b' : B} {z : B} → b ≡ b' → (b ≡ z) ≃ (b' ≡ z)
      trE' refl = ≃-refl

module _ {X₁ X₂ : Set} {Xᵣ : X₁ → X₂ → Set} where

  convE2 : {F₁ G₁ : X₁ → Set} {F₂ G₂ : X₂ → Set} (P₁ : F₁ ≡ᶠ G₁) (P₂ : F₂ ≡ᶠ G₂)
           {RA : RelF Xᵣ F₁ F₂} {RB : RelF Xᵣ G₁ G₂} (Pᵣ : RA ≡ᶠ rx P₁ P₂ RB)
           (x₁ : X₁) (x₂ : X₂) (xᵣ : Xᵣ x₁ x₂) (e : F₁ x₁ ≃ F₂ x₂)
           (c : (a₁ : F₁ x₁) (a₂ : F₂ x₂) → RA x₁ x₂ xᵣ a₁ a₂ ≃ (fst e a₁ ≡ a₂))
         → Σ (G₁ x₁ ≃ G₂ x₂)
             (λ e' → (b₁ : G₁ x₁) (b₂ : G₂ x₂)
                   → RB x₁ x₂ xᵣ b₁ b₂ ≃ (fst e' b₁ ≡ b₂))
  convE2 reflᶠ reflᶠ reflᶠ x₁ x₂ xᵣ e c = e , c

------------------------------------------------------------------------
-- At NatI, with the letter relation the graph of an equivalence.

module NatTw {Ob' Ob : Set} (ι : Ob' → Ob) (H' : Ob' → Ob' → Set) (H : Ob → Ob → Set)
             (m' : (a b c : Ob') → H' b c → H' a b → H' a c) (m : (a b c : Ob) → H b c → H a b → H a c)
             (S : (a b : Ob') → H' a b → H (ι a) (ι b) → Set)
             (Sm : (a b c : Ob') {g' : H' b c} {g : H (ι b) (ι c)} {f' : H' a b} {f : H (ι a) (ι b)}
                 → S b c g' g → S a b f' f → S a c (m' a b c g' f') (m (ι a) (ι b) (ι c) g f))
             (eH : (a b : Ob') → H' a b ≃ H (ι a) (ι b))
             (cH : (a b : Ob') (u' : H' a b) (u : H (ι a) (ι b)) → S a b u' u ≃ (fst (eH a b) u' ≡ u)) where

  open NatI ι H' H m' m S Sm

  homE' : {x₁ y₁ : Ob'} {x₂ y₂ : Ob} (px : ι x₁ ≡ x₂) (py : ι y₁ ≡ y₂) → H' x₁ y₁ ≃ H x₂ y₂
  homE' refl refl = eH _ _

  homC' : {x₁ y₁ : Ob'} {x₂ y₂ : Ob} (px : ι x₁ ≡ x₂) (py : ι y₁ ≡ y₂) (u' : H' x₁ y₁) (u : H x₂ y₂)
        → homN px py u' u ≃ (fst (homE' px py) u' ≡ u)
  homC' refl refl = cH _ _

  NTw : {Γ : Con} {r : Obj Γ} {A : Ty Γ} (t : Tw r A) {γ₁ : I₁.⟦ Γ ⟧C} {γ₂ : I₂.⟦ Γ ⟧C} (γᴺ : ⟦ Γ ⟧Cᴺ γ₁ γ₂)
      → Σ (I₁.⟦ A ⟧T γ₁ ≃ I₂.⟦ A ⟧T γ₂)
          (λ e → (a₁ : I₁.⟦ A ⟧T γ₁) (a₂ : I₂.⟦ A ⟧T γ₂) → ⟦ A ⟧Tᴺ γᴺ a₁ a₂ ≃ (fst e a₁ ≡ a₂))
  NTw (twHom c d _) γᴺ = homE' (⟦ c ⟧oᴺ γᴺ) (⟦ d ⟧oᴺ γᴺ) , homC' (⟦ c ⟧oᴺ γᴺ) (⟦ d ⟧oᴺ γᴺ)
  NTw (twId {A} t s u) γᴺ =
      IdTw2.IdE2 (⟦ A ⟧Tᴺ γᴺ) (fst (NTw t γᴺ)) (snd (NTw t γᴺ)) (⟦ s ⟧tᴺ γᴺ) (⟦ u ⟧tᴺ γᴺ)
    , IdTw2.IdC2 (⟦ A ⟧Tᴺ γᴺ) (fst (NTw t γᴺ)) (snd (NTw t γᴺ)) (⟦ s ⟧tᴺ γᴺ) (⟦ u ⟧tᴺ γᴺ)
  NTw {Γ} (twConv {A} {A'} e t) {γ₁} {γ₂} γᴺ =
    convE2 {Xᵣ = ⟦ Γ ⟧Cᴺ} I₁.⟦ e ⟧≈ I₂.⟦ e ⟧≈ {RA = λ x₁ x₂ xᵣ → ⟦ A ⟧Tᴺ {γ₁ = x₁} {x₂} xᵣ}
           {RB = λ x₁ x₂ xᵣ → ⟦ A' ⟧Tᴺ {γ₁ = x₁} {x₂} xᵣ} ⟦ e ⟧≈ᴺ γ₁ γ₂ γᴺ (fst (NTw t γᴺ)) (snd (NTw t γᴺ))
