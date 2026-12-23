{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- A relation that depends on a proof of a negation can be moved from one
-- such proof to another, compatibly with the passage to the previous level.
--
-- The (R2) tower takes its proof that nothing maps into the top object as a
-- function of the top simplex, and the cube takes it as a constant.  This
-- module identifies the two.
--
-- The (R2) tower (TopParts.Tower.AtX) takes the proof that nothing maps into
-- fzero as a function nI of the top simplex x; the cube's data along U → U′
-- (Setup.Vertices's ιx, SD, SUx, after TopParts.Inclusion.AtX.AtTop at x_θ)
-- are spelled at the constant function λ _ → nI x_θ.  TopParts.Inclusion's
-- ιx and eHx match on objects, so at a variable object they are stuck and
-- the two spellings are compared argument by argument: nI against λ _ → nI
-- x_θ, which fails.  The types of such functions are propositions, so the
-- two relations are identified by a transport:
--
--   Junc.Ix    the based index Σ μ (ν x₀ ≡ μ x₀);
--   Junc.rI    the path (ν, refl) ≡ (λ _ → ν x₀, refl) in Ix;
--   One.J      the relation R μ γ₁ γ₂ moved from μ := ν to μ := λ _ → ν x₀
--              along rI, the ends γ₁, γ₂ fixed (the transport of γ₁ in
--              the family is along refl at both ends);
--   Two.Jstep  J commutes with the context projection: pR (J z) ≡ J (pR z),
--              by path induction on the index.
------------------------------------------------------------------------

module Cayley.Comparison.Cube.Tower.Junction where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Propositions using (isProp→isSet ; isProp-Π)

isProp-¬ : {A : Set} → isProp (A → ⊥)
isProp-¬ f g = isProp-Π (λ a x y → ⊥-elim x) f g

module Junc {NI Xθ : Set} (pNI : isProp NI) (x₀ : Xθ) (ν : Xθ → NI) where

  Ix : Set
  Ix = Σ (Xθ → NI) (λ μ → ν x₀ ≡ μ x₀)

  pair≡ : {μ : Xθ → NI} (P : ν ≡ μ) → _≡_ {A = Ix} (ν , refl) (μ , ap (λ m → m x₀) P)
  pair≡ refl = refl

  P₀ : ν ≡ (λ _ → ν x₀)
  P₀ = isProp-Π (λ _ → pNI) ν (λ _ → ν x₀)

  rI : _≡_ {A = Ix} (ν , refl) ((λ _ → ν x₀) , refl)
  rI = pair≡ P₀ ∙ ap (λ e → _,_ {B = λ μ → ν x₀ ≡ μ x₀} (λ _ → ν x₀) e) (isProp→isSet pNI (ap (λ m → m x₀) P₀) refl)

  module One (C : NI → Set) (D : Set) (R : (μ : Xθ → NI) → C (μ x₀) → D → Set) where

    B : (γ₁ : C (ν x₀)) (γ₂ : D) → Ix → Set
    B γ₁ γ₂ (μ , e) = R μ (tr C e γ₁) γ₂

    J : {γ₁ : C (ν x₀)} {γ₂ : D} → R ν γ₁ γ₂ → R (λ _ → ν x₀) γ₁ γ₂
    J {γ₁} {γ₂} z = tr (B γ₁ γ₂) rI z

  module Two (C C' : NI → Set) (pC : {n : NI} → C' n → C n) (D D' : Set) (pD : D' → D)
             (R : (μ : Xθ → NI) → C (μ x₀) → D → Set) (R' : (μ : Xθ → NI) → C' (μ x₀) → D' → Set)
             (pR : (μ : Xθ → NI) {c : C' (μ x₀)} {d : D'} → R' μ c d → R μ (pC c) (pD d)) where

    trnat : {a b : NI} (e : a ≡ b) (c : C' a) → pC (tr C' e c) ≡ tr C e (pC c)
    trnat refl c = refl

    Φ : (γ₁ : C' (ν x₀)) (γ₂ : D') (ι : Ix) → One.B C' D' R' γ₁ γ₂ ι → One.B C D R (pC γ₁) (pD γ₂) ι
    Φ γ₁ γ₂ (μ , e) z = tr (λ c → R μ c (pD γ₂)) (trnat e γ₁) (pR μ z)

    trΦ : (γ₁ : C' (ν x₀)) (γ₂ : D') {ι₁ ι₂ : Ix} (r : ι₁ ≡ ι₂) (z : One.B C' D' R' γ₁ γ₂ ι₁)
        → Φ γ₁ γ₂ ι₂ (tr (One.B C' D' R' γ₁ γ₂) r z) ≡ tr (One.B C D R (pC γ₁) (pD γ₂)) r (Φ γ₁ γ₂ ι₁ z)
    trΦ γ₁ γ₂ refl z = refl

    Jstep : {γ₁ : C' (ν x₀)} {γ₂ : D'} (z : R' ν γ₁ γ₂)
          → pR (λ _ → ν x₀) (One.J C' D' R' z) ≡ One.J C D R (pR ν z)
    Jstep {γ₁} {γ₂} z = trΦ γ₁ γ₂ rI z
