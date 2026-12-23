{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- Naturality data along a fixed map of graphs ("packages"): when two of them
-- agree pointwise, and how related cells move along a path of packages.
--
-- The cube has two packages along each of the maps c → T′ and U → T′: the
-- graph of the letter map, and one moved along a homotopy (Setup.Vertices).
-- They are equal, but their equality can be proved only pointwise, by cases.
--
--   hindL      homotopy induction for maps into any universe (as
--              Setup.PackageHomotopy.hind, level-polymorphic);
--   Pk.Pkg     NatI packages along f: a letter relation with its
--              closure (Setup.PackageHomotopy.Bridge's Rel, Clo);
--   Pk.RelEq,  pointwise inner paths S a b u u' ≡ S' a b u u', and the
--   Pk.CloEq   closures' agreement along them (tr id);
--   Pk.cellTr  NatI's context relations carried along a path of packages
--              (any family over Pkg is carried by tr).
--
-- At c → T′ and U → T′ the two packages agree on the nose at every pair of
-- objects with a letter between them, and both relations are over an empty
-- letter type elsewhere, so RelEq and CloEq hold by cases (GivenTriangles).
-- An outer equality could not be proved by such a case analysis.
------------------------------------------------------------------------

module Cayley.Comparison.Cube.Setup.GraphPackages where

open import Cayley.Foundations.Prelude
open import Cayley.Correctness.Syntax.Base using (module Syntax ; module Interp)
open import Cayley.Comparison.Naturality.Relation using (module NatI)
open import Cayley.Comparison.Cube.Setup.PackageHomotopy using (module Bridge)

------------------------------------------------------------------------
-- Homotopy induction into any universe.

module _ {A : Set ℓ} {B : Set ℓ'} {f : A → B} where

  private
    Tot : Set (ℓ ⊔ ℓ')
    Tot = Σ (A → B) (λ f' → f ~ f')

    J₀ : (g : A → B) (e : f ≡ g) → _≡_ {A = Tot} (f , (λ _ → refl)) (g , happly e)
    J₀ g refl = refl

    hpath₀ : (g : A → B) (h : f ~ g) → _≡_ {A = Tot} (f , (λ _ → refl)) (g , h)
    hpath₀ g h = tr (λ k → _≡_ {A = Tot} (f , (λ _ → refl)) (g , k)) (happly-funext h) (J₀ g (funext h))

  hindL : (P : (f' : A → B) → f ~ f' → Set ℓ'') → P f (λ _ → refl) → (f' : A → B) (h : f ~ f') → P f' h
  hindL P b f' h = tr (λ gh → P (fst gh) (snd gh)) (hpath₀ f' h) b

-- Function extensionality at an implicit argument.
ifunext : {A : Set ℓ} {B : A → Set ℓ'} {f g : {x : A} → B x} → ((x : A) → f {x} ≡ g {x})
        → _≡_ {A = {x : A} → B x} f g
ifunext H = ap (λ k {x} → k x) (funext H)

------------------------------------------------------------------------
-- Packages along f, and paths between them.

module Pk {A B : Set} (HA : A → A → Set) (HB : B → B → Set)
          (mA : (a b c : A) → HA b c → HA a b → HA a c) (mB : (a b c : B) → HB b c → HB a b → HB a c)
          (f : A → B) where

  open Syntax using (Con)

  Rel : Set₁
  Rel = Bridge.Rel HA HB mA mB f

  Clo : Rel → Set
  Clo = Bridge.Clo HA HB mA mB f

  Pkg : Set₁
  Pkg = Σ Rel Clo

  RelEq : Rel → Rel → Set₁
  RelEq S S' = (a b : A) (u : HA a b) (u' : HB (f a) (f b)) → S a b u u' ≡ S' a b u u'

  CloEq : (S S' : Rel) → RelEq S S' → Clo S → Clo S' → Set
  CloEq S S' R Sm Sm' =
    (a b c : A) {g' : HA b c} {g : HB (f b) (f c)} {f' : HA a b} {f₀ : HB (f a) (f b)}
    (s₁ : S b c g' g) (s₂ : S a b f' f₀)
    → tr id (R a c (mA a b c g' f') (mB (f a) (f b) (f c) g f₀)) (Sm a b c s₁ s₂)
      ≡ Sm' a b c (tr id (R b c g' g) s₁) (tr id (R a b f' f₀) s₂)

  -- Any family over packages is carried along a path of packages; here
  -- NatI's context relations, for every outer Γ.
  cellTr : (Γ : Con) {γ₁ : Interp.⟦_⟧C HA mA Γ} {γ₂ : Interp.⟦_⟧C HB mB Γ} {P P' : Pkg} → P ≡ P'
         → NatI.⟦_⟧Cᴺ f HA HB mA mB (fst P) (snd P) Γ γ₁ γ₂ → NatI.⟦_⟧Cᴺ f HA HB mA mB (fst P') (snd P') Γ γ₁ γ₂
  cellTr Γ {γ₁} {γ₂} e = tr (λ P → NatI.⟦_⟧Cᴺ f HA HB mA mB (fst P) (snd P) Γ γ₁ γ₂) e
