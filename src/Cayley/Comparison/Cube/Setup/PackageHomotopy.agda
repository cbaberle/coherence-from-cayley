{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- Naturality data along a map of graphs move along a homotopy of the map,
-- and so do the cells that they relate.
--
--   hind, hind-β   homotopy induction (from Foundations.Prelude's funext,
--                  through the contractible total space of homotopies), with
--                  its propositional β-rule;
--   tr2, tr2-m     transport of letters along two object paths, and its
--                  compatibility with composition;
--   Bridge.Sh, Smh a package (S, Sm) along f and h : f ~ f' give one
--                  along f'; at objects where h is refl on the nose they
--                  are S and Sm on the nose (at h = λ _ → refl, too);
--   bridgeC        NatI's context relation, for every outer context Γ, along
--                  h, with its propositional computation rule bridgeC-β.
--
-- The chains of the cube need naturality data for the two non-consecutive
-- edges (c, T′) and (U, T′) along the composites ι_θ ∘ j and ι_θ ∘ ι_UT;
-- their packages are the given ones moved along the homotopies hc, hU
-- (Setup.Vertices).
------------------------------------------------------------------------

module Cayley.Comparison.Cube.Setup.PackageHomotopy where

open import Cayley.Foundations.Prelude
open import Cayley.Correctness.Syntax.Base using (module Syntax)
open import Cayley.Comparison.Naturality.Relation using (module NatI)

------------------------------------------------------------------------
-- Homotopy induction.

module _ {A B : Set} {f : A → B} where

  private
    Tot : Set
    Tot = Σ (A → B) (λ f' → f ~ f')

    J₀ : (g : A → B) (e : f ≡ g) → _≡_ {A = Tot} (f , (λ _ → refl)) (g , happly e)
    J₀ g refl = refl

    hpath₀ : (g : A → B) (h : f ~ g) → _≡_ {A = Tot} (f , (λ _ → refl)) (g , h)
    hpath₀ g h = tr (λ k → _≡_ {A = Tot} (f , (λ _ → refl)) (g , k)) (happly-funext h) (J₀ g (funext h))

  -- The contraction of the total space, normalised at its centre.
  hpath : (g : A → B) (h : f ~ g) → _≡_ {A = Σ (A → B) (λ f' → f ~ f')} (f , (λ _ → refl)) (g , h)
  hpath g h = sym (hpath₀ f (λ _ → refl)) ∙ hpath₀ g h

  hpath-β : hpath f (λ _ → refl) ≡ refl
  hpath-β = ∙-invˡ (hpath₀ f (λ _ → refl))

  hind : (P : (f' : A → B) → f ~ f' → Set) → P f (λ _ → refl) → (f' : A → B) (h : f ~ f') → P f' h
  hind P b f' h = tr (λ gh → P (fst gh) (snd gh)) (hpath f' h) b

  hind-β : (P : (f' : A → B) → f ~ f' → Set) (b : P f (λ _ → refl)) → hind P b f (λ _ → refl) ≡ b
  hind-β P b = ap (λ e → tr (λ gh → P (fst gh) (snd gh)) e b) hpath-β

------------------------------------------------------------------------
-- Transport of letters along object paths.

tr2 : {B : Set} (HB : B → B → Set) {x x' y y' : B} → x ≡ x' → y ≡ y' → HB x y → HB x' y'
tr2 HB refl refl u = u

tr2-m : {B : Set} (HB : B → B → Set) (mB : (a b c : B) → HB b c → HB a b → HB a c)
        {x x' y y' z z' : B} (p : x ≡ x') (q : y ≡ y') (r : z ≡ z') (g : HB y' z') (f : HB x' y')
      → tr2 HB (sym p) (sym r) (mB x' y' z' g f) ≡ mB x y z (tr2 HB (sym q) (sym r) g) (tr2 HB (sym p) (sym q) f)
tr2-m HB mB refl refl refl g f = refl

------------------------------------------------------------------------
-- The generic bridge.

module Bridge {A B : Set} (HA : A → A → Set) (HB : B → B → Set)
              (mA : (a b c : A) → HA b c → HA a b → HA a c) (mB : (a b c : B) → HB b c → HB a b → HB a c) where

  Rel : (A → B) → Set₁
  Rel f = (a b : A) → HA a b → HB (f a) (f b) → Set

  Clo : (f : A → B) → Rel f → Set
  Clo f S = (a b c : A) {g' : HA b c} {g : HB (f b) (f c)} {f' : HA a b} {f₀ : HB (f a) (f b)}
          → S b c g' g → S a b f' f₀ → S a c (mA a b c g' f') (mB (f a) (f b) (f c) g f₀)

  module _ {f : A → B} (S : Rel f) (Sm : Clo f S) where

    Sh : {f' : A → B} → f ~ f' → Rel f'
    Sh h a b u u' = S a b u (tr2 HB (sym (h a)) (sym (h b)) u')

    Smh : {f' : A → B} (h : f ~ f') → Clo f' (Sh h)
    Smh {f'} h a b c {g'} {g} {f''} {f₀} s₁ s₂ =
      tr (S a c (mA a b c g' f'')) (sym (tr2-m HB mB (h a) (h b) (h c) g f₀)) (Sm a b c s₁ s₂)

    -- NatI's context relation along h, for every outer Γ.
    CtxN : (Γ : Syntax.Con) {γ₁ : NatI.I₁.⟦_⟧C f HA HB mA mB S Sm Γ} {γ₂ : NatI.I₂.⟦_⟧C f HA HB mA mB S Sm Γ}
         → (f' : A → B) → f ~ f' → Set
    CtxN Γ {γ₁} {γ₂} f' h = NatI.⟦_⟧Cᴺ f HA HB mA mB S Sm Γ γ₁ γ₂ → NatI.⟦_⟧Cᴺ f' HA HB mA mB (Sh h) (Smh h) Γ γ₁ γ₂

    bridgeC : (f' : A → B) (h : f ~ f') (Γ : Syntax.Con) {γ₁ : NatI.I₁.⟦_⟧C f HA HB mA mB S Sm Γ}
              {γ₂ : NatI.I₂.⟦_⟧C f HA HB mA mB S Sm Γ}
            → NatI.⟦_⟧Cᴺ f HA HB mA mB S Sm Γ γ₁ γ₂ → NatI.⟦_⟧Cᴺ f' HA HB mA mB (Sh h) (Smh h) Γ γ₁ γ₂
    bridgeC f' h Γ {γ₁} {γ₂} = hind (CtxN Γ {γ₁} {γ₂}) (λ r → r) f' h

    -- At the trivial homotopy the bridge is the identity.
    bridgeC-β : (Γ : Syntax.Con) {γ₁ : NatI.I₁.⟦_⟧C f HA HB mA mB S Sm Γ} {γ₂ : NatI.I₂.⟦_⟧C f HA HB mA mB S Sm Γ}
                (r : NatI.⟦_⟧Cᴺ f HA HB mA mB S Sm Γ γ₁ γ₂)
              → bridgeC f (λ _ → refl) Γ r ≡ r
    bridgeC-β Γ {γ₁} {γ₂} r = happly (hind-β (CtxN Γ {γ₁} {γ₂}) (λ r → r)) r
