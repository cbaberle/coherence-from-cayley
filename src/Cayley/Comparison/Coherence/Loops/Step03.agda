{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- A product over the outer faces of a simplex is a product over the inner
-- set of faces, and a loop in such a product is trivial if its components
-- are.
--
-- DependentSide.Tower's cones index their labels by outer thinnings (Π over
-- Thᵉ is the iterated product ΠTh), and DependentSide.Tower.res takes outer
-- thinnings.  The collage argument of Loops.Step01.FreeFam needs an inner
-- set of points.  Inner values cannot be made outer, so the index is
-- DependentSide.Thinnings's inner Th ⌈a⌉ ⌈b⌉ (a set, Th-isSet), and a family
-- of outer faces w' : Thᵉ a b → W is lifted to it by outer recursion:
--
--   lw a b w'      Th ⌈a⌉ ⌈b⌉ → W, clause by clause;
--   toΠ, fromΠ     ΠTh a b (A ∘ w') and Π (s : Th) A (lw w' s), each
--                  way; the families agree on the nose at every clause,
--                  because the labels' family is always A ∘ w';
--   from-to        fromΠ ∘ toΠ ≡ id;
--   lw-⌜⌝, ixFrom  at an outer face σ, lw w' ⌜σ⌝ ≡ᶠ w' σ, and the
--                  label of fromΠ f at σ is f ⌜σ⌝, coerced along it;
--   loopΠ          a loop in ΠTh is refl once its components are;
--   Lo, Lo2, LoE   loops (and 2-loops) moved along outer equalities of
--                  their base points, with their -refl lemmas.
------------------------------------------------------------------------

module Cayley.Comparison.Coherence.Loops.Step03 where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Propositions using (isProp→isSet)
open import Cayley.Comparison.DependentSide.Thinnings using (Th ; done ; keep ; skip)
open import Cayley.Comparison.DependentSide.Tower
open import Cayley.Comparison.DependentSide.ThinningProducts using (⌜_⌝)

------------------------------------------------------------------------
-- Families of outer faces, lifted to inner thinnings.

module _ {W : Set} where

  lw : (a b : ℕᵉ) → (Thᵉ a b → W) → Th ⌈ a ⌉ ⌈ b ⌉ → W
  lw zero    zero    w done     = w done
  lw zero    (suc b) w (skip s) = lw zero b (λ σ → w (skip σ)) s
  lw (suc a) zero    w ()
  lw (suc a) (suc b) w (keep s) = lw a b (λ σ → w (keep σ)) s
  lw (suc a) (suc b) w (skip s) = lw (suc a) b (λ σ → w (skip σ)) s

  toΠ : (a b : ℕᵉ) (A : W → Set) (w : Thᵉ a b → W)
      → ΠTh a b (λ σ → A (w σ)) → (s : Th ⌈ a ⌉ ⌈ b ⌉) → A (lw a b w s)
  toΠ zero    zero    A w p done     = p
  toΠ zero    (suc b) A w p (skip s) = toΠ zero b A (λ σ → w (skip σ)) p s
  toΠ (suc a) zero    A w p ()
  toΠ (suc a) (suc b) A w p (keep s) = toΠ a b A (λ σ → w (keep σ)) (fst p) s
  toΠ (suc a) (suc b) A w p (skip s) = toΠ (suc a) b A (λ σ → w (skip σ)) (snd p) s

  fromΠ : (a b : ℕᵉ) (A : W → Set) (w : Thᵉ a b → W)
        → ((s : Th ⌈ a ⌉ ⌈ b ⌉) → A (lw a b w s)) → ΠTh a b (λ σ → A (w σ))
  fromΠ zero    zero    A w f = f done
  fromΠ zero    (suc b) A w f = fromΠ zero b A (λ σ → w (skip σ)) (λ s → f (skip s))
  fromΠ (suc a) zero    A w f = tt
  fromΠ (suc a) (suc b) A w f =
    fromΠ a b A (λ σ → w (keep σ)) (λ s → f (keep s)) , fromΠ (suc a) b A (λ σ → w (skip σ)) (λ s → f (skip s))

  from-to : (a b : ℕᵉ) (A : W → Set) (w : Thᵉ a b → W) (p : ΠTh a b (λ σ → A (w σ)))
          → fromΠ a b A w (toΠ a b A w p) ≡ p
  from-to zero    zero    A w p = refl
  from-to zero    (suc b) A w p = from-to zero b A (λ σ → w (skip σ)) p
  from-to (suc a) zero    A w p = refl
  from-to (suc a) (suc b) A w p =
    ×-path (from-to a b A (λ σ → w (keep σ)) (fst p)) (from-to (suc a) b A (λ σ → w (skip σ)) (snd p))

  lw-⌜⌝ : {a b : ℕᵉ} (w : Thᵉ a b → W) (σ : Thᵉ a b) → lw a b w ⌜ σ ⌝ ≡ᶠ w σ
  lw-⌜⌝ {zero}  {zero}  w done     = reflᶠ
  lw-⌜⌝ {zero}  {suc b} w (skip σ) = lw-⌜⌝ (λ σ' → w (skip σ')) σ
  lw-⌜⌝ {suc a} {suc b} w (keep σ) = lw-⌜⌝ (λ σ' → w (keep σ')) σ
  lw-⌜⌝ {suc a} {suc b} w (skip σ) = lw-⌜⌝ (λ σ' → w (skip σ')) σ

  ixFrom : {a b : ℕᵉ} (A : W → Set) (w : Thᵉ a b → W) (f : (s : Th ⌈ a ⌉ ⌈ b ⌉) → A (lw a b w s)) (σ : Thᵉ a b)
         → ix {a} {b} {λ σ' → A (w σ')} (fromΠ a b A w f) σ ≡ᶠ coeᶠ (apᶠ A (lw-⌜⌝ w σ)) (f ⌜ σ ⌝)
  ixFrom {zero}  {zero}  A w f done     = reflᶠ
  ixFrom {zero}  {suc b} A w f (skip σ) = ixFrom A (λ σ' → w (skip σ')) (λ s → f (skip s)) σ
  ixFrom {suc a} {suc b} A w f (keep σ) = ixFrom A (λ σ' → w (keep σ')) (λ s → f (keep s)) σ
  ixFrom {suc a} {suc b} A w f (skip σ) = ixFrom A (λ σ' → w (skip σ')) (λ s → f (skip s)) σ

------------------------------------------------------------------------
-- Loops in iterated products.

ap-id' : {A : Set} {x y : A} (p : x ≡ y) → ap (λ z → z) p ≡ p
ap-id' refl = refl

apap : {A B C : Set} (f : A → B) (g : B → C) {x y : A} (p : x ≡ y) → ap g (ap f p) ≡ ap (λ z → g (f z)) p
apap f g refl = refl

×-η : {A B : Set} {u v : A × B} (L : u ≡ v) → L ≡ ×-path (ap fst L) (ap snd L)
×-η refl = refl

×-loop : {A B : Set} {u : A × B} (L : u ≡ u) → ap fst L ≡ refl → ap snd L ≡ refl → L ≡ refl
×-loop {u = u} L e₁ e₂ =
    ×-η L
  ∙ ap (λ q → ×-path {u = u} {v = u} q (ap snd L)) e₁
  ∙ ap (λ q → ×-path {u = u} {v = u} refl q) e₂

loopΠ : {a b : ℕᵉ} {P : Thᵉ a b → Set} {p : ΠTh a b P} (L : p ≡ p)
      → ((σ : Thᵉ a b) → ap (λ q → ix {a} {b} {P} q σ) L ≡ refl) → L ≡ refl
loopΠ {zero}  {zero}  L h = sym (ap-id' L) ∙ h done
loopΠ {suc a} {zero}  L h = isProp→isSet ⊤-isProp L refl
loopΠ {zero}  {suc b} {P} L h = loopΠ {zero} {b} {λ σ → P (skip σ)} L (λ σ → h (skip σ))
loopΠ {suc a} {suc b} {P} L h =
  ×-loop L (loopΠ {a} {b} {λ σ → P (keep σ)} (ap fst L) (λ σ → apap fst (λ q → ix q σ) L ∙ h (keep σ)))
           (loopΠ {suc a} {b} {λ σ → P (skip σ)} (ap snd L) (λ σ → apap snd (λ q → ix q σ) L ∙ h (skip σ)))

------------------------------------------------------------------------
-- Loops moved along outer equalities of their base points.

LoE : {A : Set} {x y : A} → x ≡ᶠ y → x ≡ x → y ≡ y
LoE reflᶠ L = L

LoE-refl : {A : Set} {x y : A} (E : x ≡ᶠ y) (L : x ≡ x) → LoE E L ≡ refl → L ≡ refl
LoE-refl reflᶠ L e = e

Lo2 : {A : Set} {x y : A} → x ≡ᶠ y → _≡_ {A = x ≡ x} refl refl → _≡_ {A = y ≡ y} refl refl
Lo2 reflᶠ κ = κ

Lo2-refl : {A : Set} {x y : A} (E : x ≡ᶠ y) (κ : _≡_ {A = x ≡ x} refl refl) → Lo2 E κ ≡ refl → κ ≡ refl
Lo2-refl reflᶠ κ e = e

-- A loop at a label coerced along two outer equalities of the base,
-- moved back to the label.
module _ {W : Set} (X : W → Set) where

  Lo : {u v z : W} (Q : u ≡ᶠ v) (R : v ≡ᶠ z) {y : X u} {P₀ : X z}
     → P₀ ≡ᶠ coeᶠ (apᶠ X R) (coeᶠ (apᶠ X Q) y) → P₀ ≡ P₀ → y ≡ y
  Lo reflᶠ reflᶠ reflᶠ L = L

  Lo-refl : {u v z : W} (Q : u ≡ᶠ v) (R : v ≡ᶠ z) {y : X u} {P₀ : X z}
            (E : P₀ ≡ᶠ coeᶠ (apᶠ X R) (coeᶠ (apᶠ X Q) y)) (L : P₀ ≡ P₀) → Lo Q R E L ≡ refl → L ≡ refl
  Lo-refl reflᶠ reflᶠ reflᶠ L e = e

-- A family of loops that is refl at one point is refl along any path.
loopTr : {B : Set ℓ} {F : B → Set} (pt : (b : B) → F b) (lp : (b : B) → pt b ≡ pt b) {b b' : B} (r : b ≡ b')
       → lp b ≡ refl → lp b' ≡ refl
loopTr pt lp refl e = e
