{-# OPTIONS --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- By the parametricity axiom, a value that is polymorphic in a type family
-- with chosen points is its value at the representable family.
--
-- In the same way, polymorphic loops at the points are trivial once they are
-- trivial there.  (C) compares two restrictions of a cone, and both are
-- polymorphic in the data.  They can therefore differ only by polymorphic
-- loops.  This module is the general form of LowLevels.PolymorphicLoops, for
-- families over a base.
--
-- The argument is by collages, for a family A over a fixed base W with
-- points a s : A (w s), s : S (the top labels of a strict cone, over the
-- boundaries w s of its top faces).  Collage A along pick s = (w s, a s): at
-- ⊥ₚ the collage is A, at ⊤ₚ it is the representable family Rep b = Σ s. w
-- s ≡ b with points rep s = (s, refl).
--
--   FreeFam.famConst   t A a ≡ t Rep rep, for t : (A : W → Set) → Pts A → V
--                      with V small: a polymorphic value does not see the
--                      family;
--   FreeFam.famLoop    a polymorphic loop t A a : a s₀ ≡ a s₀ is refl once
--                      it is refl at the representable;
--   setΣ.κ, setΣ.triv  over a set S, a loop at (s₀ , x₀) in Σ s. P s is
--                      refl once its fibre part κ (a loop at x₀) is; at Rep
--                      (x₀ = refl : w s₀ ≡ w s₀) κ is a 2-loop of the base;
--   PL12.pl12          polymorphic loop families trivial ⇒ polymorphic
--                      2-loop families trivial (loops in a contractible
--                      Π-type).
--
-- PA enters only through Foundations.Parametricity.hProp-const.
------------------------------------------------------------------------

module Cayley.Comparison.Coherence.Loops.Step01 where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Propositions using (isProp→isSet)
open import Cayley.Foundations.Equivalences using (ap-id)
open import Cayley.Foundations.Parametricity using (hProp-const)

------------------------------------------------------------------------
-- Path lemmas.

trApp : {W : Set} {A B : W → Set} (P : A ≡ B) (b : W) (x : A b) → tr (λ X → X b) P x ≡ tr id (happly P b) x
trApp refl b x = refl

-- A map with a retraction is injective on loops.
apInj : {A B : Set ℓ} (f : A → B) (g : B → A) (η : (x : A) → g (f x) ≡ x) {x : A} (L : x ≡ x)
      → ap f L ≡ refl → L ≡ refl
apInj {A = A} f g η {x} L e = cancel (η x) L (sym (key L) ∙ ap (λ q → ap g q ∙ η x) e)
  where
    key : {y : A} (p : x ≡ y) → ap g (ap f p) ∙ η y ≡ η x ∙ p
    key refl = sym (∙-unitʳ (η x))

    cancel : {a b : A} (q : a ≡ b) (M : b ≡ b) → q ∙ M ≡ q → M ≡ refl
    cancel refl M e' = e'

pairTr : {W : Set} {A : W → Set} {x y : W} (q : x ≡ y) (u : A x) → _≡_ {A = Σ W A} (x , u) (y , tr A q u)
pairTr refl u = refl

apfst-pairTr : {W : Set} {A : W → Set} {x y : W} (q : x ≡ y) (u : A x) → ap fst (pairTr {A = A} q u) ≡ q
apfst-pairTr refl u = refl

-- Paths in Σ-types, split.
snd≡ : {A : Set ℓ} {B : A → Set ℓ'} {u v : Σ A B} (L : u ≡ v) → tr B (ap fst L) (snd u) ≡ snd v
snd≡ refl = refl

Σ-η≡ : {A : Set ℓ} {B : A → Set ℓ'} {u v : Σ A B} (L : u ≡ v) → L ≡ Σ-path (ap fst L) (snd≡ L)
Σ-η≡ refl = refl

Σ-base-refl : {A : Set ℓ} {B : A → Set ℓ'} {a : A} {b b' : B a} (σ : a ≡ a) (e : σ ≡ refl) (π : tr B σ b ≡ b')
            → Σ-path {u = a , b} {v = a , b'} σ π ≡ Σ-path {u = a , b} {v = a , b'} refl (tr (λ σ' → tr B σ' b ≡ b') e π)
Σ-base-refl σ refl π = refl

------------------------------------------------------------------------
-- Over a set of indices, a loop in Σ is refl once its fibre part is.

module setΣ {S : Set} (setS : (s s' : S) (p q : s ≡ s') → p ≡ q) {P : S → Set} {s₀ : S} {x₀ : P s₀} where

  κ : (L : _≡_ {A = Σ S P} (s₀ , x₀) (s₀ , x₀)) → x₀ ≡ x₀
  κ L = tr (λ σ → tr P σ x₀ ≡ x₀) (setS s₀ s₀ (ap fst L) refl) (snd≡ L)

  triv : (L : _≡_ {A = Σ S P} (s₀ , x₀) (s₀ , x₀)) → κ L ≡ refl → L ≡ refl
  triv L e = Σ-η≡ L ∙ Σ-base-refl (ap fst L) (setS s₀ s₀ (ap fst L) refl) (snd≡ L)
           ∙ ap (Σ-path {u = s₀ , x₀} {v = s₀ , x₀} refl) e

------------------------------------------------------------------------
-- Polymorphism in a family with points.

module FreeFam {W S : Set} (w : S → W) where

  Pts : (W → Set) → Set
  Pts A = (s : S) → A (w s)

  Tot : Set₁
  Tot = Σ (W → Set) Pts

  -- the representable family, with its points
  Rep : W → Set
  Rep b = Σ S (λ s → w s ≡ b)

  rep : Pts Rep
  rep s = s , refl

  -- moving the family along a fibrewise equivalence
  famPathP : {A B : W → Set} (P : A ≡ B) (a : Pts A)
           → _≡_ {A = Tot} (A , a) (B , λ s → tr (λ X → X (w s)) P (a s))
  famPathP refl a = refl

  famPath : {A B : W → Set} (e : (b : W) → A b ≃ B b) (a : Pts A)
          → _≡_ {A = Tot} (A , a) (B , λ s → fst (e (w s)) (a s))
  famPath {A} {B} e a = famPathP P a ∙ ap (λ f → B , f) (funext pts)
    where
      P : A ≡ B
      P = funext (λ b → ua (e b))

      pts : (s : S) → tr (λ X → X (w s)) P (a s) ≡ fst (e (w s)) (a s)
      pts s = trApp P (w s) (a s)
            ∙ ap (λ q → tr id q (a s)) (happly (happly-funext (λ b → ua (e b))) (w s))
            ∙ tr-ua (e (w s)) (a s)

  -- a polymorphic loop family commutes with fibrewise equivalences
  module Loop (s₀ : S) (t : (A : W → Set) (a : Pts A) → a s₀ ≡ a s₀) where

    natP : {A B : W → Set} (P : A ≡ B) (a : Pts A)
         → t B (λ s → fst (idtoeqv (happly P (w s))) (a s)) ≡ ap (fst (idtoeqv (happly P (w s₀)))) (t A a)
    natP refl a = sym (ap-id (t _ a))

    nat : {A B : W → Set} (e : (b : W) → A b ≃ B b) (a : Pts A)
        → t B (λ s → fst (e (w s)) (a s)) ≡ ap (fst (e (w s₀))) (t A a)
    nat {A} {B} e a =
      tr (λ e' → t B (λ s → fst (e' (w s)) (a s)) ≡ ap (fst (e' (w s₀))) (t A a)) E (natP P a)
      where
        P : A ≡ B
        P = funext (λ b → ua (e b))

        E : (λ b → idtoeqv (happly P b)) ≡ e
        E = funext (λ b → ap idtoeqv (happly (happly-funext (λ b' → ua (e b'))) b) ∙ ua-β (e b))

  -- the collage of A along its points, and its two ends
  module Col (A : W → Set) (a : Pts A) where

    pick : S → Σ W A
    pick s = w s , a s

    C : hProp → W → Set
    C p b = Σ (A b) (λ y → ⟨ p ⟩ → fib pick (b , y))

    cpt : (p : hProp) → Pts (C p)
    cpt p s = a s , λ _ → s , refl

    e⊥ : (b : W) → C ⊥ₚ b ≃ A b
    e⊥ b = fst , qinv→isEquiv (λ y → y , λ ()) (λ { (y , u) → ap (λ v → y , v) (funext (λ ())) }) (λ _ → refl)

    to⊤ : (b : W) → C ⊤ₚ b → Rep b
    to⊤ b (y , u) = fst (u tt) , ap fst (snd (u tt))

    from⊤ : (b : W) → Rep b → C ⊤ₚ b
    from⊤ b (s , q) = tr A q (a s) , λ _ → s , pairTr q (a s)

    from-to : (b : W) (c : C ⊤ₚ b) → from⊤ b (to⊤ b c) ≡ c
    from-to b (y , u) = aux b y (u tt)
      where
        aux : (b : W) (y : A b) (f : fib pick (b , y)) → from⊤ b (to⊤ b (y , λ _ → f)) ≡ (y , λ _ → f)
        aux .(w s) .(a s) (s , refl) = refl

    to-from : (b : W) (r : Rep b) → to⊤ b (from⊤ b r) ≡ r
    to-from b (s , q) = ap (λ q' → s , q') (apfst-pairTr q (a s))

    e⊤ : (b : W) → C ⊤ₚ b ≃ Rep b
    e⊤ b = to⊤ b , qinv→isEquiv (from⊤ b) (from-to b) (to-from b)

  -- a polymorphic value into a small type is its value at Rep
  famConst : {V : Set} (t : (A : W → Set) → Pts A → V) (A : W → Set) (a : Pts A) → t A a ≡ t Rep rep
  famConst {V} t A a =
      sym (ap (λ x → t (fst x) (snd x)) (famPath e⊥ (cpt ⊥ₚ)))
    ∙ hProp-const F ⊥ₚ ⊤ₚ
    ∙ ap (λ x → t (fst x) (snd x)) (famPath e⊤ (cpt ⊤ₚ))
    where
      open Col A a
      F : hProp → V
      F p = t (C p) (cpt p)

  -- a polymorphic loop at a point is refl once it is refl at Rep
  famLoop : (s₀ : S) (t : (A : W → Set) (a : Pts A) → a s₀ ≡ a s₀) → t Rep rep ≡ refl
          → (A : W → Set) (a : Pts A) → t A a ≡ refl
  famLoop s₀ t h A a = Loop.nat s₀ t e⊥ (cpt ⊥ₚ) ∙ hProp-const F ⊥ₚ ⊤ₚ ∙ ap (ap fst) top
    where
      open Col A a
      F : hProp → a s₀ ≡ a s₀
      F p = ap fst (t (C p) (cpt p))

      top : t (C ⊤ₚ) (cpt ⊤ₚ) ≡ refl
      top = apInj (to⊤ (w s₀)) (from⊤ (w s₀)) (from-to (w s₀)) (t (C ⊤ₚ) (cpt ⊤ₚ))
                  (sym (Loop.nat s₀ t e⊤ (cpt ⊤ₚ)) ∙ h)

------------------------------------------------------------------------
-- Polymorphic loop families trivial ⇒ polymorphic 2-loop families trivial.

module PL12 {Ix : Set ℓ} (V : Ix → Set) (v : (x : Ix) → V x) where

  PL1 : Set ℓ
  PL1 = (t : (x : Ix) → v x ≡ v x) (x : Ix) → t x ≡ refl

  PL2 : Set ℓ
  PL2 = (t : (x : Ix) → _≡_ {A = v x ≡ v x} refl refl) (x : Ix) → t x ≡ refl

  pl12 : PL1 → PL2
  pl12 pl t x = happly (sym (happly-funext t) ∙ ap happly (isProp→isSet propΩ (funext t) refl)) x
    where
      propΩ : isProp ((x : Ix) → v x ≡ v x)
      propΩ f g = funext (λ y → pl f y) ∙ sym (funext (λ y → pl g y))
