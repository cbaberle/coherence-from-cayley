{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- J over one based path, or over a tuple of them, gives results that are
-- related by coercions when all its data are.
--
-- These lemmas are for the identity types of the model: a conversion between
-- them compares two uses of J.
--
--   CoeL, cl-…     CoeOf at any level (the motives of JD are large);
--   ΠcongL, cl-app, cl-λ
--                  Π-types over related domains; a coerced function at
--                  a coerced argument is a coercion of the value; a
--                  function whose values are coercions is a coercion
--                  (outer funext, as in Conversions.Step07);
--   Jb0-rel        J at one based path (Model.JOnTuples.Jb0), along
--                  coercions of the type, the point, the motive and the
--                  base;
--   JΠℓ-rel        the same for J over a tuple of based paths, by
--                  recursion on the tuple, with pointwise relations;
--   JΠᶠ-rel        the same for JFY.JΠᶠ, whose label families T, T′
--                  need no hypothesis: they enter only through the
--                  pointwise relations of the tuples.
--
-- This needs JΠℓ's base clause to go through Jb0, whose stuck form
-- mentions only F done and x done: a stuck JΠℓ {0} {0} {F} mentions the
-- family F over the outer Thᵉ, and two such families are only pointwise
-- equal (no outer funext over an outer domain).
------------------------------------------------------------------------

module Cayley.Comparison.Model.Conversions.Step08 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; _≡ᶠ_ ; reflᶠ ; symᶠ ; trᶠ ; apᶠ ; coeᶠ ;
                               Thᵉ ; done ; keep ; skip ; ΠTh ; ix ; tab ; ix-tab ; tab-cong)
open import Cayley.Comparison.Model.OuterPairs using (tab-ix)
open import Cayley.Comparison.Model.JUpToEquality using (reflΠ)
open import Cayley.Comparison.Model.JOnTuples using (coeℓ ; coeℓ-tr ; Jb0 ; JΠℓ ; reflΠ-ix)
open import Cayley.Comparison.Model.Reindexing using (CoeOf ; cmk ; c-co ; c-∘ ; c-eq ; c-inv ; c-same)
open import Cayley.Comparison.Model.BasedPaths using (module JFY)
open import Cayley.Comparison.Model.Conversions.Step07 using (funextᴺ)

------------------------------------------------------------------------
-- Coercion witnesses at any level.

record CoeL {lv : Level} {A B : Set lv} (y : B) (x : A) : SSet (lsuc lv) where
  constructor ckL
  field
    cpL : A ≡ᶠ B
    ceL : y ≡ᶠ coeℓ cpL x
open CoeL public

coeℓ-irr : {lv : Level} {A B : Set lv} (p q : A ≡ᶠ B) (x : A) → coeℓ p x ≡ᶠ coeℓ q x
coeℓ-irr reflᶠ reflᶠ x = reflᶠ

cl-refl : {lv : Level} {A : Set lv} (x : A) → CoeL x x
cl-refl x = ckL reflᶠ reflᶠ

cl-co : {lv : Level} {A B : Set lv} (c : A ≡ᶠ B) (x : A) → CoeL (coeℓ c x) x
cl-co c x = ckL c reflᶠ

cl-∘ : {lv : Level} {A B C : Set lv} {w : A} {x : B} {y : C} → CoeL y x → CoeL x w → CoeL y w
cl-∘ {w = w} (ckL p e) (ckL p' e') = ckL (trᶠ p' p) (trᶠ e (trᶠ (apᶠ (coeℓ p) e') (coeℓ-tr p' p w)))

cl-eq : {lv : Level} {A B : Set lv} {x : A} {y y' : B} → y' ≡ᶠ y → CoeL y x → CoeL y' x
cl-eq h (ckL p e) = ckL p (trᶠ h e)

cl-inv : {lv : Level} {A B : Set lv} {x : A} {y : B} → CoeL y x → CoeL x y
cl-inv (ckL p e) = ckL (symᶠ p) (aux p e)
  where aux : {lv : Level} {A B : Set lv} (p : A ≡ᶠ B) {x : A} {y : B} → y ≡ᶠ coeℓ p x → x ≡ᶠ coeℓ (symᶠ p) y
        aux reflᶠ h = symᶠ h

cl-same : {lv : Level} {A B : Set lv} {w : A} {y y' : B} → CoeL y w → CoeL y' w → y ≡ᶠ y'
cl-same {w = w} (ckL p e) (ckL p' e') = trᶠ e (trᶠ (coeℓ-irr p p' w) (symᶠ e'))

-- From CoeOf.
cl-of : {A B : Set} {x : A} {y : B} → CoeOf y x → CoeL y x
cl-of {x = x} (cmk p e) = ckL p (trᶠ e (aux p x))
  where aux : {A B : Set} (p : A ≡ᶠ B) (x : A) → coeᶠ p x ≡ᶠ coeℓ p x
        aux reflᶠ x = reflᶠ

-- refl at a coerced point is a coercion of refl.
c-rfl : {A B : Set} {u : A} {v : B} → CoeOf v u → CoeOf (refl {x = v}) (refl {x = u})
c-rfl (cmk reflᶠ reflᶠ) = cmk reflᶠ reflᶠ

------------------------------------------------------------------------
-- Π-types over related domains.

ΠcongL : {lv : Level} {X Y : Set} (P : X ≡ᶠ Y) {F : X → Set lv} {G : Y → Set lv}
       → ((x : X) → F x ≡ᶠ G (coeᶠ P x)) → ((x : X) → F x) ≡ᶠ ((y : Y) → G y)
ΠcongL {X = X} reflᶠ {F} {G} h = apᶠ (λ T → (x : X) → T x) (funextᴺ {f = F} {g = G} h)

private
  coe-apΠL : {lv : Level} {X : Set} {F G : X → Set lv} (p : F ≡ᶠ G) (f : (x : X) → F x) (x : X)
           → coeℓ (apᶠ (λ T → (x : X) → T x) p) f x ≡ᶠ coeℓ (apᶠ (λ T → T x) p) (f x)
  coe-apΠL reflᶠ f x = reflᶠ

  app-Πcong : {lv : Level} {X Y : Set} (P : X ≡ᶠ Y) {F : X → Set lv} {G : Y → Set lv} (h : (x : X) → F x ≡ᶠ G (coeᶠ P x))
              (f : (x : X) → F x) (x : X) → CoeL (coeℓ (ΠcongL P {F} {G} h) f (coeᶠ P x)) (f x)
  app-Πcong {X = X} reflᶠ {F} {G} h f x = ckL (apᶠ (λ T → T x) (funextᴺ {f = F} {g = G} h)) (coe-apΠL (funextᴺ {f = F} {g = G} h) f x)

-- A coerced function at a coerced argument.
cl-app : {lv : Level} {X Y : Set} (P : X ≡ᶠ Y) {F : X → Set lv} {G : Y → Set lv} (h : (x : X) → F x ≡ᶠ G (coeᶠ P x))
         {f : (x : X) → F x} {g : (y : Y) → G y} → CoeL g f → (x : X) {y : Y} → coeᶠ P x ≡ᶠ y → CoeL (g y) (f x)
cl-app P {F} {G} h {f} {g} c x reflᶠ =
  cl-eq (apᶠ (λ g' → g' (coeᶠ P x)) (trᶠ (ceL c) (coeℓ-irr (cpL c) (ΠcongL P {F} {G} h) f))) (app-Πcong P h f x)

-- A function whose values are coercions is a coercion.
cl-λ : {lv : Level} {X Y : Set} (P : X ≡ᶠ Y) {F : X → Set lv} {G : Y → Set lv} (f : (x : X) → F x) (g : (y : Y) → G y)
     → ((x : X) → CoeL (g (coeᶠ P x)) (f x)) → CoeL g f
cl-λ {lv} {X = X} reflᶠ {F} {G} f g h = aux (funextᴺ {f = F} {g = G} (λ x → cpL (h x))) g h
  where
    aux : {G' : X → Set lv} → F ≡ᶠ G' → (g' : (x : X) → G' x) → ((x : X) → CoeL (g' x) (f x)) → CoeL g' f
    aux reflᶠ g' h' = ckL reflᶠ (funextᴺ (λ x → cl-same (h' x) (cl-refl (f x))))

------------------------------------------------------------------------
-- J at one based path.

private
  Jb0-fin : {lv : Level} {A : Set} {u : A} {C' C : (y : A) → u ≡ y → Set lv} → C' ≡ᶠ C
          → {c' : C' u refl} {c : C u refl} → CoeL c' c → (y : A) (p : u ≡ y) → CoeL (Jb0 u C' c' y p) (Jb0 u C c y p)
  Jb0-fin {u = u} {C = C} reflᶠ {c'} {c} hc y p = aux (cl-same hc (cl-refl c))
    where aux : c' ≡ᶠ c → CoeL (Jb0 u C c' y p) (Jb0 u C c y p)
          aux reflᶠ = cl-refl _

Jb0-rel : {lv : Level} {A' A : Set} {u' : A'} {u : A} → CoeOf u u'
        → {C' : (y : A') → u' ≡ y → Set lv} {C : (y : A) → u ≡ y → Set lv}
        → ((y' : A') (p' : u' ≡ y') (y : A) (p : u ≡ y) → CoeOf y y' → CoeOf p p' → C' y' p' ≡ᶠ C y p)
        → {c' : C' u' refl} {c : C u refl} → CoeL c' c
        → (y' : A') (p' : u' ≡ y') (y : A) (p : u ≡ y) → CoeOf y y' → CoeOf p p' → CoeL (Jb0 u' C' c' y' p') (Jb0 u C c y p)
Jb0-rel {u' = u'} (cmk reflᶠ reflᶠ) {C'} {C} hC hc y' p' .y' .p' (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ) =
  Jb0-fin (funextᴺ (λ y → funextᴺ (λ p → hC y p y p (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ)))) hc y' p'

------------------------------------------------------------------------
-- J over a tuple of based paths.

private
  -- Relations of tuples, split by the first position.
  kp : {a b : ℕᵉ} {Z : Thᵉ (suc a) (suc b) → SSet₁} → ((θ : Thᵉ a b) → Z (keep θ)) → ((θ : Thᵉ (suc a) b) → Z (skip θ))
     → (τ : Thᵉ (suc a) (suc b)) → Z τ
  kp h₁ h₂ (keep θ) = h₁ θ
  kp h₁ h₂ (skip θ) = h₂ θ

  sk : {b : ℕᵉ} {Z : Thᵉ zero (suc b) → SSet₁} → ((θ : Thᵉ zero b) → Z (skip θ)) → (τ : Thᵉ zero (suc b)) → Z τ
  sk h (skip θ) = h θ

  dn : {Z : Thᵉ zero zero → SSet₁} → Z done → (τ : Thᵉ zero zero) → Z τ
  dn h done = h

  -- tab and reflΠ at related base tuples.
  c-tab : {a b : ℕᵉ} {F' F : Thᵉ a b → Set} {x' : (τ : Thᵉ a b) → F' τ} {x : (τ : Thᵉ a b) → F τ}
        → ((τ : Thᵉ a b) → CoeOf (x τ) (x' τ))
        → (τ : Thᵉ a b) → CoeOf (ix {a} {b} {F} (tab x) τ) (ix {a} {b} {F'} (tab x') τ)
  c-tab {a} {b} {F'} {F} {x'} {x} hx τ =
    c-eq (ix-tab {a} {b} {F} x τ) (c-∘ (hx τ) (cmk reflᶠ (symᶠ (ix-tab {a} {b} {F'} x' τ))))

  c-reflΠ : {a b : ℕᵉ} {F' F : Thᵉ a b → Set} {x' : (τ : Thᵉ a b) → F' τ} {x : (τ : Thᵉ a b) → F τ}
          → ((τ : Thᵉ a b) → CoeOf (x τ) (x' τ))
          → (τ : Thᵉ a b) → CoeOf (ix {a} {b} {λ w → x w ≡ ix {a} {b} {F} (tab x) w} (reflΠ x) τ)
                                  (ix {a} {b} {λ w → x' w ≡ ix {a} {b} {F'} (tab x') w} (reflΠ x') τ)
  c-reflΠ {a} {b} {F'} {F} {x'} {x} hx τ =
    c-eq (reflΠ-ix x τ)
         (c-∘ (c-co _ refl) (c-∘ (c-rfl (hx τ)) (c-inv (c-eq (reflΠ-ix x' τ) (c-co _ refl)))))

JΠℓ-rel : (a b : ℕᵉ) {F' F : Thᵉ a b → Set} {x' : (τ : Thᵉ a b) → F' τ} {x : (τ : Thᵉ a b) → F τ}
          (hx : (τ : Thᵉ a b) → CoeOf (x τ) (x' τ)) {lv : Level}
          {C' : (Y : ΠTh a b F') → ΠTh a b (λ τ → x' τ ≡ ix {a} {b} {F'} Y τ) → Set lv}
          {C : (Y : ΠTh a b F) → ΠTh a b (λ τ → x τ ≡ ix {a} {b} {F} Y τ) → Set lv}
        → ((Y' : ΠTh a b F') (R' : ΠTh a b (λ τ → x' τ ≡ ix {a} {b} {F'} Y' τ))
           (Y : ΠTh a b F) (R : ΠTh a b (λ τ → x τ ≡ ix {a} {b} {F} Y τ))
           → ((τ : Thᵉ a b) → CoeOf (ix {a} {b} {F} Y τ) (ix {a} {b} {F'} Y' τ))
           → ((τ : Thᵉ a b) → CoeOf (ix {a} {b} {λ w → x w ≡ ix {a} {b} {F} Y w} R τ)
                                     (ix {a} {b} {λ w → x' w ≡ ix {a} {b} {F'} Y' w} R' τ))
           → C' Y' R' ≡ᶠ C Y R)
        → {c' : C' (tab x') (reflΠ x')} {c : C (tab x) (reflΠ x)} → CoeL c' c
        → (Y' : ΠTh a b F') (R' : ΠTh a b (λ τ → x' τ ≡ ix {a} {b} {F'} Y' τ))
          (Y : ΠTh a b F) (R : ΠTh a b (λ τ → x τ ≡ ix {a} {b} {F} Y τ))
        → ((τ : Thᵉ a b) → CoeOf (ix {a} {b} {F} Y τ) (ix {a} {b} {F'} Y' τ))
        → ((τ : Thᵉ a b) → CoeOf (ix {a} {b} {λ w → x w ≡ ix {a} {b} {F} Y w} R τ)
                                  (ix {a} {b} {λ w → x' w ≡ ix {a} {b} {F'} Y' w} R' τ))
        → CoeL (JΠℓ {a} {b} {F'} x' C' c' Y' R') (JΠℓ {a} {b} {F} x C c Y R)
JΠℓ-rel zero zero hx hC hc Y' R' Y R hY hR =
  Jb0-rel (hx done) (λ y' p' y p hy hp → hC y' p' y p (dn hy) (dn hp)) hc Y' R' Y R (hY done) (hR done)
JΠℓ-rel (suc a) zero hx hC hc Y' R' Y R hY hR = hc
JΠℓ-rel zero (suc b) hx hC hc Y' R' Y R hY hR =
  JΠℓ-rel zero b (λ θ → hx (skip θ)) (λ Y₁' R₁' Y₁ R₁ h₁ h₂ → hC Y₁' R₁' Y₁ R₁ (sk h₁) (sk h₂)) hc Y' R' Y R
          (λ θ → hY (skip θ)) (λ θ → hR (skip θ))
JΠℓ-rel (suc a) (suc b) {F'} {F} {x'} {x} hx {lv} {C'} {C} hC {c'} {c} hc (Y₁' , Y₂') (R₁' , R₂') (Y₁ , Y₂) (R₁ , R₂) hY hR =
  JΠℓ-rel a b (λ θ → hx (keep θ))
          {C' = λ Z' S' → C' (Z' , Y₂') (S' , R₂')} {C = λ Z S → C (Z , Y₂) (S , R₂)}
          (λ Z' S' Z S h₁ h₂ → hC (Z' , Y₂') (S' , R₂') (Z , Y₂) (S , R₂) (kp h₁ (λ θ → hY (skip θ))) (kp h₂ (λ θ → hR (skip θ))))
          (JΠℓ-rel (suc a) b (λ θ → hx (skip θ))
                   {C' = λ Z' S' → C' (tab xk' , Z') (reflΠ xk' , S')} {C = λ Z S → C (tab xk , Z) (reflΠ xk , S)}
                   (λ Z' S' Z S h₁ h₂ → hC (tab xk' , Z') (reflΠ xk' , S') (tab xk , Z) (reflΠ xk , S)
                                           (kp (c-tab {a} {b} (λ θ → hx (keep θ))) h₁)
                                           (kp (c-reflΠ {a} {b} (λ θ → hx (keep θ))) h₂))
                   hc Y₂' R₂' Y₂ R₂ (λ θ → hY (skip θ)) (λ θ → hR (skip θ)))
          Y₁' R₁' Y₁ R₁ (λ θ → hY (keep θ)) (λ θ → hR (keep θ))
  where
    xk' = λ θ → x' (keep θ)
    xk = λ θ → x (keep θ)

------------------------------------------------------------------------
-- JFY's J, along coercions.

JΠᶠ-rel : (a b : ℕᵉ) {F' F : Thᵉ a b → Set} {x' : (τ : Thᵉ a b) → F' τ} {x : (τ : Thᵉ a b) → F τ}
          (hx : (τ : Thᵉ a b) → CoeOf (x τ) (x' τ))
          (T' : ΠTh a b F' → Thᵉ a b → Set) (T : ΠTh a b F → Thᵉ a b → Set)
          (E' : (Y : ΠTh a b F') (τ : Thᵉ a b) → T' Y τ ≡ᶠ (x' τ ≡ ix {a} {b} {F'} Y τ))
          (E : (Y : ΠTh a b F) (τ : Thᵉ a b) → T Y τ ≡ᶠ (x τ ≡ ix {a} {b} {F} Y τ)) {lv : Level}
          {C' : (Y : ΠTh a b F') → ΠTh a b (T' Y) → Set lv} {C : (Y : ΠTh a b F) → ΠTh a b (T Y) → Set lv}
        → ((Y' : ΠTh a b F') (Q' : ΠTh a b (T' Y')) (Y : ΠTh a b F) (Q : ΠTh a b (T Y))
           → ((τ : Thᵉ a b) → CoeOf (ix {a} {b} {F} Y τ) (ix {a} {b} {F'} Y' τ))
           → ((τ : Thᵉ a b) → CoeOf (ix {a} {b} {T Y} Q τ) (ix {a} {b} {T' Y'} Q' τ))
           → C' Y' Q' ≡ᶠ C Y Q)
        → {c' : C' (tab x') (JFY.fromR x' T' E' (tab x') (reflΠ x'))} {c : C (tab x) (JFY.fromR x T E (tab x) (reflΠ x))}
        → CoeL c' c
        → (Y' : ΠTh a b F') (Q' : ΠTh a b (T' Y')) (Y : ΠTh a b F) (Q : ΠTh a b (T Y))
        → ((τ : Thᵉ a b) → CoeOf (ix {a} {b} {F} Y τ) (ix {a} {b} {F'} Y' τ))
        → ((τ : Thᵉ a b) → CoeOf (ix {a} {b} {T Y} Q τ) (ix {a} {b} {T' Y'} Q' τ))
        → CoeL (JFY.JΠᶠ x' T' E' C' c' Y' Q') (JFY.JΠᶠ x T E C c Y Q)
JΠᶠ-rel a b {F'} {F} {x'} {x} hx T' T E' E {lv} {C'} {C} hC {c'} {c} hc Y' Q' Y Q hY hQ =
  cl-∘ (cl-co _ _)
       (cl-∘ (JΠℓ-rel a b hx {C' = λ Z R → C' Z (JFY.fromR x' T' E' Z R)} {C = λ Z R → C Z (JFY.fromR x T E Z R)}
                      (λ Z' S' Z S h₁ h₂ → hC Z' (JFY.fromR x' T' E' Z' S') Z (JFY.fromR x T E Z S) h₁ (hFrom Z' S' Z S h₂))
                      hc Y' (JFY.toR x' T' E' Y' Q') Y (JFY.toR x T E Y Q) hY hTo)
             (cl-inv (cl-co _ _)))
  where
    hFrom : (Z' : ΠTh a b F') (S' : ΠTh a b (λ w → x' w ≡ ix {a} {b} {F'} Z' w))
            (Z : ΠTh a b F) (S : ΠTh a b (λ w → x w ≡ ix {a} {b} {F} Z w))
          → ((τ : Thᵉ a b) → CoeOf (ix {a} {b} {λ w → x w ≡ ix {a} {b} {F} Z w} S τ)
                                    (ix {a} {b} {λ w → x' w ≡ ix {a} {b} {F'} Z' w} S' τ))
          → (τ : Thᵉ a b) → CoeOf (ix {a} {b} {T Z} (JFY.fromR x T E Z S) τ) (ix {a} {b} {T' Z'} (JFY.fromR x' T' E' Z' S') τ)
    hFrom Z' S' Z S h τ =
      c-eq (ix-tab {a} {b} {T Z} (λ w → coeᶠ (symᶠ (E Z w)) (ix {a} {b} {λ w → x w ≡ ix {a} {b} {F} Z w} S w)) τ)
           (c-∘ (c-co (symᶠ (E Z τ)) _)
                (c-∘ (h τ)
                     (c-inv (c-eq (ix-tab {a} {b} {T' Z'} (λ w → coeᶠ (symᶠ (E' Z' w)) (ix {a} {b} {λ w → x' w ≡ ix {a} {b} {F'} Z' w} S' w)) τ)
                                  (c-co (symᶠ (E' Z' τ)) _)))))
    hTo : (τ : Thᵉ a b) → CoeOf (ix {a} {b} {λ w → x w ≡ ix {a} {b} {F} Y w} (JFY.toR x T E Y Q) τ)
                                (ix {a} {b} {λ w → x' w ≡ ix {a} {b} {F'} Y' w} (JFY.toR x' T' E' Y' Q') τ)
    hTo τ =
      c-eq (ix-tab {a} {b} {λ w → x w ≡ ix {a} {b} {F} Y w} (λ w → coeᶠ (E Y w) (ix {a} {b} {T Y} Q w)) τ)
           (c-∘ (c-co (E Y τ) _)
                (c-∘ (hQ τ)
                     (c-inv (c-eq (ix-tab {a} {b} {λ w → x' w ≡ ix {a} {b} {F'} Y' w} (λ w → coeᶠ (E' Y' w) (ix {a} {b} {T' Y'} Q' w)) τ)
                                  (c-co (E' Y' τ) _)))))

------------------------------------------------------------------------
-- Tuples, pairs and identity types along coercions.

-- Products of related tuples.
private
  c-× : {A A' B B' : Set} {u : A} {u' : A'} {v : B} {v' : B'} → CoeOf u' u → CoeOf v' v
      → CoeOf {A × B} {A' × B'} (u' , v') (u , v)
  c-× (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ) = cmk reflᶠ reflᶠ

-- A tuple whose components are coercions is a coercion.
c-tup : (a b : ℕᵉ) {F' F : Thᵉ a b → Set} (Y' : ΠTh a b F') (Y : ΠTh a b F)
      → ((τ : Thᵉ a b) → CoeOf (ix {a} {b} {F} Y τ) (ix {a} {b} {F'} Y' τ)) → CoeOf Y Y'
c-tup zero    zero    Y' Y h = h done
c-tup (suc a) zero    Y' Y h = cmk reflᶠ reflᶠ
c-tup zero    (suc b) Y' Y h = c-tup zero b Y' Y (λ θ → h (skip θ))
c-tup (suc a) (suc b) (Y₁' , Y₂') (Y₁ , Y₂) h =
  c-× (c-tup a b Y₁' Y₁ (λ θ → h (keep θ))) (c-tup (suc a) b Y₂' Y₂ (λ θ → h (skip θ)))

-- Two tuples whose components are coercions of the same points agree.
tup-same : (a b : ℕᵉ) {F : Thᵉ a b → Set} {W : Thᵉ a b → Set} (w : (τ : Thᵉ a b) → W τ) (Y₁ Y₂ : ΠTh a b F)
         → ((τ : Thᵉ a b) → CoeOf (ix {a} {b} {F} Y₁ τ) (w τ)) → ((τ : Thᵉ a b) → CoeOf (ix {a} {b} {F} Y₂ τ) (w τ))
         → Y₁ ≡ᶠ Y₂
tup-same a b {F} w Y₁ Y₂ h₁ h₂ =
  trᶠ (symᶠ (tab-ix {a} {b} {F} Y₁)) (trᶠ (tab-cong {a} {b} {F} _ _ (λ τ → c-same (h₁ τ) (h₂ τ))) (tab-ix {a} {b} {F} Y₂))

-- Tuple types of pointwise equal families.
private
  ×≡ : {A A' B B' : Set} → A ≡ᶠ A' → B ≡ᶠ B' → (A × B) ≡ᶠ (A' × B')
  ×≡ reflᶠ reflᶠ = reflᶠ

  coe-× : {A A' B B' : Set} (p : A ≡ᶠ A') (q : B ≡ᶠ B') (u : A) (v : B) → coeᶠ (×≡ p q) (u , v) ≡ᶠ (coeᶠ p u , coeᶠ q v)
  coe-× reflᶠ reflᶠ u v = reflᶠ

ΠTh-≡ : (a b : ℕᵉ) {F G : Thᵉ a b → Set} → ((τ : Thᵉ a b) → F τ ≡ᶠ G τ) → ΠTh a b F ≡ᶠ ΠTh a b G
ΠTh-≡ zero    zero    e = e done
ΠTh-≡ (suc a) zero    e = reflᶠ
ΠTh-≡ zero    (suc b) e = ΠTh-≡ zero b (λ θ → e (skip θ))
ΠTh-≡ (suc a) (suc b) e = ×≡ (ΠTh-≡ a b (λ θ → e (keep θ))) (ΠTh-≡ (suc a) b (λ θ → e (skip θ)))

-- The components of a tuple coerced along ΠTh-≡ are coercions.
c-ix : (a b : ℕᵉ) {F G : Thᵉ a b → Set} (e : (τ : Thᵉ a b) → F τ ≡ᶠ G τ) (Y : ΠTh a b F) (τ : Thᵉ a b)
     → CoeOf (ix {a} {b} {G} (coeᶠ (ΠTh-≡ a b e) Y) τ) (ix {a} {b} {F} Y τ)
c-ix zero    zero    e Y done     = c-co (e done) Y
c-ix (suc a) zero    e Y ()
c-ix zero    (suc b) e Y (skip θ) = c-ix zero b (λ θ' → e (skip θ')) Y θ
c-ix (suc a) (suc b) {F} {G} e (Y₁ , Y₂) (keep θ) =
  c-eq (apᶠ (λ Z → ix {suc a} {suc b} {G} Z (keep θ))
            (coe-× (ΠTh-≡ a b (λ θ' → e (keep θ'))) (ΠTh-≡ (suc a) b (λ θ' → e (skip θ'))) Y₁ Y₂))
       (c-ix a b (λ θ' → e (keep θ')) Y₁ θ)
c-ix (suc a) (suc b) {F} {G} e (Y₁ , Y₂) (skip θ) =
  c-eq (apᶠ (λ Z → ix {suc a} {suc b} {G} Z (skip θ))
            (coe-× (ΠTh-≡ a b (λ θ' → e (keep θ'))) (ΠTh-≡ (suc a) b (λ θ' → e (skip θ'))) Y₁ Y₂))
       (c-ix (suc a) b (λ θ' → e (skip θ')) Y₂ θ)

-- Pairs over a path of indices, with coerced components.
c-pairD : {S : Set} {D₁ : S → Set} {D₂ : (s : S) → D₁ s → Set} {s s' : S} (p : s ≡ᶠ s')
          {u : D₁ s} {u' : D₁ s'} {v : D₂ s u} {v' : D₂ s' u'} → CoeOf u' u → CoeOf v' v
        → CoeOf {Σ (D₁ s) (D₂ s)} {Σ (D₁ s') (D₂ s')} (u' , v') (u , v)
c-pairD reflᶠ (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ) = cmk reflᶠ reflᶠ

-- A pair path from a path of first components and a coerced second.
pair≡ : {U : Set} {V : U → Set} {u u' : U} (p : u ≡ᶠ u') {v : V u} {v' : V u'} → CoeOf v' v
      → _≡ᶠ_ {A = Σ U V} (u , v) (u' , v')
pair≡ reflᶠ (cmk reflᶠ reflᶠ) = reflᶠ

-- A family of two arguments at related arguments.
Capp : {lv : Level} {S : Set} {D : S → Set} (C : (q : S) → D q → Set lv) {q₁ q₂ : S} → q₁ ≡ᶠ q₂
     → {r₁ : D q₁} {r₂ : D q₂} → CoeOf r₂ r₁ → C q₁ r₁ ≡ᶠ C q₂ r₂
Capp C reflᶠ (cmk reflᶠ reflᶠ) = reflᶠ

-- Identity types at coerced end points.
Id≡ : {X Y : Set} {u' v' : X} {u v : Y} → CoeOf u u' → CoeOf v v' → (u' ≡ v') ≡ᶠ (u ≡ v)
Id≡ (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ) = reflᶠ
