{-# OPTIONS --two-level --without-K --lossy-unification --termination-depth=2 #-}

------------------------------------------------------------------------
-- Families of translated cells over all worlds are determined by their
-- values at the canonical points, and these values are the cells of the next
-- level.
--
-- The worlds and lifts that are lost by restricting form singletons, which
-- are contracted one letter at a time.
--
-- At a level L (Translation.Tower), for every point P₀ = (γ₁ , a₁) of Ξ,
--
--   restrict P₀ : ⟦ Πo (𝒞T (ΠW m B) [ θ , fC m B vz ]) ⟧ P₀ ≃ ⟦ K' ⟧ P₀.
--
-- The left side is the type of families, over the base worlds y : Ob, of
-- points of ⟦ 𝒞T (ΠW m B) ⟧ at ⟦ θ ⟧ (P₀ , y) and at a₁, coerced along nθ.
-- The forward map is evaluation, through the clauses of 𝒞T for Π-types, at
-- the components of the canonical substitution ⟦ κ ⟧.
--
--   * GenStep: one step layer, purely semantic.  At a family of translated
--     points over the worlds (z , k) of the old first object, the layer Π x
--     ô h ĥ is reindexed (ô, h by their outer equations), reordered, and the
--     old world k with the new letter's lift ĥ is contracted as a singleton
--     at h ⊙ k' (Π-contr-at at the chosen point); the result is the next
--     family, at (x , h , z , k').
--   * GenBase: the base layer: the base world y becomes z, the first world
--     â becomes k, and (b̂ , f̂), (ĉ , ĝ) are contracted at the composites.
--   * ΠWmap: pointwise equivalences under the binders of a word.
--   * AtLevel L: the facts about κ at a point (ey, eR, ef, ew, from ylκ, fκ,
--     wκ in Translation.CanonicalSubstitution), the instances LocalStep and
--     LocalBase (eST: the chosen points are ⟦ κ (suc n) ⟧'s components, by K
--     through ≅ᶠ), and stage, by recursion on the word, with the cell as a
--     term c of ΠW n X over Ξ, read at the canonical points (fC) and applied
--     to the word (uC).  At n = m and c = vz, uC is Next.u, so the codomain
--     is K' on the nose.
------------------------------------------------------------------------

module Cayley.Correctness.Evaluation.Restriction where

open import Agda.Primitive
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
open import Cayley.Correctness.Syntax.Base
open Syntax
open import Cayley.Foundations.Prelude using (_≃_ ; _●_ ; isEquiv ; qinv→isEquiv ; isContr ; singl-contr ; inv ; inv-η ; funext ; _∙_ ; sym ; ap ; apd ; tr ; ∙-invˡ)
open import Cayley.Foundations.Equivalences using (Σ-fib ; Π-fib ; Π-base)
open import Cayley.Correctness.Syntax.Conversions
open import Cayley.Correctness.Translation.Translation
open import Cayley.Correctness.Translation.Words
import Cayley.Correctness.Translation.CanonicalSubstitution as SC
open import Cayley.Correctness.Translation.Tower using (Lvl ; module Lvl ; module Next)
open import Cayley.Correctness.Translation.Application using (appL)
open import Cayley.Correctness.Translation.Kernel using (SPairoG)
import Cayley.Correctness.Translation.Generic
open import Cayley.Correctness.Evaluation.Generic using (_≅ᶠ_ ; hᶠ ; coe≅ᶠ ; ≡→≅ᶠ ; ≅ᶠ-sym ; ≅ᶠ-tr)

------------------------------------------------------------------------
-- Generic lemmas.

coeᶠ-isEquiv : {X Y : Set} (P : X ≡ᶠ Y) → isEquiv (coeᶠ P)
coeᶠ-isEquiv reflᶠ = qinv→isEquiv (λ y → y) (λ _ → refl) (λ _ → refl)

≡ᶠ→≃ : {X Y : Set} → X ≡ᶠ Y → X ≃ Y
≡ᶠ→≃ P = coeᶠ P , coeᶠ-isEquiv P

≡ᶠ→≡ : {A : Set} {x y : A} → x ≡ᶠ y → x ≡ y
≡ᶠ→≡ reflᶠ = refl

contr-≃ : {A B : Set} → A ≃ B → isContr B → isContr A
contr-≃ e (b , h) = inv e b , λ a → ap (inv e) (h (fst e a)) ∙ inv-η e a

-- A Π over a contractible type is its value at any point.
Π-contr-at : {C : Set} {D : C → Set} → isContr C → (c : C) → ((c' : C) → D c') ≃ D c
Π-contr-at {C} {D} (c₀ , h) c =
  (λ φ → φ c) , qinv→isEquiv from (λ φ → funext (λ c' → apd φ (k c'))) (λ d → ap (λ q → tr D q d) (∙-invˡ (h c)))
  where
    k : (c' : C) → c ≡ c'
    k c' = sym (h c) ∙ h c'
    from : D c → (c' : C) → D c'
    from d c' = tr D (k c') d

-- The same, curried.
contr₂ : {U : Set} {V : U → Set} {D : (u : U) → V u → Set} → isContr (Σ U V) → (u : U) (v : V u)
       → ((u' : U) (v' : V u') → D u' v') ≃ D u v
contr₂ {U} {V} {D} h u v =
  ((λ f i → f (fst i) (snd i)) , qinv→isEquiv (λ g a b → g (a , b)) (λ _ → refl) (λ _ → refl))
  ● Π-contr-at {D = λ i → D (fst i) (snd i)} h (u , v)

-- Exchanging two independent binders.
Π-swap : {A B : Set} {C : A → B → Set} → ((a : A) (b : B) → C a b) ≃ ((b : B) (a : A) → C a b)
Π-swap = (λ k b a → k a b) , qinv→isEquiv (λ k a b → k b a) (λ _ → refl) (λ _ → refl)

------------------------------------------------------------------------
-- The step layer, generically: a new object x with a letter h into the
-- old first object, whose translated world and lift are read off the
-- canonical point; the old first object's world k with the letter's lift
-- ĥ form a singleton at h ⊙ k', and are contracted at the next point.

module GenStep {Ob : Set} (H : Ob → Ob → Set) (m : (a b c : Ob) → H b c → H a b → H a c) {F : Ob}
               (Yκ : (z : Ob) → H z F → Ob) (ey : (z : Ob) (k : H z F) → Yκ z k ≡ᶠ z)
               (Fκ : (z : Ob) → H z F → Ob) (ef : (z : Ob) (k : H z F) → Fκ z k ≡ᶠ F)
               (Ĥ : (z : Ob) (k : H z F) (x : Ob) → H (Yκ z k) x → H x (Fκ z k) → Set)
               (S : (z : Ob) (k : H z F) (x : Ob) (ô : H (Yκ z k) x) (h : H x (Fκ z k)) → Ĥ z k x ô h → Set) where

  cô : (z : Ob) (k : H z F) (x : Ob) → H z x → H (Yκ z k) x
  cô z k x = coeᶠ (apᶠ (λ Y → H Y x) (symᶠ (ey z k)))

  ch : (z : Ob) (k : H z F) (x : Ob) → H x F → H x (Fκ z k)
  ch z k x = coeᶠ (apᶠ (H x) (symᶠ (ef z k)))

  -- Moving the old world inward, past the new object and letter.
  perm : {Ψ : (z : Ob) (k : H z F) (x : Ob) (h₀ : H x F) (k' : H z x) → Set}
       → ((z : Ob) (k : H z F) (x : Ob) (h₀ : H x F) (k' : H z x) → Ψ z k x h₀ k')
         ≃ ((x : Ob) (h₀ : H x F) (z : Ob) (k' : H z x) (k : H z F) → Ψ z k x h₀ k')
  perm = (λ φ x h₀ z k' k → φ z k x h₀ k')
       , qinv→isEquiv (λ ψ z k x h₀ k' → ψ x h₀ z k' k) (λ _ → refl) (λ _ → refl)

  module _ (eĤ : (z : Ob) (k : H z F) (x : Ob) (h₀ : H x F) (k' : H z x)
                 → Ĥ z k x (cô z k x k') (ch z k x h₀) ≡ᶠ (m z x F h₀ k' ≡ k))
           (k₀ : (x : Ob) (h₀ : H x F) (z : Ob) (k' : H z x) → H z F)
           (p₀ : (x : Ob) (h₀ : H x F) (z : Ob) (k' : H z x) → m z x F h₀ k' ≡ k₀ x h₀ z k') where

    ĥ₀ : (x : Ob) (h₀ : H x F) (z : Ob) (k' : H z x)
       → Ĥ z (k₀ x h₀ z k') x (cô z (k₀ x h₀ z k') x k') (ch z (k₀ x h₀ z k') x h₀)
    ĥ₀ x h₀ z k' = coeᶠ (symᶠ (eĤ z (k₀ x h₀ z k') x h₀ k')) (p₀ x h₀ z k')

    cH : (x : Ob) (h₀ : H x F) (z : Ob) (k' : H z x) → isContr (Σ (H z F) (λ k → Ĥ z k x (cô z k x k') (ch z k x h₀)))
    cH x h₀ z k' = contr-≃ (Σ-fib (λ k → ≡ᶠ→≃ (eĤ z k x h₀ k'))) (singl-contr (m z x F h₀ k'))

    module _ (T : (x : Ob) (h₀ : H x F) (z : Ob) (k' : H z x) → Set)
             (eST : (x : Ob) (h₀ : H x F) (z : Ob) (k' : H z x)
                  → S z (k₀ x h₀ z k') x (cô z (k₀ x h₀ z k') x k') (ch z (k₀ x h₀ z k') x h₀) (ĥ₀ x h₀ z k')
                    ≡ᶠ T x h₀ z k') where

      res : ((z : Ob) (k : H z F) (x : Ob) (ô : H (Yκ z k) x) (h : H x (Fκ z k)) (ĥ : Ĥ z k x ô h) → S z k x ô h ĥ)
            ≃ ((x : Ob) (h₀ : H x F) (z : Ob) (k' : H z x) → T x h₀ z k')
      res = Π-fib (λ z → Π-fib (λ k → Π-fib (λ x → Π-swap)))
          ● Π-fib (λ z → Π-fib (λ k → Π-fib (λ x → Π-base (≡ᶠ→≃ (apᶠ (H x) (symᶠ (ef z k)))) _)))
          ● Π-fib (λ z → Π-fib (λ k → Π-fib (λ x → Π-fib (λ h₀ →
              Π-base (≡ᶠ→≃ (apᶠ (λ Y → H Y x) (symᶠ (ey z k)))) _))))
          ● perm
          ● Π-fib (λ x → Π-fib (λ h₀ → Π-fib (λ z → Π-fib (λ k' →
              contr₂ (cH x h₀ z k') (k₀ x h₀ z k') (ĥ₀ x h₀ z k')))))
          ● Π-fib (λ x → Π-fib (λ h₀ → Π-fib (λ z → Π-fib (λ k' → ≡ᶠ→≃ (eST x h₀ z k')))))

------------------------------------------------------------------------
-- The base layer, generically: the word of composition a b c g f, whose
-- base world y becomes the new object z and whose first world â becomes
-- the new world k; the worlds of b and c with the lifts of f and g are
-- singletons, contracted at the composites.

module GenBase {Ob : Set} (H : Ob → Ob → Set) (m : (a b c : Ob) → H b c → H a b → H a c)
               (Yb : Ob → Ob) (eyb : (y : Ob) → Yb y ≡ᶠ y)
               (S : (y a : Ob) (â : H (Yb y) a) (b : Ob) (b̂ : H (Yb y) b) (c : Ob) (ĉ : H (Yb y) c) (g : H b c)
                    (ĝ : m (Yb y) b c g b̂ ≡ ĉ) (f : H a b) (f̂ : m (Yb y) a b f â ≡ b̂) → Set) where

  cw : (y : Ob) {o : Ob} → H y o → H (Yb y) o
  cw y {o} = coeᶠ (apᶠ (λ Y → H Y o) (symᶠ (eyb y)))

  -- The shape of a lift, read at reindexed worlds.
  shape : {Y₀ y₀ : Ob} (e : Y₀ ≡ᶠ y₀) {a b : Ob} (f : H a b) (â : H y₀ a) (b̂ : H y₀ b)
        → (m Y₀ a b f (coeᶠ (apᶠ (λ Y → H Y a) (symᶠ e)) â) ≡ coeᶠ (apᶠ (λ Y → H Y b) (symᶠ e)) b̂) ≡ᶠ (m y₀ a b f â ≡ b̂)
  shape reflᶠ f â b̂ = reflᶠ

  F̂' : (y a : Ob) (â : H y a) (b : Ob) (b̂ : H y b) (f : H a b) → Set
  F̂' y a â b b̂ f = m (Yb y) a b f (cw y â) ≡ cw y b̂

  Ĝ' : (y b : Ob) (b̂ : H y b) (c : Ob) (ĉ : H y c) (g : H b c) → Set
  Ĝ' y b b̂ c ĉ g = m (Yb y) b c g (cw y b̂) ≡ cw y ĉ

  -- The reordering: the word first, then the base world and the
  -- first world, then each singleton next to its lift.
  permB : {Ψ : (y a : Ob) (â : H y a) (b : Ob) (b̂ : H y b) (c : Ob) (ĉ : H y c) (g : H b c) (ĝ : Ĝ' y b b̂ c ĉ g)
               (f : H a b) (f̂ : F̂' y a â b b̂ f) → Set}
        → ((y a : Ob) (â : H y a) (b : Ob) (b̂ : H y b) (c : Ob) (ĉ : H y c) (g : H b c) (ĝ : Ĝ' y b b̂ c ĉ g)
           (f : H a b) (f̂ : F̂' y a â b b̂ f) → Ψ y a â b b̂ c ĉ g ĝ f f̂)
          ≃ ((a b c : Ob) (g : H b c) (f : H a b) (y : Ob) (â : H y a) (b̂ : H y b) (f̂ : F̂' y a â b b̂ f)
             (ĉ : H y c) (ĝ : Ĝ' y b b̂ c ĉ g) → Ψ y a â b b̂ c ĉ g ĝ f f̂)
  permB = (λ φ a b c g f y â b̂ f̂ ĉ ĝ → φ y a â b b̂ c ĉ g ĝ f f̂)
        , qinv→isEquiv (λ ψ y a â b b̂ c ĉ g ĝ f f̂ → ψ a b c g f y â b̂ f̂ ĉ ĝ) (λ _ → refl) (λ _ → refl)

  -- The chosen points: the composites, with the lifts at refl.
  f̂₀ : (y a : Ob) (â : H y a) (b : Ob) (f : H a b) → F̂' y a â b (m y a b f â) f
  f̂₀ y a â b f = coeᶠ (symᶠ (shape (eyb y) f â (m y a b f â))) refl

  ĝ₀ : (y b : Ob) (b̂ : H y b) (c : Ob) (g : H b c) → Ĝ' y b b̂ c (m y b c g b̂) g
  ĝ₀ y b b̂ c g = coeᶠ (symᶠ (shape (eyb y) g b̂ (m y b c g b̂))) refl

  cF : (y a : Ob) (â : H y a) (b : Ob) (f : H a b) → isContr (Σ (H y b) (λ b̂ → F̂' y a â b b̂ f))
  cF y a â b f = contr-≃ (Σ-fib (λ b̂ → ≡ᶠ→≃ (shape (eyb y) f â b̂))) (singl-contr (m y a b f â))

  cG : (y b : Ob) (b̂ : H y b) (c : Ob) (g : H b c) → isContr (Σ (H y c) (λ ĉ → Ĝ' y b b̂ c ĉ g))
  cG y b b̂ c g = contr-≃ (Σ-fib (λ ĉ → ≡ᶠ→≃ (shape (eyb y) g b̂ ĉ))) (singl-contr (m y b c g b̂))

  module _ (T : (a b c : Ob) (g : H b c) (f : H a b) (z : Ob) (k : H z a) → Set)
           (eST : (a b c : Ob) (g : H b c) (f : H a b) (z : Ob) (k : H z a)
                → S z a (cw z k) b (cw z (m z a b f k)) c (cw z (m z b c g (m z a b f k))) g
                    (ĝ₀ z b (m z a b f k) c g) f (f̂₀ z a k b f)
                  ≡ᶠ T a b c g f z k) where

    res : ((y a : Ob) (â : H (Yb y) a) (b : Ob) (b̂ : H (Yb y) b) (c : Ob) (ĉ : H (Yb y) c) (g : H b c)
           (ĝ : m (Yb y) b c g b̂ ≡ ĉ) (f : H a b) (f̂ : m (Yb y) a b f â ≡ b̂) → S y a â b b̂ c ĉ g ĝ f f̂)
          ≃ ((a b c : Ob) (g : H b c) (f : H a b) (z : Ob) (k : H z a) → T a b c g f z k)
    res = Π-fib (λ y → Π-fib (λ a → Π-base (≡ᶠ→≃ (apᶠ (λ Y → H Y a) (symᶠ (eyb y)))) _))
        ● Π-fib (λ y → Π-fib (λ a → Π-fib (λ â → Π-fib (λ b → Π-base (≡ᶠ→≃ (apᶠ (λ Y → H Y b) (symᶠ (eyb y)))) _))))
        ● Π-fib (λ y → Π-fib (λ a → Π-fib (λ â → Π-fib (λ b → Π-fib (λ b̂ → Π-fib (λ c →
            Π-base (≡ᶠ→≃ (apᶠ (λ Y → H Y c) (symᶠ (eyb y)))) _))))))
        ● permB
        ● Π-fib (λ a → Π-fib (λ b → Π-fib (λ c → Π-fib (λ g → Π-fib (λ f → Π-fib (λ y → Π-fib (λ â →
            contr₂ (cF y a â b f) (m y a b f â) (f̂₀ y a â b f))))))))
        ● Π-fib (λ a → Π-fib (λ b → Π-fib (λ c → Π-fib (λ g → Π-fib (λ f → Π-fib (λ y → Π-fib (λ â →
            contr₂ (cG y b (m y a b f â) c g) (m y b c g (m y a b f â)) (ĝ₀ y b (m y a b f â) c g))))))))
        ● Π-fib (λ a → Π-fib (λ b → Π-fib (λ c → Π-fib (λ g → Π-fib (λ f → Π-fib (λ z → Π-fib (λ k →
            ≡ᶠ→≃ (eST a b c g f z k))))))))

------------------------------------------------------------------------
-- Outer equations from interpreted syntax.

apˢᶠ : {A : SSet} {B : Set} (f : A → B) {x y : A} → x ≡ˢ y → f x ≡ᶠ f y
apˢᶠ f reflˢ = reflᶠ

hapd : {X : Set} {B : X → Set} {f g : (x : X) → B x} → f ≡ᶠ g → (x : X) → f x ≡ᶠ g x
hapd reflᶠ x = reflᶠ

pairᶠ : {A : Set} {B : A → Set} {x x' : A} {y : B x} {y' : B x'} → x ≡ᶠ x' → y ≅ᶠ y'
      → _≡ᶠ_ {A = Σ A B} (x , y) (x' , y')
pairᶠ reflᶠ (hᶠ reflᶠ reflᶠ) = reflᶠ

-- Path types with heterogeneously equal ends.
pathShape : {A₁ A₂ : Set} {s₁ t₁ : A₁} {s₂ t₂ : A₂} → s₁ ≅ᶠ s₂ → t₁ ≅ᶠ t₂ → (s₁ ≡ t₁) ≡ᶠ (s₂ ≡ t₂)
pathShape (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) = reflᶠ

module Sem {Ob : Set} (H : Ob → Ob → Set) (m : (a b c : Ob) → H b c → H a b → H a c) where

  open Interp H m

  -- A convertibility, at a point.
  ≅sem : {Γ' : Con} {A B : Ty Γ'} {s : Tm Γ' A} {t : Tm Γ' B} → s ≅ t → (γ : ⟦ Γ' ⟧C) → ⟦ s ⟧t γ ≅ᶠ ⟦ t ⟧t γ
  ≅sem {s = s} (e ,≅ p) γ = ≅ᶠ-tr (≅ᶠ-sym (coe≅ᶠ (hap ⟦ e ⟧≈ γ) (⟦ s ⟧t γ))) (≡→≅ᶠ (hapd ⟦ p ⟧≈t γ))

  -- A transport of hom terms along object equations.
  substhᶠ : {Γ' : Con} {a a' b b' : Obj Γ'} (p : a ≡ˢ a') (q : b ≡ˢ b') (t : Tm Γ' (hom a b)) (γ : ⟦ Γ' ⟧C)
          → ⟦ substh p q t ⟧t γ ≅ᶠ ⟦ t ⟧t γ
  substhᶠ reflˢ reflˢ t γ = hᶠ reflᶠ reflᶠ

  coeᵗ : {Γ' : Con} {A B : Ty Γ'} (e : A ≈ B) (t : Tm Γ' A) (γ : ⟦ Γ' ⟧C) → ⟦ coe e t ⟧t γ ≅ᶠ ⟦ t ⟧t γ
  coeᵗ e t γ = coe≅ᶠ (hap ⟦ e ⟧≈ γ) (⟦ t ⟧t γ)

  -- A coercion's value is its source's, with the coercion read off the
  -- term's definition by unification.
  coeK : {Γ' : Con} {A B : Ty Γ'} (u : Tm Γ' B) {e : A ≈ B} {t : Tm Γ' A} → u ≡ˢ coe e t
       → (γ : ⟦ Γ' ⟧C) → ⟦ u ⟧t γ ≅ᶠ ⟦ t ⟧t γ
  coeK .(coe e t) {e} {t} reflˢ γ = coeᵗ e t γ

  -- The world of a translated object, as given.
  SPairᶠ : {X' Y' : Con} (y : Obj X') (ρ' : Sub Y' X') (o : Obj Y') {y'' : Obj Y'} (yl' : y [ ρ' ]o ≡ˢ y'')
           (w : Tm Y' (hom y'' o)) (γ : ⟦ Y' ⟧C) → snd (⟦ SPairoG y ρ' o yl' w ⟧S γ) ≅ᶠ ⟦ w ⟧t γ
  SPairᶠ y ρ' o yl' w γ =
    ≅ᶠ-tr (coeᵗ (sym≈ (hom[] {a = oso y} {b = oz} {σ = ρ' ,o o})) (substh (symˢ yl') reflˢ w) γ) (substhᶠ (symˢ yl') reflˢ w γ)

  vhᶠ : {Γ' : Con} {a b : Obj Γ'} (γ : ⟦ Γ' ▷ hom a b ⟧C) → ⟦ Check.vh {a = a} {b} ⟧t γ ≅ᶠ snd γ
  vhᶠ γ = coeᵗ hom[] vz γ

  wkhᶠ : {Γ' Δ : Con} {a b : Obj Γ'} (t : Tm Γ' (hom a b)) (σ : Sub Δ Γ') (γ : ⟦ Δ ⟧C)
       → ⟦ Check.wkh t σ ⟧t γ ≅ᶠ ⟦ t ⟧t (⟦ σ ⟧S γ)
  wkhᶠ t σ γ = coeᵗ hom[] (t [ σ ]t) γ

  vhomᶠ : {Γ' X' : Con} {a b : Obj Γ'} (p : Sub X' Γ') (γ : ⟦ X' ▷ hom a b [ p ]T ⟧C)
        → ⟦ Cayley.Correctness.Translation.Generic.vhom {a = a} {b} p ⟧t γ ≅ᶠ snd γ
  vhomᶠ p γ = coeᵗ (tr≈ ([]≈ hom[]) hom[]) vz γ

  -- Composites with heterogeneously equal arguments.
  mCong : {Y Y' x R R' : Ob} → Y ≡ᶠ Y' → R ≡ᶠ R' → {s : H x R} {s' : H x R'} {t : H Y x} {t' : H Y' x}
        → s ≅ᶠ s' → t ≅ᶠ t' → m Y x R s t ≅ᶠ m Y' x R' s' t'
  mCong reflᶠ reflᶠ (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) = hᶠ reflᶠ reflᶠ

  -- Pointwise equivalences under the binders of a word.
  ΠWmap : {Ξ₀ : Con} (n : ℕᵉ) (D₁ D₂ : Ty (Ξ₀ ▷W n)) → ((R : ⟦ Ξ₀ ▷W n ⟧C) → ⟦ D₁ ⟧T R ≃ ⟦ D₂ ⟧T R)
        → (P : ⟦ Ξ₀ ⟧C) → ⟦ ΠW n D₁ ⟧T P ≃ ⟦ ΠW n D₂ ⟧T P
  ΠWmap zero D₁ D₂ e P =
    Π-fib (λ a → Π-fib (λ b → Π-fib (λ c → Π-fib (λ g → Π-fib (λ f → e _)))))
  ΠWmap (suc n) D₁ D₂ e P =
    ΠWmap n (Πo (Π (hom oz (oso (fstW n))) D₁)) (Πo (Π (hom oz (oso (fstW n))) D₂))
          (λ R → Π-fib (λ x → Π-fib (λ h → e ((R , x) , h)))) P

  -- A function out of a coerced Π-type, applied.
  appCoe : {Z Γ' : Con} (n : ℕᵉ) (X : Ty (Γ' ▷W n ▷o ▷ hom oz (oso (fstW n))))
           {f₁ f₂ : ⟦ Z ⟧C → ⟦ Γ' ▷W n ⟧C} (Q : f₁ ≡ᶠ f₂) (γ : ⟦ Z ⟧C)
           (G : ⟦ Πo (Π (hom oz (oso (fstW n))) X) ⟧T (f₁ γ)) (x : Ob)
           {h₁ : H x (⟦ fstW n ⟧o (f₁ γ))} {h₂ : H x (⟦ fstW n ⟧o (f₂ γ))} → h₁ ≅ᶠ h₂
         → coeᶠ (hap (trᶠ (apᶠ (λ f γ' → ⟦ Πo (Π (hom oz (oso (fstW n))) X) ⟧T (f γ')) Q) reflᶠ) γ) G x h₂ ≅ᶠ G x h₁
  appCoe n X reflᶠ γ G x (hᶠ reflᶠ reflᶠ) = hᶠ reflᶠ reflᶠ

  -- A coerced function out of the base word, applied: its letters' types
  -- do not depend on the point.
  appCoe0 : {Z Γ' : Con} (X : Ty (Γ' ▷W zero)) {f₁ f₂ : ⟦ Z ⟧C → ⟦ Γ' ⟧C} (Q : f₁ ≡ᶠ f₂) (γ : ⟦ Z ⟧C)
            (G : ⟦ ΠW zero X ⟧T (f₁ γ)) (a b c : Ob) (g : H b c) (f : H a b)
          → coeᶠ (hap (trᶠ (apᶠ (λ F γ' → ⟦ ΠW zero X ⟧T (F γ')) Q) reflᶠ) γ) G a b c g f ≅ᶠ G a b c g f
  appCoe0 X reflᶠ γ G a b c g f = hᶠ reflᶠ reflᶠ

  reflCong : {A B : Set} {a : A} {b : B} → a ≅ᶠ b → refl {x = a} ≅ᶠ refl {x = b}
  reflCong (hᶠ reflᶠ reflᶠ) = hᶠ reflᶠ reflᶠ

  ----------------------------------------------------------------------
  -- At a level.

  module AtLevel (L : Lvl) where

    open Lvl L using (Γ ; B ; θ ; yl ; nθ) renaming (m to mL)
    open Next L using (Ξ ; K')

    κn : (n : ℕᵉ) → Sub (Ξ ▷W suc n) (𝒞C (Γ ▷W n))
    κn n = SC.Canon.κ θ yl n

    -- A cell of type ΠW n X, read at the canonical points (fC) and applied
    -- to the word (uC); at n = m and the level's own cell, uC is Next.u.
    fC : (n : ℕᵉ) (X : Ty (Γ ▷W n)) → Tm Ξ (ΠW n X [ wk ]T) → Tm (Ξ ▷o) (ΠW n X [ 𝒞p Γ ]T [ θ ]T)
    fC n X c = coe ([]sq (sym≈s nθ)) (c [ wko ]t)

    uC : (n : ℕᵉ) (X : Ty (Γ ▷W n)) → Tm Ξ (ΠW n X [ wk ]T) → Tm (Ξ ▷W suc n) (X [ 𝒞p (Γ ▷W n) ]T [ κn n ]T)
    uC n X c = coe ([]sq (sym≈s (SC.NatK.natκ θ yl wk nθ n))) (appL n wk c [ wko ∘ wk ]t)

    Dom : (n : ℕᵉ) (X : Ty (Γ ▷W n)) → Tm Ξ (ΠW n X [ wk ]T) → Ty Ξ
    Dom n X c = Πo (𝒞T (ΠW n X) [ θ , fC n X c ]T)

    Cod : (n : ℕᵉ) (X : Ty (Γ ▷W n)) → Tm Ξ (ΠW n X [ wk ]T) → Ty Ξ
    Cod n X c = ΠW (suc n) (𝒞T X [ κn n , uC n X c ]T)

    -- The facts about κ, at a point.
    module _ (n : ℕᵉ) (R : ⟦ Ξ ▷W n ⟧C) where

      F : Ob
      F = ⟦ fstW n ⟧o R

      δz : (z : Ob) → H z F → ⟦ 𝒞C (Γ ▷W n) ⟧C
      δz z k = ⟦ κn n ⟧S ((R , z) , k)

      ey : (z : Ob) (k : H z F) → ⟦ 𝒞y (Γ ▷W n) ⟧o (δz z k) ≡ᶠ z
      ey z k = trᶠ (hapd (oL (𝒞y (Γ ▷W n)) (κn n)) ((R , z) , k)) (apˢᶠ (λ o → ⟦ o ⟧o ((R , z) , k)) (SC.Canon.ylκ θ yl n))

      eR : (z : Ob) (k : H z F) → ⟦ fstW n [ 𝒞p (Γ ▷W n) ]o ⟧o (δz z k) ≡ᶠ F
      eR z k = trᶠ (hapd (oL (fstW n [ 𝒞p (Γ ▷W n) ]o) (κn n)) ((R , z) , k))
                   (apˢᶠ (λ o → ⟦ o ⟧o ((R , z) , k)) (SC.Canon.fκ θ yl n))

      ef : (z : Ob) (k : H z F) → ⟦ fstW n ⟧o (⟦ 𝒞p (Γ ▷W n) ⟧S (δz z k)) ≡ᶠ F
      ef z k = trᶠ (hapd (oL (fstW n) (𝒞p (Γ ▷W n))) (δz z k)) (eR z k)

      ew : (z : Ob) (k : H z F) → ⟦ 𝒞w (fstW n) ⟧t (δz z k) ≅ᶠ k
      ew z k = ≅sem (SC.Canon.wκ θ yl n) ((R , z) , k)

    -- The step: the layer Πo (Π hom X) at κ n, against X at κ (suc n).
    module LocalStep (n : ℕᵉ) (X : Ty (Γ ▷W n ▷o ▷ hom oz (oso (fstW n)))) (c : Tm Ξ (ΠW (suc n) X [ wk ]T))
                     (R : ⟦ Ξ ▷W n ⟧C) where

      X₁ : Ty (Γ ▷W n)
      X₁ = Πo (Π (hom oz (oso (fstW n))) X)

      Yκ : (z : Ob) → H z (F n R) → Ob
      Yκ z k = ⟦ 𝒞y (Γ ▷W n) ⟧o (δz n R z k)

      Fκ : (z : Ob) → H z (F n R) → Ob
      Fκ z k = ⟦ fstW n ⟧o (⟦ 𝒞p (Γ ▷W n) ⟧S (δz n R z k))

      Ĥ : (z : Ob) (k : H z (F n R)) (x : Ob) → H (Yκ z k) x → H x (Fκ z k) → Set
      Ĥ z k x ô h = ⟦ 𝒞T (hom oz (oso (fstW n))) ⟧T (((δz n R z k , x) , ô) , h)

      S : (z : Ob) (k : H z (F n R)) (x : Ob) (ô : H (Yκ z k) x) (h : H x (Fκ z k)) → Ĥ z k x ô h → Set
      S z k x ô h ĥ = ⟦ 𝒞T X ⟧T (((((δz n R z k , x) , ô) , h) , ĥ) , ⟦ uC n X₁ c ⟧t ((R , z) , k) x h)

      module G = GenStep H m Yκ (ey n R) Fκ (ef n R) Ĥ S

      eĤ : (z : Ob) (k : H z (F n R)) (x : Ob) (h₀ : H x (F n R)) (k' : H z x)
         → Ĥ z k x (G.cô z k x k') (G.ch z k x h₀) ≡ᶠ (m z x (F n R) h₀ k' ≡ k)
      eĤ z k x h₀ k' = pathShape (mCong (ey n R z k) (eR n R z k) sE tE) uE
        where
          P1 : ⟦ 𝒞C (Γ ▷W n ▷o) ⟧C
          P1 = (δz n R z k , x) , G.cô z k x k'
          P2 : ⟦ 𝒞C (Γ ▷W n ▷o) ▷ hom oz (oso (fstW n)) [ 𝒞p (Γ ▷W n ▷o) ]T ⟧C
          P2 = P1 , G.ch z k x h₀
          sE = ≅ᶠ-tr (vhomᶠ (𝒞p (Γ ▷W n ▷o)) P2) (coe≅ᶠ _ h₀)
          tE = ≅ᶠ-tr (wkhᶠ (𝒞w {Γ ▷W n ▷o} oz) wk P2) (≅ᶠ-tr (vhᶠ P1) (coe≅ᶠ _ k'))
          uE = ≅ᶠ-tr (wkhᶠ (𝒞w {Γ ▷W n ▷o} (oso (fstW n))) wk P2)
                     (≅ᶠ-tr (wkhᶠ (𝒞w {Γ ▷W n} (fstW n)) (wko ∘ wk) P1) (ew n R z k))

      k₀ : (x : Ob) (h₀ : H x (F n R)) (z : Ob) (k' : H z x) → H z (F n R)
      k₀ x h₀ z k' = m z x (F n R) h₀ k'

      pt : (x : Ob) (h₀ : H x (F n R)) (z : Ob) (k' : H z x) → ⟦ Ξ ▷W suc (suc n) ⟧C
      pt x h₀ z k' = (((R , x) , h₀) , z) , k'

      T : (x : Ob) (h₀ : H x (F n R)) (z : Ob) (k' : H z x) → Set
      T x h₀ z k' = ⟦ 𝒞T X ⟧T (⟦ κn (suc n) ⟧S (pt x h₀ z k') , ⟦ uC (suc n) X c ⟧t (pt x h₀ z k'))

      ĥ₀ = G.ĥ₀ eĤ k₀ (λ _ _ _ _ → refl)

      eST : (x : Ob) (h₀ : H x (F n R)) (z : Ob) (k' : H z x)
          → S z (k₀ x h₀ z k') x (G.cô z (k₀ x h₀ z k') x k') (G.ch z (k₀ x h₀ z k') x h₀) (ĥ₀ x h₀ z k')
            ≡ᶠ T x h₀ z k'
      eST x h₀ z k' = apᶠ ⟦ 𝒞T X ⟧T (pairᶠ (pairᶠ (pairᶠ (pairᶠ reflᶠ ôE) hE) ĥE) vE)
        where
          P = pt x h₀ z k'
          ôE = ≅ᶠ-tr (coe≅ᶠ _ k') (≅ᶠ-sym (≅ᶠ-tr (coeᵗ (sym≈ hom[]) _ P) (≅ᶠ-tr (substhᶠ _ _ (SC.kvar n) P) (vhᶠ P))))
          hE = ≅ᶠ-tr (coe≅ᶠ _ h₀)
                     (≅ᶠ-sym (≅ᶠ-tr (coeᵗ (sym≈ (tr≈ ([]≈ hom[]) hom[])) _ P) (≅ᶠ-tr (substhᶠ _ _ (SC.hvar n) P)
                       (≅ᶠ-tr (wkhᶠ (Check.vh {Ξ ▷W n ▷o} {oz} {oso (fstW n)}) (wko ∘ wk) P) (vhᶠ ((R , x) , h₀))))))
          ĥE = ≅ᶠ-tr (coe≅ᶠ _ refl)
                     (≅ᶠ-sym (≅ᶠ-tr (coeK (SC.StepG.ĥ n (κn n) (SC.Canon.ylκ θ yl n) (SC.Canon.fκ θ yl n)
                                                         (SC.Canon.wκ θ yl n)) reflˢ P)
                                    (reflCong (hᶠ reflᶠ reflᶠ))))
          vE = ≅ᶠ-tr (appCoe {Z = Ξ ▷W suc n} {Γ' = Γ} n X (symᶠ ⟦ SC.NatK.natκ θ yl wk nθ n ⟧≈s)
                             ((R , z) , k₀ x h₀ z k') (⟦ appL n wk c ⟧t R) x
                             (≅ᶠ-tr (coe≅ᶠ _ h₀) (≅ᶠ-sym (coe≅ᶠ _ h₀))))
                     (≅ᶠ-sym (coeK (uC (suc n) X c) reflˢ P))

      res : ⟦ Πo (Π (hom oz (oso (fstW n))) (𝒞T X₁ [ κn n , uC n X₁ c ]T)) ⟧T R
            ≃ ⟦ Πo (Π (hom oz (oso (fstW n))) (Πo (Π (hom oz (oso (fstW (suc n)))) (𝒞T X [ κn (suc n) , uC (suc n) X c ]T)))) ⟧T R
      res = G.res eĤ k₀ (λ _ _ _ _ → refl) T eST

    -- The base: the word of composition at the base point.
    module LocalBase (X : Ty (Γ ▷W zero)) (c : Tm Ξ (ΠW zero X [ wk ]T)) (P₀ : ⟦ Ξ ⟧C) where

      δb : Ob → ⟦ 𝒞C Γ ⟧C
      δb y = ⟦ θ ⟧S (P₀ , y)

      Yb : Ob → Ob
      Yb y = ⟦ 𝒞y Γ ⟧o (δb y)

      eyb : (y : Ob) → Yb y ≡ᶠ y
      eyb y = trᶠ (hapd (oL (𝒞y Γ) θ) (P₀ , y)) (apˢᶠ (λ o → ⟦ o ⟧o (P₀ , y)) yl)

      S : (y a : Ob) (â : H (Yb y) a) (b : Ob) (b̂ : H (Yb y) b) (c' : Ob) (ĉ : H (Yb y) c') (g : H b c')
          (ĝ : m (Yb y) b c' g b̂ ≡ ĉ) (f : H a b) (f̂ : m (Yb y) a b f â ≡ b̂) → Set
      S y a â b b̂ c' ĉ g ĝ f f̂ =
        ⟦ 𝒞T X ⟧T (((((((((((δb y , a) , â) , b) , b̂) , c') , ĉ) , g) , ĝ) , f) , f̂) , ⟦ fC zero X c ⟧t (P₀ , y) a b c' g f)

      module G = GenBase H m Yb eyb S

      pt₀ : (a b c' : Ob) (g : H b c') (f : H a b) (z : Ob) (k : H z a) → ⟦ Ξ ▷W suc zero ⟧C
      pt₀ a b c' g f z k = ((((((P₀ , a) , b) , c') , g) , f) , z) , k

      T : (a b c' : Ob) (g : H b c') (f : H a b) (z : Ob) (k : H z a) → Set
      T a b c' g f z k = ⟦ 𝒞T X ⟧T (⟦ κn zero ⟧S (pt₀ a b c' g f z k) , ⟦ uC zero X c ⟧t (pt₀ a b c' g f z k))

      eST : (a b c' : Ob) (g : H b c') (f : H a b) (z : Ob) (k : H z a)
          → S z a (G.cw z k) b (G.cw z (m z a b f k)) c' (G.cw z (m z b c' g (m z a b f k))) g
              (G.ĝ₀ z b (m z a b f k) c' g) f (G.f̂₀ z a k b f)
            ≡ᶠ T a b c' g f z k
      eST a b c' g f z k =
        apᶠ ⟦ 𝒞T X ⟧T (pairᶠ (pairᶠ (pairᶠ (pairᶠ (pairᶠ (pairᶠ (pairᶠ (pairᶠ (pairᶠ (pairᶠ reflᶠ
          âE) (hᶠ reflᶠ reflᶠ)) b̂E) (hᶠ reflᶠ reflᶠ)) ĉE) gE) ĝE) fE) f̂E) vE)
        where
          P = pt₀ a b c' g f z k
          hE' : ⟦ SC.Base.h θ yl ⟧t P ≅ᶠ k
          hE' = vhᶠ P
          fE' : ⟦ SC.Base.f θ yl ⟧t P ≅ᶠ f
          fE' = ≅ᶠ-tr (wkhᶠ (Check.vh {Ξ ▷o ▷o ▷o ▷ hom (oso oz) oz} {os (oso (oso oz))} {os (oso oz)}) (wko ∘ wk) P)
                      (vhᶠ _)
          gE' : ⟦ SC.Base.g θ yl ⟧t P ≅ᶠ g
          gE' = ≅ᶠ-tr (wkhᶠ (Check.vh {Ξ ▷o ▷o ▷o} {oso oz} {oz}) (wk ∘ wko ∘ wk) P) (vhᶠ _)
          fhE : ⟦ SC.Base.f θ yl · SC.Base.h θ yl ⟧t P ≅ᶠ m z a b f k
          fhE = mCong reflᶠ reflᶠ fE' hE'
          gfhE : ⟦ SC.Base.g θ yl · (SC.Base.f θ yl · SC.Base.h θ yl) ⟧t P ≅ᶠ m z b c' g (m z a b f k)
          gfhE = mCong reflᶠ reflᶠ gE' fhE
          âE = ≅ᶠ-tr (coe≅ᶠ _ k)
                     (≅ᶠ-sym (≅ᶠ-tr (SPairᶠ (𝒞y Γ) (SC.Prefix.θW θ yl zero) (SC.Base.a θ yl) (SC.Prefix.ylW θ yl zero)
                                             (SC.Base.h θ yl) P) hE'))
          b̂E = ≅ᶠ-tr (coe≅ᶠ _ _)
                     (≅ᶠ-sym (≅ᶠ-tr (SPairᶠ (𝒞y (Γ ▷o)) (SC.Base.σa θ yl) (SC.Base.b θ yl) (SC.Prefix.ylW θ yl zero)
                                             (SC.Base.f θ yl · SC.Base.h θ yl) P) fhE))
          ĉE = ≅ᶠ-tr (coe≅ᶠ _ _)
                     (≅ᶠ-sym (≅ᶠ-tr (SPairᶠ (𝒞y (Γ ▷o ▷o)) (SC.Base.σb θ yl) (SC.Base.c θ yl) (SC.Prefix.ylW θ yl zero)
                                             (SC.Base.g θ yl · (SC.Base.f θ yl · SC.Base.h θ yl)) P) gfhE))
          gE = ≅ᶠ-sym (≅ᶠ-tr (coeK (SC.Base.g' θ yl) reflˢ P) gE')
          fE = ≅ᶠ-sym (≅ᶠ-tr (coeK (SC.Base.f' θ yl) reflˢ P) fE')
          ĝE = ≅ᶠ-tr (coe≅ᶠ _ refl) (≅ᶠ-sym (≅ᶠ-tr (coeK (SC.Base.ĝ θ yl) reflˢ P) (reflCong gfhE)))
          f̂E = ≅ᶠ-tr (coe≅ᶠ _ refl) (≅ᶠ-sym (≅ᶠ-tr (coeK (SC.Base.f̂ θ yl) reflˢ P) (reflCong fhE)))
          vE = ≅ᶠ-tr (appCoe0 {Z = Ξ ▷o} {Γ' = Γ} X (symᶠ ⟦ nθ ⟧≈s) (P₀ , z) (⟦ c ⟧t P₀) a b c' g f)
                     (≅ᶠ-sym (coeK (uC zero X c) reflˢ P))

      res : ⟦ Dom zero X c ⟧T P₀ ≃ ⟦ Cod zero X c ⟧T P₀
      res = G.res T eST

    ----------------------------------------------------------------------
    -- Through the word: the step under ΠW n, and the base.

    stage : (n : ℕᵉ) (X : Ty (Γ ▷W n)) (c : Tm Ξ (ΠW n X [ wk ]T)) (P₀ : ⟦ Ξ ⟧C)
          → ⟦ Dom n X c ⟧T P₀ ≃ ⟦ Cod n X c ⟧T P₀
    stage zero X c P₀    = LocalBase.res X c P₀
    stage (suc n) X c P₀ =
      stage n (Πo (Π (hom oz (oso (fstW n))) X)) c P₀
      ● ΠWmap n _ _ (λ R → LocalStep.res n X c R) P₀

    -- Restriction to the canonical points.  The domain is the
    -- family over the base worlds y of translated cells at
    -- (⟦ θ ⟧ (P₀ , y) , a₁ read there); the codomain is the next cell type.
    restrict : (P₀ : ⟦ Ξ ⟧C) → ⟦ Dom mL B vz ⟧T P₀ ≃ ⟦ K' ⟧T P₀
    restrict P₀ = stage mL B vz P₀
