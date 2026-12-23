{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- One-to-one correspondences between relational values and families of
-- translated values over the worlds: at arrows, and at identity types over a
-- correspondence.
--
-- A world is an arrow at which the values of the Cayley map are evaluated.
--
--   * isOTO C: a relation whose fibres on both sides are contractible;
--     OTO-tr, OTO-trA move it along equivalences of either side, and
--     OTO-Id: the identity relations (paths over, PathOver2) of a
--     one-to-one relation are one-to-one.
--   * Corr R W T Q: over an index of worlds I, with a relation R of
--     values, an Ω type W i and a translated type T i at each world, and
--     an evaluation relation Q i, at any values and any Ω lifts the
--     evaluation over all worlds (QΠ) is one-to-one between relational
--     values and families of translated values.
--   * IdCorr': the identity level (paths over in R, W i, T i, and POE in Q
--     i, between two points of the relation) is again a correspondence.
--   * HomBase.homCorr: the base, hom out of a root a whose world ranges over
--     all of H y a: happly at the world, then the Ω lift (happly₂E,
--     uncurried, then post-composition).
------------------------------------------------------------------------

module Cayley.Correctness.Evaluation.Correspondences where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences using (Σ-fib ; Π-fib ; Σ-base ; happlyE ; happly₂E ; tr-sym-cancel)
open import Cayley.Foundations.Propositions using (isContr-path)
open import Cayley.Recursion.PropNullTypes using (equiv-fib-contr)
import Cayley.Recursion.Step as RCo
open import Cayley.Correctness.Syntax.RelationalModel using (PathOver2)
open import Cayley.Correctness.Evaluation.StrictLifts using (PO)
open import Cayley.Correctness.Evaluation.EvaluationRelation using (POE)
open import Cayley.Correctness.Evaluation.K4Template using (symJ ; trJ)

contr-≃ : {A B : Set} → A ≃ B → isContr B → isContr A
contr-≃ e (b , h) = inv e b , λ a → ap (inv e) (h (fst e a)) ∙ inv-η e a

retract-contr : {A B : Set} (s : A → B) (r : B → A) → ((a : A) → r (s a) ≡ a) → isContr B → isContr A
retract-contr s r rs (b₀ , h) = r b₀ , λ a → ap r (h (s a)) ∙ rs a

------------------------------------------------------------------------
-- One-to-one relations: both sides' fibres are contractible.

isOTO : {A B : Set} (C : A → B → Set) → Set
isOTO {A} {B} C = ((a : A) → isContr (Σ B (C a))) × ((b : B) → isContr (Σ A (λ a → C a b)))

-- Along an equivalence of the right side, with the relations equivalent
-- over it.
OTO-tr : {A B B' : Set} {C : A → B → Set} {C' : A → B' → Set} → isOTO C
       → (eB : B ≃ B') → ((a : A) (b : B) → C a b ≃ C' a (fst eB b)) → isOTO C'
OTO-tr {A} {B} {B'} {C} {C'} (l , r) eB eC = l' , r'
  where
    l' : (a : A) → isContr (Σ B' (C' a))
    l' a = contr-≃ (≃-sym (Σ-base eB (C' a))) (contr-≃ (≃-sym (Σ-fib (eC a))) (l a))

    r' : (b' : B') → isContr (Σ A (λ a → C' a b'))
    r' b' = contr-≃ (Σ-fib (λ a → trE' a) ● ≃-sym (Σ-fib (λ a → eC a (inv eB b')))) (r (inv eB b'))
      where
        trE' : (a : A) → C' a b' ≃ C' a (fst eB (inv eB b'))
        trE' a = tr (C' a) (sym (inv-ε eB b'))
               , qinv→isEquiv (tr (C' a) (inv-ε eB b'))
                   (λ u → tr-sym-cancel (C' a) (inv-ε eB b') u)
                   (λ u → tr-cancel' (C' a) (inv-ε eB b') u)
          where
            tr-cancel' : {X : Set} (P : X → Set) {x x' : X} (q : x ≡ x') (u : P x) → tr P (sym q) (tr P q u) ≡ u
            tr-cancel' P refl u = refl

-- The same on the left side, by symmetry.
OTO-flip : {A B : Set} {C : A → B → Set} → isOTO C → isOTO (λ b a → C a b)
OTO-flip (l , r) = r , l

OTO-trA : {A A' B : Set} {C : A → B → Set} {C' : A' → B → Set} → isOTO C
        → (eA : A ≃ A') → ((a : A) (b : B) → C a b ≃ C' (fst eA a) b) → isOTO C'
OTO-trA o eA eC = OTO-flip (OTO-tr (OTO-flip o) eA (λ b a → eC a b))

-- The identity relations of a one-to-one relation are one-to-one.
module _ {A B : Set} (C : A → B → Set) where

  private
    sR : {a : A} {b b' : B} {c : C a b} {c' : C a b'}
       → Σ (b ≡ b') (λ q → PathOver2 C refl q c c') → _≡_ {A = Σ B (C a)} (b , c) (b' , c')
    sR (refl , refl) = refl

    rR : {a : A} {b b' : B} {c : C a b} {c' : C a b'}
       → _≡_ {A = Σ B (C a)} (b , c) (b' , c') → Σ (b ≡ b') (λ q → PathOver2 C refl q c c')
    rR refl = refl , refl

    rsR : {a : A} {b b' : B} {c : C a b} {c' : C a b'} (x : Σ (b ≡ b') (λ q → PathOver2 C refl q c c'))
        → rR (sR x) ≡ x
    rsR (refl , refl) = refl

    sL : {a a' : A} {b : B} {c : C a b} {c' : C a' b}
       → Σ (a ≡ a') (λ p → PathOver2 C p refl c c') → _≡_ {A = Σ A (λ a → C a b)} (a , c) (a' , c')
    sL (refl , refl) = refl

    rL : {a a' : A} {b : B} {c : C a b} {c' : C a' b}
       → _≡_ {A = Σ A (λ a → C a b)} (a , c) (a' , c') → Σ (a ≡ a') (λ p → PathOver2 C p refl c c')
    rL refl = refl , refl

    rsL : {a a' : A} {b : B} {c : C a b} {c' : C a' b} (x : Σ (a ≡ a') (λ p → PathOver2 C p refl c c'))
        → rL (sL x) ≡ x
    rsL (refl , refl) = refl

    left : isOTO C → {a a' : A} {b b' : B} (c : C a b) (c' : C a' b') (p : a ≡ a')
         → isContr (Σ (b ≡ b') (λ q → PathOver2 C p q c c'))
    left (l , r) {a} c c' refl = retract-contr sR rR rsR (isContr-path (l a) _ _)

    right : isOTO C → {a a' : A} {b b' : B} (c : C a b) (c' : C a' b') (q : b ≡ b')
          → isContr (Σ (a ≡ a') (λ p → PathOver2 C p q c c'))
    right (l , r) {b = b} c c' refl = retract-contr sL rL rsL (isContr-path (r b) _ _)

  OTO-Id : isOTO C → {a a' : A} {b b' : B} (c : C a b) (c' : C a' b')
         → isOTO (λ (p : a ≡ a') (q : b ≡ b') → PathOver2 C p q c c')
  OTO-Id o c c' = left o c c' , right o c c'

------------------------------------------------------------------------
-- Correspondences over the worlds: for each world i, a translated type
-- T i and an Ω type W i, and an evaluation relation Q i.  Corr says that,
-- at any values and any Ω lifts, the evaluation over all worlds is a
-- one-to-one correspondence between relational values and families of
-- translated values.

QΠ : {I A₁ A₂ : Set} {R : A₁ → A₂ → Set} {W : I → A₂ → Set} {T : I → A₁ → Set}
     (Q : (i : I) (a₁ : A₁) (a₂ : A₂) → R a₁ a₂ → W i a₂ → T i a₁ → Set)
     {a₁ : A₁} {a₂ : A₂} (ǎ : (i : I) → W i a₂) → R a₁ a₂ → ((i : I) → T i a₁) → Set
QΠ {I} Q {a₁} {a₂} ǎ aᵣ â = (i : I) → Q i a₁ a₂ aᵣ (ǎ i) (â i)

Corr : {I A₁ A₂ : Set} (R : A₁ → A₂ → Set) (W : I → A₂ → Set) (T : I → A₁ → Set)
       (Q : (i : I) (a₁ : A₁) (a₂ : A₂) → R a₁ a₂ → W i a₂ → T i a₁ → Set) → Set
Corr {I} {A₁} {A₂} R W T Q = (a₁ : A₁) (a₂ : A₂) (ǎ : (i : I) → W i a₂) → isOTO (QΠ Q {a₁} ǎ)

module _ {I A₁ A₂ : Set} (R : A₁ → A₂ → Set) (W : I → A₂ → Set) (T : I → A₁ → Set)
         (Q : (i : I) (a₁ : A₁) (a₂ : A₂) → R a₁ a₂ → W i a₂ → T i a₁ → Set) where

  -- The identity level: paths over in R, in W i, in T i, and in Q i
  -- (POE), between two points of the relation.
  module IdStep (corr : Corr R W T Q) {s₁ : A₁} {s₂ : A₂} (sᵣ : R s₁ s₂) (š : (i : I) → W i s₂) (ŝ : (i : I) → T i s₁)
                (sᴱ : (i : I) → Q i s₁ s₂ sᵣ (š i) (ŝ i)) where

    -- Over refl refl refl: paths over in the relation over all worlds.
    private
      FE : {tᵣ : R s₁ s₂} {t̂ : (i : I) → T i s₁} (pᵣ : sᵣ ≡ tᵣ) (P : ŝ ≡ t̂) (tᴱ : (i : I) → Q i s₁ s₂ tᵣ (š i) (t̂ i))
         → PathOver2 (QΠ Q {s₁} š) pᵣ P sᴱ tᴱ
           ≃ ((i : I) → POE R (W i) (T i) (Q i) refl refl pᵣ refl (happly P i) (sᴱ i) (tᴱ i))
      FE refl refl tᴱ = happlyE

      atRefl : {tᵣ : R s₁ s₂} {t̂ : (i : I) → T i s₁} (tᴱ : (i : I) → Q i s₁ s₂ tᵣ (š i) (t̂ i))
             → isOTO (λ (pᵣ : sᵣ ≡ tᵣ) (p̂ : (i : I) → ŝ i ≡ t̂ i)
                        → (i : I) → POE R (W i) (T i) (Q i) refl refl pᵣ refl (p̂ i) (sᴱ i) (tᴱ i))
      atRefl tᴱ = OTO-tr (OTO-Id (QΠ Q {s₁} š) (corr s₁ s₂ š) sᴱ tᴱ) happlyE (λ pᵣ P → FE pᵣ P tᴱ)

      -- The Ω lift's path, contracted with its endpoint.
      atΩ : (ť : (i : I) → W i s₂) (P : š ≡ ť) {tᵣ : R s₁ s₂} {t̂ : (i : I) → T i s₁}
            (tᴱ : (i : I) → Q i s₁ s₂ tᵣ (ť i) (t̂ i))
          → isOTO (λ (pᵣ : sᵣ ≡ tᵣ) (p̂ : (i : I) → ŝ i ≡ t̂ i)
                     → (i : I) → POE R (W i) (T i) (Q i) refl refl pᵣ (happly P i) (p̂ i) (sᴱ i) (tᴱ i))
      atΩ .š refl tᴱ = atRefl tᴱ

    IdCorr : {t₁ : A₁} {t₂ : A₂} (tᵣ : R t₁ t₂) (ť : (i : I) → W i t₂) (t̂ : (i : I) → T i t₁)
             (tᴱ : (i : I) → Q i t₁ t₂ tᵣ (ť i) (t̂ i))
             (p₁ : s₁ ≡ t₁) (p₂ : s₂ ≡ t₂) (p̌ : (i : I) → PO (W i) p₂ (š i) (ť i))
           → isOTO (λ (pᵣ : PathOver2 R p₁ p₂ sᵣ tᵣ) (p̂ : (i : I) → ŝ i ≡ trJ (T i) (symJ p₁) (t̂ i))
                      → (i : I) → POE R (W i) (T i) (Q i) p₁ p₂ pᵣ (p̌ i) (p̂ i) (sᴱ i) (tᴱ i))
    IdCorr tᵣ ť t̂ tᴱ refl refl p̌ =
      tr (λ (q : (i : I) → š i ≡ ť i)
            → isOTO (λ (pᵣ : sᵣ ≡ tᵣ) (p̂ : (i : I) → ŝ i ≡ t̂ i)
                       → (i : I) → POE R (W i) (T i) (Q i) refl refl pᵣ (q i) (p̂ i) (sᴱ i) (tᴱ i)))
         (happly-funext p̌) (atΩ ť (funext p̌) tᴱ)

  -- The identity level is again a correspondence over the worlds.
  IdCorr' : Corr R W T Q → {s₁ t₁ : A₁} {s₂ t₂ : A₂} (sᵣ : R s₁ s₂) (tᵣ : R t₁ t₂)
            (š : (i : I) → W i s₂) (ť : (i : I) → W i t₂) (ŝ : (i : I) → T i s₁) (t̂ : (i : I) → T i t₁)
            (sᴱ : (i : I) → Q i s₁ s₂ sᵣ (š i) (ŝ i)) (tᴱ : (i : I) → Q i t₁ t₂ tᵣ (ť i) (t̂ i))
          → Corr {A₁ = s₁ ≡ t₁} {A₂ = s₂ ≡ t₂}
                 (λ p₁ p₂ → PathOver2 R p₁ p₂ sᵣ tᵣ) (λ i p₂ → PO (W i) p₂ (š i) (ť i))
                 (λ i p₁ → ŝ i ≡ trJ (T i) (symJ p₁) (t̂ i))
                 (λ i p₁ p₂ pᵣ p̌ p̂ → POE R (W i) (T i) (Q i) p₁ p₂ pᵣ p̌ p̂ (sᴱ i) (tᴱ i))
  IdCorr' corr sᵣ tᵣ š ť ŝ t̂ sᴱ tᴱ p₁ p₂ p̌ = IdStep.IdCorr corr sᵣ š ŝ sᴱ tᵣ ť t̂ tᴱ p₁ p₂ p̌

------------------------------------------------------------------------
-- The base: hom out of the root object, whose world ranges over all of
-- H y a.  The evaluation is happly at the world, followed by the Ω lift.

post∙ : {A : Set} {x y z : A} (q : y ≡ z) → (x ≡ y) ≃ (x ≡ z)
post∙ q = (λ p → p ∙ q) , qinv→isEquiv (λ r → r ∙ sym q) (λ p → η p q) (λ r → ε r q)
  where
    η : {A : Set} {x y z : A} (p : x ≡ y) (q : y ≡ z) → (p ∙ q) ∙ sym q ≡ p
    η refl refl = refl
    ε : {A : Set} {x y z : A} (r : x ≡ z) (q : y ≡ z) → (r ∙ sym q) ∙ q ≡ r
    ε refl refl = refl

uncurryE : {A : Set} {B : A → Set} {C : (a : A) → B a → Set}
         → ((a : A) (b : B a) → C a b) ≃ ((i : Σ A B) → C (fst i) (snd i))
uncurryE = (λ f i → f (fst i) (snd i)) , qinv→isEquiv (λ g a b → g (a , b)) (λ _ → refl) (λ _ → refl)

-- Families of based paths are contractible.
Πsingl-contr : {I : Set} {T : I → Set} (X : (i : I) → T i) → isContr (Σ ((i : I) → T i) (λ û → (i : I) → X i ≡ û i))
Πsingl-contr X = retract-contr (λ { (û , h) → û , funext h }) (λ { (û , P) → û , happly P })
                   (λ { (û , h) → ap (λ k → û , k) (happly-funext h) }) (singl-contr X)

module HomBase {Ob : Set} (H : Ob → Ob → Set) (m : (a b c : Ob) → H b c → H a b → H a c) (a b : Ob)
               (wb : (i : Σ Ob (λ y → H y a)) → H (fst i) b) where

  I : Set
  I = Σ Ob (λ y → H y a)

  R : H a b → RCo.Yon Ob H a b → Set
  R u₁ u₂ = RCo.L Ob m a b u₁ ≡ u₂

  W : I → RCo.Yon Ob H a b → Set
  W i u₂ = u₂ (fst i) (snd i) ≡ wb i

  T : I → H a b → Set
  T i u₁ = m (fst i) a b u₁ (snd i) ≡ wb i

  Q : (i : I) (u₁ : H a b) (u₂ : RCo.Yon Ob H a b) → R u₁ u₂ → W i u₂ → T i u₁ → Set
  Q i u₁ u₂ uᵣ ǔ û = happly (happly uᵣ (fst i)) (snd i) ∙ ǔ ≡ û

  homCorr : Corr R W T Q
  homCorr u₁ u₂ ǔ = (λ uᵣ → Πsingl-contr (λ i → happly (happly uᵣ (fst i)) (snd i) ∙ ǔ i))
                  , (λ û → contr-≃ (≃-sym (Σ-fib (λ uᵣ → happlyE))) (equiv-fib-contr E û))
    where
      E : (RCo.L Ob m a b u₁ ≡ u₂) ≃ ((i : I) → T i u₁)
      E = happly₂E ● uncurryE ● Π-fib (λ i → post∙ (ǔ i))
