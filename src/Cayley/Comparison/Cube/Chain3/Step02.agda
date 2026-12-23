{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- The level step of the bridge β in its simplest case, where all its paths
-- are trivial, for any two levels of families with contractible fibres.
--
-- β (Chain3.Step01.shLU′) is BridgeA.bridge, which is J on (q, e, H)
-- down to BridgeA.core: two big-end lifts over refl merged by
-- Lift.unique.  Its level step, once (q, e, H) and their steps (ηX-coh,
-- CohR, and the base 3-cell of Chain3.Step12) are contracted, is the
-- step of core against the towers' step lemmas at refl:
--
--   LHS  relUη-step ∙ ap relUη₀ relNT-step   (relη-step with
--        liftη-step at ηX = refl, then relU′-step with bigP-step);
--   RHS  relNBπ-step                           (relRB-step, bigPπ-step,
--        then relNS-step = relNT-step's at refl).
--
-- Here, over any two levels of partner families with contractible
-- fibres (P₁ → P₀ and partners PB₁ → PB₀, any projections, any level-1
-- family F₁ over level 0's F₀), any partners x, c at π, any lifts w₁, w₂,
-- v₁, v₂ with any base laws (the instance: Lift.liftP and liftP-fst),
-- and any transport-step functions ts (relRB-step) and tc
-- (Chain3.Step01.tr-∙) satisfying their refl clauses:
--
--   coreStep   ap pF (coreF₁) ≡ stepL ∙ coreF₀ ∙ sym stepR,
--
-- coreF the form of BridgeA.core, ΩB and Ωη the forms of bigP-step and
-- liftη-step (at ηX-coh = refl).  Proof: move x to c (contractibility),
-- contract each lift with its base law (loopJ: a loop over refl with
-- its base law is refl, by Lift.unique and its base law unique-fst), and
-- the uniqueness 2-loops that remain are refl (unique-refl, by
-- unique-fst again).
------------------------------------------------------------------------

module Cayley.Comparison.Cube.Chain3.Step02 where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences using (ap-∘ ; ap-∙ ; apE)
open import Cayley.Comparison.Naturality.TopParts.Relocation using (module Lift)
open import Cayley.Comparison.Cube.Tower.Step23 using (ap-inj)

------------------------------------------------------------------------
-- Lift, with its base law.

module LiftX {A : Set} (B : A → Set) (c : (a : A) → isContr (B a)) where

  open Lift B c

  -- Uniqueness at refl is refl.
  unique-refl : {u : Σ A B} → unique {u} {u} refl refl refl ≡ refl
  unique-refl = ap-inj (apE fstE) (unique refl refl refl) refl (unique-fst refl refl refl)

  -- A loop over refl, with its base law, is refl.
  loopJ : {u : Σ A B} (P : (w : u ≡ u) → ap fst w ≡ refl → Set) → P refl refl → (w : u ≡ u) (lf : ap fst w ≡ refl) → P w lf
  loopJ {u} P p₀ w lf = aux w (unique w refl lf) lf (unique-fst w refl lf)
    where
      aux : (w : u ≡ u) (Y : w ≡ refl) (lf : ap fst w ≡ refl) → ap (ap fst) Y ≡ lf → P w lf
      aux .refl refl .refl refl = p₀

------------------------------------------------------------------------
-- Two levels.

module Core {P₀ : Set} {PB₀ : P₀ → Set} (cB₀ : (π : P₀) → isContr (PB₀ π))
            {P₁ : Set} {PB₁ : P₁ → Set} (cB₁ : (π : P₁) → isContr (PB₁ π))
            (pP : P₁ → P₀) (pPB : {π : P₁} → PB₁ π → PB₀ (pP π))
            (F₀ : Σ P₀ PB₀ → Set) (F₁ : Σ P₁ PB₁ → Set)
            (pF : {z : Σ P₁ PB₁} → F₁ z → F₀ (pP (fst z) , pPB (snd z)))
            -- relRB-step's form, with its refl clause
            (ts : {u v : Σ P₁ PB₁} (w : u ≡ v) (x : F₁ u) → pF (tr F₁ w x) ≡ tr F₀ (ap (λ z → pP (fst z) , pPB (snd z)) w) (pF x))
            (ts-refl : {u : Σ P₁ PB₁} (x : F₁ u) → ts refl x ≡ refl)
            -- Chain3.Step01.tr-∙'s form, with its refl clause
            (tc : {A : Set} (F : A → Set) {x y z : A} (p : x ≡ y) (q : y ≡ z) (u : F x) → tr F q (tr F p u) ≡ tr F (p ∙ q) u)
            (tc-refl : {A : Set} (F : A → Set) {x : A} (u : F x) → tc F refl refl u ≡ refl) where

  module L₀ = Lift PB₀ cB₀
  module L₁ = Lift PB₁ cB₁
  module X₀ = LiftX PB₀ cB₀
  module X₁ = LiftX PB₁ cB₁

  projB : Σ P₁ PB₁ → Σ P₀ PB₀
  projB z = pP (fst z) , pPB (snd z)

  -- BridgeA.core's form.
  coreF : {Pj : Set} {PBj : Pj → Set} (F : Σ Pj PBj → Set) (uniq : {u v : Σ Pj PBj} (p q : u ≡ v) → ap fst p ≡ ap fst q → p ≡ q)
          {π : Pj} {x c : PBj π} (w₁ : _≡_ {A = Σ Pj PBj} (π , x) (π , c)) (lf₁ : ap fst w₁ ≡ refl)
          (w₂ : _≡_ {A = Σ Pj PBj} (π , c) (π , c)) (lf₂ : ap fst w₂ ≡ refl) (X : F (π , x))
        → tr F w₂ (tr F w₁ X) ≡ tr F w₁ X
  coreF F uniq w₁ lf₁ w₂ lf₂ X =
    tc F w₁ w₂ X ∙ ap (λ w → tr F w X) (uniq (w₁ ∙ w₂) w₁ (ap-∙ fst w₁ w₂ ∙ ap (λ v → v ∙ ap fst w₂) lf₁ ∙ lf₂ ∙ sym lf₁))

  -- bigP-step's form (ΩB) and liftη-step's at ηX-coh = refl (Ωη).
  ΩB : {π : P₁} {x y : PB₁ π} (w : _≡_ {A = Σ P₁ PB₁} (π , x) (π , y)) (lf : ap fst w ≡ refl)
       (v : _≡_ {A = Σ P₀ PB₀} (pP π , pPB x) (pP π , pPB y)) (lg : ap fst v ≡ refl) → ap projB w ≡ v
  ΩB w lf v lg = L₀.unique (ap projB w) v (sym (ap-∘ projB fst w) ∙ ap-∘ fst pP w ∙ ap (ap pP) lf ∙ sym lg)

  Ωη : {π : P₁} {x y : PB₁ π} (w : _≡_ {A = Σ P₁ PB₁} (π , x) (π , y)) (lf : ap fst w ≡ refl)
       (v : _≡_ {A = Σ P₀ PB₀} (pP π , pPB x) (pP π , pPB y)) (lg : ap fst v ≡ refl) → ap projB w ≡ v
  Ωη w lf v lg = L₀.unique (ap projB w) v (sym (ap-∘ projB fst w) ∙ ap-∘ fst pP w ∙ ap (ap pP) lf ∙ refl ∙ sym lg)

  module Step {π : P₁} (c : PB₁ π) where

    -- The step of core, against the step lemmas' forms.
    Goal : {x : PB₁ π} (X : F₁ (π , x)) {X₀ : F₀ (pP π , pPB x)} (Y : pF X ≡ X₀)
           (w₁ : _≡_ {A = Σ P₁ PB₁} (π , x) (π , c)) (lf₁ : ap fst w₁ ≡ refl)
           (w₂ : _≡_ {A = Σ P₁ PB₁} (π , c) (π , c)) (lf₂ : ap fst w₂ ≡ refl)
           (v₁ : _≡_ {A = Σ P₀ PB₀} (pP π , pPB x) (pP π , pPB c)) (lg₁ : ap fst v₁ ≡ refl)
           (v₂ : _≡_ {A = Σ P₀ PB₀} (pP π , pPB c) (pP π , pPB c)) (lg₂ : ap fst v₂ ≡ refl) → Set
    Goal X {X₀} Y w₁ lf₁ w₂ lf₂ v₁ lg₁ v₂ lg₂ =
      ap pF (coreF F₁ L₁.unique w₁ lf₁ w₂ lf₂ X)
      ≡ (((ts w₂ (tr F₁ w₁ X) ∙ ap (λ v → tr F₀ v (pF (tr F₁ w₁ X))) (Ωη w₂ lf₂ v₂ lg₂))
          ∙ ap (λ v → tr F₀ v₂ v) (ts w₁ X ∙ ap (λ v → tr F₀ v (pF X)) (ΩB w₁ lf₁ v₁ lg₁)))
         ∙ ap (λ v → tr F₀ v₂ (tr F₀ v₁ v)) Y)
        ∙ coreF F₀ L₀.unique v₁ lg₁ v₂ lg₂ X₀
        ∙ sym (ts w₁ X ∙ ap (λ v → tr F₀ v (pF X)) (ΩB w₁ lf₁ v₁ lg₁) ∙ ap (λ v → tr F₀ v₁ v) Y)

    -- All at refl: the uniqueness 2-loops and the step functions' refl
    -- values are generalised.
    fin : (X : F₁ (π , c))
          (U₁ : _≡_ {A = _≡_ {A = Σ P₁ PB₁} (π , c) (π , c)} refl refl) → U₁ ≡ refl
        → (U₀ : _≡_ {A = _≡_ {A = Σ P₀ PB₀} (pP π , pPB c) (pP π , pPB c)} refl refl) → U₀ ≡ refl
        → (T : pF X ≡ pF X) → T ≡ refl
        → (C₁ : X ≡ X) → C₁ ≡ refl → (C₀ : pF X ≡ pF X) → C₀ ≡ refl
        → ap pF (C₁ ∙ ap (λ w → tr F₁ w X) U₁)
          ≡ (((T ∙ ap (λ v → tr F₀ v (pF X)) U₀) ∙ ap (λ v → v) (T ∙ ap (λ v → tr F₀ v (pF X)) U₀)) ∙ refl)
            ∙ (C₀ ∙ ap (λ w → tr F₀ w (pF X)) U₀)
            ∙ sym (T ∙ ap (λ v → tr F₀ v (pF X)) U₀ ∙ refl)
    fin X _ refl _ refl _ refl _ refl _ refl = refl

    byLoops : (X : F₁ (π , c))
              (w₁ : _≡_ {A = Σ P₁ PB₁} (π , c) (π , c)) (lf₁ : ap fst w₁ ≡ refl)
              (w₂ : _≡_ {A = Σ P₁ PB₁} (π , c) (π , c)) (lf₂ : ap fst w₂ ≡ refl)
              (v₁ : _≡_ {A = Σ P₀ PB₀} (pP π , pPB c) (pP π , pPB c)) (lg₁ : ap fst v₁ ≡ refl)
              (v₂ : _≡_ {A = Σ P₀ PB₀} (pP π , pPB c) (pP π , pPB c)) (lg₂ : ap fst v₂ ≡ refl)
            → Goal X refl w₁ lf₁ w₂ lf₂ v₁ lg₁ v₂ lg₂
    byLoops X w₁ lf₁ w₂ lf₂ v₁ lg₁ v₂ lg₂ =
      X₁.loopJ (λ w₁ lf₁ → Goal X refl w₁ lf₁ w₂ lf₂ v₁ lg₁ v₂ lg₂)
        (X₁.loopJ (λ w₂ lf₂ → Goal X refl refl refl w₂ lf₂ v₁ lg₁ v₂ lg₂)
          (X₀.loopJ (λ v₁ lg₁ → Goal X refl refl refl refl refl v₁ lg₁ v₂ lg₂)
            (X₀.loopJ (λ v₂ lg₂ → Goal X refl refl refl refl refl refl refl v₂ lg₂)
              (fin X _ X₁.unique-refl _ X₀.unique-refl _ (ts-refl X) _ (tc-refl F₁ X) _ (tc-refl F₀ (pF X)))
              v₂ lg₂)
            v₁ lg₁)
          w₂ lf₂)
        w₁ lf₁

    byξ : (x : PB₁ π) (ξ : c ≡ x) (X : F₁ (π , x)) {X₀ : F₀ (pP π , pPB x)} (Y : pF X ≡ X₀)
          (w₁ : _≡_ {A = Σ P₁ PB₁} (π , x) (π , c)) (lf₁ : ap fst w₁ ≡ refl)
          (w₂ : _≡_ {A = Σ P₁ PB₁} (π , c) (π , c)) (lf₂ : ap fst w₂ ≡ refl)
          (v₁ : _≡_ {A = Σ P₀ PB₀} (pP π , pPB x) (pP π , pPB c)) (lg₁ : ap fst v₁ ≡ refl)
          (v₂ : _≡_ {A = Σ P₀ PB₀} (pP π , pPB c) (pP π , pPB c)) (lg₂ : ap fst v₂ ≡ refl)
        → Goal X Y w₁ lf₁ w₂ lf₂ v₁ lg₁ v₂ lg₂
    byξ .c refl X refl = byLoops X

    -- The step of core.
    coreStep : {x : PB₁ π} (X : F₁ (π , x)) {X₀ : F₀ (pP π , pPB x)} (Y : pF X ≡ X₀)
               (w₁ : _≡_ {A = Σ P₁ PB₁} (π , x) (π , c)) (lf₁ : ap fst w₁ ≡ refl)
               (w₂ : _≡_ {A = Σ P₁ PB₁} (π , c) (π , c)) (lf₂ : ap fst w₂ ≡ refl)
               (v₁ : _≡_ {A = Σ P₀ PB₀} (pP π , pPB x) (pP π , pPB c)) (lg₁ : ap fst v₁ ≡ refl)
               (v₂ : _≡_ {A = Σ P₀ PB₀} (pP π , pPB c) (pP π , pPB c)) (lg₂ : ap fst v₂ ≡ refl)
             → Goal X Y w₁ lf₁ w₂ lf₂ v₁ lg₁ v₂ lg₂
    coreStep {x} = byξ x (isContr→isProp (cB₁ π) c x)
