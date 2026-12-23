{-# OPTIONS --without-K #-}

------------------------------------------------------------------------
-- Oracles and partial canonical towers, polymorphic in the type of objects.
--
-- The recursion step needs a canonical structure on each strict target, that
-- is, on each graph Fam P of functions between families of types.
--
-- An oracle supplies top cells for the canonical structures on all family
-- graphs Fam P, for every type of objects Ob as well as every (Ob', P).
-- Partial' n is the type of partial canonical towers of length n.  Ax∞ says
-- that it is contractible for every n; it is a theorem of HoTT + PA
-- (Recursion.TowerUniqueness), and Recursion.CanonicalTower uses it to
-- define the canonical tower.  Nothing here uses PA.
--
-- Polymorphism in Ob is essential: with Ob fixed the oracles are not unique
-- as soon as Ob has a non-trivial global 2-loop, that is, a non-trivial
-- element of (x : Ob) → refl {x} ≡ refl {x}
-- (LowLevels.FixedObjectsObstruction).
------------------------------------------------------------------------

module Cayley.Recursion.Oracles where

open import Cayley.Foundations.Prelude
import Cayley.Recursion.Step as C

------------------------------------------------------------------------
-- Stages and oracles for every type of objects.

Stage' : Set₂
Stage' = (Ob : Set) → C.Stage Ob

Oracle' : Stage' → Set₁
Oracle' st = (Ob : Set) → C.Oracle Ob (st Ob)

stage₀' : Stage'
stage₀' Ob = C.stage₀ Ob

step' : (st : Stage') → Oracle' st → Stage'
step' st c Ob = C.step Ob (st Ob) (c Ob)

------------------------------------------------------------------------
-- Partial canonical towers.

mutual
  Partial' : ℕ → Set₂
  Partial' zero    = ⊤₂
  Partial' (suc n) = Σ (Partial' n) (λ p → Oracle' (stageAt' n p))

  stageAt' : (n : ℕ) → Partial' n → Stage'
  stageAt' zero    _       = stage₀'
  stageAt' (suc n) (p , c) = step' (stageAt' n p) c
