{-# OPTIONS --without-K #-}

------------------------------------------------------------------------
-- The canonical tower: a canonical structure of every level n on every graph
-- of functions between families of types.
--
-- The recursion needs these structures on its strict targets as one function
-- of an internal natural number.  An oracle supplies the top cells of one
-- level, and a partial tower is a sequence of oracles (Recursion.Oracles).
--
-- Ax∞, the statement that the type Partial' n of partial towers of length n
-- is contractible for every n, is a theorem of HoTT + PA:
-- Recursion.TowerUniqueness proves it from the uniformity of the universe.
-- It is kept opaque, so that downstream conversion checking never unfolds
-- the proof, and so are the canonical oracles ext': nothing downstream
-- computes with them, only with their uniqueness.
--
-- The first three oracles are also computed explicitly (Level2.Oracle,
-- Level3.Oracle2, and Level3.Oracle3): their cells are reflexivities.
------------------------------------------------------------------------

module Cayley.Recursion.CanonicalTower where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Propositions
open import Cayley.Foundations.Equivalences using (Σ≡-to)
open import Cayley.Recursion.Oracles public
open import Cayley.Recursion.TowerUniqueness using (Ax∞-thm)

------------------------------------------------------------------------
-- Ax∞.

abstract
  Ax∞ : (n : ℕ) → isContr (Partial' n)
  Ax∞ = Ax∞-thm

------------------------------------------------------------------------
-- The canonical tower.

abstract
  ext' : (n : ℕ) (p : Partial' n) → Oracle' (stageAt' n p)
  ext' n p = tr (λ q → Oracle' (stageAt' n q)) path (snd centre)
    where
      centre : Partial' (suc n)
      centre = fst (Ax∞ (suc n))
      path : fst centre ≡ p
      path = isContr→isProp (Ax∞ n) (fst centre) p

canon' : (n : ℕ) → Partial' n
canon' zero    = tt₂
canon' (suc n) = canon' n , ext' n (canon' n)

-- Any two polymorphic oracles over the canonical tower are equal.
private
 Σ-fib-eq : {A : Set ℓ} {B : A → Set ℓ'} → isProp A → {a : A} {b b' : B a}
          → _≡_ {A = Σ A B} (a , b) (a , b') → b ≡ b'
 Σ-fib-eq {B = B} hA {a} {b} p =
   ap (λ q → tr B q b) (isProp→isSet hA refl (fst (Σ≡-to p))) ∙ snd (Σ≡-to p)

oracle'-unique : (n : ℕ) (c c' : Oracle' (stageAt' n (canon' n))) → c ≡ c'
oracle'-unique n c c' =
  Σ-fib-eq (isContr→isProp (Ax∞ n)) (isContr→isProp (Ax∞ (suc n)) (canon' n , c) (canon' n , c'))
