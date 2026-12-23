{-# OPTIONS --without-K #-}

------------------------------------------------------------------------
-- Composition of thinnings has a pentagonator that computes to refl at
-- closed flags.
--
-- It is Hedberg's construction, from a decision procedure for equality of
-- thinnings that returns refl on equal closed thinnings.  Degree4.CayleySide
-- uses it as the source pentagonator, and Degree4.TransportedCones in the
-- cube at a flag; the comparison of the two needs the same term in both
-- places.
------------------------------------------------------------------------

module Cayley.Comparison.LowDegrees.Degree4.ThinningPentagonator where

open import Cayley.Foundations.Prelude
open import Cayley.Instances.SimplexStructure using (Dec ; yes ; no ; hedberg ; <-isProp)
open import Cayley.Comparison.DependentSide.Thinnings
open import Cayley.Comparison.CayleySide.TruncatedData
open import Cayley.Comparison.LowDegrees.TruncatedData1 using (assocH)

private
  unkeep : {m n : ℕ} → Th m n → Th (suc m) (suc n) → Th m n
  unkeep d (keep t) = t
  unkeep d (skip t) = d

  unskip : {m n : ℕ} → Th m n → Th m (suc n) → Th m n
  unskip d (skip t) = t
  unskip d (keep t) = d

  decTh : {m n : ℕ} (s t : Th m n) → Dec (s ≡ t)
  decTh done done = yes refl
  decTh (keep s) (keep t) with decTh s t
  ... | yes e = yes (ap keep e)
  ... | no ne = no (λ w → ne (ap (unkeep s) w))
  decTh (skip s) (skip t) with decTh s t
  ... | yes e = yes (ap skip e)
  ... | no ne = no (λ w → ne (ap (unskip s) w))
  decTh (keep s) (skip t) = no (λ ())
  decTh (skip s) (keep t) = no (λ ())

decHm : {N : ℕ} {a b : Ob N} (u v : Hm N a b) → Dec (u ≡ v)
decHm (s , p) (t , q) with decTh s t
... | yes e = yes (×-path e (<-isProp p q))
... | no ne = no (λ w → ne (ap fst w))

πHm : {N : ℕ} {z x a b d : Ob N} (g : Hm N b d) (f : Hm N a b) (h : Hm N x a) (k : Hm N z x)
    → assocH {N} {z} {x} {a} {d} (cmpH {N} {a} {b} {d} g f) h k
      ∙ assocH {N} {z} {a} {b} {d} g f (cmpH {N} {z} {x} {a} h k)
    ≡ ap (λ u → cmpH {N} {z} {x} {d} u k) (assocH {N} {x} {a} {b} {d} g f h)
      ∙ (assocH {N} {z} {x} {b} {d} g (cmpH {N} {x} {a} {b} f h) k
         ∙ ap (cmpH {N} {z} {b} {d} g) (assocH {N} {z} {x} {a} {b} f h k))
πHm {N} {z} {x} {a} {b} {d} g f h k = hedberg (decHm {N} {z} {d}) _ _ _ _
