{-# OPTIONS --without-K #-}

------------------------------------------------------------------------
-- On a graph with no composable words longer than L + 2, an ∞-semicategory
-- structure is the same as a structure of level L.
--
-- If a graph H has no composable words longer than L + 2, the (L+3)-ary
-- operations on H form a contractible type, so by the dimension theorem
-- the top cells over level-n structures are contractible for n ≥ L, and
--
--   SC-words : SC H ≃ S L H.
--
-- (Recursion.Cutoffs has the same cutoff for ∞-functor data, Fun∞-words.)
------------------------------------------------------------------------

module Cayley.Recursion.CutoffsWords where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences
open import Cayley.Recursion.Cutoffs
open import Agda.Builtin.Nat using (_+_)
import Cayley.Recursion.Structures as Rec
open import Cayley.Recursion.TowerUniqueness using (module AtOb)

module CorW (Ob : Set) where

  open Rec Ob
  open Cor Ob
  open AtOb Ob using (Op)

  Top-contr-words : (L : ℕ) {H : Graph} → NoLong (suc (suc L)) H
                  → (j : ℕ) (s : S (L + j) H) → isContr (Top (Stage∞ (L + j)) s)
  Top-contr-words L {H} nl j s =
    D-Lvl+ (suc (L + j)) 0 (dim (L + j) s)
      (tr (λ k → Lvl k (Lift₁ (Op (suc (suc (suc (L + j)))) H)))
          (sym (+-zero (suc (L + j))))
          (Lvl-up (suc (L + j)) {0} {Lift₁ (Op (suc (suc (suc (L + j)))) H)}
                  (M-empty (suc (suc (suc (L + j)))) {H} {H} (nl j))))

  -- On a graph with no words longer than L+2, ∞-structures are
  -- structures of level L.
  SC-words : (L : ℕ) {H : Graph} → NoLong (suc (suc L)) H → SC H ≃ S L H
  SC-words L {H} nl =
    stable L (λ n → S n H) (λ n → fst)
      (λ j → snd (Σ-contr-fib (Top-contr-words L nl j)))
