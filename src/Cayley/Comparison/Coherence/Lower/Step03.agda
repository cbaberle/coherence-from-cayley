{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- Along arrows that lower a rank, a word of length j starts at an object of
-- rank above j + 1, so the longest words can start only at the top object.
--
-- At the last level of a cone the top part is therefore everything.
-- Cube.LastLevel.Step08 uses the lemma.
--
--   RootRank.rootRk   suc ⌈ j ⌉ < rk (the root of a word of length j).
------------------------------------------------------------------------

module Cayley.Comparison.Coherence.Lower.Step03 where

open import Cayley.Foundations.Prelude
open import Cayley.Instances.SemiSimplicialTypes using (_<_ ; z<s ; s<s)
open import Cayley.Correctness.Syntax.Base using (module Syntax ; module Interp)
open Syntax
open import Cayley.Correctness.Translation.Words using (ℕᵉ ; zero ; suc)
open import Cayley.Correctness.Translation.Levels using (⌈_⌉)
open import Cayley.Comparison.Naturality.Squares.Division using (module Words)

------------------------------------------------------------------------
-- Arithmetic.

lt1 : {x y z : ℕ} → x < y → y < z → suc zero < z
lt1 z<s     (s<s z<s)     = s<s z<s
lt1 z<s     (s<s (s<s q)) = s<s z<s
lt1 (s<s p) (s<s (s<s q)) = s<s z<s

lt2 : {a b c : ℕ} → a < b → b < c → suc a < c
lt2 z<s     (s<s z<s)     = s<s z<s
lt2 z<s     (s<s (s<s q)) = s<s z<s
lt2 (s<s p) (s<s q)       = s<s (lt2 p q)

noBetween : (a b : ℕ) → a < b → b < suc a → ⊥
noBetween zero    (suc b) z<s     (s<s ())
noBetween (suc a) (suc b) (s<s p) (s<s q) = noBetween a b p q

------------------------------------------------------------------------
-- The root of an uncurried word has rank above its length.

module RootRank {Ob : Set} (H : Ob → Ob → Set) (m : (a b c : Ob) → H b c → H a b → H a c)
                (rk : Ob → ℕ) (rk< : (a b : Ob) → H a b → rk b < rk a) where

  open Words H m

  rootRk : (j : ℕᵉ) {Γ : Con} (γ : Interp.⟦_⟧C H m Γ) (w : Wd j γ) → suc ⌈ j ⌉ < rk (root j γ w)
  rootRk zero    γ (a , b , c , g , f) = lt1 (rk< b c g) (rk< a b f)
  rootRk (suc j) γ (w , x , h)         = lt2 (rootRk j γ w) (rk< x (root j γ w) h)
