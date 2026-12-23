{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- The contexts and types of the cells, indexed by outer natural numbers and
-- independent of the type of objects.
--
-- Two instances at different types of objects are then judgmentally the
-- same, which Induction.Assembly needs.
--
--   ⌈ k ⌉   the numeral of an outer natural number k;
--   Γₖ k    the signature context of level k, from the tower of
--           Translation.Tower (cells c₃ … c_{k+2}; ε at k = 0);
--   Aₖ k    its cell type, K_{k+3} (associativity, Assocᴸ, at k = 0).
------------------------------------------------------------------------

module Cayley.Correctness.Translation.Levels where

open import Agda.Builtin.Nat using (zero ; suc) renaming (Nat to ℕ)
open import Cayley.Correctness.Syntax.Base using (module Syntax)
open Syntax using (Con ; Ty)
open import Cayley.Correctness.Translation.Words using (ℕᵉ ; zero ; suc ; ΠW)
import Cayley.Correctness.Translation.Tower as SL

⌈_⌉ : ℕᵉ → ℕ
⌈ zero ⌉  = zero
⌈ suc k ⌉ = suc ⌈ k ⌉

Γₖ : ℕᵉ → Con
Γₖ k = SL.Lvl.Γ (SL.tower k)

Aₖ : (k : ℕᵉ) → Ty (Γₖ k)
Aₖ k = ΠW (SL.Lvl.m (SL.tower k)) (SL.Lvl.B (SL.tower k))
