{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- The form that (H1) takes at each level of cells: over the data of one
-- identity type at level 0, and over the canonical substitution above it.
--
-- It is defined once, so that every module that states or uses (H1) spells
-- it the same way: two families defined by cases in different modules do not
-- compare at a variable level.
--
--   SFM.SF  0      LiftFormP IdArg IdPt IdLift, the identity step's datum
--                  (LevelZero.Statement: at level 0 the natural δ carries
--                  the free face);
--   SFM.SF (suc i) Assembly.SupportForms's LiftForm at level suc i;
--   SFM.sfC        contractibility of the Σ from either form (lfCP with
--                  idFF; LiftF.lfC).
--
-- Used by Assembly.ConeStepFields (SFt, sfCt) and FreeFace.Cells.
------------------------------------------------------------------------

module Cayley.Comparison.Assembly.SlotForms where

open import Cayley.Foundations.Prelude
open import Cayley.Correctness.Translation.Words using (ℕᵉ ; zero ; suc)
import Cayley.Recursion.Step as RCo
open import Cayley.Comparison.Assembly.SupportForms using (module LiftF)
open import Cayley.Comparison.Support.LevelZero.Statement using (LiftFormP ; lfCP ; IdArg ; IdPt ; IdLift ; idFF)

module SFM {Ob : Set} (H : Ob → Ob → Set) (m : (a b c : Ob) → H b c → H a b → H a c)
           (Q : Ob → ⊤ → Set)
           (F : (a b : Ob) → H a b → RCo.Fam Ob Q a b)
           (φ : (a b c : Ob) (g : H b c) (f : H a b)
              → F a c (m a b c g f) ≡ RCo.famcomp Ob Q a b c (F b c g) (F a b f)) where

  SF : ℕᵉ → (A : Set) → (A → Set) → Set₁
  SF zero    = LiftFormP IdArg IdPt IdLift
  SF (suc i) = LiftF.LiftForm H m Q F φ (suc i)

  sfC : (i : ℕᵉ) {A : Set} {B : A → Set} → SF i A B → isContr (Σ A B)
  sfC zero    = lfCP IdArg IdPt IdLift idFF
  sfC (suc i) = LiftF.lfC H m Q F φ (suc i)
