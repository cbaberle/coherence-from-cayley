{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- Correctness at every level: a structure of level k on a graph is a
-- composition law with fillers of the associahedral cells K₃, …, K_{k+2}.
--
-- This is the paper's correctness theorem, as a single internal theorem of
-- two-level type theory: k ranges over the outer natural numbers, and the
-- cells are the iterated Cayley translations of Correctness.Translation.
--
-- The proof is by outer induction on k, and the induction carries an
-- interface (Induction.Interface): the statement itself, an explicit
-- equivalence between relational data and homomorphisms, and the
-- identification of the canonical cells with the strict ones.
--
--   step k     the interface at level k, for every type of objects, gives
--              the interface at level k + 1 (Induction.NextLevel, and
--              Induction.ClauseCompatibility for the last field, lf);
--   correct k  S ⌈ k ⌉ H ≃ 𝔸 k H
--              a structure of level k on H is a composition law with
--              fillers of K₃ … K_{k+2} (correctᴾ in Induction.Assembly,
--              from the base case in Induction.BaseCase and the step).
--
-- Both use the normal-form evidence nfi of NormalForms.Main.  Besides
-- univalence, function extensionality, and the parametricity axiom, the
-- proof uses function extensionality for outer equality
-- (Axioms.OuterFunext): it enters through jβAt in Evaluation.NextLevel.
------------------------------------------------------------------------

module Cayley.Correctness.Main where

open import Cayley.Foundations.Prelude
open import Cayley.Correctness.Translation.Words using (ℕᵉ)
import Cayley.Recursion.Structures as R
import Cayley.Correctness.Evaluation.ExplicitTower as T
import Cayley.Correctness.Induction.Interface as SP
import Cayley.Correctness.NormalForms.Main as NC
open import Cayley.Correctness.Induction.Assembly NC.nfi using (Step ; correctᴾ)
open import Cayley.Correctness.Translation.Levels using (⌈_⌉)
import Cayley.Correctness.Induction.NextLevel as DN
import Cayley.Correctness.Induction.ClauseCompatibility as DB

-- The inductive step.
step : (k : ℕᵉ) → Step k
step k pss X = record
  { e          = T.eNext X k (SP.P.e (pss X)) (SP.P.T (pss X))
  ; e-m        = DN.e-m' X k pss
  ; T          = DN.T' X k pss
  ; Θ          = DN.Θ' X k pss
  ; Θ-σ        = DN.Θ-σ' X k pss
  ; Θ-ends     = DN.Θ-ends' X k pss
  ; strictΓ    = DN.strictΓ' X k pss
  ; canonS     = DN.canonS' X k pss
  ; strictCell = DN.strictCell' X k pss
  ; strictω    = DN.strictω' X k pss
  ; strictč    = DN.strictč' X k pss
  ; lf         = DB.lf' X k pss
  }

-- Correctness at every level.
correct : (k : ℕᵉ) {Ob : Set} {H : Ob → Ob → Set} → R.S Ob ⌈ k ⌉ H ≃ T.𝔸 Ob k H
correct = correctᴾ step
