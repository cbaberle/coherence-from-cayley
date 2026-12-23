{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- Correctness at every level follows from the inductive step by outer
-- induction, and the canonical oracle at each level is the explicit one.
--
--   * Step k: from the interface at level k for every type of objects to
--     the interface at level k + 1 for every type of objects.  Every
--     type of objects is needed on both sides: the strict targets at
--     level k + 1 use the explicit oracle for the stage of level k, which
--     is an oracle only if it is defined for every type of objects
--     (Recursion.Oracles).
--   * allP, correct: correctness at every level,
--     correct k : S ⌈ k ⌉ H ≃ 𝔸 k H, given the base and the step; base
--     (Induction.BaseCase, at every type of objects) and correctᴾ,
--     correctness from the step alone.
--   * oracleᵖ k ps: the explicit oracle for the stage of level k, inv T of
--     the strict cell moved along canonS; oracle-canon: the canonical oracle
--     ext' ⌈ k ⌉ (canon' ⌈ k ⌉) is equal to it (oracle'-unique in
--     Recursion.CanonicalTower, a theorem from Ax∞); cell-canon: T of the
--     canonical top cell on Fam Q is the strict cell; canon-next: hence
--     the coordinates of the canonical structure at level k + 1 are the
--     strict point (strictΓ , strictCell).  This is the argument of
--     Level3.Clause2Ingredients at every level.
------------------------------------------------------------------------

open import Cayley.Correctness.NormalForms.Interface using (NFI)

module Cayley.Correctness.Induction.Assembly (nfi : NFI) where

open import Cayley.Foundations.Prelude
open import Cayley.Recursion.Oracles using (Oracle' ; stageAt')
open import Cayley.Recursion.CanonicalTower using (ext' ; canon' ; oracle'-unique)
import Cayley.Recursion.Step as RC
import Cayley.Recursion.Structures as R
import Cayley.Correctness.Evaluation.ExplicitTower as T
import Cayley.Correctness.Induction.Interface as SP
import Cayley.Correctness.Induction.BaseCase as B
open import Cayley.Correctness.Syntax.Base using (module Interp)
open import Cayley.Correctness.Translation.Words using (ℕᵉ ; zero ; suc)
open import Cayley.Correctness.Translation.Levels using (⌈_⌉ ; Aₖ)

------------------------------------------------------------------------
-- The step, the induction, and the assembly.

Step : ℕᵉ → SSet₂
Step k = ((X : Set) → SP.P X nfi k) → (X : Set) → SP.P X nfi (suc k)

allP : ((X : Set) → SP.P X nfi zero) → ((k : ℕᵉ) → Step k) → (k : ℕᵉ) (X : Set) → SP.P X nfi k
allP base step zero    = base
allP base step (suc k) = step k (allP base step k)

correct : ((X : Set) → SP.P X nfi zero) → ((k : ℕᵉ) → Step k)
        → (k : ℕᵉ) {Ob : Set} {H : Ob → Ob → Set} → R.S Ob ⌈ k ⌉ H ≃ T.𝔸 Ob k H
correct base step k {Ob} = SP.P.correctₖ (allP base step k Ob)

-- The base case at every type of objects (Induction.BaseCase), so that
-- correctness at every level follows from the step alone:
-- correctᴾ step k : S ⌈ k ⌉ H ≃ Σ (m : Comp H). ⟦ Γₖ k ⟧C, the
-- paper's correctness theorem, given Step k for every k.
base : (X : Set) → SP.P X nfi zero
base X = B.base X nfi

correctᴾ : ((k : ℕᵉ) → Step k) → (k : ℕᵉ) {Ob : Set} {H : Ob → Ob → Set} → R.S Ob ⌈ k ⌉ H ≃ T.𝔸 Ob k H
correctᴾ = correct base

------------------------------------------------------------------------
-- Clause 3: the explicit oracle at level k, for every type of objects.

-- The cell type at an interpreted point.
CellAt : (X : Set) (k : ℕᵉ) {G : X → X → Set} → T.𝔸 X k G → Set
CellAt X k {G} x = Interp.⟦_⟧T G (fst x) (Aₖ k) (snd x)

-- Moving a cell along a path of interpreted points, and pairing.
pairTr : (X : Set) (k : ℕᵉ) {G : X → X → Set} {x y : T.𝔸 X k G} (q : x ≡ y)
         {t : CellAt X k x} {c : CellAt X k y} → t ≡ tr (CellAt X k) (sym q) c
       → _≡_ {A = T.𝔸 X (suc k) G} (fst x , (snd x , t)) (fst y , (snd y , c))
pairTr X k refl refl = refl

module _ (k : ℕᵉ) (ps : (X : Set) → SP.P X nfi k) where

  open SP.P

  -- The explicit oracle: the strict cell, through T.
  oracleᵖ : Oracle' (stageAt' ⌈ k ⌉ (canon' ⌈ k ⌉))
  oracleᵖ X Ob' Q =
    inv (T (ps X) (RC.can {X} (stageAt' ⌈ k ⌉ (canon' ⌈ k ⌉) X) Ob' Q))
        (tr (CellAt X k) (sym (canonS (ps X) Ob' Q)) (strictCell (ps X) Ob' Q))

  -- It is the canonical oracle (form (B): polymorphic in the type of
  -- objects; uniqueness is a theorem, Tower.oracle'-unique).
  oracle-canon : ext' ⌈ k ⌉ (canon' ⌈ k ⌉) ≡ oracleᵖ
  oracle-canon = oracle'-unique ⌈ k ⌉ (ext' ⌈ k ⌉ (canon' ⌈ k ⌉)) oracleᵖ

  -- So the canonical top cell on Fam Q is the strict cell.
  cell-canon : (X Ob' : Set) (Q : X → Ob' → Set)
             → fst (T (ps X) (RC.can {X} (stageAt' ⌈ k ⌉ (canon' ⌈ k ⌉) X) Ob' Q)) (ext' ⌈ k ⌉ (canon' ⌈ k ⌉) X Ob' Q)
             ≡ tr (CellAt X k) (sym (canonS (ps X) Ob' Q)) (strictCell (ps X) Ob' Q)
  cell-canon X Ob' Q =
      ap (fst (T (ps X) (RC.can {X} (stageAt' ⌈ k ⌉ (canon' ⌈ k ⌉) X) Ob' Q)))
         (happly (happly (happly oracle-canon X) Ob') Q)
    ∙ inv-ε (T (ps X) (RC.can {X} (stageAt' ⌈ k ⌉ (canon' ⌈ k ⌉) X) Ob' Q))
            (tr (CellAt X k) (sym (canonS (ps X) Ob' Q)) (strictCell (ps X) Ob' Q))

  -- Clause 3 at k + 1, for e := eNext e T: the coordinates of the
  -- canonical level-(k+1) structure on Fam Q are the strict point
  -- extended by the strict cell.
  canon-next : (X Ob' : Set) (Q : X → Ob' → Set)
             → T.prj X (suc k)
                 (fst (T.eNext X k (e (ps X)) (T (ps X)))
                      (RC.can {X} (stageAt' ⌈ suc k ⌉ (canon' ⌈ suc k ⌉) X) Ob' Q))
             ≡ (RC.famcomp X Q , (strictΓ (ps X) Ob' Q , strictCell (ps X) Ob' Q))
  canon-next X Ob' Q = pairTr X k (canonS (ps X) Ob' Q) (cell-canon X Ob' Q)
