{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- The pointwise cell in degree 3, written out: a square over the source
-- associator, at each composable triple and cone over it.
--
-- Assembly.Joint uses this explicit form.
--
-- Along any F : H → Fam Q (Q : Ob → ⊤ → Set) with functoriality φ, the
-- pointwise cell of a source associator α₁ (CayleySide.PointwiseCells.CellP
-- zero) at a flag a b c g f x h (x the root) and a fat cone over it (labels
-- ŵa ŵb ŵc ŵx, paths ǧ f̌ ȟ from the faces of the labels to the labels) is
-- the square Sq: a path over α₁ (in v ↦ F v ŵx ≡ ŵc) between the two sides
-- of the hexagon read at ŵx (H2 of φ pasted by ap₂, as
-- Syntax.RelationalModel's compR), each followed by the Ω lift of the strict
-- composite along the cone (OmegaF's compΩ).
------------------------------------------------------------------------

module Cayley.Comparison.CayleySide.PointwiseSquare where

open import Cayley.Foundations.Prelude
open import Cayley.Correctness.Syntax.Base using (module Syntax)
open Syntax
open import Cayley.Correctness.Translation.Words using (zero)
open import Cayley.Correctness.Syntax.RelationalModel using (module RelModel)
open import Cayley.Correctness.Evaluation.StrictLifts using (PO)
open import Cayley.Correctness.Translation.Levels using (Aₖ)
import Cayley.Recursion.Step as RCo
open import Cayley.Comparison.CayleySide.PointwiseGeneric using (module Pointwise)
open import Cayley.Comparison.CayleySide.PointwiseCells using (module PtWords)

module _ {Ob : Set} (H : Ob → Ob → Set) (m : (a b c : Ob) → H b c → H a b → H a c)
         (Q : Ob → ⊤ → Set)
         (F : (a b : Ob) → H a b → RCo.Fam Ob Q a b)
         (φ : (a b c : Ob) (g : H b c) (f : H a b)
            → F a c (m a b c g f) ≡ RCo.famcomp Ob Q a b c (F b c g) (F a b f)) where

  open RelModel H (RCo.Fam Ob Q) m (RCo.famcomp Ob Q) F φ
  open Pointwise H m Q F φ
  open PtWords H m Q F φ
  open import Cayley.LowLevels.Level2.Base Ob using (ap₂)

  private
    n = RCo.famcomp Ob Q

  ----------------------------------------------------------------------
  -- Degree 3.

  -- The pointwise associator cell at a flag and a fat cone: a square.
  Sq : (α₁ : I₁.⟦ Aₖ zero ⟧T tt) (a b c : Ob) (g : H b c) (f : H a b) (x : Ob) (h : H x a)
       (ŵa : Q a tt) (ŵb : Q b tt) (ŵc : Q c tt) (ǧ : F b c g tt ŵb ≡ ŵc) (f̌ : F a b f tt ŵa ≡ ŵb)
       (ŵx : Q x tt) (ȟ : F x a h tt ŵx ≡ ŵa) → Set
  Sq α₁ a b c g f x h ŵa ŵb ŵc ǧ f̌ ŵx ȟ =
    PO (λ v → F x c v tt ŵx ≡ ŵc) (α₁ a b c g f x h)
       (H2 ( φ x a c (m a b c g f) h
           ∙ ap₂ (n x a c) (φ a b c g f ∙ ap₂ (n a b c) (refl {x = F b c g}) (refl {x = F a b f}))
                           (refl {x = F x a h})) ŵx
          ∙ (ap (λ z → F b c g tt (F a b f tt z)) ȟ ∙ (ap (F b c g tt) f̌ ∙ ǧ)))
       (H2 ( φ x b c g (m x a b f h)
           ∙ ap₂ (n x b c) (refl {x = F b c g})
                           (φ x a b f h ∙ ap₂ (n x a b) (refl {x = F a b f}) (refl {x = F x a h}))) ŵx
          ∙ (ap (F b c g tt) (ap (F a b f tt) ȟ ∙ f̌) ∙ ǧ))
