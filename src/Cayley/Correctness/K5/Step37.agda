{-# OPTIONS --two-level --without-K --lossy-unification --save-metas #-}

------------------------------------------------------------------------
-- The square of the pentagon in K₅'s body is the pentagonator at g, f, h, k,
-- whatever form its sides are given in.
--
-- At K₅'s canonical point, the value e′ of the body is the pentagonator at
-- its word, and its square in the shape of K5.Step17 is the pentagon cell
-- K₄≃ α π at g f h k.  The proof is pentChain, generic over free paths: the
-- square of a cell e is the conversion of e with the square's two paths
-- (sqEᴱ), which at the body's data are the paths of K₄≃-β in K5.Step18.
-- K5.Main applies it there.
------------------------------------------------------------------------

module Cayley.Correctness.K5.Step37 where

open import Cayley.Foundations.Prelude hiding (_∘_ ; id)
open import Cayley.Correctness.Syntax.Base
open Syntax
open import Cayley.Correctness.Evaluation.K4Template using (trJ ; symJ ; l₂ ; ≡E)
open import Cayley.Correctness.Evaluation.Generic
open import Cayley.Correctness.K5.Step07 using (retype ; retype≅)
open import Cayley.Correctness.K5.Step17 using (trEᴮ)
open import Cayley.Correctness.K5.Step18 using (≡E-r ; ∙-runit)
open import Cayley.LowLevels.Cells.Squares using (_∙ʳ_)

-- A retyped value is the value.
rt≅ : {A B : Set} {P : A ≡ᶠ B} {x : A} → retype P x ≅ᶠ x
rt≅ {P = P} {x} = retype≅ P x

-- The pentagon square of a J-form cell (K5.Step17's pentSq after trEᴮ) is
-- ≡E's conversion of the cell.
sqEᴱ : {A B : Set} (L : A → B) {W : B} {s t : A} (q : s ≡ t) {ps ps' : L s ≡ W} {pt pt' : L t ≡ W}
       (pps : ps ≡ ps') (ppt : pt ≡ pt') (X : ps ≡ trJ (λ w → L w ≡ W) (symJ q) pt)
     → trEᴮ {Pδ = λ w → L w ≡ W} {q₀ = q} pps ppt X ∙ʳ l₂ L q pt' ≡ fst (≡E pps (l₂ L q pt ∙ ap (ap L q ∙_) ppt)) X
sqEᴱ L q {pt = pt} refl refl X = ≡E-r X (l₂ L q pt) ∙ ap (λ e → fst (≡E refl e) X) (sym (∙-runit (l₂ L q pt)))

-- The whole over free paths: the square of e, equal to X, is Z, given
-- that Z is ≡E's conversion of X with the square's paths.
pentChain : {A B : Set} (L : A → B) {W : B} {s t : A} (q : s ≡ t) {ps ps' : L s ≡ W} {pt pt' : L t ≡ W}
            (pps : ps ≡ ps') (ppt : pt ≡ pt')
            {e X : ps ≡ trJ (λ w → L w ≡ W) (symJ q) pt} (eX : e ≡ X)
            {Z : ps' ≡ ap L q ∙ pt'} (eZ : Z ≡ fst (≡E pps (l₂ L q pt ∙ ap (ap L q ∙_) ppt)) X)
          → trEᴮ {Pδ = λ w → L w ≡ W} {q₀ = q} pps ppt e ∙ʳ l₂ L q pt' ≡ Z
pentChain L q pps ppt {e} refl refl = sqEᴱ L q pps ppt e
