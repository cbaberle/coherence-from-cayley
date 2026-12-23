{-# OPTIONS --two-level --without-K --lossy-unification --save-metas #-}

------------------------------------------------------------------------
-- K₅, interpreted, is the product over its word of its body at the canonical
-- point, where all lifts are reflexivities and the translated associator is
-- the J-extension of the pentagonator.
--
-- At a point ω of K₅'s word a b c g f x h z k w l over (α , π), the
-- canonical substitution and the cell applied to its word are, by reflᶠ, the
-- named point δ₂ of K5.Step06 with the canonical lifts (worlds l, k ⊙ l,
-- h ⊙ (k ⊙ l), …, every lift refl) and the pentagonator at its word, π a b c
-- g f x h z k (κu-β).  The prefix ξ of δ₂ consists of the associator, the
-- base object w, the associator again, and the translated associator α̃ =
-- ⟦ Next.ĉ L₃ ⟧ there, the J-extension of π, left unevaluated.  So:
--
--   K₅Π       ⟦ K₅ ⟧ at (α , π) is the Π over its word of the body at ω;
--   B'-β      K₅'s body at ω is the translated body of K₄ at
--             (δ₂ , π a b c g f x h z k);
--   eα        α̃ is the value of Next.ĉ L₃ at the point of K₄: the
--             hypothesis of K5.Step19, by reflᶠ.
--
-- The facts by reflᶠ need --lossy-unification: with the flag the checker
-- compares the arguments of the two applications of ⟦ Next.ĉ L₃ ⟧t first,
-- and without it, it evaluates the J-extension.  ξ spells α̃ literally, as
-- the left side of eα, because with a name for it κu-β does not fit in
-- memory.
------------------------------------------------------------------------

module Cayley.Correctness.K5.Step20 where

open import Cayley.Foundations.Prelude hiding (_∘_ ; id)
open import Cayley.Correctness.Syntax.Base
open Syntax
open Check using (Assocᴸ)
open import Cayley.Correctness.Translation.Words
open import Cayley.Correctness.Translation.Translation
open import Cayley.Correctness.Translation.Tower using (module Next ; L₃ ; tower)
open import Cayley.Correctness.K5.Cells using (K₄ ; K₅)
open import Cayley.Correctness.Evaluation.Generic
import Cayley.Correctness.K5.Step06 as Canon
open import Cayley.Correctness.K5.Step18 using (πL)

module _ {Ob : Set} (H : Ob → Ob → Set) (m : (a b c : Ob) → H b c → H a b → H a c) where
  open Interp H m
  open Ev H m

  module At5 (α : ⟦ Assocᴸ ⟧T tt) (π : ⟦ K₄ ⟧T (tt , α)) (a b c : Ob) (g : H b c) (f : H a b) (x : Ob) (h : H x a)
             (z : Ob) (k : H z x) (w : Ob) (l : H w z) where

    -- The point of K₅'s word.
    ω : ⟦ Next.Ξ (tower (suc zero)) ▷W suc (suc (suc zero)) ⟧C
    ω = ((((((((((((tt , α) , π) , a) , b) , c) , g) , f) , x) , h) , z) , k) , w) , l

    -- The translated prefix, and the level-5 named point at the canonical
    -- lifts.
    ξ : ⟦ 𝒞C (ε ▷ ΠW (suc zero) bodyα) ⟧C
    ξ = (((tt , α) , w) , α) , ⟦ Next.ĉ L₃ ⟧t (((tt , α) , π) , w)

    δ₂ : ⟦ 𝒞C ((ε ▷ ΠW (suc zero) bodyα) ▷W suc (suc zero)) ⟧C
    δ₂ = Canon.Pt5.δ₂ H m ξ a (h ⊙ (k ⊙ l)) b (f ⊙ (h ⊙ (k ⊙ l))) c (g ⊙ (f ⊙ (h ⊙ (k ⊙ l)))) g refl f refl
                       x (k ⊙ l) h refl z l k refl

    opaque
      unfolding lazyᶠ

      -- The canonical substitution and the cell at its word.
      κu-β : _≡ᶠ_ {A = ⟦ 𝒞C ((ε ▷ ΠW (suc zero) bodyα) ▷W suc (suc zero))
                         ▷ Next.B' L₃ [ 𝒞p ((ε ▷ ΠW (suc zero) bodyα) ▷W suc (suc zero)) ]T ⟧C}
                  (⟦ Next.κ (tower (suc zero)) ⟧S ω , ⟦ Next.u (tower (suc zero)) ⟧t ω)
                  (δ₂ , π a b c g f x h z k)
      κu-β = reflᶠ

    -- K₅'s body at ω.
    B'-β : ⟦ Next.B' (tower (suc zero)) ⟧T ω ≡ᶠ ⟦ 𝒞T (Next.B' L₃) ⟧T (δ₂ , π a b c g f x h z k)
    B'-β = apᶠ ⟦ 𝒞T (Next.B' L₃) ⟧T κu-β

    -- The translated associator at the point is Next.ĉ L₃'s value.
    eα : ⟦ Next.ĉ L₃ ⟧t (((tt , α) , π) , w) ≡ᶠ ⟦ Next.ĉ L₃ ⟧t (((tt , α) , πL H m α π) , w)
    eα = reflᶠ

  -- K₅ is the Π over its word of its body.
  K₅Π : (α : ⟦ Assocᴸ ⟧T tt) (π : ⟦ K₄ ⟧T (tt , α))
      → ⟦ K₅ ⟧T ((tt , α) , π)
        ≡ᶠ ((a b c : Ob) (g : H b c) (f : H a b) (x : Ob) (h : H x a) (z : Ob) (k : H z x) (w : Ob) (l : H w z)
            → ⟦ Next.B' (tower (suc zero)) ⟧T (At5.ω α π a b c g f x h z k w l))
  K₅Π α π = reflᶠ
