{-# OPTIONS --two-level --without-K --lossy-unification --save-metas #-}

------------------------------------------------------------------------
-- The tower's K₅, interpreted in a graph with a composition, is Mac Lane's
-- K₅, the one with which correctness at level 3 is stated.
--
-- This is a check that the general definition of the cells is the expected
-- one; the correctness theorem does not depend on it.  The body of K₅ is an
-- equation between two pastings.  The steps compute its parts at the
-- canonical point of K₅'s word (K5.Step20): the pentagon (K5.Step37), the
-- translated associator (K5.Step19), and the two hemispheres (K5.Step25 and
-- K5.Step28).
--
-- The parts are put together as follows:
--
--   G.atωG    at a word point, for any translated associator α̃ equal to
--             ⟦ Next.ĉ L₃ ⟧ (eα): K₅'s body is K5B.Body of Cells.K4K5K6 at
--             letters.  toK5B of K5.Step17 gives K5B.Body's shape; its
--             left hemisphere (CLeq), its translated associator square and
--             right hemisphere (B.sq by apŜ3, then CReq), and its pentagon
--             (pentChain) are replaced at once (swap3);
--   atω       the same at the canonical point, through B'-β of K5.Step20;
--   K₅≃       ⟦ K₅ ⟧T ((tt , α) , π)
--               ≃ Cells.K4K5K6.Cells.K₅ α (K₄≃ α π):
--             K₅Π of K5.Step20, atω at every word point, and the binders
--             reordered to those of Cells.K4K5K6;
--   K₅≃K5     with Cells.K5Comparison, the same against K5 of
--             Level3.MacLaneK5, at the pentagonator corresponding to
--             K₄≃ α π.
--
-- The values of the twice-translated composites are named once (G.ŝ̂N and
-- G.p̂N), as the hemispheres spell them; if they are left to unification,
-- the module needs far more memory.
------------------------------------------------------------------------

module Cayley.Correctness.K5.Main where

open import Cayley.Foundations.Prelude hiding (_∘_ ; id)
open import Cayley.Correctness.Syntax.Base
open Syntax
open Check using (Assocᴸ)
open import Cayley.Correctness.Translation.Words
open AssocWord
open import Cayley.Correctness.Translation.Translation
open import Cayley.Correctness.Translation.Tower using (module Next ; L₃ ; tower)
open import Cayley.Correctness.Evaluation.K4Template using (_∙J_ ; apJ)
open import Cayley.Correctness.Evaluation.Generic
open import Cayley.Correctness.K5.Step11 using (module Clean)
import Cayley.Correctness.K5.Step11 as CleanTemplate
import Cayley.Correctness.K5.Step06 as Canon
import Cayley.Correctness.K5.K4 as K4E
import Cayley.LowLevels.Level1 as L1
open import Cayley.Correctness.Evaluation.K4Template using ()
open import Cayley.Correctness.K5.Cells using (K₄)
open import Cayley.Correctness.K5.Step17 using (module K5Al)
open import Cayley.Correctness.K5.K4 using (K₄≃)
open import Cayley.Correctness.K5.Step18 using (πL)
open import Cayley.LowLevels.Cells.Squares using ()
import Cayley.LowLevels.Cells.K4K5K6 as M6
import Cayley.Correctness.K5.Step24 as LeftHemisphere
open import Cayley.Foundations.Equivalences using (Π-fib)
open Check using (Assocᴸ)
open import Cayley.Correctness.Translation.Words using (bodyα ; ΠW ; ℕᵉ)
open ℕᵉ
open import Cayley.Correctness.K5.Cells using (K₄ ; K₅)
open import Cayley.Correctness.K5.Step17 using (module K5Al ; ≡ᶠ→≃)
open import Cayley.LowLevels.Cells.Squares
import Cayley.Correctness.K5.Step20 as S5
import Cayley.Correctness.K5.Step34 as HL
import Cayley.Correctness.K5.Step36 as HR
import Cayley.Correctness.K5.Step25 as CL
import Cayley.Correctness.K5.Step28 as CR
open import Cayley.Correctness.K5.Step37 using (pentChain ; rt≅)
open import Cayley.Correctness.K5.Step18 using (eXo ; K₄≃-β ; ≡ᶠ→≡ ; πL)
import Cayley.Correctness.K5.Step19 as JCf
open JCf using (apŜ3)
import Cayley.Correctness.K5.Step27 as RightHemisphere
open import Cayley.Correctness.K5.Step11 using (module Clean)
open import Cayley.Correctness.Evaluation.K4Template using (_∙J_ ; apJ)
import Cayley.LowLevels.Cells.K5Comparison as M5c
import Cayley.LowLevels.Level3.MacLaneK5 as MacLaneK5

-- Replace the left side, or the cell, of a square of squares along an
-- equation (as K5.Step19.swapSqR does the right side).
swapSqL : {X₀ Y₀ : Set} {R : X₀ → Y₀} {b : Y₀} {a₁ a₂ : X₀} {Z Z' : b ≡ R a₁} {e : a₁ ≡ a₂} {Z₁ : b ≡ R a₂}
        → Z ≡ Z' → {X : Set} → X ≃ SqR R Z Z₁ e → X ≃ SqR R Z' Z₁ e
swapSqL refl E = E

swapSqE : {X₀ Y₀ : Set} {R : X₀ → Y₀} {b : Y₀} {a₁ a₂ : X₀} {Z : b ≡ R a₁} {e e' : a₁ ≡ a₂} {Z₁ : b ≡ R a₂}
        → e ≡ e' → {X : Set} → X ≃ SqR R Z Z₁ e → X ≃ SqR R Z Z₁ e'
swapSqE refl E = E

-- All three at once.  The equivalence comes first, so that its type
-- fixes the square's sides before the equations are checked against
-- them (with it last, the sides solved from the equations are compared
-- with its type twice, the second time inside isEquiv's implicit
-- arguments, which Agda 2.9.0 cannot do in reasonable time).
swap3 : {X₀ Y₀ : Set} {R : X₀ → Y₀} {b : Y₀} {a₁ a₂ : X₀} {Z Z' : b ≡ R a₁} {Z₁ Z₁' : b ≡ R a₂} {e e' : a₁ ≡ a₂}
      → {X : Set} → X ≃ SqR R Z Z₁ e → Z ≡ Z' → Z₁ ≡ Z₁' → e ≡ e' → X ≃ SqR R Z' Z₁' e'
swap3 E refl refl refl = E

module _ {Ob : Set} (H : Ob → Ob → Set) (m : (a b c : Ob) → H b c → H a b → H a c) where
  open Interp H m
  open Ev H m

  module M = M6.Cells Ob {H} m

  -- At a word point, generic in the translated associator α̃ (as the hats
  -- and the hemispheres are): K₅'s body there is Cells.K4K5K6's K5B.Body.
  module G (α : L1.Assoc Ob {H} m) (π : ⟦ K₄ ⟧T (tt , α)) (a b c : Ob) (g : H b c) (f : H a b) (x : Ob) (h : H x a)
           (z : Ob) (k : H z x) (w : Ob) (l : H w z)
           (α̃ : ⟦ 𝒞T (ΠW (suc zero) bodyα) ⟧T (((tt , α) , w) , α))
           (eα : α̃ ≡ᶠ ⟦ Next.ĉ L₃ ⟧t (((tt , α) , πL H m α π) , w)) where

    -- The hats' clean values, named, as the hemispheres spell them.
    ŝ̂N : _
    ŝ̂N = (Clean.CV H m α w α z l x (k ⊙ l) a (h ⊙ (k ⊙ l)) c (g ⊙ (f ⊙ (h ⊙ (k ⊙ l)))) k refl (h ⊙ k) (Canon.Pt5.Tmhk H m ((((tt , α) , w) , α) , α̃) a (h ⊙ (k ⊙ l)) b (f ⊙ (h ⊙ (k ⊙ l))) c (g ⊙ (f ⊙ (h ⊙ (k ⊙ l)))) g refl f refl x (k ⊙ l) h refl z l k refl) (g ⊙ (f ⊙ (h ⊙ k))) (Canon.Pt5.Tmgfh H m ((((tt , α) , w) , α) , α̃) a (h ⊙ (k ⊙ l)) b (f ⊙ (h ⊙ (k ⊙ l))) c (g ⊙ (f ⊙ (h ⊙ (k ⊙ l)))) g refl f refl x (k ⊙ l) h refl z l k refl) (g ⊙ f) ((α a b c g f w (h ⊙ (k ⊙ l)) ∙J apJ (g ⊙_) refl) ∙J refl) h refl ((α a b c g f z (h ⊙ k) ∙J apJ (g ⊙_) refl) ∙J refl) refl (LeftHemisphere.P.ÂL H m α π w α̃ eα a b c g f x h z k l) refl (Clean.CV H m α w α z l a (h ⊙ (k ⊙ l)) b (f ⊙ (h ⊙ (k ⊙ l))) c (g ⊙ (f ⊙ (h ⊙ (k ⊙ l)))) (h ⊙ k) (Canon.Pt5.Tmhk H m ((((tt , α) , w) , α) , α̃) a (h ⊙ (k ⊙ l)) b (f ⊙ (h ⊙ (k ⊙ l))) c (g ⊙ (f ⊙ (h ⊙ (k ⊙ l)))) g refl f refl x (k ⊙ l) h refl z l k refl) (f ⊙ (h ⊙ k)) (Canon.Pt5.Tmfh H m ((((tt , α) , w) , α) , α̃) a (h ⊙ (k ⊙ l)) b (f ⊙ (h ⊙ (k ⊙ l))) c (g ⊙ (f ⊙ (h ⊙ (k ⊙ l)))) g refl f refl x (k ⊙ l) h refl z l k refl) (g ⊙ (f ⊙ (h ⊙ k))) (Canon.Pt5.Tmgfh H m ((((tt , α) , w) , α) , α̃) a (h ⊙ (k ⊙ l)) b (f ⊙ (h ⊙ (k ⊙ l))) c (g ⊙ (f ⊙ (h ⊙ (k ⊙ l)))) g refl f refl x (k ⊙ l) h refl z l k refl) g refl f refl refl refl (LeftHemisphere.P.ÂGF H m α π w α̃ eα a b c g f x h z k l) refl refl))
    p̂N : _
    p̂N = (Clean.CV H m α w α z l x (k ⊙ l) b (f ⊙ (h ⊙ (k ⊙ l))) c (g ⊙ (f ⊙ (h ⊙ (k ⊙ l)))) k refl (f ⊙ (h ⊙ k)) (Canon.Pt5.Tmfh H m ((((tt , α) , w) , α) , α̃) a (h ⊙ (k ⊙ l)) b (f ⊙ (h ⊙ (k ⊙ l))) c (g ⊙ (f ⊙ (h ⊙ (k ⊙ l)))) g refl f refl x (k ⊙ l) h refl z l k refl) (g ⊙ (f ⊙ (h ⊙ k))) (Canon.Pt5.Tmgfh H m ((((tt , α) , w) , α) , α̃) a (h ⊙ (k ⊙ l)) b (f ⊙ (h ⊙ (k ⊙ l))) c (g ⊙ (f ⊙ (h ⊙ (k ⊙ l)))) g refl f refl x (k ⊙ l) h refl z l k refl) g refl (f ⊙ h) ((α x a b f h w (k ⊙ l) ∙J apJ (f ⊙_) refl) ∙J refl) refl ((α x a b f h z k ∙J apJ (f ⊙_) refl) ∙J refl) (RightHemisphere.P.ÂR H m α π w α̃ eα a b c g f x h z k l) (Clean.CV H m α w α z l x (k ⊙ l) a (h ⊙ (k ⊙ l)) b (f ⊙ (h ⊙ (k ⊙ l))) k refl (h ⊙ k) (Canon.Pt5.Tmhk H m ((((tt , α) , w) , α) , α̃) a (h ⊙ (k ⊙ l)) b (f ⊙ (h ⊙ (k ⊙ l))) c (g ⊙ (f ⊙ (h ⊙ (k ⊙ l)))) g refl f refl x (k ⊙ l) h refl z l k refl) (f ⊙ (h ⊙ k)) (Canon.Pt5.Tmfh H m ((((tt , α) , w) , α) , α̃) a (h ⊙ (k ⊙ l)) b (f ⊙ (h ⊙ (k ⊙ l))) c (g ⊙ (f ⊙ (h ⊙ (k ⊙ l)))) g refl f refl x (k ⊙ l) h refl z l k refl) f refl h refl refl refl (RightHemisphere.P.ÂFH H m α π w α̃ eα a b c g f x h z k l) refl refl) refl)
    hŝ : ŝ̂N ≅ᶠ ⟦ 𝒞t (𝒞t ((g₇ · f₇) · h₇)) ⟧t (⟦ 𝒞S {(ε ▷ ΠW (suc zero) bodyα) ▷W suc (suc zero)} {𝒞C (ε ▷W suc zero)} (Next.κ L₃) ⟧S (Canon.Pt5.δ₂ H m ((((tt , α) , w) , α) , α̃) a (h ⊙ (k ⊙ l)) b (f ⊙ (h ⊙ (k ⊙ l))) c (g ⊙ (f ⊙ (h ⊙ (k ⊙ l)))) g refl f refl x (k ⊙ l) h refl z l k refl))
    hŝ = ≅ᶠ-sym (HL.P.hatL H m α w α̃ a b c g f x h z k l)
    hp : p̂N ≅ᶠ ⟦ 𝒞t (𝒞t (g₇ · (f₇ · h₇))) ⟧t (⟦ 𝒞S {(ε ▷ ΠW (suc zero) bodyα) ▷W suc (suc zero)} {𝒞C (ε ▷W suc zero)} (Next.κ L₃) ⟧S (Canon.Pt5.δ₂ H m ((((tt , α) , w) , α) , α̃) a (h ⊙ (k ⊙ l)) b (f ⊙ (h ⊙ (k ⊙ l))) c (g ⊙ (f ⊙ (h ⊙ (k ⊙ l)))) g refl f refl x (k ⊙ l) h refl z l k refl))
    hp = ≅ᶠ-sym (HR.P.hatR H m α w α̃ a b c g f x h z k l)

    atωG : _ ≃ M.K5B.Body α (fst (K₄≃ H m α) π) (M.lt g _) (M.lt f _) (M.lt h _) (M.lt k l)
    atωG = swap3 (K5Al.toK5B H m α w a b c x z (h ⊙ (k ⊙ l)) (f ⊙ (h ⊙ (k ⊙ l))) (g ⊙ (f ⊙ (h ⊙ (k ⊙ l)))) (k ⊙ l) l g refl f refl h refl k refl (JCf.At5.B.body H m α π w a b c x z (k ⊙ l) l g f h k refl α̃ eα (π a b c g f x h z k) ŝ̂N p̂N hŝ hp))
                 (CL.P.CLeq H m α π w α̃ eα a b c g f x h z k l)
                 (apŜ3 H m w z x c l (k ⊙ l) (g ⊙ (f ⊙ (h ⊙ (k ⊙ l)))) k _ (JCf.At5.B.sq H m α π w a b c x z (k ⊙ l) l g f h k refl α̃ eα (π a b c g f x h z k) ŝ̂N p̂N hŝ hp)
                  ∙ ap (pasteˡL _) (CR.P.CReq H m α π w α̃ eα a b c g f x h z k l))
                 (pentChain (_⊙ k) (α a b c g f x h) (K5Al.pps H m α w a b c x z (h ⊙ (k ⊙ l)) (f ⊙ (h ⊙ (k ⊙ l))) (g ⊙ (f ⊙ (h ⊙ (k ⊙ l)))) (k ⊙ l) l g refl f refl h refl k refl) (K5Al.ppt H m α w a b c x z (h ⊙ (k ⊙ l)) (f ⊙ (h ⊙ (k ⊙ l))) (g ⊙ (f ⊙ (h ⊙ (k ⊙ l)))) (k ⊙ l) l g refl f refl h refl k refl)
                            (≡ᶠ→≡ (≅→≡ᶠ (≅ᶠ-tr rt≅ (≅ᶠ-sym (eXo H m α π a b c g f x h z k))))) (K₄≃-β H m α π a b c g f x h z k))
           ● idtoeqv (K5Al.toK5B-β H m α w a b c x z (h ⊙ (k ⊙ l)) (f ⊙ (h ⊙ (k ⊙ l))) (g ⊙ (f ⊙ (h ⊙ (k ⊙ l)))) (k ⊙ l) l g refl f refl h refl k refl (fst (K₄≃ H m α) π))

  -- At the canonical point of K₅'s word, where α̃ is ⟦ Next.ĉ L₃ ⟧.
  atω : (α : ⟦ Assocᴸ ⟧T tt) (π : ⟦ K₄ ⟧T (tt , α)) (a b c : Ob) (g : H b c) (f : H a b) (x : Ob) (h : H x a)
        (z : Ob) (k : H z x) (w : Ob) (l : H w z)
      → ⟦ Next.B' (tower (suc zero)) ⟧T (S5.At5.ω H m α π a b c g f x h z k w l)
        ≃ M.K5B.Body α (fst (K₄≃ H m α) π) (M.lt g _) (M.lt f _) (M.lt h _) (M.lt k l)
  atω α π a b c g f x h z k w l = ≡ᶠ→≃ (S5.At5.B'-β H m α π a b c g f x h z k w l) ● G.atωG α π a b c g f x h z k w l (⟦ Next.ĉ L₃ ⟧t (((tt , α) , π) , w)) (S5.At5.eα H m α π a b c g f x h z k w l)

  -- K₅ with the binders in the syntax's order, Cells.K4K5K6's bodies.
  K5W : (α : ⟦ Assocᴸ ⟧T tt) → M.K₄ α → Set
  K5W α π' = (a b c : Ob) (g : H b c) (f : H a b) (x : Ob) (h : H x a) (z : Ob) (k : H z x) (w : Ob) (l : H w z)
           → M.K5B.Body α π' (M.lt g _) (M.lt f _) (M.lt h _) (M.lt k l)

  pointwise : (α : ⟦ Assocᴸ ⟧T tt) (π : ⟦ K₄ ⟧T (tt , α)) → ⟦ K₅ ⟧T ((tt , α) , π) ≃ K5W α (fst (K₄≃ H m α) π)
  pointwise α π =
    ≡ᶠ→≃ (S5.K₅Π H m α π)
    ● (Π-fib λ a → Π-fib λ b → Π-fib λ c → Π-fib λ g → Π-fib λ f → Π-fib λ x → Π-fib λ h → Π-fib λ z → Π-fib λ k →
       Π-fib λ w → Π-fib λ l → atω α π a b c g f x h z k w l)

  reorder : (α : ⟦ Assocᴸ ⟧T tt) (π' : M.K₄ α) → K5W α π' ≃ M.K₅ α π'
  reorder α π' = (λ F {y} {a} {b} {d} {x} {z} g f h k l → F a b d g f x h z k y l)
               , qinv→isEquiv (λ G a b c g f x h z k w l → G {w} {a} {b} {c} {x} {z} g f h k l) (λ _ → refl) (λ _ → refl)

  -- K₅, interpreted, is Cells.K4K5K6's K₅.
  K₅≃ : (α : ⟦ Assocᴸ ⟧T tt) (π : ⟦ K₄ ⟧T (tt , α)) → ⟦ K₅ ⟧T ((tt , α) , π) ≃ M.K₅ α (fst (K₄≃ H m α) π)
  K₅≃ α π = pointwise α π ● reorder α (fst (K₄≃ H m α) π)

  -- With Cells.K5Comparison: Mac Lane's K₅ as written in Level3.MacLaneK5, at
  -- the old form of K₄≃ α π.
  K₅≃K5 : (α : ⟦ Assocᴸ ⟧T tt) (π : ⟦ K₄ ⟧T (tt , α))
        → ⟦ K₅ ⟧T ((tt , α) , π) ≃ MacLaneK5.K5 Ob m α (M5c.Cmp.unconv Ob m α (fst (K₄≃ H m α) π))
  K₅≃K5 α π = K₅≃ α π ● M5c.Cmp.K₅≃K5 Ob m α (fst (K₄≃ H m α) π)
