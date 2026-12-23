{-# OPTIONS --two-level --without-K --lossy-unification --save-metas #-}

------------------------------------------------------------------------
-- In the body of K₅ at reflexive lifts, the square of the translated
-- associator is the pentagonator at the four letters g, f, h, x̂.
--
-- At5, at the named point of K₅'s body with refl lifts (Pt5ᶜ of K5.Step08 at
-- â = h ⊙ x̂, b̂ = f ⊙ â, ĉ = g ⊙ b̂, ĝ = f̂ = ĥ = refl), for a translated
-- associator α̃ equal to the value of Next.ĉ L₃ (eα):
--
--   αw        α̃ at the word is the left side of cell in K5.Step16;
--   B.q̂w      the body's translated path q̂₀, read off its BodyF statement
--             (q̂Of), is α̃ at the word;
--   B.sq      its square is K₄≃ α π at g f h x̂, which is Cα α (K₄≃ α π) of
--             Cells.K4K5K6 at refl lifts on the nose (extHyp in K5.Step18).
--
-- B is parametrised by the body's value and the values of the composites,
-- typed by unification with those of Pt5ᶜ.  The square is replaced in the
-- body by apŜ3, together with the other parts, in K5.Main.
------------------------------------------------------------------------

module Cayley.Correctness.K5.Step19 where

open import Cayley.Foundations.Prelude hiding (_∘_ ; id)
open import Cayley.Correctness.Syntax.Base
open Syntax
open Check using (Assocᴸ)
open import Cayley.Correctness.Translation.Words
open import Cayley.Correctness.Translation.Translation
open import Cayley.Correctness.Translation.Tower using (module Next ; L₃)
open import Cayley.Correctness.K5.Cells using (K₄)
open import Cayley.Correctness.Evaluation.K4Template using (trJ ; symJ)
open import Cayley.Correctness.Evaluation.Generic
open import Cayley.Correctness.K5.Step05 using (BodyF)
open import Cayley.Correctness.K5.Step07 using (retype ; retype≅)
open import Cayley.Correctness.K5.Step08 using (module Pt5ᶜ)
open import Cayley.Correctness.K5.Step17 using (module ExtU ; module ShapeT)
open import Cayley.Correctness.K5.Step18 using (module ExtH ; πL ; lhsOf)
open import Cayley.LowLevels.Cells.Squares using (SqL ; pasteˡL)

-- The translated path of a body in BodyF form, read off its statement.
q̂Of : {X : Set} {A₀ : Set} {Â Pδ : A₀ → Set} {P̂ : (z : A₀) → Â z → Pδ z → Set} {s₀ t₀ : A₀} {ŝ₀ : Â s₀} {t̂₀ : Â t₀}
      {ps : Pδ s₀} {pt : Pδ t₀} {q₀ : s₀ ≡ t₀} {e' : ps ≡ trJ Pδ (symJ q₀) pt} {q̂₀ : ŝ₀ ≡ trJ Â (symJ q₀) t̂₀}
      {ŝ̂ : P̂ s₀ ŝ₀ ps} {p̂ : P̂ t₀ t̂₀ pt}
    → X ≡ᶠ BodyF Â Pδ P̂ s₀ t₀ ŝ₀ t̂₀ ps pt q₀ e' q̂₀ ŝ̂ p̂ → ŝ₀ ≡ trJ Â (symJ q₀) t̂₀
q̂Of {q̂₀ = q̂₀} _ = q̂₀

-- A retyped value is the value.
rt≅ : {A B : Set} {P : A ≡ᶠ B} {x : A} → retype P x ≅ᶠ x
rt≅ {P = P} {x} = retype≅ P x

module _ {Ob : Set} (H : Ob → Ob → Set) (m : (a b c : Ob) → H b c → H a b → H a c) where
  open Interp H m
  open Ev H m

  -- An equation of translated associator squares, through Ŝ3 and the
  -- pasting with the right hemisphere's rest.
  apŜ3 : (y₀ z x c : Ob) (ẑ : H y₀ z) (x̂ : H y₀ x) (ĉ : H y₀ c) (k : H z x)
         (T : {w : H x c} → w ⊙ x̂ ≡ ĉ → (w ⊙ k) ⊙ ẑ ≡ ĉ)
         {s₀ t₀ : H x c} {q : s₀ ≡ t₀} {ŝ₀ : s₀ ⊙ x̂ ≡ ĉ} {t̂₀ : t₀ ⊙ x̂ ≡ ĉ} {S S' : SqL (_⊙ x̂) ŝ₀ t̂₀ q}
         {a₃ : H z c} {Z₃ : a₃ ⊙ ẑ ≡ ĉ} {e₂ : t₀ ⊙ k ≡ a₃} {CR : SqL (_⊙ ẑ) (T t̂₀) Z₃ e₂}
       → S ≡ S' → pasteˡL (ShapeT.Ŝ3 H m y₀ z x c ẑ x̂ ĉ k T S) CR ≡ pasteˡL (ShapeT.Ŝ3 H m y₀ z x c ẑ x̂ ĉ k T S') CR
  apŜ3 y₀ z x c ẑ x̂ ĉ k T refl = refl

  module At5 (α : ⟦ Assocᴸ ⟧T tt) (π : ⟦ K₄ ⟧T (tt , α)) (y₀ a b c x z : Ob) (x̂ : H y₀ x) (ẑ : H y₀ z)
             (g : H b c) (f : H a b) (h : H x a) (k : H z x) (k̂ : k ⊙ ẑ ≡ x̂)
             (α̃ : ⟦ 𝒞T (ΠW (suc zero) bodyα) ⟧T (((tt , α) , y₀) , α))
             (eα : α̃ ≡ᶠ ⟦ Next.ĉ L₃ ⟧t (((tt , α) , πL H m α π) , y₀)) where

    -- α̃ at the word with refl lifts is the translated associator there.
    αw : α̃ a (h ⊙ x̂) b (f ⊙ (h ⊙ x̂)) c (g ⊙ (f ⊙ (h ⊙ x̂))) g refl f refl x x̂ h refl
         ≅ᶠ lhsOf (ExtH.cellW H m α π y₀ a b c x z x̂ ẑ g f h k k̂)
    αw = ≡→≅ᶠ (apᶠ (λ v → v a (h ⊙ x̂) b (f ⊙ (h ⊙ x̂)) c (g ⊙ (f ⊙ (h ⊙ x̂))) g refl f refl x x̂ h refl) eα)

    -- The body at refl lifts (K5.Step08.Pt5ᶜ), its value and hats
    -- abstract.
    module B (p : _) (ŝ̂' : _) (p̂' : _) (hŝ : _) (hp : _) where
      body : _
      body = Pt5ᶜ.P.Body₃.body₃ H m α y₀ α̃ a (h ⊙ x̂) b (f ⊙ (h ⊙ x̂)) c (g ⊙ (f ⊙ (h ⊙ x̂))) g refl f refl x x̂ h refl z ẑ k k̂
               p ŝ̂' p̂' hŝ hp

      -- Its translated path: α̃ at the word, retyped.
      q̂w : q̂Of body ≅ᶠ α̃ a (h ⊙ x̂) b (f ⊙ (h ⊙ x̂)) c (g ⊙ (f ⊙ (h ⊙ x̂))) g refl f refl x x̂ h refl
      q̂w = ≅ᶠ-tr rt≅ (Pt5ᶜ.P.cellEq H m α y₀ α̃ a (h ⊙ x̂) b (f ⊙ (h ⊙ x̂)) c (g ⊙ (f ⊙ (h ⊙ x̂))) g refl f refl x x̂ h refl z ẑ k k̂)

      -- The body's translated associator square at refl lifts is Cells.K4K5K6's
      -- pentagonator K₄≃ α π at g f h x̂, which is Cells.K4K5K6's Cα at refl
      -- lifts on the nose (K5.Step17.ExtU.extU's refl case).
      sq : ExtU.Sq H m α (ExtH.π' H m α π y₀ a b c x z x̂ ẑ g f h k k̂) y₀ a b c x z x̂ ẑ g f h k k̂
                   (h ⊙ x̂) (f ⊙ (h ⊙ x̂)) (g ⊙ (f ⊙ (h ⊙ x̂))) refl refl refl (q̂Of body)
           ≡ ExtH.π' H m α π y₀ a b c x z x̂ ẑ g f h k k̂ g f h x̂
      sq = ExtH.extHyp H m α π y₀ a b c x z x̂ ẑ g f h k k̂ (q̂Of body) (≅ᶠ-tr q̂w αw)
