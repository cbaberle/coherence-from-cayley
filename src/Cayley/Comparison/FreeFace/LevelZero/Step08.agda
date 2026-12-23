{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- The strict lifts of a canonical word can be built from its target reading
-- alone, without the relational base point.
--
-- Generic.Step01.Wd.At.Wω is the Ω point of the canonical word over a
-- relational base point γᵣ.  It reads γᵣ only through the word's I₂
-- point W₂ (whose letters are hᴿ at Wᵣ), but the dependence is formal:
-- across two relational points the comparison normalises the letters
-- (84 s at the ⊤⊤-model's level-0 chain).  Here the
-- same cone is built over any I₂ word point w₂ and an Ω point ωb at its
-- base:
--
--   base j w₂          the base point of w₂;
--   Lω, eω, l⁰ω, rlω   Generic.Step01's Lw, ew, l⁰, rl, with the word's I₂
--                      point and letters read off w₂;
--   Wω*                the Ω point with a given root label.
--
-- At the words of length 2 (the level-0 chain), Wω* over the one-model words
-- of Word.Step02 is Generic.Step01's Wω, by reflᶠ at a generic model.  So
-- the level-0 chain's word points have spellings that read no relational
-- point.  Comparing them directly at the closed level took 52 s for W₂ and
-- 84 s for Wω.
------------------------------------------------------------------------

module Cayley.Comparison.FreeFace.LevelZero.Step08 where

open import Cayley.Foundations.Prelude
open import Cayley.Correctness.Syntax.Base using (module Syntax)
open Syntax using (Con)
open import Cayley.Correctness.Translation.Words using (ℕᵉ ; zero ; suc ; _▷W_ ; fstW)
open import Cayley.Correctness.Syntax.RelationalModel using (module RelModel)
import Cayley.Recursion.Step as RCo
open import Cayley.Comparison.CayleySide.PointwiseGeneric using (module Pointwise)
open import Cayley.Comparison.CayleySide.PointwiseCells using (module PtWords)

module WΩ {Ob : Set} (H : Ob → Ob → Set) (m : (a b c : Ob) → H b c → H a b → H a c)
          (Q : Ob → ⊤ → Set)
          (F : (a b : Ob) → H a b → RCo.Fam Ob Q a b)
          (φ : (a b c : Ob) (g : H b c) (f : H a b)
             → F a c (m a b c g f) ≡ RCo.famcomp Ob Q a b c (F b c g) (F a b f)) where

  open RelModel H (RCo.Fam Ob Q) m (RCo.famcomp Ob Q) F φ
  open Pointwise H m Q F φ using (module Ω)
  open Ω using (ΩC ; Ωo)
  open PtWords H m Q F φ using (LZ ; extZ ; LS ; extS)

  module At {Γ : Con} where

    base : (j : ℕᵉ) → I₂.⟦ Γ ▷W j ⟧C → I₂.⟦ Γ ⟧C
    base zero    w₂ = fst (fst (fst (fst (fst w₂))))
    base (suc j) w₂ = base j (fst (fst w₂))

    mutual
      Lω : (j : ℕᵉ) (w₂ : I₂.⟦ Γ ▷W j ⟧C) → ΩC Γ (base j w₂) → Set
      Lω zero    w₂ ωb = LZ ⊤ (snd (fst w₂)) (snd w₂)
      Lω (suc j) w₂ ωb = LS (Lω j (fst (fst w₂)) ωb) (eω j (fst (fst w₂)) ωb) (fstW j) (snd w₂)

      eω : (j : ℕᵉ) (w₂ : I₂.⟦ Γ ▷W j ⟧C) (ωb : ΩC Γ (base j w₂)) → Lω j w₂ ωb → ΩC (Γ ▷W j) w₂
      eω zero    w₂ ωb = extZ (λ _ → ωb) (snd (fst w₂)) (snd w₂)
      eω (suc j) w₂ ωb = extS j (eω j (fst (fst w₂)) ωb) (snd w₂)

    mutual
      l⁰ω : (j : ℕᵉ) (w₂ : I₂.⟦ Γ ▷W j ⟧C) (ωb : ΩC Γ (base j w₂)) → Q (I₂.⟦ fstW j ⟧o w₂) tt → Lω j w₂ ωb
      l⁰ω zero    w₂ ωb ŵ = tt , ŵ , snd w₂ tt ŵ , snd (fst w₂) tt (snd w₂ tt ŵ) , refl , refl
      l⁰ω (suc j) w₂ ωb ŵ =
        l⁰ω j (fst (fst w₂)) ωb (snd w₂ tt ŵ) , ŵ , sym (rlω j (fst (fst w₂)) ωb (snd w₂ tt ŵ))

      rlω : (j : ℕᵉ) (w₂ : I₂.⟦ Γ ▷W j ⟧C) (ωb : ΩC Γ (base j w₂)) (ŵ : Q (I₂.⟦ fstW j ⟧o w₂) tt)
          → Ωo (fstW j) (eω j w₂ ωb (l⁰ω j w₂ ωb ŵ)) ≡ ŵ
      rlω zero    w₂ ωb ŵ = refl
      rlω (suc j) w₂ ωb ŵ = refl

    Wω* : (j : ℕᵉ) (w₂ : I₂.⟦ Γ ▷W j ⟧C) (ωb : ΩC Γ (base j w₂)) → Q (I₂.⟦ fstW j ⟧o w₂) tt → ΩC (Γ ▷W j) w₂
    Wω* j w₂ ωb ŵ = eω j w₂ ωb (l⁰ω j w₂ ωb ŵ)
