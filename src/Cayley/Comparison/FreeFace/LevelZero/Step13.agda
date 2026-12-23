{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- The path of LevelZero.Step09 to the point of V is a fixed path followed by
-- a move along the restricted value.
--
-- At any model, over a relational point γᵣ of Ξ and the canonical word
-- ((w , x , h) , z , k), with the chain's datum spelled as TrC.rdV
-- spells it:
--
--   p₀        LevelZero.Step09.L1 at the chain point, typed over vrG (the
--             first factor of pvG);
--   pvGβ      pvG is p₀ followed by the move along q (by refl, pvG
--             unfolded here only).
--
-- LevelZero.Step14 uses this to compute the transport of the free face's
-- point along pvG as an outer coercion.
------------------------------------------------------------------------

module Cayley.Comparison.FreeFace.LevelZero.Step13 where

open import Cayley.Foundations.Prelude hiding (⟨_⟩ ; id ; _∘_)
open import Cayley.Correctness.Syntax.Base
open Syntax
open import Cayley.Correctness.Translation.Words using (zero ; suc ; _▷W_ ; fstW ; ΠW)
open import Cayley.Correctness.Syntax.RelationalModel using (module RelModel)
open import Cayley.Correctness.Evaluation.StrictLifts using (module OmegaF)
open import Cayley.Correctness.Translation.Tower using (tower ; module Next)
import Cayley.Recursion.Step as RCo
open import Cayley.Comparison.FreeFace.Generic.Step01 using (module Wd)
open import Cayley.Comparison.FreeFace.LevelZero.Step02 using (Ŷ₀ ; Ξ ; rst ; R₀ ; module RootR)
open import Cayley.Comparison.FreeFace.LevelZero.Step03 using (Ψ)
open import Cayley.Comparison.Support.LevelZero.Body using (V ; dX)
open import Cayley.Correctness.Translation.Words using ()
open import Cayley.Correctness.Translation.Tower using (Lvl)
open import Cayley.Comparison.FreeFace.LevelZero.Step09 using (L1 ; eO ; module VrM)

module PtM {Ob : Set} (H : Ob → Ob → Set) (m : (a b c : Ob) → H b c → H a b → H a c)
           (Q : Ob → ⊤ → Set)
           (F : (a b : Ob) → H a b → RCo.Fam Ob Q a b)
           (φ : (a b c : Ob) (g : H b c) (f : H a b)
              → F a c (m a b c g f) ≡ RCo.famcomp Ob Q a b c (F b c g) (F a b f)) where

  open RelModel H (RCo.Fam Ob Q) m (RCo.famcomp Ob Q) F φ
  open OmegaF Q tt using (ΩC)
  open Wd H m Q F φ using (Wrd ; fstWrd)
  open RootR H m Q F φ using (Wᵣε)
  open VrM H m Q F φ using (vrG ; pvG ; rst₁ ; rst₂ ; rstᵣ)

  module At {γ₁ : I₁.⟦ Ξ ⟧C} {γ₂ : I₂.⟦ Ξ ⟧C} (γᵣ : ⟦ Ξ ⟧Cᴿ γ₁ γ₂) (ω : ΩC Ξ γ₂)
            (w : Wrd zero) (x : Ob) (h : H x (fstWrd zero w)) (z : Ob) (k : H z x)
            (ŵ : Q (I₂.⟦ fstW (suc (suc zero)) ⟧o (Wd.At.W₂ H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) ((w , x , h) , z , k))) tt)
            (c₁ : I₁.⟦ ΠW (suc (suc zero)) (Lvl.B (tower (suc zero))) ⟧T γ₁) where

    -- L1 at the chain point, typed over vrG.
    opaque
      unfolding vrG

      p₀ : ⟦ dX ⟧Sᴿ (⟦ Next.κ (tower zero) ⟧Sᴿ (Wd.At.Wᵣ H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) ((w , x , h) , z , k))) ≡ vrG γ₁ γ₂ w x h z k (Wᵣε ((w , x , h) , z , k) , (λ a₁ a₂ aᵣ b₁ b₂ bᵣ e₁ e₂ eᵣ g₁ g₂ gᵣ f₁ f₂ fᵣ → snd γᵣ a₁ a₂ aᵣ b₁ b₂ bᵣ e₁ e₂ eᵣ g₁ g₂ gᵣ f₁ f₂ fᵣ z z refl))
      p₀ = L1 ⟦ Ξ ▷W suc (suc zero) ⟧Cᴿ ⟦ Ŷ₀ ⟧Cᴿ ⟦ V ⟧Cᴿ (λ x₁ x₂ xᵣ → ⟦ dX ∘ Next.κ (tower zero) ⟧Sᴿ {x₁} {x₂} xᵣ) I₁.⟦ Ψ ⟧S I₂.⟦ Ψ ⟧S (λ y₁ y₂ yᵣ → ⟦ Ψ ⟧Sᴿ {y₁} {y₂} yᵣ) I₁.⟦ rst ⟧S I₂.⟦ rst ⟧S (λ x₁ x₂ xᵣ → ⟦ rst ⟧Sᴿ {x₁} {x₂} xᵣ) I₁.⟦ eO ⟧≈s I₂.⟦ eO ⟧≈s ⟦ eO ⟧≈sᴿ (Wd.At.Wᵣ H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) ((w , x , h) , z , k)) (rst₁ γ₁ w x h z k) (rst₂ γ₂ w x h z k) (rstᵣ γᵣ ω w x h z k)

    -- L1τ at the chain point, for any outer paths Φc and Φt.
    -- pvG is p₀ followed by the move along q.
    opaque
      unfolding pvG p₀

      pvGβ : (r' : ⟦ R₀ ⟧Tᴿ (Wᵣε ((w , x , h) , z , k)) (λ a b e g f → snd γ₁ a b e g f z) (λ a b e g f → snd γ₂ a b e g f z)) (q : (λ a₁ a₂ aᵣ b₁ b₂ bᵣ e₁ e₂ eᵣ g₁ g₂ gᵣ f₁ f₂ fᵣ → snd γᵣ a₁ a₂ aᵣ b₁ b₂ bᵣ e₁ e₂ eᵣ g₁ g₂ gᵣ f₁ f₂ fᵣ z z refl) ≡ r') → pvG γᵣ ω w x h z k r' q ≡ p₀ ∙ ap (λ r → vrG γ₁ γ₂ w x h z k (Wᵣε ((w , x , h) , z , k) , r)) q
      pvGβ r' q = refl
