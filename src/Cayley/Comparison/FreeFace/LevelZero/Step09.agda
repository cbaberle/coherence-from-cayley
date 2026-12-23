{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- A point of V built from the associator restricted to the new root, and a
-- path to it from the point at which the level-0 data are read.
--
-- The factorisation e : dX ∘ κ₀ ≈s Ψ ∘ rst (LevelZero.Step05) is read at a
-- point of Ξ ▷W 2; rst's readings there are the cell-free word point and
-- the cells restricted to the root.  The V-point is
-- ⟦ Ψ ⟧ᴿ at the cell-free word point and a restricted relational cell,
-- moved along the I₁ and I₂ readings of e and of rst.  Those readings
-- are taken at the one-model word points (Word.Step02's W⁰), which read
-- no relational point: so vᵣ reads no cell, and at the chain its type
-- meets the chain's by its arguments.
--
--   mvR, pth, L1   generic: a relational point moved along outer paths
--                  of its ends, and the J-lemma that reads a
--                  factorisation s = t ∘ r relationally at a point whose
--                  r-image is known, as an inner path (no outer UIP is
--                  needed: every path is matched, none compared);
--   eO             e behind an opaque wrapper (its type only);
--   VrM, at any model:
--     rst₁, rst₂   rst's I₁ and I₂ readings at the W⁰ word points (by
--                  reflᶠ with lazyᶠ unfolded; cell-free);
--     rstᵣ         its relational reading, over rst₁ and rst₂;
--     vrG          the V-point at a restricted relational cell yᵣ;
--     pvG          ⟦ dX ⟧ᴿ (⟦ κ₀ ⟧ᴿ wᵣ) ≡ vrG at (Wᵣε , r') from any
--                  path from the cell restricted to the root to r';
--     aG           the identity step's datum at vrG (TrC.rdV), spelled from
--                  the one-model word points, Wω* and ap⁰.
------------------------------------------------------------------------

module Cayley.Comparison.FreeFace.LevelZero.Step09 where

open import Cayley.Foundations.Prelude hiding (⟨_⟩ ; id ; _∘_)
open import Cayley.Correctness.Syntax.Base
open Syntax
open import Cayley.Correctness.Translation.Words using (zero ; suc ; _▷W_ ; fstW ; ΠW)
open import Cayley.Correctness.Syntax.RelationalModel using (module RelModel ; coeS ; SubR)
open import Cayley.Correctness.Evaluation.StrictLifts using (module OmegaF)
open import Cayley.Correctness.Translation.Tower using (tower ; module Next)
import Cayley.Recursion.Step as RCo
open import Cayley.Comparison.FreeFace.Generic.Step01 using (module Wd)
open import Cayley.Comparison.FreeFace.Word.Step02 using (module W0)
open import Cayley.Comparison.FreeFace.LevelZero.Step02 using (Ŷ₀ ; Ξ ; rst ; R₀ ; module RootR)
open import Cayley.Comparison.FreeFace.LevelZero.Step03 using (Ψ)
import Cayley.Comparison.FreeFace.LevelZero.Step05 as Fac
open import Cayley.Comparison.Support.LevelZero.Body using (V ; dX ; yV ; xV ; cV ; wxV ; wcV)
open import Cayley.Comparison.Support.LevelZero.Transport using (sV ; tV ; ŝV ; t̂V ; eK ; e')
import Cayley.Comparison.Support.LevelZero.Transport as LevelZeroTransport
open import Cayley.Comparison.Support.LevelZero.TransportGeneric using (module GenB)
open import Cayley.Comparison.Support.LevelZero.Statement using (IdArg)
open import Cayley.Correctness.Translation.Translation using (𝒞C ; 𝒞p)
open import Cayley.Correctness.Translation.Kernel using (homT)
open import Cayley.Correctness.Translation.Words using (bodyα)
open import Cayley.Correctness.Translation.Tower using (Lvl)
open import Cayley.Comparison.FreeFace.LevelZero.Step08 using (module WΩ)

------------------------------------------------------------------------
-- Generic.

-- A relational point moved along outer paths of its ends.
mvR : {A₁ A₂ : Set} (R : A₁ → A₂ → Set) {a₁ b₁ : A₁} {a₂ b₂ : A₂} → a₁ ≡ᶠ b₁ → a₂ ≡ᶠ b₂ → R a₁ a₂ → R b₁ b₂
mvR R reflᶠ reflᶠ r = r

-- From s = t ∘ r and r x = y: t y = s x.
pth : {X Y W : Set} {s : X → W} (t : Y → W) (r : X → Y) → s ≡ᶠ (λ x → t (r x))
    → (x : X) {y : Y} → r x ≡ᶠ y → t y ≡ᶠ s x
pth t r E x R = symᶠ (trᶠ (apᶠ (λ f → f x) E) (apᶠ t R))

-- A factorisation read relationally at a point whose r-image is known.
L1 : {X₁ X₂ Y₁ Y₂ W₁ W₂ : Set} (Xᵣ : X₁ → X₂ → Set) (Yᵣ : Y₁ → Y₂ → Set) (Wᵣ : W₁ → W₂ → Set)
     {s₁ : X₁ → W₁} {s₂ : X₂ → W₂} (sᵣ : SubR Xᵣ Wᵣ s₁ s₂)
     (t₁ : Y₁ → W₁) (t₂ : Y₂ → W₂) (tᵣ : SubR Yᵣ Wᵣ t₁ t₂)
     (r₁ : X₁ → Y₁) (r₂ : X₂ → Y₂) (rᵣ : SubR Xᵣ Yᵣ r₁ r₂)
     (E₁ : s₁ ≡ᶠ (λ x → t₁ (r₁ x))) (E₂ : s₂ ≡ᶠ (λ x → t₂ (r₂ x)))
     (Eᵣ : coeS {Xᵣ = Xᵣ} {Yᵣ = Wᵣ} E₁ E₂ sᵣ ≡ᶠ (λ x₁ x₂ xᵣ → tᵣ (r₁ x₁) (r₂ x₂) (rᵣ x₁ x₂ xᵣ)))
     {x₁ : X₁} {x₂ : X₂} (xᵣ : Xᵣ x₁ x₂) {y₁ : Y₁} {y₂ : Y₂} (R₁ : r₁ x₁ ≡ᶠ y₁) (R₂ : r₂ x₂ ≡ᶠ y₂)
     {yᵣ : Yᵣ y₁ y₂} (Rᵣ : mvR Yᵣ R₁ R₂ (rᵣ x₁ x₂ xᵣ) ≡ᶠ yᵣ)
   → sᵣ x₁ x₂ xᵣ ≡ mvR Wᵣ (pth t₁ r₁ E₁ x₁ R₁) (pth t₂ r₂ E₂ x₂ R₂) (tᵣ y₁ y₂ yᵣ)
L1 Xᵣ Yᵣ Wᵣ sᵣ t₁ t₂ tᵣ r₁ r₂ rᵣ reflᶠ reflᶠ reflᶠ xᵣ reflᶠ reflᶠ reflᶠ = refl

-- The factorisation, by its type only.
opaque
  eO : dX ∘ Next.κ (tower zero) ≈s Ψ ∘ rst
  eO = Fac.e

------------------------------------------------------------------------
-- At any model.

module VrM {Ob : Set} (H : Ob → Ob → Set) (m : (a b c : Ob) → H b c → H a b → H a c)
           (Q : Ob → ⊤ → Set)
           (F : (a b : Ob) → H a b → RCo.Fam Ob Q a b)
           (φ : (a b c : Ob) (g : H b c) (f : H a b)
              → F a c (m a b c g f) ≡ RCo.famcomp Ob Q a b c (F b c g) (F a b f)) where

  open RelModel H (RCo.Fam Ob Q) m (RCo.famcomp Ob Q) F φ
  open OmegaF Q tt using (ΩC ; ΩS)
  open GenB H m Q F φ using (module AtG)
  open LevelZeroTransport.Tr H m Q F φ using (grV)
  open Wd H m Q F φ using (Wrd ; fstWrd)
  open RootR H m Q F φ using (W₁ε ; W₂ε ; Wᵣε)

  -- rst's readings at the one-model word points, and over them.
  opaque
    unfolding lazyᶠ

    rst₁ : (γ₁ : I₁.⟦ Ξ ⟧C) (w : Wrd zero) (x : Ob) (h : H x (fstWrd zero w)) (z : Ob) (k : H z x)
         → I₁.⟦ rst ⟧S (W0.G₁.W⁰ H m Q F φ {Ξ} γ₁ (suc (suc zero)) ((w , x , h) , z , k))
           ≡ᶠ (W₁ε ((w , x , h) , z , k) , (λ a b e g f → snd γ₁ a b e g f z))
    rst₁ γ₁ w x h z k = reflᶠ

    rst₂ : (γ₂ : I₂.⟦ Ξ ⟧C) (w : Wrd zero) (x : Ob) (h : H x (fstWrd zero w)) (z : Ob) (k : H z x)
         → I₂.⟦ rst ⟧S (W0.G₂.W⁰ H m Q F φ {Ξ} γ₂ (suc (suc zero)) ((w , x , h) , z , k))
           ≡ᶠ (W₂ε ((w , x , h) , z , k) , (λ a b e g f → snd γ₂ a b e g f z))
    rst₂ γ₂ w x h z k = reflᶠ

  opaque
    unfolding lazyᶠ rst₁ rst₂

    rstᵣ : {γ₁ : I₁.⟦ Ξ ⟧C} {γ₂ : I₂.⟦ Ξ ⟧C} (γᵣ : ⟦ Ξ ⟧Cᴿ γ₁ γ₂) (ω : ΩC Ξ γ₂)
           (w : Wrd zero) (x : Ob) (h : H x (fstWrd zero w)) (z : Ob) (k : H z x)
         → mvR ⟦ Ŷ₀ ⟧Cᴿ (rst₁ γ₁ w x h z k) (rst₂ γ₂ w x h z k)
               (⟦ rst ⟧Sᴿ (Wd.At.Wᵣ H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) ((w , x , h) , z , k)))
           ≡ᶠ (Wᵣε ((w , x , h) , z , k)
              , λ a₁ a₂ aᵣ b₁ b₂ bᵣ e₁ e₂ eᵣ g₁ g₂ gᵣ f₁ f₂ fᵣ → snd γᵣ a₁ a₂ aᵣ b₁ b₂ bᵣ e₁ e₂ eᵣ g₁ g₂ gᵣ f₁ f₂ fᵣ z z refl)
    rstᵣ γᵣ ω w x h z k = reflᶠ

  -- The V-point at a relational point over the cell-free readings.
  opaque
    vrG : (γ₁ : I₁.⟦ Ξ ⟧C) (γ₂ : I₂.⟦ Ξ ⟧C) (w : Wrd zero) (x : Ob) (h : H x (fstWrd zero w)) (z : Ob) (k : H z x)
          (yᵣ : ⟦ Ŷ₀ ⟧Cᴿ (W₁ε ((w , x , h) , z , k) , (λ a b e g f → snd γ₁ a b e g f z))
                         (W₂ε ((w , x , h) , z , k) , (λ a b e g f → snd γ₂ a b e g f z)))
        → ⟦ V ⟧Cᴿ (I₁.⟦ dX ⟧S (I₁.⟦ Next.κ (tower zero) ⟧S (W0.G₁.W⁰ H m Q F φ {Ξ} γ₁ (suc (suc zero)) ((w , x , h) , z , k))))
                  (I₂.⟦ dX ⟧S (I₂.⟦ Next.κ (tower zero) ⟧S (W0.G₂.W⁰ H m Q F φ {Ξ} γ₂ (suc (suc zero)) ((w , x , h) , z , k))))
    vrG γ₁ γ₂ w x h z k yᵣ =
      mvR ⟦ V ⟧Cᴿ (pth I₁.⟦ Ψ ⟧S I₁.⟦ rst ⟧S I₁.⟦ eO ⟧≈s (W0.G₁.W⁰ H m Q F φ {Ξ} γ₁ (suc (suc zero)) ((w , x , h) , z , k)) (rst₁ γ₁ w x h z k))
                  (pth I₂.⟦ Ψ ⟧S I₂.⟦ rst ⟧S I₂.⟦ eO ⟧≈s (W0.G₂.W⁰ H m Q F φ {Ξ} γ₂ (suc (suc zero)) ((w , x , h) , z , k)) (rst₂ γ₂ w x h z k))
                  (⟦ Ψ ⟧Sᴿ yᵣ)

  -- The path from ⟦ dX ⟧ᴿ (⟦ κ₀ ⟧ᴿ wᵣ) at the canonical word over any
  -- relational point of Ξ.
  opaque
    unfolding vrG

    pvG : {γ₁ : I₁.⟦ Ξ ⟧C} {γ₂ : I₂.⟦ Ξ ⟧C} (γᵣ : ⟦ Ξ ⟧Cᴿ γ₁ γ₂) (ω : ΩC Ξ γ₂)
          (w : Wrd zero) (x : Ob) (h : H x (fstWrd zero w)) (z : Ob) (k : H z x)
          (r' : ⟦ R₀ ⟧Tᴿ (Wᵣε ((w , x , h) , z , k)) (λ a b e g f → snd γ₁ a b e g f z) (λ a b e g f → snd γ₂ a b e g f z))
          (q : (λ a₁ a₂ aᵣ b₁ b₂ bᵣ e₁ e₂ eᵣ g₁ g₂ gᵣ f₁ f₂ fᵣ → snd γᵣ a₁ a₂ aᵣ b₁ b₂ bᵣ e₁ e₂ eᵣ g₁ g₂ gᵣ f₁ f₂ fᵣ z z refl) ≡ r')
        → ⟦ dX ⟧Sᴿ (⟦ Next.κ (tower zero) ⟧Sᴿ (Wd.At.Wᵣ H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) ((w , x , h) , z , k)))
        ≡ vrG γ₁ γ₂ w x h z k (Wᵣε ((w , x , h) , z , k) , r')
    pvG {γ₁} {γ₂} γᵣ ω w x h z k r' q =
        L1 ⟦ Ξ ▷W suc (suc zero) ⟧Cᴿ ⟦ Ŷ₀ ⟧Cᴿ ⟦ V ⟧Cᴿ
           (λ x₁ x₂ xᵣ → ⟦ dX ∘ Next.κ (tower zero) ⟧Sᴿ {x₁} {x₂} xᵣ)
           I₁.⟦ Ψ ⟧S I₂.⟦ Ψ ⟧S (λ y₁ y₂ yᵣ → ⟦ Ψ ⟧Sᴿ {y₁} {y₂} yᵣ)
           I₁.⟦ rst ⟧S I₂.⟦ rst ⟧S (λ x₁ x₂ xᵣ → ⟦ rst ⟧Sᴿ {x₁} {x₂} xᵣ)
           I₁.⟦ eO ⟧≈s I₂.⟦ eO ⟧≈s ⟦ eO ⟧≈sᴿ
           (Wd.At.Wᵣ H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) ((w , x , h) , z , k))
           (rst₁ γ₁ w x h z k) (rst₂ γ₂ w x h z k) (rstᵣ γᵣ ω w x h z k)
      ∙ ap (λ r → vrG γ₁ γ₂ w x h z k (Wᵣε ((w , x , h) , z , k) , r)) q

  ----------------------------------------------------------------------
  -- Step 2: the datum at vrG, spelled from the one-model word points
  -- (it reads no relational point), and TrC.rdV at the canonical word
  -- over any relational point as it, by reflᶠ (TrC.rdV and TrG.ẑ₁, l̂₁
  -- read δᵣ only formally; LevelZero.Step08.L2).

  aG : (γ₁ : I₁.⟦ Ξ ⟧C) (γ₂ : I₂.⟦ Ξ ⟧C) (ω : ΩC Ξ γ₂)
       (w : Wrd zero) (x : Ob) (h : H x (fstWrd zero w)) (z : Ob) (k : H z x)
       (ŵ : Q (I₂.⟦ fstW (suc (suc zero)) ⟧o (W0.G₂.W⁰ H m Q F φ {Ξ} γ₂ (suc (suc zero)) ((w , x , h) , z , k))) tt)
       (c₁ : I₁.⟦ ΠW (suc (suc zero)) (Lvl.B (tower (suc zero))) ⟧T γ₁)
       (yᵣ : ⟦ Ŷ₀ ⟧Cᴿ (W₁ε ((w , x , h) , z , k) , (λ a b e g f → snd γ₁ a b e g f z))
                      (W₂ε ((w , x , h) , z , k) , (λ a b e g f → snd γ₂ a b e g f z)))
     → IdArg
  aG γ₁ γ₂ ω w x h z k ŵ c₁ yᵣ =
    AtG.rdG (homT {a = xV} {b = cV} id yV wxV wcV) sV tV ŝV t̂V grV
            {I₁.⟦ dX ⟧S (I₁.⟦ Next.κ (tower zero) ⟧S (W0.G₁.W⁰ H m Q F φ {Ξ} γ₁ (suc (suc zero)) ((w , x , h) , z , k)))}
            {I₂.⟦ dX ⟧S (I₂.⟦ Next.κ (tower zero) ⟧S (W0.G₂.W⁰ H m Q F φ {Ξ} γ₂ (suc (suc zero)) ((w , x , h) , z , k)))}
            (vrG γ₁ γ₂ w x h z k yᵣ)
            (ΩS dX (ΩS (Next.κ (tower zero)) (WΩ.At.Wω* H m Q F φ (suc (suc zero)) (W0.G₂.W⁰ H m Q F φ {Ξ} γ₂ (suc (suc zero)) ((w , x , h) , z , k)) ω ŵ)))
            (coeᶠ (hap (apᶠ (λ K (γ : Σ (I₁.⟦ 𝒞C (ε ▷W suc zero) ⟧C) I₁.⟦ bodyα [ 𝒞p (ε ▷W suc zero) ]T ⟧T) → K (fst γ)) I₁.⟦ eK ⟧≈)
                       (I₁.⟦ Next.κ (tower zero) ⟧S (W0.G₁.W⁰ H m Q F φ {Ξ} γ₁ (suc (suc zero)) ((w , x , h) , z , k))
                       , I₁.⟦ Next.u (tower zero) ⟧t (W0.G₁.W⁰ H m Q F φ {Ξ} γ₁ (suc (suc zero)) ((w , x , h) , z , k))))
                  (I₁.⟦ Next.u (tower zero) ⟧t (W0.G₁.W⁰ H m Q F φ {Ξ} γ₁ (suc (suc zero)) ((w , x , h) , z , k))))
            (coeᶠ (hap I₁.⟦ e' ⟧≈ (I₁.⟦ Next.κ (tower zero) ⟧S (W0.G₁.W⁰ H m Q F φ {Ξ} γ₁ (suc (suc zero)) ((w , x , h) , z , k))
                                  , I₁.⟦ Next.u (tower zero) ⟧t (W0.G₁.W⁰ H m Q F φ {Ξ} γ₁ (suc (suc zero)) ((w , x , h) , z , k))))
                  (W0.G₁.ap⁰ H m Q F φ γ₁ (suc (suc zero)) (Lvl.B (tower (suc zero))) c₁ ((w , x , h) , z , k)))
