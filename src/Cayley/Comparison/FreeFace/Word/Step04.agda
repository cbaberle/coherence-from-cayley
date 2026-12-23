{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- Restricting a cell to the words through an object, then reading it at a
-- word, gives the cell's value at the longer word.
--
-- The restriction is the substitution r of Support.Factorisation.
--
-- At a level L, over a point of Next.Ξ L with a next cell c and the
-- base object x, at a canonical word wd of length m and a letter h:
--
--   ellβ      ll (liftW m s) eh (appL m s r) ≅ d,
--             Support.Factorisation.ed₂'s middle step (llβ, appLβ);
--   IC        one model (Word.Step02's words): ap⁰ m B_R (⟦ r ⟧ γ) wd h₀
--             ≅ᶠ ap⁰ (suc m) B′ c (wd , x , h), by AL⁰ at s, ll, ellβ,
--             d's coercion, the reading of ι′, AL⁰ at Pk and tk's
--             coercion.
------------------------------------------------------------------------

module Cayley.Comparison.FreeFace.Word.Step04 where

open import Cayley.Foundations.Prelude
open import Cayley.Correctness.Syntax.Base using (module Syntax ; _≡ᶠ_ ; reflᶠ ; coeᶠ ; apᶠ ; symᶠ ; trᶠ ; hap)
open Syntax
open import Cayley.Correctness.Syntax.Conversions renaming (_≅∙_ to _≅∙ˢ_)
open import Cayley.Correctness.Translation.Words using (ℕᵉ ; zero ; suc ; _▷W_ ; fstW ; ΠW ; liftW ; ΠS)
open import Cayley.Correctness.Translation.CanonicalSubstitution using (wkW)
open import Cayley.Correctness.Translation.Application using (appL ; ll)
open import Cayley.Correctness.Translation.JExtension using (module JExt)
open import Cayley.Correctness.Translation.PulledBackTelescope using (y')
open import Cayley.Correctness.Translation.Tower using (Lvl ; module Lvl ; module Next)
open import Cayley.Correctness.Evaluation.Generic using (_≅ᶠ_ ; hᶠ ; coe≅ᶠ ; ≡→≅ᶠ ; ≅→≡ᶠ ; ≅ᶠ-sym)
open import Cayley.Correctness.Evaluation.Restriction using (pairᶠ ; apˢᶠ)
import Cayley.Recursion.Step as RCo
open import Cayley.Comparison.FreeFace.Generic.Step01 using (module Wd)
open import Cayley.Comparison.FreeFace.Generic.Step03 using (_≅∙_)
open import Cayley.Comparison.FreeFace.Word.Step02 using (module W0)
import Cayley.Comparison.Support.Factorisation as HF
open import Cayley.Comparison.Support.WordLambda using (llβ ; appLβ)
open import Cayley.Correctness.Syntax.RelationalModel using (module RelModel ; hap5 ; coeT ; TmR)
open import Cayley.Comparison.CayleySide.LetterContraction using (module Letters)
open import Cayley.Comparison.CayleySide.PointwiseGeneric using (module Pointwise)
open import Cayley.Comparison.FreeFace.Generic.Step03 using (module Rd ; pairᴿ)
open import Cayley.Comparison.FreeFace.Generic.Step04 using (module Ap)
import Cayley.Comparison.FreeFace.Generic.Step02 as GFF

-- The restriction applied to the word and the letter (named once, so
-- that every reading of it shares one elaboration).
LL : (L : Lvl) → Tm (Next.Ξ' L ▷o ▷W Lvl.m L ▷ hom (JExt.yW (y' (Next.b L)) (Lvl.m L)) (fstW (Lvl.m L))) _
LL L = ll (liftW (Lvl.m L) (Next.s L)) (HF.AtL.N3.eh L) (appL (Lvl.m L) (Next.s L) (HF.AtL.r L))

-- A term's type, as declared (to pin the type of a term met through a
-- coercion).
tyOf : {Γ : Con} {A : Ty Γ} → Tm Γ A → Ty Γ
tyOf {A = A} _ = A

-- The β-step of the restriction (Support.Factorisation.ed₂).
ellβ : (L : Lvl) → LL L ≅ Next.d L
ellβ L = llβ (liftW (Lvl.m L) (Next.s L)) (HF.AtL.N3.eh L) (appL (Lvl.m L) (Next.s L) (HF.AtL.r L)) (Next.d L)
             (sym≈ (HF.AtL.N3.eDs L))
             (appLβ (Lvl.m L) (Next.s L) (HF.AtL.r L) (lam (Next.d L))
                    (tr≈ (ΠS (HF.AtL.N3.eh L)) (ΠC₂ (sym≈ (HF.AtL.N3.eDs L)))) ≅coe)

module RC {Ob : Set} (H : Ob → Ob → Set) (m : (a b c : Ob) → H b c → H a b → H a c)
          (Q : Ob → ⊤ → Set)
          (F : (a b : Ob) → H a b → RCo.Fam Ob Q a b)
          (φ : (a b c : Ob) (g : H b c) (f : H a b)
             → F a c (m a b c g f) ≡ RCo.famcomp Ob Q a b c (F b c g) (F a b f)) where

  open Wd H m Q F φ using (Wrd ; fstWrd)
  open RelModel H (RCo.Fam Ob Q) m (RCo.famcomp Ob Q) F φ
  open Letters H (RCo.Fam Ob Q) m (RCo.famcomp Ob Q) F φ using (Fᴿ ; rᴿ)
  open Pointwise H m Q F φ using (module Ω)
  open Ω using (ΩC)
  module WA = Wd.At H m Q F φ
  module FG = GFF.FF H m Q F φ

  ----------------------------------------------------------------------
  -- One model.

  module IC (K : Ob → Ob → Set) (mK : (a b c : Ob) → K b c → K a b → K a c)
            (lam' : (a b : Ob) → H a b → K a b) where

    module GG = W0.G H m Q F φ K mK lam'
    module I = GG.I

    -- A syntactic ≅, read at a point.
    ≅I : {Γ : Con} {A B : Ty Γ} {s : Tm Γ A} {t' : Tm Γ B} → s ≅ t' → (γ : I.⟦ Γ ⟧C) → I.⟦ s ⟧t γ ≅ᶠ I.⟦ t' ⟧t γ
    ≅I (e ,≅ p) γ = ≅ᶠ-sym (coe≅ᶠ (hap I.⟦ e ⟧≈ γ) _) ≅∙ ≡→≅ᶠ (apᶠ (λ f → f γ) I.⟦ p ⟧≈t)

    -- A function at ≅ᶠ arguments (by K, through the point equality).
    appK : {X : Set} (P : X → Set) (C : (x : X) → P x → Set) {x x' : X} → x ≡ᶠ x'
         → (f : (a : P x) → C x a) (f' : (a : P x') → C x' a) → f ≅ᶠ f'
         → (a : P x) (a' : P x') → a ≅ᶠ a' → f a ≅ᶠ f' a'
    appK P C reflᶠ f .f (hᶠ reflᶠ reflᶠ) a .a (hᶠ reflᶠ reflᶠ) = hᶠ reflᶠ reflᶠ

    -- The variable of cc, read at a point.
    ccI : {Γ : Con} {A B : Ty Γ} (d : A ≈ B) (γ : I.⟦ Γ ⟧C) (a : I.⟦ A ⟧T γ) → snd (I.⟦ cc d ⟧S (γ , a)) ≅ᶠ a
    ccI {A = A} d γ a = coe≅ᶠ (hap I.⟦ []≈ {σ = wk {A = A}} d ⟧≈ (γ , a)) a

    module At (L : Lvl) (ξ₀ : I.⟦ Next.Ξ L ⟧C) (c : I.⟦ Next.K' L ⟧T ξ₀) (x : Ob)
              (wd : Wrd (Lvl.m L)) (h : H x (fstWrd (Lvl.m L) wd)) where

      γ : I.⟦ Next.Ξ' L ▷o ⟧C
      γ = (ξ₀ , c) , x

      -- The base object of the chain at the word.
      yx : I.⟦ JExt.yW (y' (Next.b L)) (Lvl.m L) ⟧o (GG.W⁰ γ (Lvl.m L) wd) ≡ᶠ x
      yx = trᶠ (GG.wkO⁰ γ (y' (Next.b L)) (Lvl.m L) wd) (apˢᶠ (λ o → I.⟦ o [ Next.s L ]o ⟧o γ) (Lvl.yl L))

      h₀ : I.⟦ hom (JExt.yW (y' (Next.b L)) (Lvl.m L)) (fstW (Lvl.m L)) ⟧T (GG.W⁰ γ (Lvl.m L) wd)
      h₀ = coeᶠ (apᶠ (λ o → K o (I.⟦ fstW (Lvl.m L) ⟧o (GG.W⁰ γ (Lvl.m L) wd))) (symᶠ yx)) (GG.lt⁰ γ (Lvl.m L) wd x h)

      ι'R : I.⟦ Next.ι' L ⟧S (GG.W⁰ γ (Lvl.m L) wd , h₀) ≡ᶠ GG.W⁰ γ (suc (Lvl.m L)) (wd , x , h)
      ι'R = pairᶠ (pairᶠ reflᶠ (≡→≅ᶠ yx))
                  (coe≅ᶠ (apᶠ (λ o → K o (I.⟦ fstW (Lvl.m L) ⟧o (GG.W⁰ γ (Lvl.m L) wd))) (symᶠ yx)) (GG.lt⁰ γ (Lvl.m L) wd x h))

      pt : I.⟦ Next.Ξ' L ▷o ▷W Lvl.m L ▷ hom (JExt.yW (y' (Next.b L)) (Lvl.m L)) (fstW (Lvl.m L)) ⟧C
      pt = GG.W⁰ γ (Lvl.m L) wd , h₀

      -- d₀ at pt: the next cell at the word through x.
      sE : I.⟦ Next.d₀ L ⟧t pt ≅ᶠ GG.ap⁰ ξ₀ (suc (Lvl.m L)) (Next.B' L) c (wd , x , h)
      sE = apd≅ (I.⟦ appL (suc (Lvl.m L)) (Next.Pk L) (Next.tk L) ⟧t) ι'R
         ≅∙ GG.AL⁰ (Next.Pk L) γ (suc (Lvl.m L)) (Next.B' L) (Next.tk L) (wd , x , h)
         ≅∙ GG.ap⁰≅ (suc (Lvl.m L)) (Next.B' L) (I.⟦ Next.tk L ⟧t γ) c (wd , x , h) reflᶠ (≅I {s = Next.tk L} {t' = vz [ wko ]t} ≅coe γ)
        where
          apd≅ : {A : Set} {B : A → Set} (f : (a : A) → B a) {a a' : A} → a ≡ᶠ a' → f a ≅ᶠ f a'
          apd≅ f reflᶠ = hᶠ reflᶠ reflᶠ

      sD : I.⟦ Next.d L ⟧t pt ≅ᶠ I.⟦ Next.d₀ L ⟧t pt
      sD = ≅I {A = tyOf (Next.d L)} {s = Next.d L} {t' = Next.d₀ L} ≅coe pt

      sC : I.⟦ LL L ⟧t pt
         ≅ᶠ I.⟦ Next.d L ⟧t pt
      sC = ≅I {B = tyOf (Next.d L)} (ellβ L) pt

      h₀' : _
      h₀' = snd (I.⟦ cc (HF.AtL.N3.eh L) ⟧S pt)

      sB : I.⟦ appL (Lvl.m L) (Next.s L) (HF.AtL.r L) ⟧t (GG.W⁰ γ (Lvl.m L) wd) h₀'
         ≅ᶠ I.⟦ LL L ⟧t pt
      sB = hᶠ reflᶠ reflᶠ

      -- The restriction at the word, as a function of the letter.
      BR : Ty (Next.Ξ L ▷o ▷W Lvl.m L)
      BR = Π (hom (JExt.yW (y' (HF.AtL.b⁻ L)) (Lvl.m L)) (fstW (Lvl.m L))) (HF.AtL.T₀ L)

      sA : (hR : I.⟦ hom (JExt.yW (y' (HF.AtL.b⁻ L)) (Lvl.m L)) (fstW (Lvl.m L)) ⟧T (GG.W⁰ (ξ₀ , x) (Lvl.m L) wd))
         → hR ≅ᶠ lam' x (fstWrd (Lvl.m L) wd) h
         → GG.ap⁰ (ξ₀ , x) (Lvl.m L) BR (I.⟦ HF.AtL.r L ⟧t γ) wd hR
         ≅ᶠ I.⟦ appL (Lvl.m L) (Next.s L) (HF.AtL.r L) ⟧t (GG.W⁰ γ (Lvl.m L) wd) h₀'
      sA hR eR =
        appK (λ p → I.⟦ hom (JExt.yW (y' (HF.AtL.b⁻ L)) (Lvl.m L)) (fstW (Lvl.m L)) ⟧T p)
             (λ p a → I.⟦ HF.AtL.T₀ L ⟧T (p , a))
             (symᶠ (GG.L⁰ (Next.s L) γ (Lvl.m L) wd))
             (GG.ap⁰ (ξ₀ , x) (Lvl.m L) BR (I.⟦ HF.AtL.r L ⟧t γ) wd)
             (I.⟦ appL (Lvl.m L) (Next.s L) (HF.AtL.r L) ⟧t (GG.W⁰ γ (Lvl.m L) wd))
             (≅ᶠ-sym (GG.AL⁰ (Next.s L) γ (Lvl.m L) BR (HF.AtL.r L) wd))
             hR h₀'
             (eR ≅∙ ≅ᶠ-sym (coe≅ᶠ (apᶠ (K x) (GG.f⁰ γ (Lvl.m L) wd)) (lam' x (fstWrd (Lvl.m L) wd) h))
                 ≅∙ ≅ᶠ-sym (coe≅ᶠ (apᶠ (λ o → K o (I.⟦ fstW (Lvl.m L) ⟧o (GG.W⁰ γ (Lvl.m L) wd))) (symᶠ yx))
                                  (GG.lt⁰ γ (Lvl.m L) wd x h))
                 ≅∙ ≅ᶠ-sym (ccI (HF.AtL.N3.eh L) (GG.W⁰ γ (Lvl.m L) wd) h₀))

      -- The restriction at the canonical word, at a letter from x, is the
      -- next cell at the word through x.
      ichain : (hR : I.⟦ hom (JExt.yW (y' (HF.AtL.b⁻ L)) (Lvl.m L)) (fstW (Lvl.m L)) ⟧T (GG.W⁰ (ξ₀ , x) (Lvl.m L) wd))
             → hR ≅ᶠ lam' x (fstWrd (Lvl.m L) wd) h
             → GG.ap⁰ (ξ₀ , x) (Lvl.m L) BR (I.⟦ HF.AtL.r L ⟧t γ) wd hR
             ≅ᶠ GG.ap⁰ ξ₀ (suc (Lvl.m L)) (Next.B' L) c (wd , x , h)
      ichain hR eR = sA hR eR ≅∙ sB ≅∙ sC ≅∙ sD ≅∙ sE

  ----------------------------------------------------------------------
  -- The relational reading.

  -- A syntactic ≅, read at a relational point.
  ≅R : {Γ : Con} {A B : Ty Γ} {s : Tm Γ A} {t' : Tm Γ B} → s ≅ t'
     → {γ₁ : I₁.⟦ Γ ⟧C} {γ₂ : I₂.⟦ Γ ⟧C} (γᵣ : ⟦ Γ ⟧Cᴿ γ₁ γ₂) → ⟦ s ⟧tᴿ γᵣ ≅ᶠ ⟦ t' ⟧tᴿ γᵣ
  ≅R {Γ} {A} {B} {s} {t'} (e ,≅ p) {γ₁} {γ₂} γᵣ =
      ≅ᶠ-sym (coe≅ᶠ (hap5 ⟦ e ⟧≈ᴿ γ₁ γ₂ γᵣ (I₁.⟦ s ⟧t γ₁) (I₂.⟦ s ⟧t γ₂)) (⟦ s ⟧tᴿ γᵣ))
    ≅∙ gen I₁.⟦ p ⟧≈t I₂.⟦ p ⟧≈t ⟦ p ⟧≈tᴿ
    where
      gen : {f₁ g₁ : (x : I₁.⟦ Γ ⟧C) → I₁.⟦ B ⟧T x} {f₂ g₂ : (x : I₂.⟦ Γ ⟧C) → I₂.⟦ B ⟧T x}
            (P₁ : f₁ ≡ᶠ g₁) (P₂ : f₂ ≡ᶠ g₂)
            {k : TmR ⟦ Γ ⟧Cᴿ (λ x₁ x₂ xᵣ → ⟦ B ⟧Tᴿ xᵣ) f₁ f₂} {k' : TmR ⟦ Γ ⟧Cᴿ (λ x₁ x₂ xᵣ → ⟦ B ⟧Tᴿ xᵣ) g₁ g₂}
          → coeT {R = λ x₁ x₂ xᵣ → ⟦ B ⟧Tᴿ xᵣ} P₁ P₂ k ≡ᶠ k' → k γ₁ γ₂ γᵣ ≅ᶠ k' γ₁ γ₂ γᵣ
      gen reflᶠ reflᶠ reflᶠ = hᶠ reflᶠ reflᶠ

  ≅I₁ : {Γ : Con} {A B : Ty Γ} {s : Tm Γ A} {t' : Tm Γ B} → s ≅ t' → (γ : I₁.⟦ Γ ⟧C) → I₁.⟦ s ⟧t γ ≅ᶠ I₁.⟦ t' ⟧t γ
  ≅I₁ (e ,≅ p) γ = ≅ᶠ-sym (coe≅ᶠ (hap I₁.⟦ e ⟧≈ γ) _) ≅∙ ≡→≅ᶠ (apᶠ (λ f → f γ) I₁.⟦ p ⟧≈t)

  ≅I₂ : {Γ : Con} {A B : Ty Γ} {s : Tm Γ A} {t' : Tm Γ B} → s ≅ t' → (γ : I₂.⟦ Γ ⟧C) → I₂.⟦ s ⟧t γ ≅ᶠ I₂.⟦ t' ⟧t γ
  ≅I₂ (e ,≅ p) γ = ≅ᶠ-sym (coe≅ᶠ (hap I₂.⟦ e ⟧≈ γ) _) ≅∙ ≡→≅ᶠ (apᶠ (λ f → f γ) I₂.⟦ p ⟧≈t)

  apˢ≅ : {A : SSet} {B : A → Set} (f : (x : A) → B x) {x y : A} → x ≡ˢ y → f x ≅ᶠ f y
  apˢ≅ f reflˢ = hᶠ reflᶠ reflᶠ

  apd3 : {X₁ X₂ : Set} {Xᵣ : X₁ → X₂ → Set} {C : (a : X₁) (b : X₂) → Xᵣ a b → Set}
         (f : (a : X₁) (b : X₂) (c : Xᵣ a b) → C a b c) {a a' : X₁} {b b' : X₂} {c : Xᵣ a b} {c' : Xᵣ a' b'}
       → a ≡ᶠ a' → b ≡ᶠ b' → c ≅ᶠ c' → f a b c ≅ᶠ f a' b' c'
  apd3 f reflᶠ reflᶠ (hᶠ reflᶠ reflᶠ) = hᶠ reflᶠ reflᶠ

  Fᴿc : {x₁ x₂ x₁' x₂' y₁ y₂ : Ob} {p : x₁ ≡ x₂} {p' : x₁' ≡ x₂'} {q : y₁ ≡ y₂} {u : H x₁ y₁} {u' : H x₁' y₁}
      → x₁ ≡ᶠ x₁' → x₂ ≡ᶠ x₂' → p ≅ᶠ p' → u ≅ᶠ u' → Fᴿ p q u ≅ᶠ Fᴿ p' q u'
  Fᴿc reflᶠ reflᶠ (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) = hᶠ reflᶠ reflᶠ

  rᴿc : {x₁ x₂ x₁' x₂' y₁ y₂ : Ob} {p : x₁ ≡ x₂} {p' : x₁' ≡ x₂'} {q : y₁ ≡ y₂} {u : H x₁ y₁} {u' : H x₁' y₁}
      → x₁ ≡ᶠ x₁' → x₂ ≡ᶠ x₂' → p ≅ᶠ p' → u ≅ᶠ u' → rᴿ p q u ≅ᶠ rᴿ p' q u'
  rᴿc reflᶠ reflᶠ (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) = hᶠ reflᶠ reflᶠ

  Fᴿc2 : {x₁ x₂ x₁' x₂' y₁ y₂ y₁' y₂' : Ob} {p : x₁ ≡ x₂} {p' : x₁' ≡ x₂'} {q : y₁ ≡ y₂} {q' : y₁' ≡ y₂'}
          {u : H x₁ y₁} {u' : H x₁' y₁'}
        → x₁ ≡ᶠ x₁' → x₂ ≡ᶠ x₂' → y₁ ≡ᶠ y₁' → y₂ ≡ᶠ y₂' → p ≅ᶠ p' → q ≅ᶠ q' → u ≅ᶠ u' → Fᴿ p q u ≅ᶠ Fᴿ p' q' u'
  Fᴿc2 reflᶠ reflᶠ reflᶠ reflᶠ (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) = hᶠ reflᶠ reflᶠ

  rᴿc2 : {x₁ x₂ x₁' x₂' y₁ y₂ y₁' y₂' : Ob} {p : x₁ ≡ x₂} {p' : x₁' ≡ x₂'} {q : y₁ ≡ y₂} {q' : y₁' ≡ y₂'}
          {u : H x₁ y₁} {u' : H x₁' y₁'}
        → x₁ ≡ᶠ x₁' → x₂ ≡ᶠ x₂' → y₁ ≡ᶠ y₁' → y₂ ≡ᶠ y₂' → p ≅ᶠ p' → q ≅ᶠ q' → u ≅ᶠ u' → rᴿ p q u ≅ᶠ rᴿ p' q' u'
  rᴿc2 reflᶠ reflᶠ reflᶠ reflᶠ (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) = hᶠ reflᶠ reflᶠ

  ccI₁ : {Γ : Con} {A B : Ty Γ} (d : A ≈ B) (γ : I₁.⟦ Γ ⟧C) (a : I₁.⟦ A ⟧T γ) → snd (I₁.⟦ cc d ⟧S (γ , a)) ≅ᶠ a
  ccI₁ {A = A} d γ a = coe≅ᶠ (hap I₁.⟦ []≈ {σ = wk {A = A}} d ⟧≈ (γ , a)) a

  ccI₂ : {Γ : Con} {A B : Ty Γ} (d : A ≈ B) (γ : I₂.⟦ Γ ⟧C) (a : I₂.⟦ A ⟧T γ) → snd (I₂.⟦ cc d ⟧S (γ , a)) ≅ᶠ a
  ccI₂ {A = A} d γ a = coe≅ᶠ (hap I₂.⟦ []≈ {σ = wk {A = A}} d ⟧≈ (γ , a)) a

  ccIᵣ : {Γ : Con} {A B : Ty Γ} (d : A ≈ B) {γ₁ : I₁.⟦ Γ ⟧C} {γ₂ : I₂.⟦ Γ ⟧C} (γᵣ : ⟦ Γ ⟧Cᴿ γ₁ γ₂)
         {a₁ : I₁.⟦ A ⟧T γ₁} {a₂ : I₂.⟦ A ⟧T γ₂} (aᵣ : ⟦ A ⟧Tᴿ γᵣ a₁ a₂)
       → snd (⟦ cc d ⟧Sᴿ {γ₁ , a₁} {γ₂ , a₂} (γᵣ , aᵣ)) ≅ᶠ aᵣ
  ccIᵣ {A = A} d {γ₁} {γ₂} γᵣ {a₁} {a₂} aᵣ =
    coe≅ᶠ (hap5 ⟦ []≈ {σ = wk {A = A}} d ⟧≈ᴿ (γ₁ , a₁) (γ₂ , a₂) (γᵣ , aᵣ) a₁ a₂) aᵣ

  -- A relational function at ≅ᶠ arguments, over ≅ᶠ points.
  appKR : {Γ : Con} (A : Ty Γ) (C : Ty (Γ ▷ A))
          {p₁ p₁' : I₁.⟦ Γ ⟧C} {p₂ p₂' : I₂.⟦ Γ ⟧C} {pᵣ : ⟦ Γ ⟧Cᴿ p₁ p₂} {pᵣ' : ⟦ Γ ⟧Cᴿ p₁' p₂'}
        → p₁ ≡ᶠ p₁' → p₂ ≡ᶠ p₂' → pᵣ ≅ᶠ pᵣ'
        → {f₁ : I₁.⟦ Π A C ⟧T p₁} {f₁' : I₁.⟦ Π A C ⟧T p₁'} {f₂ : I₂.⟦ Π A C ⟧T p₂} {f₂' : I₂.⟦ Π A C ⟧T p₂'}
        → f₁ ≅ᶠ f₁' → f₂ ≅ᶠ f₂'
        → (φ' : ⟦ Π A C ⟧Tᴿ pᵣ f₁ f₂) (φ'' : ⟦ Π A C ⟧Tᴿ pᵣ' f₁' f₂') → φ' ≅ᶠ φ''
        → {a₁ : I₁.⟦ A ⟧T p₁} {a₁' : I₁.⟦ A ⟧T p₁'} {a₂ : I₂.⟦ A ⟧T p₂} {a₂' : I₂.⟦ A ⟧T p₂'}
          {aᵣ : ⟦ A ⟧Tᴿ pᵣ a₁ a₂} {aᵣ' : ⟦ A ⟧Tᴿ pᵣ' a₁' a₂'}
        → a₁ ≅ᶠ a₁' → a₂ ≅ᶠ a₂' → aᵣ ≅ᶠ aᵣ' → φ' a₁ a₂ aᵣ ≅ᶠ φ'' a₁' a₂' aᵣ'
  appKR A C reflᶠ reflᶠ (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) φ' .φ' (hᶠ reflᶠ reflᶠ)
        (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) = hᶠ reflᶠ reflᶠ

  module FAt {Γ : Con} {γ₁ : I₁.⟦ Γ ⟧C} {γ₂ : I₂.⟦ Γ ⟧C} (γᵣ : ⟦ Γ ⟧Cᴿ γ₁ γ₂) (ω : ΩC Γ γ₂) where

    module A = WA γᵣ ω
    module FA = FG.AtF γᵣ ω

    -- The first object of a canonical word, relationally.
    fstR : (j : ℕᵉ) (wd : Wrd j) → ⟦ fstW j ⟧oᴿ {A.W₁ j wd} {A.W₂ j wd} (A.Wᵣ j wd) ≅ᶠ refl {x = fstWrd j wd}
    fstR zero    (a , b , c , g , f) = hᶠ reflᶠ reflᶠ
    fstR (suc j) (wd , x , h)        = hᶠ reflᶠ reflᶠ

    f₂ : (j : ℕᵉ) (wd : Wrd j) → I₂.⟦ fstW j ⟧o (A.W₂ j wd) ≡ᶠ fstWrd j wd
    f₂ zero    (a , b , c , g , f) = reflᶠ
    f₂ (suc j) (wd , x , h)        = reflᶠ

    o₁ : (y : Obj Γ) (j : ℕᵉ) (wd : Wrd j) → I₁.⟦ y [ wkW j ]o ⟧o (A.W₁ j wd) ≡ᶠ I₁.⟦ y ⟧o γ₁
    o₁ y zero    (a , b , c , g , f) = reflᶠ
    o₁ y (suc j) (wd , x , h)        = o₁ y j wd

    o₂ : (y : Obj Γ) (j : ℕᵉ) (wd : Wrd j) → I₂.⟦ y [ wkW j ]o ⟧o (A.W₂ j wd) ≡ᶠ I₂.⟦ y ⟧o γ₂
    o₂ y zero    (a , b , c , g , f) = reflᶠ
    o₂ y (suc j) (wd , x , h)        = o₂ y j wd

    oᵣ : (y : Obj Γ) (j : ℕᵉ) (wd : Wrd j) → ⟦ y [ wkW j ]o ⟧oᴿ {A.W₁ j wd} {A.W₂ j wd} (A.Wᵣ j wd) ≅ᶠ ⟦ y ⟧oᴿ γᵣ
    oᵣ y zero    (a , b , c , g , f) = hᶠ reflᶠ reflᶠ
    oᵣ y (suc j) (wd , x , h)        = oᵣ y j wd

    -- apᴿ at ≅ᶠ cells.
    apᴿc : (j : ℕᵉ) (B : Ty (Γ ▷W j)) {c₁ c₁' : I₁.⟦ ΠW j B ⟧T γ₁} {c₂ c₂' : I₂.⟦ ΠW j B ⟧T γ₂}
           {cᵣ : ⟦ ΠW j B ⟧Tᴿ γᵣ c₁ c₂} {cᵣ' : ⟦ ΠW j B ⟧Tᴿ γᵣ c₁' c₂'}
         → c₁ ≡ᶠ c₁' → c₂ ≡ᶠ c₂' → cᵣ ≅ᶠ cᵣ' → (wd : Wrd j) → FA.apᴿ j B cᵣ wd ≅ᶠ FA.apᴿ j B cᵣ' wd
    apᴿc j B reflᶠ reflᶠ (hᶠ reflᶠ reflᶠ) wd = hᶠ reflᶠ reflᶠ

  -- The relational chain: at a relational next cell cᵣ.
  module RCh (L : Lvl) {ξ₁ : I₁.⟦ Next.Ξ L ⟧C} {ξ₂ : I₂.⟦ Next.Ξ L ⟧C} (ξᵣ : ⟦ Next.Ξ L ⟧Cᴿ ξ₁ ξ₂) (ξω : ΩC (Next.Ξ L) ξ₂)
             {c₁ : I₁.⟦ Next.K' L ⟧T ξ₁} {c₂ : I₂.⟦ Next.K' L ⟧T ξ₂} (cᵣ : ⟦ Next.K' L ⟧Tᴿ ξᵣ c₁ c₂)
             (č : Ω.ΩT (Next.K' L) ξω c₂) (x : Ob) (ŵx : Q x tt)
             (wd : Wrd (Lvl.m L)) (h : H x (fstWrd (Lvl.m L) wd)) where

    γᵣ : ⟦ Next.Ξ' L ▷o ⟧Cᴿ ((ξ₁ , c₁) , x) ((ξ₂ , c₂) , x)
    γᵣ = (ξᵣ , cᵣ) , refl

    γω : ΩC (Next.Ξ' L ▷o) ((ξ₂ , c₂) , x)
    γω = (ξω , č) , ŵx

    module A = FAt {Next.Ξ' L ▷o} {(ξ₁ , c₁) , x} {(ξ₂ , c₂) , x} γᵣ γω
    module B = FAt {Next.Ξ L ▷o} {ξ₁ , x} {ξ₂ , x} (ξᵣ , refl {x = x}) (ξω , ŵx)
    module C = FAt {Next.Ξ L} {ξ₁} {ξ₂} ξᵣ ξω

    yx₁ : I₁.⟦ (JExt.yW (y' (Next.b L)) (Lvl.m L)) ⟧o (A.A.W₁ (Lvl.m L) wd) ≡ᶠ x
    yx₁ = trᶠ (A.o₁ (y' (Next.b L)) (Lvl.m L) wd) (apˢᶠ (λ o → I₁.⟦ o [ Next.s L ]o ⟧o ((ξ₁ , c₁) , x)) (Lvl.yl L))

    yx₂ : I₂.⟦ (JExt.yW (y' (Next.b L)) (Lvl.m L)) ⟧o (A.A.W₂ (Lvl.m L) wd) ≡ᶠ x
    yx₂ = trᶠ (A.o₂ (y' (Next.b L)) (Lvl.m L) wd) (apˢᶠ (λ o → I₂.⟦ o [ Next.s L ]o ⟧o ((ξ₂ , c₂) , x)) (Lvl.yl L))

    yxᵣ : ⟦ (JExt.yW (y' (Next.b L)) (Lvl.m L)) ⟧oᴿ (A.A.Wᵣ (Lvl.m L) wd) ≅ᶠ refl {x = x}
    yxᵣ = A.oᵣ (y' (Next.b L)) (Lvl.m L) wd ≅∙ apˢ≅ (λ o → ⟦ o [ Next.s L ]o ⟧oᴿ γᵣ) (Lvl.yl L)

    h₁₀ : H (I₁.⟦ (JExt.yW (y' (Next.b L)) (Lvl.m L)) ⟧o (A.A.W₁ (Lvl.m L) wd)) (I₁.⟦ fstW (Lvl.m L) ⟧o (A.A.W₁ (Lvl.m L) wd))
    h₁₀ = coeᶠ (apᶠ (λ o → H o (I₁.⟦ fstW (Lvl.m L) ⟧o (A.A.W₁ (Lvl.m L) wd))) (symᶠ yx₁)) (A.A.lt (Lvl.m L) wd x h)

    ptᵣ : ⟦ Next.Ξ' L ▷o ▷W (Lvl.m L) ▷ hom (JExt.yW (y' (Next.b L)) (Lvl.m L)) (fstW (Lvl.m L)) ⟧Cᴿ (A.A.W₁ (Lvl.m L) wd , h₁₀)
            (A.A.W₂ (Lvl.m L) wd , Fᴿ (⟦ (JExt.yW (y' (Next.b L)) (Lvl.m L)) ⟧oᴿ (A.A.Wᵣ (Lvl.m L) wd)) (⟦ fstW (Lvl.m L) ⟧oᴿ (A.A.Wᵣ (Lvl.m L) wd)) h₁₀)
    ptᵣ = A.A.Wᵣ (Lvl.m L) wd , rᴿ (⟦ (JExt.yW (y' (Next.b L)) (Lvl.m L)) ⟧oᴿ (A.A.Wᵣ (Lvl.m L) wd)) (⟦ fstW (Lvl.m L) ⟧oᴿ (A.A.Wᵣ (Lvl.m L) wd)) h₁₀

    h₁≅ : h₁₀ ≅ᶠ A.A.lt (Lvl.m L) wd x h
    h₁≅ = coe≅ᶠ (apᶠ (λ o → H o (I₁.⟦ fstW (Lvl.m L) ⟧o (A.A.W₁ (Lvl.m L) wd))) (symᶠ yx₁)) (A.A.lt (Lvl.m L) wd x h)

    ι'R₁ : I₁.⟦ Next.ι' L ⟧S (A.A.W₁ (Lvl.m L) wd , h₁₀) ≡ᶠ A.A.W₁ (suc (Lvl.m L)) (wd , x , h)
    ι'R₁ = pairᶠ (pairᶠ reflᶠ (≡→≅ᶠ yx₁)) h₁≅

    ι'R₂ : I₂.⟦ Next.ι' L ⟧S (A.A.W₂ (Lvl.m L) wd , Fᴿ (⟦ (JExt.yW (y' (Next.b L)) (Lvl.m L)) ⟧oᴿ (A.A.Wᵣ (Lvl.m L) wd)) (⟦ fstW (Lvl.m L) ⟧oᴿ (A.A.Wᵣ (Lvl.m L) wd)) h₁₀)
         ≡ᶠ A.A.W₂ (suc (Lvl.m L)) (wd , x , h)
    ι'R₂ = pairᶠ (pairᶠ reflᶠ (≡→≅ᶠ yx₂)) (Fᴿc yx₁ yx₂ yxᵣ h₁≅)

    ι'Rᵣ : ⟦ Next.ι' L ⟧Sᴿ ptᵣ ≅ᶠ A.A.Wᵣ (suc (Lvl.m L)) (wd , x , h)
    ι'Rᵣ = pairᴿ {Xᵣ = ⟦ Next.Ξ' L ▷o ▷W (Lvl.m L) ▷o ⟧Cᴿ} (λ w₁ w₂ wᵣ → ⟦ hom oz (oso (fstW (Lvl.m L))) ⟧Tᴿ {w₁} {w₂} wᵣ)
                 (pairᶠ reflᶠ (≡→≅ᶠ yx₁)) h₁≅ (pairᶠ reflᶠ (≡→≅ᶠ yx₂)) (Fᴿc yx₁ yx₂ yxᵣ h₁≅)
                 (pairᴿ {Xᵣ = ⟦ Next.Ξ' L ▷o ▷W (Lvl.m L) ⟧Cᴿ} (λ w₁ w₂ wᵣ o₁ o₂ → o₁ ≡ o₂) reflᶠ (≡→≅ᶠ yx₁) reflᶠ (≡→≅ᶠ yx₂) (hᶠ reflᶠ reflᶠ) yxᵣ)
                 (rᴿc yx₁ yx₂ yxᵣ h₁≅)

    -- d₀ at ptᵣ: the next cell at the word through x.
    rE : ⟦ Next.d₀ L ⟧tᴿ ptᵣ ≅ᶠ C.FA.apᴿ (suc (Lvl.m L)) (Next.B' L) cᵣ (wd , x , h)
    rE = apd3 (λ a b c → ⟦ appL (suc (Lvl.m L)) (Next.Pk L) (Next.tk L) ⟧tᴿ {a} {b} c) ι'R₁ ι'R₂ ι'Rᵣ
       ≅∙ Ap.AL.ALᵣ H m Q F φ (Next.Pk L) γᵣ γω (suc (Lvl.m L)) (Next.B' L) (Next.tk L) (wd , x , h)
       ≅∙ C.apᴿc (suc (Lvl.m L)) (Next.B' L) (≅→≡ᶠ (≅I₁ {s = Next.tk L} {t' = vz [ wko ]t} ≅coe ((ξ₁ , c₁) , x)))
                 (≅→≡ᶠ (≅I₂ {s = Next.tk L} {t' = vz [ wko ]t} ≅coe ((ξ₂ , c₂) , x)))
                 (≅R {s = Next.tk L} {t' = vz [ wko ]t} ≅coe γᵣ) (wd , x , h)

    rD : ⟦ Next.d L ⟧tᴿ ptᵣ ≅ᶠ ⟦ Next.d₀ L ⟧tᴿ ptᵣ
    rD = ≅R {A = tyOf (Next.d L)} {s = Next.d L} {t' = Next.d₀ L} ≅coe ptᵣ

    rC : _
    rC = ≅R {B = tyOf (Next.d L)} (ellβ L) ptᵣ

    rB : ⟦ appL (Lvl.m L) (Next.s L) (HF.AtL.r L) ⟧tᴿ (A.A.Wᵣ (Lvl.m L) wd) _ _ (snd (⟦ cc (HF.AtL.N3.eh L) ⟧Sᴿ ptᵣ))
       ≅ᶠ ⟦ LL L ⟧tᴿ ptᵣ
    rB = hᶠ reflᶠ reflᶠ

    rBE : _
    rBE = rB ≅∙ rC ≅∙ rD ≅∙ rE

    -- The base object, over Ξ ▷o.
    yxB₁ : I₁.⟦ JExt.yW (y' (HF.AtL.b⁻ L)) (Lvl.m L) ⟧o (B.A.W₁ (Lvl.m L) wd) ≡ᶠ x
    yxB₁ = trᶠ (B.o₁ (y' (HF.AtL.b⁻ L)) (Lvl.m L) wd) (apˢᶠ (λ o → I₁.⟦ o ⟧o (ξ₁ , x)) (Lvl.yl L))

    yxB₂ : I₂.⟦ JExt.yW (y' (HF.AtL.b⁻ L)) (Lvl.m L) ⟧o (B.A.W₂ (Lvl.m L) wd) ≡ᶠ x
    yxB₂ = trᶠ (B.o₂ (y' (HF.AtL.b⁻ L)) (Lvl.m L) wd) (apˢᶠ (λ o → I₂.⟦ o ⟧o (ξ₂ , x)) (Lvl.yl L))

    yxBᵣ : ⟦ JExt.yW (y' (HF.AtL.b⁻ L)) (Lvl.m L) ⟧oᴿ (B.A.Wᵣ (Lvl.m L) wd) ≅ᶠ refl {x = x}
    yxBᵣ = B.oᵣ (y' (HF.AtL.b⁻ L)) (Lvl.m L) wd ≅∙ apˢ≅ (λ o → ⟦ o ⟧oᴿ {ξ₁ , x} {ξ₂ , x} (ξᵣ , refl)) (Lvl.yl L)

    BR : Ty (Next.Ξ L ▷o ▷W Lvl.m L)
    BR = Π (hom (JExt.yW (y' (HF.AtL.b⁻ L)) (Lvl.m L)) (fstW (Lvl.m L))) (HF.AtL.T₀ L)

    module RL = Rd.Lift H m Q F φ (Next.s L) γᵣ γω
    module AL = Ap.AL H m Q F φ (Next.s L) γᵣ γω

    rA : (h₁ : H (I₁.⟦ JExt.yW (y' (HF.AtL.b⁻ L)) (Lvl.m L) ⟧o (B.A.W₁ (Lvl.m L) wd)) (I₁.⟦ fstW (Lvl.m L) ⟧o (B.A.W₁ (Lvl.m L) wd)))
       → h₁ ≅ᶠ h
       → B.FA.apᴿ (Lvl.m L) BR (⟦ HF.AtL.r L ⟧tᴿ γᵣ) wd h₁
           (Fᴿ (⟦ JExt.yW (y' (HF.AtL.b⁻ L)) (Lvl.m L) ⟧oᴿ (B.A.Wᵣ (Lvl.m L) wd)) (⟦ fstW (Lvl.m L) ⟧oᴿ (B.A.Wᵣ (Lvl.m L) wd)) h₁)
           (rᴿ (⟦ JExt.yW (y' (HF.AtL.b⁻ L)) (Lvl.m L) ⟧oᴿ (B.A.Wᵣ (Lvl.m L) wd)) (⟦ fstW (Lvl.m L) ⟧oᴿ (B.A.Wᵣ (Lvl.m L) wd)) h₁)
       ≅ᶠ ⟦ appL (Lvl.m L) (Next.s L) (HF.AtL.r L) ⟧tᴿ (A.A.Wᵣ (Lvl.m L) wd) _ _ (snd (⟦ cc (HF.AtL.N3.eh L) ⟧Sᴿ ptᵣ))
    rA h₁ eR =
      appKR (hom (JExt.yW (y' (HF.AtL.b⁻ L)) (Lvl.m L)) (fstW (Lvl.m L))) (HF.AtL.T₀ L)
            (symᶠ (RL.L₁ (Lvl.m L) wd)) (symᶠ (RL.L₂ (Lvl.m L) wd)) (≅ᶠ-sym (RL.Lᵣ (Lvl.m L) wd))
            (≅ᶠ-sym (AL.AL₁ (Lvl.m L) BR (HF.AtL.r L) wd)) (≅ᶠ-sym (AL.AL₂ (Lvl.m L) BR (HF.AtL.r L) wd))
            (B.FA.apᴿ (Lvl.m L) BR (⟦ HF.AtL.r L ⟧tᴿ γᵣ) wd) (⟦ appL (Lvl.m L) (Next.s L) (HF.AtL.r L) ⟧tᴿ (A.A.Wᵣ (Lvl.m L) wd))
            (≅ᶠ-sym (AL.ALᵣ (Lvl.m L) BR (HF.AtL.r L) wd))
            (h≅ ≅∙ ≅ᶠ-sym (ccI₁ (HF.AtL.N3.eh L) (A.A.W₁ (Lvl.m L) wd) h₁₀))
            (Fᴿc2 xe₁ xe₂ ye₁ ye₂ pe qe h≅
              ≅∙ ≅ᶠ-sym (ccI₂ (HF.AtL.N3.eh L) (A.A.W₂ (Lvl.m L) wd)
                              (Fᴿ (⟦ JExt.yW (y' (Next.b L)) (Lvl.m L) ⟧oᴿ (A.A.Wᵣ (Lvl.m L) wd)) (⟦ fstW (Lvl.m L) ⟧oᴿ (A.A.Wᵣ (Lvl.m L) wd)) h₁₀)))
            (rᴿc2 xe₁ xe₂ ye₁ ye₂ pe qe h≅
              ≅∙ ≅ᶠ-sym (ccIᵣ (HF.AtL.N3.eh L) (A.A.Wᵣ (Lvl.m L) wd)
                              (rᴿ (⟦ JExt.yW (y' (Next.b L)) (Lvl.m L) ⟧oᴿ (A.A.Wᵣ (Lvl.m L) wd)) (⟦ fstW (Lvl.m L) ⟧oᴿ (A.A.Wᵣ (Lvl.m L) wd)) h₁₀)))
      where
        h≅ : h₁ ≅ᶠ h₁₀
        h≅ = eR ≅∙ ≅ᶠ-sym (coe≅ᶠ (apᶠ (H x) (A.A.f₁ (Lvl.m L) wd)) h) ≅∙ ≅ᶠ-sym h₁≅
        xe₁ = trᶠ yxB₁ (symᶠ yx₁)
        xe₂ = trᶠ yxB₂ (symᶠ yx₂)
        ye₁ = trᶠ (symᶠ (B.A.f₁ (Lvl.m L) wd)) (A.A.f₁ (Lvl.m L) wd)
        ye₂ = trᶠ (B.f₂ (Lvl.m L) wd) (symᶠ (A.f₂ (Lvl.m L) wd))
        pe = yxBᵣ ≅∙ ≅ᶠ-sym yxᵣ
        qe = B.fstR (Lvl.m L) wd ≅∙ ≅ᶠ-sym (A.fstR (Lvl.m L) wd)

    -- The restriction at the canonical word, at a letter from x, is the
    -- relational next cell at the word through x.
    rchain : (h₁ : H (I₁.⟦ JExt.yW (y' (HF.AtL.b⁻ L)) (Lvl.m L) ⟧o (B.A.W₁ (Lvl.m L) wd)) (I₁.⟦ fstW (Lvl.m L) ⟧o (B.A.W₁ (Lvl.m L) wd)))
           → h₁ ≅ᶠ h
           → B.FA.apᴿ (Lvl.m L) BR (⟦ HF.AtL.r L ⟧tᴿ γᵣ) wd h₁
               (Fᴿ (⟦ JExt.yW (y' (HF.AtL.b⁻ L)) (Lvl.m L) ⟧oᴿ (B.A.Wᵣ (Lvl.m L) wd)) (⟦ fstW (Lvl.m L) ⟧oᴿ (B.A.Wᵣ (Lvl.m L) wd)) h₁)
               (rᴿ (⟦ JExt.yW (y' (HF.AtL.b⁻ L)) (Lvl.m L) ⟧oᴿ (B.A.Wᵣ (Lvl.m L) wd)) (⟦ fstW (Lvl.m L) ⟧oᴿ (B.A.Wᵣ (Lvl.m L) wd)) h₁)
           ≅ᶠ C.FA.apᴿ (suc (Lvl.m L)) (Next.B' L) cᵣ (wd , x , h)
    rchain h₁ eR = rA h₁ eR ≅∙ rBE
