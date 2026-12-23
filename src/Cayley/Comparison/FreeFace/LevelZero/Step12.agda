{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- The type of the free face does not depend on the restricted value: for
-- each value, an outer path identifies it with one fixed type.
--
--   CQ.CmpQ≅     Cmp over a point with a source value, along an outer
--                path of points and a heterogeneous path of values;
--   PhC.PvF, TvF the prefix point (w , x , h) over ε with root label ŵs,
--                and bodyα's pointwise type there (CmpQ form);
--   PhC.AtC (aG's arguments):
--     ŵk         the root label read through k (F z x k tt ŵ);
--     ptE r      ⟦ σΨ ⟧ (yP r) ≡ᶠ PvF w x h ŵk, by reflᶠ (unfolding yP);
--     valE r     xσ r ≅ᶠ the level-0 cell at the prefix (coercions, UL's
--                u₁L at tower zero, W0's AL⁰ and ap₁≅);
--     Tv, Φ r    Tv := TvF (snd γ₁) w x h ŵk, r-free, and
--                Φ r : Tv ≡ᶠ IdPt (aG … (Wᵣε … , r)) (Φσ r after CmpQ≅).
--
-- At the instance ŵ := tt, Q sec tt is ⊤, so ŵk is SL0's fst cSec by η.
------------------------------------------------------------------------

module Cayley.Comparison.FreeFace.LevelZero.Step12 where

open import Cayley.Foundations.Prelude hiding (⟨_⟩ ; id ; _∘_)
open import Cayley.Correctness.Syntax.Base
open Syntax
open import Cayley.Correctness.Translation.Words using (zero ; suc ; _▷W_ ; fstW ; ΠW ; bodyα)
open import Cayley.Correctness.Syntax.RelationalModel using (module RelModel)
open import Cayley.Correctness.Translation.Tower using (tower ; Lvl)
open import Cayley.Correctness.Evaluation.Generic using (_≅ᶠ_ ; ≅→≡ᶠ ; coe≅ᶠ ; ≅ᶠ-sym)
import Cayley.Recursion.Step as RCo
open import Cayley.Comparison.CayleySide.PointwiseGeneric using (module Pointwise)
open import Cayley.Comparison.FreeFace.Generic.Step01 using (module Wd)
open import Cayley.Comparison.FreeFace.Word.Step02 using (module W0)
open import Cayley.Comparison.FreeFace.Word.Step01 using (module KPt)
open import Cayley.Comparison.FreeFace.LevelZero.Step02 using (Ξ ; R₀ ; module RootR)
open import Cayley.Comparison.FreeFace.LevelZero.Step04 using (σΨ)
open import Cayley.Comparison.FreeFace.LevelZero.Step09 using (module VrM)
open import Cayley.Comparison.Support.LevelZero.Statement using (IdPt)
open import Cayley.Comparison.FreeFace.LevelZero.Step11 using (module PhM)
open import Cayley.Comparison.FreeFace.Word.Step03 using (module KPsi)
open import Cayley.Comparison.FreeFace.Generic.Step03 using (_≅∙_)

-- Cmp over a point with a source value, along an outer path of points
-- and a heterogeneous path of values.
module CQ {Ob : Set} (H : Ob → Ob → Set) (m : (a b c : Ob) → H b c → H a b → H a c)
          (Q : Ob → ⊤ → Set)
          (F : (a b : Ob) → H a b → RCo.Fam Ob Q a b)
          (φ : (a b c : Ob) (g : H b c) (f : H a b)
             → F a c (m a b c g f) ≡ RCo.famcomp Ob Q a b c (F b c g) (F a b f)) where

  open RelModel H (RCo.Fam Ob Q) m (RCo.famcomp Ob Q) F φ
  open KPt H m Q F φ using (Pt ; p₁)
  open PhM H m Q F φ using (CmpQ)

  CmpQ≅ : {X : Con} (K : Ty X) {a b : Pt X} (P : a ≡ᶠ b) {u : I₁.⟦ K ⟧T (p₁ a)} {v : I₁.⟦ K ⟧T (p₁ b)}
        → u ≅ᶠ v → CmpQ K (a , u) ≡ᶠ CmpQ K (b , v)
  CmpQ≅ K reflᶠ e = apᶠ (λ v → CmpQ K (_ , v)) (≅→≡ᶠ e)

module PhC {Ob : Set} (H : Ob → Ob → Set) (m : (a b c : Ob) → H b c → H a b → H a c)
           (Q : Ob → ⊤ → Set)
           (F : (a b : Ob) → H a b → RCo.Fam Ob Q a b)
           (φ : (a b c : Ob) (g : H b c) (f : H a b)
              → F a c (m a b c g f) ≡ RCo.famcomp Ob Q a b c (F b c g) (F a b f)) where

  open RelModel H (RCo.Fam Ob Q) m (RCo.famcomp Ob Q) F φ
  open Pointwise H m Q F φ using (module Ω)
  open Ω using (ΩC)
  open KPt H m Q F φ using (Pt ; mkP ; p₁ ; ⟦_⟧P)
  open Wd H m Q F φ using (Wrd ; fstWrd)
  open RootR H m Q F φ using (Wᵣε)
  open VrM H m Q F φ using (aG)
  open PhM H m Q F φ using (CmpQ ; module At)
  open CQ H m Q F φ using (CmpQ≅)

  module WA = Wd.At H m Q F φ {ε} {tt} {tt} tt tt

  -- The prefix point over ε, and bodyα's pointwise type there.
  PvF : (w : Wrd zero) (x : Ob) (h : H x (fstWrd zero w)) → Q x tt → Pt (ε ▷W suc zero)
  PvF w x h ŵs = mkP (WA.W₁ (suc zero) (w , x , h)) (WA.W₂ (suc zero) (w , x , h)) (WA.Wᵣ (suc zero) (w , x , h)) (WA.Wω (suc zero) (w , x , h) ŵs)

  TvF : I₁.⟦ ΠW (suc zero) (Lvl.B (tower zero)) ⟧T tt → (w : Wrd zero) (x : Ob) (h : H x (fstWrd zero w)) → Q x tt → Set
  TvF c₀ w x h ŵs = CmpQ bodyα (PvF w x h ŵs , WA.ap₁ (suc zero) (Lvl.B (tower zero)) c₀ (w , x , h))

  module AtC (γ₁ : I₁.⟦ Ξ ⟧C) (γ₂ : I₂.⟦ Ξ ⟧C) (ω : ΩC Ξ γ₂)
             (w : Wrd zero) (x : Ob) (h : H x (fstWrd zero w)) (z : Ob) (k : H z x)
             (ŵ : Q (I₂.⟦ fstW (suc (suc zero)) ⟧o (W0.G₂.W⁰ H m Q F φ {Ξ} γ₂ (suc (suc zero)) ((w , x , h) , z , k))) tt)
             (c₁ : I₁.⟦ ΠW (suc (suc zero)) (Lvl.B (tower (suc zero))) ⟧T γ₁) where

    open At γ₁ γ₂ ω w x h z k ŵ c₁ using (yP ; xσ ; q₁ ; Φσ)

    RV : Set
    RV = ⟦ R₀ ⟧Tᴿ (Wᵣε ((w , x , h) , z , k)) (λ a b e g f → snd γ₁ a b e g f z) (λ a b e g f → snd γ₂ a b e g f z)

    ŵk : Q x tt
    ŵk = F z x k tt ŵ

    Pv : Pt (ε ▷W suc zero)
    Pv = PvF w x h ŵk

    opaque
      unfolding yP

      ptE : (r : RV) → ⟦ σΨ ⟧P (yP r) ≡ᶠ Pv
      ptE r = reflᶠ

    module UL0 = KPsi.UL H m Q F φ z x ŵ k ŵk reflᶠ (tower zero)

    -- The I₁ value at the prefix is the level-0 cell at the prefix word.
    valE : (r : RV) → xσ r ≅ᶠ WA.ap₁ (suc zero) (Lvl.B (tower zero)) (snd γ₁) (w , x , h)
    valE r =
      coe≅ᶠ _ _ ≅∙ (coe≅ᶠ _ q₁ ≅∙ (coe≅ᶠ _ _ ≅∙ (UL0.u₁L (W0.G₁.W⁰ H m Q F φ {Ξ} γ₁ (suc (suc zero)) ((w , x , h) , z , k))
      ≅∙ (W0.G₁.AL⁰ H m Q F φ wk γ₁ (suc zero) (Lvl.B (tower zero)) vz (w , x , h)
      ≅∙ ≅ᶠ-sym (W0.Ind.ap₁≅ H m Q F φ {ε} {tt} {tt} tt tt (suc zero) (Lvl.B (tower zero)) (snd γ₁) (w , x , h))))))

    -- The type at the prefix word over ε.
    Tv : Set
    Tv = TvF (snd γ₁) w x h ŵk

    Φ : (r : RV) → Tv ≡ᶠ IdPt (aG γ₁ γ₂ ω w x h z k ŵ c₁ (Wᵣε ((w , x , h) , z , k) , r))
    Φ r = trᶠ (symᶠ (CmpQ≅ bodyα (ptE r) (valE r))) (Φσ r)
