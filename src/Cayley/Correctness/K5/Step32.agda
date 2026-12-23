{-# OPTIONS --two-level --without-K --lossy-unification --save-metas #-}

------------------------------------------------------------------------
-- The twice-translated composite g · f, at K₅'s canonical point, in explicit
-- form: the translated associator at (g, f, h · k).
--
-- The statement is generic in the translated associator α̃, which K5.Step20
-- sets to ⟦ Next.ĉ L₃ ⟧; keeping it a variable keeps the J-extension
-- unevaluated.
--
--   P.hatGF   ⟦ 𝒞t (𝒞t (g₇ · f₇)) ⟧ at ⟦ 𝒞S κ₃ ⟧ δ₂ (canonical lifts) is
--             Clean.CV of K5.Step11 at clean values: the translated
--             associator α̃ at (g, f, h · k), lifts refl, refl, Tmhk,
--             coerced to its clean type, and refl for both double letters.
--
-- It is 𝒞compT-βᵒ followed by HatCV (both in K5.Step13) at the instance's
-- point, whose 26 inputs are the named facts of K5.Step31.
------------------------------------------------------------------------

module Cayley.Correctness.K5.Step32 where

open import Cayley.Foundations.Prelude hiding (_∘_ ; id)
open import Cayley.Correctness.Syntax.Base
open Syntax
open import Cayley.Correctness.Translation.Words
open AssocWord
open import Cayley.Correctness.Translation.Translation
open import Cayley.Correctness.Translation.Generic using (homAtG)
open import Cayley.Correctness.Translation.Tower using (module Next ; L₃)
open import Cayley.Correctness.Evaluation.Generic
open import Cayley.Correctness.Translation.Composition using (module Inst)
open import Cayley.Correctness.K5.Step11 using (module Clean)
import Cayley.Correctness.K5.Step11 as CleanTemplate
open import Cayley.Correctness.K5.Step12 using (module HatC)
open import Cayley.Correctness.K5.Step13 using (𝒞compT-βᵒ ; HatCV ; CVo)
import Cayley.Correctness.K5.Step06 as Canon
import Cayley.Correctness.K5.K4 as K4E
import Cayley.LowLevels.Level1 as L1
import Cayley.Correctness.K5.Step31 as Fa

module _ {Ob : Set} (H : Ob → Ob → Set) (m : (a b c : Ob) → H b c → H a b → H a c) where
  open Interp H m
  open Ev H m
  open HatC H m

  opaque
    βhatGF : (D : ⟦ 𝒞C (𝒞C (ε ▷W suc zero)) ⟧C) → ⟦ 𝒞t (𝒞t (g₇ · f₇)) ⟧t D ≅ᶠ CVo H m (⟦ 𝒞S (Inst.ιC (𝒞b (ε ▷W suc zero)) (𝒞y (ε ▷W suc zero)) (a₇ [ 𝒞p (ε ▷W suc zero) ]o) (b₇ [ 𝒞p (ε ▷W suc zero) ]o) (c₇ [ 𝒞p (ε ▷W suc zero) ]o) (𝒞w a₇) (𝒞w b₇) (𝒞w c₇) (coe hom[] (g₇ [ 𝒞p (ε ▷W suc zero) ]t)) (coe hom[] (f₇ [ 𝒞p (ε ▷W suc zero) ]t)) (coe (homAtG (𝒞p (ε ▷W suc zero)) (𝒞y (ε ▷W suc zero)) (𝒞w b₇) (𝒞w c₇) (g₇ [ 𝒞p (ε ▷W suc zero) ]t)) (𝒞t g₇)) (coe (homAtG (𝒞p (ε ▷W suc zero)) (𝒞y (ε ▷W suc zero)) (𝒞w a₇) (𝒞w b₇) (f₇ [ 𝒞p (ε ▷W suc zero) ]t)) (𝒞t f₇))) ⟧S D)
    βhatGF D = 𝒞compT-βᵒ H m g₇ f₇ (𝒞p (ε ▷W suc zero)) (𝒞y (ε ▷W suc zero)) (𝒞b (ε ▷W suc zero)) (𝒞w a₇) (𝒞w b₇) (𝒞w c₇) (𝒞t g₇) (𝒞t f₇) D

  module P (α : L1.Assoc Ob {H} m) (w : Ob) (α̃ : ⟦ 𝒞T (ΠW (suc zero) bodyα) ⟧T (((tt , α) , w) , α)) (a b c : Ob) (g : H b c) (f : H a b) (x : Ob) (h : H x a)
           (z : Ob) (k : H z x) (l : H w z) where

    hatGF : ⟦ 𝒞t (𝒞t (g₇ · f₇)) ⟧t (⟦ 𝒞S {(ε ▷ ΠW (suc zero) bodyα) ▷W suc (suc zero)} {𝒞C (ε ▷W suc zero)} (Next.κ L₃) ⟧S (Canon.Pt5.δ₂ H m ((((tt , α) , w) , α) , α̃) a (h ⊙ (k ⊙ l)) b (f ⊙ (h ⊙ (k ⊙ l))) c (g ⊙ (f ⊙ (h ⊙ (k ⊙ l)))) g refl f refl x (k ⊙ l) h refl z l k refl)) ≅ᶠ Clean.CV H m α w α z l a (h ⊙ (k ⊙ l)) b (f ⊙ (h ⊙ (k ⊙ l))) c (g ⊙ (f ⊙ (h ⊙ (k ⊙ l)))) (h ⊙ k) (Canon.Pt5.Tmhk H m ((((tt , α) , w) , α) , α̃) a (h ⊙ (k ⊙ l)) b (f ⊙ (h ⊙ (k ⊙ l))) c (g ⊙ (f ⊙ (h ⊙ (k ⊙ l)))) g refl f refl x (k ⊙ l) h refl z l k refl) (f ⊙ (h ⊙ k)) (Canon.Pt5.Tmfh H m ((((tt , α) , w) , α) , α̃) a (h ⊙ (k ⊙ l)) b (f ⊙ (h ⊙ (k ⊙ l))) c (g ⊙ (f ⊙ (h ⊙ (k ⊙ l)))) g refl f refl x (k ⊙ l) h refl z l k refl) (g ⊙ (f ⊙ (h ⊙ k))) (Canon.Pt5.Tmgfh H m ((((tt , α) , w) , α) , α̃) a (h ⊙ (k ⊙ l)) b (f ⊙ (h ⊙ (k ⊙ l))) c (g ⊙ (f ⊙ (h ⊙ (k ⊙ l)))) g refl f refl x (k ⊙ l) h refl z l k refl) g refl f refl refl refl (coeᶠ (trᶠ (CleanTemplate.TyCastᵀ H m CleanTemplate.AssocBody≡ (K4E.Pt.δ H m α w a (h ⊙ (k ⊙ l)) b (f ⊙ (h ⊙ (k ⊙ l))) c (g ⊙ (f ⊙ (h ⊙ (k ⊙ l)))) g refl f refl z l (h ⊙ k) (Canon.Pt5.Tmhk H m ((((tt , α) , w) , α) , α̃) a (h ⊙ (k ⊙ l)) b (f ⊙ (h ⊙ (k ⊙ l))) c (g ⊙ (f ⊙ (h ⊙ (k ⊙ l)))) g refl f refl x (k ⊙ l) h refl z l k refl)) (α a b c g f z (h ⊙ k))) (K4E.Pt.T-β H m α w a (h ⊙ (k ⊙ l)) b (f ⊙ (h ⊙ (k ⊙ l))) c (g ⊙ (f ⊙ (h ⊙ (k ⊙ l)))) g refl f refl z l (h ⊙ k) (Canon.Pt5.Tmhk H m ((((tt , α) , w) , α) , α̃) a (h ⊙ (k ⊙ l)) b (f ⊙ (h ⊙ (k ⊙ l))) c (g ⊙ (f ⊙ (h ⊙ (k ⊙ l)))) g refl f refl x (k ⊙ l) h refl z l k refl) (α a b c g f z (h ⊙ k)))) (α̃ a (h ⊙ (k ⊙ l)) b (f ⊙ (h ⊙ (k ⊙ l))) c (g ⊙ (f ⊙ (h ⊙ (k ⊙ l)))) g refl f refl z l (h ⊙ k) (Canon.Pt5.Tmhk H m ((((tt , α) , w) , α) , α̃) a (h ⊙ (k ⊙ l)) b (f ⊙ (h ⊙ (k ⊙ l))) c (g ⊙ (f ⊙ (h ⊙ (k ⊙ l)))) g refl f refl x (k ⊙ l) h refl z l k refl))) refl refl
    hatGF = ≅ᶠ-tr (βhatGF (⟦ 𝒞S {(ε ▷ ΠW (suc zero) bodyα) ▷W suc (suc zero)} {𝒞C (ε ▷W suc zero)} (Next.κ L₃) ⟧S (Canon.Pt5.δ₂ H m ((((tt , α) , w) , α) , α̃) a (h ⊙ (k ⊙ l)) b (f ⊙ (h ⊙ (k ⊙ l))) c (g ⊙ (f ⊙ (h ⊙ (k ⊙ l)))) g refl f refl x (k ⊙ l) h refl z l k refl)))
                  (HatCV H m (⟦ 𝒞S (Inst.ιC (𝒞b (ε ▷W suc zero)) (𝒞y (ε ▷W suc zero)) (a₇ [ 𝒞p (ε ▷W suc zero) ]o) (b₇ [ 𝒞p (ε ▷W suc zero) ]o) (c₇ [ 𝒞p (ε ▷W suc zero) ]o) (𝒞w a₇) (𝒞w b₇) (𝒞w c₇) (coe hom[] (g₇ [ 𝒞p (ε ▷W suc zero) ]t)) (coe hom[] (f₇ [ 𝒞p (ε ▷W suc zero) ]t)) (coe (homAtG (𝒞p (ε ▷W suc zero)) (𝒞y (ε ▷W suc zero)) (𝒞w b₇) (𝒞w c₇) (g₇ [ 𝒞p (ε ▷W suc zero) ]t)) (𝒞t g₇)) (coe (homAtG (𝒞p (ε ▷W suc zero)) (𝒞y (ε ▷W suc zero)) (𝒞w a₇) (𝒞w b₇) (f₇ [ 𝒞p (ε ▷W suc zero) ]t)) (𝒞t f₇))) ⟧S (⟦ 𝒞S {(ε ▷ ΠW (suc zero) bodyα) ▷W suc (suc zero)} {𝒞C (ε ▷W suc zero)} (Next.κ L₃) ⟧S (Canon.Pt5.δ₂ H m ((((tt , α) , w) , α) , α̃) a (h ⊙ (k ⊙ l)) b (f ⊙ (h ⊙ (k ⊙ l))) c (g ⊙ (f ⊙ (h ⊙ (k ⊙ l)))) g refl f refl x (k ⊙ l) h refl z l k refl))) (Fa.P.hα₀ H m α w α̃ a b c g f x h z k l) (Fa.P.hy₀ H m α w α̃ a b c g f x h z k l) (Fa.P.hα H m α w α̃ a b c g f x h z k l) (Fa.P.hy H m α w α̃ a b c g f x h z k l) (Fa.P.hŷ H m α w α̃ a b c g f x h z k l) (Fa.P.ha H m α w α̃ a b c g f x h z k l) (Fa.P.hâ H m α w α̃ a b c g f x h z k l) (Fa.P.hb H m α w α̃ a b c g f x h z k l) (Fa.P.hb̂ H m α w α̃ a b c g f x h z k l) (Fa.P.hc H m α w α̃ a b c g f x h z k l) (Fa.P.hĉ H m α w α̃ a b c g f x h z k l) (Fa.P.hwa H m α w α̃ a b c g f x h z k l) (Fa.P.cŵa H m α w α̃ a b c g f x h z k l) (Fa.P.hwb H m α w α̃ a b c g f x h z k l) (Fa.P.cŵb H m α w α̃ a b c g f x h z k l) (Fa.P.hwc H m α w α̃ a b c g f x h z k l) (Fa.P.cŵc H m α w α̃ a b c g f x h z k l) (Fa.P.hs H m α w α̃ a b c g f x h z k l) (Fa.P.cŝl H m α w α̃ a b c g f x h z k l) (Fa.P.ht2 H m α w α̃ a b c g f x h z k l) (Fa.P.ct̂l H m α w α̃ a b c g f x h z k l) (Fa.P.cŝ H m α w α̃ a b c g f x h z k l) (Fa.P.ct̂ H m α w α̃ a b c g f x h z k l) (Fa.P.cα̂ H m α w α̃ a b c g f x h z k l) (Fa.P.ct̂̂ H m α w α̃ a b c g f x h z k l) (Fa.P.cŝ̂ H m α w α̃ a b c g f x h z k l))
