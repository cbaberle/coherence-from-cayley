{-# OPTIONS --two-level --without-K --lossy-unification --save-metas #-}

------------------------------------------------------------------------
-- The left hemisphere of the tower's K₅ is the left hemisphere CL₄ of
-- Cells.K4K5K6.
--
-- This is at K₅'s canonical point, for a translated associator α̃ equal to
-- ⟦ Next.ĉ L₃ ⟧ (eα).  The hemisphere in question is the one that toK5B
-- (K5.Step17) builds from the twice-translated composite of K5.Step34.  The
-- proof (CLeq) uses the squares of K5.Step24, and G3, CVred, CVred2, and G2
-- of K5.Step23.
------------------------------------------------------------------------

module Cayley.Correctness.K5.Step25 where

open import Cayley.Foundations.Prelude hiding (_∘_ ; id)
open import Cayley.Correctness.Syntax.Base
open Syntax
open import Cayley.Correctness.Translation.Words
open AssocWord
open import Cayley.Correctness.Translation.Translation
open import Cayley.Correctness.Translation.Tower using (module Next ; L₃)
open import Cayley.Correctness.Evaluation.K4Template using (_∙J_ ; apJ)
open import Cayley.Correctness.Evaluation.Generic
open import Cayley.Correctness.K5.Step11 using (module Clean)
import Cayley.Correctness.K5.Step11 as CleanTemplate
open import Cayley.Correctness.K5.Step12 using (module HatC)
import Cayley.Correctness.K5.Step06 as Canon
import Cayley.Correctness.K5.K4 as K4E
import Cayley.LowLevels.Level1 as L1
open import Cayley.Correctness.K5.Step23
open import Cayley.Correctness.K5.Step03 using (compᵒ)
open import Cayley.Correctness.Evaluation.K4Template using (l₂)
open import Cayley.Correctness.K5.Cells using (K₄)
open import Cayley.Correctness.K5.Step17 using (module K5Al ; trQᴮ ; trHᴮ)
open import Cayley.Correctness.K5.Step21 using (module K3Al)
open import Cayley.Correctness.K5.K4 using (K₄≃)
open import Cayley.Correctness.K5.Step18 using (πL ; ap2')
open import Cayley.LowLevels.Cells.Squares using (_∙ʳ_ ; pasteʳL)
import Cayley.LowLevels.Cells.K4K5K6 as M6
import Cayley.Correctness.K5.Step24 as LeftHemisphere

module _ {Ob : Set} (H : Ob → Ob → Set) (m : (a b c : Ob) → H b c → H a b → H a c) where
  open Interp H m
  open Ev H m
  open HatC H m

  module M = M6.Cells Ob {H} m

  module P (α : L1.Assoc Ob {H} m) (π : ⟦ K₄ ⟧T (tt , α)) (w : Ob) (α̃ : ⟦ 𝒞T (ΠW (suc zero) bodyα) ⟧T (((tt , α) , w) , α))
           (eα : α̃ ≡ᶠ ⟦ Next.ĉ L₃ ⟧t (((tt , α) , πL H m α π) , w)) (a b c : Ob) (g : H b c) (f : H a b) (x : Ob) (h : H x a)
           (z : Ob) (k : H z x) (l : H w z) where

    π' : M.K₄ α
    π' = fst (K₄≃ H m α) π

    module K5 = K5Al H m α w a b c x z (h ⊙ (k ⊙ l)) (f ⊙ (h ⊙ (k ⊙ l))) (g ⊙ (f ⊙ (h ⊙ (k ⊙ l)))) (k ⊙ l) l g refl f refl h refl k refl

    CLeq : K5.SM.hatSq {K5.W} {K5.V3} {K5.s₀} {K5.Vgf-h} {K5.L₄}
             (trHᴮ {P̂ = K5.SJ.P̂ K5.W K5.TmgfhJ} {K5.SM.P̂ K5.W K5.V3} K5.hP K5.pŝ K5.pps (Clean.CV H m α w α z l x (k ⊙ l) a (h ⊙ (k ⊙ l)) c (g ⊙ (f ⊙ (h ⊙ (k ⊙ l)))) k refl (h ⊙ k) (Canon.Pt5.Tmhk H m ((((tt , α) , w) , α) , α̃) a (h ⊙ (k ⊙ l)) b (f ⊙ (h ⊙ (k ⊙ l))) c (g ⊙ (f ⊙ (h ⊙ (k ⊙ l)))) g refl f refl x (k ⊙ l) h refl z l k refl) (g ⊙ (f ⊙ (h ⊙ k))) (Canon.Pt5.Tmgfh H m ((((tt , α) , w) , α) , α̃) a (h ⊙ (k ⊙ l)) b (f ⊙ (h ⊙ (k ⊙ l))) c (g ⊙ (f ⊙ (h ⊙ (k ⊙ l)))) g refl f refl x (k ⊙ l) h refl z l k refl) (g ⊙ f) ((α a b c g f w (h ⊙ (k ⊙ l)) ∙J apJ (g ⊙_) refl) ∙J refl) h refl ((α a b c g f z (h ⊙ k) ∙J apJ (g ⊙_) refl) ∙J refl) refl (LeftHemisphere.P.ÂL H m α π w α̃ eα a b c g f x h z k l) refl (Clean.CV H m α w α z l a (h ⊙ (k ⊙ l)) b (f ⊙ (h ⊙ (k ⊙ l))) c (g ⊙ (f ⊙ (h ⊙ (k ⊙ l)))) (h ⊙ k) (Canon.Pt5.Tmhk H m ((((tt , α) , w) , α) , α̃) a (h ⊙ (k ⊙ l)) b (f ⊙ (h ⊙ (k ⊙ l))) c (g ⊙ (f ⊙ (h ⊙ (k ⊙ l)))) g refl f refl x (k ⊙ l) h refl z l k refl) (f ⊙ (h ⊙ k)) (Canon.Pt5.Tmfh H m ((((tt , α) , w) , α) , α̃) a (h ⊙ (k ⊙ l)) b (f ⊙ (h ⊙ (k ⊙ l))) c (g ⊙ (f ⊙ (h ⊙ (k ⊙ l)))) g refl f refl x (k ⊙ l) h refl z l k refl) (g ⊙ (f ⊙ (h ⊙ k))) (Canon.Pt5.Tmgfh H m ((((tt , α) , w) , α) , α̃) a (h ⊙ (k ⊙ l)) b (f ⊙ (h ⊙ (k ⊙ l))) c (g ⊙ (f ⊙ (h ⊙ (k ⊙ l)))) g refl f refl x (k ⊙ l) h refl z l k refl) g refl f refl refl refl (LeftHemisphere.P.ÂGF H m α π w α̃ eα a b c g f x h z k l) refl refl)))
           ≡ M.K5B.CL₄ α π' K5.G K5.F K5.Hh K5.Kk
    CLeq =
        G3 (_⊙ l) (_⊙ k) (λ v ŵ → K5.T₃J {v} ŵ) (λ v ŵ → K5.T₃ᴹ {v} ŵ) K5.pT₃ K5.pW K5.pŝ K5.pps (Clean.CV H m α w α z l x (k ⊙ l) a (h ⊙ (k ⊙ l)) c (g ⊙ (f ⊙ (h ⊙ (k ⊙ l)))) k refl (h ⊙ k) (Canon.Pt5.Tmhk H m ((((tt , α) , w) , α) , α̃) a (h ⊙ (k ⊙ l)) b (f ⊙ (h ⊙ (k ⊙ l))) c (g ⊙ (f ⊙ (h ⊙ (k ⊙ l)))) g refl f refl x (k ⊙ l) h refl z l k refl) (g ⊙ (f ⊙ (h ⊙ k))) (Canon.Pt5.Tmgfh H m ((((tt , α) , w) , α) , α̃) a (h ⊙ (k ⊙ l)) b (f ⊙ (h ⊙ (k ⊙ l))) c (g ⊙ (f ⊙ (h ⊙ (k ⊙ l)))) g refl f refl x (k ⊙ l) h refl z l k refl) (g ⊙ f) ((α a b c g f w (h ⊙ (k ⊙ l)) ∙J apJ (g ⊙_) refl) ∙J refl) h refl ((α a b c g f z (h ⊙ k) ∙J apJ (g ⊙_) refl) ∙J refl) refl (LeftHemisphere.P.ÂL H m α π w α̃ eα a b c g f x h z k l) refl (Clean.CV H m α w α z l a (h ⊙ (k ⊙ l)) b (f ⊙ (h ⊙ (k ⊙ l))) c (g ⊙ (f ⊙ (h ⊙ (k ⊙ l)))) (h ⊙ k) (Canon.Pt5.Tmhk H m ((((tt , α) , w) , α) , α̃) a (h ⊙ (k ⊙ l)) b (f ⊙ (h ⊙ (k ⊙ l))) c (g ⊙ (f ⊙ (h ⊙ (k ⊙ l)))) g refl f refl x (k ⊙ l) h refl z l k refl) (f ⊙ (h ⊙ k)) (Canon.Pt5.Tmfh H m ((((tt , α) , w) , α) , α̃) a (h ⊙ (k ⊙ l)) b (f ⊙ (h ⊙ (k ⊙ l))) c (g ⊙ (f ⊙ (h ⊙ (k ⊙ l)))) g refl f refl x (k ⊙ l) h refl z l k refl) (g ⊙ (f ⊙ (h ⊙ k))) (Canon.Pt5.Tmgfh H m ((((tt , α) , w) , α) , α̃) a (h ⊙ (k ⊙ l)) b (f ⊙ (h ⊙ (k ⊙ l))) c (g ⊙ (f ⊙ (h ⊙ (k ⊙ l)))) g refl f refl x (k ⊙ l) h refl z l k refl) g refl f refl refl refl (LeftHemisphere.P.ÂGF H m α π w α̃ eα a b c g f x h z k l) refl refl))
      ∙ ap (λ Z → (trQᴮ {Â = λ v → v ⊙ l ≡ (g ⊙ (f ⊙ (h ⊙ (k ⊙ l))))} {q₀ = K5.pSJ} (ap (λ v → K5.T₃J {(g ⊙ f) ⊙ h} v) K5.pŝ ∙ K5.pT₃ ((g ⊙ f) ⊙ h) K5.Vgf-h) K5.pW Z ∙ʳ l₂ (_⊙ l) K5.pSJ K5.V3) ∙ ap (λ e → ap (_⊙ l) e ∙ K5.V3) K5.pps)
           (CR.CVred H m α w α z l x (k ⊙ l) a (h ⊙ (k ⊙ l)) c (g ⊙ (f ⊙ (h ⊙ (k ⊙ l)))) k refl (g ⊙ f) ((α a b c g f w (h ⊙ (k ⊙ l)) ∙J apJ (g ⊙_) refl) ∙J refl) h refl (g ⊙ (f ⊙ (h ⊙ k))) (Canon.Pt5.Tmgfh H m ((((tt , α) , w) , α) , α̃) a (h ⊙ (k ⊙ l)) b (f ⊙ (h ⊙ (k ⊙ l))) c (g ⊙ (f ⊙ (h ⊙ (k ⊙ l)))) g refl f refl x (k ⊙ l) h refl z l k refl) ((α a b c g f z (h ⊙ k) ∙J apJ (g ⊙_) refl) ∙J refl) (LeftHemisphere.P.ÂL H m α π w α̃ eα a b c g f x h z k l) (Clean.CV H m α w α z l a (h ⊙ (k ⊙ l)) b (f ⊙ (h ⊙ (k ⊙ l))) c (g ⊙ (f ⊙ (h ⊙ (k ⊙ l)))) (h ⊙ k) (Canon.Pt5.Tmhk H m ((((tt , α) , w) , α) , α̃) a (h ⊙ (k ⊙ l)) b (f ⊙ (h ⊙ (k ⊙ l))) c (g ⊙ (f ⊙ (h ⊙ (k ⊙ l)))) g refl f refl x (k ⊙ l) h refl z l k refl) (f ⊙ (h ⊙ k)) (Canon.Pt5.Tmfh H m ((((tt , α) , w) , α) , α̃) a (h ⊙ (k ⊙ l)) b (f ⊙ (h ⊙ (k ⊙ l))) c (g ⊙ (f ⊙ (h ⊙ (k ⊙ l)))) g refl f refl x (k ⊙ l) h refl z l k refl) (g ⊙ (f ⊙ (h ⊙ k))) (Canon.Pt5.Tmgfh H m ((((tt , α) , w) , α) , α̃) a (h ⊙ (k ⊙ l)) b (f ⊙ (h ⊙ (k ⊙ l))) c (g ⊙ (f ⊙ (h ⊙ (k ⊙ l)))) g refl f refl x (k ⊙ l) h refl z l k refl) g refl f refl refl refl (LeftHemisphere.P.ÂGF H m α π w α̃ eα a b c g f x h z k l) refl refl))
      ∙ ap (λ Z → (trQᴮ {Â = λ v → v ⊙ l ≡ (g ⊙ (f ⊙ (h ⊙ (k ⊙ l))))} {q₀ = K5.pSJ} (ap (λ v → K5.T₃J {(g ⊙ f) ⊙ h} v) K5.pŝ ∙ K5.pT₃ ((g ⊙ f) ⊙ h) K5.Vgf-h) K5.pW (compᵒ (λ v → v ⊙ l ≡ (g ⊙ (f ⊙ (h ⊙ (k ⊙ l))))) (α x a c (g ⊙ f) h z k) (LeftHemisphere.P.ÂL H m α π w α̃ eα a b c g f x h z k l) (g ⊙ (f ⊙ (h ⊙ k))) ((α a b c g f z (h ⊙ k) ∙J apJ (g ⊙_) refl) ∙J refl) (Canon.Pt5.Tmgfh H m ((((tt , α) , w) , α) , α̃) a (h ⊙ (k ⊙ l)) b (f ⊙ (h ⊙ (k ⊙ l))) c (g ⊙ (f ⊙ (h ⊙ (k ⊙ l)))) g refl f refl x (k ⊙ l) h refl z l k refl) Z) ∙ʳ l₂ (_⊙ l) K5.pSJ K5.V3) ∙ ap (λ e → ap (_⊙ l) e ∙ K5.V3) K5.pps)
           (CR.CVred2 H m α w α z l a (h ⊙ (k ⊙ l)) b (f ⊙ (h ⊙ (k ⊙ l))) c (g ⊙ (f ⊙ (h ⊙ (k ⊙ l)))) (h ⊙ k) (Canon.Pt5.Tmhk H m ((((tt , α) , w) , α) , α̃) a (h ⊙ (k ⊙ l)) b (f ⊙ (h ⊙ (k ⊙ l))) c (g ⊙ (f ⊙ (h ⊙ (k ⊙ l)))) g refl f refl x (k ⊙ l) h refl z l k refl) g refl f refl (LeftHemisphere.P.ÂGF H m α π w α̃ eα a b c g f x h z k l))
      ∙ G2 (_⊙ l) (α x a c (g ⊙ f) h z k) ((α a b c g f z (h ⊙ k) ∙J apJ (g ⊙_) refl) ∙J refl) (ap (λ v → K5.T₃J {(g ⊙ f) ⊙ h} v) K5.pŝ ∙ K5.pT₃ ((g ⊙ f) ⊙ h) K5.Vgf-h) (K3Al.pt̂ H m α w x a c z (k ⊙ l) (h ⊙ (k ⊙ l)) (g ⊙ (f ⊙ (h ⊙ (k ⊙ l)))) l (g ⊙ f) ((α a b c g f w (h ⊙ (k ⊙ l)) ∙J apJ (g ⊙_) refl) ∙J refl) h refl k refl) K5.pW (LeftHemisphere.P.ÂL H m α π w α̃ eα a b c g f x h z k l) (LeftHemisphere.P.ÂGF H m α π w α̃ eα a b c g f x h z k l)
      ∙ ap2' (λ S T → pasteʳL {L = (_⊙ l)} {e₁ = α x a c (g ⊙ f) h z k} {e₂ = ((α a b c g f z (h ⊙ k) ∙J apJ (g ⊙_) refl) ∙J refl)} S T)
             (ap (λ e → trQᴮ {Â = λ v → v ⊙ l ≡ (g ⊙ (f ⊙ (h ⊙ (k ⊙ l))))} {q₀ = α x a c (g ⊙ f) h z k} e (K3Al.pt̂ H m α w x a c z (k ⊙ l) (h ⊙ (k ⊙ l)) (g ⊙ (f ⊙ (h ⊙ (k ⊙ l)))) l (g ⊙ f) ((α a b c g f w (h ⊙ (k ⊙ l)) ∙J apJ (g ⊙_) refl) ∙J refl) h refl k refl) (LeftHemisphere.P.ÂL H m α π w α̃ eα a b c g f x h z k l) ∙ʳ l₂ (_⊙ l) (α x a c (g ⊙ f) h z k) (K3Al.Vg-fh H m α w x a c z (k ⊙ l) (h ⊙ (k ⊙ l)) (g ⊙ (f ⊙ (h ⊙ (k ⊙ l)))) l (g ⊙ f) ((α a b c g f w (h ⊙ (k ⊙ l)) ∙J apJ (g ⊙_) refl) ∙J refl) h refl k refl)) (sym (LeftHemisphere.P.s1 H m α π w α̃ eα a b c g f x h z k l)) ∙ (LeftHemisphere.P.e1 H m α π w α̃ eα a b c g f x h z k l))
             (LeftHemisphere.P.e2 H m α π w α̃ eα a b c g f x h z k l)
