{-# OPTIONS --two-level --without-K --lossy-unification --save-metas #-}

------------------------------------------------------------------------
-- The right hemisphere of the tower's K₅, apart from the associator square,
-- is the pasting of Ŝ4 and Ŝ5 in Cells.K4K5K6.
--
-- This is at K₅'s canonical point, for a translated associator α̃ equal to
-- ⟦ Next.ĉ L₃ ⟧ (eα).  The hemisphere in question is the one that toK5B
-- (K5.Step17) builds from the twice-translated composite of K5.Step36.  The
-- proof (CReq) uses the squares of K5.Step27, G3 of K5.Step23, and CVredR',
-- G2R, and apSqConv of K5.Step26.
------------------------------------------------------------------------

module Cayley.Correctness.K5.Step28 where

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
open import Cayley.Correctness.K5.Step26
open import Cayley.Correctness.K5.Step03 using ()
open import Cayley.Correctness.Evaluation.K4Template using (l₂)
open import Cayley.Correctness.K5.Cells using (K₄)
open import Cayley.Correctness.K5.Step17 using (module K5Al ; trQᴮ ; trHᴮ)
open import Cayley.Correctness.K5.Step21 using (module K3Al)
open import Cayley.Correctness.K5.K4 using (K₄≃)
open import Cayley.Correctness.K5.Step18 using (πL ; ap2')
open import Cayley.LowLevels.Cells.Squares using (_∙ʳ_ ; pasteʳL ; natTL)
open import Cayley.Correctness.K5.Step22 using (apJ≡ap)
open import Cayley.Correctness.K5.Step03 using (apᵒ)
import Cayley.LowLevels.Cells.K4K5K6 as M6
import Cayley.Correctness.K5.Step27 as RightHemisphere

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

    CReq : K5.SM.hatSq {K5.W} {K5.V3} {K5.t₀} {K5.Vg-fh} {K5.R₄'}
             (trHᴮ {P̂ = K5.SJ.P̂ K5.W K5.TmgfhJ} {K5.SM.P̂ K5.W K5.V3} K5.hP K5.pt̂ K5.ppt (Clean.CV H m α w α z l x (k ⊙ l) b (f ⊙ (h ⊙ (k ⊙ l))) c (g ⊙ (f ⊙ (h ⊙ (k ⊙ l)))) k refl (f ⊙ (h ⊙ k)) (Canon.Pt5.Tmfh H m ((((tt , α) , w) , α) , α̃) a (h ⊙ (k ⊙ l)) b (f ⊙ (h ⊙ (k ⊙ l))) c (g ⊙ (f ⊙ (h ⊙ (k ⊙ l)))) g refl f refl x (k ⊙ l) h refl z l k refl) (g ⊙ (f ⊙ (h ⊙ k))) (Canon.Pt5.Tmgfh H m ((((tt , α) , w) , α) , α̃) a (h ⊙ (k ⊙ l)) b (f ⊙ (h ⊙ (k ⊙ l))) c (g ⊙ (f ⊙ (h ⊙ (k ⊙ l)))) g refl f refl x (k ⊙ l) h refl z l k refl) g refl (f ⊙ h) ((α x a b f h w (k ⊙ l) ∙J apJ (f ⊙_) refl) ∙J refl) refl ((α x a b f h z k ∙J apJ (f ⊙_) refl) ∙J refl) (RightHemisphere.P.ÂR H m α π w α̃ eα a b c g f x h z k l) (Clean.CV H m α w α z l x (k ⊙ l) a (h ⊙ (k ⊙ l)) b (f ⊙ (h ⊙ (k ⊙ l))) k refl (h ⊙ k) (Canon.Pt5.Tmhk H m ((((tt , α) , w) , α) , α̃) a (h ⊙ (k ⊙ l)) b (f ⊙ (h ⊙ (k ⊙ l))) c (g ⊙ (f ⊙ (h ⊙ (k ⊙ l)))) g refl f refl x (k ⊙ l) h refl z l k refl) (f ⊙ (h ⊙ k)) (Canon.Pt5.Tmfh H m ((((tt , α) , w) , α) , α̃) a (h ⊙ (k ⊙ l)) b (f ⊙ (h ⊙ (k ⊙ l))) c (g ⊙ (f ⊙ (h ⊙ (k ⊙ l)))) g refl f refl x (k ⊙ l) h refl z l k refl) f refl h refl refl refl (RightHemisphere.P.ÂFH H m α π w α̃ eα a b c g f x h z k l) refl refl) refl))
           ≡ pasteʳL {L = (_⊙ l)} {e₁ = M.A α g (f ⊙ h) k} {e₂ = ap (g ⊙_) (M.A α f h k)} (M.K5B.Ŝ4 α π' K5.G K5.F K5.Hh K5.Kk) (M.K5B.Ŝ5 α π' K5.G K5.F K5.Hh K5.Kk)
    CReq =
        G3 (_⊙ l) (_⊙ k) (λ v ŵ → K5.T₃J {v} ŵ) (λ v ŵ → K5.T₃ᴹ {v} ŵ) K5.pT₃ K5.pW K5.pt̂ K5.ppt (Clean.CV H m α w α z l x (k ⊙ l) b (f ⊙ (h ⊙ (k ⊙ l))) c (g ⊙ (f ⊙ (h ⊙ (k ⊙ l)))) k refl (f ⊙ (h ⊙ k)) (Canon.Pt5.Tmfh H m ((((tt , α) , w) , α) , α̃) a (h ⊙ (k ⊙ l)) b (f ⊙ (h ⊙ (k ⊙ l))) c (g ⊙ (f ⊙ (h ⊙ (k ⊙ l)))) g refl f refl x (k ⊙ l) h refl z l k refl) (g ⊙ (f ⊙ (h ⊙ k))) (Canon.Pt5.Tmgfh H m ((((tt , α) , w) , α) , α̃) a (h ⊙ (k ⊙ l)) b (f ⊙ (h ⊙ (k ⊙ l))) c (g ⊙ (f ⊙ (h ⊙ (k ⊙ l)))) g refl f refl x (k ⊙ l) h refl z l k refl) g refl (f ⊙ h) ((α x a b f h w (k ⊙ l) ∙J apJ (f ⊙_) refl) ∙J refl) refl ((α x a b f h z k ∙J apJ (f ⊙_) refl) ∙J refl) (RightHemisphere.P.ÂR H m α π w α̃ eα a b c g f x h z k l) (Clean.CV H m α w α z l x (k ⊙ l) a (h ⊙ (k ⊙ l)) b (f ⊙ (h ⊙ (k ⊙ l))) k refl (h ⊙ k) (Canon.Pt5.Tmhk H m ((((tt , α) , w) , α) , α̃) a (h ⊙ (k ⊙ l)) b (f ⊙ (h ⊙ (k ⊙ l))) c (g ⊙ (f ⊙ (h ⊙ (k ⊙ l)))) g refl f refl x (k ⊙ l) h refl z l k refl) (f ⊙ (h ⊙ k)) (Canon.Pt5.Tmfh H m ((((tt , α) , w) , α) , α̃) a (h ⊙ (k ⊙ l)) b (f ⊙ (h ⊙ (k ⊙ l))) c (g ⊙ (f ⊙ (h ⊙ (k ⊙ l)))) g refl f refl x (k ⊙ l) h refl z l k refl) f refl h refl refl refl (RightHemisphere.P.ÂFH H m α π w α̃ eα a b c g f x h z k l) refl refl) refl)
      ∙ ap (λ Z → (trQᴮ {Â = λ v → v ⊙ l ≡ (g ⊙ (f ⊙ (h ⊙ (k ⊙ l))))} {q₀ = K5.pTJ} (ap (λ v → K5.T₃J {g ⊙ (f ⊙ h)} v) K5.pt̂ ∙ K5.pT₃ (g ⊙ (f ⊙ h)) K5.Vg-fh) K5.pW Z ∙ʳ l₂ (_⊙ l) K5.pTJ K5.V3) ∙ ap (λ e → ap (_⊙ l) e ∙ K5.V3) K5.ppt)
           (CRR.CVredR' H m α w α z l x (k ⊙ l) b (f ⊙ (h ⊙ (k ⊙ l))) c (g ⊙ (f ⊙ (h ⊙ (k ⊙ l)))) k refl (f ⊙ (h ⊙ k)) (Canon.Pt5.Tmfh H m ((((tt , α) , w) , α) , α̃) a (h ⊙ (k ⊙ l)) b (f ⊙ (h ⊙ (k ⊙ l))) c (g ⊙ (f ⊙ (h ⊙ (k ⊙ l)))) g refl f refl x (k ⊙ l) h refl z l k refl) g refl (f ⊙ h) ((α x a b f h w (k ⊙ l) ∙J apJ (f ⊙_) refl) ∙J refl) ((α x a b f h z k ∙J apJ (f ⊙_) refl) ∙J refl) (RightHemisphere.P.ÂR H m α π w α̃ eα a b c g f x h z k l) (Clean.CV H m α w α z l x (k ⊙ l) a (h ⊙ (k ⊙ l)) b (f ⊙ (h ⊙ (k ⊙ l))) k refl (h ⊙ k) (Canon.Pt5.Tmhk H m ((((tt , α) , w) , α) , α̃) a (h ⊙ (k ⊙ l)) b (f ⊙ (h ⊙ (k ⊙ l))) c (g ⊙ (f ⊙ (h ⊙ (k ⊙ l)))) g refl f refl x (k ⊙ l) h refl z l k refl) (f ⊙ (h ⊙ k)) (Canon.Pt5.Tmfh H m ((((tt , α) , w) , α) , α̃) a (h ⊙ (k ⊙ l)) b (f ⊙ (h ⊙ (k ⊙ l))) c (g ⊙ (f ⊙ (h ⊙ (k ⊙ l)))) g refl f refl x (k ⊙ l) h refl z l k refl) f refl h refl refl refl (RightHemisphere.P.ÂFH H m α π w α̃ eα a b c g f x h z k l) refl refl) (RightHemisphere.P.ÂFH H m α π w α̃ eα a b c g f x h z k l) (CR.CVred2 H m α w α z l x (k ⊙ l) a (h ⊙ (k ⊙ l)) b (f ⊙ (h ⊙ (k ⊙ l))) k refl f refl h refl (RightHemisphere.P.ÂFH H m α π w α̃ eα a b c g f x h z k l)))
      ∙ G2R (_⊙ l) (g ⊙_) (α x b c g (f ⊙ h) z k) ((α x a b f h z k ∙J apJ (f ⊙_) refl) ∙J refl) (ap (λ v → K5.T₃J {g ⊙ (f ⊙ h)} v) K5.pt̂ ∙ K5.pT₃ (g ⊙ (f ⊙ h)) K5.Vg-fh) (K3Al.pt̂ H m α w x b c z (k ⊙ l) (f ⊙ (h ⊙ (k ⊙ l))) (g ⊙ (f ⊙ (h ⊙ (k ⊙ l)))) l g refl (f ⊙ h) ((α x a b f h w (k ⊙ l) ∙J apJ (f ⊙_) refl) ∙J refl) k refl) K5.pW (RightHemisphere.P.ÂR H m α π w α̃ eα a b c g f x h z k l) _
      ∙ ap2' (λ S T → pasteʳL {L = (_⊙ l)} {e₁ = (α x b c g (f ⊙ h) z k)} {e₂ = ap (g ⊙_) ((α x a b f h z k ∙J apJ (f ⊙_) refl) ∙J refl)} S T)
             (ap (λ e → trQᴮ {Â = λ v → v ⊙ l ≡ (g ⊙ (f ⊙ (h ⊙ (k ⊙ l))))} {q₀ = (α x b c g (f ⊙ h) z k)} e (K3Al.pt̂ H m α w x b c z (k ⊙ l) (f ⊙ (h ⊙ (k ⊙ l))) (g ⊙ (f ⊙ (h ⊙ (k ⊙ l)))) l g refl (f ⊙ h) ((α x a b f h w (k ⊙ l) ∙J apJ (f ⊙_) refl) ∙J refl) k refl) (RightHemisphere.P.ÂR H m α π w α̃ eα a b c g f x h z k l) ∙ʳ l₂ (_⊙ l) (α x b c g (f ⊙ h) z k) (K3Al.Vg-fh H m α w x b c z (k ⊙ l) (f ⊙ (h ⊙ (k ⊙ l))) (g ⊙ (f ⊙ (h ⊙ (k ⊙ l)))) l g refl (f ⊙ h) ((α x a b f h w (k ⊙ l) ∙J apJ (f ⊙_) refl) ∙J refl) k refl)) (sym (RightHemisphere.P.s1R H m α π w α̃ eα a b c g f x h z k l)) ∙ (RightHemisphere.P.e4 H m α π w α̃ eα a b c g f x h z k l))
             (ap2' (λ e e' → (trQᴮ {Â = λ v → v ⊙ l ≡ (g ⊙ (f ⊙ (h ⊙ (k ⊙ l))))} {q₀ = apJ (g ⊙_) ((α x a b f h z k ∙J apJ (f ⊙_) refl) ∙J refl)} e e' (apᵒ (λ v → v ⊙ l ≡ (f ⊙ (h ⊙ (k ⊙ l)))) (λ v → v ⊙ l ≡ (g ⊙ (f ⊙ (h ⊙ (k ⊙ l))))) (g ⊙_) (RightHemisphere.P.F̂R H m α π w α̃ eα a b c g f x h z k l) (f ⊙ (h ⊙ k)) ((α x a b f h z k ∙J apJ (f ⊙_) refl) ∙J refl) (Canon.Pt5.Tmfh H m ((((tt , α) , w) , α) , α̃) a (h ⊙ (k ⊙ l)) b (f ⊙ (h ⊙ (k ⊙ l))) c (g ⊙ (f ⊙ (h ⊙ (k ⊙ l)))) g refl f refl x (k ⊙ l) h refl z l k refl) (RightHemisphere.P.ÂFH H m α π w α̃ eα a b c g f x h z k l)) ∙ʳ l₂ (_⊙ l) (apJ (g ⊙_) ((α x a b f h z k ∙J apJ (f ⊙_) refl) ∙J refl)) K5.V3) ∙ ap (λ e₀ → ap (_⊙ l) e₀ ∙ K5.V3) (apJ≡ap (g ⊙_) ((α x a b f h z k ∙J apJ (f ⊙_) refl) ∙J refl)))
                    (RightHemisphere.P.s2 H m α π w α̃ eα a b c g f x h z k l) (RightHemisphere.P.s3 H m α π w α̃ eα a b c g f x h z k l)
              ∙ apSqConv (_⊙ l) (_⊙ l) (g ⊙_) (RightHemisphere.P.F̂R H m α π w α̃ eα a b c g f x h z k l) (RightHemisphere.P.T₂R H m α π w α̃ eα a b c g f x h z k l) (RightHemisphere.P.pFR H m α π w α̃ eα a b c g f x h z k l) ((α x a b f h z k ∙J apJ (f ⊙_) refl) ∙J refl) (K3Al.pŝ H m α w x a b z (k ⊙ l) (h ⊙ (k ⊙ l)) (f ⊙ (h ⊙ (k ⊙ l))) l f refl h refl k refl) (K3Al.pt̂ H m α w x a b z (k ⊙ l) (h ⊙ (k ⊙ l)) (f ⊙ (h ⊙ (k ⊙ l))) l f refl h refl k refl) (RightHemisphere.P.ÂFH H m α π w α̃ eα a b c g f x h z k l)
              ∙ ap (natTL {L₁ = (_⊙ l)} {L₀ = (_⊙ l)} (g ⊙_) (λ {v} → (RightHemisphere.P.T₂R H m α π w α̃ eα a b c g f x h z k l) v)) (RightHemisphere.P.e5 H m α π w α̃ eα a b c g f x h z k l))
