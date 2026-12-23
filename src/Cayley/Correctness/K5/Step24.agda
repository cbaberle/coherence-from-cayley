{-# OPTIONS --two-level --without-K --lossy-unification --save-metas #-}

------------------------------------------------------------------------
-- The two cells in the left hemisphere of K₅ are translated associators, and
-- their squares are the pentagons Cα of Cells.K4K5K6.
--
-- This is at K₅'s canonical point, for a translated associator α̃ equal to
-- ⟦ Next.ĉ L₃ ⟧ (eα).  The squares are e1 and e2, by extU3 and extHyp3 of
-- K5.Step21, and the first side conversion of the composite is the cell's
-- (s1).
------------------------------------------------------------------------

module Cayley.Correctness.K5.Step24 where

open import Cayley.Foundations.Prelude hiding (_∘_ ; id)
open import Cayley.Correctness.Syntax.Base
open Syntax
open import Cayley.Correctness.Translation.Words
open AssocWord
open import Cayley.Correctness.Translation.Translation
open import Cayley.Correctness.Translation.Tower using (module Next ; L₃)
open import Cayley.Correctness.Evaluation.K4Template using (_∙J_ ; apJ)
open import Cayley.Correctness.Evaluation.Generic
open import Cayley.Correctness.K5.Step11 using ()
import Cayley.Correctness.K5.Step11 as CleanTemplate
open import Cayley.Correctness.K5.Step12 using (module HatC)
import Cayley.Correctness.K5.Step06 as Canon
import Cayley.Correctness.K5.K4 as K4E
import Cayley.LowLevels.Level1 as L1
open import Cayley.Correctness.K5.Step23
open import Cayley.Correctness.Evaluation.K4Template using ()
open import Cayley.Correctness.K5.Cells using (K₄)
open import Cayley.Correctness.K5.Step17 using (module K5Al)
open import Cayley.Correctness.K5.Step21 using (module K3Al ; module ExtU3 ; module ExtH3)
open import Cayley.Correctness.K5.K4 using (K₄≃)
open import Cayley.Correctness.K5.Step18 using (πL)
import Cayley.LowLevels.Cells.K4K5K6 as M6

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

    ÂG : (a' b' c' x' : Ob) (â' : H w a') (b̂' : H w b') (ĉ' : H w c') (x̂' : H w x') (g' : H b' c') (ĝ' : g' ⊙ b̂' ≡ ĉ')
         (f' : H a' b') (f̂' : f' ⊙ â' ≡ b̂') (h' : H x' a') (ĥ' : h' ⊙ x̂' ≡ â') → K3Al.QT H m α w a' b' c' x' â' b̂' ĉ' x̂' g' ĝ' f' f̂' h' ĥ'
    ÂG a' b' c' x' â' b̂' ĉ' x̂' g' ĝ' f' f̂' h' ĥ' =
      coeᶠ (trᶠ (CleanTemplate.TyCastᵀ H m CleanTemplate.AssocBody≡ (K4E.Pt.δ H m α w a' â' b' b̂' c' ĉ' g' ĝ' f' f̂' x' x̂' h' ĥ') (α a' b' c' g' f' x' h'))
                (K4E.Pt.T-β H m α w a' â' b' b̂' c' ĉ' g' ĝ' f' f̂' x' x̂' h' ĥ' (α a' b' c' g' f' x' h')))
           (α̃ a' â' b' b̂' c' ĉ' g' ĝ' f' f̂' x' x̂' h' ĥ')

    ÂL : K3Al.QT H m α w x a c z (k ⊙ l) (h ⊙ (k ⊙ l)) (g ⊙ (f ⊙ (h ⊙ (k ⊙ l)))) l (g ⊙ f) ((α a b c g f w (h ⊙ (k ⊙ l)) ∙J apJ (g ⊙_) refl) ∙J refl) h refl k refl
    ÂL = (ÂG x a c z (k ⊙ l) (h ⊙ (k ⊙ l)) (g ⊙ (f ⊙ (h ⊙ (k ⊙ l)))) l (g ⊙ f) ((α a b c g f w (h ⊙ (k ⊙ l)) ∙J apJ (g ⊙_) refl) ∙J refl) h refl k refl)
    ÂGF : K3Al.QT H m α w a b c z (h ⊙ (k ⊙ l)) (f ⊙ (h ⊙ (k ⊙ l))) (g ⊙ (f ⊙ (h ⊙ (k ⊙ l)))) l g refl f refl (h ⊙ k) (Canon.Pt5.Tmhk H m ((((tt , α) , w) , α) , α̃) a (h ⊙ (k ⊙ l)) b (f ⊙ (h ⊙ (k ⊙ l))) c (g ⊙ (f ⊙ (h ⊙ (k ⊙ l)))) g refl f refl x (k ⊙ l) h refl z l k refl)
    ÂGF = (ÂG a b c z (h ⊙ (k ⊙ l)) (f ⊙ (h ⊙ (k ⊙ l))) (g ⊙ (f ⊙ (h ⊙ (k ⊙ l)))) l g refl f refl (h ⊙ k) (Canon.Pt5.Tmhk H m ((((tt , α) , w) , α) , α̃) a (h ⊙ (k ⊙ l)) b (f ⊙ (h ⊙ (k ⊙ l))) c (g ⊙ (f ⊙ (h ⊙ (k ⊙ l)))) g refl f refl x (k ⊙ l) h refl z l k refl))

    e1 : K3Al.Sq H m α w x a c z (k ⊙ l) (h ⊙ (k ⊙ l)) (g ⊙ (f ⊙ (h ⊙ (k ⊙ l)))) l (g ⊙ f) ((α a b c g f w (h ⊙ (k ⊙ l)) ∙J apJ (g ⊙_) refl) ∙J refl) h refl k refl ÂL ≡ M.Cα α π' (M.lf (g ⊙ f) ((α a b c g f w (h ⊙ (k ⊙ l)) ∙J apJ (g ⊙_) refl) ∙J refl)) (M.lf h refl) (M.lf k refl)
    e1 = ExtU3.extU3 H m α π' w x a c z l (g ⊙ f) h k (λ (â' : H w x) (b̂' : H w a) (ĉ' : H w c) (ĝ' : (g ⊙ f) ⊙ b̂' ≡ ĉ') (f̂' : h ⊙ â' ≡ b̂') (ĥ' : k ⊙ l ≡ â') → ÂG x a c z â' b̂' ĉ' l (g ⊙ f) ĝ' h f̂' k ĥ') (ExtH3.extHyp3 H m α π w x a c z l (g ⊙ f) h k ((λ (â' : H w x) (b̂' : H w a) (ĉ' : H w c) (ĝ' : (g ⊙ f) ⊙ b̂' ≡ ĉ') (f̂' : h ⊙ â' ≡ b̂') (ĥ' : k ⊙ l ≡ â') → ÂG x a c z â' b̂' ĉ' l (g ⊙ f) ĝ' h f̂' k ĥ') (k ⊙ l) (h ⊙ (k ⊙ l)) ((g ⊙ f) ⊙ (h ⊙ (k ⊙ l))) refl refl refl) (≅ᶠ-tr (coe≅ᶠ _ _) (≡→≅ᶠ (apᶠ (λ v → v x (k ⊙ l) a (h ⊙ (k ⊙ l)) c ((g ⊙ f) ⊙ (h ⊙ (k ⊙ l))) (g ⊙ f) refl h refl z l k refl) eα)))) (k ⊙ l) (h ⊙ (k ⊙ l)) (g ⊙ (f ⊙ (h ⊙ (k ⊙ l)))) ((α a b c g f w (h ⊙ (k ⊙ l)) ∙J apJ (g ⊙_) refl) ∙J refl) refl refl
    e2 : K3Al.Sq H m α w a b c z (h ⊙ (k ⊙ l)) (f ⊙ (h ⊙ (k ⊙ l))) (g ⊙ (f ⊙ (h ⊙ (k ⊙ l)))) l g refl f refl (h ⊙ k) (Canon.Pt5.Tmhk H m ((((tt , α) , w) , α) , α̃) a (h ⊙ (k ⊙ l)) b (f ⊙ (h ⊙ (k ⊙ l))) c (g ⊙ (f ⊙ (h ⊙ (k ⊙ l)))) g refl f refl x (k ⊙ l) h refl z l k refl) ÂGF ≡ M.Cα α π' (M.lf g refl) (M.lf f refl) (M.lf (h ⊙ k) (Canon.Pt5.Tmhk H m ((((tt , α) , w) , α) , α̃) a (h ⊙ (k ⊙ l)) b (f ⊙ (h ⊙ (k ⊙ l))) c (g ⊙ (f ⊙ (h ⊙ (k ⊙ l)))) g refl f refl x (k ⊙ l) h refl z l k refl))
    e2 = ExtU3.extU3 H m α π' w a b c z l g f (h ⊙ k) (λ (â' : H w a) (b̂' : H w b) (ĉ' : H w c) (ĝ' : g ⊙ b̂' ≡ ĉ') (f̂' : f ⊙ â' ≡ b̂') (ĥ' : (h ⊙ k) ⊙ l ≡ â') → ÂG a b c z â' b̂' ĉ' l g ĝ' f f̂' (h ⊙ k) ĥ') (ExtH3.extHyp3 H m α π w a b c z l g f (h ⊙ k) ((λ (â' : H w a) (b̂' : H w b) (ĉ' : H w c) (ĝ' : g ⊙ b̂' ≡ ĉ') (f̂' : f ⊙ â' ≡ b̂') (ĥ' : (h ⊙ k) ⊙ l ≡ â') → ÂG a b c z â' b̂' ĉ' l g ĝ' f f̂' (h ⊙ k) ĥ') ((h ⊙ k) ⊙ l) (f ⊙ ((h ⊙ k) ⊙ l)) (g ⊙ (f ⊙ ((h ⊙ k) ⊙ l))) refl refl refl) (≅ᶠ-tr (coe≅ᶠ _ _) (≡→≅ᶠ (apᶠ (λ v → v a ((h ⊙ k) ⊙ l) b (f ⊙ ((h ⊙ k) ⊙ l)) c (g ⊙ (f ⊙ ((h ⊙ k) ⊙ l))) g refl f refl z l (h ⊙ k) refl) eα)))) (h ⊙ (k ⊙ l)) (f ⊙ (h ⊙ (k ⊙ l))) (g ⊙ (f ⊙ (h ⊙ (k ⊙ l)))) refl refl (Canon.Pt5.Tmhk H m ((((tt , α) , w) , α) , α̃) a (h ⊙ (k ⊙ l)) b (f ⊙ (h ⊙ (k ⊙ l))) c (g ⊙ (f ⊙ (h ⊙ (k ⊙ l)))) g refl f refl x (k ⊙ l) h refl z l k refl)

    s1 : K3Al.pŝ H m α w x a c z (k ⊙ l) (h ⊙ (k ⊙ l)) (g ⊙ (f ⊙ (h ⊙ (k ⊙ l)))) l (g ⊙ f) ((α a b c g f w (h ⊙ (k ⊙ l)) ∙J apJ (g ⊙_) refl) ∙J refl) h refl k refl ≡ (ap (λ v → K5.T₃J {(g ⊙ f) ⊙ h} v) K5.pŝ ∙ K5.pT₃ ((g ⊙ f) ⊙ h) K5.Vgf-h)
    s1 = tm≡-split (((g ⊙ f) ⊙ h) ⊙_) (α z x c ((g ⊙ f) ⊙ h) k w l) refl _ _
