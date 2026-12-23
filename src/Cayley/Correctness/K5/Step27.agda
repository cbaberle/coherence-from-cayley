{-# OPTIONS --two-level --without-K --lossy-unification --save-metas #-}

------------------------------------------------------------------------
-- The two cells in the right hemisphere of K₅ also have the pentagons Cα of
-- Cells.K4K5K6 as their squares.
--
-- This is at K₅'s canonical point, for a translated associator α̃ equal to
-- ⟦ Next.ĉ L₃ ⟧ (eα).  The squares are e4 and e5; the side conversions are
-- split in s1R, s2, and s3.
------------------------------------------------------------------------

module Cayley.Correctness.K5.Step27 where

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
import Cayley.Correctness.K5.K4 as K4E
import Cayley.LowLevels.Level1 as L1
open import Cayley.Correctness.K5.Step23
open import Cayley.Correctness.K5.Step26
open import Cayley.Correctness.Evaluation.K4Template using ()
open import Cayley.Correctness.K5.Cells using (K₄)
open import Cayley.Correctness.K5.Step17 using (module K5Al ; tm≡)
open import Cayley.Correctness.K5.Step21 using (module K3Al ; module ExtU3 ; module ExtH3)
open import Cayley.Correctness.K5.K4 using (K₄≃)
open import Cayley.Correctness.K5.Step18 using (πL)
open import Cayley.LowLevels.Cells.Squares using (_∙ʳ_)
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

    ÂR : K3Al.QT H m α w x b c z (k ⊙ l) (f ⊙ (h ⊙ (k ⊙ l))) (g ⊙ (f ⊙ (h ⊙ (k ⊙ l)))) l g refl (f ⊙ h) ((α x a b f h w (k ⊙ l) ∙J apJ (f ⊙_) refl) ∙J refl) k refl
    ÂR = (ÂG x b c z (k ⊙ l) (f ⊙ (h ⊙ (k ⊙ l))) (g ⊙ (f ⊙ (h ⊙ (k ⊙ l)))) l g refl (f ⊙ h) ((α x a b f h w (k ⊙ l) ∙J apJ (f ⊙_) refl) ∙J refl) k refl)
    ÂFH : K3Al.QT H m α w x a b z (k ⊙ l) (h ⊙ (k ⊙ l)) (f ⊙ (h ⊙ (k ⊙ l))) l f refl h refl k refl
    ÂFH = (ÂG x a b z (k ⊙ l) (h ⊙ (k ⊙ l)) (f ⊙ (h ⊙ (k ⊙ l))) l f refl h refl k refl)

    e4 : K3Al.Sq H m α w x b c z (k ⊙ l) (f ⊙ (h ⊙ (k ⊙ l))) (g ⊙ (f ⊙ (h ⊙ (k ⊙ l)))) l g refl (f ⊙ h) ((α x a b f h w (k ⊙ l) ∙J apJ (f ⊙_) refl) ∙J refl) k refl ÂR ≡ M.Cα α π' (M.lf g refl) (M.lf (f ⊙ h) ((α x a b f h w (k ⊙ l) ∙J apJ (f ⊙_) refl) ∙J refl)) (M.lf k refl)
    e4 = ExtU3.extU3 H m α π' w x b c z l g (f ⊙ h) k (λ (â' : H w x) (b̂' : H w b) (ĉ' : H w c) (ĝ' : g ⊙ b̂' ≡ ĉ') (f̂' : (f ⊙ h) ⊙ â' ≡ b̂') (ĥ' : k ⊙ l ≡ â') → ÂG x b c z â' b̂' ĉ' l g ĝ' (f ⊙ h) f̂' k ĥ') (ExtH3.extHyp3 H m α π w x b c z l g (f ⊙ h) k ((λ (â' : H w x) (b̂' : H w b) (ĉ' : H w c) (ĝ' : g ⊙ b̂' ≡ ĉ') (f̂' : (f ⊙ h) ⊙ â' ≡ b̂') (ĥ' : k ⊙ l ≡ â') → ÂG x b c z â' b̂' ĉ' l g ĝ' (f ⊙ h) f̂' k ĥ') (k ⊙ l) ((f ⊙ h) ⊙ (k ⊙ l)) (g ⊙ ((f ⊙ h) ⊙ (k ⊙ l))) refl refl refl) (≅ᶠ-tr (coe≅ᶠ _ _) (≡→≅ᶠ (apᶠ (λ v → v x (k ⊙ l) b ((f ⊙ h) ⊙ (k ⊙ l)) c (g ⊙ ((f ⊙ h) ⊙ (k ⊙ l))) g refl (f ⊙ h) refl z l k refl) eα)))) (k ⊙ l) (f ⊙ (h ⊙ (k ⊙ l))) (g ⊙ (f ⊙ (h ⊙ (k ⊙ l)))) refl ((α x a b f h w (k ⊙ l) ∙J apJ (f ⊙_) refl) ∙J refl) refl
    e5 : K3Al.Sq H m α w x a b z (k ⊙ l) (h ⊙ (k ⊙ l)) (f ⊙ (h ⊙ (k ⊙ l))) l f refl h refl k refl ÂFH ≡ M.Cα α π' (M.lf f refl) (M.lf h refl) (M.lf k refl)
    e5 = ExtU3.extU3 H m α π' w x a b z l f h k (λ (â' : H w x) (b̂' : H w a) (ĉ' : H w b) (ĝ' : f ⊙ b̂' ≡ ĉ') (f̂' : h ⊙ â' ≡ b̂') (ĥ' : k ⊙ l ≡ â') → ÂG x a b z â' b̂' ĉ' l f ĝ' h f̂' k ĥ') (ExtH3.extHyp3 H m α π w x a b z l f h k ((λ (â' : H w x) (b̂' : H w a) (ĉ' : H w b) (ĝ' : f ⊙ b̂' ≡ ĉ') (f̂' : h ⊙ â' ≡ b̂') (ĥ' : k ⊙ l ≡ â') → ÂG x a b z â' b̂' ĉ' l f ĝ' h f̂' k ĥ') (k ⊙ l) (h ⊙ (k ⊙ l)) (f ⊙ (h ⊙ (k ⊙ l))) refl refl refl) (≅ᶠ-tr (coe≅ᶠ _ _) (≡→≅ᶠ (apᶠ (λ v → v x (k ⊙ l) a (h ⊙ (k ⊙ l)) b (f ⊙ (h ⊙ (k ⊙ l))) f refl h refl z l k refl) eα)))) (k ⊙ l) (h ⊙ (k ⊙ l)) (f ⊙ (h ⊙ (k ⊙ l))) refl refl refl

    s1R : K3Al.pŝ H m α w x b c z (k ⊙ l) (f ⊙ (h ⊙ (k ⊙ l))) (g ⊙ (f ⊙ (h ⊙ (k ⊙ l)))) l g refl (f ⊙ h) ((α x a b f h w (k ⊙ l) ∙J apJ (f ⊙_) refl) ∙J refl) k refl ≡ (ap (λ v → K5.T₃J {g ⊙ (f ⊙ h)} v) K5.pt̂ ∙ K5.pT₃ (g ⊙ (f ⊙ h)) K5.Vg-fh)
    s1R = tm≡-split ((g ⊙ (f ⊙ h)) ⊙_) (α z x c (g ⊙ (f ⊙ h)) k w l) refl _ _

    -- The translated function of the template's ap, and Cells.K4K5K6's T₅.
    F̂R : (v : H z b) → v ⊙ l ≡ (f ⊙ (h ⊙ (k ⊙ l))) → (g ⊙ v) ⊙ l ≡ (g ⊙ (f ⊙ (h ⊙ (k ⊙ l))))
    F̂R v v̂ = (α z b c g v w l ∙J apJ (g ⊙_) v̂) ∙J refl
    T₂R : (v : H z b) → v ⊙ l ≡ (f ⊙ (h ⊙ (k ⊙ l))) → (g ⊙ v) ⊙ l ≡ (g ⊙ (f ⊙ (h ⊙ (k ⊙ l))))
    T₂R v v̂ = α z b c g v w l ∙ʳ ap (g ⊙_) v̂ ∙ʳ refl
    pFR : (v : H z b) (v̂ : v ⊙ l ≡ (f ⊙ (h ⊙ (k ⊙ l)))) → F̂R v v̂ ≡ T₂R v v̂
    pFR v v̂ = tm≡ (g ⊙_) (α z b c g v w l) v̂ refl refl refl

    s2 : _
    s2 = tm≡-splitU (g ⊙_) (α z b c g ((f ⊙ h) ⊙ k) w l) _ (K3Al.pŝ H m α w x a b z (k ⊙ l) (h ⊙ (k ⊙ l)) (f ⊙ (h ⊙ (k ⊙ l))) l f refl h refl k refl) refl
    s3 : _
    s3 = tm≡-splitU (g ⊙_) (α z b c g (f ⊙ (h ⊙ k)) w l) _ (K3Al.pt̂ H m α w x a b z (k ⊙ l) (h ⊙ (k ⊙ l)) (f ⊙ (h ⊙ (k ⊙ l))) l f refl h refl k refl) refl
