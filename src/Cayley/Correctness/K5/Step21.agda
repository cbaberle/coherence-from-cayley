{-# OPTIONS --two-level --without-K --lossy-unification --save-metas #-}

------------------------------------------------------------------------
-- At any lifts, the square of the translated associator at three letters is
-- that of the pentagonator in Cells.K4K5K6.
--
-- The faces of the hemispheres of K₅ are translated associators at three
-- letters with a world over the base (Ŝ1 at g · f, h, k; Ŝ2 at g, f, h · k;
-- …).  The statements of K5.Step17 and K5.Step18 carry a fourth letter,
-- which such a face cannot supply without an identity arrow, and which their
-- proofs never use.  Here:
--
--   K3Al     the data for three letters (the J-forms, the leaves of
--            Cells.K4K5K6, pŝ, pt̂, and the square Sq of a cell at the
--            lifts);
--   extU3    a J-form cell over the lifts whose square at refl lifts is
--            π' g f h x̂ has square Cα of Cells.K4K5K6 at every lift;
--   extHyp3  the hypothesis of extU3 for the translated associator, from
--            K5.Step16.
------------------------------------------------------------------------

module Cayley.Correctness.K5.Step21 where

open import Cayley.Foundations.Prelude hiding (_∘_ ; id)
open import Cayley.Correctness.Syntax.Base
open Syntax
open Check using (Assocᴸ)
open import Cayley.Correctness.Translation.Tower using (module Next ; L₃)
open import Cayley.Correctness.K5.Cells using (K₄)
open import Cayley.Correctness.Evaluation.K4Template using (_∙J_ ; apJ ; symJ ; trJ ; l₂)
open import Cayley.Correctness.Evaluation.Generic
open import Cayley.Correctness.K5.K4 using (K₄≃)
open import Cayley.Correctness.K5.Step17 using (trQᴮ ; tm≡)
open import Cayley.Correctness.K5.Step18 using (πL ; extChain ; ∙-runit ; ap-idf ; ≡ᶠ→≡ ; eXo ; K₄≃-β ; module Ps ; lhsOf)
open import Cayley.Correctness.K5.Step16 using (module L3)
open import Cayley.LowLevels.Cells.Squares using (_∙ʳ_ ; SqL)
import Cayley.LowLevels.Cells.K4K5K6 as M6
import Cayley.LowLevels.Level1 as L1

tyOf₀ : {A : Set} → A → Set
tyOf₀ {A} _ = A

rhsOf₀ : {A B : Set} {x : A} {y : B} → x ≅ᶠ y → B
rhsOf₀ {y = y} _ = y

module _ {Ob : Set} (H : Ob → Ob → Set) (m : (a b c : Ob) → H b c → H a b → H a c) where
  open Interp H m
  open Ev H m
  module M = M6.Cells Ob {H} m

  -- K5Al's data for a word of three letters.
  module K3Al (α : L1.Assoc Ob {H} m) (y₀ a b c x : Ob) (â : H y₀ a) (b̂ : H y₀ b) (ĉ : H y₀ c) (x̂ : H y₀ x)
              (g : H b c) (ĝ : g ⊙ b̂ ≡ ĉ) (f : H a b) (f̂ : f ⊙ â ≡ b̂) (h : H x a) (ĥ : h ⊙ x̂ ≡ â) where
    ŝcJ : _
    ŝcJ = (α x a c (g ⊙ f) h y₀ x̂ ∙J apJ ((g ⊙ f) ⊙_) ĥ) ∙J ((α a b c g f y₀ â ∙J apJ (g ⊙_) f̂) ∙J ĝ)
    t̂cJ : _
    t̂cJ = (α x b c g (f ⊙ h) y₀ x̂ ∙J apJ (g ⊙_) ((α x a b f h y₀ x̂ ∙J apJ (f ⊙_) ĥ) ∙J f̂)) ∙J ĝ
    G : M.Tr y₀ b c g b̂ ĉ
    G = M.lf g ĝ
    F : M.Tr y₀ a b f â b̂
    F = M.lf f f̂
    Hh : M.Tr y₀ x a h x̂ â
    Hh = M.lf h ĥ
    pŝ : ŝcJ ≡ M.V α ((G M.⊗ F) M.⊗ Hh)
    pŝ = tm≡ ((g ⊙ f) ⊙_) (α x a c (g ⊙ f) h y₀ x̂) ĥ refl ((α a b c g f y₀ â ∙J apJ (g ⊙_) f̂) ∙J ĝ)
               (tm≡ (g ⊙_) (α a b c g f y₀ â) f̂ refl ĝ refl)
    pt̂ : t̂cJ ≡ M.V α (G M.⊗ (F M.⊗ Hh))
    pt̂ = tm≡ (g ⊙_) (α x b c g (f ⊙ h) y₀ x̂) ((α x a b f h y₀ x̂ ∙J apJ (f ⊙_) ĥ) ∙J f̂)
               (tm≡ (f ⊙_) (α x a b f h y₀ x̂) ĥ refl f̂ refl) ĝ refl
    q₀ : (g ⊙ f) ⊙ h ≡ g ⊙ (f ⊙ h)
    q₀ = α a b c g f x h
    Â : H x c → Set
    Â w = w ⊙ x̂ ≡ ĉ
    Vgf-h : ((g ⊙ f) ⊙ h) ⊙ x̂ ≡ ĉ
    Vgf-h = M.V α ((G M.⊗ F) M.⊗ Hh)
    Vg-fh : (g ⊙ (f ⊙ h)) ⊙ x̂ ≡ ĉ
    Vg-fh = M.V α (G M.⊗ (F M.⊗ Hh))
    QT : Set
    QT = ŝcJ ≡ trJ Â (symJ q₀) t̂cJ
    -- The square of a translated associator cell at these lifts.
    Sq : QT → SqL (_⊙ x̂) Vgf-h Vg-fh q₀
    Sq Q = trQᴮ {Â = Â} {q₀ = q₀} pŝ pt̂ Q ∙ʳ l₂ (_⊙ x̂) q₀ Vg-fh

  -- extU for a word of three letters.
  module ExtU3 (α : L1.Assoc Ob {H} m) (π' : M.K₄ α) (y₀ a b c x : Ob) (x̂ : H y₀ x) (g : H b c) (f : H a b) (h : H x a) where
    extU3 : (Q : (â : H y₀ a) (b̂ : H y₀ b) (ĉ : H y₀ c) (ĝ : g ⊙ b̂ ≡ ĉ) (f̂ : f ⊙ â ≡ b̂) (ĥ : h ⊙ x̂ ≡ â) → K3Al.QT α y₀ a b c x â b̂ ĉ x̂ g ĝ f f̂ h ĥ)
          → K3Al.Sq α y₀ a b c x (h ⊙ x̂) (f ⊙ (h ⊙ x̂)) (g ⊙ (f ⊙ (h ⊙ x̂))) x̂ g refl f refl h refl
               (Q (h ⊙ x̂) (f ⊙ (h ⊙ x̂)) (g ⊙ (f ⊙ (h ⊙ x̂))) refl refl refl)
            ≡ π' g f h x̂
          → (â : H y₀ a) (b̂ : H y₀ b) (ĉ : H y₀ c) (ĝ : g ⊙ b̂ ≡ ĉ) (f̂ : f ⊙ â ≡ b̂) (ĥ : h ⊙ x̂ ≡ â)
          → K3Al.Sq α y₀ a b c x â b̂ ĉ x̂ g ĝ f f̂ h ĥ (Q â b̂ ĉ ĝ f̂ ĥ) ≡ M.Cα α π' (M.lf g ĝ) (M.lf f f̂) (M.lf h ĥ)
    extU3 Q e _ _ _ refl refl refl = e

  -- extU3's hypothesis, from the β-law at L₃ (as K5.Step18.ExtH).
  module ExtH3 (α : ⟦ Assocᴸ ⟧T tt) (π : ⟦ K₄ ⟧T (tt , α)) (y₀ a b c x : Ob) (x̂ : H y₀ x) (g : H b c) (f : H a b) (h : H x a) where
    π₃ : ⟦ Next.K' L₃ ⟧T (tt , α)
    π₃ = πL H m α π
    cellW : _
    cellW = L3.cell H m (tt , α) π₃ y₀ a b c x g f h x̂
    e₁ : tyOf₀ (rhsOf₀ cellW) ≡ᶠ tyOf₀ (π₃ a b c g f x h y₀ x̂)
    e₁ = reflᶠ
    link : rhsOf₀ cellW ≅ᶠ π₃ a b c g f x h y₀ x̂
    link = hᶠ e₁ reflᶠ
    QX : lhsOf cellW ≅ᶠ _
    QX = ≅ᶠ-tr cellW (≅ᶠ-tr link (≅ᶠ-sym (eXo H m α π a b c g f x h y₀ x̂)))
    π' : M6.Cells.K₄ Ob m α
    π' = fst (K₄≃ H m α) π
    extHyp3 : (Q₀ : K3Al.QT α y₀ a b c x (h ⊙ x̂) (f ⊙ (h ⊙ x̂)) (g ⊙ (f ⊙ (h ⊙ x̂))) x̂ g refl f refl h refl)
            → Q₀ ≅ᶠ lhsOf cellW
            → K3Al.Sq α y₀ a b c x (h ⊙ x̂) (f ⊙ (h ⊙ x̂)) (g ⊙ (f ⊙ (h ⊙ x̂))) x̂ g refl f refl h refl Q₀ ≡ π' g f h x̂
    extHyp3 Q₀ hQ =
      extChain (_⊙ x̂) (Ps.q H m α a b c g f x h y₀ x̂)
        (K3Al.pŝ α y₀ a b c x (h ⊙ x̂) (f ⊙ (h ⊙ x̂)) (g ⊙ (f ⊙ (h ⊙ x̂))) x̂ g refl f refl h refl)
        (K3Al.pt̂ α y₀ a b c x (h ⊙ x̂) (f ⊙ (h ⊙ x̂)) (g ⊙ (f ⊙ (h ⊙ x̂))) x̂ g refl f refl h refl)
        (∙-runit (Ps.E₁ H m α a b c g f x h y₀ x̂)) (ap-idf (Ps.E₃ H m α a b c g f x h y₀ x̂)) refl
        (≡ᶠ→≡ (≅→≡ᶠ (≅ᶠ-tr hQ QX))) (K₄≃-β H m α π a b c g f x h y₀ x̂)
