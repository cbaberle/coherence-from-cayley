{-# OPTIONS --two-level --without-K --lossy-unification --save-metas #-}

------------------------------------------------------------------------
-- At reflexive lifts, the square of the translated associator is the
-- pentagonator, as a square of Cells.K4K5K6.
--
-- This is the hypothesis of extU in K5.Step17, which gives the square at all
-- lifts.  It follows from K5.Step16.
--
-- ExtH.extHyp: for a cell π of K₄ at α and a word g f h x̂, any J-form cell
-- Q₀ at refl lifts that is heterogeneously equal to the translated
-- associator there (the left side of cell in K5.Step16) has as its square
-- the pentagonator of Cells.K4K5K6, K₄≃ α π at g f h x̂.  The proof: that
-- lemma takes Q₀ to π's value at the word; K₄≃-β (by refl, under the opaque
-- K4N) reads K₄≃ at the word as ≡E's conversion of that value in J-form
-- (Xo); sqE (by path induction on free paths) reads the square of a J-form
-- cell as ≡E's conversion with the square's own paths, which at refl lifts
-- are K₄≃'s up to right units and ap id.
--
-- K₄ (through tower zero), Next's L₃, and K5.K4's B'-β spell the cell type's
-- body differently.  Each crossing is made once, as a named equation (πL,
-- eD, ExtH.e₁), and values cross by coeᶠ, with --lossy-unification.  The
-- coherence itself is one generic lemma (extChain) over named, typed paths
-- (Ps), so that the stored terms stay small.
------------------------------------------------------------------------

module Cayley.Correctness.K5.Step18 where

open import Cayley.Foundations.Prelude hiding (_∘_ ; id)
open import Cayley.Correctness.Syntax.Base
open Syntax
open Check using (Assocᴸ)
open import Cayley.Correctness.Syntax.Conversions using (_≡ˢ_ ; reflˢ)
open import Cayley.Correctness.Translation.Tower using (module Next ; L₃)
open import Cayley.Correctness.K5.Cells using (K₄)
open import Cayley.Correctness.Evaluation.K4Template using (_∙J_ ; apJ ; symJ ; trJ ; l₁ ; l₂ ; l₃ ; ≡E ; module K4Cmp)
open import Cayley.Correctness.Evaluation.Generic
open import Cayley.Correctness.K5.K4 using (K₄≃ ; K₄≃K4N ; ≡ᶠ→≃) renaming (module At to K4At)
open import Cayley.Correctness.K5.Step17 using (module ExtU ; module K5Al ; trQᴮ)
open import Cayley.LowLevels.Cells.Squares using (_∙ʳ_)
open import Cayley.Correctness.K5.Step16 using (module L3)
import Cayley.LowLevels.Cells.K4K5K6 as M6

------------------------------------------------------------------------
-- Path algebra for the step-6 square at refl lifts.

∙-runit : {A : Set} {x y : A} (p : x ≡ y) → p ∙ refl ≡ p
∙-runit refl = refl

ap-idf : {A : Set} {x y : A} (p : x ≡ y) → ap (λ q → q) p ≡ p
ap-idf refl = refl

ap2' : {A B C : Set} (F : A → B → C) {a a' : A} {b b' : B} → a ≡ a' → b ≡ b' → F a b ≡ F a' b'
ap2' F refl refl = refl

≡E-r : {A : Set} {x y y' : A} (X : x ≡ y) (e : y ≡ y') → X ∙ʳ e ≡ fst (≡E refl e) X
≡E-r X refl = refl

-- The square of a J-form cell (K5.Step17's assocSq after trQᴮ) is ≡E's
-- conversion of the cell.
sqE : {A B : Set} (L : A → B) {W : B} {s t : A} (q : s ≡ t) {ŝ ŝ' : L s ≡ W} {t̂ t̂' : L t ≡ W}
      (pŝ : ŝ ≡ ŝ') (pt̂ : t̂ ≡ t̂') (X : ŝ ≡ trJ (λ w → L w ≡ W) (symJ q) t̂)
    → trQᴮ {Â = λ w → L w ≡ W} {q₀ = q} pŝ pt̂ X ∙ʳ l₂ L q t̂' ≡ fst (≡E pŝ (l₂ L q t̂ ∙ ap (ap L q ∙_) pt̂)) X
sqE L q {t̂ = t̂} refl refl X = ≡E-r X (l₂ L q t̂) ∙ ap (λ e → fst (≡E refl e) X) (sym (∙-runit (l₂ L q t̂)))

-- The whole of extU's hypothesis over free paths: the square of a J-form
-- cell Q₀ equal to X is Z, given that Z is ≡E's conversion of X with
-- paths to which the square's own are equal.  Generic, so that its
-- instance is one application whose implicit arguments are names.
extChain : {A B : Set} (L : A → B) {W : B} {s t : A} (q : s ≡ t) {ŝ ŝ' : L s ≡ W} {t̂ t̂' : L t ≡ W}
           (pŝ : ŝ ≡ ŝ') (pt̂ : t̂ ≡ t̂') {E₁ : ŝ ≡ ŝ'} (eE₁ : pŝ ≡ E₁) {E₃ : t̂ ≡ t̂'} (eE₃ : pt̂ ≡ E₃)
           {E₂ : trJ (λ w → L w ≡ W) (symJ q) t̂ ≡ ap L q ∙ t̂'} (eE₂ : l₂ L q t̂ ∙ ap (ap L q ∙_) E₃ ≡ E₂)
           {Q₀ X : ŝ ≡ trJ (λ w → L w ≡ W) (symJ q) t̂} (eQ : Q₀ ≡ X) {Z : ŝ' ≡ ap L q ∙ t̂'} (eZ : Z ≡ fst (≡E E₁ E₂) X)
         → trQᴮ {Â = λ w → L w ≡ W} {q₀ = q} pŝ pt̂ Q₀ ∙ʳ l₂ L q t̂' ≡ Z
extChain L q pŝ pt̂ refl refl refl {Q₀} refl refl = sqE L q pŝ pt̂ Q₀

-- An outer equality of inner types, as an equivalence, at a point.
≡ᶠ→≃≅ : {A B : Set} (e : A ≡ᶠ B) (y : A) → fst (≡ᶠ→≃ e) y ≅ᶠ y
≡ᶠ→≃≅ reflᶠ y = hᶠ reflᶠ reflᶠ

≡ᶠ→≡ : {A : Set} {x y : A} → x ≡ᶠ y → x ≡ y
≡ᶠ→≡ reflᶠ = refl

-- The left end of a heterogeneous equality.
lhsOf : {A B : Set} {x : A} {y : B} → x ≅ᶠ y → A
lhsOf {x = x} _ = x

module _ {Ob : Set} (H : Ob → Ob → Set) (m : (a b c : Ob) → H b c → H a b → H a c) where
  open Interp H m
  open Ev H m

  tyOf : {A : Set} → A → Set
  tyOf {A} _ = A

  rhsOf : {A B : Set} {x : A} {y : B} → x ≅ᶠ y → B
  rhsOf {y = y} _ = y

  -- A cast along a syntactic equation of types.
  castT : {Γ' : Con} (A A' : Ty Γ') → A ≡ˢ A' → (γ : ⟦ Γ' ⟧C) → ⟦ A ⟧T γ → ⟦ A' ⟧T γ
  castT A .A reflˢ γ v = v

  -- K₄'s values against Next's level L₃ and K5.K4.At.B'-β.  The three
  -- spell the cell type's body differently (K₄ through tower zero, a
  -- value of Next.K' L₃ as its reduction leaves it, B'-β as Next.B' L₃),
  -- and each comparison evaluates the canonical chain map (about 50 s).
  -- Each is made once, here, as a named equation.
  πL : (α : ⟦ Assocᴸ ⟧T tt) → ⟦ K₄ ⟧T (tt , α) → ⟦ Next.K' L₃ ⟧T (tt , α)
  πL α π = castT {Next.Ξ L₃} K₄ (Next.K' L₃) reflˢ (tt , α) π

  eD : (α : ⟦ Assocᴸ ⟧T tt) (π : ⟦ K₄ ⟧T (tt , α)) (a b c : Ob) (g : H b c) (f : H a b) (x : Ob) (h : H x a) (z : Ob) (k : H z x)
     → tyOf (πL α π a b c g f x h z k) ≡ᶠ ⟦ Next.B' L₃ ⟧T (K4At.ω H m α a b c g f x h z k)
  eD α π a b c g f x h z k = reflᶠ

  -- The cell's value at a word, in J-form.
  Xo : (α : ⟦ Assocᴸ ⟧T tt) (π : ⟦ K₄ ⟧T (tt , α)) (a b c : Ob) (g : H b c) (f : H a b) (x : Ob) (h : H x a) (z : Ob) (k : H z x)
     → α x a c (g ⊙ f) h z k ∙J α a b c g f z (h ⊙ k)
       ≡ trJ (λ w → w ⊙ k ≡ g ⊙ (f ⊙ (h ⊙ k))) (symJ (α a b c g f x h)) (α x b c g (f ⊙ h) z k ∙J apJ (g ⊙_) (α x a b f h z k))
  Xo α π a b c g f x h z k = fst (≡ᶠ→≃ (K4At.B'-β H m α a b c g f x h z k)) (coeᶠ (eD α π a b c g f x h z k) (πL α π a b c g f x h z k))

  eXo : (α : ⟦ Assocᴸ ⟧T tt) (π : ⟦ K₄ ⟧T (tt , α)) (a b c : Ob) (g : H b c) (f : H a b) (x : Ob) (h : H x a) (z : Ob) (k : H z x)
      → Xo α π a b c g f x h z k ≅ᶠ πL α π a b c g f x h z k
  eXo α π a b c g f x h z k =
    ≅ᶠ-tr (≡ᶠ→≃≅ (K4At.B'-β H m α a b c g f x h z k) (coeᶠ (eD α π a b c g f x h z k) (πL α π a b c g f x h z k)))
          (coe≅ᶠ (eD α π a b c g f x h z k) (πL α π a b c g f x h z k))

  -- The paths of K₄≃'s pointwise conversion at a word, named and typed,
  -- so that the terms built from them stay small.
  module Ps (α : ⟦ Assocᴸ ⟧T tt) (a b c : Ob) (g : H b c) (f : H a b) (x : Ob) (h : H x a) (z : Ob) (k : H z x) where
    A₁ : ((g ⊙ f) ⊙ h) ⊙ k ≡ (g ⊙ f) ⊙ (h ⊙ k)
    A₁ = α x a c (g ⊙ f) h z k
    A₂ : (g ⊙ f) ⊙ (h ⊙ k) ≡ g ⊙ (f ⊙ (h ⊙ k))
    A₂ = α a b c g f z (h ⊙ k)
    A₃ : (g ⊙ (f ⊙ h)) ⊙ k ≡ g ⊙ ((f ⊙ h) ⊙ k)
    A₃ = α x b c g (f ⊙ h) z k
    A₄ : (f ⊙ h) ⊙ k ≡ f ⊙ (h ⊙ k)
    A₄ = α x a b f h z k
    q : (g ⊙ f) ⊙ h ≡ g ⊙ (f ⊙ h)
    q = α a b c g f x h
    T̂ : (g ⊙ (f ⊙ h)) ⊙ k ≡ g ⊙ (f ⊙ (h ⊙ k))
    T̂ = A₃ ∙J apJ (g ⊙_) A₄
    E₁ : A₁ ∙J A₂ ≡ A₁ ∙ʳ A₂
    E₁ = l₁ A₁ A₂
    E₃ : T̂ ≡ A₃ ∙ʳ ap (g ⊙_) A₄
    E₃ = l₃ (g ⊙_) A₃ A₄
    E₂ : trJ (λ w → w ⊙ k ≡ g ⊙ (f ⊙ (h ⊙ k))) (symJ q) T̂ ≡ ap (_⊙ k) q ∙ (A₃ ∙ʳ ap (g ⊙_) A₄)
    E₂ = l₂ (_⊙ k) q T̂ ∙ ap (ap (_⊙ k) q ∙_) E₃

  -- K₄≃ at a word: the pointwise conversion of the cell's value there.
  opaque
    unfolding K₄≃K4N K4Cmp.K4N K4Cmp.K4M K4Cmp.pointwise K4Cmp.reorder K4Cmp.K4N≃
    K₄≃-β : (α : ⟦ Assocᴸ ⟧T tt) (π : ⟦ K₄ ⟧T (tt , α)) (a b c : Ob) (g : H b c) (f : H a b) (x : Ob) (h : H x a) (z : Ob) (k : H z x)
          → fst (K₄≃ H m α) π {a} {b} {c} {x} {z} g f h k
            ≡ fst (≡E (Ps.E₁ α a b c g f x h z k) (Ps.E₂ α a b c g f x h z k)) (Xo α π a b c g f x h z k)
    K₄≃-β α π a b c g f x h z k = refl

  ------------------------------------------------------------------------
  -- The hypothesis of extU: a J-form cell Q₀ at refl lifts, equal to the
  -- translated associator there (K5.Step16.L3.cell's left side), has as
  -- its step-6 square the cell K₄≃ α π at g f h x̂.

  module ExtH (α : ⟦ Assocᴸ ⟧T tt) (π : ⟦ K₄ ⟧T (tt , α)) (y₀ a b c x z : Ob) (x̂ : H y₀ x) (ẑ : H y₀ z)
              (g : H b c) (f : H a b) (h : H x a) (k : H z x) (k̂ : k ⊙ ẑ ≡ x̂) where

    π₃ : ⟦ Next.K' L₃ ⟧T (tt , α)
    π₃ = πL α π

    cellW : _
    cellW = L3.cell H m (tt , α) π₃ y₀ a b c x g f h x̂

    -- cell's right side is π₃ at the word, its point spelled through ptN.
    e₁ : tyOf (rhsOf cellW) ≡ᶠ tyOf (π₃ a b c g f x h y₀ x̂)
    e₁ = reflᶠ

    link : rhsOf cellW ≅ᶠ π₃ a b c g f x h y₀ x̂
    link = hᶠ e₁ reflᶠ

    -- The translated associator at refl lifts is the cell's value in J-form.
    QX : lhsOf cellW ≅ᶠ Xo α π a b c g f x h y₀ x̂
    QX = ≅ᶠ-tr cellW (≅ᶠ-tr link (≅ᶠ-sym (eXo α π a b c g f x h y₀ x̂)))

    -- Cells.K4K5K6's pentagonator of π.
    π' : M6.Cells.K₄ Ob m α
    π' = fst (K₄≃ H m α) π

    -- The hypothesis of extU, for any J-form cell Q₀ at refl lifts equal
    -- to the translated associator there.
    extHyp : (Q₀ : ExtU.QT H m α π' y₀ a b c x z x̂ ẑ g f h k k̂ (h ⊙ x̂) (f ⊙ (h ⊙ x̂)) (g ⊙ (f ⊙ (h ⊙ x̂))) refl refl refl)
           → Q₀ ≅ᶠ lhsOf cellW
           → ExtU.Sq H m α π' y₀ a b c x z x̂ ẑ g f h k k̂ (h ⊙ x̂) (f ⊙ (h ⊙ x̂)) (g ⊙ (f ⊙ (h ⊙ x̂))) refl refl refl Q₀
             ≡ π' g f h x̂
    extHyp Q₀ hQ =
      extChain (_⊙ x̂) (Ps.q α a b c g f x h y₀ x̂)
        (K5Al.pŝ H m α y₀ a b c x z (h ⊙ x̂) (f ⊙ (h ⊙ x̂)) (g ⊙ (f ⊙ (h ⊙ x̂))) x̂ ẑ g refl f refl h refl k k̂)
        (K5Al.pt̂ H m α y₀ a b c x z (h ⊙ x̂) (f ⊙ (h ⊙ x̂)) (g ⊙ (f ⊙ (h ⊙ x̂))) x̂ ẑ g refl f refl h refl k k̂)
        (∙-runit (Ps.E₁ α a b c g f x h y₀ x̂)) (ap-idf (Ps.E₃ α a b c g f x h y₀ x̂)) refl
        (≡ᶠ→≡ (≅→≡ᶠ (≅ᶠ-tr hQ QX))) (K₄≃-β α π a b c g f x h y₀ x̂)
