{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- Lemmas for restricting the comparison on cones of vertices and edges to a
-- triangle: lookups, transport, and the paths between the vertex labels.
--
-- Joint.Step10 combines them.
--
--   ix-ext, ap-≡ᶠ, apᵉᶠ   lookups after ΠTh-ext; images of outer equalities;
--   tr-natF, coe-tr, tr-comb, trDcG   transport (fibrant contexts);
--   AtC      at a cone c: the vertex path P₁v (compatG at [2]), κ, and
--            Dc-tr (S₁'s edge data moved along κ is restr's).
------------------------------------------------------------------------

module Cayley.Comparison.Assembly.Joint.Step06 where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences using (ap-id)
open import Cayley.Comparison.DependentSide.Thinnings using (Th ; _⊙_)
import Cayley.Comparison.DependentSide.Tower as DepN
open DepN
open import Cayley.Comparison.Assembly.Interface using (ΠTh-ext ; pairPath ; ≡ᶠ→≡)

------------------------------------------------------------------------
-- Outer equality, read inside.

apᵉᶠ : {A : SSet} {B : Set} (f : A → B) {x y : A} → x ≡ᵉ y → f x ≡ f y
apᵉᶠ f reflᵉ = refl

ap-≡ᶠ : {A B : Set} (f : A → B) {x y : A} (p : x ≡ᶠ y) → ap f (≡ᶠ→≡ p) ≡ ≡ᶠ→≡ (apᶠ f p)
ap-≡ᶠ f reflᶠ = refl

-- Lookups after ΠTh-ext.
private
  ap-fst-pp : {A B C : Set} (g : A → C) {a a' : A} {b b' : B} (p : a ≡ a') (q : b ≡ b')
            → ap (λ z → g (fst z)) (pairPath p q) ≡ ap g p
  ap-fst-pp g refl refl = refl

  ap-snd-pp : {A B C : Set} (g : B → C) {a a' : A} {b b' : B} (p : a ≡ a') (q : b ≡ b')
            → ap (λ z → g (snd z)) (pairPath p q) ≡ ap g q
  ap-snd-pp g refl refl = refl

ix-ext : (a b : ℕᵉ) {P : Thᵉ a b → Set} (p q : ΠTh a b P) (e : (θ : Thᵉ a b) → ix p θ ≡ ix q θ) (θ : Thᵉ a b)
       → ap (λ z → ix {a} {b} {P} z θ) (ΠTh-ext a b p q e) ≡ e θ
ix-ext zero    zero    p q e done     = ap-id (e done)
ix-ext zero    (suc b) p q e (skip θ) = ix-ext zero b p q (λ θ → e (skip θ)) θ
ix-ext (suc a) (suc b) p q e (keep θ) =
    ap-fst-pp (λ z → ix z θ) (ΠTh-ext a b (fst p) (fst q) (λ θ → e (keep θ))) _
  ∙ ix-ext a b (fst p) (fst q) (λ θ → e (keep θ)) θ
ix-ext (suc a) (suc b) p q e (skip θ) =
    ap-snd-pp (λ z → ix z θ) _ (ΠTh-ext (suc a) b (snd p) (snd q) (λ θ → e (skip θ)))
  ∙ ix-ext (suc a) b (snd p) (snd q) (λ θ → e (skip θ)) θ

------------------------------------------------------------------------
-- Transport (fibrant contexts only: an inner path cannot be split under
-- outer variables).

tr-natF : {Y : Set} (G G' : Y → Set) (h : (y : Y) → G y → G' y) {y₁ y₂ : Y} (P : y₁ ≡ y₂) (z : G y₁)
       → h y₂ (tr G P z) ≡ tr G' P (h y₁ z)
tr-natF G G' h refl z = refl

coe-tr : {A : Set} (P : A → Set) {x y : A} (e : x ≡ᶠ y) (z : P x) → coeᶠ (apᶠ P e) z ≡ tr P (≡ᶠ→≡ e) z
coe-tr P reflᶠ z = refl

tr-comb : {A B' : Set} (Q : B' → Set) (g : A → B') {x y : A} {b : B'} (R : b ≡ g x) (P : x ≡ y) (z : Q b)
        → tr (λ ℓ → Q (g ℓ)) P (tr Q R z) ≡ tr Q (R ∙ ap g P) z
tr-comb Q g refl refl z = refl

trDcG : {T C : Set} (d : T → Th 1 2 → C) {c₁ c₂ : Th 1 2 → C} (K : c₁ ≡ c₂)
        (y : Σ T (λ t → (σ : Th 1 2) → d t σ ≡ c₁ σ))
      → tr (λ c' → Σ T (λ t → (σ : Th 1 2) → d t σ ≡ c' σ)) K y ≡ (fst y , λ σ → snd y σ ∙ happly K σ)
trDcG d refl y = ap (λ δ → fst y , δ) (funext (λ σ → sym (∙-unitʳ (snd y σ))))

------------------------------------------------------------------------
-- compat₂.

import Cayley.Correctness.Translation.Words as W
open import Cayley.Comparison.Assembly.Interface using (StepP ; module Face ; _≤ᵉ_ ; ≤r ; ≤p ; CSᵀ ; Cᵀ ; e< ; eSk)
open import Cayley.Comparison.Assembly.Degrees01 using (T₁ ; P₁ ; S₁ ; T₂ ; Data₁)
open import Cayley.Comparison.Assembly.TowerHypotheses using (dim)
open import Cayley.Comparison.Assembly.Joint.Step03 using (compatG ; module D1)
open import Cayley.Comparison.Assembly.Joint.Step05 using (restr)

module AtC (L : Data₁) (n : ℕᵉ) (h' : dim W.zero ≤ᵉ n) (θ : Thᵉ (suc (dim W.zero)) (suc n))
           (c : CSᵀ (dim W.zero) T₂ L n h') where

  P₁v : res (suc zero) (fst (fst (e< (dim W.zero) T₂) L)) θ (fst (fst (eSk (dim W.zero) T₂ L n h') c))
      ≡ fst (fst (eSk (dim W.zero) T₂ L (dim W.zero) ≤r) (restr L n h' θ c))
  P₁v = compatG (StepP.pL P₁ L) n (≤p h') (suc (suc zero)) (≤p ≤r) θ (fst c)

  open D1 L using (Dc)

  v = fst c
  w = snd c

  -- Transport helpers.
  private
    trDc : {c₁ c₂ : Th 1 2 → fst L} (K : c₁ ≡ c₂) (y : Dc c₁)
         → tr Dc K y ≡ (fst y , λ σ → snd y σ ∙ happly K σ)
    trDc K y = trDcG (snd (snd L)) K y

  Dc-tr : {φ₀ φ₁ : Th 2 ⌈ suc n ⌉} (e : φ₀ ≡ φ₁) {c₂ : Th 1 2 → fst L} (A : (σ : Th 1 2) → v (φ₁ ⊙ σ) ≡ c₂ σ)
        → tr Dc (ap (λ φ σ → v (φ ⊙ σ)) e ∙ funext A) (w φ₀) ≡ (fst (w φ₁) , λ σ → snd (w φ₁) σ ∙ A σ)
  Dc-tr {φ₀} refl A = trDc (funext A) (w φ₀) ∙ ap (λ H → fst (w φ₀) , λ σ → snd (w φ₀) σ ∙ H σ) (happly-funext A)

  ixE₁ : (m : ℕᵉ) (hm : suc (suc zero) ≤ᵉ m) (u : Th 1 ⌈ suc m ⌉ → fst L) (y : _) (τ : Thᵉ (suc (suc zero)) (suc m)) → _
  ixE₁ m hm u y τ = Face.coneE-ix (suc zero) {Cᵀ (suc zero) T₁} {CSᵀ (suc zero) T₁} (e< (suc zero) T₁) (eSk (suc zero) T₁)
                      {StepP.C' P₁} (StepP.pL P₁) (StepP.pX P₁) (StepP.pC P₁) S₁ L m hm u y τ
