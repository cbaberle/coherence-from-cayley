{-# OPTIONS --two-level --without-K --termination-depth=3 --lossy-unification #-}

------------------------------------------------------------------------
-- The J rules at edges and at triangles give results that are related by
-- coercions when all their data are.
--
-- At levels ≥ 3 Jt's label is the Reedy J, compared in Conversions.Step12.
-- At level 1 it is NatI's JR, and at level 2 NatTri's JT (through the opaque
-- Model.JTriangles.T2.L1.At.B.Jlab2 and its β-lemma Jlab2-c).  Both are
-- compared pointwise, as Conversions.Step10.Jstd-rel:
--
--   JR-rel     NatI's JR along coercions of every datum: the vertex
--              points first, then the relation, its point, the vertex
--              motives, the edge motive (funextᴺ at related arguments),
--              the bases, and last the endpoints and paths, which are
--              never matched as inner paths;
--   JT-rel     the same for NatTri's JT: vertex points, edge relations,
--              their points, the triangle relation, its point, the
--              vertex, edge and triangle motives, the bases, the
--              endpoints and paths.
------------------------------------------------------------------------

module Cayley.Comparison.Model.Conversions.Step11 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (_≡ᶠ_ ; reflᶠ)
open import Cayley.Comparison.Model.Reindexing using (CoeOf ; cmk)
open import Cayley.Correctness.Syntax.RelationalModel using (PathOver2 ; JR)
open import Cayley.Comparison.Naturality.Triangles.Generic using (Tri ; PO3 ; JT)
open import Cayley.Comparison.Model.Conversions.Step07 using (funextᴺ)

private
  cr : {A : Set} {x : A} → CoeOf x x
  cr = cmk reflᶠ reflᶠ

------------------------------------------------------------------------
-- NatI's JR.

-- The motives of Jstd (vertices) and JR (edges), as types.
VMot : {A : Set} → A → Set₁
VMot {A} a = (z : A) → a ≡ z → Set

EMot : {A₁ A₂ : Set} (R : A₁ → A₂ → Set) {a₁ : A₁} {a₂ : A₂} (aᵣ : R a₁ a₂) → VMot a₁ → VMot a₂ → Set₁
EMot {A₁} {A₂} R {a₁} {a₂} aᵣ C₁ C₂ =
  (y₁ : A₁) (y₂ : A₂) (yᵣ : R y₁ y₂) (q₁ : a₁ ≡ y₁) (q₂ : a₂ ≡ y₂) → PathOver2 R q₁ q₂ aᵣ yᵣ → C₁ y₁ q₁ → C₂ y₂ q₂ → Set

-- Motives at related arguments agree.
VRel : {A' A : Set} {a' : A'} {a : A} → VMot a' → VMot a → SSet₁
VRel {A'} {A} {a'} {a} C' C = (z' : A') (p' : a' ≡ z') (z : A) (p : a ≡ z) → CoeOf z z' → CoeOf p p' → C' z' p' ≡ᶠ C z p

ERel : {A₁' A₂' A₁ A₂ : Set} {R' : A₁' → A₂' → Set} {R : A₁ → A₂ → Set} {a₁' : A₁'} {a₂' : A₂'} {a₁ : A₁} {a₂ : A₂}
       {aᵣ' : R' a₁' a₂'} {aᵣ : R a₁ a₂} {C₁' : VMot a₁'} {C₂' : VMot a₂'} {C₁ : VMot a₁} {C₂ : VMot a₂}
     → EMot R' aᵣ' C₁' C₂' → EMot R aᵣ C₁ C₂ → SSet₁
ERel {A₁'} {A₂'} {A₁} {A₂} {R'} {R} {a₁'} {a₂'} {a₁} {a₂} {aᵣ'} {aᵣ} {C₁'} {C₂'} {C₁} {C₂} Cᵣ' Cᵣ =
  (y₁' : A₁') (y₂' : A₂') (yᵣ' : R' y₁' y₂') (q₁' : a₁' ≡ y₁') (q₂' : a₂' ≡ y₂') (qᵣ' : PathOver2 R' q₁' q₂' aᵣ' yᵣ')
  (c₁' : C₁' y₁' q₁') (c₂' : C₂' y₂' q₂')
  (y₁ : A₁) (y₂ : A₂) (yᵣ : R y₁ y₂) (q₁ : a₁ ≡ y₁) (q₂ : a₂ ≡ y₂) (qᵣ : PathOver2 R q₁ q₂ aᵣ yᵣ) (c₁ : C₁ y₁ q₁) (c₂ : C₂ y₂ q₂)
  → CoeOf y₁ y₁' → CoeOf y₂ y₂' → CoeOf yᵣ yᵣ' → CoeOf q₁ q₁' → CoeOf q₂ q₂' → CoeOf qᵣ qᵣ' → CoeOf c₁ c₁' → CoeOf c₂ c₂'
  → Cᵣ' y₁' y₂' yᵣ' q₁' q₂' qᵣ' c₁' c₂' ≡ᶠ Cᵣ y₁ y₂ yᵣ q₁ q₂ qᵣ c₁ c₂

private
  ER : {A₁ A₂ : Set} (R : A₁ → A₂ → Set) {a₁ : A₁} {a₂ : A₂} (aᵣ : R a₁ a₂) → VMot a₁ → VMot a₂ → Set₁
  ER = EMot

  JR-fin : {A₁ A₂ : Set} (R : A₁ → A₂ → Set) {a₁ : A₁} {a₂ : A₂} (aᵣ : R a₁ a₂)
           (C₁ : (y : A₁) → a₁ ≡ y → Set) (C₂ : (y : A₂) → a₂ ≡ y → Set) {Cᵣ' Cᵣ : ER R aᵣ C₁ C₂} → Cᵣ' ≡ᶠ Cᵣ
         → {d₁' d₁ : C₁ a₁ refl} {d₂' d₂ : C₂ a₂ refl} → CoeOf d₁' d₁ → CoeOf d₂' d₂
         → {dᵣ' : Cᵣ' a₁ a₂ aᵣ refl refl refl d₁' d₂'} {dᵣ : Cᵣ a₁ a₂ aᵣ refl refl refl d₁ d₂} → CoeOf dᵣ' dᵣ
         → {y₁ : A₁} {y₂ : A₂} {yᵣ : R y₁ y₂} (q₁ : a₁ ≡ y₁) (q₂ : a₂ ≡ y₂) (qᵣ : PathOver2 R q₁ q₂ aᵣ yᵣ)
         → CoeOf (JR R aᵣ C₁ C₂ Cᵣ' dᵣ' q₁ q₂ qᵣ) (JR R aᵣ C₁ C₂ Cᵣ dᵣ q₁ q₂ qᵣ)
  JR-fin R aᵣ C₁ C₂ reflᶠ (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ) q₁ q₂ qᵣ = cmk reflᶠ reflᶠ

  JR-mid : {A₁ A₂ : Set} {a₁ : A₁} {a₂ : A₂} {R' R : A₁ → A₂ → Set} → R' ≡ᶠ R
         → {aᵣ' : R' a₁ a₂} {aᵣ : R a₁ a₂} → CoeOf aᵣ aᵣ'
         → {C₁' C₁ : (y : A₁) → a₁ ≡ y → Set} → C₁' ≡ᶠ C₁ → {C₂' C₂ : (y : A₂) → a₂ ≡ y → Set} → C₂' ≡ᶠ C₂
         → {Cᵣ' : ER R' aᵣ' C₁' C₂'} {Cᵣ : ER R aᵣ C₁ C₂}
         → ((y₁' : A₁) (y₂' : A₂) (yᵣ' : R' y₁' y₂') (q₁' : a₁ ≡ y₁') (q₂' : a₂ ≡ y₂') (qᵣ' : PathOver2 R' q₁' q₂' aᵣ' yᵣ')
            (c₁' : C₁' y₁' q₁') (c₂' : C₂' y₂' q₂')
            (y₁ : A₁) (y₂ : A₂) (yᵣ : R y₁ y₂) (q₁ : a₁ ≡ y₁) (q₂ : a₂ ≡ y₂) (qᵣ : PathOver2 R q₁ q₂ aᵣ yᵣ)
            (c₁ : C₁ y₁ q₁) (c₂ : C₂ y₂ q₂)
            → CoeOf y₁ y₁' → CoeOf y₂ y₂' → CoeOf yᵣ yᵣ' → CoeOf q₁ q₁' → CoeOf q₂ q₂' → CoeOf qᵣ qᵣ'
            → CoeOf c₁ c₁' → CoeOf c₂ c₂'
            → Cᵣ' y₁' y₂' yᵣ' q₁' q₂' qᵣ' c₁' c₂' ≡ᶠ Cᵣ y₁ y₂ yᵣ q₁ q₂ qᵣ c₁ c₂)
         → {d₁' : C₁' a₁ refl} {d₁ : C₁ a₁ refl} → CoeOf d₁' d₁ → {d₂' : C₂' a₂ refl} {d₂ : C₂ a₂ refl} → CoeOf d₂' d₂
         → {dᵣ' : Cᵣ' a₁ a₂ aᵣ' refl refl refl d₁' d₂'} {dᵣ : Cᵣ a₁ a₂ aᵣ refl refl refl d₁ d₂} → CoeOf dᵣ' dᵣ
         → {y₁' y₁ : A₁} {y₂' y₂ : A₂} {yᵣ' : R' y₁' y₂'} {yᵣ : R y₁ y₂}
           (q₁' : a₁ ≡ y₁') (q₂' : a₂ ≡ y₂') (qᵣ' : PathOver2 R' q₁' q₂' aᵣ' yᵣ')
           (q₁ : a₁ ≡ y₁) (q₂ : a₂ ≡ y₂) (qᵣ : PathOver2 R q₁ q₂ aᵣ yᵣ)
         → CoeOf y₁ y₁' → CoeOf y₂ y₂' → CoeOf yᵣ yᵣ' → CoeOf q₁ q₁' → CoeOf q₂ q₂' → CoeOf qᵣ qᵣ'
         → CoeOf (JR R' aᵣ' C₁' C₂' Cᵣ' dᵣ' q₁' q₂' qᵣ') (JR R aᵣ C₁ C₂ Cᵣ dᵣ q₁ q₂ qᵣ)
  JR-mid {R = R} reflᶠ {aᵣ = aᵣ} (cmk reflᶠ reflᶠ) {C₁ = C₁} reflᶠ {C₂ = C₂} reflᶠ hCᵣ h₁ h₂ hᵣ q₁' q₂' qᵣ' .q₁' .q₂' .qᵣ'
         (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ) =
    JR-fin R aᵣ C₁ C₂
           (funextᴺ (λ y₁ → funextᴺ (λ y₂ → funextᴺ (λ yᵣ → funextᴺ (λ q₁ → funextᴺ (λ q₂ → funextᴺ (λ qᵣ →
              funextᴺ (λ c₁ → funextᴺ (λ c₂ → hCᵣ y₁ y₂ yᵣ q₁ q₂ qᵣ c₁ c₂ y₁ y₂ yᵣ q₁ q₂ qᵣ c₁ c₂ cr cr cr cr cr cr cr cr)))))))))
           h₁ h₂ hᵣ q₁' q₂' qᵣ'

JR-rel : {A₁' A₂' A₁ A₂ : Set} {a₁' : A₁'} {a₂' : A₂'} {a₁ : A₁} {a₂ : A₂} → CoeOf a₁ a₁' → CoeOf a₂ a₂'
       → {R' : A₁' → A₂' → Set} {R : A₁ → A₂ → Set}
       → ((x₁' : A₁') (x₂' : A₂') (x₁ : A₁) (x₂ : A₂) → CoeOf x₁ x₁' → CoeOf x₂ x₂' → R' x₁' x₂' ≡ᶠ R x₁ x₂)
       → {aᵣ' : R' a₁' a₂'} {aᵣ : R a₁ a₂} → CoeOf aᵣ aᵣ'
       → {C₁' : (y : A₁') → a₁' ≡ y → Set} {C₁ : (y : A₁) → a₁ ≡ y → Set}
       → ((z' : A₁') (p' : a₁' ≡ z') (z : A₁) (p : a₁ ≡ z) → CoeOf z z' → CoeOf p p' → C₁' z' p' ≡ᶠ C₁ z p)
       → {C₂' : (y : A₂') → a₂' ≡ y → Set} {C₂ : (y : A₂) → a₂ ≡ y → Set}
       → ((z' : A₂') (p' : a₂' ≡ z') (z : A₂) (p : a₂ ≡ z) → CoeOf z z' → CoeOf p p' → C₂' z' p' ≡ᶠ C₂ z p)
       → {Cᵣ' : ER R' aᵣ' C₁' C₂'} {Cᵣ : ER R aᵣ C₁ C₂}
       → ((y₁' : A₁') (y₂' : A₂') (yᵣ' : R' y₁' y₂') (q₁' : a₁' ≡ y₁') (q₂' : a₂' ≡ y₂') (qᵣ' : PathOver2 R' q₁' q₂' aᵣ' yᵣ')
          (c₁' : C₁' y₁' q₁') (c₂' : C₂' y₂' q₂')
          (y₁ : A₁) (y₂ : A₂) (yᵣ : R y₁ y₂) (q₁ : a₁ ≡ y₁) (q₂ : a₂ ≡ y₂) (qᵣ : PathOver2 R q₁ q₂ aᵣ yᵣ)
          (c₁ : C₁ y₁ q₁) (c₂ : C₂ y₂ q₂)
          → CoeOf y₁ y₁' → CoeOf y₂ y₂' → CoeOf yᵣ yᵣ' → CoeOf q₁ q₁' → CoeOf q₂ q₂' → CoeOf qᵣ qᵣ'
          → CoeOf c₁ c₁' → CoeOf c₂ c₂'
          → Cᵣ' y₁' y₂' yᵣ' q₁' q₂' qᵣ' c₁' c₂' ≡ᶠ Cᵣ y₁ y₂ yᵣ q₁ q₂ qᵣ c₁ c₂)
       → {d₁' : C₁' a₁' refl} {d₁ : C₁ a₁ refl} → CoeOf d₁' d₁ → {d₂' : C₂' a₂' refl} {d₂ : C₂ a₂ refl} → CoeOf d₂' d₂
       → {dᵣ' : Cᵣ' a₁' a₂' aᵣ' refl refl refl d₁' d₂'} {dᵣ : Cᵣ a₁ a₂ aᵣ refl refl refl d₁ d₂} → CoeOf dᵣ' dᵣ
       → {y₁' : A₁'} {y₁ : A₁} {y₂' : A₂'} {y₂ : A₂} {yᵣ' : R' y₁' y₂'} {yᵣ : R y₁ y₂}
         (q₁' : a₁' ≡ y₁') (q₂' : a₂' ≡ y₂') (qᵣ' : PathOver2 R' q₁' q₂' aᵣ' yᵣ')
         (q₁ : a₁ ≡ y₁) (q₂ : a₂ ≡ y₂) (qᵣ : PathOver2 R q₁ q₂ aᵣ yᵣ)
       → CoeOf y₁ y₁' → CoeOf y₂ y₂' → CoeOf yᵣ yᵣ' → CoeOf q₁ q₁' → CoeOf q₂ q₂' → CoeOf qᵣ qᵣ'
       → CoeOf (JR R' aᵣ' C₁' C₂' Cᵣ' dᵣ' q₁' q₂' qᵣ') (JR R aᵣ C₁ C₂ Cᵣ dᵣ q₁ q₂ qᵣ)
JR-rel (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ) hR hᵣ hC₁ hC₂ hCᵣ =
  JR-mid (funextᴺ (λ x₁ → funextᴺ (λ x₂ → hR x₁ x₂ x₁ x₂ cr cr))) hᵣ
         (funextᴺ (λ z → funextᴺ (λ p → hC₁ z p z p cr cr))) (funextᴺ (λ z → funextᴺ (λ p → hC₂ z p z p cr cr))) hCᵣ

------------------------------------------------------------------------
-- NatTri's JT.

TMot : {A₁ A₂ A₃ : Set} {A₁₂ : A₁ → A₂ → Set} {A₂₃ : A₂ → A₃ → Set} {A₁₃ : A₁ → A₃ → Set} (Aᵀ : Tri A₁₂ A₂₃ A₁₃)
       {a₁ : A₁} {a₂ : A₂} {a₃ : A₃} {a₁₂ : A₁₂ a₁ a₂} {a₂₃ : A₂₃ a₂ a₃} {a₁₃ : A₁₃ a₁ a₃} → Aᵀ a₁ a₂ a₃ a₁₂ a₂₃ a₁₃
     → (C₁ : VMot a₁) (C₂ : VMot a₂) (C₃ : VMot a₃) → EMot A₁₂ a₁₂ C₁ C₂ → EMot A₂₃ a₂₃ C₂ C₃ → EMot A₁₃ a₁₃ C₁ C₃ → Set₁
TMot {A₁} {A₂} {A₃} {A₁₂} {A₂₃} {A₁₃} Aᵀ {a₁} {a₂} {a₃} {a₁₂} {a₂₃} {a₁₃} aᵀ C₁ C₂ C₃ C₁₂ C₂₃ C₁₃ =
  (z₁ : A₁) (z₂ : A₂) (z₃ : A₃) (z₁₂ : A₁₂ z₁ z₂) (z₂₃ : A₂₃ z₂ z₃) (z₁₃ : A₁₃ z₁ z₃) (zᵀ : Aᵀ z₁ z₂ z₃ z₁₂ z₂₃ z₁₃)
  (r₁ : a₁ ≡ z₁) (r₂ : a₂ ≡ z₂) (r₃ : a₃ ≡ z₃) (r₁₂ : PathOver2 A₁₂ r₁ r₂ a₁₂ z₁₂) (r₂₃ : PathOver2 A₂₃ r₂ r₃ a₂₃ z₂₃)
  (r₁₃ : PathOver2 A₁₃ r₁ r₃ a₁₃ z₁₃) → PO3 Aᵀ r₁ r₂ r₃ r₁₂ r₂₃ r₁₃ aᵀ zᵀ
  → (c₁ : C₁ z₁ r₁) (c₂ : C₂ z₂ r₂) (c₃ : C₃ z₃ r₃) → C₁₂ z₁ z₂ z₁₂ r₁ r₂ r₁₂ c₁ c₂ → C₂₃ z₂ z₃ z₂₃ r₂ r₃ r₂₃ c₂ c₃
  → C₁₃ z₁ z₃ z₁₃ r₁ r₃ r₁₃ c₁ c₃ → Set

TRel : {A₁' A₂' A₃' : Set} {A₁₂' : A₁' → A₂' → Set} {A₂₃' : A₂' → A₃' → Set} {A₁₃' : A₁' → A₃' → Set} {Aᵀ' : Tri A₁₂' A₂₃' A₁₃'}
       {a₁' : A₁'} {a₂' : A₂'} {a₃' : A₃'} {a₁₂' : A₁₂' a₁' a₂'} {a₂₃' : A₂₃' a₂' a₃'} {a₁₃' : A₁₃' a₁' a₃'}
       {aᵀ' : Aᵀ' a₁' a₂' a₃' a₁₂' a₂₃' a₁₃'} {C₁' : VMot a₁'} {C₂' : VMot a₂'} {C₃' : VMot a₃'}
       {C₁₂' : EMot A₁₂' a₁₂' C₁' C₂'} {C₂₃' : EMot A₂₃' a₂₃' C₂' C₃'} {C₁₃' : EMot A₁₃' a₁₃' C₁' C₃'}
       {A₁ A₂ A₃ : Set} {A₁₂ : A₁ → A₂ → Set} {A₂₃ : A₂ → A₃ → Set} {A₁₃ : A₁ → A₃ → Set} {Aᵀ : Tri A₁₂ A₂₃ A₁₃}
       {a₁ : A₁} {a₂ : A₂} {a₃ : A₃} {a₁₂ : A₁₂ a₁ a₂} {a₂₃ : A₂₃ a₂ a₃} {a₁₃ : A₁₃ a₁ a₃}
       {aᵀ : Aᵀ a₁ a₂ a₃ a₁₂ a₂₃ a₁₃} {C₁ : VMot a₁} {C₂ : VMot a₂} {C₃ : VMot a₃}
       {C₁₂ : EMot A₁₂ a₁₂ C₁ C₂} {C₂₃ : EMot A₂₃ a₂₃ C₂ C₃} {C₁₃ : EMot A₁₃ a₁₃ C₁ C₃}
     → TMot Aᵀ' aᵀ' C₁' C₂' C₃' C₁₂' C₂₃' C₁₃' → TMot Aᵀ aᵀ C₁ C₂ C₃ C₁₂ C₂₃ C₁₃ → SSet₁
TRel {A₁'} {A₂'} {A₃'} {A₁₂'} {A₂₃'} {A₁₃'} {Aᵀ'} {a₁'} {a₂'} {a₃'} {a₁₂'} {a₂₃'} {a₁₃'} {aᵀ'} {C₁'} {C₂'} {C₃'} {C₁₂'} {C₂₃'} {C₁₃'}
     {A₁} {A₂} {A₃} {A₁₂} {A₂₃} {A₁₃} {Aᵀ} {a₁} {a₂} {a₃} {a₁₂} {a₂₃} {a₁₃} {aᵀ} {C₁} {C₂} {C₃} {C₁₂} {C₂₃} {C₁₃} Cᵀ' Cᵀ =
  (z₁' : A₁') (z₂' : A₂') (z₃' : A₃') (z₁₂' : A₁₂' z₁' z₂') (z₂₃' : A₂₃' z₂' z₃') (z₁₃' : A₁₃' z₁' z₃') (zᵀ' : Aᵀ' z₁' z₂' z₃' z₁₂' z₂₃' z₁₃')
  (r₁' : a₁' ≡ z₁') (r₂' : a₂' ≡ z₂') (r₃' : a₃' ≡ z₃') (r₁₂' : PathOver2 A₁₂' r₁' r₂' a₁₂' z₁₂') (r₂₃' : PathOver2 A₂₃' r₂' r₃' a₂₃' z₂₃')
  (r₁₃' : PathOver2 A₁₃' r₁' r₃' a₁₃' z₁₃') (rᵀ' : PO3 Aᵀ' r₁' r₂' r₃' r₁₂' r₂₃' r₁₃' aᵀ' zᵀ')
  (c₁' : C₁' z₁' r₁') (c₂' : C₂' z₂' r₂') (c₃' : C₃' z₃' r₃') (c₁₂' : C₁₂' z₁' z₂' z₁₂' r₁' r₂' r₁₂' c₁' c₂')
  (c₂₃' : C₂₃' z₂' z₃' z₂₃' r₂' r₃' r₂₃' c₂' c₃') (c₁₃' : C₁₃' z₁' z₃' z₁₃' r₁' r₃' r₁₃' c₁' c₃')
  (z₁ : A₁) (z₂ : A₂) (z₃ : A₃) (z₁₂ : A₁₂ z₁ z₂) (z₂₃ : A₂₃ z₂ z₃) (z₁₃ : A₁₃ z₁ z₃) (zᵀ : Aᵀ z₁ z₂ z₃ z₁₂ z₂₃ z₁₃)
  (r₁ : a₁ ≡ z₁) (r₂ : a₂ ≡ z₂) (r₃ : a₃ ≡ z₃) (r₁₂ : PathOver2 A₁₂ r₁ r₂ a₁₂ z₁₂) (r₂₃ : PathOver2 A₂₃ r₂ r₃ a₂₃ z₂₃)
  (r₁₃ : PathOver2 A₁₃ r₁ r₃ a₁₃ z₁₃) (rᵀ : PO3 Aᵀ r₁ r₂ r₃ r₁₂ r₂₃ r₁₃ aᵀ zᵀ)
  (c₁ : C₁ z₁ r₁) (c₂ : C₂ z₂ r₂) (c₃ : C₃ z₃ r₃) (c₁₂ : C₁₂ z₁ z₂ z₁₂ r₁ r₂ r₁₂ c₁ c₂)
  (c₂₃ : C₂₃ z₂ z₃ z₂₃ r₂ r₃ r₂₃ c₂ c₃) (c₁₃ : C₁₃ z₁ z₃ z₁₃ r₁ r₃ r₁₃ c₁ c₃)
  → CoeOf z₁ z₁' → CoeOf z₂ z₂' → CoeOf z₃ z₃' → CoeOf z₁₂ z₁₂' → CoeOf z₂₃ z₂₃' → CoeOf z₁₃ z₁₃' → CoeOf zᵀ zᵀ'
  → CoeOf r₁ r₁' → CoeOf r₂ r₂' → CoeOf r₃ r₃' → CoeOf r₁₂ r₁₂' → CoeOf r₂₃ r₂₃' → CoeOf r₁₃ r₁₃' → CoeOf rᵀ rᵀ'
  → CoeOf c₁ c₁' → CoeOf c₂ c₂' → CoeOf c₃ c₃' → CoeOf c₁₂ c₁₂' → CoeOf c₂₃ c₂₃' → CoeOf c₁₃ c₁₃'
  → Cᵀ' z₁' z₂' z₃' z₁₂' z₂₃' z₁₃' zᵀ' r₁' r₂' r₃' r₁₂' r₂₃' r₁₃' rᵀ' c₁' c₂' c₃' c₁₂' c₂₃' c₁₃'
    ≡ᶠ Cᵀ z₁ z₂ z₃ z₁₂ z₂₃ z₁₃ zᵀ r₁ r₂ r₃ r₁₂ r₂₃ r₁₃ rᵀ c₁ c₂ c₃ c₁₂ c₂₃ c₁₃

private
  JT-fin : {A₁ A₂ A₃ : Set} {A₁₂ : A₁ → A₂ → Set} {A₂₃ : A₂ → A₃ → Set} {A₁₃ : A₁ → A₃ → Set} (Aᵀ : Tri A₁₂ A₂₃ A₁₃)
           {a₁ : A₁} {a₂ : A₂} {a₃ : A₃} {a₁₂ : A₁₂ a₁ a₂} {a₂₃ : A₂₃ a₂ a₃} {a₁₃ : A₁₃ a₁ a₃} (aᵀ : Aᵀ a₁ a₂ a₃ a₁₂ a₂₃ a₁₃)
           (C₁ : VMot a₁) (C₂ : VMot a₂) (C₃ : VMot a₃) (C₁₂ : EMot A₁₂ a₁₂ C₁ C₂) (C₂₃ : EMot A₂₃ a₂₃ C₂ C₃)
           (C₁₃ : EMot A₁₃ a₁₃ C₁ C₃) {Cᵀ' Cᵀ : TMot Aᵀ aᵀ C₁ C₂ C₃ C₁₂ C₂₃ C₁₃} → Cᵀ' ≡ᶠ Cᵀ
         → {d₁' d₁ : C₁ a₁ refl} {d₂' d₂ : C₂ a₂ refl} {d₃' d₃ : C₃ a₃ refl} → CoeOf d₁' d₁ → CoeOf d₂' d₂ → CoeOf d₃' d₃
         → {d₁₂' : C₁₂ a₁ a₂ a₁₂ refl refl refl d₁' d₂'} {d₁₂ : C₁₂ a₁ a₂ a₁₂ refl refl refl d₁ d₂}
           {d₂₃' : C₂₃ a₂ a₃ a₂₃ refl refl refl d₂' d₃'} {d₂₃ : C₂₃ a₂ a₃ a₂₃ refl refl refl d₂ d₃}
           {d₁₃' : C₁₃ a₁ a₃ a₁₃ refl refl refl d₁' d₃'} {d₁₃ : C₁₃ a₁ a₃ a₁₃ refl refl refl d₁ d₃}
         → CoeOf d₁₂' d₁₂ → CoeOf d₂₃' d₂₃ → CoeOf d₁₃' d₁₃
         → {dᵀ' : Cᵀ' a₁ a₂ a₃ a₁₂ a₂₃ a₁₃ aᵀ refl refl refl refl refl refl refl d₁' d₂' d₃' d₁₂' d₂₃' d₁₃'}
           {dᵀ : Cᵀ a₁ a₂ a₃ a₁₂ a₂₃ a₁₃ aᵀ refl refl refl refl refl refl refl d₁ d₂ d₃ d₁₂ d₂₃ d₁₃} → CoeOf dᵀ' dᵀ
         → {z₁ : A₁} {z₂ : A₂} {z₃ : A₃} {z₁₂ : A₁₂ z₁ z₂} {z₂₃ : A₂₃ z₂ z₃} {z₁₃ : A₁₃ z₁ z₃} {zᵀ : Aᵀ z₁ z₂ z₃ z₁₂ z₂₃ z₁₃}
           (r₁ : a₁ ≡ z₁) (r₂ : a₂ ≡ z₂) (r₃ : a₃ ≡ z₃) (r₁₂ : PathOver2 A₁₂ r₁ r₂ a₁₂ z₁₂) (r₂₃ : PathOver2 A₂₃ r₂ r₃ a₂₃ z₂₃)
           (r₁₃ : PathOver2 A₁₃ r₁ r₃ a₁₃ z₁₃) (rᵀ : PO3 Aᵀ r₁ r₂ r₃ r₁₂ r₂₃ r₁₃ aᵀ zᵀ)
         → CoeOf (JT Aᵀ aᵀ C₁ C₂ C₃ C₁₂ C₂₃ C₁₃ Cᵀ' dᵀ' r₁ r₂ r₃ r₁₂ r₂₃ r₁₃ rᵀ)
                 (JT Aᵀ aᵀ C₁ C₂ C₃ C₁₂ C₂₃ C₁₃ Cᵀ dᵀ r₁ r₂ r₃ r₁₂ r₂₃ r₁₃ rᵀ)
  JT-fin Aᵀ aᵀ C₁ C₂ C₃ C₁₂ C₂₃ C₁₃ reflᶠ (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ)
         (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ) r₁ r₂ r₃ r₁₂ r₂₃ r₁₃ rᵀ = cmk reflᶠ reflᶠ

  -- After the vertices, edges, their points and the vertex motives.
  JT-m2 : {A₁ A₂ A₃ : Set} {A₁₂ : A₁ → A₂ → Set} {A₂₃ : A₂ → A₃ → Set} {A₁₃ : A₁ → A₃ → Set}
          {a₁ : A₁} {a₂ : A₂} {a₃ : A₃} {a₁₂ : A₁₂ a₁ a₂} {a₂₃ : A₂₃ a₂ a₃} {a₁₃ : A₁₃ a₁ a₃}
          {Aᵀ' Aᵀ : Tri A₁₂ A₂₃ A₁₃} → Aᵀ' ≡ᶠ Aᵀ
        → {aᵀ' : Aᵀ' a₁ a₂ a₃ a₁₂ a₂₃ a₁₃} {aᵀ : Aᵀ a₁ a₂ a₃ a₁₂ a₂₃ a₁₃} → CoeOf aᵀ aᵀ'
        → (C₁ : VMot a₁) (C₂ : VMot a₂) (C₃ : VMot a₃)
        → {C₁₂' C₁₂ : EMot A₁₂ a₁₂ C₁ C₂} → C₁₂' ≡ᶠ C₁₂ → {C₂₃' C₂₃ : EMot A₂₃ a₂₃ C₂ C₃} → C₂₃' ≡ᶠ C₂₃
        → {C₁₃' C₁₃ : EMot A₁₃ a₁₃ C₁ C₃} → C₁₃' ≡ᶠ C₁₃
        → {Cᵀ' : TMot Aᵀ' aᵀ' C₁ C₂ C₃ C₁₂' C₂₃' C₁₃'} {Cᵀ : TMot Aᵀ aᵀ C₁ C₂ C₃ C₁₂ C₂₃ C₁₃} → TRel Cᵀ' Cᵀ
        → {d₁' d₁ : C₁ a₁ refl} {d₂' d₂ : C₂ a₂ refl} {d₃' d₃ : C₃ a₃ refl} → CoeOf d₁' d₁ → CoeOf d₂' d₂ → CoeOf d₃' d₃
        → {d₁₂' : C₁₂' a₁ a₂ a₁₂ refl refl refl d₁' d₂'} {d₁₂ : C₁₂ a₁ a₂ a₁₂ refl refl refl d₁ d₂}
          {d₂₃' : C₂₃' a₂ a₃ a₂₃ refl refl refl d₂' d₃'} {d₂₃ : C₂₃ a₂ a₃ a₂₃ refl refl refl d₂ d₃}
          {d₁₃' : C₁₃' a₁ a₃ a₁₃ refl refl refl d₁' d₃'} {d₁₃ : C₁₃ a₁ a₃ a₁₃ refl refl refl d₁ d₃}
        → CoeOf d₁₂' d₁₂ → CoeOf d₂₃' d₂₃ → CoeOf d₁₃' d₁₃
        → {dᵀ' : Cᵀ' a₁ a₂ a₃ a₁₂ a₂₃ a₁₃ aᵀ' refl refl refl refl refl refl refl d₁' d₂' d₃' d₁₂' d₂₃' d₁₃'}
          {dᵀ : Cᵀ a₁ a₂ a₃ a₁₂ a₂₃ a₁₃ aᵀ refl refl refl refl refl refl refl d₁ d₂ d₃ d₁₂ d₂₃ d₁₃} → CoeOf dᵀ' dᵀ
        → {z₁' z₁ : A₁} {z₂' z₂ : A₂} {z₃' z₃ : A₃} {z₁₂' : A₁₂ z₁' z₂'} {z₁₂ : A₁₂ z₁ z₂} {z₂₃' : A₂₃ z₂' z₃'}
          {z₂₃ : A₂₃ z₂ z₃} {z₁₃' : A₁₃ z₁' z₃'} {z₁₃ : A₁₃ z₁ z₃} {zᵀ' : Aᵀ' z₁' z₂' z₃' z₁₂' z₂₃' z₁₃'}
          {zᵀ : Aᵀ z₁ z₂ z₃ z₁₂ z₂₃ z₁₃}
          (r₁' : a₁ ≡ z₁') (r₂' : a₂ ≡ z₂') (r₃' : a₃ ≡ z₃') (r₁₂' : PathOver2 A₁₂ r₁' r₂' a₁₂ z₁₂')
          (r₂₃' : PathOver2 A₂₃ r₂' r₃' a₂₃ z₂₃') (r₁₃' : PathOver2 A₁₃ r₁' r₃' a₁₃ z₁₃') (rᵀ' : PO3 Aᵀ' r₁' r₂' r₃' r₁₂' r₂₃' r₁₃' aᵀ' zᵀ')
          (r₁ : a₁ ≡ z₁) (r₂ : a₂ ≡ z₂) (r₃ : a₃ ≡ z₃) (r₁₂ : PathOver2 A₁₂ r₁ r₂ a₁₂ z₁₂) (r₂₃ : PathOver2 A₂₃ r₂ r₃ a₂₃ z₂₃)
          (r₁₃ : PathOver2 A₁₃ r₁ r₃ a₁₃ z₁₃) (rᵀ : PO3 Aᵀ r₁ r₂ r₃ r₁₂ r₂₃ r₁₃ aᵀ zᵀ)
        → CoeOf z₁ z₁' → CoeOf z₂ z₂' → CoeOf z₃ z₃' → CoeOf z₁₂ z₁₂' → CoeOf z₂₃ z₂₃' → CoeOf z₁₃ z₁₃' → CoeOf zᵀ zᵀ'
        → CoeOf r₁ r₁' → CoeOf r₂ r₂' → CoeOf r₃ r₃' → CoeOf r₁₂ r₁₂' → CoeOf r₂₃ r₂₃' → CoeOf r₁₃ r₁₃' → CoeOf rᵀ rᵀ'
        → CoeOf (JT Aᵀ' aᵀ' C₁ C₂ C₃ C₁₂' C₂₃' C₁₃' Cᵀ' dᵀ' r₁' r₂' r₃' r₁₂' r₂₃' r₁₃' rᵀ')
                (JT Aᵀ aᵀ C₁ C₂ C₃ C₁₂ C₂₃ C₁₃ Cᵀ dᵀ r₁ r₂ r₃ r₁₂ r₂₃ r₁₃ rᵀ)
  JT-m2 {Aᵀ = Aᵀ} reflᶠ {aᵀ = aᵀ} (cmk reflᶠ reflᶠ) C₁ C₂ C₃ {C₁₂ = C₁₂} reflᶠ {C₂₃ = C₂₃} reflᶠ {C₁₃ = C₁₃} reflᶠ hCᵀ
        h₁ h₂ h₃ h₁₂ h₂₃ h₁₃ hᵀ r₁' r₂' r₃' r₁₂' r₂₃' r₁₃' rᵀ' .r₁' .r₂' .r₃' .r₁₂' .r₂₃' .r₁₃' .rᵀ'
        (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ)
        (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ)
        (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ) =
    JT-fin Aᵀ aᵀ C₁ C₂ C₃ C₁₂ C₂₃ C₁₃
           (funextᴺ (λ z₁ → funextᴺ (λ z₂ → funextᴺ (λ z₃ → funextᴺ (λ z₁₂ → funextᴺ (λ z₂₃ → funextᴺ (λ z₁₃ →
            funextᴺ (λ zᵀ → funextᴺ (λ r₁ → funextᴺ (λ r₂ → funextᴺ (λ r₃ → funextᴺ (λ r₁₂ → funextᴺ (λ r₂₃ →
            funextᴺ (λ r₁₃ → funextᴺ (λ rᵀ → funextᴺ (λ c₁ → funextᴺ (λ c₂ → funextᴺ (λ c₃ → funextᴺ (λ c₁₂ →
            funextᴺ (λ c₂₃ → funextᴺ (λ c₁₃ →
              hCᵀ z₁ z₂ z₃ z₁₂ z₂₃ z₁₃ zᵀ r₁ r₂ r₃ r₁₂ r₂₃ r₁₃ rᵀ c₁ c₂ c₃ c₁₂ c₂₃ c₁₃
                  z₁ z₂ z₃ z₁₂ z₂₃ z₁₃ zᵀ r₁ r₂ r₃ r₁₂ r₂₃ r₁₃ rᵀ c₁ c₂ c₃ c₁₂ c₂₃ c₁₃
                  cr cr cr cr cr cr cr cr cr cr cr cr cr cr cr cr cr cr cr cr)))))))))))))))))))))
           h₁ h₂ h₃ h₁₂ h₂₃ h₁₃ hᵀ r₁' r₂' r₃' r₁₂' r₂₃' r₁₃' rᵀ'

  -- After the vertices; the edges, their points and the vertex motives.
  JT-m1 : {A₁ A₂ A₃ : Set} {a₁ : A₁} {a₂ : A₂} {a₃ : A₃}
        → {A₁₂' : A₁ → A₂ → Set} {A₁₂ : A₁ → A₂ → Set}
        → A₁₂' ≡ᶠ A₁₂
        → {A₂₃' : A₂ → A₃ → Set} {A₂₃ : A₂ → A₃ → Set}
        → A₂₃' ≡ᶠ A₂₃
        → {A₁₃' : A₁ → A₃ → Set} {A₁₃ : A₁ → A₃ → Set}
        → A₁₃' ≡ᶠ A₁₃
        → {a₁₂' : A₁₂' a₁ a₂} {a₁₂ : A₁₂ a₁ a₂} {a₂₃' : A₂₃' a₂ a₃} {a₂₃ : A₂₃ a₂ a₃}
          {a₁₃' : A₁₃' a₁ a₃} {a₁₃ : A₁₃ a₁ a₃} → CoeOf a₁₂ a₁₂' → CoeOf a₂₃ a₂₃' → CoeOf a₁₃ a₁₃'
        → {Aᵀ' : Tri A₁₂' A₂₃' A₁₃'} {Aᵀ : Tri A₁₂ A₂₃ A₁₃}
        → ((x₁' : A₁) (x₂' : A₂) (x₃' : A₃) (x₁₂' : A₁₂' x₁' x₂') (x₂₃' : A₂₃' x₂' x₃') (x₁₃' : A₁₃' x₁' x₃')
             (x₁ : A₁) (x₂ : A₂) (x₃ : A₃) (x₁₂ : A₁₂ x₁ x₂) (x₂₃ : A₂₃ x₂ x₃) (x₁₃ : A₁₃ x₁ x₃)
             → CoeOf x₁ x₁' → CoeOf x₂ x₂' → CoeOf x₃ x₃' → CoeOf x₁₂ x₁₂' → CoeOf x₂₃ x₂₃' → CoeOf x₁₃ x₁₃'
             → Aᵀ' x₁' x₂' x₃' x₁₂' x₂₃' x₁₃' ≡ᶠ Aᵀ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃)
        → {aᵀ' : Aᵀ' a₁ a₂ a₃ a₁₂' a₂₃' a₁₃'} {aᵀ : Aᵀ a₁ a₂ a₃ a₁₂ a₂₃ a₁₃} → CoeOf aᵀ aᵀ'
        → {C₁' C₁ : VMot a₁} → C₁' ≡ᶠ C₁
        → {C₂' C₂ : VMot a₂} → C₂' ≡ᶠ C₂
        → {C₃' C₃ : VMot a₃} → C₃' ≡ᶠ C₃
        → {C₁₂' : EMot A₁₂' a₁₂' C₁' C₂'} {C₁₂ : EMot A₁₂ a₁₂ C₁ C₂} → ERel C₁₂' C₁₂
        → {C₂₃' : EMot A₂₃' a₂₃' C₂' C₃'} {C₂₃ : EMot A₂₃ a₂₃ C₂ C₃} → ERel C₂₃' C₂₃
        → {C₁₃' : EMot A₁₃' a₁₃' C₁' C₃'} {C₁₃ : EMot A₁₃ a₁₃ C₁ C₃} → ERel C₁₃' C₁₃
        → {Cᵀ' : TMot Aᵀ' aᵀ' C₁' C₂' C₃' C₁₂' C₂₃' C₁₃'} {Cᵀ : TMot Aᵀ aᵀ C₁ C₂ C₃ C₁₂ C₂₃ C₁₃} → TRel Cᵀ' Cᵀ
        → {d₁' : C₁' a₁ refl} {d₁ : C₁ a₁ refl} {d₂' : C₂' a₂ refl} {d₂ : C₂ a₂ refl} {d₃' : C₃' a₃ refl} {d₃ : C₃ a₃ refl}
        → CoeOf d₁' d₁ → CoeOf d₂' d₂ → CoeOf d₃' d₃
        → {d₁₂' : C₁₂' a₁ a₂ a₁₂' refl refl refl d₁' d₂'} {d₁₂ : C₁₂ a₁ a₂ a₁₂ refl refl refl d₁ d₂}
        → {d₂₃' : C₂₃' a₂ a₃ a₂₃' refl refl refl d₂' d₃'} {d₂₃ : C₂₃ a₂ a₃ a₂₃ refl refl refl d₂ d₃}
        → {d₁₃' : C₁₃' a₁ a₃ a₁₃' refl refl refl d₁' d₃'} {d₁₃ : C₁₃ a₁ a₃ a₁₃ refl refl refl d₁ d₃}
        → CoeOf d₁₂' d₁₂ → CoeOf d₂₃' d₂₃ → CoeOf d₁₃' d₁₃
        → {dᵀ' : Cᵀ' a₁ a₂ a₃ a₁₂' a₂₃' a₁₃' aᵀ' refl refl refl refl refl refl refl d₁' d₂' d₃' d₁₂' d₂₃' d₁₃'}
          {dᵀ : Cᵀ a₁ a₂ a₃ a₁₂ a₂₃ a₁₃ aᵀ refl refl refl refl refl refl refl d₁ d₂ d₃ d₁₂ d₂₃ d₁₃} → CoeOf dᵀ' dᵀ
        → {z₁' : A₁} {z₁ : A₁} {z₂' : A₂} {z₂ : A₂} {z₃' : A₃} {z₃ : A₃}
          {z₁₂' : A₁₂' z₁' z₂'} {z₁₂ : A₁₂ z₁ z₂} {z₂₃' : A₂₃' z₂' z₃'} {z₂₃ : A₂₃ z₂ z₃} {z₁₃' : A₁₃' z₁' z₃'} {z₁₃ : A₁₃ z₁ z₃}
          {zᵀ' : Aᵀ' z₁' z₂' z₃' z₁₂' z₂₃' z₁₃'} {zᵀ : Aᵀ z₁ z₂ z₃ z₁₂ z₂₃ z₁₃}
          (r₁' : a₁ ≡ z₁') (r₂' : a₂ ≡ z₂') (r₃' : a₃ ≡ z₃') (r₁₂' : PathOver2 A₁₂' r₁' r₂' a₁₂' z₁₂')
          (r₂₃' : PathOver2 A₂₃' r₂' r₃' a₂₃' z₂₃') (r₁₃' : PathOver2 A₁₃' r₁' r₃' a₁₃' z₁₃') (rᵀ' : PO3 Aᵀ' r₁' r₂' r₃' r₁₂' r₂₃' r₁₃' aᵀ' zᵀ')
          (r₁ : a₁ ≡ z₁) (r₂ : a₂ ≡ z₂) (r₃ : a₃ ≡ z₃) (r₁₂ : PathOver2 A₁₂ r₁ r₂ a₁₂ z₁₂) (r₂₃ : PathOver2 A₂₃ r₂ r₃ a₂₃ z₂₃)
          (r₁₃ : PathOver2 A₁₃ r₁ r₃ a₁₃ z₁₃) (rᵀ : PO3 Aᵀ r₁ r₂ r₃ r₁₂ r₂₃ r₁₃ aᵀ zᵀ)
        → CoeOf z₁ z₁' → CoeOf z₂ z₂' → CoeOf z₃ z₃' → CoeOf z₁₂ z₁₂' → CoeOf z₂₃ z₂₃' → CoeOf z₁₃ z₁₃' → CoeOf zᵀ zᵀ'
        → CoeOf r₁ r₁' → CoeOf r₂ r₂' → CoeOf r₃ r₃' → CoeOf r₁₂ r₁₂' → CoeOf r₂₃ r₂₃' → CoeOf r₁₃ r₁₃' → CoeOf rᵀ rᵀ'
        → CoeOf (JT Aᵀ' aᵀ' C₁' C₂' C₃' C₁₂' C₂₃' C₁₃' Cᵀ' dᵀ' r₁' r₂' r₃' r₁₂' r₂₃' r₁₃' rᵀ')
                  (JT Aᵀ aᵀ C₁ C₂ C₃ C₁₂ C₂₃ C₁₃ Cᵀ dᵀ r₁ r₂ r₃ r₁₂ r₂₃ r₁₃ rᵀ)
  JT-m1 reflᶠ reflᶠ reflᶠ (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ) hAᵀ hᵀ {C₁ = C₁} reflᶠ {C₂ = C₂} reflᶠ {C₃ = C₃} reflᶠ
        h₁₂ h₂₃ h₁₃ =
    JT-m2 (funextᴺ (λ x₁ → funextᴺ (λ x₂ → funextᴺ (λ x₃ → funextᴺ (λ x₁₂ → funextᴺ (λ x₂₃ → funextᴺ (λ x₁₃ → hAᵀ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ cr cr cr cr cr cr)))))))
          hᵀ C₁ C₂ C₃ (funextᴺ (λ y₁ → funextᴺ (λ y₂ → funextᴺ (λ yᵣ → funextᴺ (λ q₁ → funextᴺ (λ q₂ → funextᴺ (λ qᵣ → funextᴺ (λ c₁ → funextᴺ (λ c₂ → h₁₂ y₁ y₂ yᵣ q₁ q₂ qᵣ c₁ c₂ y₁ y₂ yᵣ q₁ q₂ qᵣ c₁ c₂ cr cr cr cr cr cr cr cr)))))))))
          (funextᴺ (λ y₁ → funextᴺ (λ y₂ → funextᴺ (λ yᵣ → funextᴺ (λ q₁ → funextᴺ (λ q₂ → funextᴺ (λ qᵣ → funextᴺ (λ c₁ → funextᴺ (λ c₂ → h₂₃ y₁ y₂ yᵣ q₁ q₂ qᵣ c₁ c₂ y₁ y₂ yᵣ q₁ q₂ qᵣ c₁ c₂ cr cr cr cr cr cr cr cr)))))))))
          (funextᴺ (λ y₁ → funextᴺ (λ y₂ → funextᴺ (λ yᵣ → funextᴺ (λ q₁ → funextᴺ (λ q₂ → funextᴺ (λ qᵣ → funextᴺ (λ c₁ → funextᴺ (λ c₂ → h₁₃ y₁ y₂ yᵣ q₁ q₂ qᵣ c₁ c₂ y₁ y₂ yᵣ q₁ q₂ qᵣ c₁ c₂ cr cr cr cr cr cr cr cr)))))))))

JT-rel : {A₁' A₂' A₃' A₁ A₂ A₃ : Set} {a₁' : A₁'} {a₂' : A₂'} {a₃' : A₃'} {a₁ : A₁} {a₂ : A₂} {a₃ : A₃}
       → CoeOf a₁ a₁' → CoeOf a₂ a₂' → CoeOf a₃ a₃'
       → {A₁₂' : A₁' → A₂' → Set} {A₁₂ : A₁ → A₂ → Set}
       → ((x₁' : A₁') (x₂' : A₂') (x₁ : A₁) (x₂ : A₂) → CoeOf x₁ x₁' → CoeOf x₂ x₂' → A₁₂' x₁' x₂' ≡ᶠ A₁₂ x₁ x₂)
       → {A₂₃' : A₂' → A₃' → Set} {A₂₃ : A₂ → A₃ → Set}
       → ((x₂' : A₂') (x₃' : A₃') (x₂ : A₂) (x₃ : A₃) → CoeOf x₂ x₂' → CoeOf x₃ x₃' → A₂₃' x₂' x₃' ≡ᶠ A₂₃ x₂ x₃)
       → {A₁₃' : A₁' → A₃' → Set} {A₁₃ : A₁ → A₃ → Set}
       → ((x₁' : A₁') (x₃' : A₃') (x₁ : A₁) (x₃ : A₃) → CoeOf x₁ x₁' → CoeOf x₃ x₃' → A₁₃' x₁' x₃' ≡ᶠ A₁₃ x₁ x₃)
       → {a₁₂' : A₁₂' a₁' a₂'} {a₁₂ : A₁₂ a₁ a₂} {a₂₃' : A₂₃' a₂' a₃'} {a₂₃ : A₂₃ a₂ a₃}
         {a₁₃' : A₁₃' a₁' a₃'} {a₁₃ : A₁₃ a₁ a₃} → CoeOf a₁₂ a₁₂' → CoeOf a₂₃ a₂₃' → CoeOf a₁₃ a₁₃'
       → {Aᵀ' : Tri A₁₂' A₂₃' A₁₃'} {Aᵀ : Tri A₁₂ A₂₃ A₁₃}
       → ((x₁' : A₁') (x₂' : A₂') (x₃' : A₃') (x₁₂' : A₁₂' x₁' x₂') (x₂₃' : A₂₃' x₂' x₃') (x₁₃' : A₁₃' x₁' x₃')
            (x₁ : A₁) (x₂ : A₂) (x₃ : A₃) (x₁₂ : A₁₂ x₁ x₂) (x₂₃ : A₂₃ x₂ x₃) (x₁₃ : A₁₃ x₁ x₃)
            → CoeOf x₁ x₁' → CoeOf x₂ x₂' → CoeOf x₃ x₃' → CoeOf x₁₂ x₁₂' → CoeOf x₂₃ x₂₃' → CoeOf x₁₃ x₁₃'
            → Aᵀ' x₁' x₂' x₃' x₁₂' x₂₃' x₁₃' ≡ᶠ Aᵀ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃)
       → {aᵀ' : Aᵀ' a₁' a₂' a₃' a₁₂' a₂₃' a₁₃'} {aᵀ : Aᵀ a₁ a₂ a₃ a₁₂ a₂₃ a₁₃} → CoeOf aᵀ aᵀ'
       → {C₁' : VMot a₁'} {C₁ : VMot a₁} → VRel C₁' C₁
       → {C₂' : VMot a₂'} {C₂ : VMot a₂} → VRel C₂' C₂
       → {C₃' : VMot a₃'} {C₃ : VMot a₃} → VRel C₃' C₃
       → {C₁₂' : EMot A₁₂' a₁₂' C₁' C₂'} {C₁₂ : EMot A₁₂ a₁₂ C₁ C₂} → ERel C₁₂' C₁₂
       → {C₂₃' : EMot A₂₃' a₂₃' C₂' C₃'} {C₂₃ : EMot A₂₃ a₂₃ C₂ C₃} → ERel C₂₃' C₂₃
       → {C₁₃' : EMot A₁₃' a₁₃' C₁' C₃'} {C₁₃ : EMot A₁₃ a₁₃ C₁ C₃} → ERel C₁₃' C₁₃
       → {Cᵀ' : TMot Aᵀ' aᵀ' C₁' C₂' C₃' C₁₂' C₂₃' C₁₃'} {Cᵀ : TMot Aᵀ aᵀ C₁ C₂ C₃ C₁₂ C₂₃ C₁₃} → TRel Cᵀ' Cᵀ
       → {d₁' : C₁' a₁' refl} {d₁ : C₁ a₁ refl} {d₂' : C₂' a₂' refl} {d₂ : C₂ a₂ refl} {d₃' : C₃' a₃' refl} {d₃ : C₃ a₃ refl}
       → CoeOf d₁' d₁ → CoeOf d₂' d₂ → CoeOf d₃' d₃
       → {d₁₂' : C₁₂' a₁' a₂' a₁₂' refl refl refl d₁' d₂'} {d₁₂ : C₁₂ a₁ a₂ a₁₂ refl refl refl d₁ d₂}
       → {d₂₃' : C₂₃' a₂' a₃' a₂₃' refl refl refl d₂' d₃'} {d₂₃ : C₂₃ a₂ a₃ a₂₃ refl refl refl d₂ d₃}
       → {d₁₃' : C₁₃' a₁' a₃' a₁₃' refl refl refl d₁' d₃'} {d₁₃ : C₁₃ a₁ a₃ a₁₃ refl refl refl d₁ d₃}
       → CoeOf d₁₂' d₁₂ → CoeOf d₂₃' d₂₃ → CoeOf d₁₃' d₁₃
       → {dᵀ' : Cᵀ' a₁' a₂' a₃' a₁₂' a₂₃' a₁₃' aᵀ' refl refl refl refl refl refl refl d₁' d₂' d₃' d₁₂' d₂₃' d₁₃'}
         {dᵀ : Cᵀ a₁ a₂ a₃ a₁₂ a₂₃ a₁₃ aᵀ refl refl refl refl refl refl refl d₁ d₂ d₃ d₁₂ d₂₃ d₁₃} → CoeOf dᵀ' dᵀ
       → {z₁' : A₁'} {z₁ : A₁} {z₂' : A₂'} {z₂ : A₂} {z₃' : A₃'} {z₃ : A₃}
         {z₁₂' : A₁₂' z₁' z₂'} {z₁₂ : A₁₂ z₁ z₂} {z₂₃' : A₂₃' z₂' z₃'} {z₂₃ : A₂₃ z₂ z₃} {z₁₃' : A₁₃' z₁' z₃'} {z₁₃ : A₁₃ z₁ z₃}
         {zᵀ' : Aᵀ' z₁' z₂' z₃' z₁₂' z₂₃' z₁₃'} {zᵀ : Aᵀ z₁ z₂ z₃ z₁₂ z₂₃ z₁₃}
         (r₁' : a₁' ≡ z₁') (r₂' : a₂' ≡ z₂') (r₃' : a₃' ≡ z₃') (r₁₂' : PathOver2 A₁₂' r₁' r₂' a₁₂' z₁₂')
         (r₂₃' : PathOver2 A₂₃' r₂' r₃' a₂₃' z₂₃') (r₁₃' : PathOver2 A₁₃' r₁' r₃' a₁₃' z₁₃') (rᵀ' : PO3 Aᵀ' r₁' r₂' r₃' r₁₂' r₂₃' r₁₃' aᵀ' zᵀ')
         (r₁ : a₁ ≡ z₁) (r₂ : a₂ ≡ z₂) (r₃ : a₃ ≡ z₃) (r₁₂ : PathOver2 A₁₂ r₁ r₂ a₁₂ z₁₂) (r₂₃ : PathOver2 A₂₃ r₂ r₃ a₂₃ z₂₃)
         (r₁₃ : PathOver2 A₁₃ r₁ r₃ a₁₃ z₁₃) (rᵀ : PO3 Aᵀ r₁ r₂ r₃ r₁₂ r₂₃ r₁₃ aᵀ zᵀ)
       → CoeOf z₁ z₁' → CoeOf z₂ z₂' → CoeOf z₃ z₃' → CoeOf z₁₂ z₁₂' → CoeOf z₂₃ z₂₃' → CoeOf z₁₃ z₁₃' → CoeOf zᵀ zᵀ'
       → CoeOf r₁ r₁' → CoeOf r₂ r₂' → CoeOf r₃ r₃' → CoeOf r₁₂ r₁₂' → CoeOf r₂₃ r₂₃' → CoeOf r₁₃ r₁₃' → CoeOf rᵀ rᵀ'
       → CoeOf (JT Aᵀ' aᵀ' C₁' C₂' C₃' C₁₂' C₂₃' C₁₃' Cᵀ' dᵀ' r₁' r₂' r₃' r₁₂' r₂₃' r₁₃' rᵀ')
                 (JT Aᵀ aᵀ C₁ C₂ C₃ C₁₂ C₂₃ C₁₃ Cᵀ dᵀ r₁ r₂ r₃ r₁₂ r₂₃ r₁₃ rᵀ)
JT-rel (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ) h₁₂ h₂₃ h₁₃ c₁₂ c₂₃ c₁₃ hAᵀ hᵀ hC₁ hC₂ hC₃ =
  JT-m1 (funextᴺ (λ x → funextᴺ (λ y → h₁₂ x y x y cr cr))) (funextᴺ (λ x → funextᴺ (λ y → h₂₃ x y x y cr cr)))
        (funextᴺ (λ x → funextᴺ (λ y → h₁₃ x y x y cr cr))) c₁₂ c₂₃ c₁₃ hAᵀ hᵀ
        (funextᴺ (λ z → funextᴺ (λ p → hC₁ z p z p cr cr))) (funextᴺ (λ z → funextᴺ (λ p → hC₂ z p z p cr cr)))
        (funextᴺ (λ z → funextᴺ (λ p → hC₃ z p z p cr cr)))
