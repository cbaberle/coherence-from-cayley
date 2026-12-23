{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- If the comparison of cones commutes with restriction by an outer equality,
-- then so does the comparison one dimension up, by an outer equality again.
--
-- So the coherences of (C) need no separate proof at higher dimensions: when
-- restriction is strict, they hold by outer K.
--
-- At a level k: data D : Dep< k of the dependent tower and the next level's
-- family Q : Sk k D k → Set; Cayley cones CS n (over [n], n ≥ k) with
-- forward comparison eS; a Cayley restriction restr along outer faces; the
-- per-face Cayley data Y z at a cone z over [k]; and the face map
--
--   Φ z r π : Y z → Q r      for π : r ≡ eS z   (the form of
--                                                Joint.Step03.D1.Φ),
--
-- with the comparison's naturality (compatᶠ) and the restriction's
-- functoriality (Rᶠ) given as outer equalities.  OStep builds level k+1:
--
--   CS', eS'   cones Σ c. ΠTh (λ θ → Y (restr θ c)), compared by eS on c
--              and Φ at each face θ (centre: ≡ᶠ→≡ (compatᶠ θ c));
--   restr'     restriction: restr on c, the per-face data reindexed along
--              ψ ⊙ᵉ θ and coerced along Rᶠ (outer);
--   compat'ᶠ   the comparison's naturality at level k+1, again outer:
--              DependentSide.Tower.pairTab over compatᶠ, each face by
--              Φstepᶠ;
--   R'ᶠ        the restriction's functoriality at level k+1, again outer:
--              pairTab over Rᶠ, each face by DependentSide.Tower.coe2 at
--              ⊙ᵉ-assoc.
--
-- So the step preserves the form of its hypotheses and iterates.  Every
-- coherence cell of the comparison (Sq_k, its cocycle, …) is an equation
-- between ≡ᶠ→≡-images with the same ends, so it holds by outer K: sqFree
-- gives Sq at any level of the iteration.  The coherence tower of the
-- comparison is free relative to a restriction that is outer.
------------------------------------------------------------------------

module Cayley.Comparison.Assembly.Joint.Step02 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower
open import Cayley.Comparison.Assembly.Interface using (_≤ᵉ_ ; ≤r ; ≤p ; ≡ᶠ→≡)
open import Cayley.Comparison.Assembly.Joint.Step01 using (uipᶠ ; apᶠ-β ; trᶠ-β)

------------------------------------------------------------------------
-- Generic lemmas.

-- Outer equality of values of a function out of an outer type.
apᵉᶠᶠ : {A : SSet} {B : Set} (f : A → B) {x y : A} → x ≡ᵉ y → f x ≡ᶠ f y
apᵉᶠᶠ f reflᵉ = reflᶠ

-- The face map at outer data: transport of its value along outer
-- equalities of its arguments.
private
  Φstep0 : {Z B : Set} {Y : Z → Set} {Q : B → Set} (e : Z → B) (Φ : (z : Z) (r : B) → r ≡ e z → Y z → Q r)
           {z : Z} {r₁ r₂ : B} (P : r₁ ≡ᶠ r₂) (π₁ : r₁ ≡ᶠ e z) (π₂ : r₂ ≡ᶠ e z) (y : Y z)
         → coeᶠ (apᶠ Q P) (Φ z r₁ (≡ᶠ→≡ π₁) y) ≡ᶠ Φ z r₂ (≡ᶠ→≡ π₂) y
  Φstep0 e Φ reflᶠ reflᶠ reflᶠ y = reflᶠ

Φstepᶠ : {Z B B' : Set} {Y : Z → Set} {Q : B → Set} (e : Z → B) (Φ : (z : Z) (r : B) → r ≡ e z → Y z → Q r)
         (g : B' → B) {z₁ z₂ : Z} (K : z₁ ≡ᶠ z₂) {r₁ : B} {s₁ s₂ : B'} (P : r₁ ≡ᶠ g s₁) (A : s₁ ≡ᶠ s₂)
         (π₁ : r₁ ≡ᶠ e z₁) (π₂ : g s₂ ≡ᶠ e z₂) (y : Y z₁)
       → coeᶠ (apᶠ (λ s → Q (g s)) A) (coeᶠ (apᶠ Q P) (Φ z₁ r₁ (≡ᶠ→≡ π₁) y))
       ≡ᶠ Φ z₂ (g s₂) (≡ᶠ→≡ π₂) (coeᶠ (apᶠ Y K) y)
Φstepᶠ e Φ g reflᶠ P reflᶠ π₁ π₂ y = Φstep0 e Φ P π₁ π₂ y

-- A square of ≡ᶠ→≡-images holds by outer K.
sqFree : {X B B' : Set} (e : X → B) (g : B' → B) {a : B} {u v : X} {b₁ b₂ : B'}
         (p₁ : a ≡ᶠ e u) (p₂ : u ≡ᶠ v) (r₁ : a ≡ᶠ g b₁) (r₂ : b₁ ≡ᶠ b₂) (r₃ : g b₂ ≡ᶠ e v)
       → ≡ᶠ→≡ p₁ ∙ ap e (≡ᶠ→≡ p₂) ≡ (≡ᶠ→≡ r₁ ∙ ap g (≡ᶠ→≡ r₂)) ∙ ≡ᶠ→≡ r₃
sqFree e g p₁ p₂ r₁ r₂ r₃ =
    ap (λ z → ≡ᶠ→≡ p₁ ∙ z) (apᶠ-β e p₂)
  ∙ sym (trᶠ-β p₁ (apᶠ e p₂))
  ∙ uipᶠ (trᶠ p₁ (apᶠ e p₂)) (trᶠ (trᶠ r₁ (apᶠ g r₂)) r₃)
  ∙ trᶠ-β (trᶠ r₁ (apᶠ g r₂)) r₃
  ∙ ap (λ z → z ∙ ≡ᶠ→≡ r₃) (trᶠ-β r₁ (apᶠ g r₂) ∙ ap (λ z → ≡ᶠ→≡ r₁ ∙ z) (sym (apᶠ-β g r₂)))

------------------------------------------------------------------------
-- The step.

module OStep (k : ℕᵉ) (D : Dep< k) (Q : Sk k D k → Set)
  (CS : (n : ℕᵉ) → k ≤ᵉ n → Set)
  (eS : (n : ℕᵉ) (h : k ≤ᵉ n) → CS n h → Sk k D n)
  (restr : {m n : ℕᵉ} (θ : Thᵉ (suc m) (suc n)) (hm : k ≤ᵉ m) (hn : k ≤ᵉ n) → CS n hn → CS m hm)
  (Y : CS k ≤r → Set)
  (Φ : (z : CS k ≤r) (r : Sk k D k) → r ≡ eS k ≤r z → Y z → Q r)
  (compatᶠ : {m n : ℕᵉ} (θ : Thᵉ (suc m) (suc n)) (hm : k ≤ᵉ m) (hn : k ≤ᵉ n) (c : CS n hn)
           → res k D θ (eS n hn c) ≡ᶠ eS m hm (restr θ hm hn c))
  (Rᶠ : {l m n : ℕᵉ} (θ : Thᵉ (suc m) (suc n)) (υ : Thᵉ (suc l) (suc m)) (hl : k ≤ᵉ l) (hm : k ≤ᵉ m) (hn : k ≤ᵉ n)
        (c : CS n hn) → restr (θ ⊙ᵉ υ) hl hn c ≡ᶠ restr υ hl hm (restr θ hm hn c))
  where

  D' : Dep< (suc k)
  D' = D , Q

  CS' : (n : ℕᵉ) → suc k ≤ᵉ n → Set
  CS' n h = Σ (CS n (≤p h)) (λ c → ΠTh (suc k) (suc n) (λ θ → Y (restr θ ≤r (≤p h) c)))

  -- The per-face components of the comparison.
  Φs : (n : ℕᵉ) (h : suc k ≤ᵉ n) (cw : CS' n h) (θ : Thᵉ (suc k) (suc n)) → Q (res k D θ (eS n (≤p h) (fst cw)))
  Φs n h cw θ =
    Φ (restr θ ≤r (≤p h) (fst cw)) (res k D θ (eS n (≤p h) (fst cw))) (≡ᶠ→≡ (compatᶠ θ ≤r (≤p h) (fst cw)))
      (ix {suc k} {suc n} {λ θ → Y (restr θ ≤r (≤p h) (fst cw))} (snd cw) θ)

  eS' : (n : ℕᵉ) (h : suc k ≤ᵉ n) → CS' n h → Sk (suc k) D' n
  eS' n h cw = eS n (≤p h) (fst cw) , tab {suc k} {suc n} {λ θ → Q (res k D θ (eS n (≤p h) (fst cw)))} (Φs n h cw)

  -- The per-face components of the restriction.
  Gs : {m n : ℕᵉ} (ψ : Thᵉ (suc m) (suc n)) (hm : suc k ≤ᵉ m) (hn : suc k ≤ᵉ n) (cw : CS' n hn) (θ : Thᵉ (suc k) (suc m))
     → Y (restr θ ≤r (≤p hm) (restr ψ (≤p hm) (≤p hn) (fst cw)))
  Gs {m} {n} ψ hm hn cw θ =
    coeᶠ (apᶠ Y (Rᶠ ψ θ ≤r (≤p hm) (≤p hn) (fst cw)))
         (ix {suc k} {suc n} {λ θ → Y (restr θ ≤r (≤p hn) (fst cw))} (snd cw) (ψ ⊙ᵉ θ))

  restr' : {m n : ℕᵉ} (ψ : Thᵉ (suc m) (suc n)) (hm : suc k ≤ᵉ m) (hn : suc k ≤ᵉ n) → CS' n hn → CS' m hm
  restr' {m} ψ hm hn cw =
      restr ψ (≤p hm) (≤p hn) (fst cw)
    , tab {suc k} {suc m} {λ θ → Y (restr θ ≤r (≤p hm) (restr ψ (≤p hm) (≤p hn) (fst cw)))} (Gs ψ hm hn cw)

  ----------------------------------------------------------------------
  -- The comparison's naturality at level k+1.

  compat'ᶠ : {m n : ℕᵉ} (ψ : Thᵉ (suc m) (suc n)) (hm : suc k ≤ᵉ m) (hn : suc k ≤ᵉ n) (cw : CS' n hn)
           → res (suc k) D' ψ (eS' n hn cw) ≡ᶠ eS' m hm (restr' ψ hm hn cw)
  compat'ᶠ {m} {n} ψ hm hn cw =
    pairTab {Sk k D m} {suc k} {suc m} (λ σ θ → Q (res k D θ σ)) (compatᶠ ψ (≤p hm) (≤p hn) (fst cw)) _ _
      (λ θ → trᶠ (apᶠ (λ x → coeᶠ (apᶠ (λ σ → Q (res k D θ σ)) (compatᶠ ψ (≤p hm) (≤p hn) (fst cw)))
                                   (coeᶠ (apᶠ Q (res-⊙ k D θ ψ (eS n (≤p hn) (fst cw)))) x))
                     (ix-tab {suc k} {suc n} {λ θ → Q (res k D θ (eS n (≤p hn) (fst cw)))} (Φs n hn cw) (ψ ⊙ᵉ θ)))
            (trᶠ (Φstepᶠ (eS k ≤r) Φ (res k D θ) (Rᶠ ψ θ ≤r (≤p hm) (≤p hn) (fst cw))
                         (res-⊙ k D θ ψ (eS n (≤p hn) (fst cw))) (compatᶠ ψ (≤p hm) (≤p hn) (fst cw))
                         (compatᶠ (ψ ⊙ᵉ θ) ≤r (≤p hn) (fst cw))
                         (compatᶠ θ ≤r (≤p hm) (restr ψ (≤p hm) (≤p hn) (fst cw)))
                         (ix {suc k} {suc n} {λ θ → Y (restr θ ≤r (≤p hn) (fst cw))} (snd cw) (ψ ⊙ᵉ θ)))
                 (apᶠ (Φ (restr θ ≤r (≤p hm) (restr ψ (≤p hm) (≤p hn) (fst cw)))
                         (res k D θ (eS m (≤p hm) (restr ψ (≤p hm) (≤p hn) (fst cw))))
                         (≡ᶠ→≡ (compatᶠ θ ≤r (≤p hm) (restr ψ (≤p hm) (≤p hn) (fst cw)))))
                      (symᶠ (ix-tab {suc k} {suc m} {λ θ → Y (restr θ ≤r (≤p hm) (restr ψ (≤p hm) (≤p hn) (fst cw)))}
                                    (Gs ψ hm hn cw) θ)))))

  ----------------------------------------------------------------------
  -- The restriction's functoriality at level k+1.

  R'ᶠ : {l m n : ℕᵉ} (ψ : Thᵉ (suc m) (suc n)) (υ : Thᵉ (suc l) (suc m))
        (hl : suc k ≤ᵉ l) (hm : suc k ≤ᵉ m) (hn : suc k ≤ᵉ n) (cw : CS' n hn)
      → restr' (ψ ⊙ᵉ υ) hl hn cw ≡ᶠ restr' υ hl hm (restr' ψ hm hn cw)
  R'ᶠ {l} {m} {n} ψ υ hl hm hn cw =
    pairTab {CS l (≤p hl)} {suc k} {suc l} (λ σ θ → Y (restr θ ≤r (≤p hl) σ)) (Rᶠ ψ υ (≤p hl) (≤p hm) (≤p hn) (fst cw)) _ _
      (λ θ → trᶠ (coe2 (λ φ → Y (restr φ ≤r (≤p hn) (fst cw)))
                       (ix {suc k} {suc n} {λ φ → Y (restr φ ≤r (≤p hn) (fst cw))} (snd cw))
                       (⊙ᵉ-assoc ψ υ θ)
                       (apᶠ Y (Rᶠ (ψ ⊙ᵉ υ) θ ≤r (≤p hl) (≤p hn) (fst cw)))
                       (apᶠ (λ σ → Y (restr θ ≤r (≤p hl) σ)) (Rᶠ ψ υ (≤p hl) (≤p hm) (≤p hn) (fst cw)))
                       (apᶠ Y (Rᶠ ψ (υ ⊙ᵉ θ) ≤r (≤p hm) (≤p hn) (fst cw)))
                       (apᶠ Y (Rᶠ υ θ ≤r (≤p hl) (≤p hm) (restr ψ (≤p hm) (≤p hn) (fst cw)))))
                 (symᶠ (apᶠ (coeᶠ (apᶠ Y (Rᶠ υ θ ≤r (≤p hl) (≤p hm) (restr ψ (≤p hm) (≤p hn) (fst cw)))))
                            (ix-tab {suc k} {suc m} {λ θ → Y (restr θ ≤r (≤p hm) (restr ψ (≤p hm) (≤p hn) (fst cw)))}
                                    (Gs ψ hm hn cw) (υ ⊙ᵉ θ)))))

  ----------------------------------------------------------------------
  -- Inner forms, and the square at level k+1 (outer K).

  compat' : {m n : ℕᵉ} (ψ : Thᵉ (suc m) (suc n)) (hm : suc k ≤ᵉ m) (hn : suc k ≤ᵉ n) (cw : CS' n hn)
          → res (suc k) D' ψ (eS' n hn cw) ≡ eS' m hm (restr' ψ hm hn cw)
  compat' ψ hm hn cw = ≡ᶠ→≡ (compat'ᶠ ψ hm hn cw)

  R' : {l m n : ℕᵉ} (ψ : Thᵉ (suc m) (suc n)) (υ : Thᵉ (suc l) (suc m))
       (hl : suc k ≤ᵉ l) (hm : suc k ≤ᵉ m) (hn : suc k ≤ᵉ n) (cw : CS' n hn)
     → restr' (ψ ⊙ᵉ υ) hl hn cw ≡ restr' υ hl hm (restr' ψ hm hn cw)
  R' ψ υ hl hm hn cw = ≡ᶠ→≡ (R'ᶠ ψ υ hl hm hn cw)

  Sq' : {l m n : ℕᵉ} (ψ : Thᵉ (suc m) (suc n)) (υ : Thᵉ (suc l) (suc m))
        (hl : suc k ≤ᵉ l) (hm : suc k ≤ᵉ m) (hn : suc k ≤ᵉ n) (cw : CS' n hn)
      → compat' (ψ ⊙ᵉ υ) hl hn cw ∙ ap (eS' l hl) (R' ψ υ hl hm hn cw)
      ≡ (≡ᶠ→≡ (res-⊙ (suc k) D' υ ψ (eS' n hn cw)) ∙ ap (res (suc k) D' υ) (compat' ψ hm hn cw))
        ∙ compat' υ hl hm (restr' ψ hm hn cw)
  Sq' {l} {m} {n} ψ υ hl hm hn cw =
    sqFree {CS' l hl} {Sk (suc k) D' l} {Sk (suc k) D' m} (eS' l hl) (res (suc k) D' {l} {m} υ)
           (compat'ᶠ (ψ ⊙ᵉ υ) hl hn cw) (R'ᶠ ψ υ hl hm hn cw)
           (res-⊙ (suc k) D' υ ψ (eS' n hn cw)) (compat'ᶠ ψ hm hn cw) (compat'ᶠ υ hl hm (restr' ψ hm hn cw))
