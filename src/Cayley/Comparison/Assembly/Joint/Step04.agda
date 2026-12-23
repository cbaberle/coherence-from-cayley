{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- On cones of vertices and edges, written as tables, the comparison commutes
-- with restriction by an outer equality.
--
-- This is Joint.Step02 at the joint, from dimension 1 to dimension 2.
--
-- Level 1, in outer form: vertex labellings as tables over the outer
-- vertices (CS n = ΠTh 1 (n+1) of X₀), compared with the dependent tower's
-- boundaries by eS₁ z = (tt, tab (ix z τ, refl)), restricted by reindexing
-- along θ ⊙ᵉ τ (restr₁).  Their naturality (compat₁ᶠ) and functoriality
-- (R₁ᶠ) are outer: ix-tab and ⊙ᵉ-assoc.
--
-- The face map is S₁'s (Joint.Step03.D1.Φ: Assembly.Interface's Face.face at
-- an edge, as a function of the restricted labelling, the restricted
-- boundary and the path between them), read at the labelling fun z of a
-- table z over [1]; its path argument is moved along Bᶠ, the outer equality
-- between eS₁ z and the comparison eSk 1 of fun z (lookups by
-- Joint.Step01.coneE-ixᶠ, and fun by cases on the two vertices of [1]).
--
-- OStep then gives, at dimension 2 (cones over [n] of dimension ≤ 1: a
-- table of vertex labels, and at each edge θ an edge label with S₁'s
-- boundary paths to fun (restr₁ θ z)), for faces of every dimension:
--
--   compat₂ᶠ   res ψ (eS₂ cw) ≡ᶠ eS₂ (restr₂ ψ cw)      (outer),
--   R₂ᶠ        restr₂ (ψ ⊙ᵉ υ) ≡ᶠ restr₂ υ ∘ restr₂ ψ    (outer),
--   Sq₂        the square of compat₂ with composition (outer K),
--
-- The comparison eS₂ is S₁'s face step at every edge, centred at ≡ᶠ→≡
-- compat₁ᶠ.  Joint.Step08 relates it to Assembly.Interface's eSk 2, which is
-- centred at Joint.Step03.compatG, on inner functions.
------------------------------------------------------------------------

module Cayley.Comparison.Assembly.Joint.Step04 where

open import Cayley.Foundations.Prelude
import Cayley.Comparison.DependentSide.Thinnings as T
open import Cayley.Comparison.DependentSide.Tower
open import Cayley.Comparison.DependentSide.ThinningProducts using (⌜_⌝)
open import Cayley.Comparison.Assembly.Interface using (StepP ; _≤ᵉ_ ; ≤r ; Cᵀ ; CSᵀ ; e< ; eSk ; ≡ᶠ→≡)
open import Cayley.Comparison.Assembly.Degrees01 using (T₀ ; P₀ ; S₀ ; T₁ ; P₁ ; Data₁)
open import Cayley.Comparison.Assembly.Joint.Step03 using (module D1)
open import Cayley.Comparison.Assembly.Joint.Step01 using (coneE-ixᶠ ; ΠTh-extᶠ)
open import Cayley.Comparison.Assembly.Joint.Step02 using (module OStep ; apᵉᶠᶠ)

module AtL (L : Data₁) where

  X₀ : Set
  X₀ = fst L

  -- Dep's data in degree ≤ 0, spelled as D1 spells it.
  D : Dep< (suc zero)
  D = fst (e< (suc zero) T₁) (StepP.pL P₁ L)

  ----------------------------------------------------------------------
  -- Level 1, outer.

  CS : (n : ℕᵉ) → suc zero ≤ᵉ n → Set
  CS n h = ΠTh (suc zero) (suc n) (λ _ → X₀)

  eS₁ : (n : ℕᵉ) (h : suc zero ≤ᵉ n) → CS n h → Sk (suc zero) D n
  eS₁ n h z = tt , tab {suc zero} {suc n} {λ θ → snd D (res zero (fst D) θ tt)}
                       (λ τ → ix {suc zero} {suc n} {λ _ → X₀} z τ , refl)

  restr₁ : {m n : ℕᵉ} (θ : Thᵉ (suc m) (suc n)) (hm : suc zero ≤ᵉ m) (hn : suc zero ≤ᵉ n) → CS n hn → CS m hm
  restr₁ {m} {n} θ hm hn z = tab {suc zero} {suc m} {λ _ → X₀} (λ τ → ix {suc zero} {suc n} {λ _ → X₀} z (θ ⊙ᵉ τ))

  compat₁ᶠ : {m n : ℕᵉ} (θ : Thᵉ (suc m) (suc n)) (hm : suc zero ≤ᵉ m) (hn : suc zero ≤ᵉ n) (z : CS n hn)
           → res (suc zero) D θ (eS₁ n hn z) ≡ᶠ eS₁ m hm (restr₁ θ hm hn z)
  compat₁ᶠ {m} {n} θ hm hn z =
    pairTab {⊤} {suc zero} {suc m} (λ σ τ → snd D (res zero (fst D) τ σ)) reflᶠ _ _
      (λ τ → trᶠ (ix-tab {suc zero} {suc n} {λ θ → snd D (res zero (fst D) θ tt)}
                         (λ τ → ix {suc zero} {suc n} {λ _ → X₀} z τ , refl) (θ ⊙ᵉ τ))
                 (symᶠ (apᶠ (λ x → _,_ {B = λ x → tt ≡ tt} x refl)
                            (ix-tab {suc zero} {suc m} {λ _ → X₀} (λ τ → ix {suc zero} {suc n} {λ _ → X₀} z (θ ⊙ᵉ τ)) τ))))

  R₁ᶠ : {l m n : ℕᵉ} (θ : Thᵉ (suc m) (suc n)) (υ : Thᵉ (suc l) (suc m))
        (hl : suc zero ≤ᵉ l) (hm : suc zero ≤ᵉ m) (hn : suc zero ≤ᵉ n) (z : CS n hn)
      → restr₁ (θ ⊙ᵉ υ) hl hn z ≡ᶠ restr₁ υ hl hm (restr₁ θ hm hn z)
  R₁ᶠ {l} {m} {n} θ υ hl hm hn z =
    tab-cong {suc zero} {suc l} {λ _ → X₀} _ _
      (λ τ → trᶠ (apᵉᶠᶠ (ix {suc zero} {suc n} {λ _ → X₀} z) (⊙ᵉ-assoc θ υ τ))
                 (symᶠ (ix-tab {suc zero} {suc m} {λ _ → X₀} (λ τ' → ix {suc zero} {suc n} {λ _ → X₀} z (θ ⊙ᵉ τ')) (υ ⊙ᵉ τ))))

  ----------------------------------------------------------------------
  -- S₁'s face step, read at tables over [1].

  -- The labelling of a table over [1], by cases on the two vertices.
  fun : CS (suc zero) ≤r → T.Th 1 2 → X₀
  fun z (T.keep (T.skip T.done)) = ix {suc zero} {suc (suc zero)} {λ _ → X₀} z (keep (skip done))
  fun z (T.skip (T.keep T.done)) = ix {suc zero} {suc (suc zero)} {λ _ → X₀} z (skip (keep done))

  E1f : (T.Th 1 2 → X₀) → Sk (suc zero) D (suc zero)
  E1f = fst (eSk (suc zero) T₁ (fst L) (suc zero) ≤r)

  private
    -- The lookups of fun at the outer vertices.
    funAt : (z : CS (suc zero) ≤r) (τ : Thᵉ (suc zero) (suc (suc zero)))
          → _≡ᶠ_ {A = snd D tt} (ix {suc zero} {suc (suc zero)} {λ _ → X₀} z τ , refl) (fun z ⌜ τ ⌝ , refl)
    funAt z (keep (skip done)) = reflᶠ
    funAt z (skip (keep done)) = reflᶠ

  -- eS₁ at a table over [1] is the comparison of its labelling.
  Bᶠ : (z : CS (suc zero) ≤r) → eS₁ (suc zero) ≤r z ≡ᶠ E1f (fun z)
  Bᶠ z =
    apᶠ (λ t → tt , t)
      (ΠTh-extᶠ (suc zero) (suc (suc zero)) {λ θ → snd D (res zero (fst D) θ tt)} _ _
         (λ τ → trᶠ (ix-tab {suc zero} {suc (suc zero)} {λ θ → snd D (res zero (fst D) θ tt)}
                            (λ τ → ix {suc zero} {suc (suc zero)} {λ _ → X₀} z τ , refl) τ)
                    (trᶠ (funAt z τ)
                         (symᶠ (coneE-ixᶠ zero {Cᵀ zero T₀} {CSᵀ zero T₀} (e< zero T₀) (eSk zero T₀) {StepP.C' P₀}
                                          (StepP.pL P₀) (StepP.pX P₀) (StepP.pC P₀) S₀ (fst L) (suc zero) ≤r tt
                                          (λ θ → fun z θ , tt) τ)))))

  Y : CS (suc zero) ≤r → Set
  Y z = D1.Dc L (fun z)

  Φ : (z : CS (suc zero) ≤r) (r : Sk (suc zero) D (suc zero)) → r ≡ eS₁ (suc zero) ≤r z → Y z → D1.Qf L r
  Φ z r π = fst (D1.Φ L (fun z) r (π ∙ ≡ᶠ→≡ (Bᶠ z)))

  ----------------------------------------------------------------------
  -- Dimension 2.

  module J = OStep (suc zero) D (D1.Qf L) CS eS₁ restr₁ Y Φ compat₁ᶠ R₁ᶠ

  open J public using () renaming (CS' to CS₂ ; eS' to eS₂ ; restr' to restr₂ ; compat'ᶠ to compat₂ᶠ ; R'ᶠ to R₂ᶠ ;
                                   compat' to compat₂ ; R' to R₂ ; Sq' to Sq₂)
