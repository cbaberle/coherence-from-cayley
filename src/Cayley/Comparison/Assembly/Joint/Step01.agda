{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- The lookup lemmas of the comparison are images of outer equalities, so any
-- two such paths with the same ends agree.
--
-- Each of the following inner lemmas is proved by outer recursion with
-- only refl, ap keep and ap skip in its cases, so it is the image under
-- ≡ᶠ→≡ of an outer equality.  Here are the outer equalities (…ᶠ) and the
-- identifications of the inner lemmas with their images (…-outer):
--
--   ⌜⊙⌝ᶠ          ⌜ s ⊙ᵉ t ⌝ ≡ᶠ ⌜ s ⌝ ⊙ ⌜ t ⌝
--                 (DependentSide.ThinningProducts.⌜⊙⌝)
--   ΠE-ixᶠ        lookup after DependentSide.ThinningProducts.ΠE
--                 (DependentSide.ThinningProducts.ΠE-ix)
--   ix-ΠTh-fibᶠ   lookup after Assembly.Interface.ΠTh-fib
--                 (Assembly.Interface.ix-ΠTh-fib)
--   ΠTh-extᶠ      ΠTh elements by their lookups
--                 (Assembly.Interface.ΠTh-ext)
--   coneE-ixᶠ     lookup after Assembly.Interface.Face.coneE
--                 (Face.coneE-ix; opaque, with Face.coneE unfolded)
--
-- So every coherence among these paths, in every dimension, holds by outer K
-- (uipᶠ).
------------------------------------------------------------------------

module Cayley.Comparison.Assembly.Joint.Step01 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Thinnings using (Th ; done ; keep ; skip ; _⊙_)
open import Cayley.Comparison.DependentSide.Tower
open import Cayley.Comparison.DependentSide.ThinningProducts using (⌜_⌝ ; ⌜⊙⌝ ; ΠE ; ΠE-ix)
open import Cayley.Comparison.Assembly.Interface using (StepS ; module Face ; _≤ᵉ_ ; ≤p ; ΠTh-fib ; ix-ΠTh-fib ; ≡ᶠ→≡)

------------------------------------------------------------------------
-- Images of outer equalities.

-- Outer K.
uipᶠ : {A : Set} {x y : A} (p q : x ≡ᶠ y) → ≡ᶠ→≡ p ≡ ≡ᶠ→≡ q
uipᶠ reflᶠ reflᶠ = refl

apᶠ-β : {A B : Set} (f : A → B) {x y : A} (p : x ≡ᶠ y) → ap f (≡ᶠ→≡ p) ≡ ≡ᶠ→≡ (apᶠ f p)
apᶠ-β f reflᶠ = refl

trᶠ-β : {A : Set} {x y z : A} (p : x ≡ᶠ y) (q : y ≡ᶠ z) → ≡ᶠ→≡ (trᶠ p q) ≡ ≡ᶠ→≡ p ∙ ≡ᶠ→≡ q
trᶠ-β reflᶠ q = refl

symᶠ-β : {A : Set} {x y : A} (p : x ≡ᶠ y) → ≡ᶠ→≡ (symᶠ p) ≡ sym (≡ᶠ→≡ p)
symᶠ-β reflᶠ = refl

pairᶠ : {A B : Set} {a a' : A} {b b' : B} → a ≡ᶠ a' → b ≡ᶠ b' → _≡ᶠ_ {A = A × B} (a , b) (a' , b')
pairᶠ reflᶠ reflᶠ = reflᶠ

------------------------------------------------------------------------
-- Thinnings.

⌜⊙⌝ᶠ : {a b c : ℕᵉ} (s : Thᵉ b c) (t : Thᵉ a b) → ⌜ s ⊙ᵉ t ⌝ ≡ᶠ ⌜ s ⌝ ⊙ ⌜ t ⌝
⌜⊙⌝ᶠ done     t        = reflᶠ
⌜⊙⌝ᶠ (keep s) (keep t) = apᶠ keep (⌜⊙⌝ᶠ s t)
⌜⊙⌝ᶠ (keep s) (skip t) = apᶠ skip (⌜⊙⌝ᶠ s t)
⌜⊙⌝ᶠ (skip s) t        = apᶠ skip (⌜⊙⌝ᶠ s t)

⌜⊙⌝-outer : {a b c : ℕᵉ} (s : Thᵉ b c) (t : Thᵉ a b) → ⌜⊙⌝ s t ≡ ≡ᶠ→≡ (⌜⊙⌝ᶠ s t)
⌜⊙⌝-outer done     t        = refl
⌜⊙⌝-outer (keep s) (keep t) = ap (ap keep) (⌜⊙⌝-outer s t) ∙ apᶠ-β keep (⌜⊙⌝ᶠ s t)
⌜⊙⌝-outer (keep s) (skip t) = ap (ap skip) (⌜⊙⌝-outer s t) ∙ apᶠ-β skip (⌜⊙⌝ᶠ s t)
⌜⊙⌝-outer (skip s) t        = ap (ap skip) (⌜⊙⌝-outer s t) ∙ apᶠ-β skip (⌜⊙⌝ᶠ s t)

------------------------------------------------------------------------
-- Lookups.

ΠE-ixᶠ : (a b : ℕᵉ) (P : Th ⌈ a ⌉ ⌈ b ⌉ → Set) (φ : (θ : Th ⌈ a ⌉ ⌈ b ⌉) → P θ) (θ : Thᵉ a b)
       → ix (fst (ΠE a b P) φ) θ ≡ᶠ φ ⌜ θ ⌝
ΠE-ixᶠ zero    zero    P φ done     = reflᶠ
ΠE-ixᶠ zero    (suc b) P φ (skip θ) = ΠE-ixᶠ zero b (λ θ → P (skip θ)) (λ θ → φ (skip θ)) θ
ΠE-ixᶠ (suc a) (suc b) P φ (keep θ) = ΠE-ixᶠ a b (λ θ → P (keep θ)) (λ θ → φ (keep θ)) θ
ΠE-ixᶠ (suc a) (suc b) P φ (skip θ) = ΠE-ixᶠ (suc a) b (λ θ → P (skip θ)) (λ θ → φ (skip θ)) θ

ΠE-ix-outer : (a b : ℕᵉ) (P : Th ⌈ a ⌉ ⌈ b ⌉ → Set) (φ : (θ : Th ⌈ a ⌉ ⌈ b ⌉) → P θ) (θ : Thᵉ a b)
            → ΠE-ix a b P φ θ ≡ ≡ᶠ→≡ (ΠE-ixᶠ a b P φ θ)
ΠE-ix-outer zero    zero    P φ done     = refl
ΠE-ix-outer zero    (suc b) P φ (skip θ) = ΠE-ix-outer zero b (λ θ → P (skip θ)) (λ θ → φ (skip θ)) θ
ΠE-ix-outer (suc a) (suc b) P φ (keep θ) = ΠE-ix-outer a b (λ θ → P (keep θ)) (λ θ → φ (keep θ)) θ
ΠE-ix-outer (suc a) (suc b) P φ (skip θ) = ΠE-ix-outer (suc a) b (λ θ → P (skip θ)) (λ θ → φ (skip θ)) θ

ix-ΠTh-fibᶠ : (a b : ℕᵉ) {P P' : Thᵉ a b → Set} (e : (θ : Thᵉ a b) → P θ ≃ P' θ) (p : ΠTh a b P) (θ : Thᵉ a b)
            → ix (fst (ΠTh-fib a b e) p) θ ≡ᶠ fst (e θ) (ix p θ)
ix-ΠTh-fibᶠ zero    zero    e p done     = reflᶠ
ix-ΠTh-fibᶠ zero    (suc b) e p (skip θ) = ix-ΠTh-fibᶠ zero b (λ θ → e (skip θ)) p θ
ix-ΠTh-fibᶠ (suc a) (suc b) e p (keep θ) = ix-ΠTh-fibᶠ a b (λ θ → e (keep θ)) (fst p) θ
ix-ΠTh-fibᶠ (suc a) (suc b) e p (skip θ) = ix-ΠTh-fibᶠ (suc a) b (λ θ → e (skip θ)) (snd p) θ

ix-ΠTh-fib-outer : (a b : ℕᵉ) {P P' : Thᵉ a b → Set} (e : (θ : Thᵉ a b) → P θ ≃ P' θ) (p : ΠTh a b P) (θ : Thᵉ a b)
                 → ix-ΠTh-fib a b e p θ ≡ ≡ᶠ→≡ (ix-ΠTh-fibᶠ a b e p θ)
ix-ΠTh-fib-outer zero    zero    e p done     = refl
ix-ΠTh-fib-outer zero    (suc b) e p (skip θ) = ix-ΠTh-fib-outer zero b (λ θ → e (skip θ)) p θ
ix-ΠTh-fib-outer (suc a) (suc b) e p (keep θ) = ix-ΠTh-fib-outer a b (λ θ → e (keep θ)) (fst p) θ
ix-ΠTh-fib-outer (suc a) (suc b) e p (skip θ) = ix-ΠTh-fib-outer (suc a) b (λ θ → e (skip θ)) (snd p) θ

-- Elements of ΠTh with outer-equal lookups are outer-equal.
ΠTh-extᶠ : (a b : ℕᵉ) {P : Thᵉ a b → Set} (p q : ΠTh a b P) → ((θ : Thᵉ a b) → ix p θ ≡ᶠ ix q θ) → p ≡ᶠ q
ΠTh-extᶠ zero    zero    p q e = e done
ΠTh-extᶠ (suc a) zero    p q e = reflᶠ
ΠTh-extᶠ zero    (suc b) p q e = ΠTh-extᶠ zero b p q (λ θ → e (skip θ))
ΠTh-extᶠ (suc a) (suc b) p q e =
  pairᶠ (ΠTh-extᶠ a b (fst p) (fst q) (λ θ → e (keep θ))) (ΠTh-extᶠ (suc a) b (snd p) (snd q) (λ θ → e (skip θ)))

------------------------------------------------------------------------
-- The lookup after the second peel's opaque step (Face.coneE), with
-- Face.coneE and Face.coneE-ix unfolded.  Every name is spelled in full (no
-- module copies).

opaque
  unfolding Face.coneE Face.coneE-ix

  coneE-ixᶠ : (k : ℕᵉ) {C : Set₁} {CS : C → (n : ℕᵉ) → k ≤ᵉ n → Set} (e : C ≃ Dep< k)
              (eS : (L : C) (n : ℕᵉ) (h : k ≤ᵉ n) → CS L n h ≃ Sk k (fst e L) n)
              {C' : Set₁} (pL : C' → C) (pX : C' → Set) (pC : (L' : C') → pX L' → CS (pL L') k _≤ᵉ_.≤r)
              (S : StepS k C CS e eS C' pL pX pC)
              (L' : C') (n : ℕᵉ) (h : suc k ≤ᵉ n) (c : CS (pL L') n (≤p h))
              (w : (θ : Th ⌈ suc k ⌉ ⌈ suc n ⌉) → Σ (pX L') (StepS.D S L' n h θ c)) (θ : Thᵉ (suc k) (suc n))
            → ix {suc k} {suc n} {λ θ → Face.Qf k {C} {CS} e eS {C'} pL pX pC S L' (res k (fst e (pL L')) θ (fst (eS (pL L') n (≤p h)) c))}
                 (fst (Face.coneE k {C} {CS} e eS {C'} pL pX pC S L' n h c) w) θ
            ≡ᶠ fst (Face.face k {C} {CS} e eS {C'} pL pX pC S L' n h θ c) (w ⌜ θ ⌝)
  coneE-ixᶠ k {C} {CS} e eS {C'} pL pX pC S L' n h c w θ =
    trᶠ {y = fst (Face.face k {C} {CS} e eS {C'} pL pX pC S L' n h θ c)
                 (ix {suc k} {suc n} {λ θ → Σ (pX L') (StepS.D S L' n h ⌜ θ ⌝ c)}
                     (fst (ΠE (suc k) (suc n) (λ θ → Σ (pX L') (StepS.D S L' n h θ c))) w) θ)}
        (ix-ΠTh-fibᶠ (suc k) (suc n) {λ θ → Σ (pX L') (StepS.D S L' n h ⌜ θ ⌝ c)}
                     {λ θ → Face.Qf k {C} {CS} e eS {C'} pL pX pC S L' (res k (fst e (pL L')) θ (fst (eS (pL L') n (≤p h)) c))}
                     (λ θ → Face.face k {C} {CS} e eS {C'} pL pX pC S L' n h θ c)
                     (fst (ΠE (suc k) (suc n) (λ θ → Σ (pX L') (StepS.D S L' n h θ c))) w) θ)
        (apᶠ (fst (Face.face k {C} {CS} e eS {C'} pL pX pC S L' n h θ c))
             (ΠE-ixᶠ (suc k) (suc n) (λ θ → Σ (pX L') (StepS.D S L' n h θ c)) w θ))

  coneE-ix-outer : (k : ℕᵉ) {C : Set₁} {CS : C → (n : ℕᵉ) → k ≤ᵉ n → Set} (e : C ≃ Dep< k)
                   (eS : (L : C) (n : ℕᵉ) (h : k ≤ᵉ n) → CS L n h ≃ Sk k (fst e L) n)
                   {C' : Set₁} (pL : C' → C) (pX : C' → Set) (pC : (L' : C') → pX L' → CS (pL L') k _≤ᵉ_.≤r)
                   (S : StepS k C CS e eS C' pL pX pC)
                   (L' : C') (n : ℕᵉ) (h : suc k ≤ᵉ n) (c : CS (pL L') n (≤p h))
                   (w : (θ : Th ⌈ suc k ⌉ ⌈ suc n ⌉) → Σ (pX L') (StepS.D S L' n h θ c)) (θ : Thᵉ (suc k) (suc n))
                 → Face.coneE-ix k {C} {CS} e eS {C'} pL pX pC S L' n h c w θ ≡ ≡ᶠ→≡ (coneE-ixᶠ k {C} {CS} e eS {C'} pL pX pC S L' n h c w θ)
  coneE-ix-outer k {C} {CS} e eS {C'} pL pX pC S L' n h c w θ =
      ap (λ z → z ∙ ap (fst (Face.face k {C} {CS} e eS {C'} pL pX pC S L' n h θ c))
                        (ΠE-ix (suc k) (suc n) (λ θ → Σ (pX L') (StepS.D S L' n h θ c)) w θ))
         (ix-ΠTh-fib-outer (suc k) (suc n) {λ θ → Σ (pX L') (StepS.D S L' n h ⌜ θ ⌝ c)}
                           {λ θ → Face.Qf k {C} {CS} e eS {C'} pL pX pC S L' (res k (fst e (pL L')) θ (fst (eS (pL L') n (≤p h)) c))}
                           (λ θ → Face.face k {C} {CS} e eS {C'} pL pX pC S L' n h θ c)
                           (fst (ΠE (suc k) (suc n) (λ θ → Σ (pX L') (StepS.D S L' n h θ c))) w) θ)
    ∙ ap (λ z → ≡ᶠ→≡ (ix-ΠTh-fibᶠ (suc k) (suc n) {λ θ → Σ (pX L') (StepS.D S L' n h ⌜ θ ⌝ c)}
                                 {λ θ → Face.Qf k {C} {CS} e eS {C'} pL pX pC S L' (res k (fst e (pL L')) θ (fst (eS (pL L') n (≤p h)) c))}
                                 (λ θ → Face.face k {C} {CS} e eS {C'} pL pX pC S L' n h θ c)
                                 (fst (ΠE (suc k) (suc n) (λ θ → Σ (pX L') (StepS.D S L' n h θ c))) w) θ)
                 ∙ ap (fst (Face.face k {C} {CS} e eS {C'} pL pX pC S L' n h θ c)) z)
         (ΠE-ix-outer (suc k) (suc n) (λ θ → Σ (pX L') (StepS.D S L' n h θ c)) w θ)
    ∙ ap (λ z → ≡ᶠ→≡ (ix-ΠTh-fibᶠ (suc k) (suc n) {λ θ → Σ (pX L') (StepS.D S L' n h ⌜ θ ⌝ c)}
                                 {λ θ → Face.Qf k {C} {CS} e eS {C'} pL pX pC S L' (res k (fst e (pL L')) θ (fst (eS (pL L') n (≤p h)) c))}
                                 (λ θ → Face.face k {C} {CS} e eS {C'} pL pX pC S L' n h θ c)
                                 (fst (ΠE (suc k) (suc n) (λ θ → Σ (pX L') (StepS.D S L' n h θ c))) w) θ) ∙ z)
         (apᶠ-β (fst (Face.face k {C} {CS} e eS {C'} pL pX pC S L' n h θ c))
                (ΠE-ixᶠ (suc k) (suc n) (λ θ → Σ (pX L') (StepS.D S L' n h θ c)) w θ))
    ∙ sym (trᶠ-β (ix-ΠTh-fibᶠ (suc k) (suc n) {λ θ → Σ (pX L') (StepS.D S L' n h ⌜ θ ⌝ c)}
                             {λ θ → Face.Qf k {C} {CS} e eS {C'} pL pX pC S L' (res k (fst e (pL L')) θ (fst (eS (pL L') n (≤p h)) c))}
                             (λ θ → Face.face k {C} {CS} e eS {C'} pL pX pC S L' n h θ c)
                             (fst (ΠE (suc k) (suc n) (λ θ → Σ (pX L') (StepS.D S L' n h θ c))) w) θ)
                 (apᶠ (fst (Face.face k {C} {CS} e eS {C'} pL pX pC S L' n h θ c))
                      (ΠE-ixᶠ (suc k) (suc n) (λ θ → Σ (pX L') (StepS.D S L' n h θ c)) w θ)))
