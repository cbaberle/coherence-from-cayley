{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- On cones of vertices and edges, the comparison of the induction agrees
-- with the one on tables, which commutes with restriction strictly.
--
-- The first is Assembly.Interface's eSk 2 on S₁'s cones, and the second is
-- that of Joint.Step04.
--
--   IsO           paths that are images of outer equalities, with their
--                 calculus (∙, sym, ap); two of them with the same ends
--                 agree (outer K);
--   E1n           Joint.Step04's eS₁ at the table of a labelling v is
--                 eSk 1 of v, as an outer equality (lookups);
--   κ             the labelling read through S₁'s face θ, λ σ → v (⌜θ⌝ ⊙ σ),
--                 is fun of the reindexed table: funext over the two
--                 vertices of [1], each an outer equality;
--   toA           S₁'s cones (v, w) as Joint.Step04's tables, the data at
--                 each edge θ moved along κ θ;
--   sq            the square of Joint.Step03.compatG (eSk 1's naturality)
--                 against Joint.Step04's outer one, along κ: checked at the
--                 two vertices (Joint.Step07.path2), where every side is IsO
--                 (Joint.Step07.lk, the lookup homotopy's naturality H2-gen,
--                 and happly-funext for κ);
--   bridge        eSk 2 (v, w) ≡ eS₂ (toA (v, w)): the vertex part by E1n,
--                 each edge by eSk 2's lookup (Face.coneE-ix), S₁'s face
--                 step read as D1.Φ (D1.face₁-β), and D1.Φ-nat along κ
--                 with the square sq.
--
-- With --lossy-unification: eSk 2 spells the lower data as
-- StepP.pL P₁ L and compatG as fst L.
------------------------------------------------------------------------

module Cayley.Comparison.Assembly.Joint.Step08 where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences using (ap-∘ ; ap-∙)
open import Cayley.Comparison.DependentSide.Thinnings using (Th ; _⊙_)
import Cayley.Comparison.DependentSide.Thinnings as T
open import Cayley.Comparison.DependentSide.Tower
open import Cayley.Comparison.DependentSide.ThinningProducts using (⌜_⌝ ; ΠE)
open import Cayley.Comparison.Assembly.Interface using (StepP ; module Face ; _≤ᵉ_ ; ≤r ; ≤p ; Cᵀ ; CSᵀ ; e< ; eSk ; ΠTh-ext ; ≡ᶠ→≡)
open import Cayley.Comparison.Assembly.Degrees01 using (T₀ ; P₀ ; S₀ ; T₁ ; P₁ ; S₁ ; T₂ ; Data₁)
import Cayley.Comparison.Assembly.Joint.Step03 as C1
open import Cayley.Comparison.Assembly.Joint.Step07 using (lk ; path2 ; H2-gen)
open import Cayley.Comparison.Assembly.Joint.Step01 using (uipᶠ ; apᶠ-β ; trᶠ-β ; symᶠ-β ; ⌜⊙⌝ᶠ ; ⌜⊙⌝-outer ; ΠE-ixᶠ ; ΠTh-extᶠ ; coneE-ixᶠ ; coneE-ix-outer)
import Cayley.Comparison.Assembly.Joint.Step04 as CJ

------------------------------------------------------------------------
-- Images of outer equalities.

record IsO {A : Set} {x y : A} (p : x ≡ y) : SSet where
  constructor isO
  field
    o : x ≡ᶠ y
    e : p ≡ ≡ᶠ→≡ o

cong∙ : {A : Set} {x y z : A} {p p' : x ≡ y} {q q' : y ≡ z} → p ≡ p' → q ≡ q' → p ∙ q ≡ p' ∙ q'
cong∙ refl refl = refl

isO-ᶠ : {A : Set} {x y : A} (a : x ≡ᶠ y) → IsO (≡ᶠ→≡ a)
isO-ᶠ a = isO a refl

isO-refl : {A : Set} {x : A} → IsO {A} {x} {x} refl
isO-refl = isO reflᶠ refl

isO-∙ : {A : Set} {x y z : A} {p : x ≡ y} {q : y ≡ z} → IsO p → IsO q → IsO (p ∙ q)
isO-∙ (isO a ea) (isO b eb) = isO (trᶠ a b) (cong∙ ea eb ∙ sym (trᶠ-β a b))

isO-sym : {A : Set} {x y : A} {p : x ≡ y} → IsO p → IsO (sym p)
isO-sym (isO a ea) = isO (symᶠ a) (ap sym ea ∙ sym (symᶠ-β a))

isO-ap : {A B : Set} (f : A → B) {x y : A} {p : x ≡ y} → IsO p → IsO (ap f p)
isO-ap f (isO a ea) = isO (apᶠ f a) (ap (ap f) ea ∙ apᶠ-β f a)

isO-≡ : {A : Set} {x y : A} {p q : x ≡ y} → p ≡ q → IsO q → IsO p
isO-≡ r (isO a ea) = isO a (r ∙ ea)

isO-eq : {A : Set} {x y : A} {p q : x ≡ y} → IsO p → IsO q → p ≡ q
isO-eq (isO a ea) (isO b eb) = ea ∙ uipᶠ a b ∙ sym eb

------------------------------------------------------------------------
-- Generic lemmas.

ap-ev : {A' B' Q : Set} (G : B' → Q) {f g : A' → B'} (p : f ≡ g) (s : A')
      → ap (λ u → G (u s)) p ≡ ap G (happly p s)
ap-ev G refl s = refl

-- (The outer θ first: an inner path is split only with fibrant types after it.)
ix-tr : {S : Set} {a b : ℕᵉ} (P : S → Thᵉ a b → Set) (θ : Thᵉ a b) {s s' : S} (p : s ≡ s') (t : ΠTh a b (P s))
      → ix {a} {b} {P s'} (tr (λ s → ΠTh a b (P s)) p t) θ ≡ tr (λ s → P s θ) p (ix {a} {b} {P s} t θ)
ix-tr P θ refl t = refl

tr-ap : {S B : Set} (Q : B → Set) (g : S → B) {s s' : S} (p : s ≡ s') (x : Q (g s))
      → tr (λ s → Q (g s)) p x ≡ tr Q (ap g p) x
tr-ap Q g refl x = refl

------------------------------------------------------------------------
-- At the lower data L.

module AtL (L : Data₁) where

  open CJ.AtL L using (X₀ ; D ; CS ; eS₁ ; restr₁ ; compat₁ᶠ ; fun ; Bᶠ ; Y ; CS₂ ; eS₂)

  Qf : Sk (suc zero) D (suc zero) → Set
  Qf = C1.D1.Qf L

  E1f : (Th 1 2 → X₀) → Sk (suc zero) D (suc zero)
  E1f = fst (C1.D1.E1f L)

  tbl : (n : ℕᵉ) → (Th 1 ⌈ suc n ⌉ → X₀) → ΠTh (suc zero) (suc n) (λ _ → X₀)
  tbl n v = fst (ΠE (suc zero) (suc n) (λ _ → X₀)) v

  -- eS₁ at a table is eSk 1 of the labelling.
  E1n : (n : ℕᵉ) (h' : suc zero ≤ᵉ n) (v : Th 1 ⌈ suc n ⌉ → X₀)
      → eS₁ n h' (tbl n v) ≡ᶠ fst (eSk (suc zero) T₁ (StepP.pL P₁ L) n h') v
  E1n n h' v =
    apᶠ (λ t → tt , t)
      (ΠTh-extᶠ (suc zero) (suc n) {λ θ → snd D (res zero (fst D) θ tt)} _ _
        (λ τ → trᶠ (ix-tab {suc zero} {suc n} {λ θ → snd D (res zero (fst D) θ tt)}
                           (λ τ → ix {suc zero} {suc n} {λ _ → X₀} (tbl n v) τ , refl) τ)
                   (trᶠ (apᶠ (λ x → _,_ {B = λ _ → tt ≡ tt} x refl) (ΠE-ixᶠ (suc zero) (suc n) (λ _ → X₀) v τ))
                        (symᶠ (coneE-ixᶠ zero {Cᵀ zero T₀} {CSᵀ zero T₀} (e< zero T₀) (eSk zero T₀) {StepP.C' P₀}
                                          (StepP.pL P₀) (StepP.pX P₀) (StepP.pC P₀) S₀ (StepP.pL P₁ L) n h' tt
                                          (λ θ → v θ , tt) τ)))))

  Fv : (n : ℕᵉ) (h' : suc zero ≤ᵉ n) (v : Th 1 ⌈ suc n ⌉ → X₀)
     → fst (eSk (suc zero) T₁ (StepP.pL P₁ L) n h') v ≡ eS₁ n h' (tbl n v)
  Fv n h' v = ≡ᶠ→≡ (symᶠ (E1n n h' v))

  ----------------------------------------------------------------------
  -- The labelling through an edge θ, against the reindexed table.

  module AtE (n : ℕᵉ) (h : suc (suc zero) ≤ᵉ n) (θ : Thᵉ (suc (suc zero)) (suc n)) (v : Th 1 ⌈ suc n ⌉ → X₀) where

    zθ : CS (suc zero) ≤r
    zθ = restr₁ θ ≤r (≤p h) (tbl n v)

    c₁ c₂ : Th 1 2 → X₀
    c₁ σ = v (⌜ θ ⌝ ⊙ σ)
    c₂ = fun zθ

    κpᶠ : (τ : Thᵉ (suc zero) (suc (suc zero))) → v (⌜ θ ⌝ ⊙ ⌜ τ ⌝) ≡ᶠ ix {suc zero} {suc (suc zero)} {λ _ → X₀} zθ τ
    κpᶠ τ = trᶠ (apᶠ v (symᶠ (⌜⊙⌝ᶠ θ τ)))
                (trᶠ (symᶠ (ΠE-ixᶠ (suc zero) (suc n) (λ _ → X₀) v (θ ⊙ᵉ τ)))
                     (symᶠ (ix-tab {suc zero} {suc (suc zero)} {λ _ → X₀}
                                   (λ τ' → ix {suc zero} {suc n} {λ _ → X₀} (tbl n v) (θ ⊙ᵉ τ')) τ)))

    κp : (σ : Th 1 2) → c₁ σ ≡ c₂ σ
    κp (T.keep (T.skip T.done)) = ≡ᶠ→≡ (κpᶠ (keep (skip done)))
    κp (T.skip (T.keep T.done)) = ≡ᶠ→≡ (κpᶠ (skip (keep done)))

    κ : c₁ ≡ c₂
    κ = funext κp

    -- The four sides of the square.
    r₁ r₂ : Sk (suc zero) D (suc zero)
    r₁ = res (suc zero) D θ (fst (eSk (suc zero) T₁ (StepP.pL P₁ L) n (≤p h)) v)
    r₂ = res (suc zero) D θ (eS₁ n (≤p h) (tbl n v))

    P : r₁ ≡ r₂
    P = ap (res (suc zero) D θ) (Fv n (≤p h) v)

    π₁ : r₁ ≡ E1f c₁
    π₁ = C1.compatG X₀ n (≤p h) (suc zero) ≤r θ v

    π₂ : r₂ ≡ E1f c₂
    π₂ = ≡ᶠ→≡ (compat₁ᶠ θ ≤r (≤p h) (tbl n v)) ∙ ≡ᶠ→≡ (Bᶠ zθ)

    -- At an outer vertex τ of [1]: every side is an image of an outer
    -- equality.
    module V (τ : Thᵉ (suc zero) (suc (suc zero))) (kτ : c₁ ⌜ τ ⌝ ≡ᶠ c₂ ⌜ τ ⌝) (κβ : κp ⌜ τ ⌝ ≡ ≡ᶠ→≡ kτ) where

      f : Sk (suc zero) D (suc zero) → C1.Q₀ X₀
      f z = ix {suc zero} {suc (suc zero)} {λ _ → C1.Q₀ X₀} (snd z) τ

      ixE₀ : (n' : ℕᵉ) (h' : suc zero ≤ᵉ n') (c : Th 1 ⌈ suc n' ⌉ → X₀) (σ : Thᵉ (suc zero) (suc n'))
           → IsO (C1.ixE X₀ n' h' c σ)
      ixE₀ n' h' c σ =
        isO (coneE-ixᶠ zero {Cᵀ zero T₀} {CSᵀ zero T₀} (e< zero T₀) (eSk zero T₀) {StepP.C' P₀}
                       (StepP.pL P₀) (StepP.pX P₀) (StepP.pC P₀) S₀ X₀ n' h' tt (λ θ → c θ , tt) σ)
            (coneE-ix-outer zero {Cᵀ zero T₀} {CSᵀ zero T₀} (e< zero T₀) (eSk zero T₀) {StepP.C' P₀}
                            (StepP.pL P₀) (StepP.pX P₀) (StepP.pC P₀) S₀ X₀ n' h' tt (λ θ → c θ , tt) σ)

      -- compatG at the vertex (Joint.Step07.lk).
      oπ₁ : IsO (ap f π₁)
      oπ₁ = isO-≡ (lk X₀ n (≤p h) (suc zero) ≤r θ v τ)
              (isO-∙ (isO-ᶠ _)
                (isO-∙ (ixE₀ n (≤p h) v (θ ⊙ᵉ τ))
                  (isO-∙ (isO-ap (λ u → fst (C1.face₀ X₀ n (≤p h) (θ ⊙ᵉ τ)) (v u , tt)) (isO (⌜⊙⌝ᶠ θ τ) (⌜⊙⌝-outer θ τ)))
                    (isO-∙ isO-refl (isO-sym (ixE₀ (suc zero) ≤r c₁ τ))))))

      -- eSk 1 along κ at the vertex: the lookup homotopy's naturality,
      -- then happly-funext.
      oκ : IsO (ap f (ap E1f κ))
      oκ = isO-≡ (sym (ap-∘ E1f f κ)
                  ∙ H2-gen (λ c → f (E1f c)) (λ c → fst (C1.face₀ X₀ (suc zero) ≤r τ) (c ⌜ τ ⌝ , tt))
                           (λ c → C1.ixE X₀ (suc zero) ≤r c τ) κ)
              (isO-∙ (ixE₀ (suc zero) ≤r c₁ τ)
                (isO-∙ (isO-≡ (ap-ev (λ x → fst (C1.face₀ X₀ (suc zero) ≤r τ) (x , tt)) κ ⌜ τ ⌝
                               ∙ ap (ap (λ x → fst (C1.face₀ X₀ (suc zero) ≤r τ) (x , tt))) (happly (happly-funext κp) ⌜ τ ⌝ ∙ κβ))
                              (isO-ap (λ x → fst (C1.face₀ X₀ (suc zero) ≤r τ) (x , tt)) (isO-ᶠ kτ)))
                       (isO-sym (ixE₀ (suc zero) ≤r c₂ τ))))

      oL : IsO (ap f (π₁ ∙ ap E1f κ))
      oL = isO-≡ (ap-∙ f π₁ (ap E1f κ)) (isO-∙ oπ₁ oκ)

      oR : IsO (ap f (P ∙ π₂))
      oR = isO-ap f (isO-∙ (isO-ap (res (suc zero) D θ) (isO-ᶠ _)) (isO-∙ (isO-ᶠ _) (isO-ᶠ _)))

      at : ap f (π₁ ∙ ap E1f κ) ≡ ap f (P ∙ π₂)
      at = isO-eq oL oR

    sq : π₁ ∙ ap E1f κ ≡ P ∙ π₂
    sq = path2 (π₁ ∙ ap E1f κ) (P ∙ π₂) (V.at (keep (skip done)) (κpᶠ (keep (skip done))) refl)
                                       (V.at (skip (keep done)) (κpᶠ (skip (keep done))) refl)

  ----------------------------------------------------------------------
  -- S₁'s cones as tables, and the bridge.

  toA : (n : ℕᵉ) (h : suc (suc zero) ≤ᵉ n) → CSᵀ (suc (suc zero)) T₂ L n h → CS₂ n h
  toA n h vw =
      tbl n (fst vw)
    , tab {suc (suc zero)} {suc n} {λ θ → Y (restr₁ θ ≤r (≤p h) (tbl n (fst vw)))}
          (λ θ → tr (C1.D1.Dc L) (AtE.κ n h θ (fst vw)) (snd vw ⌜ θ ⌝))

  bridge : (n : ℕᵉ) (h : suc (suc zero) ≤ᵉ n) (vw : CSᵀ (suc (suc zero)) T₂ L n h)
         → fst (eSk (suc (suc zero)) T₂ L n h) vw ≡ eS₂ n h (toA n h vw)
  bridge n h vw =
    Σ-path (Fv n (≤p h) (fst vw))
      (ΠTh-ext (suc (suc zero)) (suc n) _ _ (λ θ →
          ix-tr (λ ℓ θ → Qf (res (suc zero) D θ ℓ)) θ (Fv n (≤p h) (fst vw)) _
        ∙ tr-ap Qf (res (suc zero) D θ) (Fv n (≤p h) (fst vw)) _
        ∙ ap (tr Qf (AtE.P n h θ (fst vw)))
             (Face.coneE-ix (suc zero) {Cᵀ (suc zero) T₁} {CSᵀ (suc zero) T₁} (e< (suc zero) T₁) (eSk (suc zero) T₁)
                            {StepP.C' P₁} (StepP.pL P₁) (StepP.pX P₁) (StepP.pC P₁) S₁ L n h (fst vw) (snd vw) θ)
        ∙ ap (tr Qf (AtE.P n h θ (fst vw))) (happly (C1.D1.face₁-β L n h θ (fst vw)) (snd vw ⌜ θ ⌝))
        ∙ C1.D1.Φ-nat L (AtE.κ n h θ (fst vw)) (AtE.P n h θ (fst vw)) (AtE.π₁ n h θ (fst vw)) (AtE.π₂ n h θ (fst vw))
                      (AtE.sq n h θ (fst vw)) (snd vw ⌜ θ ⌝)
        ∙ ap (fst (C1.D1.Φ L (AtE.c₂ n h θ (fst vw)) (AtE.r₂ n h θ (fst vw)) (AtE.π₂ n h θ (fst vw))))
             (sym (≡ᶠ→≡ (ix-tab {suc (suc zero)} {suc n} {λ θ → Y (restr₁ θ ≤r (≤p h) (tbl n (fst vw)))}
                                (λ θ → tr (C1.D1.Dc L) (AtE.κ n h θ (fst vw)) (snd vw ⌜ θ ⌝)) θ)))
        ∙ sym (≡ᶠ→≡ (ix-tab {suc (suc zero)} {suc n} {λ θ → Qf (res (suc zero) D θ (eS₁ n (≤p h) (tbl n (fst vw))))}
                            (CJ.AtL.J.Φs L n h (toA n h vw)) θ))))
