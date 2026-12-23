{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- Two edge closures over an extended context are equal if their bases are,
-- and if their labels are coercions of the same three values.
--
-- At an edge σ (Thᵉ 2 (suc d)) a K = 3 skeleton is its two vertex
-- labels and its edge label: every other component is a product of ⊤
-- (ΠTh 1 2, ΠTh 2 2 and ΠTh 3 2 reduce so), and so is the level-4 label
-- part of a K = 4 skeleton (ΠTh 4 2).  So two edge closures of a
-- context extension are equal (outer) once their bases are, and once the
-- labels of both are coercions of the same three values (CoeOf, outer
-- K, Model.Reindexing.c-same).
--
--   sk3     K = 3 skeletons over one base;
--   ext4    closures of a context extension at level 4, over an outer path
--           of their bases (in the edge agreements: the base path is the
--           level below, the labels are those of Step06, Step07, and
--           Step08);
--   t3∘     To3 composed with coercions of its three values.
------------------------------------------------------------------------

module Cayley.Comparison.Cube.ContextWedges.Step09 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; suc ; Thᵉ ; _≡ᶠ_ ; reflᶠ ; apᶠ)
open import Cayley.Comparison.Model.OuterSigma using (fstᵉ ; sndᵉ)
open import Cayley.Comparison.Model.Contexts using (CTw ; DTw ; CS ; DSk ; module LvlR)
open import Cayley.Comparison.Model.Terms using (ext)
open import Cayley.Comparison.Model.Reindexing using (CoeOf ; c-same ; c-∘)
open import Cayley.Comparison.Model.FaceRestriction.Step03 using (N2 ; N3)
open import Cayley.Comparison.Model.FaceRestriction.Recursion using (N4)
open import Cayley.Comparison.Cube.ContextWedges.Step02 using (To3 ; to3)

-- A pair over an outer path, with its second component an edge label
-- (the shape of a level-2 skeleton at an edge).
lvl2 : {A BE : Set} (E : A → Set) {a a' : A} (P : a ≡ᶠ a') (e : E a) (e' : E a') {ve : BE}
     → CoeOf e ve → CoeOf e' ve
     → _≡ᶠ_ {A = Σ A (λ x → (E x × ⊤) × (⊤ × ⊤))} (a , ((e , tt) , (tt , tt))) (a' , ((e' , tt) , (tt , tt)))
lvl2 E reflᶠ e e' c c' = apᶠ (λ z → (_ , ((z , tt) , (tt , tt)))) (c-same c c')

ap2ᶠ : {A B C : Set} (f : A → B → C) {a a' : A} {b b' : B} → a ≡ᶠ a' → b ≡ᶠ b' → f a b ≡ᶠ f a' b'
ap2ᶠ f reflᶠ reflᶠ = reflᶠ

module _ {d : ℕᵉ} (Γ : CTw N3 d) (A : DTw N3 Γ) (σ : Thᵉ N2 (suc d)) (s : CS N3 Γ σ) where

  sk3 : (r r' : DSk N3 Γ A σ s) {B0 B1 BE : Set} {v0 : B0} {v1 : B1} {ve : BE}
      → To3 Γ A σ s r v0 v1 ve → To3 Γ A σ s r' v0 v1 ve → r ≡ᶠ r'
  sk3 r r' (to3 a b c) (to3 a' b' c') =
    apᶠ (λ z → (z , ((tt , tt) , (tt , tt))))
        (lvl2 _ (ap2ᶠ (λ x y → (tt , (x , (y , tt)))) (c-same a a') (c-same b b')) _ _ c c')

-- K = 4 closures of a context extension at an edge.
module _ {d : ℕᵉ} (Γ : CTw N4 d) (A : DTw N4 Γ) (σ : Thᵉ N2 (suc d)) where

  private
    e4 : {x x' : CS N4 Γ σ} (P : x ≡ᶠ x')
         (q : DSk N3 (fstᵉ Γ) (fstᵉ A) σ (LvlR.dec (sndᵉ Γ) σ x)) (q' : DSk N3 (fstᵉ Γ) (fstᵉ A) σ (LvlR.dec (sndᵉ Γ) σ x'))
         {B0 B1 BE : Set} {v0 : B0} {v1 : B1} {ve : BE}
       → To3 (fstᵉ Γ) (fstᵉ A) σ (LvlR.dec (sndᵉ Γ) σ x) q v0 v1 ve
       → To3 (fstᵉ Γ) (fstᵉ A) σ (LvlR.dec (sndᵉ Γ) σ x') q' v0 v1 ve
       → _≡ᶠ_ {A = CS N4 (ext N4 Γ A) σ} (x , (q , ((tt , tt) , (tt , tt)))) (x' , (q' , ((tt , tt) , (tt , tt))))
    e4 {x} reflᶠ q q' tu tv =
      apᶠ (λ z → (x , (z , ((tt , tt) , (tt , tt))))) (sk3 (fstᵉ Γ) (fstᵉ A) σ (LvlR.dec (sndᵉ Γ) σ x) q q' tu tv)

  ext4 : (u v : CS N4 (ext N4 Γ A) σ) {B0 B1 BE : Set} {v0 : B0} {v1 : B1} {ve : BE}
       → fst u ≡ᶠ fst v
       → To3 (fstᵉ Γ) (fstᵉ A) σ (LvlR.dec (sndᵉ Γ) σ (fst u)) (fst (snd u)) v0 v1 ve
       → To3 (fstᵉ Γ) (fstᵉ A) σ (LvlR.dec (sndᵉ Γ) σ (fst v)) (fst (snd v)) v0 v1 ve
       → u ≡ᶠ v
  ext4 u v P tu tv = e4 P (fst (snd u)) (fst (snd v)) tu tv

-- To3 along coercions of its values.
t3∘ : {d : ℕᵉ} {Γ : CTw N3 d} {A : DTw N3 Γ} {σ : Thᵉ N2 (suc d)} {s : CS N3 Γ σ} {r : DSk N3 Γ A σ s}
      {B0 B1 BE C0 C1 CE : Set} {v0 : B0} {v1 : B1} {ve : BE} {w0 : C0} {w1 : C1} {we : CE}
    → To3 Γ A σ s r v0 v1 ve → CoeOf v0 w0 → CoeOf v1 w1 → CoeOf ve we → To3 Γ A σ s r w0 w1 we
t3∘ (to3 a b c) p q e = to3 (c-∘ a p) (c-∘ b q) (c-∘ c e)
