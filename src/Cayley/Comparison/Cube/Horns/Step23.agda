{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- A reading that is glued from three edges along vertex paths commutes with
-- projecting to the level below, for arbitrary data.
--
-- The vertex paths are arbitrary inner paths.  This works because the vertex
-- readings project outerly at every point, so that path induction on the
-- vertex path applies.
--
--   vk, vk′     an inner vertex path read through ν⁺ and conjugated by
--               outer paths projects to its projection read through ν, when
--               ν⁺ projects to ν outerly at every point: by J on the
--               vertex path (which is arbitrary), then isos-eq;
--   Tup.F, F⁺   Links.Step03.L.HG.F's shape (three edge values glued by
--               three vertex paths) at a level, and one level up, where
--               every value is a pair;
--   Tup.Fπ      F⁺ projects to F: from the outer compatibilities of the
--               values (the edge values heterogeneously), and 2-paths at
--               the three vertex paths;
--   vk-isos, Fπ-isos   each is strongly IsO at strongly IsO inputs.
------------------------------------------------------------------------

module Cayley.Comparison.Cube.Horns.Step23 where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences using (ap-sym)
open import Cayley.Comparison.DependentSide.Tower using (_≡ᶠ_ ; reflᶠ)
open import Cayley.Comparison.Model.Uniqueness.Statement using (inn)
open import Cayley.Comparison.Model.Triangle.Generic using (_≅ᶠ_ ; hᶠ)
open import Cayley.Comparison.Cube.ContextWedges.Step18

ap2ᶠ : {A B C : Set} (f : A → B → C) {a a' : A} {b b' : B} → a ≡ᶠ a' → b ≡ᶠ b' → f a b ≡ᶠ f a' b'
ap2ᶠ f reflᶠ reflᶠ = reflᶠ

ap-sym-isos : {A B : Set} {f : A → B} {x y : A} {p : x ≡ y} → IsOs p → IsOs (ap-sym f p)
ap-sym-isos (isos reflᶠ reflᶠ) = isos-refl

------------------------------------------------------------------------
-- Vertex paths.

module _ {U⁺ U C : Set} {D : C → Set} (pu : U⁺ → U) (ν⁺ : U⁺ → Σ C D) (ν : U → C) (n : (u : U⁺) → fst (ν⁺ u) ≡ᶠ ν (pu u)) where

  private
    vkJ : {u v : U⁺} (h : u ≡ v) → sym (inn (n u)) ∙ ap fst (ap ν⁺ h ∙ refl) ∙ inn (n v) ≡ ap ν (ap pu h) ∙ refl
    vkJ {u} refl = ∙-invˡ (inn (n u))

    vkJ-isos : {u v : U⁺} {h : u ≡ v} → IsOs h → IsOs (vkJ h)
    vkJ-isos {u} (isos reflᶠ reflᶠ) = go (n u)
      where
        go : {x y : C} (P : x ≡ᶠ y) → IsOs (∙-invˡ (inn P))
        go reflᶠ = isos-refl

  vk : {x⁺ y⁺ : Σ C D} {x y : C} (px : fst x⁺ ≡ᶠ x) (py : fst y⁺ ≡ᶠ y) {u v : U⁺} (h : u ≡ v)
       (a⁺ : x⁺ ≡ᶠ ν⁺ u) (b⁺ : y⁺ ≡ᶠ ν⁺ v) (a : x ≡ᶠ ν (pu u)) (b : y ≡ᶠ ν (pu v))
     → sym (inn px) ∙ ap fst (inn a⁺ ∙ ap ν⁺ h ∙ sym (inn b⁺)) ∙ inn py ≡ inn a ∙ ap ν (ap pu h) ∙ sym (inn b)
  vk px py {u} {v} h reflᶠ reflᶠ reflᶠ reflᶠ =
    inn (ap2ᶠ (λ p q → sym p ∙ ap fst (ap ν⁺ h ∙ refl) ∙ q) (innKᶠ px (n u)) (innKᶠ py (n v))) ∙ vkJ h

  vk-isos : {x⁺ y⁺ : Σ C D} {x y : C} (px : fst x⁺ ≡ᶠ x) (py : fst y⁺ ≡ᶠ y) {u v : U⁺} {h : u ≡ v} (i : IsOs h)
            (a⁺ : x⁺ ≡ᶠ ν⁺ u) (b⁺ : y⁺ ≡ᶠ ν⁺ v) (a : x ≡ᶠ ν (pu u)) (b : y ≡ᶠ ν (pu v)) → IsOs (vk px py h a⁺ b⁺ a b)
  vk-isos px py i reflᶠ reflᶠ reflᶠ reflᶠ = isos-∙ (isos-inn _) (vkJ-isos i)

  -- the same at a reversed vertex path (HG's vertex 0)
  vk′ : {x⁺ y⁺ : Σ C D} {x y : C} (px : fst x⁺ ≡ᶠ x) (py : fst y⁺ ≡ᶠ y) {u v : U⁺} (h : v ≡ u)
        (a⁺ : x⁺ ≡ᶠ ν⁺ u) (b⁺ : y⁺ ≡ᶠ ν⁺ v) (a : x ≡ᶠ ν (pu u)) (b : y ≡ᶠ ν (pu v))
      → sym (inn px) ∙ ap fst (inn a⁺ ∙ ap ν⁺ (sym h) ∙ sym (inn b⁺)) ∙ inn py ≡ inn a ∙ ap ν (sym (ap pu h)) ∙ sym (inn b)
  vk′ px py h a⁺ b⁺ a b = vk px py (sym h) a⁺ b⁺ a b ∙ ap (λ r → inn a ∙ ap ν r ∙ sym (inn b)) (ap-sym pu h)

  vk′-isos : {x⁺ y⁺ : Σ C D} {x y : C} (px : fst x⁺ ≡ᶠ x) (py : fst y⁺ ≡ᶠ y) {u v : U⁺} {h : v ≡ u} (i : IsOs h)
             (a⁺ : x⁺ ≡ᶠ ν⁺ u) (b⁺ : y⁺ ≡ᶠ ν⁺ v) (a : x ≡ᶠ ν (pu u)) (b : y ≡ᶠ ν (pu v)) → IsOs (vk′ px py h a⁺ b⁺ a b)
  vk′-isos px py {h = h} i a⁺ b⁺ a b = isos-∙ (vk-isos px py (isos-sym i) a⁺ b⁺ a b) (isos-ap (λ r → inn a ∙ ap ν r ∙ sym (inn b)) (ap-sym-isos i))

------------------------------------------------------------------------
-- The glued tuple.

module Tup {C₁ C₂ C₃ : Set} {C₂₃ : C₂ → C₃ → Set} {C₁₂ : C₁ → C₂ → Set} {C₁₃ : C₁ → C₃ → Set}
           {D₁ : C₁ → Set} {D₂ : C₂ → Set} {D₃ : C₃ → Set}
           {D₂₃ : (x : C₂) (y : C₃) → C₂₃ x y → D₂ x → D₃ y → Set}
           {D₁₂ : (x : C₁) (y : C₂) → C₁₂ x y → D₁ x → D₂ y → Set}
           {D₁₃ : (x : C₁) (y : C₃) → C₁₃ x y → D₁ x → D₃ y → Set} where

  C₂₃⁺ : Σ C₂ D₂ → Σ C₃ D₃ → Set
  C₂₃⁺ u v = Σ (C₂₃ (fst u) (fst v)) (λ r → D₂₃ (fst u) (fst v) r (snd u) (snd v))
  C₁₂⁺ : Σ C₁ D₁ → Σ C₂ D₂ → Set
  C₁₂⁺ u v = Σ (C₁₂ (fst u) (fst v)) (λ r → D₁₂ (fst u) (fst v) r (snd u) (snd v))
  C₁₃⁺ : Σ C₁ D₁ → Σ C₃ D₃ → Set
  C₁₃⁺ u v = Σ (C₁₃ (fst u) (fst v)) (λ r → D₁₃ (fst u) (fst v) r (snd u) (snd v))

  B : Set
  B = Σ C₂ λ x₂ → Σ C₃ λ x₃ → Σ (C₂₃ x₂ x₃) λ _ → Σ C₁ λ x₁ → Σ (C₁₂ x₁ x₂) λ _ → C₁₃ x₁ x₃

  F : (c0 : C₂) (c1 : C₃) (eC : C₂₃ c0 c1) (a0 : C₁) (a1 : C₂) (eA : C₁₂ a0 a1) (b0 : C₁) (b1 : C₃) (eB : C₁₃ b0 b1)
    → b0 ≡ a0 → a1 ≡ c0 → b1 ≡ c1 → B
  F c0 c1 eC a0 a1 eA b0 b1 eB h0 h2 h3 =
    c0 , c1 , eC , a0 , tr (C₁₂ a0) h2 eA , tr (λ x → C₁₃ x c1) h0 (tr (C₁₃ b0) h3 eB)

  -- the first components of F one level up
  F⁺ : (c0 : Σ C₂ D₂) (c1 : Σ C₃ D₃) (eC : C₂₃⁺ c0 c1) (a0 : Σ C₁ D₁) (a1 : Σ C₂ D₂) (eA : C₁₂⁺ a0 a1) (b0 : Σ C₁ D₁) (b1 : Σ C₃ D₃) (eB : C₁₃⁺ b0 b1)
     → b0 ≡ a0 → a1 ≡ c0 → b1 ≡ c1 → B
  F⁺ c0 c1 eC a0 a1 eA b0 b1 eB h0 h2 h3 =
    fst c0 , fst c1 , fst eC , fst a0 , fst (tr (C₁₂⁺ a0) h2 eA) , fst (tr (λ x → C₁₃⁺ x c1) h0 (tr (C₁₃⁺ b0) h3 eB))

  Fπ : {c0⁺ : Σ C₂ D₂} {c1⁺ : Σ C₃ D₃} {eC⁺ : C₂₃⁺ c0⁺ c1⁺} {a0⁺ : Σ C₁ D₁} {a1⁺ : Σ C₂ D₂} {eA⁺ : C₁₂⁺ a0⁺ a1⁺}
       {b0⁺ : Σ C₁ D₁} {b1⁺ : Σ C₃ D₃} {eB⁺ : C₁₃⁺ b0⁺ b1⁺}
       {c0 : C₂} {c1 : C₃} {eC : C₂₃ c0 c1} {a0 : C₁} {a1 : C₂} {eA : C₁₂ a0 a1} {b0 : C₁} {b1 : C₃} {eB : C₁₃ b0 b1}
       (pc0 : fst c0⁺ ≡ᶠ c0) (pc1 : fst c1⁺ ≡ᶠ c1) (peC : fst eC⁺ ≅ᶠ eC)
       (pa0 : fst a0⁺ ≡ᶠ a0) (pa1 : fst a1⁺ ≡ᶠ a1) (peA : fst eA⁺ ≅ᶠ eA)
       (pb0 : fst b0⁺ ≡ᶠ b0) (pb1 : fst b1⁺ ≡ᶠ b1) (peB : fst eB⁺ ≅ᶠ eB)
       (h0⁺ : b0⁺ ≡ a0⁺) (h2⁺ : a1⁺ ≡ c0⁺) (h3⁺ : b1⁺ ≡ c1⁺) {h0 : b0 ≡ a0} {h2 : a1 ≡ c0} {h3 : b1 ≡ c1}
       (k0 : sym (inn pb0) ∙ ap fst h0⁺ ∙ inn pa0 ≡ h0) (k2 : sym (inn pa1) ∙ ap fst h2⁺ ∙ inn pc0 ≡ h2) (k3 : sym (inn pb1) ∙ ap fst h3⁺ ∙ inn pc1 ≡ h3)
     → F⁺ c0⁺ c1⁺ eC⁺ a0⁺ a1⁺ eA⁺ b0⁺ b1⁺ eB⁺ h0⁺ h2⁺ h3⁺ ≡ F c0 c1 eC a0 a1 eA b0 b1 eB h0 h2 h3
  Fπ reflᶠ reflᶠ (hᶠ reflᶠ reflᶠ) reflᶠ reflᶠ (hᶠ reflᶠ reflᶠ) reflᶠ reflᶠ (hᶠ reflᶠ reflᶠ) refl refl refl refl refl refl = refl

  Fπ-isos : {c0⁺ : Σ C₂ D₂} {c1⁺ : Σ C₃ D₃} {eC⁺ : C₂₃⁺ c0⁺ c1⁺} {a0⁺ : Σ C₁ D₁} {a1⁺ : Σ C₂ D₂} {eA⁺ : C₁₂⁺ a0⁺ a1⁺}
       {b0⁺ : Σ C₁ D₁} {b1⁺ : Σ C₃ D₃} {eB⁺ : C₁₃⁺ b0⁺ b1⁺}
       {c0 : C₂} {c1 : C₃} {eC : C₂₃ c0 c1} {a0 : C₁} {a1 : C₂} {eA : C₁₂ a0 a1} {b0 : C₁} {b1 : C₃} {eB : C₁₃ b0 b1}
       (pc0 : fst c0⁺ ≡ᶠ c0) (pc1 : fst c1⁺ ≡ᶠ c1) (peC : fst eC⁺ ≅ᶠ eC)
       (pa0 : fst a0⁺ ≡ᶠ a0) (pa1 : fst a1⁺ ≡ᶠ a1) (peA : fst eA⁺ ≅ᶠ eA)
       (pb0 : fst b0⁺ ≡ᶠ b0) (pb1 : fst b1⁺ ≡ᶠ b1) (peB : fst eB⁺ ≅ᶠ eB)
       {h0⁺ : b0⁺ ≡ a0⁺} {h2⁺ : a1⁺ ≡ c0⁺} {h3⁺ : b1⁺ ≡ c1⁺} {h0 : b0 ≡ a0} {h2 : a1 ≡ c0} {h3 : b1 ≡ c1}
       {k0 : sym (inn pb0) ∙ ap fst h0⁺ ∙ inn pa0 ≡ h0} {k2 : sym (inn pa1) ∙ ap fst h2⁺ ∙ inn pc0 ≡ h2} {k3 : sym (inn pb1) ∙ ap fst h3⁺ ∙ inn pc1 ≡ h3}
     → IsOs h0⁺ → IsOs h2⁺ → IsOs h3⁺ → IsOs k0 → IsOs k2 → IsOs k3
     → IsOs (Fπ {eC⁺ = eC⁺} {eA⁺ = eA⁺} {eB⁺ = eB⁺} {eC = eC} {eA = eA} {eB = eB} pc0 pc1 peC pa0 pa1 peA pb0 pb1 peB h0⁺ h2⁺ h3⁺ k0 k2 k3)
  Fπ-isos reflᶠ reflᶠ (hᶠ reflᶠ reflᶠ) reflᶠ reflᶠ (hᶠ reflᶠ reflᶠ) reflᶠ reflᶠ (hᶠ reflᶠ reflᶠ)
          (isos reflᶠ reflᶠ) (isos reflᶠ reflᶠ) (isos reflᶠ reflᶠ) (isos reflᶠ reflᶠ) (isos reflᶠ reflᶠ) (isos reflᶠ reflᶠ) = isos-refl
