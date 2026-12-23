{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- Lower data glued from three edges are the given lower data as soon as the
-- edges' values are, if the vertex paths come from outer paths.
--
-- So the vertices put no further condition on Ξ: once its three edges are
-- known, the vertex triangles hold by uniqueness of outer equality.
--
--   c-uniq      two coercions of one point into one type are equal
--               (outer);
--   ustep       one level of "two values related to the same builder
--               data are equal": three values (two vertices and the edge
--               over them) one level up, from the level below and three
--               pairs of coercions of common points;
--   Glue.glue   Links.Step03.L.HG.F's shape: lower data glued from three
--               edges along inner vertex paths are the given lower data
--               (outer), as soon as the three edges' values are the given
--               ones (outer) and the vertex paths are strongly IsO
--               (ContextWedges.Step18.IsOs).
------------------------------------------------------------------------

module Cayley.Comparison.Cube.Horns.Step15 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (_≡ᶠ_ ; reflᶠ ; symᶠ)
open import Cayley.Comparison.Model.Triangle.Generic using (hᶠ)
open import Cayley.Comparison.Model.Reindexing using (CoeOf ; cmk)
open import Cayley.Comparison.Cube.CoherenceState.Step10 using (≅uniq)
open import Cayley.Comparison.Cube.ContextWedges.Step18 using (IsOs ; isos-refl ; isos-uniq)

c-uniq : {A B : Set} {y : A} {x x' : B} → CoeOf x y → CoeOf x' y → x ≡ᶠ x'
c-uniq (cmk p e) (cmk p' e') = ≅uniq (hᶠ p (symᶠ e)) (hᶠ p' (symᶠ e'))

-- two vertices and an edge over them
T3 : (A₁ A₂ : Set) → (A₁ → A₂ → Set) → Set
T3 A₁ A₂ A₁₂ = Σ A₁ (λ a₁ → Σ A₂ (λ a₂ → A₁₂ a₁ a₂))

module _ {A₁ A₂ : Set} {A₁₂ : A₁ → A₂ → Set} {B₁ : A₁ → Set} {B₂ : A₂ → Set}
         {B₁₂ : (a₁ : A₁) (a₂ : A₂) → A₁₂ a₁ a₂ → B₁ a₁ → B₂ a₂ → Set} where

  E₊ : Σ A₁ B₁ → Σ A₂ B₂ → Set
  E₊ u v = Σ (A₁₂ (fst u) (fst v)) (λ e → B₁₂ (fst u) (fst v) e (snd u) (snd v))

  ustep : {Y₁ Y₂ Y₁₂ : Set} {y₁ : Y₁} {y₂ : Y₂} {y₁₂ : Y₁₂}
          {u u' : Σ A₁ B₁} {v v' : Σ A₂ B₂} {e : E₊ u v} {e' : E₊ u' v'}
        → _≡ᶠ_ {A = T3 A₁ A₂ A₁₂} (fst u , fst v , fst e) (fst u' , fst v' , fst e')
        → CoeOf (snd u) y₁ → CoeOf (snd u') y₁ → CoeOf (snd v) y₂ → CoeOf (snd v') y₂
        → CoeOf (snd e) y₁₂ → CoeOf (snd e') y₁₂
        → _≡ᶠ_ {A = T3 (Σ A₁ B₁) (Σ A₂ B₂) E₊} (u , v , e) (u' , v' , e')
  ustep {u = a₁ , b₁} {_ , b₁'} {a₂ , b₂} {_ , b₂'} {a₁₂ , b₁₂} {_ , b₁₂'} reflᶠ c₁ c₁' c₂ c₂' c₁₂ c₁₂' =
      go b₁₂ b₁₂' (c-uniq c₁ c₁') (c-uniq c₂ c₂') c₁₂ c₁₂'
    where
      go : {b₁ b₁' : B₁ a₁} {b₂ b₂' : B₂ a₂} (b₁₂ : B₁₂ a₁ a₂ a₁₂ b₁ b₂) (b₁₂' : B₁₂ a₁ a₂ a₁₂ b₁' b₂')
         → b₁ ≡ᶠ b₁' → b₂ ≡ᶠ b₂' → CoeOf b₁₂ _ → CoeOf b₁₂' _
         → _≡ᶠ_ {A = T3 (Σ A₁ B₁) (Σ A₂ B₂) E₊} ((a₁ , b₁) , (a₂ , b₂) , (a₁₂ , b₁₂)) ((a₁ , b₁') , (a₂ , b₂') , (a₁₂ , b₁₂'))
      go b₁₂ b₁₂' reflᶠ reflᶠ k k' = fin (c-uniq k k')
        where
          fin : {b b' : B₁₂ _ _ _ _ _} → b ≡ᶠ b'
              → _≡ᶠ_ {A = T3 (Σ A₁ B₁) (Σ A₂ B₂) E₊} (_ , _ , (a₁₂ , b)) (_ , _ , (a₁₂ , b'))
          fin reflᶠ = reflᶠ

------------------------------------------------------------------------
-- Lower data glued from three edges.

module Glue {C₁ C₂ C₃ : Set} (C₂₃ : C₂ → C₃ → Set) (C₁₂ : C₁ → C₂ → Set) (C₁₃ : C₁ → C₃ → Set) where

  Low : Set
  Low = Σ C₂ (λ γ₂ → Σ C₃ (λ γ₃ → Σ (C₂₃ γ₂ γ₃) (λ _ → Σ C₁ (λ γ₁ → Σ (C₁₂ γ₁ γ₂) (λ _ → C₁₃ γ₁ γ₃)))))

  glued : {x₁ : C₁} {x₂ : C₂} (x₁₂ : C₁₂ x₁ x₂) {y₁ : C₁} {y₃ : C₃} (y₁₃ : C₁₃ y₁ y₃) {z₂ : C₂} {z₃ : C₃} (z₂₃ : C₂₃ z₂ z₃)
        → y₁ ≡ x₁ → x₂ ≡ z₂ → y₃ ≡ z₃ → Low
  glued {x₁} x₁₂ {y₁} y₁₃ {z₂} {z₃} z₂₃ h0 h2 h3 =
    z₂ , z₃ , z₂₃ , x₁ , tr (C₁₂ x₁) h2 x₁₂ , tr (λ x → C₁₃ x z₃) h0 (tr (C₁₃ y₁) h3 y₁₃)

  glue : {x₁ : C₁} {x₂ : C₂} {x₁₂ : C₁₂ x₁ x₂} {y₁ : C₁} {y₃ : C₃} {y₁₃ : C₁₃ y₁ y₃} {z₂ : C₂} {z₃ : C₃} {z₂₃ : C₂₃ z₂ z₃}
         {h0 : y₁ ≡ x₁} {h2 : x₂ ≡ z₂} {h3 : y₃ ≡ z₃}
         {g₂ : C₂} {g₃ : C₃} {g₂₃ : C₂₃ g₂ g₃} {g₁ : C₁} {g₁₂ : C₁₂ g₁ g₂} {g₁₃ : C₁₃ g₁ g₃}
       → _≡ᶠ_ {A = T3 C₁ C₂ C₁₂} (x₁ , x₂ , x₁₂) (g₁ , g₂ , g₁₂)
       → _≡ᶠ_ {A = T3 C₁ C₃ C₁₃} (y₁ , y₃ , y₁₃) (g₁ , g₃ , g₁₃)
       → _≡ᶠ_ {A = T3 C₂ C₃ C₂₃} (z₂ , z₃ , z₂₃) (g₂ , g₃ , g₂₃)
       → IsOs h0 → IsOs h2 → IsOs h3
       → _≡ᶠ_ {A = Low} (glued x₁₂ y₁₃ z₂₃ h0 h2 h3) (g₂ , g₃ , g₂₃ , g₁ , g₁₂ , g₁₃)
  glue {g₂ = g₂} {g₃} {g₂₃} {g₁} {g₁₂} {g₁₃} reflᶠ reflᶠ reflᶠ i0 i2 i3 =
      go (isos-uniq i0 isos-refl) (isos-uniq i2 isos-refl) (isos-uniq i3 isos-refl)
    where
      go : {h0 : g₁ ≡ g₁} {h2 : g₂ ≡ g₂} {h3 : g₃ ≡ g₃} → h0 ≡ᶠ refl → h2 ≡ᶠ refl → h3 ≡ᶠ refl
         → _≡ᶠ_ {A = Low} (glued g₁₂ g₁₃ g₂₃ h0 h2 h3) (g₂ , g₃ , g₂₃ , g₁ , g₁₂ , g₁₃)
      go reflᶠ reflᶠ reflᶠ = reflᶠ
