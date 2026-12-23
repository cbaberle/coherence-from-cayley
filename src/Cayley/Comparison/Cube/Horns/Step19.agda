{-# OPTIONS --without-K #-}

------------------------------------------------------------------------
-- The given end Ξ passes to the level below at a state, given its step at
-- the projected triangles and the state's own step, for arbitrary data.
--
--   pfst        the shape of the statement (Chain1.Step03.pΞT₁), from an
--               equation of paths in B;
--   At.pΞ       T is the type of three given triangles over varying edges,
--               hw their wedge's horn, low their lower data, H = Ξ.  From
--                 S    the cube's step at t₀ (the projected triangles),
--                 P    the triangles' step t₀ ≡ t₁ (the state's),
--                 qf   qg is the horn's projection, along the wedge step,
--                      then along P,
--                 lp   the state's lower-data path is low along P, reversed,
--               the statement for Ξ at t₁ followed by the state's path.
------------------------------------------------------------------------

module Cayley.Comparison.Cube.Horns.Step19 where

open import Cayley.Foundations.Prelude
import Cayley.Comparison.Cube.Horns.Step14 as GL4

module At (B : Set) (BA : B → Set) (B⁺ : Set) (sp : B⁺ → Σ B BA)
          (Hc Hc⁺ : Set) (pH : Hc⁺ → Hc) (L : Hc → B) (L⁺ : Hc⁺ → B⁺)
          (Lπ : (h̃ : Hc⁺) → fst (sp (L⁺ h̃)) ≡ L (pH h̃)) where

  open GL4.Lift B BA B⁺ sp Hc Hc⁺ pH L L⁺ Lπ using (mL)

  pfst : (h⁺ : Hc⁺) {h : Hc} (qg : pH h⁺ ≡ h) {x : B⁺} (Ξ⁺ : L⁺ h⁺ ≡ x) {wv : Σ B BA} (n : sp x ≡ wv) (Ξs : L h ≡ fst wv)
       → ap (λ u → fst (sp u)) Ξ⁺ ∙ ap fst n ≡ (Lπ h⁺ ∙ ap L qg) ∙ Ξs
       → ap fst (sym (mL h⁺ qg) ∙ ap sp Ξ⁺ ∙ n) ≡ Ξs
  pfst h⁺ qg refl refl Ξs = go (Lπ h⁺ ∙ ap L qg) Ξs
    where
      go : {u : Σ B BA} {b : B} (p : fst u ≡ b) (r : b ≡ fst u) → refl ≡ p ∙ r
         → ap fst (sym (Σ-path {B = BA} {u = u} {v = b , tr BA p (snd u)} p refl) ∙ refl) ≡ r
      go refl r s = s

  module Tri {T : Set} (hw : T → Hc) (low : T → B) (H : (t : T) → L (hw t) ≡ low t) where

    pΞ : (h⁺ : Hc⁺) {t₀ t₁ : T} (q₀ : pH h⁺ ≡ hw t₀) (qg : pH h⁺ ≡ hw t₁)
         {x : B⁺} (Ξ⁺ : L⁺ h⁺ ≡ x) {v : BA (low t₀)} (n : sp x ≡ (low t₀ , v)) {ℓw : low t₁ ≡ low t₀}
         (S : ap (λ u → fst (sp u)) Ξ⁺ ∙ ap fst n ≡ (Lπ h⁺ ∙ ap L q₀) ∙ H t₀)
         (P : t₀ ≡ t₁) (qf : qg ≡ q₀ ∙ ap hw P) (lp : ℓw ≡ sym (ap low P))
       → ap fst (sym (mL h⁺ qg) ∙ ap sp Ξ⁺ ∙ n) ≡ H t₁ ∙ ℓw
    pΞ h⁺ {t₀} q₀ _ Ξ⁺ n S refl refl refl =
      pfst h⁺ (q₀ ∙ refl) Ξ⁺ n (H t₀ ∙ refl)
           (S ∙ ap (λ q → (Lπ h⁺ ∙ ap L q) ∙ H t₀) (sym (∙-unitʳ q₀)) ∙ ap ((Lπ h⁺ ∙ ap L (q₀ ∙ refl)) ∙_) (sym (∙-unitʳ (H t₀))))
