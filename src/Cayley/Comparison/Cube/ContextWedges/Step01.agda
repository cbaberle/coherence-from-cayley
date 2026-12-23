{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- Restricting the model to a face moves each label of an edge by a coercion,
-- also when the context is extended by one type.
--
-- Two faces of a chain read their shared edge through two different
-- comparisons (FaceRestriction, F′), which do not compute at a variable
-- level.  Since both only coerce labels, uniqueness of outer equality
-- identifies the two readings.  This is the reason why the edge agreements
-- hold.
--
-- At any face τ, context comparison ι, types A′, A and conversion eA, at an
-- edge θ:
--
--   labV0, labV1, labE   the three labels of a K = 3 skeleton at an edge
--                        (its two vertex labels and its edge label);
--   cvV0 … cvE           Cv's action moves them by cvL (a coercion);
--   coeV0₂ … coeE₂, coeV0₁, coeV1₁
--                        so does a coercion of the whole skeleton along
--                        a path of its base;
--   φV0 … φE             rx's φ (φL, after the coercion φ₁);
--   ρV0 … ρE             ρD₃ (hY, at the vertex and the edge level);
--   Lab3                 the three labels of two edge skeletons, each a
--                        coercion of the other's;
--   hV0 … hE, hAll       x▷ = ι▷ ∘ upm ι ∘ χm eA (FaceRestriction.Step83's
--                        context-extension clause), over any outer path
--                        from χm's image to (x , cvS eA x a) (χS): each
--                        label of the new component of x▷'s image is a
--                        coercion of the corresponding label of a.
------------------------------------------------------------------------

module Cayley.Comparison.Cube.ContextWedges.Step01 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; _≡ᶠ_ ; reflᶠ ; apᶠ ; coeᶠ ; Thᵉ ; done ; keep ; skip ; _⊙ᵉ_)
open import Cayley.Comparison.Model.OuterSigma using (fstᵉ ; sndᵉ)
open import Cayley.Comparison.Model.Contexts using (CTw ; DTw ; CS ; DSk ; module LvlR)
open import Cayley.Comparison.Model.Terms using (ext)
open import Cayley.Comparison.Model.Reindexing using (CoeOf ; c-co ; c-∘ ; c-trG ; CMap ; cmS ; rx ; φ ; LvlM)
open import Cayley.Comparison.Model.MapComposition using (upm)
open import Cayley.Comparison.Model.Conversions.Base using (Cv ; cvS ; cvS-nat ; module CvStep)
open import Cayley.Comparison.Model.FaceRestriction.Restriction using (module Restr)
open import Cayley.Comparison.Model.FaceRestriction.Step03 using (N1 ; N2 ; N3 ; module RI)
open import Cayley.Comparison.Model.FaceRestriction.Step11 using (module IX)

------------------------------------------------------------------------
-- The labels of a K = 3 skeleton at an edge.

module _ {d : ℕᵉ} (Γ : CTw N3 d) (A : DTw N3 Γ) (σ : Thᵉ N2 (suc d)) (s : CS N3 Γ σ) where

  labV0 : (r : DSk N3 Γ A σ s) → _
  labV0 r = fst (snd (fst (fst r)))

  labV1 : (r : DSk N3 Γ A σ s) → _
  labV1 r = fst (snd (snd (fst (fst r))))

  labE : (r : DSk N3 Γ A σ s) → _
  labE r = fst (fst (snd (fst r)))

-- The three labels of two edge skeletons, related by coercions.
record Lab3 {d d' : ℕᵉ} (Γ : CTw N3 d) (A : DTw N3 Γ) (σ : Thᵉ N2 (suc d)) (s : CS N3 Γ σ) (r : DSk N3 Γ A σ s)
            (Γ' : CTw N3 d') (A' : DTw N3 Γ') (σ' : Thᵉ N2 (suc d')) (s' : CS N3 Γ' σ') (r' : DSk N3 Γ' A' σ' s') : SSet₁ where
  constructor lab3
  field
    lV0 : CoeOf (labV0 Γ A σ s r) (labV0 Γ' A' σ' s' r')
    lV1 : CoeOf (labV1 Γ A σ s r) (labV1 Γ' A' σ' s' r')
    lE  : CoeOf (labE Γ A σ s r) (labE Γ' A' σ' s' r')
open Lab3 public

------------------------------------------------------------------------
-- Cv's action.

module _ {d : ℕᵉ} {Γ : CTw N3 d} {A B : DTw N3 Γ} (e : Cv N3 Γ A B) {σ : Thᵉ N2 (suc d)} (s : CS N3 Γ σ) where

  cvV0 : (r : DSk N3 Γ A σ s) → CoeOf (labV0 Γ B σ s (cvS N3 {Γ = Γ} {A} {B} e σ s r)) (labV0 Γ A σ s r)
  cvV0 r = CvStep.cvL-c zero (Cv zero) (cvS zero) (cvS-nat zero) {Γ = fstᵉ (fstᵉ Γ)} (fstᵉ (fstᵉ A)) (fstᵉ (fstᵉ B))
              (fstᵉ (fstᵉ (fstᵉ e))) (sndᵉ (fstᵉ (fstᵉ e))) σ (LvlR.dec (sndᵉ (fstᵉ Γ)) σ (LvlR.dec (sndᵉ Γ) σ s))
              (fst (fst (fst r))) (keep (skip done)) (labV0 Γ A σ s r)

  cvV1 : (r : DSk N3 Γ A σ s) → CoeOf (labV1 Γ B σ s (cvS N3 {Γ = Γ} {A} {B} e σ s r)) (labV1 Γ A σ s r)
  cvV1 r = CvStep.cvL-c zero (Cv zero) (cvS zero) (cvS-nat zero) {Γ = fstᵉ (fstᵉ Γ)} (fstᵉ (fstᵉ A)) (fstᵉ (fstᵉ B))
              (fstᵉ (fstᵉ (fstᵉ e))) (sndᵉ (fstᵉ (fstᵉ e))) σ (LvlR.dec (sndᵉ (fstᵉ Γ)) σ (LvlR.dec (sndᵉ Γ) σ s))
              (fst (fst (fst r))) (skip (keep done)) (labV1 Γ A σ s r)

  cvE : (r : DSk N3 Γ A σ s) → CoeOf (labE Γ B σ s (cvS N3 {Γ = Γ} {A} {B} e σ s r)) (labE Γ A σ s r)
  cvE r = CvStep.cvL-c (suc zero) (Cv (suc zero)) (cvS (suc zero)) (cvS-nat (suc zero)) {Γ = fstᵉ Γ} (fstᵉ A) (fstᵉ B)
             (fstᵉ (fstᵉ e)) (sndᵉ (fstᵉ e)) σ (LvlR.dec (sndᵉ Γ) σ s)
             (fst (fst r)) (keep (keep done)) (labE Γ A σ s r)

------------------------------------------------------------------------
-- A coercion of a lower skeleton along a path of its base.

module _ {d : ℕᵉ} {σ : Thᵉ N2 (suc d)} where

  coeV0₂ : (Γ : CTw N2 d) (A : DTw N2 Γ) {c c' : CS N2 Γ σ} (P : c ≡ᶠ c') (q : DSk N2 Γ A σ c)
         → CoeOf (fst (snd (fst (coeᶠ (apᶠ (DSk N2 Γ A σ) P) q)))) (fst (snd (fst q)))
  coeV0₂ Γ A reflᶠ q = c-co reflᶠ _

  coeV1₂ : (Γ : CTw N2 d) (A : DTw N2 Γ) {c c' : CS N2 Γ σ} (P : c ≡ᶠ c') (q : DSk N2 Γ A σ c)
         → CoeOf (fst (snd (snd (fst (coeᶠ (apᶠ (DSk N2 Γ A σ) P) q))))) (fst (snd (snd (fst q))))
  coeV1₂ Γ A reflᶠ q = c-co reflᶠ _

  coeE₂ : (Γ : CTw N2 d) (A : DTw N2 Γ) {c c' : CS N2 Γ σ} (P : c ≡ᶠ c') (q : DSk N2 Γ A σ c)
        → CoeOf (fst (fst (snd (coeᶠ (apᶠ (DSk N2 Γ A σ) P) q)))) (fst (fst (snd q)))
  coeE₂ Γ A reflᶠ q = c-co reflᶠ _

  coeV0₁ : (Γ : CTw N1 d) (A : DTw N1 Γ) {c c' : CS N1 Γ σ} (P : c ≡ᶠ c') (q : DSk N1 Γ A σ c)
         → CoeOf (fst (snd (coeᶠ (apᶠ (DSk N1 Γ A σ) P) q))) (fst (snd q))
  coeV0₁ Γ A reflᶠ q = c-co reflᶠ _

  coeV1₁ : (Γ : CTw N1 d) (A : DTw N1 Γ) {c c' : CS N1 Γ σ} (P : c ≡ᶠ c') (q : DSk N1 Γ A σ c)
         → CoeOf (fst (snd (snd (coeᶠ (apᶠ (DSk N1 Γ A σ) P) q)))) (fst (snd (snd q)))
  coeV1₁ Γ A reflᶠ q = c-co reflᶠ _

------------------------------------------------------------------------
-- rx's φ.

module _ {d : ℕᵉ} {Δ Γ : CTw N3 d} (f : CMap N3 Δ Γ) (A : DTw N3 Γ) {σ : Thᵉ N2 (suc d)} (s : CS N3 Δ σ) where

  φE : (r : DSk N3 Δ (rx N3 f A) σ s) → CoeOf (labE Γ A σ (cmS N3 {Δ = Δ} {Γ} f σ s) (φ N3 {Δ = Δ} {Γ} f A σ s r)) (labE Δ (rx N3 f A) σ s r)
  φE r = c-∘ (coeE₂ (fstᵉ Γ) (fstᵉ A) _ _) (c-trG _ _ _ _ _ _)

  φV0 : (r : DSk N3 Δ (rx N3 f A) σ s) → CoeOf (labV0 Γ A σ (cmS N3 {Δ = Δ} {Γ} f σ s) (φ N3 {Δ = Δ} {Γ} f A σ s r)) (labV0 Δ (rx N3 f A) σ s r)
  φV0 r = c-∘ (coeV0₂ (fstᵉ Γ) (fstᵉ A) _ _) (c-∘ (coeV0₁ (fstᵉ (fstᵉ Γ)) (fstᵉ (fstᵉ A)) _ _) (c-trG _ _ _ _ _ _))

  φV1 : (r : DSk N3 Δ (rx N3 f A) σ s) → CoeOf (labV1 Γ A σ (cmS N3 {Δ = Δ} {Γ} f σ s) (φ N3 {Δ = Δ} {Γ} f A σ s r)) (labV1 Δ (rx N3 f A) σ s r)
  φV1 r = c-∘ (coeV1₂ (fstᵉ Γ) (fstᵉ A) _ _) (c-∘ (coeV1₁ (fstᵉ (fstᵉ Γ)) (fstᵉ (fstᵉ A)) _ _) (c-trG _ _ _ _ _ _))

------------------------------------------------------------------------
-- Along a face τ: ρD₃, and x▷.

module AtFace {d d' : ℕᵉ} (τ : Thᵉ (suc d') (suc d)) where
  open Restr τ using (Rτ₃ ; RτD₃ ; module D1)
  open RI τ using (module N2 ; module D3)
  open IX τ using (ι▷)

  module _ (Γ : CTw N3 d) (A : DTw N3 Γ) {θ : Thᵉ N2 (suc d')} (s : CS N3 (Rτ₃ Γ) θ) where

    ρE : (r : DSk N3 (Rτ₃ Γ) (RτD₃ Γ A) θ s) → CoeOf (labE Γ A (τ ⊙ᵉ θ) s (D3.ρD₃ Γ A θ s r)) (labE (Rτ₃ Γ) (RτD₃ Γ A) θ s r)
    ρE r = N2.hY-c (fstᵉ Γ) (fstᵉ A) _ _ _ _ _

    ρV0 : (r : DSk N3 (Rτ₃ Γ) (RτD₃ Γ A) θ s) → CoeOf (labV0 Γ A (τ ⊙ᵉ θ) s (D3.ρD₃ Γ A θ s r)) (labV0 (Rτ₃ Γ) (RτD₃ Γ A) θ s r)
    ρV0 r = D1.hY-c (fstᵉ (fstᵉ Γ)) (fstᵉ (fstᵉ A)) _ _ _

    ρV1 : (r : DSk N3 (Rτ₃ Γ) (RτD₃ Γ A) θ s) → CoeOf (labV1 Γ A (τ ⊙ᵉ θ) s (D3.ρD₃ Γ A θ s r)) (labV1 (Rτ₃ Γ) (RτD₃ Γ A) θ s r)
    ρV1 r = D1.hY-c (fstᵉ (fstᵉ Γ)) (fstᵉ (fstᵉ A)) _ _ _

  module X {Γ' : CTw N3 d'} {Γ : CTw N3 d} (ι : CMap N3 Γ' (Rτ₃ Γ)) {A' : DTw N3 Γ'} {A : DTw N3 Γ}
           (eA : Cv N3 Γ' A' (rx N3 {Δ = Γ'} {Γ = Rτ₃ Γ} ι (RτD₃ Γ A))) where

    private
      RA = RτD₃ Γ A
      RX = rx N3 {Δ = Γ'} {Γ = Rτ₃ Γ} ι RA

    module _ {θ : Thᵉ N2 (suc d')} (x : CS N3 Γ' θ) (a : DSk N3 Γ' A' θ x) where

      private
        c₀ = cvS N3 {Γ = Γ'} {A'} {RX} eA θ x a

      -- the new component of x▷'s image, over any path from χm's image to (x , c₀)
      private
        out : (w : Σ (CS N3 Γ' θ) (DSk N3 Γ' RX θ)) → CS N3 (Rτ₃ (ext N3 Γ A)) θ
        out w = LvlM.mS (sndᵉ (ι▷ Γ A)) θ (LvlM.mS (sndᵉ (upm N3 {Δ = Γ'} {Γ = Rτ₃ Γ} ι RA)) θ w)

      hE : (w : Σ (CS N3 Γ' θ) (DSk N3 Γ' RX θ)) → w ≡ᶠ (x , c₀)
         → CoeOf (labE Γ A (τ ⊙ᵉ θ) (fst (out w)) (snd (out w))) (labE Γ' A' θ x a)
      hE .(x , c₀) reflᶠ =
        c-∘ (ρE Γ A (cmS N3 {Δ = Γ'} {Γ = Rτ₃ Γ} ι θ x) (φ N3 {Δ = Γ'} {Γ = Rτ₃ Γ} ι RA θ x c₀)) (c-∘ (φE {Δ = Γ'} {Γ = Rτ₃ Γ} ι RA x c₀) (cvE {Γ = Γ'} {A = A'} {B = RX} eA x a))

      hV0 : (w : Σ (CS N3 Γ' θ) (DSk N3 Γ' RX θ)) → w ≡ᶠ (x , c₀)
          → CoeOf (labV0 Γ A (τ ⊙ᵉ θ) (fst (out w)) (snd (out w))) (labV0 Γ' A' θ x a)
      hV0 .(x , c₀) reflᶠ =
        c-∘ (ρV0 Γ A (cmS N3 {Δ = Γ'} {Γ = Rτ₃ Γ} ι θ x) (φ N3 {Δ = Γ'} {Γ = Rτ₃ Γ} ι RA θ x c₀)) (c-∘ (φV0 {Δ = Γ'} {Γ = Rτ₃ Γ} ι RA x c₀) (cvV0 {Γ = Γ'} {A = A'} {B = RX} eA x a))

      hV1 : (w : Σ (CS N3 Γ' θ) (DSk N3 Γ' RX θ)) → w ≡ᶠ (x , c₀)
          → CoeOf (labV1 Γ A (τ ⊙ᵉ θ) (fst (out w)) (snd (out w))) (labV1 Γ' A' θ x a)
      hV1 .(x , c₀) reflᶠ =
        c-∘ (ρV1 Γ A (cmS N3 {Δ = Γ'} {Γ = Rτ₃ Γ} ι θ x) (φ N3 {Δ = Γ'} {Γ = Rτ₃ Γ} ι RA θ x c₀)) (c-∘ (φV1 {Δ = Γ'} {Γ = Rτ₃ Γ} ι RA x c₀) (cvV1 {Γ = Γ'} {A = A'} {B = RX} eA x a))

      hAll : (w : Σ (CS N3 Γ' θ) (DSk N3 Γ' RX θ)) → w ≡ᶠ (x , c₀)
           → Lab3 Γ A (τ ⊙ᵉ θ) (fst (out w)) (snd (out w)) Γ' A' θ x a
      hAll w P = lab3 (hV0 w P) (hV1 w P) (hE w P)
