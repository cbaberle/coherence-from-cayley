{-# OPTIONS --without-K #-}

------------------------------------------------------------------------
-- A face of a cone contracts to the dependent family at its restricted
-- boundary, if the data through it form a layered relation with free faces.
--
-- This is the comparison at one face, in every degree: first reparametrise
-- along the comparison of the lower data (Degree4.FaceContraction.reparam),
-- then contract the layers (DependentSide.Layers).  In degrees 3 and 4 it is
-- Degree3.FaceLemmas.triLemma and Degree4.Tetrahedron.tetLemma.
--
-- A face of dimension M of the top simplex carries a label t, a point of
-- X_M.  By the comparison one degree down, X_M is the total space of a
-- family Q over the dependent boundary B, and the cone of t (the lower
-- data at the words rooted at the face, read at t) is e (fst t), for an
-- equivalence e : B ≃ Pt n T onto the layered cones.  If the data at the
-- chains through the face is a layered relation Rel n T K ℓ at that cone
-- (the free-face form), with the free-face property at every layer, then
--
--   face   : Σ (t : Σ B Q). Rel n T K (e (fst t))  ≃  Q (e⁻¹ (centre))
--   faceAt : the same at an explicit cone c₀ with an element of
--            Rel n T K c₀ (a reflexivity element), ≃ Q (e⁻¹ c₀).
--
-- Assembly.Interface applies faceAt at every new face.  There the data
-- through the face at a label t are not literally a relation at the cone of
-- t, but equivalent to one (dE); and the explicit centre is what identifies
-- the result with the dependent restriction.
--
-- On the Cayley side dE is Assembly.LayeredRelationInstance.dEx.  It is not
-- a formality: the label of a face is a value F θ₁ x of the top face map,
-- which the relational model reads as a function of the top simplex x, and
-- (R2) is what replaces that function by its value.
------------------------------------------------------------------------

module Cayley.Comparison.Assembly.FaceStep where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.LowDegrees.Degree4.FaceContraction using (reparam ; contrΣ×)
open import Cayley.Comparison.DependentSide.Layers

------------------------------------------------------------------------
-- One face.

face : (n : ℕ) (T : Tel n) {B : Set} (e : B ≃ Pt n T) (Q : B → Set) (K : RelT n T) (h : FFL n T K)
     → Σ (Σ B Q) (λ t → Rel n T K (fst e (fst t))) ≃ Q (inv e (fst (fst (layers n T K h))))
face n T e Q K h = reparam e Q (Rel n T K) ● contrΣ× {Q = λ c → Q (inv e c)} {R = Rel n T K} (layers n T K h)

-- The transport at faceAt's last step, at top level so that consumers
-- can name it (Relations.Step05 reads faceAt through its β-rule).
faceAtTrE : {A : Set} (P : A → Set) {x y : A} → x ≡ y → P x ≃ P y
faceAtTrE P refl = ≃-refl

-- At an explicit centre.
faceAt : (n : ℕ) (T : Tel n) {B : Set} (e : B ≃ Pt n T) (Q : B → Set) (K : RelT n T) (h : FFL n T K)
         (c₀ : Pt n T) (r₀ : Rel n T K c₀)
       → Σ (Σ B Q) (λ t → Rel n T K (fst e (fst t))) ≃ Q (inv e c₀)
faceAt n T e Q K h c₀ r₀ =
    face n T e Q K h
  ● faceAtTrE (λ c → Q (inv e c)) (ap fst (isContr→isProp (layers n T K h) (fst (layers n T K h)) (c₀ , r₀)))
