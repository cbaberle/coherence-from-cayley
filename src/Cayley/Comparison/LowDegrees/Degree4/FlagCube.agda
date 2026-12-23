{-# OPTIONS --without-K #-}

------------------------------------------------------------------------
-- The cube at a flag of degree 4, as a type (CubeT) built from five given
-- squares and one naturality square.
--
-- The five squares have the form of LowDegrees.TruncatedData1.Sq at a strict
-- flag.
--
-- Both sides of the comparison in degree 4 build their cubes with CubeT: the
-- Cayley side from hexagons, transported along the associativity paths of
-- thinnings (Degree4.PlainCube.RHSA, Degree4.TransportedCones), the matching
-- side from the squares of a cone (Degree4.FlagCubes).  At a closed flag the
-- two agree by their arguments (Degree4.TransportedConesAgree), because
-- CubeT is opaque.  The cube is Degree4.CubeLemma's, whose squares are the
-- five given ones turned to its conventions (sym, and _∙_ to _∙'_ where
-- needed).
------------------------------------------------------------------------

module Cayley.Comparison.LowDegrees.Degree4.FlagCube where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.LowDegrees.Degree4.CubeLemma using (_∙'_ ; module Faces)

∙≡∙' : {A : Set ℓ} {x y z : A} (p : x ≡ y) (q : y ≡ z) → p ∙ q ≡ p ∙' q
∙≡∙' p refl = ∙-unitʳ p

-- Opaque, so that two cubes are compared by their arguments.
abstract
  CubeT : {B C D : Set} (g : B → C) (h : C → D) (j : B → D) (θ : (β : B) → j β ≡ h (g β))
          {b b' : B} {c c' : C} {d d' : D}
          (p : c ≡ g b) (q : d ≡ h c) (r : d ≡ j b) (p' : c' ≡ g b') (q' : d' ≡ h c') (r' : d' ≡ j b')
          (u : b ≡ b') (v : c ≡ c') (w : d ≡ d')
        → r ∙ θ b ≡ q ∙ ap h p → r' ∙ θ b' ≡ q' ∙ ap h p'
        → v ∙ p' ≡ p ∙ ap g u → w ∙ q' ≡ q ∙ ap h v → w ∙ r' ≡ r ∙ ap j u → Set
  CubeT g h j θ p q r p' q' r' u v w ΘS ΘS' ΘP ΘQ ΘR =
    Faces.Cube g h j θ p q r p' q' r' u v w (sym ΘS) (sym ΘS')
      (sym (∙≡∙' p (ap g u)) ∙ sym ΘP) (sym (∙≡∙' q (ap h v)) ∙ sym ΘQ) (sym (∙≡∙' r (ap j u)) ∙ sym ΘR)

  CubeT-β : {B C D : Set} (g : B → C) (h : C → D) (j : B → D) (θ : (β : B) → j β ≡ h (g β))
            {b b' : B} {c c' : C} {d d' : D}
            (p : c ≡ g b) (q : d ≡ h c) (r : d ≡ j b) (p' : c' ≡ g b') (q' : d' ≡ h c') (r' : d' ≡ j b')
            (u : b ≡ b') (v : c ≡ c') (w : d ≡ d')
            (ΘS : r ∙ θ b ≡ q ∙ ap h p) (ΘS' : r' ∙ θ b' ≡ q' ∙ ap h p')
            (ΘP : v ∙ p' ≡ p ∙ ap g u) (ΘQ : w ∙ q' ≡ q ∙ ap h v) (ΘR : w ∙ r' ≡ r ∙ ap j u)
          → CubeT g h j θ p q r p' q' r' u v w ΘS ΘS' ΘP ΘQ ΘR
          ≡ Faces.Cube g h j θ p q r p' q' r' u v w (sym ΘS) (sym ΘS')
              (sym (∙≡∙' p (ap g u)) ∙ sym ΘP) (sym (∙≡∙' q (ap h v)) ∙ sym ΘQ) (sym (∙≡∙' r (ap j u)) ∙ sym ΘR)
  CubeT-β g h j θ p q r p' q' r' u v w ΘS ΘS' ΘP ΘQ ΘR = refl
