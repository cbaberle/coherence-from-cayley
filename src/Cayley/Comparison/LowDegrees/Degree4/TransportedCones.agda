{-# OPTIONS --without-K #-}

------------------------------------------------------------------------
-- Cones over the boundary of a 4-simplex with a cube at every flag, for the
-- data transported along the associativity paths of thinnings.
--
-- Over level-1 data L of degree 3 (LowDegrees.TruncatedData1.Data1 3), a
-- point of the new top simplex is a level-1 cone
-- (LowDegrees.TruncatedData1.Cone1Of L: maps, laws and squares) with a cube
-- at each flag
--   [4] →k [3] →h [2] →f [1] →g [0]
-- of thinnings (CubeCaseL).  Composition of thinnings is associative only up
-- to the paths assocH, so the cube is CubeT (Degree4.FlagCube) of the cone's
-- and L's data transported at the point along these paths and the
-- pentagonator πHm (Degree4.PointwiseTransport's φT', hTp, …), as
-- Degree4.StrictCubeAnySource does at the level of functions; at a closed
-- flag the paths compute to refl and the cube is the plain one.  The five
-- squares are the four cone squares through the top vertex and L's square at
-- the image a' of the point.
--
--   ConeT L = Σ (Cone1Of L) (CubesAt L)
--
-- Also: restriction of level-1 data of degree 4 to degree 3 and to the cone
-- at a top point (inverse to LowDegrees.TruncatedData1.tower1 judgmentally),
-- the cube family CubesD on Data1 4, and flagsE, which reduces a product
-- over all flags of Ob 4 to the product over thinnings between the closed
-- objects (the other object tuples have no flags).
------------------------------------------------------------------------

module Cayley.Comparison.LowDegrees.Degree4.TransportedCones where

open import Cayley.Foundations.Prelude
open import Cayley.Instances.SemiSimplicialTypes using (s<s ; fzero ; fsuc)
open import Cayley.Comparison.CayleySide.TruncatedData
open import Cayley.Comparison.LowDegrees.TruncatedData1
open import Cayley.Comparison.LowDegrees.Degree4.FlagCube using (CubeT)
open import Cayley.Comparison.LowDegrees.Degree4.PointwiseTransport using (φT' ; pT' ; πT' ; hTp ; hT2p ; hT3p ; hT5p)
open import Cayley.Comparison.LowDegrees.Degree4.ThinningPentagonator using (πHm)

-- The objects, in degrees 3 (the lower data) and 4.
b3 b2 b1 b0 : Ob 3
b3 = fzero
b2 = fsuc fzero
b1 = fsuc (fsuc fzero)
b0 = fsuc (fsuc (fsuc fzero))

a4 a3 a2 a1 a0 : Ob 4
a4 = fzero
a3 = fsuc b3
a2 = fsuc b2
a1 = fsuc b1
a0 = fsuc b0

------------------------------------------------------------------------
-- The cube at a flag.

CubeCaseL : (L : Data1 3) → Cone1Of L
          → (k : Up 3 b3) (h : Hm 3 b3 b2) (f : Hm 3 b2 b1) (g : Hm 3 b1 b0) → Set
CubeCaseL (Xl , G , Ψ , Θ) (C , Λ , Θc) k h f g =
  let gf = cmpH {3} {b2} {b1} {b0} g f
      fh = cmpH {3} {b3} {b2} {b1} f h
      hk = cmpH {4} {fzero} {fsuc b3} {fsuc b2} h k
      y₁ = cmpH {3} {b3} {b2} {b0} gf h
      t₁ = cmpH {4} {fzero} {fsuc b3} {fsuc b1} fh k
      mk = λ (u : Hm 3 b3 b0) → cmpH {4} {fzero} {fsuc b3} {fsuc b0} u k
      mg = λ (u : Up 3 b1) → cmpH {4} {fzero} {fsuc b1} {fsuc b0} g u
      A3 = assocH {4} {fsuc b3} {fsuc b2} {fsuc b1} {fsuc b0} g f h
      A5 = assocH {4} {fzero} {fsuc b3} {fsuc b2} {fsuc b1} f h k
      A1 = assocH {4} {fzero} {fsuc b3} {fsuc b2} {fsuc b0} gf h k
      A2 = assocH {4} {fzero} {fsuc b2} {fsuc b1} {fsuc b0} g f hk
      A4 = assocH {4} {fzero} {fsuc b3} {fsuc b1} {fsuc b0} g fh k
      π = πHm {4} {fzero} {fsuc b3} {fsuc b2} {fsuc b1} {fsuc b0} g f h k
      a' = C b3 k
      eX = C b0
      eZ = C b1
      eY = λ (u : Hm 3 b3 b0) → G b3 b0 u a'
  in CubeT (G b2 b1 f) (G b1 b0 g) (G b2 b0 gf) (Ψ b2 b1 b0 g f)
       (φT' eZ A5 (Λ b2 b1 f hk))
       (φT' eX (φT' mk A3 A4) (Λ b1 b0 g t₁))
       (φT' eX A1 (Λ b2 b0 gf hk))
       (Ψ b3 b2 b1 f h a')
       (φT' eY A3 (Ψ b3 b1 b0 g fh a'))
       (Ψ b3 b2 b0 gf h a')
       (Λ b3 b2 h k) (Λ b3 b1 fh k) (Λ b3 b0 y₁ k)
       (hT2p eX A1 (pT' mg A5 A2) (φT' mk A3 A4) (πT' mk mg A3 A5 A1 A2 A4 π)
             (Λ b2 b0 gf hk) (Ψ b2 b1 b0 g f (C b2 hk)) (Λ b1 b0 g t₁)
             (ap (G b1 b0 g) (φT' eZ A5 (Λ b2 b1 f hk)))
             (hT5p eX mg eZ (G b1 b0 g) (λ u → Λ b1 b0 g u) A5 A2
                   (Λ b2 b0 gf hk) (Ψ b2 b1 b0 g f (C b2 hk)) (Λ b2 b1 f hk)
                   (Θc b2 b1 b0 g f hk)))
       (hTp eY A3 (Ψ b3 b2 b0 gf h a') (Ψ b2 b1 b0 g f (G b3 b2 h a'))
            (Ψ b3 b1 b0 g fh a') (ap (G b1 b0 g) (Ψ b3 b2 b1 f h a'))
            (Θ b2 b1 b0 b3 g f h a'))
       (hTp eZ A5 (Λ b3 b1 fh k) (Ψ b3 b2 b1 f h a') (Λ b2 b1 f hk) (ap (G b2 b1 f) (Λ b3 b2 h k))
            (Θc b3 b2 b1 f h k))
       (hTp eX (φT' mk A3 A4) (Λ b3 b0 y₁ k) (φT' eY A3 (Ψ b3 b1 b0 g fh a'))
            (Λ b1 b0 g t₁) (ap (G b1 b0 g) (Λ b3 b1 fh k))
            (hT3p eX mk eY (λ u → Λ b3 b0 u k) A3 A4
                  (Ψ b3 b1 b0 g fh a') (Λ b1 b0 g t₁) (ap (G b1 b0 g) (Λ b3 b1 fh k))
                  (Θc b3 b1 b0 g fh k)))
       (hTp eX A1 (Λ b3 b0 y₁ k) (Ψ b3 b2 b0 gf h a') (Λ b2 b0 gf hk) (ap (G b2 b0 gf) (Λ b3 b2 h k))
            (Θc b3 b2 b0 gf h k))

CubesAt : (L : Data1 3) → Cone1Of L → Set
CubesAt L c = (k : Up 3 b3) (h : Hm 3 b3 b2) (f : Hm 3 b2 b1) (g : Hm 3 b1 b0) → CubeCaseL L c k h f g

ConeT : Data1 3 → Set
ConeT L = Σ (Cone1Of L) (CubesAt L)

------------------------------------------------------------------------
-- Restriction of level-1 data of degree 4.

restrictL : Data1 4 → Data1 3
restrictL (Xs , F , fn , sq) =
    snd Xs
  , (λ a b h → F (fsuc a) (fsuc b) h)
  , (λ a b c g f t → fn (fsuc a) (fsuc b) (fsuc c) g f t)
  , (λ a b d x g f h t → sq (fsuc a) (fsuc b) (fsuc d) (fsuc x) g f h t)

restrictCone : (D : Data1 4) → lookup (fst D) fzero → Cone1Of (restrictL D)
restrictCone (Xs , F , fn , sq) y =
    (λ b f → F fzero (fsuc b) f y)
  , (λ b b' g f → fn fzero (fsuc b) (fsuc b') g f y)
  , (λ a b d g f h → sq (fsuc a) (fsuc b) (fsuc d) fzero g f h y)

-- The cubes, on level-1 data of degree 4.
CubesD : Data1 4 → Set
CubesD D = (y : lookup (fst D) fzero) → CubesAt (restrictL D) (restrictCone D y)

------------------------------------------------------------------------
-- Products over flags of Ob 4: only the closed objects carry flags.

module _ (B : (a b d x : Ob 4) (g : Hm 4 b d) (f : Hm 4 a b) (h : Hm 4 x a) (z : Ob 4) (k : Hm 4 z x) → Set) where

  private
    AllFlags : Set
    AllFlags = (a b d x : Ob 4) (g : Hm 4 b d) (f : Hm 4 a b) (h : Hm 4 x a) (z : Ob 4) (k : Hm 4 z x)
             → B a b d x g f h z k

    Closed : Set
    Closed = (k : Up 3 b3) (h : Hm 3 b3 b2) (f : Hm 3 b2 b1) (g : Hm 3 b1 b0) → B a2 a1 a0 a3 g f h a4 k

    ext : Closed → AllFlags
    ext Φ _ _ _ fzero _ _ _ fzero (_ , (s<s (s<s (s<s (s<s ())))))
    ext Φ fzero _ _ (fsuc fzero) _ _ (_ , (s<s (s<s (s<s ())))) fzero _
    ext Φ (fsuc fzero) _ _ (fsuc fzero) _ _ (_ , (s<s (s<s (s<s ())))) fzero _
    ext Φ (fsuc (fsuc fzero)) fzero _ (fsuc fzero) _ (_ , (s<s (s<s ()))) _ fzero _
    ext Φ (fsuc (fsuc fzero)) (fsuc fzero) _ (fsuc fzero) _ (_ , (s<s (s<s ()))) _ fzero _
    ext Φ (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) _ (fsuc fzero) _ (_ , (s<s (s<s ()))) _ fzero _
    ext Φ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) fzero (fsuc fzero) (_ , (s<s ())) _ _ fzero _
    ext Φ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) (fsuc fzero) (fsuc fzero) (_ , (s<s ())) _ _ fzero _
    ext Φ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) (fsuc fzero) (_ , (s<s ())) _ _ fzero _
    ext Φ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) (fsuc fzero) (_ , (s<s ())) _ _ fzero _
    ext Φ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) g f h fzero k = Φ k h f g
    ext Φ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) _ (fsuc fzero) (_ , ()) _ _ fzero _
    ext Φ (fsuc (fsuc (fsuc fzero))) fzero _ (fsuc fzero) _ (_ , (s<s ())) _ fzero _
    ext Φ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) _ (fsuc fzero) _ (_ , (s<s ())) _ fzero _
    ext Φ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) _ (fsuc fzero) _ (_ , (s<s ())) _ fzero _
    ext Φ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) _ (fsuc fzero) _ (_ , (s<s ())) _ fzero _
    ext Φ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) _ (fsuc fzero) (_ , ()) _ _ fzero _
    ext Φ (fsuc (fsuc (fsuc (fsuc fzero)))) _ _ (fsuc fzero) _ (_ , ()) _ fzero _
    ext Φ fzero _ _ (fsuc (fsuc fzero)) _ _ (_ , (s<s (s<s ()))) fzero _
    ext Φ (fsuc fzero) _ _ (fsuc (fsuc fzero)) _ _ (_ , (s<s (s<s ()))) fzero _
    ext Φ (fsuc (fsuc fzero)) _ _ (fsuc (fsuc fzero)) _ _ (_ , (s<s (s<s ()))) fzero _
    ext Φ (fsuc (fsuc (fsuc fzero))) fzero _ (fsuc (fsuc fzero)) _ (_ , (s<s ())) _ fzero _
    ext Φ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) _ (fsuc (fsuc fzero)) _ (_ , (s<s ())) _ fzero _
    ext Φ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) _ (fsuc (fsuc fzero)) _ (_ , (s<s ())) _ fzero _
    ext Φ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) _ (fsuc (fsuc fzero)) _ (_ , (s<s ())) _ fzero _
    ext Φ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) _ (fsuc (fsuc fzero)) (_ , ()) _ _ fzero _
    ext Φ (fsuc (fsuc (fsuc (fsuc fzero)))) _ _ (fsuc (fsuc fzero)) _ (_ , ()) _ fzero _
    ext Φ fzero _ _ (fsuc (fsuc (fsuc fzero))) _ _ (_ , (s<s ())) fzero _
    ext Φ (fsuc fzero) _ _ (fsuc (fsuc (fsuc fzero))) _ _ (_ , (s<s ())) fzero _
    ext Φ (fsuc (fsuc fzero)) _ _ (fsuc (fsuc (fsuc fzero))) _ _ (_ , (s<s ())) fzero _
    ext Φ (fsuc (fsuc (fsuc fzero))) _ _ (fsuc (fsuc (fsuc fzero))) _ _ (_ , (s<s ())) fzero _
    ext Φ (fsuc (fsuc (fsuc (fsuc fzero)))) _ _ (fsuc (fsuc (fsuc fzero))) _ (_ , ()) _ fzero _
    ext Φ _ _ _ (fsuc (fsuc (fsuc (fsuc fzero)))) _ _ (_ , ()) fzero _
    ext Φ _ _ _ fzero _ _ _ (fsuc fzero) (_ , (s<s (s<s (s<s ()))))
    ext Φ _ _ _ (fsuc fzero) _ _ _ (fsuc fzero) (_ , (s<s (s<s (s<s ()))))
    ext Φ fzero _ _ (fsuc (fsuc fzero)) _ _ (_ , (s<s (s<s ()))) (fsuc fzero) _
    ext Φ (fsuc fzero) _ _ (fsuc (fsuc fzero)) _ _ (_ , (s<s (s<s ()))) (fsuc fzero) _
    ext Φ (fsuc (fsuc fzero)) _ _ (fsuc (fsuc fzero)) _ _ (_ , (s<s (s<s ()))) (fsuc fzero) _
    ext Φ (fsuc (fsuc (fsuc fzero))) fzero _ (fsuc (fsuc fzero)) _ (_ , (s<s ())) _ (fsuc fzero) _
    ext Φ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) _ (fsuc (fsuc fzero)) _ (_ , (s<s ())) _ (fsuc fzero) _
    ext Φ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) _ (fsuc (fsuc fzero)) _ (_ , (s<s ())) _ (fsuc fzero) _
    ext Φ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) _ (fsuc (fsuc fzero)) _ (_ , (s<s ())) _ (fsuc fzero) _
    ext Φ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) _ (fsuc (fsuc fzero)) (_ , ()) _ _ (fsuc fzero) _
    ext Φ (fsuc (fsuc (fsuc (fsuc fzero)))) _ _ (fsuc (fsuc fzero)) _ (_ , ()) _ (fsuc fzero) _
    ext Φ fzero _ _ (fsuc (fsuc (fsuc fzero))) _ _ (_ , (s<s ())) (fsuc fzero) _
    ext Φ (fsuc fzero) _ _ (fsuc (fsuc (fsuc fzero))) _ _ (_ , (s<s ())) (fsuc fzero) _
    ext Φ (fsuc (fsuc fzero)) _ _ (fsuc (fsuc (fsuc fzero))) _ _ (_ , (s<s ())) (fsuc fzero) _
    ext Φ (fsuc (fsuc (fsuc fzero))) _ _ (fsuc (fsuc (fsuc fzero))) _ _ (_ , (s<s ())) (fsuc fzero) _
    ext Φ (fsuc (fsuc (fsuc (fsuc fzero)))) _ _ (fsuc (fsuc (fsuc fzero))) _ (_ , ()) _ (fsuc fzero) _
    ext Φ _ _ _ (fsuc (fsuc (fsuc (fsuc fzero)))) _ _ (_ , ()) (fsuc fzero) _
    ext Φ _ _ _ fzero _ _ _ (fsuc (fsuc fzero)) (_ , (s<s (s<s ())))
    ext Φ _ _ _ (fsuc fzero) _ _ _ (fsuc (fsuc fzero)) (_ , (s<s (s<s ())))
    ext Φ _ _ _ (fsuc (fsuc fzero)) _ _ _ (fsuc (fsuc fzero)) (_ , (s<s (s<s ())))
    ext Φ fzero _ _ (fsuc (fsuc (fsuc fzero))) _ _ (_ , (s<s ())) (fsuc (fsuc fzero)) _
    ext Φ (fsuc fzero) _ _ (fsuc (fsuc (fsuc fzero))) _ _ (_ , (s<s ())) (fsuc (fsuc fzero)) _
    ext Φ (fsuc (fsuc fzero)) _ _ (fsuc (fsuc (fsuc fzero))) _ _ (_ , (s<s ())) (fsuc (fsuc fzero)) _
    ext Φ (fsuc (fsuc (fsuc fzero))) _ _ (fsuc (fsuc (fsuc fzero))) _ _ (_ , (s<s ())) (fsuc (fsuc fzero)) _
    ext Φ (fsuc (fsuc (fsuc (fsuc fzero)))) _ _ (fsuc (fsuc (fsuc fzero))) _ (_ , ()) _ (fsuc (fsuc fzero)) _
    ext Φ _ _ _ (fsuc (fsuc (fsuc (fsuc fzero)))) _ _ (_ , ()) (fsuc (fsuc fzero)) _
    ext Φ _ _ _ fzero _ _ _ (fsuc (fsuc (fsuc fzero))) (_ , (s<s ()))
    ext Φ _ _ _ (fsuc fzero) _ _ _ (fsuc (fsuc (fsuc fzero))) (_ , (s<s ()))
    ext Φ _ _ _ (fsuc (fsuc fzero)) _ _ _ (fsuc (fsuc (fsuc fzero))) (_ , (s<s ()))
    ext Φ _ _ _ (fsuc (fsuc (fsuc fzero))) _ _ _ (fsuc (fsuc (fsuc fzero))) (_ , (s<s ()))
    ext Φ _ _ _ (fsuc (fsuc (fsuc (fsuc fzero)))) _ _ (_ , ()) (fsuc (fsuc (fsuc fzero))) _
    ext Φ _ _ _ _ _ _ _ (fsuc (fsuc (fsuc (fsuc fzero)))) (_ , ())

    ext-η : (ψ : AllFlags) (a b d x : Ob 4) (g : Hm 4 b d) (f : Hm 4 a b) (h : Hm 4 x a) (z : Ob 4) (k : Hm 4 z x)
          → ext (λ k h f g → ψ a2 a1 a0 a3 g f h a4 k) a b d x g f h z k ≡ ψ a b d x g f h z k
    ext-η ψ _ _ _ fzero _ _ _ fzero (_ , (s<s (s<s (s<s (s<s ())))))
    ext-η ψ fzero _ _ (fsuc fzero) _ _ (_ , (s<s (s<s (s<s ())))) fzero _
    ext-η ψ (fsuc fzero) _ _ (fsuc fzero) _ _ (_ , (s<s (s<s (s<s ())))) fzero _
    ext-η ψ (fsuc (fsuc fzero)) fzero _ (fsuc fzero) _ (_ , (s<s (s<s ()))) _ fzero _
    ext-η ψ (fsuc (fsuc fzero)) (fsuc fzero) _ (fsuc fzero) _ (_ , (s<s (s<s ()))) _ fzero _
    ext-η ψ (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) _ (fsuc fzero) _ (_ , (s<s (s<s ()))) _ fzero _
    ext-η ψ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) fzero (fsuc fzero) (_ , (s<s ())) _ _ fzero _
    ext-η ψ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) (fsuc fzero) (fsuc fzero) (_ , (s<s ())) _ _ fzero _
    ext-η ψ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) (fsuc fzero) (_ , (s<s ())) _ _ fzero _
    ext-η ψ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) (fsuc fzero) (_ , (s<s ())) _ _ fzero _
    ext-η ψ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) g f h fzero k = refl
    ext-η ψ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) _ (fsuc fzero) (_ , ()) _ _ fzero _
    ext-η ψ (fsuc (fsuc (fsuc fzero))) fzero _ (fsuc fzero) _ (_ , (s<s ())) _ fzero _
    ext-η ψ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) _ (fsuc fzero) _ (_ , (s<s ())) _ fzero _
    ext-η ψ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) _ (fsuc fzero) _ (_ , (s<s ())) _ fzero _
    ext-η ψ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) _ (fsuc fzero) _ (_ , (s<s ())) _ fzero _
    ext-η ψ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) _ (fsuc fzero) (_ , ()) _ _ fzero _
    ext-η ψ (fsuc (fsuc (fsuc (fsuc fzero)))) _ _ (fsuc fzero) _ (_ , ()) _ fzero _
    ext-η ψ fzero _ _ (fsuc (fsuc fzero)) _ _ (_ , (s<s (s<s ()))) fzero _
    ext-η ψ (fsuc fzero) _ _ (fsuc (fsuc fzero)) _ _ (_ , (s<s (s<s ()))) fzero _
    ext-η ψ (fsuc (fsuc fzero)) _ _ (fsuc (fsuc fzero)) _ _ (_ , (s<s (s<s ()))) fzero _
    ext-η ψ (fsuc (fsuc (fsuc fzero))) fzero _ (fsuc (fsuc fzero)) _ (_ , (s<s ())) _ fzero _
    ext-η ψ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) _ (fsuc (fsuc fzero)) _ (_ , (s<s ())) _ fzero _
    ext-η ψ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) _ (fsuc (fsuc fzero)) _ (_ , (s<s ())) _ fzero _
    ext-η ψ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) _ (fsuc (fsuc fzero)) _ (_ , (s<s ())) _ fzero _
    ext-η ψ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) _ (fsuc (fsuc fzero)) (_ , ()) _ _ fzero _
    ext-η ψ (fsuc (fsuc (fsuc (fsuc fzero)))) _ _ (fsuc (fsuc fzero)) _ (_ , ()) _ fzero _
    ext-η ψ fzero _ _ (fsuc (fsuc (fsuc fzero))) _ _ (_ , (s<s ())) fzero _
    ext-η ψ (fsuc fzero) _ _ (fsuc (fsuc (fsuc fzero))) _ _ (_ , (s<s ())) fzero _
    ext-η ψ (fsuc (fsuc fzero)) _ _ (fsuc (fsuc (fsuc fzero))) _ _ (_ , (s<s ())) fzero _
    ext-η ψ (fsuc (fsuc (fsuc fzero))) _ _ (fsuc (fsuc (fsuc fzero))) _ _ (_ , (s<s ())) fzero _
    ext-η ψ (fsuc (fsuc (fsuc (fsuc fzero)))) _ _ (fsuc (fsuc (fsuc fzero))) _ (_ , ()) _ fzero _
    ext-η ψ _ _ _ (fsuc (fsuc (fsuc (fsuc fzero)))) _ _ (_ , ()) fzero _
    ext-η ψ _ _ _ fzero _ _ _ (fsuc fzero) (_ , (s<s (s<s (s<s ()))))
    ext-η ψ _ _ _ (fsuc fzero) _ _ _ (fsuc fzero) (_ , (s<s (s<s (s<s ()))))
    ext-η ψ fzero _ _ (fsuc (fsuc fzero)) _ _ (_ , (s<s (s<s ()))) (fsuc fzero) _
    ext-η ψ (fsuc fzero) _ _ (fsuc (fsuc fzero)) _ _ (_ , (s<s (s<s ()))) (fsuc fzero) _
    ext-η ψ (fsuc (fsuc fzero)) _ _ (fsuc (fsuc fzero)) _ _ (_ , (s<s (s<s ()))) (fsuc fzero) _
    ext-η ψ (fsuc (fsuc (fsuc fzero))) fzero _ (fsuc (fsuc fzero)) _ (_ , (s<s ())) _ (fsuc fzero) _
    ext-η ψ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) _ (fsuc (fsuc fzero)) _ (_ , (s<s ())) _ (fsuc fzero) _
    ext-η ψ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) _ (fsuc (fsuc fzero)) _ (_ , (s<s ())) _ (fsuc fzero) _
    ext-η ψ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) _ (fsuc (fsuc fzero)) _ (_ , (s<s ())) _ (fsuc fzero) _
    ext-η ψ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) _ (fsuc (fsuc fzero)) (_ , ()) _ _ (fsuc fzero) _
    ext-η ψ (fsuc (fsuc (fsuc (fsuc fzero)))) _ _ (fsuc (fsuc fzero)) _ (_ , ()) _ (fsuc fzero) _
    ext-η ψ fzero _ _ (fsuc (fsuc (fsuc fzero))) _ _ (_ , (s<s ())) (fsuc fzero) _
    ext-η ψ (fsuc fzero) _ _ (fsuc (fsuc (fsuc fzero))) _ _ (_ , (s<s ())) (fsuc fzero) _
    ext-η ψ (fsuc (fsuc fzero)) _ _ (fsuc (fsuc (fsuc fzero))) _ _ (_ , (s<s ())) (fsuc fzero) _
    ext-η ψ (fsuc (fsuc (fsuc fzero))) _ _ (fsuc (fsuc (fsuc fzero))) _ _ (_ , (s<s ())) (fsuc fzero) _
    ext-η ψ (fsuc (fsuc (fsuc (fsuc fzero)))) _ _ (fsuc (fsuc (fsuc fzero))) _ (_ , ()) _ (fsuc fzero) _
    ext-η ψ _ _ _ (fsuc (fsuc (fsuc (fsuc fzero)))) _ _ (_ , ()) (fsuc fzero) _
    ext-η ψ _ _ _ fzero _ _ _ (fsuc (fsuc fzero)) (_ , (s<s (s<s ())))
    ext-η ψ _ _ _ (fsuc fzero) _ _ _ (fsuc (fsuc fzero)) (_ , (s<s (s<s ())))
    ext-η ψ _ _ _ (fsuc (fsuc fzero)) _ _ _ (fsuc (fsuc fzero)) (_ , (s<s (s<s ())))
    ext-η ψ fzero _ _ (fsuc (fsuc (fsuc fzero))) _ _ (_ , (s<s ())) (fsuc (fsuc fzero)) _
    ext-η ψ (fsuc fzero) _ _ (fsuc (fsuc (fsuc fzero))) _ _ (_ , (s<s ())) (fsuc (fsuc fzero)) _
    ext-η ψ (fsuc (fsuc fzero)) _ _ (fsuc (fsuc (fsuc fzero))) _ _ (_ , (s<s ())) (fsuc (fsuc fzero)) _
    ext-η ψ (fsuc (fsuc (fsuc fzero))) _ _ (fsuc (fsuc (fsuc fzero))) _ _ (_ , (s<s ())) (fsuc (fsuc fzero)) _
    ext-η ψ (fsuc (fsuc (fsuc (fsuc fzero)))) _ _ (fsuc (fsuc (fsuc fzero))) _ (_ , ()) _ (fsuc (fsuc fzero)) _
    ext-η ψ _ _ _ (fsuc (fsuc (fsuc (fsuc fzero)))) _ _ (_ , ()) (fsuc (fsuc fzero)) _
    ext-η ψ _ _ _ fzero _ _ _ (fsuc (fsuc (fsuc fzero))) (_ , (s<s ()))
    ext-η ψ _ _ _ (fsuc fzero) _ _ _ (fsuc (fsuc (fsuc fzero))) (_ , (s<s ()))
    ext-η ψ _ _ _ (fsuc (fsuc fzero)) _ _ _ (fsuc (fsuc (fsuc fzero))) (_ , (s<s ()))
    ext-η ψ _ _ _ (fsuc (fsuc (fsuc fzero))) _ _ _ (fsuc (fsuc (fsuc fzero))) (_ , (s<s ()))
    ext-η ψ _ _ _ (fsuc (fsuc (fsuc (fsuc fzero)))) _ _ (_ , ()) (fsuc (fsuc (fsuc fzero))) _
    ext-η ψ _ _ _ _ _ _ _ (fsuc (fsuc (fsuc (fsuc fzero)))) (_ , ())

  flagsE : AllFlags ≃ Closed
  flagsE = (λ ψ k h f g → ψ a2 a1 a0 a3 g f h a4 k)
         , qinv→isEquiv ext
             (λ ψ → funext λ a → funext λ b → funext λ d → funext λ x → funext λ g → funext λ f →
                      funext λ h → funext λ z → funext λ k → ext-η ψ a b d x g f h z k)
             (λ Φ → refl)
