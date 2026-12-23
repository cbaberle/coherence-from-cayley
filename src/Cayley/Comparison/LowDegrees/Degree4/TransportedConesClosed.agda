{-# OPTIONS --without-K #-}

------------------------------------------------------------------------
-- A check at one closed flag: the transports in the cube of
-- Degree4.TransportedCones compute away, which leaves the cube of the plain
-- data.
--
-- The flag is
--   [4] → [3] → [2] → [1] → [0]
-- given by closed thinnings.  There the associativity paths of thinnings and
-- the pentagonator πHm are refl, and the cube is CubeT (Degree4.FlagCube) of
-- the cone's and the lower data's own data.
------------------------------------------------------------------------

module Cayley.Comparison.LowDegrees.Degree4.TransportedConesClosed where

open import Cayley.Foundations.Prelude
open import Cayley.Instances.SemiSimplicialTypes using (z<s ; s<s ; fzero ; fsuc)
open import Cayley.Comparison.DependentSide.Thinnings
open import Cayley.Comparison.CayleySide.TruncatedData
open import Cayley.Comparison.LowDegrees.TruncatedData1
open import Cayley.Comparison.LowDegrees.Degree4.FlagCube using (CubeT)
open import Cayley.Comparison.LowDegrees.Degree4.TransportedCones

k₁ : Up 3 b3
k₁ = skip (keep (keep (keep (keep done)))) , s<s (s<s (s<s z<s))

h₁ : Hm 3 b3 b2
h₁ = keep (skip (keep (keep done))) , s<s (s<s z<s)

f₁ : Hm 3 b2 b1
f₁ = keep (keep (skip done)) , s<s z<s

g₁ : Hm 3 b1 b0
g₁ = keep (skip done) , z<s

module _ (Xl : Fam 3) (G : ThForm 3 Xl) (Ψ : Fn 3 G) (Θ : Sq 3 G Ψ) (c : Cone1 Xl G Ψ) where

  private
    C = fst c
    Λ = fst (snd c)
    Θc = snd (snd c)
    k = k₁ ; h = h₁ ; f = f₁ ; g = g₁
    gf = cmpH {3} {b2} {b1} {b0} g f
    fh = cmpH {3} {b3} {b2} {b1} f h
    hk = cmpH {4} {fzero} {fsuc b3} {fsuc b2} h k
    y₁ = cmpH {3} {b3} {b2} {b0} gf h
    t₁ = cmpH {4} {fzero} {fsuc b3} {fsuc b1} fh k
    a' = C b3 k

  plain : CubeCaseL (Xl , G , Ψ , Θ) c k₁ h₁ f₁ g₁
        ≡ CubeT (G b2 b1 f) (G b1 b0 g) (G b2 b0 gf) (Ψ b2 b1 b0 g f)
                 (Λ b2 b1 f hk) (Λ b1 b0 g t₁) (Λ b2 b0 gf hk)
                 (Ψ b3 b2 b1 f h a') (Ψ b3 b1 b0 g fh a') (Ψ b3 b2 b0 gf h a')
                 (Λ b3 b2 h k) (Λ b3 b1 fh k) (Λ b3 b0 y₁ k)
                 (Θc b2 b1 b0 g f hk) (Θ b2 b1 b0 b3 g f h a')
                 (Θc b3 b2 b1 f h k) (Θc b3 b1 b0 g fh k) (Θc b3 b2 b0 gf h k)
  plain = refl
