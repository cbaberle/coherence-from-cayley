{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- Restricting a closure to the third face {0,2,3} commutes with moving the
-- closure along the identification of a 3-face with the identity.
--
-- The two sides may use different proofs of that identification.  Chains 1
-- and 2 need this to compare the canonical closure with the third face that
-- their wedges determine (ContextWedges).
------------------------------------------------------------------------

module Cayley.Comparison.Cube.CoherenceState.Step02 where

open import Cayley.Foundations.Prelude
import Cayley.Comparison.DependentSide.Tower as D
open import Cayley.Comparison.Model.Letters.Base using (ₑ3)
open import Cayley.Correctness.Syntax.Base using (module Syntax)
open Syntax
open import Cayley.Comparison.Model.OuterSigma using (sndᵉ)
open import Cayley.Comparison.Model.Contexts using (CS ; module LvlR)
open import Cayley.Comparison.Model.FaceRestriction.Recursion using (N4)
open import Cayley.Comparison.DependentSide.Tower using (keep)
import Cayley.Comparison.Cube.Readings.Step19 as TS3
open import Cayley.Comparison.Model.Contexts using (CTw ; DTw ; res)
open import Cayley.Comparison.Model.OuterTransport using (trᵉ)
open import Cayley.Comparison.Cube.Setup.TriangleEdges using (e12)

-- the restriction to the face {0,2,3} commutes with the moves along
-- two paths σ ≡ id
module Gen (Γ : CTw N4 ₑ3) (A : DTw N4 Γ) where
  resTr : {σ : D.Thᵉ ₑ3 ₑ3} (p p′ : σ D.≡ᵉ TS3.I3) (z : CS N4 Γ (keep σ))
        → LvlR.res' (sndᵉ Γ) (keep TS3.I3) TS3.s023 (TS3.ZG.trZ Γ A p z)
          ≡ trᵉ (λ s → CS N4 Γ (keep s D.⊙ᵉ keep e12)) p′ (res N4 Γ (keep σ) (keep e12) z)
  resTr D.reflᵉ D.reflᵉ z = refl
