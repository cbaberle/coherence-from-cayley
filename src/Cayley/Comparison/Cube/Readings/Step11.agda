{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- At the face {1,2,3} of any graph chain, naturality data give a closure of
-- the face's own model, for every context of the language.
--
-- Step13 carries this closure into the chain's model.
--
-- At Readings.Step03.GI's telescope (any graph chain, with its own
-- letter data), for every context Γ of Syntax.Base:
--
--   bG Γ        Step04.Real.bldR at the face's naturality data, as a builder
--               for GI.CxF Γ (its reading as naturality data, by
--               conversion);
--   ptF Γ …     a closure of the face's model at σ₂ from naturality
--               context data: GI.fromFL after the builder.
------------------------------------------------------------------------

module Cayley.Comparison.Cube.Readings.Step11 where

open import Cayley.Foundations.Prelude hiding (id ; _∘_)
open import Cayley.Comparison.DependentSide.Tower using (Thᵉ ; suc)
open import Cayley.Comparison.Model.Nerve.Base using (module Mv)
open import Cayley.Comparison.Model.Nerve.Chains using (Chain ; g)
open import Cayley.Comparison.Model.Letters.Base using (ₑ1 ; ₑ3)
open import Cayley.Comparison.Model.Letters.Strict.Main using (LChain)
open import Cayley.Comparison.Model.Letters.Graphs.Chains using (LMu)
open import Cayley.Comparison.Model.Letters.Graphs.Step03 using (module GCY0)
open import Cayley.Correctness.Syntax.Base using (module Syntax)
open import Cayley.Comparison.Model.FaceRestriction.Step13 using (module CF)
open import Cayley.Comparison.Model.FaceRestriction.Step14 using (module CH)
open import Cayley.Comparison.Cube.Readings.Step03 using (module GI)
open import Cayley.Comparison.Cube.Readings.Step01 using (module Bd)
open import Cayley.Comparison.Cube.Readings.Step04 using (module Real)
open import Cayley.Comparison.Cube.Readings.Step03 using ()

module GB (X : Thᵉ ₑ1 (suc ₑ3) → Set) (c : Chain ₑ3 X)
          (Hv : (v : Thᵉ ₑ1 (suc ₑ3)) → X v → X v → Set)
          (mv : (v : Thᵉ ₑ1 (suc ₑ3)) (a b c : X v) → Hv v b c → Hv v a b → Hv v a c)
          (lc : LChain ₑ3 X Hv c) (lm : LMu ₑ3 X Hv mv c lc)
          (cmp : Mv.CmpTy X (g ₑ3 X c)) (lcmp : GCY0.LcTy ₑ3 X c Hv mv lc lm cmp) where

  open Syntax using (Con)
  open GI X c Hv mv lc lm cmp lcmp using (S ; Sm ; Tl ; Tlm ; Hi₀ ; CxF ; fromFL)

  module B = Bd (CF.ι₁ X c cmp) (CF.ι₂ X c cmp) (Hv (CH.u₁ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (Hv (CH.u₂ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (Hv (CH.u₃ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₁ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₂ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₃ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (CH.S₁' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₁' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.S₂' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₂' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.S₁₃' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₁₃' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Tl' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Tlm' X c cmp Hv mv S Sm Tl Tlm Hi₀)

  bG : (Γ : Con) → B.Bld (CxF Γ)
  bG = Real.bldR (CF.ι₁ X c cmp) (CF.ι₂ X c cmp) (Hv (CH.u₁ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (Hv (CH.u₂ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (Hv (CH.u₃ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₁ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₂ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₃ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (CH.S₁' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₁' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.S₂' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₂' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.S₁₃' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₁₃' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Tl' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Tlm' X c cmp Hv mv S Sm Tl Tlm Hi₀)

  ptF : (Γ : Con) → _
  ptF Γ = λ γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃ γᵀ → fromFL Γ (B.pt (bG Γ) γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃ γᵀ)
