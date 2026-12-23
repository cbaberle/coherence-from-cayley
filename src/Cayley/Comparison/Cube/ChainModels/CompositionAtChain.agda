{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- The composition of arrows over a chain of three maps, cut down from level
-- 4 to level 3.
--
-- CompositionAtCube shows that the composition used for the cube has this
-- lower part.
--
-- The chain is any graph chain of length 3 with its letter data, as in
-- TransferAtChains.J3, with a proof cl of the condition of ClosureCube.
-- Then mcW₃ is the part at level 3 (FaceRestriction.Step62's mc₃) of the
-- composition section J3.W4G.mcC 1.  The definition goes through J3.W4G's
-- copies, since the names of Letters.Transfer.Step06 would check the type of
-- cl again at every occurrence.
------------------------------------------------------------------------

module Cayley.Comparison.Cube.ChainModels.CompositionAtChain where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (zero ; suc ; Thᵉ)
open import Cayley.Comparison.Model.OuterSigma using (fstᵉ)
open import Cayley.Comparison.Model.Letters.Graphs.Step03 using (module GCY0)
open import Cayley.Comparison.Model.Nerve.Base using (module Mv ; module Nerve)
open import Cayley.Comparison.Model.Terms using (DSec)
open import Cayley.Comparison.Model.Nerve.Chains using (Chain)
import Cayley.Comparison.Model.Nerve.Chains as Ch
open import Cayley.Comparison.Model.Interpretation.Composition using (module CompM)
open import Cayley.Comparison.Model.Letters.Base using (ₑ1 ; ₑ3)
open import Cayley.Comparison.Model.Letters.Strict.Main using (LChain)
open import Cayley.Comparison.Model.Letters.Graphs.Chains using (LMu)
open import Cayley.Comparison.Model.Letters.Graphs.Main using (module GCR)
open import Cayley.Comparison.Cube.ChainModels.ClosureCube using (module G5)
open import Cayley.Comparison.Cube.ChainModels.TransferAtChains using (module J3)
open import Cayley.Comparison.Model.FaceRestriction.Step03 using (N3)
open import Cayley.Comparison.Model.FaceRestriction.Step62 using (mc₃)

module WD (X : Thᵉ ₑ1 (suc ₑ3) → Set) (c : Chain ₑ3 X)
         (Hv : (v : Thᵉ ₑ1 (suc ₑ3)) → X v → X v → Set)
         (mv : (v : Thᵉ ₑ1 (suc ₑ3)) (a b c : X v) → Hv v b c → Hv v a b → Hv v a c)
         (lc : LChain ₑ3 X Hv c) (lm : LMu ₑ3 X Hv mv c lc)
         (cmp : Mv.CmpTy X (Ch.g ₑ3 X c)) (lcmp : GCY0.LcTy ₑ3 X c Hv mv lc lm cmp)
         (cl : G5.ClGoal X c Hv mv lc lm cmp lcmp) where

  mcW₃ : DSec N3 (CompM.G (fstᵉ (Nerve.O X (Ch.g ₑ3 X c) (Ch.gc ₑ3 X c) cmp (suc (suc (suc (suc zero)))))) (fstᵉ (GCR.HN ₑ3 X c Hv mv lc lm cmp lcmp (suc zero)))) (CompM.Hac (fstᵉ (Nerve.O X (Ch.g ₑ3 X c) (Ch.gc ₑ3 X c) cmp (suc (suc (suc (suc zero)))))) (fstᵉ (GCR.HN ₑ3 X c Hv mv lc lm cmp lcmp (suc zero))))
  mcW₃ = mc₃ (Nerve.O X (Ch.g ₑ3 X c) (Ch.gc ₑ3 X c) cmp (suc (suc (suc (suc zero))))) (GCR.HN ₑ3 X c Hv mv lc lm cmp lcmp (suc zero)) (J3.W4G.mcC X c Hv mv lc lm cmp lcmp cl (suc zero))
