{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- Composition of arrows over a chain of three maps, from its three inputs
-- at the single face of dimension 3.
--
-- Over a graph chain of length 3 (Graphs.Main.GCR's data at d = 3, with
-- its object and letter equations cmp, lcmp, as Setup.ChainsGeneric.ChG
-- takes it) and Transfer.Step01's inputs at the 3-face idF (b, cl, t), at
-- every level K = 3 + j of the arrow type:
--
--   Bx, Clx, Tx  the inputs at every 3-face, from those at idF;
--   mcx        Sec3.mcN K, named with its type in the section's spelling
--              (inline, FromSection's argument ran past 120 s).
------------------------------------------------------------------------

module Cayley.Comparison.Model.Letters.Transfer.Step03 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.Model.Letters.Graphs.Step03 using (module GCY0)
open import Cayley.Comparison.Model.Nerve.Base using (module Mv)
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; suc ; Thᵉ)
open import Cayley.Comparison.Model.Nerve.Base using (module Nerve)
open import Cayley.Comparison.Model.Nerve.Chains using (Chain)
import Cayley.Comparison.Model.Nerve.Chains as Ch
open import Cayley.Comparison.Model.Interpretation.Base using (module IntM)
open import Cayley.Comparison.Model.Interpretation.Composition using (module CompM)
open import Cayley.Comparison.Model.Letters.Base using (ₑ1 ; ₑ3)
open import Cayley.Comparison.Model.Letters.Strict.Main using (LChain ; module LCh)
open import Cayley.Comparison.Model.Letters.Graphs.Chains using (LMu)
open import Cayley.Comparison.Model.Letters.Graphs.Main using (module GCR)
open import Cayley.Comparison.Model.Letters.Transfer.Step01 using (module Hi3)
open import Cayley.Comparison.Model.Letters.Transfer.Step02 using (idF ; atId ; atIdS ; module Sec3)

module W (X : Thᵉ ₑ1 (suc ₑ3) → Set) (c : Chain ₑ3 X)
         (Hv : (v : Thᵉ ₑ1 (suc ₑ3)) → X v → X v → Set)
         (mv : (v : Thᵉ ₑ1 (suc ₑ3)) (a b c : X v) → Hv v b c → Hv v a b → Hv v a c)
         (lc : LChain ₑ3 X Hv c) (lm : LMu ₑ3 X Hv mv c lc)
         (cmp : Mv.CmpTy X (Ch.g ₑ3 X c)) (lcmp : GCY0.LcTy ₑ3 X c Hv mv lc lm cmp)
         (b : Hi3.B3AtTy X (GCR.C.g ₑ3 X c Hv mv lc lm cmp lcmp) (GCR.C.gc ₑ3 X c Hv mv lc lm cmp lcmp) Hv mv (GCR.C.S ₑ3 X c Hv mv lc lm cmp lcmp) (GCR.C.Sm ₑ3 X c Hv mv lc lm cmp lcmp) (GCR.C.cmp ₑ3 X c Hv mv lc lm cmp lcmp) (GCR.C.Tl ₑ3 X c Hv mv lc lm cmp lcmp) (GCR.R.Tlm ₑ3 X c Hv mv lc lm cmp lcmp) (LCh.G ₑ3 X Hv c lc) (LCh.gc'Ch ₑ3 X Hv c lc) (GCR.R.T.ψ₃ ₑ3 X c Hv mv lc lm cmp lcmp) (GCR.R.T.nat₃ ₑ3 X c Hv mv lc lm cmp lcmp) idF)
         (cl : Hi3.Cl3AtTy X (GCR.C.g ₑ3 X c Hv mv lc lm cmp lcmp) (GCR.C.gc ₑ3 X c Hv mv lc lm cmp lcmp) Hv mv (GCR.C.S ₑ3 X c Hv mv lc lm cmp lcmp) (GCR.C.Sm ₑ3 X c Hv mv lc lm cmp lcmp) (GCR.C.cmp ₑ3 X c Hv mv lc lm cmp lcmp) (GCR.C.Tl ₑ3 X c Hv mv lc lm cmp lcmp) (GCR.R.Tlm ₑ3 X c Hv mv lc lm cmp lcmp) (LCh.G ₑ3 X Hv c lc) (LCh.gc'Ch ₑ3 X Hv c lc) (GCR.R.T.ψ₃ ₑ3 X c Hv mv lc lm cmp lcmp) (GCR.R.T.nat₃ ₑ3 X c Hv mv lc lm cmp lcmp) idF b)
         (t : Hi3.Tr3AtTy X (GCR.C.g ₑ3 X c Hv mv lc lm cmp lcmp) (GCR.C.gc ₑ3 X c Hv mv lc lm cmp lcmp) Hv mv (GCR.C.S ₑ3 X c Hv mv lc lm cmp lcmp) (GCR.C.Sm ₑ3 X c Hv mv lc lm cmp lcmp) (GCR.C.cmp ₑ3 X c Hv mv lc lm cmp lcmp) (GCR.C.Tl ₑ3 X c Hv mv lc lm cmp lcmp) (GCR.R.Tlm ₑ3 X c Hv mv lc lm cmp lcmp) (LCh.G ₑ3 X Hv c lc) (LCh.gc'Ch ₑ3 X Hv c lc) (GCR.R.T.ψ₃ ₑ3 X c Hv mv lc lm cmp lcmp) (GCR.R.T.nat₃ ₑ3 X c Hv mv lc lm cmp lcmp) (atId b) idF) where

  Bx : Hi3.B3Ty X (GCR.C.g ₑ3 X c Hv mv lc lm cmp lcmp) (GCR.C.gc ₑ3 X c Hv mv lc lm cmp lcmp) Hv mv (GCR.C.S ₑ3 X c Hv mv lc lm cmp lcmp) (GCR.C.Sm ₑ3 X c Hv mv lc lm cmp lcmp) (GCR.C.cmp ₑ3 X c Hv mv lc lm cmp lcmp) (GCR.C.Tl ₑ3 X c Hv mv lc lm cmp lcmp) (GCR.R.Tlm ₑ3 X c Hv mv lc lm cmp lcmp) (LCh.G ₑ3 X Hv c lc) (LCh.gc'Ch ₑ3 X Hv c lc) (GCR.R.T.ψ₃ ₑ3 X c Hv mv lc lm cmp lcmp) (GCR.R.T.nat₃ ₑ3 X c Hv mv lc lm cmp lcmp)
  Bx = atId b

  Clx : Hi3.Cl3Ty X (GCR.C.g ₑ3 X c Hv mv lc lm cmp lcmp) (GCR.C.gc ₑ3 X c Hv mv lc lm cmp lcmp) Hv mv (GCR.C.S ₑ3 X c Hv mv lc lm cmp lcmp) (GCR.C.Sm ₑ3 X c Hv mv lc lm cmp lcmp) (GCR.C.cmp ₑ3 X c Hv mv lc lm cmp lcmp) (GCR.C.Tl ₑ3 X c Hv mv lc lm cmp lcmp) (GCR.R.Tlm ₑ3 X c Hv mv lc lm cmp lcmp) (LCh.G ₑ3 X Hv c lc) (LCh.gc'Ch ₑ3 X Hv c lc) (GCR.R.T.ψ₃ ₑ3 X c Hv mv lc lm cmp lcmp) (GCR.R.T.nat₃ ₑ3 X c Hv mv lc lm cmp lcmp) Bx
  Clx = atIdS cl

  Tx : Hi3.Tr3Ty X (GCR.C.g ₑ3 X c Hv mv lc lm cmp lcmp) (GCR.C.gc ₑ3 X c Hv mv lc lm cmp lcmp) Hv mv (GCR.C.S ₑ3 X c Hv mv lc lm cmp lcmp) (GCR.C.Sm ₑ3 X c Hv mv lc lm cmp lcmp) (GCR.C.cmp ₑ3 X c Hv mv lc lm cmp lcmp) (GCR.C.Tl ₑ3 X c Hv mv lc lm cmp lcmp) (GCR.R.Tlm ₑ3 X c Hv mv lc lm cmp lcmp) (LCh.G ₑ3 X Hv c lc) (LCh.gc'Ch ₑ3 X Hv c lc) (GCR.R.T.ψ₃ ₑ3 X c Hv mv lc lm cmp lcmp) (GCR.R.T.nat₃ ₑ3 X c Hv mv lc lm cmp lcmp) Bx
  Tx = atIdS t

  mcx : (j : ℕᵉ) → IntM.Tmᴹ (Nerve.O X (GCR.C.g ₑ3 X c Hv mv lc lm cmp lcmp) (GCR.C.gc ₑ3 X c Hv mv lc lm cmp lcmp) (GCR.C.cmp ₑ3 X c Hv mv lc lm cmp lcmp) (suc (suc (suc j)))) (Sec3.HT X (GCR.C.g ₑ3 X c Hv mv lc lm cmp lcmp) (GCR.C.gc ₑ3 X c Hv mv lc lm cmp lcmp) Hv mv (GCR.C.S ₑ3 X c Hv mv lc lm cmp lcmp) (GCR.C.Sm ₑ3 X c Hv mv lc lm cmp lcmp) (GCR.C.cmp ₑ3 X c Hv mv lc lm cmp lcmp) (GCR.C.Tl ₑ3 X c Hv mv lc lm cmp lcmp) (GCR.R.Tlm ₑ3 X c Hv mv lc lm cmp lcmp) (LCh.G ₑ3 X Hv c lc) (LCh.gc'Ch ₑ3 X Hv c lc) (GCR.R.T.ψ₃ ₑ3 X c Hv mv lc lm cmp lcmp) (GCR.R.T.nat₃ ₑ3 X c Hv mv lc lm cmp lcmp) Bx Clx Tx (suc (suc (suc j)))) (CompM.G (Nerve.O X (GCR.C.g ₑ3 X c Hv mv lc lm cmp lcmp) (GCR.C.gc ₑ3 X c Hv mv lc lm cmp lcmp) (GCR.C.cmp ₑ3 X c Hv mv lc lm cmp lcmp) (suc (suc (suc j)))) (Sec3.HT X (GCR.C.g ₑ3 X c Hv mv lc lm cmp lcmp) (GCR.C.gc ₑ3 X c Hv mv lc lm cmp lcmp) Hv mv (GCR.C.S ₑ3 X c Hv mv lc lm cmp lcmp) (GCR.C.Sm ₑ3 X c Hv mv lc lm cmp lcmp) (GCR.C.cmp ₑ3 X c Hv mv lc lm cmp lcmp) (GCR.C.Tl ₑ3 X c Hv mv lc lm cmp lcmp) (GCR.R.Tlm ₑ3 X c Hv mv lc lm cmp lcmp) (LCh.G ₑ3 X Hv c lc) (LCh.gc'Ch ₑ3 X Hv c lc) (GCR.R.T.ψ₃ ₑ3 X c Hv mv lc lm cmp lcmp) (GCR.R.T.nat₃ ₑ3 X c Hv mv lc lm cmp lcmp) Bx Clx Tx (suc (suc (suc j))))) (CompM.Hac (Nerve.O X (GCR.C.g ₑ3 X c Hv mv lc lm cmp lcmp) (GCR.C.gc ₑ3 X c Hv mv lc lm cmp lcmp) (GCR.C.cmp ₑ3 X c Hv mv lc lm cmp lcmp) (suc (suc (suc j)))) (Sec3.HT X (GCR.C.g ₑ3 X c Hv mv lc lm cmp lcmp) (GCR.C.gc ₑ3 X c Hv mv lc lm cmp lcmp) Hv mv (GCR.C.S ₑ3 X c Hv mv lc lm cmp lcmp) (GCR.C.Sm ₑ3 X c Hv mv lc lm cmp lcmp) (GCR.C.cmp ₑ3 X c Hv mv lc lm cmp lcmp) (GCR.C.Tl ₑ3 X c Hv mv lc lm cmp lcmp) (GCR.R.Tlm ₑ3 X c Hv mv lc lm cmp lcmp) (LCh.G ₑ3 X Hv c lc) (LCh.gc'Ch ₑ3 X Hv c lc) (GCR.R.T.ψ₃ ₑ3 X c Hv mv lc lm cmp lcmp) (GCR.R.T.nat₃ ₑ3 X c Hv mv lc lm cmp lcmp) Bx Clx Tx (suc (suc (suc j)))))
  mcx j = Sec3.mcN X (GCR.C.g ₑ3 X c Hv mv lc lm cmp lcmp) (GCR.C.gc ₑ3 X c Hv mv lc lm cmp lcmp) Hv mv (GCR.C.S ₑ3 X c Hv mv lc lm cmp lcmp) (GCR.C.Sm ₑ3 X c Hv mv lc lm cmp lcmp) (GCR.C.cmp ₑ3 X c Hv mv lc lm cmp lcmp) (GCR.C.Tl ₑ3 X c Hv mv lc lm cmp lcmp) (GCR.R.Tlm ₑ3 X c Hv mv lc lm cmp lcmp) (LCh.G ₑ3 X Hv c lc) (LCh.gc'Ch ₑ3 X Hv c lc) (GCR.R.T.ψ₃ ₑ3 X c Hv mv lc lm cmp lcmp) (GCR.R.T.nat₃ ₑ3 X c Hv mv lc lm cmp lcmp) Bx Clx Tx (suc (suc (suc j)))
