{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- Composition of arrows over a chain of three maps, in the form in which
-- the cube's chain models use it.
--
-- Over Letters.Transfer.Step03.W's data (GCR's chain data at d = 3, with its
-- object and letter equations cmp, lcmp, and the three inputs b, cl, t
-- at the identity face):
--
--   compCok, compNok, JNok
--              FromSection's compC, compN and ModelConvJN's JNᴹ at IntM's
--              own types, over abstract towers (as
--              TriangleComposition.Step01);
--   castM, mcC W's section mcx in the consumers' spelling
--              (Setup.ChainsGeneric.ChG.O, GCR.HN): an identity under an
--              abstract family of towers;
--   bGCR       the input b at GCR's chain data (Letters.Transfer.Step05's B₀
--              at the identity face).
------------------------------------------------------------------------

module Cayley.Comparison.Model.Letters.Transfer.Step06 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.Model.Letters.Graphs.Step03 using (module GCY0)
open import Cayley.Comparison.Model.Nerve.Base using (module Mv)
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; suc ; Thᵉ)
open import Cayley.Comparison.Model.Nerve.Base using (module Nerve)
open import Cayley.Comparison.Model.Contexts using (DTw)
import Cayley.Comparison.Model.Terms as Sig
open import Cayley.Comparison.Model.Terms using (ε ; ext)
open import Cayley.Comparison.Model.SectionMaps using (prod)
open import Cayley.Comparison.Model.Nerve.Chains using (Chain)
import Cayley.Comparison.Model.Nerve.Chains as Ch
open import Cayley.Comparison.Model.Interpretation.Base using (module IntM)
open import Cayley.Comparison.Model.Interpretation.Composition using (module CompM)
open import Cayley.Comparison.Model.Conversions.Main using (module ModelConvJN)
open import Cayley.Comparison.Model.Letters.Base using (ₑ1 ; ₑ3)
open import Cayley.Comparison.Model.Letters.Strict.Main using (LChain ; module LCh)
open import Cayley.Comparison.Model.Letters.Graphs.Chains using (LMu)
open import Cayley.Comparison.Model.Letters.Graphs.Main using (module GCR)
open import Cayley.Comparison.Model.Letters.Transfer.Step01 using (module Hi3)
open import Cayley.Comparison.Model.Letters.Transfer.Step02 using (idF ; atId ; module Sec3)
open import Cayley.Comparison.Model.Letters.Transfer.Step03 using (module W)
open import Cayley.Comparison.Model.Letters.Transfer.Step05 using (module B0)

------------------------------------------------------------------------
-- At IntM's own types, over abstract towers.

JNok : {K d : ℕᵉ} (O : DTw K (ε K {d})) (H : DTw K (prod K (ext K (ε K) O) (ext K (ε K) O))) → IntM.JNTy O H
JNok O H = ModelConvJN.JNᴹ O H

compCok : {K d : ℕᵉ} (O : DTw K (ε K {d})) (H : DTw K (prod K (ext K (ε K) O) (ext K (ε K) O)))
          (mc : IntM.Tmᴹ O H (CompM.G O H) (CompM.Hac O H)) → IntM.CompCTy O H (CompM.FromSection.comp O H mc)
compCok O H mc = CompM.FromSection.compC O H mc

compNok : {K d : ℕᵉ} (O : DTw K (ε K {d})) (H : DTw K (prod K (ext K (ε K) O) (ext K (ε K) O)))
          (mc : IntM.Tmᴹ O H (CompM.G O H) (CompM.Hac O H)) → IntM.CompNTy O H (CompM.FromSection.comp O H mc)
compNok O H mc = CompM.FromSection.compN O H mc

------------------------------------------------------------------------
-- The input b at GCR's chain data: Letters.Transfer.Step05's native B₀ at the
-- identity face.

bGCR : (X : Thᵉ ₑ1 (suc ₑ3) → Set) (c : Chain ₑ3 X)
       (Hv : (v : Thᵉ ₑ1 (suc ₑ3)) → X v → X v → Set)
       (mv : (v : Thᵉ ₑ1 (suc ₑ3)) (a b c : X v) → Hv v b c → Hv v a b → Hv v a c)
       (lc : LChain ₑ3 X Hv c) (lm : LMu ₑ3 X Hv mv c lc)
       (cmp : Mv.CmpTy X (Ch.g ₑ3 X c)) (lcmp : GCY0.LcTy ₑ3 X c Hv mv lc lm cmp)
     → Hi3.B3AtTy X (GCR.C.g ₑ3 X c Hv mv lc lm cmp lcmp) (GCR.C.gc ₑ3 X c Hv mv lc lm cmp lcmp) Hv mv (GCR.C.S ₑ3 X c Hv mv lc lm cmp lcmp) (GCR.C.Sm ₑ3 X c Hv mv lc lm cmp lcmp) (GCR.C.cmp ₑ3 X c Hv mv lc lm cmp lcmp) (GCR.C.Tl ₑ3 X c Hv mv lc lm cmp lcmp) (GCR.R.Tlm ₑ3 X c Hv mv lc lm cmp lcmp) (LCh.G ₑ3 X Hv c lc) (LCh.gc'Ch ₑ3 X Hv c lc) (GCR.R.T.ψ₃ ₑ3 X c Hv mv lc lm cmp lcmp) (GCR.R.T.nat₃ ₑ3 X c Hv mv lc lm cmp lcmp) idF
bGCR X c Hv mv lc lm cmp lcmp = B0.B₀ X (GCR.C.g ₑ3 X c Hv mv lc lm cmp lcmp) (GCR.C.gc ₑ3 X c Hv mv lc lm cmp lcmp) Hv mv (GCR.C.S ₑ3 X c Hv mv lc lm cmp lcmp) (GCR.C.Sm ₑ3 X c Hv mv lc lm cmp lcmp) (GCR.C.cmp ₑ3 X c Hv mv lc lm cmp lcmp) (GCR.C.Tl ₑ3 X c Hv mv lc lm cmp lcmp) (GCR.R.Tlm ₑ3 X c Hv mv lc lm cmp lcmp) (LCh.G ₑ3 X Hv c lc) (LCh.gc'Ch ₑ3 X Hv c lc) (GCR.R.T.ψ₃ ₑ3 X c Hv mv lc lm cmp lcmp) (GCR.R.T.nat₃ ₑ3 X c Hv mv lc lm cmp lcmp) idF

------------------------------------------------------------------------

module W4 (X : Thᵉ ₑ1 (suc ₑ3) → Set) (c : Chain ₑ3 X)
         (Hv : (v : Thᵉ ₑ1 (suc ₑ3)) → X v → X v → Set)
         (mv : (v : Thᵉ ₑ1 (suc ₑ3)) (a b c : X v) → Hv v b c → Hv v a b → Hv v a c)
         (lc : LChain ₑ3 X Hv c) (lm : LMu ₑ3 X Hv mv c lc)
         (cmp : Mv.CmpTy X (Ch.g ₑ3 X c)) (lcmp : GCY0.LcTy ₑ3 X c Hv mv lc lm cmp)
         (b : Hi3.B3AtTy X (GCR.C.g ₑ3 X c Hv mv lc lm cmp lcmp) (GCR.C.gc ₑ3 X c Hv mv lc lm cmp lcmp) Hv mv (GCR.C.S ₑ3 X c Hv mv lc lm cmp lcmp) (GCR.C.Sm ₑ3 X c Hv mv lc lm cmp lcmp) (GCR.C.cmp ₑ3 X c Hv mv lc lm cmp lcmp) (GCR.C.Tl ₑ3 X c Hv mv lc lm cmp lcmp) (GCR.R.Tlm ₑ3 X c Hv mv lc lm cmp lcmp) (LCh.G ₑ3 X Hv c lc) (LCh.gc'Ch ₑ3 X Hv c lc) (GCR.R.T.ψ₃ ₑ3 X c Hv mv lc lm cmp lcmp) (GCR.R.T.nat₃ ₑ3 X c Hv mv lc lm cmp lcmp) idF)
         (cl : Hi3.Cl3AtTy X (GCR.C.g ₑ3 X c Hv mv lc lm cmp lcmp) (GCR.C.gc ₑ3 X c Hv mv lc lm cmp lcmp) Hv mv (GCR.C.S ₑ3 X c Hv mv lc lm cmp lcmp) (GCR.C.Sm ₑ3 X c Hv mv lc lm cmp lcmp) (GCR.C.cmp ₑ3 X c Hv mv lc lm cmp lcmp) (GCR.C.Tl ₑ3 X c Hv mv lc lm cmp lcmp) (GCR.R.Tlm ₑ3 X c Hv mv lc lm cmp lcmp) (LCh.G ₑ3 X Hv c lc) (LCh.gc'Ch ₑ3 X Hv c lc) (GCR.R.T.ψ₃ ₑ3 X c Hv mv lc lm cmp lcmp) (GCR.R.T.nat₃ ₑ3 X c Hv mv lc lm cmp lcmp) idF b)
         (t : Hi3.Tr3AtTy X (GCR.C.g ₑ3 X c Hv mv lc lm cmp lcmp) (GCR.C.gc ₑ3 X c Hv mv lc lm cmp lcmp) Hv mv (GCR.C.S ₑ3 X c Hv mv lc lm cmp lcmp) (GCR.C.Sm ₑ3 X c Hv mv lc lm cmp lcmp) (GCR.C.cmp ₑ3 X c Hv mv lc lm cmp lcmp) (GCR.C.Tl ₑ3 X c Hv mv lc lm cmp lcmp) (GCR.R.Tlm ₑ3 X c Hv mv lc lm cmp lcmp) (LCh.G ₑ3 X Hv c lc) (LCh.gc'Ch ₑ3 X Hv c lc) (GCR.R.T.ψ₃ ₑ3 X c Hv mv lc lm cmp lcmp) (GCR.R.T.nat₃ ₑ3 X c Hv mv lc lm cmp lcmp) (atId b) idF) where

  open W X c Hv mv lc lm cmp lcmp b cl t

  -- The section itself, in the consumers' spelling (an identity under an
  -- abstract family of towers).
  castM : (j : ℕᵉ) (P : (O' : DTw (suc (suc (suc j))) (Sig.ε (suc (suc (suc j))) {ₑ3})) (H' : DTw (suc (suc (suc j))) (prod (suc (suc (suc j))) (ext (suc (suc (suc j))) (Sig.ε (suc (suc (suc j)))) O') (ext (suc (suc (suc j))) (Sig.ε (suc (suc (suc j)))) O'))) → SSet)
        → P (Nerve.O X (GCR.C.g ₑ3 X c Hv mv lc lm cmp lcmp) (GCR.C.gc ₑ3 X c Hv mv lc lm cmp lcmp) (GCR.C.cmp ₑ3 X c Hv mv lc lm cmp lcmp) (suc (suc (suc j)))) (Sec3.HT X (GCR.C.g ₑ3 X c Hv mv lc lm cmp lcmp) (GCR.C.gc ₑ3 X c Hv mv lc lm cmp lcmp) Hv mv (GCR.C.S ₑ3 X c Hv mv lc lm cmp lcmp) (GCR.C.Sm ₑ3 X c Hv mv lc lm cmp lcmp) (GCR.C.cmp ₑ3 X c Hv mv lc lm cmp lcmp) (GCR.C.Tl ₑ3 X c Hv mv lc lm cmp lcmp) (GCR.R.Tlm ₑ3 X c Hv mv lc lm cmp lcmp) (LCh.G ₑ3 X Hv c lc) (LCh.gc'Ch ₑ3 X Hv c lc) (GCR.R.T.ψ₃ ₑ3 X c Hv mv lc lm cmp lcmp) (GCR.R.T.nat₃ ₑ3 X c Hv mv lc lm cmp lcmp) Bx Clx Tx (suc (suc (suc j)))) → P (Nerve.O X (Ch.g ₑ3 X c) (Ch.gc ₑ3 X c) cmp (suc (suc (suc j)))) (GCR.HN ₑ3 X c Hv mv lc lm cmp lcmp j)
  castM j P x = x

  mcC : (j : ℕᵉ) → IntM.Tmᴹ (Nerve.O X (Ch.g ₑ3 X c) (Ch.gc ₑ3 X c) cmp (suc (suc (suc j)))) (GCR.HN ₑ3 X c Hv mv lc lm cmp lcmp j) (CompM.G (Nerve.O X (Ch.g ₑ3 X c) (Ch.gc ₑ3 X c) cmp (suc (suc (suc j)))) (GCR.HN ₑ3 X c Hv mv lc lm cmp lcmp j)) (CompM.Hac (Nerve.O X (Ch.g ₑ3 X c) (Ch.gc ₑ3 X c) cmp (suc (suc (suc j)))) (GCR.HN ₑ3 X c Hv mv lc lm cmp lcmp j))
  mcC j = castM j (λ O' H' → IntM.Tmᴹ O' H' (CompM.G O' H') (CompM.Hac O' H')) (mcx j)
