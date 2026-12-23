{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- The comparison SST≤ N ≃ Dep≤ N follows if (C) is proved one level at a
-- time, each time only for the data that the proofs at the levels below
-- produce.
--
-- The comparison at a level depends on the proof of (C) at the level below:
-- different proofs give comparisons that differ by an action of loops.  The
-- statement of (C) at a level therefore mentions the earlier proofs.  We do
-- not prove it for all of them, but only along the sequence that the
-- recursion itself builds, which we call the diagonal.
--
--   Diag.cenAt1   CentreO at level j+1 from one value of R1T j ho, through
--                 the three spellings of Relations.Hypotheses (cenS1, cenZ1,
--                 and cenC1);
--   Diag.R1D      the diagonal tower: R(j, 1) only at the centres that
--                 the levels below build from it;
--   Diag.dg       the HypsO (suc j) built along it;
--   Diag.cenD     the parameter cen of Assembly.Tower.Main, from the
--                 diagonal at every j (the levels need not agree, since each
--                 j is read on its own);
--   Diag.Rec      the diagonal from any invariant tower with a step:
--                 the form in which it will be proved;
--   AtFinal       over Assembly.Tower.Main's parameters with the base of
--                 Relations.Step07: the comparison from the diagonal
--                 (FinalD).
------------------------------------------------------------------------

module Cayley.Comparison.Coherence.Transfer.Step01 where

open import Cayley.Foundations.Prelude
import Cayley.Correctness.Translation.Words as W
open import Cayley.Comparison.Assembly.TowerHypotheses using (HypP ; hρ ; dim ; dimN)
open import Cayley.Comparison.Assembly.ConeStepBase using (R1N)
open import Cayley.Comparison.Assembly.Interface using (≤r ; ≤p ; Σᵉ ; _,ᵉ_ ; fstᵉ ; sndᵉ ; ⊤ᵉ ; ttᵉ)
open import Cayley.Comparison.Assembly.ConeStep using (module LvlS)
import Cayley.Comparison.Assembly.Tower.Inputs as Fill
open import Cayley.Comparison.Assembly.Joint.FaceModel using (H1J)
open import Cayley.Comparison.Assembly.Joint.Split using (R2J)
open import Cayley.Comparison.Assembly.Joint.LayeredRelation using (CJ)
open import Cayley.Comparison.Assembly.ConeStepFields using (module KI)
import Cayley.Comparison.Assembly.Tower.InputsBuilt as KC
open import Cayley.Comparison.Coherence.Relations.Step06 using (State ; module Ph1)
import Cayley.Comparison.Coherence.Relations.Hypotheses as Br
import Cayley.Comparison.Coherence.Relations.Step07 as BB
open import Cayley.Comparison.Assembly.Joint.FreeFace using (h1J-pf)
open import Cayley.Comparison.Assembly.Joint.Step10 using (zc-pf)
open import Cayley.Comparison.Assembly.Joint.Step09 using (sg-pf)
import Cayley.Comparison.Assembly.Joint.Step05 as C3
import Cayley.Comparison.Assembly.Tower.Main as FinalC

------------------------------------------------------------------------
-- Over Relations.Hypotheses's parameters.

module Diag
  (hP : (j : W.ℕᵉ) → HypP j)
  (ρN : (j : W.ℕᵉ) → R1N j)
  (sh' : (j : W.ℕᵉ) → KI.SplitHyp' j (hP j) (ρN j) (hρ (hP (W.suc j))) (ρN (W.suc j)) (dim (W.suc j)) (dimN (W.suc j)))
  (r2J : R2J) (h1J : H1J) (cJ : CJ hP)
  (h1 : (j : W.ℕᵉ) → KI.WithS.H1Hyp j (hP j) (ρN j) (hρ (hP (W.suc j))) (ρN (W.suc j)) (dim (W.suc j)) (dimN (W.suc j)) (sh' j))
  (base : (i : Fill.B.Ins hP ρN (KC.sh hP ρN sh' r2J h1J cJ h1) r2J h1J cJ (KC.Kθ hP ρN sh' r2J h1J cJ h1)
                          (KC.ffl hP ρN sh' r2J h1J cJ h1) (KC.dE hP ρN sh' r2J h1J cJ h1) (W.suc W.zero))
        → State (dim (W.suc W.zero))
                (Fill.B.twr hP ρN (KC.sh hP ρN sh' r2J h1J cJ h1) r2J h1J cJ (KC.Kθ hP ρN sh' r2J h1J cJ h1)
                            (KC.ffl hP ρN sh' r2J h1J cJ h1) (KC.dE hP ρN sh' r2J h1J cJ h1) (W.suc W.zero) i))
  where

  module B = Br hP ρN sh' r2J h1J cJ h1 base
  open B using (twr' ; stateOf ; DGat ; R1T ; CenS ; CenZ ; CenC)

  HO : W.ℕᵉ → SSet₂
  HO = KC.HypsO hP ρN sh' r2J h1J cJ h1

  ----------------------------------------------------------------------
  -- CentreO at level j+1 from one value of R(j, 1).

  cenS1 : (j : W.ℕᵉ) (ho : HO (W.suc j)) → R1T j ho → CenS j ho
  cenS1 W.zero ho r L' n h θ c =
    tr (DGat W.zero L' n h θ c)
       (Ph1.pth (dim (W.suc W.zero)) (twr' W.zero ho) (stateOf W.zero ho)
                (LvlS.pL W.zero (hP W.zero) (ρN W.zero) (hρ (hP (W.suc W.zero))) (ρN (W.suc W.zero)) (dim (W.suc W.zero)) (dimN (W.suc W.zero)) L')
                θ ≤r (≤p h) c)
       (r L' n h θ c)
  cenS1 (W.suc j) ho r L' n h θ c =
    tr (DGat (W.suc j) L' n h θ c)
       (Ph1.pth (dim (W.suc (W.suc j))) (twr' (W.suc j) ho) (stateOf (W.suc j) ho)
                (LvlS.pL (W.suc j) (hP (W.suc j)) (ρN (W.suc j)) (hρ (hP (W.suc (W.suc j)))) (ρN (W.suc (W.suc j))) (dim (W.suc (W.suc j))) (dimN (W.suc (W.suc j))) L')
                θ ≤r (≤p h) c)
       (r L' n h θ c)

  cenZ1 : (j : W.ℕᵉ) (ho : HO (W.suc j)) → R1T j ho → CenZ j ho
  cenZ1 W.zero    ho r = cenS1 W.zero ho r
  cenZ1 (W.suc j) ho r = cenS1 (W.suc j) ho r

  cenC1 : (j : W.ℕᵉ) (ho : HO (W.suc j)) → R1T j ho → CenC j ho
  cenC1 W.zero    ho r = cenZ1 W.zero ho r
  cenC1 (W.suc j) ho r = cenZ1 (W.suc j) ho r

  cenAt1 : (j : W.ℕᵉ) (ho : HO (W.suc j)) → R1T j ho
         → KC.CenO hP ρN sh' r2J h1J cJ h1 (W.suc j) (KC.conv hP ρN sh' r2J h1J cJ h1 (W.suc j) ho)
  cenAt1 W.zero    ho r = cenC1 W.zero ho r
  cenAt1 (W.suc j) ho r = cenC1 (W.suc j) ho r

  ----------------------------------------------------------------------
  -- The diagonal: R(j, 1) only at the centres built below.

  R1D : W.ℕᵉ → SSet₂
  dg  : (j : W.ℕᵉ) → R1D j → HO (W.suc j)

  R1D W.zero    = ⊤ᵉ
  R1D (W.suc j) = Σᵉ (R1D j) (λ t → R1T j (dg j t))

  dg W.zero    t = ttᵉ ,ᵉ Fill.tt₁ᵉ
  dg (W.suc j) t = dg j (fstᵉ t) ,ᵉ cenAt1 j (dg j (fstᵉ t)) (sndᵉ t)

  -- Tower.Main's cen, from the diagonal at every level.
  cenD : ((j : W.ℕᵉ) → R1D j) → (j : W.ℕᵉ) → HO j
  cenD t W.zero    = ttᵉ
  cenD t (W.suc j) = dg j (t j)

  ----------------------------------------------------------------------
  -- The form in which the diagonal will be proved: any invariant over
  -- the diagonal with a base and a step (the step may use the invariant
  -- about the centres built so far, which R1C's form forbids).

  module Rec (Inv : (j : W.ℕᵉ) → R1D j → SSet₂)
             (i₀ : Inv W.zero ttᵉ)
             (step : (j : W.ℕᵉ) (t : R1D j) → Inv j t → Σᵉ (R1T j (dg j t)) (λ r → Inv (W.suc j) (t ,ᵉ r))) where

    tw : (j : W.ℕᵉ) → Σᵉ (R1D j) (Inv j)
    tw W.zero    = ttᵉ ,ᵉ i₀
    tw (W.suc j) = (fstᵉ (tw j) ,ᵉ fstᵉ (step j (fstᵉ (tw j)) (sndᵉ (tw j))))
                 ,ᵉ sndᵉ (step j (fstᵉ (tw j)) (sndᵉ (tw j)))

    diag : (j : W.ℕᵉ) → R1D j
    diag j = fstᵉ (tw j)

------------------------------------------------------------------------
-- Over Tower.Main's parameters, with Relations.Step07's base: SST≃Dep
-- from the diagonal.

module AtFinal
  (hP : (j : W.ℕᵉ) → HypP j)
  (ρN : (j : W.ℕᵉ) → R1N j)
  (sh' : (j : W.ℕᵉ) → KI.SplitHyp' j (hP j) (ρN j) (hρ (hP (W.suc j))) (ρN (W.suc j)) (dim (W.suc j)) (dimN (W.suc j)))
  (r2J : R2J)
  (h1 : (j : W.ℕᵉ) → KI.WithS.H1Hyp j (hP j) (ρN j) (hρ (hP (W.suc j))) (ρN (W.suc j)) (dim (W.suc j)) (dimN (W.suc j)) (sh' j))
  where

  cJ' : CJ hP
  cJ' = C3.Assemble.cJ-pf zc-pf sg-pf hP

  module D = Diag hP ρN sh' r2J h1J-pf cJ' h1 (BB.At.base hP ρN sh' r2J h1J-pf cJ' h1)

  module FinalD (t : (j : W.ℕᵉ) → D.R1D j) = FinalC hP ρN sh' r2J h1 (D.cenD t)
