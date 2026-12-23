{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- At every level above the lowest, a cone related to c by the data through θ
-- has at σ the label that the tower reads for c at θ ⊙ σ.
--
-- This is Keep at the label faces, at the states that the recursion builds
-- (Relations.Hypotheses.stateOf).
--
--   At1.kD₀   the statement KeepDG of Keep.Step01 at level 1;
--   AtS.kDS   the same at level 2 + j.
--
-- Both combine Keep.Step04 (the tower's labels are those of
-- Assembly.ConeStep.LvlS j) with Keep.Step03 (the data through θ keep the
-- labels), for the family DG := Relations.Hypotheses.DGat (1 + j).
------------------------------------------------------------------------

module Cayley.Comparison.Coherence.NextLevel.Step04 where

open import Cayley.Foundations.Prelude
import Cayley.Correctness.Translation.Words as W
import Cayley.Comparison.DependentSide.Tower as DepN
open DepN using (suc ; Thᵉ ; _⊙ᵉ_)
open import Cayley.Instances.SemiSimplicialTypes using (fzero)
open import Cayley.Comparison.DependentSide.ThinningProducts using (⌜_⌝)
open import Cayley.Comparison.Assembly.TowerHypotheses using (HypP ; hρ ; dim ; dimN)
open import Cayley.Comparison.Assembly.ConeStepBase using (R1N)
open import Cayley.Comparison.Assembly.Interface using (StepP ; StepS ; _≤ᵉ_ ; ≤r ; ≤p ; fstᵉ ; sndᵉ)
import Cayley.Comparison.Assembly.Tower.Inputs as Fill
open import Cayley.Comparison.Assembly.Joint.FaceModel using (H1J)
open import Cayley.Comparison.Assembly.Joint.Split using (R2J)
open import Cayley.Comparison.Assembly.Joint.LayeredRelation using (CJ)
open import Cayley.Comparison.Assembly.ConeStepFields using (module KI)
import Cayley.Comparison.Assembly.Tower.InputsBuilt as KC
open import Cayley.Comparison.Coherence.Relations.Step06 using (State)
import Cayley.Comparison.Coherence.Relations.Hypotheses as Br
import Cayley.Comparison.Coherence.Transfer.Step08 as PW1
import Cayley.Comparison.Coherence.Keep.Step01 as Kp0
import Cayley.Comparison.Coherence.Keep.Step03 as Kp3
import Cayley.Comparison.Coherence.Keep.Step04 as Kp4

module Inst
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

  -- Level 2 + j: the state stateOf (2 + j) ho is Ph2.next at level 1 + j.
  module AtS (j : W.ℕᵉ) (ho : KC.HypsO hP ρN sh' r2J h1J cJ h1 (W.suc (W.suc (W.suc j)))) where

    private
      J = W.suc j
      P  = PW1.Diag.Pj hP ρN sh' r2J h1J cJ h1 base J (fstᵉ ho)
      S  = PW1.Diag.Sj hP ρN sh' r2J h1J cJ h1 base J (fstᵉ ho) (sndᵉ ho)
      P' = PW1.Diag.Pj hP ρN sh' r2J h1J cJ h1 base (W.suc J) ho

    module K0 = Kp0.At (dim (W.suc J)) (Br.twr' hP ρN sh' r2J h1J cJ h1 base J (fstᵉ ho)) P S (Br.stateOf hP ρN sh' r2J h1J cJ h1 base J (fstᵉ ho))

    kDS : (L'' : StepP.C' P') (n : DepN.ℕᵉ) (h : suc (suc (dim (W.suc J))) ≤ᵉ n) (θ : Thᵉ (suc (suc (dim (W.suc J)))) (suc n))
          (c : StepS.CS' S (StepP.pL P' L'') n (≤p h)) (z : StepS.CS' S (StepP.pL P' L'') (suc (dim (W.suc J))) ≤r)
        → Br.DGat hP ρN sh' r2J h1J cJ h1 base (W.suc J) L'' n h θ c z → (σ : Thᵉ (suc (dim (W.suc J))) (suc (suc (dim (W.suc J)))))
        → K0.labS (StepP.pL P' L'') (suc (dim (W.suc J))) ≤r z σ ≡ K0.labS (StepP.pL P' L'') n (≤p h) c (θ ⊙ᵉ σ)
    kDS L'' n h θ c z d σ =
        Kp4.AtFill.splitJS hP ρN (KC.sh hP ρN sh' r2J h1J cJ h1) r2J h1J cJ (KC.Kθ hP ρN sh' r2J h1J cJ h1)
                           (KC.ffl hP ρN sh' r2J h1J cJ h1) (KC.dE hP ρN sh' r2J h1J cJ h1) j
                           (KC.conv hP ρN sh' r2J h1J cJ h1 (W.suc J) (fstᵉ ho))
                           (KC.cenConv hP ρN sh' r2J h1J cJ h1 (W.suc J) (KC.conv hP ρN sh' r2J h1J cJ h1 (W.suc J) (fstᵉ ho)) (sndᵉ ho))
                           (StepP.pL P' L'') (suc (dim (W.suc J))) ≤r z ⌜ σ ⌝
      ∙ Kp3.AtDG.keepDG J (hP J) (ρN J) (hP (W.suc J)) (ρN (W.suc J)) (hρ (hP (W.suc (W.suc J)))) (ρN (W.suc (W.suc J)))
                        (dim (W.suc J)) (dimN (W.suc J)) (dimN (W.suc (W.suc J)))
                        (KC.sh hP ρN sh' r2J h1J cJ h1 J) (KC.sh hP ρN sh' r2J h1J cJ h1 (W.suc J)) L'' h θ
                        c z (fst d fzero) σ
      ∙ sym (Kp4.AtFill.splitJS hP ρN (KC.sh hP ρN sh' r2J h1J cJ h1) r2J h1J cJ (KC.Kθ hP ρN sh' r2J h1J cJ h1)
                                (KC.ffl hP ρN sh' r2J h1J cJ h1) (KC.dE hP ρN sh' r2J h1J cJ h1) j
                                (KC.conv hP ρN sh' r2J h1J cJ h1 (W.suc J) (fstᵉ ho))
                                (KC.cenConv hP ρN sh' r2J h1J cJ h1 (W.suc J) (KC.conv hP ρN sh' r2J h1J cJ h1 (W.suc J) (fstᵉ ho)) (sndᵉ ho))
                                (StepP.pL P' L'') n (≤p h) c ⌜ θ ⊙ᵉ σ ⌝)

  -- Level 1: the state stateOf 1 ho is Ph2.next at level 0 (over the
  -- joint's state).
  module At1 (ho : KC.HypsO hP ρN sh' r2J h1J cJ h1 (W.suc (W.suc W.zero))) where

    private
      J = W.zero
      P  = PW1.Diag.Pj hP ρN sh' r2J h1J cJ h1 base J (fstᵉ ho)
      S  = PW1.Diag.Sj hP ρN sh' r2J h1J cJ h1 base J (fstᵉ ho) (sndᵉ ho)
      P' = PW1.Diag.Pj hP ρN sh' r2J h1J cJ h1 base (W.suc J) ho

    module K0 = Kp0.At (dim (W.suc J)) (Br.twr' hP ρN sh' r2J h1J cJ h1 base J (fstᵉ ho)) P S (Br.stateOf hP ρN sh' r2J h1J cJ h1 base J (fstᵉ ho))

    kD₀ : (L'' : StepP.C' P') (n : DepN.ℕᵉ) (h : suc (suc (dim (W.suc J))) ≤ᵉ n) (θ : Thᵉ (suc (suc (dim (W.suc J)))) (suc n))
          (c : StepS.CS' S (StepP.pL P' L'') n (≤p h)) (z : StepS.CS' S (StepP.pL P' L'') (suc (dim (W.suc J))) ≤r)
        → Br.DGat hP ρN sh' r2J h1J cJ h1 base (W.suc J) L'' n h θ c z → (σ : Thᵉ (suc (dim (W.suc J))) (suc (suc (dim (W.suc J)))))
        → K0.labS (StepP.pL P' L'') (suc (dim (W.suc J))) ≤r z σ ≡ K0.labS (StepP.pL P' L'') n (≤p h) c (θ ⊙ᵉ σ)
    kD₀ L'' n h θ c z d σ =
        Kp4.AtFill.splitJ₀ hP ρN (KC.sh hP ρN sh' r2J h1J cJ h1) r2J h1J cJ (KC.Kθ hP ρN sh' r2J h1J cJ h1)
                           (KC.ffl hP ρN sh' r2J h1J cJ h1) (KC.dE hP ρN sh' r2J h1J cJ h1)
                           (KC.conv hP ρN sh' r2J h1J cJ h1 (W.suc J) (fstᵉ ho))
                           (KC.cenConv hP ρN sh' r2J h1J cJ h1 (W.suc J) (KC.conv hP ρN sh' r2J h1J cJ h1 (W.suc J) (fstᵉ ho)) (sndᵉ ho))
                           (StepP.pL P' L'') (suc (dim (W.suc J))) ≤r z ⌜ σ ⌝
      ∙ Kp3.AtDG.keepDG J (hP J) (ρN J) (hP (W.suc J)) (ρN (W.suc J)) (hρ (hP (W.suc (W.suc J)))) (ρN (W.suc (W.suc J)))
                        (dim (W.suc J)) (dimN (W.suc J)) (dimN (W.suc (W.suc J)))
                        (KC.sh hP ρN sh' r2J h1J cJ h1 J) (KC.sh hP ρN sh' r2J h1J cJ h1 (W.suc J)) L'' h θ
                        c z (fst d fzero) σ
      ∙ sym (Kp4.AtFill.splitJ₀ hP ρN (KC.sh hP ρN sh' r2J h1J cJ h1) r2J h1J cJ (KC.Kθ hP ρN sh' r2J h1J cJ h1)
                                (KC.ffl hP ρN sh' r2J h1J cJ h1) (KC.dE hP ρN sh' r2J h1J cJ h1)
                                (KC.conv hP ρN sh' r2J h1J cJ h1 (W.suc J) (fstᵉ ho))
                                (KC.cenConv hP ρN sh' r2J h1J cJ h1 (W.suc J) (KC.conv hP ρN sh' r2J h1J cJ h1 (W.suc J) (fstᵉ ho)) (sndᵉ ho))
                                (StepP.pL P' L'') n (≤p h) c ⌜ θ ⊙ᵉ σ ⌝)
