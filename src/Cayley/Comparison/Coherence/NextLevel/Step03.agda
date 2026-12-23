{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- The relation of the next level has contractible total spaces, given the
-- same for its part above the label faces.
--
-- The level is 1 + J, for any J; at the label faces the relation is (C)'s
-- family, and Step02 applies.
--
--   icDGat  (C)'s family Relations.Hypotheses.DGat (J + 1) has contractible
--           totals over the label cones: NextLevel.Step02.G.icDG at
--           (suc J, sh' (suc J), h1 (suc J));
--   icG     the same on the next level's tables (Σ-base, moved along toA');
--   WithH.icLF
--           the contractible total spaces of the relation of level 1 + J,
--           given separately at the label faces and above (InvLF), by the
--           cases of Relations.Step03.LabelFaces.Inv: the singleton at hm =
--           hn = ≤r, icG at the label faces, and icH above them.
------------------------------------------------------------------------

module Cayley.Comparison.Coherence.NextLevel.Step03 where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences using (Σ-base)
open import Cayley.Foundations.IteratedIdentity using (contr-≃)
import Cayley.Correctness.Translation.Words as W
import Cayley.Comparison.DependentSide.Tower as DepN
open DepN using (suc ; Thᵉ)
open import Cayley.Comparison.Assembly.TowerHypotheses using (HypP ; hρ ; dim ; dimN)
open import Cayley.Comparison.Assembly.ConeStepBase using (R1N)
open import Cayley.Comparison.Assembly.Interface using (StepP ; StepS ; _≤ᵉ_ ; ≤r ; ≤s ; ≤p ; fstᵉ ; sndᵉ)
import Cayley.Comparison.Assembly.Tower.Inputs as Fill
open import Cayley.Comparison.Assembly.Joint.FaceModel using (H1J)
open import Cayley.Comparison.Assembly.Joint.Split using (R2J)
open import Cayley.Comparison.Assembly.Joint.LayeredRelation using (CJ)
open import Cayley.Comparison.Assembly.ConeStepFields using (module KI)
import Cayley.Comparison.Assembly.Tower.InputsBuilt as KC
open import Cayley.Comparison.Coherence.Relations.Step06 using (State ; module Ph2)
import Cayley.Comparison.Coherence.Relations.Hypotheses as Br
import Cayley.Comparison.Coherence.Transfer.Step08 as PW1
import Cayley.Comparison.Coherence.Relations.Step03 as IdG
import Cayley.Comparison.Coherence.Keep.Step01 as Kp0
import Cayley.Comparison.Coherence.NextLevel.Step02 as IC0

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

  -- At level 1 + J of the instance (the next level is 2 + J's): any J,
  -- so that level 1 (J = 0, NextLevel.Step04.Inst.At1's frame) and levels
  -- 2 + j (J = 1 + j, NextLevel.Step04.Inst.AtS's) are both instances.
  module AtJ (J : W.ℕᵉ) (ho : KC.HypsO hP ρN sh' r2J h1J cJ h1 (W.suc (W.suc J))) where

    k : DepN.ℕᵉ
    k = dim (W.suc J)

    T = Br.twr' hP ρN sh' r2J h1J cJ h1 base J (fstᵉ ho)
    st = Br.stateOf hP ρN sh' r2J h1J cJ h1 base J (fstᵉ ho)
    P  = PW1.Diag.Pj hP ρN sh' r2J h1J cJ h1 base J (fstᵉ ho)
    S  = PW1.Diag.Sj hP ρN sh' r2J h1J cJ h1 base J (fstᵉ ho) (sndᵉ ho)
    P' = PW1.Diag.Pj hP ρN sh' r2J h1J cJ h1 base (W.suc J) ho

    DG = Br.DGat hP ρN sh' r2J h1J cJ h1 base (W.suc J)

    -- (C)'s contractible totals at a label face, on the tower's cones.
    icDGat : (L'' : StepP.C' P') (n : DepN.ℕᵉ) (h : suc (suc k) ≤ᵉ n) (θ : Thᵉ (suc (suc k)) (suc n))
             (c : StepS.CS' S (StepP.pL P' L'') n (≤p h))
           → isContr (Σ (StepS.CS' S (StepP.pL P' L'') (suc k) ≤r) (DG L'' n h θ c))
    icDGat L'' n h θ c =
      IC0.G.icDG (W.suc J) (hP (W.suc J)) (ρN (W.suc J)) (hρ (hP (W.suc (W.suc J)))) (ρN (W.suc (W.suc J)))
                 (dim (W.suc (W.suc J))) (dimN (W.suc (W.suc J))) (sh' (W.suc J)) (h1 (W.suc J)) L'' h θ c

    -- On the next level's tables.
    icG : (L'' : StepP.C' P') {n : DepN.ℕᵉ} (h : suc (suc k) ≤ᵉ n) (θ : Thᵉ (suc (suc k)) (suc n))
          (c : Kp0.At.CS₊ k T P S st (StepP.pL P' L'') n (≤p h))
        → isContr (Σ (Kp0.At.CS₊ k T P S st (StepP.pL P' L'') (suc k) ≤r)
                     (λ z → DG L'' n h θ (inv (Kp0.At.toA' k T P S st (StepP.pL P' L'') n (≤p h)) c)
                                         (inv (Kp0.At.toA' k T P S st (StepP.pL P' L'') (suc k) ≤r) z)))
    icG L'' {n} h θ c =
      contr-≃ (Σ-base (≃-sym (Kp0.At.toA' k T P S st (StepP.pL P' L'') (suc k) ≤r))
                      (DG L'' n h θ (inv (Kp0.At.toA' k T P S st (StepP.pL P' L'') n (≤p h)) c)))
              (icDGat L'' n h θ (inv (Kp0.At.toA' k T P S st (StepP.pL P' L'') n (≤p h)) c))

    -- The simplicial model's level-(J+1) relation in another presentation,
    -- over any InvH₀ above the label faces with contractible totals icH.
    module WithH
      (InvH₀ : (L' : StepP.C' P) {m n : DepN.ℕᵉ} (θ : Thᵉ (suc (suc m)) (suc n)) (hm : suc k ≤ᵉ m) (hn : suc k ≤ᵉ n)
             → Kp0.At.CS₊ k T P S st L' n hn → Kp0.At.CS₊ k T P S st L' (suc m) (≤s hm) → Set)
      (icH : (L'' : StepP.C' P') {m n : DepN.ℕᵉ} (θ : Thᵉ (suc (suc m)) (suc n)) (hm : suc k ≤ᵉ m) (hn : suc k ≤ᵉ n)
             (c : Kp0.At.CS₊ k T P S st (StepP.pL P' L'') n hn)
           → isContr (Σ (Kp0.At.CS₊ k T P S st (StepP.pL P' L'') (suc m) (≤s hm)) (InvH₀ (StepP.pL P' L'') θ hm hn c)))
      where

      InvLF : (L'' : StepP.C' P') {m n : DepN.ℕᵉ} (ψ : Thᵉ (suc m) (suc n)) (hm : suc k ≤ᵉ m) (hn : suc k ≤ᵉ n)
            → Kp0.At.CS₊ k T P S st (StepP.pL P' L'') n hn → Kp0.At.CS₊ k T P S st (StepP.pL P' L'') m hm → Set
      InvLF = Kp0.At.LFK.LF.Inv k T P S st (StepP.C' P') (StepP.pL P') DG (λ L'' → InvH₀ (StepP.pL P' L''))

      icLF : (L'' : StepP.C' P') {m n : DepN.ℕᵉ} (θ : Thᵉ (suc m) (suc n)) (hm : suc k ≤ᵉ m) (hn : suc k ≤ᵉ n)
             (c : Kp0.At.CS₊ k T P S st (StepP.pL P' L'') n hn)
           → isContr (Σ (Kp0.At.CS₊ k T P S st (StepP.pL P' L'') m hm) (InvLF L'' θ hm hn c))
      icLF L'' θ ≤r ≤r c = singl-contr (Ph2.O.restr' k T P S st (StepP.pL P' L'') θ ≤r ≤r c)
      icLF L'' {n = suc n} θ ≤r (≤s hn) c =
        icG L'' (IdG.up hn) θ (IdG.trˢ (Kp0.At.CS₊ k T P S st (StepP.pL P' L'') (suc n)) (IdG.pu hn) c)
      icLF L'' θ (≤s hm) hn c = icH L'' θ hm hn c
