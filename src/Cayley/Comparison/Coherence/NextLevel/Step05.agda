{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- At every level above the lowest, a relation for (C) is built that keeps
-- labels, depends only on the lower part of the data, and splits.
--
-- At the faces that carry labels, the relation is (C)'s own family.  Above
-- them it is equality with the strict restriction of the tables, so that
-- nothing has to be proved there.
--
-- Transfer.Step05 is generic in the relation above the label faces: it needs
-- only contractible total spaces, Keep, and the dependence on the lower part
-- of the data alone.  The path relation of the next level's tables
-- (Relations.Step06.Ph2.O.restr') is built over the lower data, so the last
-- condition holds for it by construction:
--
--   InvP, icP   restr' ψ y ≡ y', with singleton totals;
--   InvLF, icLF Keep.Step01's label-face presentation (DG := DGat (J+1)
--               at the label faces) with InvP above, and its totals
--               (NextLevel.Step03: (H1) at the label faces);
--   kH, kpT     Keep above the label faces from labT-restr' (no top-data
--               equation), on the tables by Keep.Step01's keepLF, over Keep
--               at the label faces (kDS at J = 1 + j, kD₁ at J = 0: Step04's
--               kDS and kD₀);
--   rs          RS(J, 1), the splitting of the relation, over any relation
--               RI of level J and R(J, 1), in the statement of
--               Transfer.Step05, given Keep at the label faces (so at a
--               variable J: Step07).
--
-- Keep's chain (readT, the path, labT-restr') is stated generically (Gen,
-- over Keep.Step01.At's parameters) and then applied, since stating it at
-- the instance is slow to check.
------------------------------------------------------------------------

module Cayley.Comparison.Coherence.NextLevel.Step05 where

open import Cayley.Foundations.Prelude
import Cayley.Correctness.Translation.Words as W
import Cayley.Comparison.DependentSide.Tower as DepN
open DepN using (suc ; Thᵉ ; _⊙ᵉ_)
open import Cayley.Comparison.Assembly.TowerHypotheses using (HypP ; hρ ; dim ; dimN)
open import Cayley.Comparison.Assembly.ConeStepBase using (R1N)
open import Cayley.Comparison.Assembly.Interface using (StepP ; StepS ; StepSᵀ ; Tower ; Cᵀ ; CSᵀ ; _,ᵉ_ ; _≤ᵉ_ ; ≤r ; ≤s ; ≤p ; fstᵉ ; sndᵉ)
import Cayley.Comparison.Assembly.Tower.Inputs as Fill
open import Cayley.Comparison.Assembly.Joint.FaceModel using (H1J)
open import Cayley.Comparison.Assembly.Joint.Split using (R2J)
open import Cayley.Comparison.Assembly.Joint.LayeredRelation using (CJ)
open import Cayley.Comparison.Assembly.ConeStepFields using (module KI)
import Cayley.Comparison.Assembly.Tower.InputsBuilt as KC
open import Cayley.Comparison.Coherence.Relations.Step06 using (State ; module Ph2)
import Cayley.Comparison.Coherence.Relations.Hypotheses as Br
import Cayley.Comparison.Coherence.Transfer.Step04 as W0
import Cayley.Comparison.Coherence.Transfer.Step08 as PW1
import Cayley.Comparison.Coherence.Keep.Step01 as Kp0
import Cayley.Comparison.Coherence.NextLevel.Step04 as Kp5
import Cayley.Comparison.Coherence.Transfer.Step05 as P2b
import Cayley.Comparison.Coherence.Transfer.Step06 as P2c
import Cayley.Comparison.Coherence.Transfer.Step07 as P2d
import Cayley.Comparison.Coherence.NextLevel.Step03 as IC1

------------------------------------------------------------------------
-- Generic over Keep.Step01.At's parameters (a level k of any tower, its
-- StepP P and StepS S, any State st, the next level's data C'' over
-- pL', and (C)'s family DG): the path relation above the label faces
-- and its Keep.  (Stated at the instance, Keep's chain of readT,
-- labT-restr' and the path ran past 100 s; generic, it is cheap.)

module Gen (k : DepN.ℕᵉ) (T : Tower k) (P : StepP k (Cᵀ k T) (CSᵀ k T)) (S : StepSᵀ k (T ,ᵉ P)) (st : State k T)
           (C'' : Set₁) (pL' : C'' → StepP.C' P)
           (DG : (L'' : C'') (n : DepN.ℕᵉ) (h : suc (suc k) ≤ᵉ n) (θ : Thᵉ (suc (suc k)) (suc n))
               → StepS.CS' S (pL' L'') n (≤p h) → StepS.CS' S (pL' L'') (suc k) ≤r → Set) where

  open Kp0.At k T P S st using (CS₊ ; labT ; readT ; labT-restr')

  InvP : (L' : StepP.C' P) {m n : DepN.ℕᵉ} (θ : Thᵉ (suc (suc m)) (suc n)) (hm : suc k ≤ᵉ m) (hn : suc k ≤ᵉ n)
       → CS₊ L' n hn → CS₊ L' (suc m) (≤s hm) → Set
  InvP L' θ hm hn y y' = Ph2.O.restr' k T P S st L' θ (≤s hm) hn y ≡ y'

  icP : (L'' : C'') {m n : DepN.ℕᵉ} (θ : Thᵉ (suc (suc m)) (suc n)) (hm : suc k ≤ᵉ m) (hn : suc k ≤ᵉ n)
        (c : CS₊ (pL' L'') n hn)
      → isContr (Σ (CS₊ (pL' L'') (suc m) (≤s hm)) (InvP (pL' L'') θ hm hn c))
  icP L'' θ hm hn c = singl-contr (Ph2.O.restr' k T P S st (pL' L'') θ (≤s hm) hn c)

  -- The tables' restriction keeps the labels.
  -- (outer arguments before the path)
  keepR : (L' : StepP.C' P) {m n : DepN.ℕᵉ} (ψ : Thᵉ (suc m) (suc n)) (hm : suc k ≤ᵉ m) (hn : suc k ≤ᵉ n)
          (σ : Thᵉ (suc k) (suc m)) (y : CS₊ L' n hn) (y' : CS₊ L' m hm) → Ph2.O.restr' k T P S st L' ψ hm hn y ≡ y'
        → labT L' y' σ ≡ labT L' y (ψ ⊙ᵉ σ)
  keepR L' ψ hm hn σ y .(Ph2.O.restr' k T P S st L' ψ hm hn y) refl = labT-restr' L' ψ hm hn y σ

  kH : Kp0.At.LFK.KeepH k T P S st C'' pL' DG (λ L'' → InvP (pL' L''))
  kH L'' {m} {n} ψ hm hn y y' u σ =
      sym (readT (pL' L'') (suc m) (≤s hm) y' σ)
    ∙ keepR (pL' L'') ψ (≤s hm) hn σ y y' u
    ∙ readT (pL' L'') n hn y (ψ ⊙ᵉ σ)

  kpT : Kp0.At.LFK.KeepDG k T P S st C'' pL' DG (λ L'' → InvP (pL' L''))
      → Kp0.At.LFK.KeepT k T P S st C'' pL' DG (λ L'' → InvP (pL' L''))
  kpT kD = Kp0.At.LFK.keepLF k T P S st C'' pL' DG (λ L'' → InvP (pL' L'')) kD kH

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

  -- At level 1 + J (any J; NextLevel.Step03.Inst.AtJ's frame).
  module AtJ (J : W.ℕᵉ) (ho : KC.HypsO hP ρN sh' r2J h1J cJ h1 (W.suc (W.suc J))) where

    k : DepN.ℕᵉ
    k = dim (W.suc J)

    T = Br.twr' hP ρN sh' r2J h1J cJ h1 base J (fstᵉ ho)
    st = Br.stateOf hP ρN sh' r2J h1J cJ h1 base J (fstᵉ ho)
    P  = PW1.Diag.Pj hP ρN sh' r2J h1J cJ h1 base J (fstᵉ ho)
    S  = PW1.Diag.Sj hP ρN sh' r2J h1J cJ h1 base J (fstᵉ ho) (sndᵉ ho)
    P' = PW1.Diag.Pj hP ρN sh' r2J h1J cJ h1 base (W.suc J) ho

    DG = Br.DGat hP ρN sh' r2J h1J cJ h1 base (W.suc J)

    CS₊ : StepP.C' P → (n : DepN.ℕᵉ) → suc k ≤ᵉ n → Set
    CS₊ = Kp0.At.CS₊ k T P S st

    -- The path relation above the label faces (Gen).
    InvP = Gen.InvP k T P S st (StepP.C' P') (StepP.pL P') DG
    icP  = Gen.icP k T P S st (StepP.C' P') (StepP.pL P') DG

    -- The simplicial model's level-(J+1) relation and its totals.
    InvLF : (L'' : StepP.C' P') {m n : DepN.ℕᵉ} (ψ : Thᵉ (suc m) (suc n)) (hm : suc k ≤ᵉ m) (hn : suc k ≤ᵉ n)
          → CS₊ (StepP.pL P' L'') n hn → CS₊ (StepP.pL P' L'') m hm → Set
    InvLF = Kp0.At.LFK.LF.Inv k T P S st (StepP.C' P') (StepP.pL P') DG (λ L'' → InvP (StepP.pL P' L''))

    icLF : (L'' : StepP.C' P') {m n : DepN.ℕᵉ} (θ : Thᵉ (suc m) (suc n)) (hm : suc k ≤ᵉ m) (hn : suc k ≤ᵉ n)
           (c : CS₊ (StepP.pL P' L'') n hn)
         → isContr (Σ (CS₊ (StepP.pL P' L'') m hm) (InvLF L'' θ hm hn c))
    icLF = IC1.Inst.AtJ.WithH.icLF hP ρN sh' r2J h1J cJ h1 base J ho InvP icP

    -- The label faces' reading.
    lf = Kp0.At.LFK.lfK k T P S st (StepP.C' P') (StepP.pL P') DG (λ L'' → InvP (StepP.pL P' L''))

    -- (P1).
    fac = P2c.LFfac.fac k T P S st (StepP.C' P') (StepP.pL P') DG InvP
                        (P2d.Inst.AtJ.dgFac hP ρN sh' r2J h1J cJ h1 base (W.suc J))

    -- Keep at the label faces (NextLevel.Step04: kD₀ at J = 0, kDS at J = 1 + j).
    KeepDG : SSet₁
    KeepDG = Kp0.At.LFK.KeepDG k T P S st (StepP.C' P') (StepP.pL P') DG (λ L'' → InvP (StepP.pL P' L''))

    module WithKD (kD : KeepDG) where

      -- Keep on the tables.
      kpT : Kp0.At.LFK.KeepT k T P S st (StepP.C' P') (StepP.pL P') DG (λ L'' → InvP (StepP.pL P' L''))
      kpT = Gen.kpT k T P S st (StepP.C' P') (StepP.pL P') DG kD

      -- RS(J, 1), over the simplicial model at level J and R(J, 1).
      module WithRI
        (RI : W0.Route1 k (W0.AtState.CSΛ k T st P))
        (R1 : W0.R1Ty k (W0.AtState.CSΛ k T st P) (W0.AtState.restrΛ k T st P) RI)
        where

        rs : P2b.At.WithRI'.RSTy' k T st P RI R1 (StepP.C' P') (StepP.peel P') InvLF icLF kpT fac
        rs = P2b.At.WithRI'.rsP2 k T st P RI R1 (StepP.C' P') (StepP.peel P') InvLF icLF kpT fac

  -- Keep at the label faces at the two frames.
  kDS : (j : W.ℕᵉ) (ho : KC.HypsO hP ρN sh' r2J h1J cJ h1 (W.suc (W.suc (W.suc j)))) → AtJ.KeepDG (W.suc j) ho
  kDS j ho = Kp5.Inst.AtS.kDS hP ρN sh' r2J h1J cJ h1 base j ho

  kD₁ : (ho : KC.HypsO hP ρN sh' r2J h1J cJ h1 (W.suc (W.suc W.zero))) → AtJ.KeepDG W.zero ho
  kD₁ ho = Kp5.Inst.At1.kD₀ hP ρN sh' r2J h1J cJ h1 base ho
