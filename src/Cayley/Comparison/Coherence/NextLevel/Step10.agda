{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- At the joint, the relation for the lowest instance of (C) splits, so the
-- strict restriction satisfies it.
--
-- The proof is the induction step once more, one level below the first one.
-- There the relation is equality with the strict restriction, for which
-- there is nothing to prove.
--
-- Gen, one level below any next State Ph2.next k T P S st, over the next
-- level's data P', (C)'s family DG there with contractible totals icDG, Keep
-- at its label faces kD, and its dependence on the lower part of the data
-- alone (dgFac):
--
--   RIp0, R1p0  the relation one level down: the path relation of the
--               tables, with R(·, 1) given by refl;
--   RIj         the same with its triangles (Step06.full);
--   InvLF, icLF the next level's relation in the label-face presentation
--               (Keep.Step01.At.LFK: DG at the label faces, the next
--               tables' path relation above, NextLevel.Step05.Gen), and its
--               totals (GenIC, NextLevel.Step03's icLF over abstract data);
--   kpT         Keep on the tables (Step05.Gen.kpT over kD);
--   rs          the relation splits (Transfer.Step05.At.WithRI'.rsP2);
--   RIn, r1n    the next level's relation in the form of Step06, and R(·, 1)
--               for it from rs (Step06.AtState0.Up0.step0);
--   RI₆, r1₆    the same relation as NextLevel.Step08.Gen spells it over
--               Ph2.next, and r1n at that spelling (on the nose).
--
-- AtJt: Gen at the joint (T₂ of Assembly.Degrees01, st₂ of Relations.Step07,
-- the tower's P₂J, and the joint's StepS), with DG := DGat 0, icDG by Step02
-- at level 0, kD by Step09, and dgFac by Transfer.Step07 at 0.  So G.r1₆ is
-- R(0, 1) for the lowest relation of Step08.
------------------------------------------------------------------------

module Cayley.Comparison.Coherence.NextLevel.Step10 where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences using (Σ-base)
open import Cayley.Foundations.IteratedIdentity using (contr-≃)
import Cayley.Correctness.Translation.Words as W
import Cayley.Comparison.DependentSide.Tower as DepN
open DepN using (ℕᵉ ; suc ; Thᵉ)
open import Cayley.Comparison.Assembly.Interface using (StepP ; StepS ; StepSᵀ ; Tower ; Cᵀ ; CSᵀ ; _≤ᵉ_ ; ≤r ; ≤s ; ≤p ; _,ᵉ_ ; fstᵉ)
open import Cayley.Comparison.Assembly.TowerHypotheses using (HypP ; hρ ; dim ; dimN)
open import Cayley.Comparison.Assembly.ConeStepBase using (R1N)
import Cayley.Comparison.Assembly.Tower.Inputs as Fill
open import Cayley.Comparison.Assembly.Joint.FaceModel using (H1J)
open import Cayley.Comparison.Assembly.Joint.Split using (R2J)
open import Cayley.Comparison.Assembly.Joint.LayeredRelation using (CJ)
open import Cayley.Comparison.Assembly.Degrees01 using (T₂)
import Cayley.Comparison.Assembly.Joint.Tower as Tw
open import Cayley.Comparison.Assembly.ConeStepFields using (module KI)
import Cayley.Comparison.Assembly.Tower.InputsBuilt as KC
open import Cayley.Comparison.Coherence.Relations.Step06 using (State ; module Ph2)
import Cayley.Comparison.Coherence.Relations.Step07 as BB
import Cayley.Comparison.Coherence.Relations.Hypotheses as Br
import Cayley.Comparison.Coherence.Relations.Step03 as IdG
import Cayley.Comparison.Coherence.Transfer.Step04 as W0
import Cayley.Comparison.Coherence.Transfer.Step08 as PW1
import Cayley.Comparison.Coherence.Keep.Step01 as Kp0
import Cayley.Comparison.Coherence.Transfer.Step05 as P2b
import Cayley.Comparison.Coherence.Transfer.Step06 as P2c
import Cayley.Comparison.Coherence.Transfer.Step07 as P2d
import Cayley.Comparison.Coherence.NextLevel.Step02 as IC0
import Cayley.Comparison.Coherence.NextLevel.Step05 as IC2
import Cayley.Comparison.Coherence.NextLevel.Step06 as IC3
import Cayley.Comparison.Coherence.NextLevel.Step08 as IC6
import Cayley.Comparison.Coherence.NextLevel.Step09 as Jt0

------------------------------------------------------------------------
-- Generic over Keep.Step01.At's parameters (stated at the joint's
-- concrete tables, icG's Σ-base along toA' took 121 s and 15 GB;
-- generic and applied, it is cheap): the totals of the label-face
-- presentation with the tables' path relation above, from (C)'s
-- contractible totals on the tower's cones (NextLevel.Step03's icLF).

module GenIC (k : ℕᵉ) (T : Tower k) (P : StepP k (Cᵀ k T) (CSᵀ k T)) (S : StepSᵀ k (T ,ᵉ P)) (st : State k T)
             (C'' : Set₁) (pL' : C'' → StepP.C' P)
             (DG : (L'' : C'') (n : ℕᵉ) (h : suc (suc k) ≤ᵉ n) (θ : Thᵉ (suc (suc k)) (suc n))
                 → StepS.CS' S (pL' L'') n (≤p h) → StepS.CS' S (pL' L'') (suc k) ≤r → Set)
             (icDG : (L'' : C'') (n : ℕᵉ) (h : suc (suc k) ≤ᵉ n) (θ : Thᵉ (suc (suc k)) (suc n))
                     (c : StepS.CS' S (pL' L'') n (≤p h))
                   → isContr (Σ (StepS.CS' S (pL' L'') (suc k) ≤r) (DG L'' n h θ c))) where

  CS₊ : StepP.C' P → (n : ℕᵉ) → suc k ≤ᵉ n → Set
  CS₊ = Kp0.At.CS₊ k T P S st

  InvP = IC2.Gen.InvP k T P S st C'' pL' DG

  InvLF : (L'' : C'') {m n : ℕᵉ} (ψ : Thᵉ (suc m) (suc n)) (hm : suc k ≤ᵉ m) (hn : suc k ≤ᵉ n)
        → CS₊ (pL' L'') n hn → CS₊ (pL' L'') m hm → Set
  InvLF = Kp0.At.LFK.LF.Inv k T P S st C'' pL' DG (λ L'' → InvP (pL' L''))

  icG : (L'' : C'') {n : ℕᵉ} (h : suc (suc k) ≤ᵉ n) (θ : Thᵉ (suc (suc k)) (suc n)) (c : CS₊ (pL' L'') n (≤p h))
      → isContr (Σ (CS₊ (pL' L'') (suc k) ≤r)
                   (λ z → DG L'' n h θ (inv (Kp0.At.toA' k T P S st (pL' L'') n (≤p h)) c)
                                       (inv (Kp0.At.toA' k T P S st (pL' L'') (suc k) ≤r) z)))
  icG L'' {n} h θ c =
    contr-≃ (Σ-base (≃-sym (Kp0.At.toA' k T P S st (pL' L'') (suc k) ≤r))
                    (DG L'' n h θ (inv (Kp0.At.toA' k T P S st (pL' L'') n (≤p h)) c)))
            (icDG L'' n h θ (inv (Kp0.At.toA' k T P S st (pL' L'') n (≤p h)) c))

  icLF : (L'' : C'') {m n : ℕᵉ} (θ : Thᵉ (suc m) (suc n)) (hm : suc k ≤ᵉ m) (hn : suc k ≤ᵉ n)
         (c : CS₊ (pL' L'') n hn)
       → isContr (Σ (CS₊ (pL' L'') m hm) (InvLF L'' θ hm hn c))
  icLF L'' θ ≤r ≤r c = singl-contr (Ph2.O.restr' k T P S st (pL' L'') θ ≤r ≤r c)
  icLF L'' {n = suc n} θ ≤r (≤s hn) c =
    icG L'' (IdG.up hn) θ (IdG.trˢ (CS₊ (pL' L'') (suc n)) (IdG.pu hn) c)
  icLF L'' θ (≤s hm) hn c = IC2.Gen.icP k T P S st C'' pL' DG L'' θ hm hn c

------------------------------------------------------------------------
-- The step one level down, generic over a level k of any tower, its
-- StepP P and StepS S, any State st, the next level's data P', (C)'s
-- family DG there with contractible totals, Keep at its label faces,
-- and (P1) for it.  (Stated at the joint's concrete spelling, the
-- junction with NextLevel.Step08's relation ran past 100 s: the two spellings
-- of the base State's toA were compared by evaluating the joint's
-- split; here they meet at abstract S.)

module Gen (k : ℕᵉ) (T : Tower k) (P : StepP k (Cᵀ k T) (CSᵀ k T)) (S : StepSᵀ k (T ,ᵉ P)) (st : State k T)
           (P' : StepP (suc k) (Cᵀ (suc k) ((T ,ᵉ P) ,ᵉ S)) (CSᵀ (suc k) ((T ,ᵉ P) ,ᵉ S)))
           (DG : (L'' : StepP.C' P') (n : ℕᵉ) (h : suc (suc k) ≤ᵉ n) (θ : Thᵉ (suc (suc k)) (suc n))
               → StepS.CS' S (StepP.pL P' L'') n (≤p h) → StepS.CS' S (StepP.pL P' L'') (suc k) ≤r → Set)
           (icDG : (L'' : StepP.C' P') (n : ℕᵉ) (h : suc (suc k) ≤ᵉ n) (θ : Thᵉ (suc (suc k)) (suc n))
                   (c : StepS.CS' S (StepP.pL P' L'') n (≤p h))
                 → isContr (Σ (StepS.CS' S (StepP.pL P' L'') (suc k) ≤r) (DG L'' n h θ c)))
           (kD : Kp0.At.LFK.KeepDG k T P S st (StepP.C' P') (StepP.pL P') DG
                   (λ L'' → IC2.Gen.InvP k T P S st (StepP.C' P') (StepP.pL P') DG (StepP.pL P' L'')))
           (dgFac : (L''₁ L''₂ : StepP.C' P') (q : StepP.pL P' L''₁ ≡ StepP.pL P' L''₂) (n : ℕᵉ) (h : suc (suc k) ≤ᵉ n)
                    (θ : Thᵉ (suc (suc k)) (suc n)) (c : StepS.CS' S (StepP.pL P' L''₁) n (≤p h))
                    (z : StepS.CS' S (StepP.pL P' L''₁) (suc k) ≤r)
                  → DG L''₁ n h θ c z
                  → DG L''₂ n h θ (tr (λ L' → StepS.CS' S L' n (≤p h)) q c) (tr (λ L' → StepS.CS' S L' (suc k) ≤r) q z))
  where

  open W0.AtState k T st P using (CSΛ ; restrΛ)

  ----------------------------------------------------------------------
  -- The simplicial model one level down: the path relation, R = refl.

  RIp0 : IC3.Route0 k CSΛ
  RIp0 = record { Inv = λ L θ hm hn c c' → restrΛ L θ hm hn c ≡ c'
                ; ic  = λ L θ hm hn c → singl-contr (restrΛ L θ hm hn c) }

  R1p0 : IC3.AtState0.R1T0 k T st P RIp0
  R1p0 L θ hm hn c = refl

  RIj : W0.Route1 k CSΛ
  RIj = IC3.AtState0.fullS k T st P RIp0 R1p0

  ----------------------------------------------------------------------
  -- The next level's relation and its totals.

  CS₊ : StepP.C' P → (n : ℕᵉ) → suc k ≤ᵉ n → Set
  CS₊ = Kp0.At.CS₊ k T P S st

  InvP = IC2.Gen.InvP k T P S st (StepP.C' P') (StepP.pL P') DG

  InvLF : (L'' : StepP.C' P') {m n : ℕᵉ} (ψ : Thᵉ (suc m) (suc n)) (hm : suc k ≤ᵉ m) (hn : suc k ≤ᵉ n)
        → CS₊ (StepP.pL P' L'') n hn → CS₊ (StepP.pL P' L'') m hm → Set
  InvLF = Kp0.At.LFK.LF.Inv k T P S st (StepP.C' P') (StepP.pL P') DG (λ L'' → InvP (StepP.pL P' L''))

  icLF : (L'' : StepP.C' P') {m n : ℕᵉ} (θ : Thᵉ (suc m) (suc n)) (hm : suc k ≤ᵉ m) (hn : suc k ≤ᵉ n)
         (c : CS₊ (StepP.pL P' L'') n hn)
       → isContr (Σ (CS₊ (StepP.pL P' L'') m hm) (InvLF L'' θ hm hn c))
  icLF = GenIC.icLF k T P S st (StepP.C' P') (StepP.pL P') DG icDG

  ----------------------------------------------------------------------
  -- Keep, (P1), and RS one level down.

  kpT : Kp0.At.LFK.KeepT k T P S st (StepP.C' P') (StepP.pL P') DG (λ L'' → InvP (StepP.pL P' L''))
  kpT = IC2.Gen.kpT k T P S st (StepP.C' P') (StepP.pL P') DG kD

  fac = P2c.LFfac.fac k T P S st (StepP.C' P') (StepP.pL P') DG InvP dgFac

  rs : P2b.At.WithRI'.RSTy' k T st P RIj R1p0 (StepP.C' P') (StepP.peel P') InvLF icLF kpT fac
  rs = P2b.At.WithRI'.rsP2 k T st P RIj R1p0 (StepP.C' P') (StepP.peel P') InvLF icLF kpT fac

  ----------------------------------------------------------------------
  -- R(·, 1) for the next level's relation, from RS one level down.

  CSu = W0.AtState.WithR.Up.CS₊ k T st P RIj R1p0 S P'
  restru = W0.AtState.WithR.Up.restr₊ k T st P RIj R1p0 S P'

  RIn : IC3.Route0 (suc k) CSu
  RIn = record { Inv = InvLF ; ic = icLF }

  r1n : IC3.R1Ty0 (suc k) CSu restru RIn
  r1n = IC3.AtState0.Up0.step0 k T st P RIp0 R1p0 S P' RIn rs

  -- The same at NextLevel.Step08.Gen's relation over the next State (the
  -- two spellings agree on the nose; only Inv is read).
  RI₆ : IC3.Route0 (suc k) (W0.AtState.CSΛ (suc k) ((T ,ᵉ P) ,ᵉ S) (Ph2.next k T P S st) P')
  RI₆ = IC6.Gen.RI₀ (suc k) ((T ,ᵉ P) ,ᵉ S) (Ph2.next k T P S st) P' DG icDG

  r1₆ : IC3.AtState0.R1T0 (suc k) ((T ,ᵉ P) ,ᵉ S) (Ph2.next k T P S st) P' RI₆
  r1₆ = r1n

------------------------------------------------------------------------
-- At the joint (level 0's data P' = Coherence.Transfer.Step08.Diag.Pj 0 ho,
-- any ho): RS(−1, 1) and R(0, 1).

module AtJt
  (hP : (j : W.ℕᵉ) → HypP j)
  (ρN : (j : W.ℕᵉ) → R1N j)
  (sh' : (j : W.ℕᵉ) → KI.SplitHyp' j (hP j) (ρN j) (hρ (hP (W.suc j))) (ρN (W.suc j)) (dim (W.suc j)) (dimN (W.suc j)))
  (r2J : R2J) (h1J : H1J) (cJ : CJ hP)
  (h1 : (j : W.ℕᵉ) → KI.WithS.H1Hyp j (hP j) (ρN j) (hρ (hP (W.suc j))) (ρN (W.suc j)) (dim (W.suc j)) (dimN (W.suc j)) (sh' j))
  (ho : KC.HypsO hP ρN sh' r2J h1J cJ h1 (W.suc W.zero))
  where

  base = BB.At.base hP ρN sh' r2J h1J cJ h1

  -- the joint's StepS, spelled as base spells it
  Sjt : StepSᵀ (dim W.zero) (T₂ ,ᵉ Tw.P₂J hP)
  Sjt = fstᵉ (Fill.joint hP ρN (KC.sh hP ρN sh' r2J h1J cJ h1) r2J h1J cJ (KC.Kθ hP ρN sh' r2J h1J cJ h1)
                         (KC.ffl hP ρN sh' r2J h1J cJ h1) (KC.dE hP ρN sh' r2J h1J cJ h1))

  P₀ = PW1.Diag.Pj hP ρN sh' r2J h1J cJ h1 base W.zero ho

  DG₀ = Br.DGat hP ρN sh' r2J h1J cJ h1 base W.zero

  icDG₀ : (L'' : StepP.C' P₀) (n : ℕᵉ) (h : suc (suc (dim W.zero)) ≤ᵉ n) (θ : Thᵉ (suc (suc (dim W.zero))) (suc n))
          (c : StepS.CS' Sjt (StepP.pL P₀ L'') n (≤p h))
        → isContr (Σ (StepS.CS' Sjt (StepP.pL P₀ L'') (suc (dim W.zero)) ≤r) (DG₀ L'' n h θ c))
  icDG₀ L'' n h θ c =
    IC0.G.icDG W.zero (hP W.zero) (ρN W.zero) (hρ (hP (W.suc W.zero))) (ρN (W.suc W.zero))
               (dim (W.suc W.zero)) (dimN (W.suc W.zero)) (sh' W.zero) (h1 W.zero) L'' h θ c

  module G = Gen (dim W.zero) T₂ (Tw.P₂J hP) Sjt BB.st₂ P₀ DG₀ icDG₀
                 (Jt0.AtJt.kDJ hP ρN sh' r2J h1J cJ h1 base)
                 (P2d.Inst.AtJ.dgFac hP ρN sh' r2J h1J cJ h1 base W.zero)
