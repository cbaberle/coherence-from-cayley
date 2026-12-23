{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- The statement that carries (C) from level to level: the strict restriction
-- of a cone to a face is related to the cone by the data through that face.
--
-- (C) says that the comparison with the dependent side commutes with
-- restriction to a face.  In the form that the assembly uses (CentreO), one
-- carries a cone to the dependent side, restricts it to a face θ there, and
-- carries it back; the result must be related to the cone by the data
-- through θ.  R1T, which we also write R(j, 1), says the same about the
-- strict restriction of the tables of Step06.  The two restrictions agree,
-- so R1T gives CentreO at every level (NextLevel.Step10).
--
-- In the names below, Fill is Assembly.Tower.Inputs, KC is
-- Assembly.Tower.InputsBuilt, and KI is Assembly.ConeStepFields.
--
--   twr' j ho      the tower at level j, over the instances ho of (C) at the
--                  levels below;
--   stateOf j ho   Step06's State along that tower (dimension dim (1 + j)):
--                  the base (the joint, a parameter) at j = 0, then Ph2.next
--                  at the step that Assembly.Tower.Inputs builds from the
--                  last instance in ho (any instance will do);
--   DGat           CentreO's family: the data through θ (KX.DG) at a
--                  cone z of the label face;
--   R1T j ho       R(j, 1) in DG form: at every L', n, h, θ, c, an
--                  element of DGat at Ph1.restrA (stateOf j ho) θ c, the
--                  table restriction read back through toA;
--   CenS, CenZ, CenC
--                  CentreO at level j in three spellings: with the
--                  comparison as Ph1 spells it, with KI's z₀, and KI's
--                  CentreO.  An element is built at CenS and converted one
--                  spelling at a time.
--
-- The clauses split j into zero and suc where the tower must reduce (twr has
-- a clause for suc zero and one for suc (suc j)).
------------------------------------------------------------------------

open import Cayley.Foundations.Prelude
import Cayley.Correctness.Translation.Words as W
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; suc ; Thᵉ ; res)
open import Cayley.Comparison.DependentSide.ThinningProducts using (⌜_⌝)
open import Cayley.Comparison.Assembly.TowerHypotheses using (HypP ; hρ ; dim ; dimN)
open import Cayley.Comparison.Assembly.ConeStepBase using (R1N ; module Lvl)
open import Cayley.Comparison.Assembly.Interface using (Tower ; e< ; eSk ; _≤ᵉ_ ; ≤r ; ≤p ; fstᵉ ; sndᵉ)
open import Cayley.Comparison.Assembly.ConeStep using (module LvlS)
import Cayley.Comparison.Assembly.Tower.Inputs as Fill
open import Cayley.Comparison.Assembly.Joint.FaceModel using (H1J)
open import Cayley.Comparison.Assembly.Joint.Split using (R2J)
open import Cayley.Comparison.Assembly.Joint.LayeredRelation using (CJ)
open import Cayley.Comparison.Assembly.ConeStepFields using (module KI)
import Cayley.Comparison.Assembly.Tower.InputsBuilt as KC
open import Cayley.Comparison.Coherence.Relations.Step06 using (State ; module Ph1 ; module Ph2)

module Cayley.Comparison.Coherence.Relations.Hypotheses
  (hP : (j : W.ℕᵉ) → HypP j)
  (ρN : (j : W.ℕᵉ) → R1N j)
  (sh' : (j : W.ℕᵉ) → KI.SplitHyp' j (hP j) (ρN j) (hρ (hP (W.suc j))) (ρN (W.suc j)) (dim (W.suc j)) (dimN (W.suc j)))
  (r2J : R2J) (h1J : H1J) (cJ : CJ hP)
  (h1 : (j : W.ℕᵉ) → KI.WithS.H1Hyp j (hP j) (ρN j) (hρ (hP (W.suc j))) (ρN (W.suc j)) (dim (W.suc j)) (dimN (W.suc j)) (sh' j))
  -- the base at the joint: the State at dimension 3
  (base : (i : Fill.B.Ins hP ρN (KC.sh hP ρN sh' r2J h1J cJ h1) r2J h1J cJ (KC.Kθ hP ρN sh' r2J h1J cJ h1)
                          (KC.ffl hP ρN sh' r2J h1J cJ h1) (KC.dE hP ρN sh' r2J h1J cJ h1) (W.suc W.zero))
        → State (dim (W.suc W.zero))
                (Fill.B.twr hP ρN (KC.sh hP ρN sh' r2J h1J cJ h1) r2J h1J cJ (KC.Kθ hP ρN sh' r2J h1J cJ h1)
                            (KC.ffl hP ρN sh' r2J h1J cJ h1) (KC.dE hP ρN sh' r2J h1J cJ h1) (W.suc W.zero) i))
  where

------------------------------------------------------------------------
-- Fill's tower over the centres below level j.

twr' : (j : W.ℕᵉ) → KC.HypsO hP ρN sh' r2J h1J cJ h1 (W.suc j) → Tower (dim (W.suc j))
twr' j ho =
  Fill.B.twr hP ρN (KC.sh hP ρN sh' r2J h1J cJ h1) r2J h1J cJ (KC.Kθ hP ρN sh' r2J h1J cJ h1)
             (KC.ffl hP ρN sh' r2J h1J cJ h1) (KC.dE hP ρN sh' r2J h1J cJ h1) (W.suc j)
    (Fill.b hP ρN (KC.sh hP ρN sh' r2J h1J cJ h1) r2J h1J cJ (KC.Kθ hP ρN sh' r2J h1J cJ h1)
            (KC.ffl hP ρN sh' r2J h1J cJ h1) (KC.dE hP ρN sh' r2J h1J cJ h1) (W.suc j)
            (KC.conv hP ρN sh' r2J h1J cJ h1 (W.suc j) ho))

stateOf : (j : W.ℕᵉ) (ho : KC.HypsO hP ρN sh' r2J h1J cJ h1 (W.suc j)) → State (dim (W.suc j)) (twr' j ho)
stateOf W.zero ho =
  base (Fill.b hP ρN (KC.sh hP ρN sh' r2J h1J cJ h1) r2J h1J cJ (KC.Kθ hP ρN sh' r2J h1J cJ h1)
               (KC.ffl hP ρN sh' r2J h1J cJ h1) (KC.dE hP ρN sh' r2J h1J cJ h1) (W.suc W.zero)
               (KC.conv hP ρN sh' r2J h1J cJ h1 (W.suc W.zero) ho))
stateOf (W.suc j) ho =
  Ph2.next (dim (W.suc j)) (twr' j (fstᵉ ho))
    (Fill.B.PK hP ρN (KC.sh hP ρN sh' r2J h1J cJ h1) r2J h1J cJ (KC.Kθ hP ρN sh' r2J h1J cJ h1)
               (KC.ffl hP ρN sh' r2J h1J cJ h1) (KC.dE hP ρN sh' r2J h1J cJ h1) (W.suc j)
               (Fill.b hP ρN (KC.sh hP ρN sh' r2J h1J cJ h1) r2J h1J cJ (KC.Kθ hP ρN sh' r2J h1J cJ h1)
                       (KC.ffl hP ρN sh' r2J h1J cJ h1) (KC.dE hP ρN sh' r2J h1J cJ h1) (W.suc j)
                       (KC.conv hP ρN sh' r2J h1J cJ h1 (W.suc j) (fstᵉ ho))))
    (fstᵉ (Fill.s hP ρN (KC.sh hP ρN sh' r2J h1J cJ h1) r2J h1J cJ (KC.Kθ hP ρN sh' r2J h1J cJ h1)
                  (KC.ffl hP ρN sh' r2J h1J cJ h1) (KC.dE hP ρN sh' r2J h1J cJ h1) (W.suc j)
                  (KC.conv hP ρN sh' r2J h1J cJ h1 (W.suc j) (fstᵉ ho))
                  (KC.cenConv hP ρN sh' r2J h1J cJ h1 (W.suc j) (KC.conv hP ρN sh' r2J h1J cJ h1 (W.suc j) (fstᵉ ho)) (sndᵉ ho))))
    (stateOf j (fstᵉ ho))

------------------------------------------------------------------------
-- CentreO's family at level j: the data through θ at a cone z.

DGat : (j : W.ℕᵉ) (L' : Lvl.C' j (hP j) (ρN j) (hρ (hP (W.suc j))) (ρN (W.suc j)) (dim (W.suc j)) (dimN (W.suc j)))
       (n : ℕᵉ) (h : suc (dim (W.suc j)) ≤ᵉ n) (θ : Thᵉ (suc (dim (W.suc j))) (suc n))
       (c : LvlS.CS j (hP j) (ρN j) (hρ (hP (W.suc j))) (ρN (W.suc j)) (dim (W.suc j)) (dimN (W.suc j))
                    (LvlS.pL j (hP j) (ρN j) (hρ (hP (W.suc j))) (ρN (W.suc j)) (dim (W.suc j)) (dimN (W.suc j)) L') n (≤p h))
     → LvlS.CS j (hP j) (ρN j) (hρ (hP (W.suc j))) (ρN (W.suc j)) (dim (W.suc j)) (dimN (W.suc j))
               (LvlS.pL j (hP j) (ρN j) (hρ (hP (W.suc j))) (ρN (W.suc j)) (dim (W.suc j)) (dimN (W.suc j)) L') (dim (W.suc j)) ≤r
     → Set
DGat j L' n h θ c z =
  KI.At.IB.AtH.KX.DG j (hP j) (ρN j) (hρ (hP (W.suc j))) (ρN (W.suc j)) (dim (W.suc j)) (dimN (W.suc j)) n h L'
    (fst (sh' j n h L')) (fst (snd (sh' j n h L')))
    (fst (fst (LvlS.AtS.coneE j (hP j) (ρN j) (hρ (hP (W.suc j))) (ρN (W.suc j)) (dim (W.suc j)) (dimN (W.suc j))
                              (KI.shOf j (hP j) (ρN j) (hρ (hP (W.suc j))) (ρN (W.suc j)) (dim (W.suc j)) (dimN (W.suc j)) (sh' j)) n h L') c))
    (fst (snd (fst (LvlS.AtS.coneE j (hP j) (ρN j) (hρ (hP (W.suc j))) (ρN (W.suc j)) (dim (W.suc j)) (dimN (W.suc j))
                                   (KI.shOf j (hP j) (ρN j) (hρ (hP (W.suc j))) (ρN (W.suc j)) (dim (W.suc j)) (dimN (W.suc j)) (sh' j)) n h L') c)))
    (fst (LvlS.AtS.thΔ j (hP j) (ρN j) (hρ (hP (W.suc j))) (ρN (W.suc j)) (dim (W.suc j)) (dimN (W.suc j))
                       (KI.shOf j (hP j) (ρN j) (hρ (hP (W.suc j))) (ρN (W.suc j)) (dim (W.suc j)) (dimN (W.suc j)) (sh' j)) n h L') ⌜ θ ⌝)
    (snd (snd (fst (LvlS.AtS.coneE j (hP j) (ρN j) (hρ (hP (W.suc j))) (ρN (W.suc j)) (dim (W.suc j)) (dimN (W.suc j))
                                   (KI.shOf j (hP j) (ρN j) (hρ (hP (W.suc j))) (ρN (W.suc j)) (dim (W.suc j)) (dimN (W.suc j)) (sh' j)) n h L') c)))
    z

------------------------------------------------------------------------
-- R(j, 1) in DG form: the table restriction, read back on the tower's
-- cones, carries the data through θ.

R1T : (j : W.ℕᵉ) → KC.HypsO hP ρN sh' r2J h1J cJ h1 (W.suc j) → SSet₁
R1T W.zero ho =
  (L' : Lvl.C' W.zero (hP W.zero) (ρN W.zero) (hρ (hP (W.suc W.zero))) (ρN (W.suc W.zero)) (dim (W.suc W.zero)) (dimN (W.suc W.zero)))
  (n : ℕᵉ) (h : suc (dim (W.suc W.zero)) ≤ᵉ n) (θ : Thᵉ (suc (dim (W.suc W.zero))) (suc n))
  (c : LvlS.CS W.zero (hP W.zero) (ρN W.zero) (hρ (hP (W.suc W.zero))) (ρN (W.suc W.zero)) (dim (W.suc W.zero)) (dimN (W.suc W.zero))
               (LvlS.pL W.zero (hP W.zero) (ρN W.zero) (hρ (hP (W.suc W.zero))) (ρN (W.suc W.zero)) (dim (W.suc W.zero)) (dimN (W.suc W.zero)) L') n (≤p h))
  → DGat W.zero L' n h θ c
      (Ph1.restrA (dim (W.suc W.zero)) (Fill.B.twr hP ρN (KC.sh hP ρN sh' r2J h1J cJ h1) r2J h1J cJ (KC.Kθ hP ρN sh' r2J h1J cJ h1)
                            (KC.ffl hP ρN sh' r2J h1J cJ h1) (KC.dE hP ρN sh' r2J h1J cJ h1) (W.suc W.zero)
                 (Fill.b hP ρN (KC.sh hP ρN sh' r2J h1J cJ h1) r2J h1J cJ (KC.Kθ hP ρN sh' r2J h1J cJ h1)
                         (KC.ffl hP ρN sh' r2J h1J cJ h1) (KC.dE hP ρN sh' r2J h1J cJ h1) (W.suc W.zero)
                         (KC.conv hP ρN sh' r2J h1J cJ h1 (W.suc W.zero) ho))) (stateOf W.zero ho)
                  (LvlS.pL W.zero (hP W.zero) (ρN W.zero) (hρ (hP (W.suc W.zero))) (ρN (W.suc W.zero)) (dim (W.suc W.zero)) (dimN (W.suc W.zero)) L')
                  θ ≤r (≤p h) c)
R1T (W.suc j) ho =
  (L' : Lvl.C' (W.suc j) (hP (W.suc j)) (ρN (W.suc j)) (hρ (hP (W.suc (W.suc j)))) (ρN (W.suc (W.suc j))) (dim (W.suc (W.suc j))) (dimN (W.suc (W.suc j))))
  (n : ℕᵉ) (h : suc (dim (W.suc (W.suc j))) ≤ᵉ n) (θ : Thᵉ (suc (dim (W.suc (W.suc j)))) (suc n))
  (c : LvlS.CS (W.suc j) (hP (W.suc j)) (ρN (W.suc j)) (hρ (hP (W.suc (W.suc j)))) (ρN (W.suc (W.suc j))) (dim (W.suc (W.suc j))) (dimN (W.suc (W.suc j)))
               (LvlS.pL (W.suc j) (hP (W.suc j)) (ρN (W.suc j)) (hρ (hP (W.suc (W.suc j)))) (ρN (W.suc (W.suc j))) (dim (W.suc (W.suc j))) (dimN (W.suc (W.suc j))) L') n (≤p h))
  → DGat (W.suc j) L' n h θ c
      (Ph1.restrA (dim (W.suc (W.suc j))) (Fill.B.twr hP ρN (KC.sh hP ρN sh' r2J h1J cJ h1) r2J h1J cJ (KC.Kθ hP ρN sh' r2J h1J cJ h1)
                            (KC.ffl hP ρN sh' r2J h1J cJ h1) (KC.dE hP ρN sh' r2J h1J cJ h1) (W.suc (W.suc j))
                 (Fill.b hP ρN (KC.sh hP ρN sh' r2J h1J cJ h1) r2J h1J cJ (KC.Kθ hP ρN sh' r2J h1J cJ h1)
                         (KC.ffl hP ρN sh' r2J h1J cJ h1) (KC.dE hP ρN sh' r2J h1J cJ h1) (W.suc (W.suc j))
                         (KC.conv hP ρN sh' r2J h1J cJ h1 (W.suc (W.suc j)) ho))) (stateOf (W.suc j) ho)
                  (LvlS.pL (W.suc j) (hP (W.suc j)) (ρN (W.suc j)) (hρ (hP (W.suc (W.suc j)))) (ρN (W.suc (W.suc j))) (dim (W.suc (W.suc j))) (dimN (W.suc (W.suc j))) L')
                  θ ≤r (≤p h) c)

------------------------------------------------------------------------
-- (C) at every level, from R(j, 1).

-- CentreO's statement at level j in three spellings: with the
-- comparison as Ph1 spells it (CenS), with KI's z₀ (CenZ), and KI's
-- CentreO (CenC).  The element is built at CenS and converted one
-- spelling at a time, each step δ plus syntactic equality; elaborated
-- against KC.CenO directly (with DGat or with KX.DG as the motive), the
-- checker passed 9 GB.
CenS CenZ CenC : (j : W.ℕᵉ) → KC.HypsO hP ρN sh' r2J h1J cJ h1 (W.suc j) → SSet₁
CenS W.zero ho =
  (L' : Lvl.C' W.zero (hP W.zero) (ρN W.zero) (hρ (hP (W.suc W.zero))) (ρN (W.suc W.zero)) (dim (W.suc W.zero)) (dimN (W.suc W.zero))) (n : ℕᵉ) (h : suc (dim (W.suc W.zero)) ≤ᵉ n) (θ : Thᵉ (suc (dim (W.suc W.zero))) (suc n))
  (c : LvlS.CS W.zero (hP W.zero) (ρN W.zero) (hρ (hP (W.suc W.zero))) (ρN (W.suc W.zero)) (dim (W.suc W.zero)) (dimN (W.suc W.zero)) (LvlS.pL W.zero (hP W.zero) (ρN W.zero) (hρ (hP (W.suc W.zero))) (ρN (W.suc W.zero)) (dim (W.suc W.zero)) (dimN (W.suc W.zero)) L') n (≤p h))
  → DGat W.zero L' n h θ c (inv (eSk (dim (W.suc W.zero)) (Fill.B.twr hP ρN (KC.sh hP ρN sh' r2J h1J cJ h1) r2J h1J cJ (KC.Kθ hP ρN sh' r2J h1J cJ h1)
                       (KC.ffl hP ρN sh' r2J h1J cJ h1) (KC.dE hP ρN sh' r2J h1J cJ h1) (W.suc W.zero)
            (Fill.b hP ρN (KC.sh hP ρN sh' r2J h1J cJ h1) r2J h1J cJ (KC.Kθ hP ρN sh' r2J h1J cJ h1)
                    (KC.ffl hP ρN sh' r2J h1J cJ h1) (KC.dE hP ρN sh' r2J h1J cJ h1) (W.suc W.zero)
                    (KC.conv hP ρN sh' r2J h1J cJ h1 (W.suc W.zero) ho))) (LvlS.pL W.zero (hP W.zero) (ρN W.zero) (hρ (hP (W.suc W.zero))) (ρN (W.suc W.zero)) (dim (W.suc W.zero)) (dimN (W.suc W.zero)) L') (dim (W.suc W.zero)) ≤r) (res (dim (W.suc W.zero)) (fst (e< (dim (W.suc W.zero)) (Fill.B.twr hP ρN (KC.sh hP ρN sh' r2J h1J cJ h1) r2J h1J cJ (KC.Kθ hP ρN sh' r2J h1J cJ h1)
                       (KC.ffl hP ρN sh' r2J h1J cJ h1) (KC.dE hP ρN sh' r2J h1J cJ h1) (W.suc W.zero)
            (Fill.b hP ρN (KC.sh hP ρN sh' r2J h1J cJ h1) r2J h1J cJ (KC.Kθ hP ρN sh' r2J h1J cJ h1)
                    (KC.ffl hP ρN sh' r2J h1J cJ h1) (KC.dE hP ρN sh' r2J h1J cJ h1) (W.suc W.zero)
                    (KC.conv hP ρN sh' r2J h1J cJ h1 (W.suc W.zero) ho)))) (LvlS.pL W.zero (hP W.zero) (ρN W.zero) (hρ (hP (W.suc W.zero))) (ρN (W.suc W.zero)) (dim (W.suc W.zero)) (dimN (W.suc W.zero)) L')) θ (fst (eSk (dim (W.suc W.zero)) (Fill.B.twr hP ρN (KC.sh hP ρN sh' r2J h1J cJ h1) r2J h1J cJ (KC.Kθ hP ρN sh' r2J h1J cJ h1)
                       (KC.ffl hP ρN sh' r2J h1J cJ h1) (KC.dE hP ρN sh' r2J h1J cJ h1) (W.suc W.zero)
            (Fill.b hP ρN (KC.sh hP ρN sh' r2J h1J cJ h1) r2J h1J cJ (KC.Kθ hP ρN sh' r2J h1J cJ h1)
                    (KC.ffl hP ρN sh' r2J h1J cJ h1) (KC.dE hP ρN sh' r2J h1J cJ h1) (W.suc W.zero)
                    (KC.conv hP ρN sh' r2J h1J cJ h1 (W.suc W.zero) ho))) (LvlS.pL W.zero (hP W.zero) (ρN W.zero) (hρ (hP (W.suc W.zero))) (ρN (W.suc W.zero)) (dim (W.suc W.zero)) (dimN (W.suc W.zero)) L') n (≤p h)) c)))
CenS (W.suc j) ho =
  (L' : Lvl.C' (W.suc j) (hP (W.suc j)) (ρN (W.suc j)) (hρ (hP (W.suc (W.suc j)))) (ρN (W.suc (W.suc j))) (dim (W.suc (W.suc j))) (dimN (W.suc (W.suc j)))) (n : ℕᵉ) (h : suc (dim (W.suc (W.suc j))) ≤ᵉ n) (θ : Thᵉ (suc (dim (W.suc (W.suc j)))) (suc n))
  (c : LvlS.CS (W.suc j) (hP (W.suc j)) (ρN (W.suc j)) (hρ (hP (W.suc (W.suc j)))) (ρN (W.suc (W.suc j))) (dim (W.suc (W.suc j))) (dimN (W.suc (W.suc j))) (LvlS.pL (W.suc j) (hP (W.suc j)) (ρN (W.suc j)) (hρ (hP (W.suc (W.suc j)))) (ρN (W.suc (W.suc j))) (dim (W.suc (W.suc j))) (dimN (W.suc (W.suc j))) L') n (≤p h))
  → DGat (W.suc j) L' n h θ c (inv (eSk (dim (W.suc (W.suc j))) (Fill.B.twr hP ρN (KC.sh hP ρN sh' r2J h1J cJ h1) r2J h1J cJ (KC.Kθ hP ρN sh' r2J h1J cJ h1)
                       (KC.ffl hP ρN sh' r2J h1J cJ h1) (KC.dE hP ρN sh' r2J h1J cJ h1) (W.suc (W.suc j))
            (Fill.b hP ρN (KC.sh hP ρN sh' r2J h1J cJ h1) r2J h1J cJ (KC.Kθ hP ρN sh' r2J h1J cJ h1)
                    (KC.ffl hP ρN sh' r2J h1J cJ h1) (KC.dE hP ρN sh' r2J h1J cJ h1) (W.suc (W.suc j))
                    (KC.conv hP ρN sh' r2J h1J cJ h1 (W.suc (W.suc j)) ho))) (LvlS.pL (W.suc j) (hP (W.suc j)) (ρN (W.suc j)) (hρ (hP (W.suc (W.suc j)))) (ρN (W.suc (W.suc j))) (dim (W.suc (W.suc j))) (dimN (W.suc (W.suc j))) L') (dim (W.suc (W.suc j))) ≤r) (res (dim (W.suc (W.suc j))) (fst (e< (dim (W.suc (W.suc j))) (Fill.B.twr hP ρN (KC.sh hP ρN sh' r2J h1J cJ h1) r2J h1J cJ (KC.Kθ hP ρN sh' r2J h1J cJ h1)
                       (KC.ffl hP ρN sh' r2J h1J cJ h1) (KC.dE hP ρN sh' r2J h1J cJ h1) (W.suc (W.suc j))
            (Fill.b hP ρN (KC.sh hP ρN sh' r2J h1J cJ h1) r2J h1J cJ (KC.Kθ hP ρN sh' r2J h1J cJ h1)
                    (KC.ffl hP ρN sh' r2J h1J cJ h1) (KC.dE hP ρN sh' r2J h1J cJ h1) (W.suc (W.suc j))
                    (KC.conv hP ρN sh' r2J h1J cJ h1 (W.suc (W.suc j)) ho)))) (LvlS.pL (W.suc j) (hP (W.suc j)) (ρN (W.suc j)) (hρ (hP (W.suc (W.suc j)))) (ρN (W.suc (W.suc j))) (dim (W.suc (W.suc j))) (dimN (W.suc (W.suc j))) L')) θ (fst (eSk (dim (W.suc (W.suc j))) (Fill.B.twr hP ρN (KC.sh hP ρN sh' r2J h1J cJ h1) r2J h1J cJ (KC.Kθ hP ρN sh' r2J h1J cJ h1)
                       (KC.ffl hP ρN sh' r2J h1J cJ h1) (KC.dE hP ρN sh' r2J h1J cJ h1) (W.suc (W.suc j))
            (Fill.b hP ρN (KC.sh hP ρN sh' r2J h1J cJ h1) r2J h1J cJ (KC.Kθ hP ρN sh' r2J h1J cJ h1)
                    (KC.ffl hP ρN sh' r2J h1J cJ h1) (KC.dE hP ρN sh' r2J h1J cJ h1) (W.suc (W.suc j))
                    (KC.conv hP ρN sh' r2J h1J cJ h1 (W.suc (W.suc j)) ho))) (LvlS.pL (W.suc j) (hP (W.suc j)) (ρN (W.suc j)) (hρ (hP (W.suc (W.suc j)))) (ρN (W.suc (W.suc j))) (dim (W.suc (W.suc j))) (dimN (W.suc (W.suc j))) L') n (≤p h)) c)))
CenZ W.zero ho =
  (L' : Lvl.C' W.zero (hP W.zero) (ρN W.zero) (hρ (hP (W.suc W.zero))) (ρN (W.suc W.zero)) (dim (W.suc W.zero)) (dimN (W.suc W.zero))) (n : ℕᵉ) (h : suc (dim (W.suc W.zero)) ≤ᵉ n) (θ : Thᵉ (suc (dim (W.suc W.zero))) (suc n))
  (c : LvlS.CS W.zero (hP W.zero) (ρN W.zero) (hρ (hP (W.suc W.zero))) (ρN (W.suc W.zero)) (dim (W.suc W.zero)) (dimN (W.suc W.zero)) (LvlS.pL W.zero (hP W.zero) (ρN W.zero) (hρ (hP (W.suc W.zero))) (ρN (W.suc W.zero)) (dim (W.suc W.zero)) (dimN (W.suc W.zero)) L') n (≤p h))
  → DGat W.zero L' n h θ c (KI.WithS.WC.z₀ W.zero (hP W.zero) (ρN W.zero) (hρ (hP (W.suc W.zero))) (ρN (W.suc W.zero)) (dim (W.suc W.zero)) (dimN (W.suc W.zero)) (sh' W.zero) (e< (dim (W.suc W.zero)) (Fill.B.twr hP ρN (KC.sh hP ρN sh' r2J h1J cJ h1) r2J h1J cJ (KC.Kθ hP ρN sh' r2J h1J cJ h1)
                       (KC.ffl hP ρN sh' r2J h1J cJ h1) (KC.dE hP ρN sh' r2J h1J cJ h1) (W.suc W.zero)
            (Fill.b hP ρN (KC.sh hP ρN sh' r2J h1J cJ h1) r2J h1J cJ (KC.Kθ hP ρN sh' r2J h1J cJ h1)
                    (KC.ffl hP ρN sh' r2J h1J cJ h1) (KC.dE hP ρN sh' r2J h1J cJ h1) (W.suc W.zero)
                    (KC.conv hP ρN sh' r2J h1J cJ h1 (W.suc W.zero) ho)))) (eSk (dim (W.suc W.zero)) (Fill.B.twr hP ρN (KC.sh hP ρN sh' r2J h1J cJ h1) r2J h1J cJ (KC.Kθ hP ρN sh' r2J h1J cJ h1)
                       (KC.ffl hP ρN sh' r2J h1J cJ h1) (KC.dE hP ρN sh' r2J h1J cJ h1) (W.suc W.zero)
            (Fill.b hP ρN (KC.sh hP ρN sh' r2J h1J cJ h1) r2J h1J cJ (KC.Kθ hP ρN sh' r2J h1J cJ h1)
                    (KC.ffl hP ρN sh' r2J h1J cJ h1) (KC.dE hP ρN sh' r2J h1J cJ h1) (W.suc W.zero)
                    (KC.conv hP ρN sh' r2J h1J cJ h1 (W.suc W.zero) ho)))) L' n h θ c)
CenZ (W.suc j) ho =
  (L' : Lvl.C' (W.suc j) (hP (W.suc j)) (ρN (W.suc j)) (hρ (hP (W.suc (W.suc j)))) (ρN (W.suc (W.suc j))) (dim (W.suc (W.suc j))) (dimN (W.suc (W.suc j)))) (n : ℕᵉ) (h : suc (dim (W.suc (W.suc j))) ≤ᵉ n) (θ : Thᵉ (suc (dim (W.suc (W.suc j)))) (suc n))
  (c : LvlS.CS (W.suc j) (hP (W.suc j)) (ρN (W.suc j)) (hρ (hP (W.suc (W.suc j)))) (ρN (W.suc (W.suc j))) (dim (W.suc (W.suc j))) (dimN (W.suc (W.suc j))) (LvlS.pL (W.suc j) (hP (W.suc j)) (ρN (W.suc j)) (hρ (hP (W.suc (W.suc j)))) (ρN (W.suc (W.suc j))) (dim (W.suc (W.suc j))) (dimN (W.suc (W.suc j))) L') n (≤p h))
  → DGat (W.suc j) L' n h θ c (KI.WithS.WC.z₀ (W.suc j) (hP (W.suc j)) (ρN (W.suc j)) (hρ (hP (W.suc (W.suc j)))) (ρN (W.suc (W.suc j))) (dim (W.suc (W.suc j))) (dimN (W.suc (W.suc j))) (sh' (W.suc j)) (e< (dim (W.suc (W.suc j))) (Fill.B.twr hP ρN (KC.sh hP ρN sh' r2J h1J cJ h1) r2J h1J cJ (KC.Kθ hP ρN sh' r2J h1J cJ h1)
                       (KC.ffl hP ρN sh' r2J h1J cJ h1) (KC.dE hP ρN sh' r2J h1J cJ h1) (W.suc (W.suc j))
            (Fill.b hP ρN (KC.sh hP ρN sh' r2J h1J cJ h1) r2J h1J cJ (KC.Kθ hP ρN sh' r2J h1J cJ h1)
                    (KC.ffl hP ρN sh' r2J h1J cJ h1) (KC.dE hP ρN sh' r2J h1J cJ h1) (W.suc (W.suc j))
                    (KC.conv hP ρN sh' r2J h1J cJ h1 (W.suc (W.suc j)) ho)))) (eSk (dim (W.suc (W.suc j))) (Fill.B.twr hP ρN (KC.sh hP ρN sh' r2J h1J cJ h1) r2J h1J cJ (KC.Kθ hP ρN sh' r2J h1J cJ h1)
                       (KC.ffl hP ρN sh' r2J h1J cJ h1) (KC.dE hP ρN sh' r2J h1J cJ h1) (W.suc (W.suc j))
            (Fill.b hP ρN (KC.sh hP ρN sh' r2J h1J cJ h1) r2J h1J cJ (KC.Kθ hP ρN sh' r2J h1J cJ h1)
                    (KC.ffl hP ρN sh' r2J h1J cJ h1) (KC.dE hP ρN sh' r2J h1J cJ h1) (W.suc (W.suc j))
                    (KC.conv hP ρN sh' r2J h1J cJ h1 (W.suc (W.suc j)) ho)))) L' n h θ c)
CenC W.zero ho = KI.WithS.WC.CentreO W.zero (hP W.zero) (ρN W.zero) (hρ (hP (W.suc W.zero))) (ρN (W.suc W.zero)) (dim (W.suc W.zero)) (dimN (W.suc W.zero)) (sh' W.zero) (e< (dim (W.suc W.zero)) (Fill.B.twr hP ρN (KC.sh hP ρN sh' r2J h1J cJ h1) r2J h1J cJ (KC.Kθ hP ρN sh' r2J h1J cJ h1)
                       (KC.ffl hP ρN sh' r2J h1J cJ h1) (KC.dE hP ρN sh' r2J h1J cJ h1) (W.suc W.zero)
            (Fill.b hP ρN (KC.sh hP ρN sh' r2J h1J cJ h1) r2J h1J cJ (KC.Kθ hP ρN sh' r2J h1J cJ h1)
                    (KC.ffl hP ρN sh' r2J h1J cJ h1) (KC.dE hP ρN sh' r2J h1J cJ h1) (W.suc W.zero)
                    (KC.conv hP ρN sh' r2J h1J cJ h1 (W.suc W.zero) ho)))) (eSk (dim (W.suc W.zero)) (Fill.B.twr hP ρN (KC.sh hP ρN sh' r2J h1J cJ h1) r2J h1J cJ (KC.Kθ hP ρN sh' r2J h1J cJ h1)
                       (KC.ffl hP ρN sh' r2J h1J cJ h1) (KC.dE hP ρN sh' r2J h1J cJ h1) (W.suc W.zero)
            (Fill.b hP ρN (KC.sh hP ρN sh' r2J h1J cJ h1) r2J h1J cJ (KC.Kθ hP ρN sh' r2J h1J cJ h1)
                    (KC.ffl hP ρN sh' r2J h1J cJ h1) (KC.dE hP ρN sh' r2J h1J cJ h1) (W.suc W.zero)
                    (KC.conv hP ρN sh' r2J h1J cJ h1 (W.suc W.zero) ho))))
CenC (W.suc j) ho = KI.WithS.WC.CentreO (W.suc j) (hP (W.suc j)) (ρN (W.suc j)) (hρ (hP (W.suc (W.suc j)))) (ρN (W.suc (W.suc j))) (dim (W.suc (W.suc j))) (dimN (W.suc (W.suc j))) (sh' (W.suc j)) (e< (dim (W.suc (W.suc j))) (Fill.B.twr hP ρN (KC.sh hP ρN sh' r2J h1J cJ h1) r2J h1J cJ (KC.Kθ hP ρN sh' r2J h1J cJ h1)
                       (KC.ffl hP ρN sh' r2J h1J cJ h1) (KC.dE hP ρN sh' r2J h1J cJ h1) (W.suc (W.suc j))
            (Fill.b hP ρN (KC.sh hP ρN sh' r2J h1J cJ h1) r2J h1J cJ (KC.Kθ hP ρN sh' r2J h1J cJ h1)
                    (KC.ffl hP ρN sh' r2J h1J cJ h1) (KC.dE hP ρN sh' r2J h1J cJ h1) (W.suc (W.suc j))
                    (KC.conv hP ρN sh' r2J h1J cJ h1 (W.suc (W.suc j)) ho)))) (eSk (dim (W.suc (W.suc j))) (Fill.B.twr hP ρN (KC.sh hP ρN sh' r2J h1J cJ h1) r2J h1J cJ (KC.Kθ hP ρN sh' r2J h1J cJ h1)
                       (KC.ffl hP ρN sh' r2J h1J cJ h1) (KC.dE hP ρN sh' r2J h1J cJ h1) (W.suc (W.suc j))
            (Fill.b hP ρN (KC.sh hP ρN sh' r2J h1J cJ h1) r2J h1J cJ (KC.Kθ hP ρN sh' r2J h1J cJ h1)
                    (KC.ffl hP ρN sh' r2J h1J cJ h1) (KC.dE hP ρN sh' r2J h1J cJ h1) (W.suc (W.suc j))
                    (KC.conv hP ρN sh' r2J h1J cJ h1 (W.suc (W.suc j)) ho))))
