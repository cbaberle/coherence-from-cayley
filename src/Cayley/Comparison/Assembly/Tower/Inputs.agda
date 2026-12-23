{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- The steps of the tower above degree 2, built level by level over the
-- joint, with (C) at each level stated over the comparison built below it.
--
--   joint     Joint.Main.joint, with ρN₀ := ρN zero: its cones are
--             CSA zero at k = suc (dim zero), its cv is cvA zero;
--   Hyps j    the (C) hypotheses below level j, as a tower: (C) at level j
--             is stated with the comparison that the levels below it build,
--             so its type is defined together with the construction (CenT);
--   b j       the inputs Ins j;
--   s j       the StepS at dimension dim j with its cv: a record literal
--             with CS' = CSd, by one clause for every suc j, so that the
--             next level's CS (StepS.CS' of it) reduces to CSA (suc j)
--             for variable j;
--   pre j     the StepS at level j as a StepSc with CS' given:
--             Assembly.ConeStep's stepSc over Assembly.ConeStepBase.Lvl's
--             StepP, carried to the tower's StepP along refl₂ of the boxed
--             (pL, pX, pC) (brP), its cones bridged to CSd j by brK.
--
-- The spellings meet at three junctions: the lower cones (the joint's
-- k = suc (dim zero) against Lvl's K = dim (suc zero)), CS' (Lvl's
-- suc (dim (suc j)) against CSd's dim (suc (suc j))), and cv (Cv's
-- n = suc (dim (suc j)) against cvA's k).  CSA unfolds before its
-- arguments are compared, so without --lossy-unification the module
-- ran past 300 s and 16 GB; with it (arguments first),
-- 1.6 s.
--
-- Parameters: the StepP hypotheses hP; (R1) for the cones ρN;
-- Assembly.ConeSplit's hypotheses sh; the joint's hypotheses r2J, h1J, cJ
-- (Joint.Main); and the fields Kθ, ffl, dE over Assembly.LayeredCones's nL,
-- TL, lay, which Tower.InputsBuilt supplies.
------------------------------------------------------------------------

open import Cayley.Foundations.Prelude
import Cayley.Correctness.Translation.Words as W
open import Cayley.Comparison.Assembly.TowerHypotheses using (HypP ; hρ ; hρB ; hr2 ; dim ; dimN)
open import Cayley.Comparison.Assembly.ConeStepBase using (R1N ; module Lvl ; CSA ; cvA)
import Cayley.Comparison.DependentSide.Tower as DepN
open DepN using (suc)
open import Cayley.Comparison.Assembly.Interface using (_≤ᵉ_ ; ≤r ; StepP ; Cᵀ ; CSᵀ ; e< ; eSk)
import Cayley.Comparison.Assembly.Joint.Tower as Tw
import Cayley.Comparison.CayleySide.Main as CayleySide
import Cayley.Comparison.Assembly.PeelingStep as PSt
open import Cayley.Comparison.Assembly.ConeStep using (StepSc ; brK ; trᵉ ; brP ; refl₂ ; Bx ; bx ; ub ; module LvlS)
open import Cayley.Comparison.Assembly.LayeredCones using (module AtLvl)
import Cayley.Comparison.Assembly.Joint.Main as JointStep
open import Cayley.Comparison.Assembly.Joint.FaceModel using (H1J)
open import Cayley.Comparison.Assembly.Joint.Split using (R2J)
open import Cayley.Comparison.Assembly.Joint.LayeredRelation using (CJ)

module Cayley.Comparison.Assembly.Tower.Inputs
  (hP : (j : W.ℕᵉ) → HypP j)
  (ρN : (j : W.ℕᵉ) → R1N j)
  (sh : (j : W.ℕᵉ) → Lvl.SplitHyp j (hP j) (ρN j) (hρ (hP (W.suc j))) (ρN (W.suc j)) (dim (W.suc j)) (dimN (W.suc j)))
  -- the degree-2 joint's hypotheses (Joint.Main)
  (r2J : R2J) (h1J : H1J) (cJ : CJ hP)
  -- the layered relation's fields over Assembly.LayeredCones's lay
  -- (construction inputs)
  (Kθ : (j : W.ℕᵉ) → LvlS.KT j (hP j) (ρN j) (hρ (hP (W.suc j))) (ρN (W.suc j)) (dim (W.suc j)) (dimN (W.suc j)) (AtLvl.nLA j (hP j) (ρN j) (dim (W.suc j))) (AtLvl.TLA j (hP j) (ρN j) (dim (W.suc j))))
  (ffl : (j : W.ℕᵉ) → LvlS.FFT j (hP j) (ρN j) (hρ (hP (W.suc j))) (ρN (W.suc j)) (dim (W.suc j)) (dimN (W.suc j)) (AtLvl.nLA j (hP j) (ρN j) (dim (W.suc j))) (AtLvl.TLA j (hP j) (ρN j) (dim (W.suc j))) (Kθ j))
  (dE : (j : W.ℕᵉ) → LvlS.DET j (hP j) (ρN j) (hρ (hP (W.suc j))) (ρN (W.suc j)) (dim (W.suc j)) (dimN (W.suc j)) (AtLvl.nLA j (hP j) (ρN j) (dim (W.suc j))) (AtLvl.TLA j (hP j) (ρN j) (dim (W.suc j))) (Kθ j) (sh j) (AtLvl.layA j (hP j) (ρN j) (dim (W.suc j))))
  where

open import Cayley.Comparison.Assembly.Interface using (Σᵉ ; _,ᵉ_ ; fstᵉ ; sndᵉ ; ⊤ᵉ ; ttᵉ)

------------------------------------------------------------------------
-- The joint.

joint : Tw.Joint hP
joint = JointStep.joint hP (ρN W.zero) r2J h1J cJ

module B = Tw.Build hP joint

-- The cones of dimension ≤ 2 + j at level j, as the next level's StepS
-- reads them (k = dim (2 + j), the next level's K).
CSd : (j : W.ℕᵉ) → CayleySide.Dataᴾ (W.suc j) (CayleySide.γδ (W.suc j)) → (n : DepN.ℕᵉ) → suc (dim (W.suc j)) ≤ᵉ n → Set
CSd j L' n h = CSA (W.suc j) (hρ (hP (W.suc j))) (ρN (W.suc j)) L' {dim (W.suc (W.suc j))} {n} h

-- Level j's CS' (k = suc (dim (1 + j))) against CSd j.
brj : (j : W.ℕᵉ) (L' : CayleySide.Dataᴾ (W.suc j) (CayleySide.γδ (W.suc j))) (n : DepN.ℕᵉ) (h : suc (dim (W.suc j)) ≤ᵉ n)
    → CSd j L' n h ≃ LvlS.CS' j (hP j) (ρN j) (hρ (hP (W.suc j))) (ρN (W.suc j)) (dim (W.suc j)) (dimN (W.suc j)) L' n h
brj j L' n h = brK (λ (w : Σᵉ DepN.ℕᵉ (λ k → k ≤ᵉ n)) → CSA (W.suc j) (hρ (hP (W.suc j))) (ρN (W.suc j)) L' {fstᵉ w} {n} (sndᵉ w))
                   {x = dim (W.suc (W.suc j)) ,ᵉ h} {y = suc (dim (W.suc j)) ,ᵉ h} DepN.reflᵉ

record ⊤₁ᵉ : SSet₁ where
  constructor tt₁ᵉ

------------------------------------------------------------------------
-- The tower of construction inputs.  The signatures first.

Hyps : W.ℕᵉ → SSet₂
CenT : (j : W.ℕᵉ) → Hyps j → SSet₁
b    : (j : W.ℕᵉ) → Hyps j → B.Ins j
s    : (j : W.ℕᵉ) (hs : Hyps j) → CenT j hs → B.InS j (b j hs)
pre  : (j : W.ℕᵉ) (hs : Hyps (W.suc j)) (c : CenT (W.suc j) hs)
     → StepSc (dim (W.suc j)) (Cᵀ (dim (W.suc j)) (B.twr (W.suc j) (b (W.suc j) hs))) (CSᵀ (dim (W.suc j)) (B.twr (W.suc j) (b (W.suc j) hs)))
              (e< (dim (W.suc j)) (B.twr (W.suc j) (b (W.suc j) hs))) (eSk (dim (W.suc j)) (B.twr (W.suc j) (b (W.suc j) hs)))
              (StepP.C' (B.PK (W.suc j) (b (W.suc j) hs))) (StepP.pL (B.PK (W.suc j) (b (W.suc j) hs)))
              (StepP.pX (B.PK (W.suc j) (b (W.suc j) hs))) (StepP.pC (B.PK (W.suc j) (b (W.suc j) hs)))
              (CSd j)

-- The clauses, each after those its checking unfolds.
Hyps W.zero    = ⊤ᵉ
Hyps (W.suc j) = Σᵉ (Hyps j) (CenT j)

b W.zero    hs = ttᵉ
b (W.suc j) hs = b j (fstᵉ hs) ,ᵉ s j (fstᵉ hs) (sndᵉ hs)

-- One clause for every suc j, so that StepS.CS' of it is CSd j for
-- variable j.
s W.zero    hs c = ttᵉ
s (W.suc j) hs c = record
  { CS'    = CSd j
  ; D      = StepSc.D (pre j hs c)
  ; split  = StepSc.split (pre j hs c)
  ; nL     = StepSc.nL (pre j hs c)
  ; TL     = StepSc.TL (pre j hs c)
  ; lay    = StepSc.lay (pre j hs c)
  ; K      = StepSc.K (pre j hs c)
  ; ffl    = StepSc.ffl (pre j hs c)
  ; dE     = StepSc.dE (pre j hs c)
  ; centre = StepSc.centre (pre j hs c) }
  ,ᵉ Tw.box (λ L → trᵉ (λ (w : Σᵉ DepN.ℕᵉ (λ k → Σᵉ DepN.ℕᵉ (λ n → k ≤ᵉ n)))
                    → PSt.ConeA ((W.suc j)) (hρ (hP ((W.suc j)))) (hρB (hP ((W.suc j)))) (hr2 (hP ((W.suc j)))) L
                    ≃ CSA ((W.suc j)) (hρ (hP ((W.suc j)))) (ρN ((W.suc j))) L {fstᵉ w} {fstᵉ (sndᵉ w)} (sndᵉ (sndᵉ w)))
                 {x = dim (W.suc ((W.suc j))) ,ᵉ dim (W.suc ((W.suc j))) ,ᵉ ≤r} {y = dim (W.suc ((W.suc j))) ,ᵉ suc (dim ((W.suc j))) ,ᵉ ≤r} DepN.reflᵉ
                 (cvA ((W.suc j)) (hρ (hP ((W.suc j)))) (ρN ((W.suc j))) {dim (W.suc ((W.suc j)))} (hρB (hP ((W.suc j)))) (hr2 (hP ((W.suc j)))) L))

CenT W.zero hs = ⊤₁ᵉ
CenT (W.suc W.zero) hs =
  LvlS.CentreT W.zero (hP W.zero) (ρN W.zero) (hρ (hP (W.suc W.zero))) (ρN (W.suc W.zero)) (dim (W.suc W.zero)) (dimN (W.suc W.zero))
               (AtLvl.nLA W.zero (hP W.zero) (ρN W.zero) (dim (W.suc W.zero))) (AtLvl.TLA W.zero (hP W.zero) (ρN W.zero) (dim (W.suc W.zero))) (Kθ W.zero) (AtLvl.layA W.zero (hP W.zero) (ρN W.zero) (dim (W.suc W.zero)))
               (e< (dim (W.suc W.zero)) (B.twr (W.suc W.zero) (b (W.suc W.zero) hs))) (eSk (dim (W.suc W.zero)) (B.twr (W.suc W.zero) (b (W.suc W.zero) hs)))
CenT (W.suc (W.suc j)) hs =
  LvlS.CentreT (W.suc j) (hP (W.suc j)) (ρN (W.suc j)) (hρ (hP (W.suc (W.suc j)))) (ρN (W.suc (W.suc j))) (dim (W.suc (W.suc j))) (dimN (W.suc (W.suc j)))
               (AtLvl.nLA (W.suc j) (hP (W.suc j)) (ρN (W.suc j)) (dim (W.suc (W.suc j)))) (AtLvl.TLA (W.suc j) (hP (W.suc j)) (ρN (W.suc j)) (dim (W.suc (W.suc j)))) (Kθ (W.suc j)) (AtLvl.layA (W.suc j) (hP (W.suc j)) (ρN (W.suc j)) (dim (W.suc (W.suc j))))
               (e< (dim (W.suc (W.suc j))) (B.twr (W.suc (W.suc j)) (b (W.suc (W.suc j)) hs))) (eSk (dim (W.suc (W.suc j))) (B.twr (W.suc (W.suc j)) (b (W.suc (W.suc j)) hs)))

-- The StepS at level j: Assembly.ConeStep's stepSc, carried from
-- Assembly.ConeStepBase.Lvl's StepP to the tower's along refl₂ (brP), and its
-- cones CS' to CSd j.
pre W.zero hs c =
  let S₀ = LvlS.stepSc W.zero (hP W.zero) (ρN W.zero) (hρ (hP (W.suc W.zero))) (ρN (W.suc W.zero)) (dim (W.suc W.zero)) (dimN (W.suc W.zero))
                       (AtLvl.nLA W.zero (hP W.zero) (ρN W.zero) (dim (W.suc W.zero))) (AtLvl.TLA W.zero (hP W.zero) (ρN W.zero) (dim (W.suc W.zero))) (Kθ W.zero) (AtLvl.layA W.zero (hP W.zero) (ρN W.zero) (dim (W.suc W.zero)))
                       (e< (dim (W.suc W.zero)) (B.twr (W.suc W.zero) (b (W.suc W.zero) hs))) (eSk (dim (W.suc W.zero)) (B.twr (W.suc W.zero) (b (W.suc W.zero) hs)))
                       (sh W.zero) (ffl W.zero) (dE W.zero) c
      S₁ : StepSc (dim (W.suc W.zero)) (Cᵀ (dim (W.suc W.zero)) (B.twr (W.suc W.zero) (b (W.suc W.zero) hs))) (CSᵀ (dim (W.suc W.zero)) (B.twr (W.suc W.zero) (b (W.suc W.zero) hs)))
                  (e< (dim (W.suc W.zero)) (B.twr (W.suc W.zero) (b (W.suc W.zero) hs))) (eSk (dim (W.suc W.zero)) (B.twr (W.suc W.zero) (b (W.suc W.zero) hs)))
                  (StepP.C' (B.PK (W.suc W.zero) (b (W.suc W.zero) hs))) (StepP.pL (B.PK (W.suc W.zero) (b (W.suc W.zero) hs)))
                  (StepP.pX (B.PK (W.suc W.zero) (b (W.suc W.zero) hs))) (StepP.pC (B.PK (W.suc W.zero) (b (W.suc W.zero) hs)))
                  (LvlS.CS' W.zero (hP W.zero) (ρN W.zero) (hρ (hP (W.suc W.zero))) (ρN (W.suc W.zero)) (dim (W.suc W.zero)) (dimN (W.suc W.zero)))
      S₁ = brP (λ (w : Σᵉ (Bx ((StepP.C' (B.PK (W.suc W.zero) (b (W.suc W.zero) hs))) → (Cᵀ (dim (W.suc W.zero)) (B.twr (W.suc W.zero) (b (W.suc W.zero) hs)))))
                         (λ bl → Σᵉ (Bx ((StepP.C' (B.PK (W.suc W.zero) (b (W.suc W.zero) hs))) → Set))
                           (λ bx → Bx ((L' : (StepP.C' (B.PK (W.suc W.zero) (b (W.suc W.zero) hs)))) → ub bx L' → (CSᵀ (dim (W.suc W.zero)) (B.twr (W.suc W.zero) (b (W.suc W.zero) hs)) (ub bl L') (dim (W.suc W.zero)) ≤r)))))
                  → StepSc (dim (W.suc W.zero)) (Cᵀ (dim (W.suc W.zero)) (B.twr (W.suc W.zero) (b (W.suc W.zero) hs))) (CSᵀ (dim (W.suc W.zero)) (B.twr (W.suc W.zero) (b (W.suc W.zero) hs)))
                           (e< (dim (W.suc W.zero)) (B.twr (W.suc W.zero) (b (W.suc W.zero) hs))) (eSk (dim (W.suc W.zero)) (B.twr (W.suc W.zero) (b (W.suc W.zero) hs)))
                           (StepP.C' (B.PK (W.suc W.zero) (b (W.suc W.zero) hs))) (ub (fstᵉ w)) (ub (fstᵉ (sndᵉ w))) (ub (sndᵉ (sndᵉ w))) (LvlS.CS' W.zero (hP W.zero) (ρN W.zero) (hρ (hP (W.suc W.zero))) (ρN (W.suc W.zero)) (dim (W.suc W.zero)) (dimN (W.suc W.zero))))
               (bx (LvlS.pL W.zero (hP W.zero) (ρN W.zero) (hρ (hP (W.suc W.zero))) (ρN (W.suc W.zero)) (dim (W.suc W.zero)) (dimN (W.suc W.zero))) ,ᵉ bx (LvlS.pX W.zero (hP W.zero) (ρN W.zero) (hρ (hP (W.suc W.zero))) (ρN (W.suc W.zero)) (dim (W.suc W.zero)) (dimN (W.suc W.zero))) ,ᵉ bx (LvlS.pC W.zero (hP W.zero) (ρN W.zero) (hρ (hP (W.suc W.zero))) (ρN (W.suc W.zero)) (dim (W.suc W.zero)) (dimN (W.suc W.zero))))
               (bx (StepP.pL (B.PK (W.suc W.zero) (b (W.suc W.zero) hs))) ,ᵉ bx (StepP.pX (B.PK (W.suc W.zero) (b (W.suc W.zero) hs))) ,ᵉ bx (StepP.pC (B.PK (W.suc W.zero) (b (W.suc W.zero) hs))))
               refl₂ S₀
  in record
    { D      = StepSc.D S₁
    ; split  = λ L' n h → brj W.zero L' n h ● StepSc.split S₁ L' n h
    ; nL     = StepSc.nL S₁
    ; TL     = StepSc.TL S₁
    ; lay    = StepSc.lay S₁
    ; K      = StepSc.K S₁
    ; ffl    = StepSc.ffl S₁
    ; dE     = StepSc.dE S₁
    ; centre = StepSc.centre S₁ }
pre (W.suc j) hs c =
  let S₀ = LvlS.stepSc (W.suc j) (hP (W.suc j)) (ρN (W.suc j)) (hρ (hP (W.suc (W.suc j)))) (ρN (W.suc (W.suc j))) (dim (W.suc (W.suc j))) (dimN (W.suc (W.suc j)))
                       (AtLvl.nLA (W.suc j) (hP (W.suc j)) (ρN (W.suc j)) (dim (W.suc (W.suc j)))) (AtLvl.TLA (W.suc j) (hP (W.suc j)) (ρN (W.suc j)) (dim (W.suc (W.suc j)))) (Kθ (W.suc j)) (AtLvl.layA (W.suc j) (hP (W.suc j)) (ρN (W.suc j)) (dim (W.suc (W.suc j))))
                       (e< (dim (W.suc (W.suc j))) (B.twr (W.suc (W.suc j)) (b (W.suc (W.suc j)) hs))) (eSk (dim (W.suc (W.suc j))) (B.twr (W.suc (W.suc j)) (b (W.suc (W.suc j)) hs)))
                       (sh (W.suc j)) (ffl (W.suc j)) (dE (W.suc j)) c
      S₁ : StepSc (dim (W.suc (W.suc j))) (Cᵀ (dim (W.suc (W.suc j))) (B.twr (W.suc (W.suc j)) (b (W.suc (W.suc j)) hs))) (CSᵀ (dim (W.suc (W.suc j))) (B.twr (W.suc (W.suc j)) (b (W.suc (W.suc j)) hs)))
                  (e< (dim (W.suc (W.suc j))) (B.twr (W.suc (W.suc j)) (b (W.suc (W.suc j)) hs))) (eSk (dim (W.suc (W.suc j))) (B.twr (W.suc (W.suc j)) (b (W.suc (W.suc j)) hs)))
                  (StepP.C' (B.PK (W.suc (W.suc j)) (b (W.suc (W.suc j)) hs))) (StepP.pL (B.PK (W.suc (W.suc j)) (b (W.suc (W.suc j)) hs)))
                  (StepP.pX (B.PK (W.suc (W.suc j)) (b (W.suc (W.suc j)) hs))) (StepP.pC (B.PK (W.suc (W.suc j)) (b (W.suc (W.suc j)) hs)))
                  (LvlS.CS' (W.suc j) (hP (W.suc j)) (ρN (W.suc j)) (hρ (hP (W.suc (W.suc j)))) (ρN (W.suc (W.suc j))) (dim (W.suc (W.suc j))) (dimN (W.suc (W.suc j))))
      S₁ = brP (λ (w : Σᵉ (Bx ((StepP.C' (B.PK (W.suc (W.suc j)) (b (W.suc (W.suc j)) hs))) → (Cᵀ (dim (W.suc (W.suc j))) (B.twr (W.suc (W.suc j)) (b (W.suc (W.suc j)) hs)))))
                         (λ bl → Σᵉ (Bx ((StepP.C' (B.PK (W.suc (W.suc j)) (b (W.suc (W.suc j)) hs))) → Set))
                           (λ bx → Bx ((L' : (StepP.C' (B.PK (W.suc (W.suc j)) (b (W.suc (W.suc j)) hs)))) → ub bx L' → (CSᵀ (dim (W.suc (W.suc j))) (B.twr (W.suc (W.suc j)) (b (W.suc (W.suc j)) hs)) (ub bl L') (dim (W.suc (W.suc j))) ≤r)))))
                  → StepSc (dim (W.suc (W.suc j))) (Cᵀ (dim (W.suc (W.suc j))) (B.twr (W.suc (W.suc j)) (b (W.suc (W.suc j)) hs))) (CSᵀ (dim (W.suc (W.suc j))) (B.twr (W.suc (W.suc j)) (b (W.suc (W.suc j)) hs)))
                           (e< (dim (W.suc (W.suc j))) (B.twr (W.suc (W.suc j)) (b (W.suc (W.suc j)) hs))) (eSk (dim (W.suc (W.suc j))) (B.twr (W.suc (W.suc j)) (b (W.suc (W.suc j)) hs)))
                           (StepP.C' (B.PK (W.suc (W.suc j)) (b (W.suc (W.suc j)) hs))) (ub (fstᵉ w)) (ub (fstᵉ (sndᵉ w))) (ub (sndᵉ (sndᵉ w))) (LvlS.CS' (W.suc j) (hP (W.suc j)) (ρN (W.suc j)) (hρ (hP (W.suc (W.suc j)))) (ρN (W.suc (W.suc j))) (dim (W.suc (W.suc j))) (dimN (W.suc (W.suc j)))))
               (bx (LvlS.pL (W.suc j) (hP (W.suc j)) (ρN (W.suc j)) (hρ (hP (W.suc (W.suc j)))) (ρN (W.suc (W.suc j))) (dim (W.suc (W.suc j))) (dimN (W.suc (W.suc j)))) ,ᵉ bx (LvlS.pX (W.suc j) (hP (W.suc j)) (ρN (W.suc j)) (hρ (hP (W.suc (W.suc j)))) (ρN (W.suc (W.suc j))) (dim (W.suc (W.suc j))) (dimN (W.suc (W.suc j)))) ,ᵉ bx (LvlS.pC (W.suc j) (hP (W.suc j)) (ρN (W.suc j)) (hρ (hP (W.suc (W.suc j)))) (ρN (W.suc (W.suc j))) (dim (W.suc (W.suc j))) (dimN (W.suc (W.suc j)))))
               (bx (StepP.pL (B.PK (W.suc (W.suc j)) (b (W.suc (W.suc j)) hs))) ,ᵉ bx (StepP.pX (B.PK (W.suc (W.suc j)) (b (W.suc (W.suc j)) hs))) ,ᵉ bx (StepP.pC (B.PK (W.suc (W.suc j)) (b (W.suc (W.suc j)) hs))))
               refl₂ S₀
  in record
    { D      = StepSc.D S₁
    ; split  = λ L' n h → brj (W.suc j) L' n h ● StepSc.split S₁ L' n h
    ; nL     = StepSc.nL S₁
    ; TL     = StepSc.TL S₁
    ; lay    = StepSc.lay S₁
    ; K      = StepSc.K S₁
    ; ffl    = StepSc.ffl S₁
    ; dE     = StepSc.dE S₁
    ; centre = StepSc.centre S₁ }
