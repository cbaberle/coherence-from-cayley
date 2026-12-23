{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- The comparison SST≤ N ≃ Dep≤ N holds for every N, given (C) at the lowest
-- level.
--
-- Gen, at any State's tables over data P, (C)'s family DG with
-- contractible totals icDG on the tower's cones:
--   RI₀    the label-face presentation (Relations.Step03.LabelFaces, G := DG
--          through inv toA) with the tables' path relation above the label
--          faces, and its totals (singletons; icDG moved along toA at the
--          label faces), in the form of Step06;
--   lf₀    at the label faces RI₀ maps to DG;
--   base₀  R(0, 1) for RI₀ from (C) read at the label faces (R1DG: DG at the
--          read-back restriction), and refl above them.
-- Inst, at Transfer.Step08.Diag's parameters: Gen at level 0 (the joint's
-- State), icDG by NextLevel.Step02 at (0, sh' 0, h1 0); then
-- NextLevel.Step07's FromBase: the diagonal from r0 :
-- Relations.Hypotheses.R1T 0 (dg 0 tt), (C) at level 0.  AtFinal: the
-- comparison from r0, at Assembly.Tower.Main's parameters with
-- Relations.Step07's base.
------------------------------------------------------------------------

module Cayley.Comparison.Coherence.NextLevel.Step08 where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences using (Σ-base)
open import Cayley.Foundations.IteratedIdentity using (contr-≃)
import Cayley.Correctness.Translation.Words as W
import Cayley.Comparison.DependentSide.Tower as DepN
open DepN using (ℕᵉ ; suc ; Thᵉ)
open import Cayley.Comparison.Assembly.TowerHypotheses using (HypP ; hρ ; dim ; dimN)
open import Cayley.Comparison.Assembly.ConeStepBase using (R1N)
open import Cayley.Comparison.Assembly.Interface using (StepP ; Tower ; Cᵀ ; CSᵀ ; _≤ᵉ_ ; ≤r ; ≤s ; ≤p ; ttᵉ)
import Cayley.Comparison.Assembly.Tower.Inputs as Fill
open import Cayley.Comparison.Assembly.Joint.FaceModel using (H1J)
open import Cayley.Comparison.Assembly.Joint.Split using (R2J)
open import Cayley.Comparison.Assembly.Joint.LayeredRelation using (CJ)
open import Cayley.Comparison.Assembly.ConeStepFields using (module KI)
import Cayley.Comparison.Assembly.Tower.InputsBuilt as KC
open import Cayley.Comparison.Coherence.Relations.Step06 using (State)
import Cayley.Comparison.Coherence.Relations.Step07 as BB
open import Cayley.Comparison.Assembly.Joint.FreeFace using (h1J-pf)
import Cayley.Comparison.CayleySide.TruncatedTypes as SL
import Cayley.Comparison.Coherence.Transfer.Step01 as P1
import Cayley.Comparison.Coherence.Relations.Step03 as IdG
import Cayley.Comparison.Coherence.Transfer.Step04 as W0
import Cayley.Comparison.Coherence.NextLevel.Step02 as IC0
import Cayley.Comparison.Coherence.NextLevel.Step06 as IC3
import Cayley.Comparison.Coherence.NextLevel.Step07 as IC5

------------------------------------------------------------------------
-- At any State.

module Gen (k : ℕᵉ) (T : Tower k) (st : State k T) (P : StepP k (Cᵀ k T) (CSᵀ k T))
  (DG : W0.AtState.DGTy k T st P)
  (icDG : (L' : StepP.C' P) (n : ℕᵉ) (h : suc k ≤ᵉ n) (θ : Thᵉ (suc k) (suc n)) (c : CSᵀ k T (StepP.pL P L') n (≤p h))
        → isContr (Σ (CSᵀ k T (StepP.pL P L') k ≤r) (DG L' n h θ c)))
  where

  open State st
  open StepP P using (C' ; pL)
  open W0.AtState k T st P using (CSΛ ; restrΛ)

  G : (L' : C') {n : ℕᵉ} (h : suc k ≤ᵉ n) (θ : Thᵉ (suc k) (suc n)) → CSΛ L' n (≤p h) → CSΛ L' k ≤r → Set
  G L' {n} h θ c z = DG L' n h θ (inv (toA (pL L') n (≤p h)) c) (inv (toA (pL L') k ≤r) z)

  InvH : (L' : C') {m n : ℕᵉ} (θ : Thᵉ (suc (suc m)) (suc n)) (hm : k ≤ᵉ m) (hn : k ≤ᵉ n)
       → CSΛ L' n hn → CSΛ L' (suc m) (≤s hm) → Set
  InvH L' θ hm hn c c' = restrT (pL L') θ (≤s hm) hn c ≡ c'

  module LF (L' : C') = IdG.LabelFaces k (CSΛ L') (restrΛ L') (G L') (InvH L')

  icG : (L' : C') {n : ℕᵉ} (h : suc k ≤ᵉ n) (θ : Thᵉ (suc k) (suc n)) (c : CSΛ L' n (≤p h))
      → isContr (Σ (CSΛ L' k ≤r) (G L' h θ c))
  icG L' {n} h θ c =
    contr-≃ (Σ-base (≃-sym (toA (pL L') k ≤r)) (DG L' n h θ (inv (toA (pL L') n (≤p h)) c)))
            (icDG L' n h θ (inv (toA (pL L') n (≤p h)) c))

  icH : (L' : C') {m n : ℕᵉ} (θ : Thᵉ (suc (suc m)) (suc n)) (hm : k ≤ᵉ m) (hn : k ≤ᵉ n) (c : CSΛ L' n hn)
      → isContr (Σ (CSΛ L' (suc m) (≤s hm)) (InvH L' θ hm hn c))
  icH L' θ hm hn c = singl-contr (restrT (pL L') θ (≤s hm) hn c)

  ic : (L' : C') {m n : ℕᵉ} (θ : Thᵉ (suc m) (suc n)) (hm : k ≤ᵉ m) (hn : k ≤ᵉ n) (c : CSΛ L' n hn)
     → isContr (Σ (CSΛ L' m hm) (LF.Inv L' θ hm hn c))
  ic L' θ ≤r ≤r c = singl-contr (restrT (pL L') θ ≤r ≤r c)
  ic L' {n = suc n} θ ≤r (≤s hn) c = icG L' (IdG.up hn) θ (IdG.trˢ (CSΛ L' (suc n)) (IdG.pu hn) c)
  ic L' θ (≤s hm) hn c = icH L' θ hm hn c

  RI₀ : IC3.Route0 k CSΛ
  RI₀ = record { Inv = λ L' → LF.Inv L' ; ic = ic }

  -- The label faces' reading.
  lf₀ : IC3.AtState0.LFTy0 k T st P RI₀ DG
  lf₀ L' n h θ c z u =
    tr (λ c' → DG L' n h θ c' (inv (toA (pL L') k ≤r) z)) (inv-η (toA (pL L') n (≤p h)) c)
       (fst (LF.Inv-β L' h θ (fst (toA (pL L') n (≤p h)) c) z) u)

  -- R(0, 1) for RI₀, from (C) in r1lab's form.
  R1DG : SSet₁
  R1DG = (L' : C') (n : ℕᵉ) (h : suc k ≤ᵉ n) (θ : Thᵉ (suc k) (suc n)) (c : CSᵀ k T (pL L') n (≤p h))
       → DG L' n h θ c (inv (toA (pL L') k ≤r) (restrT (pL L') θ ≤r (≤p h) (fst (toA (pL L') n (≤p h)) c)))

  module WithC (r1 : R1DG) where

    R1G : (L' : C') {n : ℕᵉ} (h : suc k ≤ᵉ n) (θ : Thᵉ (suc k) (suc n)) (c : CSΛ L' n (≤p h)) → G L' h θ c (restrT (pL L') θ ≤r (≤p h) c)
    R1G L' {n} h θ c =
      tr (λ y → DG L' n h θ (inv (toA (pL L') n (≤p h)) c) (inv (toA (pL L') k ≤r) (restrT (pL L') θ ≤r (≤p h) y)))
         (inv-ε (toA (pL L') n (≤p h)) c)
         (r1 L' n h θ (inv (toA (pL L') n (≤p h)) c))

    base₀ : IC3.AtState0.R1T0 k T st P RI₀
    base₀ L' = LF.R.R1 L' (icG L') (R1G L') (icH L') (λ θ hm hn c → refl)

------------------------------------------------------------------------
-- At the diagonal's level 0.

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

  module D0 = IC3.Diag0 hP ρN sh' r2J h1J cJ h1 base

  ho₀ = D0.M.D.dg W.zero ttᵉ

  module G0 = Gen (dim (W.suc W.zero)) (D0.M.D.B.twr' W.zero ho₀) (D0.M.D.B.stateOf W.zero ho₀) (D0.M.Pj W.zero ho₀)
                  (D0.M.D.B.DGat W.zero)
                  (λ L' n h θ c → IC0.G.icDG W.zero (hP W.zero) (ρN W.zero) (hρ (hP (W.suc W.zero))) (ρN (W.suc W.zero))
                                             (dim (W.suc W.zero)) (dimN (W.suc W.zero)) (sh' W.zero) (h1 W.zero) L' h θ c)

  -- The diagonal from (C) at level 0.
  diag : D0.M.D.B.R1T W.zero ho₀ → (j : W.ℕᵉ) → D0.M.D.R1D j
  diag r0 = IC5.Inst.FromBase.diag hP ρN sh' r2J h1J cJ h1 base G0.RI₀ G0.lf₀ (G0.WithC.base₀ r0)

------------------------------------------------------------------------
-- SST≃Dep from (C) at level 0.

module AtFinal
  (hP : (j : W.ℕᵉ) → HypP j)
  (ρN : (j : W.ℕᵉ) → R1N j)
  (sh' : (j : W.ℕᵉ) → KI.SplitHyp' j (hP j) (ρN j) (hρ (hP (W.suc j))) (ρN (W.suc j)) (dim (W.suc j)) (dimN (W.suc j)))
  (r2J : R2J)
  (h1 : (j : W.ℕᵉ) → KI.WithS.H1Hyp j (hP j) (ρN j) (hρ (hP (W.suc j))) (ρN (W.suc j)) (dim (W.suc j)) (dimN (W.suc j)) (sh' j))
  where

  module AF = P1.AtFinal hP ρN sh' r2J h1

  R1T₀ : SSet₁
  R1T₀ = AF.D.B.R1T W.zero (AF.D.dg W.zero ttᵉ)

  SST≃Dep : R1T₀ → (N : DepN.ℕᵉ) → SL.SST≤ DepN.⌈ N ⌉ ≃ DepN.Dep≤ N
  SST≃Dep r0 = AF.FinalD.SST≃Dep (Inst.diag hP ρN sh' r2J h1J-pf AF.cJ' h1 (BB.At.base hP ρN sh' r2J h1J-pf AF.cJ' h1) r0)
