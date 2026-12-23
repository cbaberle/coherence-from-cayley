{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- If at every level there is a relation for (C) that splits, then (C) holds
-- at every level by recursion, starting from its lowest instance.
--
-- Relations.Level also asks for a relation on triangles.  In a relation
-- given in advance this would be a coherence of (C) one level further up.
-- We therefore build the triangles from the relation along faces and
-- R(j, 1), by Relations.Step02, when they are needed.
--
--   Inv, ic, R1Ty0  the record of a relation along faces with contractible
--                   total spaces, and R(j, 1) for it;
--   full            a relation with triangles, as in Transfer.Step04, from
--                   these, Tri and fill being those of
--                   Relations.Step02.AtLev at the label triangles;
--   AtState0        at a State: r1lab0 reads (C)'s family at the label faces
--                   off R(j, 1), given that the relation maps to that family
--                   there (LFTy0); Up0.step0 proves R(j+1, 1) from RS(j, 1)
--                   (RSTy0);
--   Diag0.Wire0     the recursion along the diagonal of Transfer.Step01,
--                   with invariant R(j, 1): its step, and its result diag,
--                   over relations RI at every level, their label faces lf,
--                   the base R(0, 1) (base₀), and RS(j, 1) (rs).
------------------------------------------------------------------------

module Cayley.Comparison.Coherence.NextLevel.Step06 where

open import Cayley.Foundations.Prelude
import Cayley.Correctness.Translation.Words as W
import Cayley.Comparison.DependentSide.Tower as DepN
open DepN using (ℕᵉ ; suc ; Thᵉ ; _⊙ᵉ_ ; _≡ᶠ_)
open import Cayley.Comparison.Assembly.TowerHypotheses using (HypP ; hρ ; dim ; dimN)
open import Cayley.Comparison.Assembly.ConeStepBase using (R1N)
open import Cayley.Comparison.Assembly.Interface using (StepP ; StepSᵀ ; Tower ; Cᵀ ; CSᵀ ; _≤ᵉ_ ; ≤r ; ≤p ; Σᵉ ; _,ᵉ_ ; sndᵉ ; ⊤ᵉ ; ttᵉ)
import Cayley.Comparison.Assembly.Tower.Inputs as Fill
open import Cayley.Comparison.Assembly.Joint.FaceModel using (H1J)
open import Cayley.Comparison.Assembly.Joint.Split using (R2J)
open import Cayley.Comparison.Assembly.Joint.LayeredRelation using (CJ)
open import Cayley.Comparison.Assembly.ConeStepFields using (module KI)
import Cayley.Comparison.Assembly.Tower.InputsBuilt as KC
open import Cayley.Comparison.Coherence.Relations.Step06 using (State)
import Cayley.Comparison.Coherence.Relations.Step02 as A0P0
import Cayley.Comparison.Coherence.Transfer.Step04 as W0
import Cayley.Comparison.Coherence.Transfer.Step08 as PW1

------------------------------------------------------------------------
-- The simplicial model at a level without its triangles, and R(j, 1).

record Route0 (k : ℕᵉ) {Λ : Set₁} (CS : Λ → (n : ℕᵉ) → k ≤ᵉ n → Set) : SSet₁ where
  field
    Inv : (L : Λ) {m n : ℕᵉ} (θ : Thᵉ (suc m) (suc n)) (hm : k ≤ᵉ m) (hn : k ≤ᵉ n) → CS L n hn → CS L m hm → Set
    ic  : (L : Λ) {m n : ℕᵉ} (θ : Thᵉ (suc m) (suc n)) (hm : k ≤ᵉ m) (hn : k ≤ᵉ n) (c : CS L n hn)
        → isContr (Σ (CS L m hm) (Inv L θ hm hn c))

R1Ty0 : (k : ℕᵉ) {Λ : Set₁} (CS : Λ → (n : ℕᵉ) → k ≤ᵉ n → Set)
        (restr : (L : Λ) {m n : ℕᵉ} (θ : Thᵉ (suc m) (suc n)) (hm : k ≤ᵉ m) (hn : k ≤ᵉ n) → CS L n hn → CS L m hm)
      → Route0 k CS → SSet₁
R1Ty0 k {Λ} CS restr RI =
  (L : Λ) {m n : ℕᵉ} (θ : Thᵉ (suc m) (suc n)) (hm : k ≤ᵉ m) (hn : k ≤ᵉ n) (c : CS L n hn)
  → Route0.Inv RI L θ hm hn c (restr L θ hm hn c)

-- The triangles from R(j, 1): Relations.Step02.AtLev's generic family.
full : (k : ℕᵉ) {Λ : Set₁} (CS : Λ → (n : ℕᵉ) → k ≤ᵉ n → Set)
       (restr : (L : Λ) {m n : ℕᵉ} (θ : Thᵉ (suc m) (suc n)) (hm : k ≤ᵉ m) (hn : k ≤ᵉ n) → CS L n hn → CS L m hm)
       (Rᶠ : (L : Λ) {l m n : ℕᵉ} (θ : Thᵉ (suc m) (suc n)) (υ : Thᵉ (suc l) (suc m)) (hl : k ≤ᵉ l) (hm : k ≤ᵉ m) (hn : k ≤ᵉ n)
             (c : CS L n hn) → restr L (θ ⊙ᵉ υ) hl hn c ≡ᶠ restr L υ hl hm (restr L θ hm hn c))
       (RI : Route0 k CS) → R1Ty0 k CS restr RI → W0.Route1 k CS
full k CS restr Rᶠ RI R1 = record
  { Inv  = Route0.Inv RI
  ; ic   = Route0.ic RI
  ; Tri  = λ L θ σ hm hn i j d →
             A0P0.AtLev.Tri k (CS L) (restr L) (Rᶠ L) (Route0.Inv RI L) (Route0.ic RI L) (R1 L) θ σ ≤r hm hn i j d
  ; fill = λ L θ σ hm hn i d →
             A0P0.AtLev.fill k (CS L) (restr L) (Rᶠ L) (Route0.Inv RI L) (Route0.ic RI L) (R1 L) θ σ hm hn i d
  }

------------------------------------------------------------------------
-- Coherence.Transfer.Step04.AtState's relation-only parts, for Route0.

module AtState0 (k : ℕᵉ) (T : Tower k) (st : State k T) (P : StepP k (Cᵀ k T) (CSᵀ k T)) where

  open State st
  open StepP P using (C' ; pL)
  open W0.AtState k T st P using (CSΛ ; restrΛ ; DGTy)

  RT0 : SSet₁
  RT0 = Route0 k CSΛ

  R1T0 : RT0 → SSet₁
  R1T0 RI = R1Ty0 k CSΛ restrΛ RI

  fullS : (RI : RT0) → R1T0 RI → W0.Route1 k CSΛ
  fullS RI R1 = full k CSΛ restrΛ (λ L' → RTᶠ (pL L')) RI R1

  LFTy0 : RT0 → DGTy → SSet₁
  LFTy0 RI DG =
    (L' : C') (n : ℕᵉ) (h : suc k ≤ᵉ n) (θ : Thᵉ (suc k) (suc n)) (c : CSᵀ k T (pL L') n (≤p h)) (z : CSΛ L' k ≤r)
    → Route0.Inv RI L' θ ≤r (≤p h) (fst (toA (pL L') n (≤p h)) c) z → DG L' n h θ c (inv (toA (pL L') k ≤r) z)

  r1lab0 : (RI : RT0) (DG : DGTy) → LFTy0 RI DG → R1T0 RI
         → (L' : C') (n : ℕᵉ) (h : suc k ≤ᵉ n) (θ : Thᵉ (suc k) (suc n)) (c : CSᵀ k T (pL L') n (≤p h))
         → DG L' n h θ c (inv (toA (pL L') k ≤r) (restrT (pL L') θ ≤r (≤p h) (fst (toA (pL L') n (≤p h)) c)))
  r1lab0 RI DG lf R1 L' n h θ c =
    lf L' n h θ c (restrT (pL L') θ ≤r (≤p h) (fst (toA (pL L') n (≤p h)) c))
       (R1 L' θ ≤r (≤p h) (fst (toA (pL L') n (≤p h)) c))

  module Up0 (RI : RT0) (R1 : R1T0 RI)
             (S : StepSᵀ k (T ,ᵉ P)) (P' : StepP (suc k) (Cᵀ (suc k) ((T ,ᵉ P) ,ᵉ S)) (CSᵀ (suc k) ((T ,ᵉ P) ,ᵉ S))) where

    open W0.AtState.WithR k T st P (fullS RI R1) R1 using (module N)
    open W0.AtState.WithR.Up k T st P (fullS RI R1) R1 S P' using (CS₊ ; restr₊)

    -- Coherence.Transfer.Step04's Up.RSTy, verbatim.
    RSTy0 : Route0 (suc k) CS₊ → SSet₁
    RSTy0 RI' =
      (L'' : StepP.C' P') {m n : ℕᵉ} (ψ : Thᵉ (suc m) (suc n)) (hm : suc k ≤ᵉ m) (hn : suc k ≤ᵉ n)
      (y : CS₊ L'' n hn) (y' : CS₊ L'' m hm)
      → N.Inv' (StepP.pL P' L'') ψ hm hn (N.coneE⁻ (StepP.pL P' L'') n hn y) (N.coneE⁻ (StepP.pL P' L'') m hm y')
      → Route0.Inv RI' L'' ψ hm hn y y'

    -- Coherence.Transfer.Step04's Up.step, verbatim.
    step0 : (RI' : Route0 (suc k) CS₊) → RSTy0 RI' → R1Ty0 (suc k) CS₊ restr₊ RI'
    step0 RI' rs L'' {m} {n} ψ hm hn y =
      rs L'' ψ hm hn y (restr₊ L'' ψ hm hn y)
         (tr (λ w → N.Inv' L' ψ hm hn (N.coneE⁻ L' n hn y) (N.coneE⁻ L' m hm (N.O.restr' L' ψ hm hn w)))
             (N.coneE-ε L' n hn y)
             (N.R1' L' ψ hm hn (N.coneE⁻ L' n hn y)))
      where
        L' : C'
        L' = StepP.pL P' L''

------------------------------------------------------------------------
-- Coherence.Transfer.Step08.Diag's Wire for Route0.

module Diag0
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

  module M = PW1.Diag hP ρN sh' r2J h1J cJ h1 base
  open M.D.B using (twr' ; stateOf ; DGat ; R1T)

  module AS0 (j : W.ℕᵉ) (t : M.D.R1D j) =
    AtState0 (dim (W.suc j)) (twr' j (M.D.dg j t)) (stateOf j (M.D.dg j t)) (M.Pj j (M.D.dg j t))

  -- by cases on j, where the tower's cones reduce to DGat's
  LFj0 : (j : W.ℕᵉ) (t : M.D.R1D j) → AS0.RT0 j t → SSet₁
  LFj0 W.zero    t RI = AS0.LFTy0 W.zero t RI (DGat W.zero)
  LFj0 (W.suc j) t RI = AS0.LFTy0 (W.suc j) t RI (DGat (W.suc j))

  r1t0 : (j : W.ℕᵉ) (t : M.D.R1D j) (RI : AS0.RT0 j t) → LFj0 j t RI → AS0.R1T0 j t RI → R1T j (M.D.dg j t)
  r1t0 W.zero    t RI lf R1 = AS0.r1lab0 W.zero t RI (DGat W.zero) lf R1
  r1t0 (W.suc j) t RI lf R1 = AS0.r1lab0 (W.suc j) t RI (DGat (W.suc j)) lf R1

  module Wire0
    -- the simplicial model's relation and totals at every level on the
    -- diagonal
    (RI : (j : W.ℕᵉ) (t : M.D.R1D j) → AS0.RT0 j t)
    -- The label faces' reading.
    (lf : (j : W.ℕᵉ) (t : M.D.R1D j) → LFj0 j t (RI j t))
    -- the base: R(0, 1)
    (base₀ : AS0.R1T0 W.zero ttᵉ (RI W.zero ttᵉ))
    -- RS(j, 1), at the State built from the level's own R1T value
    (rs : (j : W.ℕᵉ) (t : M.D.R1D j) (R1 : AS0.R1T0 j t (RI j t))
        → AS0.Up0.RSTy0 j t (RI j t) R1
            (M.Sj j (M.D.dg j t) (M.D.cenAt1 j (M.D.dg j t) (r1t0 j t (RI j t) (lf j t) R1)))
            (M.Pj (W.suc j) (M.D.dg (W.suc j) (t ,ᵉ r1t0 j t (RI j t) (lf j t) R1)))
            (RI (W.suc j) (t ,ᵉ r1t0 j t (RI j t) (lf j t) R1)))
    where

    -- The invariant: R(j, 1) at every face.
    Inv : (j : W.ℕᵉ) → M.D.R1D j → SSet₂
    Inv j t = Σᵉ ⊤ᵉ (λ _ → AS0.R1T0 j t (RI j t))

    step : (j : W.ℕᵉ) (t : M.D.R1D j) → Inv j t → Σᵉ (R1T j (M.D.dg j t)) (λ r → Inv (W.suc j) (t ,ᵉ r))
    step j t i =
      r ,ᵉ (ttᵉ ,ᵉ AS0.Up0.step0 j t (RI j t) (sndᵉ i) (M.Sj j (M.D.dg j t) (M.D.cenAt1 j (M.D.dg j t) r))
                     (M.Pj (W.suc j) (M.D.dg (W.suc j) (t ,ᵉ r))) (RI (W.suc j) (t ,ᵉ r)) (rs j t (sndᵉ i)))
      where
        r : R1T j (M.D.dg j t)
        r = r1t0 j t (RI j t) (lf j t) (sndᵉ i)

    module Rc = M.D.Rec Inv (ttᵉ ,ᵉ base₀) step

    diag : (j : W.ℕᵉ) → M.D.R1D j
    diag = Rc.diag
