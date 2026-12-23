{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- (H1) at one level of the Cayley side follows from its two parts: the
-- paths, proved in FreeFace.PathsLayer, and the cells, assumed here.
--
--   the paths         FreeFace.PathsLayer's pathsPF, at every big cone,
--                     face, and small cone, over any (R1) hypotheses;
--   the cells         CellsH1, the second component of
--                     Assembly.ConeStepFields's H1h
--                     (Assembly.LayeredRelation.Sup.TopS.H1T: the label
--                     cone's cells level by level, level 0 included, and the
--                     top cell), a parameter.
--
-- CellsH1 is not provable from Assembly.ConeStepFields's hypotheses alone.
-- The ⊤⊤-model reads the label cone's cells only through the first peel's
-- (R1) hT (Assembly.FaceRelation.ThG.PT.E), an arbitrary equivalence of the
-- words rooted at θ and below with the label cone's cells, so a twist of hT
-- that mixes the words rooted at θ with the lower ones makes the free face
-- constant in the value.  The right statement is CellsH1S: the cells over an
-- hT that is split by root (FreeFace.RootSplit.SplitT), as restriction along
-- the inclusion is.  h1-pfS assembles (H1) from it.
------------------------------------------------------------------------

module Cayley.Comparison.FreeFace.OverParts where

open import Cayley.Foundations.Prelude
open import Cayley.Instances.SemiSimplicialTypes using (Δ₊)
import Cayley.Correctness.Translation.Words as W
import Cayley.Comparison.DependentSide.Tower as DepN
open DepN using (suc)
open import Cayley.Comparison.Assembly.Interface using (_≤ᵉ_)
import Cayley.Comparison.Assembly.PeelingHypotheses as H
import Cayley.Comparison.Assembly.ConePeeling as ConePeeling
import Cayley.Comparison.Assembly.FaceModels as FaceModels
open import Cayley.Comparison.Assembly.TowerHypotheses using (HypP)
open import Cayley.Comparison.Assembly.ConeStepBase using (R1N ; num ; ltA ; module Lvl)
import Cayley.Comparison.Assembly.ConeStepFields as KI
import Cayley.Comparison.FreeFace.PathsLayer as HP
import Cayley.Comparison.FreeFace.RootSplit as HS

module AtJ (j : W.ℕᵉ) (hp : HypP j) (ρN : R1N j) (ρ₊ : H.R1cone (W.suc j)) (ρN₊ : R1N (W.suc j))
           (K : DepN.ℕᵉ) (eK : DepN.⌈ K ⌉ ≡ suc (H.M j)) where

  -- The cells part of (H1), at every big cone, face, small cone, and
  -- label: the second component of Assembly.ConeStepFields's H1h.
  CellsH1 : KI.KI.SplitHyp' j hp ρN ρ₊ ρN₊ K eK → SSet₁
  CellsH1 sh' =
    (n : DepN.ℕᵉ) (h : suc K ≤ᵉ n) (L' : Lvl.C' j hp ρN ρ₊ ρN₊ K eK)
    (θ : Δ₊ (suc (ConePeeling.M j)) (num (suc (H.M (W.suc j))) h))
    (t : KI.KI.At.A.Sm.Ftop j hp ρN ρ₊ ρN₊ K eK n h L')
    (p : KI.KI.At.A.Sm.φtop j hp ρN ρ₊ ρN₊ K eK n h L' t)
    (μ : KI.KI.At.IB.I.P.SA.Cells j hp ρN ρ₊ ρN₊ K eK n h L' t p (KI.KI.At.ρs j hp ρN ρ₊ ρN₊ K eK n h L' t p)
                                   (Lvl.At.λs j hp ρN ρ₊ ρN₊ K eK n h L'))
    (tz : KI.KI.At.A.Tp.Ftop j hp ρN ρ₊ ρN₊ K eK n h L')
    (pz : KI.KI.At.A.Tp.φtop j hp ρN ρ₊ ρN₊ K eK n h L' tz)
    (q : FaceModels.AtTheta.Qθ j (num (suc (H.M (W.suc j))) h) θ
           (KI.KI.At.A.X j hp ρN ρ₊ ρN₊ K eK n h L') (KI.KI.At.A.F j hp ρN ρ₊ ρN₊ K eK n h L')
           (KI.KI.At.A.φ j hp ρN ρ₊ ρN₊ K eK n h L') t tz)
    → KI.KI.At.B.KA.AtC.C1.ThT.Sup.TopS.H1T j hp ρN ρ₊ ρN₊ K eK n h L'
        t p (KI.KI.At.ρs j hp ρN ρ₊ ρN₊ K eK n h L' t p) (Lvl.At.λs j hp ρN ρ₊ ρN₊ K eK n h L')
        θ tz pz q (KI.KI.At.rB j hp ρN ρ₊ ρN₊ K eK n h L' tz pz)
        (KI.KI.At.SFt j hp ρN ρ₊ ρN₊ K eK n h L' θ t p tz pz q) (KI.KI.At.sfCt j hp ρN ρ₊ ρN₊ K eK n h L' θ t p tz pz q)
        (fst (sh' n h L') t p θ tz pz q) (fst (snd (sh' n h L')) t p θ tz pz q)
        (fst (KI.KI.At.IB.I.P.Sml.cellsS j hp ρN ρ₊ ρN₊ K eK n h L' t p) μ)

  -- (H1), with the paths layer proved.
  h1-pf : (sh' : KI.KI.SplitHyp' j hp ρN ρ₊ ρN₊ K eK) → CellsH1 sh' → KI.KI.WithS.H1Hyp j hp ρN ρ₊ ρN₊ K eK sh'
  h1-pf sh' cells n h L' θ t p μ =
      (λ tz q → HP.L0.AtD.AtC.AtK.pathsPF j (num (suc (H.M (W.suc j))) h) (ltA (W.suc j) h)
                  (fst L') (fst (snd L')) (fst (snd (snd L'))) (Lvl.hM j hp ρN ρ₊ ρN₊ K eK)
                  t p (KI.KI.At.ρs j hp ρN ρ₊ ρN₊ K eK n h L' t p) (Lvl.At.λs j hp ρN ρ₊ ρN₊ K eK n h L')
                  θ (KI.KI.At.rB j hp ρN ρ₊ ρN₊ K eK n h L')
                  (fst (sh' n h L') t p θ) (fst (snd (sh' n h L')) t p θ)
                  (fst (KI.KI.At.IB.I.P.Sml.cellsS j hp ρN ρ₊ ρN₊ K eK n h L' t p) μ)
                  tz q)
    , cells n h L' θ t p μ

  -- The corrected hypothesis (FreeFace.RootSplit): the first peel's (R1) split
  -- by root, at every face, small cone, and label.
  SplitSH : KI.KI.SplitHyp' j hp ρN ρ₊ ρN₊ K eK → SSet₁
  SplitSH sh' =
    (n : DepN.ℕᵉ) (h : suc K ≤ᵉ n) (L' : Lvl.C' j hp ρN ρ₊ ρN₊ K eK)
    (t : KI.KI.At.A.Sm.Ftop j hp ρN ρ₊ ρN₊ K eK n h L')
    (p : KI.KI.At.A.Sm.φtop j hp ρN ρ₊ ρN₊ K eK n h L' t)
    (θ : Δ₊ (suc (ConePeeling.M j)) (num (suc (H.M (W.suc j))) h))
    (tz : KI.KI.At.A.Tp.Ftop j hp ρN ρ₊ ρN₊ K eK n h L')
    (pz : KI.KI.At.A.Tp.φtop j hp ρN ρ₊ ρN₊ K eK n h L' tz)
    (q : FaceModels.AtTheta.Qθ j (num (suc (H.M (W.suc j))) h) θ
           (KI.KI.At.A.X j hp ρN ρ₊ ρN₊ K eK n h L') (KI.KI.At.A.F j hp ρN ρ₊ ρN₊ K eK n h L')
           (KI.KI.At.A.φ j hp ρN ρ₊ ρN₊ K eK n h L') t tz)
    → HS.Sp.AtD.AtC.AtG.SplitT j (num (suc (H.M (W.suc j))) h) (ltA (W.suc j) h)
        (fst L') (fst (snd L')) (fst (snd (snd L'))) (Lvl.hM j hp ρN ρ₊ ρN₊ K eK)
        t p (KI.KI.At.ρs j hp ρN ρ₊ ρN₊ K eK n h L' t p) (Lvl.At.λs j hp ρN ρ₊ ρN₊ K eK n h L')
        θ tz pz q (KI.KI.At.rB j hp ρN ρ₊ ρN₊ K eK n h L' tz pz)
        (fst (sh' n h L') t p θ tz pz q)

  -- What remains of (H1), corrected: the cells part over split (R1).
  CellsH1S : KI.KI.SplitHyp' j hp ρN ρ₊ ρN₊ K eK → SSet₁
  CellsH1S sh' = SplitSH sh' → CellsH1 sh'

  h1-pfS : (sh' : KI.KI.SplitHyp' j hp ρN ρ₊ ρN₊ K eK) → SplitSH sh' → CellsH1S sh'
         → KI.KI.WithS.H1Hyp j hp ρN ρ₊ ρN₊ K eK sh'
  h1-pfS sh' sp cells = h1-pf sh' (cells sp)
