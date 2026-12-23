{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- The hypotheses of the split of a cone, assembled from the equivalences at
-- the first peel, with the second peel and the cube as parameters.
--
-- At the Cayley side's level j, this builds the field sh' of
-- Assembly.ConeStepFields (of type SplitHyp') from:
--
--   hTG     RestParts.FaceMain.AtJ.hTG-pf ((R1) at the first peel);
--   WG      WGT at hTG-pf, (R1) for the second peel of the ⊤⊤-model:
--           a parameter, WGc;
--   hX, rX  HXT, RXT at the derived hTd, h⊤d, r⊤d, (R1) for the second peel
--           of the big cone: parameters, HXc, RXc;
--   cX      RestParts.ConeRest.CX.AtD.cX;
--   g2, q2, f2  the cube ((R2) for the last peel): parameters G2c, Q2c, F2c.
--
--   sh'     KI.SplitHyp', whose first component is hTG-pf on the nose;
--   splitSH its splitting by root, FreeFace.OverParts.AtJ.SplitSH, by
--           RestParts.FaceMain.splitSH-pf with the path argument refl;
--   h⊤c, r⊤c  Assembly.ConeSplit's h⊤, r⊤ derived at WG
--           (Assembly.LayeredRelationInstance.h⊤d, r⊤d).
--
-- The parameter types are named here (as Assembly.ConeStepFields names
-- SplitH'), so that a proof of a square can be stated against them verbatim.
------------------------------------------------------------------------

module Cayley.Comparison.Naturality.SecondPeel.SplitHypotheses where

open import Cayley.Foundations.Prelude
import Cayley.Correctness.Translation.Words as W
import Cayley.Comparison.DependentSide.Tower as DepN
open DepN using (suc)
open import Cayley.Comparison.Assembly.Interface using (_≤ᵉ_)
import Cayley.Comparison.Assembly.PeelingHypotheses as H
open import Cayley.Comparison.Assembly.TowerHypotheses using (HypP)
open import Cayley.Comparison.Assembly.ConeStepBase using (R1N ; num ; ltA ; cellsC ; ρat ; module Lvl)
import Cayley.Comparison.Assembly.ConeStepFields as KI
import Cayley.Comparison.FreeFace.OverParts as H1
import Cayley.Comparison.Naturality.RestParts.FaceMain as HTPf
import Cayley.Comparison.Naturality.RestParts.ConeRest as SHC

module AtJ (j : W.ℕᵉ) (hp : HypP j) (ρN : R1N j) (ρ₊ : H.R1cone (W.suc j)) (ρN₊ : R1N (W.suc j))
           (K : DepN.ℕᵉ) (eK : DepN.⌈ K ⌉ ≡ suc (H.M j)) where

  -- The first peel, at every big cone.
  hTG : (n : DepN.ℕᵉ) (h : suc K ≤ᵉ n) (L' : Lvl.C' j hp ρN ρ₊ ρN₊ K eK) → KI.KI.At.IB.HTG j hp ρN ρ₊ ρN₊ K eK n h L'
  hTG = HTPf.AtJ.hTG-pf j hp ρN ρ₊ ρN₊ K eK

  ----------------------------------------------------------------------
  -- The remaining hypotheses' types at hTG, by name.

  -- The second peel's (R1) tower (the WGT square).
  WGc : (n : DepN.ℕᵉ) (h : suc K ≤ᵉ n) (L' : Lvl.C' j hp ρN ρ₊ ρN₊ K eK) → Set
  WGc n h L' = KI.KI.At.IB.WGT j hp ρN ρ₊ ρN₊ K eK n h L' (hTG n h L')

  module AtW (n : DepN.ℕᵉ) (h : suc K ≤ᵉ n) (L' : Lvl.C' j hp ρN ρ₊ ρN₊ K eK) (WG : WGc n h L') where

    -- Assembly.ConeSplit's hT, h⊤, r⊤, derived (Assembly.LayeredRelationInstance).
    hTc = KI.KI.At.IB.hTd j hp ρN ρ₊ ρN₊ K eK n h L' (hTG n h L')
    h⊤c = KI.KI.At.IB.h⊤d j hp ρN ρ₊ ρN₊ K eK n h L' (hTG n h L') WG
    r⊤c = KI.KI.At.IB.r⊤d j hp ρN ρ₊ ρN₊ K eK n h L' (hTG n h L') WG

    -- The big cone's top-rest (R1) (the HXT square), its last level, and
    -- (R2).
    HXc : Set
    HXc = KI.KI.At.IB.I.Hyps1.HXT j hp ρN ρ₊ ρN₊ K eK n h L' hTc h⊤c r⊤c

    RXc : HXc → Set
    RXc = KI.KI.At.IB.I.Hyps1.RXT j hp ρN ρ₊ ρN₊ K eK n h L' hTc h⊤c r⊤c

    CXc : Set
    CXc = KI.KI.At.IB.I.Hyps1.CXT j hp ρN ρ₊ ρN₊ K eK n h L' hTc h⊤c r⊤c

    G2c : HXc → Set
    G2c = KI.KI.At.IB.I.Hyps1.G2T j hp ρN ρ₊ ρN₊ K eK n h L' hTc h⊤c r⊤c

    Q2c : (hX : HXc) → G2c hX → Set
    Q2c = KI.KI.At.IB.I.Hyps1.Q2T j hp ρN ρ₊ ρN₊ K eK n h L' hTc h⊤c r⊤c

    F2c : (hX : HXc) → RXc hX → (g2 : G2c hX) → Q2c hX g2 → Set
    F2c = KI.KI.At.IB.I.Hyps1.F2T j hp ρN ρ₊ ρN₊ K eK n h L' hTc h⊤c r⊤c

    -- cX, proved (RestParts.ConeRest).
    cXc : CXc
    cXc = SHC.CX.AtD.cX j (num (suc (H.M (W.suc j))) h) (ltA (W.suc j) h) (fst L') (fst (snd L')) (fst (snd (snd L')))
                        (Lvl.hM j hp ρN ρ₊ ρN₊ K eK)
            {cellsC (W.suc j) L' (num (suc (H.M (W.suc j))) h) (ltA (W.suc j) h)} {Lvl.At.λs j hp ρN ρ₊ ρN₊ K eK n h L'}
            {KI.KI.At.ρs j hp ρN ρ₊ ρN₊ K eK n h L'} {ρat (W.suc j) ρ₊ ρN₊ h (fst L') (fst (snd L')) (fst (snd (snd L')))}
            {λ x → KI.KI.At.rB j hp ρN ρ₊ ρN₊ K eK n h L' (KI.KI.At.A.Ftx j hp ρN ρ₊ ρN₊ K eK n h L' x)
                                                         (KI.KI.At.A.φtx j hp ρN ρ₊ ρN₊ K eK n h L' x)}
            {Lvl.At.μx j hp ρN ρ₊ ρN₊ K eK n h L'} {hTc} {h⊤c} {r⊤c}

  ----------------------------------------------------------------------
  -- sh', over the squares and (R2).

  module Asm (WG : (n : DepN.ℕᵉ) (h : suc K ≤ᵉ n) (L' : Lvl.C' j hp ρN ρ₊ ρN₊ K eK) → WGc n h L')
             (hX : (n : DepN.ℕᵉ) (h : suc K ≤ᵉ n) (L' : Lvl.C' j hp ρN ρ₊ ρN₊ K eK) → AtW.HXc n h L' (WG n h L'))
             (rX : (n : DepN.ℕᵉ) (h : suc K ≤ᵉ n) (L' : Lvl.C' j hp ρN ρ₊ ρN₊ K eK) → AtW.RXc n h L' (WG n h L') (hX n h L'))
             (g2 : (n : DepN.ℕᵉ) (h : suc K ≤ᵉ n) (L' : Lvl.C' j hp ρN ρ₊ ρN₊ K eK) → AtW.G2c n h L' (WG n h L') (hX n h L'))
             (q2 : (n : DepN.ℕᵉ) (h : suc K ≤ᵉ n) (L' : Lvl.C' j hp ρN ρ₊ ρN₊ K eK)
                 → AtW.Q2c n h L' (WG n h L') (hX n h L') (g2 n h L'))
             (f2 : (n : DepN.ℕᵉ) (h : suc K ≤ᵉ n) (L' : Lvl.C' j hp ρN ρ₊ ρN₊ K eK)
                 → AtW.F2c n h L' (WG n h L') (hX n h L') (rX n h L') (g2 n h L') (q2 n h L')) where

    sh' : KI.KI.SplitHyp' j hp ρN ρ₊ ρN₊ K eK
    sh' n h L' = hTG n h L' , WG n h L' , hX n h L' , rX n h L' , AtW.cXc n h L' (WG n h L')
               , g2 n h L' , q2 n h L' , f2 n h L'

    -- Its first component is hTG-pf on the nose, so it is split by root.
    splitSH : H1.AtJ.SplitSH j hp ρN ρ₊ ρN₊ K eK sh'
    splitSH = HTPf.AtJ.splitSH-pf j hp ρN ρ₊ ρN₊ K eK sh' (λ _ _ _ → refl)
