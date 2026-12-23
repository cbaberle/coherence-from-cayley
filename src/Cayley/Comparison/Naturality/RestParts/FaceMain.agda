{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- (R1) for the models at all faces of all cones, in the form that the
-- assembly asks for, together with its splitting by the root of the word.
--
-- (R1) says that the part of a cone that does not involve the top object is
-- the smaller cone.  At the Cayley side's level j, over the hypotheses of
-- Assembly.ConeStepFields:
--
--   hTG-pf      Assembly.LayeredRelationInstance's HTG at every big cone
--               (Assembly.ConeStepFields.KI.At.IB.HTG), by
--               RestParts.FaceInstance.r1G;
--   splitSH-at  FreeFace.RootSplit.SplitT at hTG-pf, at every face, small
--               cone, and label;
--   splitSH-pf  FreeFace.OverParts.AtJ.SplitSH at any SplitHyp' whose first
--               component is hTG-pf (up to a path), as
--               FreeFace.OverParts.h1-pfS consumes it: with sh' built from
--               hTG-pf on the nose, the path argument is λ _ _ _ → refl.
------------------------------------------------------------------------

module Cayley.Comparison.Naturality.RestParts.FaceMain where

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
import Cayley.Comparison.FreeFace.RootSplit as HS
import Cayley.Comparison.FreeFace.OverParts as H1
import Cayley.Comparison.Naturality.RestParts.FaceInstance as HI

module AtJ (j : W.ℕᵉ) (hp : HypP j) (ρN : R1N j) (ρ₊ : H.R1cone (W.suc j)) (ρN₊ : R1N (W.suc j))
           (K : DepN.ℕᵉ) (eK : DepN.⌈ K ⌉ ≡ suc (H.M j)) where

  -- The first peel's (R1) at every big cone, face, small cone, and label.
  hTG-pf : (n : DepN.ℕᵉ) (h : suc K ≤ᵉ n) (L' : Lvl.C' j hp ρN ρ₊ ρN₊ K eK) → KI.KI.At.IB.HTG j hp ρN ρ₊ ρN₊ K eK n h L'
  hTG-pf n h L' t p θ tz pz q =
    HI.Sp.AtD.AtC.AtG.r1G j (num (suc (H.M (W.suc j))) h) (ltA (W.suc j) h)
      (fst L') (fst (snd L')) (fst (snd (snd L'))) (Lvl.hM j hp ρN ρ₊ ρN₊ K eK)
      t p (KI.KI.At.ρs j hp ρN ρ₊ ρN₊ K eK n h L' t p) (Lvl.At.λs j hp ρN ρ₊ ρN₊ K eK n h L')
      θ tz pz q (KI.KI.At.rB j hp ρN ρ₊ ρN₊ K eK n h L' tz pz)

  -- It is split by root.
  splitSH-at : (n : DepN.ℕᵉ) (h : suc K ≤ᵉ n) (L' : Lvl.C' j hp ρN ρ₊ ρN₊ K eK)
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
                 (hTG-pf n h L' t p θ tz pz q)
  splitSH-at n h L' t p θ tz pz q =
    HI.Sp.AtD.AtC.AtG.splitG j (num (suc (H.M (W.suc j))) h) (ltA (W.suc j) h)
      (fst L') (fst (snd L')) (fst (snd (snd L'))) (Lvl.hM j hp ρN ρ₊ ρN₊ K eK)
      t p (KI.KI.At.ρs j hp ρN ρ₊ ρN₊ K eK n h L' t p) (Lvl.At.λs j hp ρN ρ₊ ρN₊ K eK n h L')
      θ tz pz q (KI.KI.At.rB j hp ρN ρ₊ ρN₊ K eK n h L' tz pz)

  -- FreeFace.OverParts's SplitSH, at any SplitHyp' whose first component is hTG-pf.
  splitSH-pf : (sh' : KI.KI.SplitHyp' j hp ρN ρ₊ ρN₊ K eK)
             → ((n : DepN.ℕᵉ) (h : suc K ≤ᵉ n) (L' : Lvl.C' j hp ρN ρ₊ ρN₊ K eK) → fst (sh' n h L') ≡ hTG-pf n h L')
             → H1.AtJ.SplitSH j hp ρN ρ₊ ρN₊ K eK sh'
  splitSH-pf sh' e n h L' t p θ tz pz q =
    tr (λ f → HS.Sp.AtD.AtC.AtG.SplitT j (num (suc (H.M (W.suc j))) h) (ltA (W.suc j) h)
                (fst L') (fst (snd L')) (fst (snd (snd L'))) (Lvl.hM j hp ρN ρ₊ ρN₊ K eK)
                t p (KI.KI.At.ρs j hp ρN ρ₊ ρN₊ K eK n h L' t p) (Lvl.At.λs j hp ρN ρ₊ ρN₊ K eK n h L')
                θ tz pz q (KI.KI.At.rB j hp ρN ρ₊ ρN₊ K eK n h L' tz pz)
                (f t p θ tz pz q))
       (sym (e n h L')) (splitSH-at n h L' t p θ tz pz q)
