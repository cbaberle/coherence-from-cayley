{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- From (R1), (R2), (H1), and (C): the layered relation at a face, its free
-- faces, and its centre, which complete a step of the induction.
--
-- In words, (R1) says that the rest part of a peel is the smaller cone, (R2)
-- that the top part is a product over the faces, (H1) that each cell through
-- a face has the matching cell of the face's own cone as a free face, and
-- (C) that the comparison commutes with restriction to a face.
--
--   SplitH'      Assembly.ConeSplit's hypotheses with hT, h⊤, r⊤ replaced by
--                their forms at every label of the cone (HTG, WGT,
--                Assembly.LayeredRelationInstance): (R1).  WGT is
--                Assembly.FaceRelation's tower StT at the cone's (R1) rB:
--                (R1) for the second peel, level by level, at the points of
--                the label cone's ⊤-model over its own lower cells only (Q',
--                the top parts τ; over every point it would be false from
--                level 1 on).  toSH gives Assembly.ConeStepBase's SplitH,
--                with hT, h⊤, r⊤ derived (Assembly.LayeredRelationInstance's
--                hTd, h⊤d, r⊤d: WGT at τ := fst (μx x));
--   Kθ, dE       Assembly.LayeredRelationWhole's K and
--                Assembly.LayeredRelationInstance's dEx at the small cone
--                coneE c and the face thΔ θ;
--   H1h          (H1) in support form at every face and small cone: at the
--                paths a based path space (PathForm), at each level i ≥ 1 of
--                the cells a product of Support.FreeFaceProperty.Lift at
--                Level i for the face's ⊤⊤-model (LiftForm), at level 0 a
--                product of the identity step's lifts over
--                LevelZero.Statement's datum (LiftFormP IdArg IdPt IdLift;
--                SFt = Assembly.SlotForms.SFM.SF, by cases); ffl from it;
--   CentreO      (C) in its original form: an element of the data through θ
--                (Assembly.LayeredRelationWhole.DG) at the cone
--                corresponding to DependentSide.Tower's restriction of c,
--                through the comparison e, eS built so far; centreOf, its
--                Rel form through dEG.
--
-- With --lossy-unification: the cones and layers in Assembly.ConePeeling's
-- spelling meet Assembly.ConeStepBase's and Assembly.LayeredCones's by
-- comparing arguments.
------------------------------------------------------------------------

module Cayley.Comparison.Assembly.ConeStepFields where

open import Cayley.Foundations.Prelude
open import Cayley.Instances.SemiSimplicialTypes using (Δ₊)
import Cayley.Correctness.Translation.Words as W
import Cayley.Comparison.DependentSide.Tower as DepN
open DepN using (suc)
open import Cayley.Comparison.DependentSide.ThinningProducts using (⌜_⌝)
open import Cayley.Comparison.Assembly.Interface using (_≤ᵉ_ ; ≤r ; ≤p)
import Cayley.Comparison.CayleySide.Main as CayleySide
import Cayley.Comparison.Assembly.PeelingHypotheses as H
import Cayley.Comparison.Assembly.ConePeeling as ConePeeling
import Cayley.Comparison.Assembly.FaceGraphs as FaceGraphs
open import Cayley.Comparison.Assembly.TowerHypotheses using (HypP ; hρ)
open import Cayley.Comparison.Assembly.ConeStepBase using (R1N ; num ; ltA ; ρat ; cellsC ; R1P ; module Lvl)
open import Cayley.Comparison.Assembly.ConeStep using (module LvlS)
open import Cayley.Comparison.Assembly.LayeredCones using (module AtLvl)
open import Cayley.Comparison.Assembly.SupportForms using (PathForm ; pfC)
open import Cayley.Comparison.Assembly.SlotForms using (module SFM)
import Cayley.Comparison.Assembly.FaceRelation as KTh
import Cayley.Comparison.Assembly.LayeredRelationInstance as KB

module KI (j : W.ℕᵉ) (hp : HypP j) (ρN : R1N j) (ρ₊ : H.R1cone (W.suc j)) (ρN₊ : R1N (W.suc j))
          (K : DepN.ℕᵉ) (eK : DepN.⌈ K ⌉ ≡ suc (H.M j)) where

  module At (n : DepN.ℕᵉ) (h : suc K ≤ᵉ n) (L' : Lvl.C' j hp ρN ρ₊ ρN₊ K eK) where

    module B = KB.AtD j (num (suc (H.M (W.suc j))) h) (ltA (W.suc j) h) (fst L') (fst (snd L')) (fst (snd (snd L')))
                        (Lvl.hM j hp ρN ρ₊ ρN₊ K eK)
    module A = B.A

    -- The cone's (R1) at every label, as Assembly.ConeStepBase spells ρu.
    rB : (tz : A.Tp.Ftop) (pz : A.Tp.φtop tz) → A.Tp.AtTop.R1c tz pz
    rB tz pz = tr (R1P j A.X A.F A.φ) {x = suc (H.M j) , H.Mo.<-suc j (H.M j) , tz , pz}
                  {y = suc (ConePeeling.M j) , Lvl.hM j hp ρN ρ₊ ρN₊ K eK , tz , pz} refl (hρ hp A.X A.F A.φ tz pz)

    -- The small cones' (R1).
    ρs : (t : A.Sm.Ftop) (p : A.Sm.φtop t) → A.Sm.AtTop.R1c t p
    ρs = ρN (num (suc (H.M (W.suc j))) h) (Lvl.At.B2.hn j hp ρN ρ₊ ρN₊ K eK n h L') A.X A.F A.φ

    module IB = B.In (cellsC (W.suc j) L' (num (suc (H.M (W.suc j))) h) (ltA (W.suc j) h))
                     (Lvl.At.λs j hp ρN ρ₊ ρN₊ K eK n h L') ρs
                     (ρat (W.suc j) ρ₊ ρN₊ h (fst L') (fst (snd L')) (fst (snd (snd L'))))
                     rB (Lvl.At.μx j hp ρN ρ₊ ρN₊ K eK n h L')

    -- Assembly.ConeSplit's hypotheses, with hT, h⊤, r⊤ at every label.
    SplitH' : Set
    SplitH' =
      Σ IB.HTG (λ hTG → Σ (IB.WGT hTG) (λ WG →
        Σ (IB.I.Hyps1.HXT (IB.hTd hTG) (IB.h⊤d hTG WG) (IB.r⊤d hTG WG)) (λ hX →
        Σ (IB.I.Hyps1.RXT (IB.hTd hTG) (IB.h⊤d hTG WG) (IB.r⊤d hTG WG) hX) (λ rX →
        Σ (IB.I.Hyps1.CXT (IB.hTd hTG) (IB.h⊤d hTG WG) (IB.r⊤d hTG WG)) (λ cX →
        Σ (IB.I.Hyps1.G2T (IB.hTd hTG) (IB.h⊤d hTG WG) (IB.r⊤d hTG WG) hX) (λ g2 →
        Σ (IB.I.Hyps1.Q2T (IB.hTd hTG) (IB.h⊤d hTG WG) (IB.r⊤d hTG WG) hX g2) (λ q2 →
          IB.I.Hyps1.F2T (IB.hTd hTG) (IB.h⊤d hTG WG) (IB.r⊤d hTG WG) hX rX g2 q2)))))))

    toSH : SplitH' → Lvl.At.SplitH j hp ρN ρ₊ ρN₊ K eK n h L'
    toSH (hTG , WG , hX , rX , cX , g2 , q2 , f2) = IB.hTd hTG , IB.h⊤d hTG WG , IB.r⊤d hTG WG , hX , rX , cX , g2 , q2 , f2

    -- (H1) in support form, at the ⊤⊤-model of every face θ: at level 0
    -- over the identity step's datum (LevelZero.Statement: the level-0 datum δ₀
    -- carries the free face, so LiftForm zero is not available), above
    -- it Assembly.SupportForms's LiftForm.
    SFt : (θ : Δ₊ (suc (ConePeeling.M j)) (num (suc (H.M (W.suc j))) h)) (t : A.Sm.Ftop) (p : A.Sm.φtop t)
          (tz : A.Tp.Ftop) (pz : A.Tp.φtop tz) (q : KTh.TTk.AtTheta.Qθ j (num (suc (H.M (W.suc j))) h) θ A.X A.F A.φ t tz)
        → W.ℕᵉ → (Bs : Set) → (Bs → Set) → Set₁
    SFt θ t p tz pz q =
      SFM.SF (FaceGraphs.Grθ (ConePeeling.M j) (num (suc (H.M (W.suc j))) h) θ)
                     (FaceGraphs.Grθ-comp (ConePeeling.M j) (num (suc (H.M (W.suc j))) h) θ)
                     (KTh.TTk.AtTheta.QTT j (num (suc (H.M (W.suc j))) h) θ A.X A.F A.φ)
                     (KTh.TTk.AtTheta.AtValues.FTT j (num (suc (H.M (W.suc j))) h) θ A.X A.F A.φ t p tz pz q)
                     (KTh.TTk.AtTheta.AtValues.φTT j (num (suc (H.M (W.suc j))) h) θ A.X A.F A.φ t p tz pz q)

    sfCt : (θ : Δ₊ (suc (ConePeeling.M j)) (num (suc (H.M (W.suc j))) h)) (t : A.Sm.Ftop) (p : A.Sm.φtop t)
           (tz : A.Tp.Ftop) (pz : A.Tp.φtop tz) (q : KTh.TTk.AtTheta.Qθ j (num (suc (H.M (W.suc j))) h) θ A.X A.F A.φ t tz)
           (i : W.ℕᵉ) {Bs : Set} {R : Bs → Set} → SFt θ t p tz pz q i Bs R → isContr (Σ Bs R)
    sfCt θ t p tz pz q =
      SFM.sfC (FaceGraphs.Grθ (ConePeeling.M j) (num (suc (H.M (W.suc j))) h) θ)
                (FaceGraphs.Grθ-comp (ConePeeling.M j) (num (suc (H.M (W.suc j))) h) θ)
                (KTh.TTk.AtTheta.QTT j (num (suc (H.M (W.suc j))) h) θ A.X A.F A.φ)
                (KTh.TTk.AtTheta.AtValues.FTT j (num (suc (H.M (W.suc j))) h) θ A.X A.F A.φ t p tz pz q)
                (KTh.TTk.AtTheta.AtValues.φTT j (num (suc (H.M (W.suc j))) h) θ A.X A.F A.φ t p tz pz q)

    module WH (hTG : IB.HTG) (WG : IB.WGT hTG) where

      H1h : Set₁
      H1h = (θ : Δ₊ (suc (ConePeeling.M j)) (num (suc (H.M (W.suc j))) h)) (t : A.Sm.Ftop) (p : A.Sm.φtop t)
            (μ : IB.I.P.SA.Cells t p (ρs t p) (Lvl.At.λs j hp ρN ρ₊ ρN₊ K eK n h L'))
          → ((tz : A.Tp.Ftop) (q : KTh.TTk.AtTheta.Qθ j (num (suc (H.M (W.suc j))) h) θ A.X A.F A.φ t tz)
             → PathForm (A.Tp.φtop tz) (λ pz → IB.AtH.KX.Tz.L0 hTG WG t p θ μ tz pz q))
          × ((tz : A.Tp.Ftop) (pz : A.Tp.φtop tz) (q : KTh.TTk.AtTheta.Qθ j (num (suc (H.M (W.suc j))) h) θ A.X A.F A.φ t tz)
             → B.KA.AtC.C1.ThT.Sup.TopS.H1T t p (ρs t p) (Lvl.At.λs j hp ρN ρ₊ ρN₊ K eK n h L') θ tz pz q (rB tz pz)
                 (SFt θ t p tz pz q) (sfCt θ t p tz pz q) (hTG t p θ tz pz q) (WG t p θ tz pz q)
                 (fst (IB.I.P.Sml.cellsS t p) μ))

  ----------------------------------------------------------------------
  -- Over the hypotheses at every big cone.

  SplitHyp' : SSet₁
  SplitHyp' = (n : DepN.ℕᵉ) (h : suc K ≤ᵉ n) (L' : Lvl.C' j hp ρN ρ₊ ρN₊ K eK) → At.SplitH' n h L'

  shOf : SplitHyp' → Lvl.SplitHyp j hp ρN ρ₊ ρN₊ K eK
  shOf sh' n h L' = At.toSH n h L' (sh' n h L')

  module WithS (sh' : SplitHyp') where

    Kθ : LvlS.KT j hp ρN ρ₊ ρN₊ K eK (AtLvl.nLA j hp ρN K) (AtLvl.TLA j hp ρN K)
    Kθ L' n h θ c =
      At.IB.AtH.KX.K n h L' (fst (sh' n h L')) (fst (snd (sh' n h L')))
        (fst (fst (LvlS.AtS.coneE j hp ρN ρ₊ ρN₊ K eK (shOf sh') n h L') c))
        (fst (snd (fst (LvlS.AtS.coneE j hp ρN ρ₊ ρN₊ K eK (shOf sh') n h L') c)))
        (fst (LvlS.AtS.thΔ j hp ρN ρ₊ ρN₊ K eK (shOf sh') n h L') θ)
        (snd (snd (fst (LvlS.AtS.coneE j hp ρN ρ₊ ρN₊ K eK (shOf sh') n h L') c)))

    dE : LvlS.DET j hp ρN ρ₊ ρN₊ K eK (AtLvl.nLA j hp ρN K) (AtLvl.TLA j hp ρN K) Kθ (shOf sh') (AtLvl.layA j hp ρN K)
    dE L' n h θ c x =
      At.IB.AtH.dEx n h L' (fst (sh' n h L')) (fst (snd (sh' n h L')))
        (fst (LvlS.AtS.thΔ j hp ρN ρ₊ ρN₊ K eK (shOf sh') n h L') θ)
        (fst (fst (LvlS.AtS.coneE j hp ρN ρ₊ ρN₊ K eK (shOf sh') n h L') c))
        (fst (snd (fst (LvlS.AtS.coneE j hp ρN ρ₊ ρN₊ K eK (shOf sh') n h L') c)))
        (snd (snd (fst (LvlS.AtS.coneE j hp ρN ρ₊ ρN₊ K eK (shOf sh') n h L') c)))
        x

    -- (H1), at every big cone.
    H1Hyp : SSet₁
    H1Hyp = (n : DepN.ℕᵉ) (h : suc K ≤ᵉ n) (L' : Lvl.C' j hp ρN ρ₊ ρN₊ K eK)
          → At.WH.H1h n h L' (fst (sh' n h L')) (fst (snd (sh' n h L')))

    ffl : H1Hyp → LvlS.FFT j hp ρN ρ₊ ρN₊ K eK (AtLvl.nLA j hp ρN K) (AtLvl.TLA j hp ρN K) Kθ
    ffl h1 L' n h θ c =
      At.IB.AtH.KX.ffK n h L' (fst (sh' n h L')) (fst (snd (sh' n h L'))) t₀ p₀ θ₀ μ₀
        (λ tz q → pfC (fst (h1 n h L' θ₀ t₀ p₀ μ₀) tz q))
        (λ tz pz q r₁ → At.B.KA.AtC.C1.ThT.Sup.TopS.ffC n h L' t₀ p₀ (At.ρs n h L' t₀ p₀) (Lvl.At.λs j hp ρN ρ₊ ρN₊ K eK n h L') θ₀ tz pz q
                           (At.rB n h L' tz pz) (At.SFt n h L' θ₀ t₀ p₀ tz pz q) (At.sfCt n h L' θ₀ t₀ p₀ tz pz q)
                           (fst (sh' n h L') t₀ p₀ θ₀ tz pz q) (fst (snd (sh' n h L')) t₀ p₀ θ₀ tz pz q)
                           (fst (At.IB.I.P.Sml.cellsS n h L' t₀ p₀) μ₀) r₁ (snd (h1 n h L' θ₀ t₀ p₀ μ₀) tz pz q))
      where
        c₀ = fst (LvlS.AtS.coneE j hp ρN ρ₊ ρN₊ K eK (shOf sh') n h L') c
        t₀ = fst c₀
        p₀ = fst (snd c₀)
        μ₀ = snd (snd c₀)
        θ₀ = fst (LvlS.AtS.thΔ j hp ρN ρ₊ ρN₊ K eK (shOf sh') n h L') θ

    -- (C) in its original form, and the centre.
    module WC (e : CayleySide.Dataᴾ j (CayleySide.γδ j) ≃ DepN.Dep< K)
              (eS : (L : CayleySide.Dataᴾ j (CayleySide.γδ j)) (n : DepN.ℕᵉ) (h : K ≤ᵉ n) → LvlS.CS j hp ρN ρ₊ ρN₊ K eK L n h ≃ DepN.Sk K (fst e L) n) where

      -- The cone corresponding to DependentSide.Tower's restriction of c along θ.
      z₀ : (L' : Lvl.C' j hp ρN ρ₊ ρN₊ K eK) (n : DepN.ℕᵉ) (h : suc K ≤ᵉ n) (θ : DepN.Thᵉ (suc K) (suc n))
           (c : LvlS.CS j hp ρN ρ₊ ρN₊ K eK (LvlS.pL j hp ρN ρ₊ ρN₊ K eK L') n (≤p h))
         → LvlS.CS j hp ρN ρ₊ ρN₊ K eK (LvlS.pL j hp ρN ρ₊ ρN₊ K eK L') K ≤r
      z₀ L' n h θ c = inv (eS (LvlS.pL j hp ρN ρ₊ ρN₊ K eK L') K ≤r)
                          (DepN.res K (fst e (LvlS.pL j hp ρN ρ₊ ρN₊ K eK L')) θ
                                    (fst (eS (LvlS.pL j hp ρN ρ₊ ρN₊ K eK L') n (≤p h)) c))

      CentreO : SSet₁
      CentreO = (L' : Lvl.C' j hp ρN ρ₊ ρN₊ K eK) (n : DepN.ℕᵉ) (h : suc K ≤ᵉ n) (θ : DepN.Thᵉ (suc K) (suc n))
                (c : LvlS.CS j hp ρN ρ₊ ρN₊ K eK (LvlS.pL j hp ρN ρ₊ ρN₊ K eK L') n (≤p h))
              → At.IB.AtH.KX.DG n h L' (fst (sh' n h L')) (fst (snd (sh' n h L')))
                  (fst (fst (LvlS.AtS.coneE j hp ρN ρ₊ ρN₊ K eK (shOf sh') n h L') c))
                  (fst (snd (fst (LvlS.AtS.coneE j hp ρN ρ₊ ρN₊ K eK (shOf sh') n h L') c)))
                  (fst (LvlS.AtS.thΔ j hp ρN ρ₊ ρN₊ K eK (shOf sh') n h L') ⌜ θ ⌝)
                  (snd (snd (fst (LvlS.AtS.coneE j hp ρN ρ₊ ρN₊ K eK (shOf sh') n h L') c)))
                  (z₀ L' n h θ c)

      centreOf : CentreO → LvlS.CentreT j hp ρN ρ₊ ρN₊ K eK (AtLvl.nLA j hp ρN K) (AtLvl.TLA j hp ρN K) Kθ (AtLvl.layA j hp ρN K) e eS
      centreOf co L' n h θ c =
        fst (At.IB.AtH.KX.dEG n h L' (fst (sh' n h L')) (fst (snd (sh' n h L')))
               (fst (fst (LvlS.AtS.coneE j hp ρN ρ₊ ρN₊ K eK (shOf sh') n h L') c))
               (fst (snd (fst (LvlS.AtS.coneE j hp ρN ρ₊ ρN₊ K eK (shOf sh') n h L') c)))
               (fst (LvlS.AtS.thΔ j hp ρN ρ₊ ρN₊ K eK (shOf sh') n h L') ⌜ θ ⌝)
               (snd (snd (fst (LvlS.AtS.coneE j hp ρN ρ₊ ρN₊ K eK (shOf sh') n h L') c)))
               (z₀ L' n h θ c))
            (co L' n h θ c)
