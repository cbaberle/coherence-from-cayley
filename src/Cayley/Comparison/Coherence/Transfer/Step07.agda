{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- The data through a face move along every path between the lower parts of
-- two data.
--
-- Step03 writes these data (DGat j of Relations.Hypotheses) as a family over
-- the lower part, evaluated at a small value; Step06 then applies.
--
-- At level j, face θ of [n] (h : K + 1 ≤ n):
--
--   V L'      the arguments of Assembly.LayeredRelationWhole's DG at the
--             empty top over the lower data L' (Transfer.Step02's N0): the
--             small cone t, p, its (R1) ρs, the cells λs, the face θ', the
--             label cones' (R1) rB, the hypotheses hTG, WG, the cells μ and
--             the label cone z; a small type;
--   DGfix L'  DG at the empty top over L', at such arguments;
--   v L'' c z DGat's arguments at the datum L'' (coneE, thΔ, sh' j at
--             L''), WG moved by Transfer.Step03's stTr and μ by cμTr;
--   rep       DGat j L'' c z ≡ DGfix (pL'' L'') (v L'' c z):
--             Transfer.Step03.dgEq at the big data of L'' (DGat is its
--             left-hand side, and DGfix at pL'' L'' its right-hand side, on
--             the nose);
--   dgFac     hence (Transfer.Step06.RepFac, PA) DGat j moves along any path
--             q : pL'' L''₁ ≡ pL'' L''₂: Transfer.Step06.LFfac's dgFac.
--
-- No reading of coneE or thΔ (both opaque) is needed: they enter v as
-- values, and PA makes v constant on the fibres of pL''.
------------------------------------------------------------------------

module Cayley.Comparison.Coherence.Transfer.Step07 where

open import Cayley.Foundations.Prelude
import Cayley.Correctness.Translation.Words as W
import Cayley.Comparison.DependentSide.Tower as DepN
open DepN using (suc ; Thᵉ)
open import Cayley.Instances.SemiSimplicialTypes using (_<_ ; Δ₊)
open import Cayley.Comparison.DependentSide.ThinningProducts using (⌜_⌝)
open import Cayley.Comparison.Assembly.TowerHypotheses using (HypP ; hρ ; dim ; dimN)
open import Cayley.Comparison.Assembly.ConeStepBase using (R1N ; module Lvl ; num ; ltA)
open import Cayley.Comparison.Assembly.ConeStep using (module LvlS)
open import Cayley.Comparison.Assembly.Interface using (StepP ; _≤ᵉ_ ; ≤r ; ≤p)
import Cayley.Comparison.CayleySide.Main as CayleySide
import Cayley.Comparison.Assembly.PeelingHypotheses as H
import Cayley.Comparison.Assembly.ConePeeling as ConePeeling
import Cayley.Comparison.Assembly.FaceRelation as KTh
import Cayley.Comparison.Assembly.Tower.Inputs as Fill
open import Cayley.Comparison.Assembly.Joint.FaceModel using (H1J)
open import Cayley.Comparison.Assembly.Joint.Split using (R2J)
open import Cayley.Comparison.Assembly.Joint.LayeredRelation using (CJ)
open import Cayley.Comparison.Assembly.ConeStepFields using (module KI)
import Cayley.Comparison.Assembly.Tower.InputsBuilt as KC
open import Cayley.Comparison.Coherence.Relations.Step06 using (State)
import Cayley.Comparison.Coherence.Relations.Hypotheses as Br
import Cayley.Comparison.Coherence.Transfer.Step02 as P1a
import Cayley.Comparison.Coherence.Transfer.Step03 as P2a
import Cayley.Comparison.Coherence.Transfer.Step06 as P2c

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

  module AtJ (j : W.ℕᵉ) where

    K : DepN.ℕᵉ
    K = dim (W.suc j)

    Λ : Set₁
    Λ = CayleySide.Dataᴾ j (CayleySide.γδ j)

    C'' : Set₁
    C'' = Lvl.C' j (hP j) (ρN j) (hρ (hP (W.suc j))) (ρN (W.suc j)) K (dimN (W.suc j))

    peel'' = StepP.peel (Lvl.P j (hP j) (ρN j) (hρ (hP (W.suc j))) (ρN (W.suc j)) K (dimN (W.suc j)))

    pL'' : C'' → Λ
    pL'' = LvlS.pL j (hP j) (ρN j) (hρ (hP (W.suc j))) (ρN (W.suc j)) K (dimN (W.suc j))

    CS : Λ → (n : DepN.ℕᵉ) → K ≤ᵉ n → Set
    CS = LvlS.CS j (hP j) (ρN j) (hρ (hP (W.suc j))) (ρN (W.suc j)) K (dimN (W.suc j))

    hM : ConePeeling.M j < suc (ConePeeling.M j)
    hM = Lvl.hM j (hP j) (ρN j) (hρ (hP (W.suc j))) (ρN (W.suc j)) K (dimN (W.suc j))

    module AtF (n : DepN.ℕᵉ) (h : suc K ≤ᵉ n) (θ : Thᵉ (suc K) (suc n)) where

      n' : ℕ
      n' = num (suc (H.M (W.suc j))) h

      hn' : suc (ConePeeling.M j) < n'
      hn' = ltA (W.suc j) h

      -- the empty top over lower data L'
      module N0 (L' : Λ) = P1a.At.AtS.N0 j n' hn' hM (fst L') (fst (snd L')) (fst (snd (snd L')))

      Qθ : (L' : Λ) → Δ₊ (suc (ConePeeling.M j)) n' → N0.Ftop L' → N0.TFtop L' → Set
      Qθ L' θ' t tz = KTh.TTk.AtTheta.Qθ j n' θ' (KTh.AtD.A.X j n' hn' (N0.X' L') (N0.F' L') (N0.φ' L') hM)
                                                (KTh.AtD.A.F j n' hn' (N0.X' L') (N0.F' L') (N0.φ' L') hM)
                                                (KTh.AtD.A.φ j n' hn' (N0.X' L') (N0.F' L') (N0.φ' L') hM) t tz

      -- DG's arguments at the empty top over L'
      V : Λ → Set
      V L' =
        Σ (N0.Ftop L') (λ t → Σ (N0.φtop L' t) (λ p → Σ (N0.R1c L' t p) (λ ρs → Σ (N0.Pc L') (λ λs →
        Σ (Δ₊ (suc (ConePeeling.M j)) n') (λ θ' →
        Σ ((tz : N0.TFtop L') (pz : N0.Tφtop L' tz) → N0.TR1c L' tz pz) (λ rB →
        Σ ((tz : N0.TFtop L') (pz : N0.Tφtop L' tz) (q : Qθ L' θ' t tz) → N0.AtC.AtZ.R1T L' t p ρs λs θ' tz pz q (rB tz pz)) (λ hTG →
        Σ ((tz : N0.TFtop L') (pz : N0.Tφtop L' tz) (q : Qθ L' θ' t tz)
           → N0.AtC.AtZ.StT L' t p ρs λs θ' tz pz q (rB tz pz) (hTG tz pz q)) (λ WG →
        Σ (N0.AtC.Cμ L' t p ρs λs) (λ μ → N0.Cone L' rB λs)))))))))

      DGfix : (L' : Λ) → V L' → Set
      DGfix L' (t , p , ρs , λs , θ' , rB , hTG , WG , μ , z) = N0.AtC.DG L' t p ρs λs θ' rB hTG WG μ z

      -- DGat's arguments at L''
      module AtL (L'' : C'') (c : CS (pL'' L'') n (≤p h)) where

        sh : KI.At.SplitH' j (hP j) (ρN j) (hρ (hP (W.suc j))) (ρN (W.suc j)) K (dimN (W.suc j)) n h L''
        sh = sh' j n h L''

        cE = fst (LvlS.AtS.coneE j (hP j) (ρN j) (hρ (hP (W.suc j))) (ρN (W.suc j)) K (dimN (W.suc j))
                                (KI.shOf j (hP j) (ρN j) (hρ (hP (W.suc j))) (ρN (W.suc j)) K (dimN (W.suc j)) (sh' j)) n h L'') c

        t = fst cE
        p = fst (snd cE)
        μ = snd (snd cE)

        θ' : Δ₊ (suc (ConePeeling.M j)) n'
        θ' = fst (LvlS.AtS.thΔ j (hP j) (ρN j) (hρ (hP (W.suc j))) (ρN (W.suc j)) K (dimN (W.suc j))
                               (KI.shOf j (hP j) (ρN j) (hρ (hP (W.suc j))) (ρN (W.suc j)) K (dimN (W.suc j)) (sh' j)) n h L'') ⌜ θ ⌝

        ρs = KI.At.ρs j (hP j) (ρN j) (hρ (hP (W.suc j))) (ρN (W.suc j)) K (dimN (W.suc j)) n h L'' t p
        λs = Lvl.At.λs j (hP j) (ρN j) (hρ (hP (W.suc j))) (ρN (W.suc j)) K (dimN (W.suc j)) n h L''
        rB = KI.At.rB j (hP j) (ρN j) (hρ (hP (W.suc j))) (ρN (W.suc j)) K (dimN (W.suc j)) n h L''
        hTG = fst sh t p θ'
        WG  = fst (snd sh) t p θ'
        μ'  = fst (KI.At.IB.I.P.Sml.cellsS j (hP j) (ρN j) (hρ (hP (W.suc j))) (ρN (W.suc j)) K (dimN (W.suc j)) n h L'' t p) μ

        module KX = P2a.At.AtB.AtC.KX₁ j n' hn' hM (fst L'') (fst (snd L'')) (fst (snd (snd L''))) t p ρs λs θ' rB hTG WG μ'

        v : (z : CS (pL'' L'') K ≤r) → V (pL'' L'')
        v z = t , p , ρs , λs , θ' , rB , hTG , KX.WG₀ ,
              P2a.At.AtB.AtC.cμTr j n' hn' hM (fst L'') (fst (snd L'')) (fst (snd (snd L''))) t p ρs λs μ' , z

        rep : (z : CS (pL'' L'') K ≤r)
            → Br.DGat hP ρN sh' r2J h1J cJ h1 base j L'' n h θ c z ≡ DGfix (pL'' L'') (v z)
        rep z = KX.dgEq z

      module RF = P2c.RepFac peel'' (λ L' → CS L' n (≤p h)) (λ L' → CS L' K ≤r)
                             (λ L'' c z → Br.DGat hP ρN sh' r2J h1J cJ h1 base j L'' n h θ c z)
                             V DGfix (λ L'' c z → AtL.v L'' c z) (λ L'' c z → AtL.rep L'' c z)

    -- (P1) for DGat j: Coherence.Transfer.Step06.LFfac's dgFac.
    dgFac : (L''₁ L''₂ : C'') (q : pL'' L''₁ ≡ pL'' L''₂) (n : DepN.ℕᵉ) (h : suc K ≤ᵉ n) (θ : Thᵉ (suc K) (suc n))
            (c : CS (pL'' L''₁) n (≤p h)) (z : CS (pL'' L''₁) K ≤r)
          → Br.DGat hP ρN sh' r2J h1J cJ h1 base j L''₁ n h θ c z
          → Br.DGat hP ρN sh' r2J h1J cJ h1 base j L''₂ n h θ (tr (λ L' → CS L' n (≤p h)) q c) (tr (λ L' → CS L' K ≤r) q z)
    dgFac L''₁ L''₂ q n h θ c z = AtF.RF.fac n h θ L''₁ L''₂ q c z
