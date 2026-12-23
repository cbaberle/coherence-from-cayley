{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- (H1) at all cells of a cone, layer by layer, from the case of a single
-- level above level 0, and from the separate case of level 0.
--
-- (H1) says that each cell through a face contains the matching cell of the
-- smaller cone once, as a free face.  FreeFace.Main supplies the two cases;
-- the one above level 0 is called the generic core below.
--
--   SlotB i, SlotT   the statement of (H1) at one layer of
--                    Assembly.LayeredRelation's H1Tw (at suc i), and at its
--                    top layer (a slot), each over the first peel's (R1)
--                    split at that level (FreeFace.RootSplit.SplitAt);
--   cellsTw, cellsT  H1Tw and H1T from the slots, by recursion on the
--                    level, carrying SplitR1 (SplitT at the top);
--   SF, sfC          the slot forms (Assembly.SlotForms.SFM, shared with
--                    Assembly.ConeStepFields's SFt): at level 0 LiftFormP
--                    IdArg IdPt IdLift (the identity step's datum,
--                    LevelZero.Statement), above it LiftForm; SlotB/SlotT
--                    are stated over them, and the generic core produces the
--                    LiftForm versions (SlotBL, SlotTL), which they are at
--                    suc;
--   slots            the slot family: level 0 from S0, level suc ℓ from
--                    the generic core (FreeFace.Slots.lvlOb);
--   S0, TopAll k     the level-0 slot below the top, at every Cayley-side
--                    level, and the top slot at Cayley-side level k;
--   topAll-suc       TopAll (suc k) from the generic core
--                    (FreeFace.Slots.topOb);
--   cellsH1S         FreeFace.OverParts.AtJ.CellsH1S at every j, from GenH
--                    j, S0, and TopAll j;
--   h1               Assembly.ConeStepFields's H1Hyp, through
--                    FreeFace.OverParts.h1-pfS.
--
-- For j = suc j', TopAll j is topAll-suc j'.  What remains of (H1) at the
-- Cayley side is GenH (FreeFace.Statement, proved in Word.Step08), and S0
-- and TopAll zero (proved in LevelZero.Step24).
------------------------------------------------------------------------

module Cayley.Comparison.FreeFace.Cells where

open import Cayley.Foundations.Prelude
open import Cayley.Instances.SemiSimplicialTypes using (_<_ ; Δ₊)
open import Cayley.Comparison.CayleySide.TruncatedData using (Ob)
open import Cayley.Correctness.Translation.Levels using (⌈_⌉)
import Cayley.Comparison.CayleySide.TruncatedTypes as SL
import Cayley.Recursion.Step as RCo
import Cayley.Correctness.Translation.Words as W
open W using (ℕᵉ ; zero ; suc)
import Cayley.Comparison.DependentSide.Tower as DepN
open import Cayley.Comparison.DependentSide.Layers using (Pt)
import Cayley.Comparison.Assembly.PeelingHypotheses as H
import Cayley.Comparison.Assembly.FaceGraphs as FaceGraphs
import Cayley.Comparison.Assembly.ConePeeling as ConePeeling
import Cayley.Comparison.Assembly.FaceModels as FaceModels
open import Cayley.Comparison.Assembly.TowerHypotheses using (HypP)
open import Cayley.Comparison.Assembly.ConeStepBase using (R1N ; num ; ltA ; module Lvl)
import Cayley.Comparison.Assembly.LayeredRelation as KTop
import Cayley.Comparison.Assembly.ConeStepFields as KI
open import Cayley.Comparison.Assembly.SupportForms using (module LiftF)
open import Cayley.Comparison.Assembly.SlotForms using (module SFM)
import Cayley.Comparison.FreeFace.RootSplit as HS
import Cayley.Comparison.FreeFace.OverParts as H1
import Cayley.Comparison.FreeFace.Statement as GN
import Cayley.Comparison.FreeFace.Slots as LV

module As (k : ℕᵉ) where

  open ConePeeling k using (M)

  module AtD (n : ℕ) (hn' : suc M < n) (X' : Ob (suc M) → Set)
    (F' : (a b : Ob (suc M)) → SL.Δ≤ (suc M) a b → RCo.Fam (Ob (suc M)) (λ a _ → X' a) a b)
    (φ' : (a b c : Ob (suc M)) (g : SL.Δ≤ (suc M) b c) (f : SL.Δ≤ (suc M) a b)
        → F' a c (SL.Δ≤-comp (suc M) a b c g f)
        ≡ RCo.famcomp (Ob (suc M)) (λ a _ → X' a) a b c (F' b c g) (F' a b f))
    (hM : M < suc M) where

    module KT = KTop.AtD k n hn' X' F' φ' hM
    module A = KT.A

    module AtC (t : A.Sm.Ftop) (p : A.Sm.φtop t) (ρs : A.Sm.AtTop.R1c t p) (λs : A.Sm.TS.Pc k A.Sm.gs) where

      module C0 = KT.AtC t p ρs λs

      module AtG (θ : Δ₊ (suc M) n) (tz : A.Tp.Ftop) (pz : A.Tp.φtop tz)
                 (q : FaceModels.AtTheta.Qθ k n θ A.X A.F A.φ t tz) (rz : A.Tp.AtTop.R1c tz pz) where

        module TT = C0.ThT θ tz pz q rz
        module G = TT.G
        module SP = HS.Sp.AtD.AtC.AtG k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz
        module GV = GN.G.AtV k n θ A.X A.F A.φ t p tz pz q
        module LF = LiftF (FaceGraphs.Grθ M n θ) (FaceGraphs.Grθ-comp M n θ)
                          (FaceModels.AtTheta.QTT k n θ A.X A.F A.φ) G.V.FTT G.V.φTT
        -- The slot forms, by cases on the level as Assembly.ConeStepFields's
        -- SFt: at level 0 over the identity step's datum
        -- (LevelZero.Statement), above it LiftForm.
        SF : ℕᵉ → (Bs : Set) → (Bs → Set) → Set₁
        SF = SFM.SF (FaceGraphs.Grθ M n θ) (FaceGraphs.Grθ-comp M n θ)
                    (FaceModels.AtTheta.QTT k n θ A.X A.F A.φ) G.V.FTT G.V.φTT

        sfC : (i : ℕᵉ) {Bs : Set} {R : Bs → Set} → SF i Bs R → isContr (Σ Bs R)
        sfC = SFM.sfC (FaceGraphs.Grθ M n θ) (FaceGraphs.Grθ-comp M n θ)
                      (FaceModels.AtTheta.QTT k n θ A.X A.F A.φ) G.V.FTT G.V.φTT

        module SU = TT.Sup SF sfC

        -- One slot of H1Tw (suc i), for a given slot form S.
        SlotBF : (S : (Bs : Set) → (Bs → Set) → Set₁) → ℕᵉ → Set₁
        SlotBF S i =
          (gb : A.Tp.B⊤.G (suc i)) (gs : A.Tp.BS.G (suc i)) (h : G.U.PC.R1 (suc i) gb gs)
          (λ' : A.Tp.TS.Pc (suc i) gs) (g : G.V.BTT.G (suc (suc i))) (hV : G.PT.R1 (suc i) (G.V.BTT.pr (suc i) g) gb)
          (gc : C0.P.Sml.G (suc i)) (μ : C0.P.Sml.P (suc i) gc)
          (ws : G.Stp (suc i) ((g , gb , hV , gc) , gs , h , λ'))
          (π : Pt ⌈ i ⌉ (G.LY.layT i (A.Tp.B⊤.pr i gb) (A.Tp.BS.pr i gs) (fst h) (fst (fst (A.Tp.TS.stc i gs) λ'))))
          (τ : G.Tops⁺ i ((G.V.BTT.pr (suc i) g , A.Tp.B⊤.pr i gb , fst hV , C0.P.Sml.pr i gc) ,
                          A.Tp.BS.pr i gs , fst h , fst (fst (A.Tp.TS.stc i gs) λ'))
                       (fst ws) (fst (fst (C0.P.Sml.st i gc) μ))
                       (G.τAt i (A.Tp.B⊤.pr i gb) (A.Tp.BS.pr i gs) (fst h) (fst (fst (A.Tp.TS.stc i gs) λ')) π))
          → SP.SplitAt i (G.V.BTT.pr (suc i) g) gb (fst hV) (snd hV)
          → S (G.U.T⊤.Top i gb (G.uAt i (A.Tp.B⊤.pr i gb) (A.Tp.BS.pr i gs) (fst h) (fst (fst (A.Tp.TS.stc i gs) λ')) π))
              (λ a → G.ThF (suc i) ((g , gb , hV , gc) , gs , h , λ') ws μ (G.τS i gb gs h λ' π a) τ)

        SlotB : ℕᵉ → Set₁
        SlotB i = SlotBF (SF i) i

        SlotBL : ℕᵉ → Set₁
        SlotBL i = SlotBF (LF.LiftForm i) i

        -- The top slot, for a given slot form S.
        SlotTF : (S : (Bs : Set) → (Bs → Set) → Set₁) → Set₁
        SlotTF S =
          (hT : G.R1T) (Wt : G.StT hT) (μ : C0.Cμ)
          (π : Pt ⌈ k ⌉ (G.LY.layT k (A.Tp.B⊤.pr k A.Tp.g⊤) A.Tp.gs (fst rz) λs))
          (τ : G.Tops⁺ k (G.qT' hT) (fst Wt) (fst μ) (G.τAt k (A.Tp.B⊤.pr k A.Tp.g⊤) A.Tp.gs (fst rz) λs π))
          → SP.SplitAt k (G.V.BTT.pr (suc k) G.V.gTT) A.Tp.g⊤ (fst hT) (snd hT)
          → S (TT.Top.AL hT Wt μ π) (λ a → TT.Top.RLτ hT Wt μ π a τ)

        SlotT : Set₁
        SlotT = SlotTF (SF k)

        SlotTL : Set₁
        SlotTL = SlotTF (LF.LiftForm k)

        -- H1Tw from the slots.
        cellsTw : ((i : ℕᵉ) → SlotB i)
                → (i : ℕᵉ) (gb : A.Tp.B⊤.G i) (gs : A.Tp.BS.G i) (h : G.U.PC.R1 i gb gs) (λ' : A.Tp.TS.Pc i gs)
                  (g : G.V.BTT.G (suc i)) (hV : G.PT.R1 i (G.V.BTT.pr i g) gb) (gc : C0.P.Sml.G i) (μ : C0.P.Sml.P i gc)
                  (w : G.Stp i ((g , gb , hV , gc) , gs , h , λ'))
                → SP.SplitR1 i (G.V.BTT.pr i g) gb hV
                → SU.H1Tw i gb gs h λ' g hV gc μ w
        cellsTw sl zero    gb gs h λ' g hV gc μ w       sp         = tt₁
        cellsTw sl (suc i) gb gs h λ' g hV gc μ (w , s) (sp₀ , spA) =
            cellsTw sl i (A.Tp.B⊤.pr i gb) (A.Tp.BS.pr i gs) (fst h) (fst (fst (A.Tp.TS.stc i gs) λ'))
                    (G.V.BTT.pr (suc i) g) (fst hV) (C0.P.Sml.pr i gc) (fst (fst (C0.P.Sml.st i gc) μ)) w sp₀
          , (λ π τ → sl i gb gs h λ' g hV gc μ (w , s) π τ spA)

        -- H1T from the slots.
        cellsT : ((i : ℕᵉ) → SlotB i) → SlotT
               → (hT : G.R1T) (Wt : G.StT hT) (μ : C0.Cμ) → SP.SplitT hT → SU.TopS.H1T hT Wt μ
        cellsT sl slT hT Wt μ (sp₀ , spA) =
            cellsTw sl k (A.Tp.B⊤.pr k A.Tp.g⊤) A.Tp.gs (fst rz) λs (G.V.BTT.pr (suc k) G.V.gTT) (fst hT)
                    C0.P.Sml.top (fst μ) (fst Wt) sp₀
          , (λ π τ → slT hT Wt μ π τ spA)

        -- The slots at levels ≥ 1, and the top slot, from the generic core.
        slotB-of : (i : ℕᵉ) → GV.GENT i → SlotBL i
        slotB-of i gen gb gs h λ' g hV gc μ ws π τ spA =
          LV.Lv.AtD.AtC.AtG.LO.lvlOb k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz i gb gs h λ' g hV gc μ ws π τ spA gen

        slotT-of : GV.GENT k → SlotTL
        slotT-of gen hT Wt μ π τ spA =
          LV.Lv.AtD.AtC.AtG.LTO.topOb k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz hT Wt μ π τ spA gen

        genAt : GN.G.GenH k → (ℓ : ℕᵉ) → GV.GENT (suc ℓ)
        genAt gen ℓ = gen n θ A.X A.F A.φ t p tz pz q ℓ

        slots : GN.G.GenH k → SlotB zero → (i : ℕᵉ) → SlotB i
        slots gen s0 zero    = s0
        slots gen s0 (suc ℓ) = slotB-of (suc ℓ) (genAt gen ℓ)

------------------------------------------------------------------------
-- The level-0 slots, and the top slot at a stage-A level.

S0 : SSet₁
S0 = (k : ℕᵉ) (n : ℕ) (hn' : suc (ConePeeling.M k) < n) (X' : Ob (suc (ConePeeling.M k)) → Set)
     (F' : (a b : Ob (suc (ConePeeling.M k))) → SL.Δ≤ (suc (ConePeeling.M k)) a b → RCo.Fam (Ob (suc (ConePeeling.M k))) (λ a _ → X' a) a b)
     (φ' : (a b c : Ob (suc (ConePeeling.M k))) (g : SL.Δ≤ (suc (ConePeeling.M k)) b c) (f : SL.Δ≤ (suc (ConePeeling.M k)) a b)
         → F' a c (SL.Δ≤-comp (suc (ConePeeling.M k)) a b c g f)
         ≡ RCo.famcomp (Ob (suc (ConePeeling.M k))) (λ a _ → X' a) a b c (F' b c g) (F' a b f))
     (hM : ConePeeling.M k < suc (ConePeeling.M k))
     (t : As.AtD.A.Sm.Ftop k n hn' X' F' φ' hM) (p : As.AtD.A.Sm.φtop k n hn' X' F' φ' hM t)
     (ρs : As.AtD.A.Sm.AtTop.R1c k n hn' X' F' φ' hM t p) (λs : As.AtD.A.Sm.TS.Pc k n hn' X' F' φ' hM k (As.AtD.A.Sm.gs k n hn' X' F' φ' hM))
     (θ : Δ₊ (suc (ConePeeling.M k)) n) (tz : As.AtD.A.Tp.Ftop k n hn' X' F' φ' hM) (pz : As.AtD.A.Tp.φtop k n hn' X' F' φ' hM tz)
     (q : FaceModels.AtTheta.Qθ k n θ (As.AtD.A.X k n hn' X' F' φ' hM) (As.AtD.A.F k n hn' X' F' φ' hM) (As.AtD.A.φ k n hn' X' F' φ' hM) t tz)
     (rz : As.AtD.A.Tp.AtTop.R1c k n hn' X' F' φ' hM tz pz)
   → As.AtD.AtC.AtG.SlotB k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero

TopAll : ℕᵉ → Set₁
TopAll k = (n : ℕ) (hn' : suc (ConePeeling.M k) < n) (X' : Ob (suc (ConePeeling.M k)) → Set)
     (F' : (a b : Ob (suc (ConePeeling.M k))) → SL.Δ≤ (suc (ConePeeling.M k)) a b → RCo.Fam (Ob (suc (ConePeeling.M k))) (λ a _ → X' a) a b)
     (φ' : (a b c : Ob (suc (ConePeeling.M k))) (g : SL.Δ≤ (suc (ConePeeling.M k)) b c) (f : SL.Δ≤ (suc (ConePeeling.M k)) a b)
         → F' a c (SL.Δ≤-comp (suc (ConePeeling.M k)) a b c g f)
         ≡ RCo.famcomp (Ob (suc (ConePeeling.M k))) (λ a _ → X' a) a b c (F' b c g) (F' a b f))
     (hM : ConePeeling.M k < suc (ConePeeling.M k))
     (t : As.AtD.A.Sm.Ftop k n hn' X' F' φ' hM) (p : As.AtD.A.Sm.φtop k n hn' X' F' φ' hM t)
     (ρs : As.AtD.A.Sm.AtTop.R1c k n hn' X' F' φ' hM t p) (λs : As.AtD.A.Sm.TS.Pc k n hn' X' F' φ' hM k (As.AtD.A.Sm.gs k n hn' X' F' φ' hM))
     (θ : Δ₊ (suc (ConePeeling.M k)) n) (tz : As.AtD.A.Tp.Ftop k n hn' X' F' φ' hM) (pz : As.AtD.A.Tp.φtop k n hn' X' F' φ' hM tz)
     (q : FaceModels.AtTheta.Qθ k n θ (As.AtD.A.X k n hn' X' F' φ' hM) (As.AtD.A.F k n hn' X' F' φ' hM) (As.AtD.A.φ k n hn' X' F' φ' hM) t tz)
     (rz : As.AtD.A.Tp.AtTop.R1c k n hn' X' F' φ' hM tz pz)
   → As.AtD.AtC.AtG.SlotT k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz

topAll-suc : (k : ℕᵉ) → GN.G.GenH (suc k) → TopAll (suc k)
topAll-suc k gen n hn' X' F' φ' hM t p ρs λs θ tz pz q rz =
  As.AtD.AtC.AtG.slotT-of (suc k) n hn' X' F' φ' hM t p ρs λs θ tz pz q rz
    (As.AtD.AtC.AtG.genAt (suc k) n hn' X' F' φ' hM t p ρs λs θ tz pz q rz gen k)

------------------------------------------------------------------------
-- At the Cayley side's level j.

module AtJ (j : W.ℕᵉ) (hp : HypP j) (ρN : R1N j) (ρ₊ : H.R1cone (W.suc j)) (ρN₊ : R1N (W.suc j))
           (K : DepN.ℕᵉ) (eK : DepN.⌈ K ⌉ ≡ suc (H.M j)) where

  cellsH1S : GN.G.GenH j → S0 → TopAll j
           → (sh' : KI.KI.SplitHyp' j hp ρN ρ₊ ρN₊ K eK) → H1.AtJ.CellsH1S j hp ρN ρ₊ ρN₊ K eK sh'
  cellsH1S gen s0 tA sh' sp n h L' θ t p μ tz pz q =
    As.AtD.AtC.AtG.cellsT j (num (suc (H.M (W.suc j))) h) (ltA (W.suc j) h)
      (fst L') (fst (snd L')) (fst (snd (snd L'))) (Lvl.hM j hp ρN ρ₊ ρN₊ K eK)
      t p (KI.KI.At.ρs j hp ρN ρ₊ ρN₊ K eK n h L' t p) (Lvl.At.λs j hp ρN ρ₊ ρN₊ K eK n h L')
      θ tz pz q (KI.KI.At.rB j hp ρN ρ₊ ρN₊ K eK n h L' tz pz)
      (As.AtD.AtC.AtG.slots j (num (suc (H.M (W.suc j))) h) (ltA (W.suc j) h)
         (fst L') (fst (snd L')) (fst (snd (snd L'))) (Lvl.hM j hp ρN ρ₊ ρN₊ K eK)
         t p (KI.KI.At.ρs j hp ρN ρ₊ ρN₊ K eK n h L' t p) (Lvl.At.λs j hp ρN ρ₊ ρN₊ K eK n h L')
         θ tz pz q (KI.KI.At.rB j hp ρN ρ₊ ρN₊ K eK n h L' tz pz) gen
         (s0 j (num (suc (H.M (W.suc j))) h) (ltA (W.suc j) h)
             (fst L') (fst (snd L')) (fst (snd (snd L'))) (Lvl.hM j hp ρN ρ₊ ρN₊ K eK)
             t p (KI.KI.At.ρs j hp ρN ρ₊ ρN₊ K eK n h L' t p) (Lvl.At.λs j hp ρN ρ₊ ρN₊ K eK n h L')
             θ tz pz q (KI.KI.At.rB j hp ρN ρ₊ ρN₊ K eK n h L' tz pz)))
      (tA (num (suc (H.M (W.suc j))) h) (ltA (W.suc j) h)
          (fst L') (fst (snd L')) (fst (snd (snd L'))) (Lvl.hM j hp ρN ρ₊ ρN₊ K eK)
          t p (KI.KI.At.ρs j hp ρN ρ₊ ρN₊ K eK n h L' t p) (Lvl.At.λs j hp ρN ρ₊ ρN₊ K eK n h L')
          θ tz pz q (KI.KI.At.rB j hp ρN ρ₊ ρN₊ K eK n h L' tz pz))
      (fst (sh' n h L') t p θ tz pz q) (fst (snd (sh' n h L')) t p θ tz pz q)
      (fst (KI.KI.At.IB.I.P.Sml.cellsS j hp ρN ρ₊ ρN₊ K eK n h L' t p) μ)
      (sp n h L' t p θ tz pz q)

  -- (H1) at the Cayley side's level j.
  h1 : GN.G.GenH j → S0 → TopAll j
     → (sh' : KI.KI.SplitHyp' j hp ρN ρ₊ ρN₊ K eK) → H1.AtJ.SplitSH j hp ρN ρ₊ ρN₊ K eK sh'
     → KI.KI.WithS.H1Hyp j hp ρN ρ₊ ρN₊ K eK sh'
  h1 gen s0 tA sh' sp = H1.AtJ.h1-pfS j hp ρN ρ₊ ρN₊ K eK sh' sp (cellsH1S gen s0 tA sh')
