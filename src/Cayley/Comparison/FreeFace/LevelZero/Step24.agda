{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- (H1) at level 0, for the layer below the top and for the top layer, given
-- only that the first peel's (R1) splits by root.
--
--   kab       KAB g π X ι Y (LevelZero.Step23) for every g, π, X, ι, Y:
--             LevelZero.Step16.kabGen at LevelZero.Step22.j0; inv j0 at the
--             cell's reading xc is, by conversion, the left side of
--             LevelZero.Step16.KF.At.kfwd, and its right side is eR0's value
--             at secOf Y (offEq for the proof of sec ≢ top);
--   gen0F     GENi IdArg IdPt IdLift zero g, for every g
--             (LevelZero.Step23.gen0K kab);
--   LOP0.lvlOb0F   LevelZero.Step01's lvlOb0 at level 0 with gen0F: the slot
--             of H1Tw 1 from the first peel's split alone;
--   L0Top.LTP0.topOb0F   LevelZero.Step01's topOb0 at Cayley-side level 0
--             with gen0F: the top slot from the first peel's split alone.
--
-- Every name from another module is the original one, applied to the
-- whole telescope.
------------------------------------------------------------------------

module Cayley.Comparison.FreeFace.LevelZero.Step24 where

open import Cayley.Foundations.Prelude
open import Cayley.Instances.SemiSimplicialTypes using (_<_ ; fzero ; fsuc ; Δ₊)
open import Cayley.Comparison.CayleySide.TruncatedData using (Ob)
import Cayley.Comparison.CayleySide.TruncatedTypes as SL
import Cayley.Recursion.Step as RCo
open import Cayley.Correctness.Translation.Words using (ℕᵉ ; zero ; suc)
import Cayley.Comparison.Assembly.FaceGraphs as FaceGraphs
import Cayley.Comparison.Assembly.ConePeeling as ConePeeling
import Cayley.Comparison.Assembly.FaceModels as FaceModels
import Cayley.Comparison.FreeFace.Slots as LV
import Cayley.Comparison.FreeFace.LevelZero.Step07 as G0
open import Cayley.Comparison.Assembly.PeelingInstance using (finDec)
import Cayley.Comparison.FreeFace.LevelZero.Step22 as KT
open import Cayley.Comparison.FreeFace.LevelZero.Step15 using (module CellM)
import Cayley.Comparison.FreeFace.LevelZero.Step23 as KH
import Cayley.Comparison.FreeFace.LevelZero.Step16
import Cayley.Comparison.FreeFace.LevelZero.Step01 as H1L0
open import Cayley.Comparison.Support.LevelZero.Statement using (LiftFormP ; IdArg ; IdPt ; IdLift)
open import Cayley.Correctness.Translation.Levels using (⌈_⌉)
open import Cayley.Comparison.DependentSide.Layers using (Pt)

module L0KabI (k : ℕᵉ) where

  open ConePeeling k using (M)

  module AtD (n : ℕ) (hn' : suc M < n) (X' : Ob (suc M) → Set)
    (F' : (a b : Ob (suc M)) → SL.Δ≤ (suc M) a b → RCo.Fam (Ob (suc M)) (λ a _ → X' a) a b)
    (φ' : (a b c : Ob (suc M)) (g : SL.Δ≤ (suc M) b c) (f : SL.Δ≤ (suc M) a b)
        → F' a c (SL.Δ≤-comp (suc M) a b c g f)
        ≡ RCo.famcomp (Ob (suc M)) (λ a _ → X' a) a b c (F' b c g) (F' a b f))
    (hM : M < suc M) where

    module AtC (t : LV.Lv.AtD.A.Sm.Ftop k n hn' X' F' φ' hM) (p : LV.Lv.AtD.A.Sm.φtop k n hn' X' F' φ' hM t)
               (ρs : LV.Lv.AtD.A.Sm.AtTop.R1c k n hn' X' F' φ' hM t p) (λs : LV.Lv.AtD.A.Sm.TS.Pc k n hn' X' F' φ' hM k (LV.Lv.AtD.A.Sm.gs k n hn' X' F' φ' hM)) where

      module AtG (θ : Δ₊ (suc M) n) (tz : LV.Lv.AtD.A.Tp.Ftop k n hn' X' F' φ' hM) (pz : LV.Lv.AtD.A.Tp.φtop k n hn' X' F' φ' hM tz)
                 (q : FaceModels.AtTheta.Qθ k n θ (LV.Lv.AtD.A.X k n hn' X' F' φ' hM) (LV.Lv.AtD.A.F k n hn' X' F' φ' hM) (LV.Lv.AtD.A.φ k n hn' X' F' φ' hM) t tz)
                 (rz : LV.Lv.AtD.A.Tp.AtTop.R1c k n hn' X' F' φ' hM tz pz) where

        -- The point path at the chain.
        kab : (g : G0.L0G.AtD.AtC.AtG.Gk k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc (suc zero))) (π : G0.L0G.AtD.AtC.AtG.Pck k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero (G0.L0G.AtD.AtC.AtG.prk k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero (G0.L0G.AtD.AtC.AtG.prk k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc zero) g))) (X : LV.Lv.AtD.AtC.AtG.G.V.TTT.Top k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero (LV.Lv.AtD.AtC.AtG.G.V.BTT.pr k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc zero) g) π) (ι : G0.L0G.AtD.AtC.AtG.UM.U.Ix k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero) (Y : LV.Lv.AtD.AtC.AtG.G.V.TTT.Rest k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero (LV.Lv.AtD.AtC.AtG.G.V.BTT.pr k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc zero) g) π) → KH.L0KcH.AtD.AtC.AtG.KAB k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz g π X ι Y
        kab g π X ι Y =
          Cayley.Comparison.FreeFace.LevelZero.Step16.kabGen (KT.L0KcT.AtD.AtC.AtG.j0 k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz g π ι) (CellM.At.xc (FaceGraphs.Grθ M n θ) (FaceGraphs.Grθ-comp M n θ) (FaceModels.AtTheta.QTT k n θ (LV.Lv.AtD.A.X k n hn' X' F' φ' hM) (LV.Lv.AtD.A.F k n hn' X' F' φ' hM) (LV.Lv.AtD.A.φ k n hn' X' F' φ' hM)) (LV.Lv.AtD.AtC.AtG.G.V.FTT k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz) (LV.Lv.AtD.AtC.AtG.G.V.φTT k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz) {fst (fst g)} {fst (fst (snd g))} (G0.L0G.AtD.AtC.AtG.cpek k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc zero) g (π , (inv (LV.Lv.AtD.AtC.AtG.G.V.TTT.spl k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero (LV.Lv.AtD.AtC.AtG.G.V.BTT.pr k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc zero) g) π) (X , Y)))) (fst (snd (snd g))) (fst (fst (G0.L0G.AtD.AtC.AtG.UM.U.ch k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero ι))) (fst (snd (fst (G0.L0G.AtD.AtC.AtG.UM.U.ch k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero ι)))) (snd (snd (fst (G0.L0G.AtD.AtC.AtG.UM.U.ch k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero ι)))) (fst (snd (G0.L0G.AtD.AtC.AtG.UM.U.ch k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero ι))) (snd (snd (G0.L0G.AtD.AtC.AtG.UM.U.ch k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero ι))) tt (snd (fst g))) (fst (G0.L0G.AtD.AtC.AtG.eR0 k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (LV.Lv.AtD.AtC.AtG.G.V.BTT.pr k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc zero) g) π) (LV.Lv.AtD.AtC.AtG.SP.secOf k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero (LV.Lv.AtD.AtC.AtG.G.V.BTT.pr k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc zero) g) π Y) ι)
            (Cayley.Comparison.FreeFace.LevelZero.Step16.KF.At.kfwd (FaceGraphs.Grθ M n θ) (FaceGraphs.Grθ-comp M n θ) (FaceModels.AtTheta.QTT k n θ (LV.Lv.AtD.A.X k n hn' X' F' φ' hM) (LV.Lv.AtD.A.F k n hn' X' F' φ' hM) (LV.Lv.AtD.A.φ k n hn' X' F' φ' hM)) (LV.Lv.AtD.AtC.AtG.G.V.FTT k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz) (LV.Lv.AtD.AtC.AtG.G.V.φTT k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz) finDec fzero (fsuc fzero) (λ ()) {(fst (fst (LV.Lv.AtD.AtC.AtG.G.V.BTT.pr k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc zero) g)))} {(fst (fst (snd (LV.Lv.AtD.AtC.AtG.G.V.BTT.pr k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc zero) g))))} (G0.L0G.AtD.AtC.AtG.cpek k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero (LV.Lv.AtD.AtC.AtG.G.V.BTT.pr k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc zero) g) π) (fst (snd (snd (LV.Lv.AtD.AtC.AtG.G.V.BTT.pr k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc zero) g)))) (snd (fst (LV.Lv.AtD.AtC.AtG.G.V.BTT.pr k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc zero) g))) (snd (fst (snd (LV.Lv.AtD.AtC.AtG.G.V.BTT.pr k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc zero) g)))) (snd (snd (snd (LV.Lv.AtD.AtC.AtG.G.V.BTT.pr k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc zero) g))))
               X Y (LV.Lv.AtD.AtC.AtG.SP.secOf k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero (LV.Lv.AtD.AtC.AtG.G.V.BTT.pr k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc zero) g) π Y) (Cayley.Comparison.FreeFace.LevelZero.Step16.offEq Y (fsuc fzero) (λ ()) _) (fst (fst (G0.L0G.AtD.AtC.AtG.UM.U.ch k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero ι))) (snd (snd (fst (G0.L0G.AtD.AtC.AtG.UM.U.ch k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero ι)))) tt)

        -- The level-0 generic core, at every g.
        gen0F : (g : G0.L0G.AtD.AtC.AtG.Gk k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc (suc zero))) → H1L0.L0.AtD.AtC.AtG.GENi k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz IdArg IdPt IdLift zero g
        gen0F = KH.L0KcH.AtD.AtC.AtG.gen0K k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz kab

        -- The slot of H1Tw 1.
        module LOP0 (gb : LV.Lv.AtD.A.Tp.B⊤.G k n hn' X' F' φ' hM (suc zero)) (gs : LV.Lv.AtD.A.Tp.BS.G k n hn' X' F' φ' hM (suc zero))
                   (h : LV.Lv.AtD.AtC.AtG.G.U.PC.R1 k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc zero) gb gs)
                   (λ' : LV.Lv.AtD.A.Tp.TS.Pc k n hn' X' F' φ' hM (suc zero) gs) (g : LV.Lv.AtD.AtC.AtG.G.V.BTT.G k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc (suc zero)))
                   (hV : LV.Lv.AtD.AtC.AtG.G.PT.R1 k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc zero) (LV.Lv.AtD.AtC.AtG.G.V.BTT.pr k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc zero) g) gb)
                   (gc : LV.Lv.AtD.AtC.C.P.Sml.G k n hn' X' F' φ' hM t p ρs λs (suc zero)) (μ : LV.Lv.AtD.AtC.C.P.Sml.P k n hn' X' F' φ' hM t p ρs λs (suc zero) gc)
                   (ws : LV.Lv.AtD.AtC.AtG.G.Stp k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc zero) ((g , gb , hV , gc) , gs , h , λ'))
                   (π : Pt ⌈ zero ⌉ (LV.Lv.AtD.AtC.AtG.G.LY.layT k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero (LV.Lv.AtD.A.Tp.B⊤.pr k n hn' X' F' φ' hM zero gb) (LV.Lv.AtD.A.Tp.BS.pr k n hn' X' F' φ' hM zero gs) (fst h)
                                    (fst (fst (LV.Lv.AtD.A.Tp.TS.stc k n hn' X' F' φ' hM zero gs) λ'))))
                   (τ : LV.Lv.AtD.AtC.AtG.G.Tops⁺ k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero ((LV.Lv.AtD.AtC.AtG.G.V.BTT.pr k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc zero) g , LV.Lv.AtD.A.Tp.B⊤.pr k n hn' X' F' φ' hM zero gb , fst hV ,
                                                       LV.Lv.AtD.AtC.C.P.Sml.pr k n hn' X' F' φ' hM t p ρs λs zero gc) ,
                                                      LV.Lv.AtD.A.Tp.BS.pr k n hn' X' F' φ' hM zero gs , fst h , fst (fst (LV.Lv.AtD.A.Tp.TS.stc k n hn' X' F' φ' hM zero gs) λ'))
                                    (fst ws) (fst (fst (LV.Lv.AtD.AtC.C.P.Sml.st k n hn' X' F' φ' hM t p ρs λs zero gc) μ))
                                    (LV.Lv.AtD.AtC.AtG.G.τAt k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero (LV.Lv.AtD.A.Tp.B⊤.pr k n hn' X' F' φ' hM zero gb) (LV.Lv.AtD.A.Tp.BS.pr k n hn' X' F' φ' hM zero gs) (fst h)
                                                         (fst (fst (LV.Lv.AtD.A.Tp.TS.stc k n hn' X' F' φ' hM zero gs) λ')) π)) where

          lvlOb0F : LV.Lv.AtD.AtC.AtG.SP.SplitAt k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero (LV.Lv.AtD.AtC.AtG.G.V.BTT.pr k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc zero) g) gb (fst hV) (snd hV)
                 → LiftFormP IdArg IdPt IdLift (LV.Lv.AtD.AtC.AtG.G.U.T⊤.Top k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero gb (LV.Lv.AtD.AtC.AtG.LO.u₀ k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero gb gs h λ' g hV gc μ ws π τ))
                                               (LV.Lv.AtD.AtC.AtG.LO.B k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero gb gs h λ' g hV gc μ ws π τ)
          lvlOb0F spA = H1L0.L0.AtD.AtC.AtG.LOP.lvlOb0 k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero gb gs h λ' g hV gc μ ws π τ spA (gen0F g)

module L0Top where

  open ConePeeling zero using (M)

  module AtD (n : ℕ) (hn' : suc M < n) (X' : Ob (suc M) → Set)
    (F' : (a b : Ob (suc M)) → SL.Δ≤ (suc M) a b → RCo.Fam (Ob (suc M)) (λ a _ → X' a) a b)
    (φ' : (a b c : Ob (suc M)) (g : SL.Δ≤ (suc M) b c) (f : SL.Δ≤ (suc M) a b)
        → F' a c (SL.Δ≤-comp (suc M) a b c g f)
        ≡ RCo.famcomp (Ob (suc M)) (λ a _ → X' a) a b c (F' b c g) (F' a b f))
    (hM : M < suc M) where

    module AtC (t : LV.Lv.AtD.A.Sm.Ftop zero n hn' X' F' φ' hM) (p : LV.Lv.AtD.A.Sm.φtop zero n hn' X' F' φ' hM t)
               (ρs : LV.Lv.AtD.A.Sm.AtTop.R1c zero n hn' X' F' φ' hM t p) (λs : LV.Lv.AtD.A.Sm.TS.Pc zero n hn' X' F' φ' hM zero (LV.Lv.AtD.A.Sm.gs zero n hn' X' F' φ' hM)) where

      module AtG (θ : Δ₊ (suc M) n) (tz : LV.Lv.AtD.A.Tp.Ftop zero n hn' X' F' φ' hM) (pz : LV.Lv.AtD.A.Tp.φtop zero n hn' X' F' φ' hM tz)
                 (q : FaceModels.AtTheta.Qθ zero n θ (LV.Lv.AtD.A.X zero n hn' X' F' φ' hM) (LV.Lv.AtD.A.F zero n hn' X' F' φ' hM) (LV.Lv.AtD.A.φ zero n hn' X' F' φ' hM) t tz)
                 (rz : LV.Lv.AtD.A.Tp.AtTop.R1c zero n hn' X' F' φ' hM tz pz) where

        -- The top slot at stage-A level 0.
        module LTP0 (hT : LV.Lv.AtD.AtC.AtG.G.R1T zero n hn' X' F' φ' hM t p ρs λs θ tz pz q rz) (Wt : LV.Lv.AtD.AtC.AtG.G.StT zero n hn' X' F' φ' hM t p ρs λs θ tz pz q rz hT)
                   (μ : Σ (LV.Lv.AtD.AtC.C.P.Sml.P zero n hn' X' F' φ' hM t p ρs λs zero (LV.Lv.AtD.AtC.C.P.Sml.top zero n hn' X' F' φ' hM t p ρs λs))
                          (LV.Lv.AtD.AtC.C.P.Sml.A zero n hn' X' F' φ' hM t p ρs λs zero (LV.Lv.AtD.AtC.C.P.Sml.top zero n hn' X' F' φ' hM t p ρs λs)))
                   (π : Pt ⌈ zero ⌉ (LV.Lv.AtD.AtC.AtG.G.LY.layT zero n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero (LV.Lv.AtD.A.Tp.B⊤.pr zero n hn' X' F' φ' hM zero (LV.Lv.AtD.A.Tp.g⊤ zero n hn' X' F' φ' hM))
                                    (LV.Lv.AtD.A.Tp.gs zero n hn' X' F' φ' hM) (fst rz) λs))
                   (τ : LV.Lv.AtD.AtC.AtG.G.Tops⁺ zero n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero (LV.Lv.AtD.AtC.AtG.G.qT' zero n hn' X' F' φ' hM t p ρs λs θ tz pz q rz hT) (fst Wt) (fst μ)
                          (LV.Lv.AtD.AtC.AtG.G.τAt zero n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero (LV.Lv.AtD.A.Tp.B⊤.pr zero n hn' X' F' φ' hM zero (LV.Lv.AtD.A.Tp.g⊤ zero n hn' X' F' φ' hM))
                                               (LV.Lv.AtD.A.Tp.gs zero n hn' X' F' φ' hM) (fst rz) λs π)) where

          topOb0F : LV.Lv.AtD.AtC.AtG.SP.SplitAt zero n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero (LV.Lv.AtD.AtC.AtG.G.V.BTT.pr zero n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc zero) (LV.Lv.AtD.AtC.AtG.G.V.gTT zero n hn' X' F' φ' hM t p ρs λs θ tz pz q rz))
                                                (LV.Lv.AtD.A.Tp.g⊤ zero n hn' X' F' φ' hM) (fst hT) (snd hT)
                 → LiftFormP IdArg IdPt IdLift (LV.Lv.AtD.AtC.AtG.G.U.T⊤.Top zero n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero (LV.Lv.AtD.A.Tp.g⊤ zero n hn' X' F' φ' hM) (LV.Lv.AtD.AtC.AtG.LTO.u₀ zero n hn' X' F' φ' hM t p ρs λs θ tz pz q rz hT Wt μ π τ))
                                               (LV.Lv.AtD.AtC.AtG.LTO.B zero n hn' X' F' φ' hM t p ρs λs θ tz pz q rz hT Wt μ π τ)
          topOb0F spA = H1L0.L0.AtD.AtC.AtG.LTP.topOb0 zero n hn' X' F' φ' hM t p ρs λs θ tz pz q rz hT Wt μ π τ spA (L0KabI.AtD.AtC.AtG.gen0F zero n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (LV.Lv.AtD.AtC.AtG.G.V.gTT zero n hn' X' F' φ' hM t p ρs λs θ tz pz q rz))
