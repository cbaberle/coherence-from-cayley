{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- At level 0, (H1) at one word reduces to a fixed type for the free face
-- and, for each rest part of the cell, one path between points.
--
--   kc2   KCore0 g π X ι from a type T, j : SL0 ≃ T, an outer path
--         Φ r : T ≡ᶠ IdPt (aG at r) for every restricted value r (aG is
--         LevelZero.Step09's), and for every rest part Y,
--         LevelZero.Step14.PtG.AtP.GoalAt at the chain of the cell
--         spl⁻¹ (X , Y) (γᵣ := cpek, the chain's word, ŵ := tt,
--         c₁ := snd (fst g), r := E_top⁻¹ X, q := LevelZero.Step18.ρchain)
--         with x := j's value at eR0's reading of secOf Y.  It is
--         LevelZero.Step20.kc1 with a := aG at E_top⁻¹ X and
--         e := j ● coeE (Φ (E_top⁻¹ X)).
--
-- The goal is stated in LevelZero.Step14's spelling (Wd at cpek); kc1 asks
-- for it in LevelZero.Step07's (Chain): the comparison is cheap (both reduce
-- to TrC's datum and point, compared at IdArg level and as elements).
-- LevelZero.Step22 supplies T, j, and Φ, and LevelZero.Step23 the goal for
-- each rest part, by LevelZero.Step14.ptG from a point equation at the chain
-- datum.
------------------------------------------------------------------------

module Cayley.Comparison.FreeFace.LevelZero.Step21 where

open import Cayley.Foundations.Prelude
open import Cayley.Instances.SemiSimplicialTypes using (_<_ ; Δ₊)
open import Cayley.Comparison.CayleySide.TruncatedData using (Ob)
import Cayley.Comparison.CayleySide.TruncatedTypes as SL
import Cayley.Recursion.Step as RCo
open import Cayley.Correctness.Translation.Words using (ℕᵉ ; zero ; suc)
import Cayley.Comparison.Assembly.FaceGraphs as FaceGraphs
import Cayley.Comparison.Assembly.ConePeeling as ConePeeling
import Cayley.Comparison.Assembly.FaceModels as FaceModels
import Cayley.Comparison.FreeFace.Slots as LV
import Cayley.Comparison.FreeFace.LevelZero.Step07 as G0
import Cayley.Comparison.FreeFace.LevelZero.Step18 as LI
open import Cayley.Comparison.Support.LevelZero.Statement using (IdPt)
open import Cayley.Comparison.FreeFace.LevelZero.Step02 using (module RootR)
open import Cayley.Comparison.FreeFace.LevelZero.Step09 using (module VrM)
open import Cayley.Correctness.Syntax.Base using (_≡ᶠ_)
open import Cayley.Comparison.Support.FreeFaceProperty using (coeE)
open import Cayley.Comparison.FreeFace.LevelZero.Step14 using (module PtG)
import Cayley.Comparison.FreeFace.LevelZero.Step20 as VI

module L0Kc (k : ℕᵉ) where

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

        -- The model's modules, applied as LevelZero.Step07 applies its own.
        module VM = VrM (FaceGraphs.Grθ M n θ) (FaceGraphs.Grθ-comp M n θ) (FaceModels.AtTheta.QTT k n θ (LV.Lv.AtD.A.X k n hn' X' F' φ' hM) (LV.Lv.AtD.A.F k n hn' X' F' φ' hM) (LV.Lv.AtD.A.φ k n hn' X' F' φ' hM))
                        (LV.Lv.AtD.AtC.AtG.G.V.FTT k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz) (LV.Lv.AtD.AtC.AtG.G.V.φTT k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz)
        module RR = RootR (FaceGraphs.Grθ M n θ) (FaceGraphs.Grθ-comp M n θ) (FaceModels.AtTheta.QTT k n θ (LV.Lv.AtD.A.X k n hn' X' F' φ' hM) (LV.Lv.AtD.A.F k n hn' X' F' φ' hM) (LV.Lv.AtD.A.φ k n hn' X' F' φ' hM))
                          (LV.Lv.AtD.AtC.AtG.G.V.FTT k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz) (LV.Lv.AtD.AtC.AtG.G.V.φTT k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz)

        module PI = PtG (FaceGraphs.Grθ M n θ) (FaceGraphs.Grθ-comp M n θ) (FaceModels.AtTheta.QTT k n θ (LV.Lv.AtD.A.X k n hn' X' F' φ' hM) (LV.Lv.AtD.A.F k n hn' X' F' φ' hM) (LV.Lv.AtD.A.φ k n hn' X' F' φ' hM)) (LV.Lv.AtD.AtC.AtG.G.V.FTT k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz) (LV.Lv.AtD.AtC.AtG.G.V.φTT k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz)

        kc2 : (g : G0.L0G.AtD.AtC.AtG.Gk k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc (suc zero)))
               (π : G0.L0G.AtD.AtC.AtG.Pck k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero (G0.L0G.AtD.AtC.AtG.prk k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero (G0.L0G.AtD.AtC.AtG.prk k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc zero) g)))
               (X : LV.Lv.AtD.AtC.AtG.G.V.TTT.Top k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero (LV.Lv.AtD.AtC.AtG.G.V.BTT.pr k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc zero) g) π) (ι : G0.L0G.AtD.AtC.AtG.UM.U.Ix k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero)
               (T : Set) (j : G0.L0G.AtD.AtC.AtG.SL0 k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (LV.Lv.AtD.AtC.AtG.G.V.BTT.pr k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc zero) g) π ι ≃ T)
               (Φ : (r : _) → T ≡ᶠ IdPt (VM.aG (fst (fst g)) (fst (fst (snd g))) (fst (snd (snd g))) (fst (fst (G0.L0G.AtD.AtC.AtG.UM.U.ch k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero ι))) (fst (snd (fst (G0.L0G.AtD.AtC.AtG.UM.U.ch k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero ι)))) (snd (snd (fst (G0.L0G.AtD.AtC.AtG.UM.U.ch k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero ι)))) (fst (snd (G0.L0G.AtD.AtC.AtG.UM.U.ch k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero ι))) (snd (snd (G0.L0G.AtD.AtC.AtG.UM.U.ch k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero ι))) tt (snd (fst g)) (RR.Wᵣε (((fst (fst (G0.L0G.AtD.AtC.AtG.UM.U.ch k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero ι))) , (fst (snd (fst (G0.L0G.AtD.AtC.AtG.UM.U.ch k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero ι)))) , (snd (snd (fst (G0.L0G.AtD.AtC.AtG.UM.U.ch k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero ι))))) , (fst (snd (G0.L0G.AtD.AtC.AtG.UM.U.ch k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero ι))) , (snd (snd (G0.L0G.AtD.AtC.AtG.UM.U.ch k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero ι)))) , r)))
               (H : (Y : LV.Lv.AtD.AtC.AtG.G.V.TTT.Rest k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero (LV.Lv.AtD.AtC.AtG.G.V.BTT.pr k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc zero) g) π)
                  → PI.AtP.GoalAt {fst (fst g)} {fst (fst (snd g))} (G0.L0G.AtD.AtC.AtG.cpek k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc zero) g (π , (inv (LV.Lv.AtD.AtC.AtG.G.V.TTT.spl k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero (LV.Lv.AtD.AtC.AtG.G.V.BTT.pr k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc zero) g) π) (X , Y)))) (fst (snd (snd g))) (fst (fst (G0.L0G.AtD.AtC.AtG.UM.U.ch k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero ι))) (fst (snd (fst (G0.L0G.AtD.AtC.AtG.UM.U.ch k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero ι)))) (snd (snd (fst (G0.L0G.AtD.AtC.AtG.UM.U.ch k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero ι)))) (fst (snd (G0.L0G.AtD.AtC.AtG.UM.U.ch k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero ι))) (snd (snd (G0.L0G.AtD.AtC.AtG.UM.U.ch k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero ι))) tt (snd (fst g)) (λ r → VM.aG (fst (fst g)) (fst (fst (snd g))) (fst (snd (snd g))) (fst (fst (G0.L0G.AtD.AtC.AtG.UM.U.ch k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero ι))) (fst (snd (fst (G0.L0G.AtD.AtC.AtG.UM.U.ch k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero ι)))) (snd (snd (fst (G0.L0G.AtD.AtC.AtG.UM.U.ch k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero ι)))) (fst (snd (G0.L0G.AtD.AtC.AtG.UM.U.ch k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero ι))) (snd (snd (G0.L0G.AtD.AtC.AtG.UM.U.ch k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero ι))) tt (snd (fst g)) (RR.Wᵣε (((fst (fst (G0.L0G.AtD.AtC.AtG.UM.U.ch k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero ι))) , (fst (snd (fst (G0.L0G.AtD.AtC.AtG.UM.U.ch k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero ι)))) , (snd (snd (fst (G0.L0G.AtD.AtC.AtG.UM.U.ch k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero ι))))) , (fst (snd (G0.L0G.AtD.AtC.AtG.UM.U.ch k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero ι))) , (snd (snd (G0.L0G.AtD.AtC.AtG.UM.U.ch k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero ι)))) , r)) T (fst j (fst (G0.L0G.AtD.AtC.AtG.eR0 k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (LV.Lv.AtD.AtC.AtG.G.V.BTT.pr k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc zero) g) π) (LV.Lv.AtD.AtC.AtG.SP.secOf k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero (LV.Lv.AtD.AtC.AtG.G.V.BTT.pr k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc zero) g) π Y) ι)) Φ (PI.AtP.zW {fst (fst g)} {fst (fst (snd g))} (G0.L0G.AtD.AtC.AtG.cpek k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc zero) g (π , (inv (LV.Lv.AtD.AtC.AtG.G.V.TTT.spl k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero (LV.Lv.AtD.AtC.AtG.G.V.BTT.pr k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc zero) g) π) (X , Y)))) (fst (snd (snd g))) (fst (fst (G0.L0G.AtD.AtC.AtG.UM.U.ch k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero ι))) (fst (snd (fst (G0.L0G.AtD.AtC.AtG.UM.U.ch k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero ι)))) (snd (snd (fst (G0.L0G.AtD.AtC.AtG.UM.U.ch k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero ι)))) (fst (snd (G0.L0G.AtD.AtC.AtG.UM.U.ch k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero ι))) (snd (snd (G0.L0G.AtD.AtC.AtG.UM.U.ch k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero ι))) tt (snd (fst g))) (inv (LI.L0L.AtD.AtC.AtG.Chk.LA.E_top k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz g π) X) (LI.L0L.AtD.AtC.AtG.Chk.ρchain k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz g π X Y))
             → G0.L0G.AtD.AtC.AtG.KCore0 k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz g π X ι
        kc2 g π X ι T j Φ H = VI.L0Vr.AtD.AtC.AtG.kc1 k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz g π X ι (VM.aG (fst (fst g)) (fst (fst (snd g))) (fst (snd (snd g))) (fst (fst (G0.L0G.AtD.AtC.AtG.UM.U.ch k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero ι))) (fst (snd (fst (G0.L0G.AtD.AtC.AtG.UM.U.ch k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero ι)))) (snd (snd (fst (G0.L0G.AtD.AtC.AtG.UM.U.ch k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero ι)))) (fst (snd (G0.L0G.AtD.AtC.AtG.UM.U.ch k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero ι))) (snd (snd (G0.L0G.AtD.AtC.AtG.UM.U.ch k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero ι))) tt (snd (fst g)) (RR.Wᵣε (((fst (fst (G0.L0G.AtD.AtC.AtG.UM.U.ch k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero ι))) , (fst (snd (fst (G0.L0G.AtD.AtC.AtG.UM.U.ch k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero ι)))) , (snd (snd (fst (G0.L0G.AtD.AtC.AtG.UM.U.ch k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero ι))))) , (fst (snd (G0.L0G.AtD.AtC.AtG.UM.U.ch k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero ι))) , (snd (snd (G0.L0G.AtD.AtC.AtG.UM.U.ch k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero ι)))) , (inv (LI.L0L.AtD.AtC.AtG.Chk.LA.E_top k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz g π) X))) (j ● coeE (Φ (inv (LI.L0L.AtD.AtC.AtG.Chk.LA.E_top k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz g π) X))) H
