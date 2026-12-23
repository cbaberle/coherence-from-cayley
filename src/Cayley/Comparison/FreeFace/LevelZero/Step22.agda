{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- At the model of a face, the fixed type of the free face, and its
-- equivalence with the cells rooted at the face.
--
-- These are the data T, j, and Φ that LevelZero.Step21 asks for.
--
--   T0 g ι      LevelZero.Step12's Tv at the chain's arguments (ŵ := tt);
--   j0 g π ι    SL0 (pr g) π ι ≃ T0 g ι: ≃-sym of CmpTw (bodyTw zero)
--               (SL0's label fst cSec and ŵk agree by η at ⊤);
--   Φ0 g ι r    PhC.AtC.Φ at the instance.
------------------------------------------------------------------------

module Cayley.Comparison.FreeFace.LevelZero.Step22 where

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
open import Cayley.Correctness.Syntax.Base using (_≡ᶠ_)
open import Cayley.Comparison.FreeFace.LevelZero.Step12 using (module PhC)
open import Cayley.Comparison.CayleySide.PointwiseGeneric using (module Pointwise)
import Cayley.Correctness.NormalForms.Main as NC

module L0KcT (k : ℕᵉ) where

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

        module PC = PhC (FaceGraphs.Grθ M n θ) (FaceGraphs.Grθ-comp M n θ) (FaceModels.AtTheta.QTT k n θ (LV.Lv.AtD.A.X k n hn' X' F' φ' hM) (LV.Lv.AtD.A.F k n hn' X' F' φ' hM) (LV.Lv.AtD.A.φ k n hn' X' F' φ' hM)) (LV.Lv.AtD.AtC.AtG.G.V.FTT k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz) (LV.Lv.AtD.AtC.AtG.G.V.φTT k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz)
        open Pointwise (FaceGraphs.Grθ M n θ) (FaceGraphs.Grθ-comp M n θ) (FaceModels.AtTheta.QTT k n θ (LV.Lv.AtD.A.X k n hn' X' F' φ' hM) (LV.Lv.AtD.A.F k n hn' X' F' φ' hM) (LV.Lv.AtD.A.φ k n hn' X' F' φ' hM)) (LV.Lv.AtD.AtC.AtG.G.V.FTT k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz) (LV.Lv.AtD.AtC.AtG.G.V.φTT k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz) using (CmpTw)

        -- The type T, at the prefix of the chain's word.
        T0 : (g : G0.L0G.AtD.AtC.AtG.Gk k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc (suc zero))) (ι : G0.L0G.AtD.AtC.AtG.UM.U.Ix k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero) → Set
        T0 g ι = PC.AtC.Tv (fst (fst g)) (fst (fst (snd g))) (fst (snd (snd g))) (fst (fst (G0.L0G.AtD.AtC.AtG.UM.U.ch k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero ι))) (fst (snd (fst (G0.L0G.AtD.AtC.AtG.UM.U.ch k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero ι)))) (snd (snd (fst (G0.L0G.AtD.AtC.AtG.UM.U.ch k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero ι)))) (fst (snd (G0.L0G.AtD.AtC.AtG.UM.U.ch k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero ι))) (snd (snd (G0.L0G.AtD.AtC.AtG.UM.U.ch k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero ι))) tt (snd (fst g))

        -- SL0 is T0 through CmpTw.
        j0 : (g : G0.L0G.AtD.AtC.AtG.Gk k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc (suc zero))) (π : G0.L0G.AtD.AtC.AtG.Pck k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero (G0.L0G.AtD.AtC.AtG.prk k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero (G0.L0G.AtD.AtC.AtG.prk k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc zero) g))) (ι : G0.L0G.AtD.AtC.AtG.UM.U.Ix k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero)
           → G0.L0G.AtD.AtC.AtG.SL0 k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (LV.Lv.AtD.AtC.AtG.G.V.BTT.pr k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc zero) g) π ι ≃ T0 g ι
        j0 g π ι = ≃-sym (CmpTw (NC.bodyTw zero) _ _ _)

        -- Φ at the instance.
        Φ0 : (g : G0.L0G.AtD.AtC.AtG.Gk k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc (suc zero))) (ι : G0.L0G.AtD.AtC.AtG.UM.U.Ix k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero) (r : _) → T0 g ι ≡ᶠ _
        Φ0 g ι r = PC.AtC.Φ (fst (fst g)) (fst (fst (snd g))) (fst (snd (snd g))) (fst (fst (G0.L0G.AtD.AtC.AtG.UM.U.ch k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero ι))) (fst (snd (fst (G0.L0G.AtD.AtC.AtG.UM.U.ch k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero ι)))) (snd (snd (fst (G0.L0G.AtD.AtC.AtG.UM.U.ch k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero ι)))) (fst (snd (G0.L0G.AtD.AtC.AtG.UM.U.ch k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero ι))) (snd (snd (G0.L0G.AtD.AtC.AtG.UM.U.ch k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero ι))) tt (snd (fst g)) r
