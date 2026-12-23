{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- At the model of a face, the restricted relational cell depends only on the
-- top part of the level-0 cell.
--
-- This is LevelZero.Step17 at the ⊤⊤-model, in the names of
-- LevelZero.Step07.
--
-- At a base g of level 2 and a lower point π, with Γ = Γₖ 0,
-- B = Lvl.B (tower 0), t = NC.bodyTw 0 and the base point, cells and Ω
-- lift read off prk 1 g (LA):
--
--   ρchain    at c = spl⁻¹ (X , Y), the chain's relational cell restricted
--             to words rooted at top (LA.Root.ρ fzero) is LA.E_top⁻¹ X, for
--             every rest part Y.
------------------------------------------------------------------------

module Cayley.Comparison.FreeFace.LevelZero.Step18 where

open import Cayley.Foundations.Prelude
open import Cayley.Instances.SemiSimplicialTypes using (_<_ ; fzero ; Δ₊)
open import Cayley.Comparison.CayleySide.TruncatedData using (Ob)
import Cayley.Comparison.CayleySide.TruncatedTypes as SL
import Cayley.Recursion.Step as RCo
open import Cayley.Correctness.Translation.Words using (ℕᵉ ; zero ; suc)
open import Cayley.Correctness.Translation.Tower using (Lvl ; tower)
open import Cayley.Correctness.Translation.Levels using (Γₖ)
import Cayley.Correctness.NormalForms.Main as NC
open import Cayley.Comparison.Assembly.PeelingInstance using (finDec)
import Cayley.Comparison.Assembly.FaceGraphs as FaceGraphs
import Cayley.Comparison.Assembly.ConePeeling as ConePeeling
import Cayley.Comparison.Assembly.FaceModels as FaceModels
import Cayley.Comparison.FreeFace.Slots as LV
import Cayley.Comparison.FreeFace.LevelZero.Step07 as G0
open import Cayley.Comparison.FreeFace.LevelZero.Step17 using (module Loc)

module L0L (k : ℕᵉ) where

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

        -- LevelZero.Step17 at the ⊤⊤-model, applied as
        -- Assembly.PeelingInstance.Tele applies its modules.
        module LC = Loc (FaceGraphs.Grθ M n θ) (FaceGraphs.Grθ-comp M n θ) (FaceModels.AtTheta.QTT k n θ (LV.Lv.AtD.A.X k n hn' X' F' φ' hM) (LV.Lv.AtD.A.F k n hn' X' F' φ' hM) (LV.Lv.AtD.A.φ k n hn' X' F' φ' hM))
                        (LV.Lv.AtD.AtC.AtG.G.V.FTT k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz) (LV.Lv.AtD.AtC.AtG.G.V.φTT k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz) finDec fzero

        module Chk (g : G0.L0G.AtD.AtC.AtG.Gk k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc (suc zero)))
                   (π : G0.L0G.AtD.AtC.AtG.Pck k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero (G0.L0G.AtD.AtC.AtG.prk k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero (G0.L0G.AtD.AtC.AtG.prk k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc zero) g))) where

          g1 = G0.L0G.AtD.AtC.AtG.prk k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc zero) g

          module LA = LC.At {Γₖ zero} (Lvl.B (tower zero)) (NC.bodyTw zero)
                            (LV.Lv.AtD.AtC.AtG.G.V.TTT.cpe k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero g1 π)
                            (fst (snd (snd g1))) (snd (fst g1)) (snd (fst (snd g1))) (snd (snd (snd g1)))

          ρchain : (X : LV.Lv.AtD.AtC.AtG.G.V.TTT.Top k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero g1 π)
                   (Y : LV.Lv.AtD.AtC.AtG.G.V.TTT.Rest k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero g1 π)
                 → LA.Root.ρ fzero (snd (G0.L0G.AtD.AtC.AtG.cpek k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc zero) g
                                (π , inv (LV.Lv.AtD.AtC.AtG.G.V.TTT.spl k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero g1 π) (X , Y))))
                   ≡ inv LA.E_top X
          ρchain X Y = LA.ρloc' X Y
