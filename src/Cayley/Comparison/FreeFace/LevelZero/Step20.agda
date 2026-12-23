{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- At the model of a face, the point of V is built from the top part of the
-- cell alone, and the path to it is LevelZero.Step09's.
--
--   vr g π X ι c   the V-point of LevelZero.Step19.kcore0V at every cell c:
--                  LevelZero.Step09.vrG at the chain's I₁ and I₂ points, the
--                  chain's word, and the restricted relational cell
--                  E_top⁻¹ X (LevelZero.Step18); it reads no cell;
--   pv g π X ι Y   at the cell spl⁻¹ (X , Y): LevelZero.Step09.pvG at the
--                  chain's relational point, with LevelZero.Step18.ρchain;
--   kc1            kcore0V applied to vr and pv: KCore0 from a datum a,
--                  e : SL0 ≃ IdPt a and, for every rest part Y, a path
--                  from TrC.liftV's pair at vr to (a , e of eR0's value).
------------------------------------------------------------------------

module Cayley.Comparison.FreeFace.LevelZero.Step20 where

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
import Cayley.Comparison.FreeFace.LevelZero.Step19 as L0V
open import Cayley.Comparison.Support.LevelZero.Statement using (IdArg ; IdPt)
open import Cayley.Comparison.FreeFace.LevelZero.Step02 using (module RootR)
open import Cayley.Comparison.FreeFace.LevelZero.Step09 using (module VrM)

module L0Vr (k : ℕᵉ) where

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

        -- vᵣ at every cell: built from the top part X alone (the cell is
        -- not read).
        vr : (g : G0.L0G.AtD.AtC.AtG.Gk k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc (suc zero)))
             (π : G0.L0G.AtD.AtC.AtG.Pck k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero (G0.L0G.AtD.AtC.AtG.prk k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero (G0.L0G.AtD.AtC.AtG.prk k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc zero) g)))
             (X : LV.Lv.AtD.AtC.AtG.G.V.TTT.Top k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero (LV.Lv.AtD.AtC.AtG.G.V.BTT.pr k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc zero) g) π)
             (ι : G0.L0G.AtD.AtC.AtG.UM.U.Ix k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero)
             (c : LV.Lv.AtD.AtC.AtG.G.V.TTT.Ac k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero (LV.Lv.AtD.AtC.AtG.G.V.BTT.pr k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc zero) g) π) → _
        vr g π X ι c =
          VM.vrG (fst (fst g)) (fst (fst (snd g)))
                 (fst (fst (G0.L0G.AtD.AtC.AtG.UM.U.ch k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero ι))) (fst (snd (fst (G0.L0G.AtD.AtC.AtG.UM.U.ch k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero ι))))
                 (snd (snd (fst (G0.L0G.AtD.AtC.AtG.UM.U.ch k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero ι))))
                 (fst (snd (G0.L0G.AtD.AtC.AtG.UM.U.ch k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero ι))) (snd (snd (G0.L0G.AtD.AtC.AtG.UM.U.ch k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero ι)))
                 (RR.Wᵣε ((fst (fst (G0.L0G.AtD.AtC.AtG.UM.U.ch k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero ι)) , fst (snd (fst (G0.L0G.AtD.AtC.AtG.UM.U.ch k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero ι)))
                          , snd (snd (fst (G0.L0G.AtD.AtC.AtG.UM.U.ch k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero ι))))
                         , fst (snd (G0.L0G.AtD.AtC.AtG.UM.U.ch k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero ι)) , snd (snd (G0.L0G.AtD.AtC.AtG.UM.U.ch k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero ι)))
                 , inv (LI.L0L.AtD.AtC.AtG.Chk.LA.E_top k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz g π) X)

        -- pv at the cell spl⁻¹ (X , Y): LevelZero.Step09.pvG at the chain's
        -- relational point, with LevelZero.Step18.ρchain.
        pv : (g : G0.L0G.AtD.AtC.AtG.Gk k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc (suc zero)))
             (π : G0.L0G.AtD.AtC.AtG.Pck k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero (G0.L0G.AtD.AtC.AtG.prk k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero (G0.L0G.AtD.AtC.AtG.prk k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc zero) g)))
             (X : LV.Lv.AtD.AtC.AtG.G.V.TTT.Top k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero (LV.Lv.AtD.AtC.AtG.G.V.BTT.pr k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc zero) g) π)
             (ι : G0.L0G.AtD.AtC.AtG.UM.U.Ix k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero)
             (Y : LV.Lv.AtD.AtC.AtG.G.V.TTT.Rest k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero (LV.Lv.AtD.AtC.AtG.G.V.BTT.pr k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc zero) g) π) → _
        pv g π X ι Y =
          VM.pvG {fst (fst g)} {fst (fst (snd g))}
                 (G0.L0G.AtD.AtC.AtG.cpek k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc zero) g (π , inv (LV.Lv.AtD.AtC.AtG.G.V.TTT.spl k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero (LV.Lv.AtD.AtC.AtG.G.V.BTT.pr k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc zero) g) π) (X , Y)))
                 (fst (snd (snd g)))
                 (fst (fst (G0.L0G.AtD.AtC.AtG.UM.U.ch k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero ι))) (fst (snd (fst (G0.L0G.AtD.AtC.AtG.UM.U.ch k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero ι))))
                 (snd (snd (fst (G0.L0G.AtD.AtC.AtG.UM.U.ch k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero ι))))
                 (fst (snd (G0.L0G.AtD.AtC.AtG.UM.U.ch k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero ι))) (snd (snd (G0.L0G.AtD.AtC.AtG.UM.U.ch k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero ι)))
                 (inv (LI.L0L.AtD.AtC.AtG.Chk.LA.E_top k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz g π) X)
                 (LI.L0L.AtD.AtC.AtG.Chk.ρchain k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz g π X Y)

        -- kcore0V with vr and pv: what remains is a, e and the pair path.
        kc1 : (g : G0.L0G.AtD.AtC.AtG.Gk k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc (suc zero)))
              (π : G0.L0G.AtD.AtC.AtG.Pck k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero (G0.L0G.AtD.AtC.AtG.prk k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero (G0.L0G.AtD.AtC.AtG.prk k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc zero) g)))
              (X : LV.Lv.AtD.AtC.AtG.G.V.TTT.Top k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero (LV.Lv.AtD.AtC.AtG.G.V.BTT.pr k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc zero) g) π)
              (ι : G0.L0G.AtD.AtC.AtG.UM.U.Ix k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero) (a : IdArg)
              (e : G0.L0G.AtD.AtC.AtG.SL0 k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (LV.Lv.AtD.AtC.AtG.G.V.BTT.pr k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc zero) g) π ι ≃ IdPt a) → _
        kc1 g π X ι a e = L0V.L0V.AtD.AtC.AtG.kcore0V k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz g π X ι a e (vr g π X ι) (pv g π X ι)
