{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- (H1) at level 0 follows if, at every word, the cell's own reading is the
-- value of its part rooted at the face.
--
--   KAB g π X ι Y  the cell's reading xc (LevelZero.Step15) at the chain of
--                  spl⁻¹ (X , Y) is j0's value at eR0's reading of
--                  secOf Y;
--   kcore0         KCore0 g π X ι from KAB for every Y: LevelZero.Step21.kc2
--                  at T0, j0, Φ0 (LevelZero.Step22), with H Y :=
--                  LevelZero.Step15's ptC (D := reflᶠ) moved along KAB Y;
--   gen0K          LevelZero.Step07.gen0 from KAB at every g, π, X, ι, Y:
--                  GENi IdArg IdPt IdLift zero g, as LevelZero.Step01
--                  consumes it.
--
-- Every name from another module is the original one, applied to the
-- whole telescope (no module applications: their copies defeat the
-- first-order comparison of arguments).
------------------------------------------------------------------------

module Cayley.Comparison.FreeFace.LevelZero.Step23 where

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
open import Cayley.Comparison.Support.LevelZero.Statement using (IdArg ; IdPt ; IdLift)
import Cayley.Comparison.FreeFace.LevelZero.Step01 as H1L0
open import Cayley.Correctness.Syntax.Base using (_≡ᶠ_ ; reflᶠ ; coeᶠ)
import Cayley.Comparison.FreeFace.LevelZero.Step21 as KC
import Cayley.Comparison.FreeFace.LevelZero.Step22 as KT
open import Cayley.Comparison.FreeFace.LevelZero.Step15 using (module CellM)

-- A goal at x moved along x ≡ y.
moveX : {Tt : Set} {a : IdArg} (Φ : Tt ≡ᶠ IdPt a) {x y : Tt} (L : Σ IdArg IdPt)
      → L ≡ (a , coeᶠ Φ x) → x ≡ y → L ≡ (a , coeᶠ Φ y)
moveX Φ L e refl = e

module L0KcH (k : ℕᵉ) where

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

        -- The point path at the chain, for every rest part Y: the cell's
        -- reading xc at the chain is j0's value at eR0's reading of secOf Y.
        KAB : (g : G0.L0G.AtD.AtC.AtG.Gk k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc (suc zero)))
               (π : G0.L0G.AtD.AtC.AtG.Pck k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero (G0.L0G.AtD.AtC.AtG.prk k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero (G0.L0G.AtD.AtC.AtG.prk k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc zero) g)))
               (X : LV.Lv.AtD.AtC.AtG.G.V.TTT.Top k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero (LV.Lv.AtD.AtC.AtG.G.V.BTT.pr k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc zero) g) π) (ι : G0.L0G.AtD.AtC.AtG.UM.U.Ix k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero)
              (Y : LV.Lv.AtD.AtC.AtG.G.V.TTT.Rest k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero (LV.Lv.AtD.AtC.AtG.G.V.BTT.pr k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc zero) g) π) → Set
        KAB g π X ι Y = CellM.At.xc (FaceGraphs.Grθ M n θ) (FaceGraphs.Grθ-comp M n θ) (FaceModels.AtTheta.QTT k n θ (LV.Lv.AtD.A.X k n hn' X' F' φ' hM) (LV.Lv.AtD.A.F k n hn' X' F' φ' hM) (LV.Lv.AtD.A.φ k n hn' X' F' φ' hM)) (LV.Lv.AtD.AtC.AtG.G.V.FTT k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz) (LV.Lv.AtD.AtC.AtG.G.V.φTT k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz) {fst (fst g)} {fst (fst (snd g))} (G0.L0G.AtD.AtC.AtG.cpek k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc zero) g (π , (inv (LV.Lv.AtD.AtC.AtG.G.V.TTT.spl k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero (LV.Lv.AtD.AtC.AtG.G.V.BTT.pr k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc zero) g) π) (X , Y)))) (fst (snd (snd g))) (fst (fst (G0.L0G.AtD.AtC.AtG.UM.U.ch k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero ι))) (fst (snd (fst (G0.L0G.AtD.AtC.AtG.UM.U.ch k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero ι)))) (snd (snd (fst (G0.L0G.AtD.AtC.AtG.UM.U.ch k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero ι)))) (fst (snd (G0.L0G.AtD.AtC.AtG.UM.U.ch k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero ι))) (snd (snd (G0.L0G.AtD.AtC.AtG.UM.U.ch k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero ι))) tt (snd (fst g)) ≡ fst (KT.L0KcT.AtD.AtC.AtG.j0 k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz g π ι) (fst (G0.L0G.AtD.AtC.AtG.eR0 k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (LV.Lv.AtD.AtC.AtG.G.V.BTT.pr k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc zero) g) π) (LV.Lv.AtD.AtC.AtG.SP.secOf k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero (LV.Lv.AtD.AtC.AtG.G.V.BTT.pr k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc zero) g) π Y) ι)

        -- KCore0 from the point paths (LevelZero.Step21.kc2 at T0, j0, Φ0, with
        -- H Y := LevelZero.Step15's ptC moved along KAB).
        kcore0 : (g : G0.L0G.AtD.AtC.AtG.Gk k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc (suc zero)))
               (π : G0.L0G.AtD.AtC.AtG.Pck k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero (G0.L0G.AtD.AtC.AtG.prk k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero (G0.L0G.AtD.AtC.AtG.prk k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc zero) g)))
               (X : LV.Lv.AtD.AtC.AtG.G.V.TTT.Top k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero (LV.Lv.AtD.AtC.AtG.G.V.BTT.pr k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc zero) g) π) (ι : G0.L0G.AtD.AtC.AtG.UM.U.Ix k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero)
               → ((Y : LV.Lv.AtD.AtC.AtG.G.V.TTT.Rest k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero (LV.Lv.AtD.AtC.AtG.G.V.BTT.pr k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc zero) g) π) → KAB g π X ι Y)
               → G0.L0G.AtD.AtC.AtG.KCore0 k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz g π X ι
        kcore0 g π X ι kab =
          KC.L0Kc.AtD.AtC.AtG.kc2 k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz g π X ι (KT.L0KcT.AtD.AtC.AtG.T0 k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz g ι) (KT.L0KcT.AtD.AtC.AtG.j0 k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz g π ι) (KT.L0KcT.AtD.AtC.AtG.Φ0 k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz g ι)
            (λ Y → moveX (KT.L0KcT.AtD.AtC.AtG.Φ0 k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz g ι (inv (LI.L0L.AtD.AtC.AtG.Chk.LA.E_top k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz g π) X)) _
                     (CellM.At.ptC (FaceGraphs.Grθ M n θ) (FaceGraphs.Grθ-comp M n θ) (FaceModels.AtTheta.QTT k n θ (LV.Lv.AtD.A.X k n hn' X' F' φ' hM) (LV.Lv.AtD.A.F k n hn' X' F' φ' hM) (LV.Lv.AtD.A.φ k n hn' X' F' φ' hM)) (LV.Lv.AtD.AtC.AtG.G.V.FTT k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz) (LV.Lv.AtD.AtC.AtG.G.V.φTT k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz) {fst (fst g)} {fst (fst (snd g))} (G0.L0G.AtD.AtC.AtG.cpek k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc zero) g (π , (inv (LV.Lv.AtD.AtC.AtG.G.V.TTT.spl k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero (LV.Lv.AtD.AtC.AtG.G.V.BTT.pr k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc zero) g) π) (X , Y)))) (fst (snd (snd g))) (fst (fst (G0.L0G.AtD.AtC.AtG.UM.U.ch k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero ι))) (fst (snd (fst (G0.L0G.AtD.AtC.AtG.UM.U.ch k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero ι)))) (snd (snd (fst (G0.L0G.AtD.AtC.AtG.UM.U.ch k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero ι)))) (fst (snd (G0.L0G.AtD.AtC.AtG.UM.U.ch k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero ι))) (snd (snd (G0.L0G.AtD.AtC.AtG.UM.U.ch k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero ι))) tt (snd (fst g)) (λ r → KC.L0Kc.AtD.AtC.AtG.VM.aG k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (fst (fst g)) (fst (fst (snd g))) (fst (snd (snd g))) (fst (fst (G0.L0G.AtD.AtC.AtG.UM.U.ch k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero ι))) (fst (snd (fst (G0.L0G.AtD.AtC.AtG.UM.U.ch k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero ι)))) (snd (snd (fst (G0.L0G.AtD.AtC.AtG.UM.U.ch k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero ι)))) (fst (snd (G0.L0G.AtD.AtC.AtG.UM.U.ch k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero ι))) (snd (snd (G0.L0G.AtD.AtC.AtG.UM.U.ch k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero ι))) tt (snd (fst g)) (KC.L0Kc.AtD.AtC.AtG.RR.Wᵣε k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (((fst (fst (G0.L0G.AtD.AtC.AtG.UM.U.ch k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero ι))) , (fst (snd (fst (G0.L0G.AtD.AtC.AtG.UM.U.ch k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero ι)))) , (snd (snd (fst (G0.L0G.AtD.AtC.AtG.UM.U.ch k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero ι))))) , (fst (snd (G0.L0G.AtD.AtC.AtG.UM.U.ch k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero ι))) , (snd (snd (G0.L0G.AtD.AtC.AtG.UM.U.ch k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero ι)))) , r)) (λ r → reflᶠ) (KT.L0KcT.AtD.AtC.AtG.Φ0 k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz g ι) (inv (LI.L0L.AtD.AtC.AtG.Chk.LA.E_top k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz g π) X) (LI.L0L.AtD.AtC.AtG.Chk.ρchain k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz g π X Y))
                     (kab Y))

        -- LevelZero.Step07's gen0 from the point paths.
        gen0K : ((g : G0.L0G.AtD.AtC.AtG.Gk k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc (suc zero)))
                 (π : G0.L0G.AtD.AtC.AtG.Pck k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero (G0.L0G.AtD.AtC.AtG.prk k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero (G0.L0G.AtD.AtC.AtG.prk k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc zero) g)))
                 (X : LV.Lv.AtD.AtC.AtG.G.V.TTT.Top k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero (LV.Lv.AtD.AtC.AtG.G.V.BTT.pr k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc zero) g) π) (ι : G0.L0G.AtD.AtC.AtG.UM.U.Ix k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero)
                 (Y : LV.Lv.AtD.AtC.AtG.G.V.TTT.Rest k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero (LV.Lv.AtD.AtC.AtG.G.V.BTT.pr k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc zero) g) π) → KAB g π X ι Y)
              → (g : G0.L0G.AtD.AtC.AtG.Gk k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc (suc zero)))
              → H1L0.L0.AtD.AtC.AtG.GENi k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz IdArg IdPt IdLift zero g
        gen0K kab = G0.L0G.AtD.AtC.AtG.gen0 k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (λ g π X ι → kcore0 g π X ι (kab g π X ι))
