{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- At every level, the words of the big cone that start at the top object and
-- whose second object is not a face of top dimension form the small cone.
--
-- This is (R1) for the second peel of the big cone, the hypotheses hX and rX
-- of Assembly.ConeSplit (Assembly.ConePeeling.AtW's ET.TX).
--
-- At the small cone's (R1) ρs = (XC.T.r1 k …, cs), the big cone's
-- ρb = (XT.T.r1 (suc k) …, cb) (RestParts.Main.r1N j and r1N (suc j)'s
-- towers, with their last levels cs, cb), any big lower cells λb, and
-- the small lower cells λs := their image under the big model's tower
-- r1big (XB's forward map, as Assembly.PeelingStep's cellsStep computes it):
--
--   bOf, sOf   the big and small bases at level i with the towers' own
--              (R1): projections of Big.top and Sml.top on the nose;
--   hx, rlAt, inv2
--              the Σ-tower TX.R1, its levels (Squares.RestLevel.R1lev₂ at
--              the invariant), and the invariant
--              (SecondPeel.BigConeGlue.Inv₂) at every level, by InvStep₂
--              with hx = refl;
--   HX, RX     TX.R1 k and TX.RL k at Big.top and Sml.top (an opaque
--              block unfolding them).
------------------------------------------------------------------------

module Cayley.Comparison.Naturality.SecondPeel.BigConeTower where

open import Cayley.Foundations.Prelude
open import Cayley.Instances.SemiSimplicialTypes using (_<_ ; fzero ; Δ₊)
open import Cayley.Comparison.CayleySide.TruncatedData using (Ob)
open import Cayley.Correctness.Translation.Words using (ℕᵉ ; zero ; suc)
import Cayley.Comparison.CayleySide.TruncatedTypes as SL
import Cayley.Recursion.Step as RCo
import Cayley.Comparison.Assembly.ConePeeling as ConePeeling
import Cayley.Comparison.Assembly.ConeGraphs as ConeGraphs
import Cayley.Comparison.Naturality.SecondPeel.BigConeGlue as Gl

module Sp (k : ℕᵉ) where

  open ConePeeling k using (M)

  module AtD (n : ℕ) (hn' : suc M < n) (X' : Ob (suc M) → Set)
    (F' : (a b : Ob (suc M)) → SL.Δ≤ (suc M) a b → RCo.Fam (Ob (suc M)) (λ a _ → X' a) a b)
    (φ' : (a b c : Ob (suc M)) (g : SL.Δ≤ (suc M) b c) (f : SL.Δ≤ (suc M) a b)
        → F' a c (SL.Δ≤-comp (suc M) a b c g f)
        ≡ RCo.famcomp (Ob (suc M)) (λ a _ → X' a) a b c (F' b c g) (F' a b f))
    (hM : M < suc M) where

    module A  = ConePeeling.AtData k n hn' X' F' φ' hM
    module GN = ConeGraphs M n
    module GB = ConeGraphs (suc M) n

    module AtL (t : A.Sm.Ftop) (p : A.Sm.φtop t) (w : (θ : Δ₊ (suc M) n) → Σ (X' fzero) (A.Qθ θ t))
               (nIc : (a : Ob (suc M)) → GN.Gr a fzero → ⊥) (nIT : (a : Ob (suc (suc M))) → GB.Gr a fzero → ⊥) where

      -- SecondPeel.BigConeGlue's names at this point (references, not copies).
      t' : _
      t' = Gl.Sp.AtD.AtL.t' k n hn' X' F' φ' hM t p w nIc nIT
      p' : _
      p' = Gl.Sp.AtD.AtL.p' k n hn' X' F' φ' hM t p w nIc nIT
      XC-r1 : _
      XC-r1 = Gl.Sp.AtD.AtL.XC.T.r1 k n hn' X' F' φ' hM t p w nIc nIT
      XT-r1 : _
      XT-r1 = Gl.Sp.AtD.AtL.XT.T.r1 k n hn' X' F' φ' hM t p w nIc nIT
      XT-invN : _
      XT-invN = Gl.Sp.AtD.AtL.XT.T.invN k n hn' X' F' φ' hM t p w nIc nIT
      XC-invN : _
      XC-invN = Gl.Sp.AtD.AtL.XC.T.invN k n hn' X' F' φ' hM t p w nIc nIT
      JE-R1lev₂ : _
      JE-R1lev₂ = Gl.Sp.AtD.AtL.JE.R1lev₂ k n hn' X' F' φ' hM t p w nIc nIT
      Lpt : _
      Lpt = Gl.Sp.AtD.AtL.Lpt k n hn' X' F' φ' hM t p w nIc nIT
      Tpt : _
      Tpt = Gl.Sp.AtD.AtL.Tpt k n hn' X' F' φ' hM t p w nIc nIT
      Cpt : _
      Cpt = Gl.Sp.AtD.AtL.Cpt k n hn' X' F' φ' hM t p w nIc nIT
      Inv₂ : _
      Inv₂ = Gl.Sp.AtD.AtL.Inv₂ k n hn' X' F' φ' hM t p w nIc nIT
      Inv₂-rel : _
      Inv₂-rel = Gl.Sp.AtD.AtL.Inv₂-rel k n hn' X' F' φ' hM t p w nIc nIT
      Inv₂-zero : _
      Inv₂-zero = Gl.Sp.AtD.AtL.Inv₂-zero k n hn' X' F' φ' hM t p w nIc nIT
      InvStep₂ : _
      InvStep₂ = Gl.Sp.AtD.AtL.InvStep₂ k n hn' X' F' φ' hM t p w nIc nIT

      -- The tied (R1) of the two cones, at given last levels.
      ρOf : ((π : A.Sm.AtTop.T⊤.Pc t p k (A.Sm.B⊤.pr k A.Sm.g⊤)) → isContr (A.Sm.AtTop.T⊤.Rest t p k A.Sm.g⊤ π))
          → A.Sm.AtTop.R1c t p
      ρOf cs = XC-r1 k (A.Sm.B⊤.pr k A.Sm.g⊤) A.Sm.gs , cs

      ρbOf : ((π : A.Bg.AtTop.T⊤.Pc t' p' (suc k) (A.Bg.B⊤.pr (suc k) A.Bg.g⊤)) → isContr (A.Bg.AtTop.T⊤.Rest t' p' (suc k) A.Bg.g⊤ π))
           → A.Bg.AtTop.R1c t' p'
      ρbOf cb = XT-r1 (suc k) (A.Bg.B⊤.pr (suc k) A.Bg.g⊤) A.Bg.gs , cb

      module AtB (cs : (π : A.Sm.AtTop.T⊤.Pc t p k (A.Sm.B⊤.pr k A.Sm.g⊤)) → isContr (A.Sm.AtTop.T⊤.Rest t p k A.Sm.g⊤ π))
                 (cb : (π : A.Bg.AtTop.T⊤.Pc t' p' (suc k) (A.Bg.B⊤.pr (suc k) A.Bg.g⊤)) → isContr (A.Bg.AtTop.T⊤.Rest t' p' (suc k) A.Bg.g⊤ π))
                 (λb : A.Bg.TS.Pc (suc k) A.Bg.gs) where

        -- The small lower cells: λb's image under r1big.
        λs : A.Sm.TS.Pc k A.Sm.gs
        λs = Lpt k (A.Bg.BS.pr k A.Bg.gs) A.Sm.gs (fst λb)

        module P = A.AtTP t p (ρOf cs) λs
        module W = P.AtW w (ρbOf cb) λb

        bOf : (i : ℕᵉ) (g : A.Bg.B⊤.G (suc i)) (gU : A.Bg.BS.G i) (λU : A.Bg.TS.Pc i gU) → W.Big.G i
        bOf i g gU λU = g , gU , XT-r1 i (A.Bg.B⊤.pr i g) gU , λU

        sOf : (i : ℕᵉ) (gC : A.Sm.B⊤.G (suc i)) (gL : A.Sm.BS.G i) (gU : A.Bg.BS.G i) (λU : A.Bg.TS.Pc i gU) → P.Sml.G i
        sOf i gC gL gU λU = gC , gL , XC-r1 i (A.Sm.B⊤.pr i gC) gL , Lpt i gU gL λU

        mutual
          hx : (i : ℕᵉ) (g : A.Bg.B⊤.G (suc i)) (gU : A.Bg.BS.G i) (λU : A.Bg.TS.Pc i gU) (gC : A.Sm.B⊤.G (suc i)) (gL : A.Sm.BS.G i)
             → W.ET.TX.R1 i (bOf i g gU λU) (sOf i gC gL gU λU)
          hx zero    g gU λU gC gL = tt
          hx (suc i) g gU λU gC gL =
              hx i (A.Bg.B⊤.pr (suc i) g) (A.Bg.BS.pr i gU) (fst λU) (A.Sm.B⊤.pr (suc i) gC) (A.Sm.BS.pr i gL)
            , rlAt i (A.Bg.B⊤.pr (suc i) g) (A.Bg.BS.pr i gU) (fst λU) (A.Sm.B⊤.pr (suc i) gC) (A.Sm.BS.pr i gL)

          -- The c-point's top parts (Tail's forward map).
          σOf : (i : ℕᵉ) (g : A.Bg.B⊤.G (suc i)) (gU : A.Bg.BS.G i) (λU : A.Bg.TS.Pc i gU) (gC : A.Sm.B⊤.G (suc i)) (gL : A.Sm.BS.G i)
                (π : W.Big.P i (bOf i g gU λU)) → P.Sml.P i (sOf i gC gL gU λU)
          σOf i g gU λU gC gL π =
            fst (fst (W.ET.TX.E i (bOf i g gU λU) (sOf i gC gL gU λU) (hx i g gU λU gC gL)) π)

          rlAt : (i : ℕᵉ) (g : A.Bg.B⊤.G (suc i)) (gU : A.Bg.BS.G i) (λU : A.Bg.TS.Pc i gU) (gC : A.Sm.B⊤.G (suc i)) (gL : A.Sm.BS.G i)
               → W.ET.TX.RL i (bOf i g gU λU) (sOf i gC gL gU λU) (hx i g gU λU gC gL)
          rlAt i g gU λU gC gL π =
            JE-R1lev₂ i g gC (Tpt i (A.Bg.B⊤.pr i g) gU λU π) (Cpt i (A.Sm.B⊤.pr i gC) gU gL λU (σOf i g gU λU gC gL π))
              ( fst (XT-invN i (A.Bg.B⊤.pr i g) gU (Tpt i (A.Bg.B⊤.pr i g) gU λU π))
              , fst (XC-invN i (A.Sm.B⊤.pr i gC) gL (Cpt i (A.Sm.B⊤.pr i gC) gU gL λU (σOf i g gU λU gC gL π)))
              , Inv₂-rel i (A.Bg.B⊤.pr i g) gU (A.Sm.B⊤.pr i gC) gL λU π (σOf i g gU λU gC gL π) (inv2 i g gU λU gC gL π))

          inv2 : (i : ℕᵉ) (g : A.Bg.B⊤.G (suc i)) (gU : A.Bg.BS.G i) (λU : A.Bg.TS.Pc i gU) (gC : A.Sm.B⊤.G (suc i)) (gL : A.Sm.BS.G i)
                 (π : W.Big.P i (bOf i g gU λU))
               → Inv₂ i (A.Bg.B⊤.pr i g) gU (A.Sm.B⊤.pr i gC) gL λU π (σOf i g gU λU gC gL π)
          inv2 zero    g gU λU gC gL π = Inv₂-zero (A.Bg.B⊤.pr zero g) gU (A.Sm.B⊤.pr zero gC) gL λU π (σOf zero g gU λU gC gL π)
          inv2 (suc i) g gU λU gC gL π =
            InvStep₂ i (A.Bg.B⊤.pr (suc i) g) gU (A.Sm.B⊤.pr (suc i) gC) gL λU π (σOf (suc i) g gU λU gC gL π)
              (inv2 i (A.Bg.B⊤.pr (suc i) g) (A.Bg.BS.pr i gU) (fst λU) (A.Sm.B⊤.pr (suc i) gC) (A.Sm.BS.pr i gL) (fst π))
              refl

        -- Assembly.ConeSplit's hX and rX at this label (Hyps1's HXT, RXT).
        opaque
          unfolding W.Big.top P.Sml.top

          HX : W.ET.TX.R1 k (W.Big.pr k W.Big.top) P.Sml.top
          HX = hx k (A.Bg.B⊤.pr (suc k) A.Bg.g⊤) (A.Bg.BS.pr k A.Bg.gs) (fst λb) A.Sm.g⊤ A.Sm.gs

          RX : W.ET.TX.RL k (W.Big.pr k W.Big.top) P.Sml.top HX
          RX = rlAt k (A.Bg.B⊤.pr (suc k) A.Bg.g⊤) (A.Bg.BS.pr k A.Bg.gs) (fst λb) A.Sm.g⊤ A.Sm.gs
