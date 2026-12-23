{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- At every level, the words of the model at a face that start at the top
-- object and whose second object is not the face form the small cone.
--
-- This is (R1) for the second peel of the ⊤⊤-model, the towers Stp and StT
-- of Assembly.FaceRelation.  The (R1) towers of the label cone and of the
-- small cone are not arbitrary here, but the ones built in RestParts.Main:
--
-- rz is (XU.T.r1 k …, cz) and ρs is (XC.T.r1 k …, cs), with cz, cs the last
-- levels' contractible rest parts; the first peel's (R1) is
-- RestParts.FaceInstance.r1T; and the small cells λs are arbitrary:
--
--   qOf       Assembly.FaceRelation's Q' at level i with every (R1) the
--             towers' own: projections of the top's (qT') on the nose;
--   stp, rlAt, inv2
--             the tower Stp, its levels (Squares.RestLevel.R1lev₂ at the
--             invariant), and the invariant (SecondPeel.LabelConeGlue.Inv₂)
--             at every level and every point the tower reads, by InvStep₂;
--             the new top part x is Tail's forward map's, with hx = refl;
--   WG        StT at the first peel's r1T:
--             Assembly.LayeredRelationInstance.WGT's value at one label (t,
--             p, θ, tz, pz, q).
--
-- Inside an opaque block unfolding Assembly.FaceRelation's families (Pm, pt,
-- …, splm) and Sml.top, as Assembly.LayeredRelationInstance's.
------------------------------------------------------------------------

module Cayley.Comparison.Naturality.SecondPeel.LabelConeTower where

open import Cayley.Foundations.Prelude
open import Cayley.Instances.SemiSimplicialTypes using (_<_ ; fzero ; Δ₊)
open import Cayley.Comparison.CayleySide.TruncatedData using (Ob)
open import Cayley.Correctness.Translation.Words using (ℕᵉ ; zero ; suc)
import Cayley.Comparison.CayleySide.TruncatedTypes as SL
import Cayley.Recursion.Step as RCo
import Cayley.Comparison.Assembly.ConePeeling as ConePeeling
import Cayley.Comparison.Assembly.FaceModels as FaceModels
import Cayley.Comparison.Assembly.ConeGraphs as ConeGraphs
import Cayley.Comparison.Assembly.FaceRelation as KTh
import Cayley.Comparison.Naturality.RestParts.FaceInstance as HTI
import Cayley.Comparison.Naturality.SecondPeel.LabelConeGlue as Gl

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
    module G1 = ConeGraphs M (suc M)

    module AtTh (t : A.Sm.Ftop) (p : A.Sm.φtop t) (θ : Δ₊ (suc M) n) (tz : A.Tp.Ftop) (pz : A.Tp.φtop tz)
                (q : FaceModels.AtTheta.Qθ k n θ A.X A.F A.φ t tz)
                (nIc : (a : Ob (suc M)) → GN.Gr a fzero → ⊥) (nIU : (a : Ob (suc M)) → G1.Gr a fzero → ⊥) where

      -- SecondPeel.LabelConeGlue's names at this point (references, not copies).
      XC-r1 : _
      XC-r1 = Gl.Sp.AtD.AtTh.XC.T.r1 k n hn' X' F' φ' hM t p θ tz pz q nIc nIU
      XU-r1 : _
      XU-r1 = Gl.Sp.AtD.AtTh.XU.T.r1 k n hn' X' F' φ' hM t p θ tz pz q nIc nIU
      RE-r1 : _
      RE-r1 = Gl.Sp.AtD.AtTh.RE.TE.r1 k n hn' X' F' φ' hM t p θ tz pz q nIc nIU
      RE-invN : _
      RE-invN = Gl.Sp.AtD.AtTh.RE.TE.invN k n hn' X' F' φ' hM t p θ tz pz q nIc nIU
      XC-invN : _
      XC-invN = Gl.Sp.AtD.AtTh.XC.T.invN k n hn' X' F' φ' hM t p θ tz pz q nIc nIU
      JE-R1lev₂ : _
      JE-R1lev₂ = Gl.Sp.AtD.AtTh.JE.R1lev₂ k n hn' X' F' φ' hM t p θ tz pz q nIc nIU
      Tpt : _
      Tpt = Gl.Sp.AtD.AtTh.Tpt k n hn' X' F' φ' hM t p θ tz pz q nIc nIU
      Cpt : _
      Cpt = Gl.Sp.AtD.AtTh.Cpt k n hn' X' F' φ' hM t p θ tz pz q nIc nIU
      Inv₂ : _
      Inv₂ = Gl.Sp.AtD.AtTh.Inv₂ k n hn' X' F' φ' hM t p θ tz pz q nIc nIU
      InvStep₂ : _
      InvStep₂ = Gl.Sp.AtD.AtTh.InvStep₂ k n hn' X' F' φ' hM t p θ tz pz q nIc nIU
      Inv₂-rel : _
      Inv₂-rel = Gl.Sp.AtD.AtTh.Inv₂-rel k n hn' X' F' φ' hM t p θ tz pz q nIc nIU
      Inv₂-zero : _
      Inv₂-zero = Gl.Sp.AtD.AtTh.Inv₂-zero k n hn' X' F' φ' hM t p θ tz pz q nIc nIU

      -- The tied (R1) of the two cones, at given last levels.
      ρOf : ((π : A.Sm.AtTop.T⊤.Pc t p k (A.Sm.B⊤.pr k A.Sm.g⊤)) → isContr (A.Sm.AtTop.T⊤.Rest t p k A.Sm.g⊤ π))
          → A.Sm.AtTop.R1c t p
      ρOf cs = XC-r1 k (A.Sm.B⊤.pr k A.Sm.g⊤) A.Sm.gs , cs

      rOf : ((π : A.Tp.AtTop.T⊤.Pc tz pz k (A.Tp.B⊤.pr k A.Tp.g⊤)) → isContr (A.Tp.AtTop.T⊤.Rest tz pz k A.Tp.g⊤ π))
          → A.Tp.AtTop.R1c tz pz
      rOf cz = XU-r1 k (A.Tp.B⊤.pr k A.Tp.g⊤) A.Tp.gs , cz

      module AtL (cs : (π : A.Sm.AtTop.T⊤.Pc t p k (A.Sm.B⊤.pr k A.Sm.g⊤)) → isContr (A.Sm.AtTop.T⊤.Rest t p k A.Sm.g⊤ π))
                 (cz : (π : A.Tp.AtTop.T⊤.Pc tz pz k (A.Tp.B⊤.pr k A.Tp.g⊤)) → isContr (A.Tp.AtTop.T⊤.Rest tz pz k A.Tp.g⊤ π))
                 (λs : A.Sm.TS.Pc k A.Sm.gs) where

        module G = KTh.AtD.AtC.ThG k n hn' X' F' φ' hM t p (ρOf cs) λs θ tz pz q (rOf cz)
        module P = KTh.AtD.AtC.P k n hn' X' F' φ' hM t p (ρOf cs) λs

        -- The first peel's (R1) at the top (RestParts.FaceInstance.r1T).
        hT : G.R1T
        hT = HTI.Sp.AtD.AtTh.r1T k n hn' X' F' φ' hM t p θ tz pz q

        -- Assembly.FaceRelation's Q' at level i, with the towers' own (R1).
        qOf : (i : ℕᵉ) (g : G.V.BTT.G (suc i)) (gU : A.Tp.B⊤.G i) (gC : A.Sm.B⊤.G (suc i)) (gL : A.Tp.BS.G i)
              (λ' : A.Tp.TS.Pc i gL) → G.Q' i
        qOf i g gU gC gL λ' =
          (g , gU , RE-r1 i (G.V.BTT.pr i g) gU , gC , gL , XC-r1 i (A.Sm.B⊤.pr i gC) gL , λ') , gL , XU-r1 i gU gL , λ'

        opaque
          unfolding G.Pm G.pt G.Am G.stm G.zm G.Topm G.Restm G.splm P.Sml.top

          -- Type signatures in an opaque block do not see its unfolding:
          -- the first peel's top parts, as Inv₂ spells them, through an
          -- identity.
          pmTo : (i : ℕᵉ) (g : G.V.BTT.G (suc i)) (gU : A.Tp.B⊤.G i) (gC : A.Sm.B⊤.G (suc i)) (gL : A.Tp.BS.G i)
                 (λ' : A.Tp.TS.Pc i gL) (τ : G.Tu i (qOf i g gU gC gL λ'))
               → G.Pm i (G.bs i (fst (qOf i g gU gC gL λ')) (G.uOf i (qOf i g gU gC gL λ') τ))
               → Gl.Sp.AtD.AtTh.RE.CP.Tops k n hn' X' F' φ' hM t p θ tz pz q nIc nIU i (G.V.BTT.pr i g) gU
                   (RE-r1 i (G.V.BTT.pr i g) gU) (Gl.Sp.AtD.AtTh.Upt k n hn' X' F' φ' hM t p θ tz pz q nIc nIU i gU gL λ' τ)
          pmTo i g gU gC gL λ' τ π = π

          mutual
            stp : (i : ℕᵉ) (g : G.V.BTT.G (suc i)) (gU : A.Tp.B⊤.G i) (gC : A.Sm.B⊤.G (suc i)) (gL : A.Tp.BS.G i)
                  (λ' : A.Tp.TS.Pc i gL) → G.Stp i (qOf i g gU gC gL λ')
            stp zero    g gU gC gL λ' = tt
            stp (suc i) g gU gC gL λ' =
                stp i (G.V.BTT.pr (suc i) g) (A.Tp.B⊤.pr i gU) (A.Sm.B⊤.pr (suc i) gC) (A.Tp.BS.pr i gL) (fst λ')
              , rlAt i (G.V.BTT.pr (suc i) g) (A.Tp.B⊤.pr i gU) (A.Sm.B⊤.pr (suc i) gC) (A.Tp.BS.pr i gL) (fst λ')

            -- The c-point's top parts at level i (Tail's forward map).
            σOf : (i : ℕᵉ) (g : G.V.BTT.G (suc i)) (gU : A.Tp.B⊤.G i) (gC : A.Sm.B⊤.G (suc i)) (gL : A.Tp.BS.G i)
                  (λ' : A.Tp.TS.Pc i gL) (τ : G.Tu i (qOf i g gU gC gL λ'))
                  (π : G.Pm i (G.bs i (fst (qOf i g gU gC gL λ')) (G.uOf i (qOf i g gU gC gL λ') τ)))
                → P.Sml.P i (G.gcQ i (fst (qOf i g gU gC gL λ')))
            σOf i g gU gC gL λ' τ π =
              fst (fst (G.T.E i (G.bs i (fst (qOf i g gU gC gL λ')) (G.uOf i (qOf i g gU gC gL λ') τ)) (G.gcQ i (fst (qOf i g gU gC gL λ')))
                              (G.rl i (qOf i g gU gC gL λ') (stp i g gU gC gL λ') τ)) π)

            rlAt : (i : ℕᵉ) (g : G.V.BTT.G (suc i)) (gU : A.Tp.B⊤.G i) (gC : A.Sm.B⊤.G (suc i)) (gL : A.Tp.BS.G i)
                   (λ' : A.Tp.TS.Pc i gL) (τ : G.Tu i (qOf i g gU gC gL λ'))
                 → G.T.RL i (G.bs i (fst (qOf i g gU gC gL λ')) (G.uOf i (qOf i g gU gC gL λ') τ)) (G.gcQ i (fst (qOf i g gU gC gL λ')))
                          (G.rl i (qOf i g gU gC gL λ') (stp i g gU gC gL λ') τ)
            rlAt i g gU gC gL λ' τ π =
              JE-R1lev₂ i g gC (Tpt i (G.V.BTT.pr i g) gU gL λ' τ π) (Cpt i (A.Sm.B⊤.pr i gC) gL λ' (σOf i g gU gC gL λ' τ π))
                ( fst (RE-invN i (G.V.BTT.pr i g) gU (Tpt i (G.V.BTT.pr i g) gU gL λ' τ π))
                , fst (XC-invN i (A.Sm.B⊤.pr i gC) gL (Cpt i (A.Sm.B⊤.pr i gC) gL λ' (σOf i g gU gC gL λ' τ π)))
                , Inv₂-rel i (G.V.BTT.pr i g) gU (A.Sm.B⊤.pr i gC) gL λ' τ (pmTo i g gU gC gL λ' τ π) (σOf i g gU gC gL λ' τ π)
                           (inv2 i g gU gC gL λ' τ π))

            inv2 : (i : ℕᵉ) (g : G.V.BTT.G (suc i)) (gU : A.Tp.B⊤.G i) (gC : A.Sm.B⊤.G (suc i)) (gL : A.Tp.BS.G i)
                   (λ' : A.Tp.TS.Pc i gL) (τ : G.Tu i (qOf i g gU gC gL λ'))
                   (π : G.Pm i (G.bs i (fst (qOf i g gU gC gL λ')) (G.uOf i (qOf i g gU gC gL λ') τ)))
                 → Inv₂ i (G.V.BTT.pr i g) gU (A.Sm.B⊤.pr i gC) gL λ' τ (pmTo i g gU gC gL λ' τ π) (σOf i g gU gC gL λ' τ π)
            inv2 zero    g gU gC gL λ' τ π =
              Inv₂-zero (G.V.BTT.pr zero g) gU (A.Sm.B⊤.pr zero gC) gL λ' τ (pmTo zero g gU gC gL λ' τ π) (σOf zero g gU gC gL λ' τ π)
            inv2 (suc i) g gU gC gL λ' τ π =
              InvStep₂ i (G.V.BTT.pr (suc i) g) gU (A.Sm.B⊤.pr (suc i) gC) gL λ' τ (pmTo (suc i) g gU gC gL λ' τ π)
                (σOf (suc i) g gU gC gL λ' τ π)
                (inv2 i (G.V.BTT.pr (suc i) g) (A.Tp.B⊤.pr i gU) (A.Sm.B⊤.pr (suc i) gC) (A.Tp.BS.pr i gL) (fst λ') (fst τ) (fst π))
                refl

          -- Assembly.LayeredRelationInstance's WGT at this label.
          WG : G.StT hT
          WG = stp k (G.V.BTT.pr (suc k) G.V.gTT) (A.Tp.B⊤.pr k A.Tp.g⊤) A.Sm.g⊤ A.Sm.gs λs
             , rlAt k (G.V.BTT.pr (suc k) G.V.gTT) (A.Tp.B⊤.pr k A.Tp.g⊤) A.Sm.g⊤ A.Sm.gs λs
