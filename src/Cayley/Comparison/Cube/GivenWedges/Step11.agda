{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- Chain 1's given face (L, c, T), at the tower's points and in the tower's
-- own names, steps from each level to the one below.
--
-- This is Step10 applied at the tower.  Its second edge c → T and its
-- L-edge step as the tower's own edges do.
--
-- Two spellings are kept fixed, because comparing them at a successor level
-- is very slow under the transparent relocation Tower.Step19.relC:
--   (1)  every name of Assembly.ConePeeling.AtData is Tower.Step19's copy
--        (W.Sp.AtD.A …), the one that its own terms (eCWᵒ, eCW-step) use;
--   (2)  the relocated edges are named once at a variable level (RELC,
--        RELW) and only applied at suc i, since an edge elaborated at a
--        successor level gets eta-expanded implicit points.
--
--   RELC, RELW  the relocated (L, c) and c → T edges at level j (RELW
--               is Tower.Step19.eCWᵒ under relCᵒ's unfolding);
--   Bt          the given triangle at the cube's c-partner, over RELC, RELW
--               and R-LT;
--   LcStep      RELC's level step (GivenWedges.Step10's step at the tower);
--   CWStep      RELW's: Tower.Step19.eCW-step, restated;
--   LTStep      R-LT's: SecondPeel.LabelConeGlue.stepLT, restated;
--   BtStep      Bt's level step over LcStep, CWStep and LTStep, in this
--               spelling on both sides (opaque statement BtStepT):
--               GivenWedges.Step10.TriStep at the tower's points.
------------------------------------------------------------------------

module Cayley.Comparison.Cube.GivenWedges.Step11 where

open import Cayley.Foundations.Prelude
open import Cayley.Instances.SemiSimplicialTypes using (_<_ ; fzero ; Δ₊)
open import Cayley.Comparison.CayleySide.TruncatedData using (Ob)
open import Cayley.Correctness.Translation.Words using (ℕᵉ ; suc)
open import Cayley.Correctness.Translation.Levels using (Γₖ)
import Cayley.Comparison.CayleySide.TruncatedTypes as SL
import Cayley.Recursion.Step as RCo
import Cayley.Comparison.Assembly.ConePeeling as ConePeeling
import Cayley.Comparison.Assembly.FaceModels as FaceModels
import Cayley.Comparison.Assembly.ConeGraphs as ConeGraphs
import Cayley.Comparison.Naturality.SecondPeel.LabelConeGlue as Gl
import Cayley.Comparison.Naturality.SecondPeel.LabelConeTower as Tw
import Cayley.Comparison.Cube.Tower.Step19 as W
import Cayley.Comparison.Cube.Tower.Step17 as RCG
import Cayley.Comparison.Cube.GivenWedges.Step01 as KK4
open KK4 using (tr3)
import Cayley.Comparison.Cube.GivenWedges.Step10 as KK5

module Sp (k : ℕᵉ) where

  open ConePeeling k using (M)

  module AtD (n : ℕ) (hn' : suc M < n) (X' : Ob (suc M) → Set)
    (F' : (a b : Ob (suc M)) → SL.Δ≤ (suc M) a b → RCo.Fam (Ob (suc M)) (λ a _ → X' a) a b)
    (φ' : (a b c : Ob (suc M)) (g : SL.Δ≤ (suc M) b c) (f : SL.Δ≤ (suc M) a b)
        → F' a c (SL.Δ≤-comp (suc M) a b c g f)
        ≡ RCo.famcomp (Ob (suc M)) (λ a _ → X' a) a b c (F' b c g) (F' a b f))
    (hM : M < suc M) where

    module AtTh (t : (W.Sp.AtD.A.Sm.Ftop k n hn' X' F' φ' hM)) (p : (W.Sp.AtD.A.Sm.φtop k n hn' X' F' φ' hM) t) (θ : Δ₊ (suc M) n) (tz : (W.Sp.AtD.A.Tp.Ftop k n hn' X' F' φ' hM)) (pz : (W.Sp.AtD.A.Tp.φtop k n hn' X' F' φ' hM) tz)
                (q : FaceModels.AtTheta.Qθ k n θ (W.Sp.AtD.A.X k n hn' X' F' φ' hM) (W.Sp.AtD.A.F k n hn' X' F' φ' hM) (W.Sp.AtD.A.φ k n hn' X' F' φ' hM) t tz)
                (nIc : (a : Ob (suc M)) → ConeGraphs.Gr M n a fzero → ⊥) (nIU : (a : Ob (suc M)) → ConeGraphs.Gr M (suc M) a fzero → ⊥) where

      module AtL (cs : (π : (W.Sp.AtD.A.Sm.AtTop.T⊤.Pc k n hn' X' F' φ' hM) t p k ((W.Sp.AtD.A.Sm.B⊤.pr k n hn' X' F' φ' hM) k (W.Sp.AtD.A.Sm.g⊤ k n hn' X' F' φ' hM))) → isContr ((W.Sp.AtD.A.Sm.AtTop.T⊤.Rest k n hn' X' F' φ' hM) t p k (W.Sp.AtD.A.Sm.g⊤ k n hn' X' F' φ' hM) π))
                 (cz : (π : (W.Sp.AtD.A.Tp.AtTop.T⊤.Pc k n hn' X' F' φ' hM) tz pz k ((W.Sp.AtD.A.Tp.B⊤.pr k n hn' X' F' φ' hM) k (W.Sp.AtD.A.Tp.g⊤ k n hn' X' F' φ' hM))) → isContr ((W.Sp.AtD.A.Tp.AtTop.T⊤.Rest k n hn' X' F' φ' hM) tz pz k (W.Sp.AtD.A.Tp.g⊤ k n hn' X' F' φ' hM) π))
                 (λs : (W.Sp.AtD.A.Sm.TS.Pc k n hn' X' F' φ' hM) k (W.Sp.AtD.A.Sm.gs k n hn' X' F' φ' hM)) where

        -- The relocated (L, c) and c → T edges, named once at a variable
        -- level (elaborated at suc i, their implicit points would be
        -- eta-expanded).
        RELC : (j : ℕᵉ) (g : (Tw.Sp.AtD.AtTh.AtL.G.V.BTT.G k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc j)) (gU : (W.Sp.AtD.A.Tp.B⊤.G k n hn' X' F' φ' hM) j) (gC : (W.Sp.AtD.A.Sm.B⊤.G k n hn' X' F' φ' hM) (suc j)) (gL : (W.Sp.AtD.A.Tp.BS.G k n hn' X' F' φ' hM) j) (λ' : (W.Sp.AtD.A.Tp.TS.Pc k n hn' X' F' φ' hM) j gL) (τ : (Tw.Sp.AtD.AtTh.AtL.G.Tu k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) j ((Tw.Sp.AtD.AtTh.AtL.qOf k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) j g gU gC gL λ')) (μ : (W.Sp.AtD.AtTh.AtL.TopsW k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) j g gU gC gL λ' τ) → _
        RELC j g gU gC gL λ' τ μ = ((W.Sp.AtD.AtTh.relC k n hn' X' F' φ' hM t p θ tz pz q nIc nIU) j ((W.Sp.AtD.A.Sm.B⊤.pr k n hn' X' F' φ' hM) j gC) (λ γ → (Gl.Sp.AtD.AtTh.XC.T.R.N.⟦_⟧Cᴺ k n hn' X' F' φ' hM t p θ tz pz q nIc nIU) (Γₖ j) (fst ((Gl.Sp.AtD.AtTh.XC.TR.can k n hn' X' F' φ' hM t p θ tz pz q nIc nIU) j gL λ')) γ) (ap ((Gl.Sp.AtD.AtTh.Cpt k n hn' X' F' φ' hM t p θ tz pz q nIc nIU) j ((W.Sp.AtD.A.Sm.B⊤.pr k n hn' X' F' φ' hM) j gC) gL λ') ((W.Sp.AtD.AtTh.AtL.εσ k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) j g gU gC gL λ' τ μ)) ((W.Sp.AtD.AtTh.AtL.xW k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) j g gU gC gL λ' τ μ) ((Gl.Sp.AtD.AtTh.R-Lc k n hn' X' F' φ' hM t p θ tz pz q nIc nIU) j ((W.Sp.AtD.A.Sm.B⊤.pr k n hn' X' F' φ' hM) j gC) gL λ' ((Tw.Sp.AtD.AtTh.AtL.σOf k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) j g gU gC gL λ' τ ((W.Sp.AtD.AtTh.AtL.πW k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) j g gU gC gL λ' τ μ))))

        RELW : (j : ℕᵉ) (g : (Tw.Sp.AtD.AtTh.AtL.G.V.BTT.G k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc j)) (gU : (W.Sp.AtD.A.Tp.B⊤.G k n hn' X' F' φ' hM) j) (gC : (W.Sp.AtD.A.Sm.B⊤.G k n hn' X' F' φ' hM) (suc j)) (gL : (W.Sp.AtD.A.Tp.BS.G k n hn' X' F' φ' hM) j) (λ' : (W.Sp.AtD.A.Tp.TS.Pc k n hn' X' F' φ' hM) j gL) (τ : (Tw.Sp.AtD.AtTh.AtL.G.Tu k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) j ((Tw.Sp.AtD.AtTh.AtL.qOf k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) j g gU gC gL λ')) (μ : (W.Sp.AtD.AtTh.AtL.TopsW k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) j g gU gC gL λ' τ) → _
        RELW j g gU gC gL λ' τ μ = ((W.Sp.AtD.AtTh.relC k n hn' X' F' φ' hM t p θ tz pz q nIc nIU) j ((W.Sp.AtD.A.Sm.B⊤.pr k n hn' X' F' φ' hM) j gC) (λ γ → (Gl.Sp.AtD.AtTh.JE.R.N.⟦_⟧Cᴺ k n hn' X' F' φ' hM t p θ tz pz q nIc nIU) (Γₖ j) γ ((W.Sp.AtD.AtTh.AtL.TpW k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) j g gU gC gL λ' τ μ)) (ap ((Gl.Sp.AtD.AtTh.Cpt k n hn' X' F' φ' hM t p θ tz pz q nIc nIU) j ((W.Sp.AtD.A.Sm.B⊤.pr k n hn' X' F' φ' hM) j gC) gL λ') ((W.Sp.AtD.AtTh.AtL.εσ k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) j g gU gC gL λ' τ μ)) ((W.Sp.AtD.AtTh.AtL.xW k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) j g gU gC gL λ' τ μ) ((W.Sp.AtD.AtTh.AtL.rW k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) j g gU gC gL λ' τ μ))

        -- B at the cube's c-partner, over the relocated edges.
        Bt : (j : ℕᵉ) (g : (Tw.Sp.AtD.AtTh.AtL.G.V.BTT.G k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc j)) (gU : (W.Sp.AtD.A.Tp.B⊤.G k n hn' X' F' φ' hM) j) (gC : (W.Sp.AtD.A.Sm.B⊤.G k n hn' X' F' φ' hM) (suc j)) (gL : (W.Sp.AtD.A.Tp.BS.G k n hn' X' F' φ' hM) j) (λ' : (W.Sp.AtD.A.Tp.TS.Pc k n hn' X' F' φ' hM) j gL) (τ : (Tw.Sp.AtD.AtTh.AtL.G.Tu k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) j ((Tw.Sp.AtD.AtTh.AtL.qOf k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) j g gU gC gL λ')) (μ : (W.Sp.AtD.AtTh.AtL.TopsW k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) j g gU gC gL λ' τ)
           → (Gl.Sp.AtD.AtTh.TriB k n hn' X' F' φ' hM t p θ tz pz q nIc nIU) j (fst ((Gl.Sp.AtD.AtTh.XC.TR.can k n hn' X' F' φ' hM t p θ tz pz q nIc nIU) j gL λ')) (fst ((Gl.Sp.AtD.AtTh.XC.canB k n hn' X' F' φ' hM t p θ tz pz q nIc nIU) j ((W.Sp.AtD.A.Sm.B⊤.pr k n hn' X' F' φ' hM) j gC) ((Gl.Sp.AtD.AtTh.Cpt k n hn' X' F' φ' hM t p θ tz pz q nIc nIU) j ((W.Sp.AtD.A.Sm.B⊤.pr k n hn' X' F' φ' hM) j gC) gL λ' (fst μ)))) ((W.Sp.AtD.AtTh.AtL.TpW k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) j g gU gC gL λ' τ μ) (RELC j g gU gC gL λ' τ μ) (RELW j g gU gC gL λ' τ μ) ((Gl.Sp.AtD.AtTh.R-LT k n hn' X' F' φ' hM t p θ tz pz q nIc nIU) j ((Tw.Sp.AtD.AtTh.AtL.G.V.BTT.pr k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) j g) gU gL λ' τ ((Tw.Sp.AtD.AtTh.AtL.pmTo k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) j g gU gC gL λ' τ ((W.Sp.AtD.AtTh.AtL.πW k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) j g gU gC gL λ' τ μ)))
        Bt j g gU gC gL λ' τ μ = KK4.trT (λ z → (Gl.Sp.AtD.AtTh.XC.T.R.N.⟦_⟧Cᴺ k n hn' X' F' φ' hM t p θ tz pz q nIc nIU) (Γₖ j) (fst ((Gl.Sp.AtD.AtTh.XC.TR.can k n hn' X' F' φ' hM t p θ tz pz q nIc nIU) j gL λ')) (fst (snd z))) (λ z → (Gl.Sp.AtD.AtTh.JE.R.N.⟦_⟧Cᴺ k n hn' X' F' φ' hM t p θ tz pz q nIc nIU) (Γₖ j) (fst (snd z)) ((W.Sp.AtD.AtTh.AtL.TpW k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) j g gU gC gL λ' τ μ)) (λ z r₁ r₂ r₃ → (Gl.Sp.AtD.AtTh.TriB k n hn' X' F' φ' hM t p θ tz pz q nIc nIU) j (fst ((Gl.Sp.AtD.AtTh.XC.TR.can k n hn' X' F' φ' hM t p θ tz pz q nIc nIU) j gL λ')) (fst (snd z)) ((W.Sp.AtD.AtTh.AtL.TpW k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) j g gU gC gL λ' τ μ) r₁ r₂ r₃) ((W.Sp.AtD.AtTh.relocC k n hn' X' F' φ' hM t p θ tz pz q nIc nIU) j ((W.Sp.AtD.A.Sm.B⊤.pr k n hn' X' F' φ' hM) j gC) (ap ((Gl.Sp.AtD.AtTh.Cpt k n hn' X' F' φ' hM t p θ tz pz q nIc nIU) j ((W.Sp.AtD.A.Sm.B⊤.pr k n hn' X' F' φ' hM) j gC) gL λ') ((W.Sp.AtD.AtTh.AtL.εσ k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) j g gU gC gL λ' τ μ)) ((W.Sp.AtD.AtTh.AtL.xW k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) j g gU gC gL λ' τ μ)) ((Gl.Sp.AtD.AtTh.Inv₂-tri k n hn' X' F' φ' hM t p θ tz pz q nIc nIU) j ((Tw.Sp.AtD.AtTh.AtL.G.V.BTT.pr k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) j g) gU ((W.Sp.AtD.A.Sm.B⊤.pr k n hn' X' F' φ' hM) j gC) gL λ' τ ((Tw.Sp.AtD.AtTh.AtL.pmTo k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) j g gU gC gL λ' τ ((W.Sp.AtD.AtTh.AtL.πW k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) j g gU gC gL λ' τ μ)) ((Tw.Sp.AtD.AtTh.AtL.σOf k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) j g gU gC gL λ' τ ((W.Sp.AtD.AtTh.AtL.πW k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) j g gU gC gL λ' τ μ)) ((Tw.Sp.AtD.AtTh.AtL.inv2 k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) j g gU gC gL λ' τ ((W.Sp.AtD.AtTh.AtL.πW k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) j g gU gC gL λ' τ μ)))

        opaque
          unfolding Tw.Sp.AtD.AtTh.AtL.σOf Tw.Sp.AtD.AtTh.AtL.inv2 Tw.Sp.AtD.AtTh.AtL.pmTo Tw.Sp.AtD.AtTh.AtL.stp
                    RCG.Sp.AtD.AtTh.AtL.CohG W.Sp.AtD.AtTh.AtL.εσ
                    Gl.Sp.AtD.AtTh.Inv₂-rel

          -- The relocated (L, c) edge's level step.
          LcStepT : (i : ℕᵉ) (g : (Tw.Sp.AtD.AtTh.AtL.G.V.BTT.G k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc (suc i))) (gU : (W.Sp.AtD.A.Tp.B⊤.G k n hn' X' F' φ' hM) (suc i)) (gC : (W.Sp.AtD.A.Sm.B⊤.G k n hn' X' F' φ' hM) (suc (suc i))) (gL : (W.Sp.AtD.A.Tp.BS.G k n hn' X' F' φ' hM) (suc i)) (λ' : (W.Sp.AtD.A.Tp.TS.Pc k n hn' X' F' φ' hM) (suc i) gL) (τ : (Tw.Sp.AtD.AtTh.AtL.G.Tu k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc i) ((Tw.Sp.AtD.AtTh.AtL.qOf k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc i) g gU gC gL λ')) (μ : (W.Sp.AtD.AtTh.AtL.TopsW k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc i) g gU gC gL λ' τ) → Set
          LcStepT i g gU gC gL λ' τ μ = fst (RELC (suc i) g gU gC gL λ' τ μ) ≡ (RELC i ((Tw.Sp.AtD.AtTh.AtL.G.V.BTT.pr k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc i) g) ((W.Sp.AtD.A.Tp.B⊤.pr k n hn' X' F' φ' hM) i gU) ((W.Sp.AtD.A.Sm.B⊤.pr k n hn' X' F' φ' hM) (suc i) gC) ((W.Sp.AtD.A.Tp.BS.pr k n hn' X' F' φ' hM) i gL) (fst λ') (fst τ) (fst (fst μ) , fst (snd μ)))

          LcStep : (i : ℕᵉ) (g : (Tw.Sp.AtD.AtTh.AtL.G.V.BTT.G k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc (suc i))) (gU : (W.Sp.AtD.A.Tp.B⊤.G k n hn' X' F' φ' hM) (suc i)) (gC : (W.Sp.AtD.A.Sm.B⊤.G k n hn' X' F' φ' hM) (suc (suc i))) (gL : (W.Sp.AtD.A.Tp.BS.G k n hn' X' F' φ' hM) (suc i)) (λ' : (W.Sp.AtD.A.Tp.TS.Pc k n hn' X' F' φ' hM) (suc i) gL) (τ : (Tw.Sp.AtD.AtTh.AtL.G.Tu k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc i) ((Tw.Sp.AtD.AtTh.AtL.qOf k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc i) g gU gC gL λ')) (μ : (W.Sp.AtD.AtTh.AtL.TopsW k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc i) g gU gC gL λ' τ) → LcStepT i g gU gC gL λ' τ μ
          LcStep i g gU gC gL λ' τ μ = (KK5.Sp.AtD.AtTh.AtV.S.stepP k n hn' X' F' φ' hM t p θ tz pz q nIc nIU) i ((Tw.Sp.AtD.AtTh.AtL.G.V.BTT.pr k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc i) g) gU ((W.Sp.AtD.A.Sm.B⊤.pr k n hn' X' F' φ' hM) (suc i) gC) gL λ' τ ((Tw.Sp.AtD.AtTh.AtL.pmTo k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc i) g gU gC gL λ' τ ((W.Sp.AtD.AtTh.AtL.πW k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc i) g gU gC gL λ' τ μ)) ((Tw.Sp.AtD.AtTh.AtL.σOf k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc i) g gU gC gL λ' τ ((W.Sp.AtD.AtTh.AtL.πW k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc i) g gU gC gL λ' τ μ))
              ((Tw.Sp.AtD.AtTh.AtL.inv2 k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) i ((Tw.Sp.AtD.AtTh.AtL.G.V.BTT.pr k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc i) g) ((W.Sp.AtD.A.Tp.B⊤.pr k n hn' X' F' φ' hM) i gU) ((W.Sp.AtD.A.Sm.B⊤.pr k n hn' X' F' φ' hM) (suc i) gC) ((W.Sp.AtD.A.Tp.BS.pr k n hn' X' F' φ' hM) i gL) (fst λ') (fst τ) (fst ((W.Sp.AtD.AtTh.AtL.πW k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc i) g gU gC gL λ' τ μ)))
              refl (fst μ) ((W.Sp.AtD.AtTh.AtL.εσ k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc i) g gU gC gL λ' τ μ) ((W.Sp.AtD.AtTh.AtL.εσ k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) i ((Tw.Sp.AtD.AtTh.AtL.G.V.BTT.pr k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc i) g) ((W.Sp.AtD.A.Tp.B⊤.pr k n hn' X' F' φ' hM) i gU) ((W.Sp.AtD.A.Sm.B⊤.pr k n hn' X' F' φ' hM) (suc i) gC) ((W.Sp.AtD.A.Tp.BS.pr k n hn' X' F' φ' hM) i gL) (fst λ') (fst τ) (fst (fst μ) , fst (snd μ)))
              ((RCG.Sp.AtD.AtTh.AtL.cohG k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) i ((Tw.Sp.AtD.AtTh.AtL.G.bs k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc i) (fst ((Tw.Sp.AtD.AtTh.AtL.qOf k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc i) g gU gC gL λ')) ((Tw.Sp.AtD.AtTh.AtL.G.uOf k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc i) ((Tw.Sp.AtD.AtTh.AtL.qOf k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc i) g gU gC gL λ') τ)) ((Tw.Sp.AtD.AtTh.AtL.G.gcQ k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc i) (fst ((Tw.Sp.AtD.AtTh.AtL.qOf k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc i) g gU gC gL λ'))) ((Tw.Sp.AtD.AtTh.AtL.G.rl k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc i) ((Tw.Sp.AtD.AtTh.AtL.qOf k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc i) g gU gC gL λ') ((Tw.Sp.AtD.AtTh.AtL.stp k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc i) g gU gC gL λ') τ) μ)

        opaque
          unfolding Tw.Sp.AtD.AtTh.AtL.σOf Tw.Sp.AtD.AtTh.AtL.inv2 Tw.Sp.AtD.AtTh.AtL.pmTo Tw.Sp.AtD.AtTh.AtL.stp
                    RCG.Sp.AtD.AtTh.AtL.CohG W.Sp.AtD.AtTh.AtL.εσ
                    W.Sp.AtD.AtTh.relCᵒ W.Sp.AtD.AtTh.AtL.StepW

          -- The relocated c → T edge's: Tower.Step19.eCW-step.
          CWStepT : (i : ℕᵉ) (g : (Tw.Sp.AtD.AtTh.AtL.G.V.BTT.G k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc (suc i))) (gU : (W.Sp.AtD.A.Tp.B⊤.G k n hn' X' F' φ' hM) (suc i)) (gC : (W.Sp.AtD.A.Sm.B⊤.G k n hn' X' F' φ' hM) (suc (suc i))) (gL : (W.Sp.AtD.A.Tp.BS.G k n hn' X' F' φ' hM) (suc i)) (λ' : (W.Sp.AtD.A.Tp.TS.Pc k n hn' X' F' φ' hM) (suc i) gL) (τ : (Tw.Sp.AtD.AtTh.AtL.G.Tu k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc i) ((Tw.Sp.AtD.AtTh.AtL.qOf k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc i) g gU gC gL λ')) (μ : (W.Sp.AtD.AtTh.AtL.TopsW k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc i) g gU gC gL λ' τ) → Set
          CWStepT i g gU gC gL λ' τ μ = fst (RELW (suc i) g gU gC gL λ' τ μ) ≡ (RELW i ((Tw.Sp.AtD.AtTh.AtL.G.V.BTT.pr k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc i) g) ((W.Sp.AtD.A.Tp.B⊤.pr k n hn' X' F' φ' hM) i gU) ((W.Sp.AtD.A.Sm.B⊤.pr k n hn' X' F' φ' hM) (suc i) gC) ((W.Sp.AtD.A.Tp.BS.pr k n hn' X' F' φ' hM) i gL) (fst λ') (fst τ) (fst (fst μ) , fst (snd μ)))

          CWStep : (i : ℕᵉ) (g : (Tw.Sp.AtD.AtTh.AtL.G.V.BTT.G k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc (suc i))) (gU : (W.Sp.AtD.A.Tp.B⊤.G k n hn' X' F' φ' hM) (suc i)) (gC : (W.Sp.AtD.A.Sm.B⊤.G k n hn' X' F' φ' hM) (suc (suc i))) (gL : (W.Sp.AtD.A.Tp.BS.G k n hn' X' F' φ' hM) (suc i)) (λ' : (W.Sp.AtD.A.Tp.TS.Pc k n hn' X' F' φ' hM) (suc i) gL) (τ : (Tw.Sp.AtD.AtTh.AtL.G.Tu k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc i) ((Tw.Sp.AtD.AtTh.AtL.qOf k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc i) g gU gC gL λ')) (μ : (W.Sp.AtD.AtTh.AtL.TopsW k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc i) g gU gC gL λ' τ) → CWStepT i g gU gC gL λ' τ μ
          CWStep i g gU gC gL λ' τ μ = (W.Sp.AtD.AtTh.AtL.eCW-step k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) i g gU gC gL λ' τ μ

        opaque
          unfolding Tw.Sp.AtD.AtTh.AtL.σOf Tw.Sp.AtD.AtTh.AtL.inv2 Tw.Sp.AtD.AtTh.AtL.pmTo Tw.Sp.AtD.AtTh.AtL.stp
                    RCG.Sp.AtD.AtTh.AtL.CohG W.Sp.AtD.AtTh.AtL.εσ

          -- The L → T edge's: SecondPeel.LabelConeGlue.stepLT.
          LTStepT : (i : ℕᵉ) (g : (Tw.Sp.AtD.AtTh.AtL.G.V.BTT.G k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc (suc i))) (gU : (W.Sp.AtD.A.Tp.B⊤.G k n hn' X' F' φ' hM) (suc i)) (gC : (W.Sp.AtD.A.Sm.B⊤.G k n hn' X' F' φ' hM) (suc (suc i))) (gL : (W.Sp.AtD.A.Tp.BS.G k n hn' X' F' φ' hM) (suc i)) (λ' : (W.Sp.AtD.A.Tp.TS.Pc k n hn' X' F' φ' hM) (suc i) gL) (τ : (Tw.Sp.AtD.AtTh.AtL.G.Tu k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc i) ((Tw.Sp.AtD.AtTh.AtL.qOf k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc i) g gU gC gL λ')) (μ : (W.Sp.AtD.AtTh.AtL.TopsW k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc i) g gU gC gL λ' τ) → Set
          LTStepT i g gU gC gL λ' τ μ = fst ((Gl.Sp.AtD.AtTh.R-LT k n hn' X' F' φ' hM t p θ tz pz q nIc nIU) (suc i) ((Tw.Sp.AtD.AtTh.AtL.G.V.BTT.pr k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc i) g) gU gL λ' τ ((Tw.Sp.AtD.AtTh.AtL.pmTo k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc i) g gU gC gL λ' τ ((W.Sp.AtD.AtTh.AtL.πW k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc i) g gU gC gL λ' τ μ))) ≡ ((Gl.Sp.AtD.AtTh.R-LT k n hn' X' F' φ' hM t p θ tz pz q nIc nIU) i ((Tw.Sp.AtD.AtTh.AtL.G.V.BTT.pr k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) i ((Tw.Sp.AtD.AtTh.AtL.G.V.BTT.pr k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc i) g)) ((W.Sp.AtD.A.Tp.B⊤.pr k n hn' X' F' φ' hM) i gU) ((W.Sp.AtD.A.Tp.BS.pr k n hn' X' F' φ' hM) i gL) (fst λ') (fst τ) ((Tw.Sp.AtD.AtTh.AtL.pmTo k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) i ((Tw.Sp.AtD.AtTh.AtL.G.V.BTT.pr k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc i) g) ((W.Sp.AtD.A.Tp.B⊤.pr k n hn' X' F' φ' hM) i gU) ((W.Sp.AtD.A.Sm.B⊤.pr k n hn' X' F' φ' hM) (suc i) gC) ((W.Sp.AtD.A.Tp.BS.pr k n hn' X' F' φ' hM) i gL) (fst λ') (fst τ) ((W.Sp.AtD.AtTh.AtL.πW k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) i ((Tw.Sp.AtD.AtTh.AtL.G.V.BTT.pr k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc i) g) ((W.Sp.AtD.A.Tp.B⊤.pr k n hn' X' F' φ' hM) i gU) ((W.Sp.AtD.A.Sm.B⊤.pr k n hn' X' F' φ' hM) (suc i) gC) ((W.Sp.AtD.A.Tp.BS.pr k n hn' X' F' φ' hM) i gL) (fst λ') (fst τ) (fst (fst μ) , fst (snd μ)))))

          LTStep : (i : ℕᵉ) (g : (Tw.Sp.AtD.AtTh.AtL.G.V.BTT.G k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc (suc i))) (gU : (W.Sp.AtD.A.Tp.B⊤.G k n hn' X' F' φ' hM) (suc i)) (gC : (W.Sp.AtD.A.Sm.B⊤.G k n hn' X' F' φ' hM) (suc (suc i))) (gL : (W.Sp.AtD.A.Tp.BS.G k n hn' X' F' φ' hM) (suc i)) (λ' : (W.Sp.AtD.A.Tp.TS.Pc k n hn' X' F' φ' hM) (suc i) gL) (τ : (Tw.Sp.AtD.AtTh.AtL.G.Tu k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc i) ((Tw.Sp.AtD.AtTh.AtL.qOf k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc i) g gU gC gL λ')) (μ : (W.Sp.AtD.AtTh.AtL.TopsW k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc i) g gU gC gL λ' τ) → LTStepT i g gU gC gL λ' τ μ
          LTStep i g gU gC gL λ' τ μ = ((Gl.Sp.AtD.AtTh.stepLT k n hn' X' F' φ' hM t p θ tz pz q nIc nIU) i ((Tw.Sp.AtD.AtTh.AtL.G.V.BTT.pr k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc i) g) gU gL λ' τ ((Tw.Sp.AtD.AtTh.AtL.pmTo k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc i) g gU gC gL λ' τ ((W.Sp.AtD.AtTh.AtL.πW k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc i) g gU gC gL λ' τ μ)))

        opaque
          unfolding Tw.Sp.AtD.AtTh.AtL.σOf Tw.Sp.AtD.AtTh.AtL.inv2 Tw.Sp.AtD.AtTh.AtL.pmTo Tw.Sp.AtD.AtTh.AtL.stp
                    RCG.Sp.AtD.AtTh.AtL.CohG W.Sp.AtD.AtTh.AtL.εσ
                    LcStepT CWStepT LTStepT

          -- The level step of B, in this spelling (a Set-valued body).
          BtStepT : (i : ℕᵉ) (g : (Tw.Sp.AtD.AtTh.AtL.G.V.BTT.G k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc (suc i))) (gU : (W.Sp.AtD.A.Tp.B⊤.G k n hn' X' F' φ' hM) (suc i)) (gC : (W.Sp.AtD.A.Sm.B⊤.G k n hn' X' F' φ' hM) (suc (suc i))) (gL : (W.Sp.AtD.A.Tp.BS.G k n hn' X' F' φ' hM) (suc i)) (λ' : (W.Sp.AtD.A.Tp.TS.Pc k n hn' X' F' φ' hM) (suc i) gL) (τ : (Tw.Sp.AtD.AtTh.AtL.G.Tu k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc i) ((Tw.Sp.AtD.AtTh.AtL.qOf k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc i) g gU gC gL λ')) (μ : (W.Sp.AtD.AtTh.AtL.TopsW k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc i) g gU gC gL λ' τ) → Set
          BtStepT i g gU gC gL λ' τ μ =
              tr3 ((Gl.Sp.AtD.AtTh.TriB k n hn' X' F' φ' hM t p θ tz pz q nIc nIU) i (fst ((Gl.Sp.AtD.AtTh.XC.TR.can k n hn' X' F' φ' hM t p θ tz pz q nIc nIU) i ((W.Sp.AtD.A.Tp.BS.pr k n hn' X' F' φ' hM) i gL) (fst λ'))) (fst ((Gl.Sp.AtD.AtTh.XC.canB k n hn' X' F' φ' hM t p θ tz pz q nIc nIU) i ((W.Sp.AtD.A.Sm.B⊤.pr k n hn' X' F' φ' hM) i ((W.Sp.AtD.A.Sm.B⊤.pr k n hn' X' F' φ' hM) (suc i) gC)) ((Gl.Sp.AtD.AtTh.Cpt k n hn' X' F' φ' hM t p θ tz pz q nIc nIU) i ((W.Sp.AtD.A.Sm.B⊤.pr k n hn' X' F' φ' hM) i ((W.Sp.AtD.A.Sm.B⊤.pr k n hn' X' F' φ' hM) (suc i) gC)) ((W.Sp.AtD.A.Tp.BS.pr k n hn' X' F' φ' hM) i gL) (fst λ') (fst (fst μ))))) ((W.Sp.AtD.AtTh.AtL.TpW k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) i ((Tw.Sp.AtD.AtTh.AtL.G.V.BTT.pr k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc i) g) ((W.Sp.AtD.A.Tp.B⊤.pr k n hn' X' F' φ' hM) i gU) ((W.Sp.AtD.A.Sm.B⊤.pr k n hn' X' F' φ' hM) (suc i) gC) ((W.Sp.AtD.A.Tp.BS.pr k n hn' X' F' φ' hM) i gL) (fst λ') (fst τ) (fst (fst μ) , fst (snd μ)))) (LcStep i g gU gC gL λ' τ μ) (CWStep i g gU gC gL λ' τ μ) (LTStep i g gU gC gL λ' τ μ)
                  (fst (Bt (suc i) g gU gC gL λ' τ μ))
            ≡ (Bt i ((Tw.Sp.AtD.AtTh.AtL.G.V.BTT.pr k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc i) g) ((W.Sp.AtD.A.Tp.B⊤.pr k n hn' X' F' φ' hM) i gU) ((W.Sp.AtD.A.Sm.B⊤.pr k n hn' X' F' φ' hM) (suc i) gC) ((W.Sp.AtD.A.Tp.BS.pr k n hn' X' F' φ' hM) i gL) (fst λ') (fst τ) (fst (fst μ) , fst (snd μ)))

        opaque
          unfolding Tw.Sp.AtD.AtTh.AtL.σOf Tw.Sp.AtD.AtTh.AtL.inv2 Tw.Sp.AtD.AtTh.AtL.pmTo Tw.Sp.AtD.AtTh.AtL.stp
                    RCG.Sp.AtD.AtTh.AtL.CohG W.Sp.AtD.AtTh.AtL.εσ
                    W.Sp.AtD.AtTh.relCᵒ W.Sp.AtD.AtTh.AtL.StepW W.Sp.AtD.AtTh.AtL.eCW-step
                    LcStepT LcStep CWStepT CWStep LTStepT LTStep BtStepT
                    Gl.Sp.AtD.AtTh.Inv₂-rel KK5.Sp.AtD.AtTh.TriStepT

          BtStep : (i : ℕᵉ) (g : (Tw.Sp.AtD.AtTh.AtL.G.V.BTT.G k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc (suc i))) (gU : (W.Sp.AtD.A.Tp.B⊤.G k n hn' X' F' φ' hM) (suc i)) (gC : (W.Sp.AtD.A.Sm.B⊤.G k n hn' X' F' φ' hM) (suc (suc i))) (gL : (W.Sp.AtD.A.Tp.BS.G k n hn' X' F' φ' hM) (suc i)) (λ' : (W.Sp.AtD.A.Tp.TS.Pc k n hn' X' F' φ' hM) (suc i) gL) (τ : (Tw.Sp.AtD.AtTh.AtL.G.Tu k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc i) ((Tw.Sp.AtD.AtTh.AtL.qOf k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc i) g gU gC gL λ')) (μ : (W.Sp.AtD.AtTh.AtL.TopsW k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc i) g gU gC gL λ' τ) → BtStepT i g gU gC gL λ' τ μ
          BtStep i g gU gC gL λ' τ μ = (KK5.Sp.AtD.AtTh.TriStep k n hn' X' F' φ' hM t p θ tz pz q nIc nIU) i ((Tw.Sp.AtD.AtTh.AtL.G.V.BTT.pr k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc i) g) gU ((W.Sp.AtD.A.Sm.B⊤.pr k n hn' X' F' φ' hM) (suc i) gC) gL λ' τ ((Tw.Sp.AtD.AtTh.AtL.pmTo k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc i) g gU gC gL λ' τ ((W.Sp.AtD.AtTh.AtL.πW k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc i) g gU gC gL λ' τ μ)) ((Tw.Sp.AtD.AtTh.AtL.σOf k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc i) g gU gC gL λ' τ ((W.Sp.AtD.AtTh.AtL.πW k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc i) g gU gC gL λ' τ μ))
              ((Tw.Sp.AtD.AtTh.AtL.inv2 k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) i ((Tw.Sp.AtD.AtTh.AtL.G.V.BTT.pr k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc i) g) ((W.Sp.AtD.A.Tp.B⊤.pr k n hn' X' F' φ' hM) i gU) ((W.Sp.AtD.A.Sm.B⊤.pr k n hn' X' F' φ' hM) (suc i) gC) ((W.Sp.AtD.A.Tp.BS.pr k n hn' X' F' φ' hM) i gL) (fst λ') (fst τ) (fst ((W.Sp.AtD.AtTh.AtL.πW k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc i) g gU gC gL λ' τ μ)))
              refl (fst μ) ((W.Sp.AtD.AtTh.AtL.εσ k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc i) g gU gC gL λ' τ μ) ((W.Sp.AtD.AtTh.AtL.εσ k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) i ((Tw.Sp.AtD.AtTh.AtL.G.V.BTT.pr k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc i) g) ((W.Sp.AtD.A.Tp.B⊤.pr k n hn' X' F' φ' hM) i gU) ((W.Sp.AtD.A.Sm.B⊤.pr k n hn' X' F' φ' hM) (suc i) gC) ((W.Sp.AtD.A.Tp.BS.pr k n hn' X' F' φ' hM) i gL) (fst λ') (fst τ) (fst (fst μ) , fst (snd μ)))
              ((RCG.Sp.AtD.AtTh.AtL.cohG k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) i ((Tw.Sp.AtD.AtTh.AtL.G.bs k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc i) (fst ((Tw.Sp.AtD.AtTh.AtL.qOf k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc i) g gU gC gL λ')) ((Tw.Sp.AtD.AtTh.AtL.G.uOf k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc i) ((Tw.Sp.AtD.AtTh.AtL.qOf k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc i) g gU gC gL λ') τ)) ((Tw.Sp.AtD.AtTh.AtL.G.gcQ k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc i) (fst ((Tw.Sp.AtD.AtTh.AtL.qOf k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc i) g gU gC gL λ'))) ((Tw.Sp.AtD.AtTh.AtL.G.rl k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc i) ((Tw.Sp.AtD.AtTh.AtL.qOf k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc i) g gU gC gL λ') ((Tw.Sp.AtD.AtTh.AtL.stp k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc i) g gU gC gL λ') τ) μ)
