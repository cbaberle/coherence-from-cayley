{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- For the face (L, c, T), the level step of the (L, c) edge agrees with the
-- level step of its normal form.
--
-- So the triangle, moved onto the normal form, has a level step over the
-- step of the normal form (NFStep).  The other face's normal form is the
-- same term (Step13), which makes it the common edge of the wedge.
--
-- The normal form is the relocation along refl at the cube's c-top fst μ:
--
--   EW, NFJ   the relocated edge as a function of its starting top, and
--             its path to the normal form (J);
--   NFE, LcNF GivenWedges.Step11.RELC at its normal form;
--   StepV     the level step at a free starting top (GivenWedges.Step10's
--             spelling of GivenWedges.Step01.Step.AtW.stepP);
--   NFStep    the step at the normal form;
--   Two       the step commutes with the normal forms:
--     LcStep ∙ LcNF (level i) ≡ ap fst (LcNF (level suc i)) ∙ NFStep
--             (GivenWedges.Step02.NF2.two at the tower's points; opaque
--             statement TwoT).
------------------------------------------------------------------------

module Cayley.Comparison.Cube.GivenWedges.Step12 where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences using (ap-∘)
open import Cayley.Instances.SemiSimplicialTypes using (_<_ ; fzero ; Δ₊)
open import Cayley.Comparison.CayleySide.TruncatedData using (Ob)
open import Cayley.Correctness.Translation.Words using (ℕᵉ ; suc)
open import Cayley.Correctness.Translation.Levels using (Γₖ ; Aₖ)
import Cayley.Comparison.CayleySide.TruncatedTypes as SL
import Cayley.Recursion.Step as RCo
import Cayley.Comparison.Assembly.ConePeeling as ConePeeling
import Cayley.Comparison.Assembly.FaceModels as FaceModels
import Cayley.Comparison.Assembly.ConeGraphs as ConeGraphs
import Cayley.Comparison.Naturality.SecondPeel.LabelConeGlue as Gl
import Cayley.Comparison.Naturality.SecondPeel.LabelConeTower as Tw
import Cayley.Comparison.Cube.Tower.Step19 as W
import Cayley.Comparison.Cube.Tower.Step17 as RCG
import Cayley.Comparison.Cube.GivenWedges.Step11 as KK8
import Cayley.Comparison.Cube.GivenWedges.Step02 as KK11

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

        -- The relocated (L, c) edge as a function of its starting c-top,
        -- and its path to the normal form (relocation along refl at the
        -- target top), by J.
        EW : (j : ℕᵉ) (gC : (W.Sp.AtD.A.Sm.B⊤.G k n hn' X' F' φ' hM) (suc j)) (gL : (W.Sp.AtD.A.Tp.BS.G k n hn' X' F' φ' hM) j) (λ' : (W.Sp.AtD.A.Tp.TS.Pc k n hn' X' F' φ' hM) j gL) (σt σ : (Gl.Sp.AtD.AtTh.XC.CP.Tops k n hn' X' F' φ' hM t p θ tz pz q nIc nIU) j ((W.Sp.AtD.A.Sm.B⊤.pr k n hn' X' F' φ' hM) j gC) gL ((Gl.Sp.AtD.AtTh.XC.T.r1 k n hn' X' F' φ' hM t p θ tz pz q nIc nIU) j ((W.Sp.AtD.A.Sm.B⊤.pr k n hn' X' F' φ' hM) j gC) gL) λ') (ε : σ ≡ σt) → _
        EW j gC gL λ' σt σ ε = ((W.Sp.AtD.AtTh.relC k n hn' X' F' φ' hM t p θ tz pz q nIc nIU) j ((W.Sp.AtD.A.Sm.B⊤.pr k n hn' X' F' φ' hM) j gC) (λ γ → (Gl.Sp.AtD.AtTh.XC.T.R.N.⟦_⟧Cᴺ k n hn' X' F' φ' hM t p θ tz pz q nIc nIU) (Γₖ j) (fst ((Gl.Sp.AtD.AtTh.XC.TR.can k n hn' X' F' φ' hM t p θ tz pz q nIc nIU) j gL λ')) γ) (ap ((Gl.Sp.AtD.AtTh.Cpt k n hn' X' F' φ' hM t p θ tz pz q nIc nIU) j ((W.Sp.AtD.A.Sm.B⊤.pr k n hn' X' F' φ' hM) j gC) gL λ') ε) (fst ((Gl.Sp.AtD.AtTh.XC.T.invN k n hn' X' F' φ' hM t p θ tz pz q nIc nIU) j ((W.Sp.AtD.A.Sm.B⊤.pr k n hn' X' F' φ' hM) j gC) gL ((Gl.Sp.AtD.AtTh.Cpt k n hn' X' F' φ' hM t p θ tz pz q nIc nIU) j ((W.Sp.AtD.A.Sm.B⊤.pr k n hn' X' F' φ' hM) j gC) gL λ' σ))) ((Gl.Sp.AtD.AtTh.R-Lc k n hn' X' F' φ' hM t p θ tz pz q nIc nIU) j ((W.Sp.AtD.A.Sm.B⊤.pr k n hn' X' F' φ' hM) j gC) gL λ' σ))

        NFJ : (j : ℕᵉ) (gC : (W.Sp.AtD.A.Sm.B⊤.G k n hn' X' F' φ' hM) (suc j)) (gL : (W.Sp.AtD.A.Tp.BS.G k n hn' X' F' φ' hM) j) (λ' : (W.Sp.AtD.A.Tp.TS.Pc k n hn' X' F' φ' hM) j gL) (σt σ : (Gl.Sp.AtD.AtTh.XC.CP.Tops k n hn' X' F' φ' hM t p θ tz pz q nIc nIU) j ((W.Sp.AtD.A.Sm.B⊤.pr k n hn' X' F' φ' hM) j gC) gL ((Gl.Sp.AtD.AtTh.XC.T.r1 k n hn' X' F' φ' hM t p θ tz pz q nIc nIU) j ((W.Sp.AtD.A.Sm.B⊤.pr k n hn' X' F' φ' hM) j gC) gL) λ') (ε : σ ≡ σt) → EW j gC gL λ' σt σ ε ≡ EW j gC gL λ' σt σt refl
        NFJ j gC gL λ' σt σ refl = refl

        -- The tower's (L, c) edge (GivenWedges.Step11.RELC) at its normal form.
        NFE : (j : ℕᵉ) (g : (Tw.Sp.AtD.AtTh.AtL.G.V.BTT.G k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc j)) (gU : (W.Sp.AtD.A.Tp.B⊤.G k n hn' X' F' φ' hM) j) (gC : (W.Sp.AtD.A.Sm.B⊤.G k n hn' X' F' φ' hM) (suc j)) (gL : (W.Sp.AtD.A.Tp.BS.G k n hn' X' F' φ' hM) j) (λ' : (W.Sp.AtD.A.Tp.TS.Pc k n hn' X' F' φ' hM) j gL) (τ : (Tw.Sp.AtD.AtTh.AtL.G.Tu k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) j ((Tw.Sp.AtD.AtTh.AtL.qOf k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) j g gU gC gL λ')) (μ : (W.Sp.AtD.AtTh.AtL.TopsW k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) j g gU gC gL λ' τ) → _
        NFE j g gU gC gL λ' τ μ = EW j gC gL λ' (fst μ) (fst μ) refl

        LcNF : (j : ℕᵉ) (g : (Tw.Sp.AtD.AtTh.AtL.G.V.BTT.G k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc j)) (gU : (W.Sp.AtD.A.Tp.B⊤.G k n hn' X' F' φ' hM) j) (gC : (W.Sp.AtD.A.Sm.B⊤.G k n hn' X' F' φ' hM) (suc j)) (gL : (W.Sp.AtD.A.Tp.BS.G k n hn' X' F' φ' hM) j) (λ' : (W.Sp.AtD.A.Tp.TS.Pc k n hn' X' F' φ' hM) j gL) (τ : (Tw.Sp.AtD.AtTh.AtL.G.Tu k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) j ((Tw.Sp.AtD.AtTh.AtL.qOf k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) j g gU gC gL λ')) (μ : (W.Sp.AtD.AtTh.AtL.TopsW k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) j g gU gC gL λ' τ) → (KK8.Sp.AtD.AtTh.AtL.RELC k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) j g gU gC gL λ' τ μ ≡ NFE j g gU gC gL λ' τ μ
        LcNF j g gU gC gL λ' τ μ = NFJ j gC gL λ' (fst μ) ((Tw.Sp.AtD.AtTh.AtL.σOf k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) j g gU gC gL λ' τ ((W.Sp.AtD.AtTh.AtL.πW k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) j g gU gC gL λ' τ μ)) ((W.Sp.AtD.AtTh.AtL.εσ k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) j g gU gC gL λ' τ μ)

        -- The level step at a free starting top, in GivenWedges.Step10's
        -- spelling (GivenWedges.Step01.Step.AtW.stepP's body).
        StepV : (i : ℕᵉ) (g : (Tw.Sp.AtD.AtTh.AtL.G.V.BTT.G k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc (suc i))) (gU : (W.Sp.AtD.A.Tp.B⊤.G k n hn' X' F' φ' hM) (suc i)) (gC : (W.Sp.AtD.A.Sm.B⊤.G k n hn' X' F' φ' hM) (suc (suc i))) (gL : (W.Sp.AtD.A.Tp.BS.G k n hn' X' F' φ' hM) (suc i)) (λ' : (W.Sp.AtD.A.Tp.TS.Pc k n hn' X' F' φ' hM) (suc i) gL) (τ : (Tw.Sp.AtD.AtTh.AtL.G.Tu k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc i) ((Tw.Sp.AtD.AtTh.AtL.qOf k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc i) g gU gC gL λ')) (μ : (W.Sp.AtD.AtTh.AtL.TopsW k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc i) g gU gC gL λ' τ) (σ : (Gl.Sp.AtD.AtTh.XC.CP.Tops k n hn' X' F' φ' hM t p θ tz pz q nIc nIU) (suc i) ((W.Sp.AtD.A.Sm.B⊤.pr k n hn' X' F' φ' hM) (suc i) gC) gL ((Gl.Sp.AtD.AtTh.XC.T.r1 k n hn' X' F' φ' hM t p θ tz pz q nIc nIU) (suc i) ((W.Sp.AtD.A.Sm.B⊤.pr k n hn' X' F' φ' hM) (suc i) gC) gL) λ') (ε₁ : σ ≡ fst μ) (ε₀ : fst σ ≡ fst (fst μ)) (coh : ap fst ε₁ ≡ ε₀)
              → fst (EW (suc i) gC gL λ' (fst μ) σ ε₁) ≡ (EW i ((W.Sp.AtD.A.Sm.B⊤.pr k n hn' X' F' φ' hM) (suc i) gC) ((W.Sp.AtD.A.Tp.BS.pr k n hn' X' F' φ' hM) i gL) (fst λ') (fst (fst μ)) (fst σ) ε₀)
        StepV i g gU gC gL λ' τ μ σ ε₁ ε₀ coh =
              (Gl.Sp.AtD.AtTh.XC.relRB-step k n hn' X' F' φ' hM t p θ tz pz q nIc nIU) i ((W.Sp.AtD.A.Sm.B⊤.pr k n hn' X' F' φ' hM) (suc i) gC) (λ γ → (Gl.Sp.AtD.AtTh.XC.T.R.N.⟦_⟧Cᴺ k n hn' X' F' φ' hM t p θ tz pz q nIc nIU) (Γₖ i) (fst (fst ((Gl.Sp.AtD.AtTh.XC.TR.can k n hn' X' F' φ' hM t p θ tz pz q nIc nIU) (suc i) gL λ'))) γ) (λ γ a r → (Gl.Sp.AtD.AtTh.XC.T.R.N.⟦_⟧Tᴺ k n hn' X' F' φ' hM t p θ tz pz q nIc nIU) (Aₖ i) r (snd (fst ((Gl.Sp.AtD.AtTh.XC.TR.can k n hn' X' F' φ' hM t p θ tz pz q nIc nIU) (suc i) gL λ'))) a) ((W.Sp.AtD.AtTh.relocC k n hn' X' F' φ' hM t p θ tz pz q nIc nIU) (suc i) ((W.Sp.AtD.A.Sm.B⊤.pr k n hn' X' F' φ' hM) (suc i) gC) (ap ((Gl.Sp.AtD.AtTh.Cpt k n hn' X' F' φ' hM t p θ tz pz q nIc nIU) (suc i) ((W.Sp.AtD.A.Sm.B⊤.pr k n hn' X' F' φ' hM) (suc i) gC) gL λ') ε₁) (fst ((Gl.Sp.AtD.AtTh.XC.T.invN k n hn' X' F' φ' hM t p θ tz pz q nIc nIU) (suc i) ((W.Sp.AtD.A.Sm.B⊤.pr k n hn' X' F' φ' hM) (suc i) gC) gL ((Gl.Sp.AtD.AtTh.Cpt k n hn' X' F' φ' hM t p θ tz pz q nIc nIU) (suc i) ((W.Sp.AtD.A.Sm.B⊤.pr k n hn' X' F' φ' hM) (suc i) gC) gL λ' σ)))) ((Gl.Sp.AtD.AtTh.R-Lc k n hn' X' F' φ' hM t p θ tz pz q nIc nIU) (suc i) ((W.Sp.AtD.A.Sm.B⊤.pr k n hn' X' F' φ' hM) (suc i) gC) gL λ' σ)
            ∙ ap (λ w' → tr (λ z → (Gl.Sp.AtD.AtTh.XC.T.R.N.⟦_⟧Cᴺ k n hn' X' F' φ' hM t p θ tz pz q nIc nIU) (Γₖ i) (fst (fst ((Gl.Sp.AtD.AtTh.XC.TR.can k n hn' X' F' φ' hM t p θ tz pz q nIc nIU) (suc i) gL λ'))) (fst (snd z))) w' (fst ((Gl.Sp.AtD.AtTh.R-Lc k n hn' X' F' φ' hM t p θ tz pz q nIc nIU) (suc i) ((W.Sp.AtD.A.Sm.B⊤.pr k n hn' X' F' φ' hM) (suc i) gC) gL λ' σ))) ((W.Sp.AtD.AtTh.relocC-step k n hn' X' F' φ' hM t p θ tz pz q nIc nIU) i ((W.Sp.AtD.A.Sm.B⊤.pr k n hn' X' F' φ' hM) (suc i) gC) (ap ((Gl.Sp.AtD.AtTh.Cpt k n hn' X' F' φ' hM t p θ tz pz q nIc nIU) (suc i) ((W.Sp.AtD.A.Sm.B⊤.pr k n hn' X' F' φ' hM) (suc i) gC) gL λ') ε₁) (fst ((Gl.Sp.AtD.AtTh.XC.T.invN k n hn' X' F' φ' hM t p θ tz pz q nIc nIU) (suc i) ((W.Sp.AtD.A.Sm.B⊤.pr k n hn' X' F' φ' hM) (suc i) gC) gL ((Gl.Sp.AtD.AtTh.Cpt k n hn' X' F' φ' hM t p θ tz pz q nIc nIU) (suc i) ((W.Sp.AtD.A.Sm.B⊤.pr k n hn' X' F' φ' hM) (suc i) gC) gL λ' σ))) (ap ((Gl.Sp.AtD.AtTh.Cpt k n hn' X' F' φ' hM t p θ tz pz q nIc nIU) i ((Gl.Sp.AtD.AtTh.XC.T.Bb.pr k n hn' X' F' φ' hM t p θ tz pz q nIc nIU) i ((W.Sp.AtD.A.Sm.B⊤.pr k n hn' X' F' φ' hM) (suc i) gC)) ((Gl.Sp.AtD.AtTh.XU.T.Bs.pr k n hn' X' F' φ' hM t p θ tz pz q nIc nIU) i gL) (fst λ')) ε₀) (sym (ap-∘ ((Gl.Sp.AtD.AtTh.Cpt k n hn' X' F' φ' hM t p θ tz pz q nIc nIU) (suc i) ((W.Sp.AtD.A.Sm.B⊤.pr k n hn' X' F' φ' hM) (suc i) gC) gL λ') fst ε₁) ∙ ap-∘ fst ((Gl.Sp.AtD.AtTh.Cpt k n hn' X' F' φ' hM t p θ tz pz q nIc nIU) i ((Gl.Sp.AtD.AtTh.XC.T.Bb.pr k n hn' X' F' φ' hM t p θ tz pz q nIc nIU) i ((W.Sp.AtD.A.Sm.B⊤.pr k n hn' X' F' φ' hM) (suc i) gC)) ((Gl.Sp.AtD.AtTh.XU.T.Bs.pr k n hn' X' F' φ' hM t p θ tz pz q nIc nIU) i gL) (fst λ')) ε₁ ∙ ap (ap ((Gl.Sp.AtD.AtTh.Cpt k n hn' X' F' φ' hM t p θ tz pz q nIc nIU) i ((Gl.Sp.AtD.AtTh.XC.T.Bb.pr k n hn' X' F' φ' hM t p θ tz pz q nIc nIU) i ((W.Sp.AtD.A.Sm.B⊤.pr k n hn' X' F' φ' hM) (suc i) gC)) ((Gl.Sp.AtD.AtTh.XU.T.Bs.pr k n hn' X' F' φ' hM t p θ tz pz q nIc nIU) i gL) (fst λ'))) coh))
            ∙ ap (tr (λ z → (Gl.Sp.AtD.AtTh.XC.T.R.N.⟦_⟧Cᴺ k n hn' X' F' φ' hM t p θ tz pz q nIc nIU) (Γₖ i) (fst (fst ((Gl.Sp.AtD.AtTh.XC.TR.can k n hn' X' F' φ' hM t p θ tz pz q nIc nIU) (suc i) gL λ'))) (fst (snd z))) ((W.Sp.AtD.AtTh.relocC k n hn' X' F' φ' hM t p θ tz pz q nIc nIU) i ((Gl.Sp.AtD.AtTh.XC.T.Bb.pr k n hn' X' F' φ' hM t p θ tz pz q nIc nIU) i ((W.Sp.AtD.A.Sm.B⊤.pr k n hn' X' F' φ' hM) (suc i) gC)) (ap ((Gl.Sp.AtD.AtTh.Cpt k n hn' X' F' φ' hM t p θ tz pz q nIc nIU) i ((Gl.Sp.AtD.AtTh.XC.T.Bb.pr k n hn' X' F' φ' hM t p θ tz pz q nIc nIU) i ((W.Sp.AtD.A.Sm.B⊤.pr k n hn' X' F' φ' hM) (suc i) gC)) ((Gl.Sp.AtD.AtTh.XU.T.Bs.pr k n hn' X' F' φ' hM t p θ tz pz q nIc nIU) i gL) (fst λ')) ε₀) (fst (fst (fst ((Gl.Sp.AtD.AtTh.XC.T.invN k n hn' X' F' φ' hM t p θ tz pz q nIc nIU) (suc i) ((W.Sp.AtD.A.Sm.B⊤.pr k n hn' X' F' φ' hM) (suc i) gC) gL ((Gl.Sp.AtD.AtTh.Cpt k n hn' X' F' φ' hM t p θ tz pz q nIc nIU) (suc i) ((W.Sp.AtD.A.Sm.B⊤.pr k n hn' X' F' φ' hM) (suc i) gC) gL λ' σ)))) , fst (snd (fst ((Gl.Sp.AtD.AtTh.XC.T.invN k n hn' X' F' φ' hM t p θ tz pz q nIc nIU) (suc i) ((W.Sp.AtD.A.Sm.B⊤.pr k n hn' X' F' φ' hM) (suc i) gC) gL ((Gl.Sp.AtD.AtTh.Cpt k n hn' X' F' φ' hM t p θ tz pz q nIc nIU) (suc i) ((W.Sp.AtD.A.Sm.B⊤.pr k n hn' X' F' φ' hM) (suc i) gC) gL λ' σ))))))) ((Gl.Sp.AtD.AtTh.stepLc k n hn' X' F' φ' hM t p θ tz pz q nIc nIU) i ((W.Sp.AtD.A.Sm.B⊤.pr k n hn' X' F' φ' hM) (suc i) gC) gL λ' σ)

        -- The step at the normal form.
        NFStep : (i : ℕᵉ) (g : (Tw.Sp.AtD.AtTh.AtL.G.V.BTT.G k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc (suc i))) (gU : (W.Sp.AtD.A.Tp.B⊤.G k n hn' X' F' φ' hM) (suc i)) (gC : (W.Sp.AtD.A.Sm.B⊤.G k n hn' X' F' φ' hM) (suc (suc i))) (gL : (W.Sp.AtD.A.Tp.BS.G k n hn' X' F' φ' hM) (suc i)) (λ' : (W.Sp.AtD.A.Tp.TS.Pc k n hn' X' F' φ' hM) (suc i) gL) (τ : (Tw.Sp.AtD.AtTh.AtL.G.Tu k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc i) ((Tw.Sp.AtD.AtTh.AtL.qOf k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc i) g gU gC gL λ')) (μ : (W.Sp.AtD.AtTh.AtL.TopsW k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc i) g gU gC gL λ' τ) → fst (NFE (suc i) g gU gC gL λ' τ μ) ≡ (EW i ((W.Sp.AtD.A.Sm.B⊤.pr k n hn' X' F' φ' hM) (suc i) gC) ((W.Sp.AtD.A.Tp.BS.pr k n hn' X' F' φ' hM) i gL) (fst λ') (fst (fst μ)) (fst (fst μ)) refl)
        NFStep i g gU gC gL λ' τ μ = StepV i g gU gC gL λ' τ μ (fst μ) refl refl refl

        opaque
          unfolding Tw.Sp.AtD.AtTh.AtL.σOf Tw.Sp.AtD.AtTh.AtL.inv2 Tw.Sp.AtD.AtTh.AtL.pmTo Tw.Sp.AtD.AtTh.AtL.stp
                    RCG.Sp.AtD.AtTh.AtL.CohG W.Sp.AtD.AtTh.AtL.εσ
                    Gl.Sp.AtD.AtTh.Inv₂-rel KK8.Sp.AtD.AtTh.AtL.LcStepT KK8.Sp.AtD.AtTh.AtL.LcStep

          -- The level step commutes with the normal forms (a Set-valued
          -- body; GivenWedges.Step02.NF2.two at the tower).
          TwoT : (i : ℕᵉ) (g : (Tw.Sp.AtD.AtTh.AtL.G.V.BTT.G k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc (suc i))) (gU : (W.Sp.AtD.A.Tp.B⊤.G k n hn' X' F' φ' hM) (suc i)) (gC : (W.Sp.AtD.A.Sm.B⊤.G k n hn' X' F' φ' hM) (suc (suc i))) (gL : (W.Sp.AtD.A.Tp.BS.G k n hn' X' F' φ' hM) (suc i)) (λ' : (W.Sp.AtD.A.Tp.TS.Pc k n hn' X' F' φ' hM) (suc i) gL) (τ : (Tw.Sp.AtD.AtTh.AtL.G.Tu k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc i) ((Tw.Sp.AtD.AtTh.AtL.qOf k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc i) g gU gC gL λ')) (μ : (W.Sp.AtD.AtTh.AtL.TopsW k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc i) g gU gC gL λ' τ) → Set
          TwoT i g gU gC gL λ' τ μ = (KK8.Sp.AtD.AtTh.AtL.LcStep k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) i g gU gC gL λ' τ μ ∙ LcNF i ((Tw.Sp.AtD.AtTh.AtL.G.V.BTT.pr k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc i) g) ((W.Sp.AtD.A.Tp.B⊤.pr k n hn' X' F' φ' hM) i gU) ((W.Sp.AtD.A.Sm.B⊤.pr k n hn' X' F' φ' hM) (suc i) gC) ((W.Sp.AtD.A.Tp.BS.pr k n hn' X' F' φ' hM) i gL) (fst λ') (fst τ) (fst (fst μ) , fst (snd μ)) ≡ ap fst (LcNF (suc i) g gU gC gL λ' τ μ) ∙ NFStep i g gU gC gL λ' τ μ

          Two : (i : ℕᵉ) (g : (Tw.Sp.AtD.AtTh.AtL.G.V.BTT.G k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc (suc i))) (gU : (W.Sp.AtD.A.Tp.B⊤.G k n hn' X' F' φ' hM) (suc i)) (gC : (W.Sp.AtD.A.Sm.B⊤.G k n hn' X' F' φ' hM) (suc (suc i))) (gL : (W.Sp.AtD.A.Tp.BS.G k n hn' X' F' φ' hM) (suc i)) (λ' : (W.Sp.AtD.A.Tp.TS.Pc k n hn' X' F' φ' hM) (suc i) gL) (τ : (Tw.Sp.AtD.AtTh.AtL.G.Tu k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc i) ((Tw.Sp.AtD.AtTh.AtL.qOf k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc i) g gU gC gL λ')) (μ : (W.Sp.AtD.AtTh.AtL.TopsW k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc i) g gU gC gL λ' τ) → TwoT i g gU gC gL λ' τ μ
          Two i g gU gC gL λ' τ μ =
            KK11.NF2.two fst (fst μ) fst
              (λ σ ε → (EW (suc i) gC gL λ' (fst μ) σ ε)) (λ σ₀ ε₀ → (EW i ((W.Sp.AtD.A.Sm.B⊤.pr k n hn' X' F' φ' hM) (suc i) gC) ((W.Sp.AtD.A.Tp.BS.pr k n hn' X' F' φ' hM) i gL) (fst λ') (fst (fst μ)) σ₀ ε₀))
              (λ σ ε → NFJ (suc i) gC gL λ' (fst μ) σ ε) refl
              (λ σ₀ ε₀ → NFJ i ((W.Sp.AtD.A.Sm.B⊤.pr k n hn' X' F' φ' hM) (suc i) gC) ((W.Sp.AtD.A.Tp.BS.pr k n hn' X' F' φ' hM) i gL) (fst λ') (fst (fst μ)) σ₀ ε₀) refl
              (StepV i g gU gC gL λ' τ μ)
              ((Tw.Sp.AtD.AtTh.AtL.σOf k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc i) g gU gC gL λ' τ ((W.Sp.AtD.AtTh.AtL.πW k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc i) g gU gC gL λ' τ μ)) ((W.Sp.AtD.AtTh.AtL.εσ k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc i) g gU gC gL λ' τ μ) ((W.Sp.AtD.AtTh.AtL.εσ k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) i ((Tw.Sp.AtD.AtTh.AtL.G.V.BTT.pr k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc i) g) ((W.Sp.AtD.A.Tp.B⊤.pr k n hn' X' F' φ' hM) i gU) ((W.Sp.AtD.A.Sm.B⊤.pr k n hn' X' F' φ' hM) (suc i) gC) ((W.Sp.AtD.A.Tp.BS.pr k n hn' X' F' φ' hM) i gL) (fst λ') (fst τ) (fst (fst μ) , fst (snd μ))) ((RCG.Sp.AtD.AtTh.AtL.cohG k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) i ((Tw.Sp.AtD.AtTh.AtL.G.bs k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc i) (fst ((Tw.Sp.AtD.AtTh.AtL.qOf k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc i) g gU gC gL λ')) ((Tw.Sp.AtD.AtTh.AtL.G.uOf k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc i) ((Tw.Sp.AtD.AtTh.AtL.qOf k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc i) g gU gC gL λ') τ)) ((Tw.Sp.AtD.AtTh.AtL.G.gcQ k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc i) (fst ((Tw.Sp.AtD.AtTh.AtL.qOf k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc i) g gU gC gL λ'))) ((Tw.Sp.AtD.AtTh.AtL.G.rl k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc i) ((Tw.Sp.AtD.AtTh.AtL.qOf k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc i) g gU gC gL λ') ((Tw.Sp.AtD.AtTh.AtL.stp k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc i) g gU gC gL λ') τ) μ)
