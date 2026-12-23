{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- The normal form of the (L, c) edge of the face (L, c, T′), its level step
-- there, and the statement that the two level steps agree.
--
-- The edge is moved along a path that depends on its starting point; at the
-- normal form that path is constant.  Step07 proves the agreement (Two′T),
-- and Step12 does the same for the face (L, c, T).
--
--   EH, NFJ′   the relocated edge as a function of its starting top,
--              and its path to the normal form (J);
--   NFE′, LcNF′   GivenWedges.Step05.RELC′ at its normal form (from the
--              starting top in σOf's spelling);
--   StepV′     the level step at a free starting top
--              (GivenWedges.Step05.AtT's spelling);
--   NFStep′    the step at the normal form;
--   Two′T      the statement of the 2-cell
--     LcStep′ ∙ LcNF′ (level i) ≡ ap fst (LcNF′ (level suc i)) ∙ NFStep′.
------------------------------------------------------------------------

module Cayley.Comparison.Cube.GivenWedges.Step06 where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences using (ap-∘)
open import Cayley.Instances.SemiSimplicialTypes using (_<_ ; fzero ; Δ₊)
open import Cayley.Comparison.CayleySide.TruncatedData using (Ob)
open import Cayley.Correctness.Translation.Words using (ℕᵉ ; suc)
open import Cayley.Correctness.Translation.Levels using (Γₖ ; Aₖ)
import Cayley.Comparison.CayleySide.TruncatedTypes as SL
import Cayley.Recursion.Step as RCo
import Cayley.Comparison.Assembly.ConePeeling as ConePeeling
import Cayley.Comparison.Assembly.ConeGraphs as ConeGraphs
import Cayley.Comparison.Naturality.SecondPeel.BigConeGlue as GlH
import Cayley.Comparison.Naturality.SecondPeel.BigConeTower as HT
import Cayley.Comparison.Cube.Tower.Step15 as R
import Cayley.Comparison.Cube.Tower.Step18 as R2E
import Cayley.Comparison.Cube.GivenWedges.Step05 as KK9

module Sp (k : ℕᵉ) where

  open ConePeeling k using (M)

  module AtD (n : ℕ) (hn' : suc M < n) (X' : Ob (suc M) → Set)
    (F' : (a b : Ob (suc M)) → SL.Δ≤ (suc M) a b → RCo.Fam (Ob (suc M)) (λ a _ → X' a) a b)
    (φ' : (a b c : Ob (suc M)) (g : SL.Δ≤ (suc M) b c) (f : SL.Δ≤ (suc M) a b)
        → F' a c (SL.Δ≤-comp (suc M) a b c g f)
        ≡ RCo.famcomp (Ob (suc M)) (λ a _ → X' a) a b c (F' b c g) (F' a b f))
    (hM : M < suc M) where

    module AtL (t : (R2E.Sp.AtD.A.Sm.Ftop k n hn' X' F' φ' hM)) (p : (R2E.Sp.AtD.A.Sm.φtop k n hn' X' F' φ' hM) t) (w : (θ : Δ₊ (suc M) n) → Σ (X' fzero) ((R2E.Sp.AtD.A.Qθ k n hn' X' F' φ' hM) θ t))
               (nIc : (a : Ob (suc M)) → ConeGraphs.Gr M n a fzero → ⊥) (nIT : (a : Ob (suc (suc M))) → ConeGraphs.Gr (suc M) n a fzero → ⊥) where

      module AtB (cs : (π : (R2E.Sp.AtD.A.Sm.AtTop.T⊤.Pc k n hn' X' F' φ' hM) t p k ((R2E.Sp.AtD.A.Sm.B⊤.pr k n hn' X' F' φ' hM) k (R2E.Sp.AtD.A.Sm.g⊤ k n hn' X' F' φ' hM))) → isContr ((R2E.Sp.AtD.A.Sm.AtTop.T⊤.Rest k n hn' X' F' φ' hM) t p k (R2E.Sp.AtD.A.Sm.g⊤ k n hn' X' F' φ' hM) π))
                 (cb : (π : (R2E.Sp.AtD.A.Bg.AtTop.T⊤.Pc k n hn' X' F' φ' hM) (GlH.Sp.AtD.AtL.t' k n hn' X' F' φ' hM t p w nIc nIT)
                                             (GlH.Sp.AtD.AtL.p' k n hn' X' F' φ' hM t p w nIc nIT)
                                             (suc k) ((R2E.Sp.AtD.A.Bg.B⊤.pr k n hn' X' F' φ' hM) (suc k) (R2E.Sp.AtD.A.Bg.g⊤ k n hn' X' F' φ' hM)))
                       → isContr ((R2E.Sp.AtD.A.Bg.AtTop.T⊤.Rest k n hn' X' F' φ' hM) (GlH.Sp.AtD.AtL.t' k n hn' X' F' φ' hM t p w nIc nIT)
                                                     (GlH.Sp.AtD.AtL.p' k n hn' X' F' φ' hM t p w nIc nIT) (suc k) (R2E.Sp.AtD.A.Bg.g⊤ k n hn' X' F' φ' hM) π))
                 (λb : (R2E.Sp.AtD.A.Bg.TS.Pc k n hn' X' F' φ' hM) (suc k) (R2E.Sp.AtD.A.Bg.gs k n hn' X' F' φ' hM)) where

        -- The relocated (L, c) edge as a function of its starting c-top,
        -- and its path to the normal form, by J.
        EH : (j : ℕᵉ) (gC : (R2E.Sp.AtD.A.Sm.B⊤.G k n hn' X' F' φ' hM) (suc j)) (gU : (R2E.Sp.AtD.A.Bg.BS.G k n hn' X' F' φ' hM) j) (gL : (R2E.Sp.AtD.A.Sm.BS.G k n hn' X' F' φ' hM) j) (λU : (R2E.Sp.AtD.A.Bg.TS.Pc k n hn' X' F' φ' hM) j gU) (σt σ : (GlH.Sp.AtD.AtL.XC.CP.Tops k n hn' X' F' φ' hM t p w nIc nIT) j ((R2E.Sp.AtD.A.Sm.B⊤.pr k n hn' X' F' φ' hM) j gC) gL ((GlH.Sp.AtD.AtL.XC.T.r1 k n hn' X' F' φ' hM t p w nIc nIT) j ((R2E.Sp.AtD.A.Sm.B⊤.pr k n hn' X' F' φ' hM) j gC) gL) ((GlH.Sp.AtD.AtL.Lpt k n hn' X' F' φ' hM t p w nIc nIT) j gU gL λU)) (ε : σ ≡ σt) → _
        EH j gC gU gL λU σt σ ε = ((R.Sp.AtD.AtL.relC k n hn' X' F' φ' hM t p w nIc nIT) j ((R2E.Sp.AtD.A.Sm.B⊤.pr k n hn' X' F' φ' hM) j gC) (λ γ → (GlH.Sp.AtD.AtL.XC.T.R.N.⟦_⟧Cᴺ k n hn' X' F' φ' hM t p w nIc nIT) (Γₖ j) (fst ((GlH.Sp.AtD.AtL.XC.TR.can k n hn' X' F' φ' hM t p w nIc nIT) j gL ((GlH.Sp.AtD.AtL.Lpt k n hn' X' F' φ' hM t p w nIc nIT) j gU gL λU))) γ) (ap ((GlH.Sp.AtD.AtL.Cpt k n hn' X' F' φ' hM t p w nIc nIT) j ((R2E.Sp.AtD.A.Sm.B⊤.pr k n hn' X' F' φ' hM) j gC) gU gL λU) ε) (fst ((GlH.Sp.AtD.AtL.XC.T.invN k n hn' X' F' φ' hM t p w nIc nIT) j ((R2E.Sp.AtD.A.Sm.B⊤.pr k n hn' X' F' φ' hM) j gC) gL ((GlH.Sp.AtD.AtL.Cpt k n hn' X' F' φ' hM t p w nIc nIT) j ((R2E.Sp.AtD.A.Sm.B⊤.pr k n hn' X' F' φ' hM) j gC) gU gL λU σ))) ((GlH.Sp.AtD.AtL.R-Lc k n hn' X' F' φ' hM t p w nIc nIT) j ((R2E.Sp.AtD.A.Sm.B⊤.pr k n hn' X' F' φ' hM) j gC) gU gL λU σ))

        NFJ′ : (j : ℕᵉ) (gC : (R2E.Sp.AtD.A.Sm.B⊤.G k n hn' X' F' φ' hM) (suc j)) (gU : (R2E.Sp.AtD.A.Bg.BS.G k n hn' X' F' φ' hM) j) (gL : (R2E.Sp.AtD.A.Sm.BS.G k n hn' X' F' φ' hM) j) (λU : (R2E.Sp.AtD.A.Bg.TS.Pc k n hn' X' F' φ' hM) j gU) (σt σ : (GlH.Sp.AtD.AtL.XC.CP.Tops k n hn' X' F' φ' hM t p w nIc nIT) j ((R2E.Sp.AtD.A.Sm.B⊤.pr k n hn' X' F' φ' hM) j gC) gL ((GlH.Sp.AtD.AtL.XC.T.r1 k n hn' X' F' φ' hM t p w nIc nIT) j ((R2E.Sp.AtD.A.Sm.B⊤.pr k n hn' X' F' φ' hM) j gC) gL) ((GlH.Sp.AtD.AtL.Lpt k n hn' X' F' φ' hM t p w nIc nIT) j gU gL λU)) (ε : σ ≡ σt) → EH j gC gU gL λU σt σ ε ≡ EH j gC gU gL λU σt σt refl
        NFJ′ j gC gU gL λU σt σ refl = refl

        -- The tower's (L, c) edge (GivenWedges.Step05.RELC′) at its normal form.
        NFE′ : (j : ℕᵉ) (g : (R2E.Sp.AtD.A.Bg.B⊤.G k n hn' X' F' φ' hM) (suc j)) (gU : (R2E.Sp.AtD.A.Bg.BS.G k n hn' X' F' φ' hM) j) (λU : (R2E.Sp.AtD.A.Bg.TS.Pc k n hn' X' F' φ' hM) j gU) (gC : (R2E.Sp.AtD.A.Sm.B⊤.G k n hn' X' F' φ' hM) (suc j)) (gL : (R2E.Sp.AtD.A.Sm.BS.G k n hn' X' F' φ' hM) j) (μ : (R.Sp.AtD.AtL.AtB.Tops k n hn' X' F' φ' hM t p w nIc nIT cs cb λb) j g gU λU gC gL) → _
        NFE′ j g gU λU gC gL μ = EH j gC gU gL λU (fst μ) (fst μ) refl

        LcNF′ : (j : ℕᵉ) (g : (R2E.Sp.AtD.A.Bg.B⊤.G k n hn' X' F' φ' hM) (suc j)) (gU : (R2E.Sp.AtD.A.Bg.BS.G k n hn' X' F' φ' hM) j) (λU : (R2E.Sp.AtD.A.Bg.TS.Pc k n hn' X' F' φ' hM) j gU) (gC : (R2E.Sp.AtD.A.Sm.B⊤.G k n hn' X' F' φ' hM) (suc j)) (gL : (R2E.Sp.AtD.A.Sm.BS.G k n hn' X' F' φ' hM) j) (μ : (R.Sp.AtD.AtL.AtB.Tops k n hn' X' F' φ' hM t p w nIc nIT cs cb λb) j g gU λU gC gL) → (KK9.Sp.AtD.AtL.AtB.RELC′ k n hn' X' F' φ' hM t p w nIc nIT cs cb λb) j g gU λU gC gL μ ≡ NFE′ j g gU λU gC gL μ
        LcNF′ j g gU λU gC gL μ = NFJ′ j gC gU gL λU (fst μ) ((HT.Sp.AtD.AtL.AtB.σOf k n hn' X' F' φ' hM t p w nIc nIT cs cb λb) j g gU λU gC gL ((R.Sp.AtD.AtL.AtB.πX k n hn' X' F' φ' hM t p w nIc nIT cs cb λb) j g gU λU gC gL μ)) ((R.Sp.AtD.AtL.AtB.εX k n hn' X' F' φ' hM t p w nIc nIT cs cb λb) j ((HT.Sp.AtD.AtL.AtB.bOf k n hn' X' F' φ' hM t p w nIc nIT cs cb λb) j g gU λU) ((HT.Sp.AtD.AtL.AtB.sOf k n hn' X' F' φ' hM t p w nIc nIT cs cb λb) j gC gL gU λU) ((HT.Sp.AtD.AtL.AtB.hx k n hn' X' F' φ' hM t p w nIc nIT cs cb λb) j g gU λU gC gL) μ)

        -- The level step at a free starting top (GivenWedges.Step05.AtT's).
        StepV′ : (i : ℕᵉ) (g : (R2E.Sp.AtD.A.Bg.B⊤.G k n hn' X' F' φ' hM) (suc (suc i))) (gU : (R2E.Sp.AtD.A.Bg.BS.G k n hn' X' F' φ' hM) (suc i)) (λU : (R2E.Sp.AtD.A.Bg.TS.Pc k n hn' X' F' φ' hM) (suc i) gU) (gC : (R2E.Sp.AtD.A.Sm.B⊤.G k n hn' X' F' φ' hM) (suc (suc i))) (gL : (R2E.Sp.AtD.A.Sm.BS.G k n hn' X' F' φ' hM) (suc i)) (μ : (R.Sp.AtD.AtL.AtB.Tops k n hn' X' F' φ' hM t p w nIc nIT cs cb λb) (suc i) g gU λU gC gL) (σ : (GlH.Sp.AtD.AtL.XC.CP.Tops k n hn' X' F' φ' hM t p w nIc nIT) (suc i) ((R2E.Sp.AtD.A.Sm.B⊤.pr k n hn' X' F' φ' hM) (suc i) gC) gL ((GlH.Sp.AtD.AtL.XC.T.r1 k n hn' X' F' φ' hM t p w nIc nIT) (suc i) ((R2E.Sp.AtD.A.Sm.B⊤.pr k n hn' X' F' φ' hM) (suc i) gC) gL) ((GlH.Sp.AtD.AtL.Lpt k n hn' X' F' φ' hM t p w nIc nIT) (suc i) gU gL λU)) (ε₁ : σ ≡ fst μ) (ε₀ : fst σ ≡ fst (fst μ)) (coh : ap fst ε₁ ≡ ε₀)
               → fst (EH (suc i) gC gU gL λU (fst μ) σ ε₁) ≡ (EH i ((R2E.Sp.AtD.A.Sm.B⊤.pr k n hn' X' F' φ' hM) (suc i) gC) ((R2E.Sp.AtD.A.Bg.BS.pr k n hn' X' F' φ' hM) i gU) ((R2E.Sp.AtD.A.Sm.BS.pr k n hn' X' F' φ' hM) i gL) (fst λU) (fst (fst μ)) (fst σ) ε₀)
        StepV′ i g gU λU gC gL μ σ ε₁ ε₀ coh =
              (GlH.Sp.AtD.AtL.XC.relRB-step k n hn' X' F' φ' hM t p w nIc nIT) i ((R2E.Sp.AtD.A.Sm.B⊤.pr k n hn' X' F' φ' hM) (suc i) gC) (λ γ → (GlH.Sp.AtD.AtL.XC.T.R.N.⟦_⟧Cᴺ k n hn' X' F' φ' hM t p w nIc nIT) (Γₖ i) (fst (fst ((GlH.Sp.AtD.AtL.XC.TR.can k n hn' X' F' φ' hM t p w nIc nIT) (suc i) gL ((GlH.Sp.AtD.AtL.Lpt k n hn' X' F' φ' hM t p w nIc nIT) (suc i) gU gL λU)))) γ) (λ γ a r → (GlH.Sp.AtD.AtL.XC.T.R.N.⟦_⟧Tᴺ k n hn' X' F' φ' hM t p w nIc nIT) (Aₖ i) r (snd (fst ((GlH.Sp.AtD.AtL.XC.TR.can k n hn' X' F' φ' hM t p w nIc nIT) (suc i) gL ((GlH.Sp.AtD.AtL.Lpt k n hn' X' F' φ' hM t p w nIc nIT) (suc i) gU gL λU)))) a) ((R.Sp.AtD.AtL.relocC k n hn' X' F' φ' hM t p w nIc nIT) (suc i) ((R2E.Sp.AtD.A.Sm.B⊤.pr k n hn' X' F' φ' hM) (suc i) gC) (ap ((GlH.Sp.AtD.AtL.Cpt k n hn' X' F' φ' hM t p w nIc nIT) (suc i) ((R2E.Sp.AtD.A.Sm.B⊤.pr k n hn' X' F' φ' hM) (suc i) gC) gU gL λU) ε₁) (fst ((GlH.Sp.AtD.AtL.XC.T.invN k n hn' X' F' φ' hM t p w nIc nIT) (suc i) ((R2E.Sp.AtD.A.Sm.B⊤.pr k n hn' X' F' φ' hM) (suc i) gC) gL ((GlH.Sp.AtD.AtL.Cpt k n hn' X' F' φ' hM t p w nIc nIT) (suc i) ((R2E.Sp.AtD.A.Sm.B⊤.pr k n hn' X' F' φ' hM) (suc i) gC) gU gL λU σ)))) ((GlH.Sp.AtD.AtL.R-Lc k n hn' X' F' φ' hM t p w nIc nIT) (suc i) ((R2E.Sp.AtD.A.Sm.B⊤.pr k n hn' X' F' φ' hM) (suc i) gC) gU gL λU σ)
            ∙ ap (λ w' → tr (λ z → (GlH.Sp.AtD.AtL.XC.T.R.N.⟦_⟧Cᴺ k n hn' X' F' φ' hM t p w nIc nIT) (Γₖ i) (fst (fst ((GlH.Sp.AtD.AtL.XC.TR.can k n hn' X' F' φ' hM t p w nIc nIT) (suc i) gL ((GlH.Sp.AtD.AtL.Lpt k n hn' X' F' φ' hM t p w nIc nIT) (suc i) gU gL λU)))) (fst (snd z))) w' (fst ((GlH.Sp.AtD.AtL.R-Lc k n hn' X' F' φ' hM t p w nIc nIT) (suc i) ((R2E.Sp.AtD.A.Sm.B⊤.pr k n hn' X' F' φ' hM) (suc i) gC) gU gL λU σ))) ((R.Sp.AtD.AtL.relocC-step k n hn' X' F' φ' hM t p w nIc nIT) i ((R2E.Sp.AtD.A.Sm.B⊤.pr k n hn' X' F' φ' hM) (suc i) gC) (ap ((GlH.Sp.AtD.AtL.Cpt k n hn' X' F' φ' hM t p w nIc nIT) (suc i) ((R2E.Sp.AtD.A.Sm.B⊤.pr k n hn' X' F' φ' hM) (suc i) gC) gU gL λU) ε₁) (fst ((GlH.Sp.AtD.AtL.XC.T.invN k n hn' X' F' φ' hM t p w nIc nIT) (suc i) ((R2E.Sp.AtD.A.Sm.B⊤.pr k n hn' X' F' φ' hM) (suc i) gC) gL ((GlH.Sp.AtD.AtL.Cpt k n hn' X' F' φ' hM t p w nIc nIT) (suc i) ((R2E.Sp.AtD.A.Sm.B⊤.pr k n hn' X' F' φ' hM) (suc i) gC) gU gL λU σ))) (ap ((GlH.Sp.AtD.AtL.Cpt k n hn' X' F' φ' hM t p w nIc nIT) i ((R2E.Sp.AtD.A.Sm.B⊤.pr k n hn' X' F' φ' hM) i ((R2E.Sp.AtD.A.Sm.B⊤.pr k n hn' X' F' φ' hM) (suc i) gC)) ((R2E.Sp.AtD.A.Bg.BS.pr k n hn' X' F' φ' hM) i gU) ((R2E.Sp.AtD.A.Sm.BS.pr k n hn' X' F' φ' hM) i gL) (fst λU)) ε₀) (sym (ap-∘ ((GlH.Sp.AtD.AtL.Cpt k n hn' X' F' φ' hM t p w nIc nIT) (suc i) ((R2E.Sp.AtD.A.Sm.B⊤.pr k n hn' X' F' φ' hM) (suc i) gC) gU gL λU) fst ε₁) ∙ ap-∘ fst ((GlH.Sp.AtD.AtL.Cpt k n hn' X' F' φ' hM t p w nIc nIT) i ((R2E.Sp.AtD.A.Sm.B⊤.pr k n hn' X' F' φ' hM) i ((R2E.Sp.AtD.A.Sm.B⊤.pr k n hn' X' F' φ' hM) (suc i) gC)) ((R2E.Sp.AtD.A.Bg.BS.pr k n hn' X' F' φ' hM) i gU) ((R2E.Sp.AtD.A.Sm.BS.pr k n hn' X' F' φ' hM) i gL) (fst λU)) ε₁ ∙ ap (ap ((GlH.Sp.AtD.AtL.Cpt k n hn' X' F' φ' hM t p w nIc nIT) i ((R2E.Sp.AtD.A.Sm.B⊤.pr k n hn' X' F' φ' hM) i ((R2E.Sp.AtD.A.Sm.B⊤.pr k n hn' X' F' φ' hM) (suc i) gC)) ((R2E.Sp.AtD.A.Bg.BS.pr k n hn' X' F' φ' hM) i gU) ((R2E.Sp.AtD.A.Sm.BS.pr k n hn' X' F' φ' hM) i gL) (fst λU))) coh))
            ∙ ap (tr (λ z → (GlH.Sp.AtD.AtL.XC.T.R.N.⟦_⟧Cᴺ k n hn' X' F' φ' hM t p w nIc nIT) (Γₖ i) (fst (fst ((GlH.Sp.AtD.AtL.XC.TR.can k n hn' X' F' φ' hM t p w nIc nIT) (suc i) gL ((GlH.Sp.AtD.AtL.Lpt k n hn' X' F' φ' hM t p w nIc nIT) (suc i) gU gL λU)))) (fst (snd z))) ((R.Sp.AtD.AtL.relocC k n hn' X' F' φ' hM t p w nIc nIT) i ((GlH.Sp.AtD.AtL.XC.T.Bb.pr k n hn' X' F' φ' hM t p w nIc nIT) i ((R2E.Sp.AtD.A.Sm.B⊤.pr k n hn' X' F' φ' hM) (suc i) gC)) (ap ((GlH.Sp.AtD.AtL.Cpt k n hn' X' F' φ' hM t p w nIc nIT) i ((R2E.Sp.AtD.A.Sm.B⊤.pr k n hn' X' F' φ' hM) i ((R2E.Sp.AtD.A.Sm.B⊤.pr k n hn' X' F' φ' hM) (suc i) gC)) ((R2E.Sp.AtD.A.Bg.BS.pr k n hn' X' F' φ' hM) i gU) ((R2E.Sp.AtD.A.Sm.BS.pr k n hn' X' F' φ' hM) i gL) (fst λU)) ε₀) (fst (fst (fst ((GlH.Sp.AtD.AtL.XC.T.invN k n hn' X' F' φ' hM t p w nIc nIT) (suc i) ((R2E.Sp.AtD.A.Sm.B⊤.pr k n hn' X' F' φ' hM) (suc i) gC) gL ((GlH.Sp.AtD.AtL.Cpt k n hn' X' F' φ' hM t p w nIc nIT) (suc i) ((R2E.Sp.AtD.A.Sm.B⊤.pr k n hn' X' F' φ' hM) (suc i) gC) gU gL λU σ)))) , fst (snd (fst ((GlH.Sp.AtD.AtL.XC.T.invN k n hn' X' F' φ' hM t p w nIc nIT) (suc i) ((R2E.Sp.AtD.A.Sm.B⊤.pr k n hn' X' F' φ' hM) (suc i) gC) gL ((GlH.Sp.AtD.AtL.Cpt k n hn' X' F' φ' hM t p w nIc nIT) (suc i) ((R2E.Sp.AtD.A.Sm.B⊤.pr k n hn' X' F' φ' hM) (suc i) gC) gU gL λU σ))))))) ((GlH.Sp.AtD.AtL.stepLc k n hn' X' F' φ' hM t p w nIc nIT) i ((R2E.Sp.AtD.A.Sm.B⊤.pr k n hn' X' F' φ' hM) (suc i) gC) gU gL λU σ)

        -- The step at the normal form.
        NFStep′ : (i : ℕᵉ) (g : (R2E.Sp.AtD.A.Bg.B⊤.G k n hn' X' F' φ' hM) (suc (suc i))) (gU : (R2E.Sp.AtD.A.Bg.BS.G k n hn' X' F' φ' hM) (suc i)) (λU : (R2E.Sp.AtD.A.Bg.TS.Pc k n hn' X' F' φ' hM) (suc i) gU) (gC : (R2E.Sp.AtD.A.Sm.B⊤.G k n hn' X' F' φ' hM) (suc (suc i))) (gL : (R2E.Sp.AtD.A.Sm.BS.G k n hn' X' F' φ' hM) (suc i)) (μ : (R.Sp.AtD.AtL.AtB.Tops k n hn' X' F' φ' hM t p w nIc nIT cs cb λb) (suc i) g gU λU gC gL) → fst (NFE′ (suc i) g gU λU gC gL μ) ≡ (EH i ((R2E.Sp.AtD.A.Sm.B⊤.pr k n hn' X' F' φ' hM) (suc i) gC) ((R2E.Sp.AtD.A.Bg.BS.pr k n hn' X' F' φ' hM) i gU) ((R2E.Sp.AtD.A.Sm.BS.pr k n hn' X' F' φ' hM) i gL) (fst λU) (fst (fst μ)) (fst (fst μ)) refl)
        NFStep′ i g gU λU gC gL μ = StepV′ i g gU λU gC gL μ (fst μ) refl refl refl

        opaque
          unfolding KK9.Sp.AtD.AtL.AtB.LcStep′T KK9.Sp.AtD.AtL.AtB.LcStep′

          -- The level step commutes with the normal forms (a Set-valued
          -- body; GivenWedges.Step02.NF2.two at the tower).
          Two′T : (i : ℕᵉ) (g : (R2E.Sp.AtD.A.Bg.B⊤.G k n hn' X' F' φ' hM) (suc (suc i))) (gU : (R2E.Sp.AtD.A.Bg.BS.G k n hn' X' F' φ' hM) (suc i)) (λU : (R2E.Sp.AtD.A.Bg.TS.Pc k n hn' X' F' φ' hM) (suc i) gU) (gC : (R2E.Sp.AtD.A.Sm.B⊤.G k n hn' X' F' φ' hM) (suc (suc i))) (gL : (R2E.Sp.AtD.A.Sm.BS.G k n hn' X' F' φ' hM) (suc i)) (μ : (R.Sp.AtD.AtL.AtB.Tops k n hn' X' F' φ' hM t p w nIc nIT cs cb λb) (suc i) g gU λU gC gL) → Set
          Two′T i g gU λU gC gL μ = (KK9.Sp.AtD.AtL.AtB.LcStep′ k n hn' X' F' φ' hM t p w nIc nIT cs cb λb) i g gU λU gC gL μ ∙ LcNF′ i ((R2E.Sp.AtD.A.Bg.B⊤.pr k n hn' X' F' φ' hM) (suc i) g) ((R2E.Sp.AtD.A.Bg.BS.pr k n hn' X' F' φ' hM) i gU) (fst λU) ((R2E.Sp.AtD.A.Sm.B⊤.pr k n hn' X' F' φ' hM) (suc i) gC) ((R2E.Sp.AtD.A.Sm.BS.pr k n hn' X' F' φ' hM) i gL) (fst (fst μ) , fst (snd μ)) ≡ ap fst (LcNF′ (suc i) g gU λU gC gL μ) ∙ NFStep′ i g gU λU gC gL μ
