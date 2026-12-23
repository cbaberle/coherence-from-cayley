{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- The two naturality relations out of the small cone, along c → T and
-- c → T′, in the exact form that Tower.State asks for.
--
--   bridgeC-fst  Setup.PackageHomotopy.Bridge.bridgeC commutes with the
--            context projection (homotopy induction; at refl both sides are
--            the identity by bridgeC-β), generic;
--   ec2      the WG side's relocated c → T edge (Tower.Step19.eCWᵒ) is
--            Ec2 on the nose; its level step is Tower.Step19.eCW-step
--            (stated as the body of the opaque StepW);
--   ec3, ec3-step   the HX side's relocated c → T′ edge
--            (Tower.Step18.eCTᵒ) moved along hc (Setup.Vertices.cellsC)
--            is Ec3; its step from eCTᵒ-stepC and bridgeC-fst.
------------------------------------------------------------------------

module Cayley.Comparison.Cube.Tower.Step20 where

open import Cayley.Foundations.Prelude
open import Cayley.Instances.SemiSimplicialTypes using (_<_ ; fzero ; Δ₊)
open import Cayley.Comparison.CayleySide.TruncatedData using (Ob)
open import Cayley.Correctness.Translation.Words using (ℕᵉ ; suc)
open import Cayley.Correctness.Translation.Levels using (Γₖ ; Aₖ)
import Cayley.Comparison.CayleySide.TruncatedTypes as SL
import Cayley.Recursion.Step as RCo
import Cayley.Comparison.Assembly.ConePeeling as ConePeeling
import Cayley.Comparison.Assembly.ConeGraphs as ConeGraphs
import Cayley.Comparison.Cube.Agreement.Main as Ag
import Cayley.Comparison.Cube.Tower.State as S
import Cayley.Comparison.Cube.Setup.Vertices as BrC
import Cayley.Comparison.Naturality.SecondPeel.LabelConeGlue as Gl
import Cayley.Comparison.Naturality.SecondPeel.LabelConeTower as Tw
import Cayley.Comparison.Naturality.SecondPeel.BigConeGlue as GlH
import Cayley.Comparison.Naturality.SecondPeel.BigConeTower as HT
import Cayley.Comparison.Cube.Tower.Step15 as R
import Cayley.Comparison.Cube.Tower.Step18 as R2E
import Cayley.Comparison.Cube.Tower.Step19 as W
open import Cayley.Correctness.Syntax.Base using (module Syntax)
open Syntax using (Con ; Ty ; _▷_)
open import Cayley.Comparison.Naturality.Relation using (module NatI)
open import Cayley.Comparison.Cube.Setup.PackageHomotopy using (module Bridge ; hind)

------------------------------------------------------------------------
-- The bridge commutes with the context projection, by homotopy
-- induction (at the trivial homotopy both sides are the identity,
-- Bridge.bridgeC-β).

module _ {A₀ B₀ : Set} (HA : A₀ → A₀ → Set) (HB : B₀ → B₀ → Set)
         (mA : (a b c : A₀) → HA b c → HA a b → HA a c) (mB : (a b c : B₀) → HB b c → HB a b → HB a c)
         {f : A₀ → B₀} (Sr : Bridge.Rel HA HB mA mB f) (Smr : Bridge.Clo HA HB mA mB f Sr) where

  bridgeC-fst : (f' : A₀ → B₀) (h : f ~ f') (Γ : Con) (A' : Ty Γ)
                {γ₁ : NatI.I₁.⟦_⟧C f HA HB mA mB Sr Smr (Γ ▷ A')} {γ₂ : NatI.I₂.⟦_⟧C f HA HB mA mB Sr Smr (Γ ▷ A')}
                (r : NatI.⟦_⟧Cᴺ f HA HB mA mB Sr Smr (Γ ▷ A') γ₁ γ₂)
              → fst (Bridge.bridgeC HA HB mA mB Sr Smr f' h (Γ ▷ A') r) ≡ Bridge.bridgeC HA HB mA mB Sr Smr f' h Γ (fst r)
  bridgeC-fst f' h Γ A' {γ₁} {γ₂} r =
    hind (λ f'' h' → fst (Bridge.bridgeC HA HB mA mB Sr Smr f'' h' (Γ ▷ A') r) ≡ Bridge.bridgeC HA HB mA mB Sr Smr f'' h' Γ (fst r))
         (ap fst (Bridge.bridgeC-β HA HB mA mB Sr Smr (Γ ▷ A') r) ∙ sym (Bridge.bridgeC-β HA HB mA mB Sr Smr Γ (fst r)))
         f' h

module Sp (k : ℕᵉ) where

  open ConePeeling k using (M)

  module AtD (n : ℕ) (hn' : suc M < n) (X' : Ob (suc M) → Set)
    (F' : (a b : Ob (suc M)) → SL.Δ≤ (suc M) a b → RCo.Fam (Ob (suc M)) (λ a _ → X' a) a b)
    (φ' : (a b c : Ob (suc M)) (g : SL.Δ≤ (suc M) b c) (f : SL.Δ≤ (suc M) a b)
        → F' a c (SL.Δ≤-comp (suc M) a b c g f)
        ≡ RCo.famcomp (Ob (suc M)) (λ a _ → X' a) a b c (F' b c g) (F' a b f)) where

    module A = ConePeeling.AtData k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')

    module AtL (t : A.Sm.Ftop) (p : A.Sm.φtop t)
               (w : (θ : Δ₊ (suc M) n) → Σ (X' fzero) (A.Qθ θ t))
               (θ : Δ₊ (suc M) n)
               (nIc : (a : Ob (suc M)) → ConeGraphs.Gr M n a fzero → ⊥)
               (nIU : (a : Ob (suc M)) → ConeGraphs.Gr M (suc M) a fzero → ⊥)
               (nIT : (a : Ob (suc (suc M))) → ConeGraphs.Gr (suc M) n a fzero → ⊥) where

      module AtC (cs : (π : A.Sm.AtTop.T⊤.Pc t p k (A.Sm.B⊤.pr k A.Sm.g⊤)) → isContr (A.Sm.AtTop.T⊤.Rest t p k A.Sm.g⊤ π))
                 (cz : (π : A.Tp.AtTop.T⊤.Pc (ConePeeling.AtData.Ftx k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') (fst (w θ))) (ConePeeling.AtData.φtx k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') (fst (w θ))) k (A.Tp.B⊤.pr k A.Tp.g⊤)) → isContr (A.Tp.AtTop.T⊤.Rest (ConePeeling.AtData.Ftx k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') (fst (w θ))) (ConePeeling.AtData.φtx k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') (fst (w θ))) k A.Tp.g⊤ π))
                 (cb : (π : A.Bg.AtTop.T⊤.Pc (GlH.Sp.AtD.AtL.t' k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (GlH.Sp.AtD.AtL.p' k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc k) (A.Bg.B⊤.pr (suc k) A.Bg.g⊤))
                       → isContr (A.Bg.AtTop.T⊤.Rest (GlH.Sp.AtD.AtL.t' k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (GlH.Sp.AtD.AtL.p' k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc k) A.Bg.g⊤ π))
                 (λb : A.Bg.TS.Pc (suc k) A.Bg.gs) where

        -- c → T (the WG side) is Ec2 on the nose.
        ec2 : (j : ℕᵉ) (g : (Tw.Sp.AtD.AtTh.AtL.G.V.BTT.G k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p θ (ConePeeling.AtData.Ftx k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') (fst (w θ))) (ConePeeling.AtData.φtx k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') (fst (w θ))) (snd (w θ)) nIc nIU cs cz (HT.Sp.AtD.AtL.AtB.λs k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT cs cb λb)) (suc j)) (gU : A.Tp.B⊤.G j) (gC : A.Sm.B⊤.G (suc j)) (gL : A.Tp.BS.G j) (λ' : A.Tp.TS.Pc j gL) (τ : (Tw.Sp.AtD.AtTh.AtL.G.Tu k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p θ (ConePeeling.AtData.Ftx k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') (fst (w θ))) (ConePeeling.AtData.φtx k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') (fst (w θ))) (snd (w θ)) nIc nIU cs cz (HT.Sp.AtD.AtL.AtB.λs k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT cs cb λb)) j ((Tw.Sp.AtD.AtTh.AtL.qOf k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p θ (ConePeeling.AtData.Ftx k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') (fst (w θ))) (ConePeeling.AtData.φtx k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') (fst (w θ))) (snd (w θ)) nIc nIU cs cz (HT.Sp.AtD.AtL.AtB.λs k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT cs cb λb)) j g gU gC gL λ')) (μ : (W.Sp.AtD.AtTh.AtL.TopsW k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p θ (ConePeeling.AtData.Ftx k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') (fst (w θ))) (ConePeeling.AtData.φtx k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') (fst (w θ))) (snd (w θ)) nIc nIU cs cz (HT.Sp.AtD.AtL.AtB.λs k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT cs cb λb)) j g gU gC gL λ' τ)
            → (S.Sp.AtD.AtL.Ec2 k n hn' X' F' φ' t p w θ nIc nIU nIT) (Γₖ j) (fst ((Gl.Sp.AtD.AtTh.XC.canB k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p θ (ConePeeling.AtData.Ftx k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') (fst (w θ))) (ConePeeling.AtData.φtx k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') (fst (w θ))) (snd (w θ)) nIc nIU) j (A.Sm.B⊤.pr j gC) ((Gl.Sp.AtD.AtTh.Cpt k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p θ (ConePeeling.AtData.Ftx k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') (fst (w θ))) (ConePeeling.AtData.φtx k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') (fst (w θ))) (snd (w θ)) nIc nIU) j (A.Sm.B⊤.pr j gC) gL λ' (fst μ)))) ((W.Sp.AtD.AtTh.AtL.TpW k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p θ (ConePeeling.AtData.Ftx k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') (fst (w θ))) (ConePeeling.AtData.φtx k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') (fst (w θ))) (snd (w θ)) nIc nIU cs cz (HT.Sp.AtD.AtL.AtB.λs k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT cs cb λb)) j g gU gC gL λ' τ μ)
        ec2 j g gU gC gL λ' τ μ = (W.Sp.AtD.AtTh.AtL.eCWᵒ k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p θ (ConePeeling.AtData.Ftx k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') (fst (w θ))) (ConePeeling.AtData.φtx k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') (fst (w θ))) (snd (w θ)) nIc nIU cs cz (HT.Sp.AtD.AtL.AtB.λs k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT cs cb λb)) j g gU gC gL λ' τ μ

        -- c → T′ (the HX side), moved along hc: Ec3.
        ec3 : (j : ℕᵉ) (g : A.Bg.B⊤.G (suc j)) (gU : A.Bg.BS.G j) (λU : A.Bg.TS.Pc j gU) (gC : A.Sm.B⊤.G (suc j)) (gL : A.Sm.BS.G j) (μ : (R.Sp.AtD.AtL.AtB.Tops k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT cs cb λb) j g gU λU gC gL)
            → (S.Sp.AtD.AtL.Ec3 k n hn' X' F' φ' t p w θ nIc nIU nIT) (Γₖ j) (fst ((GlH.Sp.AtD.AtL.XC.canB k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) j (A.Sm.B⊤.pr j gC) ((GlH.Sp.AtD.AtL.Cpt k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) j (A.Sm.B⊤.pr j gC) gU gL λU (fst μ)))) ((R.Sp.AtD.AtL.AtB.T'p k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT cs cb λb) j g gU λU gC gL μ)
        ec3 j g gU λU gC gL μ = (BrC.Sp.AtD.AtL.cellsC k n hn' X' F' φ' t p w θ nIc nIU nIT) (Γₖ j) ((R2E.Sp.AtD.AtL.AtB.eCTᵒ k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT cs cb λb) j g gU λU gC gL μ)

        ec3-step : (i : ℕᵉ) (g : A.Bg.B⊤.G (suc (suc i))) (gU : A.Bg.BS.G (suc i)) (λU : A.Bg.TS.Pc (suc i) gU) (gC : A.Sm.B⊤.G (suc (suc i))) (gL : A.Sm.BS.G (suc i)) (μ : (R.Sp.AtD.AtL.AtB.Tops k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT cs cb λb) (suc i) g gU λU gC gL)
                 → fst (ec3 (suc i) g gU λU gC gL μ)
                   ≡ ec3 i (A.Bg.B⊤.pr (suc i) g) (A.Bg.BS.pr i gU) (fst λU) (A.Sm.B⊤.pr (suc i) gC) (A.Sm.BS.pr i gL) (fst (fst μ) , fst (snd μ))
        ec3-step i g gU λU gC gL μ =
            bridgeC-fst (S.Sp.AtD.AtL.Hc k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.HT' k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.mc k n hn' X' F' φ' t p w θ nIc nIU nIT) (S.Sp.AtD.AtL.mT' k n hn' X' F' φ' t p w θ nIc nIU nIT) (BrC.Sp.AtD.AtL.SJ k n hn' X' F' φ' t p w θ nIc nIU nIT) (BrC.Sp.AtD.AtL.SJm k n hn' X' F' φ' t p w θ nIc nIU nIT)
              (BrC.Sp.AtD.AtL.ιcT' k n hn' X' F' φ' t p w θ nIc nIU nIT) (BrC.Sp.AtD.AtL.hc k n hn' X' F' φ' t p w θ nIc nIU nIT) (Γₖ i) (Aₖ i) ((R2E.Sp.AtD.AtL.AtB.eCTᵒ k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT cs cb λb) (suc i) g gU λU gC gL μ)
          ∙ ap ((BrC.Sp.AtD.AtL.cellsC k n hn' X' F' φ' t p w θ nIc nIU nIT) (Γₖ i)) ((R2E.Sp.AtD.AtL.AtB.eCTᵒ-stepC k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT cs cb λb) i g gU λU gC gL μ)
