{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- The level step of the bridge β, at every level and every point of the
-- cube.
--
--   instC   A4.inst retyped once to β's path type (12 s);
--   bF, shF ap f of β against ap f of the bridge at Chain3.Step15's
--           G1 names, refl at a VARIABLE level for any f out of β's
--           relation type; bF is elaborated on its own, so that its
--           endpoints are spelled by the bridge's type.  At suc i with
--           f := fst this crosses between β's spelling of ap fst's
--           endpoints and the bridge's, which by refl at suc i runs past
--           100 s;
--   jL, jR  instC's sides are BetaS's (jL: shF, then the bridge at G1's
--           names against Gen's, 14 s; jR: refl, 25 s);
--   betaS   jL ∙ instC ∙ jR, all at β's path type.
------------------------------------------------------------------------

module Cayley.Comparison.Cube.Chain3.Step21 where

open import Cayley.Foundations.Prelude
open import Cayley.Instances.SemiSimplicialTypes using (_<_ ; fzero ; Δ₊)
open import Cayley.Comparison.CayleySide.TruncatedData using (Ob)
open import Cayley.Correctness.Translation.Words using (ℕᵉ ; suc)
open import Cayley.Correctness.Translation.Levels using (Γₖ)
import Cayley.Comparison.CayleySide.TruncatedTypes as SL
import Cayley.Recursion.Step as RCo
import Cayley.Comparison.Assembly.ConePeeling as ConePeeling
import Cayley.Comparison.Assembly.ConeGraphs as ConeGraphs
import Cayley.Comparison.Cube.Setup.Vertices as BrC
import Cayley.Comparison.Naturality.SecondPeel.BigConeGlue as GlH
import Cayley.Comparison.Naturality.TopParts.Invariant as R2WI
import Cayley.Comparison.Cube.Tower.Step24 as V
import Cayley.Comparison.Cube.Chain3.Step01 as P1
import Cayley.Comparison.Cube.Chain3.Step14 as R1
import Cayley.Comparison.Cube.Chain3.Step04 as S
import Cayley.Comparison.Cube.Chain3.Step16 as P4
import Cayley.Comparison.Cube.Chain3.Step17 as P5
import Cayley.Comparison.Cube.Chain3.Step18 as P6
import Cayley.Comparison.Cube.Chain3.Step15 as R2
import Cayley.Comparison.Cube.Chain3.Step05 as A0
open A0 using (TyOf)
import Cayley.Comparison.Cube.Chain3.Step08 as A3
open A3 using (PathOf)
import Cayley.Comparison.Cube.Chain3.Step19 as A4
import Cayley.Comparison.Cube.Chain3.Step20 as A5

module Sp (k : ℕᵉ) where

  open ConePeeling k using (M)

  module AtD (n : ℕ) (hn' : suc M < n) (X' : Ob (suc M) → Set)
    (F' : (a b : Ob (suc M)) → SL.Δ≤ (suc M) a b → RCo.Fam (Ob (suc M)) (λ a _ → X' a) a b)
    (φ' : (a b c : Ob (suc M)) (g : SL.Δ≤ (suc M) b c) (f : SL.Δ≤ (suc M) a b)
        → F' a c (SL.Δ≤-comp (suc M) a b c g f)
        ≡ RCo.famcomp (Ob (suc M)) (λ a _ → X' a) a b c (F' b c g) (F' a b f)) where

    module AtL (t : ConePeeling.AtData.Sm.Ftop k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ'))
               (p : ConePeeling.AtData.Sm.φtop k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t)
               (w : (θ : Δ₊ (suc M) n) → Σ (X' fzero) (ConePeeling.AtData.Qθ k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') θ t))
               (θ : Δ₊ (suc M) n)
               (nIc : (a : Ob (suc M)) → ConeGraphs.Gr M n a fzero → ⊥)
               (nIU : (a : Ob (suc M)) → ConeGraphs.Gr M (suc M) a fzero → ⊥)
               (nIT : (a : Ob (suc (suc M))) → ConeGraphs.Gr (suc M) n a fzero → ⊥) where

      -- The instance, retyped once to the stated path type (that of
      -- ap fst of β one level up); its endpoints left to inference.
      instC : (i : ℕᵉ) (gU : (GlH.Sp.AtD.AtL.XB.T.Bb.G k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc i)) (gL : (GlH.Sp.AtD.AtL.XB.T.Bs.G k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc i)) (λU : (GlH.Sp.AtD.AtL.XB.T.Tb.Pc k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc i) gU) → _≡_ {A = PathOf (ap fst ((P1.Sp.AtD.AtL.shLU' k n hn' X' F' φ' t p w θ nIc nIU nIT) (suc i) gU gL λU))} ((A3.Sp.AtD.AtL.LZ k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL ((P4.Sp.AtD.AtL.jμPL k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL λU) ((P4.Sp.AtD.AtL.jBPL k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL λU) ((P4.Sp.AtD.AtL.jRBPL k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL λU) ((P4.Sp.AtD.AtL.jπPL k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL λU) ((V.Sp.AtD.AtL.ηX k n hn' X' F' φ' t p w θ nIc nIU nIT) (suc i) gU gL λU) ((V.Sp.AtD.AtL.ηX₀ k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL λU) ((V.Sp.AtD.AtL.ηX-coh k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL λU) ((P4.Sp.AtD.AtL.ζ₁PL k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL λU) ((P4.Sp.AtD.AtL.ζ₀PL k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL λU) ((P4.Sp.AtD.AtL.cohPL k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL λU) ((P5.Sp.AtD.AtL.jqPL k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL λU) ((P5.Sp.AtD.AtL.je₁PL k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL λU) ((P5.Sp.AtD.AtL.jq₀PL k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL λU) ((P5.Sp.AtD.AtL.jcqPL k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL λU) ((P5.Sp.AtD.AtL.je₀PL k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL λU) ((P6.Sp.AtD.AtL.jcePL k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL λU) ((R1.Sp.AtD.AtL.G.iH₁ k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL λU)) ((A3.Sp.AtD.AtL.RZ k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL ((P4.Sp.AtD.AtL.jμPL k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL λU) ((P4.Sp.AtD.AtL.jBPL k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL λU) ((P4.Sp.AtD.AtL.jRBPL k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL λU) ((P4.Sp.AtD.AtL.jπPL k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL λU) ((V.Sp.AtD.AtL.ηX k n hn' X' F' φ' t p w θ nIc nIU nIT) (suc i) gU gL λU) ((V.Sp.AtD.AtL.ηX₀ k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL λU) ((V.Sp.AtD.AtL.ηX-coh k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL λU) ((P4.Sp.AtD.AtL.ζ₁PL k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL λU) ((P4.Sp.AtD.AtL.ζ₀PL k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL λU) ((P4.Sp.AtD.AtL.cohPL k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL λU) ((P5.Sp.AtD.AtL.jqPL k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL λU) ((P5.Sp.AtD.AtL.je₁PL k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL λU) ((P5.Sp.AtD.AtL.jq₀PL k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL λU) ((P5.Sp.AtD.AtL.jcqPL k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL λU) ((P5.Sp.AtD.AtL.je₀PL k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL λU) ((P6.Sp.AtD.AtL.jcePL k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL λU) ((R1.Sp.AtD.AtL.G.H0z k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL ((R1.Sp.AtD.AtL.G.πs k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL λU) λU ((R1.Sp.AtD.AtL.G.iM k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL λU) ((R1.Sp.AtD.AtL.G.iq₀ k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL λU) ((R1.Sp.AtD.AtL.G.iH₀ k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL λU)))
      instC i gU gL λU = (A4.Sp.AtD.AtL.inst k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL λU

      -- ap f of the bridge at R0.F1's names, its endpoints spelled by the
      -- bridge's own type (elaborated on its own, at a variable level).
      bF : (j : ℕᵉ) (gU : (GlH.Sp.AtD.AtL.XB.T.Bb.G k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) j) (gL : (GlH.Sp.AtD.AtL.XB.T.Bs.G k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) j) (λU : (GlH.Sp.AtD.AtL.XB.T.Tb.Pc k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) j gU) {Y : Set} (f : TyOf ((P1.Sp.AtD.AtL.shLU' k n hn' X' F' φ' t p w θ nIc nIU nIT) j gU gL λU) → Y)
         → PathOf (ap f (P1.BridgeA.bridge {(GlH.Sp.AtD.AtL.XB.T.Tb.Pc k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) j gU} {(GlH.Sp.AtD.AtL.XB.T.Ts.Pc k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) j gL} {(GlH.Sp.AtD.AtL.XB.T.Ms.I∫.⟦_⟧C k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (Γₖ j)} {(GlH.Sp.AtD.AtL.XB.T.Mb.I∫.⟦_⟧C k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (Γₖ j)} ((GlH.Sp.AtD.AtL.XB.TR.Part k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) j gL) ((GlH.Sp.AtD.AtL.XB.TR.partC k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) j gL) ((GlH.Sp.AtD.AtL.XB.PartB k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) j gU) ((GlH.Sp.AtD.AtL.XB.partCB k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) j gU) (λ x → fst x) (λ x → fst x) (λ γs γb → (GlH.Sp.AtD.AtL.XB.T.R.N.⟦_⟧Cᴺ k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (Γₖ j) γs γb) ((GlH.Sp.AtD.AtL.XB.ptS k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) j gU gL) (λ π → fst (snd ((GlH.Sp.AtD.AtL.XB.T.invN k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) j gU gL π))) (λ π → fst ((GlH.Sp.AtD.AtL.XB.T.invN k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) j gU gL π)) (λ π → snd (snd ((GlH.Sp.AtD.AtL.XB.T.invN k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) j gU gL π))) {(R2.Sp.AtD.AtL.G1.πs k n hn' X' F' φ' t p w θ nIc nIU nIT) j gU gL λU λU} {λU} ((R2.Sp.AtD.AtL.G1.iq₁ k n hn' X' F' φ' t p w θ nIc nIU nIT) j gU gL λU λU) (ap fst ((R2.Sp.AtD.AtL.G1.iE₁ k n hn' X' F' φ' t p w θ nIc nIU nIT) j gU gL λU λU)) ((R2.Sp.AtD.AtL.G1.iH₁ k n hn' X' F' φ' t p w θ nIc nIU nIT) j gU gL λU λU)))
      bF j gU gL λU f = ap f (P1.BridgeA.bridge {(GlH.Sp.AtD.AtL.XB.T.Tb.Pc k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) j gU} {(GlH.Sp.AtD.AtL.XB.T.Ts.Pc k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) j gL} {(GlH.Sp.AtD.AtL.XB.T.Ms.I∫.⟦_⟧C k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (Γₖ j)} {(GlH.Sp.AtD.AtL.XB.T.Mb.I∫.⟦_⟧C k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (Γₖ j)} ((GlH.Sp.AtD.AtL.XB.TR.Part k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) j gL) ((GlH.Sp.AtD.AtL.XB.TR.partC k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) j gL) ((GlH.Sp.AtD.AtL.XB.PartB k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) j gU) ((GlH.Sp.AtD.AtL.XB.partCB k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) j gU) (λ x → fst x) (λ x → fst x) (λ γs γb → (GlH.Sp.AtD.AtL.XB.T.R.N.⟦_⟧Cᴺ k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (Γₖ j) γs γb) ((GlH.Sp.AtD.AtL.XB.ptS k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) j gU gL) (λ π → fst (snd ((GlH.Sp.AtD.AtL.XB.T.invN k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) j gU gL π))) (λ π → fst ((GlH.Sp.AtD.AtL.XB.T.invN k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) j gU gL π)) (λ π → snd (snd ((GlH.Sp.AtD.AtL.XB.T.invN k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) j gU gL π))) {(R2.Sp.AtD.AtL.G1.πs k n hn' X' F' φ' t p w θ nIc nIU nIT) j gU gL λU λU} {λU} ((R2.Sp.AtD.AtL.G1.iq₁ k n hn' X' F' φ' t p w θ nIc nIU nIT) j gU gL λU λU) (ap fst ((R2.Sp.AtD.AtL.G1.iE₁ k n hn' X' F' φ' t p w θ nIc nIU nIT) j gU gL λU λU)) ((R2.Sp.AtD.AtL.G1.iH₁ k n hn' X' F' φ' t p w θ nIc nIU nIT) j gU gL λU λU))

      -- ap f of β, its endpoints spelled by β's type, is bF (refl, at a
      -- variable level, for any f out of β's relation type).  At suc i and
      -- f := fst this crosses between the two spellings of the endpoints,
      -- which by refl at suc i runs past 100 s.
      shF : (j : ℕᵉ) (gU : (GlH.Sp.AtD.AtL.XB.T.Bb.G k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) j) (gL : (GlH.Sp.AtD.AtL.XB.T.Bs.G k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) j) (λU : (GlH.Sp.AtD.AtL.XB.T.Tb.Pc k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) j gU) {Y : Set} (f : TyOf ((P1.Sp.AtD.AtL.shLU' k n hn' X' F' φ' t p w θ nIc nIU nIT) j gU gL λU) → Y)
          → _≡_ {A = _} (ap f ((P1.Sp.AtD.AtL.shLU' k n hn' X' F' φ' t p w θ nIc nIU nIT) j gU gL λU)) (bF j gU gL λU f)
      shF j gU gL λU f = refl

      -- Its left-hand side is ap fst of β one level up (Chain3.Step15.shF2
      -- at suc i).
      jL : (i : ℕᵉ) (gU : (GlH.Sp.AtD.AtL.XB.T.Bb.G k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc i)) (gL : (GlH.Sp.AtD.AtL.XB.T.Bs.G k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc i)) (λU : (GlH.Sp.AtD.AtL.XB.T.Tb.Pc k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc i) gU) → _≡_ {A = PathOf (ap fst ((P1.Sp.AtD.AtL.shLU' k n hn' X' F' φ' t p w θ nIc nIU nIT) (suc i) gU gL λU))} (ap fst ((P1.Sp.AtD.AtL.shLU' k n hn' X' F' φ' t p w θ nIc nIU nIT) (suc i) gU gL λU)) (S.lhs≡ (instC i gU gL λU))
      jL i gU gL λU = shF (suc i) gU gL λU fst

      -- Its right-hand side is β's in the stated names, qStep for
      -- relUη-step (by refl).
      jR : (i : ℕᵉ) (gU : (GlH.Sp.AtD.AtL.XB.T.Bb.G k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc i)) (gL : (GlH.Sp.AtD.AtL.XB.T.Bs.G k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc i)) (λU : (GlH.Sp.AtD.AtL.XB.T.Tb.Pc k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc i) gU) → _≡_ {A = PathOf (ap fst ((P1.Sp.AtD.AtL.shLU' k n hn' X' F' φ' t p w θ nIc nIU nIT) (suc i) gU gL λU))} (S.rhs≡ (instC i gU gL λU)) (((A5.Sp.AtD.AtL.qStep k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL λU ∙ ap (λ v → (V.Sp.AtD.AtL.relUη k n hn' X' F' φ' t p w θ nIc nIU nIT) i ((GlH.Sp.AtD.AtL.XB.T.Bb.pr k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) i gU) ((GlH.Sp.AtD.AtL.XB.T.Bs.pr k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) i gL) (fst λU) (λ γ → (GlH.Sp.AtD.AtL.XB.T.R.N.⟦_⟧Cᴺ k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (Γₖ i) (fst ((GlH.Sp.AtD.AtL.XB.TR.can k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) i ((GlH.Sp.AtD.AtL.XB.T.Bs.pr k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) i gL) ((GlH.Sp.AtD.AtL.Lpt k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) i ((GlH.Sp.AtD.AtL.XB.T.Bb.pr k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) i gU) ((GlH.Sp.AtD.AtL.XB.T.Bs.pr k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) i gL) (fst λU)))) γ) v) ((R2WI.AtX.RX.relNT-step k X' F' φ' (λ _ → nIU)) i gU gL ((GlH.Sp.AtD.AtL.Lpt k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc i) gU gL λU , snd (fst ((GlH.Sp.AtD.AtL.XB.CP.E k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc i) gU gL ((GlH.Sp.AtD.AtL.XB.T.r1 k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc i) gU gL)) λU)))) ∙ (P1.Sp.AtD.AtL.shLU' k n hn' X' F' φ' t p w θ nIc nIU nIT) i ((GlH.Sp.AtD.AtL.XB.T.Bb.pr k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) i gU) ((GlH.Sp.AtD.AtL.XB.T.Bs.pr k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) i gL) (fst λU) ∙ sym ((GlH.Sp.AtD.AtL.XB.relNBπ-step k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) i gU gL λU))
      jR i gU gL λU = refl

      -- β's level step at the cube's point.
      betaS : (i : ℕᵉ) (gU : (GlH.Sp.AtD.AtL.XB.T.Bb.G k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc i)) (gL : (GlH.Sp.AtD.AtL.XB.T.Bs.G k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc i)) (λU : (GlH.Sp.AtD.AtL.XB.T.Tb.Pc k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc i) gU) → (A5.Sp.AtD.AtL.BetaS k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL λU
      betaS i gU gL λU = jL i gU gL λU ∙ instC i gU gL λU ∙ jR i gU gL λU
