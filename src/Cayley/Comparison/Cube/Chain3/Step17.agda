{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- At the cube's point, the paths in the two spellings of β's level step
-- agree.
--
--   jqPL, jq₀PL, jcqPL, je₀PL   Gen's q₁, q0z, ηᵒ-coh and e0c against
--             V's ηX, ηX₀, ηX-coh and the (R2) tower's εT at level i, by
--             refl (each under 1 s: the point junctions of
--             Chain3.Step16 reduce to refl first);
--   kE, ptE   Gen's ε-path (Chain3.Step13's iE₁) against the (R2) tower's
--             εT, at a VARIABLE level, and the names of Chain3.Step14
--             against those of Chain3.Step13 at suc i;
--   je₁PL     the e₁ junction, ptE ∙ kE (suc i) (by refl at the cube's
--             point it costs 59 s).
------------------------------------------------------------------------

module Cayley.Comparison.Cube.Chain3.Step17 where

open import Cayley.Foundations.Prelude
open import Cayley.Instances.SemiSimplicialTypes using (_<_ ; fzero ; Δ₊)
open import Cayley.Comparison.CayleySide.TruncatedData using (Ob)
open import Cayley.Correctness.Translation.Words using (ℕᵉ ; suc)
import Cayley.Comparison.CayleySide.TruncatedTypes as SL
import Cayley.Recursion.Step as RCo
import Cayley.Comparison.Assembly.ConePeeling as ConePeeling
import Cayley.Comparison.Assembly.ConeGraphs as ConeGraphs
import Cayley.Comparison.Cube.Setup.Vertices as BrC
import Cayley.Comparison.Naturality.SecondPeel.BigConeGlue as GlH
import Cayley.Comparison.Naturality.TopParts.Invariant as R2WI
import Cayley.Comparison.Cube.Tower.Step24 as V
import Cayley.Comparison.Cube.Chain3.Step14 as R1
import Cayley.Comparison.Cube.Chain3.Step09 as J0
import Cayley.Comparison.Cube.Chain3.Step04 as S
import Cayley.Comparison.Cube.Chain3.Step16 as P4
import Cayley.Comparison.Cube.Chain3.Step15 as R2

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

      TjqPL : (i : ℕᵉ) (gU : (GlH.Sp.AtD.AtL.XB.T.Bb.G k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc i)) (gL : (GlH.Sp.AtD.AtL.XB.T.Bs.G k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc i)) (λU : (GlH.Sp.AtD.AtL.XB.T.Tb.Pc k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc i) gU) → Set
      TjqPL i gU gL λU = (S.Sp.AtD.AtL.TJq k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL ((P4.Sp.AtD.AtL.jμPL k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL λU) ((P4.Sp.AtD.AtL.jBPL k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL λU) ((P4.Sp.AtD.AtL.jRBPL k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL λU) ((P4.Sp.AtD.AtL.jπPL k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL λU) ((V.Sp.AtD.AtL.ηX k n hn' X' F' φ' t p w θ nIc nIU nIT) (suc i) gU gL λU) ((R1.Sp.AtD.AtL.G.iq₁ k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL λU)

      jqPL : (i : ℕᵉ) (gU : (GlH.Sp.AtD.AtL.XB.T.Bb.G k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc i)) (gL : (GlH.Sp.AtD.AtL.XB.T.Bs.G k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc i)) (λU : (GlH.Sp.AtD.AtL.XB.T.Tb.Pc k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc i) gU) → TjqPL i gU gL λU
      jqPL i gU gL λU = refl

      Tjq₀PL : (i : ℕᵉ) (gU : (GlH.Sp.AtD.AtL.XB.T.Bb.G k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc i)) (gL : (GlH.Sp.AtD.AtL.XB.T.Bs.G k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc i)) (λU : (GlH.Sp.AtD.AtL.XB.T.Tb.Pc k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc i) gU) → Set
      Tjq₀PL i gU gL λU = (S.Sp.AtD.AtL.TJq₀ k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL ((P4.Sp.AtD.AtL.jμPL k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL λU) ((P4.Sp.AtD.AtL.jBPL k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL λU) ((P4.Sp.AtD.AtL.jRBPL k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL λU) ((P4.Sp.AtD.AtL.jπPL k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL λU) ((V.Sp.AtD.AtL.ηX₀ k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL λU) ((R1.Sp.AtD.AtL.G.q0z k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL ((R1.Sp.AtD.AtL.G.πs k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL λU) λU ((R1.Sp.AtD.AtL.G.iM k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL λU) ((R1.Sp.AtD.AtL.G.iq₀ k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL λU))

      jq₀PL : (i : ℕᵉ) (gU : (GlH.Sp.AtD.AtL.XB.T.Bb.G k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc i)) (gL : (GlH.Sp.AtD.AtL.XB.T.Bs.G k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc i)) (λU : (GlH.Sp.AtD.AtL.XB.T.Tb.Pc k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc i) gU) → Tjq₀PL i gU gL λU
      jq₀PL i gU gL λU = refl

      Tje₀PL : (i : ℕᵉ) (gU : (GlH.Sp.AtD.AtL.XB.T.Bb.G k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc i)) (gL : (GlH.Sp.AtD.AtL.XB.T.Bs.G k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc i)) (λU : (GlH.Sp.AtD.AtL.XB.T.Tb.Pc k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc i) gU) → Set
      Tje₀PL i gU gL λU = (S.Sp.AtD.AtL.TJe₀ k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL ((P4.Sp.AtD.AtL.jμPL k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL λU) ((P4.Sp.AtD.AtL.jBPL k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL λU) ((P4.Sp.AtD.AtL.jRBPL k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL λU) ((P4.Sp.AtD.AtL.jπPL k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL λU) ((P4.Sp.AtD.AtL.ζ₀PL k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL λU) ((R1.Sp.AtD.AtL.G.e0c k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL ((R1.Sp.AtD.AtL.G.πs k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL λU) λU ((R1.Sp.AtD.AtL.G.iM k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL λU))

      je₀PL : (i : ℕᵉ) (gU : (GlH.Sp.AtD.AtL.XB.T.Bb.G k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc i)) (gL : (GlH.Sp.AtD.AtL.XB.T.Bs.G k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc i)) (λU : (GlH.Sp.AtD.AtL.XB.T.Tb.Pc k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc i) gU) → Tje₀PL i gU gL λU
      je₀PL i gU gL λU = refl

      TjcqPL : (i : ℕᵉ) (gU : (GlH.Sp.AtD.AtL.XB.T.Bb.G k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc i)) (gL : (GlH.Sp.AtD.AtL.XB.T.Bs.G k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc i)) (λU : (GlH.Sp.AtD.AtL.XB.T.Tb.Pc k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc i) gU) → Set
      TjcqPL i gU gL λU = (S.Sp.AtD.AtL.TJcq k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL ((P4.Sp.AtD.AtL.jμPL k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL λU) ((P4.Sp.AtD.AtL.jBPL k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL λU) ((P4.Sp.AtD.AtL.jRBPL k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL λU) ((P4.Sp.AtD.AtL.jπPL k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL λU) ((V.Sp.AtD.AtL.ηX-coh k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL λU) (jqPL i gU gL λU) (jq₀PL i gU gL λU) ((R1.Sp.AtD.AtL.G.icq k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL λU)

      jcqPL : (i : ℕᵉ) (gU : (GlH.Sp.AtD.AtL.XB.T.Bb.G k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc i)) (gL : (GlH.Sp.AtD.AtL.XB.T.Bs.G k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc i)) (λU : (GlH.Sp.AtD.AtL.XB.T.Tb.Pc k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc i) gU) → TjcqPL i gU gL λU
      jcqPL i gU gL λU = refl

      -- The level-(suc i) ε-path, Gen's against the (R2) tower's, at a
      -- variable level.
      kE : (j : ℕᵉ) (gU : (GlH.Sp.AtD.AtL.XB.T.Bb.G k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) j) (gL : (GlH.Sp.AtD.AtL.XB.T.Bs.G k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) j) (λU : (GlH.Sp.AtD.AtL.XB.T.Tb.Pc k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) j gU) → _≡_ {A = _} (ap fst ((R2.Sp.AtD.AtL.G1.iE₁ k n hn' X' F' φ' t p w θ nIc nIU nIT) j gU gL λU λU)) (ap fst ((R2WI.AtX.RX.εT k X' F' φ' (λ _ → nIU)) j gU gL ((J0.Sp.AtD.AtL.μv k n hn' X' F' φ' t p w θ nIc nIU nIT) j gU gL λU)))
      kE j gU gL λU = refl

      -- R1's Gen names against R0.F1's at suc i.
      ptE : (i : ℕᵉ) (gU : (GlH.Sp.AtD.AtL.XB.T.Bb.G k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc i)) (gL : (GlH.Sp.AtD.AtL.XB.T.Bs.G k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc i)) (λU : (GlH.Sp.AtD.AtL.XB.T.Tb.Pc k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc i) gU) → _≡_ {A = _} (ap fst ((R1.Sp.AtD.AtL.G.iE₁ k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL λU)) (ap fst ((R2.Sp.AtD.AtL.G1.iE₁ k n hn' X' F' φ' t p w θ nIc nIU nIT) (suc i) gU gL λU λU))
      ptE i gU gL λU = refl

      Tje₁PL : (i : ℕᵉ) (gU : (GlH.Sp.AtD.AtL.XB.T.Bb.G k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc i)) (gL : (GlH.Sp.AtD.AtL.XB.T.Bs.G k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc i)) (λU : (GlH.Sp.AtD.AtL.XB.T.Tb.Pc k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc i) gU) → Set
      Tje₁PL i gU gL λU = (S.Sp.AtD.AtL.TJe₁ k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL ((P4.Sp.AtD.AtL.jμPL k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL λU) ((P4.Sp.AtD.AtL.jBPL k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL λU) ((P4.Sp.AtD.AtL.jRBPL k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL λU) ((P4.Sp.AtD.AtL.jπPL k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL λU) ((P4.Sp.AtD.AtL.ζ₁PL k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL λU) (ap fst ((R1.Sp.AtD.AtL.G.iE₁ k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL λU))

      je₁PL : (i : ℕᵉ) (gU : (GlH.Sp.AtD.AtL.XB.T.Bb.G k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc i)) (gL : (GlH.Sp.AtD.AtL.XB.T.Bs.G k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc i)) (λU : (GlH.Sp.AtD.AtL.XB.T.Tb.Pc k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc i) gU) → Tje₁PL i gU gL λU
      je₁PL i gU gL λU = ptE i gU gL λU ∙ kE (suc i) gU gL λU
