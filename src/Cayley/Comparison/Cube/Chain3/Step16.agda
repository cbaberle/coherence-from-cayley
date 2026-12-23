{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- At the cube's point, the points in the two spellings of β's level step
-- agree.
--
-- For Chain3.Step04's binders at the cube's point (λU; the (R2) small
-- point μv = Chain3.Step09.μv; the points πη, XB.ptB μv, inv E μv and
-- Gen's πs λU):
--
--   jμPL, jBPL, jRBPL, jπPL   the point junctions;
--   ζ₁PL, ζ₀PL, cohPL         the (R2) tower's εT at both levels and
--                              CohR, retyped into the binder families of
--                              Chain3.Step04;
--
-- each by refl at the cube's point, its statement a Set-valued body
-- (T…PL).
------------------------------------------------------------------------

module Cayley.Comparison.Cube.Chain3.Step16 where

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
import Cayley.Comparison.Cube.Chain3.Step03 as Z0
import Cayley.Comparison.Cube.Chain3.Step14 as R1
import Cayley.Comparison.Cube.Chain3.Step09 as J0
import Cayley.Comparison.Cube.Chain3.Step04 as S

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

      TjμPL : (i : ℕᵉ) (gU : (GlH.Sp.AtD.AtL.XB.T.Bb.G k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc i)) (gL : (GlH.Sp.AtD.AtL.XB.T.Bs.G k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc i)) (λU : (GlH.Sp.AtD.AtL.XB.T.Tb.Pc k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc i) gU) → Set
      TjμPL i gU gL λU = (S.Sp.AtD.AtL.TJμ k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL λU ((J0.Sp.AtD.AtL.μv k n hn' X' F' φ' t p w θ nIc nIU nIT) (suc i) gU gL λU)

      jμPL : (i : ℕᵉ) (gU : (GlH.Sp.AtD.AtL.XB.T.Bb.G k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc i)) (gL : (GlH.Sp.AtD.AtL.XB.T.Bs.G k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc i)) (λU : (GlH.Sp.AtD.AtL.XB.T.Tb.Pc k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc i) gU) → TjμPL i gU gL λU
      jμPL i gU gL λU = refl

      TjBPL : (i : ℕᵉ) (gU : (GlH.Sp.AtD.AtL.XB.T.Bb.G k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc i)) (gL : (GlH.Sp.AtD.AtL.XB.T.Bs.G k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc i)) (λU : (GlH.Sp.AtD.AtL.XB.T.Tb.Pc k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc i) gU) → Set
      TjBPL i gU gL λU = (S.Sp.AtD.AtL.TJB k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL ((GlH.Sp.AtD.AtL.XB.ptB k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc i) gU gL ((J0.Sp.AtD.AtL.μv k n hn' X' F' φ' t p w θ nIc nIU nIT) (suc i) gU gL λU)) ((V.Sp.AtD.AtL.πη k n hn' X' F' φ' t p w θ nIc nIU nIT) (suc i) gU gL λU)

      jBPL : (i : ℕᵉ) (gU : (GlH.Sp.AtD.AtL.XB.T.Bb.G k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc i)) (gL : (GlH.Sp.AtD.AtL.XB.T.Bs.G k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc i)) (λU : (GlH.Sp.AtD.AtL.XB.T.Tb.Pc k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc i) gU) → TjBPL i gU gL λU
      jBPL i gU gL λU = refl

      TjRBPL : (i : ℕᵉ) (gU : (GlH.Sp.AtD.AtL.XB.T.Bb.G k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc i)) (gL : (GlH.Sp.AtD.AtL.XB.T.Bs.G k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc i)) (λU : (GlH.Sp.AtD.AtL.XB.T.Tb.Pc k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc i) gU) → Set
      TjRBPL i gU gL λU = (S.Sp.AtD.AtL.TJRB k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL (inv ((R2WI.AtX.RX.CP.E k X' F' φ' (λ _ → nIU)) (suc i) gU gL ((R2WI.AtX.RX.T.r1 k X' F' φ' (λ _ → nIU)) (suc i) gU gL)) ((J0.Sp.AtD.AtL.μv k n hn' X' F' φ' t p w θ nIc nIU nIT) (suc i) gU gL λU)) ((GlH.Sp.AtD.AtL.XB.ptB k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc i) gU gL ((J0.Sp.AtD.AtL.μv k n hn' X' F' φ' t p w θ nIc nIU nIT) (suc i) gU gL λU))

      jRBPL : (i : ℕᵉ) (gU : (GlH.Sp.AtD.AtL.XB.T.Bb.G k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc i)) (gL : (GlH.Sp.AtD.AtL.XB.T.Bs.G k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc i)) (λU : (GlH.Sp.AtD.AtL.XB.T.Tb.Pc k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc i) gU) → TjRBPL i gU gL λU
      jRBPL i gU gL λU = refl

      TjπPL : (i : ℕᵉ) (gU : (GlH.Sp.AtD.AtL.XB.T.Bb.G k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc i)) (gL : (GlH.Sp.AtD.AtL.XB.T.Bs.G k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc i)) (λU : (GlH.Sp.AtD.AtL.XB.T.Tb.Pc k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc i) gU) → Set
      TjπPL i gU gL λU = (Z0.Sp.AtD.AtL.Tq₁ k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL ((R1.Sp.AtD.AtL.G.πs k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL λU) ((V.Sp.AtD.AtL.πη k n hn' X' F' φ' t p w θ nIc nIU nIT) (suc i) gU gL λU)

      jπPL : (i : ℕᵉ) (gU : (GlH.Sp.AtD.AtL.XB.T.Bb.G k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc i)) (gL : (GlH.Sp.AtD.AtL.XB.T.Bs.G k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc i)) (λU : (GlH.Sp.AtD.AtL.XB.T.Tb.Pc k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc i) gU) → TjπPL i gU gL λU
      jπPL i gU gL λU = refl

      Tζ₁PL : (i : ℕᵉ) (gU : (GlH.Sp.AtD.AtL.XB.T.Bb.G k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc i)) (gL : (GlH.Sp.AtD.AtL.XB.T.Bs.G k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc i)) (λU : (GlH.Sp.AtD.AtL.XB.T.Tb.Pc k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc i) gU) → Set
      Tζ₁PL i gU gL λU = (S.Sp.AtD.AtL.TZ1 k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL (inv ((R2WI.AtX.RX.CP.E k X' F' φ' (λ _ → nIU)) (suc i) gU gL ((R2WI.AtX.RX.T.r1 k X' F' φ' (λ _ → nIU)) (suc i) gU gL)) ((J0.Sp.AtD.AtL.μv k n hn' X' F' φ' t p w θ nIc nIU nIT) (suc i) gU gL λU)) ((J0.Sp.AtD.AtL.μv k n hn' X' F' φ' t p w θ nIc nIU nIT) (suc i) gU gL λU)

      ζ₁PL : (i : ℕᵉ) (gU : (GlH.Sp.AtD.AtL.XB.T.Bb.G k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc i)) (gL : (GlH.Sp.AtD.AtL.XB.T.Bs.G k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc i)) (λU : (GlH.Sp.AtD.AtL.XB.T.Tb.Pc k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc i) gU) → Tζ₁PL i gU gL λU
      ζ₁PL i gU gL λU = (R2WI.AtX.RX.εT k X' F' φ' (λ _ → nIU)) (suc i) gU gL ((J0.Sp.AtD.AtL.μv k n hn' X' F' φ' t p w θ nIc nIU nIT) (suc i) gU gL λU)

      Tζ₀PL : (i : ℕᵉ) (gU : (GlH.Sp.AtD.AtL.XB.T.Bb.G k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc i)) (gL : (GlH.Sp.AtD.AtL.XB.T.Bs.G k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc i)) (λU : (GlH.Sp.AtD.AtL.XB.T.Tb.Pc k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc i) gU) → Set
      Tζ₀PL i gU gL λU = (S.Sp.AtD.AtL.TZ0 k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL (inv ((R2WI.AtX.RX.CP.E k X' F' φ' (λ _ → nIU)) (suc i) gU gL ((R2WI.AtX.RX.T.r1 k X' F' φ' (λ _ → nIU)) (suc i) gU gL)) ((J0.Sp.AtD.AtL.μv k n hn' X' F' φ' t p w θ nIc nIU nIT) (suc i) gU gL λU)) ((J0.Sp.AtD.AtL.μv k n hn' X' F' φ' t p w θ nIc nIU nIT) (suc i) gU gL λU)

      ζ₀PL : (i : ℕᵉ) (gU : (GlH.Sp.AtD.AtL.XB.T.Bb.G k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc i)) (gL : (GlH.Sp.AtD.AtL.XB.T.Bs.G k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc i)) (λU : (GlH.Sp.AtD.AtL.XB.T.Tb.Pc k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc i) gU) → Tζ₀PL i gU gL λU
      ζ₀PL i gU gL λU = (R2WI.AtX.RX.εT k X' F' φ' (λ _ → nIU)) i ((R2WI.AtX.RX.T.Bb.pr k X' F' φ' (λ _ → nIU)) i gU) ((R2WI.AtX.RX.T.Bs.pr k X' F' φ' (λ _ → nIU)) i gL) (fst (fst ((J0.Sp.AtD.AtL.μv k n hn' X' F' φ' t p w θ nIc nIU nIT) (suc i) gU gL λU)) , fst (snd ((J0.Sp.AtD.AtL.μv k n hn' X' F' φ' t p w θ nIc nIU nIT) (suc i) gU gL λU)))

      TcohPL : (i : ℕᵉ) (gU : (GlH.Sp.AtD.AtL.XB.T.Bb.G k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc i)) (gL : (GlH.Sp.AtD.AtL.XB.T.Bs.G k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc i)) (λU : (GlH.Sp.AtD.AtL.XB.T.Tb.Pc k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc i) gU) → Set
      TcohPL i gU gL λU = (S.Sp.AtD.AtL.TCOH k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL (ζ₁PL i gU gL λU) (ζ₀PL i gU gL λU)

      cohPL : (i : ℕᵉ) (gU : (GlH.Sp.AtD.AtL.XB.T.Bb.G k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc i)) (gL : (GlH.Sp.AtD.AtL.XB.T.Bs.G k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc i)) (λU : (GlH.Sp.AtD.AtL.XB.T.Tb.Pc k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc i) gU) → TcohPL i gU gL λU
      cohPL i gU gL λU = (R2WI.AtX.RX.CohR k X' F' φ' (λ _ → nIU)) i gU gL ((J0.Sp.AtD.AtL.μv k n hn' X' F' φ' t p w θ nIc nIU nIT) (suc i) gU gL λU)
