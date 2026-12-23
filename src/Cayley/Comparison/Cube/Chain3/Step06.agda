{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- Paths that begin at the start of β's level step, moved from β's spelling
-- of that point to the towers' spelling.
--
--   coeS   a path from Z0's step's start, moved to a path from the
--          towers' step's start along the junctions (the identity at
--          refl; its clause compares the two starts at refl junctions,
--          about 26 s, so it has a module of its own).
------------------------------------------------------------------------

module Cayley.Comparison.Cube.Chain3.Step06 where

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
import Cayley.Comparison.Cube.Chain3.Step03 as Z0
import Cayley.Comparison.Cube.Chain3.Step04 as S
import Cayley.Comparison.Cube.Chain3.Step05 as A0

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

      -- A path from Z0's step's start, moved to one from the stated
      -- step's start (the identity at refl).
      coeS : (i : ℕᵉ) (gU : (GlH.Sp.AtD.AtL.XB.T.Bb.G k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc i)) (gL : (GlH.Sp.AtD.AtL.XB.T.Bs.G k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc i)) {π : (GlH.Sp.AtD.AtL.XB.T.Tb.Pc k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc i) gU} {μ : Σ ((R2WI.AtX.RX.T.Ts.Pc k X' F' φ' (λ _ → nIU)) (suc i) gL) ((R2WI.AtX.RX.CP.Tops k X' F' φ' (λ _ → nIU)) (suc i) gU gL ((R2WI.AtX.RX.T.r1 k X' F' φ' (λ _ → nIU)) (suc i) gU gL))} (jμ : (S.Sp.AtD.AtL.TJμ k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL π μ) {pη : (GlH.Sp.AtD.AtL.XB.T.Tb.Pc k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc i) gU} {pB : (GlH.Sp.AtD.AtL.XB.T.Tb.Pc k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc i) gU} (jB : (S.Sp.AtD.AtL.TJB k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL pB pη) {pR : (R2WI.AtX.RX.T.Tb.Pc k X' F' φ' (λ _ → nIU)) (suc i) gU} (jRB : (S.Sp.AtD.AtL.TJRB k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL pR pB) {π₁ : (GlH.Sp.AtD.AtL.XB.T.Tb.Pc k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc i) gU} (jπ : (Z0.Sp.AtD.AtL.Tq₁ k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL π₁ pη) (q₁V : (S.Sp.AtD.AtL.TQ1V k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL pη π) (q₀V : (S.Sp.AtD.AtL.TQ0V k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL pη π) (cqV : (S.Sp.AtD.AtL.TCQV k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL q₁V q₀V) (ζ₁ : (S.Sp.AtD.AtL.TZ1 k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL pR μ) (ζ₀ : (S.Sp.AtD.AtL.TZ0 k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL pR μ) (coh : (S.Sp.AtD.AtL.TCOH k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL ζ₁ ζ₀) {q₁ : (Z0.Sp.AtD.AtL.Tq₁ k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL π₁ π} (jq : (S.Sp.AtD.AtL.TJq k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL jμ jB jRB jπ q₁V q₁) {e₁ : (Z0.Sp.AtD.AtL.Te₁ k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL π₁ π} (je₁ : (S.Sp.AtD.AtL.TJe₁ k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL jμ jB jRB jπ ζ₁ e₁) {q₀ : (Z0.Sp.AtD.AtL.Tq₀ k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL π₁ π} (jq₀ : (S.Sp.AtD.AtL.TJq₀ k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL jμ jB jRB jπ q₀V q₀) {cq : (Z0.Sp.AtD.AtL.Tcq k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL {π₁} {π} q₁ q₀} (jcq : (S.Sp.AtD.AtL.TJcq k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL jμ jB jRB jπ cqV jq jq₀ cq) {e₀ : (Z0.Sp.AtD.AtL.Te₀ k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL π₁ π} (je₀ : (S.Sp.AtD.AtL.TJe₀ k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL jμ jB jRB jπ ζ₀ e₀) {ce : (Z0.Sp.AtD.AtL.Tce k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL {π₁} {π} e₁ e₀} (jce : (S.Sp.AtD.AtL.TJce k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL jμ jB jRB jπ coh je₁ je₀ ce) → {y : (A0.Sp.AtD.AtL.ZR k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL {π} {μ} jμ {pη} {pB} jB {pR} jRB {π₁} jπ q₁V q₀V cqV ζ₁ ζ₀ coh {q₁} jq {e₁} je₁ {q₀} jq₀ {cq} jcq {e₀} je₀ {ce} jce} → _≡_ {A = (A0.Sp.AtD.AtL.ZR k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL {π} {μ} jμ {pη} {pB} jB {pR} jRB {π₁} jπ q₁V q₀V cqV ζ₁ ζ₀ coh {q₁} jq {e₁} je₁ {q₀} jq₀ {cq} jcq {e₀} je₀ {ce} jce} (S.lhs≡ ((A0.Sp.AtD.AtL.stepZ k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL {π} {μ} jμ {pη} {pB} jB {pR} jRB {π₁} jπ q₁V q₀V cqV ζ₁ ζ₀ coh {q₁} jq {e₁} je₁ {q₀} jq₀ {cq} jcq {e₀} je₀ {ce} jce)) y → _≡_ {A = (A0.Sp.AtD.AtL.GR k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL {π} {μ} jμ {pη} {pB} jB {pR} jRB {π₁} jπ q₁V q₀V cqV ζ₁ ζ₀ coh {q₁} jq {e₁} je₁ {q₀} jq₀ {cq} jcq {e₀} je₀ {ce} jce} (S.lhs≡ ((A0.Sp.AtD.AtL.gQ k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL {π} {μ} jμ {pη} {pB} jB {pR} jRB {π₁} jπ q₁V q₀V cqV ζ₁ ζ₀ coh {q₁} jq {e₁} je₁ {q₀} jq₀ {cq} jcq {e₀} je₀ {ce} jce)) ((A0.Sp.AtD.AtL.coeP k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL {π} {μ} jμ {pη} {pB} jB {pR} jRB {π₁} jπ q₁V q₀V cqV ζ₁ ζ₀ coh {q₁} jq {e₁} je₁ {q₀} jq₀ {cq} jcq {e₀} je₀ {ce} jce y)
      coeS i gU gL refl refl refl refl q₁V q₀V cqV ζ₁ ζ₀ coh refl refl refl refl refl refl u = u
