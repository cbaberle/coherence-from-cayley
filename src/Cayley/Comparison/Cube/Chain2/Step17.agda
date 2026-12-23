{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- Two proofs that the reading of chain 2's base triangle (U, T, T′) projects
-- to the reading at the level below are equal.
--
-- This is the statement rdF≡ of Horns.Step29 for chain 2.
--
--   rdF≡₂       CoherenceState.Step17.rdFib₂ (in the state's base step,
--               which CoherenceState.Step17.Pz₂ forces) is
--               ContextWedges.Step22.Base2.step123 (in Chain2.Step15.step):
--               Horns.Step29.rdF≡ at chain 2, by the same generic lemmas
--               (trfst≡, LegF.legF; CoherenceState.Step16's and
--               CoherenceState.Step17's apF are two names, so regroup is
--               restated and legF carried over: regroup₂, leg₂).
------------------------------------------------------------------------

module Cayley.Comparison.Cube.Chain2.Step17 where

open import Cayley.Foundations.Prelude
open import Cayley.Instances.SemiSimplicialTypes using (_<_ ; fzero ; Δ₊)
open import Cayley.Comparison.CayleySide.TruncatedData using (Ob)
open import Cayley.Correctness.Translation.Words using (ℕᵉ ; suc)
open import Cayley.Comparison.Model.Letters.Base using (ₑ3)
open import Cayley.Correctness.Translation.Levels using (Γₖ ; Aₖ)
open import Cayley.Comparison.Model.Contexts using (CS)
open import Cayley.Comparison.Model.OuterTransport using (trᵉ ; symᵉ)
open import Cayley.Comparison.Naturality.Triangles.Main using (module NatTri)
import Cayley.Comparison.CayleySide.TruncatedTypes as SL
import Cayley.Recursion.Step as RCo
import Cayley.Comparison.Assembly.ConePeeling as ConePeeling
import Cayley.Comparison.Assembly.ConeGraphs as ConeGraphs
import Cayley.Comparison.Cube.Agreement.Main as Ag
import Cayley.Comparison.Naturality.SecondPeel.BigConeTower as HT
import Cayley.Comparison.DependentSide.Tower as D
import Cayley.Comparison.Cube.Tower.State as S
import Cayley.Comparison.Cube.ChainModels.Models as KF0
import Cayley.Comparison.Cube.ChainModels.Interpretations as KP
import Cayley.Comparison.Cube.GivenTriangles.Step03 as CC2
import Cayley.Comparison.Cube.Readings.Step14 as Rd4
import Cayley.Comparison.Cube.ContextWedges.Step12 as K1
import Cayley.Comparison.Cube.ContextWedges.Step22 as B3
import Cayley.Comparison.Cube.CoherenceState.Step16 as X0
import Cayley.Comparison.Cube.Horns.Step29 as R1
import Cayley.Comparison.Cube.CoherenceState.Step17 as X1

regroup₂ : {A B C : Set} (T : B → C) (bl : A → B) {y : C} {b : B} {u v : A} {a a' : y ≡ T b} (pt : b ≡ bl u) (s : u ≡ v) {j : T (bl u) ≡ T (bl v)}
         → a ≡ a' → X1.apF s (λ z → T (bl z)) ≡ j
         → a ∙ (ap T (pt ∙ (refl ∙ X1.apF s bl)) ∙ refl) ≡ (a' ∙ ap T pt) ∙ j
regroup₂ T bl {a = refl} refl refl refl refl = refl

leg₂ : {U V Z : Set} {x : V} {u v : U} (k : U → V) (c : x ≡ k u) (q : u ≡ v) (h : V → Z) {j : h x ≡ h (k v)}
     → X0.apF (c ∙ (refl ∙ (X0.apF q k ∙ refl))) h ≡ j → X1.apF (c ∙ (refl ∙ (X1.apF q k ∙ refl))) h ≡ j
leg₂ k refl refl h e = e

module Sp (k : ℕᵉ) where

  open ConePeeling k using (M)

  module AtD (n : ℕ) (hn' : suc M < n) (X' : Ob (suc M) → Set)
    (F' : (a b : Ob (suc M)) → SL.Δ≤ (suc M) a b → RCo.Fam (Ob (suc M)) (λ a _ → X' a) a b)
    (φ' : (a b c : Ob (suc M)) (g : SL.Δ≤ (suc M) b c) (f : SL.Δ≤ (suc M) a b)
        → F' a c (SL.Δ≤-comp (suc M) a b c g f)
        ≡ RCo.famcomp (Ob (suc M)) (λ a _ → X' a) a b c (F' b c g) (F' a b f)) where

    module AtW (t : (ConePeeling.AtData.Sm.Ftop k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ'))) (p : (ConePeeling.AtData.Sm.φtop k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) t)
               (w : (θ : Δ₊ (suc M) n) → Σ (X' fzero) ((ConePeeling.AtData.Qθ k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) θ t))
               (nIc : (a : Ob (suc M)) → ConeGraphs.Gr M n a fzero → ⊥)
               (nIT : (a : Ob (suc (suc M))) → ConeGraphs.Gr (suc M) n a fzero → ⊥)
               (cs : (π : (ConePeeling.AtData.Sm.AtTop.T⊤.Pc k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) t p k ((ConePeeling.AtData.Sm.B⊤.pr k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) k (ConePeeling.AtData.Sm.g⊤ k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')))) → isContr ((ConePeeling.AtData.Sm.AtTop.T⊤.Rest k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) t p k (ConePeeling.AtData.Sm.g⊤ k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) π))
               (cb : (π : (ConePeeling.AtData.Bg.AtTop.T⊤.Pc k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) (HT.Sp.AtD.AtL.t' k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (HT.Sp.AtD.AtL.p' k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc k) ((ConePeeling.AtData.Bg.B⊤.pr k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) (suc k) (ConePeeling.AtData.Bg.g⊤ k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ'))))
                     → isContr ((ConePeeling.AtData.Bg.AtTop.T⊤.Rest k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) (HT.Sp.AtD.AtL.t' k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (HT.Sp.AtD.AtL.p' k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc k) (ConePeeling.AtData.Bg.g⊤ k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) π))
               (λb : (ConePeeling.AtData.Bg.TS.Pc k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) (suc k) (ConePeeling.AtData.Bg.gs k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')))
               (nI : X' fzero → (a : Ob (suc M)) → ConeGraphs.Gr M (suc M) a fzero → ⊥)
               (ν : (a : Ob (suc M)) → ConeGraphs.Gr M (suc M) a fzero → ⊥)
               (cz : (θ : Δ₊ (suc M) n) → (π : (ConePeeling.AtData.Tp.AtTop.T⊤.Pc k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) ((ConePeeling.AtData.Ftx k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) (fst (w θ))) ((ConePeeling.AtData.φtx k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) (fst (w θ))) k ((ConePeeling.AtData.Tp.B⊤.pr k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) k (ConePeeling.AtData.Tp.g⊤ k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')))) → isContr ((ConePeeling.AtData.Tp.AtTop.T⊤.Rest k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) ((ConePeeling.AtData.Ftx k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) (fst (w θ))) ((ConePeeling.AtData.φtx k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) (fst (w θ))) k (ConePeeling.AtData.Tp.g⊤ k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) π))
               (σ : D.Thᵉ ₑ3 ₑ3) where

      rdF≡₂ : (θ : Δ₊ (suc M) n) (i : ℕᵉ) {γc : (S.Sp.AtD.AtL.CU k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (Γₖ (suc i))} {γ₂ : (S.Sp.AtD.AtL.C₂ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (Γₖ (suc i))} {γ₃ : (S.Sp.AtD.AtL.C₃ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (Γₖ (suc i))} {γc2 : (S.Sp.AtD.AtL.EU2 k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (Γₖ (suc i)) γc γ₂} {γ₂₃ : (S.Sp.AtD.AtL.NAt k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (Γₖ (suc i)) γ₂ γ₃} {γc3 : (S.Sp.AtD.AtL.EU3 k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (Γₖ (suc i)) γc γ₃} (tri : NatTri.⟦_⟧Cᵀ (S.Sp.AtD.AtL.ιUT k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (S.Sp.AtD.AtL.ιθ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (S.Sp.AtD.AtL.HU k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (S.Sp.AtD.AtL.HT k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (S.Sp.AtD.AtL.HT' k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (S.Sp.AtD.AtL.mU k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (S.Sp.AtD.AtL.mT k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (S.Sp.AtD.AtL.mT' k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (S.Sp.AtD.AtL.SUT k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (S.Sp.AtD.AtL.SmUT k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (S.Sp.AtD.AtL.Sθ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (S.Sp.AtD.AtL.Smθ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (S.Sp.AtD.AtL.SU k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (S.Sp.AtD.AtL.SmU k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (S.Sp.AtD.AtL.TU k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (S.Sp.AtD.AtL.TUm k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (Γₖ (suc i)) γc γ₂ γ₃ γc2 γ₂₃ γc3) → (X1.Sp.AtD.AtW.rdFib₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ θ i {γc} {γ₂} {γ₃} {γc2} {γ₂₃} {γc3} tri) ≡ (B3.Sp.AtD.AtW.Base2.step123 k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ θ) i tri
      rdF≡₂ θ i {γc} {γ₂} {γ₃} {γc2} {γ₂₃} {γc3} tri =
        regroup₂ (trᵉ (λ s → CS (KF0.K4 D.zero) (KF0.Sp.AtD.AtL.ChM.Γ₂ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT D.zero σ (KP.Sp.AtD.AtW.comp₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.compC₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.compN₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.JNᴹ₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.comp₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.compC₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.compN₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.JNᴹ₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.comp₃ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.compC₃ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.compN₃ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.JNᴹ₃ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) i) (D.keep s D.⊙ᵉ KF0.δb3)) (symᵉ (Rd4.σ-id σ))) (X1.Sp.AtD.AtW.bld₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ θ i {γc} {γ₂} {γ₃})
          {a = (X1.Sp.AtD.AtW.stA₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ θ i {γc} {γ₂} {γ₃} {γc2} {γ₂₃} {γc3} tri)} {a' = K1.trᵉ-fst (λ s → CS (KF0.K4 D.zero) (KF0.Sp.AtD.AtL.ChM.Γ₂ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT D.zero σ (KP.Sp.AtD.AtW.comp₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.compC₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.compN₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.JNᴹ₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.comp₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.compC₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.compN₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.JNᴹ₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.comp₃ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.compC₃ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.compN₃ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.JNᴹ₃ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) i) (D.keep s D.⊙ᵉ KF0.δb3)) _ (symᵉ (Rd4.σ-id σ)) _}
          (X1.Sp.AtD.AtW.stB₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ θ i {γc} {γ₂} {γ₃} {γc2} {γ₂₃} {γc3} tri) (X1.Sp.AtD.AtW.stepC₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ θ (Γₖ i) (Aₖ i) tri)
          (R1.trfst≡ (λ s → CS (KF0.K4 D.zero) (KF0.Sp.AtD.AtL.ChM.Γ₂ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT D.zero σ (KP.Sp.AtD.AtW.comp₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.compC₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.compN₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.JNᴹ₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.comp₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.compC₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.compN₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.JNᴹ₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.comp₃ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.compC₃ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.compN₃ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.JNᴹ₃ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) i) (D.keep s D.⊙ᵉ KF0.δb3)) _ (symᵉ (Rd4.σ-id σ)) _)
          (leg₂ _ _ _ _ (R1.LegF.legF (CC2.Sp.AtD.AtL.ι₁2·123 k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CC2.Sp.AtD.AtL.ι₂2·123 k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) ((CC2.Sp.AtD.AtL.Hv2 k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CC2.Sp.AtD.AtL.v0U k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT)) ((CC2.Sp.AtD.AtL.Hv2 k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CC2.Sp.AtD.AtL.v1U k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT)) ((CC2.Sp.AtD.AtL.Hv2 k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CC2.Sp.AtD.AtL.v2U k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT)) ((CC2.Sp.AtD.AtL.mv2 k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CC2.Sp.AtD.AtL.v0U k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT)) ((CC2.Sp.AtD.AtL.mv2 k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CC2.Sp.AtD.AtL.v1U k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT)) ((CC2.Sp.AtD.AtL.mv2 k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CC2.Sp.AtD.AtL.v2U k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT)) (Γₖ i) (Aₖ i) (CC2.Sp.AtD.AtL.e₁U k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CC2.Sp.AtD.AtL.e₂U k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CC2.Sp.AtD.AtL.e₃U k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT (CC2.Sp.AtD.AtL.E2·123 k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT)) (CC2.Sp.AtD.AtL.σU k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT (CC2.Sp.AtD.AtL.E2·123 k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT)) (B3.Sp.AtD.AtW.Base2.κ123 k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ θ) ((B3.Sp.AtD.AtW.Base2.F123 k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ θ) i) tri))
