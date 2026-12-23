{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- The two proofs that chain 1's base reading commutes with projecting to the
-- level below are equal.
--
-- One proof is used in the coherence state (CoherenceState.Step16), the
-- other in the tower of wedges (ContextWedges.Step22), so the step of Ξ
-- meets both.
--
--   regroup, trfst≡, LegF.legF   general lemmas: the two bracketings of the
--               proofs; the two proofs that an outer move is fibred; and the
--               two proofs that the leg commutes with the context
--               projection.  By J throughout;
--   rdF≡        CoherenceState.Step16.rdFib₁ (in the state's base step) is
--               ContextWedges.Step22.Base1.step123 (in the step of Ξ).
------------------------------------------------------------------------

module Cayley.Comparison.Cube.Horns.Step29 where

open import Cayley.Foundations.Prelude
open import Cayley.Instances.SemiSimplicialTypes using (_<_ ; fzero ; Δ₊)
open import Cayley.Comparison.CayleySide.TruncatedData using (Ob)
open import Cayley.Correctness.Translation.Words using (ℕᵉ ; suc)
open import Cayley.Comparison.Model.Letters.Base using (ₑ3)
open import Cayley.Correctness.Translation.Levels using (Γₖ ; Aₖ)
open import Cayley.Comparison.Model.Contexts using (CS)
open import Cayley.Comparison.Naturality.Triangles.Main using (module NatTri)
open import Cayley.Comparison.Model.OuterTransport using (trᵉ ; symᵉ)
import Cayley.Comparison.CayleySide.TruncatedTypes as SL
import Cayley.Recursion.Step as RCo
import Cayley.Comparison.Assembly.ConePeeling as ConePeeling
import Cayley.Comparison.Assembly.ConeGraphs as ConeGraphs
import Cayley.Comparison.Cube.Agreement.Main as Ag
import Cayley.Comparison.Naturality.SecondPeel.BigConeTower as HT
import Cayley.Comparison.Cube.ChainModels.Models as KF0
import Cayley.Comparison.DependentSide.Tower as D
import Cayley.Comparison.Cube.ChainModels.Interpretations as KP
import Cayley.Comparison.Cube.Tower.State as S
import Cayley.Comparison.Cube.Readings.Step14 as Rd4
import Cayley.Comparison.Cube.GivenTriangles.Step03 as CC2
import Cayley.Comparison.Cube.ContextWedges.Step12 as K1
import Cayley.Comparison.Cube.CoherenceState.Step16 as X0
import Cayley.Comparison.Cube.ContextWedges.Step22 as B3
open import Cayley.Comparison.DependentSide.Tower using (_≡ᵉ_ ; reflᵉ)
open import Cayley.Correctness.Syntax.Base using (module Syntax ; module Interp)
open import Cayley.Comparison.Naturality.Relation using (module NatI)
open import Cayley.Comparison.Cube.GivenTriangles.Step01 using (module FaceG)
import Cayley.Comparison.Cube.CoherenceState.Step15 as TW2
open import Cayley.Comparison.Cube.CoherenceState.Step16 using (apF)

------------------------------------------------------------------------
-- The two proofs that the base reading is fibred over a level.

regroup : {A B C : Set} (T : B → C) (bl : A → B) {y : C} {b : B} {u v : A} {a a' : y ≡ T b} (pt : b ≡ bl u) (s : u ≡ v) {j : T (bl u) ≡ T (bl v)}
        → a ≡ a' → apF s (λ z → T (bl z)) ≡ j
        → a ∙ (ap T (pt ∙ (refl ∙ apF s bl)) ∙ refl) ≡ (a' ∙ ap T pt) ∙ j
regroup T bl {a = refl} refl refl refl refl = refl

trfst≡ : {I : SSet} (P : I → Set) (Q : (i : I) → P i → Set) {i j : I} (e : i ≡ᵉ j) (u : Σ (P i) (Q i))
       → TW2.trᵉ-fst P Q e u ≡ K1.trᵉ-fst P Q e u
trfst≡ P Q reflᵉ u = refl

module LegF {Ob₁ Ob₂ Ob₃ : Set} (ι₁ : Ob₁ → Ob₂) (ι₂ : Ob₂ → Ob₃)
            (H₁ : Ob₁ → Ob₁ → Set) (H₂ : Ob₂ → Ob₂ → Set) (H₃ : Ob₃ → Ob₃ → Set)
            (m₁ : (a b c : Ob₁) → H₁ b c → H₁ a b → H₁ a c) (m₂ : (a b c : Ob₂) → H₂ b c → H₂ a b → H₂ a c)
            (m₃ : (a b c : Ob₃) → H₃ b c → H₃ a b → H₃ a c) where

  open Syntax using (Con ; Ty ; _▷_)
  open FaceG ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ using (Side3 ; trSide3 ; TriAt ; triG ; module Q₁ ; module Q₂ ; module Q₃)
  open TW2.Fib ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ using (Tgt ; fibG)
  open K1.RdG ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ using (Post ; jl)

  legF : (Γ : Con) (A : Ty Γ) {P₁ P₁' : Q₁.Pkg} {P₂ P₂' : Q₂.Pkg} {P₃ P₃' : Q₃.Pkg}
         (e₁ : P₁ ≡ P₁') (e₂ : P₂ ≡ P₂') (e₃ : P₃ ≡ P₃') {D : Side3 P₁ P₂ P₃} {D' D'' : Side3 P₁' P₂' P₃'}
         (σ : trSide3 e₁ e₂ e₃ D ≡ D') (κ : D'' ≡ D') {Z₀ : Set} (F₀ : Post P₁' P₂' P₃' D'' Γ Z₀)
         {γ₁ : Interp.⟦_⟧C H₁ m₁ (Γ ▷ A)} {γ₂ : Interp.⟦_⟧C H₂ m₂ (Γ ▷ A)} {γ₃ : Interp.⟦_⟧C H₃ m₃ (Γ ▷ A)}
         {y₁₂ : NatI.⟦_⟧Cᴺ ι₁ H₁ H₂ m₁ m₂ (fst P₁) (snd P₁) (Γ ▷ A) γ₁ γ₂}
         {y₂₃ : NatI.⟦_⟧Cᴺ ι₂ H₂ H₃ m₂ m₃ (fst P₂) (snd P₂) (Γ ▷ A) γ₂ γ₃}
         {y₁₃ : NatI.⟦_⟧Cᴺ (λ a → ι₂ (ι₁ a)) H₁ H₃ m₁ m₃ (fst P₃) (snd P₃) (Γ ▷ A) γ₁ γ₃}
         (t : TriAt P₁ P₂ P₃ D (Γ ▷ A) γ₁ γ₂ γ₃ y₁₂ y₂₃ y₁₃)
       → apF ( ap (λ z → fst (Q₁.cellTr (Γ ▷ A) e₁ y₁₂) , fst (Q₂.cellTr (Γ ▷ A) e₂ y₂₃) , fst (Q₃.cellTr (Γ ▷ A) e₃ y₁₃) , z)
                  (TW2.FibC.toCfib ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ (fst P₁') (snd P₁') (fst P₂') (snd P₂') (fst P₃') (snd P₃') Γ A κ (triG (Γ ▷ A) e₁ e₂ e₃ σ t))
             ∙ (refl ∙ (apF (fibG Γ A e₁ e₂ e₃ σ t)
                            (λ (v : Tgt P₁' P₂' P₃' D' Γ (fst γ₁) (fst γ₂) (fst γ₃)) →
                               fst v , fst (snd v) , fst (snd (snd v)) , tr (λ D₀ → TriAt P₁' P₂' P₃' D₀ Γ (fst γ₁) (fst γ₂) (fst γ₃) (fst v) (fst (snd v)) (fst (snd (snd v)))) (sym κ) (snd (snd (snd v))))
                        ∙ refl)))
             (λ (v : Tgt P₁' P₂' P₃' D'' Γ (fst γ₁) (fst γ₂) (fst γ₃)) → F₀ (fst v) (fst (snd v)) (fst (snd (snd v))) (snd (snd (snd v))))
         ≡ jl Γ A e₁ e₂ e₃ σ κ F₀ t
  legF Γ A refl refl refl refl refl F₀ t = refl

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

      rdF≡ : (θ : Δ₊ (suc M) n) (i : ℕᵉ) {γc : (S.Sp.AtD.AtL.Cc k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (Γₖ (suc i))} {γ₂ : (S.Sp.AtD.AtL.C₂ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (Γₖ (suc i))} {γ₃ : (S.Sp.AtD.AtL.C₃ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (Γₖ (suc i))} {γc2 : (S.Sp.AtD.AtL.Ec2 k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (Γₖ (suc i)) γc γ₂} {γ₂₃ : (S.Sp.AtD.AtL.NAt k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (Γₖ (suc i)) γ₂ γ₃} {γc3 : (S.Sp.AtD.AtL.Ec3 k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (Γₖ (suc i)) γc γ₃} (tri : NatTri.⟦_⟧Cᵀ (S.Sp.AtD.AtL.ιcT k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (S.Sp.AtD.AtL.ιθ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (S.Sp.AtD.AtL.Hc k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (S.Sp.AtD.AtL.HT k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (S.Sp.AtD.AtL.HT' k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (S.Sp.AtD.AtL.mc k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (S.Sp.AtD.AtL.mT k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (S.Sp.AtD.AtL.mT' k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (S.Sp.AtD.AtL.ScT k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (S.Sp.AtD.AtL.SmcT k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (S.Sp.AtD.AtL.Sθ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (S.Sp.AtD.AtL.Smθ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (S.Sp.AtD.AtL.Sc k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (S.Sp.AtD.AtL.Smc k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (S.Sp.AtD.AtL.Tc k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (S.Sp.AtD.AtL.Tcm k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (Γₖ (suc i)) γc γ₂ γ₃ γc2 γ₂₃ γc3) → (X0.Sp.AtD.AtW.rdFib₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ θ i {γc} {γ₂} {γ₃} {γc2} {γ₂₃} {γc3} tri) ≡ (B3.Sp.AtD.AtW.Base1.step123 k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ θ) i tri
      rdF≡ θ i {γc} {γ₂} {γ₃} {γc2} {γ₂₃} {γc3} tri =
        regroup (trᵉ (λ s → CS (KF0.K4 D.zero) (KF0.Sp.AtD.AtL.ChM.Γ₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT D.zero σ (KP.Sp.AtD.AtW.comp₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.compC₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.compN₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.JNᴹ₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.comp₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.compC₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.compN₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.JNᴹ₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.comp₃ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.compC₃ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.compN₃ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.JNᴹ₃ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) i) (D.keep s D.⊙ᵉ KF0.δb3)) (symᵉ (Rd4.σ-id σ))) (X0.Sp.AtD.AtW.bld₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ θ i {γc} {γ₂} {γ₃})
          {a = (X0.Sp.AtD.AtW.stA₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ θ i {γc} {γ₂} {γ₃} {γc2} {γ₂₃} {γc3} tri)} {a' = K1.trᵉ-fst (λ s → CS (KF0.K4 D.zero) (KF0.Sp.AtD.AtL.ChM.Γ₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT D.zero σ (KP.Sp.AtD.AtW.comp₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.compC₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.compN₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.JNᴹ₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.comp₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.compC₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.compN₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.JNᴹ₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.comp₃ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.compC₃ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.compN₃ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.JNᴹ₃ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) i) (D.keep s D.⊙ᵉ KF0.δb3)) _ (symᵉ (Rd4.σ-id σ)) _}
          (X0.Sp.AtD.AtW.stB₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ θ i {γc} {γ₂} {γ₃} {γc2} {γ₂₃} {γc3} tri) (X0.Sp.AtD.AtW.stepC₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ θ (Γₖ i) (Aₖ i) tri)
          (trfst≡ (λ s → CS (KF0.K4 D.zero) (KF0.Sp.AtD.AtL.ChM.Γ₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT D.zero σ (KP.Sp.AtD.AtW.comp₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.compC₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.compN₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.JNᴹ₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.comp₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.compC₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.compN₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.JNᴹ₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.comp₃ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.compC₃ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.compN₃ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) (KP.Sp.AtD.AtW.JNᴹ₃ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz D.zero θ) i) (D.keep s D.⊙ᵉ KF0.δb3)) _ (symᵉ (Rd4.σ-id σ)) _)
          (LegF.legF (CC2.Sp.AtD.AtL.ι₁1·123 k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CC2.Sp.AtD.AtL.ι₂1·123 k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) ((CC2.Sp.AtD.AtL.Hv1 k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CC2.Sp.AtD.AtL.v0c k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT)) ((CC2.Sp.AtD.AtL.Hv1 k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CC2.Sp.AtD.AtL.v1c k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT)) ((CC2.Sp.AtD.AtL.Hv1 k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CC2.Sp.AtD.AtL.v2c k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT)) ((CC2.Sp.AtD.AtL.mv1 k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CC2.Sp.AtD.AtL.v0c k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT)) ((CC2.Sp.AtD.AtL.mv1 k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CC2.Sp.AtD.AtL.v1c k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT)) ((CC2.Sp.AtD.AtL.mv1 k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CC2.Sp.AtD.AtL.v2c k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT)) (Γₖ i) (Aₖ i) (CC2.Sp.AtD.AtL.e₁c k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CC2.Sp.AtD.AtL.e₂c k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (CC2.Sp.AtD.AtL.e₃c k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT (CC2.Sp.AtD.AtL.E1·123 k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT)) (CC2.Sp.AtD.AtL.σc k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT (CC2.Sp.AtD.AtL.E1·123 k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT)) (B3.Sp.AtD.AtW.Base1.κ123 k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ θ) ((B3.Sp.AtD.AtW.Base1.F123 k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ θ) i) tri)
