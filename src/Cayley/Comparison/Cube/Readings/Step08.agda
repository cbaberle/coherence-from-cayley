{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- The triangle (L, T, T′) of the tower's state can be moved onto the data of
-- chains 1 and 2 at their face {0,2,3}, and back, for contexts and types.
--
-- These moves are called legs.  They are needed because the state's triangle
-- lies over the given relations, whereas a chain has its own.
--
-- The legs are GivenTriangles.Step06's composite moves to = toC ∘ toG (the
-- given triangles over Setup.Triangles's packages SLT, Sθ, SLT′ and side
-- TLT, TLTm, carried along the shared edge paths e·LT·i, e·TT′·i and the
-- face's composite path e₃i·023 (E i·023), then
-- GivenTriangles.ClosureConditionFaces's toC to the canonical side), their
-- inverses from = fromG ∘ fromC, and GivenTriangles.Step08's round trips.
-- The target is the chain's own face data at {0,2,3}, in the form that the
-- model at a triangle takes.
--
-- For chain i ∈ {1, 2}:
--
--   toGLᵢ     FaceG.TriAt (given) Γ γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃
--             → FaceG.TriAt (face data) Γ γ₁ γ₂ γ₃ (cellTr eLTᵢ γ₁₂)
--                 (cellTr eθᵢ γ₂₃) (cellTr e₃ᵢ γ₁₃);
--   fromGLᵢ   back, along sym eLTᵢ, sym eθᵢ, sym e₃ᵢ;
--   roundεLᵢ  tr3 (cellTr-ε …) (fromGLᵢ (toGLᵢ τ)) ≡ τ;
--   tmGLᵢ     the type-level leg: FaceT.TyAt (given) T γᵀ x… →
--             FaceT.TyAt (face data) T (toGLᵢ γᵀ) x… (tyTr eLTᵢ x₁₂) …,
--             GivenTriangles.Step06's tmT (along toG), then TySide.tyS along
--             sym of GivenTriangles.ClosureConditionFaces's canonical-side
--             path cpLᵢ (toC's);
--   tmGL⁻ᵢ    back, over fromGLᵢ.
--
-- TySide.tyS (type triangles along a path of sides over fixed packages, J on
-- the path) is the type-level counterpart of
-- GivenTriangles.CanonicalPoints's triTl.
--
-- Every statement holds by conversion: a graph chain's packages at its
-- consecutive edges are the face data (GivenTriangles.Step02), the face's
-- composite package moved along cmp is the package of its edge 02, and the
-- canonical sides agree (GivenTriangles.ClosureConditionFaces).
------------------------------------------------------------------------

module Cayley.Comparison.Cube.Readings.Step08 where

open import Cayley.Foundations.Prelude
open import Cayley.Instances.SemiSimplicialTypes using (_<_ ; fzero ; Δ₊)
open import Cayley.Comparison.CayleySide.TruncatedData using (Ob)
open import Cayley.Correctness.Translation.Words using () renaming (ℕᵉ to ℕʷ)
open import Cayley.Comparison.DependentSide.Tower using (suc ; Thᵉ ; done ; keep ; skip ; _⊙ᵉ_)
import Cayley.Comparison.CayleySide.TruncatedTypes as SL
import Cayley.Recursion.Step as RCo
import Cayley.Comparison.Assembly.ConePeeling as ConePeeling
import Cayley.Comparison.Assembly.ConeGraphs as ConeGraphs
open import Cayley.Comparison.Assembly.PeelingInstance using (module Models)
open import Cayley.Correctness.Syntax.Base using (module Syntax ; module Interp)
open import Cayley.Comparison.Naturality.Relation using (module NatI)
open import Cayley.Comparison.Model.Nerve.Base using (ν₁')
open import Cayley.Comparison.Model.Uniqueness.Statement using (ν₀)
open import Cayley.Comparison.Model.Letters.Base using (ₑ1 ; ₑ3 ; e01 ; e12 ; e02)
open import Cayley.Comparison.Model.Letters.Graphs.Step03 using (module GCY)
open import Cayley.Comparison.Cube.Setup.GraphPackages using (module Pk)
open import Cayley.Comparison.Cube.GivenTriangles.Step01 using (module FaceG ; tr3)
open import Cayley.Comparison.Cube.GivenTriangles.Step05 using (module PkT ; module FaceT)
open import Cayley.Comparison.Cube.GivenTriangles.ClosureCondition using (module CCF)
import Cayley.Comparison.Cube.Setup.Chains as CH
import Cayley.Comparison.Cube.Setup.Triangles as TR
import Cayley.Comparison.Cube.GivenTriangles.ClosureConditionFaces as CF
import Cayley.Comparison.Cube.GivenTriangles.Step06 as LM
import Cayley.Comparison.Cube.GivenTriangles.Step08 as RM

open Syntax using (Con ; Ty)

------------------------------------------------------------------------
-- NatTri's type triangles along a path of sides over fixed packages
-- (the type-level counterpart of GivenTriangles.CanonicalPoints's triTl: J on
-- the path).

module TySide {Ob₁ Ob₂ Ob₃ : Set} (ι₁ : Ob₁ → Ob₂) (ι₂ : Ob₂ → Ob₃)
              (H₁ : Ob₁ → Ob₁ → Set) (H₂ : Ob₂ → Ob₂ → Set) (H₃ : Ob₃ → Ob₃ → Set)
              (m₁ : (a b c : Ob₁) → H₁ b c → H₁ a b → H₁ a c) (m₂ : (a b c : Ob₂) → H₂ b c → H₂ a b → H₂ a c)
              (m₃ : (a b c : Ob₃) → H₃ b c → H₃ a b → H₃ a c)
              (P₁ : Pk.Pkg H₁ H₂ m₁ m₂ ι₁) (P₂ : Pk.Pkg H₂ H₃ m₂ m₃ ι₂) (P₃ : Pk.Pkg H₁ H₃ m₁ m₃ (λ a → ι₂ (ι₁ a))) where

  tyS : (Γ : Con) (T : Ty Γ) {D D' : FaceG.Side3 ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ P₁ P₂ P₃} (e : D ≡ D')
        {γ₁ : Interp.⟦_⟧C H₁ m₁ Γ} {γ₂ : Interp.⟦_⟧C H₂ m₂ Γ} {γ₃ : Interp.⟦_⟧C H₃ m₃ Γ}
        {γ₁₂ : NatI.⟦_⟧Cᴺ ι₁ H₁ H₂ m₁ m₂ (fst P₁) (snd P₁) Γ γ₁ γ₂}
        {γ₂₃ : NatI.⟦_⟧Cᴺ ι₂ H₂ H₃ m₂ m₃ (fst P₂) (snd P₂) Γ γ₂ γ₃}
        {γ₁₃ : NatI.⟦_⟧Cᴺ (λ a → ι₂ (ι₁ a)) H₁ H₃ m₁ m₃ (fst P₃) (snd P₃) Γ γ₁ γ₃}
        (γᵀ : FaceG.TriAt ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ P₁ P₂ P₃ D Γ γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃)
        {x₁ : Interp.⟦_⟧T H₁ m₁ T γ₁} {x₂ : Interp.⟦_⟧T H₂ m₂ T γ₂} {x₃ : Interp.⟦_⟧T H₃ m₃ T γ₃}
        {x₁₂ : NatI.⟦_⟧Tᴺ ι₁ H₁ H₂ m₁ m₂ (fst P₁) (snd P₁) T γ₁₂ x₁ x₂}
        {x₂₃ : NatI.⟦_⟧Tᴺ ι₂ H₂ H₃ m₂ m₃ (fst P₂) (snd P₂) T γ₂₃ x₂ x₃}
        {x₁₃ : NatI.⟦_⟧Tᴺ (λ a → ι₂ (ι₁ a)) H₁ H₃ m₁ m₃ (fst P₃) (snd P₃) T γ₁₃ x₁ x₃}
      → FaceT.TyAt ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ P₁ P₂ P₃ D T γᵀ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃
      → FaceT.TyAt ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ P₁ P₂ P₃ D' T
          (tr (λ D₀ → FaceG.TriAt ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ P₁ P₂ P₃ D₀ Γ γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃) e γᵀ)
          x₁ x₂ x₃ x₁₂ x₂₃ x₁₃
  tyS Γ T refl γᵀ t = t

module Sp (k : ℕʷ) where

  open ConePeeling k using (M)

  module AtD (n : ℕ) (hn' : suc M < n) (X' : Ob (suc M) → Set)
    (F' : (a b : Ob (suc M)) → SL.Δ≤ (suc M) a b → RCo.Fam (Ob (suc M)) (λ a _ → X' a) a b)
    (φ' : (a b c : Ob (suc M)) (g : SL.Δ≤ (suc M) b c) (f : SL.Δ≤ (suc M) a b)
        → F' a c (SL.Δ≤-comp (suc M) a b c g f)
        ≡ RCo.famcomp (Ob (suc M)) (λ a _ → X' a) a b c (F' b c g) (F' a b f)) where

    hM : M < suc M
    hM = Models.<-suc M M

    module AtL (t : ConePeeling.AtData.Sm.Ftop k n hn' X' F' φ' hM)
               (p : ConePeeling.AtData.Sm.φtop k n hn' X' F' φ' hM t)
               (w : (θ : Δ₊ (suc M) n) → Σ (X' fzero) (ConePeeling.AtData.Qθ k n hn' X' F' φ' hM θ t))
               (θ : Δ₊ (suc M) n)
               (nIc : (a : Ob (suc M)) → ConeGraphs.Gr M n a fzero → ⊥)
               (nIU : (a : Ob (suc M)) → ConeGraphs.Gr M (suc M) a fzero → ⊥)
               (nIT : (a : Ob (suc (suc M))) → ConeGraphs.Gr (suc M) n a fzero → ⊥) where

      s023 : Thᵉ ₑ3 (suc ₑ3)
      s023 = keep (skip (keep (keep done)))

      ----------------------------------------------------------------
      -- The given side (L, T, T′), shared by chains 1 and 2
      -- (Setup.Triangles's names).

      HL = TR.Sp.AtD.AtL.HL k n hn' X' F' φ' t p w θ nIc nIU nIT
      mL = TR.Sp.AtD.AtL.mL k n hn' X' F' φ' t p w θ nIc nIU nIT
      HT = TR.Sp.AtD.AtL.HT k n hn' X' F' φ' t p w θ nIc nIU nIT
      mT = TR.Sp.AtD.AtL.mT k n hn' X' F' φ' t p w θ nIc nIU nIT
      HT' = TR.Sp.AtD.AtL.HT' k n hn' X' F' φ' t p w θ nIc nIU nIT
      mT' = TR.Sp.AtD.AtL.mT' k n hn' X' F' φ' t p w θ nIc nIU nIT
      ιLT = TR.Sp.AtD.AtL.ιLT k n hn' X' F' φ' t p w θ nIc nIU nIT
      ιθ = TR.Sp.AtD.AtL.ιθ k n hn' X' F' φ' t p w θ nIc nIU nIT
      SLT = TR.Sp.AtD.AtL.SLT k n hn' X' F' φ' t p w θ nIc nIU nIT
      SmLT = TR.Sp.AtD.AtL.SmLT k n hn' X' F' φ' t p w θ nIc nIU nIT
      Sθ = TR.Sp.AtD.AtL.Sθ k n hn' X' F' φ' t p w θ nIc nIU nIT
      Smθ = TR.Sp.AtD.AtL.Smθ k n hn' X' F' φ' t p w θ nIc nIU nIT
      SLT' = TR.Sp.AtD.AtL.SLT' k n hn' X' F' φ' t p w θ nIc nIU nIT
      SmLT' = TR.Sp.AtD.AtL.SmLT' k n hn' X' F' φ' t p w θ nIc nIU nIT
      TLT = TR.Sp.AtD.AtL.TLT k n hn' X' F' φ' t p w θ nIc nIU nIT
      TLTm = TR.Sp.AtD.AtL.TLTm k n hn' X' F' φ' t p w θ nIc nIU nIT

      ----------------------------------------------------------------
      -- Chain 1 = (L, c, T, T′): its face data at 023.

      X1 = CH.Sp.AtD.AtL.X₁ k n hn' X' F' φ' t p w θ nIc nIU nIT
      c1 = CH.Sp.AtD.AtL.c₁ k n hn' X' F' φ' t p w θ nIc nIU nIT
      Hv1 = CH.Sp.AtD.AtL.Hv₁ k n hn' X' F' φ' t p w θ nIc nIU nIT
      mv1 = CH.Sp.AtD.AtL.mv₁ k n hn' X' F' φ' t p w θ nIc nIU nIT
      lc1 = CH.Sp.AtD.AtL.lc₁ k n hn' X' F' φ' t p w θ nIc nIU nIT
      lm1 = CH.Sp.AtD.AtL.lm₁ k n hn' X' F' φ' t p w θ nIc nIU nIT
      cmp1 = CH.Sp.AtD.AtL.cmp₁ k n hn' X' F' φ' t p w θ nIc nIU nIT
      lcmp1 = CH.Sp.AtD.AtL.lcmp₁ k n hn' X' F' φ' t p w θ nIc nIU nIT

      v0₁ = (s023 ⊙ᵉ e01) ⊙ᵉ ν₀ ₑ1
      v1₁ = (s023 ⊙ᵉ e01) ⊙ᵉ ν₁'
      v2₁ = (s023 ⊙ᵉ e12) ⊙ᵉ ν₁'

      ι₁₁ = GCY.C.g ₑ3 X1 c1 Hv1 mv1 lc1 lm1 cmp1 lcmp1 (s023 ⊙ᵉ e01) ν₁'
      ι₂₁ = GCY.C.g ₑ3 X1 c1 Hv1 mv1 lc1 lm1 cmp1 lcmp1 (s023 ⊙ᵉ e12) ν₁'
      S₁₁ = GCY.C.S ₑ3 X1 c1 Hv1 mv1 lc1 lm1 cmp1 lcmp1 (s023 ⊙ᵉ e01)
      Sm₁₁ = GCY.C.Sm ₑ3 X1 c1 Hv1 mv1 lc1 lm1 cmp1 lcmp1 (s023 ⊙ᵉ e01)
      S₂₁ = GCY.C.S ₑ3 X1 c1 Hv1 mv1 lc1 lm1 cmp1 lcmp1 (s023 ⊙ᵉ e12)
      Sm₂₁ = GCY.C.Sm ₑ3 X1 c1 Hv1 mv1 lc1 lm1 cmp1 lcmp1 (s023 ⊙ᵉ e12)
      S₃₁ = GCY.C.S ₑ3 X1 c1 Hv1 mv1 lc1 lm1 cmp1 lcmp1 (s023 ⊙ᵉ e02)
      Sm₃₁ = GCY.C.Sm ₑ3 X1 c1 Hv1 mv1 lc1 lm1 cmp1 lcmp1 (s023 ⊙ᵉ e02)
      Tl₁ = GCY.C.Tl ₑ3 X1 c1 Hv1 mv1 lc1 lm1 cmp1 lcmp1 s023
      Tlm₁ = GCY.C.GC1.Tlm ₑ3 X1 c1 Hv1 mv1 lc1 lm1 cmp1 lcmp1 (GCY.clo ₑ3 X1 c1 Hv1 mv1 lc1 lm1 cmp1 lcmp1) s023

      -- The three edge paths (GivenTriangles.Step06's; the first two shared by
      -- every face through the chain edges LT·1, TT′·1).
      eLT₁ = LM.Sp.AtD.AtL.e·LT·1 k n hn' X' F' φ' t p w θ nIc nIU nIT
      eθ₁ = LM.Sp.AtD.AtL.e·TT′·1 k n hn' X' F' φ' t p w θ nIc nIU nIT
      e₃₁ = LM.Sp.AtD.AtL.e₃1·023 k n hn' X' F' φ' t p w θ nIc nIU nIT (LM.Sp.AtD.AtL.E1·023 k n hn' X' F' φ' t p w θ nIc nIU nIT)

      -- The leg and its inverse.
      toGL₁ : (Γ : Con)
              {γ₁ : Interp.⟦_⟧C HL mL Γ} {γ₂ : Interp.⟦_⟧C HT mT Γ} {γ₃ : Interp.⟦_⟧C HT' mT' Γ}
              {γ₁₂ : NatI.⟦_⟧Cᴺ ιLT HL HT mL mT SLT SmLT Γ γ₁ γ₂}
              {γ₂₃ : NatI.⟦_⟧Cᴺ ιθ HT HT' mT mT' Sθ Smθ Γ γ₂ γ₃}
              {γ₁₃ : NatI.⟦_⟧Cᴺ (λ a → ιθ (ιLT a)) HL HT' mL mT' SLT' SmLT' Γ γ₁ γ₃}
            → FaceG.TriAt ιLT ιθ HL HT HT' mL mT mT' (SLT , SmLT) (Sθ , Smθ) (SLT' , SmLT') (TLT , TLTm)
                Γ γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃
            → FaceG.TriAt ι₁₁ ι₂₁ (Hv1 v0₁) (Hv1 v1₁) (Hv1 v2₁) (mv1 v0₁) (mv1 v1₁) (mv1 v2₁)
                (S₁₁ , Sm₁₁) (S₂₁ , Sm₂₁) (S₃₁ , Sm₃₁) (Tl₁ , Tlm₁)
                Γ γ₁ γ₂ γ₃ (Pk.cellTr HL HT mL mT ιLT Γ eLT₁ γ₁₂) (Pk.cellTr HT HT' mT mT' ιθ Γ eθ₁ γ₂₃)
                (Pk.cellTr HL HT' mL mT' (λ a → ιθ (ιLT a)) Γ e₃₁ γ₁₃)
      toGL₁ = LM.Sp.AtD.AtL.to1·023 k n hn' X' F' φ' t p w θ nIc nIU nIT

      fromGL₁ : (Γ : Con)
                {γ₁ : Interp.⟦_⟧C (Hv1 v0₁) (mv1 v0₁) Γ} {γ₂ : Interp.⟦_⟧C (Hv1 v1₁) (mv1 v1₁) Γ}
                {γ₃ : Interp.⟦_⟧C (Hv1 v2₁) (mv1 v2₁) Γ}
                {γ₁₂ : NatI.⟦_⟧Cᴺ ι₁₁ (Hv1 v0₁) (Hv1 v1₁) (mv1 v0₁) (mv1 v1₁) S₁₁ Sm₁₁ Γ γ₁ γ₂}
                {γ₂₃ : NatI.⟦_⟧Cᴺ ι₂₁ (Hv1 v1₁) (Hv1 v2₁) (mv1 v1₁) (mv1 v2₁) S₂₁ Sm₂₁ Γ γ₂ γ₃}
                {γ₁₃ : NatI.⟦_⟧Cᴺ (λ a → ι₂₁ (ι₁₁ a)) (Hv1 v0₁) (Hv1 v2₁) (mv1 v0₁) (mv1 v2₁) S₃₁ Sm₃₁ Γ γ₁ γ₃}
              → FaceG.TriAt ι₁₁ ι₂₁ (Hv1 v0₁) (Hv1 v1₁) (Hv1 v2₁) (mv1 v0₁) (mv1 v1₁) (mv1 v2₁)
                  (S₁₁ , Sm₁₁) (S₂₁ , Sm₂₁) (S₃₁ , Sm₃₁) (Tl₁ , Tlm₁)
                  Γ γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃
              → FaceG.TriAt ιLT ιθ HL HT HT' mL mT mT' (SLT , SmLT) (Sθ , Smθ) (SLT' , SmLT') (TLT , TLTm)
                  Γ γ₁ γ₂ γ₃ (Pk.cellTr HL HT mL mT ιLT Γ (sym eLT₁) γ₁₂) (Pk.cellTr HT HT' mT mT' ιθ Γ (sym eθ₁) γ₂₃)
                  (Pk.cellTr HL HT' mL mT' (λ a → ιθ (ιLT a)) Γ (sym e₃₁) γ₁₃)
      fromGL₁ = LM.Sp.AtD.AtL.from1·023 k n hn' X' F' φ' t p w θ nIc nIU nIT

      -- The round trips.
      roundεL₁ : (Γ : Con)
                {γ₁ : Interp.⟦_⟧C HL mL Γ} {γ₂ : Interp.⟦_⟧C HT mT Γ} {γ₃ : Interp.⟦_⟧C HT' mT' Γ}
                {γ₁₂ : NatI.⟦_⟧Cᴺ ιLT HL HT mL mT SLT SmLT Γ γ₁ γ₂}
                {γ₂₃ : NatI.⟦_⟧Cᴺ ιθ HT HT' mT mT' Sθ Smθ Γ γ₂ γ₃}
                {γ₁₃ : NatI.⟦_⟧Cᴺ (λ a → ιθ (ιLT a)) HL HT' mL mT' SLT' SmLT' Γ γ₁ γ₃}
                 (τ : FaceG.TriAt ιLT ιθ HL HT HT' mL mT mT' (SLT , SmLT) (Sθ , Smθ) (SLT' , SmLT') (TLT , TLTm)
                        Γ γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃)
               → tr3 (FaceG.TriAt ιLT ιθ HL HT HT' mL mT mT' (SLT , SmLT) (Sθ , Smθ) (SLT' , SmLT') (TLT , TLTm) Γ γ₁ γ₂ γ₃)
                     (PkT.cellTr-ε HL HT mL mT ιLT Γ eLT₁ γ₁₂) (PkT.cellTr-ε HT HT' mT mT' ιθ Γ eθ₁ γ₂₃)
                     (PkT.cellTr-ε HL HT' mL mT' (λ a → ιθ (ιLT a)) Γ e₃₁ γ₁₃)
                     (fromGL₁ Γ (toGL₁ Γ τ))
                 ≡ τ
      roundεL₁ = RM.Sp.AtD.AtL.roundε·1·023 k n hn' X' F' φ' t p w θ nIc nIU nIT

      -- The type-level legs: GivenTriangles.Step06's tmT (along toG), then
      -- the type triangles along GivenTriangles.ClosureConditionFaces's
      -- canonical-side path (toC's).
      cpL₁ = CCF.At.Gv.Cmp.canPath (CF.Sp.AtD.AtL.X1 k n hn' X' F' φ' t p w θ nIc nIU nIT) (CF.Sp.AtD.AtL.Hv1 k n hn' X' F' φ' t p w θ nIc nIU nIT) (CF.Sp.AtD.AtL.mv1 k n hn' X' F' φ' t p w θ nIc nIU nIT) (CF.Sp.AtD.AtL.mY1 k n hn' X' F' φ' t p w θ nIc nIU nIT) (CF.Sp.AtD.AtL.ι₁1·023 k n hn' X' F' φ' t p w θ nIc nIU nIT) (CF.Sp.AtD.AtL.G₁1·023 k n hn' X' F' φ' t p w θ nIc nIU nIT) (CF.Sp.AtD.AtL.GY₁1·023 k n hn' X' F' φ' t p w θ nIc nIU nIT) (CF.Sp.AtD.AtL.M₁1·023 k n hn' X' F' φ' t p w θ nIc nIU nIT) (CF.Sp.AtD.AtL.Y₁1·023 k n hn' X' F' φ' t p w θ nIc nIU nIT) (CF.Sp.AtD.AtL.ι₂1·023 k n hn' X' F' φ' t p w θ nIc nIU nIT) (CF.Sp.AtD.AtL.G₂1·023 k n hn' X' F' φ' t p w θ nIc nIU nIT) (CF.Sp.AtD.AtL.GY₂1·023 k n hn' X' F' φ' t p w θ nIc nIU nIT) (CF.Sp.AtD.AtL.M₂1·023 k n hn' X' F' φ' t p w θ nIc nIU nIT) (CF.Sp.AtD.AtL.Y₂1·023 k n hn' X' F' φ' t p w θ nIc nIU nIT) (CF.Sp.AtD.AtL.GY₃1·023 k n hn' X' F' φ' t p w θ nIc nIU nIT) (CF.Sp.AtD.AtL.Y₃1·023 k n hn' X' F' φ' t p w θ nIc nIU nIT)
               (CF.Sp.AtD.AtL.Tl1·023 k n hn' X' F' φ' t p w θ nIc nIU nIT , CF.Sp.AtD.AtL.Tlm1·023 k n hn' X' F' φ' t p w θ nIc nIU nIT)
               (CF.Sp.AtD.AtL.d₀1·023 k n hn' X' F' φ' t p w θ nIc nIU nIT) (CF.Sp.AtD.AtL.E1·023 k n hn' X' F' φ' t p w θ nIc nIU nIT) (CF.Sp.AtD.AtL.L1·023 k n hn' X' F' φ' t p w θ nIc nIU nIT) (CF.Sp.AtD.AtL.Q1·023 k n hn' X' F' φ' t p w θ nIc nIU nIT) (CF.Sp.AtD.AtL.R1·023 k n hn' X' F' φ' t p w θ nIc nIU nIT) (CF.Sp.AtD.AtL.dq1·023 k n hn' X' F' φ' t p w θ nIc nIU nIT) (CF.Sp.AtD.AtL.cc1·023 k n hn' X' F' φ' t p w θ nIc nIU nIT)

      tmGL₁ : (Γ : Con) (T : Ty Γ)
              {γ₁ : Interp.⟦_⟧C HL mL Γ} {γ₂ : Interp.⟦_⟧C HT mT Γ} {γ₃ : Interp.⟦_⟧C HT' mT' Γ}
              {γ₁₂ : NatI.⟦_⟧Cᴺ ιLT HL HT mL mT SLT SmLT Γ γ₁ γ₂}
              {γ₂₃ : NatI.⟦_⟧Cᴺ ιθ HT HT' mT mT' Sθ Smθ Γ γ₂ γ₃}
              {γ₁₃ : NatI.⟦_⟧Cᴺ (λ a → ιθ (ιLT a)) HL HT' mL mT' SLT' SmLT' Γ γ₁ γ₃}
              (γᵀ : FaceG.TriAt ιLT ιθ HL HT HT' mL mT mT' (SLT , SmLT) (Sθ , Smθ) (SLT' , SmLT') (TLT , TLTm)
                      Γ γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃)
              {x₁ : Interp.⟦_⟧T HL mL T γ₁} {x₂ : Interp.⟦_⟧T HT mT T γ₂} {x₃ : Interp.⟦_⟧T HT' mT' T γ₃}
              {x₁₂ : NatI.⟦_⟧Tᴺ ιLT HL HT mL mT SLT SmLT T γ₁₂ x₁ x₂}
              {x₂₃ : NatI.⟦_⟧Tᴺ ιθ HT HT' mT mT' Sθ Smθ T γ₂₃ x₂ x₃}
              {x₁₃ : NatI.⟦_⟧Tᴺ (λ a → ιθ (ιLT a)) HL HT' mL mT' SLT' SmLT' T γ₁₃ x₁ x₃}
            → FaceT.TyAt ιLT ιθ HL HT HT' mL mT mT' (SLT , SmLT) (Sθ , Smθ) (SLT' , SmLT') (TLT , TLTm)
                T γᵀ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃
            → FaceT.TyAt ι₁₁ ι₂₁ (Hv1 v0₁) (Hv1 v1₁) (Hv1 v2₁) (mv1 v0₁) (mv1 v1₁) (mv1 v2₁)
                (S₁₁ , Sm₁₁) (S₂₁ , Sm₂₁) (S₃₁ , Sm₃₁) (Tl₁ , Tlm₁)
                T (toGL₁ Γ γᵀ) x₁ x₂ x₃
                (PkT.tyTr HL HT mL mT ιLT Γ T eLT₁ x₁₂) (PkT.tyTr HT HT' mT mT' ιθ Γ T eθ₁ x₂₃) (PkT.tyTr HL HT' mL mT' (λ a → ιθ (ιLT a)) Γ T e₃₁ x₁₃)
      tmGL₁ Γ T γᵀ τ =
        TySide.tyS ι₁₁ ι₂₁ (Hv1 v0₁) (Hv1 v1₁) (Hv1 v2₁) (mv1 v0₁) (mv1 v1₁) (mv1 v2₁)
          (S₁₁ , Sm₁₁) (S₂₁ , Sm₂₁) (S₃₁ , Sm₃₁)
          Γ T (sym cpL₁) (LM.Sp.AtD.AtL.toG1·023 k n hn' X' F' φ' t p w θ nIc nIU nIT Γ γᵀ)
          (LM.Sp.AtD.AtL.tmT1·023 k n hn' X' F' φ' t p w θ nIc nIU nIT Γ T γᵀ τ)

      tmGL⁻₁ : (Γ : Con) (T : Ty Γ)
              {γ₁ : Interp.⟦_⟧C (Hv1 v0₁) (mv1 v0₁) Γ} {γ₂ : Interp.⟦_⟧C (Hv1 v1₁) (mv1 v1₁) Γ}
              {γ₃ : Interp.⟦_⟧C (Hv1 v2₁) (mv1 v2₁) Γ}
              {γ₁₂ : NatI.⟦_⟧Cᴺ ι₁₁ (Hv1 v0₁) (Hv1 v1₁) (mv1 v0₁) (mv1 v1₁) S₁₁ Sm₁₁ Γ γ₁ γ₂}
              {γ₂₃ : NatI.⟦_⟧Cᴺ ι₂₁ (Hv1 v1₁) (Hv1 v2₁) (mv1 v1₁) (mv1 v2₁) S₂₁ Sm₂₁ Γ γ₂ γ₃}
              {γ₁₃ : NatI.⟦_⟧Cᴺ (λ a → ι₂₁ (ι₁₁ a)) (Hv1 v0₁) (Hv1 v2₁) (mv1 v0₁) (mv1 v2₁) S₃₁ Sm₃₁ Γ γ₁ γ₃}
              (γᵀ : FaceG.TriAt ι₁₁ ι₂₁ (Hv1 v0₁) (Hv1 v1₁) (Hv1 v2₁) (mv1 v0₁) (mv1 v1₁) (mv1 v2₁)
                      (S₁₁ , Sm₁₁) (S₂₁ , Sm₂₁) (S₃₁ , Sm₃₁) (Tl₁ , Tlm₁)
                      Γ γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃)
              {x₁ : Interp.⟦_⟧T (Hv1 v0₁) (mv1 v0₁) T γ₁} {x₂ : Interp.⟦_⟧T (Hv1 v1₁) (mv1 v1₁) T γ₂}
              {x₃ : Interp.⟦_⟧T (Hv1 v2₁) (mv1 v2₁) T γ₃}
              {x₁₂ : NatI.⟦_⟧Tᴺ ι₁₁ (Hv1 v0₁) (Hv1 v1₁) (mv1 v0₁) (mv1 v1₁) S₁₁ Sm₁₁ T γ₁₂ x₁ x₂}
              {x₂₃ : NatI.⟦_⟧Tᴺ ι₂₁ (Hv1 v1₁) (Hv1 v2₁) (mv1 v1₁) (mv1 v2₁) S₂₁ Sm₂₁ T γ₂₃ x₂ x₃}
              {x₁₃ : NatI.⟦_⟧Tᴺ (λ a → ι₂₁ (ι₁₁ a)) (Hv1 v0₁) (Hv1 v2₁) (mv1 v0₁) (mv1 v2₁) S₃₁ Sm₃₁ T γ₁₃ x₁ x₃}
            → FaceT.TyAt ι₁₁ ι₂₁ (Hv1 v0₁) (Hv1 v1₁) (Hv1 v2₁) (mv1 v0₁) (mv1 v1₁) (mv1 v2₁)
                (S₁₁ , Sm₁₁) (S₂₁ , Sm₂₁) (S₃₁ , Sm₃₁) (Tl₁ , Tlm₁)
                T γᵀ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃
            → FaceT.TyAt ιLT ιθ HL HT HT' mL mT mT' (SLT , SmLT) (Sθ , Smθ) (SLT' , SmLT') (TLT , TLTm)
                T (fromGL₁ Γ γᵀ) x₁ x₂ x₃
                (PkT.tyTr HL HT mL mT ιLT Γ T (sym eLT₁) x₁₂) (PkT.tyTr HT HT' mT mT' ιθ Γ T (sym eθ₁) x₂₃) (PkT.tyTr HL HT' mL mT' (λ a → ιθ (ιLT a)) Γ T (sym e₃₁) x₁₃)
      tmGL⁻₁ Γ T γᵀ τ =
        LM.Sp.AtD.AtL.tmT⁻1·023 k n hn' X' F' φ' t p w θ nIc nIU nIT Γ T (LM.Sp.AtD.AtL.fromC1·023 k n hn' X' F' φ' t p w θ nIc nIU nIT Γ γᵀ)
          (TySide.tyS ι₁₁ ι₂₁ (Hv1 v0₁) (Hv1 v1₁) (Hv1 v2₁) (mv1 v0₁) (mv1 v1₁) (mv1 v2₁)
            (S₁₁ , Sm₁₁) (S₂₁ , Sm₂₁) (S₃₁ , Sm₃₁)
             Γ T cpL₁ γᵀ τ)

      ----------------------------------------------------------------
      -- Chain 2 = (L, U, T, T′): its face data at 023.

      X2 = CH.Sp.AtD.AtL.X₂ k n hn' X' F' φ' t p w θ nIc nIU nIT
      c2 = CH.Sp.AtD.AtL.c₂ k n hn' X' F' φ' t p w θ nIc nIU nIT
      Hv2 = CH.Sp.AtD.AtL.Hv₂ k n hn' X' F' φ' t p w θ nIc nIU nIT
      mv2 = CH.Sp.AtD.AtL.mv₂ k n hn' X' F' φ' t p w θ nIc nIU nIT
      lc2 = CH.Sp.AtD.AtL.lc₂ k n hn' X' F' φ' t p w θ nIc nIU nIT
      lm2 = CH.Sp.AtD.AtL.lm₂ k n hn' X' F' φ' t p w θ nIc nIU nIT
      cmp2 = CH.Sp.AtD.AtL.cmp₂ k n hn' X' F' φ' t p w θ nIc nIU nIT
      lcmp2 = CH.Sp.AtD.AtL.lcmp₂ k n hn' X' F' φ' t p w θ nIc nIU nIT

      v0₂ = (s023 ⊙ᵉ e01) ⊙ᵉ ν₀ ₑ1
      v1₂ = (s023 ⊙ᵉ e01) ⊙ᵉ ν₁'
      v2₂ = (s023 ⊙ᵉ e12) ⊙ᵉ ν₁'

      ι₁₂ = GCY.C.g ₑ3 X2 c2 Hv2 mv2 lc2 lm2 cmp2 lcmp2 (s023 ⊙ᵉ e01) ν₁'
      ι₂₂ = GCY.C.g ₑ3 X2 c2 Hv2 mv2 lc2 lm2 cmp2 lcmp2 (s023 ⊙ᵉ e12) ν₁'
      S₁₂ = GCY.C.S ₑ3 X2 c2 Hv2 mv2 lc2 lm2 cmp2 lcmp2 (s023 ⊙ᵉ e01)
      Sm₁₂ = GCY.C.Sm ₑ3 X2 c2 Hv2 mv2 lc2 lm2 cmp2 lcmp2 (s023 ⊙ᵉ e01)
      S₂₂ = GCY.C.S ₑ3 X2 c2 Hv2 mv2 lc2 lm2 cmp2 lcmp2 (s023 ⊙ᵉ e12)
      Sm₂₂ = GCY.C.Sm ₑ3 X2 c2 Hv2 mv2 lc2 lm2 cmp2 lcmp2 (s023 ⊙ᵉ e12)
      S₃₂ = GCY.C.S ₑ3 X2 c2 Hv2 mv2 lc2 lm2 cmp2 lcmp2 (s023 ⊙ᵉ e02)
      Sm₃₂ = GCY.C.Sm ₑ3 X2 c2 Hv2 mv2 lc2 lm2 cmp2 lcmp2 (s023 ⊙ᵉ e02)
      Tl₂ = GCY.C.Tl ₑ3 X2 c2 Hv2 mv2 lc2 lm2 cmp2 lcmp2 s023
      Tlm₂ = GCY.C.GC1.Tlm ₑ3 X2 c2 Hv2 mv2 lc2 lm2 cmp2 lcmp2 (GCY.clo ₑ3 X2 c2 Hv2 mv2 lc2 lm2 cmp2 lcmp2) s023

      -- The three edge paths (GivenTriangles.Step06's; the first two shared by
      -- every face through the chain edges LT·2, TT′·2).
      eLT₂ = LM.Sp.AtD.AtL.e·LT·2 k n hn' X' F' φ' t p w θ nIc nIU nIT
      eθ₂ = LM.Sp.AtD.AtL.e·TT′·2 k n hn' X' F' φ' t p w θ nIc nIU nIT
      e₃₂ = LM.Sp.AtD.AtL.e₃2·023 k n hn' X' F' φ' t p w θ nIc nIU nIT (LM.Sp.AtD.AtL.E2·023 k n hn' X' F' φ' t p w θ nIc nIU nIT)

      -- The leg and its inverse.
      toGL₂ : (Γ : Con)
              {γ₁ : Interp.⟦_⟧C HL mL Γ} {γ₂ : Interp.⟦_⟧C HT mT Γ} {γ₃ : Interp.⟦_⟧C HT' mT' Γ}
              {γ₁₂ : NatI.⟦_⟧Cᴺ ιLT HL HT mL mT SLT SmLT Γ γ₁ γ₂}
              {γ₂₃ : NatI.⟦_⟧Cᴺ ιθ HT HT' mT mT' Sθ Smθ Γ γ₂ γ₃}
              {γ₁₃ : NatI.⟦_⟧Cᴺ (λ a → ιθ (ιLT a)) HL HT' mL mT' SLT' SmLT' Γ γ₁ γ₃}
            → FaceG.TriAt ιLT ιθ HL HT HT' mL mT mT' (SLT , SmLT) (Sθ , Smθ) (SLT' , SmLT') (TLT , TLTm)
                Γ γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃
            → FaceG.TriAt ι₁₂ ι₂₂ (Hv2 v0₂) (Hv2 v1₂) (Hv2 v2₂) (mv2 v0₂) (mv2 v1₂) (mv2 v2₂)
                (S₁₂ , Sm₁₂) (S₂₂ , Sm₂₂) (S₃₂ , Sm₃₂) (Tl₂ , Tlm₂)
                Γ γ₁ γ₂ γ₃ (Pk.cellTr HL HT mL mT ιLT Γ eLT₂ γ₁₂) (Pk.cellTr HT HT' mT mT' ιθ Γ eθ₂ γ₂₃)
                (Pk.cellTr HL HT' mL mT' (λ a → ιθ (ιLT a)) Γ e₃₂ γ₁₃)
      toGL₂ = LM.Sp.AtD.AtL.to2·023 k n hn' X' F' φ' t p w θ nIc nIU nIT

      fromGL₂ : (Γ : Con)
                {γ₁ : Interp.⟦_⟧C (Hv2 v0₂) (mv2 v0₂) Γ} {γ₂ : Interp.⟦_⟧C (Hv2 v1₂) (mv2 v1₂) Γ}
                {γ₃ : Interp.⟦_⟧C (Hv2 v2₂) (mv2 v2₂) Γ}
                {γ₁₂ : NatI.⟦_⟧Cᴺ ι₁₂ (Hv2 v0₂) (Hv2 v1₂) (mv2 v0₂) (mv2 v1₂) S₁₂ Sm₁₂ Γ γ₁ γ₂}
                {γ₂₃ : NatI.⟦_⟧Cᴺ ι₂₂ (Hv2 v1₂) (Hv2 v2₂) (mv2 v1₂) (mv2 v2₂) S₂₂ Sm₂₂ Γ γ₂ γ₃}
                {γ₁₃ : NatI.⟦_⟧Cᴺ (λ a → ι₂₂ (ι₁₂ a)) (Hv2 v0₂) (Hv2 v2₂) (mv2 v0₂) (mv2 v2₂) S₃₂ Sm₃₂ Γ γ₁ γ₃}
              → FaceG.TriAt ι₁₂ ι₂₂ (Hv2 v0₂) (Hv2 v1₂) (Hv2 v2₂) (mv2 v0₂) (mv2 v1₂) (mv2 v2₂)
                  (S₁₂ , Sm₁₂) (S₂₂ , Sm₂₂) (S₃₂ , Sm₃₂) (Tl₂ , Tlm₂)
                  Γ γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃
              → FaceG.TriAt ιLT ιθ HL HT HT' mL mT mT' (SLT , SmLT) (Sθ , Smθ) (SLT' , SmLT') (TLT , TLTm)
                  Γ γ₁ γ₂ γ₃ (Pk.cellTr HL HT mL mT ιLT Γ (sym eLT₂) γ₁₂) (Pk.cellTr HT HT' mT mT' ιθ Γ (sym eθ₂) γ₂₃)
                  (Pk.cellTr HL HT' mL mT' (λ a → ιθ (ιLT a)) Γ (sym e₃₂) γ₁₃)
      fromGL₂ = LM.Sp.AtD.AtL.from2·023 k n hn' X' F' φ' t p w θ nIc nIU nIT

      -- The round trips.
      roundεL₂ : (Γ : Con)
                {γ₁ : Interp.⟦_⟧C HL mL Γ} {γ₂ : Interp.⟦_⟧C HT mT Γ} {γ₃ : Interp.⟦_⟧C HT' mT' Γ}
                {γ₁₂ : NatI.⟦_⟧Cᴺ ιLT HL HT mL mT SLT SmLT Γ γ₁ γ₂}
                {γ₂₃ : NatI.⟦_⟧Cᴺ ιθ HT HT' mT mT' Sθ Smθ Γ γ₂ γ₃}
                {γ₁₃ : NatI.⟦_⟧Cᴺ (λ a → ιθ (ιLT a)) HL HT' mL mT' SLT' SmLT' Γ γ₁ γ₃}
                 (τ : FaceG.TriAt ιLT ιθ HL HT HT' mL mT mT' (SLT , SmLT) (Sθ , Smθ) (SLT' , SmLT') (TLT , TLTm)
                        Γ γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃)
               → tr3 (FaceG.TriAt ιLT ιθ HL HT HT' mL mT mT' (SLT , SmLT) (Sθ , Smθ) (SLT' , SmLT') (TLT , TLTm) Γ γ₁ γ₂ γ₃)
                     (PkT.cellTr-ε HL HT mL mT ιLT Γ eLT₂ γ₁₂) (PkT.cellTr-ε HT HT' mT mT' ιθ Γ eθ₂ γ₂₃)
                     (PkT.cellTr-ε HL HT' mL mT' (λ a → ιθ (ιLT a)) Γ e₃₂ γ₁₃)
                     (fromGL₂ Γ (toGL₂ Γ τ))
                 ≡ τ
      roundεL₂ = RM.Sp.AtD.AtL.roundε·2·023 k n hn' X' F' φ' t p w θ nIc nIU nIT

      -- The type-level legs: GivenTriangles.Step06's tmT (along toG), then
      -- the type triangles along GivenTriangles.ClosureConditionFaces's
      -- canonical-side path (toC's).
      cpL₂ = CCF.At.Gv.Cmp.canPath (CF.Sp.AtD.AtL.X2 k n hn' X' F' φ' t p w θ nIc nIU nIT) (CF.Sp.AtD.AtL.Hv2 k n hn' X' F' φ' t p w θ nIc nIU nIT) (CF.Sp.AtD.AtL.mv2 k n hn' X' F' φ' t p w θ nIc nIU nIT) (CF.Sp.AtD.AtL.mY2 k n hn' X' F' φ' t p w θ nIc nIU nIT) (CF.Sp.AtD.AtL.ι₁2·023 k n hn' X' F' φ' t p w θ nIc nIU nIT) (CF.Sp.AtD.AtL.G₁2·023 k n hn' X' F' φ' t p w θ nIc nIU nIT) (CF.Sp.AtD.AtL.GY₁2·023 k n hn' X' F' φ' t p w θ nIc nIU nIT) (CF.Sp.AtD.AtL.M₁2·023 k n hn' X' F' φ' t p w θ nIc nIU nIT) (CF.Sp.AtD.AtL.Y₁2·023 k n hn' X' F' φ' t p w θ nIc nIU nIT) (CF.Sp.AtD.AtL.ι₂2·023 k n hn' X' F' φ' t p w θ nIc nIU nIT) (CF.Sp.AtD.AtL.G₂2·023 k n hn' X' F' φ' t p w θ nIc nIU nIT) (CF.Sp.AtD.AtL.GY₂2·023 k n hn' X' F' φ' t p w θ nIc nIU nIT) (CF.Sp.AtD.AtL.M₂2·023 k n hn' X' F' φ' t p w θ nIc nIU nIT) (CF.Sp.AtD.AtL.Y₂2·023 k n hn' X' F' φ' t p w θ nIc nIU nIT) (CF.Sp.AtD.AtL.GY₃2·023 k n hn' X' F' φ' t p w θ nIc nIU nIT) (CF.Sp.AtD.AtL.Y₃2·023 k n hn' X' F' φ' t p w θ nIc nIU nIT)
               (CF.Sp.AtD.AtL.Tl2·023 k n hn' X' F' φ' t p w θ nIc nIU nIT , CF.Sp.AtD.AtL.Tlm2·023 k n hn' X' F' φ' t p w θ nIc nIU nIT)
               (CF.Sp.AtD.AtL.d₀2·023 k n hn' X' F' φ' t p w θ nIc nIU nIT) (CF.Sp.AtD.AtL.E2·023 k n hn' X' F' φ' t p w θ nIc nIU nIT) (CF.Sp.AtD.AtL.L2·023 k n hn' X' F' φ' t p w θ nIc nIU nIT) (CF.Sp.AtD.AtL.Q2·023 k n hn' X' F' φ' t p w θ nIc nIU nIT) (CF.Sp.AtD.AtL.R2·023 k n hn' X' F' φ' t p w θ nIc nIU nIT) (CF.Sp.AtD.AtL.dq2·023 k n hn' X' F' φ' t p w θ nIc nIU nIT) (CF.Sp.AtD.AtL.cc2·023 k n hn' X' F' φ' t p w θ nIc nIU nIT)

      tmGL₂ : (Γ : Con) (T : Ty Γ)
              {γ₁ : Interp.⟦_⟧C HL mL Γ} {γ₂ : Interp.⟦_⟧C HT mT Γ} {γ₃ : Interp.⟦_⟧C HT' mT' Γ}
              {γ₁₂ : NatI.⟦_⟧Cᴺ ιLT HL HT mL mT SLT SmLT Γ γ₁ γ₂}
              {γ₂₃ : NatI.⟦_⟧Cᴺ ιθ HT HT' mT mT' Sθ Smθ Γ γ₂ γ₃}
              {γ₁₃ : NatI.⟦_⟧Cᴺ (λ a → ιθ (ιLT a)) HL HT' mL mT' SLT' SmLT' Γ γ₁ γ₃}
              (γᵀ : FaceG.TriAt ιLT ιθ HL HT HT' mL mT mT' (SLT , SmLT) (Sθ , Smθ) (SLT' , SmLT') (TLT , TLTm)
                      Γ γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃)
              {x₁ : Interp.⟦_⟧T HL mL T γ₁} {x₂ : Interp.⟦_⟧T HT mT T γ₂} {x₃ : Interp.⟦_⟧T HT' mT' T γ₃}
              {x₁₂ : NatI.⟦_⟧Tᴺ ιLT HL HT mL mT SLT SmLT T γ₁₂ x₁ x₂}
              {x₂₃ : NatI.⟦_⟧Tᴺ ιθ HT HT' mT mT' Sθ Smθ T γ₂₃ x₂ x₃}
              {x₁₃ : NatI.⟦_⟧Tᴺ (λ a → ιθ (ιLT a)) HL HT' mL mT' SLT' SmLT' T γ₁₃ x₁ x₃}
            → FaceT.TyAt ιLT ιθ HL HT HT' mL mT mT' (SLT , SmLT) (Sθ , Smθ) (SLT' , SmLT') (TLT , TLTm)
                T γᵀ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃
            → FaceT.TyAt ι₁₂ ι₂₂ (Hv2 v0₂) (Hv2 v1₂) (Hv2 v2₂) (mv2 v0₂) (mv2 v1₂) (mv2 v2₂)
                (S₁₂ , Sm₁₂) (S₂₂ , Sm₂₂) (S₃₂ , Sm₃₂) (Tl₂ , Tlm₂)
                T (toGL₂ Γ γᵀ) x₁ x₂ x₃
                (PkT.tyTr HL HT mL mT ιLT Γ T eLT₂ x₁₂) (PkT.tyTr HT HT' mT mT' ιθ Γ T eθ₂ x₂₃) (PkT.tyTr HL HT' mL mT' (λ a → ιθ (ιLT a)) Γ T e₃₂ x₁₃)
      tmGL₂ Γ T γᵀ τ =
        TySide.tyS ι₁₂ ι₂₂ (Hv2 v0₂) (Hv2 v1₂) (Hv2 v2₂) (mv2 v0₂) (mv2 v1₂) (mv2 v2₂)
          (S₁₂ , Sm₁₂) (S₂₂ , Sm₂₂) (S₃₂ , Sm₃₂)
          Γ T (sym cpL₂) (LM.Sp.AtD.AtL.toG2·023 k n hn' X' F' φ' t p w θ nIc nIU nIT Γ γᵀ)
          (LM.Sp.AtD.AtL.tmT2·023 k n hn' X' F' φ' t p w θ nIc nIU nIT Γ T γᵀ τ)

      tmGL⁻₂ : (Γ : Con) (T : Ty Γ)
              {γ₁ : Interp.⟦_⟧C (Hv2 v0₂) (mv2 v0₂) Γ} {γ₂ : Interp.⟦_⟧C (Hv2 v1₂) (mv2 v1₂) Γ}
              {γ₃ : Interp.⟦_⟧C (Hv2 v2₂) (mv2 v2₂) Γ}
              {γ₁₂ : NatI.⟦_⟧Cᴺ ι₁₂ (Hv2 v0₂) (Hv2 v1₂) (mv2 v0₂) (mv2 v1₂) S₁₂ Sm₁₂ Γ γ₁ γ₂}
              {γ₂₃ : NatI.⟦_⟧Cᴺ ι₂₂ (Hv2 v1₂) (Hv2 v2₂) (mv2 v1₂) (mv2 v2₂) S₂₂ Sm₂₂ Γ γ₂ γ₃}
              {γ₁₃ : NatI.⟦_⟧Cᴺ (λ a → ι₂₂ (ι₁₂ a)) (Hv2 v0₂) (Hv2 v2₂) (mv2 v0₂) (mv2 v2₂) S₃₂ Sm₃₂ Γ γ₁ γ₃}
              (γᵀ : FaceG.TriAt ι₁₂ ι₂₂ (Hv2 v0₂) (Hv2 v1₂) (Hv2 v2₂) (mv2 v0₂) (mv2 v1₂) (mv2 v2₂)
                      (S₁₂ , Sm₁₂) (S₂₂ , Sm₂₂) (S₃₂ , Sm₃₂) (Tl₂ , Tlm₂)
                      Γ γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃)
              {x₁ : Interp.⟦_⟧T (Hv2 v0₂) (mv2 v0₂) T γ₁} {x₂ : Interp.⟦_⟧T (Hv2 v1₂) (mv2 v1₂) T γ₂}
              {x₃ : Interp.⟦_⟧T (Hv2 v2₂) (mv2 v2₂) T γ₃}
              {x₁₂ : NatI.⟦_⟧Tᴺ ι₁₂ (Hv2 v0₂) (Hv2 v1₂) (mv2 v0₂) (mv2 v1₂) S₁₂ Sm₁₂ T γ₁₂ x₁ x₂}
              {x₂₃ : NatI.⟦_⟧Tᴺ ι₂₂ (Hv2 v1₂) (Hv2 v2₂) (mv2 v1₂) (mv2 v2₂) S₂₂ Sm₂₂ T γ₂₃ x₂ x₃}
              {x₁₃ : NatI.⟦_⟧Tᴺ (λ a → ι₂₂ (ι₁₂ a)) (Hv2 v0₂) (Hv2 v2₂) (mv2 v0₂) (mv2 v2₂) S₃₂ Sm₃₂ T γ₁₃ x₁ x₃}
            → FaceT.TyAt ι₁₂ ι₂₂ (Hv2 v0₂) (Hv2 v1₂) (Hv2 v2₂) (mv2 v0₂) (mv2 v1₂) (mv2 v2₂)
                (S₁₂ , Sm₁₂) (S₂₂ , Sm₂₂) (S₃₂ , Sm₃₂) (Tl₂ , Tlm₂)
                T γᵀ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃
            → FaceT.TyAt ιLT ιθ HL HT HT' mL mT mT' (SLT , SmLT) (Sθ , Smθ) (SLT' , SmLT') (TLT , TLTm)
                T (fromGL₂ Γ γᵀ) x₁ x₂ x₃
                (PkT.tyTr HL HT mL mT ιLT Γ T (sym eLT₂) x₁₂) (PkT.tyTr HT HT' mT mT' ιθ Γ T (sym eθ₂) x₂₃) (PkT.tyTr HL HT' mL mT' (λ a → ιθ (ιLT a)) Γ T (sym e₃₂) x₁₃)
      tmGL⁻₂ Γ T γᵀ τ =
        LM.Sp.AtD.AtL.tmT⁻2·023 k n hn' X' F' φ' t p w θ nIc nIU nIT Γ T (LM.Sp.AtD.AtL.fromC2·023 k n hn' X' F' φ' t p w θ nIc nIU nIT Γ γᵀ)
          (TySide.tyS ι₁₂ ι₂₂ (Hv2 v0₂) (Hv2 v1₂) (Hv2 v2₂) (mv2 v0₂) (mv2 v1₂) (mv2 v2₂)
            (S₁₂ , Sm₁₂) (S₂₂ , Sm₂₂) (S₃₂ , Sm₃₂)
             Γ T cpL₂ γᵀ τ)
