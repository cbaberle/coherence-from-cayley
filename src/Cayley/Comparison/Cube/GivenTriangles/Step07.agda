{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- Carrying a triangle of cells to the canonical form and back is the
-- identity, if this holds for each of the two moves that make up the
-- passage.
--
--   Round.roundε   the round trip of a face's composite move toC ∘ toG and
--                  fromG ∘ fromC, for any toC and fromC with their own round
--                  trip, up to cellTr-ε at the three edges (Step05's toG-ε,
--                  and naturality of toC in the cells).
------------------------------------------------------------------------

module Cayley.Comparison.Cube.GivenTriangles.Step07 where

open import Cayley.Foundations.Prelude
open import Cayley.Correctness.Syntax.Base using (module Syntax ; module Interp)
open import Cayley.Comparison.Naturality.Relation using (module NatI)
open import Cayley.Comparison.Cube.Setup.GraphPackages using (module Pk)
open import Cayley.Comparison.Cube.GivenTriangles.Step01 using (module FaceG ; tr3)
open import Cayley.Comparison.Cube.GivenTriangles.Step05 using (module PkT ; module FaceT)

open Syntax using (Con)

------------------------------------------------------------------------
-- One edge: three closures over one relation.

  -- Cells and type cells along a triangle of package paths.
  -- (Γ is bound before matching refl.)

------------------------------------------------------------------------
-- One face: the round trips of the composite moves.

module Round {Ob₁ Ob₂ Ob₃ : Set} (ι₁ : Ob₁ → Ob₂) (ι₂ : Ob₂ → Ob₃)
             (H₁ : Ob₁ → Ob₁ → Set) (H₂ : Ob₂ → Ob₂ → Set) (H₃ : Ob₃ → Ob₃ → Set)
             (m₁ : (a b c : Ob₁) → H₁ b c → H₁ a b → H₁ a c) (m₂ : (a b c : Ob₂) → H₂ b c → H₂ a b → H₂ a c)
             (m₃ : (a b c : Ob₃) → H₃ b c → H₃ a b → H₃ a c) where

  private
    Pkg₁ = Pk.Pkg H₁ H₂ m₁ m₂ ι₁
    Pkg₂ = Pk.Pkg H₂ H₃ m₂ m₃ ι₂
    Pkg₃ = Pk.Pkg H₁ H₃ m₁ m₃ (λ a → ι₂ (ι₁ a))
    Side3 = FaceG.Side3 ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃
    trSide3 = FaceG.trSide3 ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃
    TriAt = FaceG.TriAt ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃
    toG = FaceG.toG ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃
    fromG = FaceG.fromG ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃
    cellTr-ε₁ = PkT.cellTr-ε H₁ H₂ m₁ m₂ ι₁
    cellTr-ε₂ = PkT.cellTr-ε H₂ H₃ m₂ m₃ ι₂
    cellTr-ε₃ = PkT.cellTr-ε H₁ H₃ m₁ m₃ (λ a → ι₂ (ι₁ a))

  module _ {P₁ P₁' : Pkg₁} {P₂ P₂' : Pkg₂} {P₃ P₃' : Pkg₃}
           (e₁ : P₁ ≡ P₁') (e₂ : P₂ ≡ P₂') (e₃ : P₃ ≡ P₃') {D : Side3 P₁ P₂ P₃} {D' : Side3 P₁' P₂' P₃'}
           (σ : trSide3 e₁ e₂ e₃ D ≡ D')
           (TC : (Γ : Con) (γ₁ : Interp.⟦_⟧C H₁ m₁ Γ) (γ₂ : Interp.⟦_⟧C H₂ m₂ Γ) (γ₃ : Interp.⟦_⟧C H₃ m₃ Γ)
               → NatI.⟦_⟧Cᴺ ι₁ H₁ H₂ m₁ m₂ (fst P₁') (snd P₁') Γ γ₁ γ₂
               → NatI.⟦_⟧Cᴺ ι₂ H₂ H₃ m₂ m₃ (fst P₂') (snd P₂') Γ γ₂ γ₃
               → NatI.⟦_⟧Cᴺ (λ a → ι₂ (ι₁ a)) H₁ H₃ m₁ m₃ (fst P₃') (snd P₃') Γ γ₁ γ₃ → Set)
           (toC : (Γ : Con) {γ₁ : Interp.⟦_⟧C H₁ m₁ Γ} {γ₂ : Interp.⟦_⟧C H₂ m₂ Γ} {γ₃ : Interp.⟦_⟧C H₃ m₃ Γ}
                  {γ₁₂ : NatI.⟦_⟧Cᴺ ι₁ H₁ H₂ m₁ m₂ (fst P₁') (snd P₁') Γ γ₁ γ₂}
                  {γ₂₃ : NatI.⟦_⟧Cᴺ ι₂ H₂ H₃ m₂ m₃ (fst P₂') (snd P₂') Γ γ₂ γ₃}
                  {γ₁₃ : NatI.⟦_⟧Cᴺ (λ a → ι₂ (ι₁ a)) H₁ H₃ m₁ m₃ (fst P₃') (snd P₃') Γ γ₁ γ₃}
                → TriAt P₁' P₂' P₃' D' Γ γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃ → TC Γ γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃)
           (fromC : (Γ : Con) {γ₁ : Interp.⟦_⟧C H₁ m₁ Γ} {γ₂ : Interp.⟦_⟧C H₂ m₂ Γ} {γ₃ : Interp.⟦_⟧C H₃ m₃ Γ}
                    {γ₁₂ : NatI.⟦_⟧Cᴺ ι₁ H₁ H₂ m₁ m₂ (fst P₁') (snd P₁') Γ γ₁ γ₂}
                    {γ₂₃ : NatI.⟦_⟧Cᴺ ι₂ H₂ H₃ m₂ m₃ (fst P₂') (snd P₂') Γ γ₂ γ₃}
                    {γ₁₃ : NatI.⟦_⟧Cᴺ (λ a → ι₂ (ι₁ a)) H₁ H₃ m₁ m₃ (fst P₃') (snd P₃') Γ γ₁ γ₃}
                  → TC Γ γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃ → TriAt P₁' P₂' P₃' D' Γ γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃) where

    roundε : ((Γ : Con) {γ₁ : Interp.⟦_⟧C H₁ m₁ Γ} {γ₂ : Interp.⟦_⟧C H₂ m₂ Γ} {γ₃ : Interp.⟦_⟧C H₃ m₃ Γ}
              {γ₁₂ : NatI.⟦_⟧Cᴺ ι₁ H₁ H₂ m₁ m₂ (fst P₁') (snd P₁') Γ γ₁ γ₂}
              {γ₂₃ : NatI.⟦_⟧Cᴺ ι₂ H₂ H₃ m₂ m₃ (fst P₂') (snd P₂') Γ γ₂ γ₃}
              {γ₁₃ : NatI.⟦_⟧Cᴺ (λ a → ι₂ (ι₁ a)) H₁ H₃ m₁ m₃ (fst P₃') (snd P₃') Γ γ₁ γ₃}
              (t : TriAt P₁' P₂' P₃' D' Γ γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃) → fromC Γ (toC Γ t) ≡ t)
           → (Γ : Con) {γ₁ : Interp.⟦_⟧C H₁ m₁ Γ} {γ₂ : Interp.⟦_⟧C H₂ m₂ Γ} {γ₃ : Interp.⟦_⟧C H₃ m₃ Γ}
             {γ₁₂ : NatI.⟦_⟧Cᴺ ι₁ H₁ H₂ m₁ m₂ (fst P₁) (snd P₁) Γ γ₁ γ₂}
             {γ₂₃ : NatI.⟦_⟧Cᴺ ι₂ H₂ H₃ m₂ m₃ (fst P₂) (snd P₂) Γ γ₂ γ₃}
             {γ₁₃ : NatI.⟦_⟧Cᴺ (λ a → ι₂ (ι₁ a)) H₁ H₃ m₁ m₃ (fst P₃) (snd P₃) Γ γ₁ γ₃}
             (t : TriAt P₁ P₂ P₃ D Γ γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃)
           → tr3 (TriAt P₁ P₂ P₃ D Γ γ₁ γ₂ γ₃) (cellTr-ε₁ Γ e₁ γ₁₂) (cellTr-ε₂ Γ e₂ γ₂₃) (cellTr-ε₃ Γ e₃ γ₁₃)
                 (fromG e₁ e₂ e₃ σ Γ (fromC Γ (toC Γ (toG e₁ e₂ e₃ σ Γ t))))
             ≡ t
    roundε fromC-toC Γ {γ₁} {γ₂} {γ₃} {γ₁₂} {γ₂₃} {γ₁₃} t =
      ap (tr3 (TriAt P₁ P₂ P₃ D Γ γ₁ γ₂ γ₃) (cellTr-ε₁ Γ e₁ γ₁₂) (cellTr-ε₂ Γ e₂ γ₂₃) (cellTr-ε₃ Γ e₃ γ₁₃))
         (ap (fromG e₁ e₂ e₃ σ Γ) (fromC-toC Γ (toG e₁ e₂ e₃ σ Γ t)))
      ∙ FaceT.toG-ε ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ e₁ e₂ e₃ σ Γ t
