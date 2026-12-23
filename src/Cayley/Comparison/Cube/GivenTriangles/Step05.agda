{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- When triangles of cells move along paths of naturality data, as in Step01,
-- so do the triangles of values over them, and moving there and back is the
-- identity.
--
--   PkT.tyTr     NatI's relations of values in a type A, carried along a
--                path of packages e, over the context relation carried by
--                Pk.cellTr e;
--   PkT.cellTr-ε   cellTr (sym e) ∘ cellTr e is the identity (J on e);
--   FaceT.tmG, tmG⁻   NatTri's triangles of values in A over FaceG.triG's
--                (resp. triG⁻'s) context triangles, with the values on the
--                three edges carried by tyTr: the same J on e₁, e₂, e₃, and
--                σ as triG;
--   FaceT.toG-ε   the round trip fromG ∘ toG, up to cellTr-ε at the three
--                edges (tr3).
------------------------------------------------------------------------

module Cayley.Comparison.Cube.GivenTriangles.Step05 where

open import Cayley.Foundations.Prelude
open import Cayley.Correctness.Syntax.Base using (module Syntax ; module Interp)
open import Cayley.Comparison.Naturality.Relation using (module NatI)
open import Cayley.Comparison.Naturality.Triangles.Main using (module NatTri)
open import Cayley.Comparison.Cube.Setup.GraphPackages using (module Pk)
open import Cayley.Comparison.Cube.GivenTriangles.Step01 using (module FaceG ; tr3)

open Syntax using (Con ; Ty)

------------------------------------------------------------------------
-- One edge.

module PkT {A B : Set} (HA : A → A → Set) (HB : B → B → Set)
           (mA : (a b c : A) → HA b c → HA a b → HA a c) (mB : (a b c : B) → HB b c → HB a b → HB a c)
           (f : A → B) where

  tyTr : (Γ : Con) (T : Ty Γ) {γ₁ : Interp.⟦_⟧C HA mA Γ} {γ₂ : Interp.⟦_⟧C HB mB Γ}
         {P P' : Pk.Pkg HA HB mA mB f} (e : P ≡ P')
         {γ₁₂ : NatI.⟦_⟧Cᴺ f HA HB mA mB (fst P) (snd P) Γ γ₁ γ₂}
         {x₁ : Interp.⟦_⟧T HA mA T γ₁} {x₂ : Interp.⟦_⟧T HB mB T γ₂}
       → NatI.⟦_⟧Tᴺ f HA HB mA mB (fst P) (snd P) T γ₁₂ x₁ x₂
       → NatI.⟦_⟧Tᴺ f HA HB mA mB (fst P') (snd P') T (Pk.cellTr HA HB mA mB f Γ e γ₁₂) x₁ x₂
  tyTr Γ T refl t = t

  cellTr-ε : (Γ : Con) {γ₁ : Interp.⟦_⟧C HA mA Γ} {γ₂ : Interp.⟦_⟧C HB mB Γ}
             {P P' : Pk.Pkg HA HB mA mB f} (e : P ≡ P') (γ₁₂ : NatI.⟦_⟧Cᴺ f HA HB mA mB (fst P) (snd P) Γ γ₁ γ₂)
           → Pk.cellTr HA HB mA mB f Γ (sym e) (Pk.cellTr HA HB mA mB f Γ e γ₁₂) ≡ γ₁₂
  cellTr-ε Γ refl γ₁₂ = refl

------------------------------------------------------------------------
-- One face.

module FaceT {Ob₁ Ob₂ Ob₃ : Set} (ι₁ : Ob₁ → Ob₂) (ι₂ : Ob₂ → Ob₃)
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
    triG = FaceG.triG ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃
    triG⁻ = FaceG.triG⁻ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃

  TyAt : (P₁ : Pkg₁) (P₂ : Pkg₂) (P₃ : Pkg₃) (D : Side3 P₁ P₂ P₃) {Γ : Con} (T : Ty Γ)
         {γ₁ : Interp.⟦_⟧C H₁ m₁ Γ} {γ₂ : Interp.⟦_⟧C H₂ m₂ Γ} {γ₃ : Interp.⟦_⟧C H₃ m₃ Γ}
         {γ₁₂ : NatI.⟦_⟧Cᴺ ι₁ H₁ H₂ m₁ m₂ (fst P₁) (snd P₁) Γ γ₁ γ₂}
         {γ₂₃ : NatI.⟦_⟧Cᴺ ι₂ H₂ H₃ m₂ m₃ (fst P₂) (snd P₂) Γ γ₂ γ₃}
         {γ₁₃ : NatI.⟦_⟧Cᴺ (λ a → ι₂ (ι₁ a)) H₁ H₃ m₁ m₃ (fst P₃) (snd P₃) Γ γ₁ γ₃}
       → TriAt P₁ P₂ P₃ D Γ γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃
       → (x₁ : Interp.⟦_⟧T H₁ m₁ T γ₁) (x₂ : Interp.⟦_⟧T H₂ m₂ T γ₂) (x₃ : Interp.⟦_⟧T H₃ m₃ T γ₃)
       → NatI.⟦_⟧Tᴺ ι₁ H₁ H₂ m₁ m₂ (fst P₁) (snd P₁) T γ₁₂ x₁ x₂
       → NatI.⟦_⟧Tᴺ ι₂ H₂ H₃ m₂ m₃ (fst P₂) (snd P₂) T γ₂₃ x₂ x₃
       → NatI.⟦_⟧Tᴺ (λ a → ι₂ (ι₁ a)) H₁ H₃ m₁ m₃ (fst P₃) (snd P₃) T γ₁₃ x₁ x₃ → Set
  TyAt P₁ P₂ P₃ D T γᵀ =
    NatTri.⟦_⟧Tᵀ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ (fst P₁) (snd P₁) (fst P₂) (snd P₂) (fst P₃) (snd P₃) (fst D) (snd D) T γᵀ

  -- Type triangles along three paths of packages and a path of sides.
  private
    tmGc : (Γ : Con) (T : Ty Γ) {γ₁ : Interp.⟦_⟧C H₁ m₁ Γ} {γ₂ : Interp.⟦_⟧C H₂ m₂ Γ} {γ₃ : Interp.⟦_⟧C H₃ m₃ Γ}
           {P₁ P₁' : Pkg₁} {P₂ P₂' : Pkg₂} {P₃ P₃' : Pkg₃}
           (e₁ : P₁ ≡ P₁') (e₂ : P₂ ≡ P₂') (e₃ : P₃ ≡ P₃') {D : Side3 P₁ P₂ P₃} {D' : Side3 P₁' P₂' P₃'}
           (σ : trSide3 e₁ e₂ e₃ D ≡ D')
           {γ₁₂ : NatI.⟦_⟧Cᴺ ι₁ H₁ H₂ m₁ m₂ (fst P₁) (snd P₁) Γ γ₁ γ₂}
           {γ₂₃ : NatI.⟦_⟧Cᴺ ι₂ H₂ H₃ m₂ m₃ (fst P₂) (snd P₂) Γ γ₂ γ₃}
           {γ₁₃ : NatI.⟦_⟧Cᴺ (λ a → ι₂ (ι₁ a)) H₁ H₃ m₁ m₃ (fst P₃) (snd P₃) Γ γ₁ γ₃}
           (γᵀ : TriAt P₁ P₂ P₃ D Γ γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃)
           {x₁ : Interp.⟦_⟧T H₁ m₁ T γ₁} {x₂ : Interp.⟦_⟧T H₂ m₂ T γ₂} {x₃ : Interp.⟦_⟧T H₃ m₃ T γ₃}
           {x₁₂ : NatI.⟦_⟧Tᴺ ι₁ H₁ H₂ m₁ m₂ (fst P₁) (snd P₁) T γ₁₂ x₁ x₂}
           {x₂₃ : NatI.⟦_⟧Tᴺ ι₂ H₂ H₃ m₂ m₃ (fst P₂) (snd P₂) T γ₂₃ x₂ x₃}
           {x₁₃ : NatI.⟦_⟧Tᴺ (λ a → ι₂ (ι₁ a)) H₁ H₃ m₁ m₃ (fst P₃) (snd P₃) T γ₁₃ x₁ x₃}
         → TyAt P₁ P₂ P₃ D T γᵀ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃
         → TyAt P₁' P₂' P₃' D' T (triG Γ e₁ e₂ e₃ σ γᵀ) x₁ x₂ x₃
           (PkT.tyTr H₁ H₂ m₁ m₂ ι₁ Γ T e₁ x₁₂) (PkT.tyTr H₂ H₃ m₂ m₃ ι₂ Γ T e₂ x₂₃)
           (PkT.tyTr H₁ H₃ m₁ m₃ (λ a → ι₂ (ι₁ a)) Γ T e₃ x₁₃)
    tmGc Γ T refl refl refl refl γᵀ t = t

  tmG : {P₁ P₁' : Pkg₁} {P₂ P₂' : Pkg₂} {P₃ P₃' : Pkg₃}
        (e₁ : P₁ ≡ P₁') (e₂ : P₂ ≡ P₂') (e₃ : P₃ ≡ P₃') {D : Side3 P₁ P₂ P₃} {D' : Side3 P₁' P₂' P₃'}
        (σ : trSide3 e₁ e₂ e₃ D ≡ D')
        (Γ : Con) (T : Ty Γ) {γ₁ : Interp.⟦_⟧C H₁ m₁ Γ} {γ₂ : Interp.⟦_⟧C H₂ m₂ Γ} {γ₃ : Interp.⟦_⟧C H₃ m₃ Γ}
        {γ₁₂ : NatI.⟦_⟧Cᴺ ι₁ H₁ H₂ m₁ m₂ (fst P₁) (snd P₁) Γ γ₁ γ₂}
        {γ₂₃ : NatI.⟦_⟧Cᴺ ι₂ H₂ H₃ m₂ m₃ (fst P₂) (snd P₂) Γ γ₂ γ₃}
        {γ₁₃ : NatI.⟦_⟧Cᴺ (λ a → ι₂ (ι₁ a)) H₁ H₃ m₁ m₃ (fst P₃) (snd P₃) Γ γ₁ γ₃}
        (γᵀ : TriAt P₁ P₂ P₃ D Γ γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃)
        {x₁ : Interp.⟦_⟧T H₁ m₁ T γ₁} {x₂ : Interp.⟦_⟧T H₂ m₂ T γ₂} {x₃ : Interp.⟦_⟧T H₃ m₃ T γ₃}
        {x₁₂ : NatI.⟦_⟧Tᴺ ι₁ H₁ H₂ m₁ m₂ (fst P₁) (snd P₁) T γ₁₂ x₁ x₂}
        {x₂₃ : NatI.⟦_⟧Tᴺ ι₂ H₂ H₃ m₂ m₃ (fst P₂) (snd P₂) T γ₂₃ x₂ x₃}
        {x₁₃ : NatI.⟦_⟧Tᴺ (λ a → ι₂ (ι₁ a)) H₁ H₃ m₁ m₃ (fst P₃) (snd P₃) T γ₁₃ x₁ x₃}
      → TyAt P₁ P₂ P₃ D T γᵀ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃
      → TyAt P₁' P₂' P₃' D' T (triG Γ e₁ e₂ e₃ σ γᵀ) x₁ x₂ x₃
             (PkT.tyTr H₁ H₂ m₁ m₂ ι₁ Γ T e₁ x₁₂) (PkT.tyTr H₂ H₃ m₂ m₃ ι₂ Γ T e₂ x₂₃)
             (PkT.tyTr H₁ H₃ m₁ m₃ (λ a → ι₂ (ι₁ a)) Γ T e₃ x₁₃)
  tmG e₁ e₂ e₃ σ Γ T = tmGc Γ T e₁ e₂ e₃ σ

  private
    tmGc⁻ : (Γ : Con) (T : Ty Γ) {γ₁ : Interp.⟦_⟧C H₁ m₁ Γ} {γ₂ : Interp.⟦_⟧C H₂ m₂ Γ} {γ₃ : Interp.⟦_⟧C H₃ m₃ Γ}
            {P₁ P₁' : Pkg₁} {P₂ P₂' : Pkg₂} {P₃ P₃' : Pkg₃}
            (e₁ : P₁ ≡ P₁') (e₂ : P₂ ≡ P₂') (e₃ : P₃ ≡ P₃') {D : Side3 P₁ P₂ P₃} {D' : Side3 P₁' P₂' P₃'}
            (σ : trSide3 e₁ e₂ e₃ D ≡ D')
            {γ₁₂ : NatI.⟦_⟧Cᴺ ι₁ H₁ H₂ m₁ m₂ (fst P₁') (snd P₁') Γ γ₁ γ₂}
            {γ₂₃ : NatI.⟦_⟧Cᴺ ι₂ H₂ H₃ m₂ m₃ (fst P₂') (snd P₂') Γ γ₂ γ₃}
            {γ₁₃ : NatI.⟦_⟧Cᴺ (λ a → ι₂ (ι₁ a)) H₁ H₃ m₁ m₃ (fst P₃') (snd P₃') Γ γ₁ γ₃}
            (γᵀ : TriAt P₁' P₂' P₃' D' Γ γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃)
            {x₁ : Interp.⟦_⟧T H₁ m₁ T γ₁} {x₂ : Interp.⟦_⟧T H₂ m₂ T γ₂} {x₃ : Interp.⟦_⟧T H₃ m₃ T γ₃}
            {x₁₂ : NatI.⟦_⟧Tᴺ ι₁ H₁ H₂ m₁ m₂ (fst P₁') (snd P₁') T γ₁₂ x₁ x₂}
            {x₂₃ : NatI.⟦_⟧Tᴺ ι₂ H₂ H₃ m₂ m₃ (fst P₂') (snd P₂') T γ₂₃ x₂ x₃}
            {x₁₃ : NatI.⟦_⟧Tᴺ (λ a → ι₂ (ι₁ a)) H₁ H₃ m₁ m₃ (fst P₃') (snd P₃') T γ₁₃ x₁ x₃}
          → TyAt P₁' P₂' P₃' D' T γᵀ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃
          → TyAt P₁ P₂ P₃ D T (triG⁻ Γ e₁ e₂ e₃ σ γᵀ) x₁ x₂ x₃
            (PkT.tyTr H₁ H₂ m₁ m₂ ι₁ Γ T (sym e₁) x₁₂) (PkT.tyTr H₂ H₃ m₂ m₃ ι₂ Γ T (sym e₂) x₂₃)
            (PkT.tyTr H₁ H₃ m₁ m₃ (λ a → ι₂ (ι₁ a)) Γ T (sym e₃) x₁₃)
    tmGc⁻ Γ T refl refl refl refl γᵀ t = t

  tmG⁻ : {P₁ P₁' : Pkg₁} {P₂ P₂' : Pkg₂} {P₃ P₃' : Pkg₃}
         (e₁ : P₁ ≡ P₁') (e₂ : P₂ ≡ P₂') (e₃ : P₃ ≡ P₃') {D : Side3 P₁ P₂ P₃} {D' : Side3 P₁' P₂' P₃'}
         (σ : trSide3 e₁ e₂ e₃ D ≡ D')
         (Γ : Con) (T : Ty Γ) {γ₁ : Interp.⟦_⟧C H₁ m₁ Γ} {γ₂ : Interp.⟦_⟧C H₂ m₂ Γ} {γ₃ : Interp.⟦_⟧C H₃ m₃ Γ}
         {γ₁₂ : NatI.⟦_⟧Cᴺ ι₁ H₁ H₂ m₁ m₂ (fst P₁') (snd P₁') Γ γ₁ γ₂}
         {γ₂₃ : NatI.⟦_⟧Cᴺ ι₂ H₂ H₃ m₂ m₃ (fst P₂') (snd P₂') Γ γ₂ γ₃}
         {γ₁₃ : NatI.⟦_⟧Cᴺ (λ a → ι₂ (ι₁ a)) H₁ H₃ m₁ m₃ (fst P₃') (snd P₃') Γ γ₁ γ₃}
         (γᵀ : TriAt P₁' P₂' P₃' D' Γ γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃)
         {x₁ : Interp.⟦_⟧T H₁ m₁ T γ₁} {x₂ : Interp.⟦_⟧T H₂ m₂ T γ₂} {x₃ : Interp.⟦_⟧T H₃ m₃ T γ₃}
         {x₁₂ : NatI.⟦_⟧Tᴺ ι₁ H₁ H₂ m₁ m₂ (fst P₁') (snd P₁') T γ₁₂ x₁ x₂}
         {x₂₃ : NatI.⟦_⟧Tᴺ ι₂ H₂ H₃ m₂ m₃ (fst P₂') (snd P₂') T γ₂₃ x₂ x₃}
         {x₁₃ : NatI.⟦_⟧Tᴺ (λ a → ι₂ (ι₁ a)) H₁ H₃ m₁ m₃ (fst P₃') (snd P₃') T γ₁₃ x₁ x₃}
       → TyAt P₁' P₂' P₃' D' T γᵀ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃
       → TyAt P₁ P₂ P₃ D T (triG⁻ Γ e₁ e₂ e₃ σ γᵀ) x₁ x₂ x₃
              (PkT.tyTr H₁ H₂ m₁ m₂ ι₁ Γ T (sym e₁) x₁₂) (PkT.tyTr H₂ H₃ m₂ m₃ ι₂ Γ T (sym e₂) x₂₃)
              (PkT.tyTr H₁ H₃ m₁ m₃ (λ a → ι₂ (ι₁ a)) Γ T (sym e₃) x₁₃)
  tmG⁻ e₁ e₂ e₃ σ Γ T = tmGc⁻ Γ T e₁ e₂ e₃ σ

  -- The round trips of FaceG.toG / fromG (= triG / triG⁻).
  private
    toGc-ε : (Γ : Con) {γ₁ : Interp.⟦_⟧C H₁ m₁ Γ} {γ₂ : Interp.⟦_⟧C H₂ m₂ Γ} {γ₃ : Interp.⟦_⟧C H₃ m₃ Γ}
             {P₁ P₁' : Pkg₁} {P₂ P₂' : Pkg₂} {P₃ P₃' : Pkg₃}
             (e₁ : P₁ ≡ P₁') (e₂ : P₂ ≡ P₂') (e₃ : P₃ ≡ P₃') {D : Side3 P₁ P₂ P₃} {D' : Side3 P₁' P₂' P₃'}
             (σ : trSide3 e₁ e₂ e₃ D ≡ D')
             {γ₁₂ : NatI.⟦_⟧Cᴺ ι₁ H₁ H₂ m₁ m₂ (fst P₁) (snd P₁) Γ γ₁ γ₂}
             {γ₂₃ : NatI.⟦_⟧Cᴺ ι₂ H₂ H₃ m₂ m₃ (fst P₂) (snd P₂) Γ γ₂ γ₃}
             {γ₁₃ : NatI.⟦_⟧Cᴺ (λ a → ι₂ (ι₁ a)) H₁ H₃ m₁ m₃ (fst P₃) (snd P₃) Γ γ₁ γ₃}
             (t : TriAt P₁ P₂ P₃ D Γ γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃)
           → tr3 (TriAt P₁ P₂ P₃ D Γ γ₁ γ₂ γ₃)
             (PkT.cellTr-ε H₁ H₂ m₁ m₂ ι₁ Γ e₁ γ₁₂) (PkT.cellTr-ε H₂ H₃ m₂ m₃ ι₂ Γ e₂ γ₂₃)
             (PkT.cellTr-ε H₁ H₃ m₁ m₃ (λ a → ι₂ (ι₁ a)) Γ e₃ γ₁₃)
             (triG⁻ Γ e₁ e₂ e₃ σ (triG Γ e₁ e₂ e₃ σ t))
             ≡ t
    toGc-ε Γ refl refl refl refl t = refl

  toG-ε : {P₁ P₁' : Pkg₁} {P₂ P₂' : Pkg₂} {P₃ P₃' : Pkg₃}
          (e₁ : P₁ ≡ P₁') (e₂ : P₂ ≡ P₂') (e₃ : P₃ ≡ P₃') {D : Side3 P₁ P₂ P₃} {D' : Side3 P₁' P₂' P₃'}
          (σ : trSide3 e₁ e₂ e₃ D ≡ D')
          (Γ : Con) {γ₁ : Interp.⟦_⟧C H₁ m₁ Γ} {γ₂ : Interp.⟦_⟧C H₂ m₂ Γ} {γ₃ : Interp.⟦_⟧C H₃ m₃ Γ}
          {γ₁₂ : NatI.⟦_⟧Cᴺ ι₁ H₁ H₂ m₁ m₂ (fst P₁) (snd P₁) Γ γ₁ γ₂}
          {γ₂₃ : NatI.⟦_⟧Cᴺ ι₂ H₂ H₃ m₂ m₃ (fst P₂) (snd P₂) Γ γ₂ γ₃}
          {γ₁₃ : NatI.⟦_⟧Cᴺ (λ a → ι₂ (ι₁ a)) H₁ H₃ m₁ m₃ (fst P₃) (snd P₃) Γ γ₁ γ₃}
          (t : TriAt P₁ P₂ P₃ D Γ γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃)
        → tr3 (TriAt P₁ P₂ P₃ D Γ γ₁ γ₂ γ₃)
              (PkT.cellTr-ε H₁ H₂ m₁ m₂ ι₁ Γ e₁ γ₁₂) (PkT.cellTr-ε H₂ H₃ m₂ m₃ ι₂ Γ e₂ γ₂₃)
              (PkT.cellTr-ε H₁ H₃ m₁ m₃ (λ a → ι₂ (ι₁ a)) Γ e₃ γ₁₃)
              (triG⁻ Γ e₁ e₂ e₃ σ (triG Γ e₁ e₂ e₃ σ t))
          ≡ t
  toG-ε e₁ e₂ e₃ σ Γ = toGc-ε Γ e₁ e₂ e₃ σ
