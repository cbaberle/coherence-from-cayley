{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- The leg that moves a triangle onto a chain's data is compatible with
-- extending the context, and moving a type triangle there and back is the
-- identity.
--
-- Readings.Step08 defines the legs of chains 1 and 2.  Here they are taken
-- over free paths, so that both facts follow by path induction.
--
--   Legs.pk    at Γ ▷ A, the moved edges and the leg's triangle are the
--              pairs of the moved edges at Γ with PkT's tyTr, and of the
--              leg at Γ with the type-level leg (TySide.tyS after
--              FaceT.tmG), as one point of the Σ of three edges and a
--              triangle (the shape the cube's given side reads);
--   Legs.rt    the type-level leg after Readings.Step16.RT's ρ along
--              GivenTriangles.Step07.Round's roundε, after the inverse
--              type-level leg, is the identity.
--
-- Both by J on the five paths.
------------------------------------------------------------------------

module Cayley.Comparison.Cube.CoherenceState.Step08 where

open import Cayley.Foundations.Prelude
open import Cayley.Correctness.Syntax.Base using (module Syntax ; module Interp)
open import Cayley.Comparison.Naturality.Relation using (module NatI)
open import Cayley.Comparison.Cube.Setup.GraphPackages using (module Pk)
open import Cayley.Comparison.Cube.GivenTriangles.Step01 using (module FaceG)
open import Cayley.Comparison.Cube.GivenTriangles.Step05 using (module PkT ; module FaceT)
open import Cayley.Comparison.Cube.GivenTriangles.CanonicalPoints using (module TlSide)
open import Cayley.Comparison.Cube.GivenTriangles.Step07 using (module Round)
open import Cayley.Comparison.Cube.Readings.Step08 using (module TySide)
import Cayley.Comparison.Cube.Readings.Step16 as TS0

module Legs {Ob₁ Ob₂ Ob₃ : Set} (ι₁ : Ob₁ → Ob₂) (ι₂ : Ob₂ → Ob₃)
            (H₁ : Ob₁ → Ob₁ → Set) (H₂ : Ob₂ → Ob₂ → Set) (H₃ : Ob₃ → Ob₃ → Set)
            (m₁ : (a b c : Ob₁) → H₁ b c → H₁ a b → H₁ a c) (m₂ : (a b c : Ob₂) → H₂ b c → H₂ a b → H₂ a c)
            (m₃ : (a b c : Ob₃) → H₃ b c → H₃ a b → H₃ a c) where

  open Syntax using (Con ; Ty ; _▷_)

  -- (b), (c) the given side at an extension: the legs' edges and triangle
  -- at Γ ▷ A are the pairs of those at Γ and the type-level ones (J)
  pk : (Γ : Con) (A : Ty Γ) {P₁ P₁' : Pk.Pkg H₁ H₂ m₁ m₂ ι₁} {P₂ P₂' : Pk.Pkg H₂ H₃ m₂ m₃ ι₂} {P₃ P₃' : Pk.Pkg H₁ H₃ m₁ m₃ (λ a → ι₂ (ι₁ a))}
         (e₁ : P₁ ≡ P₁') (e₂ : P₂ ≡ P₂') (e₃ : P₃ ≡ P₃')
         {D : FaceG.Side3 ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ P₁ P₂ P₃} {D' DC : FaceG.Side3 ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ P₁' P₂' P₃'}
         (σ : FaceG.trSide3 ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ e₁ e₂ e₃ D ≡ D') (cp : DC ≡ D')
       {γ₁ : Interp.⟦_⟧C H₁ m₁ (Γ ▷ A)} {γ₂ : Interp.⟦_⟧C H₂ m₂ (Γ ▷ A)} {γ₃ : Interp.⟦_⟧C H₃ m₃ (Γ ▷ A)}
       {γ₁₂ : NatI.⟦_⟧Cᴺ ι₁ H₁ H₂ m₁ m₂ (fst P₁) (snd P₁) (Γ ▷ A) γ₁ γ₂} {γ₂₃ : NatI.⟦_⟧Cᴺ ι₂ H₂ H₃ m₂ m₃ (fst P₂) (snd P₂) (Γ ▷ A) γ₂ γ₃} {γ₁₃ : NatI.⟦_⟧Cᴺ (λ a → ι₂ (ι₁ a)) H₁ H₃ m₁ m₃ (fst P₃) (snd P₃) (Γ ▷ A) γ₁ γ₃}
       (t : FaceG.TriAt ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ P₁ P₂ P₃ D (Γ ▷ A) γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃)
     → _≡_ {A = Σ (NatI.⟦_⟧Cᴺ ι₁ H₁ H₂ m₁ m₂ (fst P₁') (snd P₁') (Γ ▷ A) γ₁ γ₂) λ x₁₂ → Σ (NatI.⟦_⟧Cᴺ ι₂ H₂ H₃ m₂ m₃ (fst P₂') (snd P₂') (Γ ▷ A) γ₂ γ₃) λ x₂₃ →
                 Σ (NatI.⟦_⟧Cᴺ (λ a → ι₂ (ι₁ a)) H₁ H₃ m₁ m₃ (fst P₃') (snd P₃') (Γ ▷ A) γ₁ γ₃) λ x₁₃ → FaceG.TriAt ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ P₁' P₂' P₃' DC (Γ ▷ A) γ₁ γ₂ γ₃ x₁₂ x₂₃ x₁₃}
         ((Pk.cellTr H₁ H₂ m₁ m₂ ι₁ (Γ ▷ A) e₁ γ₁₂) , (Pk.cellTr H₂ H₃ m₂ m₃ ι₂ (Γ ▷ A) e₂ γ₂₃) , (Pk.cellTr H₁ H₃ m₁ m₃ (λ a → ι₂ (ι₁ a)) (Γ ▷ A) e₃ γ₁₃) , (TlSide.triTl⁻ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ (fst P₁') (snd P₁') (fst P₂') (snd P₂') (fst P₃') (snd P₃') (Γ ▷ A) cp (FaceG.toG ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ e₁ e₂ e₃ σ (Γ ▷ A) t)))
         (((Pk.cellTr H₁ H₂ m₁ m₂ ι₁ Γ e₁ (fst γ₁₂)) , (PkT.tyTr H₁ H₂ m₁ m₂ ι₁ Γ A e₁ (snd γ₁₂))) , ((Pk.cellTr H₂ H₃ m₂ m₃ ι₂ Γ e₂ (fst γ₂₃)) , (PkT.tyTr H₂ H₃ m₂ m₃ ι₂ Γ A e₂ (snd γ₂₃)))
          , ((Pk.cellTr H₁ H₃ m₁ m₃ (λ a → ι₂ (ι₁ a)) Γ e₃ (fst γ₁₃)) , (PkT.tyTr H₁ H₃ m₁ m₃ (λ a → ι₂ (ι₁ a)) Γ A e₃ (snd γ₁₃))) , ((TlSide.triTl⁻ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ (fst P₁') (snd P₁') (fst P₂') (snd P₂') (fst P₃') (snd P₃') Γ cp (FaceG.toG ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ e₁ e₂ e₃ σ Γ (fst t))) , (TySide.tyS ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ P₁' P₂' P₃' Γ A (sym cp) (FaceG.toG ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ e₁ e₂ e₃ σ Γ (fst t)) (FaceT.tmG ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ e₁ e₂ e₃ σ Γ A (fst t) (snd t)))))
  pk Γ A refl refl refl refl refl t = refl

  -- (e) the legs' round trip: the type-level leg after ρ along the round
  -- trip ε after the inverse leg is the identity (J on every path)
  rt : (Γ : Con) (T : Ty Γ) {P₁ P₁' : Pk.Pkg H₁ H₂ m₁ m₂ ι₁} {P₂ P₂' : Pk.Pkg H₂ H₃ m₂ m₃ ι₂} {P₃ P₃' : Pk.Pkg H₁ H₃ m₁ m₃ (λ a → ι₂ (ι₁ a))}
         (e₁ : P₁ ≡ P₁') (e₂ : P₂ ≡ P₂') (e₃ : P₃ ≡ P₃')
         {D : FaceG.Side3 ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ P₁ P₂ P₃} {D' DC : FaceG.Side3 ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ P₁' P₂' P₃'}
         (σ : FaceG.trSide3 ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ e₁ e₂ e₃ D ≡ D') (cp : DC ≡ D')
       {γ₁ : Interp.⟦_⟧C H₁ m₁ Γ} {γ₂ : Interp.⟦_⟧C H₂ m₂ Γ} {γ₃ : Interp.⟦_⟧C H₃ m₃ Γ}
       {γ₁₂ : NatI.⟦_⟧Cᴺ ι₁ H₁ H₂ m₁ m₂ (fst P₁) (snd P₁) Γ γ₁ γ₂} {γ₂₃ : NatI.⟦_⟧Cᴺ ι₂ H₂ H₃ m₂ m₃ (fst P₂) (snd P₂) Γ γ₂ γ₃} {γ₁₃ : NatI.⟦_⟧Cᴺ (λ a → ι₂ (ι₁ a)) H₁ H₃ m₁ m₃ (fst P₃) (snd P₃) Γ γ₁ γ₃}
       (τ : FaceG.TriAt ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ P₁ P₂ P₃ D Γ γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃)
       {x₁ : Interp.⟦_⟧T H₁ m₁ T γ₁} {x₂ : Interp.⟦_⟧T H₂ m₂ T γ₂} {x₃ : Interp.⟦_⟧T H₃ m₃ T γ₃}
       {x₁₂ : NatI.⟦_⟧Tᴺ ι₁ H₁ H₂ m₁ m₂ (fst P₁) (snd P₁) T γ₁₂ x₁ x₂} {x₂₃ : NatI.⟦_⟧Tᴺ ι₂ H₂ H₃ m₂ m₃ (fst P₂) (snd P₂) T γ₂₃ x₂ x₃} {x₁₃ : NatI.⟦_⟧Tᴺ (λ a → ι₂ (ι₁ a)) H₁ H₃ m₁ m₃ (fst P₃) (snd P₃) T γ₁₃ x₁ x₃}
       (m : FaceT.TyAt ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ P₁' P₂' P₃' DC T (TlSide.triTl⁻ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ (fst P₁') (snd P₁') (fst P₂') (snd P₂') (fst P₃') (snd P₃') Γ cp (FaceG.toG ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ e₁ e₂ e₃ σ Γ τ)) x₁ x₂ x₃ (PkT.tyTr H₁ H₂ m₁ m₂ ι₁ Γ T e₁ x₁₂) (PkT.tyTr H₂ H₃ m₂ m₃ ι₂ Γ T e₂ x₂₃) (PkT.tyTr H₁ H₃ m₁ m₃ (λ a → ι₂ (ι₁ a)) Γ T e₃ x₁₃))
     → (TySide.tyS ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ P₁' P₂' P₃' Γ T (sym cp) (FaceG.toG ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ e₁ e₂ e₃ σ Γ τ) (FaceT.tmG ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ e₁ e₂ e₃ σ Γ T τ (TS0.RT.ρ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ P₁ P₂ P₃ D Γ T e₁ e₂ e₃ {τ} (Round.roundε ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ e₁ e₂ e₃ σ (λ Γ₀ γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃ → TlSide.TriAt ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ (fst P₁') (snd P₁') (fst P₂') (snd P₂') (fst P₃') (snd P₃') Γ₀ {γ₁} {γ₂} {γ₃} {γ₁₂} {γ₂₃} {γ₁₃} DC) (λ Γ₀ {γ₁} {γ₂} {γ₃} {γ₁₂} {γ₂₃} {γ₁₃} t → TlSide.triTl⁻ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ (fst P₁') (snd P₁') (fst P₂') (snd P₂') (fst P₃') (snd P₃') Γ₀ {γ₁} {γ₂} {γ₃} {γ₁₂} {γ₂₃} {γ₁₃} cp t) (λ Γ₀ {γ₁} {γ₂} {γ₃} {γ₁₂} {γ₂₃} {γ₁₃} t → TlSide.triTl ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ (fst P₁') (snd P₁') (fst P₂') (snd P₂') (fst P₃') (snd P₃') Γ₀ {γ₁} {γ₂} {γ₃} {γ₁₂} {γ₂₃} {γ₁₃} cp t) (λ Γ₀ {γ₁} {γ₂} {γ₃} {γ₁₂} {γ₂₃} {γ₁₃} t → TlSide.triTl-ε ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ (fst P₁') (snd P₁') (fst P₂') (snd P₂') (fst P₃') (snd P₃') Γ₀ {γ₁} {γ₂} {γ₃} {γ₁₂} {γ₂₃} {γ₁₃} cp t) Γ τ) (FaceT.tmG⁻ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ e₁ e₂ e₃ σ Γ T (TlSide.triTl ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ (fst P₁') (snd P₁') (fst P₂') (snd P₂') (fst P₃') (snd P₃') Γ cp (TlSide.triTl⁻ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ (fst P₁') (snd P₁') (fst P₂') (snd P₂') (fst P₃') (snd P₃') Γ cp (FaceG.toG ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ e₁ e₂ e₃ σ Γ τ))) (TySide.tyS ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ P₁' P₂' P₃' Γ T cp (TlSide.triTl⁻ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ (fst P₁') (snd P₁') (fst P₂') (snd P₂') (fst P₃') (snd P₃') Γ cp (FaceG.toG ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ e₁ e₂ e₃ σ Γ τ)) m))))) ≡ m
  rt Γ T refl refl refl refl refl τ m = refl
