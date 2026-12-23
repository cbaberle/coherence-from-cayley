{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- The base readings of chains 1 and 2 commute with projecting to the level
-- below: three general lemmas about transports of triangles.
--
-- Every stage of a base reading is a transport along a path that does not
-- mention the context, so its first component is the same transport below.
-- Step16 and Step17 combine the lemmas.
--
--   trᵉ-fst     fst of a transport in a Σ-family along an outer path
--               (the readings' move along σ-id);
--   trTri-irr   a function of a triangle is unchanged when the triangle
--               is moved along its edges' paths (trTri: the state's step
--               moves its base triangle in this way);
--   Fib.fibG    context triangles at Γ ▷ A moved along package paths
--               (GivenTriangles.Step01.FaceG.triG): the first components are
--               the moves at Γ of the first components, as one point of the
--               type that the next stage reads (J);
--   FibC.toCfib  the same for the move along a path of sides
--               (GivenTriangles.CanonicalPoints.TlSide.triTl⁻).
------------------------------------------------------------------------

module Cayley.Comparison.Cube.CoherenceState.Step15 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (_≡ᵉ_ ; reflᵉ)
open import Cayley.Comparison.Model.OuterTransport using (trᵉ)
open import Cayley.Comparison.Naturality.Triangles.Generic using (Tri)
open import Cayley.Comparison.Naturality.TopParts.Relocation using (trTri)
open import Cayley.Correctness.Syntax.Base using (module Syntax ; module Interp)
open import Cayley.Comparison.Naturality.Relation using (module NatI)
open import Cayley.Comparison.Cube.GivenTriangles.Step01 using (module FaceG)
open import Cayley.Comparison.Cube.GivenTriangles.CanonicalPoints using (module TlSide)

trᵉ-fst : {I : SSet} (P : I → Set) (Q : (i : I) → P i → Set) {i j : I} (e : i ≡ᵉ j) (u : Σ (P i) (Q i))
        → fst (trᵉ (λ k → Σ (P k) (Q k)) e u) ≡ trᵉ P e (fst u)
trᵉ-fst P Q reflᵉ u = refl

trTri-irr : {A₁ A₂ A₃ : Set} {R₁₂ : A₁ → A₂ → Set} {R₂₃ : A₂ → A₃ → Set} {R₁₃ : A₁ → A₃ → Set} (T : Tri R₁₂ R₂₃ R₁₃)
            {a₁ : A₁} {a₂ : A₂} {a₃ : A₃} {r₁₂ r₁₂' : R₁₂ a₁ a₂} {r₂₃ : R₂₃ a₂ a₃} {r₁₃ r₁₃' : R₁₃ a₁ a₃} {R : Set}
            (f : {x₁₂ : R₁₂ a₁ a₂} {x₁₃ : R₁₃ a₁ a₃} → T a₁ a₂ a₃ x₁₂ r₂₃ x₁₃ → R)
            (p : r₁₂ ≡ r₁₂') (q : r₁₃ ≡ r₁₃') (t : T a₁ a₂ a₃ r₁₂ r₂₃ r₁₃)
          → f (trTri T p q t) ≡ f t
trTri-irr T f refl refl t = refl

module Fib {Ob₁ Ob₂ Ob₃ : Set} (ι₁ : Ob₁ → Ob₂) (ι₂ : Ob₂ → Ob₃)
           (H₁ : Ob₁ → Ob₁ → Set) (H₂ : Ob₂ → Ob₂ → Set) (H₃ : Ob₃ → Ob₃ → Set)
           (m₁ : (a b c : Ob₁) → H₁ b c → H₁ a b → H₁ a c) (m₂ : (a b c : Ob₂) → H₂ b c → H₂ a b → H₂ a c)
           (m₃ : (a b c : Ob₃) → H₃ b c → H₃ a b → H₃ a c) where

  open Syntax using (Con ; Ty ; _▷_)
  open FaceG ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ using (Side3 ; trSide3 ; TriAt ; triG ; module Q₁ ; module Q₂ ; module Q₃)

  -- the builder's input after the moves: three edges and a triangle
  Tgt : (P₁ : Q₁.Pkg) (P₂ : Q₂.Pkg) (P₃ : Q₃.Pkg) (D : Side3 P₁ P₂ P₃) (Γ : Con)
        (γ₁ : Interp.⟦_⟧C H₁ m₁ Γ) (γ₂ : Interp.⟦_⟧C H₂ m₂ Γ) (γ₃ : Interp.⟦_⟧C H₃ m₃ Γ) → Set
  Tgt P₁ P₂ P₃ D Γ γ₁ γ₂ γ₃ =
    Σ (NatI.⟦_⟧Cᴺ ι₁ H₁ H₂ m₁ m₂ (fst P₁) (snd P₁) Γ γ₁ γ₂) λ x₁₂ →
    Σ (NatI.⟦_⟧Cᴺ ι₂ H₂ H₃ m₂ m₃ (fst P₂) (snd P₂) Γ γ₂ γ₃) λ x₂₃ →
    Σ (NatI.⟦_⟧Cᴺ (λ a → ι₂ (ι₁ a)) H₁ H₃ m₁ m₃ (fst P₃) (snd P₃) Γ γ₁ γ₃) λ x₁₃ →
    TriAt P₁ P₂ P₃ D Γ γ₁ γ₂ γ₃ x₁₂ x₂₃ x₁₃

  fibG : (Γ : Con) (A : Ty Γ)
         {γ₁ : Interp.⟦_⟧C H₁ m₁ (Γ ▷ A)} {γ₂ : Interp.⟦_⟧C H₂ m₂ (Γ ▷ A)} {γ₃ : Interp.⟦_⟧C H₃ m₃ (Γ ▷ A)}
         {P₁ P₁' : Q₁.Pkg} {P₂ P₂' : Q₂.Pkg} {P₃ P₃' : Q₃.Pkg}
         (e₁ : P₁ ≡ P₁') (e₂ : P₂ ≡ P₂') (e₃ : P₃ ≡ P₃') {D : Side3 P₁ P₂ P₃} {D' : Side3 P₁' P₂' P₃'}
         (σ : trSide3 e₁ e₂ e₃ D ≡ D')
         {γ₁₂ : NatI.⟦_⟧Cᴺ ι₁ H₁ H₂ m₁ m₂ (fst P₁) (snd P₁) (Γ ▷ A) γ₁ γ₂}
         {γ₂₃ : NatI.⟦_⟧Cᴺ ι₂ H₂ H₃ m₂ m₃ (fst P₂) (snd P₂) (Γ ▷ A) γ₂ γ₃}
         {γ₁₃ : NatI.⟦_⟧Cᴺ (λ a → ι₂ (ι₁ a)) H₁ H₃ m₁ m₃ (fst P₃) (snd P₃) (Γ ▷ A) γ₁ γ₃}
         (t : TriAt P₁ P₂ P₃ D (Γ ▷ A) γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃)
       → _≡_ {A = Tgt P₁' P₂' P₃' D' Γ (fst γ₁) (fst γ₂) (fst γ₃)}
           ( fst (Q₁.cellTr (Γ ▷ A) e₁ γ₁₂) , fst (Q₂.cellTr (Γ ▷ A) e₂ γ₂₃) , fst (Q₃.cellTr (Γ ▷ A) e₃ γ₁₃)
           , fst (triG (Γ ▷ A) e₁ e₂ e₃ σ t))
           ( Q₁.cellTr Γ e₁ (fst γ₁₂) , Q₂.cellTr Γ e₂ (fst γ₂₃) , Q₃.cellTr Γ e₃ (fst γ₁₃) , triG Γ e₁ e₂ e₃ σ (fst t))
  fibG Γ A refl refl refl refl t = refl

-- GivenTriangles.CanonicalPoints's move along a path of sides (KCC2's toC), fibred
module FibC {Ob₁ Ob₂ Ob₃ : Set} (ι₁ : Ob₁ → Ob₂) (ι₂ : Ob₂ → Ob₃)
       (H₁ : Ob₁ → Ob₁ → Set) (H₂ : Ob₂ → Ob₂ → Set) (H₃ : Ob₃ → Ob₃ → Set)
       (m₁ : (a b c : Ob₁) → H₁ b c → H₁ a b → H₁ a c) (m₂ : (a b c : Ob₂) → H₂ b c → H₂ a b → H₂ a c)
       (m₃ : (a b c : Ob₃) → H₃ b c → H₃ a b → H₃ a c)
       (S₁ : (a b : Ob₁) → H₁ a b → H₂ (ι₁ a) (ι₁ b) → Set)
       (Sm₁ : (a b c : Ob₁) {g' : H₁ b c} {g : H₂ (ι₁ b) (ι₁ c)} {f' : H₁ a b} {f : H₂ (ι₁ a) (ι₁ b)}
            → S₁ b c g' g → S₁ a b f' f → S₁ a c (m₁ a b c g' f') (m₂ (ι₁ a) (ι₁ b) (ι₁ c) g f))
       (S₂ : (a b : Ob₂) → H₂ a b → H₃ (ι₂ a) (ι₂ b) → Set)
       (Sm₂ : (a b c : Ob₂) {g' : H₂ b c} {g : H₃ (ι₂ b) (ι₂ c)} {f' : H₂ a b} {f : H₃ (ι₂ a) (ι₂ b)}
            → S₂ b c g' g → S₂ a b f' f → S₂ a c (m₂ a b c g' f') (m₃ (ι₂ a) (ι₂ b) (ι₂ c) g f))
       (S₁₃ : (a b : Ob₁) → H₁ a b → H₃ (ι₂ (ι₁ a)) (ι₂ (ι₁ b)) → Set)
       (Sm₁₃ : (a b c : Ob₁) {g' : H₁ b c} {g : H₃ (ι₂ (ι₁ b)) (ι₂ (ι₁ c))} {f' : H₁ a b} {f : H₃ (ι₂ (ι₁ a)) (ι₂ (ι₁ b))}
             → S₁₃ b c g' g → S₁₃ a b f' f → S₁₃ a c (m₁ a b c g' f') (m₃ (ι₂ (ι₁ a)) (ι₂ (ι₁ b)) (ι₂ (ι₁ c)) g f)) where

  open Syntax using (Con ; Ty ; _▷_)
  open TlSide ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ using (Side ; TriAt ; triTl⁻)

  toCfib : (Γ : Con) (A : Ty Γ)
           {γ₁ : Interp.⟦_⟧C H₁ m₁ (Γ ▷ A)} {γ₂ : Interp.⟦_⟧C H₂ m₂ (Γ ▷ A)} {γ₃ : Interp.⟦_⟧C H₃ m₃ (Γ ▷ A)}
           {γ₁₂ : NatI.⟦_⟧Cᴺ ι₁ H₁ H₂ m₁ m₂ S₁ Sm₁ (Γ ▷ A) γ₁ γ₂}
           {γ₂₃ : NatI.⟦_⟧Cᴺ ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ (Γ ▷ A) γ₂ γ₃}
           {γ₁₃ : NatI.⟦_⟧Cᴺ (λ a → ι₂ (ι₁ a)) H₁ H₃ m₁ m₃ S₁₃ Sm₁₃ (Γ ▷ A) γ₁ γ₃}
           {D D' : Side} (p : D ≡ D') (t : TriAt (Γ ▷ A) {γ₁} {γ₂} {γ₃} {γ₁₂} {γ₂₃} {γ₁₃} D')
         → fst (triTl⁻ (Γ ▷ A) {γ₁} {γ₂} {γ₃} {γ₁₂} {γ₂₃} {γ₁₃} p t) ≡ triTl⁻ Γ {fst γ₁} {fst γ₂} {fst γ₃} {fst γ₁₂} {fst γ₂₃} {fst γ₁₃} p (fst t)
  toCfib Γ A refl t = refl
