{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- The reading of a given triangle at a face, which first moves it and then
-- builds a closure, commutes with projecting to the level below.
--
-- The move is called the leg.  The statement holds for every way of building
-- the closure that itself commutes with the projection (Step14, Step20).
--
-- A reading of NatTri's context triangles at a face is a leg (the
-- given triangle carried along three paths of packages and a path of
-- sides, GivenTriangles.Step01.FaceG.triG, then along a second path of sides
-- back to the canonical side, as GivenTriangles.CanonicalPoints's toC)
-- followed by any function of the moved cells and triangle (the section
-- builder, F′'s localisation, a cast and a move of faces).  Over FaceG's
-- parameters:
--
--   Post       the type of what follows the leg, at a context Γ;
--   rd         the reading: rd e₁ e₂ e₃ σ κ Γ F t is F at the cells
--              carried along e₁ e₂ e₃ and at triG's output moved along
--              sym κ (GivenTriangles's composite moves followed by F, by
--              conversion);
--   rd-fib     its level step: if F is fibred over context extension
--              (pr (F₁ y₁₂ y₂₃ y₁₃ t) ≡ F₀ (fst y₁₂) … (fst t)), so is
--              the reading: pr (rd … (Γ ▷ A) F₁ t) ≡ rd … Γ F₀ (fst t);
--              by J on the five paths (lemma jl), then the hypothesis;
--   trᵉ-fst    an outer transport of a Σ-family is fibred over its
--              first components (the move from s ⊙ σ₂ to keep σ ⊙ ϕ
--              along σ-id);
--   σ-id       σ : Th 3 3 is the identity, up to an outer path.
------------------------------------------------------------------------

module Cayley.Comparison.Cube.ContextWedges.Step12 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (_≡ᵉ_ ; reflᵉ ; Thᵉ ; keep ; skip ; done)
open import Cayley.Comparison.Model.Letters.Base using (ₑ3)
open import Cayley.Comparison.Model.OuterTransport using (trᵉ)
open import Cayley.Correctness.Syntax.Base using (module Syntax ; module Interp)
open import Cayley.Comparison.Naturality.Relation using (module NatI)
open import Cayley.Comparison.Cube.GivenTriangles.Step01 using (module FaceG)

-- An outer transport of a Σ-family is fibred over its first components.
trᵉ-fst : {I : SSet} (A : I → Set) (B : (i : I) → A i → Set) {i j : I} (p : i ≡ᵉ j) (u : Σ (A i) (B i))
        → fst (trᵉ (λ k → Σ (A k) (B k)) p u) ≡ trᵉ A p (fst u)
trᵉ-fst A B reflᵉ u = refl

σ-id : (σ : Thᵉ ₑ3 ₑ3) → σ ≡ᵉ keep (keep (keep done))
σ-id (keep (keep (keep done))) = reflᵉ
σ-id (keep (keep (skip ())))
σ-id (keep (skip (keep ())))
σ-id (keep (skip (skip ())))
σ-id (skip (keep (keep ())))
σ-id (skip (keep (skip ())))
σ-id (skip (skip (keep ())))
σ-id (skip (skip (skip ())))

module RdG {Ob₁ Ob₂ Ob₃ : Set} (ι₁ : Ob₁ → Ob₂) (ι₂ : Ob₂ → Ob₃)
           (H₁ : Ob₁ → Ob₁ → Set) (H₂ : Ob₂ → Ob₂ → Set) (H₃ : Ob₃ → Ob₃ → Set)
           (m₁ : (a b c : Ob₁) → H₁ b c → H₁ a b → H₁ a c) (m₂ : (a b c : Ob₂) → H₂ b c → H₂ a b → H₂ a c)
           (m₃ : (a b c : Ob₃) → H₃ b c → H₃ a b → H₃ a c) where

  open Syntax using (Con ; Ty ; _▷_)
  open FaceG ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ using (module Q₁ ; module Q₂ ; module Q₃ ; Side3 ; trSide3 ; TriAt ; triG)

  -- What a reading does after the leg, at a context Γ.
  Post : (P₁ : Q₁.Pkg) (P₂ : Q₂.Pkg) (P₃ : Q₃.Pkg) (D : Side3 P₁ P₂ P₃) (Γ : Con) (Z : Set) → Set
  Post P₁ P₂ P₃ D Γ Z =
    {γ₁ : Interp.⟦_⟧C H₁ m₁ Γ} {γ₂ : Interp.⟦_⟧C H₂ m₂ Γ} {γ₃ : Interp.⟦_⟧C H₃ m₃ Γ}
    (γ₁₂ : NatI.⟦_⟧Cᴺ ι₁ H₁ H₂ m₁ m₂ (fst P₁) (snd P₁) Γ γ₁ γ₂)
    (γ₂₃ : NatI.⟦_⟧Cᴺ ι₂ H₂ H₃ m₂ m₃ (fst P₂) (snd P₂) Γ γ₂ γ₃)
    (γ₁₃ : NatI.⟦_⟧Cᴺ (λ a → ι₂ (ι₁ a)) H₁ H₃ m₁ m₃ (fst P₃) (snd P₃) Γ γ₁ γ₃)
    → TriAt P₁ P₂ P₃ D Γ γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃ → Z

  -- The reading: the leg, then F.
  rd : {P₁ P₁' : Q₁.Pkg} {P₂ P₂' : Q₂.Pkg} {P₃ P₃' : Q₃.Pkg}
       (e₁ : P₁ ≡ P₁') (e₂ : P₂ ≡ P₂') (e₃ : P₃ ≡ P₃') {D : Side3 P₁ P₂ P₃} {D' D'' : Side3 P₁' P₂' P₃'}
       (σ : trSide3 e₁ e₂ e₃ D ≡ D') (κ : D'' ≡ D') (Γ : Con) {Z : Set} (F : Post P₁' P₂' P₃' D'' Γ Z)
       {γ₁ : Interp.⟦_⟧C H₁ m₁ Γ} {γ₂ : Interp.⟦_⟧C H₂ m₂ Γ} {γ₃ : Interp.⟦_⟧C H₃ m₃ Γ}
       {γ₁₂ : NatI.⟦_⟧Cᴺ ι₁ H₁ H₂ m₁ m₂ (fst P₁) (snd P₁) Γ γ₁ γ₂}
       {γ₂₃ : NatI.⟦_⟧Cᴺ ι₂ H₂ H₃ m₂ m₃ (fst P₂) (snd P₂) Γ γ₂ γ₃}
       {γ₁₃ : NatI.⟦_⟧Cᴺ (λ a → ι₂ (ι₁ a)) H₁ H₃ m₁ m₃ (fst P₃) (snd P₃) Γ γ₁ γ₃}
     → TriAt P₁ P₂ P₃ D Γ γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃ → Z
  rd {P₁' = P₁'} {P₂' = P₂'} {P₃' = P₃'} e₁ e₂ e₃ σ κ Γ F {γ₁} {γ₂} {γ₃} {γ₁₂} {γ₂₃} {γ₁₃} t =
    F (Q₁.cellTr Γ e₁ γ₁₂) (Q₂.cellTr Γ e₂ γ₂₃) (Q₃.cellTr Γ e₃ γ₁₃)
      (tr (λ D → TriAt P₁' P₂' P₃' D Γ γ₁ γ₂ γ₃ (Q₁.cellTr Γ e₁ γ₁₂) (Q₂.cellTr Γ e₂ γ₂₃) (Q₃.cellTr Γ e₃ γ₁₃))
          (sym κ) (triG Γ e₁ e₂ e₃ σ t))

  -- The leg commutes with the context projection: J on the five paths.
  jl : (Γ : Con) (A : Ty Γ) {P₁ P₁' : Q₁.Pkg} {P₂ P₂' : Q₂.Pkg} {P₃ P₃' : Q₃.Pkg}
       (e₁ : P₁ ≡ P₁') (e₂ : P₂ ≡ P₂') (e₃ : P₃ ≡ P₃') {D : Side3 P₁ P₂ P₃} {D' D'' : Side3 P₁' P₂' P₃'}
       (σ : trSide3 e₁ e₂ e₃ D ≡ D') (κ : D'' ≡ D') {Z₀ : Set} (F₀ : Post P₁' P₂' P₃' D'' Γ Z₀)
       {γ₁ : Interp.⟦_⟧C H₁ m₁ (Γ ▷ A)} {γ₂ : Interp.⟦_⟧C H₂ m₂ (Γ ▷ A)} {γ₃ : Interp.⟦_⟧C H₃ m₃ (Γ ▷ A)}
       {y₁₂ : NatI.⟦_⟧Cᴺ ι₁ H₁ H₂ m₁ m₂ (fst P₁) (snd P₁) (Γ ▷ A) γ₁ γ₂}
       {y₂₃ : NatI.⟦_⟧Cᴺ ι₂ H₂ H₃ m₂ m₃ (fst P₂) (snd P₂) (Γ ▷ A) γ₂ γ₃}
       {y₁₃ : NatI.⟦_⟧Cᴺ (λ a → ι₂ (ι₁ a)) H₁ H₃ m₁ m₃ (fst P₃) (snd P₃) (Γ ▷ A) γ₁ γ₃}
       (t : TriAt P₁ P₂ P₃ D (Γ ▷ A) γ₁ γ₂ γ₃ y₁₂ y₂₃ y₁₃)
     → F₀ (fst (Q₁.cellTr (Γ ▷ A) e₁ y₁₂)) (fst (Q₂.cellTr (Γ ▷ A) e₂ y₂₃)) (fst (Q₃.cellTr (Γ ▷ A) e₃ y₁₃))
          (fst (tr (λ D₀ → TriAt P₁' P₂' P₃' D₀ (Γ ▷ A) γ₁ γ₂ γ₃ (Q₁.cellTr (Γ ▷ A) e₁ y₁₂) (Q₂.cellTr (Γ ▷ A) e₂ y₂₃) (Q₃.cellTr (Γ ▷ A) e₃ y₁₃))
                   (sym κ) (triG (Γ ▷ A) e₁ e₂ e₃ σ t)))
       ≡ rd e₁ e₂ e₃ σ κ Γ F₀ (fst t)
  jl Γ A refl refl refl refl refl F₀ t = refl

  -- The level step of a reading.
  rd-fib : (Γ : Con) (A : Ty Γ) {P₁ P₁' : Q₁.Pkg} {P₂ P₂' : Q₂.Pkg} {P₃ P₃' : Q₃.Pkg}
           (e₁ : P₁ ≡ P₁') (e₂ : P₂ ≡ P₂') (e₃ : P₃ ≡ P₃') {D : Side3 P₁ P₂ P₃} {D' D'' : Side3 P₁' P₂' P₃'}
           (σ : trSide3 e₁ e₂ e₃ D ≡ D') (κ : D'' ≡ D') {Z₀ Z₁ : Set} (pr : Z₁ → Z₀)
           (F₀ : Post P₁' P₂' P₃' D'' Γ Z₀) (F₁ : Post P₁' P₂' P₃' D'' (Γ ▷ A) Z₁)
           (Ffib : {γ₁ : Interp.⟦_⟧C H₁ m₁ (Γ ▷ A)} {γ₂ : Interp.⟦_⟧C H₂ m₂ (Γ ▷ A)} {γ₃ : Interp.⟦_⟧C H₃ m₃ (Γ ▷ A)}
                   (y₁₂ : NatI.⟦_⟧Cᴺ ι₁ H₁ H₂ m₁ m₂ (fst P₁') (snd P₁') (Γ ▷ A) γ₁ γ₂)
                   (y₂₃ : NatI.⟦_⟧Cᴺ ι₂ H₂ H₃ m₂ m₃ (fst P₂') (snd P₂') (Γ ▷ A) γ₂ γ₃)
                   (y₁₃ : NatI.⟦_⟧Cᴺ (λ a → ι₂ (ι₁ a)) H₁ H₃ m₁ m₃ (fst P₃') (snd P₃') (Γ ▷ A) γ₁ γ₃)
                   (u : TriAt P₁' P₂' P₃' D'' (Γ ▷ A) γ₁ γ₂ γ₃ y₁₂ y₂₃ y₁₃)
                 → pr (F₁ y₁₂ y₂₃ y₁₃ u) ≡ F₀ (fst y₁₂) (fst y₂₃) (fst y₁₃) (fst u))
           {γ₁ : Interp.⟦_⟧C H₁ m₁ (Γ ▷ A)} {γ₂ : Interp.⟦_⟧C H₂ m₂ (Γ ▷ A)} {γ₃ : Interp.⟦_⟧C H₃ m₃ (Γ ▷ A)}
           {y₁₂ : NatI.⟦_⟧Cᴺ ι₁ H₁ H₂ m₁ m₂ (fst P₁) (snd P₁) (Γ ▷ A) γ₁ γ₂}
           {y₂₃ : NatI.⟦_⟧Cᴺ ι₂ H₂ H₃ m₂ m₃ (fst P₂) (snd P₂) (Γ ▷ A) γ₂ γ₃}
           {y₁₃ : NatI.⟦_⟧Cᴺ (λ a → ι₂ (ι₁ a)) H₁ H₃ m₁ m₃ (fst P₃) (snd P₃) (Γ ▷ A) γ₁ γ₃}
           (t : TriAt P₁ P₂ P₃ D (Γ ▷ A) γ₁ γ₂ γ₃ y₁₂ y₂₃ y₁₃)
         → pr (rd e₁ e₂ e₃ σ κ (Γ ▷ A) F₁ t) ≡ rd e₁ e₂ e₃ σ κ Γ F₀ (fst t)
  rd-fib Γ A e₁ e₂ e₃ σ κ pr F₀ F₁ Ffib t =
    Ffib _ _ _ _ ∙ jl Γ A e₁ e₂ e₃ σ κ F₀ t
