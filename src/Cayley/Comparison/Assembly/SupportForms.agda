{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- The two forms in which (H1) is stated, based path spaces and products of
-- lifts, and the free faces that each of them gives.
--
--   PathForm A B   B is, over A ≃ Π (i : I). Y i, a based path space at a
--                  point y₀ that does not depend on the value: the form of
--                  (H1) at the paths layer (degree 3, below
--                  Support.FreeFaceProperty's Level zero;
--                  Assembly.Degrees01's pathsContr one level up);
--   LiftForm i A B over A ≃ Π (i' : I). PtTw at δ i', the family B is the
--                  product of Support.FreeFaceProperty's Lift at δ i': the
--                  free face's value enters only as the point of Lift, never
--                  through δ (the support property).  Stated for the model
--                  data (H, m, Q, F, φ), at Support.FreeFaceProperty's Level
--                  i;
--   pfC, lfC       their contractibility: DependentSide.Layers.layerΠ with
--                  singl-contr, and with Support.FreeFaceProperty's
--                  Level.ffP.
------------------------------------------------------------------------

module Cayley.Comparison.Assembly.SupportForms where

open import Cayley.Foundations.Prelude hiding (⟨_⟩)
open import Cayley.Foundations.Equivalences using (Σ-fib ; Σ-base)
open import Cayley.Foundations.IteratedIdentity using (contr-≃)
open import Cayley.Correctness.Syntax.Base
open Syntax
open import Cayley.Correctness.Translation.Translation
open import Cayley.Correctness.Syntax.RelationalModel using (module RelModel)
open import Cayley.Correctness.Evaluation.StrictLifts using (module OmegaF)
open import Cayley.Correctness.Translation.Words using (ℕᵉ ; _▷W_)
open import Cayley.Correctness.Translation.Tower using (Lvl ; module Lvl ; tower)
import Cayley.Recursion.Step as RCo
import Cayley.Correctness.NormalForms.Main as NC
open import Cayley.Comparison.CayleySide.PointwiseGeneric using (module Pointwise)
open import Cayley.Comparison.Support.FreeFaceProperty using (module FF)
open import Cayley.Comparison.DependentSide.Layers using (layerΠ)

------------------------------------------------------------------------
-- Based path spaces.

PathForm : (A : Set) → (A → Set) → Set₁
PathForm A B =
  Σ Set (λ I → Σ (I → Set) (λ Y → Σ ((i : I) → Y i) (λ y₀ →
    Σ (A ≃ ((i : I) → Y i)) (λ eA → (a : A) → B a ≃ ((i : I) → y₀ i ≡ fst eA a i)))))

pfC : {A : Set} {B : A → Set} → PathForm A B → isContr (Σ A B)
pfC (I , Y , y₀ , eA , eB) =
  contr-≃ (Σ-fib eB ● Σ-base eA (λ f → (i : I) → y₀ i ≡ f i))
          (layerΠ I Y (λ i y → y₀ i ≡ y) (λ i → singl-contr (y₀ i)))

------------------------------------------------------------------------
-- Products of Lift, at a model.

module LiftF {Ob : Set} (H : Ob → Ob → Set) (m : (a b c : Ob) → H b c → H a b → H a c)
             (Q : Ob → ⊤ → Set)
             (F : (a b : Ob) → H a b → RCo.Fam Ob Q a b)
             (φ : (a b c : Ob) (g : H b c) (f : H a b)
                → F a c (m a b c g f) ≡ RCo.famcomp Ob Q a b c (F b c g) (F a b f)) where

  open RelModel H (RCo.Fam Ob Q) m (RCo.famcomp Ob Q) F φ
  open OmegaF Q tt using (ΩC ; ΩS)
  open Pointwise H m Q F φ using (PtTw ; CmpTw)
  open FF H m Q F φ using (Lift ; module Level)

  module AtLevel (n : ℕᵉ) where

    L : Lvl
    L = tower n

    -- The arguments of Level.ffP.
    Arg : Set
    Arg = Σ (I₁.⟦ 𝒞C (Lvl.Γ L ▷W Lvl.m L) ⟧C) (λ δ₁ → Σ (I₂.⟦ 𝒞C (Lvl.Γ L ▷W Lvl.m L) ⟧C) (λ δ₂ →
            Σ (⟦ 𝒞C (Lvl.Γ L ▷W Lvl.m L) ⟧Cᴿ δ₁ δ₂) (λ δᵣ → Σ (ΩC (𝒞C (Lvl.Γ L ▷W Lvl.m L)) δ₂) (λ δω →
              Σ (I₁.⟦ Lvl.B L [ 𝒞p (Lvl.Γ L ▷W Lvl.m L) ]T ⟧T δ₁) (λ u₁ → I₁.⟦ 𝒞T (Lvl.B L) ⟧T (δ₁ , u₁))))))

    -- The cell of level n at the projected point (the free face).
    PtA : Arg → Set
    PtA (δ₁ , δ₂ , δᵣ , δω , u₁ , π) =
      PtTw (NC.bodyTw n) (⟦ 𝒞p (Lvl.Γ L ▷W Lvl.m L) ⟧Sᴿ δᵣ) (ΩS (𝒞p (Lvl.Γ L ▷W Lvl.m L)) δω) u₁

    -- The lifts at δ of the free face's value.
    LiftA : (a : Arg) → PtA a → Set
    LiftA (δ₁ , δ₂ , δᵣ , δω , u₁ , π) Z =
      Lift (Lvl.B L) δᵣ δω u₁ π
           (inv (CmpTw (NC.bodyTw n) (⟦ 𝒞p (Lvl.Γ L ▷W Lvl.m L) ⟧Sᴿ δᵣ) (ΩS (𝒞p (Lvl.Γ L ▷W Lvl.m L)) δω) u₁) Z)

    ffA : (a : Arg) → isContr (Σ (PtA a) (LiftA a))
    ffA (δ₁ , δ₂ , δᵣ , δω , u₁ , π) = Level.ffP n δᵣ δω u₁ π

  -- (H1) in support form at level n.
  LiftForm : ℕᵉ → (A : Set) → (A → Set) → Set₁
  LiftForm n A B =
    Σ Set (λ I → Σ (I → AtLevel.Arg n) (λ δ →
      Σ (A ≃ ((i : I) → AtLevel.PtA n (δ i))) (λ eA → (a : A) → B a ≃ ((i : I) → AtLevel.LiftA n (δ i) (fst eA a i)))))

  lfC : (n : ℕᵉ) {A : Set} {B : A → Set} → LiftForm n A B → isContr (Σ A B)
  lfC n (I , δ , eA , eB) =
    contr-≃ (Σ-fib eB ● Σ-base eA (λ f → (i : I) → AtLevel.LiftA n (δ i) (f i)))
            (layerΠ I (λ i → AtLevel.PtA n (δ i)) (λ i → AtLevel.LiftA n (δ i)) (λ i → AtLevel.ffA n (δ i)))
