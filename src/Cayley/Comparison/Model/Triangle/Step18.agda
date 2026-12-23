{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- Related labels of a context and related boundary values of a type give
-- related labels of the extended context.
--
-- This is Triangle.Statement's Split read backwards, for the clause of J.
-- Each field is a pair of the two given relations, over the edge parts; the
-- vertex values of the restricted closure are coercions of the boundary's,
-- and are related by trG≅.
------------------------------------------------------------------------

module Cayley.Comparison.Model.Triangle.Step18 where

open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
open import Agda.Builtin.Unit
open import Cayley.Comparison.Model.Nerve.Base using (module NvIx)
open NvIx
open import Cayley.Comparison.Model.Nerve.Coercions using (TlmTy)
open import Cayley.Comparison.Naturality.Triangles.Generic using (Tri)
open import Cayley.Comparison.Model.Triangle.Generic
open import Cayley.Comparison.Model.Triangle.Statement

module FL2JPr {Ob₁ Ob₂ Ob₃ : Set} (ι₁ : Ob₁ → Ob₂) (ι₂ : Ob₂ → Ob₃)
          (H₁ : Ob₁ → Ob₁ → Set) (H₂ : Ob₂ → Ob₂ → Set) (H₃ : Ob₃ → Ob₃ → Set)
          (μ₁ : (a b c : Ob₁) → H₁ b c → H₁ a b → H₁ a c) (μ₂ : (a b c : Ob₂) → H₂ b c → H₂ a b → H₂ a c)
          (μ₃ : (a b c : Ob₃) → H₃ b c → H₃ a b → H₃ a c)
          (S₁ : (a b : Ob₁) → H₁ a b → H₂ (ι₁ a) (ι₁ b) → Set)
          (Sm₁ : (a b c : Ob₁) {g' : H₁ b c} {g : H₂ (ι₁ b) (ι₁ c)} {f' : H₁ a b} {f : H₂ (ι₁ a) (ι₁ b)}
               → S₁ b c g' g → S₁ a b f' f → S₁ a c (μ₁ a b c g' f') (μ₂ (ι₁ a) (ι₁ b) (ι₁ c) g f))
          (S₂ : (a b : Ob₂) → H₂ a b → H₃ (ι₂ a) (ι₂ b) → Set)
          (Sm₂ : (a b c : Ob₂) {g' : H₂ b c} {g : H₃ (ι₂ b) (ι₂ c)} {f' : H₂ a b} {f : H₃ (ι₂ a) (ι₂ b)}
               → S₂ b c g' g → S₂ a b f' f → S₂ a c (μ₂ a b c g' f') (μ₃ (ι₂ a) (ι₂ b) (ι₂ c) g f))
          (S₁₃ : (a b : Ob₁) → H₁ a b → H₃ (ι₂ (ι₁ a)) (ι₂ (ι₁ b)) → Set)
          (Sm₁₃ : (a b c : Ob₁) {g' : H₁ b c} {g : H₃ (ι₂ (ι₁ b)) (ι₂ (ι₁ c))} {f' : H₁ a b} {f : H₃ (ι₂ (ι₁ a)) (ι₂ (ι₁ b))}
                → S₁₃ b c g' g → S₁₃ a b f' f → S₁₃ a c (μ₁ a b c g' f') (μ₃ (ι₂ (ι₁ a)) (ι₂ (ι₁ b)) (ι₂ (ι₁ c)) g f))
          (Tl : (a b : Ob₁) → Tri (S₁ a b) (S₂ (ι₁ a) (ι₁ b)) (S₁₃ a b))
          (Tlm : TlmTy ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl) where

  open FL2 ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm

  crPair : {Γ : Cx} {A : TyS Γ} (C : FLC Γ) (T : FLT A) {s : C2s Γ} {q : D2 A s}
           {γ₁ : c₁ Γ} {γ₂ : c₂ Γ} {γ₃ : c₃ Γ} {γ₁₂ : c₁₂ Γ γ₁ γ₂} {γ₂₃ : c₂₃ Γ γ₂ γ₃} {γ₁₃ : c₁₃ Γ γ₁ γ₃}
           {b₁ : t₁ A γ₁} {b₂ : t₂ A γ₂} {b₃ : t₃ A γ₃}
           {b₁₂ : t₁₂ A γ₁ γ₂ γ₁₂ b₁ b₂} {b₂₃ : t₂₃ A γ₂ γ₃ γ₂₃ b₂ b₃} {b₁₃ : t₁₃ A γ₁ γ₃ γ₁₃ b₁ b₃}
         → CR Γ s γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃ → VR A s q b₁ b₂ b₃ b₁₂ b₂₃ b₁₃
         → CR (Γ ▷ˢ A) (s , q) (γ₁ , b₁) (γ₂ , b₂) (γ₃ , b₃) (γ₁₂ , b₁₂) (γ₂₃ , b₂₃) (γ₁₃ , b₁₃)
  crPair {Γ} {A} C T {s} {q} {γ₁} {γ₂} {γ₃} {γ₁₂} {γ₂₃} {γ₁₃} {b₁} {b₂} {b₃} RΓ V =
    cr (≅pair (E01.c0₁ (c01 C)) (E01.t0₁ (t01 T)) (r₁ RΓ) (u₁ V))
       (≅pair (E01.c0₂ (c01 C)) (E01.t0₂ (t01 T)) (r₂ RΓ) (u₂ V))
       (≅pair (E12.c0₂ (c12 C)) (E12.t0₂ (t12 T)) (r₃ RΓ) (u₃ V))
       (≅pair P01 (λ x' γᵣ rx → E01.t1 (t01 T) (rs Γ s e01) x' _ _ γᵣ b₁ b₂ (ρ01₁ {Γ} {s} (r₁ RΓ)) (ρ01₂ {Γ} {s} (r₂ RΓ)) rx
                                    (trG≅ (u₁ V)) (trG≅ (u₂ V))) (r₁₂ RΓ) (u₁₂ V))
       (≅pair P12 (λ x' γᵣ rx → E12.t1 (t12 T) (rs Γ s e12) x' _ _ γᵣ b₂ b₃ (ρ12₁ {Γ} {s} (r₂ RΓ)) (ρ12₂ {Γ} {s} (r₃ RΓ)) rx
                                    (trG≅ (u₂ V)) (trG≅ (u₃ V))) (r₂₃ RΓ) (u₂₃ V))
       (≅pair P02 (λ x' γᵣ rx → E02.t1 (t02 T) (rs Γ s e02) x' _ _ γᵣ b₁ b₃ (ρ02₁ {Γ} {s} (r₁ RΓ)) (ρ02₂ {Γ} {s} (r₃ RΓ)) rx
                                    (trG≅ (u₁ V)) (trG≅ (u₃ V))) (r₁₃ RΓ) (u₁₃ V))
    where
      P01 = E01.c1 (c01 C) (rs Γ s e01) γ₁ γ₂ (ρ01₁ {Γ} {s} (r₁ RΓ)) (ρ01₂ {Γ} {s} (r₂ RΓ))
      P12 = E12.c1 (c12 C) (rs Γ s e12) γ₂ γ₃ (ρ12₁ {Γ} {s} (r₂ RΓ)) (ρ12₂ {Γ} {s} (r₃ RΓ))
      P02 = E02.c1 (c02 C) (rs Γ s e02) γ₁ γ₃ (ρ02₁ {Γ} {s} (r₁ RΓ)) (ρ02₂ {Γ} {s} (r₃ RΓ))
