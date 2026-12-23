{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- At the triangle, Π, and the product over objects, mean the same in the
-- model as in the ternary relation.
--
-- FL₁ and FL₂ are the agreement at an edge and at the triangle
-- (Triangle.Statement).
--
-- At the closed triangle the model's Π label (Model.Pi.ΠF at level 2)
-- binds A's vertex values a₀ a₁ a₂, then (hybrid ΠThW at v23) A's edge
-- values in NatTri's order 01, 12, 02, then A's triangle value, and
-- ends in B's triangle label at the extended closure over the boundary
-- app∗ f (q₀ , Q).  NatTri's ΠTᶠ binds in the same order, so the
-- triangle field is seven ΠC and FL₂'s t2 of B:
--
--   vertex binders    FL₁'s t0 of A at the closure's vertex labels
--                     (E01 at v0, v1; E12 at v2);
--   edge binders      FL₁'s t1 of A at the restricted closure rs e, over
--                     the restricted vertex boundary dres q₀ (whose values
--                     are dlab-coercions of a₀ a₁ a₂: dw…, as dv… of
--                     Triangle.Statement for a vertex boundary alone);
--   triangle binder   FL₂'s t2 of A at (q₀ , Q);
--   codomain          FL₂'s t2 of B over the extended closure (s , (q₀ ,
--                     Q)): its labels by ≅pair (the edges as in Split,
--                     with trG≅ at the vertex values of res), its
--                     boundary app∗'s values, which are (trG-coercions
--                     of) the boundary's labels applied to the restricted
--                     A-boundary: ≅app at the vertices, appΠ1
--                     (Triangle.Step25) at the edges.
--
--   flΠ    FL₂ for Πˢ A B (the edges are FL₁'s flΠ at e01, e12, e02);
--   flΠo   FL₂ for Πoˢ B = Πˢ (O!ˢ Γ) B, from FL₂ for O!ˢ Γ (the object
--          clauses, Triangle.Step14); its triangle label is NatTri's
--          ΠoTᶠ by reflᶠ.
------------------------------------------------------------------------

module Cayley.Comparison.Model.Triangle.Step26 where

open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
open import Agda.Builtin.Unit
open import Cayley.Comparison.DependentSide.Tower using (zero ; _≡ᶠ_ ; done ; keep ; skip)
open import Cayley.Comparison.Model.OuterSigma using (fstᵉ ; sndᵉ)
open import Cayley.Comparison.Model.Contexts using (DSk ; dres)
open import Cayley.Comparison.Model.Reindexing using (dlab-c)
open import Cayley.Comparison.Model.Nerve.Base using (module NvIx)
open NvIx
open import Cayley.Comparison.Model.Nerve.Coercions using (TlmTy)
open import Cayley.Comparison.Naturality.Triangles.Generic using (Tri)
open import Cayley.Comparison.Model.Triangle.Generic
open import Cayley.Comparison.Model.Triangle.Model using (v0 ; v1 ; v2 ; σ₂)
open import Cayley.Comparison.Model.Triangle.Statement
import Cayley.Comparison.Model.Triangle.Step25 as PE

module FL2Pi {Ob₁ Ob₂ Ob₃ : Set} (ι₁ : Ob₁ → Ob₂) (ι₂ : Ob₂ → Ob₃)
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
  module P01 = PE.FL2PiE ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm e01
  module P12 = PE.FL2PiE ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm e12
  module P02 = PE.FL2PiE ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm e02

  ----------------------------------------------------------------------
  -- A vertex boundary at the triangle (the first layer of Π's binders),
  -- its restrictions to the edges, and their vertex values (dlab-
  -- coercions of the boundary's, as Triangle.Statement's dv…).

  D1 : {Γ : Cx} (A : TyS Γ) (s : C2s Γ) → Set
  D1 {Γ} A s = DSk ₑ1 (fstᵉ (fstᵉ (cM Γ))) (fstᵉ (fstᵉ (tM A))) σ₂ (dk Γ s)

  module _ {Γ : Cx} {A : TyS Γ} {s : C2s Γ} (q₀ : D1 A s) {B : Set} {b : B} where
    dw01₁ : fst (snd q₀) ≅ᶠ b → fst (snd (dres ₑ1 (fstᵉ (fstᵉ (cM Γ))) (fstᵉ (fstᵉ (tM A))) σ₂ e01 (dk Γ s) q₀)) ≅ᶠ b
    dw01₁ r = ≅tr (≅sym (co≅ (dlab-c zero (fstᵉ (fstᵉ (cM Γ))) (fstᵉ (fstᵉ (fstᵉ (tM A)))) (sndᵉ (fstᵉ (fstᵉ (tM A))))
                                     σ₂ e01 (keep (skip done)) (dk Γ s) (fst q₀) (fst (snd q₀))))) r
    dw01₂ : fst (snd (snd q₀)) ≅ᶠ b → fst (snd (snd (dres ₑ1 (fstᵉ (fstᵉ (cM Γ))) (fstᵉ (fstᵉ (tM A))) σ₂ e01 (dk Γ s) q₀))) ≅ᶠ b
    dw01₂ r = ≅tr (≅sym (co≅ (dlab-c zero (fstᵉ (fstᵉ (cM Γ))) (fstᵉ (fstᵉ (fstᵉ (tM A)))) (sndᵉ (fstᵉ (fstᵉ (tM A))))
                                     σ₂ e01 (skip (keep done)) (dk Γ s) (fst q₀) (fst (snd (snd q₀)))))) r
    dw12₁ : fst (snd (snd q₀)) ≅ᶠ b → fst (snd (dres ₑ1 (fstᵉ (fstᵉ (cM Γ))) (fstᵉ (fstᵉ (tM A))) σ₂ e12 (dk Γ s) q₀)) ≅ᶠ b
    dw12₁ r = ≅tr (≅sym (co≅ (dlab-c zero (fstᵉ (fstᵉ (cM Γ))) (fstᵉ (fstᵉ (fstᵉ (tM A)))) (sndᵉ (fstᵉ (fstᵉ (tM A))))
                                     σ₂ e12 (keep (skip done)) (dk Γ s) (fst q₀) (fst (snd (snd q₀)))))) r
    dw12₂ : fst (snd (snd (snd q₀))) ≅ᶠ b → fst (snd (snd (dres ₑ1 (fstᵉ (fstᵉ (cM Γ))) (fstᵉ (fstᵉ (tM A))) σ₂ e12 (dk Γ s) q₀))) ≅ᶠ b
    dw12₂ r = ≅tr (≅sym (co≅ (dlab-c zero (fstᵉ (fstᵉ (cM Γ))) (fstᵉ (fstᵉ (fstᵉ (tM A)))) (sndᵉ (fstᵉ (fstᵉ (tM A))))
                                     σ₂ e12 (skip (keep done)) (dk Γ s) (fst q₀) (fst (snd (snd (snd q₀))))))) r
    dw02₁ : fst (snd q₀) ≅ᶠ b → fst (snd (dres ₑ1 (fstᵉ (fstᵉ (cM Γ))) (fstᵉ (fstᵉ (tM A))) σ₂ e02 (dk Γ s) q₀)) ≅ᶠ b
    dw02₁ r = ≅tr (≅sym (co≅ (dlab-c zero (fstᵉ (fstᵉ (cM Γ))) (fstᵉ (fstᵉ (fstᵉ (tM A)))) (sndᵉ (fstᵉ (fstᵉ (tM A))))
                                     σ₂ e02 (keep (skip done)) (dk Γ s) (fst q₀) (fst (snd q₀))))) r
    dw02₂ : fst (snd (snd (snd q₀))) ≅ᶠ b → fst (snd (snd (dres ₑ1 (fstᵉ (fstᵉ (cM Γ))) (fstᵉ (fstᵉ (tM A))) σ₂ e02 (dk Γ s) q₀))) ≅ᶠ b
    dw02₂ r = ≅tr (≅sym (co≅ (dlab-c zero (fstᵉ (fstᵉ (cM Γ))) (fstᵉ (fstᵉ (fstᵉ (tM A)))) (sndᵉ (fstᵉ (fstᵉ (tM A))))
                                     σ₂ e02 (skip (keep done)) (dk Γ s) (fst q₀) (fst (snd (snd (snd q₀))))))) r

  ----------------------------------------------------------------------
  -- The triangle field.

  pi2 : {Γ : Cx} {A : TyS Γ} {B : TyS (Γ ▷ˢ A)} (C : FLC Γ) (TA : FLT A) (TB : FLT B)
        (s : C2s Γ) (x : C2x Γ s) (f : D2 (Πˢ A B) s)
        {γ₁ : c₁ Γ} {γ₂ : c₂ Γ} {γ₃ : c₃ Γ} {γ₁₂ : c₁₂ Γ γ₁ γ₂} {γ₂₃ : c₂₃ Γ γ₂ γ₃} {γ₁₃ : c₁₃ Γ γ₁ γ₃}
        (γᵀ : cT Γ γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃)
        {g₁ : t₁ (Πˢ A B) γ₁} {g₂ : t₂ (Πˢ A B) γ₂} {g₃ : t₃ (Πˢ A B) γ₃}
        {g₁₂ : t₁₂ (Πˢ A B) γ₁ γ₂ γ₁₂ g₁ g₂} {g₂₃ : t₂₃ (Πˢ A B) γ₂ γ₃ γ₂₃ g₂ g₃} {g₁₃ : t₁₃ (Πˢ A B) γ₁ γ₃ γ₁₃ g₁ g₃}
      → CR Γ s γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃ → x ≅ᶠ γᵀ → VR (Πˢ A B) s f g₁ g₂ g₃ g₁₂ g₂₃ g₁₃
      → T2 (Πˢ A B) s x f ≡ᶠ tT (Πˢ A B) γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃ γᵀ g₁ g₂ g₃ g₁₂ g₂₃ g₁₃
  pi2 {Γ} {A} {B} C TA TB s x f {γ₁} {γ₂} {γ₃} {γ₁₂} {γ₂₃} {γ₁₃} γᵀ {g₁} {g₂} {g₃} {g₁₂} {g₂₃} {g₁₃} R rx V =
    ΠC (E01.t0₁ (t01 TA) (vl Γ s v0) γ₁ (r₁ R)) λ a₀ b₁ ra₀ →
    ΠC (E01.t0₂ (t01 TA) (vl Γ s v1) γ₂ (r₂ R)) λ a₁ b₂ ra₁ →
    ΠC (E12.t0₂ (t12 TA) (vl Γ s v2) γ₃ (r₃ R)) λ a₂ b₃ ra₂ →
    ΠC (E01.t1 (t01 TA) (rs Γ s e01) (el Γ s e01) _ _ γ₁₂ b₁ b₂ (ρ01₁ {Γ} {s} (r₁ R)) (ρ01₂ {Γ} {s} (r₂ R)) (r₁₂ R)
               (dw01₁ {Γ} {A} {s} (tt , (a₀ , (a₁ , (a₂ , tt)))) ra₀) (dw01₂ {Γ} {A} {s} (tt , (a₀ , (a₁ , (a₂ , tt)))) ra₁))
       λ x01 b₁₂ r01 →
    ΠC (E12.t1 (t12 TA) (rs Γ s e12) (el Γ s e12) _ _ γ₂₃ b₂ b₃ (ρ12₁ {Γ} {s} (r₂ R)) (ρ12₂ {Γ} {s} (r₃ R)) (r₂₃ R)
               (dw12₁ {Γ} {A} {s} (tt , (a₀ , (a₁ , (a₂ , tt)))) ra₁) (dw12₂ {Γ} {A} {s} (tt , (a₀ , (a₁ , (a₂ , tt)))) ra₂))
       λ x12 b₂₃ r12 →
    ΠC (E02.t1 (t02 TA) (rs Γ s e02) (el Γ s e02) _ _ γ₁₃ b₁ b₃ (ρ02₁ {Γ} {s} (r₁ R)) (ρ02₂ {Γ} {s} (r₃ R)) (r₁₃ R)
               (dw02₁ {Γ} {A} {s} (tt , (a₀ , (a₁ , (a₂ , tt)))) ra₀) (dw02₂ {Γ} {A} {s} (tt , (a₀ , (a₁ , (a₂ , tt)))) ra₂))
       λ x02 b₁₃ r02 →
    ΠC (t2 TA s x ((tt , (a₀ , (a₁ , (a₂ , tt)))) , ((x01 , (x02 , tt)) , ((x12 , tt) , (tt , tt)))) γᵀ R rx
           (vr ra₀ ra₁ ra₂ r01 r12 r02))
       λ a bᵀ ra →
    t2 TB (s , ((tt , (a₀ , (a₁ , (a₂ , tt)))) , ((x01 , (x02 , tt)) , ((x12 , tt) , (tt , tt))))) (x , a) _ (γᵀ , bᵀ)
       (cr (≅pair (E01.c0₁ (c01 C)) (E01.t0₁ (t01 TA)) (r₁ R) ra₀)
           (≅pair (E01.c0₂ (c01 C)) (E01.t0₂ (t01 TA)) (r₂ R) ra₁)
           (≅pair (E12.c0₂ (c12 C)) (E12.t0₂ (t12 TA)) (r₃ R) ra₂)
           (≅pair (E01.c1 (c01 C) (rs Γ s e01) γ₁ γ₂ (ρ01₁ {Γ} {s} (r₁ R)) (ρ01₂ {Γ} {s} (r₂ R)))
                  (λ x' γᵣ rx' → E01.t1 (t01 TA) (rs Γ s e01) x' _ _ γᵣ b₁ b₂ (ρ01₁ {Γ} {s} (r₁ R)) (ρ01₂ {Γ} {s} (r₂ R)) rx'
                                         (trG≅ ra₀) (trG≅ ra₁))
                  (r₁₂ R) r01)
           (≅pair (E12.c1 (c12 C) (rs Γ s e12) γ₂ γ₃ (ρ12₁ {Γ} {s} (r₂ R)) (ρ12₂ {Γ} {s} (r₃ R)))
                  (λ x' γᵣ rx' → E12.t1 (t12 TA) (rs Γ s e12) x' _ _ γᵣ b₂ b₃ (ρ12₁ {Γ} {s} (r₂ R)) (ρ12₂ {Γ} {s} (r₃ R)) rx'
                                         (trG≅ ra₁) (trG≅ ra₂))
                  (r₂₃ R) r12)
           (≅pair (E02.c1 (c02 C) (rs Γ s e02) γ₁ γ₃ (ρ02₁ {Γ} {s} (r₁ R)) (ρ02₂ {Γ} {s} (r₃ R)))
                  (λ x' γᵣ rx' → E02.t1 (t02 TA) (rs Γ s e02) x' _ _ γᵣ b₁ b₃ (ρ02₁ {Γ} {s} (r₁ R)) (ρ02₂ {Γ} {s} (r₃ R)) rx'
                                         (trG≅ ra₀) (trG≅ ra₂))
                  (r₁₃ R) r02))
       (≅pair (c2 C s R)
              (λ x' γ' r' → t2 TA s x' ((tt , (a₀ , (a₁ , (a₂ , tt)))) , ((x01 , (x02 , tt)) , ((x12 , tt) , (tt , tt)))) γ' R r'
                                (vr ra₀ ra₁ ra₂ r01 r12 r02))
              rx ra)
       (vr (≅app (E01.t0₁ (t01 TA) (vl Γ s v0) γ₁ (r₁ R))
                 (λ a' b' r' → E01.t0₁ (t01 TB) (vl Γ s v0 , a') (γ₁ , b') (≅pair (E01.c0₁ (c01 C)) (E01.t0₁ (t01 TA)) (r₁ R) r'))
                 (u₁ V) ra₀)
           (≅app (E01.t0₂ (t01 TA) (vl Γ s v1) γ₂ (r₂ R))
                 (λ a' b' r' → E01.t0₂ (t01 TB) (vl Γ s v1 , a') (γ₂ , b') (≅pair (E01.c0₂ (c01 C)) (E01.t0₂ (t01 TA)) (r₂ R) r'))
                 (u₂ V) ra₁)
           (≅app (E12.t0₂ (t12 TA) (vl Γ s v2) γ₃ (r₃ R))
                 (λ a' b' r' → E12.t0₂ (t12 TB) (vl Γ s v2 , a') (γ₃ , b') (≅pair (E12.c0₂ (c12 C)) (E12.t0₂ (t12 TA)) (r₃ R) r'))
                 (u₃ V) ra₂)
           (trG≅ (P01.appΠ1 (c01 C) (t01 TA) (t01 TB) (rs Γ s e01) (el Γ s e01) γ₁₂ (ρ01₁ {Γ} {s} (r₁ R)) (ρ01₂ {Γ} {s} (r₂ R))
                            (r₁₂ R) (dv01₁ {Γ} {Πˢ A B} {s} f (u₁ V)) (dv01₂ {Γ} {Πˢ A B} {s} f (u₂ V)) (u₁₂ V)
                            (dw01₁ {Γ} {A} {s} (tt , (a₀ , (a₁ , (a₂ , tt)))) ra₀)
                            (dw01₂ {Γ} {A} {s} (tt , (a₀ , (a₁ , (a₂ , tt)))) ra₁) r01))
           (trG≅ (P12.appΠ1 (c12 C) (t12 TA) (t12 TB) (rs Γ s e12) (el Γ s e12) γ₂₃ (ρ12₁ {Γ} {s} (r₂ R)) (ρ12₂ {Γ} {s} (r₃ R))
                            (r₂₃ R) (dv12₁ {Γ} {Πˢ A B} {s} f (u₂ V)) (dv12₂ {Γ} {Πˢ A B} {s} f (u₃ V)) (u₂₃ V)
                            (dw12₁ {Γ} {A} {s} (tt , (a₀ , (a₁ , (a₂ , tt)))) ra₁)
                            (dw12₂ {Γ} {A} {s} (tt , (a₀ , (a₁ , (a₂ , tt)))) ra₂) r12))
           (trG≅ (P02.appΠ1 (c02 C) (t02 TA) (t02 TB) (rs Γ s e02) (el Γ s e02) γ₁₃ (ρ02₁ {Γ} {s} (r₁ R)) (ρ02₂ {Γ} {s} (r₃ R))
                            (r₁₃ R) (dv02₁ {Γ} {Πˢ A B} {s} f (u₁ V)) (dv02₂ {Γ} {Πˢ A B} {s} f (u₃ V)) (u₁₃ V)
                            (dw02₁ {Γ} {A} {s} (tt , (a₀ , (a₁ , (a₂ , tt)))) ra₀)
                            (dw02₂ {Γ} {A} {s} (tt , (a₀ , (a₁ , (a₂ , tt)))) ra₂) r02)))

  ----------------------------------------------------------------------
  -- Π and Πo.

  flΠ : {Γ : Cx} {A : TyS Γ} {B : TyS (Γ ▷ˢ A)} → FLC Γ → FLT A → FLT B → FLT (Πˢ A B)
  flΠ {Γ} {A} {B} C TA TB = record
    { t01 = E01.flΠ (c01 C) (t01 TA) (t01 TB)
    ; t12 = E12.flΠ (c12 C) (t12 TA) (t12 TB)
    ; t02 = E02.flΠ (c02 C) (t02 TA) (t02 TB)
    ; t2  = λ s x f γᵀ R rx V → pi2 {Γ} {A} {B} C TA TB s x f γᵀ R rx V }

  flΠo : {Γ : Cx} {B : TyS (Γ ▷oˢ)} → FLC Γ → FLT (O!ˢ Γ) → FLT B → FLT (Πoˢ B)
  flΠo {Γ} {B} C TO TB = flΠ {Γ} {O!ˢ Γ} {B} C TO TB
