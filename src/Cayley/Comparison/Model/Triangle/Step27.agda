{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- At the triangle, λ-abstraction means the same in the model as in the
-- ternary relation.
--
-- FL₁ and FL₂ are the agreement at an edge and at the triangle
-- (Triangle.Statement).
--
-- At the closed triangle the model's λ label (Model.Lambda.lam at level
-- 2) is the curried function, in NatTri's binder order a₀ a₁ a₂ a01 a12
-- a02 aᵀ (curD over the hybrid ΠThW), whose value is t's label at the
-- assembled closure (s , q), (x , aᵀ), coerced along lam-dsk.  The semantic
-- λ (Triangle.Statement.lamˢ) takes the same seven arguments to t's triangle
-- label at the paired labels.  So the triangle field is seven ≅lam over the
-- binder relations of Triangle.Step26.pi2 and, under them, FL₂ of t at the
-- extended closure, after the coercion:
--
--   ≅lamh      ≅lam with the codomain relation read off the pointwise
--              one (tyᶠ), so that no family relation is written out;
--   Pair       the inverse of Triangle.Statement.Split: related labels of Γ
--              and related boundary values of A give related labels of Γ ▷ A
--              at (s , q) (the edges as in Split, with trG≅ at the vertex
--              values of res);
--   lam2       the triangle field;
--   fllam      FL₂ for lamˢ t (the edges are FL₁'s fllam at e01, e12,
--              e02, Triangle.Step02).
--
-- unlam is Triangle.Step28's, lamo and unlamo Triangle.Step29's.
------------------------------------------------------------------------

module Cayley.Comparison.Model.Triangle.Step27 where

open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
open import Agda.Builtin.Unit
open import Cayley.Comparison.DependentSide.Tower using (_≡ᶠ_)
open import Cayley.Comparison.Model.Nerve.Base using (module NvIx)
open NvIx
open import Cayley.Comparison.Model.Nerve.Coercions using (TlmTy)
open import Cayley.Comparison.Naturality.Triangles.Generic using (Tri)
open import Cayley.Comparison.Model.Triangle.Generic
open import Cayley.Comparison.Model.Triangle.Model using (v0 ; v1 ; v2)
open import Cayley.Comparison.Model.Triangle.Statement
open import Cayley.Comparison.Model.Triangle.Step26 using (module FL2Pi)
import Cayley.Comparison.Model.Triangle.Step02 as EL

-- λ over related domains, with the codomain relation taken from the
-- pointwise relation of the values.
≅lamh : {X X' : Set} {Y : X → Set} {Y' : X' → Set} (P : X ≡ᶠ X')
        {f : (x : X) → Y x} {f' : (x' : X') → Y' x'} → ((x : X) (x' : X') → x ≅ᶠ x' → f x ≅ᶠ f' x') → f ≅ᶠ f'
≅lamh P h = ≅lam P (λ x x' r → tyᶠ (h x x' r)) h

module FL2Lam {Ob₁ Ob₂ Ob₃ : Set} (ι₁ : Ob₁ → Ob₂) (ι₂ : Ob₂ → Ob₃)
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
  open FL2Pi ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm using (dw01₁ ; dw01₂ ; dw12₁ ; dw12₂ ; dw02₁ ; dw02₂)
  module L01 = EL.FLL ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm e01
  module L12 = EL.FLL ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm e12
  module L02 = EL.FLL ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm e02

  ----------------------------------------------------------------------
  -- Pairing related labels of Γ with related boundary values of A
  -- (the inverse of Split).

  module Pair {Γ : Cx} {A : TyS Γ} (C : FLC Γ) (T : FLT A) {s : C2s Γ} {q : D2 A s}
              {γ₁ : c₁ Γ} {γ₂ : c₂ Γ} {γ₃ : c₃ Γ} {γ₁₂ : c₁₂ Γ γ₁ γ₂} {γ₂₃ : c₂₃ Γ γ₂ γ₃} {γ₁₃ : c₁₃ Γ γ₁ γ₃}
              {b₁ : t₁ A γ₁} {b₂ : t₂ A γ₂} {b₃ : t₃ A γ₃}
              {b₁₂ : t₁₂ A γ₁ γ₂ γ₁₂ b₁ b₂} {b₂₃ : t₂₃ A γ₂ γ₃ γ₂₃ b₂ b₃} {b₁₃ : t₁₃ A γ₁ γ₃ γ₁₃ b₁ b₃}
              (R : CR Γ s γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃) (V : VR A s q b₁ b₂ b₃ b₁₂ b₂₃ b₁₃) where

    RΓA : CR (Γ ▷ˢ A) (s , q) (γ₁ , b₁) (γ₂ , b₂) (γ₃ , b₃) (γ₁₂ , b₁₂) (γ₂₃ , b₂₃) (γ₁₃ , b₁₃)
    RΓA = cr (≅pair (E01.c0₁ (c01 C)) (E01.t0₁ (t01 T)) (r₁ R) (u₁ V))
             (≅pair (E01.c0₂ (c01 C)) (E01.t0₂ (t01 T)) (r₂ R) (u₂ V))
             (≅pair (E12.c0₂ (c12 C)) (E12.t0₂ (t12 T)) (r₃ R) (u₃ V))
             (≅pair (E01.c1 (c01 C) (rs Γ s e01) γ₁ γ₂ (ρ01₁ {Γ} {s} (r₁ R)) (ρ01₂ {Γ} {s} (r₂ R)))
                    (λ x' γᵣ rx' → E01.t1 (t01 T) (rs Γ s e01) x' _ _ γᵣ b₁ b₂ (ρ01₁ {Γ} {s} (r₁ R)) (ρ01₂ {Γ} {s} (r₂ R)) rx'
                                          (trG≅ (u₁ V)) (trG≅ (u₂ V)))
                    (r₁₂ R) (u₁₂ V))
             (≅pair (E12.c1 (c12 C) (rs Γ s e12) γ₂ γ₃ (ρ12₁ {Γ} {s} (r₂ R)) (ρ12₂ {Γ} {s} (r₃ R)))
                    (λ x' γᵣ rx' → E12.t1 (t12 T) (rs Γ s e12) x' _ _ γᵣ b₂ b₃ (ρ12₁ {Γ} {s} (r₂ R)) (ρ12₂ {Γ} {s} (r₃ R)) rx'
                                          (trG≅ (u₂ V)) (trG≅ (u₃ V)))
                    (r₂₃ R) (u₂₃ V))
             (≅pair (E02.c1 (c02 C) (rs Γ s e02) γ₁ γ₃ (ρ02₁ {Γ} {s} (r₁ R)) (ρ02₂ {Γ} {s} (r₃ R)))
                    (λ x' γᵣ rx' → E02.t1 (t02 T) (rs Γ s e02) x' _ _ γᵣ b₁ b₃ (ρ02₁ {Γ} {s} (r₁ R)) (ρ02₂ {Γ} {s} (r₃ R)) rx'
                                          (trG≅ (u₁ V)) (trG≅ (u₃ V)))
                    (r₁₃ R) (u₁₃ V))

  ----------------------------------------------------------------------
  -- The triangle field of λ.

  lam2 : {Γ : Cx} {A : TyS Γ} {B : TyS (Γ ▷ˢ A)} {t : TmS (Γ ▷ˢ A) B} (C : FLC Γ) (TA : FLT A) (Ft : FLTm t)
         (s : C2s Γ) (x : C2x Γ s)
         {γ₁ : c₁ Γ} {γ₂ : c₂ Γ} {γ₃ : c₃ Γ} {γ₁₂ : c₁₂ Γ γ₁ γ₂} {γ₂₃ : c₂₃ Γ γ₂ γ₃} {γ₁₃ : c₁₃ Γ γ₁ γ₃}
         (γᵀ : cT Γ γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃)
       → CR Γ s γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃ → x ≅ᶠ γᵀ
       → Tm2 (lamˢ {Γ} {A} {B} t) s x ≅ᶠ mT (lamˢ {Γ} {A} {B} t) γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃ γᵀ
  lam2 {Γ} {A} {B} {t} C TA Ft s x {γ₁} {γ₂} {γ₃} {γ₁₂} {γ₂₃} {γ₁₃} γᵀ R rx =
    ≅lamh (E01.t0₁ (t01 TA) (vl Γ s v0) γ₁ (r₁ R)) λ a₀ b₁ ra₀ →
    ≅lamh (E01.t0₂ (t01 TA) (vl Γ s v1) γ₂ (r₂ R)) λ a₁ b₂ ra₁ →
    ≅lamh (E12.t0₂ (t12 TA) (vl Γ s v2) γ₃ (r₃ R)) λ a₂ b₃ ra₂ →
    ≅lamh (E01.t1 (t01 TA) (rs Γ s e01) (el Γ s e01) _ _ γ₁₂ b₁ b₂ (ρ01₁ {Γ} {s} (r₁ R)) (ρ01₂ {Γ} {s} (r₂ R)) (r₁₂ R)
                  (dw01₁ {Γ} {A} {s} (tt , (a₀ , (a₁ , (a₂ , tt)))) ra₀) (dw01₂ {Γ} {A} {s} (tt , (a₀ , (a₁ , (a₂ , tt)))) ra₁))
      λ x01 b₁₂ r01 →
    ≅lamh (E12.t1 (t12 TA) (rs Γ s e12) (el Γ s e12) _ _ γ₂₃ b₂ b₃ (ρ12₁ {Γ} {s} (r₂ R)) (ρ12₂ {Γ} {s} (r₃ R)) (r₂₃ R)
                  (dw12₁ {Γ} {A} {s} (tt , (a₀ , (a₁ , (a₂ , tt)))) ra₁) (dw12₂ {Γ} {A} {s} (tt , (a₀ , (a₁ , (a₂ , tt)))) ra₂))
      λ x12 b₂₃ r12 →
    ≅lamh (E02.t1 (t02 TA) (rs Γ s e02) (el Γ s e02) _ _ γ₁₃ b₁ b₃ (ρ02₁ {Γ} {s} (r₁ R)) (ρ02₂ {Γ} {s} (r₃ R)) (r₁₃ R)
                  (dw02₁ {Γ} {A} {s} (tt , (a₀ , (a₁ , (a₂ , tt)))) ra₀) (dw02₂ {Γ} {A} {s} (tt , (a₀ , (a₁ , (a₂ , tt)))) ra₂))
      λ x02 b₁₃ r02 →
    ≅lamh (t2 TA s x ((tt , (a₀ , (a₁ , (a₂ , tt)))) , ((x01 , (x02 , tt)) , ((x12 , tt) , (tt , tt)))) γᵀ R rx
              (vr ra₀ ra₁ ra₂ r01 r12 r02))
      λ a bᵀ ra →
    ≅tr (≅sym (coe≅ _ _))
        (m2 Ft (s , ((tt , (a₀ , (a₁ , (a₂ , tt)))) , ((x01 , (x02 , tt)) , ((x12 , tt) , (tt , tt))))) (x , a) (γᵀ , bᵀ)
            (Pair.RΓA C TA R (vr ra₀ ra₁ ra₂ r01 r12 r02))
            (≅pair (c2 C s R)
                   (λ x' γ' r' → t2 TA s x' ((tt , (a₀ , (a₁ , (a₂ , tt)))) , ((x01 , (x02 , tt)) , ((x12 , tt) , (tt , tt))))
                                     γ' R r' (vr ra₀ ra₁ ra₂ r01 r12 r02))
                   rx ra))

  ----------------------------------------------------------------------
  -- λ.

  fllam : {Γ : Cx} {A : TyS Γ} {B : TyS (Γ ▷ˢ A)} {t : TmS (Γ ▷ˢ A) B} → FLC Γ → FLT A → FLT B → FLTm t
        → FLTm (lamˢ {Γ} {A} {B} t)
  fllam {Γ} {A} {B} {t} C TA TB Ft = record
    { m01 = L01.fllam (c01 C) (t01 TA) (t01 TB) (m01 Ft)
    ; m12 = L12.fllam (c12 C) (t12 TA) (t12 TB) (m12 Ft)
    ; m02 = L02.fllam (c02 C) (t02 TA) (t02 TB) (m02 Ft)
    ; m2  = λ s x γᵀ R rx → lam2 {Γ} {A} {B} {t} C TA Ft s x γᵀ R rx }
