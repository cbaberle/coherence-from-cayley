{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- At the triangle, the inverse of λ-abstraction means the same in the model
-- as in the ternary relation.
--
-- FL₁ and FL₂ are the agreement at an edge and at the triangle
-- (Triangle.Statement).
--
-- At the closed triangle the model's unlam label (Model.Lambda.unlamL at
-- level 2) reads the extended closure (s , q), (x , a) and applies t's
-- label at (s , x) to q's seven components and a (appD, in NatTri's
-- binder order a₀ a₁ a₂ a01 a12 a02 aᵀ), coerced along unlam-dsk.  The
-- semantic unlam (Triangle.Statement.unlamˢ) applies t's triangle label to
-- the seven components of the paired labels.  So the triangle field is,
-- after the coercion, seven ≅app on FL₂ of t at (s , x) (over Split of the
-- related labels), at the related boundary values (Split.VA):
--
--   Cod2     the codomain relation: FL₂'s t2 of B over the extended
--            closure (s , q), for a Π-boundary f related to semantic
--            values g (VR), at related A-boundary values; it is
--            Triangle.Step26.pi2's codomain with the bound values replaced
--            by q's (dv… of Triangle.Statement in place of dw…);
--   unlam2   the triangle field: the codomain relations of the seven
--            ≅app are the tails of pi2 (K0 … K6, local), with Cod2 at
--            the tuple of bound values; the Π-boundary is t's (bd t s),
--            related to t's semantic labels by Triangle.Step07.dskVR;
--   flunlam  FL₂ for unlamˢ t (the edges are FL₁'s flunlam at e01, e12,
--            e02, Triangle.Step02).
------------------------------------------------------------------------

module Cayley.Comparison.Model.Triangle.Step28 where

open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
open import Agda.Builtin.Unit
open import Cayley.Comparison.DependentSide.Tower using (_≡ᶠ_)
open import Cayley.Comparison.Model.OuterSigma using (fstᵉ)
open import Cayley.Comparison.Model.Pi using (app∗)
open import Cayley.Comparison.Model.Nerve.Base using (module NvIx)
open NvIx
open import Cayley.Comparison.Model.Nerve.Coercions using (TlmTy)
open import Cayley.Comparison.Naturality.Triangles.Generic using (Tri)
open import Cayley.Comparison.Model.Triangle.Generic
open import Cayley.Comparison.Model.Triangle.Model using (v0 ; v1 ; v2 ; σ₂)
open import Cayley.Comparison.Model.Triangle.Statement
open import Cayley.Comparison.Model.Triangle.Step26 using (module FL2Pi)
open import Cayley.Comparison.Model.Triangle.Step07 using (module FL2CmpT)
open import Cayley.Comparison.Model.Triangle.Step27 using (module FL2Lam)
import Cayley.Comparison.Model.Triangle.Step25 as PE
import Cayley.Comparison.Model.Triangle.Step02 as EL

module FL2LamU {Ob₁ Ob₂ Ob₃ : Set} (ι₁ : Ob₁ → Ob₂) (ι₂ : Ob₂ → Ob₃)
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
  open FL2CmpT ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm using (bd ; dskVR)
  open FL2Lam ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm using (module Pair)
  module P01 = PE.FL2PiE ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm e01
  module P12 = PE.FL2PiE ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm e12
  module P02 = PE.FL2PiE ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm e02
  module U01 = EL.FLL ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm e01
  module U12 = EL.FLL ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm e12
  module U02 = EL.FLL ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm e02

  ----------------------------------------------------------------------
  -- The codomain relation of a Π type at the triangle, at a full
  -- A-boundary q (pi2's codomain).

  Cod2 : {Γ : Cx} {A : TyS Γ} {B : TyS (Γ ▷ˢ A)} (C : FLC Γ) (TA : FLT A) (TB : FLT B)
         (s : C2s Γ) (x : C2x Γ s) (f : D2 (Πˢ A B) s)
         {γ₁ : c₁ Γ} {γ₂ : c₂ Γ} {γ₃ : c₃ Γ} {γ₁₂ : c₁₂ Γ γ₁ γ₂} {γ₂₃ : c₂₃ Γ γ₂ γ₃} {γ₁₃ : c₁₃ Γ γ₁ γ₃}
         (γᵀ : cT Γ γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃)
         {g₁ : t₁ (Πˢ A B) γ₁} {g₂ : t₂ (Πˢ A B) γ₂} {g₃ : t₃ (Πˢ A B) γ₃}
         {g₁₂ : t₁₂ (Πˢ A B) γ₁ γ₂ γ₁₂ g₁ g₂} {g₂₃ : t₂₃ (Πˢ A B) γ₂ γ₃ γ₂₃ g₂ g₃} {g₁₃ : t₁₃ (Πˢ A B) γ₁ γ₃ γ₁₃ g₁ g₃}
         (R : CR Γ s γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃) (rx : x ≅ᶠ γᵀ) (V : VR (Πˢ A B) s f g₁ g₂ g₃ g₁₂ g₂₃ g₁₃)
         (q : D2 A s) (a : T2 A s x q)
         {b₁ : t₁ A γ₁} {b₂ : t₂ A γ₂} {b₃ : t₃ A γ₃}
         {b₁₂ : t₁₂ A γ₁ γ₂ γ₁₂ b₁ b₂} {b₂₃ : t₂₃ A γ₂ γ₃ γ₂₃ b₂ b₃} {b₁₃ : t₁₃ A γ₁ γ₃ γ₁₃ b₁ b₃}
         (bᵀ : tT A γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃ γᵀ b₁ b₂ b₃ b₁₂ b₂₃ b₁₃)
       → VR A s q b₁ b₂ b₃ b₁₂ b₂₃ b₁₃ → a ≅ᶠ bᵀ
       → T2 B (s , q) (x , a) (app∗ ₑ2 (fstᵉ (cM Γ)) (fstᵉ (tM A)) (fstᵉ (tM B)) σ₂ s f q)
         ≡ᶠ tT B (γ₁ , b₁) (γ₂ , b₂) (γ₃ , b₃) (γ₁₂ , b₁₂) (γ₂₃ , b₂₃) (γ₁₃ , b₁₃) (γᵀ , bᵀ)
                 (g₁ b₁) (g₂ b₂) (g₃ b₃) (g₁₂ b₁ b₂ b₁₂) (g₂₃ b₂ b₃ b₂₃) (g₁₃ b₁ b₃ b₁₃)
  Cod2 {Γ} {A} {B} C TA TB s x f {γ₁} {γ₂} {γ₃} {γ₁₂} {γ₂₃} {γ₁₃} γᵀ R rx V q a {b₁} {b₂} {b₃} bᵀ W ra =
    t2 TB (s , q) (x , a) _ (γᵀ , bᵀ)
       (Pair.RΓA C TA R W)
       (≅pair (c2 C s R) (λ x' γ' r' → t2 TA s x' q γ' R r' W) rx ra)
       (vr (≅app (E01.t0₁ (t01 TA) (vl Γ s v0) γ₁ (r₁ R))
                 (λ a' b' r' → E01.t0₁ (t01 TB) (vl Γ s v0 , a') (γ₁ , b') (≅pair (E01.c0₁ (c01 C)) (E01.t0₁ (t01 TA)) (r₁ R) r'))
                 (u₁ V) (u₁ W))
           (≅app (E01.t0₂ (t01 TA) (vl Γ s v1) γ₂ (r₂ R))
                 (λ a' b' r' → E01.t0₂ (t01 TB) (vl Γ s v1 , a') (γ₂ , b') (≅pair (E01.c0₂ (c01 C)) (E01.t0₂ (t01 TA)) (r₂ R) r'))
                 (u₂ V) (u₂ W))
           (≅app (E12.t0₂ (t12 TA) (vl Γ s v2) γ₃ (r₃ R))
                 (λ a' b' r' → E12.t0₂ (t12 TB) (vl Γ s v2 , a') (γ₃ , b') (≅pair (E12.c0₂ (c12 C)) (E12.t0₂ (t12 TA)) (r₃ R) r'))
                 (u₃ V) (u₃ W))
           (trG≅ (P01.appΠ1 (c01 C) (t01 TA) (t01 TB) (rs Γ s e01) (el Γ s e01) γ₁₂ (ρ01₁ {Γ} {s} (r₁ R)) (ρ01₂ {Γ} {s} (r₂ R))
                            (r₁₂ R) (dv01₁ {Γ} {Πˢ A B} {s} f (u₁ V)) (dv01₂ {Γ} {Πˢ A B} {s} f (u₂ V)) (u₁₂ V)
                            (dv01₁ {Γ} {A} {s} q (u₁ W)) (dv01₂ {Γ} {A} {s} q (u₂ W)) (u₁₂ W)))
           (trG≅ (P12.appΠ1 (c12 C) (t12 TA) (t12 TB) (rs Γ s e12) (el Γ s e12) γ₂₃ (ρ12₁ {Γ} {s} (r₂ R)) (ρ12₂ {Γ} {s} (r₃ R))
                            (r₂₃ R) (dv12₁ {Γ} {Πˢ A B} {s} f (u₂ V)) (dv12₂ {Γ} {Πˢ A B} {s} f (u₃ V)) (u₂₃ V)
                            (dv12₁ {Γ} {A} {s} q (u₂ W)) (dv12₂ {Γ} {A} {s} q (u₃ W)) (u₂₃ W)))
           (trG≅ (P02.appΠ1 (c02 C) (t02 TA) (t02 TB) (rs Γ s e02) (el Γ s e02) γ₁₃ (ρ02₁ {Γ} {s} (r₁ R)) (ρ02₂ {Γ} {s} (r₃ R))
                            (r₁₃ R) (dv02₁ {Γ} {Πˢ A B} {s} f (u₁ V)) (dv02₂ {Γ} {Πˢ A B} {s} f (u₃ V)) (u₁₃ V)
                            (dv02₁ {Γ} {A} {s} q (u₁ W)) (dv02₂ {Γ} {A} {s} q (u₃ W)) (u₁₃ W))))

  ----------------------------------------------------------------------
  -- The triangle field of unlam.

  unlam2 : {Γ : Cx} {A : TyS Γ} {B : TyS (Γ ▷ˢ A)} {t : TmS Γ (Πˢ A B)} (C : FLC Γ) (TA : FLT A) (TB : FLT B) (Ft : FLTm t)
           (s : C2s Γ) (q : D2 A s) (x : C2x Γ s) (a : T2 A s x q)
           {γ₁ : c₁ Γ} {γ₂ : c₂ Γ} {γ₃ : c₃ Γ} {γ₁₂ : c₁₂ Γ γ₁ γ₂} {γ₂₃ : c₂₃ Γ γ₂ γ₃} {γ₁₃ : c₁₃ Γ γ₁ γ₃}
           {b₁ : t₁ A γ₁} {b₂ : t₂ A γ₂} {b₃ : t₃ A γ₃}
           {b₁₂ : t₁₂ A γ₁ γ₂ γ₁₂ b₁ b₂} {b₂₃ : t₂₃ A γ₂ γ₃ γ₂₃ b₂ b₃} {b₁₃ : t₁₃ A γ₁ γ₃ γ₁₃ b₁ b₃}
           (γᵀ : cT Γ γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃) (bᵀ : tT A γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃ γᵀ b₁ b₂ b₃ b₁₂ b₂₃ b₁₃)
         → CR (Γ ▷ˢ A) (s , q) (γ₁ , b₁) (γ₂ , b₂) (γ₃ , b₃) (γ₁₂ , b₁₂) (γ₂₃ , b₂₃) (γ₁₃ , b₁₃)
         → _≅ᶠ_ {Σ (C2x Γ s) (λ x' → T2 A s x' q)}
                {Σ (cT Γ γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃) (λ γ' → tT A γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃ γ' b₁ b₂ b₃ b₁₂ b₂₃ b₁₃)} (x , a) (γᵀ , bᵀ)
         → Tm2 (unlamˢ {Γ} {A} {B} t) (s , q) (x , a)
           ≅ᶠ mT (unlamˢ {Γ} {A} {B} t) (γ₁ , b₁) (γ₂ , b₂) (γ₃ , b₃) (γ₁₂ , b₁₂) (γ₂₃ , b₂₃) (γ₁₃ , b₁₃) (γᵀ , bᵀ)
  unlam2 {Γ} {A} {B} {t} C TA TB Ft s q x a {γ₁} {γ₂} {γ₃} {γ₁₂} {γ₂₃} {γ₁₃} γᵀ bᵀ R rxa =
    let RΓ = Split.RΓ {Γ} {A} C TA {s} {q} R
        VA = Split.VA {Γ} {A} C TA {s} {q} R
        ex = ≅fst (c2 C s RΓ) (λ x' γ' r' → t2 TA s x' q γ' RΓ r' VA) rxa
        ea = ≅snd (c2 C s RΓ) (λ x' γ' r' → t2 TA s x' q γ' RΓ r' VA) rxa
        Cd = Cod2 {Γ} {A} {B} C TA TB s x (bd t s) γᵀ RΓ ex (dskVR {Γ} {Πˢ A B} {t} Ft s RΓ)
        -- the domain relations of the edge and triangle binders, under
        -- the earlier binders
        Q01 = λ {c₀ d₁} (rc₀ : c₀ ≅ᶠ d₁) {c₁ d₂} (rc₁ : c₁ ≅ᶠ d₂) c₂ →
                E01.t1 (t01 TA) (rs Γ s e01) (el Γ s e01) _ _ γ₁₂ d₁ d₂ (ρ01₁ {Γ} {s} (r₁ RΓ)) (ρ01₂ {Γ} {s} (r₂ RΓ)) (r₁₂ RΓ)
                       (dw01₁ {Γ} {A} {s} (tt , (c₀ , (c₁ , (c₂ , tt)))) rc₀) (dw01₂ {Γ} {A} {s} (tt , (c₀ , (c₁ , (c₂ , tt)))) rc₁)
        Q12 = λ c₀ {c₁ d₂} (rc₁ : c₁ ≅ᶠ d₂) {c₂ d₃} (rc₂ : c₂ ≅ᶠ d₃) →
                E12.t1 (t12 TA) (rs Γ s e12) (el Γ s e12) _ _ γ₂₃ d₂ d₃ (ρ12₁ {Γ} {s} (r₂ RΓ)) (ρ12₂ {Γ} {s} (r₃ RΓ)) (r₂₃ RΓ)
                       (dw12₁ {Γ} {A} {s} (tt , (c₀ , (c₁ , (c₂ , tt)))) rc₁) (dw12₂ {Γ} {A} {s} (tt , (c₀ , (c₁ , (c₂ , tt)))) rc₂)
        Q02 = λ {c₀ d₁} (rc₀ : c₀ ≅ᶠ d₁) c₁ {c₂ d₃} (rc₂ : c₂ ≅ᶠ d₃) →
                E02.t1 (t02 TA) (rs Γ s e02) (el Γ s e02) _ _ γ₁₃ d₁ d₃ (ρ02₁ {Γ} {s} (r₁ RΓ)) (ρ02₂ {Γ} {s} (r₃ RΓ)) (r₁₃ RΓ)
                       (dw02₁ {Γ} {A} {s} (tt , (c₀ , (c₁ , (c₂ , tt)))) rc₀) (dw02₂ {Γ} {A} {s} (tt , (c₀ , (c₁ , (c₂ , tt)))) rc₂)
        QT = λ {c₀ d₁} (rc₀ : c₀ ≅ᶠ d₁) {c₁ d₂} (rc₁ : c₁ ≅ᶠ d₂) {c₂ d₃} (rc₂ : c₂ ≅ᶠ d₃)
               {c01 d₁₂} (rc01 : c01 ≅ᶠ d₁₂) {c12 d₂₃} (rc12 : c12 ≅ᶠ d₂₃) {c02 d₁₃} (rc02 : c02 ≅ᶠ d₁₃) →
               t2 TA s x ((tt , (c₀ , (c₁ , (c₂ , tt)))) , ((c01 , (c02 , tt)) , ((c12 , tt) , (tt , tt)))) γᵀ RΓ ex
                  (vr rc₀ rc₁ rc₂ rc01 rc12 rc02)
        -- the codomain relations of the seven binders (the tails of pi2)
        K6 = λ {c₀ d₁} (rc₀ : c₀ ≅ᶠ d₁) {c₁ d₂} (rc₁ : c₁ ≅ᶠ d₂) {c₂ d₃} (rc₂ : c₂ ≅ᶠ d₃)
               {c01 d₁₂} (rc01 : c01 ≅ᶠ d₁₂) {c12 d₂₃} (rc12 : c12 ≅ᶠ d₂₃) {c02 d₁₃} (rc02 : c02 ≅ᶠ d₁₃) c d (rc : c ≅ᶠ d) →
               Cd ((tt , (c₀ , (c₁ , (c₂ , tt)))) , ((c01 , (c02 , tt)) , ((c12 , tt) , (tt , tt)))) c d
                  (vr rc₀ rc₁ rc₂ rc01 rc12 rc02) rc
        K5 = λ {c₀ d₁} (rc₀ : c₀ ≅ᶠ d₁) {c₁ d₂} (rc₁ : c₁ ≅ᶠ d₂) {c₂ d₃} (rc₂ : c₂ ≅ᶠ d₃)
               {c01 d₁₂} (rc01 : c01 ≅ᶠ d₁₂) {c12 d₂₃} (rc12 : c12 ≅ᶠ d₂₃) c02 d₁₃ (rc02 : c02 ≅ᶠ d₁₃) →
               ΠC (QT rc₀ rc₁ rc₂ rc01 rc12 rc02) (K6 rc₀ rc₁ rc₂ rc01 rc12 rc02)
        K4 = λ {c₀ d₁} (rc₀ : c₀ ≅ᶠ d₁) {c₁ d₂} (rc₁ : c₁ ≅ᶠ d₂) {c₂ d₃} (rc₂ : c₂ ≅ᶠ d₃)
               {c01 d₁₂} (rc01 : c01 ≅ᶠ d₁₂) c12 d₂₃ (rc12 : c12 ≅ᶠ d₂₃) →
               ΠC (Q02 rc₀ c₁ rc₂) (K5 rc₀ rc₁ rc₂ rc01 rc12)
        K3 = λ {c₀ d₁} (rc₀ : c₀ ≅ᶠ d₁) {c₁ d₂} (rc₁ : c₁ ≅ᶠ d₂) {c₂ d₃} (rc₂ : c₂ ≅ᶠ d₃) c01 d₁₂ (rc01 : c01 ≅ᶠ d₁₂) →
               ΠC (Q12 c₀ rc₁ rc₂) (K4 rc₀ rc₁ rc₂ rc01)
        K2 = λ {c₀ d₁} (rc₀ : c₀ ≅ᶠ d₁) {c₁ d₂} (rc₁ : c₁ ≅ᶠ d₂) c₂ d₃ (rc₂ : c₂ ≅ᶠ d₃) →
               ΠC (Q01 rc₀ rc₁ c₂) (K3 rc₀ rc₁ rc₂)
        K1 = λ {c₀ d₁} (rc₀ : c₀ ≅ᶠ d₁) c₁ d₂ (rc₁ : c₁ ≅ᶠ d₂) →
               ΠC (E12.t0₂ (t12 TA) (vl Γ s v2) γ₃ (r₃ RΓ)) (K2 rc₀ rc₁)
        K0 = λ c₀ d₁ (rc₀ : c₀ ≅ᶠ d₁) →
               ΠC (E01.t0₂ (t01 TA) (vl Γ s v1) γ₂ (r₂ RΓ)) (K1 rc₀)
        w₀ = u₁ VA ; w₁ = u₂ VA ; w₂ = u₃ VA ; w01 = u₁₂ VA ; w12 = u₂₃ VA ; w02 = u₁₃ VA
    in ≅tr (≅sym (coe≅ _ _))
         (≅app (QT w₀ w₁ w₂ w01 w12 w02) (K6 w₀ w₁ w₂ w01 w12 w02)
          (≅app (Q02 w₀ (vv1 {A = A} q) w₂) (K5 w₀ w₁ w₂ w01 w12)
           (≅app (Q12 (vv0 {A = A} q) w₁ w₂) (K4 w₀ w₁ w₂ w01)
            (≅app (Q01 w₀ w₁ (vv2 {A = A} q)) (K3 w₀ w₁ w₂)
             (≅app (E12.t0₂ (t12 TA) (vl Γ s v2) γ₃ (r₃ RΓ)) (K2 w₀ w₁)
              (≅app (E01.t0₂ (t01 TA) (vl Γ s v1) γ₂ (r₂ RΓ)) (K1 w₀)
               (≅app (E01.t0₁ (t01 TA) (vl Γ s v0) γ₁ (r₁ RΓ)) K0 (m2 Ft s x γᵀ RΓ ex) w₀)
               w₁)
              w₂)
             w01)
            w12)
           w02)
          ea)

  ----------------------------------------------------------------------
  -- unlam.

  flunlam : {Γ : Cx} {A : TyS Γ} {B : TyS (Γ ▷ˢ A)} {t : TmS Γ (Πˢ A B)} → FLC Γ → FLT A → FLT B → FLTm t
          → FLTm (unlamˢ {Γ} {A} {B} t)
  flunlam {Γ} {A} {B} {t} C TA TB Ft = record
    { m01 = U01.flunlam (c01 C) (t01 TA) (t01 TB) (m01 Ft)
    ; m12 = U12.flunlam (c12 C) (t12 TA) (t12 TB) (m12 Ft)
    ; m02 = U02.flunlam (c02 C) (t02 TA) (t02 TB) (m02 Ft)
    ; m2  = λ { (s , q) (x , a) {γ₁ , b₁} {γ₂ , b₂} {γ₃ , b₃} {γ₁₂ , b₁₂} {γ₂₃ , b₂₃} {γ₁₃ , b₁₃} (γᵀ , bᵀ) R rxa →
                unlam2 {Γ} {A} {B} {t} C TA TB Ft s q x a γᵀ bᵀ R rxa } }
