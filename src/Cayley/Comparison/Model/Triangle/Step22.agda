{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- At the triangle, J means the same in the model as in the ternary relation.
--
-- The model's label is J on coerced arguments; the congruence of Step20
-- applies to the relations of Step21.  FL₁ and FL₂ are the agreement at an
-- edge and at the triangle (Triangle.Statement).
--
--   edges      FL₁'s J clause at each edge (Triangle.Step11.flJc), by
--              judgmental projection;
--   Top.jc     at a closure ((sΓ , q) , r) of (Γ ▷ A) ▷ IdV A a, the
--              model's label is Model.JTriangles's opaque Jlab2
--              judgmentally, hence a coercion of JTpre (Jlab2-c);
--   Top.top′   JTpre is related to NatTri's JcT, unfolded, by JTC
--              (Triangle.Step20) at Triangle.Step21's inputs;
--   flJ        FL₂ of Jˢ, from FL₂ of Γ, A, a, IdV A a, C and d.
--
-- FL₂ of IdV A a is a hypothesis (Triangle.Step16 proves it).
------------------------------------------------------------------------

module Cayley.Comparison.Model.Triangle.Step22 where

open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
open import Agda.Builtin.Unit
open import Cayley.Comparison.Model.Nerve.Base using (module NvIx)
open NvIx
open import Cayley.Comparison.Model.Nerve.Coercions using (TlmTy)
open import Cayley.Comparison.Model.Reindexing using (CoeOf)
open import Cayley.Comparison.Naturality.Triangles.Generic using (Tri ; rxT)
open import Cayley.Comparison.Naturality.Triangles.J using (JcT)
open import Cayley.Correctness.Syntax.RelationalModel using () renaming (rx to rxR)
import Cayley.Correctness.Syntax.Base as Sy
open import Cayley.Comparison.Model.Triangle.Generic
open import Cayley.Comparison.Model.Triangle.Statement
open import Cayley.Comparison.Model.Triangle.Step19
open import Cayley.Comparison.Model.Triangle.Step20
open import Cayley.Comparison.Model.Triangle.Step21
import Cayley.Comparison.Model.Triangle.Step11 as EJ

module FL2J {Ob₁ Ob₂ Ob₃ : Set} (ι₁ : Ob₁ → Ob₂) (ι₂ : Ob₂ → Ob₃)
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
  open FL2JS ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm using (Jˢ)
  open FL2JTr ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm using (module Tr)
  module J01 = EJ.FLJ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm e01
  module J12 = EJ.FLJ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm e12
  module J02 = EJ.FLJ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm e02

  -- The triangle.
  module Top {Γ : Cx} {A : TyS Γ} {a : TmS Γ A} {C : TyS ((Γ ▷ˢ A) ▷ˢ IdVˢ A a)} {D : TyS Γ}
            {e : M._≈ᴹ_ {cM Γ} (tM D) (tM (C [ reflVˢ a ]ˢ))}
            {e₁ : t₁ D Sy.≡ᶠ t₁ (C [ reflVˢ a ]ˢ)} {e₂ : t₂ D Sy.≡ᶠ t₂ (C [ reflVˢ a ]ˢ)} {e₃ : t₃ D Sy.≡ᶠ t₃ (C [ reflVˢ a ]ˢ)}
            {e₁₂ : t₁₂ D Sy.≡ᶠ rxR e₁ e₂ (t₁₂ (C [ reflVˢ a ]ˢ))} {e₂₃ : t₂₃ D Sy.≡ᶠ rxR e₂ e₃ (t₂₃ (C [ reflVˢ a ]ˢ))}
            {e₁₃ : t₁₃ D Sy.≡ᶠ rxR e₁ e₃ (t₁₃ (C [ reflVˢ a ]ˢ))}
            {eᵀ : tT D Sy.≡ᶠ rxT e₁ e₂ e₃ e₁₂ e₂₃ e₁₃ (tT (C [ reflVˢ a ]ˢ))} {d : TmS Γ D}
            (CΓ : FLC Γ) (TA : FLT A) (Fa : FLTm a) (TIV : FLT (IdVˢ A a)) (TC : FLT C) (Fd : FLTm d)
            (sΓ : C2s Γ) (q : D2 A sΓ) (r : D2 (IdVˢ A a) (sΓ , q))
            (γ : C2x Γ sΓ) (y : T2 A sΓ γ q) (p : T2 (IdVˢ A a) (sΓ , q) (γ , y) r)
            {γ₁ : c₁ ((Γ ▷ˢ A) ▷ˢ IdVˢ A a)} {γ₂ : c₂ ((Γ ▷ˢ A) ▷ˢ IdVˢ A a)} {γ₃ : c₃ ((Γ ▷ˢ A) ▷ˢ IdVˢ A a)}
            {γ₁₂ : c₁₂ ((Γ ▷ˢ A) ▷ˢ IdVˢ A a) γ₁ γ₂} {γ₂₃ : c₂₃ ((Γ ▷ˢ A) ▷ˢ IdVˢ A a) γ₂ γ₃}
            {γ₁₃ : c₁₃ ((Γ ▷ˢ A) ▷ˢ IdVˢ A a) γ₁ γ₃} (γᵀ : cT ((Γ ▷ˢ A) ▷ˢ IdVˢ A a) γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃)
            (R : CR ((Γ ▷ˢ A) ▷ˢ IdVˢ A a) ((sΓ , q) , r) γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃)
            (rxx : _≅ᶠ_ {C2x ((Γ ▷ˢ A) ▷ˢ IdVˢ A a) ((sΓ , q) , r)} ((γ , y) , p) γᵀ) where

    open Tr {Γ} {A} {a} {C} {D} {e} {e₁} {e₂} {e₃} {e₁₂} {e₂₃} {e₁₃} {eᵀ} {d} CΓ TA Fa TIV TC Fd sΓ q r γ y p
            {γ₁} {γ₂} {γ₃} {γ₁₂} {γ₂₃} {γ₁₃} γᵀ R rxx

    -- The model's label is Jlab2 judgmentally.
    jc : CoeOf (Tm2 J ((sΓ , q) , r) ((γ , y) , p)) B.JTpre
    jc = B.Jlab2-c

    opaque
      unfolding JcT
      top′ : B.JTpre ≅ᶠ mT J γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃ γᵀ
      top′ = JTC iP₁ iP₂ iP₃ iQ₁₂ iQ₂₃ iQ₁₃ iQᵀ ia₁ ia₂ ia₃ ia₁₂ ia₂₃ ia₁₃ iaᵀ iC₁ iC₂ iC₃ iC₁₂ iC₂₃ iC₁₃ iCᵀ
                 id₁ id₂ id₃ id₁₂ id₂₃ id₁₃ idᵀ iz₁ iz₂ iz₃ iz₁₂ iz₂₃ iz₁₃ izᵀ ir₁ ir₂ ir₃ ir₁₂ ir₂₃ ir₁₃ irᵀ

    top : Tm2 J ((sΓ , q) , r) ((γ , y) , p) ≅ᶠ mT J γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃ γᵀ
    top = ≅tr (≅sym (co≅ jc)) top′

  -- FL₂ of the J-term.
  flJ : {Γ : Cx} {A : TyS Γ} {a : TmS Γ A} {C : TyS ((Γ ▷ˢ A) ▷ˢ IdVˢ A a)} {D : TyS Γ}
        {e : M._≈ᴹ_ {cM Γ} (tM D) (tM (C [ reflVˢ a ]ˢ))}
        {e₁ : t₁ D Sy.≡ᶠ t₁ (C [ reflVˢ a ]ˢ)} {e₂ : t₂ D Sy.≡ᶠ t₂ (C [ reflVˢ a ]ˢ)} {e₃ : t₃ D Sy.≡ᶠ t₃ (C [ reflVˢ a ]ˢ)}
        {e₁₂ : t₁₂ D Sy.≡ᶠ rxR e₁ e₂ (t₁₂ (C [ reflVˢ a ]ˢ))} {e₂₃ : t₂₃ D Sy.≡ᶠ rxR e₂ e₃ (t₂₃ (C [ reflVˢ a ]ˢ))}
        {e₁₃ : t₁₃ D Sy.≡ᶠ rxR e₁ e₃ (t₁₃ (C [ reflVˢ a ]ˢ))}
        {eᵀ : tT D Sy.≡ᶠ rxT e₁ e₂ e₃ e₁₂ e₂₃ e₁₃ (tT (C [ reflVˢ a ]ˢ))} {d : TmS Γ D}
      → FLC Γ → FLT A → FLTm a → FLT (IdVˢ A a) → FLT C → FLTm d
      → FLTm (Jˢ a C e e₁ e₂ e₃ e₁₂ e₂₃ e₁₃ eᵀ d)
  flJ {Γ} {A} {a} {C} {D} {e} {e₁} {e₂} {e₃} {e₁₂} {e₂₃} {e₁₃} {eᵀ} {d} CΓ TA Fa TIV TC Fd = record
    { m01 = J01.flJc {π01 Γ} {πT01 A} {πm01 a} {πT01 C} {πT01 D} {e} {e₁} {e₂} {e₁₂} {πm01 d} (c01 CΓ) (t01 TA) (m01 Fa) (t01 TC) (m01 Fd)
    ; m12 = J12.flJc {π12 Γ} {πT12 A} {πm12 a} {πT12 C} {πT12 D} {e} {e₂} {e₃} {e₂₃} {πm12 d} (c12 CΓ) (t12 TA) (m12 Fa) (t12 TC) (m12 Fd)
    ; m02 = J02.flJc {π02 Γ} {πT02 A} {πm02 a} {πT02 C} {πT02 D} {e} {e₁} {e₃} {e₁₃} {πm02 d} (c02 CΓ) (t02 TA) (m02 Fa) (t02 TC) (m02 Fd)
    ; m2  = λ { ((sΓ , q) , r) ((γ , y) , p) γᵀ R rxx →
              Top.top {Γ} {A} {a} {C} {D} {e} {e₁} {e₂} {e₃} {e₁₂} {e₂₃} {e₁₃} {eᵀ} {d} CΓ TA Fa TIV TC Fd sΓ q r γ y p γᵀ R rxx } }
