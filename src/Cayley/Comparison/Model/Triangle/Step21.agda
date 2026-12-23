{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- At a triangle, each argument of the model's J is related to the matching
-- argument of the ternary relation's J.
--
-- FL₁ and FL₂ are the agreement at an edge and at the triangle
-- (Triangle.Statement).
--
-- Model.JTriangles's At module at the model's data (Jlab 2's arguments), B
-- at the base b₀ 2; the closure split twice (Split: IdV off Γ ▷ A, then A
-- off Γ) and the label split by c2 and t2 of A and IdV.  Each input of JTC
-- is a named definition whose type states it on the nose, the model side in
-- At's terms (JTpre's components) and the semantic side in the terms of
-- NatTri's JcT unfolded at the semantic labels:
--
--   iP, iQ, iQᵀ, ia      vertex types, edge and triangle relations, and
--                        a's values: FL₁'s edge parts of A and a (edge
--                        vertex values are trG-coercions, trG≅) and t2/m2;
--   iC, iCe, iCᵀ         the motives: FL₁ of C at the vertex labels and at
--                        the edge closures of the restricted Γ-closure;
--                        t2 of C at the closure built from JT's variables,
--                        its labels related by crPair (Triangle.Step18);
--   id, ide, idᵀ         the bases: FL₁/FL₂ of d through the coercions of
--                        b₀ and of the model's coe (dᵀ-c for the triangle);
--   iz, ir               the endpoints and paths: the closure's split and
--                        FL₂ of IdV (TIV, a hypothesis).
------------------------------------------------------------------------

module Cayley.Comparison.Model.Triangle.Step21 where

open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
open import Agda.Builtin.Unit
open import Cayley.Comparison.DependentSide.Tower using (zero ; suc ; _≡ᶠ_ ; symᶠ ; coeᶠ ; Thᵉ)
open import Cayley.Comparison.Model.OuterSigma using (fstᵉ ; sndᵉ)
open import Cayley.Comparison.Model.Nerve.Base using (module NvIx)
open NvIx
open import Cayley.Comparison.Model.Nerve.Coercions using (TlmTy)
open import Cayley.Comparison.Model.Reindexing using (CoeOf)
open import Cayley.Comparison.Naturality.Triangles.Generic using (Tri ; PO3 ; rxT ; hapT)
open import Cayley.Correctness.Syntax.RelationalModel using (hap5 ; PathOver2) renaming (rx to rxR)
import Cayley.Correctness.Syntax.Base as Sy
open import Cayley.Comparison.Model.JTriangles using (module T2 ; PF2s-unf)
open import Cayley.Comparison.Model.IdentityLayers using (ap3ᶠ)
open import Cayley.Comparison.Model.JUpToEquality using (coe-sym)
open import Cayley.Comparison.Model.J using (b₀)
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; _⊙ᵉ_)
open import Cayley.Comparison.Model.Contexts using (CTw ; DTw ; CS ; module LvlR)
open import Cayley.Comparison.Model.Terms using (ext ; DSec)
open import Cayley.Comparison.Model.Reindexing using (rx ; c-co ; c-∘)
open import Cayley.Comparison.Model.BasedPaths using (P)
open import Cayley.Comparison.Model.Reflexivity using (reflV)
open import Cayley.Comparison.Model.Conversions.Step04 using (coeTc)
open import Cayley.Comparison.Model.Triangle.Generic
open import Cayley.Comparison.Model.Triangle.Step12 using (Rel≅ ; Tri≅)
open import Cayley.Comparison.Model.Triangle.Model using (v0 ; v1 ; v2 ; σ₂)
open import Cayley.Comparison.Model.Triangle.Statement
open import Cayley.Comparison.Model.Triangle.Step19
open import Cayley.Comparison.Model.Triangle.Step18

-- The base b₀ (suc k) is a coercion of d''s label (generic in k).
b₀c : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw (suc (suc k)) d) (A : DTw (suc (suc k)) Γ) (a : DSec (suc (suc k)) Γ A)
      (C : DTw (suc (suc k)) (ext (suc (suc k)) (ext (suc (suc k)) Γ A) (P (suc (suc k)) Γ A a)))
      (d' : DSec (suc (suc k)) Γ (rx (suc (suc k)) (reflV (suc (suc k)) Γ A a) C)) (σ : Thᵉ (suc (suc k)) (suc d))
      (s : CS (suc k) (fstᵉ Γ) σ) (γ : LvlR.CL (sndᵉ Γ) σ s)
    → CoeOf (b₀ (suc k) Γ A a C d' σ s γ) (sndᵉ d' σ s γ)
b₀c k Γ A a C d' σ s γ = c-co _ _

module FL2JTr {Ob₁ Ob₂ Ob₃ : Set} (ι₁ : Ob₁ → Ob₂) (ι₂ : Ob₂ → Ob₃)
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
  open FL2JPr ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm using (crPair)

  module Tr {Γ : Cx} {A : TyS Γ} {a : TmS Γ A} {C : TyS ((Γ ▷ˢ A) ▷ˢ IdVˢ A a)} {D : TyS Γ}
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

    J = Jˢ a C e e₁ e₂ e₃ e₁₂ e₂₃ e₁₃ eᵀ d
    dᴹ = M.coeᴹ {cM Γ} {tM D} {tM (C [ reflVˢ a ]ˢ)} e (mM d)
    b0 = b₀ zero (fstᵉ (fstᵉ (cM Γ))) (fstᵉ (fstᵉ (tM A))) (fstᵉ (fstᵉ (mM a))) (fstᵉ (fstᵉ (tM C))) (fstᵉ (fstᵉ dᴹ))
    b1 = b₀ (suc zero) (fstᵉ (cM Γ)) (fstᵉ (tM A)) (fstᵉ (mM a)) (fstᵉ (tM C)) (fstᵉ dᴹ)
    module At = T2.L1.At (cM Γ) (tM A) (mM a) (tM C) b0 b1 σ₂ ((sΓ , q) , r) ((γ , y) , p)
    bb = b₀ ₑ2 (cM Γ) (tM A) (mM a) (tM C) dᴹ σ₂ sΓ γ
    module B = At.B bb

    -- The closure's split.
    CΓA = fl▷ CΓ TA
    module SV = Split {Γ ▷ˢ A} {IdVˢ A a} CΓA TIV {sΓ , q} {r} R
    module SA = Split {Γ} {A} CΓ TA {sΓ} {q} SV.RΓ
    RΓ = SA.RΓ
    P2v = c2 CΓA (sΓ , q) SV.RΓ
    Q2v = λ x' γᵀ' r' → t2 TIV (sΓ , q) x' r γᵀ' SV.RΓ r' SV.VA
    exA = ≅fst P2v Q2v rxx
    ep = ≅snd P2v Q2v rxx
    P2a = c2 CΓ sΓ RΓ
    Q2a = λ x' γᵀ' r' → t2 TA sΓ x' q γᵀ' RΓ r' SA.VA
    ex = ≅fst P2a Q2a exA
    ey = ≅snd P2a Q2a exA

    -- Vertex types, edge and triangle relations, a's values.
    iP₁ : At.Vv v0 ≡ᶠ t₁ A (fst (fst γ₁))
    iP₁ = E01.t0₁ (t01 TA) (vl Γ sΓ v0) (fst (fst γ₁)) (r₁ RΓ)
    iP₂ : At.Vv v1 ≡ᶠ t₂ A (fst (fst γ₂))
    iP₂ = E01.t0₂ (t01 TA) (vl Γ sΓ v1) (fst (fst γ₂)) (r₂ RΓ)
    iP₃ : At.Vv v2 ≡ᶠ t₃ A (fst (fst γ₃))
    iP₃ = E12.t0₂ (t12 TA) (vl Γ sΓ v2) (fst (fst γ₃)) (r₃ RΓ)
    iQ₁₂ : Rel≅ At.E01.Rt (t₁₂ A (fst (fst γ₁)) (fst (fst γ₂)) (fst (fst γ₁₂)))
    iQ₁₂ z₀ z₀' z₁ z₁' ra rb = E01.t1 (t01 TA) (rs Γ sΓ e01) (el Γ sΓ e01) _ _ (fst (fst γ₁₂)) z₀' z₁'
                                    (ρ01₁ {Γ} {sΓ} (r₁ RΓ)) (ρ01₂ {Γ} {sΓ} (r₂ RΓ)) (r₁₂ RΓ) (trG≅ ra) (trG≅ rb)
    iQ₂₃ : Rel≅ At.E12.Rt (t₂₃ A (fst (fst γ₂)) (fst (fst γ₃)) (fst (fst γ₂₃)))
    iQ₂₃ z₀ z₀' z₁ z₁' ra rb = E12.t1 (t12 TA) (rs Γ sΓ e12) (el Γ sΓ e12) _ _ (fst (fst γ₂₃)) z₀' z₁'
                                    (ρ12₁ {Γ} {sΓ} (r₂ RΓ)) (ρ12₂ {Γ} {sΓ} (r₃ RΓ)) (r₂₃ RΓ) (trG≅ ra) (trG≅ rb)
    iQ₁₃ : Rel≅ At.E02.Rt (t₁₃ A (fst (fst γ₁)) (fst (fst γ₃)) (fst (fst γ₁₃)))
    iQ₁₃ z₀ z₀' z₁ z₁' ra rb = E02.t1 (t02 TA) (rs Γ sΓ e02) (el Γ sΓ e02) _ _ (fst (fst γ₁₃)) z₀' z₁'
                                    (ρ02₁ {Γ} {sΓ} (r₁ RΓ)) (ρ02₂ {Γ} {sΓ} (r₃ RΓ)) (r₁₃ RΓ) (trG≅ ra) (trG≅ rb)
    iQᵀ : Tri≅ At.Aᵀ (tT A (fst (fst γ₁)) (fst (fst γ₂)) (fst (fst γ₃)) (fst (fst γ₁₂)) (fst (fst γ₂₃)) (fst (fst γ₁₃)) (fst (fst γᵀ)))
    iQᵀ z₀ z₀' z₁ z₁' z₂ z₂' z₀₁ z₀₁' z₁₂ z₁₂' z₀₂ z₀₂' ra rb rc rab rbc rac =
      t2 TA sΓ γ ((tt , (z₀ , (z₁ , (z₂ , tt)))) , ((z₀₁ , (z₀₂ , tt)) , ((z₁₂ , tt) , (tt , tt))))
         (fst (fst γᵀ)) RΓ ex (vr ra rb rc rab rbc rac)
    ia₁ : At.ya₀ ≅ᶠ m₁ a (fst (fst γ₁))
    ia₁ = E01.m0₁ (m01 Fa) (vl Γ sΓ v0) (fst (fst γ₁)) (r₁ RΓ)
    ia₂ : At.ya₁ ≅ᶠ m₂ a (fst (fst γ₂))
    ia₂ = E01.m0₂ (m01 Fa) (vl Γ sΓ v1) (fst (fst γ₂)) (r₂ RΓ)
    ia₃ : At.ya₂ ≅ᶠ m₃ a (fst (fst γ₃))
    ia₃ = E12.m0₂ (m12 Fa) (vl Γ sΓ v2) (fst (fst γ₃)) (r₃ RΓ)
    ia₁₂ : At.E01.at ≅ᶠ m₁₂ a (fst (fst γ₁)) (fst (fst γ₂)) (fst (fst γ₁₂))
    ia₁₂ = ≅tr (≅sym (coe≅ _ _)) (E01.m1 (m01 Fa) (rs Γ sΓ e01) (el Γ sΓ e01) (fst (fst γ₁₂))
                                         (ρ01₁ {Γ} {sΓ} (r₁ RΓ)) (ρ01₂ {Γ} {sΓ} (r₂ RΓ)) (r₁₂ RΓ))
    ia₂₃ : At.E12.at ≅ᶠ m₂₃ a (fst (fst γ₂)) (fst (fst γ₃)) (fst (fst γ₂₃))
    ia₂₃ = ≅tr (≅sym (coe≅ _ _)) (E12.m1 (m12 Fa) (rs Γ sΓ e12) (el Γ sΓ e12) (fst (fst γ₂₃))
                                         (ρ12₁ {Γ} {sΓ} (r₂ RΓ)) (ρ12₂ {Γ} {sΓ} (r₃ RΓ)) (r₂₃ RΓ))
    ia₁₃ : At.E02.at ≅ᶠ m₁₃ a (fst (fst γ₁)) (fst (fst γ₃)) (fst (fst γ₁₃))
    ia₁₃ = ≅tr (≅sym (coe≅ _ _)) (E02.m1 (m02 Fa) (rs Γ sΓ e02) (el Γ sΓ e02) (fst (fst γ₁₃))
                                         (ρ02₁ {Γ} {sΓ} (r₁ RΓ)) (ρ02₂ {Γ} {sΓ} (r₃ RΓ)) (r₁₃ RΓ))
    iaᵀ : At.aT ≅ᶠ mT a (fst (fst γ₁)) (fst (fst γ₂)) (fst (fst γ₃)) (fst (fst γ₁₂)) (fst (fst γ₂₃)) (fst (fst γ₁₃)) (fst (fst γᵀ))
    iaᵀ = m2 Fa sΓ γ (fst (fst γᵀ)) RΓ ex

    -- Vertex motives.
    iC₁ : (z : At.Vv v0) (z' : t₁ A (fst (fst γ₁))) → z ≅ᶠ z' → (w : At.ya₀ ≡ z) (w' : m₁ a (fst (fst γ₁)) ≡ z') → w ≅ᶠ w'
         → At.Cv v0 z w ≡ᶠ t₁ C (((fst (fst γ₁)) , z') , w')
    iC₁ z z' ez w w' ew = E01.t0₁ (t01 TC) ((vl Γ sΓ v0 , z) , w) (((fst (fst γ₁)) , z') , w')
                         (≅pair (E01.c0₁ (c01 CΓA)) (E01.t0₁ (t01 TIV)) (≅pair (E01.c0₁ (c01 CΓ)) (E01.t0₁ (t01 TA)) (r₁ RΓ) ez) ew)
    iC₂ : (z : At.Vv v1) (z' : t₂ A (fst (fst γ₂))) → z ≅ᶠ z' → (w : At.ya₁ ≡ z) (w' : m₂ a (fst (fst γ₂)) ≡ z') → w ≅ᶠ w'
         → At.Cv v1 z w ≡ᶠ t₂ C (((fst (fst γ₂)) , z') , w')
    iC₂ z z' ez w w' ew = E01.t0₂ (t01 TC) ((vl Γ sΓ v1 , z) , w) (((fst (fst γ₂)) , z') , w')
                         (≅pair (E01.c0₂ (c01 CΓA)) (E01.t0₂ (t01 TIV)) (≅pair (E01.c0₂ (c01 CΓ)) (E01.t0₂ (t01 TA)) (r₂ RΓ) ez) ew)
    iC₃ : (z : At.Vv v2) (z' : t₃ A (fst (fst γ₃))) → z ≅ᶠ z' → (w : At.ya₂ ≡ z) (w' : m₃ a (fst (fst γ₃)) ≡ z') → w ≅ᶠ w'
         → At.Cv v2 z w ≡ᶠ t₃ C (((fst (fst γ₃)) , z') , w')
    iC₃ z z' ez w w' ew = E12.t0₂ (t12 TC) ((vl Γ sΓ v2 , z) , w) (((fst (fst γ₃)) , z') , w')
                         (≅pair (E12.c0₂ (c12 CΓA)) (E12.t0₂ (t12 TIV)) (≅pair (E12.c0₂ (c12 CΓ)) (E12.t0₂ (t12 TA)) (r₃ RΓ) ez) ew)

    -- Edge motives.
    iC₁₂ : (z₀ : At.Vv v0) (z₀' : t₁ A (fst (fst γ₁))) → z₀ ≅ᶠ z₀' → (z₁ : At.Vv v1) (z₁' : t₂ A (fst (fst γ₂))) → z₁ ≅ᶠ z₁'
          → (zᵣ : At.E01.Rt z₀ z₁) (zᵣ' : t₁₂ A (fst (fst γ₁)) (fst (fst γ₂)) (fst (fst γ₁₂)) z₀' z₁') → zᵣ ≅ᶠ zᵣ'
          → (w₀ : At.ya₀ ≡ z₀) (w₀' : m₁ a (fst (fst γ₁)) ≡ z₀') → w₀ ≅ᶠ w₀' → (w₁ : At.ya₁ ≡ z₁) (w₁' : m₂ a (fst (fst γ₂)) ≡ z₁') → w₁ ≅ᶠ w₁'
          → (wᵣ : PathOver2 At.E01.Rt w₀ w₁ At.E01.at zᵣ) (wᵣ' : PathOver2 (t₁₂ A (fst (fst γ₁)) (fst (fst γ₂)) (fst (fst γ₁₂))) w₀' w₁' (m₁₂ a (fst (fst γ₁)) (fst (fst γ₂)) (fst (fst γ₁₂))) zᵣ') → wᵣ ≅ᶠ wᵣ'
          → (c₀ : At.Cv v0 z₀ w₀) (c₀' : t₁ C (((fst (fst γ₁)) , z₀') , w₀')) → c₀ ≅ᶠ c₀'
          → (c₁ : At.Cv v1 z₁ w₁) (c₁' : t₂ C (((fst (fst γ₂)) , z₁') , w₁')) → c₁ ≅ᶠ c₁'
          → At.E01.Ct z₀ z₁ zᵣ w₀ w₁ wᵣ c₀ c₁ ≡ᶠ t₁₂ C (((fst (fst γ₁)) , z₀') , w₀') (((fst (fst γ₂)) , z₁') , w₁') (((fst (fst γ₁₂)) , zᵣ') , wᵣ') c₀' c₁'
    iC₁₂ z₀ z₀' ez₀ z₁ z₁' ez₁ zᵣ zᵣ' ezᵣ w₀ w₀' ew₀ w₁ w₁' ew₁ wᵣ wᵣ' ewᵣ c₀ c₀' ec₀ c₁ c₁' ec₁ =
      E01.t1 (t01 TC) _ _ _ _ (((fst (fst γ₁₂)) , zᵣ') , wᵣ') c₀' c₁'
        (≅pair (E01.c0₁ (c01 CΓA)) (E01.t0₁ (t01 TIV)) l₀ (trG≅ ew₀))
        (≅pair (E01.c0₂ (c01 CΓA)) (E01.t0₂ (t01 TIV)) l₁ (trG≅ ew₁))
        (≅pair (E01.c1 (c01 CΓA) _ ((fst (fst γ₁)) , z₀') ((fst (fst γ₂)) , z₁') l₀ l₁)
               (λ x' γ' r' → E01.t1 (t01 TIV) _ x' _ _ γ' w₀' w₁' l₀ l₁ r' (trG≅ ew₀) (trG≅ ew₁))
               (≅pair (E01.c1 (c01 CΓ) (rs Γ sΓ e01) (fst (fst γ₁)) (fst (fst γ₂)) (ρ01₁ {Γ} {sΓ} (r₁ RΓ)) (ρ01₂ {Γ} {sΓ} (r₂ RΓ)))
                      (λ x' γ' r' → E01.t1 (t01 TA) (rs Γ sΓ e01) x' _ _ γ' z₀' z₁'
                                       (ρ01₁ {Γ} {sΓ} (r₁ RΓ)) (ρ01₂ {Γ} {sΓ} (r₂ RΓ)) r' (trG≅ ez₀) (trG≅ ez₁))
                      (r₁₂ RΓ) ezᵣ)
               (≅tr (≅sym (coe≅ _ _)) ewᵣ))
        (trG≅ ec₀) (trG≅ ec₁)
      where
        l₀ = ≅pair (E01.c0₁ (c01 CΓ)) (E01.t0₁ (t01 TA)) (ρ01₁ {Γ} {sΓ} (r₁ RΓ)) (trG≅ ez₀)
        l₁ = ≅pair (E01.c0₂ (c01 CΓ)) (E01.t0₂ (t01 TA)) (ρ01₂ {Γ} {sΓ} (r₂ RΓ)) (trG≅ ez₁)
    iC₂₃ : (z₀ : At.Vv v1) (z₀' : t₂ A (fst (fst γ₂))) → z₀ ≅ᶠ z₀' → (z₁ : At.Vv v2) (z₁' : t₃ A (fst (fst γ₃))) → z₁ ≅ᶠ z₁'
          → (zᵣ : At.E12.Rt z₀ z₁) (zᵣ' : t₂₃ A (fst (fst γ₂)) (fst (fst γ₃)) (fst (fst γ₂₃)) z₀' z₁') → zᵣ ≅ᶠ zᵣ'
          → (w₀ : At.ya₁ ≡ z₀) (w₀' : m₂ a (fst (fst γ₂)) ≡ z₀') → w₀ ≅ᶠ w₀' → (w₁ : At.ya₂ ≡ z₁) (w₁' : m₃ a (fst (fst γ₃)) ≡ z₁') → w₁ ≅ᶠ w₁'
          → (wᵣ : PathOver2 At.E12.Rt w₀ w₁ At.E12.at zᵣ) (wᵣ' : PathOver2 (t₂₃ A (fst (fst γ₂)) (fst (fst γ₃)) (fst (fst γ₂₃))) w₀' w₁' (m₂₃ a (fst (fst γ₂)) (fst (fst γ₃)) (fst (fst γ₂₃))) zᵣ') → wᵣ ≅ᶠ wᵣ'
          → (c₀ : At.Cv v1 z₀ w₀) (c₀' : t₂ C (((fst (fst γ₂)) , z₀') , w₀')) → c₀ ≅ᶠ c₀'
          → (c₁ : At.Cv v2 z₁ w₁) (c₁' : t₃ C (((fst (fst γ₃)) , z₁') , w₁')) → c₁ ≅ᶠ c₁'
          → At.E12.Ct z₀ z₁ zᵣ w₀ w₁ wᵣ c₀ c₁ ≡ᶠ t₂₃ C (((fst (fst γ₂)) , z₀') , w₀') (((fst (fst γ₃)) , z₁') , w₁') (((fst (fst γ₂₃)) , zᵣ') , wᵣ') c₀' c₁'
    iC₂₃ z₀ z₀' ez₀ z₁ z₁' ez₁ zᵣ zᵣ' ezᵣ w₀ w₀' ew₀ w₁ w₁' ew₁ wᵣ wᵣ' ewᵣ c₀ c₀' ec₀ c₁ c₁' ec₁ =
      E12.t1 (t12 TC) _ _ _ _ (((fst (fst γ₂₃)) , zᵣ') , wᵣ') c₀' c₁'
        (≅pair (E12.c0₁ (c12 CΓA)) (E12.t0₁ (t12 TIV)) l₀ (trG≅ ew₀))
        (≅pair (E12.c0₂ (c12 CΓA)) (E12.t0₂ (t12 TIV)) l₁ (trG≅ ew₁))
        (≅pair (E12.c1 (c12 CΓA) _ ((fst (fst γ₂)) , z₀') ((fst (fst γ₃)) , z₁') l₀ l₁)
               (λ x' γ' r' → E12.t1 (t12 TIV) _ x' _ _ γ' w₀' w₁' l₀ l₁ r' (trG≅ ew₀) (trG≅ ew₁))
               (≅pair (E12.c1 (c12 CΓ) (rs Γ sΓ e12) (fst (fst γ₂)) (fst (fst γ₃)) (ρ12₁ {Γ} {sΓ} (r₂ RΓ)) (ρ12₂ {Γ} {sΓ} (r₃ RΓ)))
                      (λ x' γ' r' → E12.t1 (t12 TA) (rs Γ sΓ e12) x' _ _ γ' z₀' z₁'
                                       (ρ12₁ {Γ} {sΓ} (r₂ RΓ)) (ρ12₂ {Γ} {sΓ} (r₃ RΓ)) r' (trG≅ ez₀) (trG≅ ez₁))
                      (r₂₃ RΓ) ezᵣ)
               (≅tr (≅sym (coe≅ _ _)) ewᵣ))
        (trG≅ ec₀) (trG≅ ec₁)
      where
        l₀ = ≅pair (E12.c0₁ (c12 CΓ)) (E12.t0₁ (t12 TA)) (ρ12₁ {Γ} {sΓ} (r₂ RΓ)) (trG≅ ez₀)
        l₁ = ≅pair (E12.c0₂ (c12 CΓ)) (E12.t0₂ (t12 TA)) (ρ12₂ {Γ} {sΓ} (r₃ RΓ)) (trG≅ ez₁)
    iC₁₃ : (z₀ : At.Vv v0) (z₀' : t₁ A (fst (fst γ₁))) → z₀ ≅ᶠ z₀' → (z₁ : At.Vv v2) (z₁' : t₃ A (fst (fst γ₃))) → z₁ ≅ᶠ z₁'
          → (zᵣ : At.E02.Rt z₀ z₁) (zᵣ' : t₁₃ A (fst (fst γ₁)) (fst (fst γ₃)) (fst (fst γ₁₃)) z₀' z₁') → zᵣ ≅ᶠ zᵣ'
          → (w₀ : At.ya₀ ≡ z₀) (w₀' : m₁ a (fst (fst γ₁)) ≡ z₀') → w₀ ≅ᶠ w₀' → (w₁ : At.ya₂ ≡ z₁) (w₁' : m₃ a (fst (fst γ₃)) ≡ z₁') → w₁ ≅ᶠ w₁'
          → (wᵣ : PathOver2 At.E02.Rt w₀ w₁ At.E02.at zᵣ) (wᵣ' : PathOver2 (t₁₃ A (fst (fst γ₁)) (fst (fst γ₃)) (fst (fst γ₁₃))) w₀' w₁' (m₁₃ a (fst (fst γ₁)) (fst (fst γ₃)) (fst (fst γ₁₃))) zᵣ') → wᵣ ≅ᶠ wᵣ'
          → (c₀ : At.Cv v0 z₀ w₀) (c₀' : t₁ C (((fst (fst γ₁)) , z₀') , w₀')) → c₀ ≅ᶠ c₀'
          → (c₁ : At.Cv v2 z₁ w₁) (c₁' : t₃ C (((fst (fst γ₃)) , z₁') , w₁')) → c₁ ≅ᶠ c₁'
          → At.E02.Ct z₀ z₁ zᵣ w₀ w₁ wᵣ c₀ c₁ ≡ᶠ t₁₃ C (((fst (fst γ₁)) , z₀') , w₀') (((fst (fst γ₃)) , z₁') , w₁') (((fst (fst γ₁₃)) , zᵣ') , wᵣ') c₀' c₁'
    iC₁₃ z₀ z₀' ez₀ z₁ z₁' ez₁ zᵣ zᵣ' ezᵣ w₀ w₀' ew₀ w₁ w₁' ew₁ wᵣ wᵣ' ewᵣ c₀ c₀' ec₀ c₁ c₁' ec₁ =
      E02.t1 (t02 TC) _ _ _ _ (((fst (fst γ₁₃)) , zᵣ') , wᵣ') c₀' c₁'
        (≅pair (E02.c0₁ (c02 CΓA)) (E02.t0₁ (t02 TIV)) l₀ (trG≅ ew₀))
        (≅pair (E02.c0₂ (c02 CΓA)) (E02.t0₂ (t02 TIV)) l₁ (trG≅ ew₁))
        (≅pair (E02.c1 (c02 CΓA) _ ((fst (fst γ₁)) , z₀') ((fst (fst γ₃)) , z₁') l₀ l₁)
               (λ x' γ' r' → E02.t1 (t02 TIV) _ x' _ _ γ' w₀' w₁' l₀ l₁ r' (trG≅ ew₀) (trG≅ ew₁))
               (≅pair (E02.c1 (c02 CΓ) (rs Γ sΓ e02) (fst (fst γ₁)) (fst (fst γ₃)) (ρ02₁ {Γ} {sΓ} (r₁ RΓ)) (ρ02₂ {Γ} {sΓ} (r₃ RΓ)))
                      (λ x' γ' r' → E02.t1 (t02 TA) (rs Γ sΓ e02) x' _ _ γ' z₀' z₁'
                                       (ρ02₁ {Γ} {sΓ} (r₁ RΓ)) (ρ02₂ {Γ} {sΓ} (r₃ RΓ)) r' (trG≅ ez₀) (trG≅ ez₁))
                      (r₁₃ RΓ) ezᵣ)
               (≅tr (≅sym (coe≅ _ _)) ewᵣ))
        (trG≅ ec₀) (trG≅ ec₁)
      where
        l₀ = ≅pair (E02.c0₁ (c02 CΓ)) (E02.t0₁ (t02 TA)) (ρ02₁ {Γ} {sΓ} (r₁ RΓ)) (trG≅ ez₀)
        l₁ = ≅pair (E02.c0₂ (c02 CΓ)) (E02.t0₂ (t02 TA)) (ρ02₂ {Γ} {sΓ} (r₃ RΓ)) (trG≅ ez₁)

    -- The triangle motive.
    iCᵀ : (z₀ : At.Vv v0) (z₀' : t₁ A (fst (fst γ₁))) → z₀ ≅ᶠ z₀'
        → (z₁ : At.Vv v1) (z₁' : t₂ A (fst (fst γ₂))) → z₁ ≅ᶠ z₁'
        → (z₂ : At.Vv v2) (z₂' : t₃ A (fst (fst γ₃))) → z₂ ≅ᶠ z₂'
        → (z₀₁ : At.E01.Rt z₀ z₁) (z₀₁' : t₁₂ A (fst (fst γ₁)) (fst (fst γ₂)) (fst (fst γ₁₂)) z₀' z₁') → z₀₁ ≅ᶠ z₀₁'
        → (z₁₂ : At.E12.Rt z₁ z₂) (z₁₂' : t₂₃ A (fst (fst γ₂)) (fst (fst γ₃)) (fst (fst γ₂₃)) z₁' z₂') → z₁₂ ≅ᶠ z₁₂'
        → (z₀₂ : At.E02.Rt z₀ z₂) (z₀₂' : t₁₃ A (fst (fst γ₁)) (fst (fst γ₃)) (fst (fst γ₁₃)) z₀' z₂') → z₀₂ ≅ᶠ z₀₂'
        → (zᵀ : At.Aᵀ z₀ z₁ z₂ z₀₁ z₁₂ z₀₂) (zᵀ' : tT A (fst (fst γ₁)) (fst (fst γ₂)) (fst (fst γ₃)) (fst (fst γ₁₂)) (fst (fst γ₂₃)) (fst (fst γ₁₃)) (fst (fst γᵀ)) z₀' z₁' z₂' z₀₁' z₁₂' z₀₂') → zᵀ ≅ᶠ zᵀ'
        → (w₀ : At.ya₀ ≡ z₀) (w₀' : m₁ a (fst (fst γ₁)) ≡ z₀') → w₀ ≅ᶠ w₀'
        → (w₁ : At.ya₁ ≡ z₁) (w₁' : m₂ a (fst (fst γ₂)) ≡ z₁') → w₁ ≅ᶠ w₁'
        → (w₂ : At.ya₂ ≡ z₂) (w₂' : m₃ a (fst (fst γ₃)) ≡ z₂') → w₂ ≅ᶠ w₂'
        → (w₀₁ : PathOver2 At.E01.Rt w₀ w₁ At.E01.at z₀₁) (w₀₁' : PathOver2 (t₁₂ A (fst (fst γ₁)) (fst (fst γ₂)) (fst (fst γ₁₂))) w₀' w₁' (m₁₂ a (fst (fst γ₁)) (fst (fst γ₂)) (fst (fst γ₁₂))) z₀₁') → w₀₁ ≅ᶠ w₀₁'
        → (w₁₂ : PathOver2 At.E12.Rt w₁ w₂ At.E12.at z₁₂) (w₁₂' : PathOver2 (t₂₃ A (fst (fst γ₂)) (fst (fst γ₃)) (fst (fst γ₂₃))) w₁' w₂' (m₂₃ a (fst (fst γ₂)) (fst (fst γ₃)) (fst (fst γ₂₃))) z₁₂') → w₁₂ ≅ᶠ w₁₂'
        → (w₀₂ : PathOver2 At.E02.Rt w₀ w₂ At.E02.at z₀₂) (w₀₂' : PathOver2 (t₁₃ A (fst (fst γ₁)) (fst (fst γ₃)) (fst (fst γ₁₃))) w₀' w₂' (m₁₃ a (fst (fst γ₁)) (fst (fst γ₃)) (fst (fst γ₁₃))) z₀₂') → w₀₂ ≅ᶠ w₀₂'
        → (wᵀ : PO3 At.Aᵀ w₀ w₁ w₂ w₀₁ w₁₂ w₀₂ At.aT zᵀ) (wᵀ' : PO3 (tT A (fst (fst γ₁)) (fst (fst γ₂)) (fst (fst γ₃)) (fst (fst γ₁₂)) (fst (fst γ₂₃)) (fst (fst γ₁₃)) (fst (fst γᵀ))) w₀' w₁' w₂' w₀₁' w₁₂' w₀₂' (mT a (fst (fst γ₁)) (fst (fst γ₂)) (fst (fst γ₃)) (fst (fst γ₁₂)) (fst (fst γ₂₃)) (fst (fst γ₁₃)) (fst (fst γᵀ))) zᵀ') → wᵀ ≅ᶠ wᵀ'
        → (c₀ : At.Cv v0 z₀ w₀) (c₀' : t₁ C (((fst (fst γ₁)) , z₀') , w₀')) → c₀ ≅ᶠ c₀'
        → (c₁ : At.Cv v1 z₁ w₁) (c₁' : t₂ C (((fst (fst γ₂)) , z₁') , w₁')) → c₁ ≅ᶠ c₁'
        → (c₂ : At.Cv v2 z₂ w₂) (c₂' : t₃ C (((fst (fst γ₃)) , z₂') , w₂')) → c₂ ≅ᶠ c₂'
        → (c₀₁ : At.E01.Ct z₀ z₁ z₀₁ w₀ w₁ w₀₁ c₀ c₁) (c₀₁' : t₁₂ C (((fst (fst γ₁)) , z₀') , w₀') (((fst (fst γ₂)) , z₁') , w₁') (((fst (fst γ₁₂)) , z₀₁') , w₀₁') c₀' c₁') → c₀₁ ≅ᶠ c₀₁'
        → (c₁₂ : At.E12.Ct z₁ z₂ z₁₂ w₁ w₂ w₁₂ c₁ c₂) (c₁₂' : t₂₃ C (((fst (fst γ₂)) , z₁') , w₁') (((fst (fst γ₃)) , z₂') , w₂') (((fst (fst γ₂₃)) , z₁₂') , w₁₂') c₁' c₂') → c₁₂ ≅ᶠ c₁₂'
        → (c₀₂ : At.E02.Ct z₀ z₂ z₀₂ w₀ w₂ w₀₂ c₀ c₂) (c₀₂' : t₁₃ C (((fst (fst γ₁)) , z₀') , w₀') (((fst (fst γ₃)) , z₂') , w₂') (((fst (fst γ₁₃)) , z₀₂') , w₀₂') c₀' c₂') → c₀₂ ≅ᶠ c₀₂'
        → At.Cᵀ z₀ z₁ z₂ z₀₁ z₁₂ z₀₂ zᵀ w₀ w₁ w₂ w₀₁ w₁₂ w₀₂ wᵀ c₀ c₁ c₂ c₀₁ c₁₂ c₀₂ ≡ᶠ
          tT C (((fst (fst γ₁)) , z₀') , w₀') (((fst (fst γ₂)) , z₁') , w₁') (((fst (fst γ₃)) , z₂') , w₂')
               (((fst (fst γ₁₂)) , z₀₁') , w₀₁') (((fst (fst γ₂₃)) , z₁₂') , w₁₂') (((fst (fst γ₁₃)) , z₀₂') , w₀₂') (((fst (fst γᵀ)) , zᵀ') , wᵀ')
               c₀' c₁' c₂' c₀₁' c₁₂' c₀₂'
    iCᵀ z₀ z₀' ez₀ z₁ z₁' ez₁ z₂ z₂' ez₂ z₀₁ z₀₁' ez₀₁ z₁₂ z₁₂' ez₁₂ z₀₂ z₀₂' ez₀₂ zᵀ zᵀ' ezᵀ w₀ w₀' ew₀ w₁ w₁' ew₁ w₂ w₂' ew₂ w₀₁ w₀₁' ew₀₁ w₁₂ w₁₂' ew₁₂ w₀₂ w₀₂' ew₀₂ wᵀ wᵀ' ewᵀ c₀ c₀' ec₀ c₁ c₁' ec₁ c₂ c₂' ec₂ c₀₁ c₀₁' ec₀₁ c₁₂ c₁₂' ec₁₂ c₀₂ c₀₂' ec₀₂ =
      t2 TC ((sΓ , qZ) , rZ) _ ((tt , (c₀ , (c₁ , (c₂ , tt)))) , ((c₀₁ , (c₀₂ , tt)) , ((c₁₂ , tt) , (tt , tt))))
         (((fst (fst γᵀ)) , zᵀ') , wᵀ') RAV
         (≅pair (c2 CΓA (sΓ , qZ) RA) (λ x' γᵀ' r' → t2 TIV (sΓ , qZ) x' rZ γᵀ' RA r' VIz)
                (≅pair (c2 CΓ sΓ RΓ) (λ x' γᵀ' r' → t2 TA sΓ x' qZ γᵀ' RΓ r' VAz) ex ezᵀ)
                (≅tr (≅sym (coe≅ (symᶠ (PF2s-unf (cM Γ) (tM A) (mM a) σ₂ sΓ qZ γ zᵀ rZ)) (coeᶠ (symᶠ unfP) wᵀ)))
                     (≅tr (≅sym (coe≅ (symᶠ unfP) wᵀ)) ewᵀ)))
         (vr ec₀ ec₁ ec₂ ec₀₁ ec₁₂ ec₀₂)
      where
        qZ = (tt , (z₀ , (z₁ , (z₂ , tt)))) , ((z₀₁ , (z₀₂ , tt)) , ((z₁₂ , tt) , (tt , tt)))
        rZ = (tt , (w₀ , (w₁ , (w₂ , tt)))) ,
             ((coeᶠ (symᶠ (At.E01.cvq w₀ w₁ z₀₁)) w₀₁ , (coeᶠ (symᶠ (At.E02.cvq w₀ w₂ z₀₂)) w₀₂ , tt)) ,
              ((coeᶠ (symᶠ (At.E12.cvq w₁ w₂ z₁₂)) w₁₂ , tt) , (tt , tt)))
        unfP = ap3ᶠ (λ k₀₁ k₁₂ k₀₂ → PO3 At.Aᵀ w₀ w₁ w₂ k₀₁ k₁₂ k₀₂ (sndᵉ (mM a) σ₂ At.s At.γ) zᵀ)
                    (coe-sym (At.E01.cvq w₀ w₁ z₀₁) w₀₁) (coe-sym (At.E12.cvq w₁ w₂ z₁₂) w₁₂) (coe-sym (At.E02.cvq w₀ w₂ z₀₂) w₀₂)
        VAz = vr {A = A} {sΓ} {qZ} ez₀ ez₁ ez₂ ez₀₁ ez₁₂ ez₀₂
        RA = crPair CΓ TA {sΓ} {qZ} RΓ VAz
        VIz = vr {A = IdVˢ A a} {sΓ , qZ} {rZ} ew₀ ew₁ ew₂ (≅tr (≅sym (coe≅ _ _)) ew₀₁) (≅tr (≅sym (coe≅ _ _)) ew₁₂)
                 (≅tr (≅sym (coe≅ _ _)) ew₀₂)
        RAV = crPair CΓA TIV {sΓ , qZ} {rZ} RA VIz

    -- The bases.
    id₁ : At.dm₀ ≅ᶠ Sy.coeᶠ (Sy.hap e₁ (fst (fst γ₁))) (m₁ d (fst (fst γ₁)))
    id₁ = ≅tr (≅sym (coe≅ _ _)) (≅tr (E01.m0₁ (m01 Fd) (vl Γ sΓ v0) (fst (fst γ₁)) (r₁ RΓ)) (coeS≅ _ _))
    id₂ : At.dm₁ ≅ᶠ Sy.coeᶠ (Sy.hap e₂ (fst (fst γ₂))) (m₂ d (fst (fst γ₂)))
    id₂ = ≅tr (≅sym (coe≅ _ _)) (≅tr (E01.m0₂ (m01 Fd) (vl Γ sΓ v1) (fst (fst γ₂)) (r₂ RΓ)) (coeS≅ _ _))
    id₃ : At.dm₂ ≅ᶠ Sy.coeᶠ (Sy.hap e₃ (fst (fst γ₃))) (m₃ d (fst (fst γ₃)))
    id₃ = ≅tr (≅sym (coe≅ _ _)) (≅tr (E12.m0₂ (m12 Fd) (vl Γ sΓ v2) (fst (fst γ₃)) (r₃ RΓ)) (coeS≅ _ _))
    id₁₂ : At.d01 ≅ᶠ Sy.coeᶠ (hap5 e₁₂ (fst (fst γ₁)) (fst (fst γ₂)) (fst (fst γ₁₂)) (m₁ d (fst (fst γ₁))) (m₂ d (fst (fst γ₂)))) (m₁₂ d (fst (fst γ₁)) (fst (fst γ₂)) (fst (fst γ₁₂)))
    id₁₂ = ≅tr (≅sym (co≅ (c-∘ At.h01 (c-∘ (b₀c zero (fstᵉ (cM Γ)) (fstᵉ (tM A)) (fstᵉ (mM a)) (fstᵉ (tM C)) (fstᵉ dᴹ)
                                             (σ₂ ⊙ᵉ e01) (fst (fst At.E01.c')) (fst (fst At.E01.x')))
                                  (coeTc ₑ1 {Γ = fstᵉ (cM Γ)} {fstᵉ (tM D)} {fstᵉ (tM (C [ reflVˢ a ]ˢ))} (fstᵉ e) (fstᵉ (mM d))
                                         (σ₂ ⊙ᵉ e01) (fst (fst At.E01.c')) (fst (fst At.E01.x')))))))
                (≅tr (E01.m1 (m01 Fd) (rs Γ sΓ e01) (el Γ sΓ e01) (fst (fst γ₁₂))
                            (ρ01₁ {Γ} {sΓ} (r₁ RΓ)) (ρ01₂ {Γ} {sΓ} (r₂ RΓ)) (r₁₂ RΓ)) (coeS≅ _ _))
    id₂₃ : At.d12 ≅ᶠ Sy.coeᶠ (hap5 e₂₃ (fst (fst γ₂)) (fst (fst γ₃)) (fst (fst γ₂₃)) (m₂ d (fst (fst γ₂))) (m₃ d (fst (fst γ₃)))) (m₂₃ d (fst (fst γ₂)) (fst (fst γ₃)) (fst (fst γ₂₃)))
    id₂₃ = ≅tr (≅sym (co≅ (c-∘ At.h12 (c-∘ (b₀c zero (fstᵉ (cM Γ)) (fstᵉ (tM A)) (fstᵉ (mM a)) (fstᵉ (tM C)) (fstᵉ dᴹ)
                                             (σ₂ ⊙ᵉ e12) (fst (fst At.E12.c')) (fst (fst At.E12.x')))
                                  (coeTc ₑ1 {Γ = fstᵉ (cM Γ)} {fstᵉ (tM D)} {fstᵉ (tM (C [ reflVˢ a ]ˢ))} (fstᵉ e) (fstᵉ (mM d))
                                         (σ₂ ⊙ᵉ e12) (fst (fst At.E12.c')) (fst (fst At.E12.x')))))))
                (≅tr (E12.m1 (m12 Fd) (rs Γ sΓ e12) (el Γ sΓ e12) (fst (fst γ₂₃))
                            (ρ12₁ {Γ} {sΓ} (r₂ RΓ)) (ρ12₂ {Γ} {sΓ} (r₃ RΓ)) (r₂₃ RΓ)) (coeS≅ _ _))
    id₁₃ : At.d02 ≅ᶠ Sy.coeᶠ (hap5 e₁₃ (fst (fst γ₁)) (fst (fst γ₃)) (fst (fst γ₁₃)) (m₁ d (fst (fst γ₁))) (m₃ d (fst (fst γ₃)))) (m₁₃ d (fst (fst γ₁)) (fst (fst γ₃)) (fst (fst γ₁₃)))
    id₁₃ = ≅tr (≅sym (co≅ (c-∘ At.h02 (c-∘ (b₀c zero (fstᵉ (cM Γ)) (fstᵉ (tM A)) (fstᵉ (mM a)) (fstᵉ (tM C)) (fstᵉ dᴹ)
                                             (σ₂ ⊙ᵉ e02) (fst (fst At.E02.c')) (fst (fst At.E02.x')))
                                  (coeTc ₑ1 {Γ = fstᵉ (cM Γ)} {fstᵉ (tM D)} {fstᵉ (tM (C [ reflVˢ a ]ˢ))} (fstᵉ e) (fstᵉ (mM d))
                                         (σ₂ ⊙ᵉ e02) (fst (fst At.E02.c')) (fst (fst At.E02.x')))))))
                (≅tr (E02.m1 (m02 Fd) (rs Γ sΓ e02) (el Γ sΓ e02) (fst (fst γ₁₃))
                            (ρ02₁ {Γ} {sΓ} (r₁ RΓ)) (ρ02₂ {Γ} {sΓ} (r₃ RΓ)) (r₁₃ RΓ)) (coeS≅ _ _))
    idᵀ : B.dᵀ ≅ᶠ Sy.coeᶠ (hapT eᵀ (fst (fst γ₁)) (fst (fst γ₂)) (fst (fst γ₃)) (fst (fst γ₁₂)) (fst (fst γ₂₃)) (fst (fst γ₁₃)) (fst (fst γᵀ)) (m₁ d (fst (fst γ₁))) (m₂ d (fst (fst γ₂))) (m₃ d (fst (fst γ₃))) (m₁₂ d (fst (fst γ₁)) (fst (fst γ₂)) (fst (fst γ₁₂))) (m₂₃ d (fst (fst γ₂)) (fst (fst γ₃)) (fst (fst γ₂₃))) (m₁₃ d (fst (fst γ₁)) (fst (fst γ₃)) (fst (fst γ₁₃)))) (mT d (fst (fst γ₁)) (fst (fst γ₂)) (fst (fst γ₃)) (fst (fst γ₁₂)) (fst (fst γ₂₃)) (fst (fst γ₁₃)) (fst (fst γᵀ)))
    idᵀ = ≅tr (≅sym (co≅ (c-∘ B.dᵀ-c (c-∘ (b₀c ₑ1 (cM Γ) (tM A) (mM a) (tM C) dᴹ σ₂ sΓ γ)
                                (coeTc ₑ2 {Γ = cM Γ} {tM D} {tM (C [ reflVˢ a ]ˢ)} e (mM d) σ₂ sΓ γ)))))
            (≅tr (m2 Fd sΓ γ (fst (fst γᵀ)) RΓ ex) (coeS≅ _ _))

    -- The endpoints and the paths.
    iz₁ : At.z₀ ≅ᶠ snd (fst γ₁)
    iz₁ = SA.rA₁
    iz₂ : At.z₁ ≅ᶠ snd (fst γ₂)
    iz₂ = SA.rA₂
    iz₃ : At.z₂ ≅ᶠ snd (fst γ₃)
    iz₃ = SA.rA₃
    iz₁₂ : At.z01 ≅ᶠ snd (fst γ₁₂)
    iz₁₂ = u₁₂ SA.VA
    iz₂₃ : At.z12 ≅ᶠ snd (fst γ₂₃)
    iz₂₃ = u₂₃ SA.VA
    iz₁₃ : At.z02 ≅ᶠ snd (fst γ₁₃)
    iz₁₃ = u₁₃ SA.VA
    izᵀ : y ≅ᶠ snd (fst γᵀ)
    izᵀ = ey
    ir₁ : At.g₀ ≅ᶠ snd γ₁
    ir₁ = SV.rA₁
    ir₂ : At.g₁ ≅ᶠ snd γ₂
    ir₂ = SV.rA₂
    ir₃ : At.g₂ ≅ᶠ snd γ₃
    ir₃ = SV.rA₃
    ir₁₂ : At.cv01 ≅ᶠ snd γ₁₂
    ir₁₂ = ≅tr (≅sym (coe≅ _ _)) (u₁₂ SV.VA)
    ir₂₃ : At.cv12 ≅ᶠ snd γ₂₃
    ir₂₃ = ≅tr (≅sym (coe≅ _ _)) (u₂₃ SV.VA)
    ir₁₃ : At.cv02 ≅ᶠ snd γ₁₃
    ir₁₃ = ≅tr (≅sym (coe≅ _ _)) (u₁₃ SV.VA)
    irᵀ : At.p' ≅ᶠ snd γᵀ
    irᵀ = ≅tr (≅sym (coe≅ _ _)) ep
