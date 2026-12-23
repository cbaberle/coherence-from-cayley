{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- At the triangle, the type of paths from a given term means the same in the
-- model as in the ternary relation.
--
-- FL₁ is the agreement at an edge (Triangle.EdgeStatement).
--
-- The model's IdV label at the triangle is P's hybrid layer PF2s (opaque),
-- which is PF2b by Model.JTriangles.PF2s-unf: NatTri's PO3 of A's triangle
-- label (over the raw vertex and edge values, the edge values moved off the
-- restricted vertex values by dlab) along the three vertex paths and the
-- three edge path-overs (coercions of the boundary's, po2dl), from a's
-- triangle label to y.  Over related data this is PO3C (Triangle.Step12):
-- the vertex and edge types by FL₁'s edge parts (dlab-c for the moved vertex
-- values), the triangle family by t2, the ends by m0/m1/m2 and the split
-- boundary (Split), the paths by the boundary relation (coe≅ for the coerced
-- edge path-overs).  The edge parts are Triangle.Step10's.
------------------------------------------------------------------------

module Cayley.Comparison.Model.Triangle.Step16 where

open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
open import Agda.Builtin.Unit
open import Cayley.Comparison.DependentSide.Tower using (zero ; trᶠ ; Thᵉ)
open import Cayley.Comparison.Model.OuterSigma using (fstᵉ ; sndᵉ)
open import Cayley.Comparison.Model.Contexts using (dlab)
open import Cayley.Comparison.Model.Reindexing using (dlab-c)
open import Cayley.Comparison.Model.Nerve.Base using (module NvIx)
open NvIx
open import Cayley.Comparison.Model.Nerve.Coercions using (TlmTy)
open import Cayley.Comparison.Naturality.Triangles.Generic using (Tri)
open import Cayley.Comparison.Model.JTriangles using (PF2s-unf)
open import Cayley.Comparison.Model.Triangle.Generic
open import Cayley.Comparison.Model.Triangle.Model using (v0 ; v1 ; v2 ; σ₂ ; w₀ ; w₁)
open import Cayley.Comparison.Model.Triangle.Statement
open import Cayley.Comparison.Model.Triangle.Step12 using (PO3C)
import Cayley.Comparison.Model.Triangle.Step10 as EI

module FL2IV {Ob₁ Ob₂ Ob₃ : Set} (ι₁ : Ob₁ → Ob₂) (ι₂ : Ob₂ → Ob₃)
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
  module I01 = EI.FLI ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm e01
  module I12 = EI.FLI ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm e12
  module I02 = EI.FLI ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm e02

  -- A vertex value moved off a restricted vertex label by dlab is a
  -- coercion of it.
  dz : {Γ : Cx} (A : TyS Γ) (s : C2s Γ) (e : Thᵉ ₑ2 ₑ3) (w : Thᵉ ₑ1 ₑ2) (z : _) {B : Set} {b : B} → z ≅ᶠ b
     → dlab zero (fstᵉ (fstᵉ (cM Γ))) (fstᵉ (fstᵉ (fstᵉ (tM A)))) (sndᵉ (fstᵉ (fstᵉ (tM A)))) σ₂ e w (dk Γ s) tt z ≅ᶠ b
  dz {Γ} A s e w z r =
    ≅tr (≅sym (co≅ (dlab-c zero (fstᵉ (fstᵉ (cM Γ))) (fstᵉ (fstᵉ (fstᵉ (tM A)))) (sndᵉ (fstᵉ (fstᵉ (tM A))))
                           σ₂ e w (dk Γ s) tt z))) r

  flIdV : {Γ : Cx} {A : TyS Γ} {a : TmS Γ A} → FLC Γ → FLT A → FLTm a → FLT (IdVˢ A a)
  flIdV {Γ} {A} {a} C T Fa = record
    { t01 = I01.flIdV (c01 C) (t01 T) (m01 Fa)
    ; t12 = I12.flIdV (c12 C) (t12 T) (m12 Fa)
    ; t02 = I02.flIdV (c02 C) (t02 T) (m02 Fa)
    ; t2  = λ { (s , q₀) (x , y) r {γ₁} {γ₂} {γ₃} {γ₁₂} {γ₂₃} {γ₁₃} γᵀ R rxy V →
        let RΓ = Split.RΓ {Γ} {A} C T {s} {q₀} R
            VA = Split.VA {Γ} {A} C T {s} {q₀} R
            P2 = c2 C s RΓ
            Q2 = λ x' γᵀ' r' → t2 T s x' q₀ γᵀ' RΓ r' VA
            ex = ≅fst P2 Q2 rxy
            ey = ≅snd P2 Q2 rxy
        in trᶠ (PF2s-unf (cM Γ) (tM A) (mM a) σ₂ s q₀ x y r)
               (PO3C (E01.t0₁ (t01 T) (vl Γ s v0) (fst γ₁) (r₁ RΓ))
                     (E01.t0₂ (t01 T) (vl Γ s v1) (fst γ₂) (r₂ RΓ))
                     (E12.t0₂ (t12 T) (vl Γ s v2) (fst γ₃) (r₃ RΓ))
                     (λ z₀ z₀' z₁ z₁' ra rb → E01.t1 (t01 T) (rs Γ s e01) (el Γ s e01) _ _ (fst γ₁₂) z₀' z₁'
                        (ρ01₁ {Γ} {s} (r₁ RΓ)) (ρ01₂ {Γ} {s} (r₂ RΓ)) (r₁₂ RΓ) (dz A s e01 w₀ z₀ ra) (dz A s e01 w₁ z₁ rb))
                     (λ z₀ z₀' z₁ z₁' ra rb → E12.t1 (t12 T) (rs Γ s e12) (el Γ s e12) _ _ (fst γ₂₃) z₀' z₁'
                        (ρ12₁ {Γ} {s} (r₂ RΓ)) (ρ12₂ {Γ} {s} (r₃ RΓ)) (r₂₃ RΓ) (dz A s e12 w₀ z₀ ra) (dz A s e12 w₁ z₁ rb))
                     (λ z₀ z₀' z₁ z₁' ra rb → E02.t1 (t02 T) (rs Γ s e02) (el Γ s e02) _ _ (fst γ₁₃) z₀' z₁'
                        (ρ02₁ {Γ} {s} (r₁ RΓ)) (ρ02₂ {Γ} {s} (r₃ RΓ)) (r₁₃ RΓ) (dz A s e02 w₀ z₀ ra) (dz A s e02 w₁ z₁ rb))
                     (λ z₀ z₀' z₁ z₁' z₂ z₂' z₀₁ z₀₁' z₁₂ z₁₂' z₀₂ z₀₂' ra rb rc rab rbc rac →
                        t2 T s x ((tt , (z₀ , (z₁ , (z₂ , tt)))) , ((z₀₁ , (z₀₂ , tt)) , ((z₁₂ , tt) , (tt , tt))))
                           (fst γᵀ) RΓ ex (vr ra rb rc rab rbc rac))
                     (E01.m0₁ (m01 Fa) (vl Γ s v0) (fst γ₁) (r₁ RΓ)) (Split.rA₁ {Γ} {A} C T {s} {q₀} R)
                     (E01.m0₂ (m01 Fa) (vl Γ s v1) (fst γ₂) (r₂ RΓ)) (Split.rA₂ {Γ} {A} C T {s} {q₀} R)
                     (E12.m0₂ (m12 Fa) (vl Γ s v2) (fst γ₃) (r₃ RΓ)) (Split.rA₃ {Γ} {A} C T {s} {q₀} R)
                     (≅tr (≅sym (coe≅ _ _)) (E01.m1 (m01 Fa) (rs Γ s e01) (el Γ s e01) (fst γ₁₂) (ρ01₁ {Γ} {s} (r₁ RΓ)) (ρ01₂ {Γ} {s} (r₂ RΓ)) (r₁₂ RΓ)))
                     (u₁₂ VA)
                     (≅tr (≅sym (coe≅ _ _)) (E12.m1 (m12 Fa) (rs Γ s e12) (el Γ s e12) (fst γ₂₃) (ρ12₁ {Γ} {s} (r₂ RΓ)) (ρ12₂ {Γ} {s} (r₃ RΓ)) (r₂₃ RΓ)))
                     (u₂₃ VA)
                     (≅tr (≅sym (coe≅ _ _)) (E02.m1 (m02 Fa) (rs Γ s e02) (el Γ s e02) (fst γ₁₃) (ρ02₁ {Γ} {s} (r₁ RΓ)) (ρ02₂ {Γ} {s} (r₃ RΓ)) (r₁₃ RΓ)))
                     (u₁₃ VA)
                     (u₁ V) (u₂ V) (u₃ V)
                     (≅tr (≅sym (coe≅ _ _)) (u₁₂ V)) (≅tr (≅sym (coe≅ _ _)) (u₂₃ V)) (≅tr (≅sym (coe≅ _ _)) (u₁₃ V))
                     (m2 Fa s x (fst γᵀ) RΓ ex) ey) } }
