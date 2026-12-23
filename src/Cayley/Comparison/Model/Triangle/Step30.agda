{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- At the triangle, extending a substitution by an object means the same in
-- the model as in the ternary relation.
--
--   tA-rel   tA's triangle label is a coercion of the object component of
--            the mapped label (generic in the level);
--   fltA     hence related to the object triangle by ob2;
--   fl,o     σ ,o a = ⟨σ , tA σ a⟩ (fl, at O [!]).
--
-- fltA's instance of tA-rel takes about 4 minutes and 6.8 GB: the
-- checker compares the goal's label type (through O [!Γ] [σ]) with tA's
-- declared one by unfolding both to the object triangle.
-- The edge parts are Triangle.Step04's.
------------------------------------------------------------------------

module Cayley.Comparison.Model.Triangle.Step30 where

open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
open import Agda.Builtin.Unit
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; suc ; Thᵉ)
open import Cayley.Comparison.Model.OuterSigma using (fstᵉ ; sndᵉ)
open import Cayley.Comparison.Model.Contexts using (CTw ; DTw ; CS ; module LvlR)
open import Cayley.Comparison.Model.Terms using (ε ; ext)
open import Cayley.Comparison.Model.Reindexing using (CMap ; module LvlM)
open import Cayley.Comparison.Model.ObjectPairing using (tA)
open import Cayley.Comparison.Model.Nerve.Base using (module NvIx)
open NvIx
open import Cayley.Comparison.Model.Nerve.Coercions using (TlmTy)
open import Cayley.Comparison.Naturality.Triangles.Generic using (Tri)
open import Cayley.Comparison.Model.Triangle.Generic
open import Cayley.Comparison.Model.Triangle.Model using (σ₂)
open import Cayley.Comparison.Model.Triangle.Statement
open import Cayley.Comparison.Model.Triangle.Step06 using (module FL2S1)
open import Cayley.Comparison.Model.Triangle.Step14 using (module FL2Ob)
import Cayley.Comparison.Model.Triangle.Step04 as EO

-- tA's label is a coercion of the object component of the mapped label.
-- Stated generically (O a variable), so that the object label's declared
-- type is compared with the mapped label's at a neutral O; at the
-- triangle that comparison unfolds O's TriO and took 229 s.
tA-rel : (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw (suc (suc k)) d} (O : DTw (suc (suc k)) (ε (suc (suc k))))
         (f : CMap (suc (suc k)) Δ Γ) (a : CMap (suc (suc k)) Δ (ext (suc (suc k)) (ε (suc (suc k))) O))
         (σ : Thᵉ (suc (suc k)) (suc d)) (s : CS (suc k) (fstᵉ Δ) σ) (x : LvlR.CL (sndᵉ Δ) σ s) {Z : Set} {z : Z}
       → snd (LvlM.mL (sndᵉ a) σ s x) ≅ᶠ z → sndᵉ (tA (suc (suc k)) O f a) σ s x ≅ᶠ z
tA-rel k O f a σ s x r = ≅tr (≅sym (coe≅ _ _)) r

module FL2ObA {Ob₁ Ob₂ Ob₃ : Set} (ι₁ : Ob₁ → Ob₂) (ι₂ : Ob₂ → Ob₃)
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
  open FL2S1 ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm using (fl,)
  open FL2Ob ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm using (flO! ; ob2)
  module O01 = EO.FLOb ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm e01
  module O12 = EO.FLOb ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm e12
  module O02 = EO.FLOb ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm e02

  ----------------------------------------------------------------------
  -- σ ,o a.

  fltA : {Γ Δ : Cx} {σ : SubS Δ Γ} {a : ObjS Δ} → FLS σ → FLO a → FLTm (tAˢ σ a)
  fltA {Γ} {Δ} {σ} {a} Fσ Fa = record
    { m01 = O01.fltA {π01 Γ} {π01 Δ} {πs01 σ} {πo01 a} (s01 Fσ) (s01 Fa)
    ; m12 = O12.fltA {π12 Γ} {π12 Δ} {πs12 σ} {πo12 a} (s12 Fσ) (s12 Fa)
    ; m02 = O02.fltA {π02 Γ} {π02 Δ} {πs02 σ} {πo02 a} (s02 Fσ) (s02 Fa)
    ; m2  = λ s x δᵀ R rxx → tA-rel ₑ1 O₃ (sM σ) (oM a) σ₂ s x (ob2 {Δ} {toSub a} Fa s x δᵀ R rxx) }

  fl,o : {Γ Δ : Cx} {σ : SubS Δ Γ} {a : ObjS Δ} → FLC Γ → FLS σ → FLO a → FLS (σ ,oˢ a)
  fl,o {Γ} {Δ} {σ} {a} C Fσ Fa = fl, {Δ} {Γ} {O!ˢ Γ} {σ} {tAˢ σ a} C (flO! {Γ}) Fσ (fltA {Γ} {Δ} {σ} {a} Fσ Fa)
