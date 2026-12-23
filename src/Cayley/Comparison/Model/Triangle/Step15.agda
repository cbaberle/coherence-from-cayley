{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- At the triangle, the type of arrows between two objects means the same in
-- the model as in the ternary relation.
--
-- hom a b = H [⟨a , b⟩].  At the triangle H's label is HomT's homT
-- on the mapped closure and label, which are the pairs of a's and b's
-- (Model.SectionMaps.pr), and on the boundary moved by φ.  So homTC
-- (Triangle.Step12) at:
--   the vertex objects and edge paths of a and b: the split of the mapped
--   closures of a and b into 𝕆 (Split at flε, flO; mCR);
--   the object triangles: ob2 (Triangle.Step14);
--   the letters and letter relations: the boundary relation, moved by φ
--   (φL-c at both levels, and the closure coercion hpc…, as mVR).
--
-- The edge parts are Triangle.Step04's flhom.
------------------------------------------------------------------------

module Cayley.Comparison.Model.Triangle.Step15 where

open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
open import Agda.Builtin.Unit
open import Cayley.Comparison.DependentSide.Tower using (zero ; _≡ᶠ_ ; reflᶠ ; apᶠ ; coeᶠ ; Thᵉ)
open import Cayley.Comparison.Model.OuterSigma using (fstᵉ)
open import Cayley.Comparison.Model.Contexts using (CS ; DSk)
open import Cayley.Comparison.Model.Reindexing using (module RxStep ; rx ; φ ; φ-nat)
open import Cayley.Comparison.Model.SectionMaps using (pr)
open import Cayley.Comparison.Model.Nerve.Base using (module NvIx)
open NvIx
open import Cayley.Comparison.Model.Nerve.Coercions using (TlmTy)
open import Cayley.Comparison.Naturality.Triangles.Generic using (Tri)
open import Cayley.Comparison.Model.Triangle.Generic
open import Cayley.Comparison.Model.Triangle.Model using (v0 ; v1 ; v2 ; σ₂ ; module Md)
open import Cayley.Comparison.Model.Triangle.Statement
open import Cayley.Comparison.Model.Triangle.Step12 using (module HomTC)
open import Cayley.Comparison.Model.Triangle.Step06 using (module FL2S1)
open import Cayley.Comparison.Model.Triangle.Step14 using (module FL2Ob)
import Cayley.Comparison.Model.Triangle.Step04 as EO

module FL2Hm {Ob₁ Ob₂ Ob₃ : Set} (ι₁ : Ob₁ → Ob₂) (ι₂ : Ob₂ → Ob₃)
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
  open Md ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm using (ℍ)
  open FL2S1 ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm using (mCR)
  open FL2Ob ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm using (flO ; ob2)
  open HomTC ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm using (homTC)
  module O01 = EO.FLOb ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm e01
  module O12 = EO.FLOb ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm e12
  module O02 = EO.FLOb ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm e02

  -- The closure coercion of φ's lower boundary, at H's vertex values.
  module _ {c c' : CS ₑ1 (fstᵉ (fstᵉ (ℍ ₑ3))) σ₂} where
    private
      F : CS ₑ1 (fstᵉ (fstᵉ (ℍ ₑ3))) σ₂ → Set
      F = DSk ₑ1 (fstᵉ (fstᵉ (ℍ ₑ3))) (fstᵉ (fstᵉ H₃w)) σ₂

    hpc₀ : (p : c ≡ᶠ c') (X : F c) → fst (snd (coeᶠ (apᶠ F p) X)) ≅ᶠ fst (snd X)
    hpc₀ reflᶠ X = ≅refl
    hpc₁ : (p : c ≡ᶠ c') (X : F c) → fst (snd (snd (coeᶠ (apᶠ F p) X))) ≅ᶠ fst (snd (snd X))
    hpc₁ reflᶠ X = ≅refl
    hpc₂ : (p : c ≡ᶠ c') (X : F c) → fst (snd (snd (snd (coeᶠ (apᶠ F p) X)))) ≅ᶠ fst (snd (snd (snd X)))
    hpc₂ reflᶠ X = ≅refl

  -- φ's values are coercions (φL-c).
  module _ {Γ : Cx} (a b : ObjS Γ) (s : C2s Γ) (q : D2 (homˢ a b) s) where
    hcv : (v : Thᵉ ₑ1 ₑ3) (z : _) {B : Set} {w : B} → z ≅ᶠ w
        → RxStep.φL zero (rx zero) (φ zero) (φ-nat zero) (fstᵉ (fstᵉ (pr ₑ3 (oM a) (oM b)))) (fstᵉ (fstᵉ H₃w)) σ₂ (dk Γ s) tt v z
          ≅ᶠ w
    hcv v z r = ≅tr (≅sym (co≅ (RxStep.φL-c zero (rx zero) (φ zero) (φ-nat zero) (fstᵉ (fstᵉ (pr ₑ3 (oM a) (oM b))))
                                              (fstᵉ (fstᵉ H₃w)) σ₂ (dk Γ s) tt v z))) r
    hce : (e : Thᵉ ₑ2 ₑ3) (z : _) {B : Set} {w : B} → z ≅ᶠ w
        → RxStep.φL ₑ1 (rx ₑ1) (φ ₑ1) (φ-nat ₑ1) (fstᵉ (pr ₑ3 (oM a) (oM b))) (fstᵉ H₃w) σ₂ s (fst q) e z ≅ᶠ w
    hce e z r = ≅tr (≅sym (co≅ (RxStep.φL-c ₑ1 (rx ₑ1) (φ ₑ1) (φ-nat ₑ1) (fstᵉ (pr ₑ3 (oM a) (oM b))) (fstᵉ H₃w)
                                           σ₂ s (fst q) e z))) r

  flhom : {Γ : Cx} {a b : ObjS Γ} → FLO a → FLO b → FLT (homˢ a b)
  flhom {Γ} {a} {b} Fa Fb = record
    { t01 = O01.flhom (s01 Fa) (s01 Fb)
    ; t12 = O12.flhom (s12 Fa) (s12 Fb)
    ; t02 = O02.flhom (s02 Fa) (s02 Fb)
    ; t2  = λ s x q γᵀ R rxx V →
        let VAa = Split.VA {εˢ} {Oˢ} flε flO {fst (Sm2s (toSub a) s)} {snd (Sm2s (toSub a) s)} (mCR {Γ} {𝕆ˢ} {toSub a} Fa s R)
            VAb = Split.VA {εˢ} {Oˢ} flε flO {fst (Sm2s (toSub b) s)} {snd (Sm2s (toSub b) s)} (mCR {Γ} {𝕆ˢ} {toSub b} Fb s R)
        in homTC (≅≡ (u₁ VAa)) (≅≡ (u₂ VAa)) (≅≡ (u₃ VAa)) (≅≡ (u₁ VAb)) (≅≡ (u₂ VAb)) (≅≡ (u₃ VAb))
                 (u₁₂ VAa) (u₂₃ VAa) (u₁₃ VAa) (ob2 {Γ} {toSub a} Fa s x γᵀ R rxx)
                 (u₁₂ VAb) (u₂₃ VAb) (u₁₃ VAb) (ob2 {Γ} {toSub b} Fb s x γᵀ R rxx)
                 (≅tr (hpc₀ _ _) (hcv a b s q v0 _ (u₁ V))) (≅tr (hpc₁ _ _) (hcv a b s q v1 _ (u₂ V)))
                 (≅tr (hpc₂ _ _) (hcv a b s q v2 _ (u₃ V)))
                 (hce a b s q e01 _ (u₁₂ V)) (hce a b s q e12 _ (u₂₃ V)) (hce a b s q e02 _ (u₁₃ V)) }
