{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- At an edge, the object type, the term that an object gives along a
-- substitution, and the type of arrows mean the same in the model as in the
-- naturality relation.
--
-- FL₁ is the agreement at an edge (Triangle.EdgeStatement).
--
--   flO            FL₁ of the object tower O over ε (labels Ob′, Ob and
--                  ι o₁ ≡ o₂, by reflᶠ and ιC);
--   fltA           the term tA σ a of O [!] given by an object a and a
--                  substitution σ;
--   ob0₁, ob0₂, ob1
--                  the object components of a map into 𝕆;
--   flhom          hom a b = H [⟨a , b⟩]: H′/H at the vertex objects,
--                  NatI's homN at the edge, at the boundary letters
--                  moved by φ (φL-c).
------------------------------------------------------------------------

module Cayley.Comparison.Model.Triangle.Step04 where

open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
open import Agda.Builtin.Unit
open import Cayley.Comparison.DependentSide.Tower using (_≡ᶠ_ ; reflᶠ ; apᶠ ; Thᵉ)
open import Cayley.Comparison.Model.OuterSigma using (fstᵉ)
open import Cayley.Comparison.Model.Reindexing using (module RxStep ; rx ; φ ; φ-nat)
open import Cayley.Comparison.Model.SectionMaps using (pr)
open import Cayley.Comparison.Model.ObjectBinders using (ₑ0)
open import Cayley.Comparison.Model.Nerve.Base using (module NvIx)
open NvIx
open import Cayley.Comparison.Model.Nerve.Coercions using (TlmTy)
open import Cayley.Comparison.Naturality.Triangles.Generic using (Tri)
open import Cayley.Comparison.DependentSide.Tower using (Thᵉ)
open import Cayley.Comparison.Model.Reindexing using () renaming (rx to rxm)
open import Cayley.Comparison.Model.Triangle.Generic
open import Cayley.Comparison.Model.Triangle.EdgeStatement
open import Cayley.Comparison.Model.Triangle.Step03
open import Cayley.Comparison.Model.Triangle.Step02

module FLOb {Ob₁ Ob₂ Ob₃ : Set} (ι₁ : Ob₁ → Ob₂) (ι₂ : Ob₂ → Ob₃)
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
          (Tlm : TlmTy ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl)
          (ed : Thᵉ ₑ2 ₑ3) where

  open FL ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm ed
  open FLS1 ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm ed
  open FLL ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm ed

  ιC : {a₁ b₁ : Ob'} {a₂ b₂ : Ob} → a₁ ≅ᶠ b₁ → a₂ ≅ᶠ b₂ → (ι a₁ ≡ a₂) ≡ᶠ (ι b₁ ≡ b₂)
  ιC (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) = reflᶠ

  flO : FLT Oˢ
  flO = record
    { t0₁ = λ _ _ _ → reflᶠ
    ; t0₂ = λ _ _ _ → reflᶠ
    ; t1  = λ s x a₁ a₂ γᵣ b₁ b₂ r₁ r₂ rx ra₁ ra₂ → ιC ra₁ ra₂ }

  ------------------------------------------------------------------
  -- The object components of a map into 𝕆.

  ob0₁ : {Δ : Cx} {τ : SubS Δ 𝕆ˢ} → FLS τ → (y : C0 Δ v₁) (δ : c₁ Δ) → y ≅ᶠ δ → snd (Sm0 τ v₁ y) ≡ᶠ snd (s₁ τ δ)
  ob0₁ F y δ r = ≅≡ (≅snd (c0₁ flε) (t0₁ flO) (s0₁ F y δ r))

  ob0₂ : {Δ : Cx} {τ : SubS Δ 𝕆ˢ} → FLS τ → (y : C0 Δ v₂) (δ : c₂ Δ) → y ≅ᶠ δ → snd (Sm0 τ v₂ y) ≡ᶠ snd (s₂ τ δ)
  ob0₂ F y δ r = ≅≡ (≅snd (c0₂ flε) (t0₂ flO) (s0₂ F y δ r))

  ob1 : {Δ : Cx} {τ : SubS Δ 𝕆ˢ} → FLS τ → (s : C1s Δ) (x : C1x Δ s) {δ₁ : c₁ Δ} {δ₂ : c₂ Δ} (δᵣ : cR Δ δ₁ δ₂)
      → lb₁ Δ s ≅ᶠ δ₁ → lb₂ Δ s ≅ᶠ δ₂ → x ≅ᶠ δᵣ → snd (Sm1 τ s x) ≅ᶠ snd (sR τ δ₁ δ₂ δᵣ)
  ob1 {τ = τ} F s x {δ₁} {δ₂} δᵣ r₁ r₂ rxx =
    ≅snd (c1 flε (fst (Sms τ s)) tt tt e₁ e₂)
         (λ x' γᵣ' r' → t1 flO (fst (Sms τ s)) x' _ _ γᵣ' (snd (s₁ τ δ₁)) (snd (s₂ τ δ₂)) e₁ e₂ r' ea₁ ea₂)
         (s1 F s x δᵣ r₁ r₂ rxx)
    where
      q₁ = sl₁ F s r₁
      q₂ = sl₂ F s r₂
      e₁ = ≅fst (c0₁ flε) (t0₁ flO) q₁
      e₂ = ≅fst (c0₂ flε) (t0₂ flO) q₂
      ea₁ = ≅snd (c0₁ flε) (t0₁ flO) q₁
      ea₂ = ≅snd (c0₂ flε) (t0₂ flO) q₂

  ------------------------------------------------------------------
  -- σ ,o a and σ ↑o.

  fltA : {Γ Δ : Cx} {σ : SubS Δ Γ} {a : ObjS Δ} → FLS σ → FLO a → FLTm (tAˢ σ a)
  fltA {Γ} {Δ} {σ} {a} Fσ Fa = record
    { m0₁ = λ y δ r → ≅tr (≅sym (coe≅ _ _)) (≡≅ (ob0₁ Fa y δ r))
    ; m0₂ = λ y δ r → ≅tr (≅sym (coe≅ _ _)) (≡≅ (ob0₂ Fa y δ r))
    ; m1  = λ s x δᵣ r₁ r₂ rxx → ≅tr (≅sym (coe≅ _ _)) (ob1 Fa s x δᵣ r₁ r₂ rxx) }

  ------------------------------------------------------------------
  -- hom.

  homNC : {x₁ y₁ x₁' y₁' : Ob'} {x₂ y₂ x₂' y₂' : Ob} → x₁ ≡ᶠ x₁' → y₁ ≡ᶠ y₁' → x₂ ≡ᶠ x₂' → y₂ ≡ᶠ y₂'
        → {p : ι x₁ ≡ x₂} {p' : ι x₁' ≡ x₂'} → p ≅ᶠ p' → {q : ι y₁ ≡ y₂} {q' : ι y₁' ≡ y₂'} → q ≅ᶠ q'
        → {u : H' x₁ y₁} {u' : H' x₁' y₁'} → u ≅ᶠ u' → {w : H x₂ y₂} {w' : H x₂' y₂'} → w ≅ᶠ w'
        → homN p q u w ≡ᶠ homN p' q' u' w'
  homNC reflᶠ reflᶠ reflᶠ reflᶠ (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) = reflᶠ

  private
    ap2 : {X : Set} {Y : Set₁} (F : X → X → Y) {x x' z z' : X} → x ≡ᶠ x' → z ≡ᶠ z' → F x z ≡ᶠ F x' z'
    ap2 F reflᶠ reflᶠ = reflᶠ
    trᶠ' : {X : Set} {x y z : X} → y ≡ᶠ x → y ≡ᶠ z → x ≡ᶠ z
    trᶠ' reflᶠ q = q

  -- The vertex objects of the mapped skeleton are the inner ones.
  olb₁ : {Γ : Cx} {x : ObjS Γ} → FLO x → (s : C1s Γ) {γ : c₁ Γ} → lb₁ Γ s ≅ᶠ γ
       → snd (lb₁ 𝕆ˢ (Sms (toSub x) s)) ≡ᶠ o₁ x γ
  olb₁ {x = x} Fx s r = trᶠ' (apᶠ snd (lbm₁ (toSub x) s)) (ob0₁ Fx _ _ r)

  olb₂ : {Γ : Cx} {x : ObjS Γ} → FLO x → (s : C1s Γ) {γ : c₂ Γ} → lb₂ Γ s ≅ᶠ γ
       → snd (lb₂ 𝕆ˢ (Sms (toSub x) s)) ≡ᶠ o₂ x γ
  olb₂ {x = x} Fx s r = trᶠ' (apᶠ snd (lbm₂ (toSub x) s)) (ob0₂ Fx _ _ r)

  flhom : {Γ : Cx} {a b : ObjS Γ} → FLO a → FLO b → FLT (homˢ a b)
  flhom {Γ} {a} {b} Fa Fb = record
    { t0₁ = λ y γ r → ap2 H' (ob0₁ Fa y γ r) (ob0₁ Fb y γ r)
    ; t0₂ = λ y γ r → ap2 H (ob0₂ Fa y γ r) (ob0₂ Fb y γ r)
    ; t1  = λ s y u₁ u₂ γᵣ w₁ w₂ r₁ r₂ ry ru₁ ru₂ →
        homNC (olb₁ Fa s r₁) (olb₁ Fb s r₁) (olb₂ Fa s r₂) (olb₂ Fb s r₂)
              (ob1 Fa s y γᵣ r₁ r₂ ry) (ob1 Fb s y γᵣ r₁ r₂ ry)
              (≅tr (≅sym (co≅ (RxStep.φL-c ₑ0 (rx ₑ0) (φ ₑ0) (φ-nat ₑ0) (fstᵉ (fstᵉ (pr ₑ3 (oM a) (oM b)))) (fstᵉ (fstᵉ H₃w)) σ₁ s tt v₁ u₁))) ru₁)
              (≅tr (≅sym (co≅ (RxStep.φL-c ₑ0 (rx ₑ0) (φ ₑ0) (φ-nat ₑ0) (fstᵉ (fstᵉ (pr ₑ3 (oM a) (oM b)))) (fstᵉ (fstᵉ H₃w)) σ₁ s tt v₂ u₂))) ru₂) }
