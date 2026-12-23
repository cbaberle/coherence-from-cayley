{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- At an edge, composition of terms means the same in the model as in the
-- naturality relation, given that it does on labels.
--
-- FL₁ is the agreement at an edge (Triangle.EdgeStatement).
--
--   CompLabE comp  the vertex labels of comp a b c s t at the edge are
--                  m′ and m of the vertex labels of s and t at the vertex
--                  objects (ce₁, ce₂: outer equalities), its edge label
--                  NatI's compN of their edge labels at the edge objects
--                  (ce₃: heterogeneously, the edge letters of hom being
--                  moved by φ).  It is stated over semantic data: over the
--                  model's own data the statement took more than 21 GB at
--                  K = 3;
--   fl·            FL₁ for compˢ comp a b c s t at the edge, from FL₁ of
--                  a, b, c, s, t (congruences m′C, mC, compNC).
------------------------------------------------------------------------

module Cayley.Comparison.Model.Triangle.Step05 where

open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
open import Agda.Builtin.Unit
open import Cayley.Comparison.DependentSide.Tower using (_≡ᶠ_ ; reflᶠ ; Thᵉ)
open import Cayley.Comparison.Model.OuterSigma using (fstᵉ)
open import Cayley.Comparison.Model.Reindexing using (module RxStep ; rx ; φ ; φ-nat)
open import Cayley.Comparison.Model.SectionMaps using (pr)
open import Cayley.Comparison.Model.ObjectBinders using (ₑ0)
open import Cayley.Comparison.Model.Nerve.Base using (module NvIx)
open NvIx
open import Cayley.Comparison.Model.Nerve.Coercions using (TlmTy)
open import Cayley.Comparison.Naturality.Triangles.Generic using (Tri)
open import Cayley.Comparison.Model.Triangle.Generic
open import Cayley.Comparison.Model.Triangle.EdgeStatement
open import Cayley.Comparison.Model.Triangle.Step03
open import Cayley.Comparison.Model.Triangle.Step04

module FL2CmE {Ob₁ Ob₂ Ob₃ : Set} (ι₁ : Ob₁ → Ob₂) (ι₂ : Ob₂ → Ob₃)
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
  open FLOb ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm ed

  ----------------------------------------------------------------------
  -- The hypothesis, over semantic data.

  record CompLabE (comp : M.CompTy) : SSet₁ where
    field
      ce₁ : {Γ : Cx} (a b c : ObjS Γ) (s : TmS Γ (homˢ b c)) (t : TmS Γ (homˢ a b)) (y : C0 Γ v₁)
          → Tm0 (compˢ comp a b c s t) v₁ y
            ≡ᶠ m' (snd (Sm0 (toSub a) v₁ y)) (snd (Sm0 (toSub b) v₁ y)) (snd (Sm0 (toSub c) v₁ y)) (Tm0 s v₁ y) (Tm0 t v₁ y)
      ce₂ : {Γ : Cx} (a b c : ObjS Γ) (s : TmS Γ (homˢ b c)) (t : TmS Γ (homˢ a b)) (y : C0 Γ v₂)
          → Tm0 (compˢ comp a b c s t) v₂ y
            ≡ᶠ m (snd (Sm0 (toSub a) v₂ y)) (snd (Sm0 (toSub b) v₂ y)) (snd (Sm0 (toSub c) v₂ y)) (Tm0 s v₂ y) (Tm0 t v₂ y)
      ce₃ : {Γ : Cx} (a b c : ObjS Γ) (s : TmS Γ (homˢ b c)) (t : TmS Γ (homˢ a b)) (e : C1s Γ) (x : C1x Γ e)
          → Tm1 (compˢ comp a b c s t) e x
            ≅ᶠ compN (snd (Sm1 (toSub a) e x)) (snd (Sm1 (toSub b) e x)) (snd (Sm1 (toSub c) e x)) (Tm1 s e x) (Tm1 t e x)
  open CompLabE public

  ----------------------------------------------------------------------
  -- Congruences.

  m'C : {a b c a' b' c' : Ob'} → a ≡ᶠ a' → b ≡ᶠ b' → c ≡ᶠ c'
      → {s : H' b c} {s' : H' b' c'} → s ≅ᶠ s' → {t : H' a b} {t' : H' a' b'} → t ≅ᶠ t'
      → m' a b c s t ≅ᶠ m' a' b' c' s' t'
  m'C reflᶠ reflᶠ reflᶠ (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) = hᶠ reflᶠ reflᶠ

  mC : {a b c a' b' c' : Ob} → a ≡ᶠ a' → b ≡ᶠ b' → c ≡ᶠ c'
     → {s : H b c} {s' : H b' c'} → s ≅ᶠ s' → {t : H a b} {t' : H a' b'} → t ≅ᶠ t'
     → m a b c s t ≅ᶠ m a' b' c' s' t'
  mC reflᶠ reflᶠ reflᶠ (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) = hᶠ reflᶠ reflᶠ

  compNC : {a₁ b₁ c₁ a₁' b₁' c₁' : Ob'} {a₂ b₂ c₂ a₂' b₂' c₂' : Ob}
         → a₁ ≡ᶠ a₁' → b₁ ≡ᶠ b₁' → c₁ ≡ᶠ c₁' → a₂ ≡ᶠ a₂' → b₂ ≡ᶠ b₂' → c₂ ≡ᶠ c₂'
         → {pa : ι a₁ ≡ a₂} {pa' : ι a₁' ≡ a₂'} → pa ≅ᶠ pa'
         → {pb : ι b₁ ≡ b₂} {pb' : ι b₁' ≡ b₂'} → pb ≅ᶠ pb'
         → {pc : ι c₁ ≡ c₂} {pc' : ι c₁' ≡ c₂'} → pc ≅ᶠ pc'
         → {s₁ : H' b₁ c₁} {s₁' : H' b₁' c₁'} → s₁ ≅ᶠ s₁' → {s₂ : H b₂ c₂} {s₂' : H b₂' c₂'} → s₂ ≅ᶠ s₂'
         → {t₁ : H' a₁ b₁} {t₁' : H' a₁' b₁'} → t₁ ≅ᶠ t₁' → {t₂ : H a₂ b₂} {t₂' : H a₂' b₂'} → t₂ ≅ᶠ t₂'
         → {sr : homN pb pc s₁ s₂} {sr' : homN pb' pc' s₁' s₂'} → sr ≅ᶠ sr'
         → {tr : homN pa pb t₁ t₂} {tr' : homN pa' pb' t₁' t₂'} → tr ≅ᶠ tr'
         → compN pa pb pc sr tr ≅ᶠ compN pa' pb' pc' sr' tr'
  compNC reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ)
         (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) =
    hᶠ reflᶠ reflᶠ

  ----------------------------------------------------------------------
  -- The clause.

  module _ (comp : M.CompTy) (CL : CompLabE comp) where

    -- An edge letter of hom b c, moved by φ, is related to the inner one.
    private
      φh₁ : {Γ : Cx} (b c : ObjS Γ) (e : C1s Γ) (u : T0 (homˢ b c) v₁ (lb₁ Γ e)) {X : Set} {w : X} → u ≅ᶠ w
          → RxStep.φL ₑ0 (rx ₑ0) (φ ₑ0) (φ-nat ₑ0) (fstᵉ (fstᵉ (pr ₑ3 (oM b) (oM c)))) (fstᵉ (fstᵉ H₃w)) σ₁ e tt v₁ u ≅ᶠ w
      φh₁ b c e u ru = ≅tr (≅sym (co≅ (RxStep.φL-c ₑ0 (rx ₑ0) (φ ₑ0) (φ-nat ₑ0) (fstᵉ (fstᵉ (pr ₑ3 (oM b) (oM c)))) (fstᵉ (fstᵉ H₃w)) σ₁ e tt v₁ u))) ru

      φh₂ : {Γ : Cx} (b c : ObjS Γ) (e : C1s Γ) (u : T0 (homˢ b c) v₂ (lb₂ Γ e)) {X : Set} {w : X} → u ≅ᶠ w
          → RxStep.φL ₑ0 (rx ₑ0) (φ ₑ0) (φ-nat ₑ0) (fstᵉ (fstᵉ (pr ₑ3 (oM b) (oM c)))) (fstᵉ (fstᵉ H₃w)) σ₁ e tt v₂ u ≅ᶠ w
      φh₂ b c e u ru = ≅tr (≅sym (co≅ (RxStep.φL-c ₑ0 (rx ₑ0) (φ ₑ0) (φ-nat ₑ0) (fstᵉ (fstᵉ (pr ₑ3 (oM b) (oM c)))) (fstᵉ (fstᵉ H₃w)) σ₁ e tt v₂ u))) ru

    fl· : {Γ : Cx} {a b c : ObjS Γ} {s : TmS Γ (homˢ b c)} {t : TmS Γ (homˢ a b)}
        → FLO a → FLO b → FLO c → FLTm s → FLTm t → FLTm (compˢ comp a b c s t)
    fl· {Γ} {a} {b} {c} {s} {t} Fa Fb Fc Fs Ft = record
      { m0₁ = λ y γ r → ≅tr (≡≅ (ce₁ CL a b c s t y))
                             (m'C (ob0₁ Fa y γ r) (ob0₁ Fb y γ r) (ob0₁ Fc y γ r) (m0₁ Fs y γ r) (m0₁ Ft y γ r))
      ; m0₂ = λ y γ r → ≅tr (≡≅ (ce₂ CL a b c s t y))
                             (mC (ob0₂ Fa y γ r) (ob0₂ Fb y γ r) (ob0₂ Fc y γ r) (m0₂ Fs y γ r) (m0₂ Ft y γ r))
      ; m1  = λ e x {γ₁} {γ₂} γᵣ r₁ r₂ rxx →
          ≅tr (ce₃ CL a b c s t e x)
              (compNC (olb₁ Fa e r₁) (olb₁ Fb e r₁) (olb₁ Fc e r₁) (olb₂ Fa e r₂) (olb₂ Fb e r₂) (olb₂ Fc e r₂)
                      (ob1 Fa e x γᵣ r₁ r₂ rxx) (ob1 Fb e x γᵣ r₁ r₂ rxx) (ob1 Fc e x γᵣ r₁ r₂ rxx)
                      (φh₁ b c e _ (m0₁ Fs _ _ r₁)) (φh₂ b c e _ (m0₂ Fs _ _ r₂))
                      (φh₁ a b e _ (m0₁ Ft _ _ r₁)) (φh₂ a b e _ (m0₂ Ft _ _ r₂))
                      (m1 Fs e x γᵣ r₁ r₂ rxx) (m1 Ft e x γᵣ r₁ r₂ rxx)) }
