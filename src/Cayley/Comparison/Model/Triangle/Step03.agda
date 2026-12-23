{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- At an edge, substitutions, and their action on types and terms, mean the
-- same in the model as in the naturality relation.
--
-- The clauses are A [σ], wk, vz, t [σ], σ , t, ε, id, σ ∘ τ, and σ ↑.
--
-- The 1-skeleton map's vertex points are the vertex maps at the vertex
-- points by mL-lab at reflᶠ (lbm₁, lbm₂), so no
-- naturality lemma is needed.  At the edge, the values of a reindexed
-- type are moved by φ (RxStep.φL-c), and σ ↑'s skeleton map is
-- ⟨mS σ , φ⟩ (UP.upS), so the clauses for A [σ] and σ ↑ use the same
-- coercion.
------------------------------------------------------------------------

module Cayley.Comparison.Model.Triangle.Step03 where

open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
open import Agda.Builtin.Unit
open import Cayley.Comparison.DependentSide.Tower using (_≡ᶠ_ ; reflᶠ ; Thᵉ)
open import Cayley.Comparison.Model.OuterSigma using (fstᵉ ; sndᵉ)
open import Cayley.Comparison.Model.Reindexing using (module LvlM ; module RxStep ; rx ; φ ; φ-nat)
open import Cayley.Comparison.Model.ObjectBinders using (ₑ0)
open import Cayley.Comparison.Model.Nerve.Base using (module NvIx)
open NvIx
open import Cayley.Comparison.Model.Nerve.Coercions using (TlmTy)
open import Cayley.Comparison.Naturality.Triangles.Generic using (Tri)
open import Cayley.Comparison.DependentSide.Tower using (Thᵉ)
open import Cayley.Comparison.Model.Triangle.Generic
open import Cayley.Comparison.Model.Triangle.EdgeStatement

module FLS1 {Ob₁ Ob₂ Ob₃ : Set} (ι₁ : Ob₁ → Ob₂) (ι₂ : Ob₂ → Ob₃)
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

  -- The vertex points of a mapped 1-skeleton.
  lbm₁ : {Δ Γ : Cx} (σ : SubS Δ Γ) (s : C1s Δ) → Sm0 σ v₁ (lb₁ Δ s) ≡ᶠ lb₁ Γ (Sms σ s)
  lbm₁ σ s = LvlM.mL-lab (sndᵉ (fstᵉ (fstᵉ (sM σ)))) σ₁ s v₁ reflᶠ

  lbm₂ : {Δ Γ : Cx} (σ : SubS Δ Γ) (s : C1s Δ) → Sm0 σ v₂ (lb₂ Δ s) ≡ᶠ lb₂ Γ (Sms σ s)
  lbm₂ σ s = LvlM.mL-lab (sndᵉ (fstᵉ (fstᵉ (sM σ)))) σ₁ s v₂ reflᶠ

  sl₁ : {Δ Γ : Cx} {σ : SubS Δ Γ} → FLS σ → (s : C1s Δ) {δ : c₁ Δ} → lb₁ Δ s ≅ᶠ δ → lb₁ Γ (Sms σ s) ≅ᶠ s₁ σ δ
  sl₁ {σ = σ} F s r = ≅tr (≅sym (≡≅ (lbm₁ σ s))) (s0₁ F _ _ r)

  sl₂ : {Δ Γ : Cx} {σ : SubS Δ Γ} → FLS σ → (s : C1s Δ) {δ : c₂ Δ} → lb₂ Δ s ≅ᶠ δ → lb₂ Γ (Sms σ s) ≅ᶠ s₂ σ δ
  sl₂ {σ = σ} F s r = ≅tr (≅sym (≡≅ (lbm₂ σ s))) (s0₂ F _ _ r)

  -- A vertex value of a reindexed type, moved by φ.
  φ≅₁ : {Δ Γ : Cx} (σ : SubS Δ Γ) (A : TyS Γ) (s : C1s Δ) (a : T0 (A [ σ ]ˢ) v₁ (lb₁ Δ s)) {b : Set} {b' : b}
      → a ≅ᶠ b' → RxStep.φL ₑ0 (rx ₑ0) (φ ₑ0) (φ-nat ₑ0) (fstᵉ (fstᵉ (sM σ))) (fstᵉ (fstᵉ (tM A))) σ₁ s tt v₁ a ≅ᶠ b'
  φ≅₁ σ A s a ra = ≅tr (≅sym (co≅ (RxStep.φL-c ₑ0 (rx ₑ0) (φ ₑ0) (φ-nat ₑ0) (fstᵉ (fstᵉ (sM σ))) (fstᵉ (fstᵉ (tM A))) σ₁ s tt v₁ a))) ra

  φ≅₂ : {Δ Γ : Cx} (σ : SubS Δ Γ) (A : TyS Γ) (s : C1s Δ) (a : T0 (A [ σ ]ˢ) v₂ (lb₂ Δ s)) {b : Set} {b' : b}
      → a ≅ᶠ b' → RxStep.φL ₑ0 (rx ₑ0) (φ ₑ0) (φ-nat ₑ0) (fstᵉ (fstᵉ (sM σ))) (fstᵉ (fstᵉ (tM A))) σ₁ s tt v₂ a ≅ᶠ b'
  φ≅₂ σ A s a ra = ≅tr (≅sym (co≅ (RxStep.φL-c ₑ0 (rx ₑ0) (φ ₑ0) (φ-nat ₑ0) (fstᵉ (fstᵉ (sM σ))) (fstᵉ (fstᵉ (tM A))) σ₁ s tt v₂ a))) ra

  ------------------------------------------------------------------
  -- A [ σ ].

  fl[] : {Δ Γ : Cx} {A : TyS Γ} {σ : SubS Δ Γ} → FLT A → FLS σ → FLT (A [ σ ]ˢ)
  fl[] {Δ} {Γ} {A} {σ} TA F = record
    { t0₁ = λ y δ r → t0₁ TA (Sm0 σ v₁ y) (s₁ σ δ) (s0₁ F y δ r)
    ; t0₂ = λ y δ r → t0₂ TA (Sm0 σ v₂ y) (s₂ σ δ) (s0₂ F y δ r)
    ; t1  = λ s x a₁ a₂ {δ₁} {δ₂} δᵣ b₁ b₂ r₁ r₂ rxx ra₁ ra₂ →
        t1 TA (Sms σ s) (Sm1 σ s x) _ _ (sR σ δ₁ δ₂ δᵣ) b₁ b₂ (sl₁ F s r₁) (sl₂ F s r₂) (s1 F s x δᵣ r₁ r₂ rxx)
           (φ≅₁ σ A s a₁ ra₁) (φ≅₂ σ A s a₂ ra₂) }

  ------------------------------------------------------------------
  -- wk, vz, t [σ], σ , t.

  flwk : {Γ : Cx} {A : TyS Γ} → FLC Γ → FLT A → FLS (wkˢ {Γ} {A})
  flwk {Γ} {A} C T = record
    { s0₁ = λ y δ r → ≅fst (c0₁ C) (t0₁ T) r
    ; s0₂ = λ y δ r → ≅fst (c0₂ C) (t0₂ T) r
    ; s1  = λ { (s , (_ , (a₁ , (a₂ , _)))) x {γ₁ , b₁} {γ₂ , b₂} δᵣ r₁ r₂ rxx →
                ≅fst (c1 C s γ₁ γ₂ (≅fst (c0₁ C) (t0₁ T) r₁) (≅fst (c0₂ C) (t0₂ T) r₂))
                     (λ x' γᵣ' r' → t1 T s x' a₁ a₂ γᵣ' b₁ b₂ (≅fst (c0₁ C) (t0₁ T) r₁) (≅fst (c0₂ C) (t0₂ T) r₂) r'
                                       (≅snd (c0₁ C) (t0₁ T) r₁) (≅snd (c0₂ C) (t0₂ T) r₂)) rxx } }

  flvz : {Γ : Cx} {A : TyS Γ} → FLC Γ → FLT A → FLTm (vzˢ {Γ} {A})
  flvz {Γ} {A} C T = record
    { m0₁ = λ y δ r → ≅snd (c0₁ C) (t0₁ T) r
    ; m0₂ = λ y δ r → ≅snd (c0₂ C) (t0₂ T) r
    ; m1  = λ { (s , (_ , (a₁ , (a₂ , _)))) x {γ₁ , b₁} {γ₂ , b₂} δᵣ r₁ r₂ rxx →
                ≅tr (≅sym (coe≅ _ _))
                    (≅snd (c1 C s γ₁ γ₂ (≅fst (c0₁ C) (t0₁ T) r₁) (≅fst (c0₂ C) (t0₂ T) r₂))
                          (λ x' γᵣ' r' → t1 T s x' a₁ a₂ γᵣ' b₁ b₂ (≅fst (c0₁ C) (t0₁ T) r₁) (≅fst (c0₂ C) (t0₂ T) r₂) r'
                                            (≅snd (c0₁ C) (t0₁ T) r₁) (≅snd (c0₂ C) (t0₂ T) r₂)) rxx) } }

  fltx : {Δ Γ : Cx} {A : TyS Γ} {t : TmS Γ A} {σ : SubS Δ Γ} → FLTm t → FLS σ → FLTm (_[_]tˢ {A = A} t σ)
  fltx {t = t} {σ} Ft F = record
    { m0₁ = λ y δ r → ≅tr (≅sym (coe≅ _ _)) (m0₁ Ft _ _ (s0₁ F y δ r))
    ; m0₂ = λ y δ r → ≅tr (≅sym (coe≅ _ _)) (m0₂ Ft _ _ (s0₂ F y δ r))
    ; m1  = λ s x {δ₁} {δ₂} δᵣ r₁ r₂ rxx →
        ≅tr (≅sym (coe≅ _ _)) (m1 Ft (Sms σ s) (Sm1 σ s x) (sR σ δ₁ δ₂ δᵣ) (sl₁ F s r₁) (sl₂ F s r₂) (s1 F s x δᵣ r₁ r₂ rxx)) }

  fl, : {Δ Γ : Cx} {A : TyS Γ} {σ : SubS Δ Γ} {t : TmS Δ (A [ σ ]ˢ)} → FLC Γ → FLT A → FLS σ → FLTm t
      → FLS (_,ˢ_ {A = A} σ t)
  fl, {Δ} {Γ} {A} {σ} {t} C T F Ft = record { s0₁ = s0₁' ; s0₂ = s0₂' ; s1 = s1' }
    where
      σt = _,ˢ_ {A = A} σ t
      s0₁' : (y : C0 Δ v₁) (δ : c₁ Δ) → y ≅ᶠ δ → Sm0 σt v₁ y ≅ᶠ s₁ σt δ
      s0₁' y δ r = ≅pair (c0₁ C) (t0₁ T) (s0₁ F y δ r) (≅tr (≅sym (coe≅ _ _)) (m0₁ Ft y δ r))
      s0₂' : (y : C0 Δ v₂) (δ : c₂ Δ) → y ≅ᶠ δ → Sm0 σt v₂ y ≅ᶠ s₂ σt δ
      s0₂' y δ r = ≅pair (c0₂ C) (t0₂ T) (s0₂ F y δ r) (≅tr (≅sym (coe≅ _ _)) (m0₂ Ft y δ r))
      q₁ : (s : C1s Δ) {δ : c₁ Δ} → lb₁ Δ s ≅ᶠ δ → lb₁ (Γ ▷ˢ A) (Sms σt s) ≅ᶠ s₁ σt δ
      q₁ s r = ≅tr (≅sym (≡≅ (lbm₁ σt s))) (s0₁' _ _ r)
      q₂ : (s : C1s Δ) {δ : c₂ Δ} → lb₂ Δ s ≅ᶠ δ → lb₂ (Γ ▷ˢ A) (Sms σt s) ≅ᶠ s₂ σt δ
      q₂ s r = ≅tr (≅sym (≡≅ (lbm₂ σt s))) (s0₂' _ _ r)
      s1' : (s : C1s Δ) (x : C1x Δ s) {δ₁ : c₁ Δ} {δ₂ : c₂ Δ} (δᵣ : cR Δ δ₁ δ₂)
          → lb₁ Δ s ≅ᶠ δ₁ → lb₂ Δ s ≅ᶠ δ₂ → x ≅ᶠ δᵣ → Sm1 σt s x ≅ᶠ sR σt δ₁ δ₂ δᵣ
      s1' s x δᵣ r₁ r₂ rxx =
        ≅pair (c1 C (Sms σ s) _ _ (≅fst (c0₁ C) (t0₁ T) (q₁ s r₁)) (≅fst (c0₂ C) (t0₂ T) (q₂ s r₂)))
              (λ x' γᵣ' r' → t1 T (Sms σ s) x' _ _ γᵣ' _ _ (≅fst (c0₁ C) (t0₁ T) (q₁ s r₁)) (≅fst (c0₂ C) (t0₂ T) (q₂ s r₂)) r'
                                (≅snd (c0₁ C) (t0₁ T) (q₁ s r₁)) (≅snd (c0₂ C) (t0₂ T) (q₂ s r₂)))
              (s1 F s x δᵣ r₁ r₂ rxx) (≅tr (≅sym (coe≅ _ _)) (m1 Ft s x δᵣ r₁ r₂ rxx))

  flεS : {Δ : Cx} → FLS (εSˢ {Δ})
  flεS = record { s0₁ = λ _ _ _ → ≅refl ; s0₂ = λ _ _ _ → ≅refl ; s1 = λ _ _ _ _ _ _ → ≅refl }

  flid : {Γ : Cx} → FLS (idˢ {Γ})
  flid = record { s0₁ = λ y δ r → r ; s0₂ = λ y δ r → r ; s1 = λ s x δᵣ r₁ r₂ rxx → rxx }

  fl∘ : {Θ Δ Γ : Cx} {σ : SubS Δ Γ} {τ : SubS Θ Δ} → FLS σ → FLS τ → FLS (σ ∘ˢ τ)
  fl∘ {σ = σ} {τ} Fσ Fτ = record
    { s0₁ = λ y δ r → s0₁ Fσ _ _ (s0₁ Fτ y δ r)
    ; s0₂ = λ y δ r → s0₂ Fσ _ _ (s0₂ Fτ y δ r)
    ; s1  = λ s x {δ₁} {δ₂} δᵣ r₁ r₂ rxx →
        s1 Fσ (Sms τ s) (Sm1 τ s x) (sR τ δ₁ δ₂ δᵣ) (sl₁ Fτ s r₁) (sl₂ Fτ s r₂) (s1 Fτ s x δᵣ r₁ r₂ rxx) }

  ------------------------------------------------------------------
  -- σ ↑: the skeleton map is ⟨mS σ , φ⟩, the label map ⟨mL σ , id⟩.

  fl↑ : {Δ Γ : Cx} {A : TyS Γ} {σ : SubS Δ Γ} → FLC Δ → FLC Γ → FLT A → FLS σ → FLS (_↑ˢ {A = A} σ)
  fl↑ {Δ} {Γ} {A} {σ} CΔ CΓ TA F = record
    { s0₁ = λ y δ r → ≅pair (c0₁ CΓ) (t0₁ TA) (s0₁ F _ _ (≅fst (c0₁ CΔ) (t0₁ TAσ) r)) (≅snd (c0₁ CΔ) (t0₁ TAσ) r)
    ; s0₂ = λ y δ r → ≅pair (c0₂ CΓ) (t0₂ TA) (s0₂ F _ _ (≅fst (c0₂ CΔ) (t0₂ TAσ) r)) (≅snd (c0₂ CΔ) (t0₂ TAσ) r)
    ; s1  = λ { (s , (_ , (a₁ , (a₂ , _)))) (x , aᵣ) {δ₁ , b₁} {δ₂ , b₂} (δᵣ , bᵣ) r₁ r₂ rxx →
        let e₁ = ≅fst (c0₁ CΔ) (t0₁ TAσ) r₁ ; e₂ = ≅fst (c0₂ CΔ) (t0₂ TAσ) r₂
            ea₁ = ≅snd (c0₁ CΔ) (t0₁ TAσ) r₁ ; ea₂ = ≅snd (c0₂ CΔ) (t0₂ TAσ) r₂
            P = c1 CΔ s δ₁ δ₂ e₁ e₂
            Q = λ x' γᵣ' rx' → t1 TAσ s x' a₁ a₂ γᵣ' b₁ b₂ e₁ e₂ rx' ea₁ ea₂
        in
        ≅pair (c1 CΓ (Sms σ s) _ _ (sl₁ F s e₁) (sl₂ F s e₂))
              (λ x' γᵣ' r' → t1 TA (Sms σ s) x' _ _ γᵣ' b₁ b₂ (sl₁ F s e₁) (sl₂ F s e₂) r' (φ≅₁ σ A s a₁ ea₁) (φ≅₂ σ A s a₂ ea₂))
              (s1 F s x δᵣ e₁ e₂ (≅fst P Q rxx)) (≅snd P Q rxx) } }
    where TAσ = fl[] {A = A} {σ = σ} TA F
