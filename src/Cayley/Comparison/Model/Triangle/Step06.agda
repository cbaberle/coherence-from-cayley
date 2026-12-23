{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- At the triangle, substitutions, and their action on types and terms, mean
-- the same in the model as in the ternary relation.
--
-- The clauses are A [σ], wk, vz, t [σ], σ , t, ε, id, and σ ∘ τ; σ ↑ is
-- Step13.  Their edge parts are Step03 at the three edges.
--
--   mvl, mel   the vertex and edge labels of a mapped triangle closure
--              are the vertex and edge maps at the closure's (mS-dec and
--              mL-lab; at the edges along the closure map's restriction
--              path, as RxStep's pp);
--   mCR        hence related labels map to related labels;
--   mVR        the boundary of a reindexed type moved by φ has the
--              boundary's values up to coercions (φL-c at both levels,
--              and the closure coercion of RxStep's φ₁, pc…).
------------------------------------------------------------------------

module Cayley.Comparison.Model.Triangle.Step06 where

open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
open import Agda.Builtin.Unit
open import Cayley.Comparison.DependentSide.Tower using (zero ; _≡ᶠ_ ; reflᶠ ; symᶠ ; trᶠ ; apᶠ ; coeᶠ ; reflᵉ ; Thᵉ ; _⊙ᵉ_)
open import Cayley.Comparison.Model.OuterTransport using (trᵉ ; trF)
open import Cayley.Comparison.Model.OuterSigma using (fstᵉ ; sndᵉ)
open import Cayley.Comparison.Model.Contexts using (CS ; res ; DSk ; module LvlR)
open import Cayley.Comparison.Model.Reindexing using (module LvlM ; module RxStep ; rx ; φ ; φ-nat)
open import Cayley.Comparison.Model.Nerve.Base using (module NvIx)
open NvIx
open import Cayley.Comparison.Model.Nerve.Coercions using (TlmTy)
open import Cayley.Comparison.Naturality.Triangles.Generic using (Tri)
open import Cayley.Comparison.Model.Triangle.Generic
open import Cayley.Comparison.Model.Triangle.Model using (v0 ; v1 ; v2 ; σ₂)
open import Cayley.Comparison.Model.Triangle.Statement
import Cayley.Comparison.Model.Triangle.Step03 as ESb

module FL2S1 {Ob₁ Ob₂ Ob₃ : Set} (ι₁ : Ob₁ → Ob₂) (ι₂ : Ob₂ → Ob₃)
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
  module S01 = ESb.FLS1 ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm e01
  module S12 = ESb.FLS1 ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm e12
  module S02 = ESb.FLS1 ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm e02

  -- A transport along a reflexive index path is a coercion.
  trF≅ : {I : SSet} {S : I → Set} (F : (i : I) → S i → Set) {i : I} {s t : S i} (p : trᵉ S reflᵉ s ≡ᶠ t) (x : F i s)
       → trF F reflᵉ p x ≅ᶠ x
  trF≅ F reflᶠ x = hᶠ reflᶠ reflᶠ

  ----------------------------------------------------------------------
  -- The vertex and edge labels of a mapped triangle closure.

  module _ {Δ Γ : Cx} (σ : SubS Δ Γ) (s : C2s Δ) where

    mvl : (v : Thᵉ ₑ1 ₑ3) → vl Γ (Sm2s σ s) v ≡ᶠ LvlM.mL (sndᵉ (fstᵉ (fstᵉ (sM σ)))) (σ₂ ⊙ᵉ v) tt (vl Δ s v)
    mvl v = trᶠ (apᶠ (λ c → LvlR.lab (sndᵉ (fstᵉ (fstᵉ (cM Γ)))) σ₂ c v) (LvlM.mS-dec (sndᵉ (fstᵉ (sM σ))) σ₂ s))
                (symᶠ (LvlM.mL-lab (sndᵉ (fstᵉ (fstᵉ (sM σ)))) σ₂ (dk Δ s) v reflᶠ))

    pe : (e : Thᵉ ₑ2 ₑ3) → _
    pe e = trᶠ (LvlM.mS-res (sndᵉ (fstᵉ (fstᵉ (sM σ)))) σ₂ e (dk Δ s))
               (apᶠ (res ₑ1 (fstᵉ (fstᵉ (cM Γ))) σ₂ e) (symᶠ (LvlM.mS-dec (sndᵉ (fstᵉ (sM σ))) σ₂ s)))

    mel : (e : Thᵉ ₑ2 ₑ3) → el Γ (Sm2s σ s) e ≅ᶠ LvlM.mL (sndᵉ (fstᵉ (sM σ))) (σ₂ ⊙ᵉ e) (rs Δ s e) (el Δ s e)
    mel e = ≅tr (≅sym (≡≅ (LvlM.mL-lab (sndᵉ (fstᵉ (sM σ))) σ₂ s e (pe e)))) (trF≅ _ (pe e) _)

  mCRe : {Δ Γ : Cx} {σ : SubS Δ Γ} → E01.FLS (πs01 σ) → E12.FLS (πs12 σ) → E02.FLS (πs02 σ) → (s : C2s Δ)
         {δ₁ : c₁ Δ} {δ₂ : c₂ Δ} {δ₃ : c₃ Δ} {δ₁₂ : c₁₂ Δ δ₁ δ₂} {δ₂₃ : c₂₃ Δ δ₂ δ₃} {δ₁₃ : c₁₃ Δ δ₁ δ₃}
       → CR Δ s δ₁ δ₂ δ₃ δ₁₂ δ₂₃ δ₁₃
       → CR Γ (Sm2s σ s) (s₁ σ δ₁) (s₂ σ δ₂) (s₃ σ δ₃) (s₁₂ σ δ₁ δ₂ δ₁₂) (s₂₃ σ δ₂ δ₃ δ₂₃) (s₁₃ σ δ₁ δ₃ δ₁₃)
  mCRe {Δ} {Γ} {σ} F01 F12 F02 s R =
    cr (≅tr (≡≅ (mvl σ s v0)) (E01.s0₁ F01 _ _ (r₁ R)))
       (≅tr (≡≅ (mvl σ s v1)) (E01.s0₂ F01 _ _ (r₂ R)))
       (≅tr (≡≅ (mvl σ s v2)) (E12.s0₂ F12 _ _ (r₃ R)))
       (≅tr (mel σ s e01) (E01.s1 F01 (rs Δ s e01) (el Δ s e01) _ (ρ01₁ {Δ} {s} (r₁ R)) (ρ01₂ {Δ} {s} (r₂ R)) (r₁₂ R)))
       (≅tr (mel σ s e12) (E12.s1 F12 (rs Δ s e12) (el Δ s e12) _ (ρ12₁ {Δ} {s} (r₂ R)) (ρ12₂ {Δ} {s} (r₃ R)) (r₂₃ R)))
       (≅tr (mel σ s e02) (E02.s1 F02 (rs Δ s e02) (el Δ s e02) _ (ρ02₁ {Δ} {s} (r₁ R)) (ρ02₂ {Δ} {s} (r₃ R)) (r₁₃ R)))

  mCR : {Δ Γ : Cx} {σ : SubS Δ Γ} → FLS σ → (s : C2s Δ)
        {δ₁ : c₁ Δ} {δ₂ : c₂ Δ} {δ₃ : c₃ Δ} {δ₁₂ : c₁₂ Δ δ₁ δ₂} {δ₂₃ : c₂₃ Δ δ₂ δ₃} {δ₁₃ : c₁₃ Δ δ₁ δ₃}
      → CR Δ s δ₁ δ₂ δ₃ δ₁₂ δ₂₃ δ₁₃
      → CR Γ (Sm2s σ s) (s₁ σ δ₁) (s₂ σ δ₂) (s₃ σ δ₃) (s₁₂ σ δ₁ δ₂ δ₁₂) (s₂₃ σ δ₂ δ₃ δ₂₃) (s₁₃ σ δ₁ δ₃ δ₁₃)
  mCR {σ = σ} F s R = mCRe {σ = σ} (s01 F) (s12 F) (s02 F) s R

  ----------------------------------------------------------------------
  -- The boundary of a reindexed type, moved by φ.

  module _ {Γ : Cx} (A : TyS Γ) {c c' : CS ₑ1 (fstᵉ (fstᵉ (cM Γ))) σ₂} where
    private
      F : CS ₑ1 (fstᵉ (fstᵉ (cM Γ))) σ₂ → Set
      F = DSk ₑ1 (fstᵉ (fstᵉ (cM Γ))) (fstᵉ (fstᵉ (tM A))) σ₂

    pc₀ : (p : c ≡ᶠ c') (X : F c) → fst (snd (coeᶠ (apᶠ F p) X)) ≅ᶠ fst (snd X)
    pc₀ reflᶠ X = ≅refl
    pc₁ : (p : c ≡ᶠ c') (X : F c) → fst (snd (snd (coeᶠ (apᶠ F p) X))) ≅ᶠ fst (snd (snd X))
    pc₁ reflᶠ X = ≅refl
    pc₂ : (p : c ≡ᶠ c') (X : F c) → fst (snd (snd (snd (coeᶠ (apᶠ F p) X)))) ≅ᶠ fst (snd (snd (snd X)))
    pc₂ reflᶠ X = ≅refl

  module _ {Δ Γ : Cx} (σ : SubS Δ Γ) (A : TyS Γ) (s : C2s Δ) (q : D2 (A [ σ ]ˢ) s) where
    φq : D2 A (Sm2s σ s)
    φq = φ ₑ2 (fstᵉ (sM σ)) (fstᵉ (tM A)) σ₂ s q

    private
      cv : (v : Thᵉ ₑ1 ₑ3) (z : _) {B : Set} {b : B} → z ≅ᶠ b
         → RxStep.φL zero (rx zero) (φ zero) (φ-nat zero) (fstᵉ (fstᵉ (sM σ))) (fstᵉ (fstᵉ (tM A))) σ₂ (dk Δ s) tt v z ≅ᶠ b
      cv v z r = ≅tr (≅sym (co≅ (RxStep.φL-c zero (rx zero) (φ zero) (φ-nat zero) (fstᵉ (fstᵉ (sM σ))) (fstᵉ (fstᵉ (tM A)))
                                                σ₂ (dk Δ s) tt v z))) r
      ce : (e : Thᵉ ₑ2 ₑ3) (z : _) {B : Set} {b : B} → z ≅ᶠ b
         → RxStep.φL ₑ1 (rx ₑ1) (φ ₑ1) (φ-nat ₑ1) (fstᵉ (sM σ)) (fstᵉ (tM A)) σ₂ s (fst q) e z ≅ᶠ b
      ce e z r = ≅tr (≅sym (co≅ (RxStep.φL-c ₑ1 (rx ₑ1) (φ ₑ1) (φ-nat ₑ1) (fstᵉ (sM σ)) (fstᵉ (tM A))
                                             σ₂ s (fst q) e z))) r

    mVR : {δ₁ : c₁ Δ} {δ₂ : c₂ Δ} {δ₃ : c₃ Δ} {δ₁₂ : c₁₂ Δ δ₁ δ₂} {δ₂₃ : c₂₃ Δ δ₂ δ₃} {δ₁₃ : c₁₃ Δ δ₁ δ₃}
          {b₁ : t₁ A (s₁ σ δ₁)} {b₂ : t₂ A (s₂ σ δ₂)} {b₃ : t₃ A (s₃ σ δ₃)}
          {b₁₂ : t₁₂ A (s₁ σ δ₁) (s₂ σ δ₂) (s₁₂ σ δ₁ δ₂ δ₁₂) b₁ b₂} {b₂₃ : t₂₃ A (s₂ σ δ₂) (s₃ σ δ₃) (s₂₃ σ δ₂ δ₃ δ₂₃) b₂ b₃}
          {b₁₃ : t₁₃ A (s₁ σ δ₁) (s₃ σ δ₃) (s₁₃ σ δ₁ δ₃ δ₁₃) b₁ b₃}
        → VR (A [ σ ]ˢ) s q {δ₁} {δ₂} {δ₃} {δ₁₂} {δ₂₃} {δ₁₃} b₁ b₂ b₃ b₁₂ b₂₃ b₁₃
        → VR A (Sm2s σ s) φq {s₁ σ δ₁} {s₂ σ δ₂} {s₃ σ δ₃} {s₁₂ σ δ₁ δ₂ δ₁₂} {s₂₃ σ δ₂ δ₃ δ₂₃} {s₁₃ σ δ₁ δ₃ δ₁₃}
             b₁ b₂ b₃ b₁₂ b₂₃ b₁₃
    mVR V = vr (≅tr (pc₀ A _ _) (cv v0 _ (u₁ V))) (≅tr (pc₁ A _ _) (cv v1 _ (u₂ V))) (≅tr (pc₂ A _ _) (cv v2 _ (u₃ V)))
               (ce e01 _ (u₁₂ V)) (ce e12 _ (u₂₃ V)) (ce e02 _ (u₁₃ V))

  ----------------------------------------------------------------------
  -- The clauses.

  fl[] : {Δ Γ : Cx} {A : TyS Γ} {σ : SubS Δ Γ} → FLT A → FLS σ → FLT (A [ σ ]ˢ)
  fl[] {Δ} {Γ} {A} {σ} TA F = record
    { t01 = S01.fl[] (t01 TA) (s01 F)
    ; t12 = S12.fl[] (t12 TA) (s12 F)
    ; t02 = S02.fl[] (t02 TA) (s02 F)
    ; t2  = λ s x q δᵀ R rx V →
        t2 TA (Sm2s σ s) (Sm2 σ s x) (φq σ A s q) (sT σ _ _ _ _ _ _ δᵀ) (mCR F s R) (s2 F s x δᵀ R rx) (mVR σ A s q V) }

  flwk : {Γ : Cx} {A : TyS Γ} → FLC Γ → FLT A → FLS (wkˢ {Γ} {A})
  flwk {Γ} {A} C T = record
    { s01 = S01.flwk (c01 C) (t01 T)
    ; s12 = S12.flwk (c12 C) (t12 T)
    ; s02 = S02.flwk (c02 C) (t02 T)
    ; s2  = λ { (s , q) x (γᵀ , bᵀ) R rxx →
                ≅fst (c2 C s (Split.RΓ C T R)) (λ x' γᵀ' r' → t2 T s x' q γᵀ' (Split.RΓ C T R) r' (Split.VA C T R)) rxx } }

  flvz : {Γ : Cx} {A : TyS Γ} → FLC Γ → FLT A → FLTm (vzˢ {Γ} {A})
  flvz {Γ} {A} C T = record
    { m01 = S01.flvz (c01 C) (t01 T)
    ; m12 = S12.flvz (c12 C) (t12 T)
    ; m02 = S02.flvz (c02 C) (t02 T)
    ; m2  = λ { (s , q) x (γᵀ , bᵀ) R rxx →
                ≅tr (≅sym (coe≅ _ _))
                    (≅snd (c2 C s (Split.RΓ C T R)) (λ x' γᵀ' r' → t2 T s x' q γᵀ' (Split.RΓ C T R) r' (Split.VA C T R)) rxx) } }

  fltx : {Δ Γ : Cx} {A : TyS Γ} {t : TmS Γ A} {σ : SubS Δ Γ} → FLTm t → FLS σ → FLTm (_[_]tˢ {A = A} t σ)
  fltx {t = t} {σ} Ft F = record
    { m01 = S01.fltx (m01 Ft) (s01 F)
    ; m12 = S12.fltx (m12 Ft) (s12 F)
    ; m02 = S02.fltx (m02 Ft) (s02 F)
    ; m2  = λ s x δᵀ R rx →
        ≅tr (≅sym (coe≅ _ _)) (m2 Ft (Sm2s σ s) (Sm2 σ s x) (sT σ _ _ _ _ _ _ δᵀ) (mCR F s R) (s2 F s x δᵀ R rx)) }

  flεS : {Δ : Cx} → FLS (εSˢ {Δ})
  flεS = record { s01 = S01.flεS ; s12 = S12.flεS ; s02 = S02.flεS ; s2 = λ _ _ _ _ _ → ≅refl }

  flid : {Γ : Cx} → FLS (idˢ {Γ})
  flid = record { s01 = S01.flid ; s12 = S12.flid ; s02 = S02.flid ; s2 = λ s x δᵀ R rx → rx }

  fl∘ : {Θ Δ Γ : Cx} {σ : SubS Δ Γ} {τ : SubS Θ Δ} → FLS σ → FLS τ → FLS (σ ∘ˢ τ)
  fl∘ {σ = σ} {τ} Fσ Fτ = record
    { s01 = S01.fl∘ (s01 Fσ) (s01 Fτ)
    ; s12 = S12.fl∘ (s12 Fσ) (s12 Fτ)
    ; s02 = S02.fl∘ (s02 Fσ) (s02 Fτ)
    ; s2  = λ s x δᵀ R rx →
        s2 Fσ (Sm2s τ s) (Sm2 τ s x) (sT τ _ _ _ _ _ _ δᵀ) (mCR Fτ s R) (s2 Fτ s x δᵀ R rx) }

  fl, : {Δ Γ : Cx} {A : TyS Γ} {σ : SubS Δ Γ} {t : TmS Δ (A [ σ ]ˢ)} → FLC Γ → FLT A → FLS σ → FLTm t
      → FLS (_,ˢ_ {A = A} σ t)
  fl, {Δ} {Γ} {A} {σ} {t} C T F Ft = record
    { s01 = F01 ; s12 = F12 ; s02 = F02
    ; s2  = λ s x δᵀ R rx →
        let R' = mCRe {σ = _,ˢ_ {A = A} σ t} F01 F12 F02 s R in
        ≅pair (c2 C (Sm2s σ s) (Split.RΓ C T R'))
              (λ x' γᵀ' r' → t2 T (Sm2s σ s) x' _ γᵀ' (Split.RΓ C T R') r' (Split.VA C T R'))
              (s2 F s x δᵀ R rx) (≅tr (≅sym (coe≅ _ _)) (m2 Ft s x δᵀ R rx)) }
    where
      F01 = S01.fl, (c01 C) (t01 T) (s01 F) (m01 Ft)
      F12 = S12.fl, (c12 C) (t12 T) (s12 F) (m12 Ft)
      F02 = S02.fl, (c02 C) (t02 T) (s02 F) (m02 Ft)
