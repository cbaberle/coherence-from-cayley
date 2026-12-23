{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- A built edge closure has as labels coercions of the naturality values at
-- that edge and its vertices.
--
-- Over the data of a triangle of graphs (Readings.Step09.Fc's telescope),
-- the face closures f01, f02, f12 of a closure s3 at σ₂ with related labels
-- R and naturality values b… (no top; at e01, e02 no value at e12):
--
--   prV0, prV1, prE      an outer path of edge closures moves each label
--                        by a coercion (J);
--   FL.f01V0 … f12E      each label of a face closure is a coercion of
--                        the NatTri value at that vertex or edge: the
--                        level-2 coercion cP, dq₁'s coercion at level 1,
--                        dlab (a trG), and LyrN's coercion back along FL₁'s
--                        vertex and edge clauses;
--   To3, FL.f01R … f12R  the three labels of one edge, packed.
------------------------------------------------------------------------

module Cayley.Comparison.Cube.ContextWedges.Step02 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; _≡ᶠ_ ; reflᶠ ; Thᵉ ; done ; keep ; skip ; _⊙ᵉ_)
open import Cayley.Comparison.Model.OuterSigma using (fstᵉ ; sndᵉ)
open import Cayley.Comparison.Model.Contexts using (CTw ; DTw ; CS ; DSk ; module LvlR)
open import Cayley.Comparison.Model.Reindexing using (CoeOf ; cmk ; c-co ; c-∘ ; dlab-c)
open import Cayley.Comparison.Model.Nerve.Base using (module NvIx)
open NvIx using (e01 ; e02 ; e12)
open import Cayley.Comparison.Model.Nerve.Coercions using (TlmTy)
open import Cayley.Comparison.Naturality.Triangles.Generic using (Tri)
open import Cayley.Comparison.Model.Triangle.Model using (σ₂)
open import Cayley.Comparison.Model.Triangle.Statement using (module FL2)
open import Cayley.Comparison.Model.FaceRestriction.Step03 using (N2 ; N3)
import Cayley.Comparison.Cube.Readings.Step09 as Ly0
open import Cayley.Comparison.Cube.ContextWedges.Step01 using (labV0 ; labV1 ; labE ; coeV0₂ ; coeV1₂ ; coeE₂ ; coeV0₁ ; coeV1₁ ; Lab3 ; lab3 ; lV0 ; lV1 ; lE)

------------------------------------------------------------------------
-- An outer path of closures moves the labels by coercions.

module _ {d : ℕᵉ} (Γ : CTw N3 d) (A : DTw N3 Γ) (σ : Thᵉ N2 (suc d)) where

  prV0 : {u v : Σ (CS N3 Γ σ) (DSk N3 Γ A σ)} → u ≡ᶠ v → CoeOf (labV0 Γ A σ (fst v) (snd v)) (labV0 Γ A σ (fst u) (snd u))
  prV0 reflᶠ = cmk reflᶠ reflᶠ

  prV1 : {u v : Σ (CS N3 Γ σ) (DSk N3 Γ A σ)} → u ≡ᶠ v → CoeOf (labV1 Γ A σ (fst v) (snd v)) (labV1 Γ A σ (fst u) (snd u))
  prV1 reflᶠ = cmk reflᶠ reflᶠ

  prE : {u v : Σ (CS N3 Γ σ) (DSk N3 Γ A σ)} → u ≡ᶠ v → CoeOf (labE Γ A σ (fst v) (snd v)) (labE Γ A σ (fst u) (snd u))
  prE reflᶠ = cmk reflᶠ reflᶠ

-- The three labels of an edge skeleton as coercions of three values.
record To3 {d : ℕᵉ} (Γ : CTw N3 d) (A : DTw N3 Γ) (σ : Thᵉ N2 (suc d)) (s : CS N3 Γ σ) (r : DSk N3 Γ A σ s)
           {B0 B1 BE : Set} (v0 : B0) (v1 : B1) (ve : BE) : SSet₁ where
  constructor to3
  field
    tV0 : CoeOf (labV0 Γ A σ s r) v0
    tV1 : CoeOf (labV1 Γ A σ s r) v1
    tE  : CoeOf (labE Γ A σ s r) ve
open To3 public

module _ {d d' : ℕᵉ} {Γ : CTw N3 d} {A : DTw N3 Γ} {σ : Thᵉ N2 (suc d)} {s : CS N3 Γ σ} {r : DSk N3 Γ A σ s}
         {Γ' : CTw N3 d'} {A' : DTw N3 Γ'} {σ' : Thᵉ N2 (suc d')} {s' : CS N3 Γ' σ'} {r' : DSk N3 Γ' A' σ' s'} where

  -- composition
  c3 : {B0 B1 BE : Set} {v0 : B0} {v1 : B1} {ve : BE}
     → Lab3 Γ A σ s r Γ' A' σ' s' r' → To3 Γ' A' σ' s' r' v0 v1 ve → To3 Γ A σ s r v0 v1 ve
  c3 L T = to3 (c-∘ (lV0 L) (tV0 T)) (c-∘ (lV1 L) (tV1 T)) (c-∘ (lE L) (tE T))

  c33 : {d'' : ℕᵉ} {Γ'' : CTw N3 d''} {A'' : DTw N3 Γ''} {σ'' : Thᵉ N2 (suc d'')} {s'' : CS N3 Γ'' σ''} {r'' : DSk N3 Γ'' A'' σ'' s''}
      → Lab3 Γ A σ s r Γ' A' σ' s' r' → Lab3 Γ' A' σ' s' r' Γ'' A'' σ'' s'' r'' → Lab3 Γ A σ s r Γ'' A'' σ'' s'' r''
  c33 L M = lab3 (c-∘ (lV0 L) (lV0 M)) (c-∘ (lV1 L) (lV1 M)) (c-∘ (lE L) (lE M))

-- all three along an outer path of closures
prAll : {d : ℕᵉ} (Γ : CTw N3 d) (A : DTw N3 Γ) (σ : Thᵉ N2 (suc d)) {u v : Σ (CS N3 Γ σ) (DSk N3 Γ A σ)} → u ≡ᶠ v
      → Lab3 Γ A σ (fst v) (snd v) Γ A σ (fst u) (snd u)
prAll Γ A σ P = lab3 (prV0 Γ A σ P) (prV1 Γ A σ P) (prE Γ A σ P)

------------------------------------------------------------------------
-- The face closures' labels, over FL₂'s abstract data.

module Fc {Ob₁ Ob₂ Ob₃ : Set} (ι₁ : Ob₁ → Ob₂) (ι₂ : Ob₂ → Ob₃)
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
  module L0 = Ly0.Fc ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm

  module FL {Γ : Cx} {A : TyS Γ} (C : FLC Γ) (T : FLT A) (s3 : CS N3 (cM Γ) σ₂)
            {γ₁ : c₁ Γ} {γ₂ : c₂ Γ} {γ₃ : c₃ Γ} {γ₁₂ : c₁₂ Γ γ₁ γ₂} {γ₂₃ : c₂₃ Γ γ₂ γ₃} {γ₁₃ : c₁₃ Γ γ₁ γ₃}
            (R : CR Γ (LvlR.dec (sndᵉ (cM Γ)) σ₂ s3) γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃)
            (b₁ : t₁ A γ₁) (b₂ : t₂ A γ₂) (b₃ : t₃ A γ₃) where

    private
      sk2 = LvlR.dec (sndᵉ (cM Γ)) σ₂ s3
      sk1 = LvlR.dec (sndᵉ (fstᵉ (cM Γ))) σ₂ sk2
      Γ₂ = fstᵉ (cM Γ)
      Γ₁ = fstᵉ (fstᵉ (cM Γ))
      A₂ = fstᵉ (tM A)
      A₁ = fstᵉ (fstᵉ (tM A))
      module F = L0.Fces {Γ} {A} C T s3 R b₁ b₂ b₃
      module N = L0.LyrN {Γ} {A} C T {sk2} {γ₁} {γ₂} {γ₃} {γ₁₂} {γ₂₃} {γ₁₃} R {b₁} {b₂} {b₃}

    -- the edge (0,1): vertices 1, 2 and the value at (1,2)
    f01V0 : (b₁₂ : t₁₂ A γ₁ γ₂ γ₁₂ b₁ b₂) (b₁₃ : t₁₃ A γ₁ γ₃ γ₁₃ b₁ b₃)
          → CoeOf (labV0 (cM Γ) (tM A) (σ₂ ⊙ᵉ e01) (fst (F.f01 b₁₂ b₁₃)) (snd (F.f01 b₁₂ b₁₃))) b₁
    f01V0 b₁₂ b₁₃ =
      c-∘ (coeV0₂ Γ₂ A₂ _ _) (c-∘ (coeV0₁ Γ₁ A₁ _ _)
        (c-∘ (dlab-c zero Γ₁ (fstᵉ A₁) (sndᵉ A₁) σ₂ e01 (keep (skip done)) sk1 _ _) (c-co _ _)))

    f01V1 : (b₁₂ : t₁₂ A γ₁ γ₂ γ₁₂ b₁ b₂) (b₁₃ : t₁₃ A γ₁ γ₃ γ₁₃ b₁ b₃)
          → CoeOf (labV1 (cM Γ) (tM A) (σ₂ ⊙ᵉ e01) (fst (F.f01 b₁₂ b₁₃)) (snd (F.f01 b₁₂ b₁₃))) b₂
    f01V1 b₁₂ b₁₃ =
      c-∘ (coeV1₂ Γ₂ A₂ _ _) (c-∘ (coeV1₁ Γ₁ A₁ _ _)
        (c-∘ (dlab-c zero Γ₁ (fstᵉ A₁) (sndᵉ A₁) σ₂ e01 (skip (keep done)) sk1 _ _) (c-co _ _)))

    f01E : (b₁₂ : t₁₂ A γ₁ γ₂ γ₁₂ b₁ b₂) (b₁₃ : t₁₃ A γ₁ γ₃ γ₁₃ b₁ b₃)
         → CoeOf (labE (cM Γ) (tM A) (σ₂ ⊙ᵉ e01) (fst (F.f01 b₁₂ b₁₃)) (snd (F.f01 b₁₂ b₁₃))) b₁₂
    f01E b₁₂ b₁₃ =
      c-∘ (coeE₂ Γ₂ A₂ _ _) (c-∘ (dlab-c (suc zero) Γ₂ A₁ (sndᵉ A₂) σ₂ e01 (keep (keep done)) sk2 N.q₀ _) (c-co _ _))

    -- the edge (0,2): vertices 1, 3 and the value at (1,3)
    f02V0 : (b₁₂ : t₁₂ A γ₁ γ₂ γ₁₂ b₁ b₂) (b₁₃ : t₁₃ A γ₁ γ₃ γ₁₃ b₁ b₃)
          → CoeOf (labV0 (cM Γ) (tM A) (σ₂ ⊙ᵉ e02) (fst (F.f02 b₁₂ b₁₃)) (snd (F.f02 b₁₂ b₁₃))) b₁
    f02V0 b₁₂ b₁₃ =
      c-∘ (coeV0₂ Γ₂ A₂ _ _) (c-∘ (coeV0₁ Γ₁ A₁ _ _)
        (c-∘ (dlab-c zero Γ₁ (fstᵉ A₁) (sndᵉ A₁) σ₂ e02 (keep (skip done)) sk1 _ _) (c-co _ _)))

    f02V1 : (b₁₂ : t₁₂ A γ₁ γ₂ γ₁₂ b₁ b₂) (b₁₃ : t₁₃ A γ₁ γ₃ γ₁₃ b₁ b₃)
          → CoeOf (labV1 (cM Γ) (tM A) (σ₂ ⊙ᵉ e02) (fst (F.f02 b₁₂ b₁₃)) (snd (F.f02 b₁₂ b₁₃))) b₃
    f02V1 b₁₂ b₁₃ =
      c-∘ (coeV1₂ Γ₂ A₂ _ _) (c-∘ (coeV1₁ Γ₁ A₁ _ _)
        (c-∘ (dlab-c zero Γ₁ (fstᵉ A₁) (sndᵉ A₁) σ₂ e02 (skip (keep done)) sk1 _ _) (c-co _ _)))

    f02E : (b₁₂ : t₁₂ A γ₁ γ₂ γ₁₂ b₁ b₂) (b₁₃ : t₁₃ A γ₁ γ₃ γ₁₃ b₁ b₃)
         → CoeOf (labE (cM Γ) (tM A) (σ₂ ⊙ᵉ e02) (fst (F.f02 b₁₂ b₁₃)) (snd (F.f02 b₁₂ b₁₃))) b₁₃
    f02E b₁₂ b₁₃ =
      c-∘ (coeE₂ Γ₂ A₂ _ _) (c-∘ (dlab-c (suc zero) Γ₂ A₁ (sndᵉ A₂) σ₂ e02 (keep (keep done)) sk2 N.q₀ _) (c-co _ _))

    -- the edge (1,2): vertices 2, 3 and the value at (2,3)
    f12V0 : (b₂₃ : t₂₃ A γ₂ γ₃ γ₂₃ b₂ b₃)
          → CoeOf (labV0 (cM Γ) (tM A) (σ₂ ⊙ᵉ e12) (fst (F.f12 b₂₃)) (snd (F.f12 b₂₃))) b₂
    f12V0 b₂₃ =
      c-∘ (coeV0₂ Γ₂ A₂ _ _) (c-∘ (coeV0₁ Γ₁ A₁ _ _)
        (c-∘ (dlab-c zero Γ₁ (fstᵉ A₁) (sndᵉ A₁) σ₂ e12 (keep (skip done)) sk1 _ _) (c-co _ _)))

    f12V1 : (b₂₃ : t₂₃ A γ₂ γ₃ γ₂₃ b₂ b₃)
          → CoeOf (labV1 (cM Γ) (tM A) (σ₂ ⊙ᵉ e12) (fst (F.f12 b₂₃)) (snd (F.f12 b₂₃))) b₃
    f12V1 b₂₃ =
      c-∘ (coeV1₂ Γ₂ A₂ _ _) (c-∘ (coeV1₁ Γ₁ A₁ _ _)
        (c-∘ (dlab-c zero Γ₁ (fstᵉ A₁) (sndᵉ A₁) σ₂ e12 (skip (keep done)) sk1 _ _) (c-co _ _)))

    f12E : (b₂₃ : t₂₃ A γ₂ γ₃ γ₂₃ b₂ b₃)
         → CoeOf (labE (cM Γ) (tM A) (σ₂ ⊙ᵉ e12) (fst (F.f12 b₂₃)) (snd (F.f12 b₂₃))) b₂₃
    f12E b₂₃ =
      c-∘ (coeE₂ Γ₂ A₂ _ _) (c-∘ (dlab-c (suc zero) Γ₂ A₁ (sndᵉ A₂) σ₂ e12 (keep (keep done)) sk2 N.q₀ _) (c-co _ _))

    f01R : (b₁₂ : t₁₂ A γ₁ γ₂ γ₁₂ b₁ b₂) (b₁₃ : t₁₃ A γ₁ γ₃ γ₁₃ b₁ b₃)
         → To3 (cM Γ) (tM A) (σ₂ ⊙ᵉ e01) (fst (F.f01 b₁₂ b₁₃)) (snd (F.f01 b₁₂ b₁₃)) b₁ b₂ b₁₂
    f01R b₁₂ b₁₃ = to3 (f01V0 b₁₂ b₁₃) (f01V1 b₁₂ b₁₃) (f01E b₁₂ b₁₃)

    f02R : (b₁₂ : t₁₂ A γ₁ γ₂ γ₁₂ b₁ b₂) (b₁₃ : t₁₃ A γ₁ γ₃ γ₁₃ b₁ b₃)
         → To3 (cM Γ) (tM A) (σ₂ ⊙ᵉ e02) (fst (F.f02 b₁₂ b₁₃)) (snd (F.f02 b₁₂ b₁₃)) b₁ b₃ b₁₃
    f02R b₁₂ b₁₃ = to3 (f02V0 b₁₂ b₁₃) (f02V1 b₁₂ b₁₃) (f02E b₁₂ b₁₃)

    f12R : (b₂₃ : t₂₃ A γ₂ γ₃ γ₂₃ b₂ b₃)
         → To3 (cM Γ) (tM A) (σ₂ ⊙ᵉ e12) (fst (F.f12 b₂₃)) (snd (F.f12 b₂₃)) b₂ b₃ b₂₃
    f12R b₂₃ = to3 (f12V0 b₂₃) (f12V1 b₂₃) (f12E b₂₃)
