{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- Naturality data over a triangle of graphs give a closure of the simplicial
-- model at that triangle, built one context extension at a time.
--
-- At a triangle, the model's cells are the cells of the ternary naturality
-- relation (Model.Triangle, FL₂), as equalities of types.  Here the values
-- of the relation are carried back along those equalities: first at the
-- vertices, then at the edges, and then at the triangle.  Step04 recurses
-- over the contexts of the language.
--
-- Over FL₂'s semantic data (Triangle.Statement.FL2):
--
--   Lyr        at a type A over Γ, with FL₂'s clauses C : FLC Γ,
--              T : FLT A, a closure s : C2s Γ with related labels
--              R : CR Γ s γ…, and NatTri values b₁ b₂ b₃, b₁₂ b₂₃ b₁₃:
--              the vertex values a₁ a₂ a₃ (the b's coerced back along
--              FL₁'s vertex clauses t0₁/t0₂, at e01, e01, e12, as
--              Split), the vertex part q₀, the edge values x₁₂ x₂₃ x₁₃
--              (coerced back along FL₁'s edge clauses t1 at the
--              restrictions of q₀ to the edges: EdgeT.Q01–Q02 restated
--              over the vertex part, the restricted vertex values being
--              dlab-coercions, trG≅), the boundary q : D2 A s and
--              V : VR A s q b…;
--   IdR, IdD   restriction along the closed triangle's identity σ₂
--              (where a full closure's top label lies): CR and VR
--              survive it (lab-res, dec-res, Pth; dlab, dq₁ by pc);
--   Bld        a builder for Γ: from NatTri context data γ₁ … γᵀ, a
--              full closure pt : CS ₑ3 (cM Γ) σ₂ with CR at its lower
--              part (ptR) and its top label related to γᵀ (ptX);
--   bε, b▷     the builder at εˢ, and at Γ ▷ˢ A from Γ's, given FLC Γ
--              and FLT A (Step: the boundary by Lyr, the top label by
--              FL₂'s triangle clause t2 at the restriction along σ₂).
------------------------------------------------------------------------

module Cayley.Comparison.Cube.Readings.Step01 where

open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
open import Agda.Builtin.Unit
open import Cayley.Comparison.DependentSide.Tower using (_≡ᶠ_ ; reflᶠ ; symᶠ ; apᶠ ; coeᶠ ; Thᵉ ; _⊙ᵉ_ ; ⊙ᵉ-assoc)
open import Cayley.Comparison.Model.OuterSigma using (fstᵉ ; sndᵉ)
open import Cayley.Comparison.Model.OuterTransport using (symᵉ ; _∙ᶠ_)
open import Cayley.Comparison.Model.Contexts using (CS ; res ; DSk ; dres ; Pth ; module LvlR)
open import Cayley.Comparison.Model.Reindexing using (c-trF)
open import Cayley.Comparison.Model.Nerve.Base using (module NvIx)
open NvIx
open import Cayley.Comparison.Model.Nerve.Coercions using (TlmTy)
open import Cayley.Comparison.Naturality.Triangles.Generic using (Tri)
open import Cayley.Comparison.Model.Triangle.Generic
open import Cayley.Comparison.Model.Triangle.Model using (v0 ; v1 ; v2 ; σ₂)
open import Cayley.Comparison.Model.Triangle.Statement using (module FL2)

-- A projection of a coerced dependent value is related to the original.
pc : {C : Set} (D B : C → Set) (f : (c : C) → D c → B c) {a b : C} (P : a ≡ᶠ b) (z : D a)
   → f b (coeᶠ (apᶠ D P) z) ≅ᶠ f a z
pc D B f reflᶠ z = ≅refl

module Bd {Ob₁ Ob₂ Ob₃ : Set} (ι₁ : Ob₁ → Ob₂) (ι₂ : Ob₂ → Ob₃)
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

  module Lyr {Γ : Cx} {A : TyS Γ} (C : FLC Γ) (T : FLT A) {s : C2s Γ}
             {γ₁ : c₁ Γ} {γ₂ : c₂ Γ} {γ₃ : c₃ Γ} {γ₁₂ : c₁₂ Γ γ₁ γ₂} {γ₂₃ : c₂₃ Γ γ₂ γ₃} {γ₁₃ : c₁₃ Γ γ₁ γ₃}
             (R : CR Γ s γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃)
             {b₁ : t₁ A γ₁} {b₂ : t₂ A γ₂} {b₃ : t₃ A γ₃}
             (b₁₂ : t₁₂ A γ₁ γ₂ γ₁₂ b₁ b₂) (b₂₃ : t₂₃ A γ₂ γ₃ γ₂₃ b₂ b₃) (b₁₃ : t₁₃ A γ₁ γ₃ γ₁₃ b₁ b₃) where

    -- The vertex layer.
    PV₁ = E01.t0₁ (t01 T) (vl Γ s v0) γ₁ (r₁ R)
    PV₂ = E01.t0₂ (t01 T) (vl Γ s v1) γ₂ (r₂ R)
    PV₃ = E12.t0₂ (t12 T) (vl Γ s v2) γ₃ (r₃ R)

    a₁ = coeᶠ (symᶠ PV₁) b₁
    a₂ = coeᶠ (symᶠ PV₂) b₂
    a₃ = coeᶠ (symᶠ PV₃) b₃

    ra₁ : a₁ ≅ᶠ b₁
    ra₁ = ≅sym (coe≅ (symᶠ PV₁) b₁)
    ra₂ : a₂ ≅ᶠ b₂
    ra₂ = ≅sym (coe≅ (symᶠ PV₂) b₂)
    ra₃ : a₃ ≅ᶠ b₃
    ra₃ = ≅sym (coe≅ (symᶠ PV₃) b₃)

    q₀ : DSk ₑ1 (fstᵉ (fstᵉ (cM Γ))) (fstᵉ (fstᵉ (tM A))) σ₂ (dk Γ s)
    q₀ = tt , (a₁ , (a₂ , (a₃ , tt)))

    -- Its restrictions to the edges.
    rq : (e : Thᵉ ₑ2 ₑ3) → DSk ₑ1 (fstᵉ (fstᵉ (cM Γ))) (fstᵉ (fstᵉ (tM A))) (σ₂ ⊙ᵉ e) (rs Γ s e)
    rq e = dres ₑ1 (fstᵉ (fstᵉ (cM Γ))) (fstᵉ (fstᵉ (tM A))) σ₂ e (dk Γ s) q₀

    -- The edge layer.
    PE₁₂ = E01.t1 (t01 T) (rs Γ s e01) (el Γ s e01) (fst (snd (rq e01))) (fst (snd (snd (rq e01)))) γ₁₂ b₁ b₂
                  (ρ01₁ {Γ} {s} (r₁ R)) (ρ01₂ {Γ} {s} (r₂ R)) (r₁₂ R) (trG≅ ra₁) (trG≅ ra₂)
    PE₂₃ = E12.t1 (t12 T) (rs Γ s e12) (el Γ s e12) (fst (snd (rq e12))) (fst (snd (snd (rq e12)))) γ₂₃ b₂ b₃
                  (ρ12₁ {Γ} {s} (r₂ R)) (ρ12₂ {Γ} {s} (r₃ R)) (r₂₃ R) (trG≅ ra₂) (trG≅ ra₃)
    PE₁₃ = E02.t1 (t02 T) (rs Γ s e02) (el Γ s e02) (fst (snd (rq e02))) (fst (snd (snd (rq e02)))) γ₁₃ b₁ b₃
                  (ρ02₁ {Γ} {s} (r₁ R)) (ρ02₂ {Γ} {s} (r₃ R)) (r₁₃ R) (trG≅ ra₁) (trG≅ ra₃)

    x₁₂ = coeᶠ (symᶠ PE₁₂) b₁₂
    x₂₃ = coeᶠ (symᶠ PE₂₃) b₂₃
    x₁₃ = coeᶠ (symᶠ PE₁₃) b₁₃

    q : D2 A s
    q = q₀ , ((x₁₂ , (x₁₃ , tt)) , ((x₂₃ , tt) , (tt , tt)))

    V : VR A s q b₁ b₂ b₃ b₁₂ b₂₃ b₁₃
    V = vr ra₁ ra₂ ra₃ (≅sym (coe≅ (symᶠ PE₁₂) b₁₂)) (≅sym (coe≅ (symᶠ PE₂₃) b₂₃)) (≅sym (coe≅ (symᶠ PE₁₃) b₁₃))

  ----------------------------------------------------------------------
  -- Restriction along the closed triangle's identity σ₂ (the top label
  -- of a full closure lies over it): related labels stay related.

  module IdR {Γ : Cx} (s : C2s Γ) where

    s' : C2s Γ
    s' = res ₑ2 (fstᵉ (cM Γ)) σ₂ σ₂ s

    rv0 : vl Γ s' v0 ≡ᶠ vl Γ s v0
    rv0 = apᶠ (λ c → LvlR.lab (sndᵉ (fstᵉ (fstᵉ (cM Γ)))) σ₂ c v0) (LvlR.dec-res (sndᵉ (fstᵉ (cM Γ))) σ₂ σ₂ s)
          ∙ᶠ symᶠ (LvlR.lab-res (sndᵉ (fstᵉ (fstᵉ (cM Γ)))) σ₂ σ₂ v0 (dk Γ s) reflᶠ)
    rv1 : vl Γ s' v1 ≡ᶠ vl Γ s v1
    rv1 = apᶠ (λ c → LvlR.lab (sndᵉ (fstᵉ (fstᵉ (cM Γ)))) σ₂ c v1) (LvlR.dec-res (sndᵉ (fstᵉ (cM Γ))) σ₂ σ₂ s)
          ∙ᶠ symᶠ (LvlR.lab-res (sndᵉ (fstᵉ (fstᵉ (cM Γ)))) σ₂ σ₂ v1 (dk Γ s) reflᶠ)
    rv2 : vl Γ s' v2 ≡ᶠ vl Γ s v2
    rv2 = apᶠ (λ c → LvlR.lab (sndᵉ (fstᵉ (fstᵉ (cM Γ)))) σ₂ c v2) (LvlR.dec-res (sndᵉ (fstᵉ (cM Γ))) σ₂ σ₂ s)
          ∙ᶠ symᶠ (LvlR.lab-res (sndᵉ (fstᵉ (fstᵉ (cM Γ)))) σ₂ σ₂ v2 (dk Γ s) reflᶠ)

    re : (e : Thᵉ ₑ2 ₑ3) → el Γ s' e ≅ᶠ el Γ s (σ₂ ⊙ᵉ e)
    re e = ≅tr (≡≅ (symᶠ (LvlR.lab-res (sndᵉ (fstᵉ (cM Γ))) σ₂ σ₂ e s (Pth ₑ1 (fstᵉ (cM Γ)) σ₂ σ₂ e s))))
               (≅sym (co≅ (c-trF {S = λ i → CS ₑ1 (fstᵉ (fstᵉ (cM Γ))) i} (λ i c → LvlR.CL (sndᵉ (fstᵉ (cM Γ))) i c)
                                 (symᵉ (⊙ᵉ-assoc σ₂ σ₂ e)) (Pth ₑ1 (fstᵉ (cM Γ)) σ₂ σ₂ e s)
                                 (LvlR.lab (sndᵉ (fstᵉ (cM Γ))) σ₂ s (σ₂ ⊙ᵉ e)))))

    CR' : {γ₁ : c₁ Γ} {γ₂ : c₂ Γ} {γ₃ : c₃ Γ} {γ₁₂ : c₁₂ Γ γ₁ γ₂} {γ₂₃ : c₂₃ Γ γ₂ γ₃} {γ₁₃ : c₁₃ Γ γ₁ γ₃}
        → CR Γ s γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃ → CR Γ s' γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃
    CR' R = cr (≅tr (≡≅ rv0) (r₁ R)) (≅tr (≡≅ rv1) (r₂ R)) (≅tr (≡≅ rv2) (r₃ R))
               (≅tr (re e01) (r₁₂ R)) (≅tr (re e12) (r₂₃ R)) (≅tr (re e02) (r₁₃ R))

  module IdD {Γ : Cx} {A : TyS Γ} (s : C2s Γ) (q : D2 A s) where

    q' : D2 A (IdR.s' {Γ} s)
    q' = dres ₑ2 (fstᵉ (cM Γ)) (fstᵉ (tM A)) σ₂ σ₂ s q

    private
      D₀ : CS ₑ1 (fstᵉ (fstᵉ (cM Γ))) σ₂ → Set
      D₀ = DSk ₑ1 (fstᵉ (fstᵉ (cM Γ))) (fstᵉ (fstᵉ (tM A))) σ₂
      P₀ = symᶠ (LvlR.dec-res (sndᵉ (fstᵉ (cM Γ))) σ₂ σ₂ s)
      z₀ = dres ₑ1 (fstᵉ (fstᵉ (cM Γ))) (fstᵉ (fstᵉ (tM A))) σ₂ σ₂ (dk Γ s) (fst q)

    VR' : {γ₁ : c₁ Γ} {γ₂ : c₂ Γ} {γ₃ : c₃ Γ} {γ₁₂ : c₁₂ Γ γ₁ γ₂} {γ₂₃ : c₂₃ Γ γ₂ γ₃} {γ₁₃ : c₁₃ Γ γ₁ γ₃}
          {b₁ : t₁ A γ₁} {b₂ : t₂ A γ₂} {b₃ : t₃ A γ₃}
          {b₁₂ : t₁₂ A γ₁ γ₂ γ₁₂ b₁ b₂} {b₂₃ : t₂₃ A γ₂ γ₃ γ₂₃ b₂ b₃} {b₁₃ : t₁₃ A γ₁ γ₃ γ₁₃ b₁ b₃}
        → VR A s q b₁ b₂ b₃ b₁₂ b₂₃ b₁₃ → VR A (IdR.s' {Γ} s) q' b₁ b₂ b₃ b₁₂ b₂₃ b₁₃
    VR' W = vr (≅tr (pc D₀ (λ c → sndᵉ (fstᵉ (fstᵉ (tM A))) v0 tt (LvlR.lab (sndᵉ (fstᵉ (fstᵉ (cM Γ)))) σ₂ c v0) tt)
                        (λ c z → fst (snd z)) P₀ z₀) (trG≅ (u₁ W)))
               (≅tr (pc D₀ (λ c → sndᵉ (fstᵉ (fstᵉ (tM A))) v1 tt (LvlR.lab (sndᵉ (fstᵉ (fstᵉ (cM Γ)))) σ₂ c v1) tt)
                        (λ c z → fst (snd (snd z))) P₀ z₀) (trG≅ (u₂ W)))
               (≅tr (pc D₀ (λ c → sndᵉ (fstᵉ (fstᵉ (tM A))) v2 tt (LvlR.lab (sndᵉ (fstᵉ (fstᵉ (cM Γ)))) σ₂ c v2) tt)
                        (λ c z → fst (snd (snd (snd z)))) P₀ z₀) (trG≅ (u₃ W)))
               (trG≅ (u₁₂ W)) (trG≅ (u₂₃ W)) (trG≅ (u₁₃ W))

  ----------------------------------------------------------------------
  -- The builder: from NatTri context data to a full closure at σ₂, with
  -- related labels (CR at its lower part) and its top label related to
  -- the triangle point.

  record Bld (Γ : Cx) : SSet₁ where
    field
      pt  : (γ₁ : c₁ Γ) (γ₂ : c₂ Γ) (γ₃ : c₃ Γ) (γ₁₂ : c₁₂ Γ γ₁ γ₂) (γ₂₃ : c₂₃ Γ γ₂ γ₃) (γ₁₃ : c₁₃ Γ γ₁ γ₃)
          → cT Γ γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃ → CS ₑ3 (cM Γ) σ₂
      ptR : (γ₁ : c₁ Γ) (γ₂ : c₂ Γ) (γ₃ : c₃ Γ) (γ₁₂ : c₁₂ Γ γ₁ γ₂) (γ₂₃ : c₂₃ Γ γ₂ γ₃) (γ₁₃ : c₁₃ Γ γ₁ γ₃)
            (γᵀ : cT Γ γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃)
          → CR Γ (LvlR.dec (sndᵉ (cM Γ)) σ₂ (pt γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃ γᵀ)) γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃
      ptX : (γ₁ : c₁ Γ) (γ₂ : c₂ Γ) (γ₃ : c₃ Γ) (γ₁₂ : c₁₂ Γ γ₁ γ₂) (γ₂₃ : c₂₃ Γ γ₂ γ₃) (γ₁₃ : c₁₃ Γ γ₁ γ₃)
            (γᵀ : cT Γ γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃)
          → LvlR.lab (sndᵉ (cM Γ)) σ₂ (pt γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃ γᵀ) σ₂ ≅ᶠ γᵀ
  open Bld public

  -- The empty context.
  bε : Bld εˢ
  bε = record { pt  = λ _ _ _ _ _ _ _ → tt
              ; ptR = λ _ _ _ _ _ _ _ → cr ≅refl ≅refl ≅refl ≅refl ≅refl ≅refl
              ; ptX = λ _ _ _ _ _ _ _ → ≅refl }

  -- One extension: the lower part by Lyr, the top label by FL₂'s
  -- triangle clause t2 at the restriction along σ₂ (IdR, IdD).
  module Step {Γ : Cx} {A : TyS Γ} (C : FLC Γ) (T : FLT A) (s3 : CS ₑ3 (cM Γ) σ₂)
              {γ₁ : c₁ Γ} {γ₂ : c₂ Γ} {γ₃ : c₃ Γ} {γ₁₂ : c₁₂ Γ γ₁ γ₂} {γ₂₃ : c₂₃ Γ γ₂ γ₃} {γ₁₃ : c₁₃ Γ γ₁ γ₃}
              {γᵀ : cT Γ γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃}
              (R : CR Γ (LvlR.dec (sndᵉ (cM Γ)) σ₂ s3) γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃)
              (X : LvlR.lab (sndᵉ (cM Γ)) σ₂ s3 σ₂ ≅ᶠ γᵀ)
              {b₁ : t₁ A γ₁} {b₂ : t₂ A γ₂} {b₃ : t₃ A γ₃}
              (b₁₂ : t₁₂ A γ₁ γ₂ γ₁₂ b₁ b₂) (b₂₃ : t₂₃ A γ₂ γ₃ γ₂₃ b₂ b₃) (b₁₃ : t₁₃ A γ₁ γ₃ γ₁₃ b₁ b₃)
              (bᵀ : tT A γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃ γᵀ b₁ b₂ b₃ b₁₂ b₂₃ b₁₃) where

    private
      s = LvlR.dec (sndᵉ (cM Γ)) σ₂ s3
      module L = Lyr C T R b₁₂ b₂₃ b₁₃
      R' = IdR.CR' {Γ} s R
      V' = IdD.VR' {Γ} {A} s L.q L.V
      PT = t2 T (IdR.s' {Γ} s) (LvlR.lab (sndᵉ (cM Γ)) σ₂ s3 σ₂) (IdD.q' {Γ} {A} s L.q) γᵀ R' X V'
      xT = coeᶠ (symᶠ PT) bᵀ
      P01 = E01.c1 (c01 C) (rs Γ s e01) γ₁ γ₂ (ρ01₁ {Γ} {s} (r₁ R)) (ρ01₂ {Γ} {s} (r₂ R))
      P12 = E12.c1 (c12 C) (rs Γ s e12) γ₂ γ₃ (ρ12₁ {Γ} {s} (r₂ R)) (ρ12₂ {Γ} {s} (r₃ R))
      P02 = E02.c1 (c02 C) (rs Γ s e02) γ₁ γ₃ (ρ02₁ {Γ} {s} (r₁ R)) (ρ02₂ {Γ} {s} (r₃ R))

    s3' : CS ₑ3 (cM (Γ ▷ˢ A)) σ₂
    s3' = s3 , (L.q , (((xT , tt) , (tt , tt)) , ((tt , tt) , (tt , tt))))

    R▷ : CR (Γ ▷ˢ A) (s , L.q) (γ₁ , b₁) (γ₂ , b₂) (γ₃ , b₃) (γ₁₂ , b₁₂) (γ₂₃ , b₂₃) (γ₁₃ , b₁₃)
    R▷ = cr (≅pair (E01.c0₁ (c01 C)) (E01.t0₁ (t01 T)) (r₁ R) L.ra₁)
            (≅pair (E01.c0₂ (c01 C)) (E01.t0₂ (t01 T)) (r₂ R) L.ra₂)
            (≅pair (E12.c0₂ (c12 C)) (E12.t0₂ (t12 T)) (r₃ R) L.ra₃)
            (≅pair P01 (λ x' γᵣ rx → E01.t1 (t01 T) (rs Γ s e01) x' _ _ γᵣ b₁ b₂ (ρ01₁ {Γ} {s} (r₁ R)) (ρ01₂ {Γ} {s} (r₂ R)) rx
                                              (trG≅ L.ra₁) (trG≅ L.ra₂))
                   (r₁₂ R) (u₁₂ L.V))
            (≅pair P12 (λ x' γᵣ rx → E12.t1 (t12 T) (rs Γ s e12) x' _ _ γᵣ b₂ b₃ (ρ12₁ {Γ} {s} (r₂ R)) (ρ12₂ {Γ} {s} (r₃ R)) rx
                                              (trG≅ L.ra₂) (trG≅ L.ra₃))
                   (r₂₃ R) (u₂₃ L.V))
            (≅pair P02 (λ x' γᵣ rx → E02.t1 (t02 T) (rs Γ s e02) x' _ _ γᵣ b₁ b₃ (ρ02₁ {Γ} {s} (r₁ R)) (ρ02₂ {Γ} {s} (r₃ R)) rx
                                              (trG≅ L.ra₁) (trG≅ L.ra₃))
                   (r₁₃ R) (u₁₃ L.V))

    X▷ : LvlR.lab (sndᵉ (cM (Γ ▷ˢ A))) σ₂ s3' σ₂ ≅ᶠ _,_ {B = λ xᵀ → tT A γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃ xᵀ b₁ b₂ b₃ b₁₂ b₂₃ b₁₃} γᵀ bᵀ
    X▷ = ≅pair (c2 C (IdR.s' {Γ} s) R') (λ x γᵀ' rx → t2 T (IdR.s' {Γ} s) x (IdD.q' {Γ} {A} s L.q) γᵀ' R' rx V')
               X (≅sym (coe≅ (symᶠ PT) bᵀ))

  b▷ : {Γ : Cx} {A : TyS Γ} → FLC Γ → FLT A → Bld Γ → Bld (Γ ▷ˢ A)
  b▷ {Γ} {A} C T B = record
    { pt  = λ y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ → St.s3' C T (S y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ) (SR y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ) (SX y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ)
                                                   (snd y₁₂) (snd y₂₃) (snd y₁₃) (snd yᵀ)
    ; ptR = λ y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ → St.R▷ C T (S y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ) (SR y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ) (SX y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ)
                                                   (snd y₁₂) (snd y₂₃) (snd y₁₃) (snd yᵀ)
    ; ptX = λ y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ → St.X▷ C T (S y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ) (SR y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ) (SX y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ)
                                                   (snd y₁₂) (snd y₂₃) (snd y₁₃) (snd yᵀ) }
    where
      module St = Step {Γ} {A}
      S = λ (y₁ : c₁ (Γ ▷ˢ A)) (y₂ : c₂ (Γ ▷ˢ A)) (y₃ : c₃ (Γ ▷ˢ A)) (y₁₂ : c₁₂ (Γ ▷ˢ A) y₁ y₂) (y₂₃ : c₂₃ (Γ ▷ˢ A) y₂ y₃)
            (y₁₃ : c₁₃ (Γ ▷ˢ A) y₁ y₃) (yᵀ : cT (Γ ▷ˢ A) y₁ y₂ y₃ y₁₂ y₂₃ y₁₃)
          → pt B (fst y₁) (fst y₂) (fst y₃) (fst y₁₂) (fst y₂₃) (fst y₁₃) (fst yᵀ)
      SR = λ (y₁ : c₁ (Γ ▷ˢ A)) (y₂ : c₂ (Γ ▷ˢ A)) (y₃ : c₃ (Γ ▷ˢ A)) (y₁₂ : c₁₂ (Γ ▷ˢ A) y₁ y₂) (y₂₃ : c₂₃ (Γ ▷ˢ A) y₂ y₃)
             (y₁₃ : c₁₃ (Γ ▷ˢ A) y₁ y₃) (yᵀ : cT (Γ ▷ˢ A) y₁ y₂ y₃ y₁₂ y₂₃ y₁₃)
           → ptR B (fst y₁) (fst y₂) (fst y₃) (fst y₁₂) (fst y₂₃) (fst y₁₃) (fst yᵀ)
      SX = λ (y₁ : c₁ (Γ ▷ˢ A)) (y₂ : c₂ (Γ ▷ˢ A)) (y₃ : c₃ (Γ ▷ˢ A)) (y₁₂ : c₁₂ (Γ ▷ˢ A) y₁ y₂) (y₂₃ : c₂₃ (Γ ▷ˢ A) y₂ y₃)
             (y₁₃ : c₁₃ (Γ ▷ˢ A) y₁ y₃) (yᵀ : cT (Γ ▷ˢ A) y₁ y₂ y₃ y₁₂ y₂₃ y₁₃)
           → ptX B (fst y₁) (fst y₂) (fst y₃) (fst y₁₂) (fst y₂₃) (fst y₁₃) (fst yᵀ)
