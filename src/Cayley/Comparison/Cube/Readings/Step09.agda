{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- A built closure, restricted to an edge of its triangle, does not mention
-- its top cell, nor, at the two edges through vertex 0, the value at the
-- third edge.
--
-- The agreements of two faces along a shared edge (ContextWedges) compare
-- such restrictions.  Everything is stated over arbitrary data, since the
-- same equality, stated at a chain, is very slow to check.
--
-- A restriction to a face of dimension <= 1 reads no top (ΠTh 3 2 and
-- ΠTh 3 1 are products of ⊤), and a restriction to e01 or e02 reads only the
-- keep half of the edge labels.  So:
--
--   Cl         over a closure s3 of Γ at σ₂ and a vertex part q₀ of A, as
--              variables: the edge closures clE01 K, clE02 K (K: the
--              labels at e01, e02) and clE12 S (S: the label at e12),
--              spelled as the restrictions reduce;
--   LyrN       Step01.Lyr's layers with each edge value a function of its
--              own naturality value only;
--   Fces       the edge closures at LyrN's values, over a closure s3 of Γ
--              with related labels R: f01, f02 (from the values at e01 and
--              e02 only), and f12 (from the value at e12 only);
--   AtB        at Step01.Bd's builder one extension up: the restrictions
--              of b▷'s closure to the edges are Fces's (res01N, res02N,
--              res12N), by reflᶠ.
------------------------------------------------------------------------

module Cayley.Comparison.Cube.Readings.Step09 where

open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
open import Agda.Builtin.Unit
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; suc ; _≡ᶠ_ ; reflᶠ ; symᶠ ; apᶠ ; coeᶠ ; Thᵉ ; done ; keep ; skip ; _⊙ᵉ_ ; ΠTh ; tab)
open import Cayley.Comparison.Model.OuterSigma using (fstᵉ ; sndᵉ)
open import Cayley.Comparison.Model.Contexts using (CS ; res ; DSk ; dres ; dq₁ ; dlab ; module LvlR)
open import Cayley.Comparison.Model.Nerve.Base using (module NvIx)
open NvIx
open import Cayley.Comparison.Model.Nerve.Coercions using (TlmTy)
open import Cayley.Comparison.Naturality.Triangles.Generic using (Tri)
open import Cayley.Comparison.Model.Triangle.Generic
open import Cayley.Comparison.Model.Triangle.Model using (v0 ; v1 ; v2 ; σ₂)
open import Cayley.Comparison.Model.Triangle.Statement using (module FL2)
open import Cayley.Comparison.Cube.Readings.Step01 using (module Bd)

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
  open Bd ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm using (Bld ; pt ; ptR ; b▷)

  ----------------------------------------------------------------------
  -- The face closures over a variable closure and vertex part.

  module Cl {Γ : Cx} {A : TyS Γ} (s3 : CS ₑ3 (cM Γ) σ₂)
            (q₀ : DSk ₑ1 (fstᵉ (fstᵉ (cM Γ))) (fstᵉ (fstᵉ (tM A))) σ₂ (dk Γ (LvlR.dec (sndᵉ (cM Γ)) σ₂ s3))) where

    sk2 : C2s Γ
    sk2 = LvlR.dec (sndᵉ (cM Γ)) σ₂ s3

    -- the level-1 label family over q₀
    F₀ : Thᵉ ₑ2 ₑ3 → Set
    F₀ u = sndᵉ (fstᵉ (tM A)) (σ₂ ⊙ᵉ u) (res ₑ1 (fstᵉ (fstᵉ (cM Γ))) σ₂ u (dk Γ sk2)) (LvlR.lab (sndᵉ (fstᵉ (cM Γ))) σ₂ sk2 u)
                (dres ₑ1 (fstᵉ (fstᵉ (cM Γ))) (fstᵉ (fstᵉ (tM A))) σ₂ u (dk Γ sk2) q₀)

    KT ST : Set
    KT = ΠTh ₑ1 ₑ2 (λ θ → F₀ (keep θ))
    ST = ΠTh ₑ2 ₑ2 (λ θ → F₀ (skip θ))

    -- the coercion dq₁ applies at level 2
    cP : {l : ℕᵉ} (u : Thᵉ (suc l) ₑ3)
       → DSk ₑ2 (fstᵉ (cM Γ)) (fstᵉ (tM A)) (σ₂ ⊙ᵉ u) (res ₑ2 (fstᵉ (cM Γ)) σ₂ u sk2)
         ≡ᶠ DSk ₑ2 (fstᵉ (cM Γ)) (fstᵉ (tM A)) (σ₂ ⊙ᵉ u) (LvlR.dec (sndᵉ (cM Γ)) (σ₂ ⊙ᵉ u) (res ₑ3 (cM Γ) σ₂ u s3))
    cP u = apᶠ (DSk ₑ2 (fstᵉ (cM Γ)) (fstᵉ (tM A)) (σ₂ ⊙ᵉ u)) (symᶠ (LvlR.dec-res (sndᵉ (cM Γ)) σ₂ u s3))

    -- the edge labels a restriction to an edge reads
    ixK01 : KT → (υ : Thᵉ ₑ2 ₑ2) → F₀ (e01 ⊙ᵉ υ)
    ixK01 K (keep (keep done)) = fst K
    ixK01 K (keep (skip ()))
    ixK01 K (skip (keep ()))
    ixK01 K (skip (skip ()))

    ixK02 : KT → (υ : Thᵉ ₑ2 ₑ2) → F₀ (e02 ⊙ᵉ υ)
    ixK02 K (keep (keep done)) = fst (snd K)
    ixK02 K (keep (skip ()))
    ixK02 K (skip (keep ()))
    ixK02 K (skip (skip ()))

    ixS12 : ST → (υ : Thᵉ ₑ2 ₑ2) → F₀ (e12 ⊙ᵉ υ)
    ixS12 S (keep (keep done)) = fst (fst S)
    ixS12 S (keep (skip ()))
    ixS12 S (skip (keep ()))
    ixS12 S (skip (skip ()))

    clE01 : KT → CS ₑ3 (cM (Γ ▷ˢ A)) (σ₂ ⊙ᵉ e01)
    clE01 K = res ₑ3 (cM Γ) σ₂ e01 s3
            , (coeᶠ (cP e01) (dq₁ ₑ1 (fstᵉ (cM Γ)) (fstᵉ (fstᵉ (tM A))) σ₂ e01 sk2 q₀
                             , tab (λ υ → dlab ₑ1 (fstᵉ (cM Γ)) (fstᵉ (fstᵉ (tM A))) (sndᵉ (fstᵉ (tM A))) σ₂ e01 υ sk2 q₀ (ixK01 K υ)))
              , ((tt , tt) , (tt , tt)))

    clE02 : KT → CS ₑ3 (cM (Γ ▷ˢ A)) (σ₂ ⊙ᵉ e02)
    clE02 K = res ₑ3 (cM Γ) σ₂ e02 s3
            , (coeᶠ (cP e02) (dq₁ ₑ1 (fstᵉ (cM Γ)) (fstᵉ (fstᵉ (tM A))) σ₂ e02 sk2 q₀
                             , tab (λ υ → dlab ₑ1 (fstᵉ (cM Γ)) (fstᵉ (fstᵉ (tM A))) (sndᵉ (fstᵉ (tM A))) σ₂ e02 υ sk2 q₀ (ixK02 K υ)))
              , ((tt , tt) , (tt , tt)))

    clE12 : ST → CS ₑ3 (cM (Γ ▷ˢ A)) (σ₂ ⊙ᵉ e12)
    clE12 S = res ₑ3 (cM Γ) σ₂ e12 s3
            , (coeᶠ (cP e12) (dq₁ ₑ1 (fstᵉ (cM Γ)) (fstᵉ (fstᵉ (tM A))) σ₂ e12 sk2 q₀
                             , tab (λ υ → dlab ₑ1 (fstᵉ (cM Γ)) (fstᵉ (fstᵉ (tM A))) (sndᵉ (fstᵉ (tM A))) σ₂ e12 υ sk2 q₀ (ixS12 S υ)))
              , ((tt , tt) , (tt , tt)))

  ----------------------------------------------------------------------
  -- Readings.Step01.Lyr's layers with each edge value a function of its own NatTri
  -- value (Lyr takes all three, so its x₁₂ names b₂₃), and Lyr's names
  -- are these, by refl.

  module LyrN {Γ : Cx} {A : TyS Γ} (C : FLC Γ) (T : FLT A) {s : C2s Γ}
              {γ₁ : c₁ Γ} {γ₂ : c₂ Γ} {γ₃ : c₃ Γ} {γ₁₂ : c₁₂ Γ γ₁ γ₂} {γ₂₃ : c₂₃ Γ γ₂ γ₃} {γ₁₃ : c₁₃ Γ γ₁ γ₃}
              (R : CR Γ s γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃)
              {b₁ : t₁ A γ₁} {b₂ : t₂ A γ₂} {b₃ : t₃ A γ₃} where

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

    rq : (e : Thᵉ ₑ2 ₑ3) → DSk ₑ1 (fstᵉ (fstᵉ (cM Γ))) (fstᵉ (fstᵉ (tM A))) (σ₂ ⊙ᵉ e) (rs Γ s e)
    rq e = dres ₑ1 (fstᵉ (fstᵉ (cM Γ))) (fstᵉ (fstᵉ (tM A))) σ₂ e (dk Γ s) q₀

    x₁₂ : (b₁₂ : t₁₂ A γ₁ γ₂ γ₁₂ b₁ b₂) → _
    x₁₂ b₁₂ = coeᶠ (symᶠ (E01.t1 (t01 T) (rs Γ s e01) (el Γ s e01) (fst (snd (rq e01))) (fst (snd (snd (rq e01)))) γ₁₂ b₁ b₂
                                 (ρ01₁ {Γ} {s} (r₁ R)) (ρ01₂ {Γ} {s} (r₂ R)) (r₁₂ R) (trG≅ ra₁) (trG≅ ra₂))) b₁₂

    x₂₃ : (b₂₃ : t₂₃ A γ₂ γ₃ γ₂₃ b₂ b₃) → _
    x₂₃ b₂₃ = coeᶠ (symᶠ (E12.t1 (t12 T) (rs Γ s e12) (el Γ s e12) (fst (snd (rq e12))) (fst (snd (snd (rq e12)))) γ₂₃ b₂ b₃
                                 (ρ12₁ {Γ} {s} (r₂ R)) (ρ12₂ {Γ} {s} (r₃ R)) (r₂₃ R) (trG≅ ra₂) (trG≅ ra₃))) b₂₃

    x₁₃ : (b₁₃ : t₁₃ A γ₁ γ₃ γ₁₃ b₁ b₃) → _
    x₁₃ b₁₃ = coeᶠ (symᶠ (E02.t1 (t02 T) (rs Γ s e02) (el Γ s e02) (fst (snd (rq e02))) (fst (snd (snd (rq e02)))) γ₁₃ b₁ b₃
                                 (ρ02₁ {Γ} {s} (r₁ R)) (ρ02₂ {Γ} {s} (r₃ R)) (r₁₃ R) (trG≅ ra₁) (trG≅ ra₃))) b₁₃

  ----------------------------------------------------------------------
  -- The face closures at LyrN's values: from a closure s3 of Γ at σ₂
  -- with related context labels and NatTri values of A, each face closure
  -- takes only the values on that face.

  module Fces {Γ : Cx} {A : TyS Γ} (C : FLC Γ) (T : FLT A) (s3 : CS ₑ3 (cM Γ) σ₂)
              {γ₁ : c₁ Γ} {γ₂ : c₂ Γ} {γ₃ : c₃ Γ} {γ₁₂ : c₁₂ Γ γ₁ γ₂} {γ₂₃ : c₂₃ Γ γ₂ γ₃} {γ₁₃ : c₁₃ Γ γ₁ γ₃}
              (R : CR Γ (LvlR.dec (sndᵉ (cM Γ)) σ₂ s3) γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃)
              (b₁ : t₁ A γ₁) (b₂ : t₂ A γ₂) (b₃ : t₃ A γ₃) where

    private
      module N = LyrN {Γ} {A} C T {LvlR.dec (sndᵉ (cM Γ)) σ₂ s3} {γ₁} {γ₂} {γ₃} {γ₁₂} {γ₂₃} {γ₁₃} R {b₁} {b₂} {b₃}

    f01 : t₁₂ A γ₁ γ₂ γ₁₂ b₁ b₂ → t₁₃ A γ₁ γ₃ γ₁₃ b₁ b₃ → CS ₑ3 (cM (Γ ▷ˢ A)) (σ₂ ⊙ᵉ e01)
    f01 b₁₂ b₁₃ = Cl.clE01 {Γ} {A} s3 N.q₀ (N.x₁₂ b₁₂ , (N.x₁₃ b₁₃ , tt))

    f02 : t₁₂ A γ₁ γ₂ γ₁₂ b₁ b₂ → t₁₃ A γ₁ γ₃ γ₁₃ b₁ b₃ → CS ₑ3 (cM (Γ ▷ˢ A)) (σ₂ ⊙ᵉ e02)
    f02 b₁₂ b₁₃ = Cl.clE02 {Γ} {A} s3 N.q₀ (N.x₁₂ b₁₂ , (N.x₁₃ b₁₃ , tt))

    f12 : t₂₃ A γ₂ γ₃ γ₂₃ b₂ b₃ → CS ₑ3 (cM (Γ ▷ˢ A)) (σ₂ ⊙ᵉ e12)
    f12 b₂₃ = Cl.clE12 {Γ} {A} s3 N.q₀ ((N.x₂₃ b₂₃ , tt) , (tt , tt))

  ----------------------------------------------------------------------
  -- At the builder one extension up: the restrictions of b▷'s closure to
  -- the faces of σ₂ are Cl's face closures at Lyr's values.

  module AtB {Γ : Cx} {A : TyS Γ} (C : FLC Γ) (T : FLT A) (B : Bld Γ)
             (y₁ : c₁ (Γ ▷ˢ A)) (y₂ : c₂ (Γ ▷ˢ A)) (y₃ : c₃ (Γ ▷ˢ A))
             (y₁₂ : c₁₂ (Γ ▷ˢ A) y₁ y₂) (y₂₃ : c₂₃ (Γ ▷ˢ A) y₂ y₃) (y₁₃ : c₁₃ (Γ ▷ˢ A) y₁ y₃)
             (yᵀ : cT (Γ ▷ˢ A) y₁ y₂ y₃ y₁₂ y₂₃ y₁₃) where

    s3 : CS ₑ3 (cM Γ) σ₂
    s3 = pt B (fst y₁) (fst y₂) (fst y₃) (fst y₁₂) (fst y₂₃) (fst y₁₃) (fst yᵀ)

    R : CR Γ (LvlR.dec (sndᵉ (cM Γ)) σ₂ s3) (fst y₁) (fst y₂) (fst y₃) (fst y₁₂) (fst y₂₃) (fst y₁₃)
    R = ptR B (fst y₁) (fst y₂) (fst y₃) (fst y₁₂) (fst y₂₃) (fst y₁₃) (fst yᵀ)

    full : CS ₑ3 (cM (Γ ▷ˢ A)) σ₂
    full = pt (b▷ {Γ} {A} C T B) y₁ y₂ y₃ y₁₂ y₂₃ y₁₃ yᵀ

    res01N : res ₑ3 (cM (Γ ▷ˢ A)) σ₂ e01 full ≡ᶠ Fces.f01 {Γ} {A} C T s3 R (snd y₁) (snd y₂) (snd y₃) (snd y₁₂) (snd y₁₃)
    res01N = reflᶠ

    res02N : res ₑ3 (cM (Γ ▷ˢ A)) σ₂ e02 full ≡ᶠ Fces.f02 {Γ} {A} C T s3 R (snd y₁) (snd y₂) (snd y₃) (snd y₁₂) (snd y₁₃)
    res02N = reflᶠ

    res12N : res ₑ3 (cM (Γ ▷ˢ A)) σ₂ e12 full ≡ᶠ Fces.f12 {Γ} {A} C T s3 R (snd y₁) (snd y₂) (snd y₃) (snd y₂₃)
    res12N = reflᶠ
