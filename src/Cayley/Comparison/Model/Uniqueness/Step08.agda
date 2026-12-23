{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- If values are determined by the first vertex of a face at each dimension
-- separately, then so are whole values over the face.
--
-- This compares the two forms of FC: the one that Uniqueness.Step05 uses,
-- and the one of Uniqueness.Statement.  Along the way, restriction along the
-- top face is an equivalence.
--
--   top-equiv    dres along topᵉ is an equivalence at every level: the
--                lower part is the level below followed by a coercion
--                (dq₁), the top layer a re-indexing along topᵉ ⊙ᵉ υ
--                followed by dlab (Model.Uniqueness.Step05.reix-equiv,
--                dlab-equiv);
--   FCat-vertex  hence FCat at a vertex (ν₀ zero is topᵉ 1);
--   FCrec→FCat   FCrec (suc k) … X c (Model.Uniqueness.Step05) makes x ↦ pr₀
--                (c x) an equivalence: at level 1 the cone face none is σ's
--                first vertex, read through none ⊙ᵉ done ≡ᵉ none (by mv) and
--                dlab; above level 1 the top layer of a vertex is ⊤ × ⊤ and
--                the lower part is the level below after dq₁'s coercion;
--   FCid→FCat    so FCid (c = id) gives FCat at every level K.
--
-- So the hypotheses of Uniqueness.Step07.EmbFC.Emb∂-FC on H come from FC of
-- H in per-level form at σ and at its edge, and at its base face when that
-- has dimension ≥ 1 (Uniqueness.Main.UCW.hypAt-FCid).
------------------------------------------------------------------------

module Cayley.Comparison.Model.Uniqueness.Step08 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; _≡ᵉ_ ; reflᵉ ; apᶠ ; coeᶠ ; symᶠ ; Thᵉ ; done ; keep ; _⊙ᵉ_ ; ΠTh ; ix ; tab)
open import Cayley.Comparison.Model.OuterTransport using (symᵉ)
open import Cayley.Comparison.Model.OuterSigma using (fstᵉ ; sndᵉ)
open import Cayley.Comparison.Model.Contexts
open import Cayley.Comparison.Model.JOnTuples using (topᵉ)
open import Cayley.Comparison.Model.Uniqueness.Statement
open import Cayley.Comparison.Model.Uniqueness.Step01 using (isEquiv-htpy)
open import Cayley.Comparison.Model.Uniqueness.Step02 using (equiv-∘ ; Σ-equiv)
open import Cayley.Comparison.Model.Uniqueness.Step07 using (none-done)
open import Cayley.Comparison.Model.Uniqueness.Step05 using (reix-equiv ; dlab-equiv ; cρ' ; FCrec)
open import Cayley.Comparison.Model.Uniqueness.Step06 using (FCid)

------------------------------------------------------------------------
-- Restriction along the top face.

top-equiv : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw k d) (A : DTw k Γ) {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (γ : CS k Γ σ)
          → isEquiv (dres k Γ A σ (topᵉ (suc m)) γ)
top-equiv zero    Γ A σ γ = qinv→isEquiv (λ _ → tt) (λ _ → refl) (λ _ → refl)
top-equiv (suc k) Γ A {m} σ γ =
  Σ-equiv {B = λ q → ΠTh (suc k) (suc m) (F q)} {B' = λ q' → ΠTh (suc k) (suc m) (G' q')} (dq₁ k Γ (fstᵉ A) σ τ γ)
          (λ q Q → tab {suc k} {suc m} {G q} (λ υ → dlab k Γ (fstᵉ A) (sndᵉ A) σ τ υ γ q (ix {suc k} {suc m} {F q} Q (τ ⊙ᵉ υ))))
          (equiv-∘ (dres k (fstᵉ Γ) (fstᵉ A) σ τ (L.dec σ γ)) (coeᶠ _) (top-equiv k (fstᵉ Γ) (fstᵉ A) σ (L.dec σ γ)) (coe-equiv _))
          (λ q → reix-equiv {suc k} {suc m} {F q} {G q} (λ υ → dlab k Γ (fstᵉ A) (sndᵉ A) σ τ υ γ q)
                            (λ υ → dlab-equiv k Γ (fstᵉ A) (sndᵉ A) σ τ υ γ q))
  where
    module L = LvlR (sndᵉ Γ)
    τ = topᵉ (suc m)
    F : DSk k (fstᵉ Γ) (fstᵉ A) σ (L.dec σ γ) → Thᵉ (suc k) (suc m) → Set
    F q u = sndᵉ A (σ ⊙ᵉ u) (res k (fstᵉ Γ) σ u (L.dec σ γ)) (L.lab σ γ u) (dres k (fstᵉ Γ) (fstᵉ A) σ u (L.dec σ γ) q)
    G' : DSk k (fstᵉ Γ) (fstᵉ A) (σ ⊙ᵉ τ) (L.dec (σ ⊙ᵉ τ) (L.res' σ τ γ)) → Thᵉ (suc k) (suc m) → Set
    G' q' υ = sndᵉ A ((σ ⊙ᵉ τ) ⊙ᵉ υ) (res k (fstᵉ Γ) (σ ⊙ᵉ τ) υ (L.dec (σ ⊙ᵉ τ) (L.res' σ τ γ))) (L.lab (σ ⊙ᵉ τ) (L.res' σ τ γ) υ)
                     (dres k (fstᵉ Γ) (fstᵉ A) (σ ⊙ᵉ τ) υ (L.dec (σ ⊙ᵉ τ) (L.res' σ τ γ)) q')
    G : DSk k (fstᵉ Γ) (fstᵉ A) σ (L.dec σ γ) → Thᵉ (suc k) (suc m) → Set
    G q = G' (dq₁ k Γ (fstᵉ A) σ τ γ q)

-- FC at a vertex.
FCat-vertex : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw k d) (A : DTw k Γ) (σ : Thᵉ (suc zero) (suc d)) (γ : CS k Γ σ)
            → FCat k Γ A σ γ
FCat-vertex k Γ A σ γ = top-equiv k Γ A σ γ

------------------------------------------------------------------------
-- Per-level FC gives FC in vertex form.

-- Level 1: the cone face none is the first vertex.
module FC1 {d : ℕᵉ} (Γ : CTw (suc zero) d) (A : DTw (suc zero) Γ) {n : ℕᵉ} (σ : Thᵉ (suc (suc n)) (suc d))
           (γ : CS (suc zero) Γ σ) where

  module L = LvlR (sndᵉ Γ)

  ν : Thᵉ (suc zero) (suc (suc n))
  ν = ν₀ (suc n)

  L' : Thᵉ zero (suc n) → Set
  L' t = sndᵉ A (σ ⊙ᵉ keep t) (res zero (fstᵉ Γ) σ (keep t) (L.dec σ γ)) (L.lab σ γ (keep t))
                (dres zero (fstᵉ Γ) (fstᵉ A) σ (keep t) (L.dec σ γ) tt)

  mv : {t t' : Thᵉ zero (suc n)} → t ≡ᵉ t' → L' t → L' t'
  mv reflᵉ z = z

  mv-equiv : {t t' : Thᵉ zero (suc n)} (e : t ≡ᵉ t') → isEquiv (mv e)
  mv-equiv reflᵉ = qinv→isEquiv (λ z → z) (λ _ → refl) (λ _ → refl)

  ix-mv : (Q₀ : ΠTh zero (suc n) L') {t t' : Thᵉ zero (suc n)} (e : t ≡ᵉ t') → mv e (ix {zero} {suc n} {L'} Q₀ t) ≡ ix {zero} {suc n} {L'} Q₀ t'
  ix-mv Q₀ reflᵉ = refl

  e₀ : none (suc n) ≡ᵉ none (suc n) ⊙ᵉ done
  e₀ = symᵉ (none-done (suc n))

  f : L' (none (suc n)) → _
  f z = dlab zero Γ (fstᵉ A) (sndᵉ A) σ ν (keep done) γ tt (mv e₀ z)

  f-equiv : isEquiv f
  f-equiv = equiv-∘ (mv e₀) (dlab zero Γ (fstᵉ A) (sndᵉ A) σ ν (keep done) γ tt) (mv-equiv e₀)
                    (dlab-equiv zero Γ (fstᵉ A) (sndᵉ A) σ ν (keep done) γ tt)

  T : Σ ⊤ (λ _ → L' (none (suc n))) → DSk (suc zero) Γ A (σ ⊙ᵉ ν) (res (suc zero) Γ σ ν γ)
  T w = dq₁ zero Γ (fstᵉ A) σ ν γ tt , (f (snd w) , tt)

  T-equiv : isEquiv T
  T-equiv = equiv-∘ snd (λ z → dq₁ zero Γ (fstᵉ A) σ ν γ tt , (f z , tt))
                    (qinv→isEquiv (λ z → tt , z) (λ _ → refl) (λ _ → refl))
                    (equiv-∘ f (λ y → dq₁ zero Γ (fstᵉ A) σ ν γ tt , (y , tt)) f-equiv
                             (qinv→isEquiv (λ w → fst (snd w)) (λ _ → refl) (λ _ → refl)))

  fc1 : (X : Set) (c : X → DSk (suc zero) Γ A σ γ) → FCrec (suc zero) Γ A σ γ X c
      → isEquiv (λ x → pr₀ (suc zero) Γ A σ γ (c x))
  fc1 X c fc =
    isEquiv-htpy (λ x → pr₀ (suc zero) Γ A σ γ (c x)) (λ x → T (cρ' zero Γ A σ γ X c (none (suc n)) x))
                 (λ x → ap (λ z → dq₁ zero Γ (fstᵉ A) σ ν γ tt , (dlab zero Γ (fstᵉ A) (sndᵉ A) σ ν (keep done) γ tt z , tt))
                           (sym (ix-mv (fst (snd (c x))) e₀)))
                 (equiv-∘ (cρ' zero Γ A σ γ X c (none (suc n))) T (sndᵉ fc (none (suc n))) T-equiv)

FCrec→FCat : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw (suc k) d) (A : DTw (suc k) Γ) {n : ℕᵉ} (σ : Thᵉ (suc (suc n)) (suc d))
             (γ : CS (suc k) Γ σ) (X : Set) (c : X → DSk (suc k) Γ A σ γ)
           → FCrec (suc k) Γ A σ γ X c → isEquiv (λ x → pr₀ (suc k) Γ A σ γ (c x))
FCrec→FCat zero    Γ A σ γ X c fc = FC1.fc1 Γ A σ γ X c fc
FCrec→FCat (suc k) Γ A {n} σ γ X c fc =
  equiv-∘ (λ x → pr₀ (suc k) (fstᵉ Γ) (fstᵉ A) σ (L.dec σ γ) (fst (c x))) g
          (FCrec→FCat k (fstᵉ Γ) (fstᵉ A) σ (L.dec σ γ) X (λ x → fst (c x)) (fstᵉ fc))
          (equiv-∘ (coeᶠ _) (λ y → y , (tt , tt)) (coe-equiv _) (qinv→isEquiv fst (λ _ → refl) (λ _ → refl)))
  where
    module L = LvlR (sndᵉ Γ)
    g : _ → DSk (suc (suc k)) Γ A (σ ⊙ᵉ ν₀ (suc n)) (res (suc (suc k)) Γ σ (ν₀ (suc n)) γ)
    g y = coeᶠ (apᶠ (DSk (suc k) (fstᵉ Γ) (fstᵉ A) (σ ⊙ᵉ ν₀ (suc n))) (symᶠ (L.dec-res σ (ν₀ (suc n)) γ))) y , (tt , tt)

FCid→FCat : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw k d) (A : DTw k Γ) {n : ℕᵉ} (σ : Thᵉ (suc (suc n)) (suc d)) (γ : CS k Γ σ)
          → FCid k Γ A σ γ → FCat k Γ A σ γ
FCid→FCat zero    Γ A σ γ fc = qinv→isEquiv (λ _ → tt) (λ _ → refl) (λ _ → refl)
FCid→FCat (suc k) Γ A σ γ fc = FCrec→FCat k Γ A σ γ (DSk (suc k) Γ A σ γ) (λ q → q) fc
