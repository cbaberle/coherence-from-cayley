{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- The two maps from Γ ▷ A to Γ ▷ B that a conversion A ≈ B induces, in
-- Conversions.Step22 and in Conversions.Step25, agree.
--
-- The first has judgmental components; the second is the one that the outer
-- language writes.
--
--   χmc            Conversions.Step25's χm e = ⟨wk , coe ([]≈ e) vz⟩ is ≈s
--                  Conversions.Step22's χc e (seqΣ: the skeleton component
--                  by χS, the label components by cases, the second through
--                  sndpmLc, coeTc and vzLs);
--   IdVCm          IdV A a ≈ IdV B b [χm e], for coe e a ≈t b (IdVC,
--                  then rxEq along χmc), for rules stated with Syntax.Base's
--                  ⟨wk , coe vz⟩.
------------------------------------------------------------------------

module Cayley.Comparison.Model.Conversions.Step35 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; _≡ᶠ_ ; reflᶠ ; Thᵉ)
open import Cayley.Comparison.Model.OuterSigma using (fstᵉ ; sndᵉ)
open import Cayley.Comparison.Model.Contexts
open import Cayley.Comparison.Model.Terms using (ext ; CLΣ ; DSec)
open import Cayley.Comparison.Model.Reindexing using (CoeOf ; cmk ; c-co ; c-∘ ; c-inv ; LvlM ; cmS ; rx)
open import Cayley.Comparison.Model.Substitution using (wkm ; wkL ; vz)
open import Cayley.Comparison.Model.BasedPaths using (P)
open import Cayley.Comparison.Model.Conversions.Base using (Cv ; coeT ; cv-trans)
open import Cayley.Comparison.Model.Conversions.Relations using (Seq ; TeqH ; rxEq)
open import Cayley.Comparison.Model.Conversions.Step01 using (seq-sym)
open import Cayley.Comparison.Model.Conversions.Step02 using (rxCv)
open import Cayley.Comparison.Model.Conversions.Step03 using (sndΣ ; seqΣ ; sndpmLc ; vzLs)
open import Cayley.Comparison.Model.Conversions.Step04 using (coeTc)
open import Cayley.Comparison.Model.Conversions.Step25 using (χm ; χS)
open import Cayley.Comparison.Model.Conversions.Step22 using (χc ; χcL)
open import Cayley.Comparison.Model.Conversions.Step23 using (IdVC)

-- The second components of a path of pairs.
c-snd : {S : Set} {D : S → Set} {u v : Σ S D} → u ≡ᶠ v → CoeOf (snd v) (snd u)
c-snd reflᶠ = cmk reflᶠ reflᶠ

wkχmcLc : (k : ℕᵉ) {d : ℕᵉ} {Γ : CTw (suc k) d} {A B : DTw (suc k) Γ} (e : Cv (suc k) Γ A B) (σ : Thᵉ (suc k) (suc d))
          (c : CS k (ext k (fstᵉ Γ) (fstᵉ A)) σ) (y : CLΣ k Γ A σ c)
        → CoeOf (wkL k Γ B σ (cmS k (χc k {Γ = fstᵉ Γ} {fstᵉ A} {fstᵉ B} (fstᵉ e)) σ c) (χcL k e σ c y))
                (wkL k Γ B σ (cmS k (χm k {Γ = fstᵉ Γ} {fstᵉ A} {fstᵉ B} (fstᵉ e)) σ c)
                     (LvlM.mL (sndᵉ (χm (suc k) {Γ = Γ} {A} {B} e)) σ c y))
wkχmcLc zero    e σ c y = cmk reflᶠ reflᶠ
wkχmcLc (suc k) e σ c y = cmk reflᶠ reflᶠ

sndχcLc : (k : ℕᵉ) {d : ℕᵉ} {Γ : CTw (suc k) d} {A B : DTw (suc k) Γ} (e : Cv (suc k) Γ A B) (σ : Thᵉ (suc k) (suc d))
          (c : CS k (ext k (fstᵉ Γ) (fstᵉ A)) σ) (y : CLΣ k Γ A σ c)
        → CoeOf (sndΣ k Γ B σ (cmS k (χc k {Γ = fstᵉ Γ} {fstᵉ A} {fstᵉ B} (fstᵉ e)) σ c) (χcL k e σ c y)) (sndΣ k Γ A σ c y)
sndχcLc zero    e σ c y = c-co _ _
sndχcLc (suc k) e σ c y = c-co _ _

χmc : (k : ℕᵉ) {d : ℕᵉ} {Γ : CTw k d} {A B : DTw k Γ} (e : Cv k Γ A B)
    → Seq k (χm k {Γ = Γ} {A} {B} e) (χc k {Γ = Γ} {A} {B} e)
χmc zero    e = record {}
χmc (suc k) {Γ = Γ} {A} {B} e =
  seqΣ k (χm (suc k) {Γ = Γ} {A} {B} e) (χc (suc k) {Γ = Γ} {A} {B} e) (χmc k {Γ = fstᵉ Γ} {fstᵉ A} {fstᵉ B} (fstᵉ e))
    (λ σ sq → reflᶠ)
    (λ σ sq → c-snd (χS (suc k) {Γ = Γ} {A} {B} e σ (fst sq) (snd sq)))
    (λ σ c y → wkχmcLc k e σ c y)
    (λ σ c y → c-∘ (sndχcLc k e σ c y)
                   (c-inv (c-∘ (sndpmLc k W B v σ c y)
                               (c-∘ (coeTc k {Γ = ext (suc k) Γ A} {rx (suc k) W A} {rx (suc k) W B} ε (vz (suc k) Γ A) σ c y)
                                    (vzLs k Γ A σ c y)))))
  where
    W = wkm (suc k) Γ A
    ε = rxCv (suc k) W {A} {B} e
    v = coeT (suc k) {Γ = ext (suc k) Γ A} {rx (suc k) W A} {rx (suc k) W B} ε (vz (suc k) Γ A)

-- IdV A a ≈ IdV B b [⟨wk , coe vz⟩].
IdVCm : (k : ℕᵉ) {d : ℕᵉ} {Γ : CTw k d} {A B : DTw k Γ} (e : Cv k Γ A B) (a : DSec k Γ A) (b : DSec k Γ B)
      → TeqH k {Γ = Γ} {A} {B} e a b
      → Cv k (ext k Γ A) (P k Γ A a) (rx k (χm k {Γ = Γ} {A} {B} e) (P k Γ B b))
IdVCm k {Γ = Γ} {A} {B} e a b hb =
  cv-trans k {Γ = ext k Γ A} {P k Γ A a} {rx k (χc k {Γ = Γ} {A} {B} e) (P k Γ B b)} {rx k (χm k {Γ = Γ} {A} {B} e) (P k Γ B b)}
    (IdVC k e a b hb)
    (rxEq k (seq-sym k (χmc k {Γ = Γ} {A} {B} e)) (P k Γ B b))
