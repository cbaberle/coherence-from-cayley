{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- Restriction to a face commutes with the extension of a substitution by a
-- term.
--
-- For a face τ, a map f : Δ → Γ, a type A over Γ, and a term t of A [f]:
--
--   rpm f A t : Rτm ⟨f , t⟩ ≈s ι▷ Γ A ∘ ⟨Rτm f , coe (rrx₃ f A) (RτS t)⟩
--
-- both maps Rτ Δ → Rτ (Γ ▷ A).  Level by level, as FaceRestriction.Step28's
-- upcc.  Skeleta: at s the left side is (f s , φ (t's boundary at τ ⊙ σ))
-- and the right side (f s , ρD (φ (dsk (coe (RτS t))))), on the nose; they
-- agree by ρD-dsk (FaceRestriction.Step06: t's boundary at τ ⊙ σ is ρD of
-- RτS t's), rrx's boundary lemma at that level (FaceRestriction.Step20.P,
-- FaceRestriction.Step21.P₂, FaceRestriction.Step27.P₃), and coeT-dsk.
-- Labels: both are pairs with f's label map as first component, and the
-- second t's label at τ ⊙ σ and its coercion through RτS and coeT
-- (RτS-lab, coeTc); so each level is trFR with clΣ-eq (level 1) or pairL
-- (levels 2–3).  (FaceRestriction.Step44's rsm₃ is the case f = id with the
-- pairing sm.)
------------------------------------------------------------------------

module Cayley.Comparison.Model.FaceRestriction.Step29 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; _≡ᵉ_ ; reflᵉ ; Thᵉ ; _⊙ᵉ_ ; _≡ᶠ_ ; reflᶠ ; symᶠ ; apᶠ)
open import Cayley.Comparison.Model.OuterTransport using (_∙ᶠ_)
open import Cayley.Comparison.Model.OuterSigma using (_,ᵉ_ ; fstᵉ ; sndᵉ)
open import Cayley.Comparison.Model.Contexts using (CTw ; CS ; DTw ; module LvlR)
open import Cayley.Comparison.Model.Terms using (ext ; CLΣ ; DSec ; dsk)
open import Cayley.Comparison.Model.Reindexing using (CMap ; rx ; φ ; module LvlM ; CoeOf ; cmk ; c-∘)
open import Cayley.Comparison.Model.SectionMaps using (pm)
open import Cayley.Comparison.Model.MapComposition using (cm∘)
open import Cayley.Comparison.Model.Conversions.Base using (Cv ; coeT ; coeT-dsk)
open import Cayley.Comparison.Model.Conversions.Relations using (Seq ; LvlEq)
open import Cayley.Comparison.Model.Conversions.Step03 using (clΣ-eq)
open import Cayley.Comparison.Model.Conversions.Step04 using (coeTc)
open import Cayley.Comparison.Model.FaceRestriction.Restriction using (module Restr)
open import Cayley.Comparison.Model.FaceRestriction.Step03 using (N1 ; N2 ; N3 ; module RI)
open import Cayley.Comparison.Model.FaceRestriction.Step11 using (trFR ; module IX)
open import Cayley.Comparison.Model.FaceRestriction.Step20 using (module RX)
open import Cayley.Comparison.Model.FaceRestriction.Step21 using (module RX3)
open import Cayley.Comparison.Model.FaceRestriction.Step27 using (module RU0)
open import Cayley.Comparison.Model.FaceRestriction.Step28 using (pairL)
open import Cayley.Comparison.Model.FaceRestriction.Step06 using (module RS)
open import Cayley.Comparison.Model.FaceRestriction.Step22 using (module RT)

------------------------------------------------------------------------
-- coeTc at a named term: the label of u, for any u that is coeT e t on
-- the nose (so that a use mentions u itself, not a second spelling of
-- it under dsk).

coeTc′ : (k : ℕᵉ) {d : ℕᵉ} {Γ : CTw (suc k) d} {A B : DTw (suc k) Γ} (e : Cv (suc k) Γ A B) (t : DSec (suc k) Γ A)
         (u : DSec (suc k) Γ B) → u ≡ᵉ coeT (suc k) {Γ = Γ} {A} {B} e t
       → (σ : Thᵉ (suc k) (suc d)) (s : CS k (fstᵉ Γ) σ) (x : LvlR.CL (sndᵉ Γ) σ s) → CoeOf (sndᵉ u σ s x) (sndᵉ t σ s x)
coeTc′ k {Γ = Γ} {A} {B} e t .(coeT (suc k) {Γ = Γ} {A} {B} e t) reflᵉ σ s x = coeTc k {Γ = Γ} {A} {B} e t σ s x

module RPM {d d' : ℕᵉ} (τ : Thᵉ (suc d') (suc d)) where
  open Restr τ
  open RI τ
  open IX τ
  open RS τ using (RτS₁ ; RτS₂ ; RτS₃ ; ρD-dsk₁ ; ρD-dsk₂ ; ρD-dsk₃)
  open RT τ using (RτS₂-lab ; RτS₃-lab)

  module _ {Δ Γ : CTw N3 d} (f : CMap N3 Δ Γ) (A : DTw N3 Γ) (t : DSec N3 Δ (rx N3 f A)) where
    private
      Δ₀ = fstᵉ Δ
      Γ₀ = fstᵉ Γ
      f₀ = fstᵉ f
      A₀ = fstᵉ A
      t₀ = fstᵉ t
      Δ₀₀ = fstᵉ Δ₀
      Γ₀₀ = fstᵉ Γ₀
      f₀₀ = fstᵉ f₀
      A₀₀ = fstᵉ A₀
      t₀₀ = fstᵉ t₀
      R₃ = rx N3 f A
      R₂ = rx N2 f₀ A₀
      R₁ = rx N1 f₀₀ A₀₀
      S₃ = rx N3 (Rτm₃ f) (RτD₃ Γ A)
      S₂ = rx N2 (Rτm₂ f₀) (RτD₂ Γ₀ A₀)
      S₁ = rx N1 (Rτm₁ f₀₀) (RτD₁ Γ₀₀ A₀₀)
      Y₃ = RτS₃ Δ R₃ t
      Y₂ = RτS₂ Δ₀ R₂ t₀
      Y₁ = RτS₁ Δ₀₀ R₁ t₀₀
      e₃ = RX3.rrx₃ τ {Δ} {Γ} f A
      e₂ = fstᵉ e₃
      e₁ = fstᵉ e₂
      module M = LvlM (sndᵉ f)
      module M₀ = LvlM (sndᵉ f₀)
      module M₀₀ = LvlM (sndᵉ f₀₀)

    -- The pairing on the face, with its term (spelled out, so that a
    -- use matches it after one δ-step).
    u : DSec N3 (Rτ₃ Δ) (rx N3 (Rτm₃ f) (RτD₃ Γ A))
    u = coeT N3 {Γ = Rτ₃ Δ} {RτD₃ Δ (rx N3 f A)} {rx N3 (Rτm₃ f) (RτD₃ Γ A)} (RX3.rrx₃ τ {Δ} {Γ} f A)
             (RτS₃ Δ (rx N3 f A) t)

    LHS : CMap N3 (Rτ₃ Δ) (Rτ₃ (ext N3 Γ A))
    LHS = Rτm₃ (pm N3 f A t)

    RHS : CMap N3 (Rτ₃ Δ) (Rτ₃ (ext N3 Γ A))
    RHS = cm∘ N3 (ι▷ Γ A) (pm N3 (Rτm₃ f) (RτD₃ Γ A) u)

    ------------------------------------------------------------------
    -- The skeleton comparisons: ρD-dsk, rrx's boundary lemma, coeT-dsk.

    Pr₁ : {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d')) (s : CS N1 (Rτ₁ Δ₀₀) σ)
        → φ N1 f₀₀ A₀₀ (τ ⊙ᵉ σ) s (dsk N1 Δ₀₀ R₁ t₀₀ (τ ⊙ᵉ σ) s)
          ≡ᶠ D1.ρD₁ Γ₀₀ A₀₀ σ (M₀₀.mS (τ ⊙ᵉ σ) s)
               (φ N1 (Rτm₁ f₀₀) (RτD₁ Γ₀₀ A₀₀) σ s (dsk N1 (Rτ₁ Δ₀₀) S₁ (fstᵉ (fstᵉ u)) σ s))
    Pr₁ σ s =
      apᶠ (φ N1 f₀₀ A₀₀ (τ ⊙ᵉ σ) s) (symᶠ (ρD-dsk₁ Δ₀₀ R₁ t₀₀ σ s))
      ∙ᶠ RX.P τ {Δ₀} {Γ₀} f₀ A₀ σ s (dsk N1 (Rτ₁ Δ₀₀) (RτD₁ Δ₀₀ R₁) Y₁ σ s)
      ∙ᶠ apᶠ (λ z → D1.ρD₁ Γ₀₀ A₀₀ σ (M₀₀.mS (τ ⊙ᵉ σ) s) (φ N1 (Rτm₁ f₀₀) (RτD₁ Γ₀₀ A₀₀) σ s z))
             (coeT-dsk N1 {Γ = Rτ₁ Δ₀₀} {RτD₁ Δ₀₀ R₁} {S₁} e₁ Y₁ σ s)

    Pr₂ : {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d')) (s : CS N2 (Rτ₂ Δ₀) σ)
        → φ N2 f₀ A₀ (τ ⊙ᵉ σ) s (dsk N2 Δ₀ R₂ t₀ (τ ⊙ᵉ σ) s)
          ≡ᶠ D2.ρD₂ Γ₀ A₀ σ (M₀.mS (τ ⊙ᵉ σ) s)
               (φ N2 (Rτm₂ f₀) (RτD₂ Γ₀ A₀) σ s (dsk N2 (Rτ₂ Δ₀) S₂ (fstᵉ u) σ s))
    Pr₂ σ s =
      apᶠ (φ N2 f₀ A₀ (τ ⊙ᵉ σ) s) (symᶠ (ρD-dsk₂ Δ₀ R₂ t₀ σ s))
      ∙ᶠ RX3.P₂ τ {Δ} {Γ} f A σ s (dsk N2 (Rτ₂ Δ₀) (RτD₂ Δ₀ R₂) Y₂ σ s)
      ∙ᶠ apᶠ (λ z → D2.ρD₂ Γ₀ A₀ σ (M₀.mS (τ ⊙ᵉ σ) s) (φ N2 (Rτm₂ f₀) (RτD₂ Γ₀ A₀) σ s z))
             (coeT-dsk N2 {Γ = Rτ₂ Δ₀} {RτD₂ Δ₀ R₂} {S₂} e₂ Y₂ σ s)

    Pr₃ : {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d')) (s : CS N3 (Rτ₃ Δ) σ)
        → φ N3 f A (τ ⊙ᵉ σ) s (dsk N3 Δ R₃ t (τ ⊙ᵉ σ) s)
          ≡ᶠ D3.ρD₃ Γ A σ (M.mS (τ ⊙ᵉ σ) s)
               (φ N3 (Rτm₃ f) (RτD₃ Γ A) σ s (dsk N3 (Rτ₃ Δ) S₃ u σ s))
    Pr₃ σ s =
      apᶠ (φ N3 f A (τ ⊙ᵉ σ) s) (symᶠ (ρD-dsk₃ Δ R₃ t σ s))
      ∙ᶠ RU0.P₃ τ {Δ} {Γ} f A σ s (dsk N3 (Rτ₃ Δ) (RτD₃ Δ R₃) Y₃ σ s)
      ∙ᶠ apᶠ (λ z → D3.ρD₃ Γ A σ (M.mS (τ ⊙ᵉ σ) s) (φ N3 (Rτm₃ f) (RτD₃ Γ A) σ s z))
             (coeT-dsk N3 {Γ = Rτ₃ Δ} {RτD₃ Δ R₃} {S₃} e₃ Y₃ σ s)

    ------------------------------------------------------------------
    -- The clause, level by level.

    rpm₁ : Seq N1 (fstᵉ (fstᵉ LHS)) (fstᵉ (fstᵉ RHS))
    rpm₁ = record {} ,ᵉ record
      { mSp = λ σ s → apᶠ (λ z → M₀₀.mS (τ ⊙ᵉ σ) s , z) (Pr₁ σ s)
      ; mLp = λ σ s x →
          trFR (λ i → τ ⊙ᵉ i) {S = λ _ → ⊤} (λ i c' → CLΣ zero Γ₀₀ A₀₀ i c') reflᶠ _
          ∙ᶠ clΣ-eq zero Γ₀₀ A₀₀ (τ ⊙ᵉ σ) reflᶠ (LvlM.mL (sndᵉ (fstᵉ (fstᵉ LHS))) σ s x)
                    (LvlM.mL (sndᵉ (fstᵉ (fstᵉ RHS))) σ s x) (cmk reflᶠ reflᶠ)
                    (coeTc zero {Γ = Rτ₁ Δ₀₀} {RτD₁ Δ₀₀ R₁} {S₁} e₁ Y₁ σ s x) }

    rpm₂ : Seq N2 (fstᵉ LHS) (fstᵉ RHS)
    rpm₂ = rpm₁ ,ᵉ record
      { mSp = λ σ s → apᶠ (λ z → M₀.mS (τ ⊙ᵉ σ) s , z) (Pr₂ σ s)
      ; mLp = λ σ s x →
          trFR (λ i → τ ⊙ᵉ i) {S = λ i → CS N1 (ext N1 Γ₀₀ A₀₀) i} (λ i c' → CLΣ N1 Γ₀ A₀ i c') _ _
          ∙ᶠ pairL Γ₀ A₀ (τ ⊙ᵉ σ) (LvlEq.mSp (sndᵉ rpm₁) σ s) (M₀.mL (τ ⊙ᵉ σ) s x)
                   (c-∘ (coeTc N1 {Γ = Rτ₂ Δ₀} {RτD₂ Δ₀ R₂} {S₂} e₂ Y₂ σ s x) (RτS₂-lab Δ₀ R₂ t₀ σ s x)) }

    rpm : Seq N3 LHS RHS
    rpm = rpm₂ ,ᵉ record
      { mSp = λ σ s → apᶠ (λ z → M.mS (τ ⊙ᵉ σ) s , z) (Pr₃ σ s)
      ; mLp = λ σ s x →
          trFR (λ i → τ ⊙ᵉ i) {S = λ i → CS N2 (ext N2 Γ₀ A₀) i} (λ i c' → CLΣ N2 Γ A i c') _ _
          ∙ᶠ pairL Γ A (τ ⊙ᵉ σ) (LvlEq.mSp (sndᵉ rpm₂) σ s) (M.mL (τ ⊙ᵉ σ) s x)
                   (c-∘ (coeTc′ N2 {Γ = Rτ₃ Δ} {RτD₃ Δ (rx N3 f A)} {rx N3 (Rτm₃ f) (RτD₃ Γ A)} (RX3.rrx₃ τ {Δ} {Γ} f A)
                                (RτS₃ Δ (rx N3 f A) t) u reflᵉ σ s x)
                        (RτS₃-lab Δ (rx N3 f A) t σ s x)) }
