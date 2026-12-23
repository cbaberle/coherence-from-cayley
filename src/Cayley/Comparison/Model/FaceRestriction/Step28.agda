{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- Restriction to a face commutes with the lifting of a substitution along a
-- type.
--
-- For a face τ, a map f : Δ → Γ, and a type A over Γ:
--
--   upc f A  : Rτm (f ↑) ∘ (ι▷ Δ (A [f]) ∘ χm (cv-sym (rrx₃ f A)))
--              ≈s ι▷ Γ A ∘ (Rτm f) ↑
--
-- both maps Rτ Δ ▷ (RτD A) [Rτm f] → Rτ (Γ ▷ A).  χm (Conversions.Step25,
-- Syntax.Base's ⟨ wk , coe vz ⟩) moves the type component from (RτD A)
-- [Rτm f] to RτD (A [f]) along the inverse of rrx₃ (FaceRestriction.Step21).
--
--   upcc f A       the same with Conversions.Step22's χc (the conversion's
--                  map with judgmental components) in place of χm, level by
--                  level.  Skeleta: at (s , q) the left side is (f s , φ (ρD
--                  (cvS (cv-sym rrx) q))) and the right side (f s , ρD
--                  (φ q)), on the nose; they agree by rrx's boundary lemma
--                  at that level (FaceRestriction.Step20.P,
--                  FaceRestriction.Step21.P₂, FaceRestriction.Step27.P₃) and
--                  cvS-sym.  Labels: both are pairs with the same first
--                  component (f's label map), the second a coercion of the
--                  given label (sndχcLc), so each level is trFR and clΣ-eq;
--   upc            upcc after Conversions.Step35.χmc (χm ≈s χc), by ∘C and
--                  seq-trans, instantiated at K = 3.
--
-- Checking note.  The clause cannot be proved level by level with χm
-- itself: the level-2 part of the statement is about fstᵉ (χm 3 dc),
-- and comparing it with χm 2 (fstᵉ dc) (χS's form at level 2) does not
-- finish in 60 s (the coerced variable, fstᵉ (coeT 3 …) against
-- coeT 2 …, is the slow part).  χc's projections are judgmentally
-- the lower χc's, and the generic χmc moves between the two.
-- The level-3 label comparison is the expensive part of the module
-- (about 8 s and 5–10 GB): the label's type, read through Rτm (f ↑) and
-- ι▷, is judgmentally (RτD (A [f]))'s at cvS, but seeing so normalises
-- ρD₂ and cvS on both sides (a stated pairL keeps it to one place).
------------------------------------------------------------------------

module Cayley.Comparison.Model.FaceRestriction.Step28 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; reflᵉ ; Thᵉ ; _⊙ᵉ_ ; _≡ᶠ_ ; reflᶠ ; apᶠ)
open import Cayley.Comparison.Model.OuterTransport using (trF ; _∙ᶠ_)
open import Cayley.Comparison.Model.OuterSigma using (_,ᵉ_ ; fstᵉ ; sndᵉ)
open import Cayley.Comparison.Model.Contexts using (CTw ; CS ; DTw ; DSk ; module LvlR)
open import Cayley.Comparison.Model.Terms using (ext ; CLΣ)
open import Cayley.Comparison.Model.Reindexing using (CMap ; rx ; φ ; module LvlM ; CoeOf ; cmk ; c-co ; c-inv ; c-same)
open import Cayley.Comparison.Model.MapComposition using (cm∘ ; upm)
open import Cayley.Comparison.Model.Conversions.Base using (cvS ; cv-sym ; cvS-sym)
open import Cayley.Comparison.Model.Conversions.Relations using (Seq ; LvlEq)
open import Cayley.Comparison.Model.Conversions.Step01 using (seq-refl ; seq-trans)
open import Cayley.Comparison.Model.Conversions.Step03 using (clΣ-eq ; ∘C)
open import Cayley.Comparison.Model.Conversions.Step25 using (χm)
open import Cayley.Comparison.Model.Conversions.Step22 using (χc)
open import Cayley.Comparison.Model.Conversions.Step35 using (χmc ; sndχcLc)
open import Cayley.Comparison.Model.FaceRestriction.Restriction using (module Restr)
open import Cayley.Comparison.Model.FaceRestriction.Step03 using (N1 ; N2 ; N3 ; module RI)
open import Cayley.Comparison.Model.FaceRestriction.Step11 using (trFR ; module IX)
open import Cayley.Comparison.Model.FaceRestriction.Step20 using (module RX)
open import Cayley.Comparison.Model.FaceRestriction.Step21 using (module RX3)
open import Cayley.Comparison.Model.FaceRestriction.Step27 using (module RU0)

------------------------------------------------------------------------
-- Two labels of Γ ▷ A over a path of lower skeleta with the same first
-- component, with the same Γ-label and the A-labels coercions of each
-- other (clΣ-eq at suc, when the first components agree on the nose).
-- Stated with the shared first component, so that a use does not compare
-- the two lower skeleta.

pairL : {k d : ℕᵉ} (Γ : CTw (suc (suc k)) d) (A : DTw (suc (suc k)) Γ) (σ : Thᵉ (suc (suc k)) (suc d))
        {a : CS (suc k) (fstᵉ Γ) σ} {X X' : DSk (suc k) (fstᵉ Γ) (fstᵉ A) σ a}
        (p : _≡ᶠ_ {A = Σ (CS (suc k) (fstᵉ Γ) σ) (DSk (suc k) (fstᵉ Γ) (fstᵉ A) σ)} (a , X) (a , X'))
        (x : LvlR.CL (sndᵉ Γ) σ a) {z : sndᵉ A σ a x X} {z' : sndᵉ A σ a x X'} → CoeOf z' z
      → trF {S = λ i → CS (suc k) (ext (suc k) (fstᵉ Γ) (fstᵉ A)) i} (λ i c → CLΣ (suc k) Γ A i c) reflᵉ p (x , z)
        ≡ᶠ (x , z')
pairL Γ A σ reflᶠ x h = apᶠ (λ w → (x , w)) (c-same (cmk reflᶠ reflᶠ) h)

module UPC {d d' : ℕᵉ} (τ : Thᵉ (suc d') (suc d)) where
  open Restr τ
  open RI τ
  open IX τ

  module _ {Δ Γ : CTw N3 d} (f : CMap N3 Δ Γ) (A : DTw N3 Γ) where
    private
      Δ₀ = fstᵉ Δ
      Γ₀ = fstᵉ Γ
      f₀ = fstᵉ f
      A₀ = fstᵉ A
      Δ₀₀ = fstᵉ Δ₀
      Γ₀₀ = fstᵉ Γ₀
      f₀₀ = fstᵉ f₀
      A₀₀ = fstᵉ A₀
      -- the types over Rτ Δ: S (source of χ) and T (its target)
      S₃ = rx N3 (Rτm₃ f) (RτD₃ Γ A)
      S₂ = rx N2 (Rτm₂ f₀) (RτD₂ Γ₀ A₀)
      S₁ = rx N1 (Rτm₁ f₀₀) (RτD₁ Γ₀₀ A₀₀)
      R₃ = rx N3 f A
      R₂ = rx N2 f₀ A₀
      R₁ = rx N1 f₀₀ A₀₀
      T₃ = RτD₃ Δ R₃
      T₂ = RτD₂ Δ₀ R₂
      T₁ = RτD₁ Δ₀₀ R₁
      e₃ = RX3.rrx₃ τ {Δ} {Γ} f A
      e₂ = fstᵉ e₃
      e₁ = fstᵉ e₂
      dc₃ = cv-sym N3 {d'} {Rτ₃ Δ} {T₃} {S₃} e₃
      dc₂ = fstᵉ dc₃
      dc₁ = fstᵉ dc₂
      module M = LvlM (sndᵉ f)
      module M₀ = LvlM (sndᵉ f₀)
      module M₀₀ = LvlM (sndᵉ f₀₀)

    χ : CMap N3 (ext N3 (Rτ₃ Δ) S₃) (ext N3 (Rτ₃ Δ) T₃)
    χ = χm N3 {d'} {Rτ₃ Δ} {S₃} {T₃} dc₃

    χ' : CMap N3 (ext N3 (Rτ₃ Δ) S₃) (ext N3 (Rτ₃ Δ) T₃)
    χ' = χc N3 {d'} {Rτ₃ Δ} {S₃} {T₃} dc₃

    LHS : CMap N3 (ext N3 (Rτ₃ Δ) S₃) (Rτ₃ (ext N3 Γ A))
    LHS = cm∘ N3 (Rτm₃ (upm N3 f A)) (cm∘ N3 (ι▷ Δ R₃) χ)

    LHS' : CMap N3 (ext N3 (Rτ₃ Δ) S₃) (Rτ₃ (ext N3 Γ A))
    LHS' = cm∘ N3 (Rτm₃ (upm N3 f A)) (cm∘ N3 (ι▷ Δ R₃) χ')

    RHS : CMap N3 (ext N3 (Rτ₃ Δ) S₃) (Rτ₃ (ext N3 Γ A))
    RHS = cm∘ N3 (ι▷ Γ A) (upm N3 (Rτm₃ f) (RτD₃ Γ A))

    ------------------------------------------------------------------
    -- The skeleton comparisons: rrx's boundary lemmas after cvS-sym.

    Q₁ : {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d')) (s : CS N1 (Rτ₁ Δ₀₀) σ) (q : DSk N1 (Rτ₁ Δ₀₀) S₁ σ s)
       → φ N1 f₀₀ A₀₀ (τ ⊙ᵉ σ) s (D1.ρD₁ Δ₀₀ R₁ σ s (cvS N1 {d'} {Rτ₁ Δ₀₀} {S₁} {T₁} dc₁ σ s q))
         ≡ᶠ D1.ρD₁ Γ₀₀ A₀₀ σ (M₀₀.mS (τ ⊙ᵉ σ) s) (φ N1 (Rτm₁ f₀₀) (RτD₁ Γ₀₀ A₀₀) σ s q)
    Q₁ σ s q =
      RX.P τ {Δ₀} {Γ₀} f₀ A₀ σ s (cvS N1 {d'} {Rτ₁ Δ₀₀} {S₁} {T₁} dc₁ σ s q)
      ∙ᶠ apᶠ (λ z → D1.ρD₁ Γ₀₀ A₀₀ σ (M₀₀.mS (τ ⊙ᵉ σ) s) (φ N1 (Rτm₁ f₀₀) (RτD₁ Γ₀₀ A₀₀) σ s z))
             (cvS-sym N1 {d'} {Rτ₁ Δ₀₀} {T₁} {S₁} e₁ σ s q)

    Q₂ : {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d')) (s : CS N2 (Rτ₂ Δ₀) σ) (q : DSk N2 (Rτ₂ Δ₀) S₂ σ s)
       → φ N2 f₀ A₀ (τ ⊙ᵉ σ) s (D2.ρD₂ Δ₀ R₂ σ s (cvS N2 {d'} {Rτ₂ Δ₀} {S₂} {T₂} dc₂ σ s q))
         ≡ᶠ D2.ρD₂ Γ₀ A₀ σ (M₀.mS (τ ⊙ᵉ σ) s) (φ N2 (Rτm₂ f₀) (RτD₂ Γ₀ A₀) σ s q)
    Q₂ σ s q =
      RX3.P₂ τ {Δ} {Γ} f A σ s (cvS N2 {d'} {Rτ₂ Δ₀} {S₂} {T₂} dc₂ σ s q)
      ∙ᶠ apᶠ (λ z → D2.ρD₂ Γ₀ A₀ σ (M₀.mS (τ ⊙ᵉ σ) s) (φ N2 (Rτm₂ f₀) (RτD₂ Γ₀ A₀) σ s z))
             (cvS-sym N2 {d'} {Rτ₂ Δ₀} {T₂} {S₂} e₂ σ s q)

    Q₃ : {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d')) (s : CS N3 (Rτ₃ Δ) σ) (q : DSk N3 (Rτ₃ Δ) S₃ σ s)
       → φ N3 f A (τ ⊙ᵉ σ) s (D3.ρD₃ Δ R₃ σ s (cvS N3 {d'} {Rτ₃ Δ} {S₃} {T₃} dc₃ σ s q))
         ≡ᶠ D3.ρD₃ Γ A σ (M.mS (τ ⊙ᵉ σ) s) (φ N3 (Rτm₃ f) (RτD₃ Γ A) σ s q)
    Q₃ σ s q =
      RU0.P₃ τ {Δ} {Γ} f A σ s (cvS N3 {d'} {Rτ₃ Δ} {S₃} {T₃} dc₃ σ s q)
      ∙ᶠ apᶠ (λ z → D3.ρD₃ Γ A σ (M.mS (τ ⊙ᵉ σ) s) (φ N3 (Rτm₃ f) (RτD₃ Γ A) σ s z))
             (cvS-sym N3 {d'} {Rτ₃ Δ} {T₃} {S₃} e₃ σ s q)

    ------------------------------------------------------------------
    -- The clause with χc, level by level.

    upcc₁ : Seq N1 (fstᵉ (fstᵉ LHS')) (fstᵉ (fstᵉ RHS))
    upcc₁ = record {} ,ᵉ record
      { mSp = λ σ sq → apᶠ (λ z → M₀₀.mS (τ ⊙ᵉ σ) (fst sq) , z) (Q₁ σ (fst sq) (snd sq))
      ; mLp = λ σ c y →
          trFR (λ i → τ ⊙ᵉ i) {S = λ _ → ⊤} (λ i c' → CLΣ zero Γ₀₀ A₀₀ i c') reflᶠ _
          ∙ᶠ clΣ-eq zero Γ₀₀ A₀₀ (τ ⊙ᵉ σ) reflᶠ (LvlM.mL (sndᵉ (fstᵉ (fstᵉ LHS'))) σ c y)
                    (LvlM.mL (sndᵉ (fstᵉ (fstᵉ RHS))) σ c y) (cmk reflᶠ reflᶠ)
                    (c-inv (sndχcLc zero {Γ = Rτ₁ Δ₀₀} {S₁} {T₁} dc₁ σ c y)) }

    upcc₂ : Seq N2 (fstᵉ LHS') (fstᵉ RHS)
    upcc₂ = upcc₁ ,ᵉ record
      { mSp = λ σ sq → apᶠ (λ z → M₀.mS (τ ⊙ᵉ σ) (fst sq) , z) (Q₂ σ (fst sq) (snd sq))
      ; mLp = λ σ c y →
          trFR (λ i → τ ⊙ᵉ i) {S = λ i → CS N1 (ext N1 Γ₀₀ A₀₀) i} (λ i c' → CLΣ N1 Γ₀ A₀ i c') _ _
          ∙ᶠ pairL Γ₀ A₀ (τ ⊙ᵉ σ) (LvlEq.mSp (sndᵉ upcc₁) σ c) (M₀.mL (τ ⊙ᵉ σ) (fst c) (fst y))
                   (c-inv (c-co (sndᵉ dc₂ σ (fst c) (fst y) (snd c)) (snd y))) }

    upcc : Seq N3 LHS' RHS
    upcc = upcc₂ ,ᵉ record
      { mSp = λ σ sq → apᶠ (λ z → M.mS (τ ⊙ᵉ σ) (fst sq) , z) (Q₃ σ (fst sq) (snd sq))
      ; mLp = λ σ c y →
          trFR (λ i → τ ⊙ᵉ i) {S = λ i → CS N2 (ext N2 Γ₀ A₀) i} (λ i c' → CLΣ N2 Γ A i c') _ _
          ∙ᶠ pairL Γ A (τ ⊙ᵉ σ) (LvlEq.mSp (sndᵉ upcc₂) σ c) (M.mL (τ ⊙ᵉ σ) (fst c) (fst y))
                   (c-inv (c-co (sndᵉ dc₃ σ (fst c) (fst y) (snd c)) (snd y))) }

    ------------------------------------------------------------------
    -- The clause as stated, with χm.

    upc : Seq N3 LHS RHS
    upc = seq-trans N3 {f = LHS} {LHS'} {RHS}
            (∘C N3 {f = Rτm₃ (upm N3 f A)} {Rτm₃ (upm N3 f A)} {cm∘ N3 (ι▷ Δ R₃) χ} {cm∘ N3 (ι▷ Δ R₃) χ'}
                (seq-refl N3 (Rτm₃ (upm N3 f A)))
                (∘C N3 {f = ι▷ Δ R₃} {ι▷ Δ R₃} {χ} {χ'} (seq-refl N3 (ι▷ Δ R₃)) (χmc N3 {d'} {Rτ₃ Δ} {S₃} {T₃} dc₃)))
            upcc
