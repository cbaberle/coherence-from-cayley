{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- At level 0 the free-face hypothesis is stated over the data of one
-- identity type, because there the canonical substitution contains the whole
-- associator.
--
-- At level 0 the reading δ₀ = ⟦ κ₀ ⟧ wᵣ of the canonical substitution
-- contains the whole associator
-- (Support.CanonicalSubstitutionBase.AtL.κ-base, with θ = id), its free
-- face included, so the form of (H1) in Assembly.SupportForms (LiftForm,
-- over a δ independent of the value) is not available there.  But the
-- level-0 lift family reads δ₀ only through the data of the identity step of
-- the free-face property (Support.FreeFaceProperty.FF.grId): the hom-type's
-- readings, the source ends, and the two translated ends 𝒞t s, 𝒞t t.  The
-- property holds for every such datum, whatever the ends
-- (Support.FreeFaceGeneric.IdTot.idTot).  So at level 0 the hypothesis (H1)
-- is stated over that datum instead of δ:
--
--   LiftFormP     LiftForm over any free-face package (Arg, PtA, LiftA);
--   lfCP          its contractibility, from the free-face property for the
--                 package;
--   IdArg         the identity step's datum (a record, in Set₁);
--   IdPt, IdLift  the free face (the Cmp-point of the path) and its
--                 lifts; idFF: the free-face property for every datum.
--
-- At level 0, A = hom x₇ c₇ and s, t are bodyα's composites, so the datum
-- reads δ₀'s associator only through 𝒞t s and 𝒞t t, at words that start at
-- the new root (LevelZero.Ends).  (H1) at level 0 is LiftFormP IdArg IdPt
-- IdLift.
------------------------------------------------------------------------

module Cayley.Comparison.Support.LevelZero.Statement where

open import Cayley.Foundations.Prelude hiding (⟨_⟩)
open import Cayley.Foundations.Equivalences using (Σ-fib ; Σ-base)
open import Cayley.Foundations.IteratedIdentity using (contr-≃)
open import Cayley.Correctness.Syntax.Base
open Syntax
open import Cayley.Correctness.Evaluation.K4Template using (symJ ; trJ)
open import Cayley.Correctness.Syntax.RelationalModel using (PathOver2)
open import Cayley.Correctness.Evaluation.RelationalGeneric using (symJR ; trJR)
open import Cayley.Correctness.Evaluation.StrictLifts using (PO)
open import Cayley.Comparison.Support.FreeFaceGeneric using (module IdTot)
open import Cayley.Comparison.DependentSide.Layers using (layerΠ)

------------------------------------------------------------------------
-- LiftForm over a free-face package.

module _ {ℓ : Level} (Arg : Set ℓ) (PtA : Arg → Set) (LiftA : (a : Arg) → PtA a → Set) where

  LiftFormP : (A : Set) → (A → Set) → Set (lsuc lzero ⊔ ℓ)
  LiftFormP A B =
    Σ Set (λ I → Σ (I → Arg) (λ δ →
      Σ (A ≃ ((i : I) → PtA (δ i))) (λ eA → (a : A) → B a ≃ ((i : I) → LiftA (δ i) (fst eA a i)))))

  lfCP : ((a : Arg) → isContr (Σ (PtA a) (LiftA a))) → {A : Set} {B : A → Set} → LiftFormP A B → isContr (Σ A B)
  lfCP ffA (I , δ , eA , eB) =
    contr-≃ (Σ-fib eB ● Σ-base eA (λ f → (i : I) → LiftA (δ i) (f i)))
            (layerΠ I (λ i → PtA (δ i)) (λ i → LiftA (δ i)) (λ i → ffA (δ i)))

------------------------------------------------------------------------
-- The identity step's datum, and (FF) for every datum.

record IdArg : Set₁ where
  field
    A₁ A₂ : Set
    R     : A₁ → A₂ → Set
    Pω    : A₂ → Set
    T₁    : A₁ → Set
    T₂    : A₂ → Set
    Tᵣ    : (a₁ : A₁) (a₂ : A₂) → R a₁ a₂ → T₁ a₁ → T₂ a₂ → Set
    Tω    : (a₂ : A₂) → Pω a₂ → T₂ a₂ → Set
    gA    : (a₁ : A₁) (l₁ : T₁ a₁) → isContr (IdTot.Tot R Pω T₁ T₂ Tᵣ Tω a₁ l₁)
    s₁ t₁ : A₁
    p₁    : s₁ ≡ t₁
    s₂ t₂ : A₂
    sᵣ    : R s₁ s₂
    tᵣ    : R t₁ t₂
    š     : Pω s₂
    ť     : Pω t₂
    Ŝ₁    : T₁ s₁
    T̂₁    : T₁ t₁
    Ŝ₂    : T₂ s₂
    T̂₂    : T₂ t₂
    Ŝᵣ    : Tᵣ s₁ s₂ sᵣ Ŝ₁ Ŝ₂
    T̂ᵣ    : Tᵣ t₁ t₂ tᵣ T̂₁ T̂₂
    Ŝω    : Tω s₂ š Ŝ₂
    T̂ω    : Tω t₂ ť T̂₂
    lf₁   : Ŝ₁ ≡ trJ T₁ (symJ p₁) T̂₁

module _ (a : IdArg) where

  open IdArg a

  IdPt : Set
  IdPt = Σ (s₂ ≡ t₂) (λ z₂ → PathOver2 R p₁ z₂ sᵣ tᵣ × PO Pω z₂ š ť)

  IdLift : IdPt → Set
  IdLift z =
    Σ (Ŝ₂ ≡ trJ T₂ (symJ (fst z)) T̂₂) (λ lf₂ →
        PathOver2 (Tᵣ s₁ s₂ sᵣ) lf₁ lf₂ Ŝᵣ
                  (trJR R T₁ T₂ Tᵣ (symJ p₁) (symJ (fst z)) (symJR R p₁ (fst z) (fst (snd z))) T̂ᵣ)
      × PO (Tω s₂ š) lf₂ Ŝω (IdTot.trΩb R Pω T₁ T₂ Tᵣ Tω (fst z) (snd (snd z)) T̂ω))

  idFF : isContr (Σ IdPt IdLift)
  idFF = IdTot.idTot R Pω T₁ T₂ Tᵣ Tω gA p₁ sᵣ tᵣ š ť Ŝᵣ T̂ᵣ Ŝω T̂ω lf₁
