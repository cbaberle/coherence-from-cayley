{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- Restriction of a term to a face commutes with substitution into the term.
--
-- For a face τ, a map f : Δ → Γ, and a term t of A over Γ:
--
--   rtx₂ f A t : RτS (t [f]) ≈[ rrx₂ f A ] (RτS t) [Rτm f]   (TeqH, K = 2)
--   rtx₃ f A t : RτS (t [f]) ≈[ rrx₃ f A ] (RτS t) [Rτm f]   (TeqH, K = 3)
--
-- Every label on either side is a coercion of t's label at
-- (cmS f (τ ⊙ σ) s , mL x), so each level is one c-same (level 1 is
-- reflᶠ).  The links are stated once, over abstract data: coeT-lab and
-- tx-lab at a variable level, RτSₖ-lab over abstract Γ, A, t, and only
-- instantiated in rtx.  Written inline at the closed level 3 the same
-- chain took 70 s and 10.6 GB (the junction types, sndᵉ of rx N3 at two
-- spellings of one skeleton, are compared by unfolding φ and ρD₂ into
-- concrete tuples); stated this way, 6 s and 400 MB.
------------------------------------------------------------------------

module Cayley.Comparison.Model.FaceRestriction.Step22 where

open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; suc ; reflᶠ ; Thᵉ ; _⊙ᵉ_)
open import Cayley.Comparison.Model.OuterSigma using (_,ᵉ_ ; fstᵉ ; sndᵉ)
open import Cayley.Comparison.Model.Contexts using (LvlR ; CTw ; CS ; DTw)
open import Cayley.Comparison.Model.Terms using (DSec)
open import Cayley.Comparison.Model.Reindexing using (CoeOf ; c-co ; c-∘ ; c-same ; CMap ; cmS ; LvlM ; rx)
open import Cayley.Comparison.Model.Substitution using (tx)
open import Cayley.Comparison.Model.Conversions.Base using (Cv ; coeT)
open import Cayley.Comparison.Model.Conversions.Relations using (TeqH)
open import Cayley.Comparison.Model.FaceRestriction.Restriction using (module Restr)
open import Cayley.Comparison.Model.FaceRestriction.Step03 using (N1 ; N2 ; N3)
open import Cayley.Comparison.Model.FaceRestriction.Step20 using (module RX)
open import Cayley.Comparison.Model.FaceRestriction.Step21 using (module RX3)
open import Cayley.Comparison.Model.FaceRestriction.Step06 using (module RS)

------------------------------------------------------------------------
-- The labels of coeT and tx are coercions, at a variable level (so that
-- no instance at a closed level is ever unfolded).

coeT-lab : (k : ℕᵉ) {d : ℕᵉ} {Γ : CTw (suc k) d} {A B : DTw (suc k) Γ} (e : Cv (suc k) Γ A B) (t : DSec (suc k) Γ A)
           (σ : Thᵉ (suc k) (suc d)) (s : CS k (fstᵉ Γ) σ) (x : LvlR.CL (sndᵉ Γ) σ s)
         → CoeOf (sndᵉ (coeT (suc k) {Γ = Γ} {A} {B} e t) σ s x) (sndᵉ t σ s x)
coeT-lab k e t σ s x = c-∘ (c-co _ _) (c-co _ _)

tx-lab : (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw (suc k) d} (f : CMap (suc k) Δ Γ) (A : DTw (suc k) Γ) (t : DSec (suc k) Γ A)
         (σ : Thᵉ (suc k) (suc d)) (s : CS k (fstᵉ Δ) σ) (x : LvlR.CL (sndᵉ Δ) σ s)
       → CoeOf (sndᵉ (tx (suc k) f A t) σ s x) (sndᵉ t σ (cmS k (fstᵉ f) σ s) (LvlM.mL (sndᵉ f) σ s x))
tx-lab k f A t σ s x = c-co _ _

module RT {d d' : ℕᵉ} (τ : Thᵉ (suc d') (suc d)) where
  open Restr τ
  open RS τ

  ----------------------------------------------------------------------
  -- Restriction of terms against reindexing.

  -- The labels of RτS at abstract data.
  RτS₂-lab : (Γ : CTw N2 d) (A : DTw N2 Γ) (t : DSec N2 Γ A) (σ : Thᵉ N2 (suc d')) (s : CS N1 (Rτ₁ (fstᵉ Γ)) σ)
             (x : LvlR.CL (sndᵉ (Rτ₂ Γ)) σ s)
           → CoeOf (sndᵉ (RτS₂ Γ A t) σ s x) (sndᵉ t (τ ⊙ᵉ σ) s x)
  RτS₂-lab Γ A t σ s x = c-co _ _

  RτS₃-lab : (Γ : CTw N3 d) (A : DTw N3 Γ) (t : DSec N3 Γ A) (σ : Thᵉ N3 (suc d')) (s : CS N2 (Rτ₂ (fstᵉ Γ)) σ)
             (x : LvlR.CL (sndᵉ (Rτ₃ Γ)) σ s)
           → CoeOf (sndᵉ (RτS₃ Γ A t) σ s x) (sndᵉ t (τ ⊙ᵉ σ) s x)
  RτS₃-lab Γ A t σ s x = c-co _ _

  rtx₂ : {Δ Γ : CTw N2 d} (f : CMap N2 Δ Γ) (A : DTw N2 Γ) (t : DSec N2 Γ A)
       → TeqH N2 {d'} {Rτ₂ Δ} {RτD₂ Δ (rx N2 f A)} {rx N2 (Rτm₂ f) (RτD₂ Γ A)}
              (RX.rrx₂ τ f A) (RτS₂ Δ (rx N2 f A) (tx N2 f A t)) (tx N2 (Rτm₂ f) (RτD₂ Γ A) (RτS₂ Γ A t))
  rtx₂ {Δ} {Γ} f A t = (record {} ,ᵉ (λ σ s x → reflᶠ)) ,ᵉ
    (λ σ s x →
      c-same (c-∘ (c-co _ _)
             (c-∘ (coeT-lab N1 (RX.rrx₂ τ f A) (RτS₂ Δ (rx N2 f A) (tx N2 f A t)) σ s x)
             (c-∘ (RτS₂-lab Δ (rx N2 f A) (tx N2 f A t) σ s x)
                  (tx-lab N1 f A t (τ ⊙ᵉ σ) s x))))
             (c-∘ (tx-lab N1 (Rτm₂ f) (RτD₂ Γ A) (RτS₂ Γ A t) σ s x)
                  (RτS₂-lab Γ A t σ (cmS N1 (fstᵉ (Rτm₂ f)) σ s) (LvlM.mL (sndᵉ (Rτm₂ f)) σ s x))))

  rtx₃ : {Δ Γ : CTw N3 d} (f : CMap N3 Δ Γ) (A : DTw N3 Γ) (t : DSec N3 Γ A)
       → TeqH N3 {d'} {Rτ₃ Δ} {RτD₃ Δ (rx N3 f A)} {rx N3 (Rτm₃ f) (RτD₃ Γ A)}
              (RX3.rrx₃ τ f A) (RτS₃ Δ (rx N3 f A) (tx N3 f A t)) (tx N3 (Rτm₃ f) (RτD₃ Γ A) (RτS₃ Γ A t))
  rtx₃ {Δ} {Γ} f A t = rtx₂ (fstᵉ f) (fstᵉ A) (fstᵉ t) ,ᵉ
    (λ σ s x →
      c-same (c-∘ (c-co _ _)
             (c-∘ (coeT-lab N2 (RX3.rrx₃ τ f A) (RτS₃ Δ (rx N3 f A) (tx N3 f A t)) σ s x)
             (c-∘ (RτS₃-lab Δ (rx N3 f A) (tx N3 f A t) σ s x)
                  (tx-lab N2 f A t (τ ⊙ᵉ σ) s x))))
             (c-∘ (tx-lab N2 (Rτm₃ f) (RτD₃ Γ A) (RτS₃ Γ A t) σ s x)
                  (RτS₃-lab Γ A t σ (cmS N2 (fstᵉ (Rτm₃ f)) σ s) (LvlM.mL (sndᵉ (Rτm₃ f)) σ s x))))
