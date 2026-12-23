{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- The bases of the restricted and of the original J-term have related labels
-- at every level, as Step76 asks.
--
-- For a face τ, over abstract Γ, D, B, b, a base d₀ : B whose labels are
-- coercions of b's at every face of Γ's simplex (HL0 … HL2, one per
-- level: d₀ is a coercion of b, in the form the recursion meets it, the
-- restriction of the original's coe e₀ b to level 3), a type B′ over Rτ Γ
-- and any conversion E : RτD D ≈ B′, the original base d₀ and the restricted
-- base coe E (RτS b) are related by SX0, SX1 and SX2: at every face σ of the
-- face's simplex, d₀'s label at τ ⊙ σ is a coercion of the restricted base's
-- at σ.  Each level is one chain of label links: HLk at τ ⊙ σ, RτS's label
-- (FaceRestriction.Step22.RT's RτSₖ-lab; judgmental at level 1), and coeT's
-- label on the restricted side (FaceRestriction.Step22.coeT-lab, in
-- FaceRestriction.Step76's spelling coeTlab₂, coeTlab₃).  Stated in exactly
-- the spelling of FaceRestriction.Step76.rJ's hypotheses (fstᵉ projections
-- of the K = 3 sections).
------------------------------------------------------------------------

module Cayley.Comparison.Model.FaceRestriction.Step81 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; Thᵉ ; _⊙ᵉ_)
open import Cayley.Comparison.Model.OuterSigma using (fstᵉ ; sndᵉ)
open import Cayley.Comparison.Model.Contexts using (CTw ; DTw ; CS ; LvlR)
open import Cayley.Comparison.Model.Terms using (DSec)
open import Cayley.Comparison.Model.Reindexing using (CoeOf ; c-∘ ; c-inv)
open import Cayley.Comparison.Model.Conversions.Base using (Cv ; coeT)
open import Cayley.Comparison.Model.FaceRestriction.Restriction using (module Restr)
open import Cayley.Comparison.Model.FaceRestriction.Step03 using (N1 ; N2 ; N3)
open import Cayley.Comparison.Model.FaceRestriction.Step06 using (module RS)
open import Cayley.Comparison.Model.FaceRestriction.Step22 using (coeT-lab ; module RT)
open import Cayley.Comparison.Model.FaceRestriction.Step69 using (module RJ1)
open import Cayley.Comparison.Model.FaceRestriction.Step76 using (coeTlab₂ ; coeTlab₃)

-- d₀'s labels are coercions of b's, level by level (no face involved).
HL0 : {d : ℕᵉ} (Γ : CTw N3 d) {D B : DTw N3 Γ} (d₀ : DSec N3 Γ B) (b : DSec N3 Γ D) → SSet₁
HL0 {d} Γ d₀ b = (σ : Thᵉ N1 (suc d)) (γ : LvlR.CL (sndᵉ (fstᵉ (fstᵉ Γ))) σ tt)
               → CoeOf (sndᵉ (fstᵉ (fstᵉ d₀)) σ tt γ) (sndᵉ (fstᵉ (fstᵉ b)) σ tt γ)

HL1 : {d : ℕᵉ} (Γ : CTw N3 d) {D B : DTw N3 Γ} (d₀ : DSec N3 Γ B) (b : DSec N3 Γ D) → SSet₁
HL1 {d} Γ d₀ b = (σ : Thᵉ N2 (suc d)) (s : CS N1 (fstᵉ (fstᵉ Γ)) σ) (γ : LvlR.CL (sndᵉ (fstᵉ Γ)) σ s)
               → CoeOf (sndᵉ (fstᵉ d₀) σ s γ) (sndᵉ (fstᵉ b) σ s γ)

HL2 : {d : ℕᵉ} (Γ : CTw N3 d) {D B : DTw N3 Γ} (d₀ : DSec N3 Γ B) (b : DSec N3 Γ D) → SSet₁
HL2 {d} Γ d₀ b = (σ : Thᵉ N3 (suc d)) (s : CS N2 (fstᵉ Γ) σ) (γ : LvlR.CL (sndᵉ Γ) σ s)
               → CoeOf (sndᵉ d₀ σ s γ) (sndᵉ b σ s γ)

module SXG {d d' : ℕᵉ} (τ : Thᵉ (suc d') (suc d)) where
  open Restr τ using (Rτ₃ ; RτD₃)
  open RS τ using (RτS₃)
  open RT τ using (RτS₂-lab ; RτS₃-lab)
  open RJ1 τ using (SX0 ; SX1 ; SX2)

  sx0G : (Γ : CTw N3 d) (D B : DTw N3 Γ) (B' : DTw N3 (Rτ₃ Γ)) (d₀ : DSec N3 Γ B) (b : DSec N3 Γ D)
         (hl : HL0 Γ {D} {B} d₀ b) (E : Cv N3 (Rτ₃ Γ) (RτD₃ Γ D) B')
       → SX0 (fstᵉ (fstᵉ Γ)) (fstᵉ (fstᵉ B)) (fstᵉ (fstᵉ B')) (fstᵉ (fstᵉ d₀))
             (fstᵉ (fstᵉ (coeT N3 {Γ = Rτ₃ Γ} {RτD₃ Γ D} {B'} E (RτS₃ Γ D b))))
  sx0G Γ D B B' d₀ b hl E ρ' γ =
    c-∘ (hl (τ ⊙ᵉ ρ') γ)
        (c-inv (coeT-lab zero {Γ = fstᵉ (fstᵉ (Rτ₃ Γ))} {fstᵉ (fstᵉ (RτD₃ Γ D))} {fstᵉ (fstᵉ B')}
                         (fstᵉ (fstᵉ E)) (fstᵉ (fstᵉ (RτS₃ Γ D b))) ρ' tt γ))

  sx1G : (Γ : CTw N3 d) (D B : DTw N3 Γ) (B' : DTw N3 (Rτ₃ Γ)) (d₀ : DSec N3 Γ B) (b : DSec N3 Γ D)
         (hl : HL1 Γ {D} {B} d₀ b) (E : Cv N3 (Rτ₃ Γ) (RτD₃ Γ D) B')
       → SX1 (fstᵉ Γ) (fstᵉ B) (fstᵉ B') (fstᵉ d₀) (fstᵉ (coeT N3 {Γ = Rτ₃ Γ} {RτD₃ Γ D} {B'} E (RτS₃ Γ D b)))
  sx1G Γ D B B' d₀ b hl E ρ' s γ =
    c-∘ (hl (τ ⊙ᵉ ρ') s γ)
        (c-∘ (c-inv (RτS₂-lab (fstᵉ Γ) (fstᵉ D) (fstᵉ b) ρ' s γ))
             (c-inv (coeTlab₂ {d'} {Rτ₃ Γ} {RτD₃ Γ D} {B'} E (RτS₃ Γ D b) ρ' s γ)))

  sx2G : (Γ : CTw N3 d) (D B : DTw N3 Γ) (B' : DTw N3 (Rτ₃ Γ)) (d₀ : DSec N3 Γ B) (b : DSec N3 Γ D)
         (hl : HL2 Γ {D} {B} d₀ b) (E : Cv N3 (Rτ₃ Γ) (RτD₃ Γ D) B')
       → SX2 Γ B B' d₀ (coeT N3 {Γ = Rτ₃ Γ} {RτD₃ Γ D} {B'} E (RτS₃ Γ D b))
  sx2G Γ D B B' d₀ b hl E σ s γ =
    c-∘ (hl (τ ⊙ᵉ σ) s γ)
        (c-∘ (c-inv (RτS₃-lab Γ D b σ s γ))
             (c-inv (coeTlab₃ {d'} {Rτ₃ Γ} {RτD₃ Γ D} {B'} E (RτS₃ Γ D b) σ s γ)))
