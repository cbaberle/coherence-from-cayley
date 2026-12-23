{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- The comparison map for context extension and its inverse compose to the
-- identities, and are compatible with weakening.
--
-- For a face τ, a context Γ, and a type A:
--
--   ι◁ι▷ Γ A : Seq 3 (ι◁ ∘ ι▷) (id (Rτ Γ ▷ RτD A)),
--   ι▷ι◁ Γ A : Seq 3 (ι▷ ∘ ι◁) (id (Rτ (Γ ▷ A))),
--   rwk Γ A  : Seq 3 (Rτm wk ∘ ι▷) wk.
--
-- On skeleta, the outer round trips ρUρD, ρDρU (FaceRestriction.Step17); on
-- labels, reflᶠ at level 0 and one coercion (trF-pairSnd) at levels 1 and 2.
-- rwk is reflᶠ at every level: wk and ι▷ are the identity on the context
-- component of skeleta and labels.
------------------------------------------------------------------------

module Cayley.Comparison.Model.FaceRestriction.Step19 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; suc ; reflᶠ ; symᶠ ; apᶠ ; Thᵉ ; _⊙ᵉ_)
open import Cayley.Comparison.Model.OuterSigma using (_,ᵉ_ ; fstᵉ ; sndᵉ)
open import Cayley.Comparison.Model.Contexts using (LvlR ; CTw ; DTw ; DSk)
open import Cayley.Comparison.Model.Terms using (ext)
open import Cayley.Comparison.Model.Reindexing using (c-co ; c-inv)
open import Cayley.Comparison.Model.Substitution using (wkm)
open import Cayley.Comparison.Model.MapComposition using (idm ; cm∘)
open import Cayley.Comparison.Model.Conversions.Relations using (Seq)
open import Cayley.Comparison.Model.FaceRestriction.Restriction using (module Restr)
open import Cayley.Comparison.Model.FaceRestriction.Step03 using (N1 ; N2 ; N3 ; module RI)
open import Cayley.Comparison.Model.FaceRestriction.Step11 using (module IX)
open import Cayley.Comparison.Model.FaceRestriction.Step17 using (module RU)
open import Cayley.Comparison.Model.FaceRestriction.Step18 using (trF-pairSnd ; module RY)

module RZ {d d' : ℕᵉ} (τ : Thᵉ (suc d') (suc d)) where
  open Restr τ
  open RI τ
  open IX τ
  open RU τ
  open RY τ

  module S1 (Γ : CTw N1 d) (A : DTw N1 Γ) where

    ι◁ι▷₁ : Seq N1 (cm∘ N1 (J1.ι◁₁ Γ A) (I1.ι▷₁ Γ A)) (idm N1 (ext N1 (Rτ₁ Γ) (RτD₁ Γ A)))
    ι◁ι▷₁ = record {} ,ᵉ record
      { mSp = λ σ s → apᶠ (λ z → (fst s , z)) (U1.ρUρD₁ Γ A σ (fst s) (snd s))
      ; mLp = λ σ s x → reflᶠ }

    ι▷ι◁₁ : Seq N1 (cm∘ N1 (I1.ι▷₁ Γ A) (J1.ι◁₁ Γ A)) (idm N1 (Rτ₁ (ext N1 Γ A)))
    ι▷ι◁₁ = record {} ,ᵉ record
      { mSp = λ σ s → apᶠ (λ z → (fst s , z)) (U1.ρDρU₁ Γ A σ (fst s) (snd s))
      ; mLp = λ σ s x → reflᶠ }

  module S2 (Γ : CTw N2 d) (A : DTw N2 Γ) where
    private
      Γ₀ = fstᵉ Γ
      A₀ = fstᵉ A

    ι◁ι▷₂ : Seq N2 (cm∘ N2 (J2.ι◁₂ Γ A) (I2.ι▷₂ Γ A)) (idm N2 (ext N2 (Rτ₂ Γ) (RτD₂ Γ A)))
    ι◁ι▷₂ = S1.ι◁ι▷₁ Γ₀ A₀ ,ᵉ record
      { mSp = λ σ s → apᶠ (λ z → (fst s , z)) (U2.ρUρD₂ Γ A σ (fst s) (snd s))
      ; mLp = λ σ s x →
          trF-pairSnd {S₂ = λ i c → DSk N1 (Rτ₁ Γ₀) (RτD₁ Γ₀ A₀) i c} {T = λ i c → LvlR.CL (sndᵉ Γ) (τ ⊙ᵉ i) c}
                      (λ i c y r → sndᵉ A (τ ⊙ᵉ i) c y (D1.ρD₁ Γ₀ A₀ i c r))
                      (apᶠ (λ z → (fst s , z)) (U1.ρUρD₁ Γ₀ A₀ σ (fst s) (snd s))) (fst x) _
                      (c-inv (c-co (apᶠ (sndᵉ A (τ ⊙ᵉ σ) (fst s) (fst x))
                                        (symᶠ (U1.ρDρU₁ Γ₀ A₀ σ (fst s) (D1.ρD₁ Γ₀ A₀ σ (fst s) (snd s)))))
                                   (snd x))) }

    ι▷ι◁₂ : Seq N2 (cm∘ N2 (I2.ι▷₂ Γ A) (J2.ι◁₂ Γ A)) (idm N2 (Rτ₂ (ext N2 Γ A)))
    ι▷ι◁₂ = S1.ι▷ι◁₁ Γ₀ A₀ ,ᵉ record
      { mSp = λ σ s → apᶠ (λ z → (fst s , z)) (U2.ρDρU₂ Γ A σ (fst s) (snd s))
      ; mLp = λ σ s x →
          trF-pairSnd {S₂ = λ i c → DSk N1 Γ₀ A₀ (τ ⊙ᵉ i) c} {T = λ i c → LvlR.CL (sndᵉ Γ) (τ ⊙ᵉ i) c}
                      (λ i c y r → sndᵉ A (τ ⊙ᵉ i) c y r)
                      (apᶠ (λ z → (fst s , z)) (U1.ρDρU₁ Γ₀ A₀ σ (fst s) (snd s))) (fst x) _
                      (c-inv (c-co (apᶠ (sndᵉ A (τ ⊙ᵉ σ) (fst s) (fst x)) (symᶠ (U1.ρDρU₁ Γ₀ A₀ σ (fst s) (snd s))))
                                   (snd x))) }

  module S3 (Γ : CTw N3 d) (A : DTw N3 Γ) where
    private
      Γ₀ = fstᵉ Γ
      A₀ = fstᵉ A

    ι◁ι▷₃ : Seq N3 (cm∘ N3 (J3.ι◁₃ Γ A) (I3.ι▷₃ Γ A)) (idm N3 (ext N3 (Rτ₃ Γ) (RτD₃ Γ A)))
    ι◁ι▷₃ = S2.ι◁ι▷₂ Γ₀ A₀ ,ᵉ record
      { mSp = λ σ s → apᶠ (λ z → (fst s , z)) (U3.ρUρD₃ Γ A σ (fst s) (snd s))
      ; mLp = λ σ s x →
          trF-pairSnd {S₂ = λ i c → DSk N2 (Rτ₂ Γ₀) (RτD₂ Γ₀ A₀) i c} {T = λ i c → LvlR.CL (sndᵉ Γ) (τ ⊙ᵉ i) c}
                      (λ i c y r → sndᵉ A (τ ⊙ᵉ i) c y (D2.ρD₂ Γ₀ A₀ i c r))
                      (apᶠ (λ z → (fst s , z)) (U2.ρUρD₂ Γ₀ A₀ σ (fst s) (snd s))) (fst x) _
                      (c-inv (c-co (apᶠ (sndᵉ A (τ ⊙ᵉ σ) (fst s) (fst x))
                                        (symᶠ (U2.ρDρU₂ Γ₀ A₀ σ (fst s) (D2.ρD₂ Γ₀ A₀ σ (fst s) (snd s)))))
                                   (snd x))) }

    ι▷ι◁₃ : Seq N3 (cm∘ N3 (I3.ι▷₃ Γ A) (J3.ι◁₃ Γ A)) (idm N3 (Rτ₃ (ext N3 Γ A)))
    ι▷ι◁₃ = S2.ι▷ι◁₂ Γ₀ A₀ ,ᵉ record
      { mSp = λ σ s → apᶠ (λ z → (fst s , z)) (U3.ρDρU₃ Γ A σ (fst s) (snd s))
      ; mLp = λ σ s x →
          trF-pairSnd {S₂ = λ i c → DSk N2 Γ₀ A₀ (τ ⊙ᵉ i) c} {T = λ i c → LvlR.CL (sndᵉ Γ) (τ ⊙ᵉ i) c}
                      (λ i c y r → sndᵉ A (τ ⊙ᵉ i) c y r)
                      (apᶠ (λ z → (fst s , z)) (U2.ρDρU₂ Γ₀ A₀ σ (fst s) (snd s))) (fst x) _
                      (c-inv (c-co (apᶠ (sndᵉ A (τ ⊙ᵉ σ) (fst s) (fst x)) (symᶠ (U2.ρDρU₂ Γ₀ A₀ σ (fst s) (snd s))))
                                   (snd x))) }

  ι◁ι▷ : (Γ : CTw N3 d) (A : DTw N3 Γ) → Seq N3 (cm∘ N3 (ι◁ Γ A) (ι▷ Γ A)) (idm N3 (ext N3 (Rτ₃ Γ) (RτD₃ Γ A)))
  ι◁ι▷ Γ A = S3.ι◁ι▷₃ Γ A

  ι▷ι◁ : (Γ : CTw N3 d) (A : DTw N3 Γ) → Seq N3 (cm∘ N3 (ι▷ Γ A) (ι◁ Γ A)) (idm N3 (Rτ₃ (ext N3 Γ A)))
  ι▷ι◁ Γ A = S3.ι▷ι◁₃ Γ A

  rwk : (Γ : CTw N3 d) (A : DTw N3 Γ)
      → Seq N3 (cm∘ N3 (Rτm₃ (wkm N3 Γ A)) (ι▷ Γ A)) (wkm N3 (Rτ₃ Γ) (RτD₃ Γ A))
  rwk Γ A =
    ((record {} ,ᵉ record { mSp = λ σ s → reflᶠ ; mLp = λ σ s x → reflᶠ })
                ,ᵉ record { mSp = λ σ s → reflᶠ ; mLp = λ σ s x → reflᶠ })
                ,ᵉ record { mSp = λ σ s → reflᶠ ; mLp = λ σ s x → reflᶠ }
