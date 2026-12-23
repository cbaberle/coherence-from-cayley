{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- The level-by-level relation between two boundaries is unchanged when the
-- point that one of them is read from moves along an outer path.
------------------------------------------------------------------------

module Cayley.Comparison.Model.FaceRestriction.Step16 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; suc ; _≡ᶠ_ ; reflᶠ ; Thᵉ)
open import Cayley.Comparison.Model.Contexts using (CTw ; CS ; DTw ; DSk)
open import Cayley.Comparison.Model.Conversions.Step09 using (DCo)

------------------------------------------------------------------------
-- Along outer paths of pairs.

dco-sndP : (k : ℕᵉ) {d : ℕᵉ} {Γ Δ : CTw k d} {A : DTw k Γ} {B : DTw k Δ} {m : ℕᵉ} {σ : Thᵉ (suc m) (suc d)}
           {s' : CS k Δ σ} {P Q : Σ (CS k Γ σ) (DSk k Γ A σ)} (w : DSk k Δ B σ s') → P ≡ᶠ Q
         → DCo k {d} {Γ} {Δ} {A} {B} {m} {σ} {fst Q} {s'} (snd Q) w
         → DCo k {d} {Γ} {Δ} {A} {B} {m} {σ} {fst P} {s'} (snd P) w
dco-sndP k w reflᶠ h = h
