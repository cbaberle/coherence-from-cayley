{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- Restriction to a face commutes with identity types, and with the map that
-- a term gives into the extended context.
--
-- For a face τ, a context Γ, a type A, and terms s and t:
--
--   rsm₃ A t   : Rτm ⟨t⟩ ≈s ι▷ ∘ ⟨RτS t⟩
--                (Seq; skeleta by ρD-dsk, labels by trF-pairP: the trF of
--                a pair along a path in its second component is the
--                coercion of the second component);
--   rId A s t  : Cv (Rτ Γ) (RτD (Id A s t)) (Id (RτD A) (RτS s) (RτS t)),
--                with Id A s t = IdV A s [⟨t⟩] (Model.IdentityTypes.IdT):
--                rrx₃ for ⟨t⟩, rxEq along rsm₃, compT for ι▷ ∘ ⟨RτS t⟩, and
--                rxCv of FaceRestriction.Step43's rIdV.
-- rsm₃ is one term over all three levels: with the level-2 Seq as its
-- first component, Seq N2 at two spellings of the same maps is compared
-- by unfolding the LvlM records (25 s, 5 GB); inline, under a second.
------------------------------------------------------------------------

module Cayley.Comparison.Model.FaceRestriction.Step44 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; suc ; reflᵉ ; _≡ᶠ_ ; reflᶠ ; symᶠ ; apᶠ ; coeᶠ ; Thᵉ ; _⊙ᵉ_)
open import Cayley.Comparison.Model.OuterTransport using (trF)
open import Cayley.Comparison.Model.OuterSigma using (_,ᵉ_ ; fstᵉ ; sndᵉ)
open import Cayley.Comparison.Model.Contexts using (LvlR ; CTw ; CS ; DTw ; DSk)
open import Cayley.Comparison.Model.Terms using (ext ; DSec)
open import Cayley.Comparison.Model.Reindexing using (rx)
open import Cayley.Comparison.Model.MapComposition using (cm∘)
open import Cayley.Comparison.Model.BasedPaths using (P)
open import Cayley.Comparison.Model.IdentityTypes using (sm ; IdT)
open import Cayley.Comparison.Model.Conversions.Base using (Cv ; cv-trans)
open import Cayley.Comparison.Model.Conversions.Relations using (Seq ; rxEq)
open import Cayley.Comparison.Model.Conversions.Step01 using (compT)
open import Cayley.Comparison.Model.Conversions.Step02 using (rxCv)
open import Cayley.Comparison.Model.FaceRestriction.Restriction using (module Restr)
open import Cayley.Comparison.Model.FaceRestriction.Step03 using (N1 ; N2 ; N3)
open import Cayley.Comparison.Model.FaceRestriction.Step11 using (module IX)
open import Cayley.Comparison.Model.FaceRestriction.Step21 using (module RX3)
open import Cayley.Comparison.Model.FaceRestriction.Step06 using (module RS)
open import Cayley.Comparison.Model.FaceRestriction.Step43 using (module RV)

-- The trF of a pair along a path in the second component of its index.
trF-pairP : {I : SSet} {S₁ : I → Set} {S₂ : (i : I) → S₁ i → Set} {T₁ : (i : I) → S₁ i → Set}
            (B : (i : I) (c : Σ (S₁ i) (S₂ i)) → T₁ i (fst c) → Set) {i : I} {s : S₁ i} {u v : S₂ i s}
            (p : u ≡ᶠ v) (x : T₁ i s) (y : B i (s , u) x)
          → trF {S = λ i → Σ (S₁ i) (S₂ i)} (λ i c → Σ (T₁ i (fst c)) (B i c)) {i} reflᵉ (apᶠ (λ z → (s , z)) p) (x , y)
            ≡ᶠ (x , coeᶠ (apᶠ (λ z → B i (s , z) x) p) y)
trF-pairP B reflᶠ x y = reflᶠ

module RQ {d d' : ℕᵉ} (τ : Thᵉ (suc d') (suc d)) where
  open Restr τ
  open IX τ
  open RS τ
  open RV τ

  ----------------------------------------------------------------------
  -- Restriction of the section map.

  -- All three levels in one term: reusing the level-2 Seq as the first
  -- component would compare Seq N2 at two spellings of the same maps,
  -- which unfolds the LvlM records (25 s); built inline, each level is
  -- checked against the projected field types (under a second).
  rsm₃ : (Γ : CTw N3 d) (A : DTw N3 Γ) (t : DSec N3 Γ A)
       → Seq N3 (Rτm₃ (sm N3 Γ A t)) (cm∘ N3 (I3.ι▷₃ Γ A) (sm N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A t)))
  rsm₃ Γ A t =
    ((record {} ,ᵉ record
       { mSp = λ σ s → apᶠ (λ z → (s , z)) (symᶠ (ρD-dsk₁ Γ₁ A₁ t₁ σ s))
       ; mLp = λ σ s x → reflᶠ })
     ,ᵉ record
       { mSp = λ σ s → apᶠ (λ z → (s , z)) (symᶠ (ρD-dsk₂ Γ₀ A₀ t₀ σ s))
       ; mLp = λ σ s x →
           trF-pairP {S₁ = λ i → CS N1 Γ₁ (τ ⊙ᵉ i)} {S₂ = λ i c → DSk N1 Γ₁ A₁ (τ ⊙ᵉ i) c}
                     {T₁ = λ i c → LvlR.CL (sndᵉ Γ₀) (τ ⊙ᵉ i) c} (λ i c y → sndᵉ A₀ (τ ⊙ᵉ i) (fst c) y (snd c))
                     (symᶠ (ρD-dsk₁ Γ₁ A₁ t₁ σ s)) x (sndᵉ t₀ (τ ⊙ᵉ σ) s x) })
    ,ᵉ record
       { mSp = λ σ s → apᶠ (λ z → (s , z)) (symᶠ (ρD-dsk₃ Γ A t σ s))
       ; mLp = λ σ s x →
           trF-pairP {S₁ = λ i → CS N2 Γ₀ (τ ⊙ᵉ i)} {S₂ = λ i c → DSk N2 Γ₀ A₀ (τ ⊙ᵉ i) c}
                     {T₁ = λ i c → LvlR.CL (sndᵉ Γ) (τ ⊙ᵉ i) c} (λ i c y → sndᵉ A (τ ⊙ᵉ i) (fst c) y (snd c))
                     (symᶠ (ρD-dsk₂ Γ₀ A₀ t₀ σ s)) x (sndᵉ t (τ ⊙ᵉ σ) s x) }
    where
      Γ₀ = fstᵉ Γ
      A₀ = fstᵉ A
      t₀ = fstᵉ t
      Γ₁ = fstᵉ Γ₀
      A₁ = fstᵉ A₀
      t₁ = fstᵉ t₀

  ----------------------------------------------------------------------
  -- The Id clause.

  rId : (Γ : CTw N3 d) (A : DTw N3 Γ) (s t : DSec N3 Γ A)
      → Cv N3 (Rτ₃ Γ) (RτD₃ Γ (IdT N3 Γ A s t)) (IdT N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A s) (RτS₃ Γ A t))
  rId Γ A s t =
    cv-trans N3 {Γ = Rτ₃ Γ} {Y₀} {Y₁} {Y₄}
             (RX3.rrx₃ τ (sm N3 Γ A t) (P N3 Γ A s))
      (cv-trans N3 {Γ = Rτ₃ Γ} {Y₁} {Y₂} {Y₄}
                (rxEq N3 {Δ = Rτ₃ Γ} {Rτ₃ (ext N3 Γ A)} {Rτm₃ (sm N3 Γ A t)} {cm∘ N3 ι sm'} (rsm₃ Γ A t) PR)
        (cv-trans N3 {Γ = Rτ₃ Γ} {Y₂} {Y₃} {Y₄}
                  (compT N3 ι sm' PR)
                  (rxCv N3 sm' {rx N3 ι PR} {P N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A s)} (rIdV₃ Γ A s))))
    where
      ι = I3.ι▷₃ Γ A
      sm' = sm N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A t)
      PR = RτD₃ (ext N3 Γ A) (P N3 Γ A s)
      Y₀ = RτD₃ Γ (IdT N3 Γ A s t)
      Y₁ = rx N3 (Rτm₃ (sm N3 Γ A t)) PR
      Y₂ = rx N3 (cm∘ N3 ι sm') PR
      Y₃ = rx N3 sm' (rx N3 ι PR)
      Y₄ = IdT N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A s) (RτS₃ Γ A t)
