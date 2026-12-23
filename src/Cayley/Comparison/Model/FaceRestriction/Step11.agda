{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- The comparison map ι▷ for context extension: from the extension of a
-- restricted context by a restricted type to the restriction of the extended
-- context.
--
--   ι▷ₖ Γ A : CMap k (Rτ Γ ▷ RτD A) (Rτ (Γ ▷ A)),   k = 1, 2, 3,
--
-- over abstract Γ and A, along any face τ.  Both skeleta are pairs over
-- CS k Γ (τ ⊙ σ) (Model.Terms.ext; FaceRestriction.Restriction.CSRτ₃): ι▷ is
-- the identity on the context component and ρD on the type component, and
-- the identity on labels (the two label families are the same Σ, since RτD
-- A's label at σ over q is A's at τ ⊙ σ over ρD q).
--
--   mS-res         pairE along ⊙ᵉ-assoc, with ρDₖ-nat
--                  (FaceRestriction.Restriction, FaceRestriction.Step03);
--   mS-dec         reflᶠ (ρDₖ₊₁'s first component is ρDₖ);
--   mL-lab         the restricted trF is the unrestricted one (trFR),
--                  then one helper per level (hML₀₋₂) that matches the
--                  path ⊙ᵉ-assoc and the coherence paths generically.
------------------------------------------------------------------------

module Cayley.Comparison.Model.FaceRestriction.Step11 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; _≡ᵉ_ ; reflᵉ ; _≡ᶠ_ ; reflᶠ ; symᶠ ; Thᵉ ; _⊙ᵉ_ ; ⊙ᵉ-assoc ; ix ; ix-tab)
open import Cayley.Comparison.Model.OuterTransport using (trᵉ ; trF ; _∙ᶠ_ ; pairE)
open import Cayley.Comparison.Model.OuterSigma using (_,ᵉ_ ; fstᵉ ; sndᵉ)
open import Cayley.Comparison.Model.Contexts using (LvlR ; CTw ; CS ; res ; DTw ; DSk ; dres)
open import Cayley.Comparison.Model.Terms using (ext ; SigL ; CLΣ)
open import Cayley.Comparison.Model.Reindexing using (CMap)
open import Cayley.Comparison.Model.FaceRestriction.Restriction using (module Restr)
open import Cayley.Comparison.Model.FaceRestriction.Step03 using (N1 ; N2 ; N3 ; module RI)

-- A trF along reflᵉ over a reindexed family is the trF over the family.
trFR : {I J : SSet} (g : J → I) {S : I → Set} (F : (i : I) → S i → Set) {X : J} {u v : S (g X)}
       (p : u ≡ᶠ v) (z : F (g X) u)
     → trF {S = λ i → S (g i)} (λ i x → F (g i) x) {X} reflᵉ p z ≡ᶠ trF {S = S} F {g X} reflᵉ p z
trFR g F reflᶠ z = reflᶠ

module IX {d d' : ℕᵉ} (τ : Thᵉ (suc d') (suc d)) where
  open Restr τ
  open RI τ

  ----------------------------------------------------------------------
  -- K = 1.

  module I1 (Γ : CTw N1 d) (A : DTw N1 Γ) where

    hML : {i j : Thᵉ N1 (suc d)} (a : i ≡ᵉ j) (l : LvlR.CL (sndᵉ Γ) i tt)
          (z : sndᵉ A j tt (L0.hLB (sndᵉ Γ) a l) tt) (z' : sndᵉ A i tt l tt) → z' ≡ᶠ D1.hY Γ A a l z
        → (p : tt ≡ᶠ tt)
        → trF {S = λ _ → ⊤} (λ i' c → CLΣ zero Γ A i' c) {j} reflᵉ p (L0.hLB (sndᵉ Γ) a l , z)
          ≡ᶠ L0.hLB (SigL zero Γ A) a (l , z')
    hML reflᵉ l z .z reflᶠ reflᶠ = reflᶠ

    ι▷₁ : CMap N1 (ext N1 (Rτ₁ Γ) (RτD₁ Γ A)) (Rτ₁ (ext N1 Γ A))
    ι▷₁ = record {} ,ᵉ record
      { mS     = λ σ sq → fst sq , D1.ρD₁ Γ A σ (fst sq) (snd sq)
      ; mS-res = λ σ υ sq → symᶠ (pairE {A = λ i → CS N1 Γ i} {B = λ i c → DSk N1 Γ A i c} (⊙ᵉ-assoc τ σ υ) reflᶠ
                                        (D1.ρD₁-nat Γ A σ υ (fst sq) (snd sq)))
      ; mS-dec = λ σ sq → reflᶠ
      ; mL     = λ σ s x → x
      ; mL-lab = λ {m} σ sq υ p →
          trFR (λ i → τ ⊙ᵉ i) {S = λ _ → ⊤} (λ i c → CLΣ zero Γ A i c) p _
          ∙ᶠ hML (⊙ᵉ-assoc τ σ υ) (LvlR.lab (sndᵉ Γ) (τ ⊙ᵉ σ) (fst sq) υ)
                 (ix {N1} {suc m} {λ u → sndᵉ A (τ ⊙ᵉ (σ ⊙ᵉ u)) tt (LvlR.lab (sndᵉ (Rτ₁ Γ)) σ (fst sq) u) tt} (snd (snd sq)) υ)
                 _
                 (ix-tab {N1} {suc m} {λ u → sndᵉ A ((τ ⊙ᵉ σ) ⊙ᵉ u) tt (LvlR.lab (sndᵉ Γ) (τ ⊙ᵉ σ) (fst sq) u) tt}
                         (λ u → D1.hY Γ A (⊙ᵉ-assoc τ σ u) (LvlR.lab (sndᵉ Γ) (τ ⊙ᵉ σ) (fst sq) u)
                                  (ix {N1} {suc m} {λ u' → sndᵉ A (τ ⊙ᵉ (σ ⊙ᵉ u')) tt (LvlR.lab (sndᵉ (Rτ₁ Γ)) σ (fst sq) u') tt}
                                      (snd (snd sq)) u))
                         υ)
                 p }

  ----------------------------------------------------------------------
  -- K = 2.

  module I2 (Γ : CTw N2 d) (A : DTw N2 Γ) where
    private
      Γ₀ = fstᵉ Γ
      A₀ = fstᵉ A

    hML : {i j : Thᵉ N2 (suc d)} (a : i ≡ᵉ j) {y : CS N1 Γ₀ i} (l : LvlR.CL (sndᵉ Γ) i y)
          {q₂ : DSk N1 Γ₀ A₀ i y} (q₁ : DSk N1 Γ₀ A₀ j (trᵉ (λ i → CS N1 Γ₀ i) a y))
          (P : trF {S = λ i → CS N1 Γ₀ i} (λ i c → DSk N1 Γ₀ A₀ i c) a reflᶠ q₂ ≡ᶠ q₁)
          (z : sndᵉ A j (trᵉ (λ i → CS N1 Γ₀ i) a y) (Ls.hLB (sndᵉ Γ) a l) q₁) (z' : sndᵉ A i y l q₂)
        → z' ≡ᶠ D2.hY Γ A a l q₁ P z
        → (p : _≡ᶠ_ {A = Σ (CS N1 Γ₀ j) (DSk N1 Γ₀ A₀ j)} (trᵉ (λ i → CS N1 Γ₀ i) a y , q₁)
                    (trᵉ (λ i → Σ (CS N1 Γ₀ i) (DSk N1 Γ₀ A₀ i)) a (y , q₂)))
        → trF {S = λ i → Σ (CS N1 Γ₀ i) (DSk N1 Γ₀ A₀ i)} (λ i' c → CLΣ N1 Γ A i' c) {j} reflᵉ p (Ls.hLB (sndᵉ Γ) a l , z)
          ≡ᶠ Ls.hLB (SigL N1 Γ A) a (l , z')
    hML reflᵉ l q₁ reflᶠ z .z reflᶠ reflᶠ = reflᶠ

    ι▷₂ : CMap N2 (ext N2 (Rτ₂ Γ) (RτD₂ Γ A)) (Rτ₂ (ext N2 Γ A))
    ι▷₂ = I1.ι▷₁ Γ₀ A₀ ,ᵉ record
      { mS     = λ σ sq → fst sq , D2.ρD₂ Γ A σ (fst sq) (snd sq)
      ; mS-res = λ σ υ sq → symᶠ (pairE {A = λ i → CS N2 Γ i} {B = λ i c → DSk N2 Γ A i c} (⊙ᵉ-assoc τ σ υ) reflᶠ
                                        (N2.ρD₂-nat Γ A σ υ (fst sq) (snd sq)))
      ; mS-dec = λ σ sq → reflᶠ
      ; mL     = λ σ s x → x
      ; mL-lab = λ {m} σ sq υ p →
          trFR (λ i → τ ⊙ᵉ i) {S = λ i → Σ (CS N1 Γ₀ i) (DSk N1 Γ₀ A₀ i)} (λ i c → CLΣ N1 Γ A i c) p _
          ∙ᶠ hML (⊙ᵉ-assoc τ σ υ) (LvlR.lab (sndᵉ Γ) (τ ⊙ᵉ σ) (fst sq) υ) _
                 (D1.ρD₁-nat Γ₀ A₀ σ υ (LvlR.dec (sndᵉ Γ) (τ ⊙ᵉ σ) (fst sq)) (fst (snd sq)))
                 (ix {N2} {suc m} {λ u → sndᵉ (RτD₂ Γ A) (σ ⊙ᵉ u) (res N1 (Rτ₁ Γ₀) σ u (LvlR.dec (sndᵉ Γ) (τ ⊙ᵉ σ) (fst sq)))
                                                 (LvlR.lab (sndᵉ (Rτ₂ Γ)) σ (fst sq) u)
                                                 (dres N1 (Rτ₁ Γ₀) (RτD₁ Γ₀ A₀) σ u (LvlR.dec (sndᵉ Γ) (τ ⊙ᵉ σ) (fst sq)) (fst (snd sq)))}
                     (snd (snd sq)) υ)
                 _
                 (ix-tab {N2} {suc m}
                         {λ u → sndᵉ A ((τ ⊙ᵉ σ) ⊙ᵉ u) (res N1 Γ₀ (τ ⊙ᵉ σ) u (LvlR.dec (sndᵉ Γ) (τ ⊙ᵉ σ) (fst sq)))
                                       (LvlR.lab (sndᵉ Γ) (τ ⊙ᵉ σ) (fst sq) u)
                                       (dres N1 Γ₀ A₀ (τ ⊙ᵉ σ) u (LvlR.dec (sndᵉ Γ) (τ ⊙ᵉ σ) (fst sq))
                                             (D1.ρD₁ Γ₀ A₀ σ (LvlR.dec (sndᵉ Γ) (τ ⊙ᵉ σ) (fst sq)) (fst (snd sq))))}
                         (λ u → D2.hY Γ A (⊙ᵉ-assoc τ σ u) (LvlR.lab (sndᵉ Γ) (τ ⊙ᵉ σ) (fst sq) u) _
                                  (D1.ρD₁-nat Γ₀ A₀ σ u (LvlR.dec (sndᵉ Γ) (τ ⊙ᵉ σ) (fst sq)) (fst (snd sq)))
                                  (ix {N2} {suc m} {λ u' → sndᵉ (RτD₂ Γ A) (σ ⊙ᵉ u') (res N1 (Rτ₁ Γ₀) σ u' (LvlR.dec (sndᵉ Γ) (τ ⊙ᵉ σ) (fst sq)))
                                                            (LvlR.lab (sndᵉ (Rτ₂ Γ)) σ (fst sq) u')
                                                            (dres N1 (Rτ₁ Γ₀) (RτD₁ Γ₀ A₀) σ u' (LvlR.dec (sndᵉ Γ) (τ ⊙ᵉ σ) (fst sq)) (fst (snd sq)))}
                                      (snd (snd sq)) u))
                         υ)
                 p }

  ----------------------------------------------------------------------
  -- K = 3.

  module I3 (Γ : CTw N3 d) (A : DTw N3 Γ) where
    private
      Γ₀ = fstᵉ Γ
      A₀ = fstᵉ A

    hML : {i j : Thᵉ N3 (suc d)} (a : i ≡ᵉ j) {y : CS N2 Γ₀ i} (l : LvlR.CL (sndᵉ Γ) i y)
          {q₂ : DSk N2 Γ₀ A₀ i y} (q₁ : DSk N2 Γ₀ A₀ j (trᵉ (λ i → CS N2 Γ₀ i) a y))
          (P : trF {S = λ i → CS N2 Γ₀ i} (λ i c → DSk N2 Γ₀ A₀ i c) a reflᶠ q₂ ≡ᶠ q₁)
          (z : sndᵉ A j (trᵉ (λ i → CS N2 Γ₀ i) a y) (Ls.hLB (sndᵉ Γ) a l) q₁) (z' : sndᵉ A i y l q₂)
        → z' ≡ᶠ D3.hY Γ A a l q₁ P z
        → (p : _≡ᶠ_ {A = Σ (CS N2 Γ₀ j) (DSk N2 Γ₀ A₀ j)} (trᵉ (λ i → CS N2 Γ₀ i) a y , q₁)
                    (trᵉ (λ i → Σ (CS N2 Γ₀ i) (DSk N2 Γ₀ A₀ i)) a (y , q₂)))
        → trF {S = λ i → Σ (CS N2 Γ₀ i) (DSk N2 Γ₀ A₀ i)} (λ i' c → CLΣ N2 Γ A i' c) {j} reflᵉ p (Ls.hLB (sndᵉ Γ) a l , z)
          ≡ᶠ Ls.hLB (SigL N2 Γ A) a (l , z')
    hML reflᵉ l q₁ reflᶠ z .z reflᶠ reflᶠ = reflᶠ

    ι▷₃ : CMap N3 (ext N3 (Rτ₃ Γ) (RτD₃ Γ A)) (Rτ₃ (ext N3 Γ A))
    ι▷₃ = I2.ι▷₂ Γ₀ A₀ ,ᵉ record
      { mS     = λ σ sq → fst sq , D3.ρD₃ Γ A σ (fst sq) (snd sq)
      ; mS-res = λ σ υ sq → symᶠ (pairE {A = λ i → CS N3 Γ i} {B = λ i c → DSk N3 Γ A i c} (⊙ᵉ-assoc τ σ υ) reflᶠ
                                        (N3.ρD₃-nat Γ A σ υ (fst sq) (snd sq)))
      ; mS-dec = λ σ sq → reflᶠ
      ; mL     = λ σ s x → x
      ; mL-lab = λ {m} σ sq υ p →
          trFR (λ i → τ ⊙ᵉ i) {S = λ i → Σ (CS N2 Γ₀ i) (DSk N2 Γ₀ A₀ i)} (λ i c → CLΣ N2 Γ A i c) p _
          ∙ᶠ hML (⊙ᵉ-assoc τ σ υ) (LvlR.lab (sndᵉ Γ) (τ ⊙ᵉ σ) (fst sq) υ) _
                 (N2.ρD₂-nat Γ₀ A₀ σ υ (LvlR.dec (sndᵉ Γ) (τ ⊙ᵉ σ) (fst sq)) (fst (snd sq)))
                 (ix {N3} {suc m} {λ u → sndᵉ (RτD₃ Γ A) (σ ⊙ᵉ u) (res N2 (Rτ₂ Γ₀) σ u (LvlR.dec (sndᵉ Γ) (τ ⊙ᵉ σ) (fst sq)))
                                                 (LvlR.lab (sndᵉ (Rτ₃ Γ)) σ (fst sq) u)
                                                 (dres N2 (Rτ₂ Γ₀) (RτD₂ Γ₀ A₀) σ u (LvlR.dec (sndᵉ Γ) (τ ⊙ᵉ σ) (fst sq)) (fst (snd sq)))}
                     (snd (snd sq)) υ)
                 _
                 (ix-tab {N3} {suc m}
                         {λ u → sndᵉ A ((τ ⊙ᵉ σ) ⊙ᵉ u) (res N2 Γ₀ (τ ⊙ᵉ σ) u (LvlR.dec (sndᵉ Γ) (τ ⊙ᵉ σ) (fst sq)))
                                       (LvlR.lab (sndᵉ Γ) (τ ⊙ᵉ σ) (fst sq) u)
                                       (dres N2 Γ₀ A₀ (τ ⊙ᵉ σ) u (LvlR.dec (sndᵉ Γ) (τ ⊙ᵉ σ) (fst sq))
                                             (D2.ρD₂ Γ₀ A₀ σ (LvlR.dec (sndᵉ Γ) (τ ⊙ᵉ σ) (fst sq)) (fst (snd sq))))}
                         (λ u → D3.hY Γ A (⊙ᵉ-assoc τ σ u) (LvlR.lab (sndᵉ Γ) (τ ⊙ᵉ σ) (fst sq) u) _
                                  (N2.ρD₂-nat Γ₀ A₀ σ u (LvlR.dec (sndᵉ Γ) (τ ⊙ᵉ σ) (fst sq)) (fst (snd sq)))
                                  (ix {N3} {suc m} {λ u' → sndᵉ (RτD₃ Γ A) (σ ⊙ᵉ u') (res N2 (Rτ₂ Γ₀) σ u' (LvlR.dec (sndᵉ Γ) (τ ⊙ᵉ σ) (fst sq)))
                                                            (LvlR.lab (sndᵉ (Rτ₃ Γ)) σ (fst sq) u')
                                                            (dres N2 (Rτ₂ Γ₀) (RτD₂ Γ₀ A₀) σ u' (LvlR.dec (sndᵉ Γ) (τ ⊙ᵉ σ) (fst sq)) (fst (snd sq)))}
                                      (snd (snd sq)) u))
                         υ)
                 p }

  ι▷ : (Γ : CTw N3 d) (A : DTw N3 Γ) → CMap N3 (ext N3 (Rτ₃ Γ) (RτD₃ Γ A)) (Rτ₃ (ext N3 Γ A))
  ι▷ Γ A = I3.ι▷₃ Γ A
