{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- For the type of arrows between two objects, the type over the face is the
-- restricted type, if the objects and the arrow type are.
--
--   ×mpr           (f ×m g) ∘ ⟨a , b⟩ ≈s ⟨f ∘ a , g ∘ b⟩, uniformly in
--                  the level (as Conversions.Step33.pr∘: skeleta on the
--                  nose, labels by one c-same against ∘Lc);
--   HomG.hσ        the pairing square of the hom contexts: for objects
--                  a′, a and b′, b related through CX.χ𝕆
--                  (ha : χ𝕆 ∘ a′ ≈s Rτm a ∘ ι, hb likewise),
--                    CX.χ ∘ ⟨a′ , b′⟩ ≈s Rτm ⟨a , b⟩ ∘ ι
--                  (χ = ι× ∘ (χ𝕆 ×m χ𝕆) by a levelwise reflᶠ record,
--                  then ×mpr, prC, pr∘ and FaceRestriction.Step04.rpr₃);
--   HomG.thomG     hom′ a′ b′ ≈ (RτD (hom a b)) [ι], i.e.
--                    H′ [⟨a′ , b′⟩] ≈ (RτD (H [⟨a , b⟩])) [ι]
--                  (Model.ClausesObjects.homM), as FaceRestriction.Step46's
--                  reindexing clause t[]G at the pairing square, from the
--                  hom hypothesis eH : (RτD H) [CX.χ] ≈ H′
--                  (FaceRestriction.Step14's rH-Md form).
------------------------------------------------------------------------

module Cayley.Comparison.Model.FaceRestriction.Step63 where

open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; reflᵉ ; reflᶠ ; Thᵉ)
open import Cayley.Comparison.Model.OuterSigma using (_,ᵉ_ ; fstᵉ ; sndᵉ)
open import Cayley.Comparison.Model.Contexts using (CTw ; CS ; DTw ; module LvlR)
open import Cayley.Comparison.Model.Terms using (ε ; ext)
open import Cayley.Comparison.Model.Reindexing using (CoeOf ; cmk ; c-∘ ; c-same ; c-trF ; CMap ; cmS ; rx)
open import Cayley.Comparison.Model.SectionMaps using (prod ; prL ; pr ; prML)
open import Cayley.Comparison.Model.MapComposition using (cm∘ ; ∘Lc)
open import Cayley.Comparison.Model.Conversions.Base using (Cv ; cv-sym)
open import Cayley.Comparison.Model.Conversions.Relations using (Seq)
open import Cayley.Comparison.Model.Conversions.Step33 using (pr∘ ; prC)
open import Cayley.Comparison.Model.FaceRestriction.Restriction using (module Restr)
open import Cayley.Comparison.Model.FaceRestriction.Step03 using (N3)
open import Cayley.Comparison.Model.FaceRestriction.Step04 using (module RP)
open import Cayley.Comparison.Model.FaceRestriction.Step12 using (×m ; ×ML ; module CX)
open import Cayley.Comparison.Model.FaceRestriction.Step46 using (module TyG)
open import Cayley.Comparison.Model.FaceRestriction.Step47 using (tr ; sy ; aR ; aL ; wL ; wR)

------------------------------------------------------------------------
-- (f ×m g) ∘ ⟨a , b⟩ ≈s ⟨f ∘ a , g ∘ b⟩.

×prLc : (k : ℕᵉ) {d : ℕᵉ} {Ξ Δ₁ Δ₂ Γ₁ Γ₂ : CTw (suc k) d} (f : CMap (suc k) Δ₁ Γ₁) (g : CMap (suc k) Δ₂ Γ₂)
        (a : CMap (suc k) Ξ Δ₁) (b : CMap (suc k) Ξ Δ₂)
        (σ : Thᵉ (suc k) (suc d)) (s : CS k (fstᵉ Ξ) σ) (x : LvlR.CL (sndᵉ Ξ) σ s)
      → CoeOf (prML k (cm∘ (suc k) f a) (cm∘ (suc k) g b) σ s x)
              (×ML k f g σ (cmS k (pr k (fstᵉ a) (fstᵉ b)) σ s) (prML k a b σ s x))
×prLc zero    f g a b σ s x = cmk reflᶠ reflᶠ
×prLc (suc k) f g a b σ s x = cmk reflᶠ reflᶠ

×mpr : (k : ℕᵉ) {d : ℕᵉ} {Ξ Δ₁ Δ₂ Γ₁ Γ₂ : CTw k d} (f : CMap k Δ₁ Γ₁) (g : CMap k Δ₂ Γ₂)
       (a : CMap k Ξ Δ₁) (b : CMap k Ξ Δ₂)
     → Seq k (cm∘ k (×m k f g) (pr k a b)) (pr k (cm∘ k f a) (cm∘ k g b))
×mpr zero    f g a b = record {}
×mpr (suc k) {Γ₁ = Γ₁} {Γ₂} f g a b = ×mpr k (fstᵉ f) (fstᵉ g) (fstᵉ a) (fstᵉ b) ,ᵉ record
  { mSp = λ σ s → reflᶠ
  ; mLp = λ σ s x → c-same
      (c-∘ (c-trF {S = λ i → CS k (prod k (fstᵉ Γ₁) (fstᵉ Γ₂)) i} (λ i c → LvlR.CL (prL k Γ₁ Γ₂) i c) reflᵉ _ _)
           (∘Lc k (×m (suc k) f g) (pr (suc k) a b) σ s x))
      (×prLc k f g a b σ s x) }

------------------------------------------------------------------------
-- The hom clause.

module HomG {d d' : ℕᵉ} (τ : Thᵉ (suc d') (suc d)) (O₁ : DTw N3 (ε N3 {d})) (O₂ : DTw N3 (ε N3 {d'}))
            (eO : Cv N3 (ε N3 {d'}) O₂ (rx N3 (RP.ιε₃ τ) (Restr.RτD₃ τ (ε N3) O₁)))
            (H₁ : DTw N3 (prod N3 (ext N3 (ε N3) O₁) (ext N3 (ε N3) O₁)))
            (H₂ : DTw N3 (prod N3 (ext N3 (ε N3) O₂) (ext N3 (ε N3) O₂)))
            (eH : Cv N3 (prod N3 (ext N3 (ε N3) O₂) (ext N3 (ε N3) O₂))
                     (rx N3 (CX.χ τ O₁ O₂ eO) (Restr.RτD₃ τ (prod N3 (ext N3 (ε N3) O₁) (ext N3 (ε N3) O₁)) H₁)) H₂) where
  open Restr τ using (Rτ₃ ; Rτm₃ ; RτD₃)
  open RP τ using (ι×₃ ; rpr₃)
  open TyG τ using (t[]G)

  -- CX.χ unfolded (a levelwise reflᶠ record).
  χS : Seq N3 (CX.χ τ O₁ O₂ eO)
              (cm∘ N3 (ι×₃ (ext N3 (ε N3) O₁) (ext N3 (ε N3) O₁))
                      (×m N3 {Δ₁ = ext N3 (ε N3) O₂} {ext N3 (ε N3) O₂} {Rτ₃ (ext N3 (ε N3) O₁)} {Rτ₃ (ext N3 (ε N3) O₁)}
                          (CX.χ𝕆 τ O₁ O₂ eO) (CX.χ𝕆 τ O₁ O₂ eO)))
  χS = ((record {} ,ᵉ record { mSp = λ σ s → reflᶠ ; mLp = λ σ s x → reflᶠ })
                   ,ᵉ record { mSp = λ σ s → reflᶠ ; mLp = λ σ s x → reflᶠ })
                   ,ᵉ record { mSp = λ σ s → reflᶠ ; mLp = λ σ s x → reflᶠ }

  module _ {Γ' : CTw N3 d'} {Γ : CTw N3 d} (ι : CMap N3 Γ' (Rτ₃ Γ))
           {a' : CMap N3 Γ' (ext N3 (ε N3) O₂)} {a : CMap N3 Γ (ext N3 (ε N3) O₁)}
           (ha : Seq N3 (cm∘ N3 (CX.χ𝕆 τ O₁ O₂ eO) a') (cm∘ N3 (Rτm₃ a) ι))
           {b' : CMap N3 Γ' (ext N3 (ε N3) O₂)} {b : CMap N3 Γ (ext N3 (ε N3) O₁)}
           (hb : Seq N3 (cm∘ N3 (CX.χ𝕆 τ O₁ O₂ eO) b') (cm∘ N3 (Rτm₃ b) ι)) where

    -- Each link stated with every endpoint (FaceRestriction.Step47's combinators).
    h1 : Seq N3 (cm∘ N3 (CX.χ τ O₁ O₂ eO) (pr N3 a' b'))
                (cm∘ N3 (cm∘ N3 (ι×₃ (ext N3 (ε N3) O₁) (ext N3 (ε N3) O₁))
                                (×m N3 {Δ₁ = ext N3 (ε N3) O₂} {ext N3 (ε N3) O₂} {Rτ₃ (ext N3 (ε N3) O₁)} {Rτ₃ (ext N3 (ε N3) O₁)}
                                    (CX.χ𝕆 τ O₁ O₂ eO) (CX.χ𝕆 τ O₁ O₂ eO)))
                        (pr N3 a' b'))
    h1 = wL N3 (CX.χ τ O₁ O₂ eO)
               (cm∘ N3 (ι×₃ (ext N3 (ε N3) O₁) (ext N3 (ε N3) O₁))
                       (×m N3 {Δ₁ = ext N3 (ε N3) O₂} {ext N3 (ε N3) O₂} {Rτ₃ (ext N3 (ε N3) O₁)} {Rτ₃ (ext N3 (ε N3) O₁)}
                           (CX.χ𝕆 τ O₁ O₂ eO) (CX.χ𝕆 τ O₁ O₂ eO)))
               (pr N3 a' b') χS

    h2 : Seq N3 (cm∘ N3 (cm∘ N3 (ι×₃ (ext N3 (ε N3) O₁) (ext N3 (ε N3) O₁))
                                (×m N3 {Δ₁ = ext N3 (ε N3) O₂} {ext N3 (ε N3) O₂} {Rτ₃ (ext N3 (ε N3) O₁)} {Rτ₃ (ext N3 (ε N3) O₁)}
                                    (CX.χ𝕆 τ O₁ O₂ eO) (CX.χ𝕆 τ O₁ O₂ eO)))
                        (pr N3 a' b'))
                (cm∘ N3 (ι×₃ (ext N3 (ε N3) O₁) (ext N3 (ε N3) O₁))
                        (cm∘ N3 (×m N3 {Δ₁ = ext N3 (ε N3) O₂} {ext N3 (ε N3) O₂} {Rτ₃ (ext N3 (ε N3) O₁)} {Rτ₃ (ext N3 (ε N3) O₁)}
                                    (CX.χ𝕆 τ O₁ O₂ eO) (CX.χ𝕆 τ O₁ O₂ eO))
                                (pr N3 a' b')))
    h2 = aR N3 (ι×₃ (ext N3 (ε N3) O₁) (ext N3 (ε N3) O₁))
               (×m N3 {Δ₁ = ext N3 (ε N3) O₂} {ext N3 (ε N3) O₂} {Rτ₃ (ext N3 (ε N3) O₁)} {Rτ₃ (ext N3 (ε N3) O₁)}
                   (CX.χ𝕆 τ O₁ O₂ eO) (CX.χ𝕆 τ O₁ O₂ eO))
               (pr N3 a' b')

    h3' : Seq N3 (cm∘ N3 (×m N3 {Δ₁ = ext N3 (ε N3) O₂} {ext N3 (ε N3) O₂} {Rτ₃ (ext N3 (ε N3) O₁)} {Rτ₃ (ext N3 (ε N3) O₁)}
                             (CX.χ𝕆 τ O₁ O₂ eO) (CX.χ𝕆 τ O₁ O₂ eO))
                         (pr N3 a' b'))
                 (pr N3 (cm∘ N3 (CX.χ𝕆 τ O₁ O₂ eO) a') (cm∘ N3 (CX.χ𝕆 τ O₁ O₂ eO) b'))
    h3' = ×mpr N3 (CX.χ𝕆 τ O₁ O₂ eO) (CX.χ𝕆 τ O₁ O₂ eO) a' b'

    h4' : Seq N3 (pr N3 (cm∘ N3 (CX.χ𝕆 τ O₁ O₂ eO) a') (cm∘ N3 (CX.χ𝕆 τ O₁ O₂ eO) b'))
                 (pr N3 (cm∘ N3 (Rτm₃ a) ι) (cm∘ N3 (Rτm₃ b) ι))
    h4' = prC N3 {Ξ = Γ'} {Rτ₃ (ext N3 (ε N3) O₁)} {Rτ₃ (ext N3 (ε N3) O₁)}
              {cm∘ N3 (CX.χ𝕆 τ O₁ O₂ eO) a'} {cm∘ N3 (Rτm₃ a) ι} {cm∘ N3 (CX.χ𝕆 τ O₁ O₂ eO) b'} {cm∘ N3 (Rτm₃ b) ι} ha hb

    h5' : Seq N3 (pr N3 (cm∘ N3 (Rτm₃ a) ι) (cm∘ N3 (Rτm₃ b) ι)) (cm∘ N3 (pr N3 (Rτm₃ a) (Rτm₃ b)) ι)
    h5' = sy N3 (cm∘ N3 (pr N3 (Rτm₃ a) (Rτm₃ b)) ι) (pr N3 (cm∘ N3 (Rτm₃ a) ι) (cm∘ N3 (Rτm₃ b) ι))
             (pr∘ N3 (Rτm₃ a) (Rτm₃ b) ι)

    h345' : Seq N3 (cm∘ N3 (×m N3 {Δ₁ = ext N3 (ε N3) O₂} {ext N3 (ε N3) O₂} {Rτ₃ (ext N3 (ε N3) O₁)} {Rτ₃ (ext N3 (ε N3) O₁)}
                               (CX.χ𝕆 τ O₁ O₂ eO) (CX.χ𝕆 τ O₁ O₂ eO))
                           (pr N3 a' b'))
                   (cm∘ N3 (pr N3 (Rτm₃ a) (Rτm₃ b)) ι)
    h345' = tr N3 (cm∘ N3 (×m N3 {Δ₁ = ext N3 (ε N3) O₂} {ext N3 (ε N3) O₂} {Rτ₃ (ext N3 (ε N3) O₁)} {Rτ₃ (ext N3 (ε N3) O₁)}
                              (CX.χ𝕆 τ O₁ O₂ eO) (CX.χ𝕆 τ O₁ O₂ eO))
                          (pr N3 a' b'))
                  (pr N3 (cm∘ N3 (CX.χ𝕆 τ O₁ O₂ eO) a') (cm∘ N3 (CX.χ𝕆 τ O₁ O₂ eO) b'))
                  (cm∘ N3 (pr N3 (Rτm₃ a) (Rτm₃ b)) ι) h3'
              (tr N3 (pr N3 (cm∘ N3 (CX.χ𝕆 τ O₁ O₂ eO) a') (cm∘ N3 (CX.χ𝕆 τ O₁ O₂ eO) b'))
                     (pr N3 (cm∘ N3 (Rτm₃ a) ι) (cm∘ N3 (Rτm₃ b) ι))
                     (cm∘ N3 (pr N3 (Rτm₃ a) (Rτm₃ b)) ι) h4' h5')

    h3 : Seq N3 (cm∘ N3 (ι×₃ (ext N3 (ε N3) O₁) (ext N3 (ε N3) O₁))
                        (cm∘ N3 (×m N3 {Δ₁ = ext N3 (ε N3) O₂} {ext N3 (ε N3) O₂} {Rτ₃ (ext N3 (ε N3) O₁)} {Rτ₃ (ext N3 (ε N3) O₁)}
                                    (CX.χ𝕆 τ O₁ O₂ eO) (CX.χ𝕆 τ O₁ O₂ eO))
                                (pr N3 a' b')))
                (cm∘ N3 (ι×₃ (ext N3 (ε N3) O₁) (ext N3 (ε N3) O₁)) (cm∘ N3 (pr N3 (Rτm₃ a) (Rτm₃ b)) ι))
    h3 = wR N3 (ι×₃ (ext N3 (ε N3) O₁) (ext N3 (ε N3) O₁))
               (cm∘ N3 (×m N3 {Δ₁ = ext N3 (ε N3) O₂} {ext N3 (ε N3) O₂} {Rτ₃ (ext N3 (ε N3) O₁)} {Rτ₃ (ext N3 (ε N3) O₁)}
                           (CX.χ𝕆 τ O₁ O₂ eO) (CX.χ𝕆 τ O₁ O₂ eO))
                       (pr N3 a' b'))
               (cm∘ N3 (pr N3 (Rτm₃ a) (Rτm₃ b)) ι) h345'

    h4 : Seq N3 (cm∘ N3 (ι×₃ (ext N3 (ε N3) O₁) (ext N3 (ε N3) O₁)) (cm∘ N3 (pr N3 (Rτm₃ a) (Rτm₃ b)) ι))
                (cm∘ N3 (cm∘ N3 (ι×₃ (ext N3 (ε N3) O₁) (ext N3 (ε N3) O₁)) (pr N3 (Rτm₃ a) (Rτm₃ b))) ι)
    h4 = aL N3 (ι×₃ (ext N3 (ε N3) O₁) (ext N3 (ε N3) O₁)) (pr N3 (Rτm₃ a) (Rτm₃ b)) ι

    h5 : Seq N3 (cm∘ N3 (cm∘ N3 (ι×₃ (ext N3 (ε N3) O₁) (ext N3 (ε N3) O₁)) (pr N3 (Rτm₃ a) (Rτm₃ b))) ι)
                (cm∘ N3 (Rτm₃ (pr N3 a b)) ι)
    h5 = wL N3 (cm∘ N3 (ι×₃ (ext N3 (ε N3) O₁) (ext N3 (ε N3) O₁)) (pr N3 (Rτm₃ a) (Rτm₃ b))) (Rτm₃ (pr N3 a b)) ι
            (rpr₃ {Γ} {ext N3 (ε N3) O₁} {ext N3 (ε N3) O₁} a b)

    h45 : Seq N3 (cm∘ N3 (ι×₃ (ext N3 (ε N3) O₁) (ext N3 (ε N3) O₁)) (cm∘ N3 (pr N3 (Rτm₃ a) (Rτm₃ b)) ι))
                 (cm∘ N3 (Rτm₃ (pr N3 a b)) ι)
    h45 = tr N3 (cm∘ N3 (ι×₃ (ext N3 (ε N3) O₁) (ext N3 (ε N3) O₁)) (cm∘ N3 (pr N3 (Rτm₃ a) (Rτm₃ b)) ι))
                (cm∘ N3 (cm∘ N3 (ι×₃ (ext N3 (ε N3) O₁) (ext N3 (ε N3) O₁)) (pr N3 (Rτm₃ a) (Rτm₃ b))) ι)
                (cm∘ N3 (Rτm₃ (pr N3 a b)) ι) h4 h5

    h345 : Seq N3 (cm∘ N3 (ι×₃ (ext N3 (ε N3) O₁) (ext N3 (ε N3) O₁))
                          (cm∘ N3 (×m N3 {Δ₁ = ext N3 (ε N3) O₂} {ext N3 (ε N3) O₂} {Rτ₃ (ext N3 (ε N3) O₁)} {Rτ₃ (ext N3 (ε N3) O₁)}
                                      (CX.χ𝕆 τ O₁ O₂ eO) (CX.χ𝕆 τ O₁ O₂ eO))
                                  (pr N3 a' b')))
                  (cm∘ N3 (Rτm₃ (pr N3 a b)) ι)
    h345 = tr N3 (cm∘ N3 (ι×₃ (ext N3 (ε N3) O₁) (ext N3 (ε N3) O₁))
                         (cm∘ N3 (×m N3 {Δ₁ = ext N3 (ε N3) O₂} {ext N3 (ε N3) O₂} {Rτ₃ (ext N3 (ε N3) O₁)} {Rτ₃ (ext N3 (ε N3) O₁)}
                                     (CX.χ𝕆 τ O₁ O₂ eO) (CX.χ𝕆 τ O₁ O₂ eO))
                                 (pr N3 a' b')))
                 (cm∘ N3 (ι×₃ (ext N3 (ε N3) O₁) (ext N3 (ε N3) O₁)) (cm∘ N3 (pr N3 (Rτm₃ a) (Rτm₃ b)) ι))
                 (cm∘ N3 (Rτm₃ (pr N3 a b)) ι) h3 h45

    h2345 : Seq N3 (cm∘ N3 (cm∘ N3 (ι×₃ (ext N3 (ε N3) O₁) (ext N3 (ε N3) O₁))
                                   (×m N3 {Δ₁ = ext N3 (ε N3) O₂} {ext N3 (ε N3) O₂} {Rτ₃ (ext N3 (ε N3) O₁)} {Rτ₃ (ext N3 (ε N3) O₁)}
                                       (CX.χ𝕆 τ O₁ O₂ eO) (CX.χ𝕆 τ O₁ O₂ eO)))
                           (pr N3 a' b'))
                   (cm∘ N3 (Rτm₃ (pr N3 a b)) ι)
    h2345 = tr N3 (cm∘ N3 (cm∘ N3 (ι×₃ (ext N3 (ε N3) O₁) (ext N3 (ε N3) O₁))
                                  (×m N3 {Δ₁ = ext N3 (ε N3) O₂} {ext N3 (ε N3) O₂} {Rτ₃ (ext N3 (ε N3) O₁)} {Rτ₃ (ext N3 (ε N3) O₁)}
                                      (CX.χ𝕆 τ O₁ O₂ eO) (CX.χ𝕆 τ O₁ O₂ eO)))
                          (pr N3 a' b'))
                  (cm∘ N3 (ι×₃ (ext N3 (ε N3) O₁) (ext N3 (ε N3) O₁))
                          (cm∘ N3 (×m N3 {Δ₁ = ext N3 (ε N3) O₂} {ext N3 (ε N3) O₂} {Rτ₃ (ext N3 (ε N3) O₁)} {Rτ₃ (ext N3 (ε N3) O₁)}
                                      (CX.χ𝕆 τ O₁ O₂ eO) (CX.χ𝕆 τ O₁ O₂ eO))
                                  (pr N3 a' b')))
                  (cm∘ N3 (Rτm₃ (pr N3 a b)) ι) h2 h345

    -- The pairing square.
    hσ : Seq N3 (cm∘ N3 (CX.χ τ O₁ O₂ eO) (pr N3 a' b')) (cm∘ N3 (Rτm₃ (pr N3 a b)) ι)
    hσ = tr N3 (cm∘ N3 (CX.χ τ O₁ O₂ eO) (pr N3 a' b'))
               (cm∘ N3 (cm∘ N3 (ι×₃ (ext N3 (ε N3) O₁) (ext N3 (ε N3) O₁))
                               (×m N3 {Δ₁ = ext N3 (ε N3) O₂} {ext N3 (ε N3) O₂} {Rτ₃ (ext N3 (ε N3) O₁)} {Rτ₃ (ext N3 (ε N3) O₁)}
                                   (CX.χ𝕆 τ O₁ O₂ eO) (CX.χ𝕆 τ O₁ O₂ eO)))
                       (pr N3 a' b'))
               (cm∘ N3 (Rτm₃ (pr N3 a b)) ι) h1 h2345

    -- The hom clause.
    thomG : Cv N3 Γ' (rx N3 (pr N3 a' b') H₂) (rx N3 ι (RτD₃ Γ (rx N3 (pr N3 a b) H₁)))
    thomG = t[]G {prod N3 (ext N3 (ε N3) O₂) (ext N3 (ε N3) O₂)} {Γ'} {prod N3 (ext N3 (ε N3) O₁) (ext N3 (ε N3) O₁)} {Γ}
                 (CX.χ τ O₁ O₂ eO) ι {H₂} {H₁}
                 (cv-sym N3 {Γ = prod N3 (ext N3 (ε N3) O₂) (ext N3 (ε N3) O₂)}
                         {rx N3 (CX.χ τ O₁ O₂ eO) (RτD₃ (prod N3 (ext N3 (ε N3) O₁) (ext N3 (ε N3) O₁)) H₁)} {H₂} eH)
                 {pr N3 a' b'} {pr N3 a b} hσ
