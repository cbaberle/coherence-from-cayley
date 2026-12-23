{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- Restriction to a face commutes with the extension of a substitution by an
-- object, for any object over the face that matches the restricted one.
--
-- Fix a face τ, an object tower O over ε, and a face object tower O′
-- with eO : O′ ≈ (RτD O)[ιε] (FaceRestriction.Step31's spelling).  For
-- f : Δ → Γ and an object a : Δ → ε ▷ O,
--
--   rpmoH f a a′ h : Rτm (f ,o a) ≈s ιo Γ ∘ (Rτm f ,o a′)
--
-- for any a′ : Rτ Δ → ε ▷ O′ with h : ιO ∘ a′ ≈s Rτm a
-- (FaceRestriction.Step26's ιO, the comparison for the object context),
-- where ιo is FaceRestriction.Step31's comparison for object extension.
-- Chain: FaceRestriction.Step29's rpm at A := O [!], then χm
-- (dcO Γ) ∘ ⟨Rτm f , tA′⟩ ≈s ⟨Rτm f , coe (RτS tA)⟩
-- (FaceRestriction.Step30.χmPm) along the tA clause
-- (FaceRestriction.Step26.rtAu at the name RPM.u, with ARelh from h), then
-- ∘assoc; ιo Γ is ι▷ ∘ χm (dcO Γ).  Where two spellings of one map meet
-- (RPM.RHS and its spelling here, B1; FaceRestriction.Step31's ιo and
-- ι▷ ∘ χm, ιoS) the Seq is a levelwise reflᶠ record: seq-refl at the two
-- spellings compares the records' proof fields (ιoS: 37 s, 8 GB against
-- 0.2 s).  The case a′ := ιO⁻¹ ∘ Rτm a is FaceRestriction.Step33.rpmo.
------------------------------------------------------------------------

module Cayley.Comparison.Model.FaceRestriction.Step32 where

open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; suc ; Thᵉ ; reflᵉ ; reflᶠ)
open import Cayley.Comparison.Model.OuterSigma using (_,ᵉ_)
open import Cayley.Comparison.Model.Contexts using (CTw ; DTw)
open import Cayley.Comparison.Model.Terms using (ε ; ext)
open import Cayley.Comparison.Model.Reindexing using (CMap ; rx ; !m)
open import Cayley.Comparison.Model.SectionMaps using (pm)
open import Cayley.Comparison.Model.MapComposition using (cm∘)
open import Cayley.Comparison.Model.ObjectPairing using (tA ; pmo)
open import Cayley.Comparison.Model.Conversions.Base using (Cv)
open import Cayley.Comparison.Model.Conversions.Relations using (Seq ; TeqH)
open import Cayley.Comparison.Model.Conversions.Step01 using (seq-refl ; seq-sym ; seq-trans ; ∘assoc)
open import Cayley.Comparison.Model.Conversions.Step02 using (rxCv)
open import Cayley.Comparison.Model.Conversions.Step03 using (∘C)
open import Cayley.Comparison.Model.Conversions.Step25 using (χm)
open import Cayley.Comparison.Model.FaceRestriction.Restriction using (module Restr)
open import Cayley.Comparison.Model.FaceRestriction.Step03 using (N3)
open import Cayley.Comparison.Model.FaceRestriction.Step11 using (module IX)
open import Cayley.Comparison.Model.FaceRestriction.Step21 using (module RX3)
open import Cayley.Comparison.Model.FaceRestriction.Step04 using (module RP)
open import Cayley.Comparison.Model.FaceRestriction.Step31 using (module VO)
open import Cayley.Comparison.Model.FaceRestriction.Step26 using (module RA ; module AC)
open import Cayley.Comparison.Model.FaceRestriction.Step29 using (module RPM)
open import Cayley.Comparison.Model.FaceRestriction.Step30 using (χmPm)

module RPO {d d' : ℕᵉ} (τ : Thᵉ (suc d') (suc d)) (O : DTw N3 (ε N3 {d})) (O' : DTw N3 (ε N3 {d'}))
           (eO : Cv N3 (ε N3 {d'}) O' (rx N3 (RP.ιε₃ τ) (Restr.RτD₃ τ (ε N3) O))) where
  open Restr τ
  open IX τ using (ι▷)
  open AC τ O O' eO using (ιO ; ARelh₁ ; ARelh₂ ; ARelh₃)

  module _ {Δ Γ : CTw N3 d} (f : CMap N3 Δ Γ) (a : CMap N3 Δ (ext N3 (ε N3) O))
           (a' : CMap N3 (Rτ₃ Δ) (ext N3 (ε N3 {d'}) O')) (h : Seq N3 (cm∘ N3 ιO a') (Rτm₃ a)) where

    -- The tA clause.
    rtAo : TeqH N3 {Γ = Rτ₃ Δ} {rx N3 (Rτm₃ f) (rx N3 (!m N3 (Rτ₃ Γ)) O')}
                {rx N3 (Rτm₃ f) (RτD₃ Γ (rx N3 (!m N3 Γ) O))}
                (rxCv N3 (Rτm₃ f) {rx N3 (!m N3 (Rτ₃ Γ)) O'} {RτD₃ Γ (rx N3 (!m N3 Γ) O)} (VO.dcO τ O O' eO Γ))
                (tA N3 O' (Rτm₃ f) a') (RPM.u τ f (rx N3 (!m N3 Γ) O) (tA N3 O f a))
    rtAo = RA.rtAu τ {Δ} {Γ} O f a O' a' {rx N3 (Rτm₃ f) (RτD₃ Γ (rx N3 (!m N3 Γ) O))}
                   (rxCv N3 (Rτm₃ f) {rx N3 (!m N3 (Rτ₃ Γ)) O'} {RτD₃ Γ (rx N3 (!m N3 Γ) O)} (VO.dcO τ O O' eO Γ))
                   (RX3.rrx₃ τ {Δ} {Γ} f (rx N3 (!m N3 Γ) O))
                   (RPM.u τ f (rx N3 (!m N3 Γ) O) (tA N3 O f a)) reflᵉ
                   (ARelh₁ a a' h) (ARelh₂ a a' h) (ARelh₃ a a' h)

    -- Restriction of the pairing (FaceRestriction.Step29), at A := O [!].
    T1 : Seq N3 (Rτm₃ (pmo N3 O f a)) (RPM.RHS τ f (rx N3 (!m N3 Γ) O) (tA N3 O f a))
    T1 = RPM.rpm τ f (rx N3 (!m N3 Γ) O) (tA N3 O f a)

    -- The same map, spelled here; levelwise reflᶠ (a seq-refl at the two
    -- spellings would compare the records' proof fields).
    B1 : Seq N3 (RPM.RHS τ f (rx N3 (!m N3 Γ) O) (tA N3 O f a))
                (cm∘ N3 {Θ = Rτ₃ Δ} {Δ = ext N3 (Rτ₃ Γ) (RτD₃ Γ (rx N3 (!m N3 Γ) O))} {Γ = Rτ₃ (ext N3 Γ (rx N3 (!m N3 Γ) O))}
                        (ι▷ Γ (rx N3 (!m N3 Γ) O))
                        (pm N3 {Δ = Rτ₃ Δ} {Γ = Rτ₃ Γ} (Rτm₃ f) (RτD₃ Γ (rx N3 (!m N3 Γ) O))
                            (RPM.u τ f (rx N3 (!m N3 Γ) O) (tA N3 O f a))))
    B1 = ((record {} ,ᵉ record { mSp = λ σ s → reflᶠ ; mLp = λ σ s x → reflᶠ })
                    ,ᵉ record { mSp = λ σ s → reflᶠ ; mLp = λ σ s x → reflᶠ })
                    ,ᵉ record { mSp = λ σ s → reflᶠ ; mLp = λ σ s x → reflᶠ }

    -- The conversion's map against the pairing (FaceRestriction.Step30),
    -- along the tA clause.
    T2 : Seq N3 (pm N3 {Δ = Rτ₃ Δ} {Γ = Rτ₃ Γ} (Rτm₃ f) (RτD₃ Γ (rx N3 (!m N3 Γ) O))
                    (RPM.u τ f (rx N3 (!m N3 Γ) O) (tA N3 O f a)))
                (cm∘ N3 {Θ = Rτ₃ Δ} {Δ = ext N3 (Rτ₃ Γ) (rx N3 (!m N3 (Rτ₃ Γ)) O')}
                        {Γ = ext N3 (Rτ₃ Γ) (RτD₃ Γ (rx N3 (!m N3 Γ) O))}
                        (χm N3 {Γ = Rτ₃ Γ} {rx N3 (!m N3 (Rτ₃ Γ)) O'} {RτD₃ Γ (rx N3 (!m N3 Γ) O)} (VO.dcO τ O O' eO Γ))
                        (pm N3 {Δ = Rτ₃ Δ} {Γ = Rτ₃ Γ} (Rτm₃ f) (rx N3 (!m N3 (Rτ₃ Γ)) O') (tA N3 O' (Rτm₃ f) a')))
    T2 = seq-sym N3 {Δ = Rτ₃ Δ} {ext N3 (Rτ₃ Γ) (RτD₃ Γ (rx N3 (!m N3 Γ) O))}
                 {cm∘ N3 {Θ = Rτ₃ Δ} {Δ = ext N3 (Rτ₃ Γ) (rx N3 (!m N3 (Rτ₃ Γ)) O')}
                         {Γ = ext N3 (Rτ₃ Γ) (RτD₃ Γ (rx N3 (!m N3 Γ) O))}
                         (χm N3 {Γ = Rτ₃ Γ} {rx N3 (!m N3 (Rτ₃ Γ)) O'} {RτD₃ Γ (rx N3 (!m N3 Γ) O)} (VO.dcO τ O O' eO Γ))
                         (pm N3 {Δ = Rτ₃ Δ} {Γ = Rτ₃ Γ} (Rτm₃ f) (rx N3 (!m N3 (Rτ₃ Γ)) O') (tA N3 O' (Rτm₃ f) a'))}
                 {pm N3 {Δ = Rτ₃ Δ} {Γ = Rτ₃ Γ} (Rτm₃ f) (RτD₃ Γ (rx N3 (!m N3 Γ) O))
                     (RPM.u τ f (rx N3 (!m N3 Γ) O) (tA N3 O f a))}
           (χmPm N3 {Δ = Rτ₃ Δ} {Rτ₃ Γ} (Rτm₃ f) {rx N3 (!m N3 (Rτ₃ Γ)) O'} {RτD₃ Γ (rx N3 (!m N3 Γ) O)}
                 (VO.dcO τ O O' eO Γ) {tA N3 O' (Rτm₃ f) a'} {RPM.u τ f (rx N3 (!m N3 Γ) O) (tA N3 O f a)} rtAo)

    T3 : Seq N3 (cm∘ N3 {Θ = Rτ₃ Δ} {Δ = (ext N3 (Rτ₃ Γ) (RτD₃ Γ (rx N3 (!m N3 Γ) O)))} {Γ = (Rτ₃ (ext N3 Γ (rx N3 (!m N3 Γ) O)))} (ι▷ Γ (rx N3 (!m N3 Γ) O)) (pm N3 {Δ = Rτ₃ Δ} {Γ = Rτ₃ Γ} (Rτm₃ f) (RτD₃ Γ (rx N3 (!m N3 Γ) O)) (RPM.u τ f (rx N3 (!m N3 Γ) O) (tA N3 O f a)))) (cm∘ N3 {Θ = Rτ₃ Δ} {Δ = (ext N3 (Rτ₃ Γ) (RτD₃ Γ (rx N3 (!m N3 Γ) O)))} {Γ = (Rτ₃ (ext N3 Γ (rx N3 (!m N3 Γ) O)))} (ι▷ Γ (rx N3 (!m N3 Γ) O)) (cm∘ N3 {Θ = Rτ₃ Δ} {Δ = (ext N3 (Rτ₃ Γ) (rx N3 (!m N3 (Rτ₃ Γ)) O'))} {Γ = (ext N3 (Rτ₃ Γ) (RτD₃ Γ (rx N3 (!m N3 Γ) O)))} (χm N3 {Γ = Rτ₃ Γ} {(rx N3 (!m N3 (Rτ₃ Γ)) O')} {(RτD₃ Γ (rx N3 (!m N3 Γ) O))} (VO.dcO τ O O' eO Γ)) (pm N3 {Δ = Rτ₃ Δ} {Γ = Rτ₃ Γ} (Rτm₃ f) (rx N3 (!m N3 (Rτ₃ Γ)) O') (tA N3 O' (Rτm₃ f) a'))))
    T3 = ∘C N3 {Θ = Rτ₃ Δ} {(ext N3 (Rτ₃ Γ) (RτD₃ Γ (rx N3 (!m N3 Γ) O)))} {(Rτ₃ (ext N3 Γ (rx N3 (!m N3 Γ) O)))} {(ι▷ Γ (rx N3 (!m N3 Γ) O))} {(ι▷ Γ (rx N3 (!m N3 Γ) O))} {(pm N3 {Δ = Rτ₃ Δ} {Γ = Rτ₃ Γ} (Rτm₃ f) (RτD₃ Γ (rx N3 (!m N3 Γ) O)) (RPM.u τ f (rx N3 (!m N3 Γ) O) (tA N3 O f a)))} {(cm∘ N3 {Θ = Rτ₃ Δ} {Δ = (ext N3 (Rτ₃ Γ) (rx N3 (!m N3 (Rτ₃ Γ)) O'))} {Γ = (ext N3 (Rτ₃ Γ) (RτD₃ Γ (rx N3 (!m N3 Γ) O)))} (χm N3 {Γ = Rτ₃ Γ} {(rx N3 (!m N3 (Rτ₃ Γ)) O')} {(RτD₃ Γ (rx N3 (!m N3 Γ) O))} (VO.dcO τ O O' eO Γ)) (pm N3 {Δ = Rτ₃ Δ} {Γ = Rτ₃ Γ} (Rτm₃ f) (rx N3 (!m N3 (Rτ₃ Γ)) O') (tA N3 O' (Rτm₃ f) a')))} (seq-refl N3 {Δ = (ext N3 (Rτ₃ Γ) (RτD₃ Γ (rx N3 (!m N3 Γ) O)))} {(Rτ₃ (ext N3 Γ (rx N3 (!m N3 Γ) O)))} (ι▷ Γ (rx N3 (!m N3 Γ) O))) T2

    T4 : Seq N3 (cm∘ N3 {Θ = Rτ₃ Δ} {Δ = (ext N3 (Rτ₃ Γ) (RτD₃ Γ (rx N3 (!m N3 Γ) O)))} {Γ = (Rτ₃ (ext N3 Γ (rx N3 (!m N3 Γ) O)))} (ι▷ Γ (rx N3 (!m N3 Γ) O)) (cm∘ N3 {Θ = Rτ₃ Δ} {Δ = (ext N3 (Rτ₃ Γ) (rx N3 (!m N3 (Rτ₃ Γ)) O'))} {Γ = (ext N3 (Rτ₃ Γ) (RτD₃ Γ (rx N3 (!m N3 Γ) O)))} (χm N3 {Γ = Rτ₃ Γ} {(rx N3 (!m N3 (Rτ₃ Γ)) O')} {(RτD₃ Γ (rx N3 (!m N3 Γ) O))} (VO.dcO τ O O' eO Γ)) (pm N3 {Δ = Rτ₃ Δ} {Γ = Rτ₃ Γ} (Rτm₃ f) (rx N3 (!m N3 (Rτ₃ Γ)) O') (tA N3 O' (Rτm₃ f) a')))) (cm∘ N3 {Θ = Rτ₃ Δ} {Δ = (ext N3 (Rτ₃ Γ) (rx N3 (!m N3 (Rτ₃ Γ)) O'))} {Γ = (Rτ₃ (ext N3 Γ (rx N3 (!m N3 Γ) O)))} (cm∘ N3 {Θ = (ext N3 (Rτ₃ Γ) (rx N3 (!m N3 (Rτ₃ Γ)) O'))} {Δ = (ext N3 (Rτ₃ Γ) (RτD₃ Γ (rx N3 (!m N3 Γ) O)))} {Γ = (Rτ₃ (ext N3 Γ (rx N3 (!m N3 Γ) O)))} (ι▷ Γ (rx N3 (!m N3 Γ) O)) (χm N3 {Γ = Rτ₃ Γ} {(rx N3 (!m N3 (Rτ₃ Γ)) O')} {(RτD₃ Γ (rx N3 (!m N3 Γ) O))} (VO.dcO τ O O' eO Γ))) (pm N3 {Δ = Rτ₃ Δ} {Γ = Rτ₃ Γ} (Rτm₃ f) (rx N3 (!m N3 (Rτ₃ Γ)) O') (tA N3 O' (Rτm₃ f) a')))
    T4 = seq-sym N3 {Δ = Rτ₃ Δ} {(Rτ₃ (ext N3 Γ (rx N3 (!m N3 Γ) O)))} {(cm∘ N3 {Θ = Rτ₃ Δ} {Δ = (ext N3 (Rτ₃ Γ) (rx N3 (!m N3 (Rτ₃ Γ)) O'))} {Γ = (Rτ₃ (ext N3 Γ (rx N3 (!m N3 Γ) O)))} (cm∘ N3 {Θ = (ext N3 (Rτ₃ Γ) (rx N3 (!m N3 (Rτ₃ Γ)) O'))} {Δ = (ext N3 (Rτ₃ Γ) (RτD₃ Γ (rx N3 (!m N3 Γ) O)))} {Γ = (Rτ₃ (ext N3 Γ (rx N3 (!m N3 Γ) O)))} (ι▷ Γ (rx N3 (!m N3 Γ) O)) (χm N3 {Γ = Rτ₃ Γ} {(rx N3 (!m N3 (Rτ₃ Γ)) O')} {(RτD₃ Γ (rx N3 (!m N3 Γ) O))} (VO.dcO τ O O' eO Γ))) (pm N3 {Δ = Rτ₃ Δ} {Γ = Rτ₃ Γ} (Rτm₃ f) (rx N3 (!m N3 (Rτ₃ Γ)) O') (tA N3 O' (Rτm₃ f) a')))} {(cm∘ N3 {Θ = Rτ₃ Δ} {Δ = (ext N3 (Rτ₃ Γ) (RτD₃ Γ (rx N3 (!m N3 Γ) O)))} {Γ = (Rτ₃ (ext N3 Γ (rx N3 (!m N3 Γ) O)))} (ι▷ Γ (rx N3 (!m N3 Γ) O)) (cm∘ N3 {Θ = Rτ₃ Δ} {Δ = (ext N3 (Rτ₃ Γ) (rx N3 (!m N3 (Rτ₃ Γ)) O'))} {Γ = (ext N3 (Rτ₃ Γ) (RτD₃ Γ (rx N3 (!m N3 Γ) O)))} (χm N3 {Γ = Rτ₃ Γ} {(rx N3 (!m N3 (Rτ₃ Γ)) O')} {(RτD₃ Γ (rx N3 (!m N3 Γ) O))} (VO.dcO τ O O' eO Γ)) (pm N3 {Δ = Rτ₃ Δ} {Γ = Rτ₃ Γ} (Rτm₃ f) (rx N3 (!m N3 (Rτ₃ Γ)) O') (tA N3 O' (Rτm₃ f) a'))))} (∘assoc N3 {Ξ = Rτ₃ Δ} {Θ = (ext N3 (Rτ₃ Γ) (rx N3 (!m N3 (Rτ₃ Γ)) O'))} {Δ = (ext N3 (Rτ₃ Γ) (RτD₃ Γ (rx N3 (!m N3 Γ) O)))} {Γ = (Rτ₃ (ext N3 Γ (rx N3 (!m N3 Γ) O)))} (ι▷ Γ (rx N3 (!m N3 Γ) O)) (χm N3 {Γ = Rτ₃ Γ} {(rx N3 (!m N3 (Rτ₃ Γ)) O')} {(RτD₃ Γ (rx N3 (!m N3 Γ) O))} (VO.dcO τ O O' eO Γ)) (pm N3 {Δ = Rτ₃ Δ} {Γ = Rτ₃ Γ} (Rτm₃ f) (rx N3 (!m N3 (Rτ₃ Γ)) O') (tA N3 O' (Rτm₃ f) a')))

    -- ιo Γ is ι▷ ∘ χm (dcO Γ): levelwise reflᶠ (seq-refl at the two
    -- spellings compares the records' proof fields: 37 s, 8 GB).
    ιoS : Seq N3 (cm∘ N3 {Θ = (ext N3 (Rτ₃ Γ) (rx N3 (!m N3 (Rτ₃ Γ)) O'))} {Δ = (ext N3 (Rτ₃ Γ) (RτD₃ Γ (rx N3 (!m N3 Γ) O)))} {Γ = (Rτ₃ (ext N3 Γ (rx N3 (!m N3 Γ) O)))} (ι▷ Γ (rx N3 (!m N3 Γ) O)) (χm N3 {Γ = Rτ₃ Γ} {(rx N3 (!m N3 (Rτ₃ Γ)) O')} {(RτD₃ Γ (rx N3 (!m N3 Γ) O))} (VO.dcO τ O O' eO Γ))) (VO.ιo τ O O' eO Γ)
    ιoS = ((record {} ,ᵉ record { mSp = λ σ s → reflᶠ ; mLp = λ σ s x → reflᶠ })
                     ,ᵉ record { mSp = λ σ s → reflᶠ ; mLp = λ σ s x → reflᶠ })
                     ,ᵉ record { mSp = λ σ s → reflᶠ ; mLp = λ σ s x → reflᶠ }

    T5 : Seq N3 (cm∘ N3 {Θ = Rτ₃ Δ} {Δ = (ext N3 (Rτ₃ Γ) (rx N3 (!m N3 (Rτ₃ Γ)) O'))} {Γ = (Rτ₃ (ext N3 Γ (rx N3 (!m N3 Γ) O)))} (cm∘ N3 {Θ = (ext N3 (Rτ₃ Γ) (rx N3 (!m N3 (Rτ₃ Γ)) O'))} {Δ = (ext N3 (Rτ₃ Γ) (RτD₃ Γ (rx N3 (!m N3 Γ) O)))} {Γ = (Rτ₃ (ext N3 Γ (rx N3 (!m N3 Γ) O)))} (ι▷ Γ (rx N3 (!m N3 Γ) O)) (χm N3 {Γ = Rτ₃ Γ} {(rx N3 (!m N3 (Rτ₃ Γ)) O')} {(RτD₃ Γ (rx N3 (!m N3 Γ) O))} (VO.dcO τ O O' eO Γ))) (pm N3 {Δ = Rτ₃ Δ} {Γ = Rτ₃ Γ} (Rτm₃ f) (rx N3 (!m N3 (Rτ₃ Γ)) O') (tA N3 O' (Rτm₃ f) a'))) (cm∘ N3 {Θ = Rτ₃ Δ} {Δ = (ext N3 (Rτ₃ Γ) (rx N3 (!m N3 (Rτ₃ Γ)) O'))} {Γ = (Rτ₃ (ext N3 Γ (rx N3 (!m N3 Γ) O)))} (VO.ιo τ O O' eO Γ) (pmo N3 O' (Rτm₃ f) a'))
    T5 = ∘C N3 {Θ = Rτ₃ Δ} {(ext N3 (Rτ₃ Γ) (rx N3 (!m N3 (Rτ₃ Γ)) O'))} {(Rτ₃ (ext N3 Γ (rx N3 (!m N3 Γ) O)))} {(cm∘ N3 {Θ = (ext N3 (Rτ₃ Γ) (rx N3 (!m N3 (Rτ₃ Γ)) O'))} {Δ = (ext N3 (Rτ₃ Γ) (RτD₃ Γ (rx N3 (!m N3 Γ) O)))} {Γ = (Rτ₃ (ext N3 Γ (rx N3 (!m N3 Γ) O)))} (ι▷ Γ (rx N3 (!m N3 Γ) O)) (χm N3 {Γ = Rτ₃ Γ} {(rx N3 (!m N3 (Rτ₃ Γ)) O')} {(RτD₃ Γ (rx N3 (!m N3 Γ) O))} (VO.dcO τ O O' eO Γ)))} {(VO.ιo τ O O' eO Γ)} {(pm N3 {Δ = Rτ₃ Δ} {Γ = Rτ₃ Γ} (Rτm₃ f) (rx N3 (!m N3 (Rτ₃ Γ)) O') (tA N3 O' (Rτm₃ f) a'))} {(pmo N3 O' (Rτm₃ f) a')} ιoS (seq-refl N3 {Δ = Rτ₃ Δ} {(ext N3 (Rτ₃ Γ) (rx N3 (!m N3 (Rτ₃ Γ)) O'))} (pm N3 {Δ = Rτ₃ Δ} {Γ = Rτ₃ Γ} (Rτm₃ f) (rx N3 (!m N3 (Rτ₃ Γ)) O') (tA N3 O' (Rτm₃ f) a')))

    -- The clause, for any a′ with ιO ∘ a′ ≈s Rτm a.
    rpmoH : Seq N3 (Rτm₃ (pmo N3 O f a)) (cm∘ N3 {Θ = Rτ₃ Δ} {Δ = (ext N3 (Rτ₃ Γ) (rx N3 (!m N3 (Rτ₃ Γ)) O'))} {Γ = (Rτ₃ (ext N3 Γ (rx N3 (!m N3 Γ) O)))} (VO.ιo τ O O' eO Γ) (pmo N3 O' (Rτm₃ f) a'))
    rpmoH =
      seq-trans N3 {Δ = Rτ₃ Δ} {(Rτ₃ (ext N3 Γ (rx N3 (!m N3 Γ) O)))} {(Rτm₃ (pmo N3 O f a))} {(RPM.RHS τ f (rx N3 (!m N3 Γ) O) (tA N3 O f a))} {(cm∘ N3 {Θ = Rτ₃ Δ} {Δ = (ext N3 (Rτ₃ Γ) (rx N3 (!m N3 (Rτ₃ Γ)) O'))} {Γ = (Rτ₃ (ext N3 Γ (rx N3 (!m N3 Γ) O)))} (VO.ιo τ O O' eO Γ) (pmo N3 O' (Rτm₃ f) a'))} T1
        (seq-trans N3 {Δ = Rτ₃ Δ} {(Rτ₃ (ext N3 Γ (rx N3 (!m N3 Γ) O)))} {(RPM.RHS τ f (rx N3 (!m N3 Γ) O) (tA N3 O f a))} {(cm∘ N3 {Θ = Rτ₃ Δ} {Δ = (ext N3 (Rτ₃ Γ) (RτD₃ Γ (rx N3 (!m N3 Γ) O)))} {Γ = (Rτ₃ (ext N3 Γ (rx N3 (!m N3 Γ) O)))} (ι▷ Γ (rx N3 (!m N3 Γ) O)) (pm N3 {Δ = Rτ₃ Δ} {Γ = Rτ₃ Γ} (Rτm₃ f) (RτD₃ Γ (rx N3 (!m N3 Γ) O)) (RPM.u τ f (rx N3 (!m N3 Γ) O) (tA N3 O f a))))} {(cm∘ N3 {Θ = Rτ₃ Δ} {Δ = (ext N3 (Rτ₃ Γ) (rx N3 (!m N3 (Rτ₃ Γ)) O'))} {Γ = (Rτ₃ (ext N3 Γ (rx N3 (!m N3 Γ) O)))} (VO.ιo τ O O' eO Γ) (pmo N3 O' (Rτm₃ f) a'))} B1
          (seq-trans N3 {Δ = Rτ₃ Δ} {(Rτ₃ (ext N3 Γ (rx N3 (!m N3 Γ) O)))} {(cm∘ N3 {Θ = Rτ₃ Δ} {Δ = (ext N3 (Rτ₃ Γ) (RτD₃ Γ (rx N3 (!m N3 Γ) O)))} {Γ = (Rτ₃ (ext N3 Γ (rx N3 (!m N3 Γ) O)))} (ι▷ Γ (rx N3 (!m N3 Γ) O)) (pm N3 {Δ = Rτ₃ Δ} {Γ = Rτ₃ Γ} (Rτm₃ f) (RτD₃ Γ (rx N3 (!m N3 Γ) O)) (RPM.u τ f (rx N3 (!m N3 Γ) O) (tA N3 O f a))))} {(cm∘ N3 {Θ = Rτ₃ Δ} {Δ = (ext N3 (Rτ₃ Γ) (RτD₃ Γ (rx N3 (!m N3 Γ) O)))} {Γ = (Rτ₃ (ext N3 Γ (rx N3 (!m N3 Γ) O)))} (ι▷ Γ (rx N3 (!m N3 Γ) O)) (cm∘ N3 {Θ = Rτ₃ Δ} {Δ = (ext N3 (Rτ₃ Γ) (rx N3 (!m N3 (Rτ₃ Γ)) O'))} {Γ = (ext N3 (Rτ₃ Γ) (RτD₃ Γ (rx N3 (!m N3 Γ) O)))} (χm N3 {Γ = Rτ₃ Γ} {(rx N3 (!m N3 (Rτ₃ Γ)) O')} {(RτD₃ Γ (rx N3 (!m N3 Γ) O))} (VO.dcO τ O O' eO Γ)) (pm N3 {Δ = Rτ₃ Δ} {Γ = Rτ₃ Γ} (Rτm₃ f) (rx N3 (!m N3 (Rτ₃ Γ)) O') (tA N3 O' (Rτm₃ f) a'))))} {(cm∘ N3 {Θ = Rτ₃ Δ} {Δ = (ext N3 (Rτ₃ Γ) (rx N3 (!m N3 (Rτ₃ Γ)) O'))} {Γ = (Rτ₃ (ext N3 Γ (rx N3 (!m N3 Γ) O)))} (VO.ιo τ O O' eO Γ) (pmo N3 O' (Rτm₃ f) a'))} T3
            (seq-trans N3 {Δ = Rτ₃ Δ} {(Rτ₃ (ext N3 Γ (rx N3 (!m N3 Γ) O)))} {(cm∘ N3 {Θ = Rτ₃ Δ} {Δ = (ext N3 (Rτ₃ Γ) (RτD₃ Γ (rx N3 (!m N3 Γ) O)))} {Γ = (Rτ₃ (ext N3 Γ (rx N3 (!m N3 Γ) O)))} (ι▷ Γ (rx N3 (!m N3 Γ) O)) (cm∘ N3 {Θ = Rτ₃ Δ} {Δ = (ext N3 (Rτ₃ Γ) (rx N3 (!m N3 (Rτ₃ Γ)) O'))} {Γ = (ext N3 (Rτ₃ Γ) (RτD₃ Γ (rx N3 (!m N3 Γ) O)))} (χm N3 {Γ = Rτ₃ Γ} {(rx N3 (!m N3 (Rτ₃ Γ)) O')} {(RτD₃ Γ (rx N3 (!m N3 Γ) O))} (VO.dcO τ O O' eO Γ)) (pm N3 {Δ = Rτ₃ Δ} {Γ = Rτ₃ Γ} (Rτm₃ f) (rx N3 (!m N3 (Rτ₃ Γ)) O') (tA N3 O' (Rτm₃ f) a'))))} {(cm∘ N3 {Θ = Rτ₃ Δ} {Δ = (ext N3 (Rτ₃ Γ) (rx N3 (!m N3 (Rτ₃ Γ)) O'))} {Γ = (Rτ₃ (ext N3 Γ (rx N3 (!m N3 Γ) O)))} (cm∘ N3 {Θ = (ext N3 (Rτ₃ Γ) (rx N3 (!m N3 (Rτ₃ Γ)) O'))} {Δ = (ext N3 (Rτ₃ Γ) (RτD₃ Γ (rx N3 (!m N3 Γ) O)))} {Γ = (Rτ₃ (ext N3 Γ (rx N3 (!m N3 Γ) O)))} (ι▷ Γ (rx N3 (!m N3 Γ) O)) (χm N3 {Γ = Rτ₃ Γ} {(rx N3 (!m N3 (Rτ₃ Γ)) O')} {(RτD₃ Γ (rx N3 (!m N3 Γ) O))} (VO.dcO τ O O' eO Γ))) (pm N3 {Δ = Rτ₃ Δ} {Γ = Rτ₃ Γ} (Rτm₃ f) (rx N3 (!m N3 (Rτ₃ Γ)) O') (tA N3 O' (Rτm₃ f) a')))} {(cm∘ N3 {Θ = Rτ₃ Δ} {Δ = (ext N3 (Rτ₃ Γ) (rx N3 (!m N3 (Rτ₃ Γ)) O'))} {Γ = (Rτ₃ (ext N3 Γ (rx N3 (!m N3 Γ) O)))} (VO.ιo τ O O' eO Γ) (pmo N3 O' (Rτm₃ f) a'))} T4 T5)))
