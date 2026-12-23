{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- For extension of a substitution by an object, and lifting along an object,
-- the map over the face is the restricted map, if its parts are.
--
-- The comparison for a context extended by an object is
-- x▷o ι e = ι▷ ∘ (ι ↑ ∘ χm e) (Step45, at the type O [!] of objects).
--
--   ιoS      VO.ιo Γ is ι▷ ∘ χm (dcO Γ) (levelwise reflᶠ:
--            FaceRestriction.Step32's ιoS, here for every Γ);
--   Lo       x▷o ι e ≈s ιo Γ ∘ ι ↑o: χm (dcO Γ) absorbed into
--            ι ↑ ∘ χm e₀ (FaceRestriction.Step48.χmUpχ), and ι ↑ ∘ χm e₀
--            ≈s ι ↑o (Conversions.Step31.upχ);
--   χ𝕆S, ιOχ𝕆
--            ιO⁻¹ ∘ χ𝕆 ≈s id for the recursion's
--            ι𝕆 = FaceRestriction.Step12's CX.χ𝕆 and
--            FaceRestriction.Step26's ιO⁻¹: isoComp (FaceRestriction.Step45)
--            of χc eX ∘ χc eO (FaceRestriction.Step30.χcχc) and
--            FaceRestriction.Step25's ι𝕆⁻¹ι𝕆;
--   ιOK      (ιO⁻¹ ∘ Rτm a) ∘ ιΔ ≈s a′ from the objects' hypothesis
--            χ𝕆 ∘ a′ ≈s Rτm a ∘ ιΔ;
--   supoG    supo: Lo at Γ and Δ, ↑o's functoriality and congruence
--            (FaceRestriction.Step48), and FaceRestriction.Step35's rupo;
--            stated at any uσ with uσ ≈s σ ↑o (rseq₃), so that a use can
--            pass the original side in the goal's spelling (fstᵉ of the
--            K = 4 lifting) with FaceRestriction.Step48.upoB;
--   spmoG    spmo: Lo, f ↑o ∘ (g ,o a) ≈s (f ∘ g) ,o a, ,oC along hσ,
--            ,oCo along ιOK, ,o∘, and FaceRestriction.Step33's rpmo (that
--            is, FaceRestriction.Step32's rpmoH at a′ := ιO⁻¹ ∘ Rτm a: the
--            objects' hypothesis is about ⟦a⟧′ on the face context, not
--            about a map out of Rτ Δ, so it enters through ιOK).
-- Every chain uses FaceRestriction.Step47's endpoint-explicit combinators,
-- every composite spelled out, every implicit argument of a lemma given
-- (inferred: Lo 7 s, the module 20 s; given: 3 s and 15 s).  Where a named
-- map (FaceRestriction.Step26's ιO⁻¹, FaceRestriction.Step25's ι𝕆,
-- FaceRestriction.Step12's χ𝕆, FaceRestriction.Step31's ιo) meets its
-- spelling, the Seq is a levelwise reflᶠ record (ιOχ𝕆 without them: over
-- 100 s).
------------------------------------------------------------------------

module Cayley.Comparison.Model.FaceRestriction.Step49 where

open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; suc ; Thᵉ ; reflᶠ)
open import Cayley.Comparison.Model.OuterSigma using (_,ᵉ_)
open import Cayley.Comparison.Model.Contexts using (CTw ; DTw)
open import Cayley.Comparison.Model.Terms using (ε ; ext)
open import Cayley.Comparison.Model.Reindexing using (CMap ; rx ; !m)
open import Cayley.Comparison.Model.MapComposition using (idm ; cm∘ ; upm)
open import Cayley.Comparison.Model.ObjectPairing using (pmo ; upo)
open import Cayley.Comparison.Model.Conversions.Base using (Cv ; cv-sym)
open import Cayley.Comparison.Model.Conversions.Relations using (Seq)
open import Cayley.Comparison.Model.Conversions.Step01 using (id∘)
open import Cayley.Comparison.Model.Conversions.Step04 using (pmoC ; pmo∘)
open import Cayley.Comparison.Model.Conversions.Step06 using (pmoCo)
open import Cayley.Comparison.Model.Conversions.Step25 using (χm)
open import Cayley.Comparison.Model.Conversions.Step22 using (χc)
open import Cayley.Comparison.Model.Conversions.Step30 using () renaming (dcO to dcOg)
open import Cayley.Comparison.Model.Conversions.Step31 using (upχ)
open import Cayley.Comparison.Model.FaceRestriction.Restriction using (module Restr)
open import Cayley.Comparison.Model.FaceRestriction.Step36 using (module RM)
open import Cayley.Comparison.Model.FaceRestriction.Step03 using (N3)
open import Cayley.Comparison.Model.FaceRestriction.Step11 using (module IX)
open import Cayley.Comparison.Model.FaceRestriction.Step04 using (module RP)
open import Cayley.Comparison.Model.FaceRestriction.Step25 using (module IO)
open import Cayley.Comparison.Model.FaceRestriction.Step31 using (module VO)
open import Cayley.Comparison.Model.FaceRestriction.Step12 using (module CX)
open import Cayley.Comparison.Model.FaceRestriction.Step26 using (module AC)
open import Cayley.Comparison.Model.FaceRestriction.Step30 using (χcχc)
open import Cayley.Comparison.Model.FaceRestriction.Step33 using (module RT4)
open import Cayley.Comparison.Model.FaceRestriction.Step35 using (module RUO)
open import Cayley.Comparison.Model.FaceRestriction.Step45 using (isoComp)
open import Cayley.Comparison.Model.FaceRestriction.Step47 using (tr ; sy ; aL ; aR ; wL ; wR)
open import Cayley.Comparison.Model.FaceRestriction.Step48 using (χmUpχ ; upoPmo ; upoUpo ; upoC)

module SubO {d d' : ℕᵉ} (τ : Thᵉ (suc d') (suc d)) (O : DTw N3 (ε N3 {d})) (O' : DTw N3 (ε N3 {d'}))
            (eO : Cv N3 (ε N3 {d'}) O' (rx N3 (RP.ιε₃ τ) (Restr.RτD₃ τ (ε N3) O))) where
  open Restr τ using (Rτ₃ ; Rτm₃ ; RτD₃)
  open RM τ using (rseq₃)
  open IX τ using (ι▷)
  -- VO.ιo Γ, spelled.
  ιoS : (Γ : CTw N3 d) → Seq N3 (cm∘ N3 (ι▷ Γ (rx N3 (!m N3 Γ) O)) (χm N3 {Γ = (Rτ₃ Γ)} {(rx N3 (!m N3 (Rτ₃ Γ)) O')} {(RτD₃ Γ (rx N3 (!m N3 Γ) O))} (VO.dcO τ O O' eO Γ))) (VO.ιo τ O O' eO Γ)
  ιoS Γ = ((record {} ,ᵉ record { mSp = λ σ s → reflᶠ ; mLp = λ σ s x → reflᶠ })
                     ,ᵉ record { mSp = λ σ s → reflᶠ ; mLp = λ σ s x → reflᶠ })
                     ,ᵉ record { mSp = λ σ s → reflᶠ ; mLp = λ σ s x → reflᶠ }

  -- x▷o ι e ≈s ιo Γ ∘ ι ↑o.
  Lo : {Γ' : CTw N3 d'} {Γ : CTw N3 d} (ι : CMap N3 Γ' (Rτ₃ Γ)) (e : Cv N3 Γ' (rx N3 (!m N3 Γ') O') (rx N3 ι (RτD₃ Γ (rx N3 (!m N3 Γ) O))))
     → Seq N3 (cm∘ N3 (ι▷ Γ (rx N3 (!m N3 Γ) O)) (cm∘ N3 (upm N3 ι (RτD₃ Γ (rx N3 (!m N3 Γ) O))) (χm N3 {Γ = Γ'} {(rx N3 (!m N3 Γ') O')} {(rx N3 ι (RτD₃ Γ (rx N3 (!m N3 Γ) O)))} e))) (cm∘ N3 (VO.ιo τ O O' eO Γ) (upo N3 O' ι))
  Lo {Γ'} {Γ} ι e =
    tr N3 (cm∘ N3 (ι▷ Γ (rx N3 (!m N3 Γ) O)) (cm∘ N3 (upm N3 ι (RτD₃ Γ (rx N3 (!m N3 Γ) O))) (χm N3 {Γ = Γ'} {(rx N3 (!m N3 Γ') O')} {(rx N3 ι (RτD₃ Γ (rx N3 (!m N3 Γ) O)))} e))) (cm∘ N3 (ι▷ Γ (rx N3 (!m N3 Γ) O)) (cm∘ N3 (χm N3 {Γ = (Rτ₃ Γ)} {(rx N3 (!m N3 (Rτ₃ Γ)) O')} {(RτD₃ Γ (rx N3 (!m N3 Γ) O))} (VO.dcO τ O O' eO Γ)) (cm∘ N3 (upm N3 ι (rx N3 (!m N3 (Rτ₃ Γ)) O')) (χm N3 {Γ = Γ'} {(rx N3 (!m N3 Γ') O')} {(rx N3 ι (rx N3 (!m N3 (Rτ₃ Γ)) O'))} (cv-sym N3 {Γ = Γ'} {rx N3 ι (rx N3 (!m N3 (Rτ₃ Γ)) O')} {(rx N3 (!m N3 Γ') O')} (dcOg N3 O' ι)))))) (cm∘ N3 (VO.ιo τ O O' eO Γ) (upo N3 O' ι))
      (wR N3 (ι▷ Γ (rx N3 (!m N3 Γ) O)) (cm∘ N3 (upm N3 ι (RτD₃ Γ (rx N3 (!m N3 Γ) O))) (χm N3 {Γ = Γ'} {(rx N3 (!m N3 Γ') O')} {(rx N3 ι (RτD₃ Γ (rx N3 (!m N3 Γ) O)))} e)) (cm∘ N3 (χm N3 {Γ = (Rτ₃ Γ)} {(rx N3 (!m N3 (Rτ₃ Γ)) O')} {(RτD₃ Γ (rx N3 (!m N3 Γ) O))} (VO.dcO τ O O' eO Γ)) (cm∘ N3 (upm N3 ι (rx N3 (!m N3 (Rτ₃ Γ)) O')) (χm N3 {Γ = Γ'} {(rx N3 (!m N3 Γ') O')} {(rx N3 ι (rx N3 (!m N3 (Rτ₃ Γ)) O'))} (cv-sym N3 {Γ = Γ'} {rx N3 ι (rx N3 (!m N3 (Rτ₃ Γ)) O')} {(rx N3 (!m N3 Γ') O')} (dcOg N3 O' ι))))) (sy N3 (cm∘ N3 (χm N3 {Γ = (Rτ₃ Γ)} {(rx N3 (!m N3 (Rτ₃ Γ)) O')} {(RτD₃ Γ (rx N3 (!m N3 Γ) O))} (VO.dcO τ O O' eO Γ)) (cm∘ N3 (upm N3 ι (rx N3 (!m N3 (Rτ₃ Γ)) O')) (χm N3 {Γ = Γ'} {(rx N3 (!m N3 Γ') O')} {(rx N3 ι (rx N3 (!m N3 (Rτ₃ Γ)) O'))} (cv-sym N3 {Γ = Γ'} {rx N3 ι (rx N3 (!m N3 (Rτ₃ Γ)) O')} {(rx N3 (!m N3 Γ') O')} (dcOg N3 O' ι))))) (cm∘ N3 (upm N3 ι (RτD₃ Γ (rx N3 (!m N3 Γ) O))) (χm N3 {Γ = Γ'} {(rx N3 (!m N3 Γ') O')} {(rx N3 ι (RτD₃ Γ (rx N3 (!m N3 Γ) O)))} e)) (χmUpχ N3 {d'} {Γ'} {(Rτ₃ Γ)} {(rx N3 (!m N3 (Rτ₃ Γ)) O')} {(RτD₃ Γ (rx N3 (!m N3 Γ) O))} (VO.dcO τ O O' eO Γ) ι {(rx N3 (!m N3 Γ') O')} (cv-sym N3 {Γ = Γ'} {rx N3 ι (rx N3 (!m N3 (Rτ₃ Γ)) O')} {(rx N3 (!m N3 Γ') O')} (dcOg N3 O' ι)) e)))
      (tr N3 (cm∘ N3 (ι▷ Γ (rx N3 (!m N3 Γ) O)) (cm∘ N3 (χm N3 {Γ = (Rτ₃ Γ)} {(rx N3 (!m N3 (Rτ₃ Γ)) O')} {(RτD₃ Γ (rx N3 (!m N3 Γ) O))} (VO.dcO τ O O' eO Γ)) (cm∘ N3 (upm N3 ι (rx N3 (!m N3 (Rτ₃ Γ)) O')) (χm N3 {Γ = Γ'} {(rx N3 (!m N3 Γ') O')} {(rx N3 ι (rx N3 (!m N3 (Rτ₃ Γ)) O'))} (cv-sym N3 {Γ = Γ'} {rx N3 ι (rx N3 (!m N3 (Rτ₃ Γ)) O')} {(rx N3 (!m N3 Γ') O')} (dcOg N3 O' ι)))))) (cm∘ N3 (ι▷ Γ (rx N3 (!m N3 Γ) O)) (cm∘ N3 (χm N3 {Γ = (Rτ₃ Γ)} {(rx N3 (!m N3 (Rτ₃ Γ)) O')} {(RτD₃ Γ (rx N3 (!m N3 Γ) O))} (VO.dcO τ O O' eO Γ)) (upo N3 O' ι))) (cm∘ N3 (VO.ιo τ O O' eO Γ) (upo N3 O' ι))
      (wR N3 (ι▷ Γ (rx N3 (!m N3 Γ) O)) (cm∘ N3 (χm N3 {Γ = (Rτ₃ Γ)} {(rx N3 (!m N3 (Rτ₃ Γ)) O')} {(RτD₃ Γ (rx N3 (!m N3 Γ) O))} (VO.dcO τ O O' eO Γ)) (cm∘ N3 (upm N3 ι (rx N3 (!m N3 (Rτ₃ Γ)) O')) (χm N3 {Γ = Γ'} {(rx N3 (!m N3 Γ') O')} {(rx N3 ι (rx N3 (!m N3 (Rτ₃ Γ)) O'))} (cv-sym N3 {Γ = Γ'} {rx N3 ι (rx N3 (!m N3 (Rτ₃ Γ)) O')} {(rx N3 (!m N3 Γ') O')} (dcOg N3 O' ι))))) (cm∘ N3 (χm N3 {Γ = (Rτ₃ Γ)} {(rx N3 (!m N3 (Rτ₃ Γ)) O')} {(RτD₃ Γ (rx N3 (!m N3 Γ) O))} (VO.dcO τ O O' eO Γ)) (upo N3 O' ι)) (wR N3 (χm N3 {Γ = (Rτ₃ Γ)} {(rx N3 (!m N3 (Rτ₃ Γ)) O')} {(RτD₃ Γ (rx N3 (!m N3 Γ) O))} (VO.dcO τ O O' eO Γ)) (cm∘ N3 (upm N3 ι (rx N3 (!m N3 (Rτ₃ Γ)) O')) (χm N3 {Γ = Γ'} {(rx N3 (!m N3 Γ') O')} {(rx N3 ι (rx N3 (!m N3 (Rτ₃ Γ)) O'))} (cv-sym N3 {Γ = Γ'} {rx N3 ι (rx N3 (!m N3 (Rτ₃ Γ)) O')} {(rx N3 (!m N3 Γ') O')} (dcOg N3 O' ι)))) (upo N3 O' ι) (upχ N3 {d'} {Γ'} {(Rτ₃ Γ)} O' ι)))
      (tr N3 (cm∘ N3 (ι▷ Γ (rx N3 (!m N3 Γ) O)) (cm∘ N3 (χm N3 {Γ = (Rτ₃ Γ)} {(rx N3 (!m N3 (Rτ₃ Γ)) O')} {(RτD₃ Γ (rx N3 (!m N3 Γ) O))} (VO.dcO τ O O' eO Γ)) (upo N3 O' ι))) (cm∘ N3 (cm∘ N3 (ι▷ Γ (rx N3 (!m N3 Γ) O)) (χm N3 {Γ = (Rτ₃ Γ)} {(rx N3 (!m N3 (Rτ₃ Γ)) O')} {(RτD₃ Γ (rx N3 (!m N3 Γ) O))} (VO.dcO τ O O' eO Γ))) (upo N3 O' ι)) (cm∘ N3 (VO.ιo τ O O' eO Γ) (upo N3 O' ι))
      (aL N3 (ι▷ Γ (rx N3 (!m N3 Γ) O)) (χm N3 {Γ = (Rτ₃ Γ)} {(rx N3 (!m N3 (Rτ₃ Γ)) O')} {(RτD₃ Γ (rx N3 (!m N3 Γ) O))} (VO.dcO τ O O' eO Γ)) (upo N3 O' ι))
      (wL N3 (cm∘ N3 (ι▷ Γ (rx N3 (!m N3 Γ) O)) (χm N3 {Γ = (Rτ₃ Γ)} {(rx N3 (!m N3 (Rτ₃ Γ)) O')} {(RτD₃ Γ (rx N3 (!m N3 Γ) O))} (VO.dcO τ O O' eO Γ))) (VO.ιo τ O O' eO Γ) (upo N3 O' ι) (ιoS Γ))))

  -- supo.
  supoG : {Γ' Δ' : CTw N3 d'} {Γ Δ : CTw N3 d} (ιΓ : CMap N3 Γ' (Rτ₃ Γ)) (ιΔ : CMap N3 Δ' (Rτ₃ Δ))
          {σ' : CMap N3 Δ' Γ'} {σ : CMap N3 Δ Γ} (hσ : Seq N3 (cm∘ N3 ιΓ σ') (cm∘ N3 (Rτm₃ σ) ιΔ))
          (eΓ : Cv N3 Γ' (rx N3 (!m N3 Γ') O') (rx N3 ιΓ (RτD₃ Γ (rx N3 (!m N3 Γ) O)))) (eΔ : Cv N3 Δ' (rx N3 (!m N3 Δ') O') (rx N3 ιΔ (RτD₃ Δ (rx N3 (!m N3 Δ) O))))
          (uσ : CMap N3 (ext N3 Δ (rx N3 (!m N3 Δ) O)) (ext N3 Γ (rx N3 (!m N3 Γ) O))) (huσ : Seq N3 uσ (upo N3 O σ))
        → Seq N3 (cm∘ N3 (cm∘ N3 (ι▷ Γ (rx N3 (!m N3 Γ) O)) (cm∘ N3 (upm N3 ιΓ (RτD₃ Γ (rx N3 (!m N3 Γ) O))) (χm N3 {Γ = Γ'} {(rx N3 (!m N3 Γ') O')} {(rx N3 ιΓ (RτD₃ Γ (rx N3 (!m N3 Γ) O)))} eΓ))) (upo N3 O' σ')) (cm∘ N3 (Rτm₃ uσ) (cm∘ N3 (ι▷ Δ (rx N3 (!m N3 Δ) O)) (cm∘ N3 (upm N3 ιΔ (RτD₃ Δ (rx N3 (!m N3 Δ) O))) (χm N3 {Γ = Δ'} {(rx N3 (!m N3 Δ') O')} {(rx N3 ιΔ (RτD₃ Δ (rx N3 (!m N3 Δ) O)))} eΔ))))
  supoG {Γ'} {Δ'} {Γ} {Δ} ιΓ ιΔ {σ'} {σ} hσ eΓ eΔ uσ huσ =
    tr N3 (cm∘ N3 (cm∘ N3 (ι▷ Γ (rx N3 (!m N3 Γ) O)) (cm∘ N3 (upm N3 ιΓ (RτD₃ Γ (rx N3 (!m N3 Γ) O))) (χm N3 {Γ = Γ'} {(rx N3 (!m N3 Γ') O')} {(rx N3 ιΓ (RτD₃ Γ (rx N3 (!m N3 Γ) O)))} eΓ))) (upo N3 O' σ')) (cm∘ N3 (cm∘ N3 (VO.ιo τ O O' eO Γ) (upo N3 O' ιΓ)) (upo N3 O' σ')) (cm∘ N3 (Rτm₃ uσ) (cm∘ N3 (ι▷ Δ (rx N3 (!m N3 Δ) O)) (cm∘ N3 (upm N3 ιΔ (RτD₃ Δ (rx N3 (!m N3 Δ) O))) (χm N3 {Γ = Δ'} {(rx N3 (!m N3 Δ') O')} {(rx N3 ιΔ (RτD₃ Δ (rx N3 (!m N3 Δ) O)))} eΔ))))
      (wL N3 (cm∘ N3 (ι▷ Γ (rx N3 (!m N3 Γ) O)) (cm∘ N3 (upm N3 ιΓ (RτD₃ Γ (rx N3 (!m N3 Γ) O))) (χm N3 {Γ = Γ'} {(rx N3 (!m N3 Γ') O')} {(rx N3 ιΓ (RτD₃ Γ (rx N3 (!m N3 Γ) O)))} eΓ))) (cm∘ N3 (VO.ιo τ O O' eO Γ) (upo N3 O' ιΓ)) (upo N3 O' σ') (Lo ιΓ eΓ))
      (tr N3 (cm∘ N3 (cm∘ N3 (VO.ιo τ O O' eO Γ) (upo N3 O' ιΓ)) (upo N3 O' σ')) (cm∘ N3 (VO.ιo τ O O' eO Γ) (cm∘ N3 (upo N3 O' ιΓ) (upo N3 O' σ'))) (cm∘ N3 (Rτm₃ uσ) (cm∘ N3 (ι▷ Δ (rx N3 (!m N3 Δ) O)) (cm∘ N3 (upm N3 ιΔ (RτD₃ Δ (rx N3 (!m N3 Δ) O))) (χm N3 {Γ = Δ'} {(rx N3 (!m N3 Δ') O')} {(rx N3 ιΔ (RτD₃ Δ (rx N3 (!m N3 Δ) O)))} eΔ))))
      (aR N3 (VO.ιo τ O O' eO Γ) (upo N3 O' ιΓ) (upo N3 O' σ'))
      (tr N3 (cm∘ N3 (VO.ιo τ O O' eO Γ) (cm∘ N3 (upo N3 O' ιΓ) (upo N3 O' σ'))) (cm∘ N3 (VO.ιo τ O O' eO Γ) (upo N3 O' (cm∘ N3 ιΓ σ'))) (cm∘ N3 (Rτm₃ uσ) (cm∘ N3 (ι▷ Δ (rx N3 (!m N3 Δ) O)) (cm∘ N3 (upm N3 ιΔ (RτD₃ Δ (rx N3 (!m N3 Δ) O))) (χm N3 {Γ = Δ'} {(rx N3 (!m N3 Δ') O')} {(rx N3 ιΔ (RτD₃ Δ (rx N3 (!m N3 Δ) O)))} eΔ))))
      (wR N3 (VO.ιo τ O O' eO Γ) (cm∘ N3 (upo N3 O' ιΓ) (upo N3 O' σ')) (upo N3 O' (cm∘ N3 ιΓ σ')) (upoUpo N3 {d'} O' {Δ'} {Γ'} {Rτ₃ Γ} ιΓ σ'))
      (tr N3 (cm∘ N3 (VO.ιo τ O O' eO Γ) (upo N3 O' (cm∘ N3 ιΓ σ'))) (cm∘ N3 (VO.ιo τ O O' eO Γ) (upo N3 O' (cm∘ N3 (Rτm₃ σ) ιΔ))) (cm∘ N3 (Rτm₃ uσ) (cm∘ N3 (ι▷ Δ (rx N3 (!m N3 Δ) O)) (cm∘ N3 (upm N3 ιΔ (RτD₃ Δ (rx N3 (!m N3 Δ) O))) (χm N3 {Γ = Δ'} {(rx N3 (!m N3 Δ') O')} {(rx N3 ιΔ (RτD₃ Δ (rx N3 (!m N3 Δ) O)))} eΔ))))
      (wR N3 (VO.ιo τ O O' eO Γ) (upo N3 O' (cm∘ N3 ιΓ σ')) (upo N3 O' (cm∘ N3 (Rτm₃ σ) ιΔ)) (upoC N3 {d'} O' {Δ'} {Rτ₃ Γ} {(cm∘ N3 ιΓ σ')} {(cm∘ N3 (Rτm₃ σ) ιΔ)} hσ))
      (tr N3 (cm∘ N3 (VO.ιo τ O O' eO Γ) (upo N3 O' (cm∘ N3 (Rτm₃ σ) ιΔ))) (cm∘ N3 (VO.ιo τ O O' eO Γ) (cm∘ N3 (upo N3 O' (Rτm₃ σ)) (upo N3 O' ιΔ))) (cm∘ N3 (Rτm₃ uσ) (cm∘ N3 (ι▷ Δ (rx N3 (!m N3 Δ) O)) (cm∘ N3 (upm N3 ιΔ (RτD₃ Δ (rx N3 (!m N3 Δ) O))) (χm N3 {Γ = Δ'} {(rx N3 (!m N3 Δ') O')} {(rx N3 ιΔ (RτD₃ Δ (rx N3 (!m N3 Δ) O)))} eΔ))))
      (wR N3 (VO.ιo τ O O' eO Γ) (upo N3 O' (cm∘ N3 (Rτm₃ σ) ιΔ)) (cm∘ N3 (upo N3 O' (Rτm₃ σ)) (upo N3 O' ιΔ)) (sy N3 (cm∘ N3 (upo N3 O' (Rτm₃ σ)) (upo N3 O' ιΔ)) (upo N3 O' (cm∘ N3 (Rτm₃ σ) ιΔ)) (upoUpo N3 {d'} O' {Δ'} {Rτ₃ Δ} {Rτ₃ Γ} (Rτm₃ σ) ιΔ)))
      (tr N3 (cm∘ N3 (VO.ιo τ O O' eO Γ) (cm∘ N3 (upo N3 O' (Rτm₃ σ)) (upo N3 O' ιΔ))) (cm∘ N3 (cm∘ N3 (VO.ιo τ O O' eO Γ) (upo N3 O' (Rτm₃ σ))) (upo N3 O' ιΔ)) (cm∘ N3 (Rτm₃ uσ) (cm∘ N3 (ι▷ Δ (rx N3 (!m N3 Δ) O)) (cm∘ N3 (upm N3 ιΔ (RτD₃ Δ (rx N3 (!m N3 Δ) O))) (χm N3 {Γ = Δ'} {(rx N3 (!m N3 Δ') O')} {(rx N3 ιΔ (RτD₃ Δ (rx N3 (!m N3 Δ) O)))} eΔ))))
      (aL N3 (VO.ιo τ O O' eO Γ) (upo N3 O' (Rτm₃ σ)) (upo N3 O' ιΔ))
      (tr N3 (cm∘ N3 (cm∘ N3 (VO.ιo τ O O' eO Γ) (upo N3 O' (Rτm₃ σ))) (upo N3 O' ιΔ)) (cm∘ N3 (cm∘ N3 (Rτm₃ (upo N3 O σ)) (VO.ιo τ O O' eO Δ)) (upo N3 O' ιΔ)) (cm∘ N3 (Rτm₃ uσ) (cm∘ N3 (ι▷ Δ (rx N3 (!m N3 Δ) O)) (cm∘ N3 (upm N3 ιΔ (RτD₃ Δ (rx N3 (!m N3 Δ) O))) (χm N3 {Γ = Δ'} {(rx N3 (!m N3 Δ') O')} {(rx N3 ιΔ (RτD₃ Δ (rx N3 (!m N3 Δ) O)))} eΔ))))
      (wL N3 (cm∘ N3 (VO.ιo τ O O' eO Γ) (upo N3 O' (Rτm₃ σ))) (cm∘ N3 (Rτm₃ (upo N3 O σ)) (VO.ιo τ O O' eO Δ)) (upo N3 O' ιΔ) (sy N3 (cm∘ N3 (Rτm₃ (upo N3 O σ)) (VO.ιo τ O O' eO Δ)) (cm∘ N3 (VO.ιo τ O O' eO Γ) (upo N3 O' (Rτm₃ σ))) (RUO.rupo τ O O' eO {Δ} {Γ} σ)))
      (tr N3 (cm∘ N3 (cm∘ N3 (Rτm₃ (upo N3 O σ)) (VO.ιo τ O O' eO Δ)) (upo N3 O' ιΔ)) (cm∘ N3 (Rτm₃ (upo N3 O σ)) (cm∘ N3 (VO.ιo τ O O' eO Δ) (upo N3 O' ιΔ))) (cm∘ N3 (Rτm₃ uσ) (cm∘ N3 (ι▷ Δ (rx N3 (!m N3 Δ) O)) (cm∘ N3 (upm N3 ιΔ (RτD₃ Δ (rx N3 (!m N3 Δ) O))) (χm N3 {Γ = Δ'} {(rx N3 (!m N3 Δ') O')} {(rx N3 ιΔ (RτD₃ Δ (rx N3 (!m N3 Δ) O)))} eΔ))))
      (aR N3 (Rτm₃ (upo N3 O σ)) (VO.ιo τ O O' eO Δ) (upo N3 O' ιΔ))
      (tr N3 (cm∘ N3 (Rτm₃ (upo N3 O σ)) (cm∘ N3 (VO.ιo τ O O' eO Δ) (upo N3 O' ιΔ))) (cm∘ N3 (Rτm₃ (upo N3 O σ)) (cm∘ N3 (ι▷ Δ (rx N3 (!m N3 Δ) O)) (cm∘ N3 (upm N3 ιΔ (RτD₃ Δ (rx N3 (!m N3 Δ) O))) (χm N3 {Γ = Δ'} {(rx N3 (!m N3 Δ') O')} {(rx N3 ιΔ (RτD₃ Δ (rx N3 (!m N3 Δ) O)))} eΔ)))) (cm∘ N3 (Rτm₃ uσ) (cm∘ N3 (ι▷ Δ (rx N3 (!m N3 Δ) O)) (cm∘ N3 (upm N3 ιΔ (RτD₃ Δ (rx N3 (!m N3 Δ) O))) (χm N3 {Γ = Δ'} {(rx N3 (!m N3 Δ') O')} {(rx N3 ιΔ (RτD₃ Δ (rx N3 (!m N3 Δ) O)))} eΔ))))
      (wR N3 (Rτm₃ (upo N3 O σ)) (cm∘ N3 (VO.ιo τ O O' eO Δ) (upo N3 O' ιΔ)) (cm∘ N3 (ι▷ Δ (rx N3 (!m N3 Δ) O)) (cm∘ N3 (upm N3 ιΔ (RτD₃ Δ (rx N3 (!m N3 Δ) O))) (χm N3 {Γ = Δ'} {(rx N3 (!m N3 Δ') O')} {(rx N3 ιΔ (RτD₃ Δ (rx N3 (!m N3 Δ) O)))} eΔ))) (sy N3 (cm∘ N3 (ι▷ Δ (rx N3 (!m N3 Δ) O)) (cm∘ N3 (upm N3 ιΔ (RτD₃ Δ (rx N3 (!m N3 Δ) O))) (χm N3 {Γ = Δ'} {(rx N3 (!m N3 Δ') O')} {(rx N3 ιΔ (RτD₃ Δ (rx N3 (!m N3 Δ) O)))} eΔ))) (cm∘ N3 (VO.ιo τ O O' eO Δ) (upo N3 O' ιΔ)) (Lo ιΔ eΔ)))
      (wL N3 (Rτm₃ (upo N3 O σ)) (Rτm₃ uσ) (cm∘ N3 (ι▷ Δ (rx N3 (!m N3 Δ) O)) (cm∘ N3 (upm N3 ιΔ (RτD₃ Δ (rx N3 (!m N3 Δ) O))) (χm N3 {Γ = Δ'} {(rx N3 (!m N3 Δ') O')} {(rx N3 ιΔ (RτD₃ Δ (rx N3 (!m N3 Δ) O)))} eΔ))) (sy N3 (Rτm₃ uσ) (Rτm₃ (upo N3 O σ)) (rseq₃ {(ext N3 Δ (rx N3 (!m N3 Δ) O))} {(ext N3 Γ (rx N3 (!m N3 Γ) O))} {uσ} {(upo N3 O σ)} huσ)))))))))))

  -- F5's ι𝕆, U4's ι𝕆 and Q0's ιO⁻¹, spelled (levelwise reflᶠ).
  χ𝕆S : Seq N3 (CX.χ𝕆 τ O O' eO) (cm∘ N3 (ι▷ (ε N3) O) (cm∘ N3 (upm N3 (RP.ιε₃ τ) (RτD₃ (ε N3) O)) (χc N3 {Γ = ε N3} {O'} {(rx N3 (RP.ιε₃ τ) (RτD₃ (ε N3) O))} eO)))
  χ𝕆S = ((record {} ,ᵉ record { mSp = λ σ s → reflᶠ ; mLp = λ σ s x → reflᶠ })
                  ,ᵉ record { mSp = λ σ s → reflᶠ ; mLp = λ σ s x → reflᶠ })
                  ,ᵉ record { mSp = λ σ s → reflᶠ ; mLp = λ σ s x → reflᶠ }

  ι𝕆S : Seq N3 (cm∘ N3 (ι▷ (ε N3) O) (upm N3 (RP.ιε₃ τ) (RτD₃ (ε N3) O))) (IO.ι𝕆 τ O)
  ι𝕆S = ((record {} ,ᵉ record { mSp = λ σ s → reflᶠ ; mLp = λ σ s x → reflᶠ })
                  ,ᵉ record { mSp = λ σ s → reflᶠ ; mLp = λ σ s x → reflᶠ })
                  ,ᵉ record { mSp = λ σ s → reflᶠ ; mLp = λ σ s x → reflᶠ }

  ιO⁻¹S : Seq N3 (AC.ιO⁻¹ τ O O' eO) (cm∘ N3 (χc N3 {Γ = ε N3} {IO.O' τ O} {O'} (AC.eX τ O O' eO)) (IO.ι𝕆⁻¹ τ O))
  ιO⁻¹S = ((record {} ,ᵉ record { mSp = λ σ s → reflᶠ ; mLp = λ σ s x → reflᶠ })
                  ,ᵉ record { mSp = λ σ s → reflᶠ ; mLp = λ σ s x → reflᶠ })
                  ,ᵉ record { mSp = λ σ s → reflᶠ ; mLp = λ σ s x → reflᶠ }

  -- ιO⁻¹ ∘ ι𝕆 ≈s id.
  ιOχ𝕆 : Seq N3 (cm∘ N3 (AC.ιO⁻¹ τ O O' eO) (CX.χ𝕆 τ O O' eO)) (idm N3 (ext N3 (ε N3 {d'}) O'))
  ιOχ𝕆 =
    tr N3 (cm∘ N3 (AC.ιO⁻¹ τ O O' eO) (CX.χ𝕆 τ O O' eO)) (cm∘ N3 (AC.ιO⁻¹ τ O O' eO) (cm∘ N3 (ι▷ (ε N3) O) (cm∘ N3 (upm N3 (RP.ιε₃ τ) (RτD₃ (ε N3) O)) (χc N3 {Γ = ε N3} {O'} {(rx N3 (RP.ιε₃ τ) (RτD₃ (ε N3) O))} eO)))) (idm N3 (ext N3 (ε N3 {d'}) O'))
      (wR N3 (AC.ιO⁻¹ τ O O' eO) (CX.χ𝕆 τ O O' eO) (cm∘ N3 (ι▷ (ε N3) O) (cm∘ N3 (upm N3 (RP.ιε₃ τ) (RτD₃ (ε N3) O)) (χc N3 {Γ = ε N3} {O'} {(rx N3 (RP.ιε₃ τ) (RτD₃ (ε N3) O))} eO))) χ𝕆S)
      (tr N3 (cm∘ N3 (AC.ιO⁻¹ τ O O' eO) (cm∘ N3 (ι▷ (ε N3) O) (cm∘ N3 (upm N3 (RP.ιε₃ τ) (RτD₃ (ε N3) O)) (χc N3 {Γ = ε N3} {O'} {(rx N3 (RP.ιε₃ τ) (RτD₃ (ε N3) O))} eO)))) (cm∘ N3 (AC.ιO⁻¹ τ O O' eO) (cm∘ N3 (cm∘ N3 (ι▷ (ε N3) O) (upm N3 (RP.ιε₃ τ) (RτD₃ (ε N3) O))) (χc N3 {Γ = ε N3} {O'} {(rx N3 (RP.ιε₃ τ) (RτD₃ (ε N3) O))} eO))) (idm N3 (ext N3 (ε N3 {d'}) O'))
      (wR N3 (AC.ιO⁻¹ τ O O' eO) (cm∘ N3 (ι▷ (ε N3) O) (cm∘ N3 (upm N3 (RP.ιε₃ τ) (RτD₃ (ε N3) O)) (χc N3 {Γ = ε N3} {O'} {(rx N3 (RP.ιε₃ τ) (RτD₃ (ε N3) O))} eO))) (cm∘ N3 (cm∘ N3 (ι▷ (ε N3) O) (upm N3 (RP.ιε₃ τ) (RτD₃ (ε N3) O))) (χc N3 {Γ = ε N3} {O'} {(rx N3 (RP.ιε₃ τ) (RτD₃ (ε N3) O))} eO)) (aL N3 (ι▷ (ε N3) O) (upm N3 (RP.ιε₃ τ) (RτD₃ (ε N3) O)) (χc N3 {Γ = ε N3} {O'} {(rx N3 (RP.ιε₃ τ) (RτD₃ (ε N3) O))} eO)))
      (tr N3 (cm∘ N3 (AC.ιO⁻¹ τ O O' eO) (cm∘ N3 (cm∘ N3 (ι▷ (ε N3) O) (upm N3 (RP.ιε₃ τ) (RτD₃ (ε N3) O))) (χc N3 {Γ = ε N3} {O'} {(rx N3 (RP.ιε₃ τ) (RτD₃ (ε N3) O))} eO))) (cm∘ N3 (AC.ιO⁻¹ τ O O' eO) (cm∘ N3 (IO.ι𝕆 τ O) (χc N3 {Γ = ε N3} {O'} {(rx N3 (RP.ιε₃ τ) (RτD₃ (ε N3) O))} eO))) (idm N3 (ext N3 (ε N3 {d'}) O'))
      (wR N3 (AC.ιO⁻¹ τ O O' eO) (cm∘ N3 (cm∘ N3 (ι▷ (ε N3) O) (upm N3 (RP.ιε₃ τ) (RτD₃ (ε N3) O))) (χc N3 {Γ = ε N3} {O'} {(rx N3 (RP.ιε₃ τ) (RτD₃ (ε N3) O))} eO)) (cm∘ N3 (IO.ι𝕆 τ O) (χc N3 {Γ = ε N3} {O'} {(rx N3 (RP.ιε₃ τ) (RτD₃ (ε N3) O))} eO)) (wL N3 (cm∘ N3 (ι▷ (ε N3) O) (upm N3 (RP.ιε₃ τ) (RτD₃ (ε N3) O))) (IO.ι𝕆 τ O) (χc N3 {Γ = ε N3} {O'} {(rx N3 (RP.ιε₃ τ) (RτD₃ (ε N3) O))} eO) ι𝕆S))
      (tr N3 (cm∘ N3 (AC.ιO⁻¹ τ O O' eO) (cm∘ N3 (IO.ι𝕆 τ O) (χc N3 {Γ = ε N3} {O'} {(rx N3 (RP.ιε₃ τ) (RτD₃ (ε N3) O))} eO))) (cm∘ N3 (cm∘ N3 (χc N3 {Γ = ε N3} {IO.O' τ O} {O'} (AC.eX τ O O' eO)) (IO.ι𝕆⁻¹ τ O)) (cm∘ N3 (IO.ι𝕆 τ O) (χc N3 {Γ = ε N3} {O'} {(rx N3 (RP.ιε₃ τ) (RτD₃ (ε N3) O))} eO))) (idm N3 (ext N3 (ε N3 {d'}) O'))
      (wL N3 (AC.ιO⁻¹ τ O O' eO) (cm∘ N3 (χc N3 {Γ = ε N3} {IO.O' τ O} {O'} (AC.eX τ O O' eO)) (IO.ι𝕆⁻¹ τ O)) (cm∘ N3 (IO.ι𝕆 τ O) (χc N3 {Γ = ε N3} {O'} {(rx N3 (RP.ιε₃ τ) (RτD₃ (ε N3) O))} eO)) ιO⁻¹S)
      (isoComp N3 {d'} {Rτ₃ (ext N3 (ε N3 {d}) O)} {ext N3 (ε N3 {d'}) (IO.O' τ O)} {(ext N3 (ε N3 {d'}) O')} (χc N3 {Γ = ε N3} {IO.O' τ O} {O'} (AC.eX τ O O' eO)) (χc N3 {Γ = ε N3} {O'} {(rx N3 (RP.ιε₃ τ) (RτD₃ (ε N3) O))} eO) (IO.ι𝕆⁻¹ τ O) (IO.ι𝕆 τ O) (χcχc N3 {d'} {ε N3} {O'} {(rx N3 (RP.ιε₃ τ) (RτD₃ (ε N3) O))} eO (AC.eX τ O O' eO)) (IO.ι𝕆⁻¹ι𝕆 τ O)))))

  -- (ιO⁻¹ ∘ Rτm a) ∘ ιΔ ≈s a′.
  ιOK : {Δ' : CTw N3 d'} {Δ : CTw N3 d} (ιΔ : CMap N3 Δ' (Rτ₃ Δ)) {a' : CMap N3 Δ' (ext N3 (ε N3 {d'}) O')} {a : CMap N3 Δ (ext N3 (ε N3 {d}) O)}
        (ha : Seq N3 (cm∘ N3 (CX.χ𝕆 τ O O' eO) a') (cm∘ N3 (Rτm₃ a) ιΔ))
      → Seq N3 (cm∘ N3 (cm∘ N3 (AC.ιO⁻¹ τ O O' eO) (Rτm₃ a)) ιΔ) a'
  ιOK {Δ'} {Δ} ιΔ {a'} {a} ha =
    tr N3 (cm∘ N3 (cm∘ N3 (AC.ιO⁻¹ τ O O' eO) (Rτm₃ a)) ιΔ) (cm∘ N3 (AC.ιO⁻¹ τ O O' eO) (cm∘ N3 (Rτm₃ a) ιΔ)) a'
      (aR N3 (AC.ιO⁻¹ τ O O' eO) (Rτm₃ a) ιΔ)
      (tr N3 (cm∘ N3 (AC.ιO⁻¹ τ O O' eO) (cm∘ N3 (Rτm₃ a) ιΔ)) (cm∘ N3 (AC.ιO⁻¹ τ O O' eO) (cm∘ N3 (CX.χ𝕆 τ O O' eO) a')) a'
      (wR N3 (AC.ιO⁻¹ τ O O' eO) (cm∘ N3 (Rτm₃ a) ιΔ) (cm∘ N3 (CX.χ𝕆 τ O O' eO) a') (sy N3 (cm∘ N3 (CX.χ𝕆 τ O O' eO) a') (cm∘ N3 (Rτm₃ a) ιΔ) ha))
      (tr N3 (cm∘ N3 (AC.ιO⁻¹ τ O O' eO) (cm∘ N3 (CX.χ𝕆 τ O O' eO) a')) (cm∘ N3 (cm∘ N3 (AC.ιO⁻¹ τ O O' eO) (CX.χ𝕆 τ O O' eO)) a') a'
      (aL N3 (AC.ιO⁻¹ τ O O' eO) (CX.χ𝕆 τ O O' eO) a')
      (tr N3 (cm∘ N3 (cm∘ N3 (AC.ιO⁻¹ τ O O' eO) (CX.χ𝕆 τ O O' eO)) a') (cm∘ N3 (idm N3 (ext N3 (ε N3 {d'}) O')) a') a'
      (wL N3 (cm∘ N3 (AC.ιO⁻¹ τ O O' eO) (CX.χ𝕆 τ O O' eO)) (idm N3 (ext N3 (ε N3 {d'}) O')) a' ιOχ𝕆)
      (id∘ N3 {d'} {Δ'} {(ext N3 (ε N3 {d'}) O')} a'))))

  -- spmo.
  spmoG : {Γ' Δ' : CTw N3 d'} {Γ Δ : CTw N3 d} (ιΓ : CMap N3 Γ' (Rτ₃ Γ)) (ιΔ : CMap N3 Δ' (Rτ₃ Δ))
          {σ' : CMap N3 Δ' Γ'} {σ : CMap N3 Δ Γ} (hσ : Seq N3 (cm∘ N3 ιΓ σ') (cm∘ N3 (Rτm₃ σ) ιΔ))
          {a' : CMap N3 Δ' (ext N3 (ε N3 {d'}) O')} {a : CMap N3 Δ (ext N3 (ε N3 {d}) O)} (ha : Seq N3 (cm∘ N3 (CX.χ𝕆 τ O O' eO) a') (cm∘ N3 (Rτm₃ a) ιΔ))
          (eΓ : Cv N3 Γ' (rx N3 (!m N3 Γ') O') (rx N3 ιΓ (RτD₃ Γ (rx N3 (!m N3 Γ) O))))
        → Seq N3 (cm∘ N3 (cm∘ N3 (ι▷ Γ (rx N3 (!m N3 Γ) O)) (cm∘ N3 (upm N3 ιΓ (RτD₃ Γ (rx N3 (!m N3 Γ) O))) (χm N3 {Γ = Γ'} {(rx N3 (!m N3 Γ') O')} {(rx N3 ιΓ (RτD₃ Γ (rx N3 (!m N3 Γ) O)))} eΓ))) (pmo N3 O' σ' a')) (cm∘ N3 (Rτm₃ (pmo N3 O σ a)) ιΔ)
  spmoG {Γ'} {Δ'} {Γ} {Δ} ιΓ ιΔ {σ'} {σ} hσ {a'} {a} ha eΓ =
    tr N3 (cm∘ N3 (cm∘ N3 (ι▷ Γ (rx N3 (!m N3 Γ) O)) (cm∘ N3 (upm N3 ιΓ (RτD₃ Γ (rx N3 (!m N3 Γ) O))) (χm N3 {Γ = Γ'} {(rx N3 (!m N3 Γ') O')} {(rx N3 ιΓ (RτD₃ Γ (rx N3 (!m N3 Γ) O)))} eΓ))) (pmo N3 O' σ' a')) (cm∘ N3 (cm∘ N3 (VO.ιo τ O O' eO Γ) (upo N3 O' ιΓ)) (pmo N3 O' σ' a')) (cm∘ N3 (Rτm₃ (pmo N3 O σ a)) ιΔ)
      (wL N3 (cm∘ N3 (ι▷ Γ (rx N3 (!m N3 Γ) O)) (cm∘ N3 (upm N3 ιΓ (RτD₃ Γ (rx N3 (!m N3 Γ) O))) (χm N3 {Γ = Γ'} {(rx N3 (!m N3 Γ') O')} {(rx N3 ιΓ (RτD₃ Γ (rx N3 (!m N3 Γ) O)))} eΓ))) (cm∘ N3 (VO.ιo τ O O' eO Γ) (upo N3 O' ιΓ)) (pmo N3 O' σ' a') (Lo ιΓ eΓ))
      (tr N3 (cm∘ N3 (cm∘ N3 (VO.ιo τ O O' eO Γ) (upo N3 O' ιΓ)) (pmo N3 O' σ' a')) (cm∘ N3 (VO.ιo τ O O' eO Γ) (cm∘ N3 (upo N3 O' ιΓ) (pmo N3 O' σ' a'))) (cm∘ N3 (Rτm₃ (pmo N3 O σ a)) ιΔ)
      (aR N3 (VO.ιo τ O O' eO Γ) (upo N3 O' ιΓ) (pmo N3 O' σ' a'))
      (tr N3 (cm∘ N3 (VO.ιo τ O O' eO Γ) (cm∘ N3 (upo N3 O' ιΓ) (pmo N3 O' σ' a'))) (cm∘ N3 (VO.ιo τ O O' eO Γ) (pmo N3 O' (cm∘ N3 ιΓ σ') a')) (cm∘ N3 (Rτm₃ (pmo N3 O σ a)) ιΔ)
      (wR N3 (VO.ιo τ O O' eO Γ) (cm∘ N3 (upo N3 O' ιΓ) (pmo N3 O' σ' a')) (pmo N3 O' (cm∘ N3 ιΓ σ') a') (upoPmo N3 {d'} O' {Δ'} {Γ'} {Rτ₃ Γ} ιΓ σ' a'))
      (tr N3 (cm∘ N3 (VO.ιo τ O O' eO Γ) (pmo N3 O' (cm∘ N3 ιΓ σ') a')) (cm∘ N3 (VO.ιo τ O O' eO Γ) (pmo N3 O' (cm∘ N3 (Rτm₃ σ) ιΔ) a')) (cm∘ N3 (Rτm₃ (pmo N3 O σ a)) ιΔ)
      (wR N3 (VO.ιo τ O O' eO Γ) (pmo N3 O' (cm∘ N3 ιΓ σ') a') (pmo N3 O' (cm∘ N3 (Rτm₃ σ) ιΔ) a') (pmoC N3 {d'} {Δ'} {Rτ₃ Γ} O' {(cm∘ N3 ιΓ σ')} {(cm∘ N3 (Rτm₃ σ) ιΔ)} hσ a'))
      (tr N3 (cm∘ N3 (VO.ιo τ O O' eO Γ) (pmo N3 O' (cm∘ N3 (Rτm₃ σ) ιΔ) a')) (cm∘ N3 (VO.ιo τ O O' eO Γ) (pmo N3 O' (cm∘ N3 (Rτm₃ σ) ιΔ) (cm∘ N3 (cm∘ N3 (AC.ιO⁻¹ τ O O' eO) (Rτm₃ a)) ιΔ))) (cm∘ N3 (Rτm₃ (pmo N3 O σ a)) ιΔ)
      (wR N3 (VO.ιo τ O O' eO Γ) (pmo N3 O' (cm∘ N3 (Rτm₃ σ) ιΔ) a') (pmo N3 O' (cm∘ N3 (Rτm₃ σ) ιΔ) (cm∘ N3 (cm∘ N3 (AC.ιO⁻¹ τ O O' eO) (Rτm₃ a)) ιΔ)) (pmoCo N3 {d'} {Δ'} {Rτ₃ Γ} O' (cm∘ N3 (Rτm₃ σ) ιΔ) {a'} {(cm∘ N3 (cm∘ N3 (AC.ιO⁻¹ τ O O' eO) (Rτm₃ a)) ιΔ)} (sy N3 (cm∘ N3 (cm∘ N3 (AC.ιO⁻¹ τ O O' eO) (Rτm₃ a)) ιΔ) a' (ιOK ιΔ {a'} {a} ha))))
      (tr N3 (cm∘ N3 (VO.ιo τ O O' eO Γ) (pmo N3 O' (cm∘ N3 (Rτm₃ σ) ιΔ) (cm∘ N3 (cm∘ N3 (AC.ιO⁻¹ τ O O' eO) (Rτm₃ a)) ιΔ))) (cm∘ N3 (VO.ιo τ O O' eO Γ) (cm∘ N3 (pmo N3 O' (Rτm₃ σ) (cm∘ N3 (AC.ιO⁻¹ τ O O' eO) (Rτm₃ a))) ιΔ)) (cm∘ N3 (Rτm₃ (pmo N3 O σ a)) ιΔ)
      (wR N3 (VO.ιo τ O O' eO Γ) (pmo N3 O' (cm∘ N3 (Rτm₃ σ) ιΔ) (cm∘ N3 (cm∘ N3 (AC.ιO⁻¹ τ O O' eO) (Rτm₃ a)) ιΔ)) (cm∘ N3 (pmo N3 O' (Rτm₃ σ) (cm∘ N3 (AC.ιO⁻¹ τ O O' eO) (Rτm₃ a))) ιΔ) (sy N3 (cm∘ N3 (pmo N3 O' (Rτm₃ σ) (cm∘ N3 (AC.ιO⁻¹ τ O O' eO) (Rτm₃ a))) ιΔ) (pmo N3 O' (cm∘ N3 (Rτm₃ σ) ιΔ) (cm∘ N3 (cm∘ N3 (AC.ιO⁻¹ τ O O' eO) (Rτm₃ a)) ιΔ)) (pmo∘ N3 {d'} {Δ'} {Rτ₃ Δ} {Rτ₃ Γ} O' (Rτm₃ σ) (cm∘ N3 (AC.ιO⁻¹ τ O O' eO) (Rτm₃ a)) ιΔ)))
      (tr N3 (cm∘ N3 (VO.ιo τ O O' eO Γ) (cm∘ N3 (pmo N3 O' (Rτm₃ σ) (cm∘ N3 (AC.ιO⁻¹ τ O O' eO) (Rτm₃ a))) ιΔ)) (cm∘ N3 (cm∘ N3 (VO.ιo τ O O' eO Γ) (pmo N3 O' (Rτm₃ σ) (cm∘ N3 (AC.ιO⁻¹ τ O O' eO) (Rτm₃ a)))) ιΔ) (cm∘ N3 (Rτm₃ (pmo N3 O σ a)) ιΔ)
      (aL N3 (VO.ιo τ O O' eO Γ) (pmo N3 O' (Rτm₃ σ) (cm∘ N3 (AC.ιO⁻¹ τ O O' eO) (Rτm₃ a))) ιΔ)
      (wL N3 (cm∘ N3 (VO.ιo τ O O' eO Γ) (pmo N3 O' (Rτm₃ σ) (cm∘ N3 (AC.ιO⁻¹ τ O O' eO) (Rτm₃ a)))) (Rτm₃ (pmo N3 O σ a)) ιΔ (sy N3 (Rτm₃ (pmo N3 O σ a)) (cm∘ N3 (VO.ιo τ O O' eO Γ) (pmo N3 O' (Rτm₃ σ) (cm∘ N3 (AC.ιO⁻¹ τ O O' eO) (Rτm₃ a)))) (RT4.rpmo τ O O' eO {Δ} {Γ} σ a)))))))))
