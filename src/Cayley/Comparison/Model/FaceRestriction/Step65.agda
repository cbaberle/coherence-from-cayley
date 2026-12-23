{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- The comparison maps for the contexts of one, two, and three objects are
-- the steps of the recursion, whatever the compositions.
--
--   trιR      a named map met by its spelled form along reflᵉ, on the
--             right of a composite (FaceRestriction.Step54.trι's mirror);
--   TM.tm₁–tm₃
--             FaceRestriction.Step54.CompG's ιΘ₁–ιΘ₃ are the recursion's
--             ▷o steps at CtxStep.Obj.eAo, spelled (as
--             FaceRestriction.Step58.CR's tm₁–tm₃, but at any sections mc,
--             mc′): reflᵉ.  This is the module's whole cost, about 50 s:
--             a named map against its spelling normalises the χm skeletons
--             beneath, so it is paid here once.
------------------------------------------------------------------------

module Cayley.Comparison.Model.FaceRestriction.Step65 where

open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; suc ; Thᵉ ; _≡ᵉ_ ; reflᵉ)
open import Cayley.Comparison.Model.Contexts using (CTw ; DTw)
open import Cayley.Comparison.Model.Terms using (ε ; ext ; DSec)
open import Cayley.Comparison.Model.Reindexing using (CMap ; rx ; !m)
open import Cayley.Comparison.Model.SectionMaps using (prod)
open import Cayley.Comparison.Model.MapComposition using (cm∘ ; upm)
open import Cayley.Comparison.Model.Conversions.Base using (Cv)
open import Cayley.Comparison.Model.Conversions.Relations using (Seq)
open import Cayley.Comparison.Model.Conversions.Step25 using (χm)
open import Cayley.Comparison.Model.ClausesObjects using (module ModelX)
open import Cayley.Comparison.Model.Interpretation.Composition using (module CompM)
open import Cayley.Comparison.Model.FaceRestriction.Restriction using (module Restr)
open import Cayley.Comparison.Model.FaceRestriction.Step03 using (N3)
open import Cayley.Comparison.Model.FaceRestriction.Step11 using (module IX)
open import Cayley.Comparison.Model.FaceRestriction.Step04 using (module RP)
open import Cayley.Comparison.Model.FaceRestriction.Step45 using (module CtxStep)
open import Cayley.Comparison.Model.FaceRestriction.Step54 using (module CompG)

-- A map named once, met by its spelled form along reflᵉ, on the right.
trιR : (k : ℕᵉ) {d : ℕᵉ} {Θ Δ Ξ : CTw k d} (f : CMap k Θ Ξ) (h : CMap k Δ Ξ) (v X : CMap k Θ Δ)
     → v ≡ᵉ X → Seq k f (cm∘ k h X) → Seq k f (cm∘ k h v)
trιR k f h v .v reflᵉ q = q

module TM {d d' : ℕᵉ} (τ : Thᵉ (suc d') (suc d))
  (O : DTw N3 (ε N3 {d})) (H : DTw N3 (prod N3 (ext N3 (ε N3) O) (ext N3 (ε N3) O)))
  (mc : DSec N3 (CompM.G O H) (CompM.Hac O H))
  (O' : DTw N3 (ε N3 {d'})) (H' : DTw N3 (prod N3 (ext N3 (ε N3) O') (ext N3 (ε N3) O')))
  (mc' : DSec N3 (CompM.G O' H') (CompM.Hac O' H'))
  (eO : Cv N3 (ε N3 {d'}) O' (rx N3 (RP.ιε₃ τ) (Restr.RτD₃ τ (ε N3) O))) where

  ----------------------------------------------------------------------
  -- CompG's named maps are the canonical ▷o steps.

  tm₁ : (CompG.ιΘ₁ τ O H mc O' H' mc' eO) ≡ᵉ (cm∘ N3 (IX.ι▷ τ (ModelX.εᴹ O H) (rx N3 (!m N3 (ModelX.εᴹ O H)) O)) (cm∘ N3 (upm N3 (RP.ιε₃ τ) (Restr.RτD₃ τ (ModelX.εᴹ O H) (rx N3 (!m N3 (ModelX.εᴹ O H)) O))) (χm N3 {Γ = (ModelX.εᴹ O' H')} {(rx N3 (!m N3 (ModelX.εᴹ O' H')) O')} {rx N3 (RP.ιε₃ τ) (Restr.RτD₃ τ (ModelX.εᴹ O H) (rx N3 (!m N3 (ModelX.εᴹ O H)) O))} (CtxStep.Obj.eAo τ O O' eO {Γ' = (ModelX.εᴹ O' H')} {Γ = (ModelX.εᴹ O H)} (RP.ιε₃ τ)))))
  tm₁ = reflᵉ

  tm₂ : (CompG.ιΘ₂ τ O H mc O' H' mc' eO) ≡ᵉ (cm∘ N3 (IX.ι▷ τ (ModelX._▷oᴹ O H (ModelX.εᴹ O H)) (rx N3 (!m N3 (ModelX._▷oᴹ O H (ModelX.εᴹ O H))) O)) (cm∘ N3 (upm N3 (CompG.ιΘ₁ τ O H mc O' H' mc' eO) (Restr.RτD₃ τ (ModelX._▷oᴹ O H (ModelX.εᴹ O H)) (rx N3 (!m N3 (ModelX._▷oᴹ O H (ModelX.εᴹ O H))) O))) (χm N3 {Γ = (ModelX._▷oᴹ O' H' (ModelX.εᴹ O' H'))} {(rx N3 (!m N3 (ModelX._▷oᴹ O' H' (ModelX.εᴹ O' H'))) O')} {rx N3 (CompG.ιΘ₁ τ O H mc O' H' mc' eO) (Restr.RτD₃ τ (ModelX._▷oᴹ O H (ModelX.εᴹ O H)) (rx N3 (!m N3 (ModelX._▷oᴹ O H (ModelX.εᴹ O H))) O))} (CtxStep.Obj.eAo τ O O' eO {Γ' = (ModelX._▷oᴹ O' H' (ModelX.εᴹ O' H'))} {Γ = (ModelX._▷oᴹ O H (ModelX.εᴹ O H))} (CompG.ιΘ₁ τ O H mc O' H' mc' eO)))))
  tm₂ = reflᵉ

  tm₃ : (CompG.ιΘ₃ τ O H mc O' H' mc' eO) ≡ᵉ (cm∘ N3 (IX.ι▷ τ (ModelX._▷oᴹ O H (ModelX._▷oᴹ O H (ModelX.εᴹ O H))) (rx N3 (!m N3 (ModelX._▷oᴹ O H (ModelX._▷oᴹ O H (ModelX.εᴹ O H)))) O)) (cm∘ N3 (upm N3 (CompG.ιΘ₂ τ O H mc O' H' mc' eO) (Restr.RτD₃ τ (ModelX._▷oᴹ O H (ModelX._▷oᴹ O H (ModelX.εᴹ O H))) (rx N3 (!m N3 (ModelX._▷oᴹ O H (ModelX._▷oᴹ O H (ModelX.εᴹ O H)))) O))) (χm N3 {Γ = (ModelX._▷oᴹ O' H' (ModelX._▷oᴹ O' H' (ModelX.εᴹ O' H')))} {(rx N3 (!m N3 (ModelX._▷oᴹ O' H' (ModelX._▷oᴹ O' H' (ModelX.εᴹ O' H')))) O')} {rx N3 (CompG.ιΘ₂ τ O H mc O' H' mc' eO) (Restr.RτD₃ τ (ModelX._▷oᴹ O H (ModelX._▷oᴹ O H (ModelX.εᴹ O H))) (rx N3 (!m N3 (ModelX._▷oᴹ O H (ModelX._▷oᴹ O H (ModelX.εᴹ O H)))) O))} (CtxStep.Obj.eAo τ O O' eO {Γ' = (ModelX._▷oᴹ O' H' (ModelX._▷oᴹ O' H' (ModelX.εᴹ O' H')))} {Γ = (ModelX._▷oᴹ O H (ModelX._▷oᴹ O H (ModelX.εᴹ O H)))} (CompG.ιΘ₂ τ O H mc O' H' mc' eO)))))
  tm₃ = reflᵉ
