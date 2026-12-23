{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- The conversions of types of arrows that the hypothesis on composition
-- mentions, at the comparison maps that Step54 names.
--
-- FaceRestriction.Step54's emc is stated along the comparison map ιG of the
-- generic pair (the recursion's ▷ step along conversions eBC₀, eAB₀ of the
-- two letter types) and with a conversion eHac₀ of the section's type
-- (CompG.HBC, HAB, HHac); FaceRestriction.Step61's emc holds at any of them.
-- Here are some, over CompG's telescope and the hom hypothesis eH
-- (FaceRestriction.Step63's form; FaceRestriction.OverModelData.EHTy at
-- K = 3):
--
--   hz₁ hz₂ hz₃, hx₁₂, hx₁ hx₂
--            the generic triple's object variables and weakened objects
--            along CompG's ιΘ₁–ιΘ₃ (FaceRestriction.Step67.LvM at ιε₃, ιΘ₁,
--            ιΘ₂, along FaceRestriction.Step65's tm₁–tm₃);
--   eBC, eAB, eHac
--            FaceRestriction.Step64.GC at ιΘ₃: CompG.HBC, HAB eBC, HHac eBC
--            eAB.
------------------------------------------------------------------------

module Cayley.Comparison.Model.FaceRestriction.Step68 where

open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; suc ; Thᵉ)
open import Cayley.Comparison.Model.Contexts using (DTw)
open import Cayley.Comparison.Model.Terms using (ε ; ext ; DSec)
open import Cayley.Comparison.Model.Reindexing using (rx)
open import Cayley.Comparison.Model.SectionMaps using (prod)
open import Cayley.Comparison.Model.Conversions.Base using (Cv)
open import Cayley.Comparison.Model.ClausesObjects using (module ModelX)
open import Cayley.Comparison.Model.Interpretation.Composition using (module CompM)
open import Cayley.Comparison.Model.FaceRestriction.Restriction using (module Restr)
open import Cayley.Comparison.Model.FaceRestriction.Step03 using (N3)
open import Cayley.Comparison.Model.FaceRestriction.Step04 using (module RP)
open import Cayley.Comparison.Model.FaceRestriction.Step12 using (module CX)
open import Cayley.Comparison.Model.FaceRestriction.Step54 using (module CompG)
open import Cayley.Comparison.Model.FaceRestriction.Step65 using (module TM)
open import Cayley.Comparison.Model.FaceRestriction.Step67 using (module LvM ; module XS ; trXX)
open import Cayley.Comparison.Model.FaceRestriction.Step64 using (module GC)

module CC {d d' : ℕᵉ} (τ : Thᵉ (suc d') (suc d))
  (O : DTw N3 (ε N3 {d})) (H : DTw N3 (prod N3 (ext N3 (ε N3) O) (ext N3 (ε N3) O)))
  (mc : DSec N3 (CompM.G O H) (CompM.Hac O H))
  (O' : DTw N3 (ε N3 {d'})) (H' : DTw N3 (prod N3 (ext N3 (ε N3) O') (ext N3 (ε N3) O')))
  (mc' : DSec N3 (CompM.G O' H') (CompM.Hac O' H'))
  (eO : Cv N3 (ε N3 {d'}) O' (rx N3 (RP.ιε₃ τ) (Restr.RτD₃ τ (ε N3) O)))
  (eH : Cv N3 (prod N3 (ext N3 (ε N3) O') (ext N3 (ε N3) O'))
           (rx N3 (CX.χ τ O O' eO) (Restr.RτD₃ τ (prod N3 (ext N3 (ε N3) O) (ext N3 (ε N3) O)) H)) H') where

  open Restr τ using (RτD₃)
  open RP τ using (ιε₃)

  hz₁ : _
  hz₁ = (LvM.hzM τ O H O' H' eO {(ModelX.εᴹ O' H')} {(ModelX.εᴹ O H)} ιε₃ (CompG.ιΘ₁ τ O H mc O' H' mc' eO) (TM.tm₁ τ O H mc O' H' mc' eO))

  hz₂ : _
  hz₂ = (LvM.hzM τ O H O' H' eO {(ModelX._▷oᴹ O' H' (ModelX.εᴹ O' H'))} {(ModelX._▷oᴹ O H (ModelX.εᴹ O H))} (CompG.ιΘ₁ τ O H mc O' H' mc' eO) (CompG.ιΘ₂ τ O H mc O' H' mc' eO) (TM.tm₂ τ O H mc O' H' mc' eO))

  hx₁₂ : _
  hx₁₂ = (LvM.hsM τ O H O' H' eO {(ModelX._▷oᴹ O' H' (ModelX.εᴹ O' H'))} {(ModelX._▷oᴹ O H (ModelX.εᴹ O H))} (CompG.ιΘ₁ τ O H mc O' H' mc' eO) (CompG.ιΘ₂ τ O H mc O' H' mc' eO) (TM.tm₂ τ O H mc O' H' mc' eO) {(ModelX.ozM O' H' {(ModelX.εᴹ O' H')})} {(ModelX.ozM O H {(ModelX.εᴹ O H)})} hz₁)

  hz₃ : _
  hz₃ = (LvM.hzM τ O H O' H' eO {(ModelX._▷oᴹ O' H' (ModelX._▷oᴹ O' H' (ModelX.εᴹ O' H')))} {(ModelX._▷oᴹ O H (ModelX._▷oᴹ O H (ModelX.εᴹ O H)))} (CompG.ιΘ₂ τ O H mc O' H' mc' eO) (CompG.ιΘ₃ τ O H mc O' H' mc' eO) (TM.tm₃ τ O H mc O' H' mc' eO))

  hx₁ : _
  hx₁ = (LvM.hsM τ O H O' H' eO {(ModelX._▷oᴹ O' H' (ModelX._▷oᴹ O' H' (ModelX.εᴹ O' H')))} {(ModelX._▷oᴹ O H (ModelX._▷oᴹ O H (ModelX.εᴹ O H)))} (CompG.ιΘ₂ τ O H mc O' H' mc' eO) (CompG.ιΘ₃ τ O H mc O' H' mc' eO) (TM.tm₃ τ O H mc O' H' mc' eO) {(ModelX.osoM O' H' {(ModelX._▷oᴹ O' H' (ModelX.εᴹ O' H'))} (ModelX.ozM O' H' {(ModelX.εᴹ O' H')}))} {(ModelX.osoM O H {(ModelX._▷oᴹ O H (ModelX.εᴹ O H))} (ModelX.ozM O H {(ModelX.εᴹ O H)}))} hx₁₂)

  hx₂ : _
  hx₂ = (LvM.hsM τ O H O' H' eO {(ModelX._▷oᴹ O' H' (ModelX._▷oᴹ O' H' (ModelX.εᴹ O' H')))} {(ModelX._▷oᴹ O H (ModelX._▷oᴹ O H (ModelX.εᴹ O H)))} (CompG.ιΘ₂ τ O H mc O' H' mc' eO) (CompG.ιΘ₃ τ O H mc O' H' mc' eO) (TM.tm₃ τ O H mc O' H' mc' eO) {(ModelX.ozM O' H' {(ModelX._▷oᴹ O' H' (ModelX.εᴹ O' H'))})} {(ModelX.ozM O H {(ModelX._▷oᴹ O H (ModelX.εᴹ O H))})} hz₂)

  -- The same at CompM's objects (FaceRestriction.Step67.XS, at K = 3 by instance).
  cx₁ : _
  cx₁ = (trXX τ (CX.χ𝕆 τ O O' eO) (CompG.ιΘ₃ τ O H mc O' H' mc' eO) (CompM.x₁ O' H') (ModelX.osoM O' H' {(ModelX._▷oᴹ O' H' (ModelX._▷oᴹ O' H' (ModelX.εᴹ O' H')))} (ModelX.osoM O' H' {(ModelX._▷oᴹ O' H' (ModelX.εᴹ O' H'))} (ModelX.ozM O' H' {(ModelX.εᴹ O' H')}))) (CompM.x₁ O H) (ModelX.osoM O H {(ModelX._▷oᴹ O H (ModelX._▷oᴹ O H (ModelX.εᴹ O H)))} (ModelX.osoM O H {(ModelX._▷oᴹ O H (ModelX.εᴹ O H))} (ModelX.ozM O H {(ModelX.εᴹ O H)}))) (XS.xs₁ O' H') (XS.xs₁ O H) hx₁)

  cx₂ : _
  cx₂ = (trXX τ (CX.χ𝕆 τ O O' eO) (CompG.ιΘ₃ τ O H mc O' H' mc' eO) (CompM.x₂ O' H') (ModelX.osoM O' H' {(ModelX._▷oᴹ O' H' (ModelX._▷oᴹ O' H' (ModelX.εᴹ O' H')))} (ModelX.ozM O' H' {(ModelX._▷oᴹ O' H' (ModelX.εᴹ O' H'))})) (CompM.x₂ O H) (ModelX.osoM O H {(ModelX._▷oᴹ O H (ModelX._▷oᴹ O H (ModelX.εᴹ O H)))} (ModelX.ozM O H {(ModelX._▷oᴹ O H (ModelX.εᴹ O H))})) (XS.xs₂ O' H') (XS.xs₂ O H) hx₂)

  cx₃ : _
  cx₃ = (trXX τ (CX.χ𝕆 τ O O' eO) (CompG.ιΘ₃ τ O H mc O' H' mc' eO) (CompM.x₃ O' H') (ModelX.ozM O' H' {(ModelX._▷oᴹ O' H' (ModelX._▷oᴹ O' H' (ModelX.εᴹ O' H')))}) (CompM.x₃ O H) (ModelX.ozM O H {(ModelX._▷oᴹ O H (ModelX._▷oᴹ O H (ModelX.εᴹ O H)))}) (XS.xs₃ O' H') (XS.xs₃ O H) hz₃)

  eBC : CompG.HBC τ O H mc O' H' mc' eO
  eBC = GC.cBC τ O H O' H' eO eH (CompG.ιΘ₃ τ O H mc O' H' mc' eO) cx₁ cx₂ cx₃

  eAB : CompG.HAB τ O H mc O' H' mc' eO eBC
  eAB = GC.cAB τ O H O' H' eO eH (CompG.ιΘ₃ τ O H mc O' H' mc' eO) cx₁ cx₂ cx₃

  eHac : CompG.HHac τ O H mc O' H' mc' eO eBC eAB
  eHac = GC.cHac τ O H O' H' eO eH (CompG.ιΘ₃ τ O H mc O' H' mc' eO) cx₁ cx₂ cx₃
