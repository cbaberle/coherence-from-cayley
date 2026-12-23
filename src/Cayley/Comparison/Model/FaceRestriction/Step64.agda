{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- The three conversions of types of arrows that the hypothesis on
-- composition mentions, over any comparison of the contexts of three
-- objects.
--
-- Over any ι : Θ₃′ → Rτ Θ₃ (Interpretation.Composition.CompM's generic
-- triple) and relations hx₁ hx₂ hx₃ of the triple's objects along ι:
--
--   cBC    hom x₂ x₃, by FaceRestriction.Step63.thomG;
--   cAB    hom x₁ x₂ [wk], by FaceRestriction.Step46.t[]G along
--          FaceRestriction.Step47.swkG at the ▷ step along cBC;
--   cHac   hom x₁ x₃ [wk ∘ wk], by t[]G along FaceRestriction.Step47.s∘G of
--          two swkG squares,
--
-- at FaceRestriction.Step54.CompG's HBC, HAB, HHac with ι in place of
-- CompG's ιΘ₃ (the same text), so that at ι := ιΘ₃ they are CompG's types.
------------------------------------------------------------------------

module Cayley.Comparison.Model.FaceRestriction.Step64 where

open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; suc ; Thᵉ)
open import Cayley.Comparison.Model.Contexts using (DTw)
open import Cayley.Comparison.Model.Terms using (ε ; ext)
open import Cayley.Comparison.Model.Reindexing using (CMap ; rx)
open import Cayley.Comparison.Model.SectionMaps using (prod ; pr)
open import Cayley.Comparison.Model.Substitution using (wkm)
open import Cayley.Comparison.Model.MapComposition using (cm∘ ; upm)
open import Cayley.Comparison.Model.Conversions.Base using (Cv)
open import Cayley.Comparison.Model.Conversions.Relations using (Seq)
open import Cayley.Comparison.Model.Conversions.Step25 using (χm)
open import Cayley.Comparison.Model.Interpretation.Composition using (module CompM)
open import Cayley.Comparison.Model.FaceRestriction.Restriction using (module Restr)
open import Cayley.Comparison.Model.FaceRestriction.Step03 using (N3)
open import Cayley.Comparison.Model.FaceRestriction.Step11 using (module IX)
open import Cayley.Comparison.Model.FaceRestriction.Step04 using (module RP)
open import Cayley.Comparison.Model.FaceRestriction.Step12 using (module CX)
open import Cayley.Comparison.Model.FaceRestriction.Step46 using (module TyG)
open import Cayley.Comparison.Model.FaceRestriction.Step47 using (module SubG)
open import Cayley.Comparison.Model.FaceRestriction.Step63 using (module HomG)

module GC {d d' : ℕᵉ} (τ : Thᵉ (suc d') (suc d))
  (O : DTw N3 (ε N3 {d})) (H : DTw N3 (prod N3 (ext N3 (ε N3) O) (ext N3 (ε N3) O)))
  (O' : DTw N3 (ε N3 {d'})) (H' : DTw N3 (prod N3 (ext N3 (ε N3) O') (ext N3 (ε N3) O')))
  (eO : Cv N3 (ε N3 {d'}) O' (rx N3 (RP.ιε₃ τ) (Restr.RτD₃ τ (ε N3) O)))
  (eH : Cv N3 (prod N3 (ext N3 (ε N3) O') (ext N3 (ε N3) O'))
           (rx N3 (CX.χ τ O O' eO) (Restr.RτD₃ τ (prod N3 (ext N3 (ε N3) O) (ext N3 (ε N3) O)) H)) H')
  (ι : CMap N3 (CompM.Θ₃ O' H') (Restr.Rτ₃ τ (CompM.Θ₃ O H)))
  (hx₁ : Seq N3 (cm∘ N3 (CX.χ𝕆 τ O O' eO) (CompM.x₁ O' H')) (cm∘ N3 (Restr.Rτm₃ τ (CompM.x₁ O H)) ι))
  (hx₂ : Seq N3 (cm∘ N3 (CX.χ𝕆 τ O O' eO) (CompM.x₂ O' H')) (cm∘ N3 (Restr.Rτm₃ τ (CompM.x₂ O H)) ι))
  (hx₃ : Seq N3 (cm∘ N3 (CX.χ𝕆 τ O O' eO) (CompM.x₃ O' H')) (cm∘ N3 (Restr.Rτm₃ τ (CompM.x₃ O H)) ι)) where

  open Restr τ using (Rτ₃ ; Rτm₃ ; RτD₃)
  open RP τ using (ιε₃)
  open IX τ using (ι▷)
  open TyG τ using (t[]G)

  cBC : Cv N3 (CompM.Θ₃ O' H') (CompM.Hbc O' H') (rx N3 ι (RτD₃ (CompM.Θ₃ O H) (CompM.Hbc O H)))
  cBC = (HomG.thomG τ O O' eO H H' eH {CompM.Θ₃ O' H'} {CompM.Θ₃ O H} ι {CompM.x₂ O' H'} {CompM.x₂ O H} hx₂ {CompM.x₃ O' H'} {CompM.x₃ O H} hx₃)

  cAB : Cv N3 (CompM.G₁ O' H') (CompM.Hab O' H') (rx N3 (cm∘ N3 (ι▷ (CompM.Θ₃ O H) (CompM.Hbc O H)) (cm∘ N3 (upm N3 ι (RτD₃ (CompM.Θ₃ O H) (CompM.Hbc O H))) (χm N3 {Γ = (CompM.Θ₃ O' H')} {(CompM.Hbc O' H')} {(rx N3 ι (RτD₃ (CompM.Θ₃ O H) (CompM.Hbc O H)))} cBC))) (RτD₃ (CompM.G₁ O H) (CompM.Hab O H)))
  cAB = t[]G {CompM.Θ₃ O' H'} {CompM.G₁ O' H'} {CompM.Θ₃ O H} {CompM.G₁ O H} ι (cm∘ N3 (ι▷ (CompM.Θ₃ O H) (CompM.Hbc O H)) (cm∘ N3 (upm N3 ι (RτD₃ (CompM.Θ₃ O H) (CompM.Hbc O H))) (χm N3 {Γ = (CompM.Θ₃ O' H')} {(CompM.Hbc O' H')} {(rx N3 ι (RτD₃ (CompM.Θ₃ O H) (CompM.Hbc O H)))} cBC)))
             {rx N3 (pr N3 (CompM.x₁ O' H') (CompM.x₂ O' H')) H'} {rx N3 (pr N3 (CompM.x₁ O H) (CompM.x₂ O H)) H}
             (HomG.thomG τ O O' eO H H' eH {CompM.Θ₃ O' H'} {CompM.Θ₃ O H} ι {CompM.x₁ O' H'} {CompM.x₁ O H} hx₁ {CompM.x₂ O' H'} {CompM.x₂ O H} hx₂)
             {(wkm N3 (CompM.Θ₃ O' H') (CompM.Hbc O' H'))} {(wkm N3 (CompM.Θ₃ O H) (CompM.Hbc O H))} (SubG.swkG τ {CompM.Θ₃ O' H'} {CompM.Θ₃ O H} ι {CompM.Hbc O' H'} {CompM.Hbc O H} cBC)

  cHac : Cv N3 (CompM.G O' H') (CompM.Hac O' H') (rx N3 (cm∘ N3 (ι▷ (CompM.G₁ O H) (CompM.Hab O H)) (cm∘ N3 (upm N3 (cm∘ N3 (ι▷ (CompM.Θ₃ O H) (CompM.Hbc O H)) (cm∘ N3 (upm N3 ι (RτD₃ (CompM.Θ₃ O H) (CompM.Hbc O H))) (χm N3 {Γ = (CompM.Θ₃ O' H')} {(CompM.Hbc O' H')} {(rx N3 ι (RτD₃ (CompM.Θ₃ O H) (CompM.Hbc O H)))} cBC))) (RτD₃ (CompM.G₁ O H) (CompM.Hab O H))) (χm N3 {Γ = (CompM.G₁ O' H')} {(CompM.Hab O' H')} {(rx N3 (cm∘ N3 (ι▷ (CompM.Θ₃ O H) (CompM.Hbc O H)) (cm∘ N3 (upm N3 ι (RτD₃ (CompM.Θ₃ O H) (CompM.Hbc O H))) (χm N3 {Γ = (CompM.Θ₃ O' H')} {(CompM.Hbc O' H')} {(rx N3 ι (RτD₃ (CompM.Θ₃ O H) (CompM.Hbc O H)))} cBC))) (RτD₃ (CompM.G₁ O H) (CompM.Hab O H)))} cAB))) (RτD₃ (CompM.G O H) (CompM.Hac O H)))
  cHac = t[]G {CompM.Θ₃ O' H'} {CompM.G O' H'} {CompM.Θ₃ O H} {CompM.G O H} ι (cm∘ N3 (ι▷ (CompM.G₁ O H) (CompM.Hab O H)) (cm∘ N3 (upm N3 (cm∘ N3 (ι▷ (CompM.Θ₃ O H) (CompM.Hbc O H)) (cm∘ N3 (upm N3 ι (RτD₃ (CompM.Θ₃ O H) (CompM.Hbc O H))) (χm N3 {Γ = (CompM.Θ₃ O' H')} {(CompM.Hbc O' H')} {(rx N3 ι (RτD₃ (CompM.Θ₃ O H) (CompM.Hbc O H)))} cBC))) (RτD₃ (CompM.G₁ O H) (CompM.Hab O H))) (χm N3 {Γ = (CompM.G₁ O' H')} {(CompM.Hab O' H')} {(rx N3 (cm∘ N3 (ι▷ (CompM.Θ₃ O H) (CompM.Hbc O H)) (cm∘ N3 (upm N3 ι (RτD₃ (CompM.Θ₃ O H) (CompM.Hbc O H))) (χm N3 {Γ = (CompM.Θ₃ O' H')} {(CompM.Hbc O' H')} {(rx N3 ι (RτD₃ (CompM.Θ₃ O H) (CompM.Hbc O H)))} cBC))) (RτD₃ (CompM.G₁ O H) (CompM.Hab O H)))} cAB)))
              {rx N3 (pr N3 (CompM.x₁ O' H') (CompM.x₃ O' H')) H'} {rx N3 (pr N3 (CompM.x₁ O H) (CompM.x₃ O H)) H}
              (HomG.thomG τ O O' eO H H' eH {CompM.Θ₃ O' H'} {CompM.Θ₃ O H} ι {CompM.x₁ O' H'} {CompM.x₁ O H} hx₁ {CompM.x₃ O' H'} {CompM.x₃ O H} hx₃)
              {cm∘ N3 (wkm N3 (CompM.Θ₃ O' H') (CompM.Hbc O' H')) (wkm N3 (CompM.G₁ O' H') (CompM.Hab O' H'))} {cm∘ N3 (wkm N3 (CompM.Θ₃ O H) (CompM.Hbc O H)) (wkm N3 (CompM.G₁ O H) (CompM.Hab O H))}
              (SubG.s∘G τ {CompM.Θ₃ O' H'} {CompM.G₁ O' H'} {CompM.G O' H'} {CompM.Θ₃ O H} {CompM.G₁ O H} {CompM.G O H}
                        ι (cm∘ N3 (ι▷ (CompM.Θ₃ O H) (CompM.Hbc O H)) (cm∘ N3 (upm N3 ι (RτD₃ (CompM.Θ₃ O H) (CompM.Hbc O H))) (χm N3 {Γ = (CompM.Θ₃ O' H')} {(CompM.Hbc O' H')} {(rx N3 ι (RτD₃ (CompM.Θ₃ O H) (CompM.Hbc O H)))} cBC))) (cm∘ N3 (ι▷ (CompM.G₁ O H) (CompM.Hab O H)) (cm∘ N3 (upm N3 (cm∘ N3 (ι▷ (CompM.Θ₃ O H) (CompM.Hbc O H)) (cm∘ N3 (upm N3 ι (RτD₃ (CompM.Θ₃ O H) (CompM.Hbc O H))) (χm N3 {Γ = (CompM.Θ₃ O' H')} {(CompM.Hbc O' H')} {(rx N3 ι (RτD₃ (CompM.Θ₃ O H) (CompM.Hbc O H)))} cBC))) (RτD₃ (CompM.G₁ O H) (CompM.Hab O H))) (χm N3 {Γ = (CompM.G₁ O' H')} {(CompM.Hab O' H')} {(rx N3 (cm∘ N3 (ι▷ (CompM.Θ₃ O H) (CompM.Hbc O H)) (cm∘ N3 (upm N3 ι (RτD₃ (CompM.Θ₃ O H) (CompM.Hbc O H))) (χm N3 {Γ = (CompM.Θ₃ O' H')} {(CompM.Hbc O' H')} {(rx N3 ι (RτD₃ (CompM.Θ₃ O H) (CompM.Hbc O H)))} cBC))) (RτD₃ (CompM.G₁ O H) (CompM.Hab O H)))} cAB))) {(wkm N3 (CompM.Θ₃ O' H') (CompM.Hbc O' H'))} {(wkm N3 (CompM.Θ₃ O H) (CompM.Hbc O H))} (SubG.swkG τ {CompM.Θ₃ O' H'} {CompM.Θ₃ O H} ι {CompM.Hbc O' H'} {CompM.Hbc O H} cBC) {(wkm N3 (CompM.G₁ O' H') (CompM.Hab O' H'))} {(wkm N3 (CompM.G₁ O H) (CompM.Hab O H))} (SubG.swkG τ {CompM.G₁ O' H'} {CompM.G₁ O H} (cm∘ N3 (ι▷ (CompM.Θ₃ O H) (CompM.Hbc O H)) (cm∘ N3 (upm N3 ι (RτD₃ (CompM.Θ₃ O H) (CompM.Hbc O H))) (χm N3 {Γ = (CompM.Θ₃ O' H')} {(CompM.Hbc O' H')} {(rx N3 ι (RτD₃ (CompM.Θ₃ O H) (CompM.Hbc O H)))} cBC))) {CompM.Hab O' H'} {CompM.Hab O H} cAB))
