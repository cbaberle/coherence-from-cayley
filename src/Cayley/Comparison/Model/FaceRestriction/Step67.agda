{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- In a context extended by an object, the new object variable over the face
-- is the restricted one, and so is a weakened object if the object was.
--
-- Over model data O, H, O′, H′ with eO, any ι : Γ′ → Rτ Γ, and any name
-- v of the recursion's ▷o step at ι, spelled as FaceRestriction.Step54.CompG
-- spells its ιΘₖ (p : v ≡ᵉ that step; FaceRestriction.Step65's tm₁–tm₃ at
-- CompG's names):
--
--   hzM      ModelX's oz′ against oz along v (FaceRestriction.Step66.oozG);
--   hsM hx   ModelX's oso x′ against oso x along v, from x′ against x
--            along ι (FaceRestriction.Step47.oosG);
--   XS.xs₁–xs₃  CompM's generic triple's objects are ModelX's oso/oz
--            terms: reflᵉ at a variable level (at K = 3 the same comparison
--            normalises the maps: over 20 GB);
--   trXX     an object relation moved along outer paths of its objects.
--
-- The object lemmas spell the ▷o context and its composites' implicit
-- contexts as ext …, and objects as upm / cm∘ wkm; CompG spells them
-- with ModelX's ▷oᴹ, ozM, osoM.  Here the two spellings meet at
-- variable contexts, where they agree by one δ-step: at the generic
-- triple's concrete contexts each such meeting re-normalised the
-- contexts (several seconds per meeting at depth 3, and the composites'
-- objects over 20 GB).
------------------------------------------------------------------------

module Cayley.Comparison.Model.FaceRestriction.Step67 where

open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; suc ; Thᵉ ; _≡ᵉ_ ; reflᵉ)
open import Cayley.Comparison.Model.Contexts using (CTw ; DTw)
open import Cayley.Comparison.Model.Terms using (ε ; ext)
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
open import Cayley.Comparison.Model.FaceRestriction.Step12 using (module CX)
open import Cayley.Comparison.Model.FaceRestriction.Step45 using (module CtxStep)
open import Cayley.Comparison.Model.FaceRestriction.Step47 using (module SubG)
open import Cayley.Comparison.Model.FaceRestriction.Step66 using (module OozG)
open import Cayley.Comparison.Model.FaceRestriction.Step65 using (trιR)

-- The generic triple's objects in ModelX's spelling, at a variable
-- level (where both sides are stuck after the δ-steps, so the
-- comparison is cheap; at K = 3 the same comparison normalises the
-- maps and exhausted 20 GB).
module XS {k d : ℕᵉ} (O : DTw k (ε k {d})) (H : DTw k (prod k (ext k (ε k) O) (ext k (ε k) O))) where

  xs₃ : CompM.x₃ O H ≡ᵉ ModelX.ozM O H {ModelX._▷oᴹ O H (ModelX._▷oᴹ O H (ModelX.εᴹ O H))}
  xs₃ = reflᵉ

  xs₂ : CompM.x₂ O H ≡ᵉ ModelX.osoM O H {ModelX._▷oᴹ O H (ModelX._▷oᴹ O H (ModelX.εᴹ O H))} (ModelX.ozM O H {ModelX._▷oᴹ O H (ModelX.εᴹ O H)})
  xs₂ = reflᵉ

  xs₁ : CompM.x₁ O H ≡ᵉ ModelX.osoM O H {ModelX._▷oᴹ O H (ModelX._▷oᴹ O H (ModelX.εᴹ O H))} (ModelX.osoM O H {ModelX._▷oᴹ O H (ModelX.εᴹ O H)} (ModelX.ozM O H {ModelX.εᴹ O H}))
  xs₁ = reflᵉ

-- An object relation moved along outer paths of its two objects.
trXX : {d d' : ℕᵉ} (τ : Thᵉ (suc d') (suc d)) {Θ' 𝕆' : CTw N3 d'} {Θ 𝕆 : CTw N3 d}
       (χ : CMap N3 𝕆' (Restr.Rτ₃ τ 𝕆)) (ι : CMap N3 Θ' (Restr.Rτ₃ τ Θ))
       (w' W' : CMap N3 Θ' 𝕆') (w W : CMap N3 Θ 𝕆)
     → w' ≡ᵉ W' → w ≡ᵉ W
     → Seq N3 (cm∘ N3 χ W') (cm∘ N3 (Restr.Rτm₃ τ W) ι) → Seq N3 (cm∘ N3 χ w') (cm∘ N3 (Restr.Rτm₃ τ w) ι)
trXX τ χ ι w' .w' w .w reflᵉ reflᵉ q = q

module LvM {d d' : ℕᵉ} (τ : Thᵉ (suc d') (suc d))
  (O : DTw N3 (ε N3 {d})) (H : DTw N3 (prod N3 (ext N3 (ε N3) O) (ext N3 (ε N3) O)))
  (O' : DTw N3 (ε N3 {d'})) (H' : DTw N3 (prod N3 (ext N3 (ε N3) O') (ext N3 (ε N3) O')))
  (eO : Cv N3 (ε N3 {d'}) O' (rx N3 (RP.ιε₃ τ) (Restr.RτD₃ τ (ε N3) O)))
  {Γ' : CTw N3 d'} {Γ : CTw N3 d} (ι : CMap N3 Γ' (Restr.Rτ₃ τ Γ))
  (v : CMap N3 (ModelX._▷oᴹ O' H' Γ') (Restr.Rτ₃ τ (ModelX._▷oᴹ O H Γ)))
  (p : v ≡ᵉ (cm∘ N3 (IX.ι▷ τ Γ (rx N3 (!m N3 Γ) O)) (cm∘ N3 (upm N3 ι (Restr.RτD₃ τ Γ (rx N3 (!m N3 Γ) O))) (χm N3 {Γ = Γ'} {(rx N3 (!m N3 Γ') O')} {rx N3 ι (Restr.RτD₃ τ Γ (rx N3 (!m N3 Γ) O))} (CtxStep.Obj.eAo τ O O' eO {Γ' = Γ'} {Γ = Γ} ι))))) where

  open Restr τ using (Rτ₃ ; Rτm₃ ; RτD₃)
  open RP τ using (ιε₃)
  open IX τ using (ι▷)
  open CtxStep τ using (module Obj)

  hzM : Seq N3 (cm∘ N3 (CX.χ𝕆 τ O O' eO) (ModelX.ozM O' H' {Γ'})) (cm∘ N3 (Rτm₃ (ModelX.ozM O H {Γ})) v)
  hzM = trιR N3 (cm∘ N3 (CX.χ𝕆 τ O O' eO) (ModelX.ozM O' H' {Γ'})) (Rτm₃ (ModelX.ozM O H {Γ})) v (cm∘ N3 (IX.ι▷ τ Γ (rx N3 (!m N3 Γ) O)) (cm∘ N3 (upm N3 ι (Restr.RτD₃ τ Γ (rx N3 (!m N3 Γ) O))) (χm N3 {Γ = Γ'} {(rx N3 (!m N3 Γ') O')} {rx N3 ι (Restr.RτD₃ τ Γ (rx N3 (!m N3 Γ) O))} (CtxStep.Obj.eAo τ O O' eO {Γ' = Γ'} {Γ = Γ} ι)))) p
             (OozG.oozG τ O O' eO {Γ'} {Γ} ι)

  hsM : {x' : CMap N3 Γ' (ext N3 (ε N3) O')} {x : CMap N3 Γ (ext N3 (ε N3) O)}
      → Seq N3 (cm∘ N3 (CX.χ𝕆 τ O O' eO) x') (cm∘ N3 (Rτm₃ x) ι)
      → Seq N3 (cm∘ N3 (CX.χ𝕆 τ O O' eO) (ModelX.osoM O' H' {Γ'} x')) (cm∘ N3 (Rτm₃ (ModelX.osoM O H {Γ} x)) v)
  hsM {x'} {x} hx =
    trιR N3 (cm∘ N3 (CX.χ𝕆 τ O O' eO) (ModelX.osoM O' H' {Γ'} x')) (Rτm₃ (ModelX.osoM O H {Γ} x)) v (cm∘ N3 (IX.ι▷ τ Γ (rx N3 (!m N3 Γ) O)) (cm∘ N3 (upm N3 ι (Restr.RτD₃ τ Γ (rx N3 (!m N3 Γ) O))) (χm N3 {Γ = Γ'} {(rx N3 (!m N3 Γ') O')} {rx N3 ι (Restr.RτD₃ τ Γ (rx N3 (!m N3 Γ) O))} (CtxStep.Obj.eAo τ O O' eO {Γ' = Γ'} {Γ = Γ} ι)))) p
         (SubG.oosG τ {Γ'} {Γ} ι {rx N3 (!m N3 Γ') O'} {rx N3 (!m N3 Γ) O} (Obj.eAo O O' eO {Γ'} {Γ} ι)
                    (CX.χ𝕆 τ O O' eO) {x'} {x} hx)
