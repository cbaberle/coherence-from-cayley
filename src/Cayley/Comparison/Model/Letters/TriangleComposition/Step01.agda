{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- The three laws that the interpretation asks for, congruence and naturality
-- of composition and naturality of J, restated over abstract object and
-- arrow types.
--
-- At a concrete arrow type the two spellings of these laws would be compared
-- by unfolding the labels, which exhausts the memory.
--
--   substL    transport of a statement about a section along an outer
--             equation;
--   JNok      naturality of J (Conversions.Main's JNᴹ) at the type that the
--             interpretation states;
--   compCok, compNok
--             FromSection's compC and compN likewise, for the composition
--             from any section mc.
------------------------------------------------------------------------

module Cayley.Comparison.Model.Letters.TriangleComposition.Step01 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; _≡ᵉ_ ; reflᵉ)
open import Cayley.Comparison.Model.Contexts using (DTw)
open import Cayley.Comparison.Model.Interpretation.Composition using (module CompM)
open import Cayley.Comparison.Model.Terms using (ε ; ext)
open import Cayley.Comparison.Model.SectionMaps using (prod)
open import Cayley.Comparison.Model.Interpretation.Base using (module IntM)
open import Cayley.Comparison.Model.Conversions.Main using (module ModelConvJN)

-- Transport of a statement about a section along an outer equation.
substL : {X : SSet} (F : X → SSet₁) {w w' : X} → w ≡ᵉ w' → F w' → F w
substL F reflᵉ p = p

-- JNᴹ at any Reedy graph, at IntM's own type (checked over abstract
-- towers; at a concrete tower the two spellings of its type are
-- compared through Teq, which unfolds the labels).
JNok : {K d : ℕᵉ} (O : DTw K (ε K {d})) (H : DTw K (prod K (ext K (ε K) O) (ext K (ε K) O))) → IntM.JNTy O H
JNok O H = ModelConvJN.JNᴹ O H

compCok : {K d : ℕᵉ} (O : DTw K (ε K {d})) (H : DTw K (prod K (ext K (ε K) O) (ext K (ε K) O)))
          (mc : IntM.Tmᴹ O H (CompM.G O H) (CompM.Hac O H)) → IntM.CompCTy O H (CompM.FromSection.comp O H mc)
compCok O H mc = CompM.FromSection.compC O H mc

compNok : {K d : ℕᵉ} (O : DTw K (ε K {d})) (H : DTw K (prod K (ext K (ε K) O) (ext K (ε K) O)))
          (mc : IntM.Tmᴹ O H (CompM.G O H) (CompM.Hac O H)) → IntM.CompNTy O H (CompM.FromSection.comp O H mc)
compNok O H mc = CompM.FromSection.compN O H mc
