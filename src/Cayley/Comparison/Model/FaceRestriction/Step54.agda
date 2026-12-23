{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- A composite of two terms over the face is the restricted composite, if the
-- terms are restrictions and the composition over the face is the restricted
-- composition.
--
-- Up to a coercion, comp a b c s t is mc [g a b c s t], where g classifies
-- the composable pair (Interpretation.Composition).  So the clause is
-- Step52's for substitution, along the classifying maps g′ and g, followed
-- by Step53's for coercions.  It uses two things:
--
--   hg     ιG ∘ g′ ≈s Rτm g ∘ ι: g is three object extensions and two
--          pairings: FaceRestriction.Step47's sεG, FaceRestriction.Step49's
--          spmoG three times (U1–U3), FaceRestriction.Step50's spmG twice
--          (S4, S5), the letters' relations coerced along CompM's e₁, e₂ by
--          mcoeᴹ (hs1, hs2), the pairings' type conversions
--          FaceRestriction.Step46's t[]G (eσ1, eσ2, E1);
--   emc    the hypothesis on the model data (as eO, eH): along the
--          comparison map ιG of the generic pair G = ε ▷o ▷o ▷o ▷ hom x₂ x₃
--          ▷ hom x₁ x₂ [wk],
--          coe eHac₀ mc′ ≈t (RτS mc)[ιG].
--
-- ιG is the recursion's context step (FaceRestriction.Step45, as
-- FaceRestriction.Step83 instantiates it): ▷o three times along Obj.eAo (the
-- named maps ιΘ₁, ιΘ₂, ιΘ₃), then ▷ along any conversions eBC₀, eAB₀ of the
-- two letter types; eHac₀ is any conversion of the section's type.  These
-- four and emc are Hyp's parameters, at named types (HBC, HAB, HHac, HMc: a
-- module taking them restates no spelled map, FaceRestriction.Step55).
-- Every conversion in the clause is free (the letters' eBC, eAB, the
-- composite's eAC), so it holds for whatever the recursion's thom gives.
--
-- Cost: a named comparison map met by a lemma's spelled output unfolds both
-- sides to records (S2 over 45 s); so each ιΘₖ is met by its spelled form
-- only through trι along reflᵉ (S1–S3), and every other map is spelled.  The
-- generic triple's contexts are ModelX's (εᴹ, ▷oᴹ; against CompM's copies
-- 0.4 s, against ext-spelled ones 2.7–4.3 s at depth 3), the generic pair's
-- CompM's, the maps CompM's; coercions are ModelC.coeᴹ, as CompM spells them
-- (mcoeᴹ: mcoeT restated; with coeT, the pairing steps took 15-20 s each
-- against CompM's g₁, g), and the section's reindexing enters the last
-- coercion as CompM's mcg (with tx, inside coeT's records, over 45 s).
-- Every implicit argument of a lemma is given.  Stated at a named Π-type
-- (McompTy) for the assembly.
------------------------------------------------------------------------

module Cayley.Comparison.Model.FaceRestriction.Step54 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; suc ; Thᵉ ; _≡ᵉ_ ; reflᵉ)
open import Cayley.Comparison.Model.Contexts using (CTw ; DTw)
open import Cayley.Comparison.Model.Terms using (ε ; ext ; DSec)
open import Cayley.Comparison.Model.Reindexing using (CMap ; rx ; !m)
open import Cayley.Comparison.Model.SectionMaps using (prod)
open import Cayley.Comparison.Model.Substitution using (tx)
open import Cayley.Comparison.Model.MapComposition using (cm∘ ; upm)
open import Cayley.Comparison.Model.Conversions.Base using (Cv)
open import Cayley.Comparison.Model.Conversions.Relations using (Seq ; TeqH)
open import Cayley.Comparison.Model.Conversions.Step25 using (χm)
open import Cayley.Comparison.Model.ClausesObjects using (module ModelX)
open import Cayley.Comparison.Model.Conversions.Step32 using (module ModelC)
open import Cayley.Comparison.Model.Interpretation.Composition using (module CompM)
open import Cayley.Comparison.Model.FaceRestriction.Restriction using (module Restr)
open import Cayley.Comparison.Model.FaceRestriction.Step03 using (N3)
open import Cayley.Comparison.Model.FaceRestriction.Step11 using (module IX)
open import Cayley.Comparison.Model.FaceRestriction.Step06 using (module RS)
open import Cayley.Comparison.Model.FaceRestriction.Step04 using (module RP)
open import Cayley.Comparison.Model.FaceRestriction.Step12 using (module CX)
open import Cayley.Comparison.Model.FaceRestriction.Step45 using (module CtxStep)
open import Cayley.Comparison.Model.FaceRestriction.Step46 using (module TyG)
open import Cayley.Comparison.Model.FaceRestriction.Step47 using (module SubG)
open import Cayley.Comparison.Model.FaceRestriction.Step49 using (module SubO)
open import Cayley.Comparison.Model.FaceRestriction.Step50 using (module SubP)
open import Cayley.Comparison.Model.FaceRestriction.Step52 using (module VG)
open import Cayley.Comparison.Model.FaceRestriction.Step53 using (module CoeG)

-- A comparison map named once, met by its spelled form along reflᵉ.
trι : (k : ℕᵉ) {d : ℕᵉ} {Θ Δ Γ : CTw k d} (v X : CMap k Δ Γ) (g : CMap k Θ Δ) (h : CMap k Θ Γ)
    → v ≡ᵉ X → Seq k (cm∘ k X g) h → Seq k (cm∘ k v g) h
trι k v .v g h reflᵉ q = q

module CompG {d d' : ℕᵉ} (τ : Thᵉ (suc d') (suc d))
  (O : DTw N3 (ε N3 {d})) (H : DTw N3 (prod N3 (ext N3 (ε N3) O) (ext N3 (ε N3) O)))
  (mc : DSec N3 (CompM.G O H) (CompM.Hac O H))
  (O' : DTw N3 (ε N3 {d'})) (H' : DTw N3 (prod N3 (ext N3 (ε N3) O') (ext N3 (ε N3) O')))
  (mc' : DSec N3 (CompM.G O' H') (CompM.Hac O' H'))
  (eO : Cv N3 (ε N3 {d'}) O' (rx N3 (RP.ιε₃ τ) (Restr.RτD₃ τ (ε N3) O))) where

  open Restr τ using (Rτ₃ ; Rτm₃ ; RτD₃)
  open RS τ using (RτS₃)
  open IX τ using (ι▷)
  open RP τ using (ιε₃)
  open CtxStep τ using (module Obj)
  open TyG τ using (t[]G)
  open SubG τ using (sεG)
  open SubO τ O O' eO using (spmoG)
  open SubP τ using (spmG)
  open VG τ using (m[]T)
  open CoeG τ using (mcoeT)

  -- The comparison maps of the generic triple: F5's ▷o step, three
  -- times, each one step on the previous one's name.
  ιΘ₁ : CMap N3 (ModelX._▷oᴹ O' H' (ModelX.εᴹ O' H')) (Rτ₃ (ModelX._▷oᴹ O H (ModelX.εᴹ O H)))
  ιΘ₁ = (cm∘ N3 (ι▷ (ModelX.εᴹ O H) (rx N3 (!m N3 (ModelX.εᴹ O H)) O)) (cm∘ N3 (upm N3 ιε₃ (RτD₃ (ModelX.εᴹ O H) (rx N3 (!m N3 (ModelX.εᴹ O H)) O))) (χm N3 {Γ = (ModelX.εᴹ O' H')} {(rx N3 (!m N3 (ModelX.εᴹ O' H')) O')} {(rx N3 ιε₃ (RτD₃ (ModelX.εᴹ O H) (rx N3 (!m N3 (ModelX.εᴹ O H)) O)))} (Obj.eAo O O' eO {Γ' = (ModelX.εᴹ O' H')} {Γ = (ModelX.εᴹ O H)} ιε₃))))

  ιΘ₂ : CMap N3 (ModelX._▷oᴹ O' H' (ModelX._▷oᴹ O' H' (ModelX.εᴹ O' H'))) (Rτ₃ (ModelX._▷oᴹ O H (ModelX._▷oᴹ O H (ModelX.εᴹ O H))))
  ιΘ₂ = (cm∘ N3 (ι▷ (ModelX._▷oᴹ O H (ModelX.εᴹ O H)) (rx N3 (!m N3 (ModelX._▷oᴹ O H (ModelX.εᴹ O H))) O)) (cm∘ N3 (upm N3 ιΘ₁ (RτD₃ (ModelX._▷oᴹ O H (ModelX.εᴹ O H)) (rx N3 (!m N3 (ModelX._▷oᴹ O H (ModelX.εᴹ O H))) O))) (χm N3 {Γ = (ModelX._▷oᴹ O' H' (ModelX.εᴹ O' H'))} {(rx N3 (!m N3 (ModelX._▷oᴹ O' H' (ModelX.εᴹ O' H'))) O')} {(rx N3 ιΘ₁ (RτD₃ (ModelX._▷oᴹ O H (ModelX.εᴹ O H)) (rx N3 (!m N3 (ModelX._▷oᴹ O H (ModelX.εᴹ O H))) O)))} (Obj.eAo O O' eO {Γ' = (ModelX._▷oᴹ O' H' (ModelX.εᴹ O' H'))} {Γ = (ModelX._▷oᴹ O H (ModelX.εᴹ O H))} ιΘ₁))))

  ιΘ₃ : CMap N3 (CompM.Θ₃ O' H') (Rτ₃ (CompM.Θ₃ O H))
  ιΘ₃ = (cm∘ N3 (ι▷ (ModelX._▷oᴹ O H (ModelX._▷oᴹ O H (ModelX.εᴹ O H))) (rx N3 (!m N3 (ModelX._▷oᴹ O H (ModelX._▷oᴹ O H (ModelX.εᴹ O H)))) O)) (cm∘ N3 (upm N3 ιΘ₂ (RτD₃ (ModelX._▷oᴹ O H (ModelX._▷oᴹ O H (ModelX.εᴹ O H))) (rx N3 (!m N3 (ModelX._▷oᴹ O H (ModelX._▷oᴹ O H (ModelX.εᴹ O H)))) O))) (χm N3 {Γ = (ModelX._▷oᴹ O' H' (ModelX._▷oᴹ O' H' (ModelX.εᴹ O' H')))} {(rx N3 (!m N3 (ModelX._▷oᴹ O' H' (ModelX._▷oᴹ O' H' (ModelX.εᴹ O' H')))) O')} {(rx N3 ιΘ₂ (RτD₃ (ModelX._▷oᴹ O H (ModelX._▷oᴹ O H (ModelX.εᴹ O H))) (rx N3 (!m N3 (ModelX._▷oᴹ O H (ModelX._▷oᴹ O H (ModelX.εᴹ O H)))) O)))} (Obj.eAo O O' eO {Γ' = (ModelX._▷oᴹ O' H' (ModelX._▷oᴹ O' H' (ModelX.εᴹ O' H')))} {Γ = (ModelX._▷oᴹ O H (ModelX._▷oᴹ O H (ModelX.εᴹ O H)))} ιΘ₂))))

  -- The model hypothesis, along the generic pair's comparison map ιG:
  -- ιΘ₃, then F5's ▷ step along eBC₀ and along eAB₀ (spelled).
  -- FaceRestriction.Step53's coercion clause with both coercions spelled as CompM
  -- spells them (ModelC.coeᴹ): against CompM's terms a coeT spelling
  -- unfolds both sides into coeT's records (eσ2, E1, M: 15-20 s each).
  McoeᴹTy : SSet₁
  McoeᴹTy = {Γ' : CTw N3 d'} {Γ : CTw N3 d} (ι : CMap N3 Γ' (Rτ₃ Γ))
            {A' : DTw N3 Γ'} {A : DTw N3 Γ} (eA : Cv N3 Γ' A' (rx N3 ι (RτD₃ Γ A)))
            {B' : DTw N3 Γ'} {B : DTw N3 Γ} (eB : Cv N3 Γ' B' (rx N3 ι (RτD₃ Γ B)))
            (e' : Cv N3 Γ' A' B') (e : Cv N3 Γ A B) {t' : DSec N3 Γ' A'} {t : DSec N3 Γ A}
          → TeqH N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA t' (tx N3 ι (RτD₃ Γ A) (RτS₃ Γ A t))
          → TeqH N3 {Γ = Γ'} {B'} {rx N3 ι (RτD₃ Γ B)} eB (ModelC.coeᴹ O' H' {Γ'} {A'} {B'} e' t')
                 (tx N3 ι (RτD₃ Γ B) (RτS₃ Γ B (ModelC.coeᴹ O H {Γ} {A} {B} e t)))

  mcoeᴹ : McoeᴹTy
  mcoeᴹ {Γ'} {Γ} ι {A'} {A} eA {B'} {B} eB e' e {t'} {t} ht = mcoeT {Γ'} {Γ} ι {A'} {A} eA {B'} {B} eB e' e {t'} {t} ht

  -- The model hypothesis's four parts, as named types (so that a
  -- module taking them restates no spelled comparison map).
  HBC : SSet₁
  HBC = Cv N3 (CompM.Θ₃ O' H') (CompM.Hbc O' H') (rx N3 ιΘ₃ (RτD₃ (CompM.Θ₃ O H) (CompM.Hbc O H)))

  HAB : HBC → SSet₁
  HAB eBC₀ = Cv N3 (CompM.G₁ O' H') (CompM.Hab O' H') (rx N3 (cm∘ N3 (ι▷ (CompM.Θ₃ O H) (CompM.Hbc O H)) (cm∘ N3 (upm N3 ιΘ₃ (RτD₃ (CompM.Θ₃ O H) (CompM.Hbc O H))) (χm N3 {Γ = (CompM.Θ₃ O' H')} {(CompM.Hbc O' H')} {(rx N3 ιΘ₃ (RτD₃ (CompM.Θ₃ O H) (CompM.Hbc O H)))} eBC₀))) (RτD₃ (CompM.G₁ O H) (CompM.Hab O H)))

  HHac : (eBC₀ : HBC) → HAB eBC₀ → SSet₁
  HHac eBC₀ eAB₀ = Cv N3 (CompM.G O' H') (CompM.Hac O' H') (rx N3 (cm∘ N3 (ι▷ (CompM.G₁ O H) (CompM.Hab O H)) (cm∘ N3 (upm N3 (cm∘ N3 (ι▷ (CompM.Θ₃ O H) (CompM.Hbc O H)) (cm∘ N3 (upm N3 ιΘ₃ (RτD₃ (CompM.Θ₃ O H) (CompM.Hbc O H))) (χm N3 {Γ = (CompM.Θ₃ O' H')} {(CompM.Hbc O' H')} {(rx N3 ιΘ₃ (RτD₃ (CompM.Θ₃ O H) (CompM.Hbc O H)))} eBC₀))) (RτD₃ (CompM.G₁ O H) (CompM.Hab O H))) (χm N3 {Γ = (CompM.G₁ O' H')} {(CompM.Hab O' H')} {(rx N3 (cm∘ N3 (ι▷ (CompM.Θ₃ O H) (CompM.Hbc O H)) (cm∘ N3 (upm N3 ιΘ₃ (RτD₃ (CompM.Θ₃ O H) (CompM.Hbc O H))) (χm N3 {Γ = (CompM.Θ₃ O' H')} {(CompM.Hbc O' H')} {(rx N3 ιΘ₃ (RτD₃ (CompM.Θ₃ O H) (CompM.Hbc O H)))} eBC₀))) (RτD₃ (CompM.G₁ O H) (CompM.Hab O H)))} eAB₀))) (RτD₃ (CompM.G O H) (CompM.Hac O H)))

  HMc : (eBC₀ : HBC) (eAB₀ : HAB eBC₀) → HHac eBC₀ eAB₀ → SSet
  HMc eBC₀ eAB₀ eHac₀ = (TeqH N3 {Γ = (CompM.G O' H')} {(CompM.Hac O' H')} {(rx N3 (cm∘ N3 (ι▷ (CompM.G₁ O H) (CompM.Hab O H)) (cm∘ N3 (upm N3 (cm∘ N3 (ι▷ (CompM.Θ₃ O H) (CompM.Hbc O H)) (cm∘ N3 (upm N3 ιΘ₃ (RτD₃ (CompM.Θ₃ O H) (CompM.Hbc O H))) (χm N3 {Γ = (CompM.Θ₃ O' H')} {(CompM.Hbc O' H')} {(rx N3 ιΘ₃ (RτD₃ (CompM.Θ₃ O H) (CompM.Hbc O H)))} eBC₀))) (RτD₃ (CompM.G₁ O H) (CompM.Hab O H))) (χm N3 {Γ = (CompM.G₁ O' H')} {(CompM.Hab O' H')} {(rx N3 (cm∘ N3 (ι▷ (CompM.Θ₃ O H) (CompM.Hbc O H)) (cm∘ N3 (upm N3 ιΘ₃ (RτD₃ (CompM.Θ₃ O H) (CompM.Hbc O H))) (χm N3 {Γ = (CompM.Θ₃ O' H')} {(CompM.Hbc O' H')} {(rx N3 ιΘ₃ (RτD₃ (CompM.Θ₃ O H) (CompM.Hbc O H)))} eBC₀))) (RτD₃ (CompM.G₁ O H) (CompM.Hab O H)))} eAB₀))) (RτD₃ (CompM.G O H) (CompM.Hac O H)))} eHac₀ mc' (tx N3 (cm∘ N3 (ι▷ (CompM.G₁ O H) (CompM.Hab O H)) (cm∘ N3 (upm N3 (cm∘ N3 (ι▷ (CompM.Θ₃ O H) (CompM.Hbc O H)) (cm∘ N3 (upm N3 ιΘ₃ (RτD₃ (CompM.Θ₃ O H) (CompM.Hbc O H))) (χm N3 {Γ = (CompM.Θ₃ O' H')} {(CompM.Hbc O' H')} {(rx N3 ιΘ₃ (RτD₃ (CompM.Θ₃ O H) (CompM.Hbc O H)))} eBC₀))) (RτD₃ (CompM.G₁ O H) (CompM.Hab O H))) (χm N3 {Γ = (CompM.G₁ O' H')} {(CompM.Hab O' H')} {(rx N3 (cm∘ N3 (ι▷ (CompM.Θ₃ O H) (CompM.Hbc O H)) (cm∘ N3 (upm N3 ιΘ₃ (RτD₃ (CompM.Θ₃ O H) (CompM.Hbc O H))) (χm N3 {Γ = (CompM.Θ₃ O' H')} {(CompM.Hbc O' H')} {(rx N3 ιΘ₃ (RτD₃ (CompM.Θ₃ O H) (CompM.Hbc O H)))} eBC₀))) (RτD₃ (CompM.G₁ O H) (CompM.Hab O H)))} eAB₀))) (RτD₃ (CompM.G O H) (CompM.Hac O H)) (RτS₃ (CompM.G O H) (CompM.Hac O H) mc)))

  module Hyp (eBC₀ : HBC) (eAB₀ : HAB eBC₀) (eHac₀ : HHac eBC₀ eAB₀) (emc : HMc eBC₀ eAB₀ eHac₀) where
    ----------------------------------------------------------------------
    -- The steps, each its own definition, types inferred.

    module Steps
      {Γ' : CTw N3 d'} {Γ : CTw N3 d} (ι : CMap N3 Γ' (Rτ₃ Γ))
      {a' b' c' : CMap N3 Γ' (ext N3 (ε N3 {d'}) O')} {a b c : CMap N3 Γ (ext N3 (ε N3 {d}) O)}
      (ha : Seq N3 (cm∘ N3 (CX.χ𝕆 τ O O' eO) a') (cm∘ N3 (Rτm₃ a) ι)) (hb : Seq N3 (cm∘ N3 (CX.χ𝕆 τ O O' eO) b') (cm∘ N3 (Rτm₃ b) ι)) (hc : Seq N3 (cm∘ N3 (CX.χ𝕆 τ O O' eO) c') (cm∘ N3 (Rτm₃ c) ι))
      {s' : DSec N3 Γ' (ModelX.homM O' H' {Γ'} b' c')} {s : DSec N3 Γ (ModelX.homM O H {Γ} b c)}
      (eBC : Cv N3 Γ' (ModelX.homM O' H' {Γ'} b' c') (rx N3 ι (RτD₃ Γ (ModelX.homM O H {Γ} b c))))
      (hs : (TeqH N3 {Γ = Γ'} {(ModelX.homM O' H' {Γ'} b' c')} {(rx N3 ι (RτD₃ Γ (ModelX.homM O H {Γ} b c)))} eBC s' (tx N3 ι (RτD₃ Γ (ModelX.homM O H {Γ} b c)) (RτS₃ Γ (ModelX.homM O H {Γ} b c) s))))
      {t' : DSec N3 Γ' (ModelX.homM O' H' {Γ'} a' b')} {t : DSec N3 Γ (ModelX.homM O H {Γ} a b)}
      (eAB : Cv N3 Γ' (ModelX.homM O' H' {Γ'} a' b') (rx N3 ι (RτD₃ Γ (ModelX.homM O H {Γ} a b))))
      (ht : (TeqH N3 {Γ = Γ'} {(ModelX.homM O' H' {Γ'} a' b')} {(rx N3 ι (RτD₃ Γ (ModelX.homM O H {Γ} a b)))} eAB t' (tx N3 ι (RτD₃ Γ (ModelX.homM O H {Γ} a b)) (RτS₃ Γ (ModelX.homM O H {Γ} a b) t))))
      (eAC : Cv N3 Γ' (ModelX.homM O' H' {Γ'} a' c') (rx N3 ι (RτD₃ Γ (ModelX.homM O H {Γ} a c)))) where
      S0 : _
      S0 = sεG {Δ' = Γ'} {Δ = Γ} ι
      U1 : _
      U1 = spmoG {Γ' = (ModelX.εᴹ O' H')} {Δ' = Γ'} {Γ = (ModelX.εᴹ O H)} {Δ = Γ} ιε₃ ι {σ' = !m N3 Γ'} {σ = !m N3 Γ} S0 {a' = a'} {a = a} ha (Obj.eAo O O' eO {Γ' = (ModelX.εᴹ O' H')} {Γ = (ModelX.εᴹ O H)} ιε₃)
      S1 : _
      S1 = trι N3 {Θ = Γ'} {Δ = (ModelX._▷oᴹ O' H' (ModelX.εᴹ O' H'))} {Γ = (Rτ₃ (ModelX._▷oᴹ O H (ModelX.εᴹ O H)))} ιΘ₁ (cm∘ N3 (ι▷ (ModelX.εᴹ O H) (rx N3 (!m N3 (ModelX.εᴹ O H)) O)) (cm∘ N3 (upm N3 ιε₃ (RτD₃ (ModelX.εᴹ O H) (rx N3 (!m N3 (ModelX.εᴹ O H)) O))) (χm N3 {Γ = (ModelX.εᴹ O' H')} {(rx N3 (!m N3 (ModelX.εᴹ O' H')) O')} {(rx N3 ιε₃ (RτD₃ (ModelX.εᴹ O H) (rx N3 (!m N3 (ModelX.εᴹ O H)) O)))} (Obj.eAo O O' eO {Γ' = (ModelX.εᴹ O' H')} {Γ = (ModelX.εᴹ O H)} ιε₃)))) (CompM.g₀ O' H' {Γ'} a') (cm∘ N3 {Θ = Γ'} {Δ = Rτ₃ Γ} {Γ = (Rτ₃ (ModelX._▷oᴹ O H (ModelX.εᴹ O H)))} (Rτm₃ {Δ = Γ} {Γ = (ModelX._▷oᴹ O H (ModelX.εᴹ O H))} (CompM.g₀ O H {Γ} a)) ι) reflᵉ U1
      U2 : _
      U2 = spmoG {Γ' = (ModelX._▷oᴹ O' H' (ModelX.εᴹ O' H'))} {Δ' = Γ'} {Γ = (ModelX._▷oᴹ O H (ModelX.εᴹ O H))} {Δ = Γ} ιΘ₁ ι {σ' = (CompM.g₀ O' H' {Γ'} a')} {σ = (CompM.g₀ O H {Γ} a)} S1 {a' = b'} {a = b} hb (Obj.eAo O O' eO {Γ' = (ModelX._▷oᴹ O' H' (ModelX.εᴹ O' H'))} {Γ = (ModelX._▷oᴹ O H (ModelX.εᴹ O H))} ιΘ₁)
      S2 : _
      S2 = trι N3 {Θ = Γ'} {Δ = (ModelX._▷oᴹ O' H' (ModelX._▷oᴹ O' H' (ModelX.εᴹ O' H')))} {Γ = (Rτ₃ (ModelX._▷oᴹ O H (ModelX._▷oᴹ O H (ModelX.εᴹ O H))))} ιΘ₂ (cm∘ N3 (ι▷ (ModelX._▷oᴹ O H (ModelX.εᴹ O H)) (rx N3 (!m N3 (ModelX._▷oᴹ O H (ModelX.εᴹ O H))) O)) (cm∘ N3 (upm N3 ιΘ₁ (RτD₃ (ModelX._▷oᴹ O H (ModelX.εᴹ O H)) (rx N3 (!m N3 (ModelX._▷oᴹ O H (ModelX.εᴹ O H))) O))) (χm N3 {Γ = (ModelX._▷oᴹ O' H' (ModelX.εᴹ O' H'))} {(rx N3 (!m N3 (ModelX._▷oᴹ O' H' (ModelX.εᴹ O' H'))) O')} {(rx N3 ιΘ₁ (RτD₃ (ModelX._▷oᴹ O H (ModelX.εᴹ O H)) (rx N3 (!m N3 (ModelX._▷oᴹ O H (ModelX.εᴹ O H))) O)))} (Obj.eAo O O' eO {Γ' = (ModelX._▷oᴹ O' H' (ModelX.εᴹ O' H'))} {Γ = (ModelX._▷oᴹ O H (ModelX.εᴹ O H))} ιΘ₁)))) (CompM.g₀₁ O' H' {Γ'} a' b') (cm∘ N3 {Θ = Γ'} {Δ = Rτ₃ Γ} {Γ = (Rτ₃ (ModelX._▷oᴹ O H (ModelX._▷oᴹ O H (ModelX.εᴹ O H))))} (Rτm₃ {Δ = Γ} {Γ = (ModelX._▷oᴹ O H (ModelX._▷oᴹ O H (ModelX.εᴹ O H)))} (CompM.g₀₁ O H {Γ} a b)) ι) reflᵉ U2
      U3 : _
      U3 = spmoG {Γ' = (ModelX._▷oᴹ O' H' (ModelX._▷oᴹ O' H' (ModelX.εᴹ O' H')))} {Δ' = Γ'} {Γ = (ModelX._▷oᴹ O H (ModelX._▷oᴹ O H (ModelX.εᴹ O H)))} {Δ = Γ} ιΘ₂ ι {σ' = (CompM.g₀₁ O' H' {Γ'} a' b')} {σ = (CompM.g₀₁ O H {Γ} a b)} S2 {a' = c'} {a = c} hc (Obj.eAo O O' eO {Γ' = (ModelX._▷oᴹ O' H' (ModelX._▷oᴹ O' H' (ModelX.εᴹ O' H')))} {Γ = (ModelX._▷oᴹ O H (ModelX._▷oᴹ O H (ModelX.εᴹ O H)))} ιΘ₂)
      S3 : _
      S3 = trι N3 {Θ = Γ'} {Δ = (CompM.Θ₃ O' H')} {Γ = (Rτ₃ (CompM.Θ₃ O H))} ιΘ₃ (cm∘ N3 (ι▷ (ModelX._▷oᴹ O H (ModelX._▷oᴹ O H (ModelX.εᴹ O H))) (rx N3 (!m N3 (ModelX._▷oᴹ O H (ModelX._▷oᴹ O H (ModelX.εᴹ O H)))) O)) (cm∘ N3 (upm N3 ιΘ₂ (RτD₃ (ModelX._▷oᴹ O H (ModelX._▷oᴹ O H (ModelX.εᴹ O H))) (rx N3 (!m N3 (ModelX._▷oᴹ O H (ModelX._▷oᴹ O H (ModelX.εᴹ O H)))) O))) (χm N3 {Γ = (ModelX._▷oᴹ O' H' (ModelX._▷oᴹ O' H' (ModelX.εᴹ O' H')))} {(rx N3 (!m N3 (ModelX._▷oᴹ O' H' (ModelX._▷oᴹ O' H' (ModelX.εᴹ O' H')))) O')} {(rx N3 ιΘ₂ (RτD₃ (ModelX._▷oᴹ O H (ModelX._▷oᴹ O H (ModelX.εᴹ O H))) (rx N3 (!m N3 (ModelX._▷oᴹ O H (ModelX._▷oᴹ O H (ModelX.εᴹ O H)))) O)))} (Obj.eAo O O' eO {Γ' = (ModelX._▷oᴹ O' H' (ModelX._▷oᴹ O' H' (ModelX.εᴹ O' H')))} {Γ = (ModelX._▷oᴹ O H (ModelX._▷oᴹ O H (ModelX.εᴹ O H)))} ιΘ₂)))) (CompM.gθ O' H' {Γ'} a' b' c') (cm∘ N3 {Θ = Γ'} {Δ = Rτ₃ Γ} {Γ = (Rτ₃ (CompM.Θ₃ O H))} (Rτm₃ {Δ = Γ} {Γ = (CompM.Θ₃ O H)} (CompM.gθ O H {Γ} a b c)) ι) reflᵉ U3
      eσ1 : _
      eσ1 = t[]G {Γ' = (CompM.Θ₃ O' H')} {Δ' = Γ'} {Γ = (CompM.Θ₃ O H)} {Δ = Γ} ιΘ₃ ι {A' = (CompM.Hbc O' H')} {A = (CompM.Hbc O H)} eBC₀ {σ' = (CompM.gθ O' H' {Γ'} a' b' c')} {σ = (CompM.gθ O H {Γ} a b c)} S3
      hs1 : _
      hs1 = mcoeᴹ {Γ' = Γ'} {Γ = Γ} ι {A' = (ModelX.homM O' H' {Γ'} b' c')} {A = (ModelX.homM O H {Γ} b c)} eBC {B' = (ModelX._[_]Tᴹ O' H' (CompM.Hbc O' H') (CompM.gθ O' H' {Γ'} a' b' c'))} {B = (ModelX._[_]Tᴹ O H (CompM.Hbc O H) (CompM.gθ O H {Γ} a b c))} eσ1 (CompM.e₁ O' H' {Γ'} a' b' c') (CompM.e₁ O H {Γ} a b c) {t' = s'} {t = s} hs
      S4 : _
      S4 = spmG {Γ' = (CompM.Θ₃ O' H')} {Δ' = Γ'} {Γ = (CompM.Θ₃ O H)} {Δ = Γ} ιΘ₃ ι {A' = (CompM.Hbc O' H')} {A = (CompM.Hbc O H)} eBC₀ {σ' = (CompM.gθ O' H' {Γ'} a' b' c')} {σ = (CompM.gθ O H {Γ} a b c)} S3 {t' = (ModelC.coeᴹ O' H' {Γ'} {(ModelX.homM O' H' {Γ'} b' c')} {(ModelX._[_]Tᴹ O' H' (CompM.Hbc O' H') (CompM.gθ O' H' {Γ'} a' b' c'))} (CompM.e₁ O' H' {Γ'} a' b' c') s')} {t = (ModelC.coeᴹ O H {Γ} {(ModelX.homM O H {Γ} b c)} {(ModelX._[_]Tᴹ O H (CompM.Hbc O H) (CompM.gθ O H {Γ} a b c))} (CompM.e₁ O H {Γ} a b c) s)} eσ1 hs1
      eσ2 : _
      eσ2 = t[]G {Γ' = (CompM.G₁ O' H')} {Δ' = Γ'} {Γ = (CompM.G₁ O H)} {Δ = Γ} (cm∘ N3 (ι▷ (CompM.Θ₃ O H) (CompM.Hbc O H)) (cm∘ N3 (upm N3 ιΘ₃ (RτD₃ (CompM.Θ₃ O H) (CompM.Hbc O H))) (χm N3 {Γ = (CompM.Θ₃ O' H')} {(CompM.Hbc O' H')} {(rx N3 ιΘ₃ (RτD₃ (CompM.Θ₃ O H) (CompM.Hbc O H)))} eBC₀))) ι {A' = (CompM.Hab O' H')} {A = (CompM.Hab O H)} eAB₀ {σ' = (CompM.g₁ O' H' {Γ'} a' b' c' s')} {σ = (CompM.g₁ O H {Γ} a b c s)} S4
      hs2 : _
      hs2 = mcoeᴹ {Γ' = Γ'} {Γ = Γ} ι {A' = (ModelX.homM O' H' {Γ'} a' b')} {A = (ModelX.homM O H {Γ} a b)} eAB {B' = (ModelX._[_]Tᴹ O' H' (CompM.Hab O' H') (CompM.g₁ O' H' {Γ'} a' b' c' s'))} {B = (ModelX._[_]Tᴹ O H (CompM.Hab O H) (CompM.g₁ O H {Γ} a b c s))} eσ2 (CompM.e₂ O' H' {Γ'} a' b' c' s') (CompM.e₂ O H {Γ} a b c s) {t' = t'} {t = t} ht
      S5 : _
      S5 = spmG {Γ' = (CompM.G₁ O' H')} {Δ' = Γ'} {Γ = (CompM.G₁ O H)} {Δ = Γ} (cm∘ N3 (ι▷ (CompM.Θ₃ O H) (CompM.Hbc O H)) (cm∘ N3 (upm N3 ιΘ₃ (RτD₃ (CompM.Θ₃ O H) (CompM.Hbc O H))) (χm N3 {Γ = (CompM.Θ₃ O' H')} {(CompM.Hbc O' H')} {(rx N3 ιΘ₃ (RτD₃ (CompM.Θ₃ O H) (CompM.Hbc O H)))} eBC₀))) ι {A' = (CompM.Hab O' H')} {A = (CompM.Hab O H)} eAB₀ {σ' = (CompM.g₁ O' H' {Γ'} a' b' c' s')} {σ = (CompM.g₁ O H {Γ} a b c s)} S4 {t' = (ModelC.coeᴹ O' H' {Γ'} {(ModelX.homM O' H' {Γ'} a' b')} {(ModelX._[_]Tᴹ O' H' (CompM.Hab O' H') (CompM.g₁ O' H' {Γ'} a' b' c' s'))} (CompM.e₂ O' H' {Γ'} a' b' c' s') t')} {t = (ModelC.coeᴹ O H {Γ} {(ModelX.homM O H {Γ} a b)} {(ModelX._[_]Tᴹ O H (CompM.Hab O H) (CompM.g₁ O H {Γ} a b c s))} (CompM.e₂ O H {Γ} a b c s) t)} eσ2 hs2
      E1 : _
      E1 = t[]G {Γ' = (CompM.G O' H')} {Δ' = Γ'} {Γ = (CompM.G O H)} {Δ = Γ} (cm∘ N3 (ι▷ (CompM.G₁ O H) (CompM.Hab O H)) (cm∘ N3 (upm N3 (cm∘ N3 (ι▷ (CompM.Θ₃ O H) (CompM.Hbc O H)) (cm∘ N3 (upm N3 ιΘ₃ (RτD₃ (CompM.Θ₃ O H) (CompM.Hbc O H))) (χm N3 {Γ = (CompM.Θ₃ O' H')} {(CompM.Hbc O' H')} {(rx N3 ιΘ₃ (RτD₃ (CompM.Θ₃ O H) (CompM.Hbc O H)))} eBC₀))) (RτD₃ (CompM.G₁ O H) (CompM.Hab O H))) (χm N3 {Γ = (CompM.G₁ O' H')} {(CompM.Hab O' H')} {(rx N3 (cm∘ N3 (ι▷ (CompM.Θ₃ O H) (CompM.Hbc O H)) (cm∘ N3 (upm N3 ιΘ₃ (RτD₃ (CompM.Θ₃ O H) (CompM.Hbc O H))) (χm N3 {Γ = (CompM.Θ₃ O' H')} {(CompM.Hbc O' H')} {(rx N3 ιΘ₃ (RτD₃ (CompM.Θ₃ O H) (CompM.Hbc O H)))} eBC₀))) (RτD₃ (CompM.G₁ O H) (CompM.Hab O H)))} eAB₀))) ι {A' = (CompM.Hac O' H')} {A = (CompM.Hac O H)} eHac₀ {σ' = (CompM.g O' H' {Γ'} a' b' c' s' t')} {σ = (CompM.g O H {Γ} a b c s t)} S5
      M : _
      M = m[]T {Γ' = (CompM.G O' H')} {Δ' = Γ'} {Γ = (CompM.G O H)} {Δ = Γ} (cm∘ N3 (ι▷ (CompM.G₁ O H) (CompM.Hab O H)) (cm∘ N3 (upm N3 (cm∘ N3 (ι▷ (CompM.Θ₃ O H) (CompM.Hbc O H)) (cm∘ N3 (upm N3 ιΘ₃ (RτD₃ (CompM.Θ₃ O H) (CompM.Hbc O H))) (χm N3 {Γ = (CompM.Θ₃ O' H')} {(CompM.Hbc O' H')} {(rx N3 ιΘ₃ (RτD₃ (CompM.Θ₃ O H) (CompM.Hbc O H)))} eBC₀))) (RτD₃ (CompM.G₁ O H) (CompM.Hab O H))) (χm N3 {Γ = (CompM.G₁ O' H')} {(CompM.Hab O' H')} {(rx N3 (cm∘ N3 (ι▷ (CompM.Θ₃ O H) (CompM.Hbc O H)) (cm∘ N3 (upm N3 ιΘ₃ (RτD₃ (CompM.Θ₃ O H) (CompM.Hbc O H))) (χm N3 {Γ = (CompM.Θ₃ O' H')} {(CompM.Hbc O' H')} {(rx N3 ιΘ₃ (RτD₃ (CompM.Θ₃ O H) (CompM.Hbc O H)))} eBC₀))) (RτD₃ (CompM.G₁ O H) (CompM.Hab O H)))} eAB₀))) ι {A' = (CompM.Hac O' H')} {A = (CompM.Hac O H)} eHac₀ {σ' = (CompM.g O' H' {Γ'} a' b' c' s' t')} {σ = (CompM.g O H {Γ} a b c s t)} S5 E1 {t' = mc'} {t = mc} emc
      R : _
      R = mcoeᴹ {Γ' = Γ'} {Γ = Γ} ι {A' = (ModelX._[_]Tᴹ O' H' (CompM.Hac O' H') (CompM.g O' H' {Γ'} a' b' c' s' t'))} {A = (ModelX._[_]Tᴹ O H (CompM.Hac O H) (CompM.g O H {Γ} a b c s t))} E1 {B' = (ModelX.homM O' H' {Γ'} a' c')} {B = (ModelX.homM O H {Γ} a c)} eAC (CompM.E O' H' {Γ'} a' b' c' s' t') (CompM.E O H {Γ} a b c s t) {t' = (CompM.FromSection.mcg O' H' mc' {Γ'} a' b' c' s' t')} {t = (CompM.FromSection.mcg O H mc {Γ} a b c s t)} M

    ----------------------------------------------------------------------
    -- The clause, at a named Π-type.

    McompTy : SSet₁
    McompTy =
      {Γ' : CTw N3 d'} {Γ : CTw N3 d} (ι : CMap N3 Γ' (Rτ₃ Γ))
      {a' b' c' : CMap N3 Γ' (ext N3 (ε N3 {d'}) O')} {a b c : CMap N3 Γ (ext N3 (ε N3 {d}) O)}
      (ha : Seq N3 (cm∘ N3 (CX.χ𝕆 τ O O' eO) a') (cm∘ N3 (Rτm₃ a) ι)) (hb : Seq N3 (cm∘ N3 (CX.χ𝕆 τ O O' eO) b') (cm∘ N3 (Rτm₃ b) ι)) (hc : Seq N3 (cm∘ N3 (CX.χ𝕆 τ O O' eO) c') (cm∘ N3 (Rτm₃ c) ι))
      {s' : DSec N3 Γ' (ModelX.homM O' H' {Γ'} b' c')} {s : DSec N3 Γ (ModelX.homM O H {Γ} b c)}
      (eBC : Cv N3 Γ' (ModelX.homM O' H' {Γ'} b' c') (rx N3 ι (RτD₃ Γ (ModelX.homM O H {Γ} b c))))
      (hs : (TeqH N3 {Γ = Γ'} {(ModelX.homM O' H' {Γ'} b' c')} {(rx N3 ι (RτD₃ Γ (ModelX.homM O H {Γ} b c)))} eBC s' (tx N3 ι (RτD₃ Γ (ModelX.homM O H {Γ} b c)) (RτS₃ Γ (ModelX.homM O H {Γ} b c) s))))
      {t' : DSec N3 Γ' (ModelX.homM O' H' {Γ'} a' b')} {t : DSec N3 Γ (ModelX.homM O H {Γ} a b)}
      (eAB : Cv N3 Γ' (ModelX.homM O' H' {Γ'} a' b') (rx N3 ι (RτD₃ Γ (ModelX.homM O H {Γ} a b))))
      (ht : (TeqH N3 {Γ = Γ'} {(ModelX.homM O' H' {Γ'} a' b')} {(rx N3 ι (RτD₃ Γ (ModelX.homM O H {Γ} a b)))} eAB t' (tx N3 ι (RτD₃ Γ (ModelX.homM O H {Γ} a b)) (RτS₃ Γ (ModelX.homM O H {Γ} a b) t))))
      (eAC : Cv N3 Γ' (ModelX.homM O' H' {Γ'} a' c') (rx N3 ι (RτD₃ Γ (ModelX.homM O H {Γ} a c))))
      → (TeqH N3 {Γ = Γ'} {(ModelX.homM O' H' {Γ'} a' c')} {(rx N3 ι (RτD₃ Γ (ModelX.homM O H {Γ} a c)))} eAC (CompM.FromSection.comp O' H' mc' {Γ'} a' b' c' s' t') (tx N3 ι (RτD₃ Γ (ModelX.homM O H {Γ} a c)) (RτS₃ Γ (ModelX.homM O H {Γ} a c) (CompM.FromSection.comp O H mc {Γ} a b c s t))))

    abstract
     mcompT : McompTy
     mcompT {Γ'} {Γ} ι {a'} {b'} {c'} {a} {b} {c} ha hb hc {s'} {s} eBC hs {t'} {t} eAB ht eAC =
       Steps.R {Γ'} {Γ} ι {a'} {b'} {c'} {a} {b} {c} ha hb hc {s'} {s} eBC hs {t'} {t} eAB ht eAC
