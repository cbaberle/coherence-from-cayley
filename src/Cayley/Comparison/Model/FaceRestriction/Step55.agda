{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- The clause of Step54 for an interpretation with four levels read at three,
-- if its composition reads as one with three levels.
--
-- Over the recursion's data with the original's composition comp abstract
-- (any K = 4 family, as FaceRestriction.Recursion.Setup takes it) and the
-- face's from a section mc′ (CompM.FromSection, as the d = 2 model Md's
-- compR), given a K = 3 section mc₃ over the original's level-3 data
-- (fstᵉ O, fstᵉ H) and two hypotheses on the model data:
--
--   H↓    the K = 4 → 3 read of the composition: for every K = 4 context
--         and composable pair, fstᵉ (comp a b c s t) ≈t the composition
--         from mc₃ at the level-3 reads (a Teq at shallow types: the
--         generic pair's concrete contexts never meet their K = 4 reads,
--         which costs over 40 s each);
--   emc   FaceRestriction.Step54's, at (fstᵉ O, fstᵉ H, mc₃): mc′ is mc₃
--         restricted, along the generic pair's comparison map (with eBC₀,
--         eAB₀, eHac₀), taken at FaceRestriction.Step54's named types HBC,
--         HAB, HHac, HMc (restated spelled, the four took over 60 s against
--         FaceRestriction.Step54's own spelling).
--
--   mcompR   FaceRestriction.Step54's mcompT at the level-3 reads, then H↓
--            under RτS₃ (FaceRestriction.Step38's rSC₃) and [ι] (txC):
--            teq-trans.
--
-- Stated at a named Π-type (McompRTy) for the assembly.
------------------------------------------------------------------------

module Cayley.Comparison.Model.FaceRestriction.Step55 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; suc ; Thᵉ)
open import Cayley.Comparison.Model.OuterSigma using (fstᵉ)
open import Cayley.Comparison.Model.Contexts using (CTw ; DTw)
open import Cayley.Comparison.Model.Terms using (ε ; ext ; DSec)
open import Cayley.Comparison.Model.Reindexing using (CMap ; rx)
open import Cayley.Comparison.Model.SectionMaps using (prod)
open import Cayley.Comparison.Model.Substitution using (tx)
open import Cayley.Comparison.Model.MapComposition using (cm∘)
open import Cayley.Comparison.Model.Conversions.Base using (Cv ; coeT)
open import Cayley.Comparison.Model.Conversions.Relations using (Seq ; Teq ; TeqH ; teq-trans ; teq-sym)
open import Cayley.Comparison.Model.Conversions.Step05 using (txC)
open import Cayley.Comparison.Model.ClausesObjects using (module ModelX)
open import Cayley.Comparison.Model.Interpretation.Composition using (module CompM)
open import Cayley.Comparison.Model.Interpretation.Base using (module IntM)
open import Cayley.Comparison.Model.FaceRestriction.Restriction using (module Restr)
open import Cayley.Comparison.Model.FaceRestriction.Step03 using (N3)
open import Cayley.Comparison.Model.FaceRestriction.Step06 using (module RS)
open import Cayley.Comparison.Model.FaceRestriction.Step04 using (module RP)
open import Cayley.Comparison.Model.FaceRestriction.Step12 using (module CX)
open import Cayley.Comparison.Model.FaceRestriction.Step38 using (module TZ)
open import Cayley.Comparison.Model.FaceRestriction.Recursion using (N4)
open import Cayley.Comparison.Model.FaceRestriction.Step54 using (module CompG)

module CompR {d d' : ℕᵉ} (τ : Thᵉ (suc d') (suc d))
  (O : DTw N4 (ε N4 {d})) (H : DTw N4 (prod N4 (ext N4 (ε N4) O) (ext N4 (ε N4) O)))
  (comp : IntM.CompTy O H)
  (O' : DTw N3 (ε N3 {d'})) (H' : DTw N3 (prod N3 (ext N3 (ε N3) O') (ext N3 (ε N3) O')))
  (mc' : DSec N3 (CompM.G O' H') (CompM.Hac O' H'))
  (eO : Cv N3 (ε N3 {d'}) O' (rx N3 (RP.ιε₃ τ) (Restr.RτD₃ τ (ε N3) (fstᵉ O))))
  (mc₃ : DSec N3 (CompM.G (fstᵉ O) (fstᵉ H)) (CompM.Hac (fstᵉ O) (fstᵉ H)))
  (H↓ : {Γ : CTw N4 d} (a b c : CMap N4 Γ (ext N4 (ε N4) O)) (s : DSec N4 Γ (ModelX.homM O H {Γ} b c))
        (t : DSec N4 Γ (ModelX.homM O H {Γ} a b))
      → Teq N3 {Γ = fstᵉ Γ} {fstᵉ (ModelX.homM O H {Γ} a c)} (fstᵉ (comp {Γ} a b c s t)) (CompM.FromSection.comp (fstᵉ O) (fstᵉ H) mc₃ {fstᵉ Γ} (fstᵉ a) (fstᵉ b) (fstᵉ c) (fstᵉ s) (fstᵉ t))) where

  open Restr τ using (Rτ₃ ; Rτm₃ ; RτD₃)
  open RS τ using (RτS₃)
  open TZ τ using (rSC₃)
  module CG = CompG τ (fstᵉ O) (fstᵉ H) mc₃ O' H' mc' eO

  module Hyp
    (eBC₀ : CG.HBC) (eAB₀ : CG.HAB eBC₀) (eHac₀ : CG.HHac eBC₀ eAB₀) (emc : CG.HMc eBC₀ eAB₀ eHac₀) where

    McompRTy : SSet₁
    McompRTy =
      {Γ' : CTw N3 d'} {Γ : CTw N4 d} (ι : CMap N3 Γ' (Rτ₃ (fstᵉ Γ)))
      {a' b' c' : CMap N3 Γ' (ext N3 (ε N3 {d'}) O')} {a b c : CMap N4 Γ (ext N4 (ε N4 {d}) O)}
      (ha : Seq N3 (cm∘ N3 (CX.χ𝕆 τ (fstᵉ O) O' eO) a') (cm∘ N3 (Rτm₃ (fstᵉ a)) ι)) (hb : Seq N3 (cm∘ N3 (CX.χ𝕆 τ (fstᵉ O) O' eO) b') (cm∘ N3 (Rτm₃ (fstᵉ b)) ι)) (hc : Seq N3 (cm∘ N3 (CX.χ𝕆 τ (fstᵉ O) O' eO) c') (cm∘ N3 (Rτm₃ (fstᵉ c)) ι))
      {s' : DSec N3 Γ' (ModelX.homM O' H' {Γ'} b' c')} {s : DSec N4 Γ (ModelX.homM O H {Γ} b c)}
      (eBC : Cv N3 Γ' (ModelX.homM O' H' {Γ'} b' c') (rx N3 ι (RτD₃ (fstᵉ Γ) (fstᵉ (ModelX.homM O H {Γ} b c)))))
      (hs : (TeqH N3 {Γ = Γ'} {(ModelX.homM O' H' {Γ'} b' c')} {(rx N3 ι (RτD₃ (fstᵉ Γ) (fstᵉ (ModelX.homM O H {Γ} b c))))} eBC s' (tx N3 ι (RτD₃ (fstᵉ Γ) (fstᵉ (ModelX.homM O H {Γ} b c))) (RτS₃ (fstᵉ Γ) (fstᵉ (ModelX.homM O H {Γ} b c)) (fstᵉ s)))))
      {t' : DSec N3 Γ' (ModelX.homM O' H' {Γ'} a' b')} {t : DSec N4 Γ (ModelX.homM O H {Γ} a b)}
      (eAB : Cv N3 Γ' (ModelX.homM O' H' {Γ'} a' b') (rx N3 ι (RτD₃ (fstᵉ Γ) (fstᵉ (ModelX.homM O H {Γ} a b)))))
      (ht : (TeqH N3 {Γ = Γ'} {(ModelX.homM O' H' {Γ'} a' b')} {(rx N3 ι (RτD₃ (fstᵉ Γ) (fstᵉ (ModelX.homM O H {Γ} a b))))} eAB t' (tx N3 ι (RτD₃ (fstᵉ Γ) (fstᵉ (ModelX.homM O H {Γ} a b))) (RτS₃ (fstᵉ Γ) (fstᵉ (ModelX.homM O H {Γ} a b)) (fstᵉ t)))))
      (eAC : Cv N3 Γ' (ModelX.homM O' H' {Γ'} a' c') (rx N3 ι (RτD₃ (fstᵉ Γ) (fstᵉ (ModelX.homM O H {Γ} a c)))))
      → (TeqH N3 {Γ = Γ'} {(ModelX.homM O' H' {Γ'} a' c')} {(rx N3 ι (RτD₃ (fstᵉ Γ) (fstᵉ (ModelX.homM O H {Γ} a c))))} eAC (CompM.FromSection.comp O' H' mc' {Γ'} a' b' c' s' t') (tx N3 ι (RτD₃ (fstᵉ Γ) (fstᵉ (ModelX.homM O H {Γ} a c))) (RτS₃ (fstᵉ Γ) (fstᵉ (ModelX.homM O H {Γ} a c)) (fstᵉ (comp {Γ} a b c s t)))))

    abstract
     mcompR : McompRTy
     mcompR {Γ'} {Γ} ι {a'} {b'} {c'} {a} {b} {c} ha hb hc {s'} {s} eBC hs {t'} {t} eAB ht eAC =
       teq-trans N3 {Γ = Γ'} {(rx N3 ι (RτD₃ (fstᵉ Γ) (fstᵉ (ModelX.homM O H {Γ} a c))))} {(coeT N3 {Γ = Γ'} {(ModelX.homM O' H' {Γ'} a' c')} {(rx N3 ι (RτD₃ (fstᵉ Γ) (fstᵉ (ModelX.homM O H {Γ} a c))))} eAC (CompM.FromSection.comp O' H' mc' {Γ'} a' b' c' s' t'))} {(tx N3 ι (RτD₃ (fstᵉ Γ) (fstᵉ (ModelX.homM O H {Γ} a c))) (RτS₃ (fstᵉ Γ) (fstᵉ (ModelX.homM O H {Γ} a c)) (CompM.FromSection.comp (fstᵉ O) (fstᵉ H) mc₃ {fstᵉ Γ} (fstᵉ a) (fstᵉ b) (fstᵉ c) (fstᵉ s) (fstᵉ t))))} {(tx N3 ι (RτD₃ (fstᵉ Γ) (fstᵉ (ModelX.homM O H {Γ} a c))) (RτS₃ (fstᵉ Γ) (fstᵉ (ModelX.homM O H {Γ} a c)) (fstᵉ (comp {Γ} a b c s t))))}
         (CG.Hyp.mcompT eBC₀ eAB₀ eHac₀ emc {Γ' = Γ'} {Γ = fstᵉ Γ} ι {a' = a'} {b' = b'} {c' = c'} {a = fstᵉ a} {b = fstᵉ b} {c = fstᵉ c} ha hb hc {s' = s'} {s = fstᵉ s} eBC hs {t' = t'} {t = fstᵉ t} eAB ht eAC)
         (teq-sym N3 {Γ = Γ'} {(rx N3 ι (RτD₃ (fstᵉ Γ) (fstᵉ (ModelX.homM O H {Γ} a c))))} {(tx N3 ι (RτD₃ (fstᵉ Γ) (fstᵉ (ModelX.homM O H {Γ} a c))) (RτS₃ (fstᵉ Γ) (fstᵉ (ModelX.homM O H {Γ} a c)) (fstᵉ (comp {Γ} a b c s t))))} {(tx N3 ι (RτD₃ (fstᵉ Γ) (fstᵉ (ModelX.homM O H {Γ} a c))) (RτS₃ (fstᵉ Γ) (fstᵉ (ModelX.homM O H {Γ} a c)) (CompM.FromSection.comp (fstᵉ O) (fstᵉ H) mc₃ {fstᵉ Γ} (fstᵉ a) (fstᵉ b) (fstᵉ c) (fstᵉ s) (fstᵉ t))))}
           (txC N3 {Δ = Γ'} {Γ = Rτ₃ (fstᵉ Γ)} ι (RτD₃ (fstᵉ Γ) (fstᵉ (ModelX.homM O H {Γ} a c))) {(RτS₃ (fstᵉ Γ) (fstᵉ (ModelX.homM O H {Γ} a c)) (fstᵉ (comp {Γ} a b c s t)))} {(RτS₃ (fstᵉ Γ) (fstᵉ (ModelX.homM O H {Γ} a c)) (CompM.FromSection.comp (fstᵉ O) (fstᵉ H) mc₃ {fstᵉ Γ} (fstᵉ a) (fstᵉ b) (fstᵉ c) (fstᵉ s) (fstᵉ t)))} (rSC₃ (fstᵉ Γ) (fstᵉ (ModelX.homM O H {Γ} a c)) {(fstᵉ (comp {Γ} a b c s t))} {(CompM.FromSection.comp (fstᵉ O) (fstᵉ H) mc₃ {fstᵉ Γ} (fstᵉ a) (fstᵉ b) (fstᵉ c) (fstᵉ s) (fstᵉ t))} (H↓ a b c s t))))
