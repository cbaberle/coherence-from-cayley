{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- A composition with four levels, read at three, is the composition of its
-- lower three levels.
--
-- This proves the hypothesis H↓ of Step55.
--
-- H↓ asks that the K = 4 composition, read at level 3 by fstᵉ, agree up
-- to Teq with the K = 3 composition from a level-3 section mc₃.  When the
-- K = 4 composition is CompM.FromSection.comp at a K = 4 section mc (as
-- at every chain model, ChainModels.Interpretations's compᵢ), take
--
--   mc₃ := unrespell (fstᵉ mc)
--
-- (the inverse of Letters.Transfer.Step01.respell: the two spellings of the
-- generic pair's context, fstᵉ (CompM.G O H) and CompM.G (fstᵉ O) (fstᵉ H),
-- are convertible cheaply at a variable level k, so the identity is stated
-- once, here).  Then H↓ holds at every K = suc k:
--
--   GX       over any level-k model: the classifying map g with its two
--            letter coercions along any conversions f₁ f₂ (g₁X, gX) is
--            ≈s CompM's g (hg₁, hg; ,C and coe-coe/coe-irr, as
--            FromSection.compC), so the composition coerced along any F is
--            ≈t FromSection.comp (compX);
--   H↓gen    fstᵉ of the K = suc k composition whnfs to exactly GX's
--            coerced form at the level-k conversions fstᵉ e₁, fstᵉ e₂,
--            fstᵉ E (coeT, tx, pm, rx are recursions on k): compX there.
--            No conversion proof is compared with another, which is
--            what makes Teq reflexivity costly (fstᵉ e₂ against level
--            k's e₂ alone: 16 s; teq-refl for the whole: over 100 s);
--   H↓Ty, H↓4, mc₃
--            at K = N4, in exactly FaceRestriction.Step55's spelling of the
--            hypothesis: H↓4 mc : H↓Ty (FromSection.comp O H mc) (mc₃ mc).
------------------------------------------------------------------------

module Cayley.Comparison.Model.FaceRestriction.Step62 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; suc)
open import Cayley.Comparison.Model.OuterSigma using (fstᵉ)
open import Cayley.Comparison.Model.Contexts using (CTw ; DTw)
open import Cayley.Comparison.Model.Terms using (ε ; ext ; DSec)
open import Cayley.Comparison.Model.Reindexing using (CMap)
open import Cayley.Comparison.Model.SectionMaps using (prod)
open import Cayley.Comparison.Model.Conversions.Relations using (Teq)
open import Cayley.Comparison.Model.ClausesObjects using (module ModelX)
open import Cayley.Comparison.Model.Interpretation.Base using (module IntM)
open import Cayley.Comparison.Model.Interpretation.Composition using (module CompM)
open import Cayley.Comparison.Model.FaceRestriction.Step03 using (N3)
open import Cayley.Comparison.Model.FaceRestriction.Recursion using (N4)

------------------------------------------------------------------------
-- Over any level-k model: the classifying map along any conversions.

module GX {k d : ℕᵉ} (O : DTw k (ε k {d})) (H : DTw k (prod k (ext k (ε k) O) (ext k (ε k) O))) where

  open IntM O H
  module C = CompM O H

  g₁X : {Γ : Conᴹ} (a b c : ObjM Γ) (s : Tmᴹ Γ (homM b c))
        (f₁ : _≈ᴹ_ {Γ} (homM b c) (C.Hbc [ C.gθ a b c ]Tᴹ)) → Subᴹ Γ C.G₁
  g₁X {Γ} a b c s f₁ = _,ᴹ_ {A = C.Hbc} (C.gθ a b c) (coeᴹ {Γ} {homM b c} {C.Hbc [ C.gθ a b c ]Tᴹ} f₁ s)

  gX : {Γ : Conᴹ} (a b c : ObjM Γ) (s : Tmᴹ Γ (homM b c)) (t : Tmᴹ Γ (homM a b))
       (f₁ : _≈ᴹ_ {Γ} (homM b c) (C.Hbc [ C.gθ a b c ]Tᴹ))
       (f₂ : _≈ᴹ_ {Γ} (homM a b) (C.Hab [ g₁X a b c s f₁ ]Tᴹ)) → Subᴹ Γ C.G
  gX {Γ} a b c s t f₁ f₂ = _,ᴹ_ {A = C.Hab} (g₁X a b c s f₁) (coeᴹ {Γ} {homM a b} {C.Hab [ g₁X a b c s f₁ ]Tᴹ} f₂ t)

  hg₁ : {Γ : Conᴹ} (a b c : ObjM Γ) (s : Tmᴹ Γ (homM b c))
        (f₁ : _≈ᴹ_ {Γ} (homM b c) (C.Hbc [ C.gθ a b c ]Tᴹ))
      → _≈sᴹ_ (g₁X a b c s f₁) (C.g₁ a b c s)
  hg₁ {Γ} a b c s f₁ =
    ,Cᴹ {A = C.Hbc} {σ = C.gθ a b c} {C.gθ a b c} (refl≈sᴹ {σ = C.gθ a b c})
        (C.cc2 f₁ ([≈s]ᴹ {A = C.Hbc} (refl≈sᴹ {σ = C.gθ a b c})) (C.e₁ a b c) s)

  hg : {Γ : Conᴹ} (a b c : ObjM Γ) (s : Tmᴹ Γ (homM b c)) (t : Tmᴹ Γ (homM a b))
       (f₁ : _≈ᴹ_ {Γ} (homM b c) (C.Hbc [ C.gθ a b c ]Tᴹ))
       (f₂ : _≈ᴹ_ {Γ} (homM a b) (C.Hab [ g₁X a b c s f₁ ]Tᴹ))
     → _≈sᴹ_ (gX a b c s t f₁ f₂) (C.g a b c s t)
  hg {Γ} a b c s t f₁ f₂ =
    ,Cᴹ {A = C.Hab} {σ = g₁X a b c s f₁} {C.g₁ a b c s} (hg₁ a b c s f₁)
        (C.cc2 f₂ ([≈s]ᴹ {A = C.Hab} (hg₁ a b c s f₁)) (C.e₂ a b c s) t)

  compX : (mc : Tmᴹ C.G C.Hac) {Γ : Conᴹ} (a b c : ObjM Γ) (s : Tmᴹ Γ (homM b c)) (t : Tmᴹ Γ (homM a b))
          (f₁ : _≈ᴹ_ {Γ} (homM b c) (C.Hbc [ C.gθ a b c ]Tᴹ))
          (f₂ : _≈ᴹ_ {Γ} (homM a b) (C.Hab [ g₁X a b c s f₁ ]Tᴹ))
          (F : _≈ᴹ_ {Γ} (C.Hac [ gX a b c s t f₁ f₂ ]Tᴹ) (homM a c))
        → _≈tᴹ_ {Γ} {homM a c}
                (coeᴹ {Γ} {C.Hac [ gX a b c s t f₁ f₂ ]Tᴹ} {homM a c} F (_[_]tᴹ {A = C.Hac} mc (gX a b c s t f₁ f₂)))
                (C.FromSection.comp mc a b c s t)
  compX mc {Γ} a b c s t f₁ f₂ F =
    tr≈tᴹ (coeCᴹ {Γ} {C.Hac [ gX a b c s t f₁ f₂ ]Tᴹ} {homM a c} {F}
                 ([≈s]tᴹ {A = C.Hac} {mc} {gX a b c s t f₁ f₂} {C.g a b c s t} (hg a b c s t f₁ f₂)))
          (C.cc2 ([≈s]ᴹ {A = C.Hac} (sym≈sᴹ (hg a b c s t f₁ f₂))) F (C.E a b c s t) (C.FromSection.mcg mc a b c s t))

------------------------------------------------------------------------
-- At a variable level suc k.

module _ (k : ℕᵉ) {d : ℕᵉ} (O : DTw (suc k) (ε (suc k) {d}))
         (H : DTw (suc k) (prod (suc k) (ext (suc k) (ε (suc k)) O) (ext (suc k) (ε (suc k)) O))) where

  unrespell : DSec k (fstᵉ (CompM.G O H)) (fstᵉ (CompM.Hac O H)) → DSec k (CompM.G (fstᵉ O) (fstᵉ H)) (CompM.Hac (fstᵉ O) (fstᵉ H))
  unrespell t = t

  H↓gen : (mc : DSec (suc k) (CompM.G O H) (CompM.Hac O H))
          {Γ : CTw (suc k) d} (a b c : CMap (suc k) Γ (ext (suc k) (ε (suc k)) O))
          (s : DSec (suc k) Γ (ModelX.homM O H {Γ} b c)) (t : DSec (suc k) Γ (ModelX.homM O H {Γ} a b))
        → Teq k {Γ = fstᵉ Γ} {fstᵉ (ModelX.homM O H {Γ} a c)}
              (fstᵉ (CompM.FromSection.comp O H mc {Γ} a b c s t))
              (CompM.FromSection.comp (fstᵉ O) (fstᵉ H) (unrespell (fstᵉ mc)) {fstᵉ Γ} (fstᵉ a) (fstᵉ b) (fstᵉ c) (fstᵉ s) (fstᵉ t))
  H↓gen mc {Γ} a b c s t =
    GX.compX (fstᵉ O) (fstᵉ H) (unrespell (fstᵉ mc)) {fstᵉ Γ} (fstᵉ a) (fstᵉ b) (fstᵉ c) (fstᵉ s) (fstᵉ t)
      (fstᵉ (CompM.e₁ O H a b c)) (fstᵉ (CompM.e₂ O H a b c s)) (fstᵉ (CompM.E O H a b c s t))

------------------------------------------------------------------------
-- At K = N4, in FaceRestriction.Step55.CompR's spelling of the hypothesis.

module _ {d : ℕᵉ} (O : DTw N4 (ε N4 {d})) (H : DTw N4 (prod N4 (ext N4 (ε N4) O) (ext N4 (ε N4) O))) where

  H↓Ty : IntM.CompTy O H → DSec N3 (CompM.G (fstᵉ O) (fstᵉ H)) (CompM.Hac (fstᵉ O) (fstᵉ H)) → SSet₁
  H↓Ty comp mc₃ =
    {Γ : CTw N4 d} (a b c : CMap N4 Γ (ext N4 (ε N4) O)) (s : DSec N4 Γ (ModelX.homM O H {Γ} b c))
    (t : DSec N4 Γ (ModelX.homM O H {Γ} a b))
    → Teq N3 {Γ = fstᵉ Γ} {fstᵉ (ModelX.homM O H {Γ} a c)} (fstᵉ (comp {Γ} a b c s t))
          (CompM.FromSection.comp (fstᵉ O) (fstᵉ H) mc₃ {fstᵉ Γ} (fstᵉ a) (fstᵉ b) (fstᵉ c) (fstᵉ s) (fstᵉ t))

  mc₃ : DSec N4 (CompM.G O H) (CompM.Hac O H) → DSec N3 (CompM.G (fstᵉ O) (fstᵉ H)) (CompM.Hac (fstᵉ O) (fstᵉ H))
  mc₃ mc = unrespell N3 O H (fstᵉ mc)

  H↓4 : (mc : DSec N4 (CompM.G O H) (CompM.Hac O H)) → H↓Ty (CompM.FromSection.comp O H mc) (mc₃ mc)
  H↓4 mc {Γ} a b c s t = H↓gen N3 O H mc {Γ} a b c s t
