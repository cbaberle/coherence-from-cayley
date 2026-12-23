{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- What a chain must supply for its composition to restrict to a face: that
-- the compositions at vertices, edges, and triangles do.
--
-- Over a face τ, object and letter towers O, H (arity d) and O′, H′
-- (arity d′) with eO, and the two composition sections' formers
-- (Composition.Step02.L2.mc₂ at mv, cmp, lc, tr and at mv′, cmp′, lc′, tr′):
--
--   tm₁–tm₃        FaceRestriction.Step54.CompG's named comparison maps
--                  ιΘ₁–ιΘ₃ are the recursion's ▷o step at CtxStep.Obj.eAo,
--                  spelled out as FaceRestriction.Step56's steps state it:
--                  reflᵉ.  The only place CompG's ιΘₖ meet another spelling:
--                  a map, a closure or a label type through ιΘₖ compared
--                  with any other spelling normalises the χm skeletons
--                  beneath (tm₁–tm₃ 5, 10, 43 s; the same at the level of
--                  closures 4, 5, 29 s; inside a DCoX type over 150 s);
--   FR₃Ty, FR₂Ty, FR1Ty
--                  the former relations FaceRestriction.Step09.SP's
--                  lcomp2-rel, cmp3-rel and mv3-rel at τ ⊙ σ and σ (as
--                  FaceRestriction.Step15.CS instantiates them at s123),
--                  over the formers.
------------------------------------------------------------------------

module Cayley.Comparison.Model.FaceRestriction.Step58 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; Thᵉ ; _⊙ᵉ_ ; _≡ᵉ_ ; reflᵉ)
open import Cayley.Comparison.Model.OuterSigma using (fstᵉ ; sndᵉ)
open import Cayley.Comparison.Model.Contexts using (DTw ; DSk ; LvlR)
open import Cayley.Comparison.Model.Terms using (ε ; ext)
open import Cayley.Comparison.Model.Reindexing using (CoeOf ; rx ; !m)
open import Cayley.Comparison.Model.SectionMaps using (prod)
open import Cayley.Comparison.Model.MapComposition using (cm∘ ; upm)
open import Cayley.Comparison.Model.Conversions.Base using (Cv)
open import Cayley.Comparison.Model.Conversions.Step25 using (χm)
open import Cayley.Comparison.Model.ClausesObjects using (module ModelX)
open import Cayley.Comparison.Model.Letters.Composition.Step01 using (module C1)
open import Cayley.Comparison.Model.Letters.Composition.Step02 using (module C2)
open import Cayley.Comparison.Model.FaceRestriction.Restriction using (module Restr)
open import Cayley.Comparison.Model.FaceRestriction.Step03 using (N1 ; N2 ; N3)
open import Cayley.Comparison.Model.FaceRestriction.Step11 using (module IX)
open import Cayley.Comparison.Model.FaceRestriction.Step04 using (module RP)
open import Cayley.Comparison.Model.FaceRestriction.Step05 using (DCoX)
open import Cayley.Comparison.Model.FaceRestriction.Step45 using (module CtxStep)
open import Cayley.Comparison.Model.FaceRestriction.Step54 using (module CompG)

module CR {d d' : ℕᵉ} (τ : Thᵉ (suc d') (suc d))
  (O : DTw N3 (ε N3 {d})) (H : DTw N3 (prod N3 (ext N3 (ε N3) O) (ext N3 (ε N3) O)))
  (O' : DTw N3 (ε N3 {d'})) (H' : DTw N3 (prod N3 (ext N3 (ε N3) O') (ext N3 (ε N3) O')))
  (eO : Cv N3 (ε N3 {d'}) O' (rx N3 (RP.ιε₃ τ) (Restr.RτD₃ τ (ε N3) O)))
  (mv : (v : Thᵉ (suc zero) (suc d)) (la lb lc : LvlR.CL (sndᵉ (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O)))) v tt)
        → sndᵉ (fstᵉ (fstᵉ H)) v tt (lb , lc) tt → sndᵉ (fstᵉ (fstᵉ H)) v tt (la , lb) tt → sndᵉ (fstᵉ (fstᵉ H)) v tt (la , lc) tt)
  (cmp : C1.LComp1 (fstᵉ O) (fstᵉ H) mv) (lc : C2.LComp2 O H mv cmp) (tr : C2.Tr2Ty O H mv cmp)
  (mv' : (v : Thᵉ (suc zero) (suc d')) (la lb lc : LvlR.CL (sndᵉ (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O')))) v tt)
        → sndᵉ (fstᵉ (fstᵉ H')) v tt (lb , lc) tt → sndᵉ (fstᵉ (fstᵉ H')) v tt (la , lb) tt → sndᵉ (fstᵉ (fstᵉ H')) v tt (la , lc) tt)
  (cmp' : C1.LComp1 (fstᵉ O') (fstᵉ H') mv') (lc' : C2.LComp2 O' H' mv' cmp') (tr' : C2.Tr2Ty O' H' mv' cmp')
  where

  ----------------------------------------------------------------------
  -- CompG's named maps are the canonical ▷o steps.

  tm₁ : (CompG.ιΘ₁ τ O H (C2.L2.mc₂ O H mv cmp lc tr) O' H' (C2.L2.mc₂ O' H' mv' cmp' lc' tr') eO) ≡ᵉ (cm∘ N3 (IX.ι▷ τ (ModelX.εᴹ O H) (rx N3 (!m N3 (ModelX.εᴹ O H)) O)) (cm∘ N3 (upm N3 (RP.ιε₃ τ) (Restr.RτD₃ τ (ModelX.εᴹ O H) (rx N3 (!m N3 (ModelX.εᴹ O H)) O))) (χm N3 {Γ = (ModelX.εᴹ O' H')} {(rx N3 (!m N3 (ModelX.εᴹ O' H')) O')} {rx N3 (RP.ιε₃ τ) (Restr.RτD₃ τ (ModelX.εᴹ O H) (rx N3 (!m N3 (ModelX.εᴹ O H)) O))} (CtxStep.Obj.eAo τ O O' eO {Γ' = (ModelX.εᴹ O' H')} {Γ = (ModelX.εᴹ O H)} (RP.ιε₃ τ)))))
  tm₁ = reflᵉ

  tm₂ : (CompG.ιΘ₂ τ O H (C2.L2.mc₂ O H mv cmp lc tr) O' H' (C2.L2.mc₂ O' H' mv' cmp' lc' tr') eO) ≡ᵉ (cm∘ N3 (IX.ι▷ τ (ModelX._▷oᴹ O H (ModelX.εᴹ O H)) (rx N3 (!m N3 (ModelX._▷oᴹ O H (ModelX.εᴹ O H))) O)) (cm∘ N3 (upm N3 (CompG.ιΘ₁ τ O H (C2.L2.mc₂ O H mv cmp lc tr) O' H' (C2.L2.mc₂ O' H' mv' cmp' lc' tr') eO) (Restr.RτD₃ τ (ModelX._▷oᴹ O H (ModelX.εᴹ O H)) (rx N3 (!m N3 (ModelX._▷oᴹ O H (ModelX.εᴹ O H))) O))) (χm N3 {Γ = (ModelX._▷oᴹ O' H' (ModelX.εᴹ O' H'))} {(rx N3 (!m N3 (ModelX._▷oᴹ O' H' (ModelX.εᴹ O' H'))) O')} {rx N3 (CompG.ιΘ₁ τ O H (C2.L2.mc₂ O H mv cmp lc tr) O' H' (C2.L2.mc₂ O' H' mv' cmp' lc' tr') eO) (Restr.RτD₃ τ (ModelX._▷oᴹ O H (ModelX.εᴹ O H)) (rx N3 (!m N3 (ModelX._▷oᴹ O H (ModelX.εᴹ O H))) O))} (CtxStep.Obj.eAo τ O O' eO {Γ' = (ModelX._▷oᴹ O' H' (ModelX.εᴹ O' H'))} {Γ = (ModelX._▷oᴹ O H (ModelX.εᴹ O H))} (CompG.ιΘ₁ τ O H (C2.L2.mc₂ O H mv cmp lc tr) O' H' (C2.L2.mc₂ O' H' mv' cmp' lc' tr') eO)))))
  tm₂ = reflᵉ

  tm₃ : (CompG.ιΘ₃ τ O H (C2.L2.mc₂ O H mv cmp lc tr) O' H' (C2.L2.mc₂ O' H' mv' cmp' lc' tr') eO) ≡ᵉ (cm∘ N3 (IX.ι▷ τ (ModelX._▷oᴹ O H (ModelX._▷oᴹ O H (ModelX.εᴹ O H))) (rx N3 (!m N3 (ModelX._▷oᴹ O H (ModelX._▷oᴹ O H (ModelX.εᴹ O H)))) O)) (cm∘ N3 (upm N3 (CompG.ιΘ₂ τ O H (C2.L2.mc₂ O H mv cmp lc tr) O' H' (C2.L2.mc₂ O' H' mv' cmp' lc' tr') eO) (Restr.RτD₃ τ (ModelX._▷oᴹ O H (ModelX._▷oᴹ O H (ModelX.εᴹ O H))) (rx N3 (!m N3 (ModelX._▷oᴹ O H (ModelX._▷oᴹ O H (ModelX.εᴹ O H)))) O))) (χm N3 {Γ = (ModelX._▷oᴹ O' H' (ModelX._▷oᴹ O' H' (ModelX.εᴹ O' H')))} {(rx N3 (!m N3 (ModelX._▷oᴹ O' H' (ModelX._▷oᴹ O' H' (ModelX.εᴹ O' H')))) O')} {rx N3 (CompG.ιΘ₂ τ O H (C2.L2.mc₂ O H mv cmp lc tr) O' H' (C2.L2.mc₂ O' H' mv' cmp' lc' tr') eO) (Restr.RτD₃ τ (ModelX._▷oᴹ O H (ModelX._▷oᴹ O H (ModelX.εᴹ O H))) (rx N3 (!m N3 (ModelX._▷oᴹ O H (ModelX._▷oᴹ O H (ModelX.εᴹ O H)))) O))} (CtxStep.Obj.eAo τ O O' eO {Γ' = (ModelX._▷oᴹ O' H' (ModelX._▷oᴹ O' H' (ModelX.εᴹ O' H')))} {Γ = (ModelX._▷oᴹ O H (ModelX._▷oᴹ O H (ModelX.εᴹ O H)))} (CompG.ιΘ₂ τ O H (C2.L2.mc₂ O H mv cmp lc tr) O' H' (C2.L2.mc₂ O' H' mv' cmp' lc' tr') eO)))))
  tm₃ = reflᵉ

  ----------------------------------------------------------------------
  -- The former relations the chain supplies.

  FR₃Ty : SSet₁
  FR₃Ty = (σ₂ : Thᵉ N3 (suc d'))
    (Ca₁ Cb₁ Cc₁ : LvlR.CS' (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O))) (τ ⊙ᵉ σ₂)) (Ca₂ Cb₂ Cc₂ : LvlR.CS' (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O'))) σ₂)
    (La₁ : LvlR.CL (sndᵉ (ext (suc (suc (suc zero))) (ε (suc (suc (suc zero)))) O)) (τ ⊙ᵉ σ₂) Ca₁) (Lb₁ : LvlR.CL (sndᵉ (ext (suc (suc (suc zero))) (ε (suc (suc (suc zero)))) O)) (τ ⊙ᵉ σ₂) Cb₁) (Lc₁ : LvlR.CL (sndᵉ (ext (suc (suc (suc zero))) (ε (suc (suc (suc zero)))) O)) (τ ⊙ᵉ σ₂) Cc₁)
    (La₂ : LvlR.CL (sndᵉ (ext (suc (suc (suc zero))) (ε (suc (suc (suc zero)))) O')) σ₂ Ca₂) (Lb₂ : LvlR.CL (sndᵉ (ext (suc (suc (suc zero))) (ε (suc (suc (suc zero)))) O')) σ₂ Cb₂) (Lc₂ : LvlR.CL (sndᵉ (ext (suc (suc (suc zero))) (ε (suc (suc (suc zero)))) O')) σ₂ Cc₂)
    (R₂₃₁ : DSk (suc (suc zero)) (prod (suc (suc zero)) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O)) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O))) (fstᵉ H) (τ ⊙ᵉ σ₂) (Cb₁ , Cc₁)) (R₁₂₁ : DSk (suc (suc zero)) (prod (suc (suc zero)) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O)) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O))) (fstᵉ H) (τ ⊙ᵉ σ₂) (Ca₁ , Cb₁))
    (R₂₃₂ : DSk (suc (suc zero)) (prod (suc (suc zero)) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O')) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O'))) (fstᵉ H') σ₂ (Cb₂ , Cc₂)) (R₁₂₂ : DSk (suc (suc zero)) (prod (suc (suc zero)) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O')) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O'))) (fstᵉ H') σ₂ (Ca₂ , Cb₂))
    (u₁ : sndᵉ H (τ ⊙ᵉ σ₂) (Cb₁ , Cc₁) (Lb₁ , Lc₁) R₂₃₁) (w₁ : sndᵉ H (τ ⊙ᵉ σ₂) (Ca₁ , Cb₁) (La₁ , Lb₁) R₁₂₁)
    (u₂ : sndᵉ H' σ₂ (Cb₂ , Cc₂) (Lb₂ , Lc₂) R₂₃₂) (w₂ : sndᵉ H' σ₂ (Ca₂ , Cb₂) (La₂ , Lb₂) R₁₂₂)
    → DCoX (suc (suc zero)) {Γ = ε (suc (suc zero))} {ε (suc (suc zero))} {(fstᵉ O')} {(fstᵉ O)} {(suc (suc zero))} {σ₂} {τ ⊙ᵉ σ₂} {fst Ca₂} {fst Ca₁} (snd Ca₂) (snd Ca₁) → DCoX (suc (suc zero)) {Γ = ε (suc (suc zero))} {ε (suc (suc zero))} {(fstᵉ O')} {(fstᵉ O)} {(suc (suc zero))} {σ₂} {τ ⊙ᵉ σ₂} {fst Cb₂} {fst Cb₁} (snd Cb₂) (snd Cb₁) → DCoX (suc (suc zero)) {Γ = ε (suc (suc zero))} {ε (suc (suc zero))} {(fstᵉ O')} {(fstᵉ O)} {(suc (suc zero))} {σ₂} {τ ⊙ᵉ σ₂} {fst Cc₂} {fst Cc₁} (snd Cc₂) (snd Cc₁)
    → CoeOf (snd La₂) (snd La₁) → CoeOf (snd Lb₂) (snd Lb₁) → CoeOf (snd Lc₂) (snd Lc₁)
    → DCoX (suc (suc zero)) {Γ = (prod (suc (suc zero)) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O')) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O')))} {(prod (suc (suc zero)) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O)) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O)))} {(fstᵉ H')} {(fstᵉ H)} {(suc (suc zero))} {σ₂} {τ ⊙ᵉ σ₂} {Cb₂ , Cc₂} {Cb₁ , Cc₁} R₂₃₂ R₂₃₁
    → DCoX (suc (suc zero)) {Γ = (prod (suc (suc zero)) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O')) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O')))} {(prod (suc (suc zero)) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O)) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O)))} {(fstᵉ H')} {(fstᵉ H)} {(suc (suc zero))} {σ₂} {τ ⊙ᵉ σ₂} {Ca₂ , Cb₂} {Ca₁ , Cb₁} R₁₂₂ R₁₂₁
    → CoeOf u₂ u₁ → CoeOf w₂ w₁
    → CoeOf (lc' σ₂ Ca₂ Cb₂ Cc₂ La₂ Lb₂ Lc₂ R₂₃₂ R₁₂₂ u₂ w₂) (lc (τ ⊙ᵉ σ₂) Ca₁ Cb₁ Cc₁ La₁ Lb₁ Lc₁ R₂₃₁ R₁₂₁ u₁ w₁)

  FR₂Ty : SSet₁
  FR₂Ty = (σ₂ : Thᵉ N2 (suc d'))
    (Ca₁ Cb₁ Cc₁ : LvlR.CS' (sndᵉ (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O)))) (τ ⊙ᵉ σ₂)) (Ca₂ Cb₂ Cc₂ : LvlR.CS' (sndᵉ (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O')))) σ₂)
    (La₁ : LvlR.CL (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O))) (τ ⊙ᵉ σ₂) Ca₁) (Lb₁ : LvlR.CL (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O))) (τ ⊙ᵉ σ₂) Cb₁) (Lc₁ : LvlR.CL (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O))) (τ ⊙ᵉ σ₂) Cc₁)
    (La₂ : LvlR.CL (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O'))) σ₂ Ca₂) (Lb₂ : LvlR.CL (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O'))) σ₂ Cb₂) (Lc₂ : LvlR.CL (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O'))) σ₂ Cc₂)
    (R₂₃₁ : DSk (suc zero) (prod (suc zero) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O))) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O)))) (fstᵉ (fstᵉ H)) (τ ⊙ᵉ σ₂) (Cb₁ , Cc₁)) (R₁₂₁ : DSk (suc zero) (prod (suc zero) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O))) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O)))) (fstᵉ (fstᵉ H)) (τ ⊙ᵉ σ₂) (Ca₁ , Cb₁))
    (R₂₃₂ : DSk (suc zero) (prod (suc zero) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O'))) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O')))) (fstᵉ (fstᵉ H')) σ₂ (Cb₂ , Cc₂)) (R₁₂₂ : DSk (suc zero) (prod (suc zero) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O'))) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O')))) (fstᵉ (fstᵉ H')) σ₂ (Ca₂ , Cb₂))
    (u₁ : sndᵉ (fstᵉ H) (τ ⊙ᵉ σ₂) (Cb₁ , Cc₁) (Lb₁ , Lc₁) R₂₃₁) (w₁ : sndᵉ (fstᵉ H) (τ ⊙ᵉ σ₂) (Ca₁ , Cb₁) (La₁ , Lb₁) R₁₂₁)
    (u₂ : sndᵉ (fstᵉ H') σ₂ (Cb₂ , Cc₂) (Lb₂ , Lc₂) R₂₃₂) (w₂ : sndᵉ (fstᵉ H') σ₂ (Ca₂ , Cb₂) (La₂ , Lb₂) R₁₂₂)
    → DCoX (suc zero) {Γ = ε (suc zero)} {ε (suc zero)} {(fstᵉ (fstᵉ O'))} {(fstᵉ (fstᵉ O))} {(suc zero)} {σ₂} {τ ⊙ᵉ σ₂} {fst Ca₂} {fst Ca₁} (snd Ca₂) (snd Ca₁) → DCoX (suc zero) {Γ = ε (suc zero)} {ε (suc zero)} {(fstᵉ (fstᵉ O'))} {(fstᵉ (fstᵉ O))} {(suc zero)} {σ₂} {τ ⊙ᵉ σ₂} {fst Cb₂} {fst Cb₁} (snd Cb₂) (snd Cb₁) → DCoX (suc zero) {Γ = ε (suc zero)} {ε (suc zero)} {(fstᵉ (fstᵉ O'))} {(fstᵉ (fstᵉ O))} {(suc zero)} {σ₂} {τ ⊙ᵉ σ₂} {fst Cc₂} {fst Cc₁} (snd Cc₂) (snd Cc₁)
    → CoeOf (snd La₂) (snd La₁) → CoeOf (snd Lb₂) (snd Lb₁) → CoeOf (snd Lc₂) (snd Lc₁)
    → DCoX (suc zero) {Γ = (prod (suc zero) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O'))) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O'))))} {(prod (suc zero) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O))) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O))))} {(fstᵉ (fstᵉ H'))} {(fstᵉ (fstᵉ H))} {(suc zero)} {σ₂} {τ ⊙ᵉ σ₂} {Cb₂ , Cc₂} {Cb₁ , Cc₁} R₂₃₂ R₂₃₁
    → DCoX (suc zero) {Γ = (prod (suc zero) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O'))) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O'))))} {(prod (suc zero) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O))) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O))))} {(fstᵉ (fstᵉ H'))} {(fstᵉ (fstᵉ H))} {(suc zero)} {σ₂} {τ ⊙ᵉ σ₂} {Ca₂ , Cb₂} {Ca₁ , Cb₁} R₁₂₂ R₁₂₁
    → CoeOf u₂ u₁ → CoeOf w₂ w₁
    → CoeOf (cmp' σ₂ Ca₂ Cb₂ Cc₂ La₂ Lb₂ Lc₂ R₂₃₂ R₁₂₂ u₂ w₂) (cmp (τ ⊙ᵉ σ₂) Ca₁ Cb₁ Cc₁ La₁ Lb₁ Lc₁ R₂₃₁ R₁₂₁ u₁ w₁)

  FR1Ty : SSet₁
  FR1Ty = (σ₂ : Thᵉ N1 (suc d'))
    (la₁ lb₁ lc₁ : LvlR.CL (sndᵉ (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O)))) (τ ⊙ᵉ σ₂) tt) (la₂ lb₂ lc₂ : LvlR.CL (sndᵉ (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O')))) σ₂ tt)
    (u₁ : sndᵉ (fstᵉ (fstᵉ H)) (τ ⊙ᵉ σ₂) tt (lb₁ , lc₁) tt) (w₁ : sndᵉ (fstᵉ (fstᵉ H)) (τ ⊙ᵉ σ₂) tt (la₁ , lb₁) tt)
    (u₂ : sndᵉ (fstᵉ (fstᵉ H')) σ₂ tt (lb₂ , lc₂) tt) (w₂ : sndᵉ (fstᵉ (fstᵉ H')) σ₂ tt (la₂ , lb₂) tt)
    → CoeOf (snd la₂) (snd la₁) → CoeOf (snd lb₂) (snd lb₁) → CoeOf (snd lc₂) (snd lc₁)
    → CoeOf u₂ u₁ → CoeOf w₂ w₁
    → CoeOf (mv' σ₂ la₂ lb₂ lc₂ u₂ w₂) (mv (τ ⊙ᵉ σ₂) la₁ lb₁ lc₁ u₁ w₁)
