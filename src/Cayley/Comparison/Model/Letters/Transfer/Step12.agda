{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- The transfer's statement over free data and paths, so that its spelling at
-- level 4 is reached by conversion.
--
-- L4's Tr3AtTy mentions, at level 3, the projections of level-4 terms
-- (fstᵉ (pr ₑ4 …), fstᵉ (CompM.w2 …), fstᵉ (rx ₑ4 …), …).  Respelling
-- them as level-3 operations at a concrete level unfolds both sides
-- (over 300 s).  So:
--
--   V         at a variable level, paths from each such projection to
--             the level-3 operation on the projected leaves (reflexivity;
--             free there);
--   TLd       over leaf data (Θ, object maps, the maps p₁₂, p₂₃, p₁₃, wk,
--             w2, the types H12, H13, the context Γ₃, the type Y₃, a
--             section m) and those paths: L4's Tr3AtTy with each leaf in
--             its place, and a transport along a path at each step that
--             L4 types by conversion (eI: the index equation, by J);
--   convL0    at the level-4 leaves and V's paths, with the section m
--             and the boundary composite B abstract, TLd's statement is
--             L4's Tr3AtTy by conversion (seconds; with the actual section
--             and boundary composite, over 240 s).
------------------------------------------------------------------------

module Cayley.Comparison.Model.Letters.Transfer.Step12 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; _≡ᵉ_ ; reflᵉ ; _≡ᶠ_ ; reflᶠ ; symᶠ ; apᶠ ; coeᶠ ; Thᵉ)
open import Cayley.Comparison.Model.OuterSigma using (fstᵉ ; sndᵉ)
open import Cayley.Comparison.Model.Contexts
open import Cayley.Comparison.Model.Terms using (ε ; ext ; DSec ; dsk)
open import Cayley.Comparison.Model.SectionMaps using (prod ; pr)
open import Cayley.Comparison.Model.Reindexing using (rx ; CMap ; cmS) renaming (φ to φR)
open import Cayley.Comparison.Model.Substitution using (wkm)
open import Cayley.Comparison.Model.MapComposition using (cm∘)
open import Cayley.Comparison.Model.Clauses using (module Model)
open import Cayley.Comparison.Model.Interpretation.Composition using (module CompM)
open import Cayley.Comparison.Model.Letters.Composition.Step01 using (module C1)
open import Cayley.Comparison.Model.Letters.Composition.Step02 using (module C2)
open import Cayley.Comparison.Model.Letters.Base using (ₑ3)
open import Cayley.Comparison.Model.Letters.Strict.HigherLevels using (ₑ4)
open import Cayley.Comparison.Model.Letters.Transfer.Step01 using (module L4)
open import Cayley.Comparison.Model.Letters.Transfer.Step10 using (_≡ˢ_ ; reflˢ ; trS ; trI)

------------------------------------------------------------------------
-- At a variable level: the projections of level-(k+1) terms are the
-- level-k operations on the projected leaves.

module V (k : ℕᵉ) {d : ℕᵉ} (O : DTw (suc k) (ε (suc k) {d})) (H : DTw (suc k) (prod (suc k) (ext (suc k) (ε (suc k)) O) (ext (suc k) (ε (suc k)) O))) where

  ep₁₂ : fstᵉ (pr (suc k) (CompM.x₁ O H) (CompM.x₂ O H)) ≡ᵉ pr k (fstᵉ (CompM.x₁ O H)) (fstᵉ (CompM.x₂ O H))
  ep₁₂ = reflᵉ

  ep₂₃ : fstᵉ (pr (suc k) (CompM.x₂ O H) (CompM.x₃ O H)) ≡ᵉ pr k (fstᵉ (CompM.x₂ O H)) (fstᵉ (CompM.x₃ O H))
  ep₂₃ = reflᵉ

  ep₁₃ : fstᵉ (pr (suc k) (CompM.x₁ O H) (CompM.x₃ O H)) ≡ᵉ pr k (fstᵉ (CompM.x₁ O H)) (fstᵉ (CompM.x₃ O H))
  ep₁₃ = reflᵉ

  ewk : fstᵉ (Model.wkᴹ O H {CompM.Θ₃ O H} {CompM.Hbc O H}) ≡ᵉ wkm k (fstᵉ (CompM.Θ₃ O H)) (rx k (fstᵉ (pr (suc k) (CompM.x₂ O H) (CompM.x₃ O H))) (fstᵉ H))
  ewk = reflᵉ

  e12 : fstᵉ (rx (suc k) (pr (suc k) (CompM.x₁ O H) (CompM.x₂ O H)) H) ≡ˢ rx k (fstᵉ (pr (suc k) (CompM.x₁ O H) (CompM.x₂ O H))) (fstᵉ H)
  e12 = reflˢ

  e13 : fstᵉ (rx (suc k) (pr (suc k) (CompM.x₁ O H) (CompM.x₃ O H)) H) ≡ˢ rx k (fstᵉ (pr (suc k) (CompM.x₁ O H) (CompM.x₃ O H))) (fstᵉ H)
  e13 = reflˢ

  eΓ : fstᵉ (CompM.G O H) ≡ˢ ext k (ext k (fstᵉ (CompM.Θ₃ O H)) (rx k (fstᵉ (pr (suc k) (CompM.x₂ O H) (CompM.x₃ O H))) (fstᵉ H)))
                                  (rx k (fstᵉ (Model.wkᴹ O H {CompM.Θ₃ O H} {CompM.Hbc O H})) (fstᵉ (rx (suc k) (pr (suc k) (CompM.x₁ O H) (CompM.x₂ O H)) H)))
  eΓ = reflˢ

  ew2 : trS (λ Γ → CMap k Γ (fstᵉ (CompM.Θ₃ O H))) eΓ (fstᵉ (CompM.w2 O H))
        ≡ᵉ cm∘ k (fstᵉ (Model.wkᴹ O H {CompM.Θ₃ O H} {CompM.Hbc O H}))
                 (wkm k (ext k (fstᵉ (CompM.Θ₃ O H)) (rx k (fstᵉ (pr (suc k) (CompM.x₂ O H) (CompM.x₃ O H))) (fstᵉ H)))
                        (rx k (fstᵉ (Model.wkᴹ O H {CompM.Θ₃ O H} {CompM.Hbc O H})) (fstᵉ (rx (suc k) (pr (suc k) (CompM.x₁ O H) (CompM.x₂ O H)) H))))
  ew2 = reflᵉ

  eY : fstᵉ (CompM.Hac O H) ≡ˢ rx k (fstᵉ (CompM.w2 O H)) (fstᵉ (rx (suc k) (pr (suc k) (CompM.x₁ O H) (CompM.x₃ O H)) H))
  eY = reflˢ

------------------------------------------------------------------------
-- Over T3E's parameters: the transfer over leaf data.

module TL {d : ℕᵉ} (O₄ : DTw ₑ4 (ε ₑ4 {d}))
          (H₄ : DTw ₑ4 (prod ₑ4 (ext ₑ4 (ε ₑ4) O₄) (ext ₑ4 (ε ₑ4) O₄)))
          (mv' : (v : Thᵉ (suc zero) (suc d)) (la lb lc : LvlR.CL (sndᵉ (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ (fstᵉ O₄))))) v tt)
               → sndᵉ (fstᵉ (fstᵉ (fstᵉ H₄))) v tt (lb , lc) tt → sndᵉ (fstᵉ (fstᵉ (fstᵉ H₄))) v tt (la , lb) tt → sndᵉ (fstᵉ (fstᵉ (fstᵉ H₄))) v tt (la , lc) tt)
          (cmp : C1.LComp1 (fstᵉ (fstᵉ O₄)) (fstᵉ (fstᵉ H₄)) mv')
          (cmp2 : C2.LComp2 (fstᵉ O₄) (fstᵉ H₄) mv' cmp)
          (E : C2.Tr2Ty (fstᵉ O₄) (fstᵉ H₄) mv' cmp) where

  -- the index equation, by J on the leaf data's paths
  eIf : (Θ : CTw ₑ3 d) (x₁ x₂ x₃ : CMap ₑ3 Θ (ext ₑ3 (ε ₑ3) (fstᵉ O₄)))
        (p₁₂ : CMap ₑ3 Θ (prod ₑ3 (ext ₑ3 (ε ₑ3) (fstᵉ O₄)) (ext ₑ3 (ε ₑ3) (fstᵉ O₄)))) (ep₁₂ : p₁₂ ≡ᵉ pr ₑ3 x₁ x₂)
        (p₂₃ : CMap ₑ3 Θ (prod ₑ3 (ext ₑ3 (ε ₑ3) (fstᵉ O₄)) (ext ₑ3 (ε ₑ3) (fstᵉ O₄)))) (ep₂₃ : p₂₃ ≡ᵉ pr ₑ3 x₂ x₃)
        (p₁₃ : CMap ₑ3 Θ (prod ₑ3 (ext ₑ3 (ε ₑ3) (fstᵉ O₄)) (ext ₑ3 (ε ₑ3) (fstᵉ O₄)))) (ep₁₃ : p₁₃ ≡ᵉ pr ₑ3 x₁ x₃)
        (wk : CMap ₑ3 (ext ₑ3 Θ (rx ₑ3 p₂₃ (fstᵉ H₄))) Θ) (ewk : wk ≡ᵉ wkm ₑ3 Θ (rx ₑ3 p₂₃ (fstᵉ H₄)))
        (H12 : DTw ₑ3 Θ) (e12 : H12 ≡ˢ rx ₑ3 p₁₂ (fstᵉ H₄))
        (Γ₃ : CTw ₑ3 d) (eΓ : Γ₃ ≡ˢ ext ₑ3 (ext ₑ3 Θ (rx ₑ3 p₂₃ (fstᵉ H₄))) (rx ₑ3 wk H12))
        (w2 : CMap ₑ3 Γ₃ Θ) (ew2 : trS (λ Γ → CMap ₑ3 Γ Θ) eΓ w2 ≡ᵉ cm∘ ₑ3 wk (wkm ₑ3 (ext ₑ3 Θ (rx ₑ3 p₂₃ (fstᵉ H₄))) (rx ₑ3 wk H12)))
        (σ : Thᵉ ₑ4 (suc d)) (s : CS ₑ3 Γ₃ σ)
      → cmS ₑ3 p₁₃ σ (cmS ₑ3 w2 σ s)
        ≡ᶠ (fst (cmS ₑ3 p₁₂ σ (cmS ₑ3 wk σ (fst (trI (λ Γ → CS ₑ3 Γ σ) eΓ s)))) , snd (cmS ₑ3 p₂₃ σ (fst (fst (trI (λ Γ → CS ₑ3 Γ σ) eΓ s)))))
  eIf Θ x₁ x₂ x₃ _ reflᵉ _ reflᵉ _ reflᵉ _ reflᵉ _ reflˢ _ reflˢ _ reflᵉ σ s = reflᶠ

  -- the index equation of the second input, by J on the maps' paths
  eI12f : (Θ : CTw ₑ3 d) (x₁ x₂ x₃ : CMap ₑ3 Θ (ext ₑ3 (ε ₑ3) (fstᵉ O₄)))
          (p₁₂ : CMap ₑ3 Θ (prod ₑ3 (ext ₑ3 (ε ₑ3) (fstᵉ O₄)) (ext ₑ3 (ε ₑ3) (fstᵉ O₄)))) (ep₁₂ : p₁₂ ≡ᵉ pr ₑ3 x₁ x₂)
          (p₂₃ : CMap ₑ3 Θ (prod ₑ3 (ext ₑ3 (ε ₑ3) (fstᵉ O₄)) (ext ₑ3 (ε ₑ3) (fstᵉ O₄)))) (ep₂₃ : p₂₃ ≡ᵉ pr ₑ3 x₂ x₃)
          (wk : CMap ₑ3 (ext ₑ3 Θ (rx ₑ3 p₂₃ (fstᵉ H₄))) Θ) (ewk : wk ≡ᵉ wkm ₑ3 Θ (rx ₑ3 p₂₃ (fstᵉ H₄)))
          (H12 : DTw ₑ3 Θ) (σ : Thᵉ ₑ4 (suc d)) (t : CS ₑ3 (ext ₑ3 (ext ₑ3 Θ (rx ₑ3 p₂₃ (fstᵉ H₄))) (rx ₑ3 wk H12)) σ)
        → cmS ₑ3 p₁₂ σ (cmS ₑ3 wk σ (fst t)) ≡ᶠ (fst (cmS ₑ3 p₁₂ σ (cmS ₑ3 wk σ (fst t))) , fst (cmS ₑ3 p₂₃ σ (fst (fst t))))
  eI12f Θ x₁ x₂ x₃ _ reflᵉ _ reflᵉ _ reflᵉ H12 σ t = reflᶠ

  module TLd (B : (σ : Thᵉ ₑ4 (suc d)) (Ca Cb Cc : LvlR.CS' (sndᵉ (ext ₑ3 (ε ₑ3) (fstᵉ O₄))) σ)
                → DSk ₑ3 (prod ₑ3 (ext ₑ3 (ε ₑ3) (fstᵉ O₄)) (ext ₑ3 (ε ₑ3) (fstᵉ O₄))) (fstᵉ H₄) σ (Cb , Cc)
                → DSk ₑ3 (prod ₑ3 (ext ₑ3 (ε ₑ3) (fstᵉ O₄)) (ext ₑ3 (ε ₑ3) (fstᵉ O₄))) (fstᵉ H₄) σ (Ca , Cb)
                → DSk ₑ3 (prod ₑ3 (ext ₑ3 (ε ₑ3) (fstᵉ O₄)) (ext ₑ3 (ε ₑ3) (fstᵉ O₄))) (fstᵉ H₄) σ (Ca , Cc))
             (Θ : CTw ₑ3 d) (x₁ x₂ x₃ : CMap ₑ3 Θ (ext ₑ3 (ε ₑ3) (fstᵉ O₄)))
             (p₁₂ : CMap ₑ3 Θ (prod ₑ3 (ext ₑ3 (ε ₑ3) (fstᵉ O₄)) (ext ₑ3 (ε ₑ3) (fstᵉ O₄)))) (ep₁₂ : p₁₂ ≡ᵉ pr ₑ3 x₁ x₂)
             (p₂₃ : CMap ₑ3 Θ (prod ₑ3 (ext ₑ3 (ε ₑ3) (fstᵉ O₄)) (ext ₑ3 (ε ₑ3) (fstᵉ O₄)))) (ep₂₃ : p₂₃ ≡ᵉ pr ₑ3 x₂ x₃)
             (p₁₃ : CMap ₑ3 Θ (prod ₑ3 (ext ₑ3 (ε ₑ3) (fstᵉ O₄)) (ext ₑ3 (ε ₑ3) (fstᵉ O₄)))) (ep₁₃ : p₁₃ ≡ᵉ pr ₑ3 x₁ x₃)
             (wk : CMap ₑ3 (ext ₑ3 Θ (rx ₑ3 p₂₃ (fstᵉ H₄))) Θ) (ewk : wk ≡ᵉ wkm ₑ3 Θ (rx ₑ3 p₂₃ (fstᵉ H₄)))
             (H12 : DTw ₑ3 Θ) (e12 : H12 ≡ˢ rx ₑ3 p₁₂ (fstᵉ H₄))
             (H13 : DTw ₑ3 Θ) (e13 : H13 ≡ˢ rx ₑ3 p₁₃ (fstᵉ H₄))
             (Γ₃ : CTw ₑ3 d) (eΓ : Γ₃ ≡ˢ ext ₑ3 (ext ₑ3 Θ (rx ₑ3 p₂₃ (fstᵉ H₄))) (rx ₑ3 wk H12))
             (w2 : CMap ₑ3 Γ₃ Θ) (ew2 : trS (λ Γ → CMap ₑ3 Γ Θ) eΓ w2 ≡ᵉ cm∘ ₑ3 wk (wkm ₑ3 (ext ₑ3 Θ (rx ₑ3 p₂₃ (fstᵉ H₄))) (rx ₑ3 wk H12)))
             (Y₃ : DTw ₑ3 Γ₃) (eY : Y₃ ≡ˢ rx ₑ3 w2 H13)
             (m : DSec ₑ3 Γ₃ Y₃) where

    sT : (σ : Thᵉ ₑ4 (suc d)) → CS ₑ3 Γ₃ σ → CS ₑ3 (ext ₑ3 (ext ₑ3 Θ (rx ₑ3 p₂₃ (fstᵉ H₄))) (rx ₑ3 wk H12)) σ
    sT σ s = trI (λ Γ → CS ₑ3 Γ σ) eΓ s

    RoutL : (σ : Thᵉ ₑ4 (suc d)) (s : CS ₑ3 Γ₃ σ)
         → DSk ₑ3 (prod ₑ3 (ext ₑ3 (ε ₑ3) (fstᵉ O₄)) (ext ₑ3 (ε ₑ3) (fstᵉ O₄))) (fstᵉ H₄) σ (cmS ₑ3 p₁₃ σ (cmS ₑ3 w2 σ s))
    RoutL σ s = φR ₑ3 p₁₃ (fstᵉ H₄) σ (cmS ₑ3 w2 σ s)
                  (trI (λ A → DSk ₑ3 Θ A σ (cmS ₑ3 w2 σ s)) e13 (φR ₑ3 w2 H13 σ s (trI (λ Y → DSk ₑ3 Γ₃ Y σ s) eY (dsk ₑ3 Γ₃ Y₃ m σ s))))

    R23L : (σ : Thᵉ ₑ4 (suc d)) (s : CS ₑ3 Γ₃ σ)
        → DSk ₑ3 (prod ₑ3 (ext ₑ3 (ε ₑ3) (fstᵉ O₄)) (ext ₑ3 (ε ₑ3) (fstᵉ O₄))) (fstᵉ H₄) σ (cmS ₑ3 p₂₃ σ (fst (fst (sT σ s))))
    R23L σ s = φR ₑ3 p₂₃ (fstᵉ H₄) σ (fst (fst (sT σ s))) (snd (fst (sT σ s)))

    R12L : (σ : Thᵉ ₑ4 (suc d)) (s : CS ₑ3 Γ₃ σ)
        → DSk ₑ3 (prod ₑ3 (ext ₑ3 (ε ₑ3) (fstᵉ O₄)) (ext ₑ3 (ε ₑ3) (fstᵉ O₄))) (fstᵉ H₄) σ (cmS ₑ3 p₁₂ σ (cmS ₑ3 wk σ (fst (sT σ s))))
    R12L σ s = φR ₑ3 p₁₂ (fstᵉ H₄) σ (cmS ₑ3 wk σ (fst (sT σ s)))
                 (trI (λ A → DSk ₑ3 Θ A σ (cmS ₑ3 wk σ (fst (sT σ s)))) e12 (φR ₑ3 wk H12 σ (fst (sT σ s)) (snd (sT σ s))))

    TrLAt : Thᵉ ₑ4 (suc d) → SSet
    TrLAt σ = (s : CS ₑ3 Γ₃ σ)
            → RoutL σ s
              ≡ᶠ coeᶠ (apᶠ (DSk ₑ3 (prod ₑ3 (ext ₑ3 (ε ₑ3) (fstᵉ O₄)) (ext ₑ3 (ε ₑ3) (fstᵉ O₄))) (fstᵉ H₄) σ)
                           (symᶠ (eIf Θ x₁ x₂ x₃ p₁₂ ep₁₂ p₂₃ ep₂₃ p₁₃ ep₁₃ wk ewk H12 e12 Γ₃ eΓ w2 ew2 σ s)))
                      (B σ (fst (cmS ₑ3 p₁₂ σ (cmS ₑ3 wk σ (fst (sT σ s))))) (fst (cmS ₑ3 p₂₃ σ (fst (fst (sT σ s)))))
                            (snd (cmS ₑ3 p₂₃ σ (fst (fst (sT σ s))))) (R23L σ s)
                            (coeᶠ (apᶠ (DSk ₑ3 (prod ₑ3 (ext ₑ3 (ε ₑ3) (fstᵉ O₄)) (ext ₑ3 (ε ₑ3) (fstᵉ O₄))) (fstᵉ H₄) σ)
                                       (eI12f Θ x₁ x₂ x₃ p₁₂ ep₁₂ p₂₃ ep₂₃ wk ewk H12 σ (sT σ s)))
                                  (R12L σ s)))

  -- at the level-4 leaves, with the section and the boundary composite
  -- abstract: L4's statement
  convL0 : (m : DSec ₑ3 (fstᵉ (CompM.G O₄ H₄)) (fstᵉ (CompM.Hac O₄ H₄))) (B : (σ : Thᵉ ₑ4 (suc d)) (Ca Cb Cc : LvlR.CS' (sndᵉ (ext ₑ3 (ε ₑ3) (fstᵉ O₄))) σ)
                → DSk ₑ3 (prod ₑ3 (ext ₑ3 (ε ₑ3) (fstᵉ O₄)) (ext ₑ3 (ε ₑ3) (fstᵉ O₄))) (fstᵉ H₄) σ (Cb , Cc)
                → DSk ₑ3 (prod ₑ3 (ext ₑ3 (ε ₑ3) (fstᵉ O₄)) (ext ₑ3 (ε ₑ3) (fstᵉ O₄))) (fstᵉ H₄) σ (Ca , Cb)
                → DSk ₑ3 (prod ₑ3 (ext ₑ3 (ε ₑ3) (fstᵉ O₄)) (ext ₑ3 (ε ₑ3) (fstᵉ O₄))) (fstᵉ H₄) σ (Ca , Cc))
           (σ : Thᵉ ₑ4 (suc d))
         → TLd.TrLAt B (fstᵉ (CompM.Θ₃ O₄ H₄)) (fstᵉ (CompM.x₁ O₄ H₄)) (fstᵉ (CompM.x₂ O₄ H₄)) (fstᵉ (CompM.x₃ O₄ H₄))
                    (fstᵉ (pr ₑ4 (CompM.x₁ O₄ H₄) (CompM.x₂ O₄ H₄))) (V.ep₁₂ ₑ3 O₄ H₄)
                    (fstᵉ (pr ₑ4 (CompM.x₂ O₄ H₄) (CompM.x₃ O₄ H₄))) (V.ep₂₃ ₑ3 O₄ H₄)
                    (fstᵉ (pr ₑ4 (CompM.x₁ O₄ H₄) (CompM.x₃ O₄ H₄))) (V.ep₁₃ ₑ3 O₄ H₄)
                    (fstᵉ (Model.wkᴹ O₄ H₄ {CompM.Θ₃ O₄ H₄} {CompM.Hbc O₄ H₄})) (V.ewk ₑ3 O₄ H₄)
                    (fstᵉ (rx ₑ4 (pr ₑ4 (CompM.x₁ O₄ H₄) (CompM.x₂ O₄ H₄)) H₄)) (V.e12 ₑ3 O₄ H₄)
                    (fstᵉ (rx ₑ4 (pr ₑ4 (CompM.x₁ O₄ H₄) (CompM.x₃ O₄ H₄)) H₄)) (V.e13 ₑ3 O₄ H₄)
                    (fstᵉ (CompM.G O₄ H₄)) (V.eΓ ₑ3 O₄ H₄)
                    (fstᵉ (CompM.w2 O₄ H₄)) (V.ew2 ₑ3 O₄ H₄)
                    (fstᵉ (CompM.Hac O₄ H₄)) (V.eY ₑ3 O₄ H₄)
                    m σ
         → L4.Tr3AtTy O₄ H₄ m B σ
  convL0 m B σ h = h
