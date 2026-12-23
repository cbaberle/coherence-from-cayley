{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- The transfer at a 3-face: the boundary of the composite of a generic pair
-- is the composite of the boundaries, triangles included.
--
-- Over T3E's parameters, in the spelling of Transfer.Step13:
--
--   hE₁        Transfer.Step13's edge statement: reflᶠ;
--   BrT₂Ty, hT the triangle statement: mc₂'s triangle label is joined in
--              T3T.TotY3 to cmp2 of its inputs, by tcI along E;
--   AtT        the output's chain at a triangle (dE3, HZ3) and the triangles
--              of the transfer (gen3), by Transfer.Step09's lemmas;
--   RoutC, R23C, R12C, TrCm
--              L4's Rout₄, R23₄, R12₄ and Tr3AtTy in this spelling, over
--              any section m and boundary composite B (B3Ty);
--   tr3C       the transfer at mc₂ and T3E's Bc, with no hypotheses
--              (gen3 after gen2, over hE₁ and hT).
------------------------------------------------------------------------

module Cayley.Comparison.Model.Letters.Transfer.Step14 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; _≡ᶠ_ ; reflᶠ ; symᶠ ; apᶠ ; coeᶠ ; Thᵉ ; done ; keep ; skip ; _⊙ᵉ_ ; ix-tab)
open import Cayley.Comparison.Model.OuterTransport using (_∙ᶠ_)
open import Cayley.Comparison.Model.OuterSigma using (fstᵉ ; sndᵉ)
open import Cayley.Comparison.Model.Contexts
open import Cayley.Comparison.Model.Terms using (ε ; ext ; DSec ; dsk ; dres-dsk)
open import Cayley.Comparison.Model.SectionMaps using (prod ; pr)
open import Cayley.Comparison.Model.Interpretation.Composition using (module CompM)
open import Cayley.Comparison.Model.Reindexing using (rx ; φ ; cmS)
open import Cayley.Comparison.Model.Clauses using (module Model)
open import Cayley.Comparison.Model.Letters.Composition.Step01 using (module C1)
open import Cayley.Comparison.Model.Letters.Composition.Step02
open import Cayley.Comparison.Model.Letters.Base using (ₑ3)
open import Cayley.Comparison.Model.Letters.Strict.HigherLevels using (ₑ4)
open import Cayley.Comparison.Model.Letters.Transfer.Step04 using (module C3B)
open import Cayley.Comparison.Model.Letters.Transfer.Step08 using (module T3E)
open import Cayley.Comparison.Model.Letters.Transfer.Step09 using (module T3T ; pc4 ; tcI)
import Cayley.Comparison.Model.Letters.Transfer.Step13 as TR0

module TR1C {d : ℕᵉ} (O₄ : DTw ₑ4 (ε ₑ4 {d}))
           (H₄ : DTw ₑ4 (prod ₑ4 (ext ₑ4 (ε ₑ4) O₄) (ext ₑ4 (ε ₑ4) O₄)))
           (mv' : (v : Thᵉ (suc zero) (suc d)) (la lb lc : LvlR.CL (sndᵉ (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ (fstᵉ O₄))))) v tt)
                → sndᵉ (fstᵉ (fstᵉ (fstᵉ H₄))) v tt (lb , lc) tt → sndᵉ (fstᵉ (fstᵉ (fstᵉ H₄))) v tt (la , lb) tt → sndᵉ (fstᵉ (fstᵉ (fstᵉ H₄))) v tt (la , lc) tt)
           (cmp : C1.LComp1 (fstᵉ (fstᵉ O₄)) (fstᵉ (fstᵉ H₄)) mv')
           (cmp2 : C2.LComp2 (fstᵉ O₄) (fstᵉ H₄) mv' cmp)
           (E : C2.Tr2Ty (fstᵉ O₄) (fstᵉ H₄) mv' cmp) where

  open C3B (fstᵉ O₄) (fstᵉ H₄) mv' cmp cmp2 using (bcomp2' ; DB₂ ; bcomp3)
  open T3E O₄ H₄ mv' cmp cmp2 E using (Bc)
  open T3T O₄ H₄ mv' cmp cmp2 E using (TotY3 ; G3Tot ; ap4₃ ; module E1₃ ; module E12₃ ; E3tot)

  open TR0.TRC O₄ H₄ mv' cmp cmp2 E using (mc₂ ; BrE₁Ty ; module AtE)

  -- the edge bridge in C2's spelling: on the nose
  hE₁ : BrE₁Ty
  hE₁ σ' s' x' = reflᶠ

  BrT₂Ty : SSet
  BrT₂Ty = (σ' : Thᵉ (suc (suc (suc zero))) (suc d)) (s' : CS (suc (suc zero)) (fstᵉ (CompM.G (fstᵉ O₄) (fstᵉ H₄))) σ') (x' : LvlR.CL (sndᵉ (CompM.G (fstᵉ O₄) (fstᵉ H₄))) σ' s')
         → _≡ᶠ_ {A = TotY3 σ'} (_ , _ , _ , cmp2 σ' _ _ _ _ _ _ _ _ (snd (fst x')) (snd x')) (_ , _ , _ , sndᵉ mc₂ σ' s' x')

  -- the triangle bridge in C2's spelling: tcI along E
  hT : BrT₂Ty
  hT σ' s' x' = tcI {e = E σ' s'}

  module AtT (hT : BrT₂Ty) (σ : Thᵉ (suc (suc (suc (suc zero)))) (suc d)) (s : CS (suc (suc (suc zero))) (CompM.G (fstᵉ O₄) (fstᵉ H₄)) σ) where

    -- (Composition.Step03's At.dE, At.HZ one level up)

    -- the edge of the output's boundary at the restricted generic point
    -- (dsk's clause)
    dE3 : (τ : Thᵉ (suc (suc (suc zero))) (suc (suc (suc (suc zero))))) → sndᵉ (CompM.Hac (fstᵉ O₄) (fstᵉ H₄)) (σ ⊙ᵉ τ) (res (suc (suc zero)) (fstᵉ (CompM.G (fstᵉ O₄) (fstᵉ H₄))) σ τ (LvlR.dec (sndᵉ (CompM.G (fstᵉ O₄) (fstᵉ H₄))) σ s)) (LvlR.lab (sndᵉ (CompM.G (fstᵉ O₄) (fstᵉ H₄))) σ s τ)
                                (dres (suc (suc zero)) (fstᵉ (CompM.G (fstᵉ O₄) (fstᵉ H₄))) (fstᵉ (CompM.Hac (fstᵉ O₄) (fstᵉ H₄))) σ τ (LvlR.dec (sndᵉ (CompM.G (fstᵉ O₄) (fstᵉ H₄))) σ s) (dsk (suc (suc zero)) (fstᵉ (CompM.G (fstᵉ O₄) (fstᵉ H₄))) (fstᵉ (CompM.Hac (fstᵉ O₄) (fstᵉ H₄))) (fstᵉ (mc₂)) σ (LvlR.dec (sndᵉ (CompM.G (fstᵉ O₄) (fstᵉ H₄))) σ s)))
    dE3 τ = coeᶠ (apᶠ (sndᵉ (CompM.Hac (fstᵉ O₄) (fstᵉ H₄)) (σ ⊙ᵉ τ) (res (suc (suc zero)) (fstᵉ (CompM.G (fstᵉ O₄) (fstᵉ H₄))) σ τ (LvlR.dec (sndᵉ (CompM.G (fstᵉ O₄) (fstᵉ H₄))) σ s)) (LvlR.lab (sndᵉ (CompM.G (fstᵉ O₄) (fstᵉ H₄))) σ s τ))
                     (symᶠ (dres-dsk (suc (suc zero)) (fstᵉ (CompM.G (fstᵉ O₄) (fstᵉ H₄))) (fstᵉ (CompM.Hac (fstᵉ O₄) (fstᵉ H₄))) (fstᵉ (mc₂)) σ τ (LvlR.dec (sndᵉ (CompM.G (fstᵉ O₄) (fstᵉ H₄))) σ s))))
                (sndᵉ (mc₂) (σ ⊙ᵉ τ) (res (suc (suc zero)) (fstᵉ (CompM.G (fstᵉ O₄) (fstᵉ H₄))) σ τ (LvlR.dec (sndᵉ (CompM.G (fstᵉ O₄) (fstᵉ H₄))) σ s)) (LvlR.lab (sndᵉ (CompM.G (fstᵉ O₄) (fstᵉ H₄))) σ s τ))

    -- the output's chain at τ: the section's value, dsk's coercion, then E12₃
    -- along w2 and pr x₁ x₃
    HZ3 : (Ro : DSk (suc (suc (suc zero))) (prod (suc (suc (suc zero))) (ext (suc (suc (suc zero))) (ε (suc (suc (suc zero)))) (fstᵉ O₄)) (ext (suc (suc (suc zero))) (ε (suc (suc (suc zero)))) (fstᵉ O₄))) (fstᵉ H₄) σ ((fst (cmS (suc (suc (suc zero))) (pr ₑ3 (CompM.x₁ (fstᵉ O₄) (fstᵉ H₄)) (CompM.x₂ (fstᵉ O₄) (fstᵉ H₄))) σ (cmS (suc (suc (suc zero))) (Model.wkᴹ (fstᵉ O₄) (fstᵉ H₄) {CompM.Θ₃ (fstᵉ O₄) (fstᵉ H₄)} {CompM.Hbc (fstᵉ O₄) (fstᵉ H₄)}) σ (fst s)))) , (snd (cmS (suc (suc (suc zero))) (pr ₑ3 (CompM.x₂ (fstᵉ O₄) (fstᵉ H₄)) (CompM.x₃ (fstᵉ O₄) (fstᵉ H₄))) σ (fst (fst s))))))
         (βo : φ (suc (suc (suc zero))) (pr ₑ3 (CompM.x₁ (fstᵉ O₄) (fstᵉ H₄)) (CompM.x₃ (fstᵉ O₄) (fstᵉ H₄))) (fstᵉ H₄) σ (cmS (suc (suc (suc zero))) (CompM.w2 (fstᵉ O₄) (fstᵉ H₄)) σ s) (φ (suc (suc (suc zero))) (CompM.w2 (fstᵉ O₄) (fstᵉ H₄)) (rx (suc (suc (suc zero))) (pr ₑ3 (CompM.x₁ (fstᵉ O₄) (fstᵉ H₄)) (CompM.x₃ (fstᵉ O₄) (fstᵉ H₄))) (fstᵉ H₄)) σ s (dsk (suc (suc (suc zero))) (CompM.G (fstᵉ O₄) (fstᵉ H₄)) (CompM.Hac (fstᵉ O₄) (fstᵉ H₄)) (mc₂) σ s)) ≡ᶠ Ro)
         (τ : Thᵉ (suc (suc (suc zero))) (suc (suc (suc (suc zero))))) → _
    HZ3 Ro βo τ =
         tcu {F = sndᵉ (fstᵉ H₄) (σ ⊙ᵉ τ)}
             {fU = λ r → φ (suc (suc zero)) (fstᵉ (pr ₑ3 (CompM.x₁ (fstᵉ O₄) (fstᵉ H₄)) (CompM.x₃ (fstᵉ O₄) (fstᵉ H₄)))) (fstᵉ (fstᵉ H₄)) (σ ⊙ᵉ τ) (cmS (suc (suc zero)) (fstᵉ (CompM.w2 (fstᵉ O₄) (fstᵉ H₄))) (σ ⊙ᵉ τ) (res (suc (suc zero)) (fstᵉ (CompM.G (fstᵉ O₄) (fstᵉ H₄))) σ τ (LvlR.dec (sndᵉ (CompM.G (fstᵉ O₄) (fstᵉ H₄))) σ s)))
                           (φ (suc (suc zero)) (fstᵉ (CompM.w2 (fstᵉ O₄) (fstᵉ H₄))) (rx (suc (suc zero)) (fstᵉ (pr ₑ3 (CompM.x₁ (fstᵉ O₄) (fstᵉ H₄)) (CompM.x₃ (fstᵉ O₄) (fstᵉ H₄)))) (fstᵉ (fstᵉ H₄))) (σ ⊙ᵉ τ) (res (suc (suc zero)) (fstᵉ (CompM.G (fstᵉ O₄) (fstᵉ H₄))) σ τ (LvlR.dec (sndᵉ (CompM.G (fstᵉ O₄) (fstᵉ H₄))) σ s)) r)}
             (symᶠ (dres-dsk (suc (suc zero)) (fstᵉ (CompM.G (fstᵉ O₄) (fstᵉ H₄))) (fstᵉ (CompM.Hac (fstᵉ O₄) (fstᵉ H₄))) (fstᵉ (mc₂)) σ τ (LvlR.dec (sndᵉ (CompM.G (fstᵉ O₄) (fstᵉ H₄))) σ s)))
             (sndᵉ (mc₂) (σ ⊙ᵉ τ) (res (suc (suc zero)) (fstᵉ (CompM.G (fstᵉ O₄) (fstᵉ H₄))) σ τ (LvlR.dec (sndᵉ (CompM.G (fstᵉ O₄) (fstᵉ H₄))) σ s)) (LvlR.lab (sndᵉ (CompM.G (fstᵉ O₄) (fstᵉ H₄))) σ s τ))
      ∙ᶠ ap4₃ (symᶠ (ix-tab dE3 τ))
      ∙ᶠ E12₃.edge (pr ₑ3 (CompM.x₁ (fstᵉ O₄) (fstᵉ H₄)) (CompM.x₃ (fstᵉ O₄) (fstᵉ H₄))) (CompM.w2 (fstᵉ O₄) (fstᵉ H₄)) s (dsk (suc (suc (suc zero))) (CompM.G (fstᵉ O₄) (fstᵉ H₄)) (CompM.Hac (fstᵉ O₄) (fstᵉ H₄)) (mc₂) σ s) Ro βo τ

    -- the triangles of the transfer, over variable boundaries
    gen3 : (R₂₃ : DSk (suc (suc (suc zero))) (prod (suc (suc (suc zero))) (ext (suc (suc (suc zero))) (ε (suc (suc (suc zero)))) (fstᵉ O₄)) (ext (suc (suc (suc zero))) (ε (suc (suc (suc zero)))) (fstᵉ O₄))) (fstᵉ H₄) σ ((fst (cmS (suc (suc (suc zero))) (pr ₑ3 (CompM.x₂ (fstᵉ O₄) (fstᵉ H₄)) (CompM.x₃ (fstᵉ O₄) (fstᵉ H₄))) σ (fst (fst s)))) , (snd (cmS (suc (suc (suc zero))) (pr ₑ3 (CompM.x₂ (fstᵉ O₄) (fstᵉ H₄)) (CompM.x₃ (fstᵉ O₄) (fstᵉ H₄))) σ (fst (fst s)))))) (R₁₂ : DSk (suc (suc (suc zero))) (prod (suc (suc (suc zero))) (ext (suc (suc (suc zero))) (ε (suc (suc (suc zero)))) (fstᵉ O₄)) (ext (suc (suc (suc zero))) (ε (suc (suc (suc zero)))) (fstᵉ O₄))) (fstᵉ H₄) σ ((fst (cmS (suc (suc (suc zero))) (pr ₑ3 (CompM.x₁ (fstᵉ O₄) (fstᵉ H₄)) (CompM.x₂ (fstᵉ O₄) (fstᵉ H₄))) σ (cmS (suc (suc (suc zero))) (Model.wkᴹ (fstᵉ O₄) (fstᵉ H₄) {CompM.Θ₃ (fstᵉ O₄) (fstᵉ H₄)} {CompM.Hbc (fstᵉ O₄) (fstᵉ H₄)}) σ (fst s)))) , (fst (cmS (suc (suc (suc zero))) (pr ₑ3 (CompM.x₂ (fstᵉ O₄) (fstᵉ H₄)) (CompM.x₃ (fstᵉ O₄) (fstᵉ H₄))) σ (fst (fst s)))))) (Ro : DSk (suc (suc (suc zero))) (prod (suc (suc (suc zero))) (ext (suc (suc (suc zero))) (ε (suc (suc (suc zero)))) (fstᵉ O₄)) (ext (suc (suc (suc zero))) (ε (suc (suc (suc zero)))) (fstᵉ O₄))) (fstᵉ H₄) σ ((fst (cmS (suc (suc (suc zero))) (pr ₑ3 (CompM.x₁ (fstᵉ O₄) (fstᵉ H₄)) (CompM.x₂ (fstᵉ O₄) (fstᵉ H₄))) σ (cmS (suc (suc (suc zero))) (Model.wkᴹ (fstᵉ O₄) (fstᵉ H₄) {CompM.Θ₃ (fstᵉ O₄) (fstᵉ H₄)} {CompM.Hbc (fstᵉ O₄) (fstᵉ H₄)}) σ (fst s)))) , (snd (cmS (suc (suc (suc zero))) (pr ₑ3 (CompM.x₂ (fstᵉ O₄) (fstᵉ H₄)) (CompM.x₃ (fstᵉ O₄) (fstᵉ H₄))) σ (fst (fst s))))))
         → φ (suc (suc (suc zero))) (pr ₑ3 (CompM.x₂ (fstᵉ O₄) (fstᵉ H₄)) (CompM.x₃ (fstᵉ O₄) (fstᵉ H₄))) (fstᵉ H₄) σ (fst (fst s)) (snd (fst s)) ≡ᶠ R₂₃
         → φ (suc (suc (suc zero))) (pr ₑ3 (CompM.x₁ (fstᵉ O₄) (fstᵉ H₄)) (CompM.x₂ (fstᵉ O₄) (fstᵉ H₄))) (fstᵉ H₄) σ (cmS (suc (suc (suc zero))) (Model.wkᴹ (fstᵉ O₄) (fstᵉ H₄) {CompM.Θ₃ (fstᵉ O₄) (fstᵉ H₄)} {CompM.Hbc (fstᵉ O₄) (fstᵉ H₄)}) σ (fst s)) (φ (suc (suc (suc zero))) (Model.wkᴹ (fstᵉ O₄) (fstᵉ H₄) {CompM.Θ₃ (fstᵉ O₄) (fstᵉ H₄)} {CompM.Hbc (fstᵉ O₄) (fstᵉ H₄)}) (rx (suc (suc (suc zero))) (pr ₑ3 (CompM.x₁ (fstᵉ O₄) (fstᵉ H₄)) (CompM.x₂ (fstᵉ O₄) (fstᵉ H₄))) (fstᵉ H₄)) σ (fst s) (snd s)) ≡ᶠ R₁₂
         → φ (suc (suc (suc zero))) (pr ₑ3 (CompM.x₁ (fstᵉ O₄) (fstᵉ H₄)) (CompM.x₃ (fstᵉ O₄) (fstᵉ H₄))) (fstᵉ H₄) σ (cmS (suc (suc (suc zero))) (CompM.w2 (fstᵉ O₄) (fstᵉ H₄)) σ s) (φ (suc (suc (suc zero))) (CompM.w2 (fstᵉ O₄) (fstᵉ H₄)) (rx (suc (suc (suc zero))) (pr ₑ3 (CompM.x₁ (fstᵉ O₄) (fstᵉ H₄)) (CompM.x₃ (fstᵉ O₄) (fstᵉ H₄))) (fstᵉ H₄)) σ s (dsk (suc (suc (suc zero))) (CompM.G (fstᵉ O₄) (fstᵉ H₄)) (CompM.Hac (fstᵉ O₄) (fstᵉ H₄)) mc₂ σ s)) ≡ᶠ Ro
         → bcomp2' σ (LvlR.dec (sndᵉ (ext (suc (suc (suc zero))) (ε (suc (suc (suc zero)))) (fstᵉ O₄))) σ (fst (cmS (suc (suc (suc zero))) (pr ₑ3 (CompM.x₁ (fstᵉ O₄) (fstᵉ H₄)) (CompM.x₂ (fstᵉ O₄) (fstᵉ H₄))) σ (cmS (suc (suc (suc zero))) (Model.wkᴹ (fstᵉ O₄) (fstᵉ H₄) {CompM.Θ₃ (fstᵉ O₄) (fstᵉ H₄)} {CompM.Hbc (fstᵉ O₄) (fstᵉ H₄)}) σ (fst s))))) (LvlR.dec (sndᵉ (ext (suc (suc (suc zero))) (ε (suc (suc (suc zero)))) (fstᵉ O₄))) σ (fst (cmS (suc (suc (suc zero))) (pr ₑ3 (CompM.x₂ (fstᵉ O₄) (fstᵉ H₄)) (CompM.x₃ (fstᵉ O₄) (fstᵉ H₄))) σ (fst (fst s))))) (LvlR.dec (sndᵉ (ext (suc (suc (suc zero))) (ε (suc (suc (suc zero)))) (fstᵉ O₄))) σ (snd (cmS (suc (suc (suc zero))) (pr ₑ3 (CompM.x₂ (fstᵉ O₄) (fstᵉ H₄)) (CompM.x₃ (fstᵉ O₄) (fstᵉ H₄))) σ (fst (fst s))))) (fst R₂₃) (fst R₁₂) ≡ᶠ fst Ro
         → Ro ≡ᶠ bcomp3 σ (fst (cmS (suc (suc (suc zero))) (pr ₑ3 (CompM.x₁ (fstᵉ O₄) (fstᵉ H₄)) (CompM.x₂ (fstᵉ O₄) (fstᵉ H₄))) σ (cmS (suc (suc (suc zero))) (Model.wkᴹ (fstᵉ O₄) (fstᵉ H₄) {CompM.Θ₃ (fstᵉ O₄) (fstᵉ H₄)} {CompM.Hbc (fstᵉ O₄) (fstᵉ H₄)}) σ (fst s)))) (fst (cmS (suc (suc (suc zero))) (pr ₑ3 (CompM.x₂ (fstᵉ O₄) (fstᵉ H₄)) (CompM.x₃ (fstᵉ O₄) (fstᵉ H₄))) σ (fst (fst s)))) (snd (cmS (suc (suc (suc zero))) (pr ₑ3 (CompM.x₂ (fstᵉ O₄) (fstᵉ H₄)) (CompM.x₃ (fstᵉ O₄) (fstᵉ H₄))) σ (fst (fst s)))) R₂₃ R₁₂
    gen3 R₂₃ R₁₂ (_ , ro₂) β₂₃ β₁₂ βo reflᶠ =
      symᶠ (apsnd (pc4 (e (keep (keep (keep (skip done))))) (e (keep (keep (skip (keep done)))))
                       (e (keep (skip (keep (keep done))))) (e (skip (keep (keep (keep done)))))))
      where
        -- the inputs at τ, read off the generic pair's label at τ (compared
        -- input by input: compared as composites, through C2's bcomp2,
        -- the same step runs past 300 s)
        I₁ : (τ : Thᵉ (suc (suc (suc zero))) (suc (suc (suc (suc zero))))) → _≡ᶠ_ {A = TotY3 (σ ⊙ᵉ τ)} (E1₃.SPt (pr ₑ3 (CompM.x₂ (fstᵉ O₄) (fstᵉ H₄)) (CompM.x₃ (fstᵉ O₄) (fstᵉ H₄))) (fst (fst s)) (snd (fst s)) τ) (_ , _ , _ , snd (fst (LvlR.lab (sndᵉ (CompM.G (fstᵉ O₄) (fstᵉ H₄))) σ s τ)))
        I₁ τ = reflᶠ
        I₂ : (τ : Thᵉ (suc (suc (suc zero))) (suc (suc (suc (suc zero))))) → _≡ᶠ_ {A = TotY3 (σ ⊙ᵉ τ)} (E12₃.SPt (pr ₑ3 (CompM.x₁ (fstᵉ O₄) (fstᵉ H₄)) (CompM.x₂ (fstᵉ O₄) (fstᵉ H₄))) (Model.wkᴹ (fstᵉ O₄) (fstᵉ H₄) {CompM.Θ₃ (fstᵉ O₄) (fstᵉ H₄)} {CompM.Hbc (fstᵉ O₄) (fstᵉ H₄)}) (fst s) (snd s) τ) (_ , _ , _ , snd (LvlR.lab (sndᵉ (CompM.G (fstᵉ O₄) (fstᵉ H₄))) σ s τ))
        I₂ τ = reflᶠ
        e : (τ : Thᵉ (suc (suc (suc zero))) (suc (suc (suc (suc zero))))) → _
        e τ = E3tot (E1₃.edge (pr ₑ3 (CompM.x₂ (fstᵉ O₄) (fstᵉ H₄)) (CompM.x₃ (fstᵉ O₄) (fstᵉ H₄))) (fst (fst s)) (snd (fst s)) R₂₃ β₂₃ τ)
                    (E12₃.edge (pr ₑ3 (CompM.x₁ (fstᵉ O₄) (fstᵉ H₄)) (CompM.x₂ (fstᵉ O₄) (fstᵉ H₄))) (Model.wkᴹ (fstᵉ O₄) (fstᵉ H₄) {CompM.Θ₃ (fstᵉ O₄) (fstᵉ H₄)} {CompM.Hbc (fstᵉ O₄) (fstᵉ H₄)}) (fst s) (snd s) R₁₂ β₁₂ τ)
                    (symᶠ (DB₂ σ (LvlR.dec (sndᵉ (ext (suc (suc (suc zero))) (ε (suc (suc (suc zero)))) (fstᵉ O₄))) σ (fst (cmS (suc (suc (suc zero))) (pr ₑ3 (CompM.x₁ (fstᵉ O₄) (fstᵉ H₄)) (CompM.x₂ (fstᵉ O₄) (fstᵉ H₄))) σ (cmS (suc (suc (suc zero))) (Model.wkᴹ (fstᵉ O₄) (fstᵉ H₄) {CompM.Θ₃ (fstᵉ O₄) (fstᵉ H₄)} {CompM.Hbc (fstᵉ O₄) (fstᵉ H₄)}) σ (fst s))))) (LvlR.dec (sndᵉ (ext (suc (suc (suc zero))) (ε (suc (suc (suc zero)))) (fstᵉ O₄))) σ (fst (cmS (suc (suc (suc zero))) (pr ₑ3 (CompM.x₂ (fstᵉ O₄) (fstᵉ H₄)) (CompM.x₃ (fstᵉ O₄) (fstᵉ H₄))) σ (fst (fst s))))) (LvlR.dec (sndᵉ (ext (suc (suc (suc zero))) (ε (suc (suc (suc zero)))) (fstᵉ O₄))) σ (snd (cmS (suc (suc (suc zero))) (pr ₑ3 (CompM.x₂ (fstᵉ O₄) (fstᵉ H₄)) (CompM.x₃ (fstᵉ O₄) (fstᵉ H₄))) σ (fst (fst s))))) (fst R₂₃) (fst R₁₂) τ))
                    (G3Tot (I₁ τ) (I₂ τ) ∙ᶠ hT (σ ⊙ᵉ τ) (res (suc (suc zero)) (fstᵉ (CompM.G (fstᵉ O₄) (fstᵉ H₄))) σ τ (LvlR.dec (sndᵉ (CompM.G (fstᵉ O₄) (fstᵉ H₄))) σ s)) (LvlR.lab (sndᵉ (CompM.G (fstᵉ O₄) (fstᵉ H₄))) σ s τ) ∙ᶠ HZ3 _ βo τ)

  ----------------------------------------------------------------------
  -- The boundaries at the generic pair, in C2's spelling (L4's Rout₄,
  -- R23₄, R12₄ with CompM at (fstᵉ O₄, fstᵉ H₄)), the section abstract.

  B3Ty : SSet
  B3Ty = (σ : Thᵉ ₑ4 (suc d)) (Ca Cb Cc : LvlR.CS' (sndᵉ (ext ₑ3 (ε ₑ3) (fstᵉ O₄))) σ)
       → DSk ₑ3 (prod ₑ3 (ext ₑ3 (ε ₑ3) (fstᵉ O₄)) (ext ₑ3 (ε ₑ3) (fstᵉ O₄))) (fstᵉ H₄) σ (Cb , Cc)
       → DSk ₑ3 (prod ₑ3 (ext ₑ3 (ε ₑ3) (fstᵉ O₄)) (ext ₑ3 (ε ₑ3) (fstᵉ O₄))) (fstᵉ H₄) σ (Ca , Cb)
       → DSk ₑ3 (prod ₑ3 (ext ₑ3 (ε ₑ3) (fstᵉ O₄)) (ext ₑ3 (ε ₑ3) (fstᵉ O₄))) (fstᵉ H₄) σ (Ca , Cc)

  RoutC : (m : DSec ₑ3 (CompM.G (fstᵉ O₄) (fstᵉ H₄)) (CompM.Hac (fstᵉ O₄) (fstᵉ H₄))) (σ : Thᵉ ₑ4 (suc d)) (s : CS ₑ3 (CompM.G (fstᵉ O₄) (fstᵉ H₄)) σ)
       → DSk ₑ3 (prod ₑ3 (ext ₑ3 (ε ₑ3) (fstᵉ O₄)) (ext ₑ3 (ε ₑ3) (fstᵉ O₄))) (fstᵉ H₄) σ (cmS ₑ3 (pr ₑ3 (CompM.x₁ (fstᵉ O₄) (fstᵉ H₄)) (CompM.x₃ (fstᵉ O₄) (fstᵉ H₄))) σ (cmS ₑ3 (CompM.w2 (fstᵉ O₄) (fstᵉ H₄)) σ s))
  RoutC m σ s = φ ₑ3 (pr ₑ3 (CompM.x₁ (fstᵉ O₄) (fstᵉ H₄)) (CompM.x₃ (fstᵉ O₄) (fstᵉ H₄))) (fstᵉ H₄) σ (cmS ₑ3 (CompM.w2 (fstᵉ O₄) (fstᵉ H₄)) σ s)
                 (φ ₑ3 (CompM.w2 (fstᵉ O₄) (fstᵉ H₄)) (rx ₑ3 (pr ₑ3 (CompM.x₁ (fstᵉ O₄) (fstᵉ H₄)) (CompM.x₃ (fstᵉ O₄) (fstᵉ H₄))) (fstᵉ H₄)) σ s
                    (dsk ₑ3 (CompM.G (fstᵉ O₄) (fstᵉ H₄)) (CompM.Hac (fstᵉ O₄) (fstᵉ H₄)) m σ s))

  R23C : (σ : Thᵉ ₑ4 (suc d)) (s : CS ₑ3 (CompM.G (fstᵉ O₄) (fstᵉ H₄)) σ)
      → DSk ₑ3 (prod ₑ3 (ext ₑ3 (ε ₑ3) (fstᵉ O₄)) (ext ₑ3 (ε ₑ3) (fstᵉ O₄))) (fstᵉ H₄) σ (cmS ₑ3 (pr ₑ3 (CompM.x₂ (fstᵉ O₄) (fstᵉ H₄)) (CompM.x₃ (fstᵉ O₄) (fstᵉ H₄))) σ (fst (fst s)))
  R23C σ s = φ ₑ3 (pr ₑ3 (CompM.x₂ (fstᵉ O₄) (fstᵉ H₄)) (CompM.x₃ (fstᵉ O₄) (fstᵉ H₄))) (fstᵉ H₄) σ (fst (fst s)) (snd (fst s))

  R12C : (σ : Thᵉ ₑ4 (suc d)) (s : CS ₑ3 (CompM.G (fstᵉ O₄) (fstᵉ H₄)) σ)
      → DSk ₑ3 (prod ₑ3 (ext ₑ3 (ε ₑ3) (fstᵉ O₄)) (ext ₑ3 (ε ₑ3) (fstᵉ O₄))) (fstᵉ H₄) σ
            (cmS ₑ3 (pr ₑ3 (CompM.x₁ (fstᵉ O₄) (fstᵉ H₄)) (CompM.x₂ (fstᵉ O₄) (fstᵉ H₄))) σ
                 (cmS ₑ3 (Model.wkᴹ (fstᵉ O₄) (fstᵉ H₄) {CompM.Θ₃ (fstᵉ O₄) (fstᵉ H₄)} {CompM.Hbc (fstᵉ O₄) (fstᵉ H₄)}) σ (fst s)))
  R12C σ s = φ ₑ3 (pr ₑ3 (CompM.x₁ (fstᵉ O₄) (fstᵉ H₄)) (CompM.x₂ (fstᵉ O₄) (fstᵉ H₄))) (fstᵉ H₄) σ
                (cmS ₑ3 (Model.wkᴹ (fstᵉ O₄) (fstᵉ H₄) {CompM.Θ₃ (fstᵉ O₄) (fstᵉ H₄)} {CompM.Hbc (fstᵉ O₄) (fstᵉ H₄)}) σ (fst s))
                (φ ₑ3 (Model.wkᴹ (fstᵉ O₄) (fstᵉ H₄) {CompM.Θ₃ (fstᵉ O₄) (fstᵉ H₄)} {CompM.Hbc (fstᵉ O₄) (fstᵉ H₄)}) (rx ₑ3 (pr ₑ3 (CompM.x₁ (fstᵉ O₄) (fstᵉ H₄)) (CompM.x₂ (fstᵉ O₄) (fstᵉ H₄))) (fstᵉ H₄))
                   σ (fst s) (snd s))

  -- the transfer at a 3-face in C2's spelling, any section and boundary composite
  TrCm : DSec ₑ3 (CompM.G (fstᵉ O₄) (fstᵉ H₄)) (CompM.Hac (fstᵉ O₄) (fstᵉ H₄)) → B3Ty → Thᵉ ₑ4 (suc d) → SSet
  TrCm m B σ = (s : CS ₑ3 (CompM.G (fstᵉ O₄) (fstᵉ H₄)) σ)
        → RoutC m σ s ≡ᶠ B σ (fst (cmS ₑ3 (pr ₑ3 (CompM.x₁ (fstᵉ O₄) (fstᵉ H₄)) (CompM.x₂ (fstᵉ O₄) (fstᵉ H₄))) σ
                                          (cmS ₑ3 (Model.wkᴹ (fstᵉ O₄) (fstᵉ H₄) {CompM.Θ₃ (fstᵉ O₄) (fstᵉ H₄)} {CompM.Hbc (fstᵉ O₄) (fstᵉ H₄)}) σ (fst s))))
                              (fst (cmS ₑ3 (pr ₑ3 (CompM.x₂ (fstᵉ O₄) (fstᵉ H₄)) (CompM.x₃ (fstᵉ O₄) (fstᵉ H₄))) σ (fst (fst s))))
                              (snd (cmS ₑ3 (pr ₑ3 (CompM.x₂ (fstᵉ O₄) (fstᵉ H₄)) (CompM.x₃ (fstᵉ O₄) (fstᵉ H₄))) σ (fst (fst s))))
                              (R23C σ s) (R12C σ s)

  -- the transfer in C2's spelling, at C2's section
  tr3C : (σ : Thᵉ ₑ4 (suc d)) → TrCm mc₂ Bc σ
  tr3C σ s = AtT.gen3 hT σ s (R23C σ s) (R12C σ s) (RoutC mc₂ σ s) reflᶠ reflᶠ reflᶠ
                      (symᶠ (AtE.gen2 hE₁ σ s (R23C σ s) (R12C σ s) (RoutC mc₂ σ s) reflᶠ reflᶠ reflᶠ reflᶠ))
