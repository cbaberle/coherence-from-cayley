{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- The transfer at a 3-face, vertices and edges: there the boundary of the
-- composite is the composite of the boundaries.
--
-- Over Letters.Transfer.Step08's T3E parameters (abstract towers O₄, H₄,
-- mv', cmp, cmp2, E):
--
--   mc₂      C2's section at level 3, C2.L2.mc₂ at (fstᵉ O₄, fstᵉ H₄),
--            not respelled;
--   BrE₁Ty   the edge statement in C2's own spelling (the generic pair of
--            CompM at (fstᵉ O₄, fstᵉ H₄)): mc₂'s edge label is cmp of its
--            inputs (on the nose: Transfer.Step14.hE₁ is reflᶠ);
--   AtE      at a 3-face and the generic pair: the output's chain at an edge
--            (dE₂, HZ₂), and the vertices and edges of the transfer (gen2),
--            over variable boundaries joined to the three reindexings; the
--            edges by Transfer.Step08's lemmas.
------------------------------------------------------------------------

module Cayley.Comparison.Model.Letters.Transfer.Step13 where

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
open import Cayley.Comparison.Model.Letters.Composition.Step03 using (module C2T)
open import Cayley.Comparison.Model.Letters.Base using (ₑ3)
open import Cayley.Comparison.Model.Letters.Strict.HigherLevels using (ₑ4)
open import Cayley.Comparison.Model.Letters.Transfer.Step04 using (module C3B)
open import Cayley.Comparison.Model.Letters.Transfer.Step08 using (module T3E ; pc6)

module TRC {d : ℕᵉ} (O₄ : DTw ₑ4 (ε ₑ4 {d}))
           (H₄ : DTw ₑ4 (prod ₑ4 (ext ₑ4 (ε ₑ4) O₄) (ext ₑ4 (ε ₑ4) O₄)))
           (mv' : (v : Thᵉ (suc zero) (suc d)) (la lb lc : LvlR.CL (sndᵉ (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ (fstᵉ O₄))))) v tt)
                → sndᵉ (fstᵉ (fstᵉ (fstᵉ H₄))) v tt (lb , lc) tt → sndᵉ (fstᵉ (fstᵉ (fstᵉ H₄))) v tt (la , lb) tt → sndᵉ (fstᵉ (fstᵉ (fstᵉ H₄))) v tt (la , lc) tt)
           (cmp : C1.LComp1 (fstᵉ (fstᵉ O₄)) (fstᵉ (fstᵉ H₄)) mv')
           (cmp2 : C2.LComp2 (fstᵉ O₄) (fstᵉ H₄) mv' cmp)
           (E : C2.Tr2Ty (fstᵉ O₄) (fstᵉ H₄) mv' cmp) where

  open C2T (fstᵉ O₄) (fstᵉ H₄) mv' cmp using (ap4 ; E2tot)
  open C3B (fstᵉ O₄) (fstᵉ H₄) mv' cmp cmp2 using (bcompV4 ; DB₁ ; bcomp2')
  open T3E O₄ H₄ mv' cmp cmp2 E using (module E1₃₂ ; module E12₃₂)

  -- the section at level 3, in its own (C2's) spelling
  mc₂ : DSec ₑ3 (CompM.G (fstᵉ O₄) (fstᵉ H₄)) (CompM.Hac (fstᵉ O₄) (fstᵉ H₄))
  mc₂ = C2.L2.mc₂ (fstᵉ O₄) (fstᵉ H₄) mv' cmp cmp2 E

  BrE₁Ty : SSet
  BrE₁Ty = (σ' : Thᵉ (suc (suc zero)) (suc d)) (s' : CS (suc zero) (fstᵉ (fstᵉ (CompM.G (fstᵉ O₄) (fstᵉ H₄)))) σ') (x' : LvlR.CL (sndᵉ (fstᵉ (CompM.G (fstᵉ O₄) (fstᵉ H₄)))) σ' s')
         → sndᵉ (fstᵉ mc₂) σ' s' x' ≡ᶠ cmp σ' _ _ _ _ _ _ _ _ (snd (fst x')) (snd x')

  module AtE (hE₁ : BrE₁Ty) (σ : Thᵉ (suc (suc (suc (suc zero)))) (suc d)) (s : CS (suc (suc (suc zero))) (CompM.G (fstᵉ O₄) (fstᵉ H₄)) σ) where

    -- the edge of the output's level-2 boundary at the restricted generic point
    dE₂ : (τ : Thᵉ (suc (suc zero)) (suc (suc (suc (suc zero))))) → sndᵉ (fstᵉ (CompM.Hac (fstᵉ O₄) (fstᵉ H₄))) (σ ⊙ᵉ τ) (res (suc zero) (fstᵉ (fstᵉ (CompM.G (fstᵉ O₄) (fstᵉ H₄)))) σ τ (LvlR.dec (sndᵉ (fstᵉ (CompM.G (fstᵉ O₄) (fstᵉ H₄)))) σ (LvlR.dec (sndᵉ (CompM.G (fstᵉ O₄) (fstᵉ H₄))) σ s))) (LvlR.lab (sndᵉ (fstᵉ (CompM.G (fstᵉ O₄) (fstᵉ H₄)))) σ (LvlR.dec (sndᵉ (CompM.G (fstᵉ O₄) (fstᵉ H₄))) σ s) τ)
                                (dres (suc zero) (fstᵉ (fstᵉ (CompM.G (fstᵉ O₄) (fstᵉ H₄)))) (fstᵉ (fstᵉ (CompM.Hac (fstᵉ O₄) (fstᵉ H₄)))) σ τ (LvlR.dec (sndᵉ (fstᵉ (CompM.G (fstᵉ O₄) (fstᵉ H₄)))) σ (LvlR.dec (sndᵉ (CompM.G (fstᵉ O₄) (fstᵉ H₄))) σ s)) (dsk (suc zero) (fstᵉ (fstᵉ (CompM.G (fstᵉ O₄) (fstᵉ H₄)))) (fstᵉ (fstᵉ (CompM.Hac (fstᵉ O₄) (fstᵉ H₄)))) (fstᵉ (fstᵉ mc₂)) σ (LvlR.dec (sndᵉ (fstᵉ (CompM.G (fstᵉ O₄) (fstᵉ H₄)))) σ (LvlR.dec (sndᵉ (CompM.G (fstᵉ O₄) (fstᵉ H₄))) σ s))))
    dE₂ τ = coeᶠ (apᶠ (sndᵉ (fstᵉ (CompM.Hac (fstᵉ O₄) (fstᵉ H₄))) (σ ⊙ᵉ τ) (res (suc zero) (fstᵉ (fstᵉ (CompM.G (fstᵉ O₄) (fstᵉ H₄)))) σ τ (LvlR.dec (sndᵉ (fstᵉ (CompM.G (fstᵉ O₄) (fstᵉ H₄)))) σ (LvlR.dec (sndᵉ (CompM.G (fstᵉ O₄) (fstᵉ H₄))) σ s))) (LvlR.lab (sndᵉ (fstᵉ (CompM.G (fstᵉ O₄) (fstᵉ H₄)))) σ (LvlR.dec (sndᵉ (CompM.G (fstᵉ O₄) (fstᵉ H₄))) σ s) τ))
                      (symᶠ (dres-dsk (suc zero) (fstᵉ (fstᵉ (CompM.G (fstᵉ O₄) (fstᵉ H₄)))) (fstᵉ (fstᵉ (CompM.Hac (fstᵉ O₄) (fstᵉ H₄)))) (fstᵉ (fstᵉ mc₂)) σ τ (LvlR.dec (sndᵉ (fstᵉ (CompM.G (fstᵉ O₄) (fstᵉ H₄)))) σ (LvlR.dec (sndᵉ (CompM.G (fstᵉ O₄) (fstᵉ H₄))) σ s)))))
                 (sndᵉ (fstᵉ mc₂) (σ ⊙ᵉ τ) (res (suc zero) (fstᵉ (fstᵉ (CompM.G (fstᵉ O₄) (fstᵉ H₄)))) σ τ (LvlR.dec (sndᵉ (fstᵉ (CompM.G (fstᵉ O₄) (fstᵉ H₄)))) σ (LvlR.dec (sndᵉ (CompM.G (fstᵉ O₄) (fstᵉ H₄))) σ s))) (LvlR.lab (sndᵉ (fstᵉ (CompM.G (fstᵉ O₄) (fstᵉ H₄)))) σ (LvlR.dec (sndᵉ (CompM.G (fstᵉ O₄) (fstᵉ H₄))) σ s) τ))

    -- the output's chain at an edge: the section's value, dsk's coercion,
    -- then E12₃₂ along w2 and pr x₁ x₃
    HZ₂ : (Ro : DSk (suc (suc (suc zero))) (prod (suc (suc (suc zero))) (ext (suc (suc (suc zero))) (ε (suc (suc (suc zero)))) (fstᵉ O₄)) (ext (suc (suc (suc zero))) (ε (suc (suc (suc zero)))) (fstᵉ O₄))) (fstᵉ H₄) σ ((fst (cmS (suc (suc (suc zero))) (pr ₑ3 (CompM.x₁ (fstᵉ O₄) (fstᵉ H₄)) (CompM.x₂ (fstᵉ O₄) (fstᵉ H₄))) σ (cmS (suc (suc (suc zero))) (Model.wkᴹ (fstᵉ O₄) (fstᵉ H₄) {CompM.Θ₃ (fstᵉ O₄) (fstᵉ H₄)} {CompM.Hbc (fstᵉ O₄) (fstᵉ H₄)}) σ (fst s)))) , (snd (cmS (suc (suc (suc zero))) (pr ₑ3 (CompM.x₂ (fstᵉ O₄) (fstᵉ H₄)) (CompM.x₃ (fstᵉ O₄) (fstᵉ H₄))) σ (fst (fst s))))))
          (βo : φ (suc (suc (suc zero))) (pr ₑ3 (CompM.x₁ (fstᵉ O₄) (fstᵉ H₄)) (CompM.x₃ (fstᵉ O₄) (fstᵉ H₄))) (fstᵉ H₄) σ (cmS (suc (suc (suc zero))) (CompM.w2 (fstᵉ O₄) (fstᵉ H₄)) σ s) (φ (suc (suc (suc zero))) (CompM.w2 (fstᵉ O₄) (fstᵉ H₄)) (rx (suc (suc (suc zero))) (pr ₑ3 (CompM.x₁ (fstᵉ O₄) (fstᵉ H₄)) (CompM.x₃ (fstᵉ O₄) (fstᵉ H₄))) (fstᵉ H₄)) σ s (dsk (suc (suc (suc zero))) (CompM.G (fstᵉ O₄) (fstᵉ H₄)) (CompM.Hac (fstᵉ O₄) (fstᵉ H₄)) mc₂ σ s)) ≡ᶠ Ro)
          (τ : Thᵉ (suc (suc zero)) (suc (suc (suc (suc zero))))) → _
    HZ₂ Ro βo τ =
         ap4 (symᶠ (hE₁ (σ ⊙ᵉ τ) (res (suc zero) (fstᵉ (fstᵉ (CompM.G (fstᵉ O₄) (fstᵉ H₄)))) σ τ (LvlR.dec (sndᵉ (fstᵉ (CompM.G (fstᵉ O₄) (fstᵉ H₄)))) σ (LvlR.dec (sndᵉ (CompM.G (fstᵉ O₄) (fstᵉ H₄))) σ s))) (LvlR.lab (sndᵉ (fstᵉ (CompM.G (fstᵉ O₄) (fstᵉ H₄)))) σ (LvlR.dec (sndᵉ (CompM.G (fstᵉ O₄) (fstᵉ H₄))) σ s) τ)))
      ∙ᶠ tcu {F = sndᵉ (fstᵉ (fstᵉ H₄)) (σ ⊙ᵉ τ)}
             {fU = λ r → φ (suc zero) (fstᵉ (fstᵉ (pr ₑ3 (CompM.x₁ (fstᵉ O₄) (fstᵉ H₄)) (CompM.x₃ (fstᵉ O₄) (fstᵉ H₄))))) (fstᵉ (fstᵉ (fstᵉ H₄))) (σ ⊙ᵉ τ) (cmS (suc zero) (fstᵉ (fstᵉ (CompM.w2 (fstᵉ O₄) (fstᵉ H₄)))) (σ ⊙ᵉ τ) (res (suc zero) (fstᵉ (fstᵉ (CompM.G (fstᵉ O₄) (fstᵉ H₄)))) σ τ (LvlR.dec (sndᵉ (fstᵉ (CompM.G (fstᵉ O₄) (fstᵉ H₄)))) σ (LvlR.dec (sndᵉ (CompM.G (fstᵉ O₄) (fstᵉ H₄))) σ s))))
                           (φ (suc zero) (fstᵉ (fstᵉ (CompM.w2 (fstᵉ O₄) (fstᵉ H₄)))) (rx (suc zero) (fstᵉ (fstᵉ (pr ₑ3 (CompM.x₁ (fstᵉ O₄) (fstᵉ H₄)) (CompM.x₃ (fstᵉ O₄) (fstᵉ H₄))))) (fstᵉ (fstᵉ (fstᵉ H₄)))) (σ ⊙ᵉ τ) (res (suc zero) (fstᵉ (fstᵉ (CompM.G (fstᵉ O₄) (fstᵉ H₄)))) σ τ (LvlR.dec (sndᵉ (fstᵉ (CompM.G (fstᵉ O₄) (fstᵉ H₄)))) σ (LvlR.dec (sndᵉ (CompM.G (fstᵉ O₄) (fstᵉ H₄))) σ s))) r)}
             (symᶠ (dres-dsk (suc zero) (fstᵉ (fstᵉ (CompM.G (fstᵉ O₄) (fstᵉ H₄)))) (fstᵉ (fstᵉ (CompM.Hac (fstᵉ O₄) (fstᵉ H₄)))) (fstᵉ (fstᵉ mc₂)) σ τ (LvlR.dec (sndᵉ (fstᵉ (CompM.G (fstᵉ O₄) (fstᵉ H₄)))) σ (LvlR.dec (sndᵉ (CompM.G (fstᵉ O₄) (fstᵉ H₄))) σ s))))
             (sndᵉ (fstᵉ mc₂) (σ ⊙ᵉ τ) (res (suc zero) (fstᵉ (fstᵉ (CompM.G (fstᵉ O₄) (fstᵉ H₄)))) σ τ (LvlR.dec (sndᵉ (fstᵉ (CompM.G (fstᵉ O₄) (fstᵉ H₄)))) σ (LvlR.dec (sndᵉ (CompM.G (fstᵉ O₄) (fstᵉ H₄))) σ s))) (LvlR.lab (sndᵉ (fstᵉ (CompM.G (fstᵉ O₄) (fstᵉ H₄)))) σ (LvlR.dec (sndᵉ (CompM.G (fstᵉ O₄) (fstᵉ H₄))) σ s) τ))
      ∙ᶠ ap4 (symᶠ (ix-tab dE₂ τ))
      ∙ᶠ E12₃₂.edge (pr ₑ3 (CompM.x₁ (fstᵉ O₄) (fstᵉ H₄)) (CompM.x₃ (fstᵉ O₄) (fstᵉ H₄))) (CompM.w2 (fstᵉ O₄) (fstᵉ H₄)) s (dsk (suc (suc (suc zero))) (CompM.G (fstᵉ O₄) (fstᵉ H₄)) (CompM.Hac (fstᵉ O₄) (fstᵉ H₄)) mc₂ σ s) Ro βo τ

    -- the level-2 part of the transfer, over variable boundaries
    gen2 : (R₂₃ : DSk (suc (suc (suc zero))) (prod (suc (suc (suc zero))) (ext (suc (suc (suc zero))) (ε (suc (suc (suc zero)))) (fstᵉ O₄)) (ext (suc (suc (suc zero))) (ε (suc (suc (suc zero)))) (fstᵉ O₄))) (fstᵉ H₄) σ ((fst (cmS (suc (suc (suc zero))) (pr ₑ3 (CompM.x₂ (fstᵉ O₄) (fstᵉ H₄)) (CompM.x₃ (fstᵉ O₄) (fstᵉ H₄))) σ (fst (fst s)))) , (snd (cmS (suc (suc (suc zero))) (pr ₑ3 (CompM.x₂ (fstᵉ O₄) (fstᵉ H₄)) (CompM.x₃ (fstᵉ O₄) (fstᵉ H₄))) σ (fst (fst s)))))) (R₁₂ : DSk (suc (suc (suc zero))) (prod (suc (suc (suc zero))) (ext (suc (suc (suc zero))) (ε (suc (suc (suc zero)))) (fstᵉ O₄)) (ext (suc (suc (suc zero))) (ε (suc (suc (suc zero)))) (fstᵉ O₄))) (fstᵉ H₄) σ ((fst (cmS (suc (suc (suc zero))) (pr ₑ3 (CompM.x₁ (fstᵉ O₄) (fstᵉ H₄)) (CompM.x₂ (fstᵉ O₄) (fstᵉ H₄))) σ (cmS (suc (suc (suc zero))) (Model.wkᴹ (fstᵉ O₄) (fstᵉ H₄) {CompM.Θ₃ (fstᵉ O₄) (fstᵉ H₄)} {CompM.Hbc (fstᵉ O₄) (fstᵉ H₄)}) σ (fst s)))) , (fst (cmS (suc (suc (suc zero))) (pr ₑ3 (CompM.x₂ (fstᵉ O₄) (fstᵉ H₄)) (CompM.x₃ (fstᵉ O₄) (fstᵉ H₄))) σ (fst (fst s)))))) (Ro : DSk (suc (suc (suc zero))) (prod (suc (suc (suc zero))) (ext (suc (suc (suc zero))) (ε (suc (suc (suc zero)))) (fstᵉ O₄)) (ext (suc (suc (suc zero))) (ε (suc (suc (suc zero)))) (fstᵉ O₄))) (fstᵉ H₄) σ ((fst (cmS (suc (suc (suc zero))) (pr ₑ3 (CompM.x₁ (fstᵉ O₄) (fstᵉ H₄)) (CompM.x₂ (fstᵉ O₄) (fstᵉ H₄))) σ (cmS (suc (suc (suc zero))) (Model.wkᴹ (fstᵉ O₄) (fstᵉ H₄) {CompM.Θ₃ (fstᵉ O₄) (fstᵉ H₄)} {CompM.Hbc (fstᵉ O₄) (fstᵉ H₄)}) σ (fst s)))) , (snd (cmS (suc (suc (suc zero))) (pr ₑ3 (CompM.x₂ (fstᵉ O₄) (fstᵉ H₄)) (CompM.x₃ (fstᵉ O₄) (fstᵉ H₄))) σ (fst (fst s))))))
         → φ (suc (suc (suc zero))) (pr ₑ3 (CompM.x₂ (fstᵉ O₄) (fstᵉ H₄)) (CompM.x₃ (fstᵉ O₄) (fstᵉ H₄))) (fstᵉ H₄) σ (fst (fst s)) (snd (fst s)) ≡ᶠ R₂₃
         → φ (suc (suc (suc zero))) (pr ₑ3 (CompM.x₁ (fstᵉ O₄) (fstᵉ H₄)) (CompM.x₂ (fstᵉ O₄) (fstᵉ H₄))) (fstᵉ H₄) σ (cmS (suc (suc (suc zero))) (Model.wkᴹ (fstᵉ O₄) (fstᵉ H₄) {CompM.Θ₃ (fstᵉ O₄) (fstᵉ H₄)} {CompM.Hbc (fstᵉ O₄) (fstᵉ H₄)}) σ (fst s)) (φ (suc (suc (suc zero))) (Model.wkᴹ (fstᵉ O₄) (fstᵉ H₄) {CompM.Θ₃ (fstᵉ O₄) (fstᵉ H₄)} {CompM.Hbc (fstᵉ O₄) (fstᵉ H₄)}) (rx (suc (suc (suc zero))) (pr ₑ3 (CompM.x₁ (fstᵉ O₄) (fstᵉ H₄)) (CompM.x₂ (fstᵉ O₄) (fstᵉ H₄))) (fstᵉ H₄)) σ (fst s) (snd s)) ≡ᶠ R₁₂
         → φ (suc (suc (suc zero))) (pr ₑ3 (CompM.x₁ (fstᵉ O₄) (fstᵉ H₄)) (CompM.x₃ (fstᵉ O₄) (fstᵉ H₄))) (fstᵉ H₄) σ (cmS (suc (suc (suc zero))) (CompM.w2 (fstᵉ O₄) (fstᵉ H₄)) σ s) (φ (suc (suc (suc zero))) (CompM.w2 (fstᵉ O₄) (fstᵉ H₄)) (rx (suc (suc (suc zero))) (pr ₑ3 (CompM.x₁ (fstᵉ O₄) (fstᵉ H₄)) (CompM.x₃ (fstᵉ O₄) (fstᵉ H₄))) (fstᵉ H₄)) σ s (dsk (suc (suc (suc zero))) (CompM.G (fstᵉ O₄) (fstᵉ H₄)) (CompM.Hac (fstᵉ O₄) (fstᵉ H₄)) mc₂ σ s)) ≡ᶠ Ro
         → bcompV4 σ (LvlR.dec (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ (fstᵉ O₄)))) σ (LvlR.dec (sndᵉ (ext (suc (suc (suc zero))) (ε (suc (suc (suc zero)))) (fstᵉ O₄))) σ (fst (cmS (suc (suc (suc zero))) (pr ₑ3 (CompM.x₁ (fstᵉ O₄) (fstᵉ H₄)) (CompM.x₂ (fstᵉ O₄) (fstᵉ H₄))) σ (cmS (suc (suc (suc zero))) (Model.wkᴹ (fstᵉ O₄) (fstᵉ H₄) {CompM.Θ₃ (fstᵉ O₄) (fstᵉ H₄)} {CompM.Hbc (fstᵉ O₄) (fstᵉ H₄)}) σ (fst s)))))) (LvlR.dec (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ (fstᵉ O₄)))) σ (LvlR.dec (sndᵉ (ext (suc (suc (suc zero))) (ε (suc (suc (suc zero)))) (fstᵉ O₄))) σ (fst (cmS (suc (suc (suc zero))) (pr ₑ3 (CompM.x₂ (fstᵉ O₄) (fstᵉ H₄)) (CompM.x₃ (fstᵉ O₄) (fstᵉ H₄))) σ (fst (fst s)))))) (LvlR.dec (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ (fstᵉ O₄)))) σ (LvlR.dec (sndᵉ (ext (suc (suc (suc zero))) (ε (suc (suc (suc zero)))) (fstᵉ O₄))) σ (snd (cmS (suc (suc (suc zero))) (pr ₑ3 (CompM.x₂ (fstᵉ O₄) (fstᵉ H₄)) (CompM.x₃ (fstᵉ O₄) (fstᵉ H₄))) σ (fst (fst s)))))) (fst (fst R₂₃)) (fst (fst R₁₂)) ≡ᶠ fst (fst Ro)
         → fst Ro ≡ᶠ bcomp2' σ (LvlR.dec (sndᵉ (ext (suc (suc (suc zero))) (ε (suc (suc (suc zero)))) (fstᵉ O₄))) σ (fst (cmS (suc (suc (suc zero))) (pr ₑ3 (CompM.x₁ (fstᵉ O₄) (fstᵉ H₄)) (CompM.x₂ (fstᵉ O₄) (fstᵉ H₄))) σ (cmS (suc (suc (suc zero))) (Model.wkᴹ (fstᵉ O₄) (fstᵉ H₄) {CompM.Θ₃ (fstᵉ O₄) (fstᵉ H₄)} {CompM.Hbc (fstᵉ O₄) (fstᵉ H₄)}) σ (fst s))))) (LvlR.dec (sndᵉ (ext (suc (suc (suc zero))) (ε (suc (suc (suc zero)))) (fstᵉ O₄))) σ (fst (cmS (suc (suc (suc zero))) (pr ₑ3 (CompM.x₂ (fstᵉ O₄) (fstᵉ H₄)) (CompM.x₃ (fstᵉ O₄) (fstᵉ H₄))) σ (fst (fst s))))) (LvlR.dec (sndᵉ (ext (suc (suc (suc zero))) (ε (suc (suc (suc zero)))) (fstᵉ O₄))) σ (snd (cmS (suc (suc (suc zero))) (pr ₑ3 (CompM.x₂ (fstᵉ O₄) (fstᵉ H₄)) (CompM.x₃ (fstᵉ O₄) (fstᵉ H₄))) σ (fst (fst s))))) (fst R₂₃) (fst R₁₂)
    gen2 R₂₃ R₁₂ ((_ , ro₁) , ro₂) β₂₃ β₁₂ βo reflᶠ =
      symᶠ (apsnd (pc6 (e (keep (keep (skip (skip done))))) (e (keep (skip (keep (skip done))))) (e (keep (skip (skip (keep done)))))
                       (e (skip (keep (keep (skip done))))) (e (skip (keep (skip (keep done))))) (e (skip (skip (keep (keep done)))))))
      where
        e : (τ : Thᵉ (suc (suc zero)) (suc (suc (suc (suc zero))))) → _
        e τ = E2tot (E1₃₂.edge (pr ₑ3 (CompM.x₂ (fstᵉ O₄) (fstᵉ H₄)) (CompM.x₃ (fstᵉ O₄) (fstᵉ H₄))) (fst (fst s)) (snd (fst s)) R₂₃ β₂₃ τ)
                    (E12₃₂.edge (pr ₑ3 (CompM.x₁ (fstᵉ O₄) (fstᵉ H₄)) (CompM.x₂ (fstᵉ O₄) (fstᵉ H₄))) (Model.wkᴹ (fstᵉ O₄) (fstᵉ H₄) {CompM.Θ₃ (fstᵉ O₄) (fstᵉ H₄)} {CompM.Hbc (fstᵉ O₄) (fstᵉ H₄)}) (fst s) (snd s) R₁₂ β₁₂ τ)
                    (symᶠ (DB₁ σ (LvlR.dec (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ (fstᵉ O₄)))) σ (LvlR.dec (sndᵉ (ext (suc (suc (suc zero))) (ε (suc (suc (suc zero)))) (fstᵉ O₄))) σ (fst (cmS (suc (suc (suc zero))) (pr ₑ3 (CompM.x₁ (fstᵉ O₄) (fstᵉ H₄)) (CompM.x₂ (fstᵉ O₄) (fstᵉ H₄))) σ (cmS (suc (suc (suc zero))) (Model.wkᴹ (fstᵉ O₄) (fstᵉ H₄) {CompM.Θ₃ (fstᵉ O₄) (fstᵉ H₄)} {CompM.Hbc (fstᵉ O₄) (fstᵉ H₄)}) σ (fst s)))))) (LvlR.dec (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ (fstᵉ O₄)))) σ (LvlR.dec (sndᵉ (ext (suc (suc (suc zero))) (ε (suc (suc (suc zero)))) (fstᵉ O₄))) σ (fst (cmS (suc (suc (suc zero))) (pr ₑ3 (CompM.x₂ (fstᵉ O₄) (fstᵉ H₄)) (CompM.x₃ (fstᵉ O₄) (fstᵉ H₄))) σ (fst (fst s)))))) (LvlR.dec (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ (fstᵉ O₄)))) σ (LvlR.dec (sndᵉ (ext (suc (suc (suc zero))) (ε (suc (suc (suc zero)))) (fstᵉ O₄))) σ (snd (cmS (suc (suc (suc zero))) (pr ₑ3 (CompM.x₂ (fstᵉ O₄) (fstᵉ H₄)) (CompM.x₃ (fstᵉ O₄) (fstᵉ H₄))) σ (fst (fst s)))))) (fst (fst R₂₃)) (fst (fst R₁₂)) τ))
                    (HZ₂ _ βo τ)
