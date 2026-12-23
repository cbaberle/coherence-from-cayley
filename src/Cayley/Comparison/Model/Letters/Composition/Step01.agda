{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- The composite of a generic pair of arrows at vertices and edges, over any
-- object and arrow types given up to dimension 1.
--
-- Over any O₂ : DTw 2 ε and H₂ : DTw 2 (𝕆 × 𝕆) (𝕆 = ε ▷ O₂), with
--
--   mv'     a composition of H₂'s vertex letters (over the vertex
--           labels of three objects);
--   cmp     LComp1: a composition of H₂'s edge letters over 𝕆 × 𝕆's
--           edge data, whose output's boundary is the vertexwise
--           composite (bcomp) of the inputs' boundaries,
--
-- the section over CompM's generic composable pair:
--
--   mc₀     level 0: mv' at the pair's vertex letters;
--   lab1    level 1: cmp at the pair's edge letters;
--   mc₁     mc₀ ,ᵉ lab1 : DSec 2 (CompM.G O₂ H₂) (CompM.Hac O₂ H₂);
--   C1u     the same two levels over O₃, H₃ of level 3, spelled as the
--           lower part of the level-3 pair (fstᵉ (CompM.G O₃ H₃)), with
--           C1's input type at (fstᵉ O₃, fstᵉ H₃).
--
-- The towers are kept abstract on purpose: then the labels of Hbc, Hab
-- and Hac are neutral (sndᵉ H₂ applied to their reindexed closures),
-- unification assigns cmp's ℍ-data from them without unfolding, and the
-- one comparison left, of the output boundary φ(dsk mc₀) with bcomp of
-- the inputs' boundaries, reduces to the vertex letters (every
-- coherence path of the maps along which they are reindexed is reflᶠ
-- at level 0).  With the concrete letter tower (Letters.Base) the same
-- comparisons unfold NatI's homN at differently spelled closures, and
-- even inferring the type of one input letter costs 16 s and 6 GB.
-- Levels are spelled suc (suc zero), as
-- the patterns of the assembly (Composition.Section) produce them, and the
-- exported types name only CompM's and the tower library's originals
-- (no local abbreviations), so that an instance meets the consumer's
-- types syntactically.
------------------------------------------------------------------------

module Cayley.Comparison.Model.Letters.Composition.Step01 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; Thᵉ ; _⊙ᵉ_ ; ix ; tab)
open import Cayley.Comparison.Model.OuterSigma using (_,ᵉ_ ; fstᵉ ; sndᵉ)
open import Cayley.Comparison.Model.Contexts
open import Cayley.Comparison.Model.Terms using (ε ; ext ; DSec ; dsk)
open import Cayley.Comparison.Model.SectionMaps using (prod)
open import Cayley.Comparison.Model.Interpretation.Composition using (module CompM)

module C1 {d : ℕᵉ} (O₂ : DTw (suc (suc zero)) (ε (suc (suc zero)) {d}))
          (H₂ : DTw (suc (suc zero)) (prod (suc (suc zero)) (ext (suc (suc zero)) (ε (suc (suc zero))) O₂)
                                                            (ext (suc (suc zero)) (ε (suc (suc zero))) O₂)))
          (mv' : (v : Thᵉ (suc zero) (suc d))
                 (la lb lc : LvlR.CL (sndᵉ (ext (suc zero) (ε (suc zero)) (fstᵉ O₂))) v tt)
               → sndᵉ (fstᵉ H₂) v tt (lb , lc) tt → sndᵉ (fstᵉ H₂) v tt (la , lb) tt → sndᵉ (fstᵉ H₂) v tt (la , lc) tt) where

  ----------------------------------------------------------------------
  -- Level 0.

  mc₀ : DSec (suc zero) (fstᵉ (CompM.G O₂ H₂)) (fstᵉ (CompM.Hac O₂ H₂))
  mc₀ = record {} ,ᵉ λ v s x → mv' v _ _ _ (snd (fst x)) (snd x)

  ----------------------------------------------------------------------
  -- The vertexwise composite of two edge boundaries.

  BP : (σ : Thᵉ (suc (suc zero)) (suc d)) (C C' : LvlR.CS' (sndᵉ (ext (suc zero) (ε (suc zero)) (fstᵉ O₂))) σ) → Thᵉ (suc zero) (suc (suc zero)) → Set
  BP σ C C' τ = sndᵉ (fstᵉ H₂) (σ ⊙ᵉ τ) tt (LvlR.lab (sndᵉ (prod (suc zero) (ext (suc zero) (ε (suc zero)) (fstᵉ O₂)) (ext (suc zero) (ε (suc zero)) (fstᵉ O₂)))) σ (C , C') τ) tt

  bcomp : (σ : Thᵉ (suc (suc zero)) (suc d)) (Ca Cb Cc : LvlR.CS' (sndᵉ (ext (suc zero) (ε (suc zero)) (fstᵉ O₂))) σ)
        → DSk (suc zero) (prod (suc zero) (ext (suc zero) (ε (suc zero)) (fstᵉ O₂)) (ext (suc zero) (ε (suc zero)) (fstᵉ O₂))) (fstᵉ H₂) σ (Cb , Cc) → DSk (suc zero) (prod (suc zero) (ext (suc zero) (ε (suc zero)) (fstᵉ O₂)) (ext (suc zero) (ε (suc zero)) (fstᵉ O₂))) (fstᵉ H₂) σ (Ca , Cb)
        → DSk (suc zero) (prod (suc zero) (ext (suc zero) (ε (suc zero)) (fstᵉ O₂)) (ext (suc zero) (ε (suc zero)) (fstᵉ O₂))) (fstᵉ H₂) σ (Ca , Cc)
  bcomp σ Ca Cb Cc (_ , Q₂₃) (_ , Q₁₂) =
    tt , tab {suc zero} {suc (suc zero)} {BP σ Ca Cc}
             (λ τ → mv' (σ ⊙ᵉ τ) (LvlR.lab (sndᵉ (ext (suc zero) (ε (suc zero)) (fstᵉ O₂))) σ Ca τ) (LvlR.lab (sndᵉ (ext (suc zero) (ε (suc zero)) (fstᵉ O₂))) σ Cb τ) (LvlR.lab (sndᵉ (ext (suc zero) (ε (suc zero)) (fstᵉ O₂))) σ Cc τ)
                        (ix {suc zero} {suc (suc zero)} {BP σ Cb Cc} Q₂₃ τ) (ix {suc zero} {suc (suc zero)} {BP σ Ca Cb} Q₁₂ τ))

  ----------------------------------------------------------------------
  -- The input at level 1: a composition of edge letters over 𝕆 × 𝕆's
  -- edge data, with the vertexwise composite as the output's boundary.

  LComp1 : SSet
  LComp1 = (σ : Thᵉ (suc (suc zero)) (suc d)) (Ca Cb Cc : LvlR.CS' (sndᵉ (ext (suc zero) (ε (suc zero)) (fstᵉ O₂))) σ)
           (La : LvlR.CL (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) O₂)) σ Ca) (Lb : LvlR.CL (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) O₂)) σ Cb) (Lc : LvlR.CL (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) O₂)) σ Cc)
           (R₂₃ : DSk (suc zero) (prod (suc zero) (ext (suc zero) (ε (suc zero)) (fstᵉ O₂)) (ext (suc zero) (ε (suc zero)) (fstᵉ O₂))) (fstᵉ H₂) σ (Cb , Cc)) (R₁₂ : DSk (suc zero) (prod (suc zero) (ext (suc zero) (ε (suc zero)) (fstᵉ O₂)) (ext (suc zero) (ε (suc zero)) (fstᵉ O₂))) (fstᵉ H₂) σ (Ca , Cb))
         → sndᵉ H₂ σ (Cb , Cc) (Lb , Lc) R₂₃ → sndᵉ H₂ σ (Ca , Cb) (La , Lb) R₁₂
         → sndᵉ H₂ σ (Ca , Cc) (La , Lc) (bcomp σ Ca Cb Cc R₂₃ R₁₂)

  ----------------------------------------------------------------------
  -- Level 1, and the section.

  module _ (cmp : LComp1) where

    lab1 : (σ : Thᵉ (suc (suc zero)) (suc d)) (s : CS (suc zero) (fstᵉ (CompM.G O₂ H₂)) σ) (x : LvlR.CL (sndᵉ (CompM.G O₂ H₂)) σ s)
         → sndᵉ (CompM.Hac O₂ H₂) σ s x (dsk (suc zero) (fstᵉ (CompM.G O₂ H₂)) (fstᵉ (CompM.Hac O₂ H₂)) mc₀ σ s)
    lab1 σ s x = cmp σ _ _ _ _ _ _ _ _ (snd (fst x)) (snd x)

    mc₁ : DSec (suc (suc zero)) (CompM.G O₂ H₂) (CompM.Hac O₂ H₂)
    mc₁ = mc₀ ,ᵉ lab1

------------------------------------------------------------------------
-- The same section, spelled as the lower part of a level-3 one: over
-- O₃, H₃, with the pair's towers fstᵉ (CompM.G O₃ H₃) and fstᵉ
-- (CompM.Hac O₃ H₃).  C1's mc₁ at (fstᵉ O₃, fstᵉ H₃) is the same
-- section, but its type names CompM.G (fstᵉ O₃) (fstᵉ H₃), and
-- comparing the two spellings compares the maps' coherence fields (more
-- than 120 s and 9 GB even with O₃, H₃ abstract); so the two levels are
-- restated in this spelling, with C1's input type and bcomp.

module C1u {d : ℕᵉ} (O₃ : DTw (suc (suc (suc zero))) (ε (suc (suc (suc zero))) {d}))
           (H₃ : DTw (suc (suc (suc zero))) (prod (suc (suc (suc zero))) (ext (suc (suc (suc zero))) (ε (suc (suc (suc zero)))) O₃)
                                                                      (ext (suc (suc (suc zero))) (ε (suc (suc (suc zero)))) O₃)))
           (mv' : (v : Thᵉ (suc zero) (suc d))
                  (la lb lc : LvlR.CL (sndᵉ (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃)))) v tt)
                → sndᵉ (fstᵉ (fstᵉ H₃)) v tt (lb , lc) tt → sndᵉ (fstᵉ (fstᵉ H₃)) v tt (la , lb) tt
                → sndᵉ (fstᵉ (fstᵉ H₃)) v tt (la , lc) tt)
           (cmp : C1.LComp1 (fstᵉ O₃) (fstᵉ H₃) mv') where

  mc₀u : DSec (suc zero) (fstᵉ (fstᵉ (CompM.G O₃ H₃))) (fstᵉ (fstᵉ (CompM.Hac O₃ H₃)))
  mc₀u = record {} ,ᵉ λ v s x → mv' v _ _ _ (snd (fst x)) (snd x)

  lab1u : (σ : Thᵉ (suc (suc zero)) (suc d)) (s : CS (suc zero) (fstᵉ (fstᵉ (CompM.G O₃ H₃))) σ)
          (x : LvlR.CL (sndᵉ (fstᵉ (CompM.G O₃ H₃))) σ s)
        → sndᵉ (fstᵉ (CompM.Hac O₃ H₃)) σ s x (dsk (suc zero) (fstᵉ (fstᵉ (CompM.G O₃ H₃))) (fstᵉ (fstᵉ (CompM.Hac O₃ H₃))) mc₀u σ s)
  lab1u σ s x = cmp σ _ _ _ _ _ _ _ _ (snd (fst x)) (snd x)

  mc₁u : DSec (suc (suc zero)) (fstᵉ (CompM.G O₃ H₃)) (fstᵉ (CompM.Hac O₃ H₃))
  mc₁u = mc₀u ,ᵉ lab1u
