{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- At any graph chain, the reading of extended horns commutes with projecting
-- to the level below.
--
-- This is the level compatibility (Lπ) of the reading by which κ is made
-- from a path of horns.  It comes from an outer path at horns whose vertex
-- paths do.
--
--   Lπ₀         the first part (Horns.Step13.spl) of L₀ at Γ ▷ A is L₀
--               at Γ of the projected horn, for every horn; and it is
--               strongly IsO at a horn whose vertex paths are.  This is
--               Horns.Step25.Lπᵛ with its ends converted, once: the
--               conversion is most of the module's cost;
--   csO         the canonical side one level up, split (Step13.canSp), lies
--               over the canonical side by a strongly IsO path (as Step20.PE
--               asks).
------------------------------------------------------------------------

module Cayley.Comparison.Cube.Horns.Step26 where

open import Cayley.Foundations.Prelude hiding (id ; _∘_)
open import Cayley.Comparison.DependentSide.Tower using (Thᵉ ; zero ; suc ; _⊙ᵉ_ ; _≡ᵉ_ ; reflᵉ ; _≡ᶠ_ ; reflᶠ)
open import Cayley.Comparison.Model.Nerve.Base using (module Mv)
open import Cayley.Comparison.Model.Nerve.Chains using (Chain ; g ; gc)
open import Cayley.Comparison.Model.Letters.Base using (ₑ1 ; ₑ3)
open import Cayley.Comparison.Model.Letters.Strict.Main using (LChain)
open import Cayley.Comparison.Model.Letters.Graphs.Chains using (LMu)
open import Cayley.Comparison.Model.Letters.Graphs.Step03 using (module GCY0)
open import Cayley.Comparison.Model.Contexts using (CS)
open import Cayley.Comparison.Model.Terms using (DSec)
open import Cayley.Comparison.Model.Interpretation.Composition using (module CompM)
open import Cayley.Comparison.Model.Interpretation.Base using (module IntM)
open import Cayley.Comparison.Model.Letters.Composition.Main using (module C3S)
open import Cayley.Comparison.Model.FaceRestriction.Recursion using (N4)
open import Cayley.Comparison.Model.FaceRestriction.Faces.Table023 using (s023)
open import Cayley.Comparison.Model.FaceRestriction.Step62 using () renaming (mc₃ to mc₃ˢ)
open import Cayley.Comparison.Model.FaceRestriction.Faces.Kit012 using (module C012)
open import Cayley.Comparison.Model.Triangle.Model using (σ₂)
open import Cayley.Correctness.Syntax.Base using (module Syntax)
open import Cayley.Comparison.Cube.Readings.Step03 using (module GI)
import Cayley.Comparison.Cube.Readings.Step18 as TS2
import Cayley.Comparison.Cube.CoherenceState.Step04 as TT1
import Cayley.Comparison.Cube.Horns.Step11 as GL0
import Cayley.Comparison.Cube.Horns.Step13 as GL2
import Cayley.Comparison.Cube.CoherenceState.Step10 as TW0
import Cayley.Comparison.Cube.CoherenceState.Step11 as TW1
open import Cayley.Comparison.Cube.ContextWedges.Step18 using (isos ; isos-ap ; isos-refl)
import Cayley.Comparison.Cube.Horns.Step24 as GN5
import Cayley.Comparison.Cube.Horns.Step25 as GN6
import Cayley.Comparison.Cube.ContextWedges.Step30 as W0
open import Cayley.Comparison.Cube.ContextWedges.Step18 using (IsOs)
open import Cayley.Comparison.Cube.ContextWedges.Step19 using (id3)

ttO : {A : Set} {x y : A} (P : x ≡ᶠ y) → IsOs (TW0.≡ᶠ→≡ P)
ttO reflᶠ = isos-refl

module FY (X : Thᵉ ₑ1 (suc ₑ3) → Set) (c : Chain ₑ3 X)
          (Hv : (v : Thᵉ ₑ1 (suc ₑ3)) → X v → X v → Set)
          (mv : (v : Thᵉ ₑ1 (suc ₑ3)) (a b c : X v) → Hv v b c → Hv v a b → Hv v a c)
          (lc : LChain ₑ3 X Hv c) (lm : LMu ₑ3 X Hv mv c lc)
          (cmp : Mv.CmpTy X (g ₑ3 X c)) (lcmp : GCY0.LcTy ₑ3 X c Hv mv lc lm cmp) where

  open Syntax using (Con ; Ty ; _▷_)
  open GI X c Hv mv lc lm cmp lcmp using (S ; Sm ; Tl ; Tlm ; Hi₀ ; O ; H ; L₄)

  module AtN (mc₄ : DSec N4 (CompM.G O H) (CompM.Hac O H)) (JNᴹ : IntM.JNTy O H)
             (nose : mc₃ˢ (C012.O₄ X c cmp Hv mv S Sm Tl Tlm Hi₀) (C012.K4.H₄ X c cmp Hv mv S Sm Tl Tlm Hi₀ L₄) mc₄ ≡ᵉ C3S.mc₂ X (g ₑ3 X c) (gc ₑ3 X c) Hv mv S Sm cmp Tl Tlm Hi₀) where

    Lπ₀ : (Γ : Con) (A : Ty Γ) (e : W0.At.E01 (suc (suc (suc zero))) (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ (Γ ▷ A)) id3) (e' : W0.At.E03 (suc (suc (suc zero))) (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ (Γ ▷ A)) id3) (d : GL0.At.E23 (suc (suc (suc zero))) (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ (Γ ▷ A)) id3)
        (u : W0.At.v01 (suc (suc (suc zero))) (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ (Γ ▷ A)) id3 e ≡ W0.At.v03 (suc (suc (suc zero))) (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ (Γ ▷ A)) id3 e') (t : GL0.At.xa (suc (suc (suc zero))) (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ (Γ ▷ A)) id3 e ≡ GL0.At.xc (suc (suc (suc zero))) (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ (Γ ▷ A)) id3 reflᵉ d) (t' : GL0.At.xb (suc (suc (suc zero))) (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ (Γ ▷ A)) id3 e' ≡ GL0.At.xd (suc (suc (suc zero))) (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ (Γ ▷ A)) id3 reflᵉ d)
        → GN5.Rd (fst (GL2.FY.AtN.spl X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ A (GL2.FY.AtN.L₀ X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose (Γ ▷ A) ((e , e' , u) , d , t , t')))) (GL2.FY.AtN.L₀ X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ ((fst e , fst e' , ap fst u) , fst d , ap fst t , ap fst t'))
                 (IsOs u) (IsOs t) (IsOs t')
    Lπ₀ Γ A e e' d u t t' = GN6.FY.AtN.Lπᵛ X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ A e e' d u t t'

    ------------------------------------------------------------------
    -- The canonical side's splitting (Horns.Step13.canSp) is strongly IsO.

    splO : (Γ : Con) (A : Ty Γ) (wv : Σ (TT1.FY.G.BC X c Hv mv lc lm cmp lcmp (TT1.FY.Cxf X c Hv mv lc lm cmp lcmp Γ)) (TT1.FY.G.BA X c Hv mv lc lm cmp lcmp (TT1.FY.Tyf X c Hv mv lc lm cmp lcmp A))) {u : TT1.FY.G.BC X c Hv mv lc lm cmp lcmp (TT1.FY.Cxf X c Hv mv lc lm cmp lcmp (Γ ▷ A))}
           (r : u ≡ TT1.FY.G.pack X c Hv mv lc lm cmp lcmp (TT1.FY.Tyf X c Hv mv lc lm cmp lcmp A) (fst wv) (snd wv)) → IsOs r → IsOs (GL2.FY.AtN.spl-of X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ A wv r)
    splO Γ A wv _ (isos reflᶠ reflᶠ) = isos-refl

    -- at an abstract context (at Γ ▷ A itself the outer path unfolds)
    ceO : (Γ : Con) (A : Ty Γ) (Γ'' : Con) (h : Γ'' ≡ᵉ (Γ ▷ A)) (Z : CS N4 (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ Γ'') (s023 ⊙ᵉ σ₂)) → IsOs (TW1.FY.AtN.canExtᴴ X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ A Γ'' h Z)
    ceO Γ A Γ'' h Z = ttO _

    -- canExtᴴ's transported end, at a variable w (at its value, the two
    -- spellings unfold to their tuples)
    yO : (Γ : Con) (A : Ty Γ) {x : TT1.FY.G.BC X c Hv mv lc lm cmp lcmp (TT1.FY.Cxf X c Hv mv lc lm cmp lcmp (Γ ▷ A))} (w : Σ (TT1.FY.G.BC X c Hv mv lc lm cmp lcmp (TT1.FY.Cxf X c Hv mv lc lm cmp lcmp (Γ ▷ A))) (TT1.FY.G.YC X c Hv mv lc lm cmp lcmp (TT1.FY.Cxf X c Hv mv lc lm cmp lcmp (Γ ▷ A))))
         (r : x ≡ fst (TW0.tr¹ (λ G → Σ (TT1.FY.G.BC X c Hv mv lc lm cmp lcmp G) (TT1.FY.G.YC X c Hv mv lc lm cmp lcmp G)) (TW0.sym¹ (TW1.FY.AtN.eᴴ X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ A (Γ ▷ A) reflᵉ)) w)) → IsOs r → IsOs {y = fst w} r
    yO Γ A w r o = o

    csO : (Γ : Con) (A : Ty Γ) (Z : CS N4 (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ (Γ ▷ A)) (s023 ⊙ᵉ σ₂)) → IsOs (ap fst (GL2.FY.AtN.canSp X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ A Z refl))
    csO Γ A Z = isos-ap fst (splO Γ A (GL2.FY.AtN.canΣ X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ A Z) (ap fst (TW1.FY.AtN.canExtᴴ X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ A (Γ ▷ A) reflᵉ Z)) (yO Γ A (TT1.FY.G.pack X c Hv mv lc lm cmp lcmp (TT1.FY.Tyf X c Hv mv lc lm cmp lcmp A) (TT1.FY.AtN.canLowᶠ X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ (fst (TW1.FY.AtN.Zᴴ X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ A (Γ ▷ A) reflᵉ Z))) (TT1.FY.G.cellB X c Hv mv lc lm cmp lcmp {A = TT1.FY.Tyf X c Hv mv lc lm cmp lcmp A} (TS2.FY.AtN.bdyL X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ A (fst (TW1.FY.AtN.Zᴴ X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ A (Γ ▷ A) reflᵉ Z)) (fst (fst (snd (TW1.FY.AtN.Zᴴ X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ A (Γ ▷ A) reflᵉ Z)))))) , (TT1.FY.AtN.canYᶠ X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ (fst (TW1.FY.AtN.Zᴴ X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ A (Γ ▷ A) reflᵉ Z)) , TS2.FY.AtN.rdG X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ A (TW1.FY.AtN.Zᴴ X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ A (Γ ▷ A) reflᵉ Z))) (ap fst (TW1.FY.AtN.canExtᴴ X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ A (Γ ▷ A) reflᵉ Z)) (isos-ap fst (ceO Γ A (Γ ▷ A) reflᵉ Z))))
