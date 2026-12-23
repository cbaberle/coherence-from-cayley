{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- At the third face of any graph chain, the coherence condition passes to
-- the next level, given the given side and κ at that level.
--
-- The step needs three facts: what the canonical side is one level up (N1,
-- proved here from Step11), what the given side is (N2), and what κ is (N3).
-- The last two are assumptions here.
--
-- The data, over a context Γ and a type A:
--
--   Γ″, h      the next context, outer-equal to Γ ▷ A (in the cube
--              Γₖ (suc i) and reflᵉ);
--   Z          the canonical closure one level up (Step05.Zᴼ₁);
--   Xc, e1     the next state's closure and a path to Z;
--   x₀, P      the state's closure and a path to fst Z, with Z moved along h
--              (Step11.Zᴴ);
--   w₁ y₁ v₁   the step's given lower data, third face, and cells;
--   ω, ch, κ′  κ, the state's Coh, and the cell agreement at Z's own lower
--              data.
--
-- They give:
--
--   ωmv, κmv   ω and κ′ moved along P (J): the agreement and the cell
--              agreement at fst Z;
--   N1g        the next canonical side at Xc is the pair of the canonical
--              side at fst Z, Z's cells, and Z's top (Step11.canExtᴴ, after
--              e1);
--   u1, N2Ty   the pair the next given side must be, and the assumption that
--              it is: the step's lower data and cells, and the third face
--              y₁ with the top read at Z moved along the datum
--              (CoherenceState.Step04.datumP at P; J on h);
--   N3T        the assumption on κ: the agreement Ω one level up is N1g,
--              then ωNext of the moved ω and κ′, then N2 backwards;
--   tetWg      the next level's Coh at Xc, Ω, and the given third face:
--              Step03.tetWG at N1g and stepCoh (J on h, e1, and P).
------------------------------------------------------------------------

module Cayley.Comparison.Cube.CoherenceState.Step12 where

open import Cayley.Foundations.Prelude hiding (id ; _∘_)
open import Cayley.Comparison.DependentSide.Tower using (Thᵉ ; suc ; _⊙ᵉ_ ; _≡ᵉ_ ; reflᵉ)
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
open import Cayley.Comparison.Model.FaceRestriction.Faces.Kit023 using (module C023)
open import Cayley.Comparison.Model.Triangle.Model using (σ₂)
open import Cayley.Correctness.Syntax.Base using (module Syntax)
open import Cayley.Comparison.Cube.Readings.Step03 using (module GI)
import Cayley.Comparison.Cube.Readings.Step18 as TS2
import Cayley.Comparison.Cube.CoherenceState.Step03 as TT0
import Cayley.Comparison.Cube.CoherenceState.Step04 as TT1
import Cayley.Comparison.Cube.CoherenceState.Step11 as TW1
import Cayley.Comparison.Cube.CoherenceState.Step10 as W0

module FY (X : Thᵉ ₑ1 (suc ₑ3) → Set) (c : Chain ₑ3 X)
          (Hv : (v : Thᵉ ₑ1 (suc ₑ3)) → X v → X v → Set)
          (mv : (v : Thᵉ ₑ1 (suc ₑ3)) (a b c : X v) → Hv v b c → Hv v a b → Hv v a c)
          (lc : LChain ₑ3 X Hv c) (lm : LMu ₑ3 X Hv mv c lc)
          (cmp : Mv.CmpTy X (g ₑ3 X c)) (lcmp : GCY0.LcTy ₑ3 X c Hv mv lc lm cmp) where

  open Syntax using (Con ; Ty ; _▷_)
  open GI X c Hv mv lc lm cmp lcmp using (S ; Sm ; Tl ; Tlm ; Hi₀ ; O ; H ; L₄)

  module AtN (mc₄ : DSec N4 (CompM.G O H) (CompM.Hac O H)) (JNᴹ : IntM.JNTy O H)
             (nose : mc₃ˢ (C023.O₄ X c cmp Hv mv S Sm Tl Tlm Hi₀) (C023.K4.H₄ X c cmp Hv mv S Sm Tl Tlm Hi₀ L₄) mc₄ ≡ᵉ C3S.mc₂ X (g ₑ3 X c) (gc ₑ3 X c) Hv mv S Sm cmp Tl Tlm Hi₀) where

    -- the agreement and the cell agreement, moved along the closure path
    ωmv : (Γ : Con) {x₀ x : CS N4 (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ Γ) (s023 ⊙ᵉ σ₂)} (P : x₀ ≡ x) {w₁ : TT1.FY.G.BC X c Hv mv lc lm cmp lcmp (TT1.FY.Cxf X c Hv mv lc lm cmp lcmp Γ)}
        → (TT1.FY.AtN.canLowᶠ X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ x₀) ≡ w₁ → (TT1.FY.AtN.canLowᶠ X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ x) ≡ w₁
    ωmv Γ refl ω = ω

    κmv : (Γ : Con) (A : Ty Γ) {x₀ x : CS N4 (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ Γ) (s023 ⊙ᵉ σ₂)} (P : x₀ ≡ x) (l : (TS2.FY.AtN.LowT X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ A x))
          {w₁ : TT1.FY.G.BC X c Hv mv lc lm cmp lcmp (TT1.FY.Cxf X c Hv mv lc lm cmp lcmp Γ)} (ω : (TT1.FY.AtN.canLowᶠ X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ x₀) ≡ w₁) {v₁ : TT1.FY.G.BA X c Hv mv lc lm cmp lcmp (TT1.FY.Tyf X c Hv mv lc lm cmp lcmp A) w₁}
        → TT1.FY.AtN.KT′ᶠ X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ A x₀ x P l ω v₁
        → tr (TT1.FY.G.BA X c Hv mv lc lm cmp lcmp (TT1.FY.Tyf X c Hv mv lc lm cmp lcmp A)) (ωmv Γ P ω) (TT1.FY.G.cellB X c Hv mv lc lm cmp lcmp {A = (TT1.FY.Tyf X c Hv mv lc lm cmp lcmp A)} (TS2.FY.AtN.bdyL X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ A x l)) ≡ v₁
    κmv Γ A refl l ω κ′ = κ′

    -- N1′: the next canonical side at Xc (CoherenceState.Step11.canExtᴴ's form)
    N1g : (Γ : Con) (A : Ty Γ) (Γ″ : Con) (h : Γ″ ≡ᵉ (Γ ▷ A)) (Z Xc : CS N4 (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ Γ″) (s023 ⊙ᵉ σ₂)) (e1 : Xc ≡ Z)
        → _≡_ {A = Σ (TT1.FY.G.BC X c Hv mv lc lm cmp lcmp (TT1.FY.Cxf X c Hv mv lc lm cmp lcmp Γ″)) (TT1.FY.G.YC X c Hv mv lc lm cmp lcmp (TT1.FY.Cxf X c Hv mv lc lm cmp lcmp Γ″))} ((TT1.FY.AtN.canLowᶠ X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ″ Xc) , (TT1.FY.AtN.canYᶠ X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ″ Xc))
              (W0.tr¹ (λ G → Σ (TT1.FY.G.BC X c Hv mv lc lm cmp lcmp G) (TT1.FY.G.YC X c Hv mv lc lm cmp lcmp G)) (W0.sym¹ (TW1.FY.AtN.eᴴ X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ A Γ″ h))
                 (TT1.FY.G.pack X c Hv mv lc lm cmp lcmp (TT1.FY.Tyf X c Hv mv lc lm cmp lcmp A) (TT1.FY.AtN.canLowᶠ X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ (fst (TW1.FY.AtN.Zᴴ X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ A Γ″ h Z))) (TT1.FY.G.cellB X c Hv mv lc lm cmp lcmp {A = (TT1.FY.Tyf X c Hv mv lc lm cmp lcmp A)} (TS2.FY.AtN.bdyL X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ A (fst (TW1.FY.AtN.Zᴴ X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ A Γ″ h Z)) (fst (fst (snd (TW1.FY.AtN.Zᴴ X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ A Γ″ h Z)))))) , ((TT1.FY.AtN.canYᶠ X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ (fst (TW1.FY.AtN.Zᴴ X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ A Γ″ h Z))) , (TS2.FY.AtN.rdG X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ A (TW1.FY.AtN.Zᴴ X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ A Γ″ h Z)))))
    N1g Γ A Γ″ h Z .Z refl = TW1.FY.AtN.canExtᴴ X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ A Γ″ h Z

    -- N2′'s right-hand side and N3′'s type (J on h), opaque: at the cube
    -- they are met by name (unfolded there, the pack form at Γₖ (suc i)
    -- is compared with FL₂'s context at the concrete type: heap exhausted)
    opaque
      u1 : (Γ : Con) (A : Ty Γ) (Γ″ : Con) (h : Γ″ ≡ᵉ (Γ ▷ A)) (Z Xc : CS N4 (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ Γ″) (s023 ⊙ᵉ σ₂)) (e1 : Xc ≡ Z) (x₀ : CS N4 (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ Γ) (s023 ⊙ᵉ σ₂)) (P : x₀ ≡ fst (TW1.FY.AtN.Zᴴ X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ A Γ″ h Z))
              (w₁ : TT1.FY.G.BC X c Hv mv lc lm cmp lcmp (TT1.FY.Cxf X c Hv mv lc lm cmp lcmp Γ)) (y₁ : TT1.FY.G.YC X c Hv mv lc lm cmp lcmp (TT1.FY.Cxf X c Hv mv lc lm cmp lcmp Γ) w₁) (v₁ : TT1.FY.G.BA X c Hv mv lc lm cmp lcmp (TT1.FY.Tyf X c Hv mv lc lm cmp lcmp A) w₁)
              (ω : (TT1.FY.AtN.canLowᶠ X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ x₀) ≡ w₁) (ch : TT1.FY.AtN.Cohᶠ X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ x₀ ω y₁)
              (κ′ : TT1.FY.AtN.KT′ᶠ X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ A x₀ (fst (TW1.FY.AtN.Zᴴ X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ A Γ″ h Z)) P (fst (fst (snd (TW1.FY.AtN.Zᴴ X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ A Γ″ h Z)))) ω v₁) → Σ (TT1.FY.G.BC X c Hv mv lc lm cmp lcmp (TT1.FY.Cxf X c Hv mv lc lm cmp lcmp Γ″)) (TT1.FY.G.YC X c Hv mv lc lm cmp lcmp (TT1.FY.Cxf X c Hv mv lc lm cmp lcmp Γ″))
      u1 Γ A .(Γ ▷ A) reflᵉ Z Xc e1 x₀ P w₁ y₁ v₁ ω ch κ′ = (TT1.FY.G.pack X c Hv mv lc lm cmp lcmp (TT1.FY.Tyf X c Hv mv lc lm cmp lcmp A) w₁ v₁ , (y₁ , TS2.FY.AtN.rdY X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ A Z (TT1.FY.AtN.datumP X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ A x₀ (fst Z) P (fst (fst (snd Z))) w₁ y₁ v₁ ω ch κ′)))

    -- N2′'s type, by name
    N2Ty : (Γ : Con) (A : Ty Γ) (Γ″ : Con) (h : Γ″ ≡ᵉ (Γ ▷ A)) (Z Xc : CS N4 (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ Γ″) (s023 ⊙ᵉ σ₂)) (e1 : Xc ≡ Z) (x₀ : CS N4 (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ Γ) (s023 ⊙ᵉ σ₂)) (P : x₀ ≡ fst (TW1.FY.AtN.Zᴴ X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ A Γ″ h Z))
              (w₁ : TT1.FY.G.BC X c Hv mv lc lm cmp lcmp (TT1.FY.Cxf X c Hv mv lc lm cmp lcmp Γ)) (y₁ : TT1.FY.G.YC X c Hv mv lc lm cmp lcmp (TT1.FY.Cxf X c Hv mv lc lm cmp lcmp Γ) w₁) (v₁ : TT1.FY.G.BA X c Hv mv lc lm cmp lcmp (TT1.FY.Tyf X c Hv mv lc lm cmp lcmp A) w₁)
              (ω : (TT1.FY.AtN.canLowᶠ X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ x₀) ≡ w₁) (ch : TT1.FY.AtN.Cohᶠ X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ x₀ ω y₁)
              (κ′ : TT1.FY.AtN.KT′ᶠ X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ A x₀ (fst (TW1.FY.AtN.Zᴴ X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ A Γ″ h Z)) P (fst (fst (snd (TW1.FY.AtN.Zᴴ X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ A Γ″ h Z)))) ω v₁) (U₁ : Σ (TT1.FY.G.BC X c Hv mv lc lm cmp lcmp (TT1.FY.Cxf X c Hv mv lc lm cmp lcmp Γ″)) (TT1.FY.G.YC X c Hv mv lc lm cmp lcmp (TT1.FY.Cxf X c Hv mv lc lm cmp lcmp Γ″))) → Set
    N2Ty Γ A Γ″ h Z Xc e1 x₀ P w₁ y₁ v₁ ω ch κ′ U₁ = U₁ ≡ u1 Γ A Γ″ h Z Xc e1 x₀ P w₁ y₁ v₁ ω ch κ′

    opaque
      unfolding u1

      N3T : (Γ : Con) (A : Ty Γ) (Γ″ : Con) (h : Γ″ ≡ᵉ (Γ ▷ A)) (Z Xc : CS N4 (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ Γ″) (s023 ⊙ᵉ σ₂)) (e1 : Xc ≡ Z) (x₀ : CS N4 (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ Γ) (s023 ⊙ᵉ σ₂)) (P : x₀ ≡ fst (TW1.FY.AtN.Zᴴ X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ A Γ″ h Z))
              (w₁ : TT1.FY.G.BC X c Hv mv lc lm cmp lcmp (TT1.FY.Cxf X c Hv mv lc lm cmp lcmp Γ)) (y₁ : TT1.FY.G.YC X c Hv mv lc lm cmp lcmp (TT1.FY.Cxf X c Hv mv lc lm cmp lcmp Γ) w₁) (v₁ : TT1.FY.G.BA X c Hv mv lc lm cmp lcmp (TT1.FY.Tyf X c Hv mv lc lm cmp lcmp A) w₁)
              (ω : (TT1.FY.AtN.canLowᶠ X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ x₀) ≡ w₁) (ch : TT1.FY.AtN.Cohᶠ X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ x₀ ω y₁)
              (κ′ : TT1.FY.AtN.KT′ᶠ X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ A x₀ (fst (TW1.FY.AtN.Zᴴ X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ A Γ″ h Z)) P (fst (fst (snd (TW1.FY.AtN.Zᴴ X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ A Γ″ h Z)))) ω v₁)
            (U₁ : Σ (TT1.FY.G.BC X c Hv mv lc lm cmp lcmp (TT1.FY.Cxf X c Hv mv lc lm cmp lcmp Γ″)) (TT1.FY.G.YC X c Hv mv lc lm cmp lcmp (TT1.FY.Cxf X c Hv mv lc lm cmp lcmp Γ″))) (N2 : N2Ty Γ A Γ″ h Z Xc e1 x₀ P w₁ y₁ v₁ ω ch κ′ U₁)
            (Ω : (TT1.FY.AtN.canLowᶠ X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ″ Xc) ≡ fst U₁) → Set
      N3T Γ A .(Γ ▷ A) reflᵉ Z Xc e1 x₀ P w₁ y₁ v₁ ω ch κ′ U₁ N2 Ω =
        Ω ≡ ap fst (N1g Γ A (Γ ▷ A) reflᵉ Z Xc e1) ∙ (TT1.FY.G.ωNext X c Hv mv lc lm cmp lcmp (TT1.FY.Tyf X c Hv mv lc lm cmp lcmp A) (ωmv Γ P ω) (κmv Γ A P (fst (fst (snd Z))) ω κ′) ∙ sym (ap fst N2))

    -- u1 and N3T at h := reflᵉ
    opaque
      unfolding N3T

      u1-β : (Γ : Con) (A : Ty Γ) (Z Xc : CS N4 (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ (Γ ▷ A)) (s023 ⊙ᵉ σ₂)) (e1 : Xc ≡ Z) (x₀ : CS N4 (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ Γ) (s023 ⊙ᵉ σ₂)) (P : x₀ ≡ fst Z)
             (w₁ : TT1.FY.G.BC X c Hv mv lc lm cmp lcmp (TT1.FY.Cxf X c Hv mv lc lm cmp lcmp Γ)) (y₁ : TT1.FY.G.YC X c Hv mv lc lm cmp lcmp (TT1.FY.Cxf X c Hv mv lc lm cmp lcmp Γ) w₁) (v₁ : TT1.FY.G.BA X c Hv mv lc lm cmp lcmp (TT1.FY.Tyf X c Hv mv lc lm cmp lcmp A) w₁)
             (ω : (TT1.FY.AtN.canLowᶠ X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ x₀) ≡ w₁) (ch : TT1.FY.AtN.Cohᶠ X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ x₀ ω y₁)
             (κ′ : TT1.FY.AtN.KT′ᶠ X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ A x₀ (fst Z) P (fst (fst (snd Z))) ω v₁)
           → u1 Γ A (Γ ▷ A) reflᵉ Z Xc e1 x₀ P w₁ y₁ v₁ ω ch κ′ ≡ (TT1.FY.G.pack X c Hv mv lc lm cmp lcmp (TT1.FY.Tyf X c Hv mv lc lm cmp lcmp A) w₁ v₁ , (y₁ , TS2.FY.AtN.rdY X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ A Z (TT1.FY.AtN.datumP X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ A x₀ (fst Z) P (fst (fst (snd Z))) w₁ y₁ v₁ ω ch κ′)))
      u1-β Γ A Z Xc e1 x₀ P w₁ y₁ v₁ ω ch κ′ = refl

      -- the level step
      tetWg : (Γ : Con) (A : Ty Γ) (Γ″ : Con) (h : Γ″ ≡ᵉ (Γ ▷ A)) (Z Xc : CS N4 (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ Γ″) (s023 ⊙ᵉ σ₂)) (e1 : Xc ≡ Z) (x₀ : CS N4 (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ Γ) (s023 ⊙ᵉ σ₂)) (P : x₀ ≡ fst (TW1.FY.AtN.Zᴴ X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ A Γ″ h Z))
              (w₁ : TT1.FY.G.BC X c Hv mv lc lm cmp lcmp (TT1.FY.Cxf X c Hv mv lc lm cmp lcmp Γ)) (y₁ : TT1.FY.G.YC X c Hv mv lc lm cmp lcmp (TT1.FY.Cxf X c Hv mv lc lm cmp lcmp Γ) w₁) (v₁ : TT1.FY.G.BA X c Hv mv lc lm cmp lcmp (TT1.FY.Tyf X c Hv mv lc lm cmp lcmp A) w₁)
              (ω : (TT1.FY.AtN.canLowᶠ X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ x₀) ≡ w₁) (ch : TT1.FY.AtN.Cohᶠ X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ x₀ ω y₁)
              (κ′ : TT1.FY.AtN.KT′ᶠ X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ A x₀ (fst (TW1.FY.AtN.Zᴴ X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ A Γ″ h Z)) P (fst (fst (snd (TW1.FY.AtN.Zᴴ X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ A Γ″ h Z)))) ω v₁)
              (U₁ : Σ (TT1.FY.G.BC X c Hv mv lc lm cmp lcmp (TT1.FY.Cxf X c Hv mv lc lm cmp lcmp Γ″)) (TT1.FY.G.YC X c Hv mv lc lm cmp lcmp (TT1.FY.Cxf X c Hv mv lc lm cmp lcmp Γ″))) (N2 : N2Ty Γ A Γ″ h Z Xc e1 x₀ P w₁ y₁ v₁ ω ch κ′ U₁)
              (Ω : (TT1.FY.AtN.canLowᶠ X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ″ Xc) ≡ fst U₁) → N3T Γ A Γ″ h Z Xc e1 x₀ P w₁ y₁ v₁ ω ch κ′ U₁ N2 Ω
            → TT1.FY.AtN.Cohᶠ X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ″ Xc Ω (snd U₁)
      tetWg Γ A .(Γ ▷ A) reflᵉ Z .Z refl .(fst Z) refl w₁ y₁ v₁ ω ch κ′ U₁ N2 Ω N3 =
        TT0.tetWG {W = TT1.FY.G.BC X c Hv mv lc lm cmp lcmp (TT1.FY.Cxf X c Hv mv lc lm cmp lcmp (Γ ▷ A))} {Y = TT1.FY.G.YC X c Hv mv lc lm cmp lcmp (TT1.FY.Cxf X c Hv mv lc lm cmp lcmp (Γ ▷ A))} (N1g Γ A (Γ ▷ A) reflᵉ Z Z refl) N2 (TT1.FY.G.ωNext X c Hv mv lc lm cmp lcmp (TT1.FY.Tyf X c Hv mv lc lm cmp lcmp A) ω κ′) Ω N3
                  (TT1.FY.G.stepCoh X c Hv mv lc lm cmp lcmp (TT1.FY.Tyf X c Hv mv lc lm cmp lcmp A) ω ch κ′ (TS2.FY.AtN.rdG X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ A Z))
