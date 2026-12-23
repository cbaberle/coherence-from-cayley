{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- At the third face of any graph chain, the coherence condition, and the
-- path of boundaries that it gives together with κ′.
--
-- This is Step03 at the data of the chain, stated over the chain's own
-- names, so that an instance does not have to spell out the data of the
-- simplicial model.
--
--   G          Step03.G at the face's data, applied once;
--   Cxf, Tyf   a context and a type of the language as data at the face;
--   AtN:
--     canLowᶠ, canYᶠ   the canonical side at a context closure x of the
--              face: the self-read lower data and third face of
--              Readings.Step18's reading direction rdW at x;
--     datumᶠ   the path of boundaries, from Coh at the canonical side and
--              a cell agreement over the same lower-data agreement, starting
--              at the boundary that Readings.Step18's bdyL computes;
--     cellAt, datumP   the same with Coh at a closure x₀ and an outer path
--              x₀ ≡ x to the reading's closure (J): an instance then
--              compares closures, never their readings;
--     Cohᶠ, KT′ᶠ   the coherence predicate and the cell agreement's type
--              there, by name: an instance states its Coh and κ′ with
--              these heads, so it meets datumP without unfolding.
------------------------------------------------------------------------

module Cayley.Comparison.Cube.CoherenceState.Step04 where

open import Cayley.Foundations.Prelude hiding (id ; _∘_)
open import Cayley.Comparison.DependentSide.Tower using (Thᵉ ; suc ; _⊙ᵉ_ ; _≡ᵉ_)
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
open import Cayley.Comparison.Model.Letters.TriangleComposition.Main using (module C6T)
open import Cayley.Comparison.Model.FaceRestriction.Recursion using (N4)
open import Cayley.Comparison.Model.FaceRestriction.Faces.Table023 using (s023 ; module CF ; module CH)
open import Cayley.Comparison.Model.FaceRestriction.Step62 using () renaming (mc₃ to mc₃ˢ)
open import Cayley.Comparison.Model.FaceRestriction.Faces.Kit023 using (module C023)
open import Cayley.Comparison.Model.Triangle.Model using (σ₂)
open import Cayley.Comparison.Model.Triangle.Statement using (module FL2)
open import Cayley.Correctness.Syntax.Base using (module Syntax)
open import Cayley.Comparison.Cube.Readings.Step03 using (module GI ; module R1)
import Cayley.Comparison.Cube.Readings.Step16 as TS0
import Cayley.Comparison.Cube.Readings.Step18 as TS2
import Cayley.Comparison.Cube.CoherenceState.Step03 as TT0

module FY (X : Thᵉ ₑ1 (suc ₑ3) → Set) (c : Chain ₑ3 X)
          (Hv : (v : Thᵉ ₑ1 (suc ₑ3)) → X v → X v → Set)
          (mv : (v : Thᵉ ₑ1 (suc ₑ3)) (a b c : X v) → Hv v b c → Hv v a b → Hv v a c)
          (lc : LChain ₑ3 X Hv c) (lm : LMu ₑ3 X Hv mv c lc)
          (cmp : Mv.CmpTy X (g ₑ3 X c)) (lcmp : GCY0.LcTy ₑ3 X c Hv mv lc lm cmp) where

  open Syntax using (Con ; Ty)
  open GI X c Hv mv lc lm cmp lcmp using (S ; Sm ; Tl ; Tlm ; Hi₀ ; O ; H ; L₄)

  module G = TT0.G (CF.ι₁ X c cmp) (CF.ι₂ X c cmp) (Hv (CH.u₁ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (Hv (CH.u₂ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (Hv (CH.u₃ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₁ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₂ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₃ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (CH.S₁' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₁' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.S₂' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₂' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.S₁₃' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₁₃' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Tl' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Tlm' X c cmp Hv mv S Sm Tl Tlm Hi₀)

  Cxf : Con → FL2.Cx (CF.ι₁ X c cmp) (CF.ι₂ X c cmp) (Hv (CH.u₁ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (Hv (CH.u₂ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (Hv (CH.u₃ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₁ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₂ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₃ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (CH.S₁' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₁' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.S₂' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₂' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.S₁₃' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₁₃' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Tl' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Tlm' X c cmp Hv mv S Sm Tl Tlm Hi₀)
  Cxf Γ = R1.CxOf (CF.ι₁ X c cmp) (CF.ι₂ X c cmp) (Hv (CH.u₁ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (Hv (CH.u₂ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (Hv (CH.u₃ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₁ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₂ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₃ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (CH.S₁' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₁' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.S₂' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₂' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.S₁₃' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₁₃' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Tl' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Tlm' X c cmp Hv mv S Sm Tl Tlm Hi₀) (C6T.flC₂ (CF.ι₁ X c cmp) (CF.ι₂ X c cmp) (Hv (CH.u₁ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (Hv (CH.u₂ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (Hv (CH.u₃ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₁ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₂ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₃ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (CH.S₁' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₁' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.S₂' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₂' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.S₁₃' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₁₃' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Tl' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Tlm' X c cmp Hv mv S Sm Tl Tlm Hi₀) Γ)

  Tyf : {Γ : Con} (A : Ty Γ) → FL2.TyS (CF.ι₁ X c cmp) (CF.ι₂ X c cmp) (Hv (CH.u₁ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (Hv (CH.u₂ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (Hv (CH.u₃ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₁ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₂ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₃ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (CH.S₁' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₁' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.S₂' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₂' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.S₁₃' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₁₃' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Tl' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Tlm' X c cmp Hv mv S Sm Tl Tlm Hi₀) (Cxf Γ)
  Tyf A = TS0.G.TyOf (CF.ι₁ X c cmp) (CF.ι₂ X c cmp) (Hv (CH.u₁ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (Hv (CH.u₂ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (Hv (CH.u₃ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₁ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₂ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₃ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (CH.S₁' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₁' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.S₂' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₂' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.S₁₃' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₁₃' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Tl' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Tlm' X c cmp Hv mv S Sm Tl Tlm Hi₀) (C6T.flT₂ (CF.ι₁ X c cmp) (CF.ι₂ X c cmp) (Hv (CH.u₁ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (Hv (CH.u₂ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (Hv (CH.u₃ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₁ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₂ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₃ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (CH.S₁' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₁' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.S₂' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₂' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.S₁₃' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₁₃' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Tl' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Tlm' X c cmp Hv mv S Sm Tl Tlm Hi₀) A)

  module AtN (mc₄ : DSec N4 (CompM.G O H) (CompM.Hac O H)) (JNᴹ : IntM.JNTy O H)
             (nose : mc₃ˢ (C023.O₄ X c cmp Hv mv S Sm Tl Tlm Hi₀) (C023.K4.H₄ X c cmp Hv mv S Sm Tl Tlm Hi₀ L₄) mc₄ ≡ᵉ C3S.mc₂ X (g ₑ3 X c) (gc ₑ3 X c) Hv mv S Sm cmp Tl Tlm Hi₀) where

    canLowᶠ : (Γ : Con) → CS N4 (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ Γ) (s023 ⊙ᵉ σ₂) → G.BC (Cxf Γ)
    canLowᶠ Γ x = G.canLow (C6T.flC₂ (CF.ι₁ X c cmp) (CF.ι₂ X c cmp) (Hv (CH.u₁ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (Hv (CH.u₂ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (Hv (CH.u₃ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₁ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₂ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₃ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (CH.S₁' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₁' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.S₂' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₂' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.S₁₃' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₁₃' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Tl' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Tlm' X c cmp Hv mv S Sm Tl Tlm Hi₀) Γ) ((TS2.FY.AtN.rdW X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose) Γ x)

    canYᶠ : (Γ : Con) (x : CS N4 (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ Γ) (s023 ⊙ᵉ σ₂)) → G.YC (Cxf Γ) (canLowᶠ Γ x)
    canYᶠ Γ x = G.canY (C6T.flC₂ (CF.ι₁ X c cmp) (CF.ι₂ X c cmp) (Hv (CH.u₁ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (Hv (CH.u₂ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (Hv (CH.u₃ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₁ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₂ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₃ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (CH.S₁' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₁' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.S₂' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₂' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.S₁₃' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₁₃' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Tl' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Tlm' X c cmp Hv mv S Sm Tl Tlm Hi₀) Γ) ((TS2.FY.AtN.rdW X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose) Γ x)

    datumᶠ : (Γ : Con) (A : Ty Γ) (x : CS N4 (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ Γ) (s023 ⊙ᵉ σ₂)) (l : (TS2.FY.AtN.LowT X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose) Γ A x)
             {w₁ : G.BC (Cxf Γ)} {y₁ : G.YC (Cxf Γ) w₁} {v₁ : G.BA (Tyf A) w₁}
             (ω : canLowᶠ Γ x ≡ w₁) → G.Coh (Cxf Γ) ω (canYᶠ Γ x) y₁
           → tr (G.BA (Tyf A)) ω (G.cellB {A = Tyf A} ((TS2.FY.AtN.bdyL X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose) Γ A x l)) ≡ v₁
           → (TS2.FY.AtN.bdyL X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose) Γ A x l ≡ G.bdy {A = Tyf A} w₁ y₁ v₁
    datumᶠ Γ A x l ω coh κ′ = G.datum {A = Tyf A} ω coh κ′

    -- the same with the canonical side at a closure x₀ outer-equal to the
    -- reading's (so that an instance states κ at the state's closure and
    -- never compares two readings of different closures)
    cellAt : (Γ : Con) (A : Ty Γ) {x₀ x : CS N4 (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ Γ) (s023 ⊙ᵉ σ₂)}
             → x₀ ≡ x → G.BA (Tyf A) (canLowᶠ Γ x) → G.BA (Tyf A) (canLowᶠ Γ x₀)
    cellAt Γ A refl v = v

    -- the instance's statements, by name (so that the instance meets
    -- datumP with these heads)
    Cohᶠ : (Γ : Con) (x₀ : CS N4 (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ Γ) (s023 ⊙ᵉ σ₂)) {w₁ : G.BC (Cxf Γ)} → canLowᶠ Γ x₀ ≡ w₁ → G.YC (Cxf Γ) w₁ → Set
    Cohᶠ Γ x₀ ω y₁ = G.Coh (Cxf Γ) ω (canYᶠ Γ x₀) y₁

    KT′ᶠ : (Γ : Con) (A : Ty Γ) (x₀ x : CS N4 (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ Γ) (s023 ⊙ᵉ σ₂)) (P : x₀ ≡ x) (l : (TS2.FY.AtN.LowT X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose) Γ A x)
           {w₁ : G.BC (Cxf Γ)} → canLowᶠ Γ x₀ ≡ w₁ → G.BA (Tyf A) w₁ → Set
    KT′ᶠ Γ A x₀ x P l ω v₁ = tr (G.BA (Tyf A)) ω (cellAt Γ A P (G.cellB {A = Tyf A} ((TS2.FY.AtN.bdyL X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose) Γ A x l))) ≡ v₁

    datumP : (Γ : Con) (A : Ty Γ) (x₀ x : CS N4 (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ Γ) (s023 ⊙ᵉ σ₂))
             (P : x₀ ≡ x) (l : (TS2.FY.AtN.LowT X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose) Γ A x)
             (w₁ : G.BC (Cxf Γ)) (y₁ : G.YC (Cxf Γ) w₁) (v₁ : G.BA (Tyf A) w₁)
             (ω : canLowᶠ Γ x₀ ≡ w₁) → Cohᶠ Γ x₀ ω y₁ → KT′ᶠ Γ A x₀ x P l ω v₁
           → (TS2.FY.AtN.bdyL X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose) Γ A x l ≡ G.bdy {A = Tyf A} w₁ y₁ v₁
    datumP Γ A x₀ .x₀ refl l w₁ y₁ v₁ ω coh κ′ = datumᶠ Γ A x₀ l ω coh κ′
