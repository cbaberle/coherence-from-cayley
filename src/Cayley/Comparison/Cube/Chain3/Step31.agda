{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- One level of the readings of the edges {0,1}, {0,3}, and {1,3}, over
-- abstract data: they project to the readings below, and their new parts are
-- the edges' labels.
--
--   MC, MT     the face model's K = 3 contexts and types at Γ, A; Cg, Cxg
--              FL₂'s contexts at Γ (named: the chain modules use these
--              names, so that nothing is compared by unfolding at Γ ▷ A);
--   pvυ0, pvυ1, pvυe   (υ = 01, 02, 12) the first components of HG's
--              vertex and edge values one level up are the values at the
--              level below (Horns.Step03's pv0, pv1, pve);
--   lbυ0, lbυ1, lbυE   the labels (ContextWedges.Step01's labV0, labV1,
--              labE) of a K = 3 edge closure z at Γ ▷ A against HG's new
--              components at any closure u equal to z's level-2 part
--              (Horns.Step01's, Horns.Step06's ψA…).
------------------------------------------------------------------------

module Cayley.Comparison.Cube.Chain3.Step31 where

open import Cayley.Foundations.Prelude hiding (id ; _∘_)
open import Cayley.Comparison.DependentSide.Tower using (_≡ᶠ_)
open import Cayley.Comparison.Model.OuterSigma using (sndᵉ)
open import Cayley.Comparison.Model.Nerve.Base using (module NvIx)
open NvIx using (e01 ; e02 ; e12)
open import Cayley.Comparison.Model.Nerve.Chains using (g ; gc)
open import Cayley.Comparison.Model.Nerve.Coercions using (TlmTy)
open import Cayley.Comparison.Model.Letters.Base using (ₑ2)
open import Cayley.Comparison.Model.Contexts using (CS ; module LvlR)
open import Cayley.Comparison.Model.Reindexing using (CoeOf ; c-∘)
open import Cayley.Comparison.Model.Interpretation.Composition using (module CompM)
open import Cayley.Comparison.Model.Interpretation.Base using (module IntM)
open import Cayley.Comparison.Model.Letters.Composition.Main using (module C3S)
open import Cayley.Comparison.Model.Letters.TriangleComposition.Step01 using (JNok)
open import Cayley.Comparison.Model.Letters.TriangleComposition.Main using (module C6T)
open import Cayley.Comparison.Model.Triangle.Generic using (_≅ᶠ_)
open import Cayley.Comparison.Model.FaceRestriction.Step03 using (N3)
open import Cayley.Comparison.Model.Triangle.Model using (module Md)
open import Cayley.Comparison.Model.Triangle.Statement using (module FL2)
open import Cayley.Comparison.Naturality.Triangles.Generic using (Tri)
open import Cayley.Correctness.Syntax.Base using (module Syntax)
open import Cayley.Comparison.Cube.Readings.Step03 using (module R1)
import Cayley.Comparison.Cube.Links.Step03 as LR0
import Cayley.Comparison.Cube.ContextWedges.Step01 as E0
import Cayley.Comparison.Cube.Horns.Step01 as G0g
import Cayley.Comparison.Cube.Horns.Step06 as GF0
open Syntax using (Con ; Ty ; _▷_)

module Lb {Ob₁ Ob₂ Ob₃ : Set} (ι₁ : Ob₁ → Ob₂) (ι₂ : Ob₂ → Ob₃)
          (H₁ : Ob₁ → Ob₁ → Set) (H₂ : Ob₂ → Ob₂ → Set) (H₃ : Ob₃ → Ob₃ → Set)
          (μ₁ : (a b c : Ob₁) → H₁ b c → H₁ a b → H₁ a c) (μ₂ : (a b c : Ob₂) → H₂ b c → H₂ a b → H₂ a c)
          (μ₃ : (a b c : Ob₃) → H₃ b c → H₃ a b → H₃ a c)
          (S₁ : (a b : Ob₁) → H₁ a b → H₂ (ι₁ a) (ι₁ b) → Set)
          (Sm₁ : (a b c : Ob₁) {g' : H₁ b c} {g : H₂ (ι₁ b) (ι₁ c)} {f' : H₁ a b} {f : H₂ (ι₁ a) (ι₁ b)}
               → S₁ b c g' g → S₁ a b f' f → S₁ a c (μ₁ a b c g' f') (μ₂ (ι₁ a) (ι₁ b) (ι₁ c) g f))
          (S₂ : (a b : Ob₂) → H₂ a b → H₃ (ι₂ a) (ι₂ b) → Set)
          (Sm₂ : (a b c : Ob₂) {g' : H₂ b c} {g : H₃ (ι₂ b) (ι₂ c)} {f' : H₂ a b} {f : H₃ (ι₂ a) (ι₂ b)}
               → S₂ b c g' g → S₂ a b f' f → S₂ a c (μ₂ a b c g' f') (μ₃ (ι₂ a) (ι₂ b) (ι₂ c) g f))
          (S₁₃ : (a b : Ob₁) → H₁ a b → H₃ (ι₂ (ι₁ a)) (ι₂ (ι₁ b)) → Set)
          (Sm₁₃ : (a b c : Ob₁) {g' : H₁ b c} {g : H₃ (ι₂ (ι₁ b)) (ι₂ (ι₁ c))} {f' : H₁ a b} {f : H₃ (ι₂ (ι₁ a)) (ι₂ (ι₁ b))}
                → S₁₃ b c g' g → S₁₃ a b f' f → S₁₃ a c (μ₁ a b c g' f') (μ₃ (ι₂ (ι₁ a)) (ι₂ (ι₁ b)) (ι₂ (ι₁ c)) g f))
          (Tl : (a b : Ob₁) → Tri (S₁ a b) (S₂ (ι₁ a) (ι₁ b)) (S₁₃ a b))
          (Tlm : TlmTy ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl) where

  open LR0.L ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm using (BsTy ; ψB01 ; ψB02 ; ψB12 ; module HG) public
  module FRa = G0g.FLR ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm
  module FRb = GF0.FLR ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm
  module F2 = FL2 ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm

  MC : (Γ : Con) → _
  MC Γ = (IntM.Interp.⟦_⟧C {N3} {ₑ2} (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.H₃w ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (CompM.FromSection.comp (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.H₃w ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (C3S.mc₂ (Md.X ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (g ₑ2 (Md.X ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.ch ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm)) (gc ₑ2 (Md.X ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.ch ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm)) (Md.Hv ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.mv ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.Se ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.Sme ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.cmp ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.Tle ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.Tlme ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (λ _ _ _ _ _ _ → ⊤))) (CompM.FromSection.compC (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.H₃w ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (C3S.mc₂ (Md.X ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (g ₑ2 (Md.X ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.ch ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm)) (gc ₑ2 (Md.X ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.ch ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm)) (Md.Hv ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.mv ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.Se ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.Sme ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.cmp ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.Tle ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.Tlme ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (λ _ _ _ _ _ _ → ⊤))) (CompM.FromSection.compN (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.H₃w ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (C3S.mc₂ (Md.X ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (g ₑ2 (Md.X ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.ch ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm)) (gc ₑ2 (Md.X ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.ch ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm)) (Md.Hv ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.mv ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.Se ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.Sme ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.cmp ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.Tle ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.Tlme ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (λ _ _ _ _ _ _ → ⊤))) (JNok (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.H₃w ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm)) Γ)
  MT : {Γ : Con} (A : Ty Γ) → _
  MT {Γ} A = IntM.Interp.⟦_⟧T {N3} {ₑ2} (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.H₃w ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (CompM.FromSection.comp (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.H₃w ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (C3S.mc₂ (Md.X ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (g ₑ2 (Md.X ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.ch ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm)) (gc ₑ2 (Md.X ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.ch ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm)) (Md.Hv ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.mv ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.Se ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.Sme ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.cmp ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.Tle ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.Tlme ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (λ _ _ _ _ _ _ → ⊤))) (CompM.FromSection.compC (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.H₃w ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (C3S.mc₂ (Md.X ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (g ₑ2 (Md.X ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.ch ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm)) (gc ₑ2 (Md.X ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.ch ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm)) (Md.Hv ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.mv ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.Se ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.Sme ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.cmp ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.Tle ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.Tlme ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (λ _ _ _ _ _ _ → ⊤))) (CompM.FromSection.compN (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.H₃w ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (C3S.mc₂ (Md.X ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (g ₑ2 (Md.X ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.ch ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm)) (gc ₑ2 (Md.X ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.ch ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm)) (Md.Hv ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.mv ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.Se ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.Sme ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.cmp ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.Tle ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.Tlme ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (λ _ _ _ _ _ _ → ⊤))) (JNok (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.H₃w ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm)) {Γ} A
  Cg : (Γ : Con) → _
  Cg Γ = C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ
  Cxg : (Γ : Con) → _
  Cxg Γ = R1.CxOf ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm (Cg Γ)
  TA : {Γ : Con} (A : Ty Γ) → _
  TA A = C6T.flT₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm A

  module _ (Γ : Con) (A : Ty Γ) (u : BsTy (Γ ▷ A) e01) where
    pv010 : fst (HG.a0 {Cxg (Γ ▷ A)} (Cg (Γ ▷ A)) (ψB01 (Γ ▷ A) u)) ≡ᶠ HG.a0 {Cxg Γ} (Cg Γ) (ψB01 Γ (fst u))
    pv010 = G0g.fstΣC (F2.E01.c0₁ (F2.c01 (Cg Γ))) (F2.E01.t0₁ (F2.t01 (TA A))) (F2.E01.lb₁ (F2.π01 (Cxg (Γ ▷ A))) (fst (ψB01 (Γ ▷ A) u)))
    pv011 : fst (HG.a1 {Cxg (Γ ▷ A)} (Cg (Γ ▷ A)) (ψB01 (Γ ▷ A) u)) ≡ᶠ HG.a1 {Cxg Γ} (Cg Γ) (ψB01 Γ (fst u))
    pv011 = G0g.fstΣC (F2.E01.c0₂ (F2.c01 (Cg Γ))) (F2.E01.t0₂ (F2.t01 (TA A))) (F2.E01.lb₂ (F2.π01 (Cxg (Γ ▷ A))) (fst (ψB01 (Γ ▷ A) u)))
    pv01e : fst (HG.eA {Cxg (Γ ▷ A)} (Cg (Γ ▷ A)) (ψB01 (Γ ▷ A) u)) ≅ᶠ HG.eA {Cxg Γ} (Cg Γ) (ψB01 Γ (fst u))
    pv01e = G0g.fstΣC≅ _ _ (snd (ψB01 (Γ ▷ A) u)) (HG.PA {Cxg Γ} (Cg Γ) (ψB01 Γ (fst u)))

  module _ (Γ : Con) (A : Ty Γ) (u : BsTy (Γ ▷ A) e02) where
    pv020 : fst (HG.b0 {Cxg (Γ ▷ A)} (Cg (Γ ▷ A)) (ψB02 (Γ ▷ A) u)) ≡ᶠ HG.b0 {Cxg Γ} (Cg Γ) (ψB02 Γ (fst u))
    pv020 = G0g.fstΣC (F2.E01.c0₁ (F2.c01 (Cg Γ))) (F2.E01.t0₁ (F2.t01 (TA A))) (F2.E02.lb₁ (F2.π02 (Cxg (Γ ▷ A))) (fst (ψB02 (Γ ▷ A) u)))
    pv021 : fst (HG.b1 {Cxg (Γ ▷ A)} (Cg (Γ ▷ A)) (ψB02 (Γ ▷ A) u)) ≡ᶠ HG.b1 {Cxg Γ} (Cg Γ) (ψB02 Γ (fst u))
    pv021 = G0g.fstΣC (F2.E12.c0₂ (F2.c12 (Cg Γ))) (F2.E12.t0₂ (F2.t12 (TA A))) (F2.E02.lb₂ (F2.π02 (Cxg (Γ ▷ A))) (fst (ψB02 (Γ ▷ A) u)))
    pv02e : fst (HG.eB {Cxg (Γ ▷ A)} (Cg (Γ ▷ A)) (ψB02 (Γ ▷ A) u)) ≅ᶠ HG.eB {Cxg Γ} (Cg Γ) (ψB02 Γ (fst u))
    pv02e = G0g.fstΣC≅ _ _ (snd (ψB02 (Γ ▷ A) u)) (HG.PB {Cxg Γ} (Cg Γ) (ψB02 Γ (fst u)))

  module _ (Γ : Con) (A : Ty Γ) (u : BsTy (Γ ▷ A) e12) where
    pv120 : fst (HG.c0 {Cxg (Γ ▷ A)} (Cg (Γ ▷ A)) (ψB12 (Γ ▷ A) u)) ≡ᶠ HG.c0 {Cxg Γ} (Cg Γ) (ψB12 Γ (fst u))
    pv120 = G0g.fstΣC (F2.E01.c0₂ (F2.c01 (Cg Γ))) (F2.E01.t0₂ (F2.t01 (TA A))) (F2.E12.lb₁ (F2.π12 (Cxg (Γ ▷ A))) (fst (ψB12 (Γ ▷ A) u)))
    pv121 : fst (HG.c1 {Cxg (Γ ▷ A)} (Cg (Γ ▷ A)) (ψB12 (Γ ▷ A) u)) ≡ᶠ HG.c1 {Cxg Γ} (Cg Γ) (ψB12 Γ (fst u))
    pv121 = G0g.fstΣC (F2.E12.c0₂ (F2.c12 (Cg Γ))) (F2.E12.t0₂ (F2.t12 (TA A))) (F2.E12.lb₂ (F2.π12 (Cxg (Γ ▷ A))) (fst (ψB12 (Γ ▷ A) u)))
    pv12e : fst (HG.eC {Cxg (Γ ▷ A)} (Cg (Γ ▷ A)) (ψB12 (Γ ▷ A) u)) ≅ᶠ HG.eC {Cxg Γ} (Cg Γ) (ψB12 Γ (fst u))
    pv12e = G0g.fstΣC≅ _ _ (snd (ψB12 (Γ ▷ A) u)) (HG.PC {Cxg Γ} (Cg Γ) (ψB12 Γ (fst u)))

  module _ (Γ : Con) (A : Ty Γ) (z : CS N3 (MC (Γ ▷ A)) e01) (u : BsTy (Γ ▷ A) e01) (p : u ≡ᶠ LvlR.dec (sndᵉ (MC (Γ ▷ A))) e01 z) where
    lb010 : CoeOf (E0.labV0 (MC Γ) (MT A) e01 (fst z) (snd z)) (snd (HG.a0 {Cxg (Γ ▷ A)} (Cg (Γ ▷ A)) (ψB01 (Γ ▷ A) u)))
    lb010 = c-∘ (G0g.coeAp (λ V → fst (snd (fst (snd V)))) p) (FRa.ψAv0 Γ A u)
    lb011 : CoeOf (E0.labV1 (MC Γ) (MT A) e01 (fst z) (snd z)) (snd (HG.a1 {Cxg (Γ ▷ A)} (Cg (Γ ▷ A)) (ψB01 (Γ ▷ A) u)))
    lb011 = c-∘ (G0g.coeAp (λ V → fst (snd (snd (fst (snd V))))) p) (FRa.ψAv1 Γ A u)
    lb01E : CoeOf (E0.labE (MC Γ) (MT A) e01 (fst z) (snd z)) (snd (HG.eA {Cxg (Γ ▷ A)} (Cg (Γ ▷ A)) (ψB01 (Γ ▷ A) u)))
    lb01E = c-∘ (G0g.coeAp (λ V → fst (fst (snd (snd V)))) p) (FRa.ψAe Γ A u)

  module _ (Γ : Con) (A : Ty Γ) (z : CS N3 (MC (Γ ▷ A)) e02) (u : BsTy (Γ ▷ A) e02) (p : u ≡ᶠ LvlR.dec (sndᵉ (MC (Γ ▷ A))) e02 z) where
    lb020 : CoeOf (E0.labV0 (MC Γ) (MT A) e02 (fst z) (snd z)) (snd (HG.b0 {Cxg (Γ ▷ A)} (Cg (Γ ▷ A)) (ψB02 (Γ ▷ A) u)))
    lb020 = c-∘ (G0g.coeAp (λ V → fst (snd (fst (snd V)))) p) (FRb.ψA02v0 Γ A u)
    lb021 : CoeOf (E0.labV1 (MC Γ) (MT A) e02 (fst z) (snd z)) (snd (HG.b1 {Cxg (Γ ▷ A)} (Cg (Γ ▷ A)) (ψB02 (Γ ▷ A) u)))
    lb021 = c-∘ (G0g.coeAp (λ V → fst (snd (snd (fst (snd V))))) p) (FRb.ψA02v1 Γ A u)
    lb02E : CoeOf (E0.labE (MC Γ) (MT A) e02 (fst z) (snd z)) (snd (HG.eB {Cxg (Γ ▷ A)} (Cg (Γ ▷ A)) (ψB02 (Γ ▷ A) u)))
    lb02E = c-∘ (G0g.coeAp (λ V → fst (fst (snd (snd V)))) p) (FRb.ψA02e Γ A u)

  module _ (Γ : Con) (A : Ty Γ) (z : CS N3 (MC (Γ ▷ A)) e12) (u : BsTy (Γ ▷ A) e12) (p : u ≡ᶠ LvlR.dec (sndᵉ (MC (Γ ▷ A))) e12 z) where
    lb120 : CoeOf (E0.labV0 (MC Γ) (MT A) e12 (fst z) (snd z)) (snd (HG.c0 {Cxg (Γ ▷ A)} (Cg (Γ ▷ A)) (ψB12 (Γ ▷ A) u)))
    lb120 = c-∘ (G0g.coeAp (λ V → fst (snd (fst (snd V)))) p) (FRb.ψA12v0 Γ A u)
    lb121 : CoeOf (E0.labV1 (MC Γ) (MT A) e12 (fst z) (snd z)) (snd (HG.c1 {Cxg (Γ ▷ A)} (Cg (Γ ▷ A)) (ψB12 (Γ ▷ A) u)))
    lb121 = c-∘ (G0g.coeAp (λ V → fst (snd (snd (fst (snd V))))) p) (FRb.ψA12v1 Γ A u)
    lb12E : CoeOf (E0.labE (MC Γ) (MT A) e12 (fst z) (snd z)) (snd (HG.eC {Cxg (Γ ▷ A)} (Cg (Γ ▷ A)) (ψB12 (Γ ▷ A) u)))
    lb12E = c-∘ (G0g.coeAp (λ V → fst (fst (snd (snd V)))) p) (FRb.ψA12e Γ A u)
