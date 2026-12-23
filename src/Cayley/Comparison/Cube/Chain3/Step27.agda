{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- Reading the vertices, edges, and triangle off a face of the simplicial
-- model commutes with projecting to the level below, here at the face
-- {0,1,3}.
--
--   RdS           (over FL₂'s sixteen) RdΣ Γ, the self-read data of a
--                 context closure (vertices, edges, triangle), and
--                 selfΣ C sc := Readings.Step02.Rd.Self's g₁ … gᵀ.  selfΣ is
--                 OPAQUE: its components are FL₂'s coercions, whose head
--                 normal forms at Γ ▷ A unfold FL₂'s ▷ clause, so two
--                 spellings of one self-read Σ must meet at the name;
--   SF.prj, prjΣ  the self-read data at Γ ▷ A (in CoherenceState.Step03's
--                 order; as one Σ), projected to Γ;
--   SF.selfΣ-fib  FL₂'s self-reading is fibred:
--                 CoherenceState.Step10.G.canExt at the closure's own
--                 level-2 part, projected (outer K through canExt; the
--                 self-reading at Γ ▷ A does not compute to pairs), at a
--                 context Γ′ outer-equal to Γ ▷ A;
--   F013          at a graph chain's face {0,1,3}
--                 (ContextWedges.Step15.GI013):
--     Tyf         FL₂'s type;
--     AtN.rdMfib  the reading direction rdM is fibred on the nose
--                 (opaque unfolding of locN);
--     AtN.selfFibᴴ  the self-reading of any closure outer-equal to rdM
--                 Γ″ Z, projected, is the self-reading of rdM at the
--                 projection, with the extended context Γ″ kept abstract
--                 (as in CoherenceState.Step11: an outer path to Γ ▷ A), so
--                 that an instance meets its own spelling on the nose.
------------------------------------------------------------------------

module Cayley.Comparison.Cube.Chain3.Step27 where

open import Cayley.Foundations.Prelude hiding (id ; _∘_)
open import Cayley.Comparison.DependentSide.Tower using (Thᵉ ; suc ; _⊙ᵉ_ ; _≡ᵉ_)
open import Cayley.Comparison.Model.OuterSigma using (sndᵉ)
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
open import Cayley.Comparison.Model.FaceRestriction.Faces.Table013 using (s013 ; module CF ; module CH)
open import Cayley.Comparison.Model.FaceRestriction.Step62 using () renaming (mc₃ to mc₃ˢ)
open import Cayley.Comparison.Model.FaceRestriction.Faces.Kit013 using (module C013)
open import Cayley.Comparison.Model.Triangle.Model using (σ₂)
open import Cayley.Comparison.Model.Triangle.Statement using (module FL2)
open import Cayley.Correctness.Syntax.Base using (module Syntax)
open import Cayley.Comparison.Cube.Readings.Step03 using (module GI)
open import Cayley.Comparison.DependentSide.Tower using (_≡ᶠ_ ; reflᶠ ; reflᵉ ; trᶠ ; apᶠ)
open import Cayley.Comparison.Model.Contexts using (module LvlR)
open import Cayley.Comparison.Model.OuterTransport using (trᵉ)
open import Cayley.Comparison.Model.Nerve.Coercions using (TlmTy)
open import Cayley.Comparison.Naturality.Triangles.Generic using (Tri)
import Cayley.Comparison.Cube.Readings.Step16 as TS0
import Cayley.Comparison.Cube.CoherenceState.Step03 as TT0
import Cayley.Comparison.Cube.CoherenceState.Step10 as W0
open import Cayley.Comparison.Cube.Readings.Step02 using (module Rd)
import Cayley.Comparison.Cube.ContextWedges.Step15 as M2

------------------------------------------------------------------------
-- FL₂'s self-reading of a context closure as one Σ (generic).

module RdS {Ob₁ Ob₂ Ob₃ : Set} (ι₁ : Ob₁ → Ob₂) (ι₂ : Ob₂ → Ob₃)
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

  open FL2 ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm using (Cx ; FLC ; cM ; c₁ ; c₂ ; c₃ ; c₁₂ ; c₂₃ ; c₁₃ ; cT)
  open Rd ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm using (module Self)

  RdΣ : Cx → Set
  RdΣ Γ = Σ (c₁ Γ) λ γ₁ → Σ (c₂ Γ) λ γ₂ → Σ (c₃ Γ) λ γ₃ → Σ (c₁₂ Γ γ₁ γ₂) λ γ₁₂ →
          Σ (c₂₃ Γ γ₂ γ₃) λ γ₂₃ → Σ (c₁₃ Γ γ₁ γ₃) λ γ₁₃ → cT Γ γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃

  -- opaque: its components are FL₂'s coercions, whose head normal forms
  -- at Γ ▷ A unfold FL₂'s ▷ clause; projections of two spellings of one
  -- self-read Σ then meet at the opaque name
  opaque
    selfΣ : {Γ : Cx} (C : FLC Γ) (sc : CS ₑ3 (cM Γ) σ₂) → RdΣ Γ
    selfΣ {Γ} C sc = Self.g₁ {Γ} C sc , Self.g₂ {Γ} C sc , Self.g₃ {Γ} C sc , Self.g₁₂ {Γ} C sc ,
                     Self.g₂₃ {Γ} C sc , Self.g₁₃ {Γ} C sc , Self.gᵀ {Γ} C sc

------------------------------------------------------------------------
-- Generic: FL₂'s self-reading is fibred over context extension.

module SF {Ob₁ Ob₂ Ob₃ : Set} (ι₁ : Ob₁ → Ob₂) (ι₂ : Ob₂ → Ob₃)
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

  open FL2 ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm
  open TT0.G ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm using (BC ; YC)
  open RdS ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm using (RdΣ ; selfΣ)

  -- the self-read data one context extension down, from
  -- CoherenceState.Step03's order
  prj : {Γ : Cx} (A : TyS Γ) → Σ (BC (Γ ▷ˢ A)) (YC (Γ ▷ˢ A)) → RdΣ Γ
  prj A wy = fst (fst (snd (snd (snd (fst wy))))) , fst (fst (fst wy)) , fst (fst (snd (fst wy))) ,
             fst (fst (snd (snd (snd (snd (fst wy)))))) , fst (fst (snd (snd (fst wy)))) ,
             fst (snd (snd (snd (snd (snd (fst wy)))))) , fst (snd wy)

  -- the same on the self-read Σ itself
  prjΣ : {Γ : Cx} (A : TyS Γ) → RdΣ (Γ ▷ˢ A) → RdΣ Γ
  prjΣ A r = fst (fst r) , fst (fst (snd r)) , fst (fst (snd (snd r))) , fst (fst (snd (snd (snd r)))) ,
             fst (fst (snd (snd (snd (snd r))))) , fst (fst (snd (snd (snd (snd (snd r)))))) ,
             fst (snd (snd (snd (snd (snd (snd r))))))

  -- at a closure S′ of a context Γ′ outer-equal to Γ ▷ A, outer-equal to
  -- a closure S₀ whose context part is outer-equal to sc
  opaque
    unfolding selfΣ

    selfΣ-fib : {Γ : Cx} {A : TyS Γ} (C : FLC Γ) (T : FLT A) {Γ' : Cx} (C' : FLC Γ') (e : Γ' W0.≡¹ (Γ ▷ˢ A))
                (S' : CS ₑ3 (cM Γ') σ₂) (S₀ : CS ₑ3 (cM (Γ ▷ˢ A)) σ₂) (eS : W0.tr¹ (λ G → CS ₑ3 (cM G) σ₂) e S' ≡ᶠ S₀)
                {sc : CS ₑ3 (cM Γ) σ₂} (ef : fst S₀ ≡ᶠ sc)
              → prjΣ A (W0.tr¹ RdΣ e (selfΣ C' S')) ≡ selfΣ C sc
    selfΣ-fib {Γ} {A} C T C' W0.refl¹ S' .S' reflᶠ reflᶠ =
      ap (prj A) (W0.≡ᶠ→≡ (W0.G.canExt ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm C T C' S' (LvlR.dec (sndᵉ (cM Γ)) σ₂ (fst S') , fst (snd S')) reflᶠ reflᶠ))

------------------------------------------------------------------------
-- At a graph chain's face {0,1,3}.

module F013 (X : Thᵉ ₑ1 (suc ₑ3) → Set) (c : Chain ₑ3 X)
           (Hv : (v : Thᵉ ₑ1 (suc ₑ3)) → X v → X v → Set)
           (mv : (v : Thᵉ ₑ1 (suc ₑ3)) (a b c : X v) → Hv v b c → Hv v a b → Hv v a c)
           (lc : LChain ₑ3 X Hv c) (lm : LMu ₑ3 X Hv mv c lc)
           (cmp : Mv.CmpTy X (g ₑ3 X c)) (lcmp : GCY0.LcTy ₑ3 X c Hv mv lc lm cmp) where

  open Syntax using (Con ; Ty ; _▷_)
  open GI X c Hv mv lc lm cmp lcmp using (S ; Sm ; Tl ; Tlm ; Hi₀ ; O ; H ; L₄)

  -- FL₂'s type at the face
  Tyf : {Γ : Con} (A : Ty Γ) → FL2.TyS (CF.ι₁ X c cmp) (CF.ι₂ X c cmp) (Hv (CH.u₁ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (Hv (CH.u₂ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (Hv (CH.u₃ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₁ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₂ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₃ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (CH.S₁' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₁' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.S₂' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₂' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.S₁₃' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₁₃' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Tl' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Tlm' X c cmp Hv mv S Sm Tl Tlm Hi₀) (M2.GI013.CxF X c Hv mv lc lm cmp lcmp Γ)
  Tyf A = (TS0.G.TyOf (CF.ι₁ X c cmp) (CF.ι₂ X c cmp) (Hv (CH.u₁ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (Hv (CH.u₂ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (Hv (CH.u₃ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₁ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₂ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₃ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (CH.S₁' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₁' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.S₂' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₂' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.S₁₃' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₁₃' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Tl' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Tlm' X c cmp Hv mv S Sm Tl Tlm Hi₀) (C6T.flT₂ (CF.ι₁ X c cmp) (CF.ι₂ X c cmp) (Hv (CH.u₁ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (Hv (CH.u₂ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (Hv (CH.u₃ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₁ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₂ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₃ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (CH.S₁' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₁' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.S₂' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₂' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.S₁₃' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₁₃' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Tl' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Tlm' X c cmp Hv mv S Sm Tl Tlm Hi₀) A))

  module AtN (mc₄ : DSec N4 (CompM.G O H) (CompM.Hac O H)) (JNᴹ : IntM.JNTy O H)
             (nose : mc₃ˢ (C013.O₄ X c cmp Hv mv S Sm Tl Tlm Hi₀) (C013.K4.H₄ X c cmp Hv mv S Sm Tl Tlm Hi₀ L₄) mc₄ ≡ᵉ C3S.mc₂ X (g ₑ3 X c) (gc ₑ3 X c) Hv mv S Sm cmp Tl Tlm Hi₀) where

    -- the reading direction is fibred over context extension on the nose
    opaque
      unfolding M2.GI013.AtN.locN

      rdMfib : (Γ : Con) (A : Ty Γ) (Z : CS N4 (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ (Γ ▷ A)) (s013 ⊙ᵉ σ₂)) → fst (M2.GI013.AtN.rdM X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose (Γ ▷ A) Z) ≡ᶠ M2.GI013.AtN.rdM X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ (fst Z)
      rdMfib Γ A Z = reflᶠ

    -- the extended context kept abstract (CoherenceState.Step11's device)
    Zᴴ : (Γ : Con) (A : Ty Γ) (Γ'' : Con) → Γ'' ≡ᵉ (Γ ▷ A) → CS N4 (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ Γ'') (s013 ⊙ᵉ σ₂) → CS N4 (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ (Γ ▷ A)) (s013 ⊙ᵉ σ₂)
    Zᴴ Γ A Γ'' h Z = trᵉ (λ G → CS N4 (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ G) (s013 ⊙ᵉ σ₂)) h Z

    eᴴ : (Γ : Con) (A : Ty Γ) (Γ'' : Con) → Γ'' ≡ᵉ (Γ ▷ A) → (M2.GI013.CxF X c Hv mv lc lm cmp lcmp Γ'') W0.≡¹ FL2._▷ˢ_ (CF.ι₁ X c cmp) (CF.ι₂ X c cmp) (Hv (CH.u₁ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (Hv (CH.u₂ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (Hv (CH.u₃ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₁ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₂ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₃ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (CH.S₁' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₁' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.S₂' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₂' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.S₁₃' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₁₃' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Tl' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Tlm' X c cmp Hv mv S Sm Tl Tlm Hi₀) (M2.GI013.CxF X c Hv mv lc lm cmp lcmp Γ) (Tyf A)
    eᴴ Γ A Γ'' h = W0.trans¹ (W0.ap¹ (M2.GI013.CxF X c Hv mv lc lm cmp lcmp) h) W0.refl¹

    eSᴴ : (Γ : Con) (A : Ty Γ) (Γ'' : Con) (h : Γ'' ≡ᵉ (Γ ▷ A)) (Z : CS N4 (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ Γ'') (s013 ⊙ᵉ σ₂))
        → W0.tr¹ (λ G → CS ₑ3 (FL2.cM G) σ₂) (eᴴ Γ A Γ'' h) (M2.GI013.AtN.rdM X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ'' Z) ≡ᶠ M2.GI013.AtN.rdM X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose (Γ ▷ A) (Zᴴ Γ A Γ'' h Z)
    eSᴴ Γ A .(Γ ▷ A) reflᵉ Z = reflᶠ

    -- FL₂'s self-reading of the reading direction is fibred, at any
    -- closure S′ outer-equal to rdM Γ″ Z (an instance passes its own
    -- spelling of S′ and reflᶠ)
    selfFibᴴ : (Γ : Con) (A : Ty Γ) (Γ'' : Con) (h : Γ'' ≡ᵉ (Γ ▷ A)) (S' : CS ₑ3 (FL2.cM (M2.GI013.CxF X c Hv mv lc lm cmp lcmp Γ'')) σ₂)
               (Z : CS N4 (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ Γ'') (s013 ⊙ᵉ σ₂)) (eS' : S' ≡ᶠ M2.GI013.AtN.rdM X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ'' Z)
             → SF.prjΣ (CF.ι₁ X c cmp) (CF.ι₂ X c cmp) (Hv (CH.u₁ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (Hv (CH.u₂ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (Hv (CH.u₃ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₁ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₂ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₃ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (CH.S₁' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₁' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.S₂' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₂' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.S₁₃' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₁₃' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Tl' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Tlm' X c cmp Hv mv S Sm Tl Tlm Hi₀) (Tyf A) (W0.tr¹ (RdS.RdΣ (CF.ι₁ X c cmp) (CF.ι₂ X c cmp) (Hv (CH.u₁ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (Hv (CH.u₂ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (Hv (CH.u₃ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₁ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₂ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₃ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (CH.S₁' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₁' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.S₂' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₂' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.S₁₃' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₁₃' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Tl' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Tlm' X c cmp Hv mv S Sm Tl Tlm Hi₀)) (eᴴ Γ A Γ'' h) (RdS.selfΣ (CF.ι₁ X c cmp) (CF.ι₂ X c cmp) (Hv (CH.u₁ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (Hv (CH.u₂ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (Hv (CH.u₃ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₁ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₂ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₃ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (CH.S₁' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₁' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.S₂' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₂' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.S₁₃' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₁₃' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Tl' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Tlm' X c cmp Hv mv S Sm Tl Tlm Hi₀) {(M2.GI013.CxF X c Hv mv lc lm cmp lcmp Γ'')} (M2.GI013.flC X c Hv mv lc lm cmp lcmp Γ'') S'))
               ≡ RdS.selfΣ (CF.ι₁ X c cmp) (CF.ι₂ X c cmp) (Hv (CH.u₁ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (Hv (CH.u₂ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (Hv (CH.u₃ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₁ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₂ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₃ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (CH.S₁' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₁' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.S₂' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₂' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.S₁₃' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₁₃' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Tl' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Tlm' X c cmp Hv mv S Sm Tl Tlm Hi₀) {(M2.GI013.CxF X c Hv mv lc lm cmp lcmp Γ)} (M2.GI013.flC X c Hv mv lc lm cmp lcmp Γ) (M2.GI013.AtN.rdM X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ (fst (Zᴴ Γ A Γ'' h Z)))
    selfFibᴴ Γ A Γ'' h S' Z eS' =
      SF.selfΣ-fib (CF.ι₁ X c cmp) (CF.ι₂ X c cmp) (Hv (CH.u₁ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (Hv (CH.u₂ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (Hv (CH.u₃ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₁ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₂ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₃ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (CH.S₁' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₁' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.S₂' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₂' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.S₁₃' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₁₃' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Tl' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Tlm' X c cmp Hv mv S Sm Tl Tlm Hi₀) (M2.GI013.flC X c Hv mv lc lm cmp lcmp Γ) (C6T.flT₂ (CF.ι₁ X c cmp) (CF.ι₂ X c cmp) (Hv (CH.u₁ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (Hv (CH.u₂ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (Hv (CH.u₃ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₁ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₂ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (mv (CH.u₃ X c cmp Hv mv S Sm Tl Tlm Hi₀)) (CH.S₁' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₁' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.S₂' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₂' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.S₁₃' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Sm₁₃' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Tl' X c cmp Hv mv S Sm Tl Tlm Hi₀) (CH.Tlm' X c cmp Hv mv S Sm Tl Tlm Hi₀) A) (M2.GI013.flC X c Hv mv lc lm cmp lcmp Γ'') (eᴴ Γ A Γ'' h)
                   S' (M2.GI013.AtN.rdM X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose (Γ ▷ A) (Zᴴ Γ A Γ'' h Z))
                   (trᶠ (apᶠ (W0.tr¹ (λ G → CS ₑ3 (FL2.cM G) σ₂) (eᴴ Γ A Γ'' h)) eS') (eSᴴ Γ A Γ'' h Z))
                   (rdMfib Γ A (Zᴴ Γ A Γ'' h Z))
