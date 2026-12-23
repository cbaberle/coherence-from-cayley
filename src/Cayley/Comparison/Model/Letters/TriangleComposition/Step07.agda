{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- At the triangle itself, the label of a composite of terms is the composite
-- of their labels, for any composition of arrows.
--
-- This is Step04 one dimension up, in the same setting.
--
--   Pt.cl3T   for objects a, b, c and terms s, t of a context Γ, at any
--             (σ , s₀ , x) of Γ's triangle,
--               sndᵉ (comp a b c s t) σ s₀ x
--               ≅ᶠ cmp2 σ (cmS a) (cmS b) (cmS c) (mL a) (mL b) (mL c)
--                       (φ (pr b c) Hw σ s₀ (dsk s))
--                       (φ (pr a b) Hw σ s₀ (dsk t))
--                       (sndᵉ s σ s₀ x) (sndᵉ t σ s₀ x),
--             comp the composition of
--             Interpretation.Composition.CompM.FromSection at
--             Composition.Step02's section L2.mc₂ (cmp2, E).  Peel comp's
--             coeT and mcg's tx (peel1, peel2); read the section's label by
--             TriangleComposition.Step06.LN.lab2n (peel3), whose arguments
--             are spelled out; then TriangleComposition.Step03.LC2.cmp2Cong
--             with every implicit argument given: the skeleta (skA–skC: the
--             projections at the pair map's lower parts, then seq-S along
--             CompM.h₁₋₃), the vertex labels (mLcong at the pair map's lower
--             parts, then labRel), the boundaries componentwise (φ at either
--             end here, TriangleComposition.Step06's chains between), and
--             the labels (pu, pv: pmcoe≅ at the maps g₁, g).  The map
--             equations are checked once each (eC1 … eW₃).
--
-- Cost.  Each comparison that reduces the generic pair map's skeleton
-- (snd (fst (cmS g σ s₀)), φ of the coerced term's boundary) exceeds
-- 20 GB here; so does letting cmp2Cong solve its implicit arguments
-- from its arguments' types (the boundaries then come out of the label
-- types in RxStep's reduced form and are compared with the spelled
-- ones).  Every such comparison is made over variables
-- (TriangleComposition.Step06), and cmp2Cong's implicit arguments are given
-- in the spelled form.
--
-- The instance (TriangleComposition.Main) gives CompLab2 at σ₂.
------------------------------------------------------------------------

module Cayley.Comparison.Model.Letters.TriangleComposition.Step07 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (_≡ᵉ_ ; reflᵉ ; Thᵉ ; apᶠ)
open import Cayley.Comparison.Model.OuterTransport using (_∙ᶠ_)
open import Cayley.Comparison.Model.OuterSigma using (fstᵉ ; sndᵉ)
open import Cayley.Comparison.Model.Contexts
open import Cayley.Comparison.Model.Terms using (ε ; ext ; DSec ; dsk)
open import Cayley.Comparison.Model.SectionMaps using (prod ; pr ; pm)
open import Cayley.Comparison.Model.Reindexing using (cmS ; module LvlM ; rx ; φ)
open import Cayley.Comparison.Model.Conversions.Relations using (seq-S)
open import Cayley.Comparison.Model.Conversions.Base using (coeT)
open import Cayley.Comparison.Model.Substitution using (wkm)
open import Cayley.Comparison.Model.Interpretation.Base using (module IntM)
open import Cayley.Comparison.Model.Clauses using (module Model)
open import Cayley.Comparison.Model.Interpretation.Composition using (module CompM)
open import Cayley.Comparison.Model.Nerve.Base using (module NvIx)
open NvIx
open import Cayley.Comparison.Model.Nerve.Coercions using (TlmTy)
open import Cayley.Comparison.Naturality.Triangles.Generic using (Tri)
open import Cayley.Comparison.Model.Triangle.Model using (module Md)
open import Cayley.Comparison.Model.Letters.Composition.Step01 using (module C1)
open import Cayley.Comparison.Model.Letters.Composition.Step02 using (module C2)
open import Cayley.Comparison.Model.Triangle.Generic using (_≅ᶠ_ ; ≅sym ; ≅tr)
open import Cayley.Comparison.Model.Letters.TriangleComposition.Step02 using (coeT≅ ; tx≅ ; pmcoe≅₁ ; pmcoe≅₂ ; labRel)
open import Cayley.Comparison.Model.Letters.TriangleComposition.Step03
import Cayley.Comparison.Model.Letters.TriangleComposition.Step06 as GB

module C6A {Ob₁ Ob₂ Ob₃ : Set} (ι₁ : Ob₁ → Ob₂) (ι₂ : Ob₂ → Ob₃)
           (H₁ : Ob₁ → Ob₁ → Set) (H₂ : Ob₂ → Ob₂ → Set) (H₃ : Ob₃ → Ob₃ → Set)
           (m₁ : (a b c : Ob₁) → H₁ b c → H₁ a b → H₁ a c) (m₂ : (a b c : Ob₂) → H₂ b c → H₂ a b → H₂ a c)
           (m₃ : (a b c : Ob₃) → H₃ b c → H₃ a b → H₃ a c)
           (S₁ : (a b : Ob₁) → H₁ a b → H₂ (ι₁ a) (ι₁ b) → Set)
           (Sm₁ : (a b c : Ob₁) {g' : H₁ b c} {g : H₂ (ι₁ b) (ι₁ c)} {f' : H₁ a b} {f : H₂ (ι₁ a) (ι₁ b)}
                → S₁ b c g' g → S₁ a b f' f → S₁ a c (m₁ a b c g' f') (m₂ (ι₁ a) (ι₁ b) (ι₁ c) g f))
           (S₂ : (a b : Ob₂) → H₂ a b → H₃ (ι₂ a) (ι₂ b) → Set)
           (Sm₂ : (a b c : Ob₂) {g' : H₂ b c} {g : H₃ (ι₂ b) (ι₂ c)} {f' : H₂ a b} {f : H₃ (ι₂ a) (ι₂ b)}
                → S₂ b c g' g → S₂ a b f' f → S₂ a c (m₂ a b c g' f') (m₃ (ι₂ a) (ι₂ b) (ι₂ c) g f))
           (S₁₃ : (a b : Ob₁) → H₁ a b → H₃ (ι₂ (ι₁ a)) (ι₂ (ι₁ b)) → Set)
           (Sm₁₃ : (a b c : Ob₁) {g' : H₁ b c} {g : H₃ (ι₂ (ι₁ b)) (ι₂ (ι₁ c))} {f' : H₁ a b} {f : H₃ (ι₂ (ι₁ a)) (ι₂ (ι₁ b))}
                 → S₁₃ b c g' g → S₁₃ a b f' f → S₁₃ a c (m₁ a b c g' f') (m₃ (ι₂ (ι₁ a)) (ι₂ (ι₁ b)) (ι₂ (ι₁ c)) g f))
           (Tl : (a b : Ob₁) → Tri (S₁ a b) (S₂ (ι₁ a) (ι₁ b)) (S₁₃ a b))
           (Tlm : TlmTy ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl)
           (Hw : DTw ₑ3 (prod ₑ3 (ext ₑ3 (ε ₑ3) (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm)) (ext ₑ3 (ε ₑ3) (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm))))
           (mv3 : (v : Thᵉ ₑ1 ₑ3) (la lb lc : LvlR.CL (sndᵉ (ext ₑ1 (ε ₑ1) (fstᵉ (fstᵉ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm))))) v tt)
                → sndᵉ (fstᵉ (fstᵉ Hw)) v tt (lb , lc) tt → sndᵉ (fstᵉ (fstᵉ Hw)) v tt (la , lb) tt
                → sndᵉ (fstᵉ (fstᵉ Hw)) v tt (la , lc) tt)
           (cmp3 : C1.LComp1 (fstᵉ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm)) (fstᵉ Hw) mv3)
           (cmp2 : C2.LComp2 (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw mv3 cmp3)
           (E : C2.Tr2Ty (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw mv3 cmp3) where

  open IntM (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw using (Conᴹ ; Tmᴹ ; ObjM ; homM ; _[_]Tᴹ)

  module Pt {Γ : Conᴹ} (a b c : ObjM Γ) (s : Tmᴹ Γ (homM {Γ} b c)) (t : Tmᴹ Γ (homM {Γ} a b))
            (σ : Thᵉ ₑ3 ₑ3) (s₀ : CS ₑ2 (fstᵉ Γ) σ) (x : LvlR.CL (sndᵉ Γ) σ s₀) where

    peel1 : sndᵉ (CompM.FromSection.comp (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw (C2.L2.mc₂ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw mv3 cmp3 cmp2 E) {Γ} a b c s t) σ s₀ x
            ≅ᶠ sndᵉ (CompM.FromSection.mcg (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw (C2.L2.mc₂ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw mv3 cmp3 cmp2 E) {Γ} a b c s t) σ s₀ x
    peel1 = coeT≅ ₑ2 {Γ = Γ} {_[_]Tᴹ {Γ = CompM.G (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw} {Δ = Γ} (CompM.Hac (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw) (CompM.g (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c s t)} {homM {Γ} a c}
                  (CompM.E (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c s t) (CompM.FromSection.mcg (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw (C2.L2.mc₂ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw mv3 cmp3 cmp2 E) {Γ} a b c s t)
                  (CompM.FromSection.comp (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw (C2.L2.mc₂ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw mv3 cmp3 cmp2 E) {Γ} a b c s t) reflᵉ σ s₀ x

    peel2 : sndᵉ (CompM.FromSection.mcg (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw (C2.L2.mc₂ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw mv3 cmp3 cmp2 E) {Γ} a b c s t) σ s₀ x
            ≅ᶠ sndᵉ (C2.L2.mc₂ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw mv3 cmp3 cmp2 E) σ (cmS ₑ2 (fstᵉ (CompM.g (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c s t)) σ s₀) (LvlM.mL (sndᵉ (CompM.g (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c s t)) σ s₀ x)
    peel2 = tx≅ ₑ2 (CompM.g (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c s t) (CompM.Hac (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw) (C2.L2.mc₂ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw mv3 cmp3 cmp2 E) (CompM.FromSection.mcg (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw (C2.L2.mc₂ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw mv3 cmp3 cmp2 E) {Γ} a b c s t) reflᵉ σ s₀ x

    peel3 = GB.LN.lab2n (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw mv3 cmp3 cmp2 E σ (cmS ₑ2 (fstᵉ (CompM.g (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c s t)) σ s₀) (LvlM.mL (sndᵉ (CompM.g (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c s t)) σ s₀ x)

    C1' : DSec ₑ3 Γ (rx ₑ3 (CompM.gθ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c) (CompM.Hbc (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw))
    C1' = coeT ₑ3 {Γ = Γ} {homM {Γ} b c} {rx ₑ3 (CompM.gθ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c) (CompM.Hbc (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw)} (CompM.e₁ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c) s

    C2' : DSec ₑ3 Γ (rx ₑ3 (CompM.g₁ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c s) (CompM.Hab (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw))
    C2' = coeT ₑ3 {Γ = Γ} {homM {Γ} a b} {rx ₑ3 (CompM.g₁ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c s) (CompM.Hab (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw)} (CompM.e₂ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c s) t

    pv : snd (LvlM.mL (sndᵉ (CompM.g (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c s t)) σ s₀ x) ≅ᶠ sndᵉ t σ s₀ x
    pv = pmcoe≅₁ ₑ1 (CompM.g₁ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c s) (CompM.Hab (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw) {homM {Γ} a b} (CompM.e₂ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c s) t
                 (CompM.g (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c s t) reflᵉ σ s₀ x

    pu : snd (fst (LvlM.mL (sndᵉ (CompM.g (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c s t)) σ s₀ x)) ≅ᶠ sndᵉ s σ s₀ x
    pu = pmcoe≅₂ ₑ1 (CompM.gθ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c) (CompM.Hbc (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw) {homM {Γ} b c} (CompM.e₁ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c) s
                 (CompM.g₁ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c s) reflᵉ (CompM.Hab (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw) C2' (CompM.g (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c s t) reflᵉ σ s₀ x

    -- The map equations, each checked once.
    eC1 : fstᵉ C1' ≡ᵉ coeT ₑ2 {Γ = fstᵉ Γ} {fstᵉ (homM {Γ} b c)} {rx ₑ2 (fstᵉ (CompM.gθ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c)) (fstᵉ (CompM.Hbc (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw))} (fstᵉ (CompM.e₁ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c)) (fstᵉ s)
    eC1 = reflᵉ
    eC2 : fstᵉ C2' ≡ᵉ coeT ₑ2 {Γ = fstᵉ Γ} {fstᵉ (homM {Γ} a b)} {rx ₑ2 (fstᵉ (CompM.g₁ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c s)) (fstᵉ (CompM.Hab (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw))} (fstᵉ (CompM.e₂ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c s)) (fstᵉ t)
    eC2 = reflᵉ
    eg₁ : fstᵉ (CompM.g₁ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c s) ≡ᵉ pm ₑ2 (fstᵉ (CompM.gθ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c)) (fstᵉ (CompM.Hbc (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw)) (fstᵉ C1')
    eg₁ = reflᵉ
    eg : fstᵉ (CompM.g (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c s t) ≡ᵉ pm ₑ2 (fstᵉ (CompM.g₁ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c s)) (fstᵉ (CompM.Hab (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw)) (fstᵉ C2')
    eg = reflᵉ
    eg₁₃ : CompM.g₁ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c s ≡ᵉ pm ₑ3 (CompM.gθ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c) (CompM.Hbc (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw) C1'
    eg₁₃ = reflᵉ
    eg₃ : CompM.g (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c s t ≡ᵉ pm ₑ3 (CompM.g₁ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c s) (CompM.Hab (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw) C2'
    eg₃ = reflᵉ
    eW : fstᵉ (Model.wkᴹ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {CompM.Θ₃ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw} {CompM.Hbc (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw}) ≡ᵉ wkm ₑ2 (fstᵉ (CompM.Θ₃ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw)) (fstᵉ (CompM.Hbc (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw))
    eW = reflᵉ
    eW₃ : (Model.wkᴹ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {CompM.Θ₃ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw} {CompM.Hbc (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw}) ≡ᵉ wkm ₑ3 (CompM.Θ₃ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw) (CompM.Hbc (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw)
    eW₃ = reflᵉ

    -- The boundaries, componentwise: from the reading of C2.L2.lab2
    -- (φ P W at the pair map's skeleton) through TriangleComposition.Step06's
    -- chains (the map equations above) to φ P W at the term's boundary.
    R23V = ≅tr (φV₂≅ (fstᵉ (pr ₑ3 (CompM.x₂ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw) (CompM.x₃ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw))) (fstᵉ Hw) σ (fst (fst (cmS ₑ2 (fstᵉ (CompM.g (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c s t)) σ s₀))) (snd (fst (cmS ₑ2 (fstᵉ (CompM.g (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c s t)) σ s₀))))
             (≅tr (GB.R23V {A' = fstᵉ (homM {Γ} b c)} (fstᵉ (CompM.Hbc (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw)) {B = fstᵉ (CompM.Hab (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw)} (fstᵉ (CompM.gθ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c)) (fstᵉ (CompM.e₁ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c)) (fstᵉ s)
                          (fstᵉ C1') eC1 (fstᵉ (CompM.g₁ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c s)) eg₁ (fstᵉ C2') (fstᵉ (CompM.g (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c s t)) eg σ s₀)
                  (≅sym (φV₂≅ (fstᵉ (pr ₑ3 b c)) (fstᵉ Hw) σ s₀ (dsk ₑ2 (fstᵉ Γ) (fstᵉ (homM {Γ} b c)) (fstᵉ s) σ s₀))))
    R23E01 = ≅tr (φE01₂≅ (fstᵉ (pr ₑ3 (CompM.x₂ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw) (CompM.x₃ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw))) (fstᵉ Hw) σ (fst (fst (cmS ₑ2 (fstᵉ (CompM.g (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c s t)) σ s₀))) (snd (fst (cmS ₑ2 (fstᵉ (CompM.g (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c s t)) σ s₀))))
             (≅tr (GB.R23E01 {A' = fstᵉ (homM {Γ} b c)} (fstᵉ (CompM.Hbc (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw)) {B = fstᵉ (CompM.Hab (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw)} (fstᵉ (CompM.gθ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c)) (fstᵉ (CompM.e₁ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c)) (fstᵉ s)
                          (fstᵉ C1') eC1 (fstᵉ (CompM.g₁ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c s)) eg₁ (fstᵉ C2') (fstᵉ (CompM.g (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c s t)) eg σ s₀)
                  (≅sym (φE01₂≅ (fstᵉ (pr ₑ3 b c)) (fstᵉ Hw) σ s₀ (dsk ₑ2 (fstᵉ Γ) (fstᵉ (homM {Γ} b c)) (fstᵉ s) σ s₀))))
    R23E02 = ≅tr (φE02₂≅ (fstᵉ (pr ₑ3 (CompM.x₂ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw) (CompM.x₃ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw))) (fstᵉ Hw) σ (fst (fst (cmS ₑ2 (fstᵉ (CompM.g (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c s t)) σ s₀))) (snd (fst (cmS ₑ2 (fstᵉ (CompM.g (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c s t)) σ s₀))))
             (≅tr (GB.R23E02 {A' = fstᵉ (homM {Γ} b c)} (fstᵉ (CompM.Hbc (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw)) {B = fstᵉ (CompM.Hab (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw)} (fstᵉ (CompM.gθ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c)) (fstᵉ (CompM.e₁ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c)) (fstᵉ s)
                          (fstᵉ C1') eC1 (fstᵉ (CompM.g₁ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c s)) eg₁ (fstᵉ C2') (fstᵉ (CompM.g (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c s t)) eg σ s₀)
                  (≅sym (φE02₂≅ (fstᵉ (pr ₑ3 b c)) (fstᵉ Hw) σ s₀ (dsk ₑ2 (fstᵉ Γ) (fstᵉ (homM {Γ} b c)) (fstᵉ s) σ s₀))))
    R23E12 = ≅tr (φE12₂≅ (fstᵉ (pr ₑ3 (CompM.x₂ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw) (CompM.x₃ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw))) (fstᵉ Hw) σ (fst (fst (cmS ₑ2 (fstᵉ (CompM.g (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c s t)) σ s₀))) (snd (fst (cmS ₑ2 (fstᵉ (CompM.g (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c s t)) σ s₀))))
             (≅tr (GB.R23E12 {A' = fstᵉ (homM {Γ} b c)} (fstᵉ (CompM.Hbc (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw)) {B = fstᵉ (CompM.Hab (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw)} (fstᵉ (CompM.gθ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c)) (fstᵉ (CompM.e₁ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c)) (fstᵉ s)
                          (fstᵉ C1') eC1 (fstᵉ (CompM.g₁ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c s)) eg₁ (fstᵉ C2') (fstᵉ (CompM.g (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c s t)) eg σ s₀)
                  (≅sym (φE12₂≅ (fstᵉ (pr ₑ3 b c)) (fstᵉ Hw) σ s₀ (dsk ₑ2 (fstᵉ Γ) (fstᵉ (homM {Γ} b c)) (fstᵉ s) σ s₀))))
    R12V = ≅tr (φV₂≅ (fstᵉ (pr ₑ3 (CompM.x₁ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw) (CompM.x₂ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw))) (fstᵉ Hw) σ (cmS ₑ2 (fstᵉ (Model.wkᴹ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {CompM.Θ₃ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw} {CompM.Hbc (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw})) σ (fst (cmS ₑ2 (fstᵉ (CompM.g (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c s t)) σ s₀))) (φ ₑ2 (fstᵉ (Model.wkᴹ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {CompM.Θ₃ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw} {CompM.Hbc (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw})) (fstᵉ (rx ₑ3 (pr ₑ3 (CompM.x₁ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw) (CompM.x₂ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw)) Hw)) σ (fst (cmS ₑ2 (fstᵉ (CompM.g (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c s t)) σ s₀)) (snd (cmS ₑ2 (fstᵉ (CompM.g (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c s t)) σ s₀))))
             (≅tr (φV₂≅ (fstᵉ (Model.wkᴹ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {CompM.Θ₃ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw} {CompM.Hbc (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw})) (fstᵉ (rx ₑ3 (pr ₑ3 (CompM.x₁ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw) (CompM.x₂ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw)) Hw)) σ (fst (cmS ₑ2 (fstᵉ (CompM.g (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c s t)) σ s₀)) (snd (cmS ₑ2 (fstᵉ (CompM.g (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c s t)) σ s₀)))
             (≅tr (GB.R12V {A' = fstᵉ (homM {Γ} a b)} (fstᵉ (CompM.Hab (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw)) (fstᵉ (CompM.g₁ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c s)) (fstᵉ (CompM.e₂ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c s)) (fstᵉ t)
                          (fstᵉ C2') eC2 (fstᵉ (CompM.g (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c s t)) eg σ s₀)
                  (≅sym (φV₂≅ (fstᵉ (pr ₑ3 a b)) (fstᵉ Hw) σ s₀ (dsk ₑ2 (fstᵉ Γ) (fstᵉ (homM {Γ} a b)) (fstᵉ t) σ s₀)))))
    R12E01 = ≅tr (φE01₂≅ (fstᵉ (pr ₑ3 (CompM.x₁ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw) (CompM.x₂ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw))) (fstᵉ Hw) σ (cmS ₑ2 (fstᵉ (Model.wkᴹ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {CompM.Θ₃ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw} {CompM.Hbc (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw})) σ (fst (cmS ₑ2 (fstᵉ (CompM.g (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c s t)) σ s₀))) (φ ₑ2 (fstᵉ (Model.wkᴹ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {CompM.Θ₃ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw} {CompM.Hbc (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw})) (fstᵉ (rx ₑ3 (pr ₑ3 (CompM.x₁ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw) (CompM.x₂ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw)) Hw)) σ (fst (cmS ₑ2 (fstᵉ (CompM.g (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c s t)) σ s₀)) (snd (cmS ₑ2 (fstᵉ (CompM.g (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c s t)) σ s₀))))
             (≅tr (φE01₂≅ (fstᵉ (Model.wkᴹ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {CompM.Θ₃ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw} {CompM.Hbc (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw})) (fstᵉ (rx ₑ3 (pr ₑ3 (CompM.x₁ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw) (CompM.x₂ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw)) Hw)) σ (fst (cmS ₑ2 (fstᵉ (CompM.g (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c s t)) σ s₀)) (snd (cmS ₑ2 (fstᵉ (CompM.g (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c s t)) σ s₀)))
             (≅tr (GB.R12E01 {A' = fstᵉ (homM {Γ} a b)} (fstᵉ (CompM.Hab (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw)) (fstᵉ (CompM.g₁ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c s)) (fstᵉ (CompM.e₂ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c s)) (fstᵉ t)
                          (fstᵉ C2') eC2 (fstᵉ (CompM.g (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c s t)) eg σ s₀)
                  (≅sym (φE01₂≅ (fstᵉ (pr ₑ3 a b)) (fstᵉ Hw) σ s₀ (dsk ₑ2 (fstᵉ Γ) (fstᵉ (homM {Γ} a b)) (fstᵉ t) σ s₀)))))
    R12E02 = ≅tr (φE02₂≅ (fstᵉ (pr ₑ3 (CompM.x₁ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw) (CompM.x₂ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw))) (fstᵉ Hw) σ (cmS ₑ2 (fstᵉ (Model.wkᴹ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {CompM.Θ₃ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw} {CompM.Hbc (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw})) σ (fst (cmS ₑ2 (fstᵉ (CompM.g (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c s t)) σ s₀))) (φ ₑ2 (fstᵉ (Model.wkᴹ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {CompM.Θ₃ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw} {CompM.Hbc (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw})) (fstᵉ (rx ₑ3 (pr ₑ3 (CompM.x₁ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw) (CompM.x₂ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw)) Hw)) σ (fst (cmS ₑ2 (fstᵉ (CompM.g (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c s t)) σ s₀)) (snd (cmS ₑ2 (fstᵉ (CompM.g (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c s t)) σ s₀))))
             (≅tr (φE02₂≅ (fstᵉ (Model.wkᴹ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {CompM.Θ₃ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw} {CompM.Hbc (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw})) (fstᵉ (rx ₑ3 (pr ₑ3 (CompM.x₁ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw) (CompM.x₂ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw)) Hw)) σ (fst (cmS ₑ2 (fstᵉ (CompM.g (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c s t)) σ s₀)) (snd (cmS ₑ2 (fstᵉ (CompM.g (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c s t)) σ s₀)))
             (≅tr (GB.R12E02 {A' = fstᵉ (homM {Γ} a b)} (fstᵉ (CompM.Hab (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw)) (fstᵉ (CompM.g₁ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c s)) (fstᵉ (CompM.e₂ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c s)) (fstᵉ t)
                          (fstᵉ C2') eC2 (fstᵉ (CompM.g (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c s t)) eg σ s₀)
                  (≅sym (φE02₂≅ (fstᵉ (pr ₑ3 a b)) (fstᵉ Hw) σ s₀ (dsk ₑ2 (fstᵉ Γ) (fstᵉ (homM {Γ} a b)) (fstᵉ t) σ s₀)))))
    R12E12 = ≅tr (φE12₂≅ (fstᵉ (pr ₑ3 (CompM.x₁ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw) (CompM.x₂ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw))) (fstᵉ Hw) σ (cmS ₑ2 (fstᵉ (Model.wkᴹ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {CompM.Θ₃ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw} {CompM.Hbc (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw})) σ (fst (cmS ₑ2 (fstᵉ (CompM.g (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c s t)) σ s₀))) (φ ₑ2 (fstᵉ (Model.wkᴹ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {CompM.Θ₃ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw} {CompM.Hbc (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw})) (fstᵉ (rx ₑ3 (pr ₑ3 (CompM.x₁ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw) (CompM.x₂ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw)) Hw)) σ (fst (cmS ₑ2 (fstᵉ (CompM.g (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c s t)) σ s₀)) (snd (cmS ₑ2 (fstᵉ (CompM.g (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c s t)) σ s₀))))
             (≅tr (φE12₂≅ (fstᵉ (Model.wkᴹ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {CompM.Θ₃ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw} {CompM.Hbc (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw})) (fstᵉ (rx ₑ3 (pr ₑ3 (CompM.x₁ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw) (CompM.x₂ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw)) Hw)) σ (fst (cmS ₑ2 (fstᵉ (CompM.g (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c s t)) σ s₀)) (snd (cmS ₑ2 (fstᵉ (CompM.g (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c s t)) σ s₀)))
             (≅tr (GB.R12E12 {A' = fstᵉ (homM {Γ} a b)} (fstᵉ (CompM.Hab (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw)) (fstᵉ (CompM.g₁ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c s)) (fstᵉ (CompM.e₂ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c s)) (fstᵉ t)
                          (fstᵉ C2') eC2 (fstᵉ (CompM.g (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c s t)) eg σ s₀)
                  (≅sym (φE12₂≅ (fstᵉ (pr ₑ3 a b)) (fstᵉ Hw) σ s₀ (dsk ₑ2 (fstᵉ Γ) (fstᵉ (homM {Γ} a b)) (fstᵉ t) σ s₀)))))

    -- The vertex labels of the generic triple as C2.L2.lab2 reads them,
    -- moved to a, b, c (mLcong at the pair map's lower parts, then labRel).
    XX = LvlM.mL (sndᵉ (CompM.g (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c s t)) σ s₀ x

    skθ = GB.pmSk2 {A = fstᵉ (CompM.Hbc (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw)} {B = fstᵉ (CompM.Hab (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw)} (fstᵉ (CompM.gθ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c)) (fstᵉ C1') (fstᵉ (CompM.g₁ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c s)) eg₁ (fstᵉ C2') (fstᵉ (CompM.g (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c s t)) eg σ s₀
    skW = GB.pmSkW {A = fstᵉ (CompM.Hbc (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw)} {B = fstᵉ (CompM.Hab (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw)} (fstᵉ (CompM.gθ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c)) (fstᵉ C1') (fstᵉ (CompM.g₁ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c s)) eg₁ (fstᵉ C2') (fstᵉ (CompM.g (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c s t)) eg (fstᵉ (Model.wkᴹ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {CompM.Θ₃ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw} {CompM.Hbc (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw})) eW σ s₀
    lbθ = GB.pmLb2 {A = CompM.Hbc (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw} {B = CompM.Hab (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw} (CompM.gθ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c) C1' (CompM.g₁ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c s) eg₁₃ C2' (CompM.g (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c s t) eg₃ σ s₀ x
    lbW = GB.pmLbW {A = CompM.Hbc (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw} {B = CompM.Hab (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw} (CompM.gθ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c) C1' (CompM.g₁ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c s) eg₁₃ C2' (CompM.g (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c s t) eg₃ (Model.wkᴹ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {CompM.Θ₃ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw} {CompM.Hbc (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw}) eW₃ σ s₀ x

    rLa = ≅tr (mLcong ₑ2 (CompM.x₁ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw) σ {cmS ₑ2 (fstᵉ (Model.wkᴹ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {CompM.Θ₃ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw} {CompM.Hbc (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw})) σ (fst (cmS ₑ2 (fstᵉ (CompM.g (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c s t)) σ s₀))} {cmS ₑ2 (fstᵉ (CompM.gθ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c)) σ s₀} skW
                     {LvlM.mL (sndᵉ (Model.wkᴹ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {CompM.Θ₃ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw} {CompM.Hbc (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw})) σ (fst (cmS ₑ2 (fstᵉ (CompM.g (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c s t)) σ s₀)) (fst XX)} {LvlM.mL (sndᵉ (CompM.gθ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c)) σ s₀ x} lbW)
              (labRel ₑ2 (CompM.h₁ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c) σ s₀ x)
    rLb = ≅tr (mLcong ₑ2 (CompM.x₂ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw) σ {fst (fst (cmS ₑ2 (fstᵉ (CompM.g (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c s t)) σ s₀))} {cmS ₑ2 (fstᵉ (CompM.gθ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c)) σ s₀} skθ
                     {fst (fst XX)} {LvlM.mL (sndᵉ (CompM.gθ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c)) σ s₀ x} lbθ)
              (labRel ₑ2 (CompM.h₂ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c) σ s₀ x)
    rLc = ≅tr (mLcong ₑ2 (CompM.x₃ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw) σ {fst (fst (cmS ₑ2 (fstᵉ (CompM.g (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c s t)) σ s₀))} {cmS ₑ2 (fstᵉ (CompM.gθ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c)) σ s₀} skθ
                     {fst (fst XX)} {LvlM.mL (sndᵉ (CompM.gθ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c)) σ s₀ x} lbθ)
              (labRel ₑ2 (CompM.h₃ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c) σ s₀ x)

    -- The vertex skeleta: the projections at the pair map's lower
    -- parts (skW, skθ), then seq-S along CompM.h₁₋₃.
    skA = apᶠ (λ q → cmS ₑ2 (fstᵉ (CompM.x₁ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw)) σ q) skW ∙ᶠ seq-S ₑ2 (fstᵉ (CompM.h₁ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c)) σ s₀
    skB = apᶠ (λ q → cmS ₑ2 (fstᵉ (CompM.x₂ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw)) σ q) skθ ∙ᶠ seq-S ₑ2 (fstᵉ (CompM.h₂ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c)) σ s₀
    skC = apᶠ (λ q → cmS ₑ2 (fstᵉ (CompM.x₃ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw)) σ q) skθ ∙ᶠ seq-S ₑ2 (fstᵉ (CompM.h₃ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c)) σ s₀

    cl3T : sndᵉ (CompM.FromSection.comp (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw (C2.L2.mc₂ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw mv3 cmp3 cmp2 E) {Γ} a b c s t) σ s₀ x
           ≅ᶠ cmp2 σ (cmS ₑ2 (fstᵉ a) σ s₀) (cmS ₑ2 (fstᵉ b) σ s₀) (cmS ₑ2 (fstᵉ c) σ s₀)
                    (LvlM.mL (sndᵉ a) σ s₀ x) (LvlM.mL (sndᵉ b) σ s₀ x) (LvlM.mL (sndᵉ c) σ s₀ x)
                    (φ ₑ2 (fstᵉ (pr ₑ3 b c)) (fstᵉ Hw) σ s₀ (dsk ₑ2 (fstᵉ Γ) (fstᵉ (homM {Γ} b c)) (fstᵉ s) σ s₀))
                    (φ ₑ2 (fstᵉ (pr ₑ3 a b)) (fstᵉ Hw) σ s₀ (dsk ₑ2 (fstᵉ Γ) (fstᵉ (homM {Γ} a b)) (fstᵉ t) σ s₀))
                    (sndᵉ s σ s₀ x) (sndᵉ t σ s₀ x)
    cl3T = ≅tr peel1 (≅tr peel2 (≅tr peel3
             (LC2.cmp2Cong (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw mv3 cmp3 cmp2 σ
                {Ca = cmS ₑ2 (fstᵉ (CompM.x₁ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw)) σ (cmS ₑ2 (fstᵉ (Model.wkᴹ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {CompM.Θ₃ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw} {CompM.Hbc (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw})) σ (fst (cmS ₑ2 (fstᵉ (CompM.g (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c s t)) σ s₀)))} {Ca' = cmS ₑ2 (fstᵉ a) σ s₀}
                {Cb = cmS ₑ2 (fstᵉ (CompM.x₂ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw)) σ (fst (fst (cmS ₑ2 (fstᵉ (CompM.g (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c s t)) σ s₀)))} {Cb' = cmS ₑ2 (fstᵉ b) σ s₀}
                {Cc = cmS ₑ2 (fstᵉ (CompM.x₃ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw)) σ (fst (fst (cmS ₑ2 (fstᵉ (CompM.g (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c s t)) σ s₀)))} {Cc' = cmS ₑ2 (fstᵉ c) σ s₀}
                skA skB skC
                {La = LvlM.mL (sndᵉ (CompM.x₁ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw)) σ (cmS ₑ2 (fstᵉ (Model.wkᴹ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {CompM.Θ₃ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw} {CompM.Hbc (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw})) σ (fst (cmS ₑ2 (fstᵉ (CompM.g (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c s t)) σ s₀))) (LvlM.mL (sndᵉ (Model.wkᴹ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {CompM.Θ₃ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw} {CompM.Hbc (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw})) σ (fst (cmS ₑ2 (fstᵉ (CompM.g (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c s t)) σ s₀)) (fst (LvlM.mL (sndᵉ (CompM.g (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c s t)) σ s₀ x)))} {La' = LvlM.mL (sndᵉ a) σ s₀ x} rLa
                {Lb = LvlM.mL (sndᵉ (CompM.x₂ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw)) σ (fst (fst (cmS ₑ2 (fstᵉ (CompM.g (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c s t)) σ s₀))) (fst (fst (LvlM.mL (sndᵉ (CompM.g (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c s t)) σ s₀ x)))} {Lb' = LvlM.mL (sndᵉ b) σ s₀ x} rLb
                {Lc = LvlM.mL (sndᵉ (CompM.x₃ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw)) σ (fst (fst (cmS ₑ2 (fstᵉ (CompM.g (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c s t)) σ s₀))) (fst (fst (LvlM.mL (sndᵉ (CompM.g (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c s t)) σ s₀ x)))} {Lc' = LvlM.mL (sndᵉ c) σ s₀ x} rLc
                {R₂₃ = φ ₑ2 (fstᵉ (pr ₑ3 (CompM.x₂ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw) (CompM.x₃ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw))) (fstᵉ Hw) σ (fst (fst (cmS ₑ2 (fstᵉ (CompM.g (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c s t)) σ s₀))) (snd (fst (cmS ₑ2 (fstᵉ (CompM.g (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c s t)) σ s₀)))} {R₂₃' = φ ₑ2 (fstᵉ (pr ₑ3 b c)) (fstᵉ Hw) σ s₀ (dsk ₑ2 (fstᵉ Γ) (fstᵉ (homM {Γ} b c)) (fstᵉ s) σ s₀)}
                R23V R23E01 R23E02 R23E12
                {R₁₂ = φ ₑ2 (fstᵉ (pr ₑ3 (CompM.x₁ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw) (CompM.x₂ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw))) (fstᵉ Hw) σ (cmS ₑ2 (fstᵉ (Model.wkᴹ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {CompM.Θ₃ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw} {CompM.Hbc (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw})) σ (fst (cmS ₑ2 (fstᵉ (CompM.g (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c s t)) σ s₀))) (φ ₑ2 (fstᵉ (Model.wkᴹ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {CompM.Θ₃ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw} {CompM.Hbc (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw})) (fstᵉ (rx ₑ3 (pr ₑ3 (CompM.x₁ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw) (CompM.x₂ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw)) Hw)) σ (fst (cmS ₑ2 (fstᵉ (CompM.g (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c s t)) σ s₀)) (snd (cmS ₑ2 (fstᵉ (CompM.g (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c s t)) σ s₀)))} {R₁₂' = φ ₑ2 (fstᵉ (pr ₑ3 a b)) (fstᵉ Hw) σ s₀ (dsk ₑ2 (fstᵉ Γ) (fstᵉ (homM {Γ} a b)) (fstᵉ t) σ s₀)}
                R12V R12E01 R12E02 R12E12
                {u = snd (fst (LvlM.mL (sndᵉ (CompM.g (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c s t)) σ s₀ x))} {u' = sndᵉ s σ s₀ x} pu
                {v = snd (LvlM.mL (sndᵉ (CompM.g (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c s t)) σ s₀ x)} {v' = sndᵉ t σ s₀ x} pv)))
