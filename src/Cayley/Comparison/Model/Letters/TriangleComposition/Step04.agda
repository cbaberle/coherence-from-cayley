{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- At an edge or a vertex of a triangle, the label of a composite of terms is
-- the composite of their labels, for any composition of arrows.
--
-- The setting is the model over a triangle of graphs, with its own objects
-- (Triangle.Model.Md.O₃), and an arbitrary arrow type Hw with compositions
-- mv3 at vertices, cmp3 at edges, and cmp2 at the triangle, and a transfer
-- E.
--
--   Pe.cl3E   for objects a, b, c and terms s, t of a context Γ, at any
--             edge σ of the triangle and (e , x) over it,
--               sndᵉ (fstᵉ (comp a b c s t)) σ e x
--               ≅ᶠ cmp3 σ (cmS a) (cmS b) (cmS c) (mL a) (mL b) (mL c) _ _
--                       (sndᵉ (fstᵉ s) σ e x) (sndᵉ (fstᵉ t) σ e x),
--             comp the composition of
--             Interpretation.Composition.CompM.FromSection at
--             Composition.Step02's section L2.mc₂ (whose level-2 part is
--             C1u.mc₁u, labelled by cmp3).  Peel the level-2 parts of comp's
--             coeT and mcg's tx, read C1u's label as cmp3 at the generic
--             pair's data, and move each argument: skeleta by seq-S; the
--             vertex labels rLa, rLb, rLc by mLcong at the triple's
--             projections x₁, x₂, x₃ (skeleton and label paths reflᶠ), then
--             labRel; the boundaries R23, R12 through each φ and the
--             coercion, starting from the skeleton SS of the generic pair
--             map as C1u.lab1u reads it; the labels by pu, pv (pmcoe≅ at the
--             maps g₁, g).
--
-- Cost.  Every comparison of two spellings of an argument of cmp3 is
-- made at the arguments of the projections' labels, never at the whole
-- label: a vertex label of the generic triple read at the pair map's
-- label (mL x₂ (fst (fst SS)) (fst (fst XX))) against the label of
-- x₂ [gθ] exhausts 24 GB in 20 s, while its skeleton and label
-- arguments compare in 40–60 ms each (mLcong); likewise the boundary
-- φ (pr x₂ x₃) … must start from lab1u's reading (fst (fst SS),
-- snd (fst SS)).
--
--   Pv.cl3V   the same at a vertex v (level 1): the composite's vertex
--             label is mv3 v of the vertex labels of a, b, c, s, t (peel
--             coeT, tx; mvCong; vertex labels by mLcong zero and labRel;
--             pmcoeV₁, pmcoeV₂: pmcoe≅ for level-1 towers).
--
-- The instance (TriangleComposition.Step09) gives CompLabE's edge field at
-- the closed edges e01, e12, e02.
------------------------------------------------------------------------

module Cayley.Comparison.Model.Letters.TriangleComposition.Step04 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; _≡ᵉ_ ; reflᵉ ; reflᶠ ; Thᵉ)
open import Cayley.Comparison.Model.OuterSigma using (fstᵉ ; sndᵉ)
open import Cayley.Comparison.Model.Contexts
open import Cayley.Comparison.Model.Terms using (ε ; ext ; DSec ; dsk)
open import Cayley.Comparison.Model.SectionMaps using (prod ; pr ; pm)
open import Cayley.Comparison.Model.Reindexing using (CMap ; cmS ; module LvlM ; rx ; φ)
open import Cayley.Comparison.Model.Conversions.Relations using (seq-S)
open import Cayley.Comparison.Model.Conversions.Base using (Cv ; coeT)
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
open import Cayley.Comparison.Model.Triangle.Generic using (_≅ᶠ_ ; hᶠ ; ≅refl ; ≅sym ; ≅tr ; ≡≅)
open import Cayley.Comparison.Model.Letters.TriangleComposition.Step02 using (coeT≅ ; tx≅ ; pmcoe≅₁ ; pmcoe≅₂ ; φ≅ ; dskcoe≅ ; labRel)
open import Cayley.Comparison.Model.Letters.TriangleComposition.Step03 using (module LC1 ; mLcong)

------------------------------------------------------------------------
-- Vertex-level helpers (level-1 towers).

pmcoeV₁ : {d : ℕᵉ} {Δ Γ : CTw ₑ1 d} (f : CMap ₑ1 Δ Γ) (A : DTw ₑ1 Γ) {B : DTw ₑ1 Δ}
          (e : Cv ₑ1 Δ B (rx ₑ1 f A)) (t : DSec ₑ1 Δ B) (G : CMap ₑ1 Δ (ext ₑ1 Γ A))
        → G ≡ᵉ pm ₑ1 f A (coeT ₑ1 {Γ = Δ} {B} {rx ₑ1 f A} e t)
        → (v : Thᵉ ₑ1 (suc d)) (y : LvlR.CL (sndᵉ Δ) v tt)
        → snd (LvlM.mL (sndᵉ G) v tt y) ≅ᶠ sndᵉ t v tt y
pmcoeV₁ {Δ = Δ} f A {B} e t _ reflᵉ v y =
  coeT≅ zero {Γ = Δ} {B} {rx ₑ1 f A} e t (coeT ₑ1 {Γ = Δ} {B} {rx ₑ1 f A} e t) reflᵉ v tt y

pmcoeV₂ : {d : ℕᵉ} {Δ Γ : CTw ₑ1 d} (f : CMap ₑ1 Δ Γ) (A : DTw ₑ1 Γ) {B : DTw ₑ1 Δ}
          (e : Cv ₑ1 Δ B (rx ₑ1 f A)) (t : DSec ₑ1 Δ B) (G₁ : CMap ₑ1 Δ (ext ₑ1 Γ A))
        → G₁ ≡ᵉ pm ₑ1 f A (coeT ₑ1 {Γ = Δ} {B} {rx ₑ1 f A} e t)
        → (B' : DTw ₑ1 (ext ₑ1 Γ A)) (u : DSec ₑ1 Δ (rx ₑ1 G₁ B')) (G : CMap ₑ1 Δ (ext ₑ1 (ext ₑ1 Γ A) B'))
        → G ≡ᵉ pm ₑ1 G₁ B' u
        → (v : Thᵉ ₑ1 (suc d)) (y : LvlR.CL (sndᵉ Δ) v tt)
        → snd (fst (LvlM.mL (sndᵉ G) v tt y)) ≅ᶠ sndᵉ t v tt y
pmcoeV₂ {Δ = Δ} f A {B} e t _ reflᵉ B' u _ reflᵉ v y =
  coeT≅ zero {Γ = Δ} {B} {rx ₑ1 f A} e t (coeT ₑ1 {Γ = Δ} {B} {rx ₑ1 f A} e t) reflᵉ v tt y

module C5E {Ob₁ Ob₂ Ob₃ : Set} (ι₁ : Ob₁ → Ob₂) (ι₂ : Ob₂ → Ob₃)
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

  -- A vertex composition input respects ≅ in all its arguments.
  mvCong : (v : Thᵉ ₑ1 ₑ3) {la la' lb lb' lc lc' : LvlR.CL (sndᵉ (ext ₑ1 (ε ₑ1) (fstᵉ (fstᵉ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm))))) v tt}
         → la ≅ᶠ la' → lb ≅ᶠ lb' → lc ≅ᶠ lc'
         → {u : sndᵉ (fstᵉ (fstᵉ Hw)) v tt (lb , lc) tt} {u' : sndᵉ (fstᵉ (fstᵉ Hw)) v tt (lb' , lc') tt} → u ≅ᶠ u'
         → {w : sndᵉ (fstᵉ (fstᵉ Hw)) v tt (la , lb) tt} {w' : sndᵉ (fstᵉ (fstᵉ Hw)) v tt (la' , lb') tt} → w ≅ᶠ w'
         → mv3 v la lb lc u w ≅ᶠ mv3 v la' lb' lc' u' w'
  mvCong v (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) = ≅refl

  -- The composite's vertex label.
  module Pv {Γ : Conᴹ} (a b c : ObjM Γ) (s : Tmᴹ Γ (homM {Γ} b c)) (t : Tmᴹ Γ (homM {Γ} a b))
            (v : Thᵉ ₑ1 ₑ3) (y : LvlR.CL (sndᵉ (fstᵉ (fstᵉ Γ))) v tt) where

    peel1 : sndᵉ (fstᵉ (fstᵉ (CompM.FromSection.comp (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw (C2.L2.mc₂ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw mv3 cmp3 cmp2 E) {Γ} a b c s t))) v tt y
            ≅ᶠ sndᵉ (fstᵉ (fstᵉ (CompM.FromSection.mcg (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw (C2.L2.mc₂ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw mv3 cmp3 cmp2 E) {Γ} a b c s t))) v tt y
    peel1 = coeT≅ zero {Γ = fstᵉ (fstᵉ Γ)} {fstᵉ (fstᵉ (_[_]Tᴹ {Γ = CompM.G (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw} {Δ = Γ} (CompM.Hac (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw) (CompM.g (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c s t)))} {fstᵉ (fstᵉ (homM {Γ} a c))}
                  (fstᵉ (fstᵉ (CompM.E (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c s t))) (fstᵉ (fstᵉ (CompM.FromSection.mcg (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw (C2.L2.mc₂ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw mv3 cmp3 cmp2 E) {Γ} a b c s t)))
                  (fstᵉ (fstᵉ (CompM.FromSection.comp (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw (C2.L2.mc₂ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw mv3 cmp3 cmp2 E) {Γ} a b c s t))) reflᵉ v tt y

    peel2 : sndᵉ (fstᵉ (fstᵉ (CompM.FromSection.mcg (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw (C2.L2.mc₂ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw mv3 cmp3 cmp2 E) {Γ} a b c s t))) v tt y
            ≅ᶠ sndᵉ (fstᵉ (fstᵉ (C2.L2.mc₂ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw mv3 cmp3 cmp2 E))) v tt (LvlM.mL (sndᵉ (fstᵉ (fstᵉ (CompM.g (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c s t)))) v tt y)
    peel2 = tx≅ zero (fstᵉ (fstᵉ (CompM.g (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c s t))) (fstᵉ (fstᵉ (CompM.Hac (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw))) (fstᵉ (fstᵉ (C2.L2.mc₂ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw mv3 cmp3 cmp2 E)))
                (fstᵉ (fstᵉ (CompM.FromSection.mcg (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw (C2.L2.mc₂ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw mv3 cmp3 cmp2 E) {Γ} a b c s t))) reflᵉ v tt y

    C2' : DSec ₑ3 Γ (rx ₑ3 (CompM.g₁ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c s) (CompM.Hab (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw))
    C2' = coeT ₑ3 {Γ = Γ} {homM {Γ} a b} {rx ₑ3 (CompM.g₁ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c s) (CompM.Hab (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw)} (CompM.e₂ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c s) t

    pv : snd (LvlM.mL (sndᵉ (fstᵉ (fstᵉ (CompM.g (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c s t)))) v tt y) ≅ᶠ sndᵉ (fstᵉ (fstᵉ t)) v tt y
    pv = pmcoeV₁ (fstᵉ (fstᵉ (CompM.g₁ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c s))) (fstᵉ (fstᵉ (CompM.Hab (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw))) {fstᵉ (fstᵉ (homM {Γ} a b))}
                 (fstᵉ (fstᵉ (CompM.e₂ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c s))) (fstᵉ (fstᵉ t)) (fstᵉ (fstᵉ (CompM.g (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c s t))) reflᵉ v y

    pu : snd (fst (LvlM.mL (sndᵉ (fstᵉ (fstᵉ (CompM.g (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c s t)))) v tt y)) ≅ᶠ sndᵉ (fstᵉ (fstᵉ s)) v tt y
    pu = pmcoeV₂ (fstᵉ (fstᵉ (CompM.gθ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c))) (fstᵉ (fstᵉ (CompM.Hbc (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw))) {fstᵉ (fstᵉ (homM {Γ} b c))}
                 (fstᵉ (fstᵉ (CompM.e₁ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c))) (fstᵉ (fstᵉ s)) (fstᵉ (fstᵉ (CompM.g₁ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c s))) reflᵉ
                 (fstᵉ (fstᵉ (CompM.Hab (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw))) (fstᵉ (fstᵉ C2')) (fstᵉ (fstᵉ (CompM.g (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c s t))) reflᵉ v y

    WK = Model.wkᴹ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {CompM.Θ₃ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw} {CompM.Hbc (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw}
    XX = LvlM.mL (sndᵉ (fstᵉ (fstᵉ (CompM.g (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c s t)))) v tt y

    rLa = ≅tr (mLcong zero (fstᵉ (fstᵉ (CompM.x₁ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw))) v {tt} {tt} reflᶠ
                     {LvlM.mL (sndᵉ (fstᵉ (fstᵉ WK))) v tt (fst XX)} {LvlM.mL (sndᵉ (fstᵉ (fstᵉ (CompM.gθ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c)))) v tt y} (≡≅ reflᶠ))
              (labRel zero (fstᵉ (fstᵉ (CompM.h₁ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c))) v tt y)
    rLb = ≅tr (mLcong zero (fstᵉ (fstᵉ (CompM.x₂ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw))) v {tt} {tt} reflᶠ
                     {fst (fst XX)} {LvlM.mL (sndᵉ (fstᵉ (fstᵉ (CompM.gθ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c)))) v tt y} (≡≅ reflᶠ))
              (labRel zero (fstᵉ (fstᵉ (CompM.h₂ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c))) v tt y)
    rLc = ≅tr (mLcong zero (fstᵉ (fstᵉ (CompM.x₃ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw))) v {tt} {tt} reflᶠ
                     {fst (fst XX)} {LvlM.mL (sndᵉ (fstᵉ (fstᵉ (CompM.gθ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c)))) v tt y} (≡≅ reflᶠ))
              (labRel zero (fstᵉ (fstᵉ (CompM.h₃ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c))) v tt y)

    cl3V : sndᵉ (fstᵉ (fstᵉ (CompM.FromSection.comp (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw (C2.L2.mc₂ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw mv3 cmp3 cmp2 E) {Γ} a b c s t))) v tt y
           ≅ᶠ mv3 v (LvlM.mL (sndᵉ (fstᵉ (fstᵉ a))) v tt y) (LvlM.mL (sndᵉ (fstᵉ (fstᵉ b))) v tt y) (LvlM.mL (sndᵉ (fstᵉ (fstᵉ c))) v tt y)
                  (sndᵉ (fstᵉ (fstᵉ s)) v tt y) (sndᵉ (fstᵉ (fstᵉ t)) v tt y)
    cl3V = ≅tr peel1 (≅tr peel2 (mvCong v rLa rLb rLc pu pv))

  module Pe {Γ : Conᴹ} (a b c : ObjM Γ) (s : Tmᴹ Γ (homM {Γ} b c)) (t : Tmᴹ Γ (homM {Γ} a b))
            (σ : Thᵉ ₑ2 ₑ3) (e : CS ₑ1 (fstᵉ (fstᵉ Γ)) σ) (x : LvlR.CL (sndᵉ (fstᵉ Γ)) σ e) where

    peel1 : sndᵉ (fstᵉ (CompM.FromSection.comp (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw (C2.L2.mc₂ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw mv3 cmp3 cmp2 E) {Γ} a b c s t)) σ e x
            ≅ᶠ sndᵉ (fstᵉ (CompM.FromSection.mcg (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw (C2.L2.mc₂ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw mv3 cmp3 cmp2 E) {Γ} a b c s t)) σ e x
    peel1 = coeT≅ ₑ1 {Γ = fstᵉ Γ} {fstᵉ (_[_]Tᴹ {Γ = CompM.G (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw} {Δ = Γ} (CompM.Hac (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw) (CompM.g (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c s t))} {fstᵉ (homM {Γ} a c)}
                  (fstᵉ (CompM.E (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c s t)) (fstᵉ (CompM.FromSection.mcg (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw (C2.L2.mc₂ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw mv3 cmp3 cmp2 E) {Γ} a b c s t))
                  (fstᵉ (CompM.FromSection.comp (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw (C2.L2.mc₂ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw mv3 cmp3 cmp2 E) {Γ} a b c s t)) reflᵉ σ e x

    peel2 : sndᵉ (fstᵉ (CompM.FromSection.mcg (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw (C2.L2.mc₂ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw mv3 cmp3 cmp2 E) {Γ} a b c s t)) σ e x
            ≅ᶠ sndᵉ (fstᵉ (C2.L2.mc₂ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw mv3 cmp3 cmp2 E)) σ (cmS ₑ1 (fstᵉ (fstᵉ (CompM.g (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c s t))) σ e) (LvlM.mL (sndᵉ (fstᵉ (CompM.g (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c s t))) σ e x)
    peel2 = tx≅ ₑ1 (fstᵉ (CompM.g (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c s t)) (fstᵉ (CompM.Hac (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw)) (fstᵉ (C2.L2.mc₂ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw mv3 cmp3 cmp2 E))
                (fstᵉ (CompM.FromSection.mcg (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw (C2.L2.mc₂ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw mv3 cmp3 cmp2 E) {Γ} a b c s t)) reflᵉ σ e x

    C1' : DSec ₑ3 Γ (rx ₑ3 (CompM.gθ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c) (CompM.Hbc (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw))
    C1' = coeT ₑ3 {Γ = Γ} {homM {Γ} b c} {rx ₑ3 (CompM.gθ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c) (CompM.Hbc (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw)} (CompM.e₁ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c) s

    C2' : DSec ₑ3 Γ (rx ₑ3 (CompM.g₁ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c s) (CompM.Hab (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw))
    C2' = coeT ₑ3 {Γ = Γ} {homM {Γ} a b} {rx ₑ3 (CompM.g₁ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c s) (CompM.Hab (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw)} (CompM.e₂ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c s) t

    pv : snd (LvlM.mL (sndᵉ (fstᵉ (CompM.g (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c s t))) σ e x) ≅ᶠ sndᵉ (fstᵉ t) σ e x
    pv = pmcoe≅₁ zero (fstᵉ (CompM.g₁ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c s)) (fstᵉ (CompM.Hab (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw)) {fstᵉ (homM {Γ} a b)} (fstᵉ (CompM.e₂ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c s)) (fstᵉ t)
                 (fstᵉ (CompM.g (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c s t)) reflᵉ σ e x

    pu : snd (fst (LvlM.mL (sndᵉ (fstᵉ (CompM.g (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c s t))) σ e x)) ≅ᶠ sndᵉ (fstᵉ s) σ e x
    pu = pmcoe≅₂ zero (fstᵉ (CompM.gθ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c)) (fstᵉ (CompM.Hbc (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw)) {fstᵉ (homM {Γ} b c)} (fstᵉ (CompM.e₁ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c)) (fstᵉ s)
                 (fstᵉ (CompM.g₁ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c s)) reflᵉ (fstᵉ (CompM.Hab (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw)) (fstᵉ C2') (fstᵉ (CompM.g (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c s t)) reflᵉ σ e x

    -- The skeleton of the generic pair map, as C1u.lab1u reads it.
    SS = cmS ₑ1 (fstᵉ (fstᵉ (CompM.g (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c s t))) σ e
    WK = Model.wkᴹ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {CompM.Θ₃ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw} {CompM.Hbc (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw}

    R23 = ≅tr (φ≅ (fstᵉ (fstᵉ (pr ₑ3 (CompM.x₂ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw) (CompM.x₃ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw)))) (fstᵉ (fstᵉ Hw)) σ (fst (fst SS)) (snd (fst SS)))
         (≅tr (φ≅ (fstᵉ (fstᵉ (CompM.gθ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c))) (fstᵉ (fstᵉ (CompM.Hbc (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw))) σ e
                  (dsk ₑ1 (fstᵉ (fstᵉ Γ)) (fstᵉ (fstᵉ (rx ₑ3 (CompM.gθ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c) (CompM.Hbc (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw)))) (fstᵉ (fstᵉ C1')) σ e))
         (≅tr (dskcoe≅ {Γ = fstᵉ (fstᵉ Γ)} {fstᵉ (fstᵉ (homM {Γ} b c))} {fstᵉ (fstᵉ (rx ₑ3 (CompM.gθ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c) (CompM.Hbc (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw)))}
                       (fstᵉ (fstᵉ (CompM.e₁ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c))) (fstᵉ (fstᵉ s)) (fstᵉ (fstᵉ C1')) reflᵉ σ e)
              (≅sym (φ≅ (fstᵉ (fstᵉ (pr ₑ3 b c))) (fstᵉ (fstᵉ Hw)) σ e (dsk ₑ1 (fstᵉ (fstᵉ Γ)) (fstᵉ (fstᵉ (homM {Γ} b c))) (fstᵉ (fstᵉ s)) σ e)))))

    R12 = ≅tr (φ≅ (fstᵉ (fstᵉ (pr ₑ3 (CompM.x₁ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw) (CompM.x₂ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw)))) (fstᵉ (fstᵉ Hw)) σ (cmS ₑ1 (fstᵉ (fstᵉ WK)) σ (fst SS))
                  (φ ₑ1 (fstᵉ (fstᵉ WK)) (fstᵉ (fstᵉ (rx ₑ3 (pr ₑ3 (CompM.x₁ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw) (CompM.x₂ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw)) Hw))) σ (fst SS) (snd SS)))
         (≅tr (φ≅ (fstᵉ (fstᵉ WK)) (fstᵉ (fstᵉ (rx ₑ3 (pr ₑ3 (CompM.x₁ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw) (CompM.x₂ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw)) Hw))) σ (fst SS) (snd SS))
         (≅tr (φ≅ (fstᵉ (fstᵉ (CompM.g₁ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c s))) (fstᵉ (fstᵉ (CompM.Hab (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw))) σ e
                  (dsk ₑ1 (fstᵉ (fstᵉ Γ)) (fstᵉ (fstᵉ (rx ₑ3 (CompM.g₁ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c s) (CompM.Hab (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw)))) (fstᵉ (fstᵉ C2')) σ e))
         (≅tr (dskcoe≅ {Γ = fstᵉ (fstᵉ Γ)} {fstᵉ (fstᵉ (homM {Γ} a b))} {fstᵉ (fstᵉ (rx ₑ3 (CompM.g₁ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c s) (CompM.Hab (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw)))}
                       (fstᵉ (fstᵉ (CompM.e₂ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c s))) (fstᵉ (fstᵉ t)) (fstᵉ (fstᵉ C2')) reflᵉ σ e)
              (≅sym (φ≅ (fstᵉ (fstᵉ (pr ₑ3 a b))) (fstᵉ (fstᵉ Hw)) σ e (dsk ₑ1 (fstᵉ (fstᵉ Γ)) (fstᵉ (fstᵉ (homM {Γ} a b))) (fstᵉ (fstᵉ t)) σ e))))))

    -- The pair map's label, and the vertex labels of the generic triple
    -- as C1u.lab1u reads them, moved to a, b, c (mLcong at the triple's
    -- projections, then the label of x [gθ] and labRel).
    XX = LvlM.mL (sndᵉ (fstᵉ (CompM.g (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c s t))) σ e x

    rLa = ≅tr (mLcong ₑ1 (fstᵉ (CompM.x₁ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw)) σ {cmS ₑ1 (fstᵉ (fstᵉ WK)) σ (fst SS)} {cmS ₑ1 (fstᵉ (fstᵉ (CompM.gθ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c))) σ e} reflᶠ
                     {LvlM.mL (sndᵉ (fstᵉ WK)) σ (fst SS) (fst XX)} {LvlM.mL (sndᵉ (fstᵉ (CompM.gθ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c))) σ e x} (≡≅ reflᶠ))
              (labRel ₑ1 (fstᵉ (CompM.h₁ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c)) σ e x)
    rLb = ≅tr (mLcong ₑ1 (fstᵉ (CompM.x₂ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw)) σ {fst (fst SS)} {cmS ₑ1 (fstᵉ (fstᵉ (CompM.gθ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c))) σ e} reflᶠ
                     {fst (fst XX)} {LvlM.mL (sndᵉ (fstᵉ (CompM.gθ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c))) σ e x} (≡≅ reflᶠ))
              (labRel ₑ1 (fstᵉ (CompM.h₂ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c)) σ e x)
    rLc = ≅tr (mLcong ₑ1 (fstᵉ (CompM.x₃ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw)) σ {fst (fst SS)} {cmS ₑ1 (fstᵉ (fstᵉ (CompM.gθ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c))) σ e} reflᶠ
                     {fst (fst XX)} {LvlM.mL (sndᵉ (fstᵉ (CompM.gθ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c))) σ e x} (≡≅ reflᶠ))
              (labRel ₑ1 (fstᵉ (CompM.h₃ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c)) σ e x)

    cl3E : sndᵉ (fstᵉ (CompM.FromSection.comp (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw (C2.L2.mc₂ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw mv3 cmp3 cmp2 E) {Γ} a b c s t)) σ e x
           ≅ᶠ cmp3 σ (cmS ₑ1 (fstᵉ (fstᵉ a)) σ e) (cmS ₑ1 (fstᵉ (fstᵉ b)) σ e) (cmS ₑ1 (fstᵉ (fstᵉ c)) σ e)
                    (LvlM.mL (sndᵉ (fstᵉ a)) σ e x) (LvlM.mL (sndᵉ (fstᵉ b)) σ e x) (LvlM.mL (sndᵉ (fstᵉ c)) σ e x) _ _
                    (sndᵉ (fstᵉ s) σ e x) (sndᵉ (fstᵉ t) σ e x)
    cl3E = ≅tr peel1 (≅tr peel2
             (LC1.cmpCong₁ (fstᵉ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm)) (fstᵉ Hw) mv3 cmp3 σ
                            (seq-S ₑ1 (fstᵉ (fstᵉ (CompM.h₁ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c))) σ e)
                            (seq-S ₑ1 (fstᵉ (fstᵉ (CompM.h₂ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c))) σ e)
                            (seq-S ₑ1 (fstᵉ (fstᵉ (CompM.h₃ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw {Γ} a b c))) σ e)
                            rLa rLb rLc
                            R23 R12 pu pv))
