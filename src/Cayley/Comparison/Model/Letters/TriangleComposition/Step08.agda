{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- At a vertex, the label of a composite equals the composite of the labels,
-- as an outer equality between elements of one type.
--
-- Step04 gives the same statement between elements of two different types;
-- the interpretation's hypotheses need them in one.
--
--   ce1G   for objects a, b, c and terms s, t of a context Γ, any z
--          equal to the composition of
--          Interpretation.Composition.CompM.FromSection at
--          Composition.Step02's section L2.mc₂, any vertex v and y over it,
--            sndᵉ (fstᵉ (fstᵉ z)) v tt y
--            ≡ᶠ mv3 v (mL a) (mL b) (mL c) (sndᵉ … s …) (sndᵉ … t …):
--          TriangleComposition.Step04.C5E.Pv.cl3V, made homogeneous by ≅≡.
--
-- The type equality that ≅≡ needs (the composite's vertex type against
-- mv3's codomain) is checked here, over the abstract tower Hw, where it
-- reduces to a comparison of the pair map's vertex label with a pair;
-- at the instance (Hw := Triangle.Model.Md.H₃w) the same comparison
-- unfolds the letter tower first.  The instance (TriangleComposition.Step09)
-- only instantiates the conclusion, with z := the real composition at the
-- given arguments (reflᵉ).
------------------------------------------------------------------------

module Cayley.Comparison.Model.Letters.TriangleComposition.Step08 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (_≡ᵉ_ ; reflᵉ ; _≡ᶠ_ ; Thᵉ)
open import Cayley.Comparison.Model.OuterSigma using (fstᵉ ; sndᵉ)
open import Cayley.Comparison.Model.Contexts
open import Cayley.Comparison.Model.Terms using (ε ; ext)
open import Cayley.Comparison.Model.SectionMaps using (prod)
open import Cayley.Comparison.Model.Reindexing using (module LvlM)
open import Cayley.Comparison.Model.Interpretation.Base using (module IntM)
open import Cayley.Comparison.Model.Interpretation.Composition using (module CompM)
open import Cayley.Comparison.Model.Nerve.Base using (module NvIx)
open NvIx
open import Cayley.Comparison.Model.Nerve.Coercions using (TlmTy)
open import Cayley.Comparison.Naturality.Triangles.Generic using (Tri)
open import Cayley.Comparison.Model.Triangle.Model using (module Md)
open import Cayley.Comparison.Model.Letters.Composition.Step01 using (module C1)
open import Cayley.Comparison.Model.Letters.Composition.Step02 using (module C2)
open import Cayley.Comparison.Model.Triangle.Generic using (≅≡)
open import Cayley.Comparison.Model.Letters.TriangleComposition.Step04 using (module C5E)

module C6V {Ob₁ Ob₂ Ob₃ : Set} (ι₁ : Ob₁ → Ob₂) (ι₂ : Ob₂ → Ob₃)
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

  open IntM (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw using (Conᴹ ; Tmᴹ ; ObjM ; homM)
  module E5 = C5E ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Hw mv3 cmp3 cmp2 E

  ce1G : {Γ : Conᴹ} (a b c : ObjM Γ) (s : Tmᴹ Γ (homM {Γ} b c)) (t : Tmᴹ Γ (homM {Γ} a b))
         (z : Tmᴹ Γ (homM {Γ} a c)) → z ≡ᵉ CompM.FromSection.comp (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw (C2.L2.mc₂ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Hw mv3 cmp3 cmp2 E) {Γ} a b c s t
       → (v : Thᵉ ₑ1 ₑ3) (y : LvlR.CL (sndᵉ (fstᵉ (fstᵉ Γ))) v tt)
       → sndᵉ (fstᵉ (fstᵉ z)) v tt y
         ≡ᶠ mv3 v (LvlM.mL (sndᵉ (fstᵉ (fstᵉ a))) v tt y) (LvlM.mL (sndᵉ (fstᵉ (fstᵉ b))) v tt y)
                  (LvlM.mL (sndᵉ (fstᵉ (fstᵉ c))) v tt y) (sndᵉ (fstᵉ (fstᵉ s)) v tt y) (sndᵉ (fstᵉ (fstᵉ t)) v tt y)
  ce1G a b c s t _ reflᵉ v y = ≅≡ (E5.Pv.cl3V a b c s t v y)
