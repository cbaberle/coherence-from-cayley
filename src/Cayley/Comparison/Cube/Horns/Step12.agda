{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- The vertex values at which the three edge readings of a triangle are glued
-- are the readings of the closure's own vertices.
--
-- The reading of Links.Step03 glues three edges by paths between vertex
-- values, while the simplicial model's horns are glued by paths between
-- vertex closures.  This lemma translates one into the other, over the data
-- of a triangle of graphs.
--
-- In the frame of Links.Step03's reading:
--
--   vw          a vertex closure's value (its label at the identity);
--   vla0 … vlc1   an edge closure's vertex label is vw of its restriction
--               (lab-res at the identity face, twice, then dec-res);
--   ν0, ν2, ν3  the readings of the vertices 0, 2, 3 (Self's
--               coercions), and va0 … vc1 the six agreements with HG's
--               vertex values;
--   νB0 … vBc1  the same through the bridge (Links.Step03.L.ψB, BsTy, resB);
--   Fiso        HG.F at strongly IsO vertex paths is HG.F at inn of outer
--               ones.
------------------------------------------------------------------------

module Cayley.Comparison.Cube.Horns.Step12 where

open import Cayley.Foundations.Prelude hiding (id ; _∘_)
open import Cayley.Comparison.DependentSide.Tower using (_⊙ᵉ_ ; _≡ᶠ_ ; reflᶠ ; symᶠ ; apᶠ ; coeᶠ ; Thᵉ ; keep ; done)
open import Cayley.Comparison.Model.OuterTransport using (_∙ᶠ_)
open import Cayley.Comparison.Model.OuterSigma using (fstᵉ ; sndᵉ)
open import Cayley.Comparison.Model.Contexts using (CS ; res ; module LvlR)
open import Cayley.Comparison.Model.Nerve.Base using (module NvIx)
open NvIx
open import Cayley.Comparison.Model.Nerve.Coercions using (TlmTy)
open import Cayley.Comparison.Model.Letters.Base using (ₑ1 ; ₑ2 ; ₑ3)
open import Cayley.Comparison.Naturality.Triangles.Generic using (Tri)
open import Cayley.Comparison.Model.Triangle.Model using ()
open import Cayley.Comparison.Model.Triangle.Statement using (module FL2)
open import Cayley.Comparison.Model.Uniqueness.Statement using (inn)
open import Cayley.Comparison.Model.Terms using () renaming (ε to εₜ)
open import Cayley.Comparison.Model.Contexts using ()
open import Cayley.Comparison.Model.Letters.TriangleComposition.Step05 using (module C5D)
open import Cayley.Comparison.Model.Letters.TriangleComposition.Main using (module C6T)
open import Cayley.Comparison.Model.Triangle.Model using (module Md)
open import Cayley.Comparison.Cube.Readings.Step03 using (module R1)
open import Cayley.Correctness.Syntax.Base using (module Syntax)
import Cayley.Comparison.Cube.Readings.Step17 as TS1
open Syntax using (Con)
import Cayley.Comparison.Cube.CoherenceState.Step03 as TT0
import Cayley.Comparison.Cube.Links.Step03 as LR0
open import Cayley.Comparison.Cube.ContextWedges.Step18 using (IsOs ; isos)
open import Cayley.Comparison.Cube.ContextWedges.Step19 using (v0)
open import Cayley.Comparison.Cube.ContextWedges.Step30 using (v1)

-- the identity face of a vertex
id₁ : Thᵉ ₑ1 ₑ1
id₁ = keep done

module L {Ob₁ Ob₂ Ob₃ : Set} (ι₁ : Ob₁ → Ob₂) (ι₂ : Ob₂ → Ob₃)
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
  module R = LR0.L ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm
  module G = TT0.G ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm

  -- a vertex closure's value
  vw : (Γ : Cx) (v : Thᵉ ₑ1 ₑ3) → CS ₑ2 (fstᵉ (cM Γ)) v → LvlR.CL (sndᵉ (fstᵉ (fstᵉ (cM Γ)))) (v ⊙ᵉ id₁) tt
  vw Γ v u = LvlR.lab (sndᵉ (fstᵉ (fstᵉ (cM Γ)))) v (LvlR.dec (sndᵉ (fstᵉ (cM Γ))) v u) id₁

  -- an edge closure's vertex label is the restriction's value
  vla0 : (Γ : Cx) (w : CS ₑ2 (fstᵉ (cM Γ)) e01)
      → LvlR.lab (sndᵉ (fstᵉ (fstᵉ (cM Γ)))) e01 (fst (R.ψ01 {Γ} w)) v0 ≡ᶠ vw Γ (e01 ⊙ᵉ v0) (res ₑ2 (fstᵉ (cM Γ)) e01 v0 w)
  vla0 Γ w = symᶠ (LvlR.lab-res (sndᵉ (fstᵉ (fstᵉ (cM Γ)))) e01 LR0.id₂ v0 (LvlR.dec (sndᵉ (fstᵉ (cM Γ))) e01 w) reflᶠ)
         ∙ᶠ LvlR.lab-res (sndᵉ (fstᵉ (fstᵉ (cM Γ)))) e01 v0 id₁ (LvlR.dec (sndᵉ (fstᵉ (cM Γ))) e01 w) reflᶠ
         ∙ᶠ apᶠ (λ s → LvlR.lab (sndᵉ (fstᵉ (fstᵉ (cM Γ)))) (e01 ⊙ᵉ v0) s id₁) (symᶠ (LvlR.dec-res (sndᵉ (fstᵉ (cM Γ))) e01 v0 w))

  vla1 : (Γ : Cx) (w : CS ₑ2 (fstᵉ (cM Γ)) e01)
      → LvlR.lab (sndᵉ (fstᵉ (fstᵉ (cM Γ)))) e01 (fst (R.ψ01 {Γ} w)) v1 ≡ᶠ vw Γ (e01 ⊙ᵉ v1) (res ₑ2 (fstᵉ (cM Γ)) e01 v1 w)
  vla1 Γ w = symᶠ (LvlR.lab-res (sndᵉ (fstᵉ (fstᵉ (cM Γ)))) e01 LR0.id₂ v1 (LvlR.dec (sndᵉ (fstᵉ (cM Γ))) e01 w) reflᶠ)
         ∙ᶠ LvlR.lab-res (sndᵉ (fstᵉ (fstᵉ (cM Γ)))) e01 v1 id₁ (LvlR.dec (sndᵉ (fstᵉ (cM Γ))) e01 w) reflᶠ
         ∙ᶠ apᶠ (λ s → LvlR.lab (sndᵉ (fstᵉ (fstᵉ (cM Γ)))) (e01 ⊙ᵉ v1) s id₁) (symᶠ (LvlR.dec-res (sndᵉ (fstᵉ (cM Γ))) e01 v1 w))

  vlb0 : (Γ : Cx) (w : CS ₑ2 (fstᵉ (cM Γ)) e02)
      → LvlR.lab (sndᵉ (fstᵉ (fstᵉ (cM Γ)))) e02 (fst (R.ψ02 {Γ} w)) v0 ≡ᶠ vw Γ (e02 ⊙ᵉ v0) (res ₑ2 (fstᵉ (cM Γ)) e02 v0 w)
  vlb0 Γ w = symᶠ (LvlR.lab-res (sndᵉ (fstᵉ (fstᵉ (cM Γ)))) e02 LR0.id₂ v0 (LvlR.dec (sndᵉ (fstᵉ (cM Γ))) e02 w) reflᶠ)
         ∙ᶠ LvlR.lab-res (sndᵉ (fstᵉ (fstᵉ (cM Γ)))) e02 v0 id₁ (LvlR.dec (sndᵉ (fstᵉ (cM Γ))) e02 w) reflᶠ
         ∙ᶠ apᶠ (λ s → LvlR.lab (sndᵉ (fstᵉ (fstᵉ (cM Γ)))) (e02 ⊙ᵉ v0) s id₁) (symᶠ (LvlR.dec-res (sndᵉ (fstᵉ (cM Γ))) e02 v0 w))

  vlb1 : (Γ : Cx) (w : CS ₑ2 (fstᵉ (cM Γ)) e02)
      → LvlR.lab (sndᵉ (fstᵉ (fstᵉ (cM Γ)))) e02 (fst (R.ψ02 {Γ} w)) v1 ≡ᶠ vw Γ (e02 ⊙ᵉ v1) (res ₑ2 (fstᵉ (cM Γ)) e02 v1 w)
  vlb1 Γ w = symᶠ (LvlR.lab-res (sndᵉ (fstᵉ (fstᵉ (cM Γ)))) e02 LR0.id₂ v1 (LvlR.dec (sndᵉ (fstᵉ (cM Γ))) e02 w) reflᶠ)
         ∙ᶠ LvlR.lab-res (sndᵉ (fstᵉ (fstᵉ (cM Γ)))) e02 v1 id₁ (LvlR.dec (sndᵉ (fstᵉ (cM Γ))) e02 w) reflᶠ
         ∙ᶠ apᶠ (λ s → LvlR.lab (sndᵉ (fstᵉ (fstᵉ (cM Γ)))) (e02 ⊙ᵉ v1) s id₁) (symᶠ (LvlR.dec-res (sndᵉ (fstᵉ (cM Γ))) e02 v1 w))

  vlc0 : (Γ : Cx) (w : CS ₑ2 (fstᵉ (cM Γ)) e12)
      → LvlR.lab (sndᵉ (fstᵉ (fstᵉ (cM Γ)))) e12 (fst (R.ψ12 {Γ} w)) v0 ≡ᶠ vw Γ (e12 ⊙ᵉ v0) (res ₑ2 (fstᵉ (cM Γ)) e12 v0 w)
  vlc0 Γ w = symᶠ (LvlR.lab-res (sndᵉ (fstᵉ (fstᵉ (cM Γ)))) e12 LR0.id₂ v0 (LvlR.dec (sndᵉ (fstᵉ (cM Γ))) e12 w) reflᶠ)
         ∙ᶠ LvlR.lab-res (sndᵉ (fstᵉ (fstᵉ (cM Γ)))) e12 v0 id₁ (LvlR.dec (sndᵉ (fstᵉ (cM Γ))) e12 w) reflᶠ
         ∙ᶠ apᶠ (λ s → LvlR.lab (sndᵉ (fstᵉ (fstᵉ (cM Γ)))) (e12 ⊙ᵉ v0) s id₁) (symᶠ (LvlR.dec-res (sndᵉ (fstᵉ (cM Γ))) e12 v0 w))

  vlc1 : (Γ : Cx) (w : CS ₑ2 (fstᵉ (cM Γ)) e12)
      → LvlR.lab (sndᵉ (fstᵉ (fstᵉ (cM Γ)))) e12 (fst (R.ψ12 {Γ} w)) v1 ≡ᶠ vw Γ (e12 ⊙ᵉ v1) (res ₑ2 (fstᵉ (cM Γ)) e12 v1 w)
  vlc1 Γ w = symᶠ (LvlR.lab-res (sndᵉ (fstᵉ (fstᵉ (cM Γ)))) e12 LR0.id₂ v1 (LvlR.dec (sndᵉ (fstᵉ (cM Γ))) e12 w) reflᶠ)
         ∙ᶠ LvlR.lab-res (sndᵉ (fstᵉ (fstᵉ (cM Γ)))) e12 v1 id₁ (LvlR.dec (sndᵉ (fstᵉ (cM Γ))) e12 w) reflᶠ
         ∙ᶠ apᶠ (λ s → LvlR.lab (sndᵉ (fstᵉ (fstᵉ (cM Γ)))) (e12 ⊙ᵉ v1) s id₁) (symᶠ (LvlR.dec-res (sndᵉ (fstᵉ (cM Γ))) e12 v1 w))

  ν0 : {Γ : Cx} → FLC Γ → CS ₑ2 (fstᵉ (cM Γ)) (e01 ⊙ᵉ v0) → c₁ Γ
  ν0 {Γ} C u = coeᶠ (E01.c0₁ (c01 C)) (vw Γ (e01 ⊙ᵉ v0) u)

  ν2 : {Γ : Cx} → FLC Γ → CS ₑ2 (fstᵉ (cM Γ)) (e01 ⊙ᵉ v1) → c₂ Γ
  ν2 {Γ} C u = coeᶠ (E01.c0₂ (c01 C)) (vw Γ (e01 ⊙ᵉ v1) u)

  ν3 : {Γ : Cx} → FLC Γ → CS ₑ2 (fstᵉ (cM Γ)) (e12 ⊙ᵉ v1) → c₃ Γ
  ν3 {Γ} C u = coeᶠ (E12.c0₂ (c12 C)) (vw Γ (e12 ⊙ᵉ v1) u)

  -- the six agreements

  va0 : {Γ : Cx} (C : FLC Γ) (w : CS ₑ2 (fstᵉ (cM Γ)) e01) → R.HG.a0 {Γ} C (R.ψ01 {Γ} w) ≡ᶠ ν0 {Γ} C (res ₑ2 (fstᵉ (cM Γ)) e01 v0 w)
  va0 {Γ} C w = apᶠ (coeᶠ (E01.c0₁ (c01 C))) (vla0 Γ w)

  va1 : {Γ : Cx} (C : FLC Γ) (w : CS ₑ2 (fstᵉ (cM Γ)) e01) → R.HG.a1 {Γ} C (R.ψ01 {Γ} w) ≡ᶠ ν2 {Γ} C (res ₑ2 (fstᵉ (cM Γ)) e01 v1 w)
  va1 {Γ} C w = apᶠ (coeᶠ (E01.c0₂ (c01 C))) (vla1 Γ w)

  vb0 : {Γ : Cx} (C : FLC Γ) (w : CS ₑ2 (fstᵉ (cM Γ)) e02) → R.HG.b0 {Γ} C (R.ψ02 {Γ} w) ≡ᶠ ν0 {Γ} C (res ₑ2 (fstᵉ (cM Γ)) e02 v0 w)
  vb0 {Γ} C w = apᶠ (coeᶠ (E01.c0₁ (c01 C))) (vlb0 Γ w)

  vb1 : {Γ : Cx} (C : FLC Γ) (w : CS ₑ2 (fstᵉ (cM Γ)) e02) → R.HG.b1 {Γ} C (R.ψ02 {Γ} w) ≡ᶠ ν3 {Γ} C (res ₑ2 (fstᵉ (cM Γ)) e02 v1 w)
  vb1 {Γ} C w = apᶠ (coeᶠ (E12.c0₂ (c12 C))) (vlb1 Γ w)

  vc0 : {Γ : Cx} (C : FLC Γ) (w : CS ₑ2 (fstᵉ (cM Γ)) e12) → R.HG.c0 {Γ} C (R.ψ12 {Γ} w) ≡ᶠ ν2 {Γ} C (res ₑ2 (fstᵉ (cM Γ)) e12 v0 w)
  vc0 {Γ} C w = apᶠ (coeᶠ (E01.c0₂ (c01 C))) (vlc0 Γ w)

  vc1 : {Γ : Cx} (C : FLC Γ) (w : CS ₑ2 (fstᵉ (cM Γ)) e12) → R.HG.c1 {Γ} C (R.ψ12 {Γ} w) ≡ᶠ ν3 {Γ} C (res ₑ2 (fstᵉ (cM Γ)) e12 v1 w)
  vc1 {Γ} C w = apᶠ (coeᶠ (E12.c0₂ (c12 C))) (vlc1 Γ w)

  -- through the bridge

  νB0 : (Γ : Con) → FLC (R1.CxOf ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ)) → R.BsTy Γ (e01 ⊙ᵉ v0) → c₁ (R1.CxOf ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ))
  νB0 Γ C u = ν0 {(R1.CxOf ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ))} C (TS1.SecD.trS₂ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.H₃w ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (C5D.realSec ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Γ (e01 ⊙ᵉ v0) u)

  νB2 : (Γ : Con) → FLC (R1.CxOf ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ)) → R.BsTy Γ (e01 ⊙ᵉ v1) → c₂ (R1.CxOf ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ))
  νB2 Γ C u = ν2 {(R1.CxOf ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ))} C (TS1.SecD.trS₂ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.H₃w ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (C5D.realSec ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Γ (e01 ⊙ᵉ v1) u)

  νB3 : (Γ : Con) → FLC (R1.CxOf ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ)) → R.BsTy Γ (e12 ⊙ᵉ v1) → c₃ (R1.CxOf ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ))
  νB3 Γ C u = ν3 {(R1.CxOf ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ))} C (TS1.SecD.trS₂ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.H₃w ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (C5D.realSec ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Γ (e12 ⊙ᵉ v1) u)

  vBa0 : (Γ : Con) (C : FLC (R1.CxOf ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ))) (u : R.BsTy Γ e01) → R.HG.a0 {(R1.CxOf ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ))} C (R.ψB01 Γ u) ≡ᶠ νB0 Γ C (R.resB Γ e01 v0 u)
  vBa0 Γ C u = va0 {(R1.CxOf ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ))} C (TS1.SecD.trS₂ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.H₃w ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (C5D.realSec ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Γ e01 u) ∙ᶠ apᶠ (ν0 {(R1.CxOf ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ))} C) (LR0.SR.trS₂-res (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.H₃w ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (C5D.realSec ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Γ e01 v0 u)

  vBa1 : (Γ : Con) (C : FLC (R1.CxOf ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ))) (u : R.BsTy Γ e01) → R.HG.a1 {(R1.CxOf ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ))} C (R.ψB01 Γ u) ≡ᶠ νB2 Γ C (R.resB Γ e01 v1 u)
  vBa1 Γ C u = va1 {(R1.CxOf ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ))} C (TS1.SecD.trS₂ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.H₃w ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (C5D.realSec ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Γ e01 u) ∙ᶠ apᶠ (ν2 {(R1.CxOf ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ))} C) (LR0.SR.trS₂-res (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.H₃w ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (C5D.realSec ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Γ e01 v1 u)

  vBb0 : (Γ : Con) (C : FLC (R1.CxOf ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ))) (u : R.BsTy Γ e02) → R.HG.b0 {(R1.CxOf ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ))} C (R.ψB02 Γ u) ≡ᶠ νB0 Γ C (R.resB Γ e02 v0 u)
  vBb0 Γ C u = vb0 {(R1.CxOf ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ))} C (TS1.SecD.trS₂ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.H₃w ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (C5D.realSec ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Γ e02 u) ∙ᶠ apᶠ (ν0 {(R1.CxOf ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ))} C) (LR0.SR.trS₂-res (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.H₃w ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (C5D.realSec ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Γ e02 v0 u)

  vBb1 : (Γ : Con) (C : FLC (R1.CxOf ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ))) (u : R.BsTy Γ e02) → R.HG.b1 {(R1.CxOf ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ))} C (R.ψB02 Γ u) ≡ᶠ νB3 Γ C (R.resB Γ e02 v1 u)
  vBb1 Γ C u = vb1 {(R1.CxOf ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ))} C (TS1.SecD.trS₂ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.H₃w ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (C5D.realSec ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Γ e02 u) ∙ᶠ apᶠ (ν3 {(R1.CxOf ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ))} C) (LR0.SR.trS₂-res (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.H₃w ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (C5D.realSec ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Γ e02 v1 u)

  vBc0 : (Γ : Con) (C : FLC (R1.CxOf ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ))) (u : R.BsTy Γ e12) → R.HG.c0 {(R1.CxOf ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ))} C (R.ψB12 Γ u) ≡ᶠ νB2 Γ C (R.resB Γ e12 v0 u)
  vBc0 Γ C u = vc0 {(R1.CxOf ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ))} C (TS1.SecD.trS₂ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.H₃w ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (C5D.realSec ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Γ e12 u) ∙ᶠ apᶠ (ν2 {(R1.CxOf ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ))} C) (LR0.SR.trS₂-res (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.H₃w ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (C5D.realSec ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Γ e12 v0 u)

  vBc1 : (Γ : Con) (C : FLC (R1.CxOf ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ))) (u : R.BsTy Γ e12) → R.HG.c1 {(R1.CxOf ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ))} C (R.ψB12 Γ u) ≡ᶠ νB3 Γ C (R.resB Γ e12 v1 u)
  vBc1 Γ C u = vc1 {(R1.CxOf ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ))} C (TS1.SecD.trS₂ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.H₃w ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (C5D.realSec ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Γ e12 u) ∙ᶠ apᶠ (ν3 {(R1.CxOf ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ))} C) (LR0.SR.trS₂-res (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.H₃w ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (C5D.realSec ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Γ e12 v1 u)

  ----------------------------------------------------------------------
  -- HG.F at strongly-IsO vertex paths.

  Fiso : {Γ : Cx} (C : FLC Γ) (d01 : R.D01 Γ) (d02 : R.D02 Γ) (d12 : R.D12 Γ)
         {k0 : R.HG.b0 {Γ} C d02 ≡ R.HG.a0 {Γ} C d01} {k2 : R.HG.a1 {Γ} C d01 ≡ R.HG.c0 {Γ} C d12} {k3 : R.HG.b1 {Γ} C d02 ≡ R.HG.c1 {Γ} C d12}
         (i0 : IsOs k0) (i2 : IsOs k2) (i3 : IsOs k3)
       → R.HG.F {Γ} C (d01 , d02 , d12 , inn (IsOs.oP i0) , inn (IsOs.oP i2) , inn (IsOs.oP i3)) ≡ᶠ R.HG.F {Γ} C (d01 , d02 , d12 , k0 , k2 , k3)
  Fiso C d01 d02 d12 (isos P0 reflᶠ) (isos P2 reflᶠ) (isos P3 reflᶠ) = reflᶠ
