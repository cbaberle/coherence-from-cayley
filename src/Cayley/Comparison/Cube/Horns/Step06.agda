{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- At the edges {2,3} and {0,3}, the values read back over an extended
-- context have new components that are coercions of the closure's labels.
--
-- This is Step01 at the other two edges of the third face, at arbitrary
-- data.
--
-- For υ = e12 (the edge {2,3}: Links.Step03.L's ψ12, HG's c0, c1, eC) and
-- υ = e02 (the edge {0,3}: ψ02, HG's b0, b1, eB):
--
--   ψυv0, ψυv1, ψυe     the new components of an edge closure's datum at
--                 Γ ▷ˢ A are coercions of the closure's own labels
--                 (dlab; the edge label on the nose);
--   ψBυv0, ψBυv1, ψBυe  the same through the bridge (Links.Step03's ψB,
--                 Horns.Step01's SRl);
--   ψAυv0, ψAυv1, ψAυe  and after HG's vertex and edge values
--                 (Step01's sndΣC, the paths and families written out).
------------------------------------------------------------------------

module Cayley.Comparison.Cube.Horns.Step06 where

open import Cayley.Foundations.Prelude hiding (id ; _∘_)
open import Cayley.Comparison.DependentSide.Tower using (reflᶠ ; coeᶠ)
open import Cayley.Comparison.Model.OuterSigma using (fstᵉ)
open import Cayley.Comparison.Model.Contexts using (CS)
open import Cayley.Comparison.Model.Nerve.Base using (module NvIx)
open NvIx using (e02 ; e12)
open import Cayley.Comparison.Model.Nerve.Coercions using (TlmTy)
open import Cayley.Comparison.Model.Letters.Base using (ₑ2)
open import Cayley.Comparison.Naturality.Triangles.Generic using (Tri)
open import Cayley.Comparison.Model.Triangle.Generic using (ΣC ; ≅fst ; ≅snd ; coe≅)
open import Cayley.Comparison.Model.Reindexing using (CoeOf ; cmk ; c-∘ ; c-inv ; dlab-c)
open import Cayley.Comparison.Model.Letters.TriangleComposition.Step05 using (module C5D)
open import Cayley.Comparison.Model.Letters.TriangleComposition.Main using (module C6T)
open import Cayley.Comparison.Model.Triangle.Model using (module Md)
open import Cayley.Correctness.Syntax.Base using (module Syntax)
open import Cayley.Comparison.Cube.Readings.Step03 using (module R1)
import Cayley.Comparison.Cube.Readings.Step17 as TS1
open Syntax using (Con ; Ty ; _▷_)
open import Cayley.Comparison.Model.Triangle.Statement using (module FL2)
import Cayley.Comparison.Cube.Links.Step03 as LR0
import Cayley.Comparison.Cube.Horns.Step01 as G0g

module FLR {Ob₁ Ob₂ Ob₃ : Set} (ι₁ : Ob₁ → Ob₂) (ι₂ : Ob₂ → Ob₃)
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
  open LR0.L ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm using (ψ12 ; ψB12 ; ψ02 ; ψB02 ; BsTy ; module HG)

  tyOf : {Γ : Cx} {A : TyS Γ} → FLT A → TyS Γ
  tyOf {A = A} _ = A

  ----------------------------------------------------------------------
  -- the edge e12

  module _ {Γ : Cx} (A : TyS Γ) (w : CS ₑ2 (fstᵉ (cM (Γ ▷ˢ A))) e12) where

    ψ12v0 : CoeOf (snd (E12.lb₁ (π12 (Γ ▷ˢ A)) (fst (ψ12 {Γ ▷ˢ A} w)))) (fst (snd (fst (snd w))))
    ψ12v0 = dlab-c _ _ _ _ _ _ _ _ _ _

    ψ12v1 : CoeOf (snd (E12.lb₂ (π12 (Γ ▷ˢ A)) (fst (ψ12 {Γ ▷ˢ A} w)))) (fst (snd (snd (fst (snd w)))))
    ψ12v1 = dlab-c _ _ _ _ _ _ _ _ _ _

    ψ12e : CoeOf (snd (snd (ψ12 {Γ ▷ˢ A} w))) (fst (fst (snd (snd w))))
    ψ12e = cmk reflᶠ reflᶠ

  module _ (Γ : Con) (A : Ty Γ) (u : BsTy (Γ ▷ A) e12) where

    ψB12v0 : CoeOf (snd (E12.lb₁ (π12 ((R1.CxOf ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ)) ▷ˢ (tyOf (C6T.flT₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm A)))) (fst (ψB12 (Γ ▷ A) u)))) (fst (snd (fst (snd u))))
    ψB12v0 = c-∘ (ψ12v0 {(R1.CxOf ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ))} (tyOf (C6T.flT₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm A)) (TS1.SecD.trS₂ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.H₃w ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (C5D.realSec ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Γ ▷ A) e12 u)) (G0g.SRl.trV0 (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.H₃w ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (C5D.realSec ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Γ A e12 u)

    ψB12v1 : CoeOf (snd (E12.lb₂ (π12 ((R1.CxOf ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ)) ▷ˢ (tyOf (C6T.flT₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm A)))) (fst (ψB12 (Γ ▷ A) u)))) (fst (snd (snd (fst (snd u)))))
    ψB12v1 = c-∘ (ψ12v1 {(R1.CxOf ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ))} (tyOf (C6T.flT₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm A)) (TS1.SecD.trS₂ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.H₃w ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (C5D.realSec ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Γ ▷ A) e12 u)) (G0g.SRl.trV1 (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.H₃w ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (C5D.realSec ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Γ A e12 u)

    ψB12e : CoeOf (snd (snd (ψB12 (Γ ▷ A) u))) (fst (fst (snd (snd u))))
    ψB12e = c-∘ (ψ12e {(R1.CxOf ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ))} (tyOf (C6T.flT₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm A)) (TS1.SecD.trS₂ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.H₃w ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (C5D.realSec ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Γ ▷ A) e12 u)) (G0g.SRl.trE (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.H₃w ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (C5D.realSec ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Γ A e12 u)

    ψA12v0 : CoeOf (fst (snd (fst (snd u)))) (snd (HG.c0 {(R1.CxOf ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm (Γ ▷ A)))} (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm (Γ ▷ A)) (ψB12 (Γ ▷ A) u)))
    ψA12v0 = c-∘ (c-inv ψB12v0) (G0g.sndΣC (E01.c0₂ (c01 (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ))) (E01.t0₂ (t01 (C6T.flT₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm A))) (E12.lb₁ (π12 ((R1.CxOf ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ)) ▷ˢ (tyOf (C6T.flT₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm A)))) (fst (ψB12 (Γ ▷ A) u))))

    ψA12v1 : CoeOf (fst (snd (snd (fst (snd u))))) (snd (HG.c1 {(R1.CxOf ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm (Γ ▷ A)))} (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm (Γ ▷ A)) (ψB12 (Γ ▷ A) u)))
    ψA12v1 = c-∘ (c-inv ψB12v1) (G0g.sndΣC (E12.c0₂ (c12 (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ))) (E12.t0₂ (t12 (C6T.flT₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm A))) (E12.lb₂ (π12 ((R1.CxOf ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ)) ▷ˢ (tyOf (C6T.flT₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm A)))) (fst (ψB12 (Γ ▷ A) u))))

    ψA12e : CoeOf (fst (fst (snd (snd u)))) (snd (HG.eC {(R1.CxOf ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm (Γ ▷ A)))} (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm (Γ ▷ A)) (ψB12 (Γ ▷ A) u)))
    ψA12e = c-∘ (c-inv ψB12e) (G0g.sndΣC (E12.c1 (c12 (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ)) (fst (fst (ψB12 (Γ ▷ A) u))) (fst (coeᶠ (ΣC (E01.c0₂ (c01 (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ))) (E01.t0₂ (t01 (C6T.flT₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm A)))) (E12.lb₁ (π12 ((R1.CxOf ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ)) ▷ˢ (tyOf (C6T.flT₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm A)))) (fst (ψB12 (Γ ▷ A) u))))) (fst (coeᶠ (ΣC (E12.c0₂ (c12 (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ))) (E12.t0₂ (t12 (C6T.flT₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm A)))) (E12.lb₂ (π12 ((R1.CxOf ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ)) ▷ˢ (tyOf (C6T.flT₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm A)))) (fst (ψB12 (Γ ▷ A) u))))) (≅fst (E12.c0₁ (c12 (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ))) (E12.t0₁ (t12 (C6T.flT₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm A))) (coe≅ (ΣC (E01.c0₂ (c01 (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ))) (E01.t0₂ (t01 (C6T.flT₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm A)))) (E12.lb₁ (π12 ((R1.CxOf ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ)) ▷ˢ (tyOf (C6T.flT₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm A)))) (fst (ψB12 (Γ ▷ A) u))))) (≅fst (E12.c0₂ (c12 (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ))) (E12.t0₂ (t12 (C6T.flT₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm A))) (coe≅ (ΣC (E12.c0₂ (c12 (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ))) (E12.t0₂ (t12 (C6T.flT₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm A)))) (E12.lb₂ (π12 ((R1.CxOf ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ)) ▷ˢ (tyOf (C6T.flT₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm A)))) (fst (ψB12 (Γ ▷ A) u)))))) (λ x γᵣ rx → E12.t1 (t12 (C6T.flT₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm A)) (fst (fst (ψB12 (Γ ▷ A) u))) x (fst (snd (snd (fst (ψB12 (Γ ▷ A) u))))) (fst (snd (snd (snd (fst (ψB12 (Γ ▷ A) u)))))) γᵣ (snd (coeᶠ (ΣC (E01.c0₂ (c01 (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ))) (E01.t0₂ (t01 (C6T.flT₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm A)))) (E12.lb₁ (π12 ((R1.CxOf ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ)) ▷ˢ (tyOf (C6T.flT₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm A)))) (fst (ψB12 (Γ ▷ A) u))))) (snd (coeᶠ (ΣC (E12.c0₂ (c12 (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ))) (E12.t0₂ (t12 (C6T.flT₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm A)))) (E12.lb₂ (π12 ((R1.CxOf ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ)) ▷ˢ (tyOf (C6T.flT₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm A)))) (fst (ψB12 (Γ ▷ A) u))))) (≅fst (E12.c0₁ (c12 (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ))) (E12.t0₁ (t12 (C6T.flT₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm A))) (coe≅ (ΣC (E01.c0₂ (c01 (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ))) (E01.t0₂ (t01 (C6T.flT₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm A)))) (E12.lb₁ (π12 ((R1.CxOf ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ)) ▷ˢ (tyOf (C6T.flT₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm A)))) (fst (ψB12 (Γ ▷ A) u))))) (≅fst (E12.c0₂ (c12 (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ))) (E12.t0₂ (t12 (C6T.flT₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm A))) (coe≅ (ΣC (E12.c0₂ (c12 (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ))) (E12.t0₂ (t12 (C6T.flT₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm A)))) (E12.lb₂ (π12 ((R1.CxOf ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ)) ▷ˢ (tyOf (C6T.flT₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm A)))) (fst (ψB12 (Γ ▷ A) u))))) rx (≅snd (E12.c0₁ (c12 (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ))) (E12.t0₁ (t12 (C6T.flT₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm A))) (coe≅ (ΣC (E01.c0₂ (c01 (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ))) (E01.t0₂ (t01 (C6T.flT₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm A)))) (E12.lb₁ (π12 ((R1.CxOf ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ)) ▷ˢ (tyOf (C6T.flT₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm A)))) (fst (ψB12 (Γ ▷ A) u))))) (≅snd (E12.c0₂ (c12 (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ))) (E12.t0₂ (t12 (C6T.flT₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm A))) (coe≅ (ΣC (E12.c0₂ (c12 (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ))) (E12.t0₂ (t12 (C6T.flT₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm A)))) (E12.lb₂ (π12 ((R1.CxOf ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ)) ▷ˢ (tyOf (C6T.flT₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm A)))) (fst (ψB12 (Γ ▷ A) u)))))) (snd (ψB12 (Γ ▷ A) u)))

  ----------------------------------------------------------------------
  -- the edge e02

  module _ {Γ : Cx} (A : TyS Γ) (w : CS ₑ2 (fstᵉ (cM (Γ ▷ˢ A))) e02) where

    ψ02v0 : CoeOf (snd (E02.lb₁ (π02 (Γ ▷ˢ A)) (fst (ψ02 {Γ ▷ˢ A} w)))) (fst (snd (fst (snd w))))
    ψ02v0 = dlab-c _ _ _ _ _ _ _ _ _ _

    ψ02v1 : CoeOf (snd (E02.lb₂ (π02 (Γ ▷ˢ A)) (fst (ψ02 {Γ ▷ˢ A} w)))) (fst (snd (snd (fst (snd w)))))
    ψ02v1 = dlab-c _ _ _ _ _ _ _ _ _ _

    ψ02e : CoeOf (snd (snd (ψ02 {Γ ▷ˢ A} w))) (fst (fst (snd (snd w))))
    ψ02e = cmk reflᶠ reflᶠ

  module _ (Γ : Con) (A : Ty Γ) (u : BsTy (Γ ▷ A) e02) where

    ψB02v0 : CoeOf (snd (E02.lb₁ (π02 ((R1.CxOf ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ)) ▷ˢ (tyOf (C6T.flT₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm A)))) (fst (ψB02 (Γ ▷ A) u)))) (fst (snd (fst (snd u))))
    ψB02v0 = c-∘ (ψ02v0 {(R1.CxOf ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ))} (tyOf (C6T.flT₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm A)) (TS1.SecD.trS₂ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.H₃w ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (C5D.realSec ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Γ ▷ A) e02 u)) (G0g.SRl.trV0 (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.H₃w ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (C5D.realSec ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Γ A e02 u)

    ψB02v1 : CoeOf (snd (E02.lb₂ (π02 ((R1.CxOf ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ)) ▷ˢ (tyOf (C6T.flT₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm A)))) (fst (ψB02 (Γ ▷ A) u)))) (fst (snd (snd (fst (snd u)))))
    ψB02v1 = c-∘ (ψ02v1 {(R1.CxOf ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ))} (tyOf (C6T.flT₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm A)) (TS1.SecD.trS₂ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.H₃w ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (C5D.realSec ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Γ ▷ A) e02 u)) (G0g.SRl.trV1 (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.H₃w ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (C5D.realSec ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Γ A e02 u)

    ψB02e : CoeOf (snd (snd (ψB02 (Γ ▷ A) u))) (fst (fst (snd (snd u))))
    ψB02e = c-∘ (ψ02e {(R1.CxOf ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ))} (tyOf (C6T.flT₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm A)) (TS1.SecD.trS₂ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.H₃w ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (C5D.realSec ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Γ ▷ A) e02 u)) (G0g.SRl.trE (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.H₃w ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (C5D.realSec ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Γ A e02 u)

    ψA02v0 : CoeOf (fst (snd (fst (snd u)))) (snd (HG.b0 {(R1.CxOf ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm (Γ ▷ A)))} (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm (Γ ▷ A)) (ψB02 (Γ ▷ A) u)))
    ψA02v0 = c-∘ (c-inv ψB02v0) (G0g.sndΣC (E01.c0₁ (c01 (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ))) (E01.t0₁ (t01 (C6T.flT₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm A))) (E02.lb₁ (π02 ((R1.CxOf ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ)) ▷ˢ (tyOf (C6T.flT₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm A)))) (fst (ψB02 (Γ ▷ A) u))))

    ψA02v1 : CoeOf (fst (snd (snd (fst (snd u))))) (snd (HG.b1 {(R1.CxOf ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm (Γ ▷ A)))} (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm (Γ ▷ A)) (ψB02 (Γ ▷ A) u)))
    ψA02v1 = c-∘ (c-inv ψB02v1) (G0g.sndΣC (E12.c0₂ (c12 (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ))) (E12.t0₂ (t12 (C6T.flT₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm A))) (E02.lb₂ (π02 ((R1.CxOf ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ)) ▷ˢ (tyOf (C6T.flT₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm A)))) (fst (ψB02 (Γ ▷ A) u))))

    ψA02e : CoeOf (fst (fst (snd (snd u)))) (snd (HG.eB {(R1.CxOf ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm (Γ ▷ A)))} (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm (Γ ▷ A)) (ψB02 (Γ ▷ A) u)))
    ψA02e = c-∘ (c-inv ψB02e) (G0g.sndΣC (E02.c1 (c02 (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ)) (fst (fst (ψB02 (Γ ▷ A) u))) (fst (coeᶠ (ΣC (E01.c0₁ (c01 (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ))) (E01.t0₁ (t01 (C6T.flT₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm A)))) (E02.lb₁ (π02 ((R1.CxOf ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ)) ▷ˢ (tyOf (C6T.flT₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm A)))) (fst (ψB02 (Γ ▷ A) u))))) (fst (coeᶠ (ΣC (E12.c0₂ (c12 (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ))) (E12.t0₂ (t12 (C6T.flT₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm A)))) (E02.lb₂ (π02 ((R1.CxOf ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ)) ▷ˢ (tyOf (C6T.flT₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm A)))) (fst (ψB02 (Γ ▷ A) u))))) (≅fst (E02.c0₁ (c02 (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ))) (E02.t0₁ (t02 (C6T.flT₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm A))) (coe≅ (ΣC (E01.c0₁ (c01 (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ))) (E01.t0₁ (t01 (C6T.flT₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm A)))) (E02.lb₁ (π02 ((R1.CxOf ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ)) ▷ˢ (tyOf (C6T.flT₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm A)))) (fst (ψB02 (Γ ▷ A) u))))) (≅fst (E02.c0₂ (c02 (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ))) (E02.t0₂ (t02 (C6T.flT₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm A))) (coe≅ (ΣC (E12.c0₂ (c12 (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ))) (E12.t0₂ (t12 (C6T.flT₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm A)))) (E02.lb₂ (π02 ((R1.CxOf ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ)) ▷ˢ (tyOf (C6T.flT₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm A)))) (fst (ψB02 (Γ ▷ A) u)))))) (λ x γᵣ rx → E02.t1 (t02 (C6T.flT₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm A)) (fst (fst (ψB02 (Γ ▷ A) u))) x (fst (snd (snd (fst (ψB02 (Γ ▷ A) u))))) (fst (snd (snd (snd (fst (ψB02 (Γ ▷ A) u)))))) γᵣ (snd (coeᶠ (ΣC (E01.c0₁ (c01 (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ))) (E01.t0₁ (t01 (C6T.flT₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm A)))) (E02.lb₁ (π02 ((R1.CxOf ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ)) ▷ˢ (tyOf (C6T.flT₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm A)))) (fst (ψB02 (Γ ▷ A) u))))) (snd (coeᶠ (ΣC (E12.c0₂ (c12 (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ))) (E12.t0₂ (t12 (C6T.flT₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm A)))) (E02.lb₂ (π02 ((R1.CxOf ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ)) ▷ˢ (tyOf (C6T.flT₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm A)))) (fst (ψB02 (Γ ▷ A) u))))) (≅fst (E02.c0₁ (c02 (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ))) (E02.t0₁ (t02 (C6T.flT₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm A))) (coe≅ (ΣC (E01.c0₁ (c01 (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ))) (E01.t0₁ (t01 (C6T.flT₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm A)))) (E02.lb₁ (π02 ((R1.CxOf ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ)) ▷ˢ (tyOf (C6T.flT₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm A)))) (fst (ψB02 (Γ ▷ A) u))))) (≅fst (E02.c0₂ (c02 (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ))) (E02.t0₂ (t02 (C6T.flT₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm A))) (coe≅ (ΣC (E12.c0₂ (c12 (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ))) (E12.t0₂ (t12 (C6T.flT₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm A)))) (E02.lb₂ (π02 ((R1.CxOf ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ)) ▷ˢ (tyOf (C6T.flT₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm A)))) (fst (ψB02 (Γ ▷ A) u))))) rx (≅snd (E02.c0₁ (c02 (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ))) (E02.t0₁ (t02 (C6T.flT₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm A))) (coe≅ (ΣC (E01.c0₁ (c01 (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ))) (E01.t0₁ (t01 (C6T.flT₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm A)))) (E02.lb₁ (π02 ((R1.CxOf ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ)) ▷ˢ (tyOf (C6T.flT₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm A)))) (fst (ψB02 (Γ ▷ A) u))))) (≅snd (E02.c0₂ (c02 (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ))) (E02.t0₂ (t02 (C6T.flT₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm A))) (coe≅ (ΣC (E12.c0₂ (c12 (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ))) (E12.t0₂ (t12 (C6T.flT₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm A)))) (E02.lb₂ (π02 ((R1.CxOf ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ)) ▷ˢ (tyOf (C6T.flT₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm A)))) (fst (ψB02 (Γ ▷ A) u)))))) (snd (ψB02 (Γ ▷ A) u)))
