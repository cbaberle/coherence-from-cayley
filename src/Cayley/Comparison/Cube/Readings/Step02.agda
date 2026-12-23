{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- The top cell of a closure, over an extended context, is a cell of the
-- ternary naturality relation, over data that do not mention that cell.
--
-- This is the opposite direction to Step01's builder.  The other labels of
-- the closure are read first, and the top cell is then read over the values
-- that they give.
--
-- At a full closure S : CS 3 (Γ ▷ A) σ₂ of FL₂'s model, with context
-- closure sc := fst S, lower part s := dec sc, type boundary q := fst
-- (snd S) and top label topL S (the type half of the top label at σ₂):
--
--   rdT C T S R X V   FL₂'s triangle clause t2 at the restriction along
--                 σ₂ (Readings.Step01's IdR, IdD), given the context's
--                 related labels R, X and the boundary's V, for any
--                 naturality data γ…, b… they relate to: the top label as a
--                 cell of the ternary relation at that boundary;
--   Self, SelfT   the self-reading (Readings.Step01.Lyr backwards): the
--                 NatTri data a context closure's labels read as (g₁ … gᵀ,
--                 with R°, X° by construction), and a type boundary's
--                 (b₁ … b₁₃, V°) relative to any related context data;
--   CRtr, VRtr    the relations along outer paths of the lower data (J);
--   Core          the reading of S's top label at its own context's
--                 self-reading and at a type boundary q° read off a
--                 second lower part along an outer path P, so that the
--                 boundary does not mention S's top.
------------------------------------------------------------------------

module Cayley.Comparison.Cube.Readings.Step02 where

open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
open import Agda.Builtin.Unit
open import Cayley.Comparison.DependentSide.Tower using (_≡ᶠ_ ; reflᶠ ; coeᶠ ; Thᵉ)
open import Cayley.Comparison.Model.OuterSigma using (fstᵉ ; sndᵉ)
open import Cayley.Comparison.Model.Contexts using (CS ; dres ; module LvlR)
open import Cayley.Comparison.Model.Nerve.Base using (module NvIx)
open NvIx
open import Cayley.Comparison.Model.Nerve.Coercions using (TlmTy)
open import Cayley.Comparison.Naturality.Triangles.Generic using (Tri)
open import Cayley.Comparison.Model.Triangle.Generic
open import Cayley.Comparison.Model.Triangle.Model using (v0 ; v1 ; v2 ; σ₂)
open import Cayley.Comparison.Model.Triangle.Statement using (module FL2)
open import Cayley.Comparison.Cube.Readings.Step01 using (module Bd)

module Rd {Ob₁ Ob₂ Ob₃ : Set} (ι₁ : Ob₁ → Ob₂) (ι₂ : Ob₂ → Ob₃)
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
  open Bd ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm using (module IdR ; module IdD)

  -- the parts of a full closure at an extension
  module Parts {Γ : Cx} {A : TyS Γ} (S : CS ₑ3 (cM (Γ ▷ˢ A)) σ₂) where

    sc : CS ₑ3 (cM Γ) σ₂
    sc = fst S

    s : C2s Γ
    s = LvlR.dec (sndᵉ (cM Γ)) σ₂ sc

    q : D2 A s
    q = fst (snd S)

    xc : C2x Γ (IdR.s' {Γ} s)
    xc = LvlR.lab (sndᵉ (cM Γ)) σ₂ sc σ₂

    topL : T2 A (IdR.s' {Γ} s) xc (IdD.q' {Γ} {A} s q)
    topL = snd (LvlR.lab (sndᵉ (cM (Γ ▷ˢ A))) σ₂ S σ₂)

  -- The reading: FL₂'s triangle clause at the restriction along σ₂.
  rdT : {Γ : Cx} {A : TyS Γ} (C : FLC Γ) (T : FLT A) (S : CS ₑ3 (cM (Γ ▷ˢ A)) σ₂)
        {γ₁ : c₁ Γ} {γ₂ : c₂ Γ} {γ₃ : c₃ Γ} {γ₁₂ : c₁₂ Γ γ₁ γ₂} {γ₂₃ : c₂₃ Γ γ₂ γ₃} {γ₁₃ : c₁₃ Γ γ₁ γ₃}
        {γᵀ : cT Γ γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃}
        {b₁ : t₁ A γ₁} {b₂ : t₂ A γ₂} {b₃ : t₃ A γ₃}
        {b₁₂ : t₁₂ A γ₁ γ₂ γ₁₂ b₁ b₂} {b₂₃ : t₂₃ A γ₂ γ₃ γ₂₃ b₂ b₃} {b₁₃ : t₁₃ A γ₁ γ₃ γ₁₃ b₁ b₃}
      → CR Γ (Parts.s {Γ} {A} S) γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃ → Parts.xc {Γ} {A} S ≅ᶠ γᵀ
      → VR A (Parts.s {Γ} {A} S) (Parts.q {Γ} {A} S) b₁ b₂ b₃ b₁₂ b₂₃ b₁₃
      → tT A γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃ γᵀ b₁ b₂ b₃ b₁₂ b₂₃ b₁₃
  rdT {Γ} {A} C T S {γᵀ = γᵀ} R X V =
    coeᶠ (t2 T (IdR.s' {Γ} (Parts.s {Γ} {A} S)) (Parts.xc {Γ} {A} S) (IdD.q' {Γ} {A} (Parts.s {Γ} {A} S) (Parts.q {Γ} {A} S)) γᵀ
             (IdR.CR' {Γ} (Parts.s {Γ} {A} S) R) X (IdD.VR' {Γ} {A} (Parts.s {Γ} {A} S) (Parts.q {Γ} {A} S) V))
         (Parts.topL {Γ} {A} S)

  ----------------------------------------------------------------------
  -- The self-reading: the NatTri data a closure's lower layers read as,
  -- layer by layer (Readings.Step01.Lyr backwards), with their relations by
  -- construction.

  -- a context closure at σ₂
  module Self {Γ : Cx} (C : FLC Γ) (sc : CS ₑ3 (cM Γ) σ₂) where

    s : C2s Γ
    s = LvlR.dec (sndᵉ (cM Γ)) σ₂ sc

    g₁ : c₁ Γ
    g₁ = coeᶠ (E01.c0₁ (c01 C)) (vl Γ s v0)
    g₂ : c₂ Γ
    g₂ = coeᶠ (E01.c0₂ (c01 C)) (vl Γ s v1)
    g₃ : c₃ Γ
    g₃ = coeᶠ (E12.c0₂ (c12 C)) (vl Γ s v2)

    r₁′ : vl Γ s v0 ≅ᶠ g₁
    r₁′ = coe≅ (E01.c0₁ (c01 C)) (vl Γ s v0)
    r₂′ : vl Γ s v1 ≅ᶠ g₂
    r₂′ = coe≅ (E01.c0₂ (c01 C)) (vl Γ s v1)
    r₃′ : vl Γ s v2 ≅ᶠ g₃
    r₃′ = coe≅ (E12.c0₂ (c12 C)) (vl Γ s v2)

    P12 = E01.c1 (c01 C) (rs Γ s e01) g₁ g₂ (ρ01₁ {Γ} {s} r₁′) (ρ01₂ {Γ} {s} r₂′)
    P23 = E12.c1 (c12 C) (rs Γ s e12) g₂ g₃ (ρ12₁ {Γ} {s} r₂′) (ρ12₂ {Γ} {s} r₃′)
    P13 = E02.c1 (c02 C) (rs Γ s e02) g₁ g₃ (ρ02₁ {Γ} {s} r₁′) (ρ02₂ {Γ} {s} r₃′)

    g₁₂ : c₁₂ Γ g₁ g₂
    g₁₂ = coeᶠ P12 (el Γ s e01)
    g₂₃ : c₂₃ Γ g₂ g₃
    g₂₃ = coeᶠ P23 (el Γ s e12)
    g₁₃ : c₁₃ Γ g₁ g₃
    g₁₃ = coeᶠ P13 (el Γ s e02)

    R° : CR Γ s g₁ g₂ g₃ g₁₂ g₂₃ g₁₃
    R° = cr r₁′ r₂′ r₃′ (coe≅ P12 (el Γ s e01)) (coe≅ P23 (el Γ s e12)) (coe≅ P13 (el Γ s e02))

    PT = c2 C (IdR.s' {Γ} s) (IdR.CR' {Γ} s R°)

    gᵀ : cT Γ g₁ g₂ g₃ g₁₂ g₂₃ g₁₃
    gᵀ = coeᶠ PT (LvlR.lab (sndᵉ (cM Γ)) σ₂ sc σ₂)

    X° : LvlR.lab (sndᵉ (cM Γ)) σ₂ sc σ₂ ≅ᶠ gᵀ
    X° = coe≅ PT (LvlR.lab (sndᵉ (cM Γ)) σ₂ sc σ₂)

  -- a type's boundary over a context closure, relative to any related
  -- context data
  module SelfT {Γ : Cx} {A : TyS Γ} (T : FLT A) {s : C2s Γ} (q : D2 A s)
               {γ₁ : c₁ Γ} {γ₂ : c₂ Γ} {γ₃ : c₃ Γ} {γ₁₂ : c₁₂ Γ γ₁ γ₂} {γ₂₃ : c₂₃ Γ γ₂ γ₃} {γ₁₃ : c₁₃ Γ γ₁ γ₃}
               (R : CR Γ s γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃) where

    PV₁ = E01.t0₁ (t01 T) (vl Γ s v0) γ₁ (r₁ R)
    PV₂ = E01.t0₂ (t01 T) (vl Γ s v1) γ₂ (r₂ R)
    PV₃ = E12.t0₂ (t12 T) (vl Γ s v2) γ₃ (r₃ R)

    b₁ : t₁ A γ₁
    b₁ = coeᶠ PV₁ (vv0 {A = A} q)
    b₂ : t₂ A γ₂
    b₂ = coeᶠ PV₂ (vv1 {A = A} q)
    b₃ : t₃ A γ₃
    b₃ = coeᶠ PV₃ (vv2 {A = A} q)

    u₁′ = coe≅ PV₁ (vv0 {A = A} q)
    u₂′ = coe≅ PV₂ (vv1 {A = A} q)
    u₃′ = coe≅ PV₃ (vv2 {A = A} q)

    rq : (e : Thᵉ ₑ2 ₑ3) → _
    rq e = dres ₑ1 (fstᵉ (fstᵉ (cM Γ))) (fstᵉ (fstᵉ (tM A))) σ₂ e (dk Γ s) (fst q)

    PE₁₂ = E01.t1 (t01 T) (rs Γ s e01) (el Γ s e01) (fst (snd (rq e01))) (fst (snd (snd (rq e01)))) γ₁₂ b₁ b₂
                  (ρ01₁ {Γ} {s} (r₁ R)) (ρ01₂ {Γ} {s} (r₂ R)) (r₁₂ R) (trG≅ u₁′) (trG≅ u₂′)
    PE₂₃ = E12.t1 (t12 T) (rs Γ s e12) (el Γ s e12) (fst (snd (rq e12))) (fst (snd (snd (rq e12)))) γ₂₃ b₂ b₃
                  (ρ12₁ {Γ} {s} (r₂ R)) (ρ12₂ {Γ} {s} (r₃ R)) (r₂₃ R) (trG≅ u₂′) (trG≅ u₃′)
    PE₁₃ = E02.t1 (t02 T) (rs Γ s e02) (el Γ s e02) (fst (snd (rq e02))) (fst (snd (snd (rq e02)))) γ₁₃ b₁ b₃
                  (ρ02₁ {Γ} {s} (r₁ R)) (ρ02₂ {Γ} {s} (r₃ R)) (r₁₃ R) (trG≅ u₁′) (trG≅ u₃′)

    b₁₂ : t₁₂ A γ₁ γ₂ γ₁₂ b₁ b₂
    b₁₂ = coeᶠ PE₁₂ (ev01 {A = A} q)
    b₂₃ : t₂₃ A γ₂ γ₃ γ₂₃ b₂ b₃
    b₂₃ = coeᶠ PE₂₃ (ev12 {A = A} q)
    b₁₃ : t₁₃ A γ₁ γ₃ γ₁₃ b₁ b₃
    b₁₃ = coeᶠ PE₁₃ (ev02 {A = A} q)

    V° : VR A s q b₁ b₂ b₃ b₁₂ b₂₃ b₁₃
    V° = vr u₁′ u₂′ u₃′ (coe≅ PE₁₂ (ev01 {A = A} q)) (coe≅ PE₂₃ (ev12 {A = A} q)) (coe≅ PE₁₃ (ev02 {A = A} q))

  ----------------------------------------------------------------------
  -- The relations along outer paths of the lower data (J).

  CRtr : {Γ : Cx} {s s' : C2s Γ}
         {γ₁ : c₁ Γ} {γ₂ : c₂ Γ} {γ₃ : c₃ Γ} {γ₁₂ : c₁₂ Γ γ₁ γ₂} {γ₂₃ : c₂₃ Γ γ₂ γ₃} {γ₁₃ : c₁₃ Γ γ₁ γ₃}
       → s ≡ᶠ s' → CR Γ s' γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃ → CR Γ s γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃
  CRtr reflᶠ R = R

  VRtr : {Γ : Cx} {A : TyS Γ} {s s' : C2s Γ} {q : D2 A s} {q' : D2 A s'}
         {γ₁ : c₁ Γ} {γ₂ : c₂ Γ} {γ₃ : c₃ Γ} {γ₁₂ : c₁₂ Γ γ₁ γ₂} {γ₂₃ : c₂₃ Γ γ₂ γ₃} {γ₁₃ : c₁₃ Γ γ₁ γ₃}
         {b₁ : t₁ A γ₁} {b₂ : t₂ A γ₂} {b₃ : t₃ A γ₃}
         {b₁₂ : t₁₂ A γ₁ γ₂ γ₁₂ b₁ b₂} {b₂₃ : t₂₃ A γ₂ γ₃ γ₂₃ b₂ b₃} {b₁₃ : t₁₃ A γ₁ γ₃ γ₁₃ b₁ b₃}
       → _≡ᶠ_ {A = Σ (C2s Γ) (D2 A)} (s , q) (s' , q')
       → VR A s' q' b₁ b₂ b₃ b₁₂ b₂₃ b₁₃ → VR A s q b₁ b₂ b₃ b₁₂ b₂₃ b₁₃
  VRtr reflᶠ V = V

  ----------------------------------------------------------------------
  -- The reading at a boundary read off a second (top-free) lower part:
  -- the context data are the self-reading of S's own context closure;
  -- the type boundary is read off q° over s°, which agrees with S's own
  -- lower data along an outer path P, whose context half is Pc.

  module Core {Γ : Cx} {A : TyS Γ} (C : FLC Γ) (T : FLT A) (S : CS ₑ3 (cM (Γ ▷ˢ A)) σ₂)
              {s° : C2s Γ} (q° : D2 A s°) (Pc : s° ≡ᶠ Parts.s {Γ} {A} S)
              (P : _≡ᶠ_ {A = Σ (C2s Γ) (D2 A)} (Parts.s {Γ} {A} S , Parts.q {Γ} {A} S) (s° , q°)) where

    module SC = Self {Γ} C (Parts.sc {Γ} {A} S)
    module ST = SelfT {Γ} {A} T {s°} q° (CRtr Pc SC.R°)

    top : tT A SC.g₁ SC.g₂ SC.g₃ SC.g₁₂ SC.g₂₃ SC.g₁₃ SC.gᵀ ST.b₁ ST.b₂ ST.b₃ ST.b₁₂ ST.b₂₃ ST.b₁₃
    top = rdT {Γ} {A} C T S SC.R° SC.X° (VRtr P ST.V°)
