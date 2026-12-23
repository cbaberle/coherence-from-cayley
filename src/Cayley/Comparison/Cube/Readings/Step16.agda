{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- The top cell of a closure, read as a naturality cell at a boundary that is
-- computed from the rest of the closure.
--
-- Boundaries form one inner type, so that such a cell can be moved along a
-- path of boundaries.  The coherence state needs this: its datum is a path
-- from the boundary read here to the one that the state supplies.
--
-- G (over the data of a triangle of graphs):
--   Bdy A, TopF A   a type's NatTri boundary over a triangle (context
--                 data γ₁ … γᵀ, type data b₁ … b₁₃) as one inner type,
--                 and the type of top labels over it (tT);
--   bdyS C T sc q° Pc   the self-read boundary (Readings.Step02's Self of
--                 the context closure sc, SelfT of q° over s° along Pc);
--   topS          Readings.Step02's Core.top: a full closure's top label
--                 read at its self-read boundary (a point of TopF);
--   topS′, topQ   the same at a context closure sc outer-equal to the
--                 closure's own (so an instance states the boundary at
--                 sc), and with the level-2 part (s°, q°) as one pair and
--                 the reading's own level-2 part spelled out (an instance
--                 then meets no η-expansion: Step18.rdG).
-- RT (naturality data over the faces' packages):
--   ρ             a type triangle at a context triangle moved along
--                 three package paths and back (Readings.Step08's fromGLᵢ ∘
--                 toGLᵢ, with tyTr there and back at the edges) is one at
--                 the original, given the context round trip
--                 (Readings.Step08's roundεLᵢ): J on the package paths and
--                 the round trip.
------------------------------------------------------------------------

module Cayley.Comparison.Cube.Readings.Step16 where

open import Cayley.Foundations.Prelude hiding (id ; _∘_)
open import Cayley.Comparison.DependentSide.Tower using (_≡ᶠ_ ; reflᶠ)
open import Cayley.Comparison.Model.OuterSigma using (sndᵉ)
open import Cayley.Comparison.Model.Contexts using (CS ; module LvlR)
open import Cayley.Comparison.Model.Nerve.Base using (module NvIx)
open NvIx
open import Cayley.Comparison.Model.Nerve.Coercions using (TlmTy)
open import Cayley.Comparison.Naturality.Triangles.Generic using (Tri)
open import Cayley.Comparison.Model.Triangle.Model using (σ₂)
open import Cayley.Comparison.Model.Triangle.Statement using (module FL2)
open import Cayley.Correctness.Syntax.Base using (module Syntax ; module Interp)
open import Cayley.Comparison.Naturality.Relation using (module NatI)
open import Cayley.Comparison.Cube.Setup.GraphPackages using (module Pk)
open import Cayley.Comparison.Cube.GivenTriangles.Step01 using (module FaceG ; tr3)
open import Cayley.Comparison.Cube.GivenTriangles.Step05 using (module PkT ; module FaceT)
open import Cayley.Comparison.Cube.Readings.Step02 using (module Rd)

module G {Ob₁ Ob₂ Ob₃ : Set} (ι₁ : Ob₁ → Ob₂) (ι₂ : Ob₂ → Ob₃)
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
  open Rd ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm using (module Parts ; module Self ; module SelfT ; module Core ; CRtr)

  ----------------------------------------------------------------------
  -- Boundaries and top labels.

  -- the type an FL₂ type clause is about
  TyOf : {Γ : Cx} {A : TyS Γ} → FLT A → TyS Γ
  TyOf {A = A} _ = A

  Bdy : {Γ : Cx} (A : TyS Γ) → Set
  Bdy {Γ} A =
    Σ (c₁ Γ) λ γ₁ → Σ (c₂ Γ) λ γ₂ → Σ (c₃ Γ) λ γ₃ →
    Σ (c₁₂ Γ γ₁ γ₂) λ γ₁₂ → Σ (c₂₃ Γ γ₂ γ₃) λ γ₂₃ → Σ (c₁₃ Γ γ₁ γ₃) λ γ₁₃ →
    Σ (cT Γ γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃) λ γᵀ →
    Σ (t₁ A γ₁) λ b₁ → Σ (t₂ A γ₂) λ b₂ → Σ (t₃ A γ₃) λ b₃ →
    Σ (t₁₂ A γ₁ γ₂ γ₁₂ b₁ b₂) λ b₁₂ → Σ (t₂₃ A γ₂ γ₃ γ₂₃ b₂ b₃) λ b₂₃ → t₁₃ A γ₁ γ₃ γ₁₃ b₁ b₃

  TopF : {Γ : Cx} (A : TyS Γ) → Bdy A → Set
  TopF A (γ₁ , γ₂ , γ₃ , γ₁₂ , γ₂₃ , γ₁₃ , γᵀ , b₁ , b₂ , b₃ , b₁₂ , b₂₃ , b₁₃) =
    tT A γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃ γᵀ b₁ b₂ b₃ b₁₂ b₂₃ b₁₃

  -- The self-read boundary of a context closure and a type boundary q°
  -- over a second lower part s°.
  bdyS : {Γ : Cx} {A : TyS Γ} (C : FLC Γ) (T : FLT A) (sc : CS ₑ3 (cM Γ) σ₂) {s° : C2s Γ} (q° : D2 A s°)
       → s° ≡ᶠ LvlR.dec (sndᵉ (cM Γ)) σ₂ sc → Bdy A
  bdyS {Γ} {A} C T sc {s°} q° Pc =
    ( SC.g₁ , SC.g₂ , SC.g₃ , SC.g₁₂ , SC.g₂₃ , SC.g₁₃ , SC.gᵀ
    , ST.b₁ , ST.b₂ , ST.b₃ , ST.b₁₂ , ST.b₂₃ , ST.b₁₃ )
    where
      module SC = Self {Γ} C sc
      module ST = SelfT {Γ} {A} T {s°} q° (CRtr Pc SC.R°)

  -- The top label of a full closure, read there.
  topS : {Γ : Cx} {A : TyS Γ} (C : FLC Γ) (T : FLT A) (S : CS ₑ3 (cM (Γ ▷ˢ A)) σ₂)
         {s° : C2s Γ} (q° : D2 A s°) (Pc : s° ≡ᶠ Parts.s {Γ} {A} S)
         (P : _≡ᶠ_ {A = Σ (C2s Γ) (D2 A)} (Parts.s {Γ} {A} S , Parts.q {Γ} {A} S) (s° , q°))
       → TopF A (bdyS C T (fst S) q° Pc)
  topS {Γ} {A} C T S q° Pc P = Core.top {Γ} {A} C T S q° Pc P

  -- The same, at a context closure sc outer-equal to S's own (so that an
  -- instance states the boundary at sc, never at S's first component).
  topS' : {Γ : Cx} {A : TyS Γ} (C : FLC Γ) (T : FLT A) (S : CS ₑ3 (cM (Γ ▷ˢ A)) σ₂)
          {sc : CS ₑ3 (cM Γ) σ₂} (e : fst S ≡ᶠ sc)
          {s° : C2s Γ} (q° : D2 A s°) (Pc : s° ≡ᶠ LvlR.dec (sndᵉ (cM Γ)) σ₂ sc)
          (P : _≡ᶠ_ {A = Σ (C2s Γ) (D2 A)} (Parts.s {Γ} {A} S , Parts.q {Γ} {A} S) (s° , q°))
        → TopF A (bdyS C T sc q° Pc)
  topS' {Γ} {A} C T S reflᶠ q° Pc P = topS {Γ} {A} C T S q° Pc P

  -- The same, with the level-2 part (s°, q°) as one pair sq and the
  -- reading's own level-2 part spelled out (no Parts): an instance passes
  -- the pair it proved its path to, and meets no η-expansion.
  topQ : {Γ : Cx} {A : TyS Γ} (C : FLC Γ) (T : FLT A) (S : CS ₑ3 (cM (Γ ▷ˢ A)) σ₂)
         {sc : CS ₑ3 (cM Γ) σ₂} (e : fst S ≡ᶠ sc) (sq : Σ (C2s Γ) (D2 A))
         (Pc : fst sq ≡ᶠ LvlR.dec (sndᵉ (cM Γ)) σ₂ sc)
         (P : _≡ᶠ_ {A = Σ (C2s Γ) (D2 A)} (LvlR.dec (sndᵉ (cM Γ)) σ₂ (fst S) , fst (snd S)) sq)
       → TopF A (bdyS C T sc (snd sq) Pc)
  topQ {Γ} {A} C T S e sq Pc P = topS' {Γ} {A} C T S e (snd sq) Pc P

------------------------------------------------------------------------
-- NatTri's type triangles there and back along three package paths.

module RT {Ob₁ Ob₂ Ob₃ : Set} (ι₁ : Ob₁ → Ob₂) (ι₂ : Ob₂ → Ob₃)
          (H₁ : Ob₁ → Ob₁ → Set) (H₂ : Ob₂ → Ob₂ → Set) (H₃ : Ob₃ → Ob₃ → Set)
          (m₁ : (a b c : Ob₁) → H₁ b c → H₁ a b → H₁ a c) (m₂ : (a b c : Ob₂) → H₂ b c → H₂ a b → H₂ a c)
          (m₃ : (a b c : Ob₃) → H₃ b c → H₃ a b → H₃ a c)
          (P₁ : Pk.Pkg H₁ H₂ m₁ m₂ ι₁) (P₂ : Pk.Pkg H₂ H₃ m₂ m₃ ι₂) (P₃ : Pk.Pkg H₁ H₃ m₁ m₃ (λ a → ι₂ (ι₁ a)))
          (D : FaceG.Side3 ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ P₁ P₂ P₃) where

  open Syntax using (Con ; Ty)

  ρ : (Γ : Con) (T : Ty Γ)
      {γ₁ : Interp.⟦_⟧C H₁ m₁ Γ} {γ₂ : Interp.⟦_⟧C H₂ m₂ Γ} {γ₃ : Interp.⟦_⟧C H₃ m₃ Γ}
      {γ₁₂ : NatI.⟦_⟧Cᴺ ι₁ H₁ H₂ m₁ m₂ (fst P₁) (snd P₁) Γ γ₁ γ₂}
      {γ₂₃ : NatI.⟦_⟧Cᴺ ι₂ H₂ H₃ m₂ m₃ (fst P₂) (snd P₂) Γ γ₂ γ₃}
      {γ₁₃ : NatI.⟦_⟧Cᴺ (λ a → ι₂ (ι₁ a)) H₁ H₃ m₁ m₃ (fst P₃) (snd P₃) Γ γ₁ γ₃}
      {P₁' : Pk.Pkg H₁ H₂ m₁ m₂ ι₁} {P₂' : Pk.Pkg H₂ H₃ m₂ m₃ ι₂} {P₃' : Pk.Pkg H₁ H₃ m₁ m₃ (λ a → ι₂ (ι₁ a))}
      (e₁ : P₁ ≡ P₁') (e₂ : P₂ ≡ P₂') (e₃ : P₃ ≡ P₃')
      {τ : FaceG.TriAt ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ P₁ P₂ P₃ D Γ γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃}
      {g : FaceG.TriAt ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ P₁ P₂ P₃ D Γ γ₁ γ₂ γ₃
             (Pk.cellTr H₁ H₂ m₁ m₂ ι₁ Γ (sym e₁) (Pk.cellTr H₁ H₂ m₁ m₂ ι₁ Γ e₁ γ₁₂))
             (Pk.cellTr H₂ H₃ m₂ m₃ ι₂ Γ (sym e₂) (Pk.cellTr H₂ H₃ m₂ m₃ ι₂ Γ e₂ γ₂₃))
             (Pk.cellTr H₁ H₃ m₁ m₃ (λ a → ι₂ (ι₁ a)) Γ (sym e₃) (Pk.cellTr H₁ H₃ m₁ m₃ (λ a → ι₂ (ι₁ a)) Γ e₃ γ₁₃))}
    → tr3 (FaceG.TriAt ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ P₁ P₂ P₃ D Γ γ₁ γ₂ γ₃)
          (PkT.cellTr-ε H₁ H₂ m₁ m₂ ι₁ Γ e₁ γ₁₂) (PkT.cellTr-ε H₂ H₃ m₂ m₃ ι₂ Γ e₂ γ₂₃)
          (PkT.cellTr-ε H₁ H₃ m₁ m₃ (λ a → ι₂ (ι₁ a)) Γ e₃ γ₁₃) g ≡ τ
    → {x₁ : Interp.⟦_⟧T H₁ m₁ T γ₁} {x₂ : Interp.⟦_⟧T H₂ m₂ T γ₂} {x₃ : Interp.⟦_⟧T H₃ m₃ T γ₃}
      {x₁₂ : NatI.⟦_⟧Tᴺ ι₁ H₁ H₂ m₁ m₂ (fst P₁) (snd P₁) T γ₁₂ x₁ x₂}
      {x₂₃ : NatI.⟦_⟧Tᴺ ι₂ H₂ H₃ m₂ m₃ (fst P₂) (snd P₂) T γ₂₃ x₂ x₃}
      {x₁₃ : NatI.⟦_⟧Tᴺ (λ a → ι₂ (ι₁ a)) H₁ H₃ m₁ m₃ (fst P₃) (snd P₃) T γ₁₃ x₁ x₃}
    → FaceT.TyAt ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ P₁ P₂ P₃ D T g x₁ x₂ x₃
        (PkT.tyTr H₁ H₂ m₁ m₂ ι₁ Γ T (sym e₁) (PkT.tyTr H₁ H₂ m₁ m₂ ι₁ Γ T e₁ x₁₂))
        (PkT.tyTr H₂ H₃ m₂ m₃ ι₂ Γ T (sym e₂) (PkT.tyTr H₂ H₃ m₂ m₃ ι₂ Γ T e₂ x₂₃))
        (PkT.tyTr H₁ H₃ m₁ m₃ (λ a → ι₂ (ι₁ a)) Γ T (sym e₃) (PkT.tyTr H₁ H₃ m₁ m₃ (λ a → ι₂ (ι₁ a)) Γ T e₃ x₁₃))
    → FaceT.TyAt ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ P₁ P₂ P₃ D T τ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃
  ρ Γ T refl refl refl refl t = t
