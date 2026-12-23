{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- What it means for the simplicial model at a triangle to agree with the
-- ternary naturality relation, and agreement for the empty context and
-- extension by a variable.
--
-- The agreement is called FL₂, and the one at an edge FL₁
-- (Triangle.EdgeStatement).  It is stated for data that pair a datum of the
-- model with one of the relations, so that each former of the language gives
-- one clause.  All its equalities are outer, so that no coherence arises.
--
-- Over the real model at the closed triangle (Triangle.Model.Md.M, K = 3,
-- d = 2) and NatTri's sixteen parameters.
--
-- Semantic data.  A context is a model context tower with three types
-- of points, three relations and a ternary relation over them (Cx: cM,
-- c₁ c₂ c₃, c₁₂ c₂₃ c₁₃, cT); a type, term, substitution or object is a
-- model datum with three inner ones, three binary relational ones (NatI's
-- N₁₂, N₂₃, N₁₃) and a ternary one (NatTri's).  The constructors pair the
-- model's clauses with Interp's, NatI's and NatTri's, clause for clause.
-- Each projects to FL₁'s semantic data at an edge (π01, π12, π02 into
-- Triangle.EdgeStatement at e01, e12, e02), judgmentally constructor by
-- constructor.
--
-- The statement:
--
--   FLC Γ    FL₁ at each edge (f01, f12, f02: the edge part, at the
--            d = 2 model's levels 0 and 1), and over related vertex and
--            edge labels (CR) the triangle label is cT Γ (c2);
--   FLT A    likewise, and at related (triangle point, boundary values)
--            (CR, x ≅ γᵀ, VR) the triangle label is tT A (t2);
--   FLTm, FLS  the values at the triangle are related (m2, s2).
--
-- The edge labels of a triangle closure lie over its restrictions to the
-- edges (rs); their vertex labels are the closure's by lab-res at reflᶠ
-- (rv…), and the restricted boundary's vertex values are dlab-coercions of
-- the boundary's (dv…).  The Σ-shuffle at the triangle is pairing, so ▷ is
-- ΣC over the edge parts.
------------------------------------------------------------------------

module Cayley.Comparison.Model.Triangle.Statement where

open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
open import Agda.Builtin.Unit
open import Cayley.Comparison.DependentSide.Tower using (zero ; _≡ᶠ_ ; reflᶠ ; symᶠ ; Thᵉ ; done ; keep ; skip ; _⊙ᵉ_ ; _≡ᵉ_)
open import Cayley.Comparison.Model.OuterSigma using (fstᵉ ; sndᵉ)
open import Cayley.Comparison.Model.Contexts using (CS ; res ; DSk ; dres ; module LvlR)
open import Cayley.Comparison.Model.Reindexing using (dlab-c ; c-trG ; module LvlM)
open import Cayley.Comparison.Model.OuterTransport using (trᵉ ; trF ; trG)
open import Cayley.Comparison.Model.Nerve.Base using (module NvIx)
open NvIx
open import Cayley.Comparison.Model.Nerve.Coercions using (TlmTy)
open import Cayley.Comparison.Naturality.Triangles.Generic using (Tri ; TriF ; ΣT ; TmT ; PO3 ; ΠTᶠ)
open import Cayley.Comparison.Naturality.Triangles.Objects using (module ObjT)
open import Cayley.Correctness.Syntax.RelationalModel using (ΣR ; RelF ; TmR ; PathOver2)
open import Cayley.Comparison.Model.IdentityTypes using (sm)
open import Cayley.Comparison.Model.Reflexivity using (reflT)
open import Cayley.Comparison.Model.ObjectPairing using (tA)
open import Cayley.Comparison.Model.Triangle.Generic
open import Cayley.Comparison.Model.Triangle.Model using (v0 ; v1 ; v2 ; σ₂ ; module Md)
import Cayley.Comparison.Model.Triangle.EdgeStatement as ES

module FL2 {Ob₁ Ob₂ Ob₃ : Set} (ι₁ : Ob₁ → Ob₂) (ι₂ : Ob₂ → Ob₃)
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

  open Md ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm public using (O₃ ; H₃w ; module M ; module HT)
  open ObjT ι₁ ι₂ public using (TriO)
  open M public using (Conᴹ ; Tyᴹ ; Tmᴹ ; Subᴹ ; ObjM)
  module E01 = ES.FL ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm e01
  module E12 = ES.FL ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm e12
  module E02 = ES.FL ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm e02

  ----------------------------------------------------------------------
  -- Semantic data.

  record Cx : SSet₁ where
    constructor cx
    field
      cM : Conᴹ
      c₁ c₂ c₃ : Set
      c₁₂ : c₁ → c₂ → Set
      c₂₃ : c₂ → c₃ → Set
      c₁₃ : c₁ → c₃ → Set
      cT : Tri c₁₂ c₂₃ c₁₃
  open Cx public

  record TyS (Γ : Cx) : SSet₁ where
    constructor ty
    field
      tM : Tyᴹ (cM Γ)
      t₁ : c₁ Γ → Set
      t₂ : c₂ Γ → Set
      t₃ : c₃ Γ → Set
      t₁₂ : RelF (c₁₂ Γ) t₁ t₂
      t₂₃ : RelF (c₂₃ Γ) t₂ t₃
      t₁₃ : RelF (c₁₃ Γ) t₁ t₃
      tT : TriF (cT Γ) t₁ t₂ t₃ t₁₂ t₂₃ t₁₃
  open TyS public

  record TmS (Γ : Cx) (A : TyS Γ) : SSet where
    constructor tmˢ
    field
      mM : Tmᴹ (cM Γ) (tM A)
      m₁ : (γ : c₁ Γ) → t₁ A γ
      m₂ : (γ : c₂ Γ) → t₂ A γ
      m₃ : (γ : c₃ Γ) → t₃ A γ
      m₁₂ : TmR (c₁₂ Γ) (t₁₂ A) m₁ m₂
      m₂₃ : TmR (c₂₃ Γ) (t₂₃ A) m₂ m₃
      m₁₃ : TmR (c₁₃ Γ) (t₁₃ A) m₁ m₃
      mT : TmT (cT Γ) (tT A) m₁ m₂ m₃ m₁₂ m₂₃ m₁₃
  open TmS public

  record SubS (Δ Γ : Cx) : SSet where
    constructor sb
    field
      sM : Subᴹ (cM Δ) (cM Γ)
      s₁ : c₁ Δ → c₁ Γ
      s₂ : c₂ Δ → c₂ Γ
      s₃ : c₃ Δ → c₃ Γ
      s₁₂ : (δ₁ : c₁ Δ) (δ₂ : c₂ Δ) → c₁₂ Δ δ₁ δ₂ → c₁₂ Γ (s₁ δ₁) (s₂ δ₂)
      s₂₃ : (δ₂ : c₂ Δ) (δ₃ : c₃ Δ) → c₂₃ Δ δ₂ δ₃ → c₂₃ Γ (s₂ δ₂) (s₃ δ₃)
      s₁₃ : (δ₁ : c₁ Δ) (δ₃ : c₃ Δ) → c₁₃ Δ δ₁ δ₃ → c₁₃ Γ (s₁ δ₁) (s₃ δ₃)
      sT : (δ₁ : c₁ Δ) (δ₂ : c₂ Δ) (δ₃ : c₃ Δ) (δ₁₂ : c₁₂ Δ δ₁ δ₂) (δ₂₃ : c₂₃ Δ δ₂ δ₃) (δ₁₃ : c₁₃ Δ δ₁ δ₃)
         → cT Δ δ₁ δ₂ δ₃ δ₁₂ δ₂₃ δ₁₃
         → cT Γ (s₁ δ₁) (s₂ δ₂) (s₃ δ₃) (s₁₂ δ₁ δ₂ δ₁₂) (s₂₃ δ₂ δ₃ δ₂₃) (s₁₃ δ₁ δ₃ δ₁₃)
  open SubS public

  record ObjS (Γ : Cx) : SSet where
    constructor ob
    field
      oM : ObjM (cM Γ)
      o₁ : c₁ Γ → Ob₁
      o₂ : c₂ Γ → Ob₂
      o₃ : c₃ Γ → Ob₃
      o₁₂ : (γ₁ : c₁ Γ) (γ₂ : c₂ Γ) → c₁₂ Γ γ₁ γ₂ → ι₁ (o₁ γ₁) ≡ o₂ γ₂
      o₂₃ : (γ₂ : c₂ Γ) (γ₃ : c₃ Γ) → c₂₃ Γ γ₂ γ₃ → ι₂ (o₂ γ₂) ≡ o₃ γ₃
      o₁₃ : (γ₁ : c₁ Γ) (γ₃ : c₃ Γ) → c₁₃ Γ γ₁ γ₃ → ι₂ (ι₁ (o₁ γ₁)) ≡ o₃ γ₃
      oT : (γ₁ : c₁ Γ) (γ₂ : c₂ Γ) (γ₃ : c₃ Γ) (γ₁₂ : c₁₂ Γ γ₁ γ₂) (γ₂₃ : c₂₃ Γ γ₂ γ₃) (γ₁₃ : c₁₃ Γ γ₁ γ₃)
         → cT Γ γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃ → TriO (o₁₂ γ₁ γ₂ γ₁₂) (o₂₃ γ₂ γ₃ γ₂₃) (o₁₃ γ₁ γ₃ γ₁₃)
  open ObjS public

  ----------------------------------------------------------------------
  -- The projections to the edges (FL₁'s semantic data at e01, e12, e02).

  π01 : Cx → E01.Cx
  π01 Γ = E01.cx (cM Γ) (c₁ Γ) (c₂ Γ) (c₁₂ Γ)
  π12 : Cx → E12.Cx
  π12 Γ = E12.cx (cM Γ) (c₂ Γ) (c₃ Γ) (c₂₃ Γ)
  π02 : Cx → E02.Cx
  π02 Γ = E02.cx (cM Γ) (c₁ Γ) (c₃ Γ) (c₁₃ Γ)

  πT01 : {Γ : Cx} → TyS Γ → E01.TyS (π01 Γ)
  πT01 A = E01.ty (tM A) (t₁ A) (t₂ A) (t₁₂ A)
  πT12 : {Γ : Cx} → TyS Γ → E12.TyS (π12 Γ)
  πT12 A = E12.ty (tM A) (t₂ A) (t₃ A) (t₂₃ A)
  πT02 : {Γ : Cx} → TyS Γ → E02.TyS (π02 Γ)
  πT02 A = E02.ty (tM A) (t₁ A) (t₃ A) (t₁₃ A)

  πm01 : {Γ : Cx} {A : TyS Γ} → TmS Γ A → E01.TmS (π01 Γ) (πT01 A)
  πm01 t = E01.tmˢ (mM t) (m₁ t) (m₂ t) (m₁₂ t)
  πm12 : {Γ : Cx} {A : TyS Γ} → TmS Γ A → E12.TmS (π12 Γ) (πT12 A)
  πm12 t = E12.tmˢ (mM t) (m₂ t) (m₃ t) (m₂₃ t)
  πm02 : {Γ : Cx} {A : TyS Γ} → TmS Γ A → E02.TmS (π02 Γ) (πT02 A)
  πm02 t = E02.tmˢ (mM t) (m₁ t) (m₃ t) (m₁₃ t)

  πs01 : {Δ Γ : Cx} → SubS Δ Γ → E01.SubS (π01 Δ) (π01 Γ)
  πs01 σ = E01.sb (sM σ) (s₁ σ) (s₂ σ) (s₁₂ σ)
  πs12 : {Δ Γ : Cx} → SubS Δ Γ → E12.SubS (π12 Δ) (π12 Γ)
  πs12 σ = E12.sb (sM σ) (s₂ σ) (s₃ σ) (s₂₃ σ)
  πs02 : {Δ Γ : Cx} → SubS Δ Γ → E02.SubS (π02 Δ) (π02 Γ)
  πs02 σ = E02.sb (sM σ) (s₁ σ) (s₃ σ) (s₁₃ σ)

  πo01 : {Γ : Cx} → ObjS Γ → E01.ObjS (π01 Γ)
  πo01 x = E01.ob (oM x) (o₁ x) (o₂ x) (o₁₂ x)
  πo12 : {Γ : Cx} → ObjS Γ → E12.ObjS (π12 Γ)
  πo12 x = E12.ob (oM x) (o₂ x) (o₃ x) (o₂₃ x)
  πo02 : {Γ : Cx} → ObjS Γ → E02.ObjS (π02 Γ)
  πo02 x = E02.ob (oM x) (o₁ x) (o₃ x) (o₁₃ x)

  ----------------------------------------------------------------------
  -- The semantic constructors: the model's, Interp's, NatI's and
  -- NatTri's clauses.

  εˢ : Cx
  εˢ = cx M.εᴹ ⊤ ⊤ ⊤ (λ _ _ → ⊤) (λ _ _ → ⊤) (λ _ _ → ⊤) (λ _ _ _ _ _ _ → ⊤)

  infixl 5 _▷ˢ_
  _▷ˢ_ : (Γ : Cx) → TyS Γ → Cx
  Γ ▷ˢ A = cx (cM Γ M.▷ᴹ tM A) (Σ (c₁ Γ) (t₁ A)) (Σ (c₂ Γ) (t₂ A)) (Σ (c₃ Γ) (t₃ A))
              (ΣR (c₁₂ Γ) (t₁₂ A)) (ΣR (c₂₃ Γ) (t₂₃ A)) (ΣR (c₁₃ Γ) (t₁₃ A)) (ΣT (cT Γ) (tT A))

  Πˢ : {Γ : Cx} (A : TyS Γ) → TyS (Γ ▷ˢ A) → TyS Γ
  Πˢ {Γ} A B =
    ty (M.Πᴹ {cM Γ} (tM A) (tM B))
       (λ γ → (a : t₁ A γ) → t₁ B (γ , a)) (λ γ → (a : t₂ A γ) → t₂ B (γ , a)) (λ γ → (a : t₃ A γ) → t₃ B (γ , a))
       (λ γ₁ γ₂ γᵣ f₁ f₂ → (a₁ : t₁ A γ₁) (a₂ : t₂ A γ₂) (aᵣ : t₁₂ A γ₁ γ₂ γᵣ a₁ a₂)
                         → t₁₂ B (γ₁ , a₁) (γ₂ , a₂) (γᵣ , aᵣ) (f₁ a₁) (f₂ a₂))
       (λ γ₁ γ₂ γᵣ f₁ f₂ → (a₁ : t₂ A γ₁) (a₂ : t₃ A γ₂) (aᵣ : t₂₃ A γ₁ γ₂ γᵣ a₁ a₂)
                         → t₂₃ B (γ₁ , a₁) (γ₂ , a₂) (γᵣ , aᵣ) (f₁ a₁) (f₂ a₂))
       (λ γ₁ γ₂ γᵣ f₁ f₂ → (a₁ : t₁ A γ₁) (a₂ : t₃ A γ₂) (aᵣ : t₁₃ A γ₁ γ₂ γᵣ a₁ a₂)
                         → t₁₃ B (γ₁ , a₁) (γ₂ , a₂) (γᵣ , aᵣ) (f₁ a₁) (f₂ a₂))
       (λ γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃ γᵀ → ΠTᶠ {Xᵀ = cT Γ} (tT A) (tT B) γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃ γᵀ)

  infixl 8 _[_]ˢ
  _[_]ˢ : {Γ Δ : Cx} → TyS Γ → SubS Δ Γ → TyS Δ
  _[_]ˢ {Γ} {Δ} A σ =
    ty (M._[_]Tᴹ {cM Γ} {cM Δ} (tM A) (sM σ)) (λ δ → t₁ A (s₁ σ δ)) (λ δ → t₂ A (s₂ σ δ)) (λ δ → t₃ A (s₃ σ δ))
       (λ δ₁ δ₂ δᵣ → t₁₂ A (s₁ σ δ₁) (s₂ σ δ₂) (s₁₂ σ δ₁ δ₂ δᵣ))
       (λ δ₁ δ₂ δᵣ → t₂₃ A (s₂ σ δ₁) (s₃ σ δ₂) (s₂₃ σ δ₁ δ₂ δᵣ))
       (λ δ₁ δ₂ δᵣ → t₁₃ A (s₁ σ δ₁) (s₃ σ δ₂) (s₁₃ σ δ₁ δ₂ δᵣ))
       (λ δ₁ δ₂ δ₃ δ₁₂ δ₂₃ δ₁₃ δᵀ → tT A (s₁ σ δ₁) (s₂ σ δ₂) (s₃ σ δ₃) (s₁₂ σ δ₁ δ₂ δ₁₂) (s₂₃ σ δ₂ δ₃ δ₂₃) (s₁₃ σ δ₁ δ₃ δ₁₃)
                                          (sT σ δ₁ δ₂ δ₃ δ₁₂ δ₂₃ δ₁₃ δᵀ))

  Idˢ : {Γ : Cx} (A : TyS Γ) → TmS Γ A → TmS Γ A → TyS Γ
  Idˢ {Γ} A s t =
    ty (M.Idᴹ {cM Γ} (tM A) (mM s) (mM t)) (λ γ → m₁ s γ ≡ m₁ t γ) (λ γ → m₂ s γ ≡ m₂ t γ) (λ γ → m₃ s γ ≡ m₃ t γ)
       (λ γ₁ γ₂ γᵣ p₁ p₂ → PathOver2 (t₁₂ A γ₁ γ₂ γᵣ) p₁ p₂ (m₁₂ s γ₁ γ₂ γᵣ) (m₁₂ t γ₁ γ₂ γᵣ))
       (λ γ₁ γ₂ γᵣ p₁ p₂ → PathOver2 (t₂₃ A γ₁ γ₂ γᵣ) p₁ p₂ (m₂₃ s γ₁ γ₂ γᵣ) (m₂₃ t γ₁ γ₂ γᵣ))
       (λ γ₁ γ₂ γᵣ p₁ p₂ → PathOver2 (t₁₃ A γ₁ γ₂ γᵣ) p₁ p₂ (m₁₃ s γ₁ γ₂ γᵣ) (m₁₃ t γ₁ γ₂ γᵣ))
       (λ γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃ γᵀ p₁ p₂ p₃ p₁₂ p₂₃ p₁₃ →
          PO3 (tT A γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃ γᵀ) p₁ p₂ p₃ p₁₂ p₂₃ p₁₃ (mT s γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃ γᵀ) (mT t γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃ γᵀ))

  IdVˢ : {Γ : Cx} (A : TyS Γ) → TmS Γ A → TyS (Γ ▷ˢ A)
  IdVˢ {Γ} A a =
    ty (M.IdVᴹ {cM Γ} (tM A) (mM a)) (λ γ → m₁ a (fst γ) ≡ snd γ) (λ γ → m₂ a (fst γ) ≡ snd γ) (λ γ → m₃ a (fst γ) ≡ snd γ)
       (λ γ₁ γ₂ γᵣ q₁ q₂ → PathOver2 (t₁₂ A (fst γ₁) (fst γ₂) (fst γᵣ)) q₁ q₂ (m₁₂ a (fst γ₁) (fst γ₂) (fst γᵣ)) (snd γᵣ))
       (λ γ₁ γ₂ γᵣ q₁ q₂ → PathOver2 (t₂₃ A (fst γ₁) (fst γ₂) (fst γᵣ)) q₁ q₂ (m₂₃ a (fst γ₁) (fst γ₂) (fst γᵣ)) (snd γᵣ))
       (λ γ₁ γ₂ γᵣ q₁ q₂ → PathOver2 (t₁₃ A (fst γ₁) (fst γ₂) (fst γᵣ)) q₁ q₂ (m₁₃ a (fst γ₁) (fst γ₂) (fst γᵣ)) (snd γᵣ))
       (λ γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃ γᵀ q₁ q₂ q₃ q₁₂ q₂₃ q₁₃ →
          PO3 (tT A (fst γ₁) (fst γ₂) (fst γ₃) (fst γ₁₂) (fst γ₂₃) (fst γ₁₃) (fst γᵀ)) q₁ q₂ q₃ q₁₂ q₂₃ q₁₃
              (mT a (fst γ₁) (fst γ₂) (fst γ₃) (fst γ₁₂) (fst γ₂₃) (fst γ₁₃) (fst γᵀ)) (snd γᵀ))

  -- The object type, and objects.
  Oˢ : TyS εˢ
  Oˢ = ty O₃ (λ _ → Ob₁) (λ _ → Ob₂) (λ _ → Ob₃)
          (λ _ _ _ o₁ o₂ → ι₁ o₁ ≡ o₂) (λ _ _ _ o₂ o₃ → ι₂ o₂ ≡ o₃) (λ _ _ _ o₁ o₃ → ι₂ (ι₁ o₁) ≡ o₃)
          (λ _ _ _ _ _ _ _ o₁ o₂ o₃ p₁₂ p₂₃ p₁₃ → TriO p₁₂ p₂₃ p₁₃)

  𝕆ˢ : Cx
  𝕆ˢ = εˢ ▷ˢ Oˢ

  εSˢ : {Δ : Cx} → SubS Δ εˢ
  εSˢ {Δ} = sb (M.εSᴹ {cM Δ}) (λ _ → tt) (λ _ → tt) (λ _ → tt) (λ _ _ _ → tt) (λ _ _ _ → tt) (λ _ _ _ → tt)
               (λ _ _ _ _ _ _ _ → tt)

  O!ˢ : (Γ : Cx) → TyS Γ
  O!ˢ Γ = Oˢ [ εSˢ {Γ} ]ˢ

  infixl 5 _▷oˢ
  _▷oˢ : Cx → Cx
  Γ ▷oˢ = Γ ▷ˢ O!ˢ Γ

  Πoˢ : {Γ : Cx} → TyS (Γ ▷oˢ) → TyS Γ
  Πoˢ {Γ} B = Πˢ (O!ˢ Γ) B

  homˢ : {Γ : Cx} → ObjS Γ → ObjS Γ → TyS Γ
  homˢ {Γ} a b =
    ty (M.homM {cM Γ} (oM a) (oM b))
       (λ γ → H₁ (o₁ a γ) (o₁ b γ)) (λ γ → H₂ (o₂ a γ) (o₂ b γ)) (λ γ → H₃ (o₃ a γ) (o₃ b γ))
       (λ γ₁ γ₂ γᵣ u₁ u₂ → HT.N₁₂.homN (o₁₂ a γ₁ γ₂ γᵣ) (o₁₂ b γ₁ γ₂ γᵣ) u₁ u₂)
       (λ γ₁ γ₂ γᵣ u₁ u₂ → HT.N₂₃.homN (o₂₃ a γ₁ γ₂ γᵣ) (o₂₃ b γ₁ γ₂ γᵣ) u₁ u₂)
       (λ γ₁ γ₂ γᵣ u₁ u₂ → HT.N₁₃.homN (o₁₃ a γ₁ γ₂ γᵣ) (o₁₃ b γ₁ γ₂ γᵣ) u₁ u₂)
       (λ γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃ γᵀ →
          HT.homT (o₁₂ a γ₁ γ₂ γ₁₂) (o₂₃ a γ₂ γ₃ γ₂₃) (o₁₃ a γ₁ γ₃ γ₁₃) (oT a γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃ γᵀ)
                  (o₁₂ b γ₁ γ₂ γ₁₂) (o₂₃ b γ₂ γ₃ γ₂₃) (o₁₃ b γ₁ γ₃ γ₁₃) (oT b γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃ γᵀ))

  -- An object as a map into 𝕆.
  toSub : {Γ : Cx} → ObjS Γ → SubS Γ 𝕆ˢ
  toSub x = sb (oM x) (λ γ → tt , o₁ x γ) (λ γ → tt , o₂ x γ) (λ γ → tt , o₃ x γ)
               (λ γ₁ γ₂ γᵣ → tt , o₁₂ x γ₁ γ₂ γᵣ) (λ γ₁ γ₂ γᵣ → tt , o₂₃ x γ₁ γ₂ γᵣ) (λ γ₁ γ₂ γᵣ → tt , o₁₃ x γ₁ γ₂ γᵣ)
               (λ γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃ γᵀ → tt , oT x γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃ γᵀ)

  -- Substitutions.
  idˢ : {Γ : Cx} → SubS Γ Γ
  idˢ {Γ} = sb (M.idᴹ {cM Γ}) (λ γ → γ) (λ γ → γ) (λ γ → γ) (λ _ _ γᵣ → γᵣ) (λ _ _ γᵣ → γᵣ) (λ _ _ γᵣ → γᵣ)
               (λ _ _ _ _ _ _ γᵀ → γᵀ)

  infixl 7 _∘ˢ_
  _∘ˢ_ : {Γ Δ Θ : Cx} → SubS Δ Γ → SubS Θ Δ → SubS Θ Γ
  _∘ˢ_ {Γ} {Δ} {Θ} σ τ =
    sb (M._∘ᴹ_ {cM Γ} {cM Δ} {cM Θ} (sM σ) (sM τ)) (λ γ → s₁ σ (s₁ τ γ)) (λ γ → s₂ σ (s₂ τ γ)) (λ γ → s₃ σ (s₃ τ γ))
       (λ δ₁ δ₂ δᵣ → s₁₂ σ (s₁ τ δ₁) (s₂ τ δ₂) (s₁₂ τ δ₁ δ₂ δᵣ))
       (λ δ₁ δ₂ δᵣ → s₂₃ σ (s₂ τ δ₁) (s₃ τ δ₂) (s₂₃ τ δ₁ δ₂ δᵣ))
       (λ δ₁ δ₂ δᵣ → s₁₃ σ (s₁ τ δ₁) (s₃ τ δ₂) (s₁₃ τ δ₁ δ₂ δᵣ))
       (λ δ₁ δ₂ δ₃ δ₁₂ δ₂₃ δ₁₃ δᵀ → sT σ (s₁ τ δ₁) (s₂ τ δ₂) (s₃ τ δ₃) (s₁₂ τ δ₁ δ₂ δ₁₂) (s₂₃ τ δ₂ δ₃ δ₂₃) (s₁₃ τ δ₁ δ₃ δ₁₃)
                                        (sT τ δ₁ δ₂ δ₃ δ₁₂ δ₂₃ δ₁₃ δᵀ))

  wkˢ : {Γ : Cx} {A : TyS Γ} → SubS (Γ ▷ˢ A) Γ
  wkˢ {Γ} {A} = sb (M.wkᴹ {cM Γ} {tM A}) fst fst fst (λ _ _ δᵣ → fst δᵣ) (λ _ _ δᵣ → fst δᵣ) (λ _ _ δᵣ → fst δᵣ)
                   (λ _ _ _ _ _ _ δᵀ → fst δᵀ)

  wkoˢ : {Γ : Cx} → SubS (Γ ▷oˢ) Γ
  wkoˢ {Γ} = wkˢ {Γ} {O!ˢ Γ}

  _,ˢ_ : {Γ Δ : Cx} {A : TyS Γ} (σ : SubS Δ Γ) → TmS Δ (A [ σ ]ˢ) → SubS Δ (Γ ▷ˢ A)
  _,ˢ_ {Γ} {Δ} {A} σ t =
    sb (M._,ᴹ_ {cM Γ} {cM Δ} {tM A} (sM σ) (mM t))
       (λ δ → s₁ σ δ , m₁ t δ) (λ δ → s₂ σ δ , m₂ t δ) (λ δ → s₃ σ δ , m₃ t δ)
       (λ δ₁ δ₂ δᵣ → s₁₂ σ δ₁ δ₂ δᵣ , m₁₂ t δ₁ δ₂ δᵣ) (λ δ₁ δ₂ δᵣ → s₂₃ σ δ₁ δ₂ δᵣ , m₂₃ t δ₁ δ₂ δᵣ)
       (λ δ₁ δ₂ δᵣ → s₁₃ σ δ₁ δ₂ δᵣ , m₁₃ t δ₁ δ₂ δᵣ)
       (λ δ₁ δ₂ δ₃ δ₁₂ δ₂₃ δ₁₃ δᵀ → sT σ δ₁ δ₂ δ₃ δ₁₂ δ₂₃ δ₁₃ δᵀ , mT t δ₁ δ₂ δ₃ δ₁₂ δ₂₃ δ₁₃ δᵀ)

  _↑ˢ : {Γ Δ : Cx} {A : TyS Γ} (σ : SubS Δ Γ) → SubS (Δ ▷ˢ A [ σ ]ˢ) (Γ ▷ˢ A)
  _↑ˢ {Γ} {Δ} {A} σ =
    sb (M._↑ᴹ {cM Γ} {cM Δ} {tM A} (sM σ))
       (λ δ → s₁ σ (fst δ) , snd δ) (λ δ → s₂ σ (fst δ) , snd δ) (λ δ → s₃ σ (fst δ) , snd δ)
       (λ δ₁ δ₂ δᵣ → s₁₂ σ (fst δ₁) (fst δ₂) (fst δᵣ) , snd δᵣ) (λ δ₁ δ₂ δᵣ → s₂₃ σ (fst δ₁) (fst δ₂) (fst δᵣ) , snd δᵣ)
       (λ δ₁ δ₂ δᵣ → s₁₃ σ (fst δ₁) (fst δ₂) (fst δᵣ) , snd δᵣ)
       (λ δ₁ δ₂ δ₃ δ₁₂ δ₂₃ δ₁₃ δᵀ → sT σ (fst δ₁) (fst δ₂) (fst δ₃) (fst δ₁₂) (fst δ₂₃) (fst δ₁₃) (fst δᵀ) , snd δᵀ)

  tAˢ : {Γ Δ : Cx} (σ : SubS Δ Γ) (a : ObjS Δ) → TmS Δ (O!ˢ Γ [ σ ]ˢ)
  tAˢ {Γ} {Δ} σ a = tmˢ (tA ₑ3 {ₑ2} {cM Δ} {cM Γ} O₃ (sM σ) (oM a)) (o₁ a) (o₂ a) (o₃ a) (o₁₂ a) (o₂₃ a) (o₁₃ a) (oT a)

  _,oˢ_ : {Γ Δ : Cx} → SubS Δ Γ → ObjS Δ → SubS Δ (Γ ▷oˢ)
  _,oˢ_ {Γ} {Δ} σ a =
    sb (M._,oᴹ_ {cM Γ} {cM Δ} (sM σ) (oM a))
       (λ δ → s₁ σ δ , o₁ a δ) (λ δ → s₂ σ δ , o₂ a δ) (λ δ → s₃ σ δ , o₃ a δ)
       (λ δ₁ δ₂ δᵣ → s₁₂ σ δ₁ δ₂ δᵣ , o₁₂ a δ₁ δ₂ δᵣ) (λ δ₁ δ₂ δᵣ → s₂₃ σ δ₁ δ₂ δᵣ , o₂₃ a δ₁ δ₂ δᵣ)
       (λ δ₁ δ₂ δᵣ → s₁₃ σ δ₁ δ₂ δᵣ , o₁₃ a δ₁ δ₂ δᵣ)
       (λ δ₁ δ₂ δ₃ δ₁₂ δ₂₃ δ₁₃ δᵀ → sT σ δ₁ δ₂ δ₃ δ₁₂ δ₂₃ δ₁₃ δᵀ , oT a δ₁ δ₂ δ₃ δ₁₂ δ₂₃ δ₁₃ δᵀ)

  ozˢ : {Γ : Cx} → ObjS (Γ ▷oˢ)
  ozˢ {Γ} = ob (M.ozM {cM Γ}) snd snd snd (λ _ _ γᵣ → snd γᵣ) (λ _ _ γᵣ → snd γᵣ) (λ _ _ γᵣ → snd γᵣ)
               (λ _ _ _ _ _ _ γᵀ → snd γᵀ)

  _↑oˢ : {Γ Δ : Cx} → SubS Δ Γ → SubS (Δ ▷oˢ) (Γ ▷oˢ)
  _↑oˢ {Γ} {Δ} σ =
    sb (M._↑oᴹ {cM Γ} {cM Δ} (sM σ))
       (λ δ → s₁ σ (fst δ) , snd δ) (λ δ → s₂ σ (fst δ) , snd δ) (λ δ → s₃ σ (fst δ) , snd δ)
       (λ δ₁ δ₂ δᵣ → s₁₂ σ (fst δ₁) (fst δ₂) (fst δᵣ) , snd δᵣ) (λ δ₁ δ₂ δᵣ → s₂₃ σ (fst δ₁) (fst δ₂) (fst δᵣ) , snd δᵣ)
       (λ δ₁ δ₂ δᵣ → s₁₃ σ (fst δ₁) (fst δ₂) (fst δᵣ) , snd δᵣ)
       (λ δ₁ δ₂ δ₃ δ₁₂ δ₂₃ δ₁₃ δᵀ → sT σ (fst δ₁) (fst δ₂) (fst δ₃) (fst δ₁₂) (fst δ₂₃) (fst δ₁₃) (fst δᵀ) , snd δᵀ)

  osˢ : {Γ : Cx} {A : TyS Γ} → ObjS Γ → ObjS (Γ ▷ˢ A)
  osˢ {Γ} {A} x =
    ob (M.osM {cM Γ} {tM A} (oM x)) (λ γ → o₁ x (fst γ)) (λ γ → o₂ x (fst γ)) (λ γ → o₃ x (fst γ))
       (λ γ₁ γ₂ γᵣ → o₁₂ x (fst γ₁) (fst γ₂) (fst γᵣ)) (λ γ₁ γ₂ γᵣ → o₂₃ x (fst γ₁) (fst γ₂) (fst γᵣ))
       (λ γ₁ γ₂ γᵣ → o₁₃ x (fst γ₁) (fst γ₂) (fst γᵣ))
       (λ γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃ γᵀ → oT x (fst γ₁) (fst γ₂) (fst γ₃) (fst γ₁₂) (fst γ₂₃) (fst γ₁₃) (fst γᵀ))

  osoˢ : {Γ : Cx} → ObjS Γ → ObjS (Γ ▷oˢ)
  osoˢ {Γ} x = osˢ {Γ} {O!ˢ Γ} x

  -- The section map ⟨id , a⟩, reflT and reflV.
  smˢ : {Γ : Cx} {A : TyS Γ} (a : TmS Γ A) → SubS Γ (Γ ▷ˢ A)
  smˢ {Γ} {A} a =
    sb (sm ₑ3 (cM Γ) (tM A) (mM a)) (λ γ → γ , m₁ a γ) (λ γ → γ , m₂ a γ) (λ γ → γ , m₃ a γ)
       (λ γ₁ γ₂ γᵣ → γᵣ , m₁₂ a γ₁ γ₂ γᵣ) (λ γ₁ γ₂ γᵣ → γᵣ , m₂₃ a γ₁ γ₂ γᵣ) (λ γ₁ γ₂ γᵣ → γᵣ , m₁₃ a γ₁ γ₂ γᵣ)
       (λ γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃ γᵀ → γᵀ , mT a γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃ γᵀ)

  reflTˢ : {Γ : Cx} {A : TyS Γ} (a : TmS Γ A) → TmS Γ (IdVˢ A a [ smˢ a ]ˢ)
  reflTˢ {Γ} {A} a = tmˢ (reflT ₑ3 (cM Γ) (tM A) (mM a)) (λ _ → refl) (λ _ → refl) (λ _ → refl)
                         (λ _ _ _ → refl) (λ _ _ _ → refl) (λ _ _ _ → refl) (λ _ _ _ _ _ _ _ → refl)

  reflVˢ : {Γ : Cx} {A : TyS Γ} (a : TmS Γ A) → SubS Γ ((Γ ▷ˢ A) ▷ˢ IdVˢ A a)
  reflVˢ {Γ} {A} a =
    sb (M.reflVᴹ {cM Γ} {tM A} (mM a))
       (λ γ → (γ , m₁ a γ) , refl) (λ γ → (γ , m₂ a γ) , refl) (λ γ → (γ , m₃ a γ) , refl)
       (λ γ₁ γ₂ γᵣ → (γᵣ , m₁₂ a γ₁ γ₂ γᵣ) , refl) (λ γ₁ γ₂ γᵣ → (γᵣ , m₂₃ a γ₁ γ₂ γᵣ) , refl)
       (λ γ₁ γ₂ γᵣ → (γᵣ , m₁₃ a γ₁ γ₂ γᵣ) , refl)
       (λ γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃ γᵀ → (γᵀ , mT a γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃ γᵀ) , refl)

  -- Terms.
  vzˢ : {Γ : Cx} {A : TyS Γ} → TmS (Γ ▷ˢ A) (A [ wkˢ ]ˢ)
  vzˢ {Γ} {A} = tmˢ (M.vzᴹ {cM Γ} {tM A}) snd snd snd (λ _ _ γᵣ → snd γᵣ) (λ _ _ γᵣ → snd γᵣ) (λ _ _ γᵣ → snd γᵣ)
                    (λ _ _ _ _ _ _ γᵀ → snd γᵀ)

  _[_]tˢ : {Γ Δ : Cx} {A : TyS Γ} → TmS Γ A → (σ : SubS Δ Γ) → TmS Δ (A [ σ ]ˢ)
  _[_]tˢ {Γ} {Δ} {A} t σ =
    tmˢ (M._[_]tᴹ {cM Γ} {cM Δ} {tM A} (mM t) (sM σ)) (λ δ → m₁ t (s₁ σ δ)) (λ δ → m₂ t (s₂ σ δ)) (λ δ → m₃ t (s₃ σ δ))
        (λ δ₁ δ₂ δᵣ → m₁₂ t (s₁ σ δ₁) (s₂ σ δ₂) (s₁₂ σ δ₁ δ₂ δᵣ))
        (λ δ₁ δ₂ δᵣ → m₂₃ t (s₂ σ δ₁) (s₃ σ δ₂) (s₂₃ σ δ₁ δ₂ δᵣ))
        (λ δ₁ δ₂ δᵣ → m₁₃ t (s₁ σ δ₁) (s₃ σ δ₂) (s₁₃ σ δ₁ δ₂ δᵣ))
        (λ δ₁ δ₂ δ₃ δ₁₂ δ₂₃ δ₁₃ δᵀ → mT t (s₁ σ δ₁) (s₂ σ δ₂) (s₃ σ δ₃) (s₁₂ σ δ₁ δ₂ δ₁₂) (s₂₃ σ δ₂ δ₃ δ₂₃) (s₁₃ σ δ₁ δ₃ δ₁₃)
                                         (sT σ δ₁ δ₂ δ₃ δ₁₂ δ₂₃ δ₁₃ δᵀ))

  lamˢ : {Γ : Cx} {A : TyS Γ} {B : TyS (Γ ▷ˢ A)} → TmS (Γ ▷ˢ A) B → TmS Γ (Πˢ A B)
  lamˢ {Γ} {A} {B} t =
    tmˢ (M.lamᴹ {cM Γ} {tM A} {tM B} (mM t)) (λ γ a → m₁ t (γ , a)) (λ γ a → m₂ t (γ , a)) (λ γ a → m₃ t (γ , a))
        (λ γ₁ γ₂ γᵣ a₁ a₂ aᵣ → m₁₂ t (γ₁ , a₁) (γ₂ , a₂) (γᵣ , aᵣ))
        (λ γ₁ γ₂ γᵣ a₁ a₂ aᵣ → m₂₃ t (γ₁ , a₁) (γ₂ , a₂) (γᵣ , aᵣ))
        (λ γ₁ γ₂ γᵣ a₁ a₂ aᵣ → m₁₃ t (γ₁ , a₁) (γ₂ , a₂) (γᵣ , aᵣ))
        (λ γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃ γᵀ a₁ a₂ a₃ a₁₂ a₂₃ a₁₃ aᵀ →
           mT t (γ₁ , a₁) (γ₂ , a₂) (γ₃ , a₃) (γ₁₂ , a₁₂) (γ₂₃ , a₂₃) (γ₁₃ , a₁₃) (γᵀ , aᵀ))

  unlamˢ : {Γ : Cx} {A : TyS Γ} {B : TyS (Γ ▷ˢ A)} → TmS Γ (Πˢ A B) → TmS (Γ ▷ˢ A) B
  unlamˢ {Γ} {A} {B} t =
    tmˢ (M.unlamᴹ {cM Γ} {tM A} {tM B} (mM t))
        (λ γ → m₁ t (fst γ) (snd γ)) (λ γ → m₂ t (fst γ) (snd γ)) (λ γ → m₃ t (fst γ) (snd γ))
        (λ γ₁ γ₂ γᵣ → m₁₂ t (fst γ₁) (fst γ₂) (fst γᵣ) (snd γ₁) (snd γ₂) (snd γᵣ))
        (λ γ₁ γ₂ γᵣ → m₂₃ t (fst γ₁) (fst γ₂) (fst γᵣ) (snd γ₁) (snd γ₂) (snd γᵣ))
        (λ γ₁ γ₂ γᵣ → m₁₃ t (fst γ₁) (fst γ₂) (fst γᵣ) (snd γ₁) (snd γ₂) (snd γᵣ))
        (λ γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃ γᵀ → mT t (fst γ₁) (fst γ₂) (fst γ₃) (fst γ₁₂) (fst γ₂₃) (fst γ₁₃) (fst γᵀ)
                                          (snd γ₁) (snd γ₂) (snd γ₃) (snd γ₁₂) (snd γ₂₃) (snd γ₁₃) (snd γᵀ))

  rflˢ : {Γ : Cx} {A : TyS Γ} (a : TmS Γ A) → TmS Γ (Idˢ A a a)
  rflˢ {Γ} {A} a = tmˢ (M.rflᴹ {cM Γ} {tM A} (mM a)) (λ _ → refl) (λ _ → refl) (λ _ → refl)
                       (λ _ _ _ → refl) (λ _ _ _ → refl) (λ _ _ _ → refl) (λ _ _ _ _ _ _ _ → refl)

  ----------------------------------------------------------------------
  -- The model's data at the closed triangle.

  C2s : Cx → Set
  C2s Γ = CS ₑ2 (fstᵉ (cM Γ)) σ₂

  C2x : (Γ : Cx) → C2s Γ → Set
  C2x Γ s = LvlR.CL (sndᵉ (cM Γ)) σ₂ s

  dk : (Γ : Cx) (s : C2s Γ) → CS ₑ1 (fstᵉ (fstᵉ (cM Γ))) σ₂
  dk Γ s = LvlR.dec (sndᵉ (fstᵉ (cM Γ))) σ₂ s

  vl : (Γ : Cx) (s : C2s Γ) (v : Thᵉ ₑ1 ₑ3) → LvlR.CL (sndᵉ (fstᵉ (fstᵉ (cM Γ)))) (σ₂ ⊙ᵉ v) tt
  vl Γ s v = LvlR.lab (sndᵉ (fstᵉ (fstᵉ (cM Γ)))) σ₂ (dk Γ s) v

  rs : (Γ : Cx) (s : C2s Γ) (e : Thᵉ ₑ2 ₑ3) → CS ₑ1 (fstᵉ (fstᵉ (cM Γ))) (σ₂ ⊙ᵉ e)
  rs Γ s e = res ₑ1 (fstᵉ (fstᵉ (cM Γ))) σ₂ e (dk Γ s)

  el : (Γ : Cx) (s : C2s Γ) (e : Thᵉ ₑ2 ₑ3) → LvlR.CL (sndᵉ (fstᵉ (cM Γ))) (σ₂ ⊙ᵉ e) (rs Γ s e)
  el Γ s e = LvlR.lab (sndᵉ (fstᵉ (cM Γ))) σ₂ s e

  D2 : {Γ : Cx} (A : TyS Γ) → C2s Γ → Set
  D2 {Γ} A s = DSk ₑ2 (fstᵉ (cM Γ)) (fstᵉ (tM A)) σ₂ s

  T2 : {Γ : Cx} (A : TyS Γ) (s : C2s Γ) → C2x Γ s → D2 A s → Set
  T2 A s x q = sndᵉ (tM A) σ₂ s x q

  -- A boundary's vertex and edge values.
  module _ {Γ : Cx} {A : TyS Γ} {s : C2s Γ} (q : D2 A s) where
    vv0 = fst (snd (fst q))
    vv1 = fst (snd (snd (fst q)))
    vv2 = fst (snd (snd (snd (fst q))))
    ev01 = fst (fst (snd q))
    ev02 = fst (snd (fst (snd q)))
    ev12 = fst (fst (snd (snd q)))

  Tm2 : {Γ : Cx} {A : TyS Γ} (t : TmS Γ A) (s : C2s Γ) (x : C2x Γ s) → _
  Tm2 t s x = sndᵉ (mM t) σ₂ s x

  Sm2s : {Δ Γ : Cx} (σ : SubS Δ Γ) → C2s Δ → C2s Γ
  Sm2s σ s = LvlM.mS (sndᵉ (fstᵉ (sM σ))) σ₂ s

  Sm2 : {Δ Γ : Cx} (σ : SubS Δ Γ) (s : C2s Δ) → C2x Δ s → C2x Γ (Sm2s σ s)
  Sm2 σ s x = LvlM.mL (sndᵉ (sM σ)) σ₂ s x

  ----------------------------------------------------------------------
  -- Related vertex and edge labels, and boundary values.

  record CR (Γ : Cx) (s : C2s Γ) (γ₁ : c₁ Γ) (γ₂ : c₂ Γ) (γ₃ : c₃ Γ)
            (γ₁₂ : c₁₂ Γ γ₁ γ₂) (γ₂₃ : c₂₃ Γ γ₂ γ₃) (γ₁₃ : c₁₃ Γ γ₁ γ₃) : SSet₁ where
    constructor cr
    field
      r₁ : vl Γ s v0 ≅ᶠ γ₁
      r₂ : vl Γ s v1 ≅ᶠ γ₂
      r₃ : vl Γ s v2 ≅ᶠ γ₃
      r₁₂ : el Γ s e01 ≅ᶠ γ₁₂
      r₂₃ : el Γ s e12 ≅ᶠ γ₂₃
      r₁₃ : el Γ s e02 ≅ᶠ γ₁₃
  open CR public

  record VR {Γ : Cx} (A : TyS Γ) (s : C2s Γ) (q : D2 A s) {γ₁ : c₁ Γ} {γ₂ : c₂ Γ} {γ₃ : c₃ Γ}
            {γ₁₂ : c₁₂ Γ γ₁ γ₂} {γ₂₃ : c₂₃ Γ γ₂ γ₃} {γ₁₃ : c₁₃ Γ γ₁ γ₃}
            (b₁ : t₁ A γ₁) (b₂ : t₂ A γ₂) (b₃ : t₃ A γ₃)
            (b₁₂ : t₁₂ A γ₁ γ₂ γ₁₂ b₁ b₂) (b₂₃ : t₂₃ A γ₂ γ₃ γ₂₃ b₂ b₃) (b₁₃ : t₁₃ A γ₁ γ₃ γ₁₃ b₁ b₃) : SSet₁ where
    constructor vr
    field
      u₁ : vv0 {A = A} q ≅ᶠ b₁
      u₂ : vv1 {A = A} q ≅ᶠ b₂
      u₃ : vv2 {A = A} q ≅ᶠ b₃
      u₁₂ : ev01 {A = A} q ≅ᶠ b₁₂
      u₂₃ : ev12 {A = A} q ≅ᶠ b₂₃
      u₁₃ : ev02 {A = A} q ≅ᶠ b₁₃
  open VR public

  ----------------------------------------------------------------------
  -- FL₂.

  record FLC (Γ : Cx) : SSet₁ where
    field
      c01 : E01.FLC (π01 Γ)
      c12 : E12.FLC (π12 Γ)
      c02 : E02.FLC (π02 Γ)
      c2  : (s : C2s Γ) {γ₁ : c₁ Γ} {γ₂ : c₂ Γ} {γ₃ : c₃ Γ} {γ₁₂ : c₁₂ Γ γ₁ γ₂} {γ₂₃ : c₂₃ Γ γ₂ γ₃} {γ₁₃ : c₁₃ Γ γ₁ γ₃}
          → CR Γ s γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃ → C2x Γ s ≡ᶠ cT Γ γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃
  open FLC public

  record FLT {Γ : Cx} (A : TyS Γ) : SSet₁ where
    field
      t01 : E01.FLT (πT01 A)
      t12 : E12.FLT (πT12 A)
      t02 : E02.FLT (πT02 A)
      t2  : (s : C2s Γ) (x : C2x Γ s) (q : D2 A s)
            {γ₁ : c₁ Γ} {γ₂ : c₂ Γ} {γ₃ : c₃ Γ} {γ₁₂ : c₁₂ Γ γ₁ γ₂} {γ₂₃ : c₂₃ Γ γ₂ γ₃} {γ₁₃ : c₁₃ Γ γ₁ γ₃}
            (γᵀ : cT Γ γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃)
            {b₁ : t₁ A γ₁} {b₂ : t₂ A γ₂} {b₃ : t₃ A γ₃}
            {b₁₂ : t₁₂ A γ₁ γ₂ γ₁₂ b₁ b₂} {b₂₃ : t₂₃ A γ₂ γ₃ γ₂₃ b₂ b₃} {b₁₃ : t₁₃ A γ₁ γ₃ γ₁₃ b₁ b₃}
          → CR Γ s γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃ → x ≅ᶠ γᵀ → VR A s q b₁ b₂ b₃ b₁₂ b₂₃ b₁₃
          → T2 A s x q ≡ᶠ tT A γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃ γᵀ b₁ b₂ b₃ b₁₂ b₂₃ b₁₃
  open FLT public

  record FLTm {Γ : Cx} {A : TyS Γ} (t : TmS Γ A) : SSet₁ where
    field
      m01 : E01.FLTm (πm01 t)
      m12 : E12.FLTm (πm12 t)
      m02 : E02.FLTm (πm02 t)
      m2  : (s : C2s Γ) (x : C2x Γ s)
            {γ₁ : c₁ Γ} {γ₂ : c₂ Γ} {γ₃ : c₃ Γ} {γ₁₂ : c₁₂ Γ γ₁ γ₂} {γ₂₃ : c₂₃ Γ γ₂ γ₃} {γ₁₃ : c₁₃ Γ γ₁ γ₃}
            (γᵀ : cT Γ γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃)
          → CR Γ s γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃ → x ≅ᶠ γᵀ → Tm2 t s x ≅ᶠ mT t γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃ γᵀ
  open FLTm public

  record FLS {Δ Γ : Cx} (σ : SubS Δ Γ) : SSet₁ where
    field
      s01 : E01.FLS (πs01 σ)
      s12 : E12.FLS (πs12 σ)
      s02 : E02.FLS (πs02 σ)
      s2  : (s : C2s Δ) (x : C2x Δ s)
            {δ₁ : c₁ Δ} {δ₂ : c₂ Δ} {δ₃ : c₃ Δ} {δ₁₂ : c₁₂ Δ δ₁ δ₂} {δ₂₃ : c₂₃ Δ δ₂ δ₃} {δ₁₃ : c₁₃ Δ δ₁ δ₃}
            (δᵀ : cT Δ δ₁ δ₂ δ₃ δ₁₂ δ₂₃ δ₁₃)
          → CR Δ s δ₁ δ₂ δ₃ δ₁₂ δ₂₃ δ₁₃ → x ≅ᶠ δᵀ → Sm2 σ s x ≅ᶠ sT σ δ₁ δ₂ δ₃ δ₁₂ δ₂₃ δ₁₃ δᵀ
  open FLS public

  FLO : {Γ : Cx} → ObjS Γ → SSet₁
  FLO x = FLS (toSub x)

  -- A trG-transport is a coercion (Model.Reindexing.c-trG), with every argument
  -- left to unification.
  trG≅ : {I : SSet} {S : I → Set} {T U : (i : I) → S i → Set} {G : (i : I) (s : S i) → T i s → U i s → Set}
         {i j : I} {e : i ≡ᵉ j} {s : S i} {t : S j} {p : trᵉ S e s ≡ᶠ t}
         {x : T i s} {x' : T j t} {px : trF T e p x ≡ᶠ x'} {u : U i s} {u' : U j t} {pu : trF U e p u ≡ᶠ u'}
         {g : G i s x u} {B : Set} {b : B} → g ≅ᶠ b → trG G e p px pu g ≅ᶠ b
  trG≅ {G = G} {e = e} {p = p} {px = px} {pu = pu} {g = g} r = ≅tr (≅sym (co≅ (c-trG G e p px pu g))) r

  ----------------------------------------------------------------------
  -- Restrictions of a triangle closure to its edges: their vertex labels
  -- are the closure's (lab-res at reflᶠ, the closed associativity paths
  -- being reflᵉ).

  module _ (Γ : Cx) (s : C2s Γ) where
    rv01₁ : E01.lb₁ (π01 Γ) (rs Γ s e01) ≡ᶠ vl Γ s v0
    rv01₁ = symᶠ (LvlR.lab-res (sndᵉ (fstᵉ (fstᵉ (cM Γ)))) σ₂ e01 (keep (skip done)) (dk Γ s) reflᶠ)
    rv01₂ : E01.lb₂ (π01 Γ) (rs Γ s e01) ≡ᶠ vl Γ s v1
    rv01₂ = symᶠ (LvlR.lab-res (sndᵉ (fstᵉ (fstᵉ (cM Γ)))) σ₂ e01 (skip (keep done)) (dk Γ s) reflᶠ)
    rv12₁ : E12.lb₁ (π12 Γ) (rs Γ s e12) ≡ᶠ vl Γ s v1
    rv12₁ = symᶠ (LvlR.lab-res (sndᵉ (fstᵉ (fstᵉ (cM Γ)))) σ₂ e12 (keep (skip done)) (dk Γ s) reflᶠ)
    rv12₂ : E12.lb₂ (π12 Γ) (rs Γ s e12) ≡ᶠ vl Γ s v2
    rv12₂ = symᶠ (LvlR.lab-res (sndᵉ (fstᵉ (fstᵉ (cM Γ)))) σ₂ e12 (skip (keep done)) (dk Γ s) reflᶠ)
    rv02₁ : E02.lb₁ (π02 Γ) (rs Γ s e02) ≡ᶠ vl Γ s v0
    rv02₁ = symᶠ (LvlR.lab-res (sndᵉ (fstᵉ (fstᵉ (cM Γ)))) σ₂ e02 (keep (skip done)) (dk Γ s) reflᶠ)
    rv02₂ : E02.lb₂ (π02 Γ) (rs Γ s e02) ≡ᶠ vl Γ s v2
    rv02₂ = symᶠ (LvlR.lab-res (sndᵉ (fstᵉ (fstᵉ (cM Γ)))) σ₂ e02 (skip (keep done)) (dk Γ s) reflᶠ)

  -- Related vertex labels give related vertex labels of the restrictions.
  ρ01₁ : {Γ : Cx} {s : C2s Γ} {γ₁ : c₁ Γ} → vl Γ s v0 ≅ᶠ γ₁ → E01.lb₁ (π01 Γ) (rs Γ s e01) ≅ᶠ γ₁
  ρ01₁ {Γ} {s} r = ≅tr (≡≅ (rv01₁ Γ s)) r
  ρ01₂ : {Γ : Cx} {s : C2s Γ} {γ₂ : c₂ Γ} → vl Γ s v1 ≅ᶠ γ₂ → E01.lb₂ (π01 Γ) (rs Γ s e01) ≅ᶠ γ₂
  ρ01₂ {Γ} {s} r = ≅tr (≡≅ (rv01₂ Γ s)) r
  ρ12₁ : {Γ : Cx} {s : C2s Γ} {γ₂ : c₂ Γ} → vl Γ s v1 ≅ᶠ γ₂ → E12.lb₁ (π12 Γ) (rs Γ s e12) ≅ᶠ γ₂
  ρ12₁ {Γ} {s} r = ≅tr (≡≅ (rv12₁ Γ s)) r
  ρ12₂ : {Γ : Cx} {s : C2s Γ} {γ₃ : c₃ Γ} → vl Γ s v2 ≅ᶠ γ₃ → E12.lb₂ (π12 Γ) (rs Γ s e12) ≅ᶠ γ₃
  ρ12₂ {Γ} {s} r = ≅tr (≡≅ (rv12₂ Γ s)) r
  ρ02₁ : {Γ : Cx} {s : C2s Γ} {γ₁ : c₁ Γ} → vl Γ s v0 ≅ᶠ γ₁ → E02.lb₁ (π02 Γ) (rs Γ s e02) ≅ᶠ γ₁
  ρ02₁ {Γ} {s} r = ≅tr (≡≅ (rv02₁ Γ s)) r
  ρ02₂ : {Γ : Cx} {s : C2s Γ} {γ₃ : c₃ Γ} → vl Γ s v2 ≅ᶠ γ₃ → E02.lb₂ (π02 Γ) (rs Γ s e02) ≅ᶠ γ₃
  ρ02₂ {Γ} {s} r = ≅tr (≡≅ (rv02₂ Γ s)) r

  -- The restrictions of a boundary to the edges; their vertex values are
  -- dlab-coercions of the boundary's.
  module _ {Γ : Cx} {A : TyS Γ} {s : C2s Γ} (q : D2 A s) where
    rd : (e : Thᵉ ₑ2 ₑ3) → DSk ₑ1 (fstᵉ (fstᵉ (cM Γ))) (fstᵉ (fstᵉ (tM A))) (σ₂ ⊙ᵉ e) (rs Γ s e)
    rd e = dres ₑ1 (fstᵉ (fstᵉ (cM Γ))) (fstᵉ (fstᵉ (tM A))) σ₂ e (dk Γ s) (fst q)

    rd₁ : (e : Thᵉ ₑ2 ₑ3) → _
    rd₁ e = fst (snd (rd e))

    rd₂ : (e : Thᵉ ₑ2 ₑ3) → _
    rd₂ e = fst (snd (snd (rd e)))

    module _ {B : Set} {b : B} where
      dv01₁ : vv0 {A = A} q ≅ᶠ b → rd₁ e01 ≅ᶠ b
      dv01₁ r = ≅tr (≅sym (co≅ (dlab-c zero (fstᵉ (fstᵉ (cM Γ))) (fstᵉ (fstᵉ (fstᵉ (tM A)))) (sndᵉ (fstᵉ (fstᵉ (tM A))))
                                       σ₂ e01 (keep (skip done)) (dk Γ s) (fst (fst q)) (vv0 {A = A} q)))) r
      dv01₂ : vv1 {A = A} q ≅ᶠ b → rd₂ e01 ≅ᶠ b
      dv01₂ r = ≅tr (≅sym (co≅ (dlab-c zero (fstᵉ (fstᵉ (cM Γ))) (fstᵉ (fstᵉ (fstᵉ (tM A)))) (sndᵉ (fstᵉ (fstᵉ (tM A))))
                                       σ₂ e01 (skip (keep done)) (dk Γ s) (fst (fst q)) (vv1 {A = A} q)))) r
      dv12₁ : vv1 {A = A} q ≅ᶠ b → rd₁ e12 ≅ᶠ b
      dv12₁ r = ≅tr (≅sym (co≅ (dlab-c zero (fstᵉ (fstᵉ (cM Γ))) (fstᵉ (fstᵉ (fstᵉ (tM A)))) (sndᵉ (fstᵉ (fstᵉ (tM A))))
                                       σ₂ e12 (keep (skip done)) (dk Γ s) (fst (fst q)) (vv1 {A = A} q)))) r
      dv12₂ : vv2 {A = A} q ≅ᶠ b → rd₂ e12 ≅ᶠ b
      dv12₂ r = ≅tr (≅sym (co≅ (dlab-c zero (fstᵉ (fstᵉ (cM Γ))) (fstᵉ (fstᵉ (fstᵉ (tM A)))) (sndᵉ (fstᵉ (fstᵉ (tM A))))
                                       σ₂ e12 (skip (keep done)) (dk Γ s) (fst (fst q)) (vv2 {A = A} q)))) r
      dv02₁ : vv0 {A = A} q ≅ᶠ b → rd₁ e02 ≅ᶠ b
      dv02₁ r = ≅tr (≅sym (co≅ (dlab-c zero (fstᵉ (fstᵉ (cM Γ))) (fstᵉ (fstᵉ (fstᵉ (tM A)))) (sndᵉ (fstᵉ (fstᵉ (tM A))))
                                       σ₂ e02 (keep (skip done)) (dk Γ s) (fst (fst q)) (vv0 {A = A} q)))) r
      dv02₂ : vv2 {A = A} q ≅ᶠ b → rd₂ e02 ≅ᶠ b
      dv02₂ r = ≅tr (≅sym (co≅ (dlab-c zero (fstᵉ (fstᵉ (cM Γ))) (fstᵉ (fstᵉ (fstᵉ (tM A)))) (sndᵉ (fstᵉ (fstᵉ (tM A))))
                                       σ₂ e02 (skip (keep done)) (dk Γ s) (fst (fst q)) (vv2 {A = A} q)))) r

  ----------------------------------------------------------------------
  -- The edge types of a type at a triangle closure, over related labels.

  -- Splitting related labels of Γ ▷ A into Γ's and A's.
  module Split {Γ : Cx} {A : TyS Γ} (C : FLC Γ) (T : FLT A) {s : C2s Γ} {q : D2 A s}
               {γ₁ : c₁ Γ} {γ₂ : c₂ Γ} {γ₃ : c₃ Γ} {γ₁₂ : c₁₂ Γ γ₁ γ₂} {γ₂₃ : c₂₃ Γ γ₂ γ₃} {γ₁₃ : c₁₃ Γ γ₁ γ₃}
               {b₁ : t₁ A γ₁} {b₂ : t₂ A γ₂} {b₃ : t₃ A γ₃}
               {b₁₂ : t₁₂ A γ₁ γ₂ γ₁₂ b₁ b₂} {b₂₃ : t₂₃ A γ₂ γ₃ γ₂₃ b₂ b₃} {b₁₃ : t₁₃ A γ₁ γ₃ γ₁₃ b₁ b₃}
               (R : CR (Γ ▷ˢ A) (s , q) (γ₁ , b₁) (γ₂ , b₂) (γ₃ , b₃) (γ₁₂ , b₁₂) (γ₂₃ , b₂₃) (γ₁₃ , b₁₃)) where

    rΓ₁ : vl Γ s v0 ≅ᶠ γ₁
    rΓ₁ = ≅fst (E01.c0₁ (c01 C)) (E01.t0₁ (t01 T)) (r₁ R)
    rΓ₂ : vl Γ s v1 ≅ᶠ γ₂
    rΓ₂ = ≅fst (E01.c0₂ (c01 C)) (E01.t0₂ (t01 T)) (r₂ R)
    rΓ₃ : vl Γ s v2 ≅ᶠ γ₃
    rΓ₃ = ≅fst (E12.c0₂ (c12 C)) (E12.t0₂ (t12 T)) (r₃ R)
    rA₁ : vv0 {A = A} q ≅ᶠ b₁
    rA₁ = ≅snd (E01.c0₁ (c01 C)) (E01.t0₁ (t01 T)) (r₁ R)
    rA₂ : vv1 {A = A} q ≅ᶠ b₂
    rA₂ = ≅snd (E01.c0₂ (c01 C)) (E01.t0₂ (t01 T)) (r₂ R)
    rA₃ : vv2 {A = A} q ≅ᶠ b₃
    rA₃ = ≅snd (E12.c0₂ (c12 C)) (E12.t0₂ (t12 T)) (r₃ R)

    -- The restriction of the closure (s , q) of Γ ▷ A to an edge is the
    -- tower's own res, whose vertex values are trG-coercions of q's
    -- (along other spellings of the paths than dres's): related by trG≅,
    -- with the coerced values left to unification.
    private
      P01 = E01.c1 (c01 C) (rs Γ s e01) γ₁ γ₂ (ρ01₁ {Γ} {s} rΓ₁) (ρ01₂ {Γ} {s} rΓ₂)
      P12 = E12.c1 (c12 C) (rs Γ s e12) γ₂ γ₃ (ρ12₁ {Γ} {s} rΓ₂) (ρ12₂ {Γ} {s} rΓ₃)
      P02 = E02.c1 (c02 C) (rs Γ s e02) γ₁ γ₃ (ρ02₁ {Γ} {s} rΓ₁) (ρ02₂ {Γ} {s} rΓ₃)

    RΓ : CR Γ s γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃
    RΓ = cr rΓ₁ rΓ₂ rΓ₃
            (≅fst P01 (λ x' γᵣ rx → E01.t1 (t01 T) (rs Γ s e01) x' _ _ γᵣ b₁ b₂ (ρ01₁ {Γ} {s} rΓ₁) (ρ01₂ {Γ} {s} rΓ₂) rx
                                           (trG≅ rA₁) (trG≅ rA₂)) (r₁₂ R))
            (≅fst P12 (λ x' γᵣ rx → E12.t1 (t12 T) (rs Γ s e12) x' _ _ γᵣ b₂ b₃ (ρ12₁ {Γ} {s} rΓ₂) (ρ12₂ {Γ} {s} rΓ₃) rx
                                           (trG≅ rA₂) (trG≅ rA₃)) (r₂₃ R))
            (≅fst P02 (λ x' γᵣ rx → E02.t1 (t02 T) (rs Γ s e02) x' _ _ γᵣ b₁ b₃ (ρ02₁ {Γ} {s} rΓ₁) (ρ02₂ {Γ} {s} rΓ₃) rx
                                           (trG≅ rA₁) (trG≅ rA₃)) (r₁₃ R))

    VA : VR A s q b₁ b₂ b₃ b₁₂ b₂₃ b₁₃
    VA = vr rA₁ rA₂ rA₃
            (≅snd P01 (λ x' γᵣ rx → E01.t1 (t01 T) (rs Γ s e01) x' _ _ γᵣ b₁ b₂ (ρ01₁ {Γ} {s} rΓ₁) (ρ01₂ {Γ} {s} rΓ₂) rx
                                           (trG≅ rA₁) (trG≅ rA₂)) (r₁₂ R))
            (≅snd P12 (λ x' γᵣ rx → E12.t1 (t12 T) (rs Γ s e12) x' _ _ γᵣ b₂ b₃ (ρ12₁ {Γ} {s} rΓ₂) (ρ12₂ {Γ} {s} rΓ₃) rx
                                           (trG≅ rA₂) (trG≅ rA₃)) (r₂₃ R))
            (≅snd P02 (λ x' γᵣ rx → E02.t1 (t02 T) (rs Γ s e02) x' _ _ γᵣ b₁ b₃ (ρ02₁ {Γ} {s} rΓ₁) (ρ02₂ {Γ} {s} rΓ₃) rx
                                           (trG≅ rA₁) (trG≅ rA₃)) (r₁₃ R))

  ----------------------------------------------------------------------
  -- ε and ▷.

  flε : FLC εˢ
  flε = record { c01 = E01.flε ; c12 = E12.flε ; c02 = E02.flε ; c2 = λ s R → reflᶠ }

  fl▷ : {Γ : Cx} {A : TyS Γ} → FLC Γ → FLT A → FLC (Γ ▷ˢ A)
  fl▷ {Γ} {A} C T = record
    { c01 = E01.fl▷ (c01 C) (t01 T)
    ; c12 = E12.fl▷ (c12 C) (t12 T)
    ; c02 = E02.fl▷ (c02 C) (t02 T)
    ; c2  = λ { (s , q) R → ΣC (c2 C s (Split.RΓ C T R)) (λ x γᵀ rx → t2 T s x q γᵀ (Split.RΓ C T R) rx (Split.VA C T R)) } }
