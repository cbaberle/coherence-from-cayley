{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- The simplicial model's clauses for contexts, types, weakening, variables,
-- substitution, reflexivity, and J, at the types the language gives them.
--
-- The outer language is interpreted in Reedy diagrams over the faces of Δ^d,
-- that is, in families of types indexed by the faces, each depending on the
-- values at its proper faces.  A context is a context tower (CTw K d), a
-- type a dependent tower, a substitution a map of context towers, and a term
-- a section.  Arrows and objects come from a Reedy graph: an object tower O
-- over ε, and a letter tower H over 𝕆 × 𝕆.  Each clause is stated at the
-- type of Syntax.Base's constructor, for every d:
--
--   contexts       ε, Γ ▷ A, Γ ▷o;
--   types          Id A s t, IdV A a, Π A B, Πo B, A [σ];
--   substitutions  ε (!m), wk, σ , t (pm), reflV;
--   terms          vz, t [σ] (tx), rfl, and Jc C d' for a term d' of
--                  C [reflV a] (Syntax.Base's Jc C eD d is Jc C d' with d'
--                  the action of the conversion eD on d).
--
-- The other clauses are in Model.ClausesObjects and Conversions.Step32, and
-- the recursion over the language is in Interpretation.Base.
------------------------------------------------------------------------

module Cayley.Comparison.Model.Clauses where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ)
open import Cayley.Comparison.Model.Contexts
open import Cayley.Comparison.Model.Terms using (ε ; ext ; DSec)
open import Cayley.Comparison.Model.Pi using (ΠT)
open import Cayley.Comparison.Model.Reindexing using (CMap ; rx ; !m)
open import Cayley.Comparison.Model.SectionMaps using (pm ; prod)
open import Cayley.Comparison.Model.ObjectBinders using (module Graph)
open import Cayley.Comparison.Model.BasedPaths using (P)
open import Cayley.Comparison.Model.IdentityTypes using (IdT)
open import Cayley.Comparison.Model.Reflexivity using (reflT ; reflV)
open import Cayley.Comparison.Model.J using (Jt)
open import Cayley.Comparison.Model.Substitution using (tx ; wkm ; vz)

module Model {K d : ℕᵉ} (O : DTw K (ε K {d})) (H : DTw K (prod K (ext K (ε K) O) (ext K (ε K) O))) where

  open Graph O using (_▷o ; Πo)

  Conᴹ : SSet₁
  Conᴹ = CTw K d

  Tyᴹ : Conᴹ → SSet₁
  Tyᴹ Γ = DTw K Γ

  Subᴹ : Conᴹ → Conᴹ → SSet
  Subᴹ Δ Γ = CMap K Δ Γ

  Tmᴹ : (Γ : Conᴹ) → Tyᴹ Γ → SSet
  Tmᴹ Γ A = DSec K Γ A

  -- Contexts.
  εᴹ : Conᴹ
  εᴹ = ε K

  _▷ᴹ_ : (Γ : Conᴹ) → Tyᴹ Γ → Conᴹ
  Γ ▷ᴹ A = ext K Γ A

  _▷oᴹ : Conᴹ → Conᴹ
  Γ ▷oᴹ = Γ ▷o

  Idᴹ : {Γ : Conᴹ} (A : Tyᴹ Γ) → Tmᴹ Γ A → Tmᴹ Γ A → Tyᴹ Γ
  Idᴹ {Γ} A s t = IdT K Γ A s t

  IdVᴹ : {Γ : Conᴹ} (A : Tyᴹ Γ) → Tmᴹ Γ A → Tyᴹ (Γ ▷ᴹ A)
  IdVᴹ {Γ} A a = P K Γ A a

  Πᴹ : {Γ : Conᴹ} (A : Tyᴹ Γ) → Tyᴹ (Γ ▷ᴹ A) → Tyᴹ Γ
  Πᴹ {Γ} A B = ΠT K Γ A B

  Πoᴹ : {Γ : Conᴹ} → Tyᴹ (Γ ▷oᴹ) → Tyᴹ Γ
  Πoᴹ {Γ} B = Πo Γ B

  _[_]Tᴹ : {Γ Δ : Conᴹ} → Tyᴹ Γ → Subᴹ Δ Γ → Tyᴹ Δ
  A [ σ ]Tᴹ = rx K σ A

  -- Substitutions.
  εSᴹ : {Δ : Conᴹ} → Subᴹ Δ εᴹ
  εSᴹ {Δ} = !m K Δ

  wkᴹ : {Γ : Conᴹ} {A : Tyᴹ Γ} → Subᴹ (Γ ▷ᴹ A) Γ
  wkᴹ {Γ} {A} = wkm K Γ A

  _,ᴹ_ : {Γ Δ : Conᴹ} {A : Tyᴹ Γ} (σ : Subᴹ Δ Γ) → Tmᴹ Δ (A [ σ ]Tᴹ) → Subᴹ Δ (Γ ▷ᴹ A)
  _,ᴹ_ {A = A} σ t = pm K σ A t

  reflVᴹ : {Γ : Conᴹ} {A : Tyᴹ Γ} (a : Tmᴹ Γ A) → Subᴹ Γ ((Γ ▷ᴹ A) ▷ᴹ IdVᴹ A a)
  reflVᴹ {Γ} {A} a = reflV K Γ A a

  -- Terms.
  vzᴹ : {Γ : Conᴹ} {A : Tyᴹ Γ} → Tmᴹ (Γ ▷ᴹ A) (A [ wkᴹ ]Tᴹ)
  vzᴹ {Γ} {A} = vz K Γ A

  _[_]tᴹ : {Γ Δ : Conᴹ} {A : Tyᴹ Γ} → Tmᴹ Γ A → (σ : Subᴹ Δ Γ) → Tmᴹ Δ (A [ σ ]Tᴹ)
  _[_]tᴹ {A = A} t σ = tx K σ A t

  rflᴹ : {Γ : Conᴹ} {A : Tyᴹ Γ} (a : Tmᴹ Γ A) → Tmᴹ Γ (Idᴹ A a a)
  rflᴹ {Γ} {A} a = reflT K Γ A a

  Jcᴹ : {Γ : Conᴹ} {A : Tyᴹ Γ} {a : Tmᴹ Γ A} (C : Tyᴹ ((Γ ▷ᴹ A) ▷ᴹ IdVᴹ A a))
      → Tmᴹ Γ (C [ reflVᴹ a ]Tᴹ) → Tmᴹ ((Γ ▷ᴹ A) ▷ᴹ IdVᴹ A a) C
  Jcᴹ {Γ} {A} {a} C d' = Jt K Γ A a C d'
