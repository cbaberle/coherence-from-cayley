{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- The simplicial model's clauses for objects, arrow types, λ-abstraction,
-- and the identity, composition, and lifting of substitutions.
--
-- This extends Model.Clauses.Model (opened publicly), over the same Reedy
-- graph:
--
--   substitutions  id (idm), σ ∘ τ (cm∘), σ ↑ (upm), wko (wkm at O [!]);
--   terms          lam, unlam, and lamo, unlamo (their instances at
--                  O [!]);
--   objects        maps into 𝕆 = ε ▷ O (ObjM): oz = (!m ↑) : Γ ▷o → 𝕆; os x,
--                  oso x, and x [σ]o by composition; and the arrow type
--                  homM a b = H [⟨a, b⟩].  σ ,o a and σ ↑o are pmo and upo
--                  (Model.ObjectPairing: ⟨σ, tA σ a⟩, with tA read off a's
--                  labels).
------------------------------------------------------------------------

module Cayley.Comparison.Model.ClausesObjects where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ)
open import Cayley.Comparison.Model.Contexts
open import Cayley.Comparison.Model.Terms using (ε ; ext)
open import Cayley.Comparison.Model.Reindexing using (CMap ; rx ; !m)
open import Cayley.Comparison.Model.SectionMaps using (prod ; pr)
open import Cayley.Comparison.Model.ObjectBinders using (module Graph)
open import Cayley.Comparison.Model.Substitution using (wkm)
open import Cayley.Comparison.Model.MapComposition using (idm ; cm∘ ; upm)
open import Cayley.Comparison.Model.Lambda using (lam ; unlam)
open import Cayley.Comparison.Model.Clauses using (module Model)
open import Cayley.Comparison.Model.ObjectPairing using (pmo ; upo)

module ModelX {K d : ℕᵉ} (O : DTw K (ε K {d})) (H : DTw K (prod K (ext K (ε K) O) (ext K (ε K) O))) where

  open Model O H public
  open Graph O using (𝕆)

  -- Substitutions.
  idᴹ : {Γ : Conᴹ} → Subᴹ Γ Γ
  idᴹ {Γ} = idm K Γ

  _∘ᴹ_ : {Γ Δ Θ : Conᴹ} → Subᴹ Δ Γ → Subᴹ Θ Δ → Subᴹ Θ Γ
  σ ∘ᴹ τ = cm∘ K σ τ

  _↑ᴹ : {Γ Δ : Conᴹ} {A : Tyᴹ Γ} (σ : Subᴹ Δ Γ) → Subᴹ (Δ ▷ᴹ (A [ σ ]Tᴹ)) (Γ ▷ᴹ A)
  _↑ᴹ {A = A} σ = upm K σ A

  wkoᴹ : {Γ : Conᴹ} → Subᴹ (Γ ▷oᴹ) Γ
  wkoᴹ {Γ} = wkm K Γ (rx K (!m K Γ) O)

  -- Terms.
  lamᴹ : {Γ : Conᴹ} {A : Tyᴹ Γ} {B : Tyᴹ (Γ ▷ᴹ A)} → Tmᴹ (Γ ▷ᴹ A) B → Tmᴹ Γ (Πᴹ A B)
  lamᴹ {Γ} {A} {B} t = lam K Γ A B t

  unlamᴹ : {Γ : Conᴹ} {A : Tyᴹ Γ} {B : Tyᴹ (Γ ▷ᴹ A)} → Tmᴹ Γ (Πᴹ A B) → Tmᴹ (Γ ▷ᴹ A) B
  unlamᴹ {Γ} {A} {B} t = unlam K Γ A B t

  lamoᴹ : {Γ : Conᴹ} {B : Tyᴹ (Γ ▷oᴹ)} → Tmᴹ (Γ ▷oᴹ) B → Tmᴹ Γ (Πoᴹ B)
  lamoᴹ {Γ} {B} t = lam K Γ (rx K (!m K Γ) O) B t

  unlamoᴹ : {Γ : Conᴹ} {B : Tyᴹ (Γ ▷oᴹ)} → Tmᴹ Γ (Πoᴹ B) → Tmᴹ (Γ ▷oᴹ) B
  unlamoᴹ {Γ} {B} t = unlam K Γ (rx K (!m K Γ) O) B t

  -- Objects as maps into 𝕆.
  ObjM : Conᴹ → SSet
  ObjM Γ = CMap K Γ 𝕆

  ozM : {Γ : Conᴹ} → ObjM (Γ ▷oᴹ)
  ozM {Γ} = upm K (!m K Γ) O

  osM : {Γ : Conᴹ} {A : Tyᴹ Γ} → ObjM Γ → ObjM (Γ ▷ᴹ A)
  osM {Γ} {A} x = cm∘ K x (wkm K Γ A)

  osoM : {Γ : Conᴹ} → ObjM Γ → ObjM (Γ ▷oᴹ)
  osoM {Γ} x = cm∘ K x (wkoᴹ {Γ})

  _[_]oM : {Γ Δ : Conᴹ} → ObjM Γ → Subᴹ Δ Γ → ObjM Δ
  x [ σ ]oM = cm∘ K x σ

  homM : {Γ : Conᴹ} → ObjM Γ → ObjM Γ → Tyᴹ Γ
  homM a b = rx K (pr K a b) H

  _,oᴹ_ : {Γ Δ : Conᴹ} → Subᴹ Δ Γ → ObjM Δ → Subᴹ Δ (Γ ▷oᴹ)
  σ ,oᴹ a = pmo K O σ a

  _↑oᴹ : {Γ Δ : Conᴹ} → Subᴹ Δ Γ → Subᴹ (Δ ▷oᴹ) (Γ ▷oᴹ)
  σ ↑oᴹ = upo K O σ
