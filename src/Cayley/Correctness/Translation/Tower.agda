{-# OPTIONS --two-level --without-K #-}

------------------------------------------------------------------------
-- The tower of cells K₃, K₄, K₅, …: each cell type is the Cayley translation
-- of the one before, over all the cells below it.
--
-- A level is a cell type ΠW m B over a signature context Γ, with the map θ
-- from the extended signature (and a base object) into the translated
-- signature, sending the base object to the new object (yl) and natural over
-- the projection (nθ).  Next builds the next level:
--
--   * the next cell type K' = ΠW (m+1) (𝒞T B [ κ m , u ]), with κ the
--     canonical substitution (Translation.CanonicalSubstitution) and u
--     the cell applied to its word (appVL in Translation.Application);
--   * the J-extension ĉ of the next cell c', by Translation.CellExtension
--     over the datum at θ after the weakening, with the base case c'
--     applied to its word: its type is the motive at the section, by CC
--     in Translation.JExtensionBase on the substitution and appLN in
--     Translation.ApplicationNaturality on the application;
--   * the next θ' = ((θ ∘ s , c) , ĉ).
--
-- tower n is the level of K_{n+3}; K₃ is the associator (Translation.Words),
-- and θ at level 3 is the identity, the base context of the translation
-- being the associator and the base object.
------------------------------------------------------------------------

module Cayley.Correctness.Translation.Tower where

open import Agda.Primitive
open import Agda.Builtin.Equality
open import Cayley.Correctness.Syntax.Base
open Syntax
open Check using (vh)
open import Cayley.Correctness.Syntax.Conversions
open import Cayley.Correctness.Translation.ConversionLemmas
open import Cayley.Correctness.Translation.Translation
open import Cayley.Correctness.Translation.Words
import Cayley.Correctness.Translation.CanonicalSubstitution as SC
open SC using (pwk2 ; pvz2 ; lvz)
open import Cayley.Correctness.Translation.PulledBackTelescope
open import Cayley.Correctness.Translation.JExtension
open import Cayley.Correctness.Translation.SingletonChain
open import Cayley.Correctness.Translation.Application using (appL ; appVL)
open import Cayley.Correctness.Translation.ApplicationNaturality using (appLN)
open import Cayley.Correctness.Translation.CellExtension
open import Cayley.Correctness.Translation.JExtensionBase using (module CanonChain ; module SecL ; Lwk)

record Lvl : SSet where
  constructor lev
  field
    Γ  : Con
    m  : ℕᵉ
    B  : Ty (Γ ▷W m)
    θ  : Sub ((Γ ▷ ΠW m B) ▷o) (𝒞C Γ)
    yl : 𝒞y Γ [ θ ]o ≡ˢ oz
    nθ : 𝒞p Γ ∘ θ ≈s wk ∘ wko

module Next (L : Lvl) where

  open Lvl L

  Ξ : Con
  Ξ = Γ ▷ ΠW m B

  -- The next cell type.
  κ : Sub (Ξ ▷W suc m) (𝒞C (Γ ▷W m))
  κ = SC.Canon.κ θ yl m

  u : Tm (Ξ ▷W suc m) (B [ 𝒞p (Γ ▷W m) ]T [ κ ]T)
  u = coe ([]sq (sym≈s (SC.NatK.natκ θ yl wk nθ m))) (appVL m [ wko ∘ wk ]t)

  B' : Ty (Ξ ▷W suc m)
  B' = 𝒞T B [ κ , u ]T

  K' : Ty Ξ
  K' = ΠW (suc m) B'

  -- The datum of the J-extension of the next cell.
  Ξ' : Con
  Ξ' = Ξ ▷ K'

  s : Sub (Ξ' ▷o) (Ξ ▷o)
  s = wk ↑o

  ns : 𝒞p Γ ∘ (θ ∘ s) ≈s wk ∘ (wk ∘ wko)
  ns = sym≈s ∘∘ ∙s ∘C nθ refl≈s ∙s ∘∘ ∙s ∘C refl≈s wko∘↑o

  f : Tm (Ξ' ▷o) (ΠW m B [ 𝒞p Γ ]T [ θ ∘ s ]T)
  f = coe ([]sq (sym≈s ns)) (vz [ wk ∘ wko ]t)

  b : PB Γ
  b = pb (Ξ' ▷o) (Ξ' ▷o) id (𝒞p Γ ∘ (θ ∘ s)) (θ ∘ s) (sym≈s ∘id)

  -- The next cell, applied to its word.
  Pk : Sub (Ξ' ▷o) Ξ
  Pk = wko ∘ s

  tk : Tm (Ξ' ▷o) (K' [ Pk ]T)
  tk = coe (tr≈ ([]sq (sym≈s wko∘↑o)) [∘]) (vz [ wko ]t)

  ι' : Sub (JCell.Ψ₀ m B b f) (Ξ' ▷o ▷W suc m)
  ι' = (wk ,o (JExt.yW (𝒞y Γ [ θ ∘ s ]o) m [ wk ]o)) , coe (tr≈ hom[] (sym≈ hom[])) vz

  ν₀ : Sub (JCell.Ψ₀ m B b f) (Ξ ▷W suc m)
  ν₀ = liftW (suc m) Pk ∘ ι'

  d₀ : Tm (JCell.Ψ₀ m B b f) (B' [ liftW (suc m) Pk ]T [ ι' ]T)
  d₀ = appL (suc m) Pk tk [ ι' ]t

  -- Its substitution is the chain map at the section.
  c1 : (wko ∘ wk) ∘ ν₀ ≈s liftW m (wko ∘ s) ∘ wk
  c1 = sym≈s ∘∘ ∙s ∘C (Lwk m Pk) refl≈s ∙s ∘∘ ∙s ∘C refl≈s (∘∘ ∙s ∘C refl≈s wk∘, ∙s wko∘,o)

  c3 : vh {a = oz} {b = oso (fstW m)} [ ν₀ ]t ≅ JCell.w₀ m B b f
  c3 = ≅[] ≅coe ≅∙ lvz ≅∙ ≅vz ≅∙ ≅coe ≅∙ ≅sym ≅coe

  CCν : κ ∘ ν₀ ≈s ChainMap.ρG (θ ∘ s) m (JCell.Ψ₀ m B b f) wk (JCell.w₀ m B b f)
                  ∘ JExt.sec (𝒞y Γ [ θ ∘ s ]o) m (JCell.Ψ₀ m B b f) wk (JCell.w₀ m B b f)
  CCν = CanonChain.CC θ yl s m (JCell.Ψ₀ m B b f) wk (JCell.w₀ m B b f) ν₀ c1 reflˢ c3

  -- Its application is f applied to the chain's word, at the section.
  B2 : u [ ν₀ ]t ≅ JCell.appE m B b f [ JExt.sec (𝒞y Γ [ θ ∘ s ]o) m (JCell.Ψ₀ m B b f) wk (JCell.w₀ m B b f) ]t
  B2 = ≅[] ≅coe ≅∙ ≅[∘] ≅∙ ≅[≈s] c1 ≅∙ ≅sym ≅[∘]
       ≅∙ ≅[] (appLN m wk vz Pk (𝒞p Γ ∘ (θ ∘ s)) (JCell.F m B b f) (∘C refl≈s wko∘↑o ∙s sym≈s ns)
                     (≅[≈s] wko∘↑o ≅∙ ≅sym (≅coe ≅∙ ≅coe)))
       ≅∙ ≅sym (≅[] ≅coe ≅∙ ≅[∘]
                ≅∙ ≅[≈s] (∘∘ ∙s ∘C refl≈s (SecL.secL (𝒞y Γ [ θ ∘ s ]o) m (JCell.Ψ₀ m B b f) wk (JCell.w₀ m B b f))
                          ∙s ∘id))

  Wd : (κ , u) ∘ ν₀ ≈s (JCell.ρE m B b f , JCell.appE m B b f)
                       ∘ JExt.sec (𝒞y Γ [ θ ∘ s ]o) m (JCell.Ψ₀ m B b f) wk (JCell.w₀ m B b f)
  Wd = ≈sV (sym≈s ∘∘ ∙s ∘C wk∘, refl≈s ∙s CCν ∙s sym≈s (sym≈s ∘∘ ∙s ∘C wk∘, refl≈s))
           (≅sym ≅[∘] ≅∙ ≅[] ≅vz ≅∙ B2 ≅∙ ≅sym (≅sym ≅[∘] ≅∙ ≅[] ≅vz))

  d : Tm (JCell.Ψ₀ m B b f)
         (JCell.D m B b f [ JExt.sec (𝒞y Γ [ θ ∘ s ]o) m (JCell.Ψ₀ m B b f) wk (JCell.w₀ m B b f) ]T)
  d = coe (tr≈ (tr≈ [∘] [∘]) (tr≈ ([≈s] Wd) (sym≈ [∘]))) d₀

  -- The J-extension of the next cell.
  ĉ : Tm (Ξ' ▷o) (𝒞T (ΠW m B) [ (θ ∘ s) , f ]T)
  ĉ = JCell.ĉ m B b f d

  -- The next level.
  θ' : Sub (Ξ' ▷o) (𝒞C Ξ)
  θ' = ((θ ∘ s) , f) , ĉ

  yl' : 𝒞y Ξ [ θ' ]o ≡ˢ oz
  yl' = apˢ (_[ s ]o) yl

  nθ' : 𝒞p Ξ ∘ θ' ≈s wk ∘ wko
  nθ' = ≈sV (pwk2 ∙s ns) (pvz2 ≅∙ ≅coe)

  next : Lvl
  next = lev Ξ (suc m) B' θ' yl' nθ'

------------------------------------------------------------------------
-- The tower.

L₃ : Lvl
L₃ = lev ε (suc zero) bodyα id reflˢ (εη ∙s sym≈s εη)

tower : ℕᵉ → Lvl
tower zero    = L₃
tower (suc n) = Next.next (tower n)

-- The signature context of K_{n+4}, and K_{n+4}.
Σ : ℕᵉ → Con
Σ n = Next.Ξ (tower n)

K : (n : ℕᵉ) → Ty (Σ n)
K n = Next.K' (tower n)

-- Each signature extends the previous one by its cell.  Stated at a
-- variable level, where it holds by reflˢ at no cost; at a concrete level
-- the checker would reduce ΠW and compare the cell bodies in two partial
-- reductions.
ΣS : (n : ℕᵉ) → Σ (suc n) ≡ˢ Σ n ▷ K n
ΣS n = reflˢ
