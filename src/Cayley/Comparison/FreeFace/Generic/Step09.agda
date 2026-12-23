{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- The canonical substitution, factorised through the restricted cell,
-- projects to the word and the base, without reading the restricted cell.
--
-- At a level L of the tower, with Support.Factorisation's restriction (Ŷ,
-- θ̂, rst) and Support.CanonicalSubstitution's factorisation κ' ≈s K̂ ∘ σ̂
-- one level up:
--
--   θ̂proj   𝒞p Ξ ∘ θ̂ ≈s wko ∘ wk: the restricted J-extension projects to
--           the base (as Translation.Tower.Next.nθ' does for θ');
--   Kproj   𝒞p (Γ' ▷W m') ∘ K̂ ≈s liftW m' (𝒞p Γ' ∘ θ̂) ∘ wk: the chain map
--           at the section projects to the word, lifted along the
--           projection of θ̂ (Translation.CellExtension.NatChain.natρG and
--           Translation.JExtensionBase.SecL.secL).
--
-- So the projected point of δ := ⟦ K̂ ⟧ at a point of Ψ̂ reads only the
-- word and the base of Ŷ without the restricted cell.
------------------------------------------------------------------------

module Cayley.Comparison.FreeFace.Generic.Step09 where

open import Agda.Primitive
open import Agda.Builtin.Equality
open import Cayley.Correctness.Syntax.Base
open Syntax
open import Cayley.Correctness.Syntax.Conversions
open import Cayley.Correctness.Translation.ConversionLemmas using (≈sV)
open import Cayley.Correctness.Translation.Translation
open import Cayley.Correctness.Translation.Words
open import Cayley.Correctness.Translation.CanonicalSubstitution using (pwk2 ; pvz2)
open import Cayley.Correctness.Translation.CellExtension using (module NatChain)
open import Cayley.Correctness.Translation.SingletonChain using (module ChainMap)
open import Cayley.Correctness.Translation.JExtension using (module JExt)
open import Cayley.Correctness.Translation.JExtensionBase using (module SecL)
open import Cayley.Correctness.Translation.Tower using (Lvl ; module Lvl ; module Next)
import Cayley.Comparison.Support.Factorisation as HF
import Cayley.Comparison.Support.CanonicalSubstitution as HK

module AtL (L : Lvl) where

  open Lvl L using (Γ ; m ; θ ; nθ)
  open HF.AtL L using (θ̂)

  -- The restricted J-extension projects to the base.
  θ̂proj : 𝒞p (Next.Ξ L) ∘ θ̂ ≈s wko ∘ wk
  θ̂proj = ≈sV (pwk2 ∙s (sym≈s ∘∘ ∙s ∘C nθ refl≈s ∙s ∘∘))
               (pvz2 ≅∙ ≅coe ≅∙ ≅[] ≅coe ≅∙ ≅[∘])

------------------------------------------------------------------------
-- The chain map at the section projects to the word, for any
-- factorisation of θ at any level (generic in the word length, so that
-- nothing unfolds; instantiate at Support.CanonicalSubstitution.AtL.L').

module KP (L₀ : Lvl) {Ŷ₀ : Con} (θ₀ : Sub Ŷ₀ (𝒞C (Lvl.Γ L₀))) (rst₀ : Sub (Next.Ξ L₀ ▷o) Ŷ₀)
          (eπ : θ₀ ∘ rst₀ ≈s Lvl.θ L₀ ∘ id) where

  open HK.KF.Fact L₀ θ₀ rst₀ eπ using (ŷ ; Ψ̂ ; ŵ ; K̂)

  private
    Γ₀ : Con
    Γ₀ = Lvl.Γ L₀
    m₀ : ℕᵉ
    m₀ = Lvl.m L₀
    module NC = NatChain {Γ₀} {Ŷ₀} θ₀
    module SL = SecL {Ŷ₀} ŷ
    module CM = ChainMap {Γ₀} {Ŷ₀} θ₀
    module JE = JExt {Ŷ₀} ŷ

    natK : 𝒞p (Γ₀ ▷W m₀) ∘ CM.ρG m₀ Ψ̂ wk ŵ ≈s liftW m₀ (𝒞p Γ₀ ∘ θ₀) ∘ (wk ∘ JE.wkE m₀ Ψ̂ wk ŵ)
    natK = NC.natρG m₀ Ψ̂ wk ŵ

    secK : (wk ∘ JE.wkE m₀ Ψ̂ wk ŵ) ∘ JE.sec m₀ Ψ̂ wk ŵ ≈s wk
    secK = ∘∘ ∙s ∘C refl≈s (SL.secL m₀ Ψ̂ wk ŵ) ∙s ∘id

  Kproj : 𝒞p (Γ₀ ▷W m₀) ∘ K̂ ≈s liftW m₀ (𝒞p Γ₀ ∘ θ₀) ∘ wk
  Kproj = sym≈s ∘∘ ∙s ∘C natK refl≈s ∙s ∘∘ ∙s ∘C refl≈s secK
