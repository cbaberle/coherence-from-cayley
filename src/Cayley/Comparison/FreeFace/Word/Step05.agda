{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- The type of the restricted cell at a word is the type of the cell at the
-- longer word, as syntax.
--
-- The two types live over a context that does not contain the cell.
--
-- Support.Factorisation's T₀ is the motive of the J-extension over the datum
-- b⁻ = (Ξ ▷o, θ).  Translation.Tower.Next.Wd identifies the motive at the
-- datum b (over Ξ′ ▷o, with the next cell) with B′ at the word through the
-- base object; its proof never reads the next cell, but its context has it.
-- Here it is restated over Ξ ▷o:
--
--   bᵢ, Jᵢ    the datum (Ξ ▷o, θ ∘ id): CanonChain's form (θ ∘ s with
--             s := id), and its J-extension data;
--   ι′ᵢ, ν₀ᵢ  the word through the base object, as in Next;
--   Wdᵢ       (κ , u) ∘ ν₀ᵢ ≈s (ρE , appE) ∘ sec, Next.Wd's proof with
--             s := id;
--   N         Support.CellExtension's naturality from b⁻ to bᵢ along id;
--   E₀        B′ [ liftW (suc m) (wko ∘ id) ] [ ι′ᵢ ] ≈ T₀ [ N.σΨ ].
------------------------------------------------------------------------

module Cayley.Comparison.FreeFace.Word.Step05 where

open import Agda.Primitive
open import Agda.Builtin.Equality
open import Cayley.Correctness.Syntax.Base
open Syntax
open Check using (vh)
open import Cayley.Correctness.Syntax.Conversions
open import Cayley.Correctness.Translation.Translation
open import Cayley.Correctness.Translation.ConversionLemmas
open import Cayley.Correctness.Translation.Words
import Cayley.Correctness.Translation.CanonicalSubstitution as SC
open SC using (lvz)
open import Cayley.Correctness.Translation.PulledBackTelescope
open import Cayley.Correctness.Translation.JExtension
open import Cayley.Correctness.Translation.SingletonChain
open import Cayley.Correctness.Translation.ApplicationNaturality using (appLN)
open import Cayley.Correctness.Translation.CellExtension
open import Cayley.Correctness.Translation.JExtensionBase using (module CanonChain ; module SecL ; Lwk)
open import Cayley.Correctness.Translation.Tower using (Lvl ; module Lvl ; module Next)
import Cayley.Comparison.Support.Factorisation as HF
open import Cayley.Comparison.Support.CellExtension using (module JCellN)

module AtL (L : Lvl) where

  open Lvl L
  open Next L using (Ξ ; κ ; u ; B')

  bᵢ : PB Γ
  bᵢ = HF.Sd (Ξ ▷o) (θ ∘ id)

  nsᵢ : 𝒞p Γ ∘ (θ ∘ id) ≈s wk ∘ wko
  nsᵢ = ∘C refl≈s ∘id ∙s nθ

  fᵢ : Tm (Ξ ▷o) (ΠW m B [ 𝒞p Γ ]T [ θ ∘ id ]T)
  fᵢ = coe [∘] (HF.AtL.f⁻ L [ id ]t)

  module Jᵢ = JCell m B bᵢ fᵢ

  Pkᵢ : Sub (Ξ ▷o) Ξ
  Pkᵢ = wko ∘ id

  ι'ᵢ : Sub Jᵢ.Ψ₀ (Ξ ▷o ▷W suc m)
  ι'ᵢ = (wk ,o (JExt.yW (𝒞y Γ [ θ ∘ id ]o) m [ wk ]o)) , coe (tr≈ hom[] (sym≈ hom[])) vz

  ν₀ᵢ : Sub Jᵢ.Ψ₀ (Ξ ▷W suc m)
  ν₀ᵢ = liftW (suc m) Pkᵢ ∘ ι'ᵢ

  c1ᵢ : (wko ∘ wk) ∘ ν₀ᵢ ≈s liftW m (wko ∘ id) ∘ wk
  c1ᵢ = sym≈s ∘∘ ∙s ∘C (Lwk m Pkᵢ) refl≈s ∙s ∘∘ ∙s ∘C refl≈s (∘∘ ∙s ∘C refl≈s wk∘, ∙s wko∘,o)

  c3ᵢ : vh {a = oz} {b = oso (fstW m)} [ ν₀ᵢ ]t ≅ Jᵢ.w₀
  c3ᵢ = ≅[] ≅coe ≅∙ lvz ≅∙ ≅vz ≅∙ ≅coe ≅∙ ≅sym ≅coe

  CCνᵢ : κ ∘ ν₀ᵢ ≈s ChainMap.ρG (θ ∘ id) m Jᵢ.Ψ₀ wk Jᵢ.w₀ ∘ JExt.sec (𝒞y Γ [ θ ∘ id ]o) m Jᵢ.Ψ₀ wk Jᵢ.w₀
  CCνᵢ = CanonChain.CC θ yl id m Jᵢ.Ψ₀ wk Jᵢ.w₀ ν₀ᵢ c1ᵢ reflˢ c3ᵢ

  secᵢ : Sub Jᵢ.Ψ₀ Jᵢ.E₀
  secᵢ = JExt.sec (𝒞y Γ [ θ ∘ id ]o) m Jᵢ.Ψ₀ wk Jᵢ.w₀

  B2ᵢ : u [ ν₀ᵢ ]t ≅ Jᵢ.appE [ secᵢ ]t
  B2ᵢ = ≅[] ≅coe ≅∙ ≅[∘] ≅∙ ≅[≈s] c1ᵢ ≅∙ ≅sym ≅[∘]
       ≅∙ ≅[] (appLN m wk vz Pkᵢ (𝒞p Γ ∘ (θ ∘ id)) Jᵢ.F (∘C refl≈s ∘id ∙s sym≈s nsᵢ)
                     (≅[≈s] ∘id ≅∙ ≅sym (≅coe ≅∙ ≅coe ≅∙ ≅[] ≅coe ≅∙ ≅[id])))
       ≅∙ ≅sym (≅[] ≅coe ≅∙ ≅[∘]
                ≅∙ ≅[≈s] (∘∘ ∙s ∘C refl≈s (SecL.secL (𝒞y Γ [ θ ∘ id ]o) m Jᵢ.Ψ₀ wk Jᵢ.w₀) ∙s ∘id))

  Wdᵢ : (κ , u) ∘ ν₀ᵢ ≈s (Jᵢ.ρE , Jᵢ.appE) ∘ secᵢ
  Wdᵢ = ≈sV (sym≈s ∘∘ ∙s ∘C wk∘, refl≈s ∙s CCνᵢ ∙s sym≈s (sym≈s ∘∘ ∙s ∘C wk∘, refl≈s))
            (≅sym ≅[∘] ≅∙ ≅[] ≅vz ≅∙ B2ᵢ ≅∙ ≅sym (≅sym ≅[∘] ≅∙ ≅[] ≅vz))

  Eᵢ : B' [ liftW (suc m) Pkᵢ ]T [ ι'ᵢ ]T ≈ Jᵢ.D [ secᵢ ]T
  Eᵢ = tr≈ (tr≈ [∘] [∘]) (tr≈ ([≈s] Wdᵢ) (sym≈ [∘]))

  -- From b⁻ to bᵢ along id.
  module N = JCellN m B (HF.AtL.b⁻ L) bᵢ id refl≈s (HF.AtL.f⁻ L) fᵢ (≅sym ≅coe)

  E₀ : B' [ liftW (suc m) Pkᵢ ]T [ ι'ᵢ ]T ≈ HF.AtL.T₀ L [ N.σΨ ]T
  E₀ = tr≈ Eᵢ N.eDs
