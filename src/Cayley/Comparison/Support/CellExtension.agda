{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- The J-extension of a cell commutes with substitution in its base context,
-- so it reads that context only through the base point, the cell, and the
-- base case.
--
-- Over a morphism of pullback data σ' : Y b₁ → Y b₀ with
-- R : ρ b₀ ∘ σ' ≈s ρ b₁, a function f₁ ≅ f₀ [ σ' ] and a base case
-- d₁ ≅ d₀ [ σΨ ] (σΨ the lift of σ' to the chain's base Ψ₀),
--
--   ĉN   JCell.ĉ m B b₁ f₁ d₁ ≅ JCell.ĉ m B b₀ f₀ d₀ [ σ' ].
--
-- The pieces: the chain's morphism (Support.SingletonChain.σE), the chain
-- map (Support.ChainMap.ρGN) and f applied along it
-- (Translation.ApplicationNaturality.appLN), hence the motive; the
-- J-extension (JEN); ζ along the telescope's morphism
-- (Support.Telescope.σPW) by Translation.CanonicalPoint.monoC, from Zeta.L1,
-- L2, ωN and RPW; the λ-closure (lamPBN).  So the J-extension reads its base
-- context only through ρ b, f, and the base case.
------------------------------------------------------------------------

module Cayley.Comparison.Support.CellExtension where

open import Agda.Primitive
open import Agda.Builtin.Equality
open import Cayley.Correctness.Syntax.Base
open Syntax
open import Cayley.Correctness.Syntax.Conversions
open import Cayley.Correctness.Translation.ConversionLemmas using (homˢ ; oConv ; ≈sV)
open import Cayley.Correctness.Translation.Translation
open import Cayley.Correctness.Translation.Words
open import Cayley.Correctness.Translation.CanonicalSubstitution using (wkW)
open import Cayley.Correctness.Translation.PulledBackTelescope
open import Cayley.Correctness.Translation.JExtension
open import Cayley.Correctness.Translation.TelescopeToChain using (module Zeta)
open import Cayley.Correctness.Translation.CellExtension
open import Cayley.Correctness.Translation.ApplicationNaturality using (appLN)
open import Cayley.Correctness.Translation.JExtensionBase using (wkWL ; fL)
open import Cayley.Correctness.Translation.CanonicalPoint using (monoC)
open import Cayley.Correctness.Translation.Composition using (∘,≅)
open import Cayley.Comparison.Support.SingletonChain using (letL ; module BC)
open import Cayley.Comparison.Support.ChainMap using (module ChainN)
open import Cayley.Comparison.Support.Telescope using (lwk' ; σPW ; RPW ; ωN ; lamPB≅ ; lamPBN)

module JCellN {Γ : Con} (m : ℕᵉ) (B : Ty (Γ ▷W m)) (b₀ b₁ : PB Γ) (σ' : Sub (Y b₁) (Y b₀))
              (R : ρ b₀ ∘ σ' ≈s ρ b₁)
              (f₀ : Tm (Y b₀) (ΠW m B [ 𝒞p Γ ]T [ ρ b₀ ]T)) (f₁ : Tm (Y b₁) (ΠW m B [ 𝒞p Γ ]T [ ρ b₁ ]T))
              (ef : f₀ [ σ' ]t ≅ f₁) where

  module J₀ = JCell m B b₀ f₀
  module J₁ = JCell m B b₁ f₁

  open ChainN (ρ b₀) (ρ b₁) σ' R
  open BC (𝒞y Γ [ ρ b₀ ]o) (𝒞y Γ [ ρ b₁ ]o) σ' (oConv R (𝒞y Γ))

  -- The chain's base.
  ey' : JExt.yW (y' b₀) m [ liftW m σ' ]o ≡ˢ JExt.yW (y' b₁) m
  ey' = oConv (wkWL m σ') (y' b₀) ∙ˢ apˢ (_[ wkW m ]o) (oConv R (𝒞y Γ))

  eh : hom (JExt.yW (y' b₁) m) (fstW m) ≈ hom (JExt.yW (y' b₀) m) (fstW m) [ liftW m σ' ]T
  eh = tr≈ (homˢ (symˢ ey') (symˢ (fL m σ'))) (sym≈ hom[])

  σΨ : Sub J₁.Ψ₀ J₀.Ψ₀
  σΨ = liftW m σ' ↑ ∘ cc eh

  eτ : J₀.τ₀ ∘ σΨ ≈s liftW m σ' ∘ J₁.τ₀
  eτ = lwk'

  ew : J₀.w₀ [ σΨ ]t ≅ J₁.w₀
  ew = ≅[] ≅coe ≅∙ letL ≅∙ ≅sym ≅coe

  J₀sec : Sub J₀.Ψ₀ J₀.E₀
  J₀sec = J.sec m J₀.Ψ₀ J₀.τ₀ J₀.w₀

  J₁sec : Sub J₁.Ψ₀ J₁.E₀
  J₁sec = J₁.sec m J₁.Ψ₀ J₁.τ₀ J₁.w₀

  -- The chains.
  κE : Sub J₁.E₀ J₀.E₀
  κE = σE m σΨ J₀.τ₀ J₁.τ₀ eτ J₀.w₀ J₁.w₀ ew

  ρEN : J₀.ρE ∘ κE ≈s J₁.ρE
  ρEN = ρGN m σΨ J₀.τ₀ J₁.τ₀ eτ J₀.w₀ J₁.w₀ ew

  eWE : J.wkE m J₀.Ψ₀ J₀.τ₀ J₀.w₀ ∘ κE ≈s σΨ ∘ J₁.wkE m J₁.Ψ₀ J₁.τ₀ J₁.w₀
  eWE = wkEN m σΨ J₀.τ₀ J₁.τ₀ eτ J₀.w₀ J₁.w₀ ew

  appEN : J₀.appE [ κE ]t ≅ J₁.appE
  appEN = ≅[] ≅coe ≅∙ ≅[∘] ≅∙ ≅[≈s] W' ≅∙ ≅sym ≅[∘]
          ≅∙ ≅[] (appLN m J₀.P J₀.F σ' J₁.P J₁.F (∘∘ ∙s ∘C refl≈s R) (≅[] ≅coe ≅∙ ef ≅∙ ≅sym ≅coe))
          ≅∙ ≅sym ≅coe
    where
      W' : (J₀.τ₀ ∘ J.wkE m J₀.Ψ₀ J₀.τ₀ J₀.w₀) ∘ κE ≈s liftW m σ' ∘ (J₁.τ₀ ∘ J₁.wkE m J₁.Ψ₀ J₁.τ₀ J₁.w₀)
      W' = ∘∘ ∙s ∘C refl≈s eWE ∙s sym≈s ∘∘ ∙s ∘C eτ refl≈s ∙s ∘∘

  -- The motive.
  eD : J₁.D ≈ J₀.D [ κE ]T
  eD = sym≈ (tr≈ [∘] ([≈s] (∘,≅ ρEN appEN)))

  -- The telescope.
  σP : Sub (Y (PBW m b₁)) (Y (PBW m b₀))
  σP = σPW m b₀ b₁ σ' R

  ψN : J₀.ψ₀ ∘ σP ≈s σΨ ∘ J₁.ψ₀
  ψN = ≈sV (sym≈s ∘∘ ∙s ∘C wk∘, refl≈s ∙s ωN m b₀ b₁ σ' R
            ∙s sym≈s (sym≈s ∘∘ ∙s ∘C lwk' refl≈s ∙s ∘∘ ∙s ∘C refl≈s wk∘,))
           (≅sym ≅[∘] ≅∙ ≅[] (≅vz ≅∙ ≅coe) ≅∙ ≅[∘] ≅∙ ≅[≈s] (RPW m b₀ b₁ σ' R)
            ≅∙ ≅sym (≅sym ≅[∘] ≅∙ ≅[] letL ≅∙ ≅vz ≅∙ ≅coe))

  ζN : J₀.ζ ∘ σP ≈s κE ∘ J₁.ζ
  ζN = monoC (ρ b₀) m J₀.Ψ₀ J₀.τ₀ J₀.w₀ (J₀.ζ ∘ σP) (κE ∘ J₁.ζ)
         (sym≈s ∘∘ ∙s ∘C (Zeta.L1 b₀ m J₀.Ψ₀ J₀.τ₀ J₀.w₀ J₀.ψ₀ id J₀.C1 J₀.C2) refl≈s ∙s ψN
          ∙s sym≈s (sym≈s ∘∘ ∙s ∘C eWE refl≈s ∙s ∘∘
                    ∙s ∘C refl≈s (Zeta.L1 b₁ m J₁.Ψ₀ J₁.τ₀ J₁.w₀ J₁.ψ₀ id J₁.C1 J₁.C2)))
         (sym≈s ∘∘ ∙s ∘C (Zeta.L2 b₀ m J₀.Ψ₀ J₀.τ₀ J₀.w₀ J₀.ψ₀ id J₀.C1 J₀.C2) refl≈s ∙s ∘∘ ∙s ∘C refl≈s id∘
          ∙s RPW m b₀ b₁ σ' R
          ∙s sym≈s (sym≈s ∘∘ ∙s ∘C ρEN refl≈s ∙s Zeta.L2 b₁ m J₁.Ψ₀ J₁.τ₀ J₁.w₀ J₁.ψ₀ id J₁.C1 J₁.C2 ∙s ∘id))

  -- The section, and the motive restricted to it.
  secE : κE ∘ J₁sec ≈s J₀sec ∘ σΨ
  secE = secN m σΨ J₀.τ₀ J₁.τ₀ eτ J₀.w₀ J₁.w₀ ew

  eDs : J₁.D [ J₁sec ]T ≈ J₀.D [ J₀sec ]T [ σΨ ]T
  eDs = eSec eD secE

  -- The J-extension, its body, and its λ-closure.
  module _ (d₀ : Tm J₀.Ψ₀ (J₀.D [ J.sec m J₀.Ψ₀ J₀.τ₀ J₀.w₀ ]T))
           (d₁ : Tm J₁.Ψ₀ (J₁.D [ J₁.sec m J₁.Ψ₀ J₁.τ₀ J₁.w₀ ]T)) (ed : d₁ ≅ d₀ [ σΨ ]t) where

    JN₁ : J₁.JE m J₁.Ψ₀ J₁.τ₀ J₁.w₀ J₁.D d₁ ≅ J.JE m J₀.Ψ₀ J₀.τ₀ J₀.w₀ J₀.D d₀ [ κE ]t
    JN₁ = JEN m σΨ J₀.τ₀ J₁.τ₀ eτ J₀.w₀ J₁.w₀ ew J₀.D d₀ J₁.D eD d₁ ed

    bodyN : J₁.body d₁ ≅ J₀.body d₀ [ σP ]t
    bodyN = ≅coe ≅∙ ≅[] JN₁ ≅∙ ≅[∘] ≅∙ ≅[≈s] (sym≈s ζN) ≅∙ ≅sym ≅[∘] ≅∙ ≅sym (≅[] ≅coe)

    ĉN : J₁.ĉ d₁ ≅ J₀.ĉ d₀ [ σ' ]t
    ĉN = ≅coe ≅∙ lamPB≅ m b₁ bodyN ≅∙ ≅sym (lamPBN m b₀ b₁ σ' R (J₀.body d₀)) ≅∙ ≅sym (≅[] ≅coe)
