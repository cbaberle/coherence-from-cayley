{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- At every level, the base point θ of the next level reads the next cell
-- only through its values at the words that start at the base object.
--
-- This combines the naturality of the chain (Support.SingletonChain,
-- Support.ChainMap), of the telescope (Support.Telescope), and of the
-- J-extension (Support.CellExtension) under a change of base.
--
-- At a level L (Translation.Tower.Next L), with Ξ' = Ξ ▷ K' and the next
-- cell c' the variable of K':
--
--   R        the type over Ξ ▷o of the cell's values at the words rooted
--            at the base object y: ΠW m (Π (hom y (fst m)) T₀), with T₀
--            the J-extension's motive at the section over the base
--            (Ξ ▷o, θ);
--   rst      (s , r) : Ξ' ▷o → Ξ ▷o ▷ R, with r the λ-closure of the
--            base case d (c' applied to its word, rooted at y);
--   θ̂        ((θ ∘ wk , f̂) , ĉ̂) : Ξ ▷o ▷ R → 𝒞C Ξ, with ĉ̂ the
--            J-extension whose base case reads only the variable of R;
--   θfact    θ' ≈s θ̂ ∘ rst.
--
-- So every reading of θ' (Interp at either model, the relational one, Ω) is
-- the reading of θ̂ after the reading of rst, by the interpretation of the
-- conversion (an outer equality); and rst reads c' only through d, at words
-- rooted at y.  The proof is Support.CellExtension's naturality, twice:
-- along wk (to put the motive over the base without R) and along rst, with
-- the β-law Support.WordLambda.appLβ for r.
------------------------------------------------------------------------

module Cayley.Comparison.Support.Factorisation where

open import Agda.Primitive
open import Agda.Builtin.Equality
open import Cayley.Correctness.Syntax.Base
open Syntax
open import Cayley.Correctness.Syntax.Conversions
open import Cayley.Correctness.Translation.Translation
open import Cayley.Correctness.Translation.Words
open import Cayley.Correctness.Translation.PulledBackTelescope
open import Cayley.Correctness.Translation.JExtension
open import Cayley.Correctness.Translation.CellExtension
open import Cayley.Correctness.Translation.Tower using (Lvl ; module Lvl ; module Next)
open import Cayley.Correctness.Translation.Application using (ll ; appL)
open import Cayley.Correctness.Translation.ApplicationNaturality using (appLN ; liftWF ; module LN)
open import Cayley.Correctness.Translation.Composition using (∘,≅)
open import Cayley.Comparison.Support.CellExtension using (module JCellN)
open import Cayley.Comparison.Support.WordLambda using (lamW ; llβ ; appLβ)

-- A pullback datum over its own context.
Sd : {Γ : Con} (Y : Con) (ρ : Sub Y (𝒞C Γ)) → PB Γ
Sd {Γ} Y ρ = pb Y Y id (𝒞p Γ ∘ ρ) ρ (sym≈s ∘id)

module AtL (L : Lvl) where

  open Lvl L
  open Next L

  ----------------------------------------------------------------------
  -- The J-extension over the base (Ξ ▷o, θ), without the next cell.

  b⁻ : PB Γ
  b⁻ = Sd (Ξ ▷o) θ

  f⁻ : Tm (Ξ ▷o) (ΠW m B [ 𝒞p Γ ]T [ θ ]T)
  f⁻ = coe ([]sq (sym≈s nθ)) (vz [ wko ]t)

  module J⁻ = JCell m B b⁻ f⁻

  T₀ : Ty J⁻.Ψ₀
  T₀ = J⁻.D [ JExt.sec (y' b⁻) m J⁻.Ψ₀ J⁻.τ₀ J⁻.w₀ ]T

  -- The cell's values at the words rooted at the base object.
  R : Ty (Ξ ▷o)
  R = ΠW m (Π (hom (JExt.yW (y' b⁻) m) (fstW m)) T₀)

  Ŷ : Con
  Ŷ = Ξ ▷o ▷ R

  ----------------------------------------------------------------------
  -- The J-extension over Ŷ, its base case the variable of R.

  b̂ : PB Γ
  b̂ = Sd Ŷ (θ ∘ wk)

  f̂ : Tm Ŷ (ΠW m B [ 𝒞p Γ ]T [ θ ∘ wk ]T)
  f̂ = coe [∘] (f⁻ [ wk ]t)

  module N1 = JCellN m B b⁻ b̂ wk refl≈s f⁻ f̂ (≅sym ≅coe)
  module Ĵ = JCell m B b̂ f̂

  d̂ : Tm Ĵ.Ψ₀ (Ĵ.D [ JExt.sec (y' b̂) m Ĵ.Ψ₀ Ĵ.τ₀ Ĵ.w₀ ]T)
  d̂ = coe (sym≈ N1.eDs) (ll (liftW m wk) N1.eh (appL m wk (vz {A = R})))

  ĉ̂ : Tm Ŷ (𝒞T (ΠW m B) [ (θ ∘ wk) , f̂ ]T)
  ĉ̂ = Ĵ.ĉ d̂

  θ̂ : Sub Ŷ (𝒞C Ξ)
  θ̂ = ((θ ∘ wk) , f̂) , ĉ̂

  ----------------------------------------------------------------------
  -- The restriction.

  ef₃ : f⁻ [ s ]t ≅ f
  ef₃ = ≅[] ≅coe ≅∙ ≅[∘] ≅∙ ≅[≈s] wko∘↑o ≅∙ ≅sym ≅coe

  module N3 = JCellN m B b⁻ b s refl≈s f⁻ f ef₃

  Er : ΠW m (Π (hom (JExt.yW (y' b) m) (fstW m)) (JCell.D m B b f [ JExt.sec (y' b) m (JCell.Ψ₀ m B b f) wk (JCell.w₀ m B b f) ]T))
       ≈ R [ s ]T
  Er = sym≈ (tr≈ (ΠW[] m) (ΠWC m (tr≈ (ΠS N3.eh) (ΠC₂ (sym≈ N3.eDs)))))

  r : Tm (Ξ' ▷o) (R [ s ]T)
  r = coe Er (lamW m (lam d))

  rst : Sub (Ξ' ▷o) Ŷ
  rst = s , r

  R₂ : (θ ∘ wk) ∘ rst ≈s θ ∘ s
  R₂ = ∘∘ ∙s ∘C refl≈s wk∘,

  ef₂ : f̂ [ rst ]t ≅ f
  ef₂ = ≅[] ≅coe ≅∙ ≅[∘] ≅∙ ≅[≈s] wk∘, ≅∙ ef₃

  module N2 = JCellN m B b̂ b rst R₂ f̂ f ef₂

  -- The base case is the restricted one, read back.
  ed₂ : d ≅ d̂ [ N2.σΨ ]t
  ed₂ = ≅sym (≅[] ≅coe
              ≅∙ LN.lay (liftW m wk) N1.eh (liftW m rst) N2.eh (liftW m s) N3.eh (liftWF m wk rst s wk∘,)
                        (appL m wk (vz {A = R})) (appL m s r) (appLN m wk vz rst s r wk∘, ≅vz)
              ≅∙ llβ (liftW m s) N3.eh (appL m s r) d (sym≈ N3.eDs)
                     (appLβ m s r (lam d) (tr≈ (ΠS N3.eh) (ΠC₂ (sym≈ N3.eDs))) ≅coe))

  ----------------------------------------------------------------------
  -- The factorisation.

  ĉfact : ĉ ≅ ĉ̂ [ rst ]t
  ĉfact = N2.ĉN d̂ d ed₂

  θfact : θ' ≈s θ̂ ∘ rst
  θfact = sym≈s (∘,≅ (∘,≅ R₂ ef₂) (≅sym ĉfact))
