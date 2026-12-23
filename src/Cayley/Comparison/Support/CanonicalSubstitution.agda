{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- The canonical substitution κ, which places a cell in its context, factors
-- through any factorisation of θ, the base point of the level.
--
-- The body of the next cell is 𝒞T B [ κ , u ], where u is the free face, the
-- top cell at a shorter word.  Support.Factorisation factorises θ through
-- the values of the top cell at the words that start at the base object,
-- which κ sends to the new root.  So above level 0, κ reads the top cell
-- only at words from the new root, and hence not at the free face, as the
-- free-face hypothesis (H1) needs.
--
--   sw m        Ξ ▷W m ▷o → Ξ ▷o ▷W m, the root moved in front of the
--               word (swL: liftW m wko ∘ sw m ≈s wko; swy, swf: the base
--               object and the first object);
--   KF.κchain   κ ≈s ChainMap.ρG (θ ∘ id) … ∘ sec … : by
--               Translation.JExtensionBase.CanonChain.CC at ν = id over the
--               base (Ξ ▷o, id), with the word τ = sw m ∘ wk.  The right
--               side reads Ξ only through θ (the chain map's base point);
--   KF.Fact.κfact
--               for any factorisation θ̂ ∘ rst ≈s θ ∘ id of θ through a
--               context Ŷ, κ ≈s K̂ ∘ σ̂, with K̂ the chain map of θ̂ at the
--               section over Ŷ and σ̂ = (liftW m rst ∘ τ , w): by
--               Support.ChainMap.ρGN and Support.SingletonChain.secN.
------------------------------------------------------------------------

module Cayley.Comparison.Support.CanonicalSubstitution where

open import Agda.Primitive
open import Agda.Builtin.Equality
open import Cayley.Correctness.Syntax.Base
open Syntax
open Check using (vh)
open import Cayley.Correctness.Syntax.Conversions
open import Cayley.Correctness.Translation.ConversionLemmas using (homˢ ; oConv ; ≈sV)
open import Cayley.Correctness.Translation.Translation
open import Cayley.Correctness.Translation.Words
open import Cayley.Correctness.Translation.CanonicalSubstitution using (wkW ; ≈soV ; lwk ; lvz)
import Cayley.Correctness.Translation.CanonicalSubstitution as SC
open import Cayley.Correctness.Translation.JExtension
open import Cayley.Correctness.Translation.SingletonChain
open import Cayley.Correctness.Translation.JExtensionBase using (module CanonChain ; wkWL ; fL)
open import Cayley.Correctness.Translation.Tower using (Lvl ; module Lvl ; module Next)
open import Cayley.Comparison.Support.SingletonChain using (module BC)
open import Cayley.Comparison.Support.ChainMap using (module ChainN)

------------------------------------------------------------------------
-- The root in front of the word.

module _ {Ξ : Con} where

  πs : (m : ℕᵉ) → Sub (Ξ ▷W suc m ▷o) (Ξ ▷W m ▷o)
  πs m = (wko ∘ (wk ∘ wko)) ,o oz

  sw : (m : ℕᵉ) → Sub (Ξ ▷W m ▷o) (Ξ ▷o ▷W m)
  swf : (m : ℕᵉ) → fstW m [ sw m ]o ≡ˢ oso (fstW m)

  sw zero = (((((((wkW zero ∘ wko) ,o oz) ,o oso (fstW zero)) ,o oso (os (os (oso oz)))) ,o oso (os (os oz)))
             , coe (tr≈ [∘] (tr≈ hom[] (sym≈ hom[]))) (vz [ wk ∘ wko ]t))
            , coe (tr≈ [∘] (tr≈ hom[] (sym≈ hom[]))) (vz [ wko ]t))
  sw (suc m) = ((sw m ∘ πs m) ,o oso (os oz))
               , coe (tr≈ [∘] (tr≈ hom[] (tr≈ (homˢ reflˢ (symˢ (apˢ (_[ πs m ]o) (swf m)))) (sym≈ hom[])))) (vz [ wko ]t)

  swf zero    = reflˢ
  swf (suc m) = reflˢ

  swy : (m : ℕᵉ) → oz {Γ = Ξ} [ wkW m ]o [ sw m ]o ≡ˢ oz {Γ = Ξ ▷W m}
  swy zero    = reflˢ
  swy (suc m) = apˢ (_[ πs m ]o) (swy m)

  swL : (m : ℕᵉ) (X : Sub (Ξ ▷o) Ξ) → X ≈s wko → liftW m X ∘ sw m ≈s wko
  swL zero X eX =
    ≈sV (lwk ∙s ∘C refl≈s wk∘, ∙s Q5) (lvz ≅∙ ≅vz ≅∙ ≅coe)
    where
      Q1 : X ∘ ((wkW zero ∘ wko) ,o oz) ≈s wko ∘ (wko ∘ (wko ∘ (wk ∘ (wk ∘ wko))))
      Q1 = ∘C eX refl≈s ∙s wko∘,o ∙s ∘∘ ∙s ∘C refl≈s (∘∘ ∙s ∘C refl≈s (∘∘ ∙s ∘C refl≈s ∘∘))
      E : {Θ Δ Γ' : Con} {L : Sub Δ Γ'} {S : Sub Θ Δ} {o : Obj Θ} → wko ∘ ((L ↑o) ∘ (S ,o o)) ≈s L ∘ S
      E = sym≈s ∘∘ ∙s ∘C wko∘↑o refl≈s ∙s ∘∘ ∙s ∘C refl≈s wko∘,o
      Q2 = ≈soV (E ∙s Q1) reflˢ
      Q3 = ≈soV (E ∙s Q2) reflˢ
      Q4 = ≈soV (E ∙s Q3) reflˢ
      Q5 = ≈sV (lwk ∙s ∘C refl≈s wk∘, ∙s Q4) (lvz ≅∙ ≅vz ≅∙ ≅coe)
  swL (suc m) X eX =
    ≈sV (lwk ∙s ∘C refl≈s wk∘, ∙s ↑o∘,o
         ∙s ≈soV (wko∘,o ∙s sym≈s ∘∘ ∙s ∘C (swL m X eX) refl≈s ∙s wko∘,o) reflˢ)
        (lvz ≅∙ ≅vz ≅∙ ≅coe)

------------------------------------------------------------------------
-- κ at a level, as a chain map; and through a factorisation of θ.

module KF (L : Lvl) where

  open Lvl L
  open Next L using (Ξ ; κ)

  y₁ : Obj (Ξ ▷o)
  y₁ = 𝒞y Γ [ θ ∘ id ]o

  τ : Sub (Ξ ▷W suc m) ((Ξ ▷o) ▷W m)
  τ = sw m ∘ wk

  ey : JExt.yW y₁ m [ τ ]o ≡ˢ os oz
  ey = apˢ (λ z → z [ wkW m ]o [ sw m ]o [ wk ]o) yl ∙ˢ apˢ (_[ wk ]o) (swy m)

  ef : fstW m [ τ ]o ≡ˢ os (oso (fstW m))
  ef = apˢ (_[ wk ]o) (swf m)

  w : Tm (Ξ ▷W suc m) (JExt.World y₁ m τ)
  w = coe (homˢ (symˢ ey) (symˢ ef)) (vh {a = oz} {b = oso (fstW m)})

  c1 : (wko ∘ wk) ∘ id ≈s liftW m (wko ∘ id) ∘ τ
  c1 = ∘id ∙s sym≈s (sym≈s ∘∘ ∙s ∘C (swL m (wko ∘ id) ∘id) refl≈s)

  -- κ reads Ξ only through θ.
  κchain : κ ≈s ChainMap.ρG (θ ∘ id) m (Ξ ▷W suc m) τ w ∘ JExt.sec y₁ m (Ξ ▷W suc m) τ w
  κchain = sym≈s ∘id ∙s CanonChain.CC θ yl id m (Ξ ▷W suc m) τ w id c1 (symˢ ey) (≅[id] ≅∙ ≅sym ≅coe)

  -- Through a factorisation of θ.
  module Fact {Ŷ : Con} (θ̂ : Sub Ŷ (𝒞C Γ)) (rst : Sub (Ξ ▷o) Ŷ) (eπ : θ̂ ∘ rst ≈s θ ∘ id) where

    ŷ : Obj Ŷ
    ŷ = 𝒞y Γ [ θ̂ ]o

    open ChainN θ̂ (θ ∘ id) rst eπ
    open BC ŷ y₁ rst (oConv eπ (𝒞y Γ))

    Ψ̂ : Con
    Ψ̂ = Ŷ ▷W m ▷ hom (J.yW m) (fstW m)

    ŵ : Tm Ψ̂ (J.World m wk)
    ŵ = coe hom[] vz

    eŷ : J.yW m [ liftW m rst ]o ≡ˢ J₁.yW m
    eŷ = oConv (wkWL m rst) ŷ ∙ˢ apˢ (_[ wkW m ]o) (oConv eπ (𝒞y Γ))

    Eσ : J₁.World m τ ≈ hom (J.yW m) (fstW m) [ liftW m rst ∘ τ ]T
    Eσ = sym≈ (tr≈ hom[] (homˢ (apˢ (_[ τ ]o) eŷ) (apˢ (_[ τ ]o) (fL m rst))))

    -- The point of the chain's base over Ŷ: the word and the root
    -- through rst.
    σ̂ : Sub (Ξ ▷W suc m) Ψ̂
    σ̂ = (liftW m rst ∘ τ) , coe Eσ w

    eτ : wk ∘ σ̂ ≈s liftW m rst ∘ τ
    eτ = wk∘,

    ew : ŵ [ σ̂ ]t ≅ w
    ew = ≅[] ≅coe ≅∙ ≅vz ≅∙ ≅coe

    K̂ : Sub Ψ̂ (𝒞C (Γ ▷W m))
    K̂ = ChainMap.ρG θ̂ m Ψ̂ wk ŵ ∘ J.sec m Ψ̂ wk ŵ

    κfact : κ ≈s K̂ ∘ σ̂
    κfact = κchain ∙s ∘C (sym≈s (ρGN m σ̂ wk τ eτ ŵ w ew)) refl≈s ∙s ∘∘
            ∙s ∘C refl≈s (secN m σ̂ wk τ eτ ŵ w ew) ∙s sym≈s ∘∘
