{-# OPTIONS --two-level --without-K #-}

------------------------------------------------------------------------
-- The base case of the J-extension of a cell is the cell applied to its
-- word: the substitutions on the two sides agree.
--
-- The base case of the J-extension of c_{k+1} is c_{k+1} applied to its
-- word, whose type is the body of K_{k+1} at the canonical substitution (κ
-- in Translation.CanonicalSubstitution); the motive at the chain's section
-- is the body at the chain map (Translation.SingletonChain) after the
-- section (sec in Translation.JExtension).  CC compares the two: κ m ∘ ν ≈s
-- ρG m Ψ τ w ∘ sec m Ψ τ w, for any map ν from the chain's base into the
-- extended word that agrees with τ on the word (c1), sends the new object to
-- the base object (c2), and the new letter to the first world (c3).  By
-- recursion on the word, as L2 in Translation.TelescopeToChain, from generic
-- comparisons of an object layer (SPO) and a letter layer (SPL); the step
-- passes to the shorter word at the singleton's endpoint (ν'), which at
-- reflV is τ m of Translation.CanonicalSubstitution after ν (Tν).
------------------------------------------------------------------------

module Cayley.Correctness.Translation.JExtensionBase where

open import Agda.Primitive
open import Agda.Builtin.Equality
open import Cayley.Correctness.Syntax.Base
open Syntax
open Check using (vh)
open import Cayley.Correctness.Syntax.Conversions
open import Cayley.Correctness.Translation.ConversionLemmas
open import Cayley.Correctness.Translation.Kernel
open import Cayley.Correctness.Translation.Translation
open import Cayley.Correctness.Translation.Words
import Cayley.Correctness.Translation.CanonicalSubstitution as SC
open SC using (wkW ; wW ; hvar ; kvar ; ≈soV ; lvz)
open import Cayley.Correctness.Translation.JExtension
open import Cayley.Correctness.Translation.SingletonChain

------------------------------------------------------------------------
-- Small facts.

≅rfl[] : {Γ Δ : Con} {A : Ty Γ} {a : Tm Γ A} {σ : Sub Δ Γ} → (rfl a) [ σ ]t ≅ rfl (a [ σ ]t)
≅rfl[] = ≈t→≅ rfl[] ≅∙ ≅coe

vzRefl : {Γ : Con} {A : Ty Γ} {a : Tm Γ A} → vz [ reflV a ]t ≅ rfl a
vzRefl = ≅[≈s] (reflV≈ IdV-at) ≅∙ ≅vz ≅∙ ≅coe

wwR : {Γ : Con} {A : Ty Γ} {a : Tm Γ A} → (wk ∘ wk) ∘ reflV a ≈s id
wwR = ∘∘ ∙s ∘C refl≈s wk∘reflV ∙s wk∘,

vzwR : {Γ : Con} {A : Ty Γ} {a : Tm Γ A} → vz [ wk ∘ reflV a ]t ≅ a
vzwR = ≅[≈s] wk∘reflV ≅∙ ≅vz ≅∙ ≅coe

wLc : {Γ Δ : Con} {A : Ty Γ} {L : Sub Δ Γ} {A' : Ty Δ} {e : A' ≈ A [ L ]T}
   → wk ∘ (_↑ {A = A} L ∘ cc e) ≈s L ∘ wk
wLc = sym≈s ∘∘ ∙s ∘C wk∘↑ refl≈s ∙s ∘∘ ∙s ∘C refl≈s wk∘,

wkoL : {Γ Δ Θ : Con} {L : Sub Δ Γ} {X : Sub Θ (Δ ▷o)} → wko ∘ ((L ↑o) ∘ X) ≈s L ∘ (wko ∘ X)
wkoL = sym≈s ∘∘ ∙s ∘C wko∘↑o refl≈s ∙s ∘∘

-- The first object, under a lift along the word.
fL : {Γ Δ : Con} (m : ℕᵉ) (σ : Sub Δ Γ) → fstW m [ liftW m σ ]o ≡ˢ fstW m
fL zero σ    = reflˢ
fL (suc m) σ = reflˢ

-- The shorter word under a lift.
Lwk : {Γ Δ : Con} (m : ℕᵉ) (σ : Sub Δ Γ) → (wko ∘ wk) ∘ liftW (suc m) σ ≈s liftW m σ ∘ (wko ∘ wk)
Lwk m σ = ∘∘ ∙s ∘C refl≈s wLc ∙s sym≈s ∘∘ ∙s ∘C wko∘↑o refl≈s ∙s ∘∘

-- The projection of a word under a lift.
wkWL : {Γ Δ : Con} (m : ℕᵉ) (σ : Sub Δ Γ) → wkW m ∘ liftW m σ ≈s σ ∘ wkW m
wkWL zero σ =
  ∘∘ ∙s ∘C refl≈s (∘∘ ∙s ∘C refl≈s (∘∘ ∙s ∘C refl≈s A1 ∙s wkoL) ∙s wkoL) ∙s wkoL
  where A1 = ∘∘ ∙s ∘C refl≈s wLc ∙s sym≈s ∘∘ ∙s ∘C wLc refl≈s ∙s ∘∘
wkWL (suc m) σ =
  ∘∘ ∙s ∘C refl≈s (Lwk m σ) ∙s sym≈s ∘∘ ∙s ∘C (wkWL m σ) refl≈s ∙s ∘∘

------------------------------------------------------------------------
-- Layers of two translated substitutions, compared after two maps.

SPO : {X Y₁ Y₂ Z : Con} (y : Obj X) (ρ₁ : Sub Y₁ X) (o₁ : Obj Y₁) {y₁ : Obj Y₁} (yl₁ : y [ ρ₁ ]o ≡ˢ y₁)
      (w₁ : Tm Y₁ (hom y₁ o₁)) (ρ₂ : Sub Y₂ X) (o₂ : Obj Y₂) {y₂ : Obj Y₂} (yl₂ : y [ ρ₂ ]o ≡ˢ y₂)
      (w₂ : Tm Y₂ (hom y₂ o₂)) (X₁ : Sub Z Y₁) (X₂ : Sub Z Y₂)
    → ρ₁ ∘ X₁ ≈s ρ₂ ∘ X₂ → o₁ [ X₁ ]o ≡ˢ o₂ [ X₂ ]o → w₁ [ X₁ ]t ≅ w₂ [ X₂ ]t
    → SPairoG y ρ₁ o₁ yl₁ w₁ ∘ X₁ ≈s SPairoG y ρ₂ o₂ yl₂ w₂ ∘ X₂
SPO y ρ₁ o₁ yl₁ w₁ ρ₂ o₂ yl₂ w₂ X₁ X₂ e₁ e₂ e₃ =
  ≈sV (sym≈s ∘∘ ∙s ∘C wk∘, refl≈s ∙s ,o∘
       ∙s ≈soV (wko∘,o ∙s e₁ ∙s sym≈s wko∘,o) e₂
       ∙s sym≈s (sym≈s ∘∘ ∙s ∘C wk∘, refl≈s ∙s ,o∘))
      (≅sym ≅[∘] ≅∙ ≅[] (≅vz ≅∙ ≅coe ≅∙ ≅substh (symˢ yl₁) reflˢ) ≅∙ e₃
       ≅∙ ≅sym (≅sym ≅[∘] ≅∙ ≅[] (≅vz ≅∙ ≅coe ≅∙ ≅substh (symˢ yl₂) reflˢ)))

SPL : {Γ' Y₁ Y₂ Z : Con} {A : Ty Γ'}
      (σ₁ : Sub Y₁ (𝒞C Γ')) (h₁ : Tm Y₁ (A [ 𝒞p Γ' ]T [ σ₁ ]T)) (ĥ₁ : Tm Y₁ (𝒞T A [ σ₁ , h₁ ]T))
      (σ₂ : Sub Y₂ (𝒞C Γ')) (h₂ : Tm Y₂ (A [ 𝒞p Γ' ]T [ σ₂ ]T)) (ĥ₂ : Tm Y₂ (𝒞T A [ σ₂ , h₂ ]T))
      (X₁ : Sub Z Y₁) (X₂ : Sub Z Y₂)
    → σ₁ ∘ X₁ ≈s σ₂ ∘ X₂ → h₁ [ X₁ ]t ≅ h₂ [ X₂ ]t → ĥ₁ [ X₁ ]t ≅ ĥ₂ [ X₂ ]t
    → ((σ₁ , h₁) , ĥ₁) ∘ X₁ ≈s ((σ₂ , h₂) , ĥ₂) ∘ X₂
SPL σ₁ h₁ ĥ₁ σ₂ h₂ ĥ₂ X₁ X₂ e₁ e₂ e₃ =
  ≈sV (sym≈s ∘∘ ∙s ∘C wk∘, refl≈s
       ∙s ≈sV (sym≈s ∘∘ ∙s ∘C wk∘, refl≈s ∙s e₁ ∙s sym≈s (sym≈s ∘∘ ∙s ∘C wk∘, refl≈s))
              (≅sym ≅[∘] ≅∙ ≅[] ≅vz ≅∙ e₂ ≅∙ ≅sym (≅sym ≅[∘] ≅∙ ≅[] ≅vz))
       ∙s sym≈s (sym≈s ∘∘ ∙s ∘C wk∘, refl≈s))
      (≅sym ≅[∘] ≅∙ ≅[] ≅vz ≅∙ e₃ ≅∙ ≅sym (≅sym ≅[∘] ≅∙ ≅[] ≅vz))

------------------------------------------------------------------------
-- The chain's section, projected back.

module SecL {Y₀ : Con} (y : Obj Y₀) where

  open JExt y

  secL : (m : ℕᵉ) (Ψ : Con) (τ : Sub Ψ (Y₀ ▷W m)) (w : Tm Ψ (World m τ)) → wkE m Ψ τ w ∘ sec m Ψ τ w ≈s id
  secL zero Ψ τ w    = ∘∘ ∙s ∘C refl≈s (sym≈s ∘∘ ∙s ∘C wwR refl≈s ∙s id∘) ∙s wwR
  secL (suc m) Ψ τ w =
    ∘∘ ∙s ∘C refl≈s (sym≈s ∘∘ ∙s ∘C (secL m (Step.Ψ' m Ψ τ w) (Step.τ' m Ψ τ w) (Step.w' m Ψ τ w)) refl≈s ∙s id∘)
    ∙s wwR

------------------------------------------------------------------------
-- The canonical substitution against the chain map at the section.

module CCBase {Γ Ξ Y₀ : Con} (θ₀ : Sub (Ξ ▷o) (𝒞C Γ)) (yl : 𝒞y Γ [ θ₀ ]o ≡ˢ oz) (s : Sub Y₀ (Ξ ▷o))
              (Ψ : Con) (τ : Sub Ψ (Y₀ ▷W zero)) (w : Tm Ψ (JExt.World (𝒞y Γ [ θ₀ ∘ s ]o) zero τ))
              (ν : Sub Ψ (Ξ ▷W suc zero))
              (c1 : (wko ∘ wk) ∘ ν ≈s liftW zero (wko ∘ s) ∘ τ)
              (c2 : os oz [ ν ]o ≡ˢ JExt.yW (𝒞y Γ [ θ₀ ∘ s ]o) zero [ τ ]o)
              (c3 : vh {a = oz} {b = oso (fstW zero)} [ ν ]t ≅ w) where

  open JExt (𝒞y Γ [ θ₀ ∘ s ]o)
  open SecL (𝒞y Γ [ θ₀ ∘ s ]o)
  open Base Ψ τ w

  τEs : ChainBase.τE (θ₀ ∘ s) Ψ τ w ∘ (sec zero Ψ τ w) ≈s τ
  τEs = ∘∘ ∙s ∘C refl≈s (secL zero Ψ τ w) ∙s ∘id

  -- The prefix.
  P0 : (wkW (suc zero) ,o fstW (suc zero)) ∘ ν ≈s s ∘ (wkW zero ∘ τ)
  P0 = ≈soV (sym≈s ∘∘ ∙s ∘C wko∘,o refl≈s ∙s ∘∘ ∙s ∘C refl≈s c1 ∙s sym≈s ∘∘ ∙s ∘C (wkWL zero (wko ∘ s)) refl≈s
             ∙s ∘∘ ∙s ∘∘)
            (c2 ∙ˢ apˢ (λ z → z [ s ]o [ wkW zero ]o [ τ ]o) yl)

  p₀ : SC.Prefix.θW θ₀ yl zero ∘ ν ≈s ChainBase.πE (θ₀ ∘ s) Ψ τ w ∘ (sec zero Ψ τ w)
  p₀ = ∘∘ ∙s ∘C refl≈s P0
       ∙s sym≈s (∘∘ ∙s ∘∘ ∙s ∘C refl≈s (∘C refl≈s (∘∘ ∙s ∘C refl≈s (∘∘ ∙s ∘C refl≈s (secL zero Ψ τ w) ∙s ∘id))))

  -- The objects.
  bΞ cΞ : Obj (Ξ ▷W zero)
  bΞ = os (os (oso oz))
  cΞ = os (os oz)

  ea : SC.Base.a θ₀ yl [ ν ]o ≡ˢ ChainBase.aE (θ₀ ∘ s) Ψ τ w [ (sec zero Ψ τ w) ]o
  ea = oConv c1 (fstW zero)
  eb : SC.Base.b θ₀ yl [ ν ]o ≡ˢ ChainBase.bE (θ₀ ∘ s) Ψ τ w [ (sec zero Ψ τ w) ]o
  eb = oConv c1 bΞ
  ec : SC.Base.c θ₀ yl [ ν ]o ≡ˢ ChainBase.cE (θ₀ ∘ s) Ψ τ w [ (sec zero Ψ τ w) ]o
  ec = oConv c1 cΞ

  -- The letters.
  Rg : ((wk ∘ wko) ∘ wk) ∘ ν ≈s ((((wko ∘ s) ↑o ↑o ↑o) ↑) ∘ cc (sym≈ hom[])) ∘ (wk ∘ τ)
  Rg = ∘∘ ∙s ∘∘ ∙s ∘C refl≈s (sym≈s ∘∘ ∙s c1) ∙s sym≈s ∘∘ ∙s ∘C wLc refl≈s ∙s ∘∘

  τ₂R : τ₂ ∘ reflV a₁ ≈s τ
  τ₂R = ∘∘ ∙s ∘C refl≈s wwR ∙s ∘id

  f-eq : coe hom[] (SC.Base.f θ₀ yl [ ν ]t) ≅ coe hom[] (f₀ [ τ ]t)
  f-eq = ≅coe ≅∙ ≅[] ≅wkh ≅∙ ≅[∘] ≅∙ ≅[≈s] c1 ≅∙ ≅[] ≅coe ≅∙ lvz ≅∙ ≅sym (≅coe ≅∙ ≅[] ≅coe)

  h-eq : coe hom[] (SC.Base.h θ₀ yl [ ν ]t) ≅ w
  h-eq = ≅coe ≅∙ c3

  fh≅ : (SC.Base.f θ₀ yl · SC.Base.h θ₀ yl) [ ν ]t ≅ a₁
  fh≅ = ≅·[] ≅∙ ≅·ˢ c2 ea eb f-eq h-eq

  g-eq : coe hom[] (SC.Base.g θ₀ yl [ ν ]t) ≅ coe hom[] (coe hom[] (g₀ [ τ₂ ]t) [ reflV a₁ ]t)
  g-eq = ≅coe ≅∙ ≅[] ≅wkh ≅∙ ≅[∘] ≅∙ ≅[≈s] Rg ≅∙ ≅[] ≅coe ≅∙ lvz
         ≅∙ ≅sym (≅coe ≅∙ ≅[] ≅coe ≅∙ ≅[∘] ≅∙ ≅[≈s] τ₂R ≅∙ ≅[] (≅wkh ≅∙ ≅[] ≅coe) ≅∙ ≅[∘])

  inner-eq : coe hom[] ((SC.Base.f θ₀ yl · SC.Base.h θ₀ yl) [ ν ]t) ≅ coe hom[] (wvar [ reflV a₁ ]t)
  inner-eq = ≅coe ≅∙ fh≅ ≅∙ ≅sym (≅coe ≅∙ ≅[] ≅coe ≅∙ ≅[∘] ≅∙ vzwR)

  gfh≅ : (SC.Base.g θ₀ yl · (SC.Base.f θ₀ yl · SC.Base.h θ₀ yl)) [ ν ]t
         ≅ coe hom[] (coe hom[] (g₀ [ τ₂ ]t) [ reflV a₁ ]t) · coe hom[] (wvar [ reflV a₁ ]t)
  gfh≅ = ≅·[] ≅∙ ≅·ˢ c2 eb ec g-eq inner-eq

  -- The worlds.
  wa : SC.Base.h θ₀ yl [ ν ]t ≅ ChainBase.âE (θ₀ ∘ s) Ψ τ w [ (sec zero Ψ τ w) ]t
  wa = c3 ≅∙ ≅sym (≅[] ≅coe ≅∙ ≅[∘] ≅∙ ≅[≈s] (secL zero Ψ τ w) ≅∙ ≅[id])

  wb : (SC.Base.f θ₀ yl · SC.Base.h θ₀ yl) [ ν ]t ≅ ChainBase.b̂E (θ₀ ∘ s) Ψ τ w [ (sec zero Ψ τ w) ]t
  wb = fh≅ ≅∙ ≅sym (≅[] ≅coe ≅∙ ≅[∘] ≅∙ ≅[≈s] (∘∘ ∙s ∘C refl≈s (sym≈s ∘∘ ∙s ∘C wwR refl≈s ∙s id∘)) ≅∙ vzwR)

  wc : (SC.Base.g θ₀ yl · (SC.Base.f θ₀ yl · SC.Base.h θ₀ yl)) [ ν ]t ≅ ChainBase.ĉE (θ₀ ∘ s) Ψ τ w [ (sec zero Ψ τ w) ]t
  wc = gfh≅ ≅∙ ≅sym (≅[] ≅coe ≅∙ ≅[∘] ≅∙ ≅[≈s] (sym≈s ∘∘) ≅∙ ≅sym ≅[∘] ≅∙ ≅[] vzwR ≅∙ ≅·[])

  -- The letters and their lifts.
  eg' : SC.Base.g' θ₀ yl [ ν ]t ≅ ChainBase.g' (θ₀ ∘ s) Ψ τ w [ (sec zero Ψ τ w) ]t
  eg' = ≅[] ≅coe ≅∙ ≅[] ≅wkh ≅∙ ≅[∘] ≅∙ ≅[≈s] Rg ≅∙ ≅[] ≅coe ≅∙ lvz
        ≅∙ ≅sym (≅[] (≅coe ≅∙ ≅coe) ≅∙ ≅[∘] ≅∙ ≅[≈s] τEs ≅∙ ≅[] (≅wkh ≅∙ ≅[] ≅coe) ≅∙ ≅[∘])

  eĝ : SC.Base.ĝ θ₀ yl [ ν ]t ≅ ChainBase.ĝ (θ₀ ∘ s) Ψ τ w [ (sec zero Ψ τ w) ]t
  eĝ = ≅[] ≅coe ≅∙ ≅rfl[] ≅∙ ≅rfl gfh≅
       ≅∙ ≅sym (≅[] (≅coe ≅∙ ≅coe) ≅∙ ≅sym ≅[∘] ≅∙ ≅[] vzRefl ≅∙ ≅rfl[] ≅∙ ≅rfl ≅·[])

  ef' : SC.Base.f' θ₀ yl [ ν ]t ≅ ChainBase.f' (θ₀ ∘ s) Ψ τ w [ (sec zero Ψ τ w) ]t
  ef' = ≅[] ≅coe ≅∙ ≅[] ≅wkh ≅∙ ≅[∘] ≅∙ ≅[≈s] c1 ≅∙ ≅[] ≅coe ≅∙ lvz
        ≅∙ ≅sym (≅[] (≅coe ≅∙ ≅coe) ≅∙ ≅[∘] ≅∙ ≅[≈s] τEs ≅∙ ≅[] ≅coe)

  ef̂ : SC.Base.f̂ θ₀ yl [ ν ]t ≅ ChainBase.f̂ (θ₀ ∘ s) Ψ τ w [ (sec zero Ψ τ w) ]t
  ef̂ = ≅[] ≅coe ≅∙ ≅rfl[] ≅∙ ≅rfl fh≅
       ≅∙ ≅sym (≅[] (≅coe ≅∙ ≅coe) ≅∙ ≅[∘] ≅∙ ≅[≈s] (sym≈s ∘∘ ∙s ∘C wwR refl≈s ∙s id∘) ≅∙ vzRefl)

  -- The layers.
  σaζ : SC.Base.σa θ₀ yl ∘ ν ≈s ChainBase.σa (θ₀ ∘ s) Ψ τ w ∘ (sec zero Ψ τ w)
  σaζ = SPO (𝒞y Γ) (SC.Prefix.θW θ₀ yl zero) (SC.Base.a θ₀ yl) (SC.Prefix.ylW θ₀ yl zero) (SC.Base.h θ₀ yl)
            (ChainBase.πE (θ₀ ∘ s) Ψ τ w) (ChainBase.aE (θ₀ ∘ s) Ψ τ w) reflˢ (ChainBase.âE (θ₀ ∘ s) Ψ τ w) ν (sec zero Ψ τ w) p₀ ea wa

  σbζ : SC.Base.σb θ₀ yl ∘ ν ≈s ChainBase.σb (θ₀ ∘ s) Ψ τ w ∘ (sec zero Ψ τ w)
  σbζ = SPO (𝒞y (Γ ▷o)) (SC.Base.σa θ₀ yl) (SC.Base.b θ₀ yl) (SC.Prefix.ylW θ₀ yl zero)
            (SC.Base.f θ₀ yl · SC.Base.h θ₀ yl)
            (ChainBase.σa (θ₀ ∘ s) Ψ τ w) (ChainBase.bE (θ₀ ∘ s) Ψ τ w) reflˢ (ChainBase.b̂E (θ₀ ∘ s) Ψ τ w) ν (sec zero Ψ τ w) σaζ eb wb

  σcζ : SC.Base.σc θ₀ yl ∘ ν ≈s ChainBase.σc (θ₀ ∘ s) Ψ τ w ∘ (sec zero Ψ τ w)
  σcζ = SPO (𝒞y (Γ ▷o ▷o)) (SC.Base.σb θ₀ yl) (SC.Base.c θ₀ yl) (SC.Prefix.ylW θ₀ yl zero)
            (SC.Base.g θ₀ yl · (SC.Base.f θ₀ yl · SC.Base.h θ₀ yl))
            (ChainBase.σb (θ₀ ∘ s) Ψ τ w) (ChainBase.cE (θ₀ ∘ s) Ψ τ w) reflˢ (ChainBase.ĉE (θ₀ ∘ s) Ψ τ w) ν (sec zero Ψ τ w) σbζ ec wc

  σgζ : SC.Base.σg θ₀ yl ∘ ν ≈s ChainBase.σg (θ₀ ∘ s) Ψ τ w ∘ (sec zero Ψ τ w)
  σgζ = SPL (SC.Base.σc θ₀ yl) (SC.Base.g' θ₀ yl) (SC.Base.ĝ θ₀ yl)
            (ChainBase.σc (θ₀ ∘ s) Ψ τ w) (ChainBase.g' (θ₀ ∘ s) Ψ τ w) (ChainBase.ĝ (θ₀ ∘ s) Ψ τ w) ν (sec zero Ψ τ w) σcζ eg' eĝ

  CCB : SC.Base.κ₀ θ₀ yl ∘ ν ≈s ChainBase.ρ₀ (θ₀ ∘ s) Ψ τ w ∘ (sec zero Ψ τ w)
  CCB = SPL (SC.Base.σg θ₀ yl) (SC.Base.f' θ₀ yl) (SC.Base.f̂ θ₀ yl)
            (ChainBase.σg (θ₀ ∘ s) Ψ τ w) (ChainBase.f' (θ₀ ∘ s) Ψ τ w) (ChainBase.f̂ (θ₀ ∘ s) Ψ τ w) ν (sec zero Ψ τ w) σgζ ef' ef̂

module CCStep {Γ Ξ Y₀ : Con} (θ₀ : Sub (Ξ ▷o) (𝒞C Γ)) (yl : 𝒞y Γ [ θ₀ ]o ≡ˢ oz) (s : Sub Y₀ (Ξ ▷o))
              (m : ℕᵉ) (Ψ : Con) (τ : Sub Ψ (Y₀ ▷W suc m))
              (w : Tm Ψ (JExt.World (𝒞y Γ [ θ₀ ∘ s ]o) (suc m) τ))
              (ν : Sub Ψ (Ξ ▷W suc (suc m)))
              (c1 : (wko ∘ wk) ∘ ν ≈s liftW (suc m) (wko ∘ s) ∘ τ)
              (c2 : os oz [ ν ]o ≡ˢ JExt.yW (𝒞y Γ [ θ₀ ∘ s ]o) (suc m) [ τ ]o)
              (c3 : vh {a = oz} {b = oso (fstW (suc m))} [ ν ]t ≅ w) where

  open JExt (𝒞y Γ [ θ₀ ∘ s ]o)
  open SecL (𝒞y Γ [ θ₀ ∘ s ]o)
  open Step m Ψ τ w

  σ : Sub Y₀ Ξ
  σ = wko ∘ s

  -- The objects of the extended word at ν.
  K : os (oso (fstW m)) [ (wko ∘ wk) ∘ ν ]o ≡ˢ fstW m [ τ₁ ]o
  K = oConv c1 (os (oso (fstW m))) ∙ˢ apˢ (λ z → os (oso z) [ τ ]o) (fL m σ)

  Ex : os (oso (os oz)) [ ν ]o ≡ˢ os oz [ τ ]o
  Ex = oConv c1 (os oz)

  -- The shorter word at the singleton's endpoint.
  pp : Sub Ψ' Ψ
  pp = wk ∘ wk

  E' : A [ wk {A = A} ]T [ wk {A = IdV A a} ]T ≈ hom oz (oso (fstW m)) [ (wW m ∘ (ν ∘ pp)) ,o (os oz [ ν ]o [ pp ]o) ]T
  E' = tr≈ (tr≈ ([]≈ hom[]) hom[])
           (tr≈ (homˢ (apˢ (λ z → z [ wk ]o [ wk ]o) (symˢ c2)) (symˢ (apˢ (λ z → z [ wk ]o [ wk ]o) K)))
                (sym≈ hom[]))

  ν' : Sub Ψ' (Ξ ▷W suc m)
  ν' = ((wW m ∘ (ν ∘ pp)) ,o (os oz [ ν ]o [ pp ]o)) , coe E' (vz [ wk ]t)

  WN : wW m ∘ ν ≈s liftW m σ ∘ τ₁
  WN = ∘∘ ∙s ∘C refl≈s ∘∘ ∙s sym≈s ∘∘ ∙s ∘C refl≈s c1 ∙s sym≈s ∘∘ ∙s ∘C (Lwk m σ) refl≈s ∙s ∘∘

  c1' : (wko ∘ wk) ∘ ν' ≈s liftW m σ ∘ τ'
  c1' = ∘∘ ∙s ∘C refl≈s wk∘, ∙s wko∘,o ∙s sym≈s ∘∘ ∙s ∘C WN refl≈s ∙s ∘∘

  c2' : os oz [ ν' ]o ≡ˢ yW m [ τ' ]o
  c2' = apˢ (_[ wk ∘ wk ]o) c2

  c3' : vh {a = oz} {b = oso (fstW m)} [ ν' ]t ≅ w'
  c3' = ≅vh ≅∙ ≅coe ≅∙ ≅sym ≅coe

  -- At reflV, ν' is Translation.CanonicalSubstitution.τ m after ν.
  hv : coe hom[] (hvar m [ ν ]t) ≅ coe hom[] (hW m [ τ ]t)
  hv = ≅coe ≅∙ ≅[] ≅wkh ≅∙ ≅[∘] ≅∙ ≅[≈s] c1 ≅∙ ≅[] ≅coe ≅∙ lvz ≅∙ ≅sym (≅coe ≅∙ ≅[] ≅coe)

  kv : coe hom[] (kvar m [ ν ]t) ≅ w
  kv = ≅coe ≅∙ c3

  hk≅ : (hvar m · kvar m) [ ν ]t ≅ a
  hk≅ = ≅·[] ≅∙ ≅·ˢ c2 Ex K hv kv

  Tν : SC.τ m ∘ ν ≈s ν' ∘ reflV a
  Tν = ≈sV (sym≈s ∘∘ ∙s ∘C wk∘, refl≈s ∙s ,o∘
            ∙s ≈soV (wko∘,o ∙s sym≈s (∘∘ ∙s ∘C refl≈s (∘∘ ∙s ∘C refl≈s wwR ∙s ∘id)) ∙s sym≈s wko∘,o) reflˢ
            ∙s sym≈s (sym≈s ∘∘ ∙s ∘C wk∘, refl≈s ∙s ,o∘))
           (≅sym ≅[∘] ≅∙ ≅[] (≅vz ≅∙ ≅coe) ≅∙ hk≅
            ≅∙ ≅sym (≅sym ≅[∘] ≅∙ ≅[] (≅vz ≅∙ ≅coe) ≅∙ ≅[∘] ≅∙ vzwR))

  module _ (IH : SC.Canon.κ θ₀ yl m ∘ ν' ≈s ChainMap.ρG (θ₀ ∘ s) m Ψ' τ' w' ∘ sec m Ψ' τ' w') where

    κm : Sub (Ξ ▷W suc m) (𝒞C (Γ ▷W m))
    κm = SC.Canon.κ θ₀ yl m

    ρIn : Sub (ext m Ψ' τ' w') (𝒞C (Γ ▷W m))
    ρIn = ChainMap.ρG (θ₀ ∘ s) m Ψ' τ' w'

    Tτ : ChainStep.τE (θ₀ ∘ s) m Ψ τ w ρIn (ChainMap.ylG (θ₀ ∘ s) m Ψ' τ' w') (ChainMap.fG (θ₀ ∘ s) m Ψ' τ' w')
           (ChainMap.wG (θ₀ ∘ s) m Ψ' τ' w') ∘ (sec (suc m) Ψ τ w) ≈s τ
    Tτ = ∘∘ ∙s ∘C refl≈s (secL (suc m) Ψ τ w) ∙s ∘id

    p₁ : (κm ∘ SC.τ m) ∘ ν ≈s ρIn ∘ (sec (suc m) Ψ τ w)
    p₁ = ∘∘ ∙s ∘C refl≈s Tν ∙s sym≈s ∘∘ ∙s ∘C IH refl≈s ∙s ∘∘

    σ'ζ : SC.StepG.σ' m κm (SC.Canon.ylκ θ₀ yl m) (SC.Canon.fκ θ₀ yl m) (SC.Canon.wκ θ₀ yl m) ∘ ν
          ≈s ChainStep.σ' (θ₀ ∘ s) m Ψ τ w ρIn (ChainMap.ylG (θ₀ ∘ s) m Ψ' τ' w') (ChainMap.fG (θ₀ ∘ s) m Ψ' τ' w')
               (ChainMap.wG (θ₀ ∘ s) m Ψ' τ' w') ∘ (sec (suc m) Ψ τ w)
    σ'ζ = SPO (𝒞y (Γ ▷W m)) (κm ∘ SC.τ m) (SC.StepG.xo m κm (SC.Canon.ylκ θ₀ yl m) (SC.Canon.fκ θ₀ yl m)
                                                         (SC.Canon.wκ θ₀ yl m))
              (SC.StepG.ylS m κm (SC.Canon.ylκ θ₀ yl m) (SC.Canon.fκ θ₀ yl m) (SC.Canon.wκ θ₀ yl m)) (kvar m)
              ρIn (ChainStep.xE (θ₀ ∘ s) m Ψ τ w ρIn (ChainMap.ylG (θ₀ ∘ s) m Ψ' τ' w') (ChainMap.fG (θ₀ ∘ s) m Ψ' τ' w')
                                (ChainMap.wG (θ₀ ∘ s) m Ψ' τ' w'))
              (ChainMap.ylG (θ₀ ∘ s) m Ψ' τ' w')
              (ChainStep.wE (θ₀ ∘ s) m Ψ τ w ρIn (ChainMap.ylG (θ₀ ∘ s) m Ψ' τ' w') (ChainMap.fG (θ₀ ∘ s) m Ψ' τ' w')
                            (ChainMap.wG (θ₀ ∘ s) m Ψ' τ' w'))
              ν (sec (suc m) Ψ τ w) p₁ (Ex ∙ˢ symˢ (oConv Tτ (os oz)))
              (c3 ≅∙ ≅sym (≅[] ≅coe ≅∙ ≅[∘] ≅∙ ≅[≈s] (secL (suc m) Ψ τ w) ≅∙ ≅[id]))

    eh : SC.StepG.h' m κm (SC.Canon.ylκ θ₀ yl m) (SC.Canon.fκ θ₀ yl m) (SC.Canon.wκ θ₀ yl m) [ ν ]t
         ≅ ChainStep.h' (θ₀ ∘ s) m Ψ τ w ρIn (ChainMap.ylG (θ₀ ∘ s) m Ψ' τ' w') (ChainMap.fG (θ₀ ∘ s) m Ψ' τ' w')
             (ChainMap.wG (θ₀ ∘ s) m Ψ' τ' w') [ (sec (suc m) Ψ τ w) ]t
    eh = ≅[] (≅coe ≅∙ ≅substh reflˢ (symˢ (SC.StepG.fS m κm (SC.Canon.ylκ θ₀ yl m) (SC.Canon.fκ θ₀ yl m)
                                                     (SC.Canon.wκ θ₀ yl m))))
         ≅∙ ≅[] ≅wkh ≅∙ ≅[∘] ≅∙ ≅[≈s] c1 ≅∙ ≅[] ≅coe ≅∙ lvz
         ≅∙ ≅sym (≅[] (≅coe ≅∙ ≅substh reflˢ (symˢ (ChainMap.fG (θ₀ ∘ s) m Ψ' τ' w')) ≅∙ ≅coe)
                  ≅∙ ≅[∘] ≅∙ ≅[≈s] Tτ ≅∙ ≅[] ≅coe)

    eĥ : SC.StepG.ĥ m κm (SC.Canon.ylκ θ₀ yl m) (SC.Canon.fκ θ₀ yl m) (SC.Canon.wκ θ₀ yl m) [ ν ]t
         ≅ ChainStep.ĥ (θ₀ ∘ s) m Ψ τ w ρIn (ChainMap.ylG (θ₀ ∘ s) m Ψ' τ' w') (ChainMap.fG (θ₀ ∘ s) m Ψ' τ' w')
             (ChainMap.wG (θ₀ ∘ s) m Ψ' τ' w') [ (sec (suc m) Ψ τ w) ]t
    eĥ = ≅[] ≅coe ≅∙ ≅rfl[] ≅∙ ≅rfl hk≅
         ≅∙ ≅sym (≅[] (≅coe ≅∙ ≅coe) ≅∙ ≅[∘]
                  ≅∙ ≅[≈s] (sym≈s ∘∘ ∙s ∘C (secL m Ψ' τ' w') refl≈s ∙s id∘) ≅∙ vzRefl)

    CCS : SC.Canon.κ θ₀ yl (suc m) ∘ ν ≈s ChainMap.ρG (θ₀ ∘ s) (suc m) Ψ τ w ∘ (sec (suc m) Ψ τ w)
    CCS = SPL {Γ' = Γ ▷W m ▷o} {A = hom oz (oso (fstW m))} _ _ _ _ _ _ ν (sec (suc m) Ψ τ w) σ'ζ eh eĥ

------------------------------------------------------------------------
-- The comparison, by recursion on the word.

module CanonChain {Γ Ξ Y₀ : Con} (θ₀ : Sub (Ξ ▷o) (𝒞C Γ)) (yl : 𝒞y Γ [ θ₀ ]o ≡ˢ oz) (s : Sub Y₀ (Ξ ▷o)) where

  open JExt (𝒞y Γ [ θ₀ ∘ s ]o)

  CC : (m : ℕᵉ) (Ψ : Con) (τ : Sub Ψ (Y₀ ▷W m)) (w : Tm Ψ (World m τ)) (ν : Sub Ψ (Ξ ▷W suc m))
     → (wko ∘ wk) ∘ ν ≈s liftW m (wko ∘ s) ∘ τ
     → os oz [ ν ]o ≡ˢ yW m [ τ ]o
     → vh {a = oz} {b = oso (fstW m)} [ ν ]t ≅ w
     → SC.Canon.κ θ₀ yl m ∘ ν ≈s ChainMap.ρG (θ₀ ∘ s) m Ψ τ w ∘ sec m Ψ τ w
  CC zero Ψ τ w ν c1 c2 c3    = CCBase.CCB θ₀ yl s Ψ τ w ν c1 c2 c3
  CC (suc m) Ψ τ w ν c1 c2 c3 =
    CCStep.CCS θ₀ yl s m Ψ τ w ν c1 c2 c3
      (CC m (Step.Ψ' m Ψ τ w) (Step.τ' m Ψ τ w) (Step.w' m Ψ τ w) (CCStep.ν' θ₀ yl s m Ψ τ w ν c1 c2 c3)
          (CCStep.c1' θ₀ yl s m Ψ τ w ν c1 c2 c3) (CCStep.c2' θ₀ yl s m Ψ τ w ν c1 c2 c3)
          (CCStep.c3' θ₀ yl s m Ψ τ w ν c1 c2 c3))
