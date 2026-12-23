{-# OPTIONS --two-level --without-K #-}

------------------------------------------------------------------------
-- The chain of singletons over a word maps into the translated word.
--
-- Over a prefix map π₀ into the translated context 𝒞C Γ, ChainMap.ρG sends
-- the chain ext m Ψ τ w (Translation.JExtension) into 𝒞C (Γ ▷W m): the
-- prefix by π₀, the word's objects and letters by τ, the first object's
-- world to w, the other worlds to the chain's endpoints, and the lifts to
-- the chain's paths, turned from IdV into the translated hom-types (IdV[],
-- then IdC against liftT).  The base case is the word of composition; the
-- step is one more letter, by the same pattern as
-- Translation.CanonicalSubstitution (a thin block over generic modules, with
-- the facts about the shorter word as parameters).
------------------------------------------------------------------------

module Cayley.Correctness.Translation.SingletonChain where

open import Agda.Primitive
open import Agda.Builtin.Equality
open import Cayley.Correctness.Syntax.Base
open Syntax
open import Cayley.Correctness.Syntax.Conversions
open import Cayley.Correctness.Translation.ConversionLemmas
open import Cayley.Correctness.Translation.Kernel
open import Cayley.Correctness.Translation.Translation
open import Cayley.Correctness.Translation.Words
open import Cayley.Correctness.Translation.CanonicalSubstitution using (wkW)
open import Cayley.Correctness.Translation.JExtension

module ChainBase {Γ Y₀ : Con} (π₀ : Sub Y₀ (𝒞C Γ)) (Ψ : Con) (τ : Sub Ψ (Y₀ ▷W zero))
                 (w : Tm Ψ (JExt.World (𝒞y Γ [ π₀ ]o) zero τ)) where

  open JExt (𝒞y Γ [ π₀ ]o)
  open Base Ψ τ w

  E₀ : Con
  E₀ = ext zero Ψ τ w

  τE : Sub E₀ (Y₀ ▷W zero)
  τE = τ ∘ wkE zero Ψ τ w

  πE : Sub E₀ (𝒞C Γ)
  πE = π₀ ∘ (wkW zero ∘ τE)

  aE bE cE : Obj E₀
  aE = fstW zero [ τE ]o
  bE = b₀ [ τE ]o
  cE = c₀ [ τE ]o

  -- The worlds: w at a, the chain's endpoints at b and c.
  âE : Tm E₀ (hom (𝒞y Γ [ πE ]o) aE)
  âE = coe hom[] (w [ wkE zero Ψ τ w ]t)
  b̂E : Tm E₀ (hom (𝒞y Γ [ πE ]o) bE)
  b̂E = coe (tr≈ ([]≈ hom[]) hom[]) (vz [ wk ∘ (wk ∘ wk) ]t)
  ĉE : Tm E₀ (hom (𝒞y Γ [ πE ]o) cE)
  ĉE = coe (tr≈ ([]≈ hom[]) hom[]) (vz [ wk ]t)

  σa : Sub E₀ (𝒞C (Γ ▷o))
  σa = SPairoG (𝒞y Γ) πE aE reflˢ âE
  σb : Sub E₀ (𝒞C (Γ ▷o ▷o))
  σb = SPairoG (𝒞y (Γ ▷o)) σa bE reflˢ b̂E
  σc : Sub E₀ (𝒞C (Γ ▷o ▷o ▷o))
  σc = SPairoG (𝒞y (Γ ▷o ▷o)) σb cE reflˢ ĉE

  gE : Tm E₀ (hom bE cE)
  gE = coe hom[] (g₀ [ τE ]t)
  fE : Tm E₀ (hom aE bE)
  fE = coe hom[] (f₀ [ τE ]t)

  g' : Tm E₀ (hom (oso oz) oz [ 𝒞p (Γ ▷o ▷o ▷o) ]T [ σc ]T)
  g' = coe (sym≈ (tr≈ ([]≈ hom[]) hom[])) gE

  -- The chain's path for g, as the translated lift of g.
  ĝ : Tm E₀ (𝒞T (hom (oso oz) oz) [ σc , g' ]T)
  ĝ = coe (tr≈ (IdC hom[] (≅→≈t (≅coe ≅∙ pS)) (≅→≈t (≅coe ≅∙ pT))) (sym≈ (liftT σc g')))
          (coe IdV[] vz)
    where
      p = ≅coe ≅∙ ≅[] ≅coe ≅∙ ≅[∘] ≅∙ ≅[≈s] ∘∘ ≅∙ ≅sym (≅coe ≅∙ ≅coe ≅∙ ≅coe)
      q = ≅coe ≅∙ ≅[] ≅coe ≅∙ ≅[∘]
          ≅∙ ≅sym (≅coe ≅∙ ≅[] ≅wkh ≅∙ ≅wko2 ≅∙ ≅vh ≅∙ ≅coe ≅∙ ≅coe)
      pS = ≅·[] ≅∙ ≅· p q
      pT = ≅coe ≅∙ ≅sym (≅coe ≅∙ ≅vh ≅∙ ≅coe ≅∙ ≅coe)

  σg : Sub E₀ (𝒞C (Γ ▷o ▷o ▷o ▷ hom (oso oz) oz))
  σg = (σc , g') , ĝ

  f' : Tm E₀ (hom (os (oso (oso oz))) (os (oso oz)) [ 𝒞p (Γ ▷o ▷o ▷o ▷ hom (oso oz) oz) ]T [ σg ]T)
  f' = coe (sym≈ (tr≈ ([]≈ hom[]) hom[])) fE

  -- The chain's path for f.
  f̂ : Tm E₀ (𝒞T (hom (os (oso (oso oz))) (os (oso oz))) [ σg , f' ]T)
  f̂ = coe (tr≈ (IdC hom[] (≅→≈t (≅coe ≅∙ pS)) (≅→≈t (≅coe ≅∙ pT))) (sym≈ (liftT σg f')))
          (coe (tr≈ [∘] IdV[]) (vz [ wk ∘ wk ]t))
    where
      p = ≅coe ≅∙ ≅[] ≅coe ≅∙ ≅[∘] ≅∙ ≅[≈s] (∘C refl≈s (sym≈s ∘∘)) ≅∙ ≅sym (≅coe ≅∙ ≅coe ≅∙ ≅coe)
      q = ≅coe ≅∙ ≅[≈s] (sym≈s ∘∘)
          ≅∙ ≅sym (≅coe ≅∙ ≅[] ≅wkh ≅∙ ≅wk2 ≅∙ ≅[] ≅wkh ≅∙ ≅wko2 ≅∙ ≅[] ≅wkh ≅∙ ≅wko2 ≅∙ ≅vh ≅∙ ≅coe ≅∙ ≅coe)
      pS = ≅·[] ≅∙ ≅· p q
      pT = ≅coe ≅∙ ≅sym (≅coe ≅∙ ≅[] ≅wkh ≅∙ ≅wk2 ≅∙ ≅[] ≅wkh ≅∙ ≅wko2 ≅∙ ≅vh ≅∙ ≅coe ≅∙ ≅coe)

  ρ₀ : Sub E₀ (𝒞C (Γ ▷W zero))
  ρ₀ = (σg , f') , f̂

  -- The facts at the base: the base object goes to y, the first object to
  -- itself, and its world to w.
  yl₀ : 𝒞y (Γ ▷W zero) [ ρ₀ ]o ≡ˢ yW zero [ τ ]o [ wkE zero Ψ τ w ]o
  yl₀ = reflˢ

  f₀l : fstW zero [ 𝒞p (Γ ▷W zero) ]o [ ρ₀ ]o ≡ˢ fstW zero [ τ ]o [ wkE zero Ψ τ w ]o
  f₀l = reflˢ

  w₀ : 𝒞w (fstW zero) [ ρ₀ ]t ≅ w [ wkE zero Ψ τ w ]t
  w₀ = ≅[] ≅wkh ≅∙ ≅wk2 ≅∙ ≅[] ≅wkh ≅∙ ≅wk2 ≅∙ ≅[] ≅wkh ≅∙ ≅wko2 ≅∙ ≅[] ≅wkh ≅∙ ≅wko2
       ≅∙ ≅vh ≅∙ ≅coe ≅∙ ≅coe

-- The step: the new object x with world w, the new letter h, and its lift,
-- the chain's first path; from the map of the inner chain and its facts.
module ChainStep {Γ Y₀ : Con} (π₀ : Sub Y₀ (𝒞C Γ)) (m : ℕᵉ) (Ψ : Con) (τ : Sub Ψ (Y₀ ▷W suc m))
                 (w : Tm Ψ (JExt.World (𝒞y Γ [ π₀ ]o) (suc m) τ)) where

  open JExt (𝒞y Γ [ π₀ ]o)
  open Step m Ψ τ w

  E : Con
  E = ext m Ψ' τ' w'

  wkI : Sub E Ψ'
  wkI = wkE m Ψ' τ' w'

  module _ (ρIn : Sub E (𝒞C (Γ ▷W m)))
           (ylIn : 𝒞y (Γ ▷W m) [ ρIn ]o ≡ˢ yW m [ τ' ]o [ wkI ]o)
           (fIn : fstW m [ 𝒞p (Γ ▷W m) ]o [ ρIn ]o ≡ˢ fstW m [ τ' ]o [ wkI ]o)
           (wIn : 𝒞w (fstW m) [ ρIn ]t ≅ w' [ wkI ]t) where

    τE : Sub E (Y₀ ▷W suc m)
    τE = τ ∘ ((wk ∘ wk) ∘ wkI)

    xE : Obj E
    xE = os oz [ τE ]o

    wE : Tm E (hom (yW (suc m) [ τE ]o) xE)
    wE = coe hom[] (w [ (wk ∘ wk) ∘ wkI ]t)

    hE : Tm E (hom xE (os (oso (fstW m)) [ τE ]o))
    hE = coe hom[] (hW m [ τE ]t)

    σ' : Sub E (𝒞C (Γ ▷W m ▷o))
    σ' = SPairoG (𝒞y (Γ ▷W m)) ρIn xE ylIn wE

    h' : Tm E (hom oz (oso (fstW m)) [ 𝒞p (Γ ▷W m ▷o) ]T [ σ' ]T)
    h' = coe (sym≈ (tr≈ ([]≈ hom[]) hom[])) (substh reflˢ (symˢ fIn) hE)

    ĥ : Tm E (𝒞T (hom oz (oso (fstW m))) [ σ' , h' ]T)
    ĥ = coe (tr≈ (IdC (tr≈ hom[] (homˢ (symˢ ylIn) (symˢ fIn))) (≅→≈t (≅coe ≅∙ pS)) (≅→≈t (≅coe ≅∙ pT)))
                 (sym≈ (liftT σ' h')))
            (coe (tr≈ [∘] IdV[]) (vz [ wkI ]t))
      where
        p = ≅coe ≅∙ ≅[] ≅coe ≅∙ ≅[∘] ≅∙ ≅[≈s] (∘C refl≈s (sym≈s ∘∘))
            ≅∙ ≅sym (≅coe ≅∙ ≅coe ≅∙ ≅substh reflˢ (symˢ fIn) ≅∙ ≅coe)
        q = ≅coe ≅∙ ≅[≈s] (sym≈s ∘∘) ≅∙ ≅sym (≅coe ≅∙ ≅vh ≅∙ ≅coe ≅∙ ≅substh (symˢ ylIn) reflˢ ≅∙ ≅coe)
        pS = ≅·[] ≅∙ ≅·ˢ (symˢ ylIn) reflˢ (symˢ fIn) p q
        pT = ≅coe ≅∙ ≅sym (≅coe ≅∙ ≅[] ≅wkh ≅∙ ≅wko2 ≅∙ wIn ≅∙ ≅[] ≅coe ≅∙ ≅[∘])

    ρS : Sub E (𝒞C (Γ ▷W suc m))
    ρS = (σ' , h') , ĥ

    wS : 𝒞w (fstW (suc m)) [ ρS ]t ≅ w [ (wk ∘ wk) ∘ wkI ]t
    wS = ≅[] ≅wkh ≅∙ ≅wk2 ≅∙ ≅vh ≅∙ ≅coe ≅∙ ≅substh (symˢ ylIn) reflˢ ≅∙ ≅coe

------------------------------------------------------------------------
-- The map of the chain into the translated word (thin mutual block).

module ChainMap {Γ Y₀ : Con} (π₀ : Sub Y₀ (𝒞C Γ)) where

  open JExt (𝒞y Γ [ π₀ ]o)

  ρG : (m : ℕᵉ) (Ψ : Con) (τ : Sub Ψ (Y₀ ▷W m)) (w : Tm Ψ (World m τ)) → Sub (ext m Ψ τ w) (𝒞C (Γ ▷W m))
  ylG : (m : ℕᵉ) (Ψ : Con) (τ : Sub Ψ (Y₀ ▷W m)) (w : Tm Ψ (World m τ))
      → 𝒞y (Γ ▷W m) [ ρG m Ψ τ w ]o ≡ˢ yW m [ τ ]o [ wkE m Ψ τ w ]o
  fG : (m : ℕᵉ) (Ψ : Con) (τ : Sub Ψ (Y₀ ▷W m)) (w : Tm Ψ (World m τ))
     → fstW m [ 𝒞p (Γ ▷W m) ]o [ ρG m Ψ τ w ]o ≡ˢ fstW m [ τ ]o [ wkE m Ψ τ w ]o
  wG : (m : ℕᵉ) (Ψ : Con) (τ : Sub Ψ (Y₀ ▷W m)) (w : Tm Ψ (World m τ))
     → 𝒞w (fstW m) [ ρG m Ψ τ w ]t ≅ w [ wkE m Ψ τ w ]t

  ρG zero Ψ τ w    = ChainBase.ρ₀ π₀ Ψ τ w
  ρG (suc m) Ψ τ w =
    ChainStep.ρS π₀ m Ψ τ w (ρG m _ _ _) (ylG m _ _ _) (fG m _ _ _) (wG m _ _ _)

  ylG zero Ψ τ w    = reflˢ
  ylG (suc m) Ψ τ w = ylG m _ _ _

  fG zero Ψ τ w    = reflˢ
  fG (suc m) Ψ τ w = reflˢ

  wG zero Ψ τ w    = ChainBase.w₀ π₀ Ψ τ w
  wG (suc m) Ψ τ w =
    ChainStep.wS π₀ m Ψ τ w (ρG m _ _ _) (ylG m _ _ _) (fG m _ _ _) (wG m _ _ _)
