{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- The chain map, which sends a chain of singletons into the translated
-- context, commutes with a change of base.
--
-- Over a base change σ₀ : Y₁ → Y₀ with π₀ ∘ σ₀ ≈s π₁ (π₀, π₁ the base
-- points in the translated context), the chain map at π₀, composed with
-- Support.SingletonChain's morphism of chains, is the chain map at π₁:
--
--   ρGN   ChainMap.ρG π₀ m Ψ τ w ∘ σE m … ≈s ChainMap.ρG π₁ m Ψ₁ τ₁ w₁,
--
-- by recursion on the word, componentwise (∘,≅, ∘,o): the base points
-- by eπ, the objects by oConv, the worlds and letters by the morphism's
-- equations, the paths of the chain by the layers' variables.
------------------------------------------------------------------------

module Cayley.Comparison.Support.ChainMap where

open import Agda.Primitive
open import Agda.Builtin.Equality
open import Cayley.Correctness.Syntax.Base
open Syntax
open import Cayley.Correctness.Syntax.Conversions
open import Cayley.Correctness.Translation.ConversionLemmas using (oConv ; ≅substh)
open import Cayley.Correctness.Translation.Kernel using (SPairoG)
open import Cayley.Correctness.Translation.Translation
open import Cayley.Correctness.Translation.Words
open import Cayley.Correctness.Translation.JExtension
open import Cayley.Correctness.Translation.SingletonChain
open import Cayley.Correctness.Translation.Composition using (∘,≅ ; ∘,o)
open import Cayley.Correctness.Translation.JExtensionBase using (wkWL)
open import Cayley.Comparison.Support.SingletonChain using (module BC)

-- SPairoG along a substitution.
SPN : {Y Y' X : Con} {y : Obj X} {ρ : Sub Y X} {o : Obj Y} {y₀ : Obj Y} {yl : y [ ρ ]o ≡ˢ y₀}
      {w : Tm Y (hom y₀ o)} {κ : Sub Y' Y} {ρ' : Sub Y' X} {o' : Obj Y'} {y₀' : Obj Y'}
      {yl' : y [ ρ' ]o ≡ˢ y₀'} {w' : Tm Y' (hom y₀' o')}
    → ρ ∘ κ ≈s ρ' → o [ κ ]o ≡ˢ o' → w [ κ ]t ≅ w'
    → SPairoG y ρ o yl w ∘ κ ≈s SPairoG y ρ' o' yl' w'
SPN {yl = yl} {yl' = yl'} eρ eo pw =
  ∘,≅ (∘,o eρ eo) (≅[] (≅coe ≅∙ ≅substh (symˢ yl) reflˢ) ≅∙ pw ≅∙ ≅sym (≅coe ≅∙ ≅substh (symˢ yl') reflˢ))

module ChainN {Γ Y₀ Y₁ : Con} (π₀ : Sub Y₀ (𝒞C Γ)) (π₁ : Sub Y₁ (𝒞C Γ)) (σ₀ : Sub Y₁ Y₀)
              (eπ : π₀ ∘ σ₀ ≈s π₁) where

  open BC (𝒞y Γ [ π₀ ]o) (𝒞y Γ [ π₁ ]o) σ₀ (oConv eπ (𝒞y Γ))

  ----------------------------------------------------------------------
  -- The base: the chain of the word of composition.

  module CB {Ψ Ψ₁ : Con} (σ : Sub Ψ₁ Ψ) (τ : Sub Ψ (Y₀ ▷W zero)) (τ₁ : Sub Ψ₁ (Y₁ ▷W zero))
            (eτ : τ ∘ σ ≈s liftW zero σ₀ ∘ τ₁) (w : Tm Ψ (J.World zero τ)) (w₁ : Tm Ψ₁ (J₁.World zero τ₁))
            (ew : w [ σ ]t ≅ w₁) where

    module M = L0 σ τ τ₁ eτ w w₁ ew
    module C  = ChainBase π₀ Ψ τ w
    module C₁ = ChainBase π₁ Ψ₁ τ₁ w₁

    κ : Sub C₁.E₀ C.E₀
    κ = σE zero σ τ τ₁ eτ w w₁ ew

    eWk : J.wkE zero Ψ τ w ∘ κ ≈s σ ∘ J₁.wkE zero Ψ₁ τ₁ w₁
    eWk = wkEN zero σ τ τ₁ eτ w w₁ ew

    eτE : C.τE ∘ κ ≈s liftW zero σ₀ ∘ C₁.τE
    eτE = ∘∘ ∙s ∘C refl≈s eWk ∙s sym≈s ∘∘ ∙s ∘C eτ refl≈s ∙s ∘∘

    eπE : C.πE ∘ κ ≈s C₁.πE
    eπE = ∘∘ ∙s ∘C refl≈s (∘∘ ∙s ∘C refl≈s eτE ∙s sym≈s ∘∘ ∙s ∘C (wkWL zero σ₀) refl≈s ∙s ∘∘)
          ∙s sym≈s ∘∘ ∙s ∘C eπ refl≈s

    -- The paths of the chain: the layers' variables.
    v2 : vz [ κ ]t ≅ vz {A = IdV M.L2.B₁ M.L2.a₁}
    v2 = ≅vz ≅∙ ≅coe

    vC : vz [ wk ∘ κ ]t ≅ vz [ wk {A = IdV M.L2.B₁ M.L2.a₁} ]t
    vC = ≅[≈s] wk∘, ≅∙ ≅vz ≅∙ ≅coe

    eWW : (wk ∘ wk) ∘ κ ≈s M.L1.κ ∘ (wk ∘ wk)
    eWW = M.L2.ww

    v1 : vz [ (wk ∘ wk) ∘ κ ]t ≅ vz [ wk ∘ wk {A = IdV M.L2.B₁ M.L2.a₁} ]t
    v1 = ≅[≈s] eWW ≅∙ ≅sym ≅[∘] ≅∙ ≅[] (≅vz ≅∙ ≅coe)

    vB : vz [ wk ∘ ((wk ∘ wk) ∘ κ) ]t ≅ vz [ wk ∘ (wk ∘ wk {A = IdV M.L2.B₁ M.L2.a₁}) ]t
    vB = ≅[≈s] (∘C refl≈s eWW ∙s sym≈s ∘∘) ≅∙ ≅sym ≅[∘] ≅∙ ≅[] (≅[≈s] wk∘, ≅∙ ≅vz ≅∙ ≅coe) ≅∙ ≅[∘]

    pâ : C.âE [ κ ]t ≅ C₁.âE
    pâ = ≅[] ≅coe ≅∙ ≅[∘] ≅∙ ≅[≈s] eWk ≅∙ ≅sym ≅[∘] ≅∙ ≅[] ew ≅∙ ≅sym ≅coe

    pb̂ : C.b̂E [ κ ]t ≅ C₁.b̂E
    pb̂ = ≅[] ≅coe ≅∙ ≅[∘] ≅∙ ≅[≈s] ∘∘ ≅∙ vB ≅∙ ≅sym ≅coe

    pĉ : C.ĉE [ κ ]t ≅ C₁.ĉE
    pĉ = ≅[] ≅coe ≅∙ ≅[∘] ≅∙ vC ≅∙ ≅sym ≅coe

    NA : C.σa ∘ κ ≈s C₁.σa
    NA = SPN eπE (oConv eτE (fstW zero)) pâ

    NB : C.σb ∘ κ ≈s C₁.σb
    NB = SPN NA (oConv eτE J.b₀) pb̂

    NC : C.σc ∘ κ ≈s C₁.σc
    NC = SPN NB (oConv eτE J.c₀) pĉ

    pg' : C.g' [ κ ]t ≅ C₁.g'
    pg' = ≅[] (≅coe ≅∙ ≅coe) ≅∙ ≅[∘] ≅∙ ≅[≈s] eτE ≅∙ ≅sym ≅[∘] ≅∙ ≅[] eg₀ ≅∙ ≅sym (≅coe ≅∙ ≅coe)

    pĝ : C.ĝ [ κ ]t ≅ C₁.ĝ
    pĝ = ≅[] (≅coe ≅∙ ≅coe) ≅∙ v2 ≅∙ ≅sym (≅coe ≅∙ ≅coe)

    NG : C.σg ∘ κ ≈s C₁.σg
    NG = ∘,≅ (∘,≅ NC pg') pĝ

    pf' : C.f' [ κ ]t ≅ C₁.f'
    pf' = ≅[] (≅coe ≅∙ ≅coe) ≅∙ ≅[∘] ≅∙ ≅[≈s] eτE ≅∙ ≅sym ≅[∘] ≅∙ ≅[] ef₀ ≅∙ ≅sym (≅coe ≅∙ ≅coe)

    pf̂ : C.f̂ [ κ ]t ≅ C₁.f̂
    pf̂ = ≅[] (≅coe ≅∙ ≅coe) ≅∙ ≅[∘] ≅∙ v1 ≅∙ ≅sym (≅coe ≅∙ ≅coe)

    N0 : C.ρ₀ ∘ κ ≈s C₁.ρ₀
    N0 = ∘,≅ (∘,≅ NG pf') pf̂

  ----------------------------------------------------------------------
  -- The step: the new object, its world, the new letter and its lift.

  module CS (m : ℕᵉ) {Ψ Ψ₁ : Con} (σ : Sub Ψ₁ Ψ) (τ : Sub Ψ (Y₀ ▷W suc m)) (τ₁ : Sub Ψ₁ (Y₁ ▷W suc m))
            (eτ : τ ∘ σ ≈s liftW (suc m) σ₀ ∘ τ₁) (w : Tm Ψ (J.World (suc m) τ)) (w₁ : Tm Ψ₁ (J₁.World (suc m) τ₁))
            (ew : w [ σ ]t ≅ w₁) where

    module M = LS m σ τ τ₁ eτ w w₁ ew

    Ψ' = J.Step.Ψ' m Ψ τ w
    τ' = J.Step.τ' m Ψ τ w
    Ψ₁' = J₁.Step.Ψ' m Ψ₁ τ₁ w₁
    τ₁' = J₁.Step.τ' m Ψ₁ τ₁ w₁

    κ : Sub (J₁.ext (suc m) Ψ₁ τ₁ w₁) (J.ext (suc m) Ψ τ w)
    κ = σE (suc m) σ τ τ₁ eτ w w₁ ew

    wkI : Sub (J.ext m Ψ' τ' (JExt.wvar (𝒞y Γ [ π₀ ]o))) Ψ'
    wkI = J.wkE m Ψ' τ' (JExt.wvar (𝒞y Γ [ π₀ ]o))

    wkI₁ : Sub (J₁.ext m Ψ₁' τ₁' (JExt.wvar (𝒞y Γ [ π₁ ]o))) Ψ₁'
    wkI₁ = J₁.wkE m Ψ₁' τ₁' (JExt.wvar (𝒞y Γ [ π₁ ]o))

    eWI : wkI ∘ κ ≈s M.L.κ ∘ wkI₁
    eWI = wkEN m (M.L.κ) τ' τ₁' M.eτ' (JExt.wvar (𝒞y Γ [ π₀ ]o)) (JExt.wvar (𝒞y Γ [ π₁ ]o)) M.L.wv

    eWk : ((wk ∘ wk) ∘ wkI) ∘ κ ≈s σ ∘ ((wk ∘ wk) ∘ wkI₁)
    eWk = wkEN (suc m) σ τ τ₁ eτ w w₁ ew

    eτE : (τ ∘ ((wk ∘ wk) ∘ wkI)) ∘ κ ≈s liftW (suc m) σ₀ ∘ (τ₁ ∘ ((wk ∘ wk) ∘ wkI₁))
    eτE = ∘∘ ∙s ∘C refl≈s eWk ∙s sym≈s ∘∘ ∙s ∘C eτ refl≈s ∙s ∘∘

    pw : coe hom[] (w [ (wk ∘ wk) ∘ wkI ]t) [ κ ]t ≅ coe hom[] (w₁ [ (wk ∘ wk) ∘ wkI₁ ]t)
    pw = ≅[] ≅coe ≅∙ ≅[∘] ≅∙ ≅[≈s] eWk ≅∙ ≅sym ≅[∘] ≅∙ ≅[] ew ≅∙ ≅sym ≅coe

    ph : coe hom[] (J.hW m [ τ ∘ ((wk ∘ wk) ∘ wkI) ]t) [ κ ]t ≅ coe hom[] (J₁.hW m [ τ₁ ∘ ((wk ∘ wk) ∘ wkI₁) ]t)
    ph = ≅[] ≅coe ≅∙ ≅[∘] ≅∙ ≅[≈s] eτE ≅∙ ≅sym ≅[∘] ≅∙ ≅[] (ehW m) ≅∙ ≅sym ≅coe

    pv : vz [ wkI ]t [ κ ]t ≅ vz [ wkI₁ ]t
    pv = ≅[∘] ≅∙ ≅[≈s] eWI ≅∙ ≅sym ≅[∘] ≅∙ ≅[] (≅vz ≅∙ ≅coe)

  ρGN : (m : ℕᵉ) {Ψ Ψ₁ : Con} (σ : Sub Ψ₁ Ψ) (τ : Sub Ψ (Y₀ ▷W m)) (τ₁ : Sub Ψ₁ (Y₁ ▷W m))
        (eτ : τ ∘ σ ≈s liftW m σ₀ ∘ τ₁) (w : Tm Ψ (J.World m τ)) (w₁ : Tm Ψ₁ (J₁.World m τ₁))
        (ew : w [ σ ]t ≅ w₁)
      → ChainMap.ρG π₀ m Ψ τ w ∘ σE m σ τ τ₁ eτ w w₁ ew ≈s ChainMap.ρG π₁ m Ψ₁ τ₁ w₁
  ρGN zero σ τ τ₁ eτ w w₁ ew = CB.N0 σ τ τ₁ eτ w w₁ ew
  ρGN (suc m) σ τ τ₁ eτ w w₁ ew =
    ∘,≅ (∘,≅ (SPN (ρGN m M.L.κ S.τ' S.τ₁' M.eτ' (JExt.wvar (𝒞y Γ [ π₀ ]o)) (JExt.wvar (𝒞y Γ [ π₁ ]o)) M.L.wv)
                  (oConv S.eτE (os oz)) S.pw)
             (≅[] (≅coe ≅∙ ≅substh _ _) ≅∙ S.ph ≅∙ ≅sym (≅coe ≅∙ ≅substh _ _)))
        (≅[] (≅coe ≅∙ ≅coe) ≅∙ S.pv ≅∙ ≅sym (≅coe ≅∙ ≅coe))
    where
      module S = CS m σ τ τ₁ eτ w w₁ ew
      module M = S.M
