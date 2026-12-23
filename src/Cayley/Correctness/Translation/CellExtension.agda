{-# OPTIONS --two-level --without-K #-}

------------------------------------------------------------------------
-- The J-extension of a cell: a cell given at letters extends to words of
-- composites, by path induction on their lifts.
--
-- Each lift, with its endpoint, ranges over a singleton, so that contracting
-- the singletons one after the other reduces to the case of letters.
--
-- Given a body B over the word W m, a datum b
-- (Translation.PulledBackTelescope) and a function f at the datum, JCell
-- builds a term of the translated Π-type 𝒞T (ΠW m B) [ ρ b , f ] from a base
-- case d over the chain's base Ψ₀ = Y b ▷W m ▷ (a world at the first
-- object), as follows:
--
--   * the motive D over the chain is 𝒞T B at the chain map
--     (Translation.SingletonChain) and at f applied, lazily, to the
--     chain's word (appL in Translation.Application), whose type comes
--     from the projection of the chain map (natρG in NatChain);
--   * JE (Translation.JExtension) extends d to the whole chain;
--   * ζ (Translation.TelescopeToChain) pulls the extension back to the
--     telescope, where the motive is the telescope's codomain (Dζ: L2 in
--     Translation.TelescopeToChain for the chain map, and appPBL in
--     Translation.Application for the application);
--   * λ over the telescope (lamPB), and TPB, give the translated Π-type.
--
-- The base case, c_{k+1} applied to its word, is in
-- Translation.JExtensionBase.
------------------------------------------------------------------------

module Cayley.Correctness.Translation.CellExtension where

open import Agda.Primitive
open import Agda.Builtin.Equality
open import Cayley.Correctness.Syntax.Base
open Syntax
open import Cayley.Correctness.Syntax.Conversions
open import Cayley.Correctness.Translation.ConversionLemmas
open import Cayley.Correctness.Translation.Translation
open import Cayley.Correctness.Translation.Words
open import Cayley.Correctness.Translation.CanonicalSubstitution using (≈soV ; pwk2 ; pvz2 ; po2 ; lwk ; lvz ; lo)
open import Cayley.Correctness.Translation.PulledBackTelescope
open import Cayley.Correctness.Translation.JExtension
open import Cayley.Correctness.Translation.SingletonChain
open import Cayley.Correctness.Translation.TelescopeToChain using (ω ; Oy ; Of ; module Zeta)
open import Cayley.Correctness.Translation.Application using (appL ; appPBL)

------------------------------------------------------------------------
-- The projection of the chain map: the source part of the chain map is
-- the lifted prefix projection at the chain's word.

module NatBase {Γ Y₀ : Con} (π₀ : Sub Y₀ (𝒞C Γ)) (Ψ : Con) (τ : Sub Ψ (Y₀ ▷W zero))
               (w : Tm Ψ (JExt.World (𝒞y Γ [ π₀ ]o) zero τ)) where

  open JExt (𝒞y Γ [ π₀ ]o)

  Q : Sub Y₀ Γ
  Q = 𝒞p Γ ∘ π₀

  R₅ : Sub (ext zero Ψ τ w) (Y₀ ▷W zero)
  R₅ = τ ∘ wkE zero Ψ τ w
  R₄ = wk ∘ R₅
  R₃ = wk ∘ R₄
  R₂ = wko ∘ R₃
  R₁ = wko ∘ R₂
  R₀ = wko ∘ R₁

  N0 : 𝒞p Γ ∘ ChainBase.πE π₀ Ψ τ w ≈s Q ∘ R₀
  N0 = sym≈s ∘∘ ∙s ∘C refl≈s (∘∘ ∙s ∘C refl≈s (∘∘ ∙s ∘C refl≈s (∘∘ ∙s ∘C refl≈s ∘∘)))

  N1 : 𝒞p (Γ ▷o) ∘ ChainBase.σa π₀ Ψ τ w ≈s (Q ↑o) ∘ R₁
  N1 = ≈soV (∘C refl≈s po2 ∙s wko∘,o ∙s N0 ∙s sym≈s (∘C refl≈s lo ∙s wko∘,o)) reflˢ

  N2 : 𝒞p (Γ ▷o ▷o) ∘ ChainBase.σb π₀ Ψ τ w ≈s (Q ↑o ↑o) ∘ R₂
  N2 = ≈soV (∘C refl≈s po2 ∙s wko∘,o ∙s N1 ∙s sym≈s (∘C refl≈s lo ∙s wko∘,o)) reflˢ

  N3 : 𝒞p (Γ ▷o ▷o ▷o) ∘ ChainBase.σc π₀ Ψ τ w ≈s (Q ↑o ↑o ↑o) ∘ R₃
  N3 = ≈soV (∘C refl≈s po2 ∙s wko∘,o ∙s N2 ∙s sym≈s (∘C refl≈s lo ∙s wko∘,o)) reflˢ

  N4 : 𝒞p (Γ ▷o ▷o ▷o ▷ hom (oso oz) oz) ∘ ChainBase.σg π₀ Ψ τ w
       ≈s ((Q ↑o ↑o ↑o) ↑ ∘ cc (sym≈ hom[])) ∘ R₄
  N4 = ≈sV (pwk2 ∙s N3 ∙s sym≈s lwk)
           (pvz2 ≅∙ ≅coe ≅∙ ≅coe ≅∙ ≅[] (≅coe ≅∙ ≅[] ≅coe) ≅∙ ≅[∘] ≅∙ ≅sym lvz)

  N5 : 𝒞p (Γ ▷W zero) ∘ ChainBase.ρ₀ π₀ Ψ τ w ≈s liftW zero Q ∘ R₅
  N5 = ≈sV (pwk2 ∙s N4 ∙s sym≈s lwk) (pvz2 ≅∙ ≅coe ≅∙ ≅coe ≅∙ ≅[] ≅coe ≅∙ ≅sym lvz)

module NatStep {Γ Y₀ : Con} (π₀ : Sub Y₀ (𝒞C Γ)) (m : ℕᵉ) (Ψ : Con) (τ : Sub Ψ (Y₀ ▷W suc m))
               (w : Tm Ψ (JExt.World (𝒞y Γ [ π₀ ]o) (suc m) τ)) where

  open JExt (𝒞y Γ [ π₀ ]o)
  open Step m Ψ τ w

  module _ (ρIn : Sub (ext m Ψ' τ' w') (𝒞C (Γ ▷W m)))
           (ylIn : 𝒞y (Γ ▷W m) [ ρIn ]o ≡ˢ yW m [ τ' ]o [ wkE m Ψ' τ' w' ]o)
           (fIn : fstW m [ 𝒞p (Γ ▷W m) ]o [ ρIn ]o ≡ˢ fstW m [ τ' ]o [ wkE m Ψ' τ' w' ]o)
           (wIn : 𝒞w (fstW m) [ ρIn ]t ≅ w' [ wkE m Ψ' τ' w' ]t)
           (IH : 𝒞p (Γ ▷W m) ∘ ρIn ≈s liftW m (𝒞p Γ ∘ π₀) ∘ (τ' ∘ wkE m Ψ' τ' w')) where

    NS : 𝒞p (Γ ▷W suc m) ∘ ChainStep.ρS π₀ m Ψ τ w ρIn ylIn fIn wIn
         ≈s liftW (suc m) (𝒞p Γ ∘ π₀) ∘ (τ ∘ ((wk ∘ wk) ∘ wkE m Ψ' τ' w'))
    NS = ≈sV (pwk2 ∙s ≈soV (∘C refl≈s po2 ∙s wko∘,o ∙s IH ∙s ∘C refl≈s (∘∘ ∙s ∘∘ ∙s ∘∘)
                            ∙s sym≈s (∘C refl≈s lo ∙s wko∘,o))
                           reflˢ
              ∙s sym≈s lwk)
             (pvz2 ≅∙ ≅coe ≅∙ ≅substh reflˢ (symˢ fIn) ≅∙ ≅coe ≅∙ ≅[] ≅coe ≅∙ ≅sym lvz)

module NatChain {Γ Y₀ : Con} (π₀ : Sub Y₀ (𝒞C Γ)) where

  open JExt (𝒞y Γ [ π₀ ]o)

  natρG : (m : ℕᵉ) (Ψ : Con) (τ : Sub Ψ (Y₀ ▷W m)) (w : Tm Ψ (World m τ))
        → 𝒞p (Γ ▷W m) ∘ ChainMap.ρG π₀ m Ψ τ w ≈s liftW m (𝒞p Γ ∘ π₀) ∘ (τ ∘ wkE m Ψ τ w)
  natρG zero Ψ τ w    = NatBase.N5 π₀ Ψ τ w
  natρG (suc m) Ψ τ w =
    NatStep.NS π₀ m Ψ τ w (ChainMap.ρG π₀ m Ψ' τ' w') (ChainMap.ylG π₀ m Ψ' τ' w')
      (ChainMap.fG π₀ m Ψ' τ' w') (ChainMap.wG π₀ m Ψ' τ' w') (natρG m Ψ' τ' w')
    where
      Ψ' = Step.Ψ' m Ψ τ w
      τ' = Step.τ' m Ψ τ w
      w' = Step.w' m Ψ τ w

------------------------------------------------------------------------
-- The J-extension of a cell over a datum.

module JCell {Γ : Con} (m : ℕᵉ) (B : Ty (Γ ▷W m)) (b : PB Γ) (f : Tm (Y b) (ΠW m B [ 𝒞p Γ ]T [ ρ b ]T)) where

  open JExt (y' b)

  P : Sub (Y b) Γ
  P = 𝒞p Γ ∘ ρ b

  F : Tm (Y b) (ΠW m B [ P ]T)
  F = coe [∘] f

  -- The chain's base: the word with a world at its first object.
  Ψ₀ : Con
  Ψ₀ = Y b ▷W m ▷ hom (yW m) (fstW m)

  τ₀ : Sub Ψ₀ (Y b ▷W m)
  τ₀ = wk

  w₀ : Tm Ψ₀ (World m τ₀)
  w₀ = coe hom[] vz

  E₀ : Con
  E₀ = ext m Ψ₀ τ₀ w₀

  ρE : Sub E₀ (𝒞C (Γ ▷W m))
  ρE = ChainMap.ρG (ρ b) m Ψ₀ τ₀ w₀

  -- f applied to the chain's word.
  appE : Tm E₀ (B [ 𝒞p (Γ ▷W m) ]T [ ρE ]T)
  appE = coe ([]sq (sym≈s (NatChain.natρG (ρ b) m Ψ₀ τ₀ w₀))) (appL m P F [ τ₀ ∘ wkE m Ψ₀ τ₀ w₀ ]t)

  -- The motive.
  D : Ty E₀
  D = 𝒞T B [ ρE , appE ]T

  -- ζ at the top: the base from ω and the telescope's first world.
  w₁ : Tm (Y (PBW m b)) (hom (yW m) (fstW m) [ ω m b ]T)
  w₁ = coe (tr≈ hom[] (tr≈ (homˢ (Oy m b) (Of m b)) (sym≈ hom[]))) (𝒞w (fstW m) [ ρ (PBW m b) ]t)

  ψ₀ : Sub (Y (PBW m b)) Ψ₀
  ψ₀ = ω m b , w₁

  C1 : τ₀ ∘ ψ₀ ≈s ω m b ∘ id
  C1 = wk∘, ∙s sym≈s ∘id

  C2 : w₀ [ ψ₀ ]t ≅ 𝒞w (fstW m) [ ρ (PBW m b) ]t [ id ]t
  C2 = ≅[] ≅coe ≅∙ ≅vz ≅∙ ≅coe ≅∙ ≅sym ≅[id]

  ζ : Sub (Y (PBW m b)) E₀
  ζ = Zeta.ζG b m Ψ₀ τ₀ w₀ ψ₀ id C1 C2

  -- Along ζ, the motive is the telescope's codomain.
  appζ : appE [ ζ ]t ≅ appPB m b B f
  appζ = ≅[] ≅coe ≅∙ ≅[∘] ≅∙ ≅[≈s] (∘∘ ∙s ∘C refl≈s (Zeta.L1 b m Ψ₀ τ₀ w₀ ψ₀ id C1 C2) ∙s wk∘,)
         ≅∙ appPBL m b B P (nσ b) F f ≅coe

  Dζ : D [ ζ ]T ≈ 𝒞T B [ ρ (PBW m b) , appPB m b B f ]T
  Dζ = tr≈ [∘] ([≈s] (≈sV (sym≈s ∘∘ ∙s ∘C wk∘, refl≈s ∙s Zeta.L2 b m Ψ₀ τ₀ w₀ ψ₀ id C1 C2 ∙s ∘id
                            ∙s sym≈s wk∘,)
                           (≅sym ≅[∘] ≅∙ ≅[] ≅vz ≅∙ appζ ≅∙ ≅sym ≅vz)))

  -- The J-extension, from a base case over the section.
  module _ (d : Tm Ψ₀ (D [ sec m Ψ₀ τ₀ w₀ ]T)) where

    body : Tm (Y (PBW m b)) (𝒞T B [ ρ (PBW m b) , appPB m b B f ]T)
    body = coe Dζ (JE m Ψ₀ τ₀ w₀ D d [ ζ ]t)

    ĉ : Tm (Y b) (𝒞T (ΠW m B) [ ρ b , f ]T)
    ĉ = coe (sym≈ (TPB m b B f)) (lamPB m b body)
