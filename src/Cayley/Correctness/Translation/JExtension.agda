{-# OPTIONS --two-level --without-K #-}

------------------------------------------------------------------------
-- A term over the letters of a word extends to all worlds and lifts over the
-- word, because these form a chain of singletons.
--
-- Over a context Ψ with a substitution τ into a word Y₀ ▷W m and a world w
-- at the word's first object, the translated worlds and lifts of the word
-- form a chain of based singletons: from the first object up, each next
-- object's world ô' with a path IdV (hom y o') (x · ô), the letter x
-- composed with the previous world.  ext m Ψ τ w extends Ψ by the chain (in
-- chain order, each singleton last when it is eliminated), sec is its
-- section at reflV all the way down, and JE extends a term over the section
-- to the whole chain, one Jc per singleton: the step m → m + 1 adds the
-- singleton of the new letter h (based at h · w) in front, and its Jc
-- happens innermost, in the base case of the inner extension, where that
-- singleton is the end of the context.
--
-- The translation does not enter here; Translation.TelescopeToChain relates
-- the chain to translated words.
------------------------------------------------------------------------

module Cayley.Correctness.Translation.JExtension where

open import Agda.Primitive
open import Cayley.Correctness.Syntax.Base
open Syntax
open Check using (vh ; wkh)
open import Cayley.Correctness.Syntax.Conversions
open import Cayley.Correctness.Translation.Words
open import Cayley.Correctness.Translation.CanonicalSubstitution using (wkW)

module JExt {Y₀ : Con} (y : Obj Y₀) where

  -- The object y in the word context.
  yW : (m : ℕᵉ) → Obj (Y₀ ▷W m)
  yW m = y [ wkW m ]o

  -- The worlds at the first object.
  World : (m : ℕᵉ) {Ψ : Con} → Sub Ψ (Y₀ ▷W m) → Ty Ψ
  World m τ = hom (yW m [ τ ]o) (fstW m [ τ ]o)

  -- Letters of the word of composition: f : hom a b and g : hom b c.
  b₀ c₀ : Obj (Y₀ ▷W zero)
  b₀ = os (os (oso oz))
  c₀ = os (os oz)

  f₀ : Tm (Y₀ ▷W zero) (hom (fstW zero) b₀)
  f₀ = vh {a = os (oso (oso oz))} {os (oso oz)}

  g₀ : Tm (Y₀ ▷W zero) (hom b₀ c₀)
  g₀ = wkh (vh {a = oso oz} {oz}) wk

  -- The new letter of W (m + 1): h : hom x (fst m).
  hW : (m : ℕᵉ) → Tm (Y₀ ▷W suc m) (hom (os oz) (os (oso (fstW m))))
  hW m = vh

  -- A world variable, two binders back, at its own objects.
  wvar : {Ψ : Con} {P Q : Obj Ψ} {B : Ty (Ψ ▷ hom P Q)}
       → Tm (Ψ ▷ hom P Q ▷ B) (hom (P [ wk ]o [ wk ]o) (Q [ wk ]o [ wk ]o))
  wvar = coe (tr≈ ([]≈ hom[]) hom[]) (vz [ wk ]t)

  -- The chain of singletons, its section, and the extension.
  ext : (m : ℕᵉ) (Ψ : Con) (τ : Sub Ψ (Y₀ ▷W m)) (w : Tm Ψ (World m τ)) → Con
  sec : (m : ℕᵉ) (Ψ : Con) (τ : Sub Ψ (Y₀ ▷W m)) (w : Tm Ψ (World m τ)) → Sub Ψ (ext m Ψ τ w)
  JE  : (m : ℕᵉ) (Ψ : Con) (τ : Sub Ψ (Y₀ ▷W m)) (w : Tm Ψ (World m τ))
        (D : Ty (ext m Ψ τ w)) → Tm Ψ (D [ sec m Ψ τ w ]T) → Tm (ext m Ψ τ w) D

  -- The step: the singleton of the new letter h, based at h · w, then the
  -- chain of the shorter word, with its first world that singleton's end.
  module Step (m : ℕᵉ) (Ψ : Con) (τ : Sub Ψ (Y₀ ▷W suc m)) (w : Tm Ψ (World (suc m) τ)) where
    τ₁ : Sub Ψ (Y₀ ▷W m)
    τ₁ = (wko ∘ wk) ∘ τ
    A : Ty Ψ
    A = World m τ₁
    a : Tm Ψ A
    a = coe hom[] (hW m [ τ ]t) · w
    Ψ' : Con
    Ψ' = Ψ ▷ A ▷ IdV A a
    τ' : Sub Ψ' (Y₀ ▷W m)
    τ' = τ₁ ∘ (wk ∘ wk)
    w' : Tm Ψ' (World m τ')
    w' = wvar

  module Base (Ψ : Con) (τ : Sub Ψ (Y₀ ▷W zero)) (w : Tm Ψ (World zero τ)) where
    B₁ : Ty Ψ
    B₁ = hom (yW zero [ τ ]o) (b₀ [ τ ]o)
    a₁ : Tm Ψ B₁
    a₁ = coe hom[] (f₀ [ τ ]t) · w
    Ψ₁ : Con
    Ψ₁ = Ψ ▷ B₁ ▷ IdV B₁ a₁
    τ₂ : Sub Ψ₁ (Y₀ ▷W zero)
    τ₂ = τ ∘ (wk ∘ wk)
    C₁ : Ty Ψ₁
    C₁ = hom (yW zero [ τ₂ ]o) (c₀ [ τ₂ ]o)
    a₂ : Tm Ψ₁ C₁
    a₂ = coe hom[] (g₀ [ τ₂ ]t) · wvar

  ext zero Ψ τ w    = Base.Ψ₁ Ψ τ w ▷ Base.C₁ Ψ τ w ▷ IdV (Base.C₁ Ψ τ w) (Base.a₂ Ψ τ w)
  ext (suc m) Ψ τ w = ext m (Step.Ψ' m Ψ τ w) (Step.τ' m Ψ τ w) (Step.w' m Ψ τ w)

  sec zero Ψ τ w    = reflV (Base.a₂ Ψ τ w) ∘ reflV (Base.a₁ Ψ τ w)
  sec (suc m) Ψ τ w = sec m (Step.Ψ' m Ψ τ w) (Step.τ' m Ψ τ w) (Step.w' m Ψ τ w) ∘ reflV (Step.a m Ψ τ w)

  JE zero Ψ τ w D d    = Jc D refl≈ (Jc (D [ reflV (Base.a₂ Ψ τ w) ]T) (sym≈ [∘]) d)
  JE (suc m) Ψ τ w D d =
    JE m (Step.Ψ' m Ψ τ w) (Step.τ' m Ψ τ w) (Step.w' m Ψ τ w) D
       (Jc (D [ sec m (Step.Ψ' m Ψ τ w) (Step.τ' m Ψ τ w) (Step.w' m Ψ τ w) ]T) (sym≈ [∘]) d)

  -- The extension restricted to the section is the base case (Jcβ, once
  -- per singleton).
  JEβ : (m : ℕᵉ) (Ψ : Con) (τ : Sub Ψ (Y₀ ▷W m)) (w : Tm Ψ (World m τ))
        (D : Ty (ext m Ψ τ w)) (d : Tm Ψ (D [ sec m Ψ τ w ]T))
      → JE m Ψ τ w D d [ sec m Ψ τ w ]t ≅ d
  JEβ zero Ψ τ w D d =
    ≅sym ≅[∘] ≅∙ ≅[] (≈t→≅ Jcβ ≅∙ ≅coe) ≅∙ ≈t→≅ Jcβ ≅∙ ≅coe
  JEβ (suc m) Ψ τ w D d =
    ≅sym ≅[∘] ≅∙ ≅[] (JEβ m (Step.Ψ' m Ψ τ w) (Step.τ' m Ψ τ w) (Step.w' m Ψ τ w) D _)
    ≅∙ ≈t→≅ Jcβ ≅∙ ≅coe

  -- The weakening past the chain.
  wkE : (m : ℕᵉ) (Ψ : Con) (τ : Sub Ψ (Y₀ ▷W m)) (w : Tm Ψ (World m τ)) → Sub (ext m Ψ τ w) Ψ
  wkE zero Ψ τ w    = (wk ∘ wk) ∘ (wk ∘ wk)
  wkE (suc m) Ψ τ w = (wk ∘ wk) ∘ wkE m (Step.Ψ' m Ψ τ w) (Step.τ' m Ψ τ w) (Step.w' m Ψ τ w)
