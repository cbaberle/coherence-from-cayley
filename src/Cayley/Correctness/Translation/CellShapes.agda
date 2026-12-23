{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- The Cayley translation of an iterated identity type over a type of arrows
-- is again one.
--
-- So the body of every cell of the tower has this shape, and this is all
-- that the evaluation of the cells (Correctness.Evaluation) uses about it.
--
--   * Tw r A: A is an identity tower over hom out of r (up to a
--     syntactic equation of the domain, and up to conversion);
--   * shape: the translation of such a tower at any point (σ , a) of
--     the translated context whose base world is r', 𝒞y X [ σ ]o ≡ˢ r',
--     is again one, over hom out of r'.  At hom by liftT; at Id the
--     translated identity type is an identity type in the translated
--     type at the first end (shapeId, through IdT-β); at a conversion
--     through 𝒞≈.
--
-- At the tower, σ is the canonical substitution κ and r' = fstW (suc m)
-- (ylκ in Translation.CanonicalSubstitution), so every body is a tower over
-- its first object.
------------------------------------------------------------------------

module Cayley.Correctness.Translation.CellShapes where

open import Agda.Primitive
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
open import Cayley.Correctness.Syntax.Base
open Syntax
open import Cayley.Correctness.Syntax.Conversions
open import Cayley.Correctness.Translation.Generic
open import Cayley.Correctness.Translation.Translation

-- Identity towers over hom out of r (up to a syntactic equation of the
-- domain, and up to conversion).
data Tw {Γ : Con} (r : Obj Γ) : Ty Γ → SSet where
  twHom  : (c d : Obj Γ) → c ≡ˢ r → Tw r (hom c d)
  twId   : {A : Ty Γ} → Tw r A → (s t : Tm Γ A) → Tw r (Id A s t)
  twConv : {A A' : Ty Γ} → A ≈ A' → Tw r A → Tw r A'

module _ {X Y : Con} (σ : Sub Y (𝒞C X)) (r : Obj Y) (yr : 𝒞y X [ σ ]o ≡ˢ r) where

  -- hom: the translated hom is an identity type in hom out of the base
  -- world (liftT).
  shapeHom : {a b : Obj X} (x : Tm Y (hom a b [ 𝒞p X ]T [ σ ]T)) → Tw r (𝒞T (hom a b) [ σ , x ]T)
  shapeHom x = twConv (sym≈ (liftT σ x)) (twId (twHom _ _ yr) _ _)

  -- Id: the translated identity type is an identity type in the
  -- translated type at the first end.
  shapeId : {A : Ty X} (s t : Tm X A) (p : Tm Y (Id A s t [ 𝒞p X ]T [ σ ]T))
          → Tw r (𝒞T A [ σ , s [ 𝒞p X ]t [ σ ]t ]T) → Tw r (𝒞T (Id A s t) [ σ , p ]T)
  shapeId {A} s t p tA = twConv (sym≈ chain) (twId tA _ _)
    where
      s₀ = s [ 𝒞p X ]t
      τσ : wk ∘ (cc Id[] ∘ (σ , p)) ≈s σ
      τσ = sym≈s ∘∘ ∙s ∘C wk∘, refl≈s ∙s wk∘,
      S : (⟨ s₀ ⟩ ∘ wk) ∘ (cc Id[] ∘ (σ , p)) ≈s (σ , s₀ [ σ ]t)
      S = ∘∘ ∙s ,∘ ∙s ,C≅ (id∘ ∙s τσ) (≅coe ≅∙ ≅[] ≅coe ≅∙ ≅[≈s] τσ)
      e : 𝒞T A [ ⟨ s₀ ⟩ ]T [ wk ]T [ cc Id[] ∘ (σ , p) ]T ≈ 𝒞T A [ σ , s₀ [ σ ]t ]T
      e = tr≈ ([]≈ [∘]) (tr≈ [∘] ([≈s] S))
      chain : 𝒞T (Id A s t) [ σ , p ]T ≈ Id (𝒞T A [ σ , s₀ [ σ ]t ]T) _ _
      chain = tr≈ [∘] (tr≈ ([]≈ (IdTr.IdT-β (𝒞T A) s₀ (t [ 𝒞p X ]t) (𝒞t s) (𝒞t t)))
                         (tr≈ Id[] (IdC e refl≈t refl≈t)))

-- Every identity tower translates to one, at any point whose base world
-- is the new root.
shape : {X Y : Con} {r₀ : Obj X} {A : Ty X} → Tw r₀ A → (σ : Sub Y (𝒞C X)) (r : Obj Y) (yr : 𝒞y X [ σ ]o ≡ˢ r)
        (a : Tm Y (A [ 𝒞p X ]T [ σ ]T)) → Tw r (𝒞T A [ σ , a ]T)
shape (twHom c d _) σ r yr a = shapeHom σ r yr a
shape (twId tA s t) σ r yr a = shapeId σ r yr s t a (shape tA σ r yr (s [ 𝒞p _ ]t [ σ ]t))
shape {X} (twConv {A} {A'} eq tA) σ r yr a =
  twConv conv (shape tA σ r yr (coe ([]≈ ([]≈ (sym≈ eq))) a))
  where
    a' = coe ([]≈ ([]≈ (sym≈ eq))) a
    S : cc ([]≈ {σ = 𝒞p X} eq) ∘ (σ , a') ≈s (σ , a)
    S = ,∘ ∙s ,C≅ wk∘, (≅coe ≅∙ ≅[] ≅coe ≅∙ ≅vz ≅∙ ≅coe)
    conv : 𝒞T A [ σ , a' ]T ≈ 𝒞T A' [ σ , a ]T
    conv = tr≈ ([]≈ (𝒞≈ eq)) (tr≈ [∘] ([≈s] S))
