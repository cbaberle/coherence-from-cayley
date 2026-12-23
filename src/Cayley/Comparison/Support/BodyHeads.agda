{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- Every cell body is built from hom by identity types and substitutions, and
-- the Cayley translation keeps types in this form.
--
-- Hd A: A is built from hom by identity types and substitutions.  Every
-- body of the tower has a head (bodyHd), because the Cayley translation
-- preserves heads (Hd-𝒞):
--
--   𝒞T (hom c d)  = homT … = Id (hom …) (vhom · w) w'
--                                              (Translation.Kernel)
--   𝒞T (Id A s t) = IdTr.IdT (𝒞T A) … [ cc Id[] ]T, and IdT is an
--                   identity type in 𝒞T A [ ⟨ s ⟩ ]T [ wk ]T
--                                              (Translation.Generic)
--   𝒞T (C [ σ ]T) = 𝒞T C [ 𝒞S σ ↑ ∘ (wk , coe … vz) ]T
--                                              (Translation.Translation)
--
-- and the body of level n + 1 is 𝒞T B [ κ, u ]T (Translation.Tower.Next).
-- Support.FreeFaceProperty is proved by induction on heads; it needs no
-- tower view (Translation.CellShapes.Tw) and no conversion.
------------------------------------------------------------------------

module Cayley.Comparison.Support.BodyHeads where

open import Cayley.Correctness.Syntax.Base
open Syntax
open import Cayley.Correctness.Syntax.Conversions using (⟨_⟩ ; cc)
open import Cayley.Correctness.Translation.Generic using (module IdTr)
open import Cayley.Correctness.Translation.Translation
open import Cayley.Correctness.Translation.Words using (ℕᵉ ; zero ; suc)
open import Cayley.Correctness.Translation.Tower using (Lvl ; module Lvl ; tower)

data Hd : {Γ : Con} → Ty Γ → SSet where
  hd-hom : {Γ : Con} (c d : Obj Γ) → Hd (hom c d)
  hd-Id  : {Γ : Con} {A : Ty Γ} (s t : Tm Γ A) → Hd A → Hd (Id A s t)
  hd-sub : {Γ Δ : Con} {C : Ty Γ} (σ : Sub Δ Γ) → Hd C → Hd (C [ σ ]T)

-- The translated identity type is an identity type.
opaque
  unfolding IdTr.IdT
  hd-IdT : {X : Con} {A' : Ty X} {T : Ty (X ▷ A')} (s t : Tm X A')
           (ŝ : Tm X (T [ ⟨ s ⟩ ]T)) (t̂ : Tm X (T [ ⟨ t ⟩ ]T))
         → Hd T → Hd (IdTr.IdT T s t ŝ t̂)
  hd-IdT s t ŝ t̂ h = hd-Id _ _ (hd-sub wk (hd-sub ⟨ s ⟩ h))

-- The translation preserves heads.
Hd-𝒞 : {Γ : Con} {A : Ty Γ} → Hd A → Hd (𝒞T A)
Hd-𝒞 (hd-hom c d)   = hd-Id _ _ (hd-hom _ _)
Hd-𝒞 {Γ} (hd-Id s t h) = hd-sub (cc Id[]) (hd-IdT (s [ 𝒞p Γ ]t) (t [ 𝒞p Γ ]t) (𝒞t s) (𝒞t t) (Hd-𝒞 h))
Hd-𝒞 (hd-sub σ h)   = hd-sub _ (Hd-𝒞 h)

-- Every body of the tower has a head.
bodyHd : (n : ℕᵉ) → Hd (Lvl.B (tower n))
bodyHd zero    = hd-Id _ _ (hd-hom _ _)
bodyHd (suc n) = hd-sub _ (Hd-𝒞 (bodyHd n))
