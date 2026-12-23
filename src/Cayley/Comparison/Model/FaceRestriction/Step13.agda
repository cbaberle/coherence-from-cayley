{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- The object type of a chain of three maps, restricted to the triangle
-- {1,2,3}, is the object type of that triangle's own model.
--
-- For any chain c of length 3 (Nerve.Chains, abstract X and maps) with
-- any composite equation cmp, and the d = 2 model Md (Triangle.Model) at the
-- chain's own maps along the face's edges (ι₁, ι₂ := g at {1,2}, {2,3}; the
-- letter data H, m, S, Sm, Tl, Tlm arbitrary, as they do not enter the
-- objects):
--
--   rOc : Cv ε (RτD (O) [ιε]) (Md.O₃)
--
-- by FaceRestriction.Step07.RN.rO, whose hypotheses (the raw data at τ ⊙ σ
-- and σ) hold by cases on σ and reflᶠ: at closed faces the chain's maps and
-- Md's are the same terms after computing the thinnings.  No skeleton is
-- unfolded.
------------------------------------------------------------------------

module Cayley.Comparison.Model.FaceRestriction.Step13 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; reflᶠ ; Thᵉ ; done ; keep ; skip ; _⊙ᵉ_)
open import Cayley.Comparison.Model.Terms using (ε)
open import Cayley.Comparison.Model.Reindexing using (rx)
open import Cayley.Comparison.Model.Conversions.Base using (Cv)
open import Cayley.Comparison.Model.Nerve.Base using (ν₁' ; module Nerve ; module Mv)
open import Cayley.Comparison.Model.Nerve.Chains using (Chain ; g ; gc)
open import Cayley.Comparison.Naturality.Triangles.Generic using (Tri)
open import Cayley.Comparison.Model.Nerve.Coercions using (TlmTy)
open import Cayley.Comparison.Model.Triangle.Model using (module Md)
open import Cayley.Comparison.Model.FaceRestriction.Restriction using (module Restr)
open import Cayley.Comparison.Model.FaceRestriction.Step03 using (N3)
open import Cayley.Comparison.Model.FaceRestriction.Step04 using (module RP)
open import Cayley.Comparison.Model.FaceRestriction.Step07 using (module RN)

private
  ₑ1 ₑ2 ₑ3 : ℕᵉ
  ₑ1 = suc zero
  ₑ2 = suc ₑ1
  ₑ3 = suc ₑ2

-- The closed 2-face {1,2,3} of Δ³.
s123 : Thᵉ ₑ3 (suc ₑ3)
s123 = skip (keep (keep (keep done)))

module CF (X : Thᵉ ₑ1 (suc ₑ3) → Set) (c : Chain ₑ3 X) (cmp : Mv.CmpTy X (g ₑ3 X c)) where

  Ob₁ Ob₂ Ob₃ : Set
  Ob₁ = X (skip (keep (skip (skip done))))
  Ob₂ = X (skip (skip (keep (skip done))))
  Ob₃ = X (skip (skip (skip (keep done))))

  ι₁ : Ob₁ → Ob₂
  ι₁ = g ₑ3 X c (s123 ⊙ᵉ keep (keep (skip done))) ν₁'

  ι₂ : Ob₂ → Ob₃
  ι₂ = g ₑ3 X c (s123 ⊙ᵉ skip (keep (keep done))) ν₁'

  module At (H₁ : Ob₁ → Ob₁ → Set) (H₂ : Ob₂ → Ob₂ → Set) (H₃ : Ob₃ → Ob₃ → Set)
            (m₁ : (a b c : Ob₁) → H₁ b c → H₁ a b → H₁ a c) (m₂ : (a b c : Ob₂) → H₂ b c → H₂ a b → H₂ a c)
            (m₃ : (a b c : Ob₃) → H₃ b c → H₃ a b → H₃ a c)
            (S₁ : (a b : Ob₁) → H₁ a b → H₂ (ι₁ a) (ι₁ b) → Set)
            (Sm₁ : (a b c : Ob₁) {g' : H₁ b c} {g : H₂ (ι₁ b) (ι₁ c)} {f' : H₁ a b} {f : H₂ (ι₁ a) (ι₁ b)}
                 → S₁ b c g' g → S₁ a b f' f → S₁ a c (m₁ a b c g' f') (m₂ (ι₁ a) (ι₁ b) (ι₁ c) g f))
            (S₂ : (a b : Ob₂) → H₂ a b → H₃ (ι₂ a) (ι₂ b) → Set)
            (Sm₂ : (a b c : Ob₂) {g' : H₂ b c} {g : H₃ (ι₂ b) (ι₂ c)} {f' : H₂ a b} {f : H₃ (ι₂ a) (ι₂ b)}
                 → S₂ b c g' g → S₂ a b f' f → S₂ a c (m₂ a b c g' f') (m₃ (ι₂ a) (ι₂ b) (ι₂ c) g f))
            (S₁₃ : (a b : Ob₁) → H₁ a b → H₃ (ι₂ (ι₁ a)) (ι₂ (ι₁ b)) → Set)
            (Sm₁₃ : (a b c : Ob₁) {g' : H₁ b c} {g : H₃ (ι₂ (ι₁ b)) (ι₂ (ι₁ c))} {f' : H₁ a b} {f : H₃ (ι₂ (ι₁ a)) (ι₂ (ι₁ b))}
                  → S₁₃ b c g' g → S₁₃ a b f' f → S₁₃ a c (m₁ a b c g' f') (m₃ (ι₂ (ι₁ a)) (ι₂ (ι₁ b)) (ι₂ (ι₁ c)) g f))
            (Tl : (a b : Ob₁) → Tri (S₁ a b) (S₂ (ι₁ a) (ι₁ b)) (S₁₃ a b))
            (Tlm : TlmTy ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl) where

    module M = Md ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm
    module R = RN s123 X (g ₑ3 X c) (gc ₑ3 X c) cmp M.X (g ₑ2 M.X M.ch) (gc ₑ2 M.X M.ch) M.cmp
    open RP s123 using (ιε₃)
    open Restr s123 using (RτD₃)

    hV : R.HypV
    hV (keep (skip (skip done))) = reflᶠ
    hV (skip (keep (skip done))) = reflᶠ
    hV (skip (skip (keep done))) = reflᶠ
    hV (skip (skip (skip ())))

    hE : R.HypE
    hE (keep (keep (skip done))) = reflᶠ
    hE (keep (skip (keep done))) = reflᶠ
    hE (skip (keep (keep done))) = reflᶠ
    hE (keep (skip (skip ())))
    hE (skip (keep (skip ())))
    hE (skip (skip (keep ())))
    hE (skip (skip (skip ())))

    hT : R.HypT
    hT (keep (keep (keep done))) = reflᶠ
    hT (keep (keep (skip ())))
    hT (keep (skip (keep ())))
    hT (skip (keep (keep ())))
    hT (skip (skip (skip ())))
    hT (keep (skip (skip ())))
    hT (skip (keep (skip ())))
    hT (skip (skip (keep ())))

    rOc : Cv N3 (ε N3 {ₑ2}) (rx N3 ιε₃ (RτD₃ (ε N3) (Nerve.O X (g ₑ3 X c) (gc ₑ3 X c) cmp N3))) M.O₃
    rOc = R.rO hV hE hT
