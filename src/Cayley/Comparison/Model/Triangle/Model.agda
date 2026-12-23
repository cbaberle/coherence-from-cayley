{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- The simplicial model over a triangle of graphs: two maps, a naturality
-- relation on each of the three edges, and a ternary relation between them.
--
-- Its types of objects and of arrows are, on the nose, those of the ternary
-- naturality relation; the comparison starts from there.
--
-- Over NatTri's sixteen parameters, the chain X₀ →ι₁ X₁ →ι₂ X₂ (d = 2,
-- Nerve.Chains) with the given packages S₁, S₂, S₁₃ at the edges 01,
-- 12, 02, cmp := reflᶠ, and the given Tl, Tlm at the triangle:
--
--   O₃     the hybrid object nerve at K = 3 (Nerve.Base.Nerve);
--   H₃     the letter tower at K = 3 (Letters.Base.Lt2's H ₑ3);
--   M      Interpretation.Base.IntM {ₑ3} {ₑ2} O₃ H₃, the d = 2 model.
--
-- The labels agree with NatTri's by reflᶠ (the checks below): objects
-- X v, ι q₀ ≡ q₁ at every edge (ι₂ ∘ ι₁ at 02), TriO at the triangle;
-- letters Hv v, NatI's homN of N₁₂, N₂₃, N₁₃ at the edges, HomT's homT
-- at the triangle.
--
-- NatTri's modules are applied only at this closed triangle.
------------------------------------------------------------------------

module Cayley.Comparison.Model.Triangle.Model where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (reflᶠ ; Thᵉ ; done ; keep ; skip ; _⊙ᵉ_)
open import Cayley.Comparison.Model.OuterSigma using (_,ᵉ_)
open import Cayley.Comparison.Model.Uniqueness.Statement using (ν₀)
open import Cayley.Comparison.Model.Nerve.Base using (ν₁' ; module Mv)
open import Cayley.Comparison.Model.Contexts
open import Cayley.Comparison.Model.Terms using (ε)
open import Cayley.Comparison.Model.Nerve.Chains using (Chain ; fn ; g ; gc ; module ChainNerve)
open import Cayley.Comparison.Naturality.Triangles.Generic using (Tri)
open import Cayley.Comparison.Naturality.Triangles.Letters using (module HomT)
open import Cayley.Comparison.Model.Nerve.Coercions using (TlmTy ; module Pkg)
open import Cayley.Comparison.Model.Letters.Base
open import Cayley.Comparison.Model.Interpretation.Base using (module IntM)

v0 v1 v2 : Thᵉ ₑ1 ₑ3
v0 = keep (skip (skip done))
v1 = skip (keep (skip done))
v2 = skip (skip (keep done))

σ₂ : Thᵉ ₑ3 ₑ3
σ₂ = keep (keep (keep done))

-- The vertices of Δ¹ (an edge's two ends).
w₀ w₁ : Thᵉ ₑ1 ₑ2
w₀ = keep (skip done)
w₁ = skip (keep done)

module Md {Ob₁ Ob₂ Ob₃ : Set} (ι₁ : Ob₁ → Ob₂) (ι₂ : Ob₂ → Ob₃)
          (H₁ : Ob₁ → Ob₁ → Set) (H₂ : Ob₂ → Ob₂ → Set) (H₃ : Ob₃ → Ob₃ → Set)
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

  X : Thᵉ ₑ1 ₑ3 → Set
  X (keep (skip (skip done))) = Ob₁
  X (skip (keep (skip done))) = Ob₂
  X (skip (skip (keep done))) = Ob₃
  X (skip (skip (skip ())))

  ch : Chain ₑ2 X
  ch = fn ι₁ ,ᵉ (fn ι₂ ,ᵉ record {})

  Hv : (v : Thᵉ ₑ1 ₑ3) → X v → X v → Set
  Hv (keep (skip (skip done))) = H₁
  Hv (skip (keep (skip done))) = H₂
  Hv (skip (skip (keep done))) = H₃
  Hv (skip (skip (skip ())))

  mv : (v : Thᵉ ₑ1 ₑ3) (a b c : X v) → Hv v b c → Hv v a b → Hv v a c
  mv (keep (skip (skip done))) = m₁
  mv (skip (keep (skip done))) = m₂
  mv (skip (skip (keep done))) = m₃
  mv (skip (skip (skip ())))

  Se : (σ : Thᵉ ₑ2 ₑ3) → Pkg.Rel X Hv mv (σ ⊙ᵉ ν₀ ₑ1) (σ ⊙ᵉ ν₁') (g ₑ2 X ch σ ν₁')
  Se (keep (keep (skip done))) = S₁
  Se (keep (skip (keep done))) = S₁₃
  Se (skip (keep (keep done))) = S₂
  Se (keep (skip (skip ())))
  Se (skip (keep (skip ())))
  Se (skip (skip (keep ())))
  Se (skip (skip (skip ())))

  Sme : (σ : Thᵉ ₑ2 ₑ3) → Pkg.Clo X Hv mv (σ ⊙ᵉ ν₀ ₑ1) (σ ⊙ᵉ ν₁') (g ₑ2 X ch σ ν₁') (Se σ)
  Sme (keep (keep (skip done))) = Sm₁
  Sme (keep (skip (keep done))) = Sm₁₃
  Sme (skip (keep (keep done))) = Sm₂
  Sme (keep (skip (skip ())))
  Sme (skip (keep (skip ())))
  Sme (skip (skip (keep ())))
  Sme (skip (skip (skip ())))

  cmp : Mv.CmpTy X (g ₑ2 X ch)
  cmp (keep (keep (keep done))) = reflᶠ
  cmp (keep (keep (skip ())))
  cmp (keep (skip (keep ())))
  cmp (skip (keep (keep ())))
  cmp (skip (skip (skip ())))
  cmp (keep (skip (skip ())))
  cmp (skip (keep (skip ())))
  cmp (skip (skip (keep ())))

  open Lt X (g ₑ2 X ch) (gc ₑ2 X ch) Hv mv Se Sme cmp public using (𝕆 ; ℍ ; module Lt1)
  module LL = Lt X (g ₑ2 X ch) (gc ₑ2 X ch) Hv mv Se Sme cmp
  open LL.Lt1 using (TlTy) renaming (S₁₃ to S₁₃σ ; Sm₁₃ to Sm₁₃σ)

  Tle : TlTy
  Tle (keep (keep (keep done))) = Tl
  Tle (keep (keep (skip ())))
  Tle (keep (skip (keep ())))
  Tle (skip (keep (keep ())))
  Tle (skip (skip (skip ())))
  Tle (keep (skip (skip ())))
  Tle (skip (keep (skip ())))
  Tle (skip (skip (keep ())))

  Tlme : (σ : Thᵉ ₑ3 ₑ3) → TlmTy (LL.ισ σ e01) (LL.ισ σ e12) (Hv _) (Hv _) (Hv _) (mv _) (mv _) (mv _)
                                 (LL.Sσ σ e01) (LL.Smσ σ e01) (LL.Sσ σ e12) (LL.Smσ σ e12) (S₁₃σ σ) (Sm₁₃σ σ) (Tle σ)
  Tlme (keep (keep (keep done))) = Tlm
  Tlme (keep (keep (skip ())))
  Tlme (keep (skip (keep ())))
  Tlme (skip (keep (keep ())))
  Tlme (skip (skip (skip ())))
  Tlme (keep (skip (skip ())))
  Tlme (skip (keep (skip ())))
  Tlme (skip (skip (keep ())))

  module L2 = LL.Lt1.Lt2 Tle Tlme (λ _ _ _ _ _ _ → ⊤)

  -- The d = 2 model.
  open ChainNerve ₑ2 X ch cmp using (O)

  O₃ : DTw ₑ3 (ε ₑ3 {ₑ2})
  O₃ = O ₑ3

  H₃w : DTw ₑ3 (ℍ ₑ3)
  H₃w = L2.H ₑ3

  module M = IntM {ₑ3} {ₑ2} O₃ H₃w

  -- NatTri's binary instances (HomT's) and object triangles.
  module HT = HomT ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm
