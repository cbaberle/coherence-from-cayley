{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- The composition of boundaries at a 3-face, for the arrow type over a chain
-- and its compositions at vertices, edges, and triangles.
--
-- Over Strict.HigherLevels's data (Hi3's telescope, any d), B₀ ρ is
-- Letters.Transfer.Step04's bcomp3 at the level-3 letter tower (Lt2.H at
-- jext F₀, which is HN 0 on the nose), with Composition.Section's vertex and
-- edge compositions mv3, cmp3 and Composition.Step05's triangle composition
-- lcomp2: vertices mv, edges cmp3 coerced along DB₁, triangles lcomp2
-- coerced along DB₂.  At d = 3, b₀ := B₀ idF is Letters.Transfer.Step03's
-- input b.
------------------------------------------------------------------------

module Cayley.Comparison.Model.Letters.Transfer.Step05 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; _≡ᶠ_ ; Thᵉ ; _⊙ᵉ_ ; ⊙ᵉ-assoc)
open import Cayley.Comparison.Model.OuterTransport using (symᵉ ; trᵉ)
open import Cayley.Comparison.Model.Uniqueness.Statement using (ν₀)
open import Cayley.Comparison.Model.Nerve.Base using (ν₁' ; module Nerve ; module Mv)
open import Cayley.Comparison.Model.Nerve.Coercions using (module Pkg)
open import Cayley.Comparison.Model.Letters.Base
open import Cayley.Comparison.Model.Letters.Strict.HigherLevels
open import Cayley.Comparison.Model.Letters.Composition.Section using (module LtC)
open import Cayley.Comparison.Model.Letters.Composition.Step05 using (module C3)
open import Cayley.Comparison.Model.Letters.Transfer.Step01 using (module Hi3)
open import Cayley.Comparison.Model.Letters.Transfer.Step04 using (module C3B)

module B0 {d : ℕᵉ} (X : Thᵉ ₑ1 (suc d) → Set)
          (g : {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (v : Thᵉ ₑ1 (suc m)) → X (σ ⊙ᵉ ν₀ m) → X (σ ⊙ᵉ v))
          (gc : {m l : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (τ : Thᵉ (suc l) (suc m)) (v : Thᵉ ₑ1 (suc l))
                (x : X (σ ⊙ᵉ ν₀ m))
              → trᵉ X (symᵉ (⊙ᵉ-assoc σ τ v)) (g σ (τ ⊙ᵉ v) x)
                ≡ᶠ g (σ ⊙ᵉ τ) v (trᵉ X (symᵉ (⊙ᵉ-assoc σ τ (ν₀ l))) (g σ (τ ⊙ᵉ ν₀ l) x)))
          (Hv : (v : Thᵉ ₑ1 (suc d)) → X v → X v → Set)
          (mv : (v : Thᵉ ₑ1 (suc d)) (a b c : X v) → Hv v b c → Hv v a b → Hv v a c)
          (S : (σ : Thᵉ ₑ2 (suc d)) → Pkg.Rel X Hv mv (σ ⊙ᵉ ν₀ ₑ1) (σ ⊙ᵉ ν₁') (g σ ν₁'))
          (Sm : (σ : Thᵉ ₑ2 (suc d)) → Pkg.Clo X Hv mv (σ ⊙ᵉ ν₀ ₑ1) (σ ⊙ᵉ ν₁') (g σ ν₁') (S σ))
          (cmp : Mv.CmpTy X g)
          (Tl : Lt.Lt1.TlTy X g gc Hv mv S Sm cmp) (Tlm : Lt.Lt1.TlmTyσ X g gc Hv mv S Sm cmp Tl)
          (G : {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (v : Thᵉ ₑ1 (suc m)) {a b : X (σ ⊙ᵉ ν₀ m)}
             → Hv (σ ⊙ᵉ ν₀ m) a b → Hv (σ ⊙ᵉ v) (g σ v a) (g σ v b))
          (gc' : GcTy X Hv g G)
          (ψ₃ : N.Ψ3Ty X g gc Hv mv S Sm cmp Tl Tlm G gc') (nat₃ : N.Nat3Ty X g gc Hv mv S Sm cmp Tl Tlm G gc' ψ₃) where

  open Nerve X g gc cmp
  open Lt X g gc Hv mv S Sm cmp
  open N X g gc Hv mv S Sm cmp Tl Tlm G gc'
  open Up ψ₃ nat₃

  B₀ : Hi3.B3Ty X g gc Hv mv S Sm cmp Tl Tlm G gc' ψ₃ nat₃
  B₀ ρ qa qb qc r₂ r₁ =
    C3B.bcomp3 (Nerve.O X g gc cmp (suc (suc (suc zero)))) (Lt.Lt1.Lt2.H X g gc Hv mv S Sm cmp Tl Tlm (jext F₀) (suc (suc (suc zero))))
               (LtC.mv3 X g gc Hv mv S Sm cmp Tl Tlm (jext F₀)) (LtC.cmp3 X g gc Hv mv S Sm cmp Tl Tlm (jext F₀))
               (C3.lcomp2 X g gc Hv mv S Sm cmp Tl Tlm (jext F₀))
               ρ (tt , qa) (tt , qb) (tt , qc) r₂ r₁
