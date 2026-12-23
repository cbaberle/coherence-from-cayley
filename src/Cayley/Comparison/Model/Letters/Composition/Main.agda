{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- Composition of arrows in the simplicial model, at vertices, edges, and
-- triangles.
--
-- The label at a triangle needs the transfer of Step03, an equality between
-- the boundary of a composite and the composite of the boundaries.  It is
-- opaque here.
--
-- Over Composition.Section.LtC's data:
--
--   tr2ᵒ      Composition.Step03's transfer C2T.tr2 at (O₃, H₃, mv3, cmp3),
--             behind opaque: a proof used only through its type, and
--             unfolding it turns every comparison of two spellings of the
--             label into a comparison of the transfer's chains, which
--             exhausts the memory;
--   mc₂       the section at level 3: Composition.Step02's L2.mc₂ at
--             Composition.Step05's lcomp2 and tr2ᵒ.
------------------------------------------------------------------------

module Cayley.Comparison.Model.Letters.Composition.Main where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; _≡ᶠ_ ; Thᵉ ; _⊙ᵉ_ ; ⊙ᵉ-assoc)
open import Cayley.Comparison.Model.OuterTransport using (symᵉ ; trᵉ)
open import Cayley.Comparison.Model.Terms using (DSec)
open import Cayley.Comparison.Model.Uniqueness.Statement using (ν₀)
open import Cayley.Comparison.Model.Nerve.Base using (module Nerve ; ν₁' ; module Mv)
open import Cayley.Comparison.Model.Nerve.Coercions using (module Pkg)
open import Cayley.Comparison.Model.Letters.Base using (ₑ1 ; ₑ2 ; module Lt)
open import Cayley.Comparison.Model.Interpretation.Composition using (module CompM)
open import Cayley.Comparison.Model.Letters.Composition.Section using (module LtC)
open import Cayley.Comparison.Model.Letters.Composition.Step02 using (module C2)
open import Cayley.Comparison.Model.Letters.Composition.Step03 using (module C2T)
open import Cayley.Comparison.Model.Letters.Composition.Step05 using (module C3)

module C3S {d : ℕᵉ} (X : Thᵉ ₑ1 (suc d) → Set)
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
           (Tl : Lt.Lt1.TlTy X g gc Hv mv S Sm cmp)
           (Tlm : Lt.Lt1.TlmTyσ X g gc Hv mv S Sm cmp Tl)
           (Hi : Lt.HiTy X g gc Hv mv S Sm cmp) where

  opaque
    tr2ᵒ : C2.Tr2Ty (Nerve.O X g gc cmp (suc (suc (suc zero)))) (Lt.Lt1.Lt2.H X g gc Hv mv S Sm cmp Tl Tlm Hi (suc (suc (suc zero)))) (LtC.mv3 X g gc Hv mv S Sm cmp Tl Tlm Hi) (LtC.cmp3 X g gc Hv mv S Sm cmp Tl Tlm Hi)
    tr2ᵒ = C2T.tr2 (Nerve.O X g gc cmp (suc (suc (suc zero)))) (Lt.Lt1.Lt2.H X g gc Hv mv S Sm cmp Tl Tlm Hi (suc (suc (suc zero)))) (LtC.mv3 X g gc Hv mv S Sm cmp Tl Tlm Hi) (LtC.cmp3 X g gc Hv mv S Sm cmp Tl Tlm Hi)

  mc₂ : DSec (suc (suc (suc zero))) (CompM.G (Nerve.O X g gc cmp (suc (suc (suc zero)))) (Lt.Lt1.Lt2.H X g gc Hv mv S Sm cmp Tl Tlm Hi (suc (suc (suc zero))))) (CompM.Hac (Nerve.O X g gc cmp (suc (suc (suc zero)))) (Lt.Lt1.Lt2.H X g gc Hv mv S Sm cmp Tl Tlm Hi (suc (suc (suc zero)))))
  mc₂ = C2.L2.mc₂ (Nerve.O X g gc cmp (suc (suc (suc zero)))) (Lt.Lt1.Lt2.H X g gc Hv mv S Sm cmp Tl Tlm Hi (suc (suc (suc zero)))) (LtC.mv3 X g gc Hv mv S Sm cmp Tl Tlm Hi) (LtC.cmp3 X g gc Hv mv S Sm cmp Tl Tlm Hi) (C3.lcomp2 X g gc Hv mv S Sm cmp Tl Tlm Hi) tr2ᵒ
