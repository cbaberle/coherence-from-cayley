{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- Composition of arrows at vertices and edges, for the arrow type of
-- Letters.Base: that of the graphs, and that of the naturality relation.
--
-- Over the letter tower's data (X, g, gc, Hv, mv, S, Sm, cmp, Tl, Tlm,
-- Hi), with O the object nerve and H the letter tower:
--
--   mv2, mv3    mv at the vertices, for the towers of level 2 and level 3;
--   cmp2, cmp3  NatI's compN at the edges, as the input LComp1 of
--               Composition.Step01 at these towers: the boundary of a
--               composite is the vertexwise composite, on the nose.
--
-- Every outside name is the original applied to its full telescope
-- (Nerve.O X g gc cmp, Lt.Lt1.Lt2.H X g gc …), never a module-application
-- copy.
------------------------------------------------------------------------

module Cayley.Comparison.Model.Letters.Composition.Section where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; _≡ᶠ_ ; Thᵉ ; _⊙ᵉ_)
open import Cayley.Comparison.Model.OuterTransport using (symᵉ ; trᵉ)
open import Cayley.Comparison.DependentSide.Tower using (⊙ᵉ-assoc)
open import Cayley.Comparison.Model.OuterSigma using (fstᵉ ; sndᵉ)
open import Cayley.Comparison.Model.Contexts
open import Cayley.Comparison.Model.Terms using (ε ; ext)
open import Cayley.Comparison.Model.Uniqueness.Statement using (ν₀)
open import Cayley.Comparison.Model.Nerve.Base using (module Nerve ; ν₁' ; module Mv)
open import Cayley.Comparison.Naturality.Relation using (module NatI)
open import Cayley.Comparison.Model.Nerve.Coercions using (module Pkg)
open import Cayley.Comparison.Model.Letters.Base using (ₑ1 ; ₑ2 ; module Lt)
open import Cayley.Comparison.Model.Letters.Composition.Step01 using (module C1)

module LtC {d : ℕᵉ} (X : Thᵉ ₑ1 (suc d) → Set)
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

  ----------------------------------------------------------------------
  -- Level 1 at K = 2: the vertex composition and NatI's compN.

  mv2 : (v : Thᵉ (suc zero) (suc d)) (la lb lc : LvlR.CL (sndᵉ (ext (suc zero) (ε (suc zero)) (fstᵉ (Nerve.O X g gc cmp (suc (suc zero)))))) v tt)
      → sndᵉ (fstᵉ (Lt.Lt1.Lt2.H X g gc Hv mv S Sm cmp Tl Tlm Hi (suc (suc zero)))) v tt (lb , lc) tt → sndᵉ (fstᵉ (Lt.Lt1.Lt2.H X g gc Hv mv S Sm cmp Tl Tlm Hi (suc (suc zero)))) v tt (la , lb) tt
      → sndᵉ (fstᵉ (Lt.Lt1.Lt2.H X g gc Hv mv S Sm cmp Tl Tlm Hi (suc (suc zero)))) v tt (la , lc) tt
  mv2 v la lb lc u w = mv v (snd la) (snd lb) (snd lc) u w

  cmp2 : C1.LComp1 (Nerve.O X g gc cmp (suc (suc zero))) (Lt.Lt1.Lt2.H X g gc Hv mv S Sm cmp Tl Tlm Hi (suc (suc zero))) mv2
  cmp2 σ Ca Cb Cc La Lb Lc R₂₃ R₁₂ u w =
    NatI.compN (g σ ν₁') (Hv (σ ⊙ᵉ ν₀ ₑ1)) (Hv (σ ⊙ᵉ ν₁')) (mv _) (mv _) (S σ) (Sm σ) (snd La) (snd Lb) (snd Lc) u w

  -- The same at K = 3, for the lower part of the level-3 section.
  mv3 : (v : Thᵉ (suc zero) (suc d)) (la lb lc : LvlR.CL (sndᵉ (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ (Nerve.O X g gc cmp (suc (suc (suc zero)))))))) v tt)
      → sndᵉ (fstᵉ (fstᵉ (Lt.Lt1.Lt2.H X g gc Hv mv S Sm cmp Tl Tlm Hi (suc (suc (suc zero)))))) v tt (lb , lc) tt → sndᵉ (fstᵉ (fstᵉ (Lt.Lt1.Lt2.H X g gc Hv mv S Sm cmp Tl Tlm Hi (suc (suc (suc zero)))))) v tt (la , lb) tt
      → sndᵉ (fstᵉ (fstᵉ (Lt.Lt1.Lt2.H X g gc Hv mv S Sm cmp Tl Tlm Hi (suc (suc (suc zero)))))) v tt (la , lc) tt
  mv3 v la lb lc u w = mv v (snd la) (snd lb) (snd lc) u w

  cmp3 : C1.LComp1 (fstᵉ (Nerve.O X g gc cmp (suc (suc (suc zero))))) (fstᵉ (Lt.Lt1.Lt2.H X g gc Hv mv S Sm cmp Tl Tlm Hi (suc (suc (suc zero))))) mv3
  cmp3 σ Ca Cb Cc La Lb Lc R₂₃ R₁₂ u w =
    NatI.compN (g σ ν₁') (Hv (σ ⊙ᵉ ν₀ ₑ1)) (Hv (σ ⊙ᵉ ν₁')) (mv _) (mv _) (S σ) (Sm σ) (snd La) (snd Lb) (snd Lc) u w
