{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- Composition of arrows at triangles, from the composition of the ternary
-- relation.
--
-- The two spell the boundary of a composite differently; Step04 supplies the
-- three edge paths between the spellings.
--
-- Over Composition.Section.LtC's data (X, g, gc, Hv, mv, S, Sm, cmp, Tl,
-- Tlm, Hi), at O₃ = Nerve.O … 3, H₃ = the letter tower at 3, and LtC's
-- level-1 inputs mv3, cmp3 (NatI's compN at each edge's package):
--
--   lcomp2 : C2.LComp2 O₃ H₃ mv3 cmp3
--   lcomp2 σ Ca Cb Cc La Lb Lc R₂₃ R₁₂ u w
--     = HT.compT σ … u w, moved along three edge paths (triCoe).
--
-- The triangle label L2 is HomT's homT at σ's package, with the
-- boundary's edge letters read by coeE (01, 12) and coeC ∘ coeE (02).
-- HomT's compT gives homT at the vertexwise composite of the inputs'
-- vertex letters (on the nose the vertices of bcomp2) and at NatI's
-- compN of the moved packages applied to the inputs' readings.  bcomp2's
-- edge letters are cmp3 (compN of the edge's own package) coerced along
-- C2.DB, then read by coeE / coeC.  The three edge paths are
-- Composition.Step04's natE (01, 12) and natC ∘ natE (02); each takes the DB
-- coercion as a path in the total space of the edge relation (tcv), so
-- that every argument but the edge data is assigned from the two sides
-- by unification at variable boundaries.
------------------------------------------------------------------------

module Cayley.Comparison.Model.Letters.Composition.Step05 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; _≡ᶠ_ ; trᶠ ; apᶠ ; Thᵉ ; _⊙ᵉ_ ; ⊙ᵉ-assoc)
open import Cayley.Comparison.Model.OuterTransport using (symᵉ ; trᵉ)
open import Cayley.Comparison.Model.Uniqueness.Statement using (ν₀)
open import Cayley.Comparison.Model.Nerve.Base using (module Nerve ; ν₁' ; module Mv)
open import Cayley.Comparison.Model.Nerve.Coercions using (module Pkg)
open import Cayley.Comparison.Model.Letters.Base using (ₑ1 ; ₑ2 ; e01 ; e12 ; e02 ; module Lt)
open import Cayley.Comparison.Model.Letters.Composition.Section using (module LtC)
open import Cayley.Comparison.Model.Letters.Composition.Step02 using (module C2)
open import Cayley.Comparison.Model.Letters.Composition.Step04 using (triCoe ; tcv ; module NatP)

module C3 {d : ℕᵉ} (X : Thᵉ ₑ1 (suc d) → Set)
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

  lcomp2 : C2.LComp2 (Nerve.O X g gc cmp (suc (suc (suc zero)))) (Lt.Lt1.Lt2.H X g gc Hv mv S Sm cmp Tl Tlm Hi (suc (suc (suc zero)))) (LtC.mv3 X g gc Hv mv S Sm cmp Tl Tlm Hi) (LtC.cmp3 X g gc Hv mv S Sm cmp Tl Tlm Hi)
  lcomp2 σ Ca Cb Cc La Lb Lc R₂₃ R₁₂ u w =
    triCoe (Lt.Lt1.Lt2.HT.homT X g gc Hv mv S Sm cmp Tl Tlm Hi σ
              (Lt.P01 X g gc Hv mv S Sm cmp σ (fst Ca) (snd Ca)) (Lt.P12 X g gc Hv mv S Sm cmp σ (fst Ca) (snd Ca)) (Lt.Lt1.P02 X g gc Hv mv S Sm cmp σ (fst Ca) (snd Ca)) (snd La)
              (Lt.P01 X g gc Hv mv S Sm cmp σ (fst Cc) (snd Cc)) (Lt.P12 X g gc Hv mv S Sm cmp σ (fst Cc) (snd Cc)) (Lt.Lt1.P02 X g gc Hv mv S Sm cmp σ (fst Cc) (snd Cc)) (snd Lc))
           (NatP.natE X Hv mv (Lt.a₀ X g gc Hv mv S Sm cmp σ e01) (Lt.a₁ X g gc Hv mv S Sm cmp σ e01) (g (σ ⊙ᵉ e01) ν₁') (S (σ ⊙ᵉ e01)) (Sm (σ ⊙ᵉ e01))
                      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (tcv (λ b → fst (snd b)) (λ b → fst (snd (snd b))) _ _))
           (NatP.natE X Hv mv (Lt.a₀ X g gc Hv mv S Sm cmp σ e12) (Lt.a₁ X g gc Hv mv S Sm cmp σ e12) (g (σ ⊙ᵉ e12) ν₁') (S (σ ⊙ᵉ e12)) (Sm (σ ⊙ᵉ e12))
                      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (tcv (λ b → fst (snd b)) (λ b → fst (snd (snd b))) _ _))
           (trᶠ (NatP.natC X Hv mv (cmp σ) _ _ _ _ _ _ _)
                (apᶠ (Pkg.coeC X Hv mv (cmp σ) _ _ _ _)
                     (NatP.natE X Hv mv (Lt.a₀ X g gc Hv mv S Sm cmp σ e02) (Lt.a₁ X g gc Hv mv S Sm cmp σ e02) (g (σ ⊙ᵉ e02) ν₁') (S (σ ⊙ᵉ e02)) (Sm (σ ⊙ᵉ e02))
                                _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (tcv (λ b → fst (snd b)) (λ b → fst (snd (snd b))) _ _))))
           (Lt.Lt1.Lt2.HT.compT X g gc Hv mv S Sm cmp Tl Tlm Hi σ
              (Lt.P01 X g gc Hv mv S Sm cmp σ (fst Ca) (snd Ca)) (Lt.P12 X g gc Hv mv S Sm cmp σ (fst Ca) (snd Ca)) (Lt.Lt1.P02 X g gc Hv mv S Sm cmp σ (fst Ca) (snd Ca)) (snd La)
              (Lt.P01 X g gc Hv mv S Sm cmp σ (fst Cb) (snd Cb)) (Lt.P12 X g gc Hv mv S Sm cmp σ (fst Cb) (snd Cb)) (Lt.Lt1.P02 X g gc Hv mv S Sm cmp σ (fst Cb) (snd Cb)) (snd Lb)
              (Lt.P01 X g gc Hv mv S Sm cmp σ (fst Cc) (snd Cc)) (Lt.P12 X g gc Hv mv S Sm cmp σ (fst Cc) (snd Cc)) (Lt.Lt1.P02 X g gc Hv mv S Sm cmp σ (fst Cc) (snd Cc)) (snd Lc)
              u w)
