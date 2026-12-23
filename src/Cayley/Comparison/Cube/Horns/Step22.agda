{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- At any chain model, the path from the canonical extended horn to the given
-- one projects to the path of the level below.
--
-- This is the first-projection step of the middle piece κC of κ, over any
-- two wedges one level apart, for chains 1 and 2 alike.
--
-- For a wedge w₁ over a base b₁ at level suc i, a wedge w₀ over b₀ at
-- level i, and a base step q : b₀ ≡ fst b₁:
--
--   fT, hcan, hgiv, κC   the third face, the two extended horns, and the
--               path between them (Step11.Ext.third⁺);
--   wsG         the wedges' step over q reversed (contractible wedges);
--   qcG, qgG    the horns' projections (Horns.Step21.chy⁺, then the third
--               face's step; Horns.Step18's chw⁺, then wsG: the form
--               Horns.Step18.Gen⁺.ξstep and Chain1.Step11.step take);
--   sCG         the step of κC: Step21.Two.Lv⁺'s square at wsG.
--
-- At the cube's own chains the same square is very slow to check.
------------------------------------------------------------------------

module Cayley.Comparison.Cube.Horns.Step22 where

open import Cayley.Foundations.Prelude
open import Cayley.Correctness.Translation.Words using () renaming (ℕᵉ to ℕʷ ; suc to sucʷ)
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; suc ; Thᵉ ; keep ; _⊙ᵉ_)
open import Cayley.Comparison.Model.Contexts using (DTw ; CS)
open import Cayley.Comparison.Model.SectionMaps using (prod)
import Cayley.Comparison.Model.Terms as Sig
open import Cayley.Comparison.Model.Interpretation.Base using (module IntM)
open import Cayley.Comparison.Model.Uniqueness.Statement using (UCat)
open import Cayley.Comparison.Model.Letters.Base using (ₑ3)
open import Cayley.Comparison.Cube.Setup.TriangleEdges using (e01 ; e02)
open import Cayley.Comparison.Cube.ContextWedges.Step12 using (σ-id)
import Cayley.Comparison.Cube.ContextWedges.Step30 as W0
import Cayley.Comparison.Cube.ContextWedges.Step33 as W1
import Cayley.Comparison.Cube.ContextWedges.Step34 as W2
import Cayley.Comparison.Cube.Horns.Step11 as GL0
import Cayley.Comparison.Cube.Horns.Step18 as M5
import Cayley.Comparison.Cube.Horns.Step21 as GN1

-- the tower square, regrouped at the face's step
sq-re : {Y : Set} {a b c d : Y} {l : a ≡ d} (x : a ≡ b) (y : b ≡ c) (z : c ≡ d) → l ≡ x ∙ y ∙ z → l ≡ (x ∙ y) ∙ z
sq-re refl y z s = s

module Ch (k : ℕᵉ)
          (O : DTw (suc k) (Sig.ε (suc k) {ₑ3}))
          (Hm : DTw (suc k) (prod (suc k) (Sig.ext (suc k) (Sig.ε (suc k)) O) (Sig.ext (suc k) (Sig.ε (suc k)) O)))
          (comp : IntM.CompTy O Hm) (compC : IntM.CompCTy O Hm comp)
          (compN : IntM.CompNTy O Hm comp) (JNᴹ : IntM.JNTy O Hm) where

  open W2.Ch k O Hm comp compC compN JNᴹ using (Γ ; A)

  module U (σ : Thᵉ ₑ3 ₑ3)
           (uZ : (i : ℕʷ) (z : CS (suc k) (Γ i) (keep σ)) → UCat (suc k) (Γ i) (A i) (keep σ) z)
           (u012 : (i : ℕʷ) (z : CS (suc k) (Γ i) (keep σ ⊙ᵉ keep e01)) → UCat (suc k) (Γ i) (A i) (keep σ ⊙ᵉ keep e01) z)
           (u013 : (i : ℕʷ) (z : CS (suc k) (Γ i) (keep σ ⊙ᵉ keep e02)) → UCat (suc k) (Γ i) (A i) (keep σ ⊙ᵉ keep e02) z)
           (u01 : (i : ℕʷ) (z : CS (suc k) (Γ i) ((keep σ ⊙ᵉ keep e01) ⊙ᵉ e01))
                → UCat (suc k) (Γ i) (A i) ((keep σ ⊙ᵉ keep e01) ⊙ᵉ e01) z) where

    module V = W2.Ch.U k O Hm comp compC compN JNᴹ σ uZ u012 u013 u01

    -- two levels, for the extended horns
    module L⁺ (i : ℕʷ) =
      GN1.Two.Lv⁺ k (Γ i) (A i) σ (σ-id σ) (V.uc3 i) (uZ i) (V.uc012 i) (V.uc013 i) (V.uc01 i)
                  (V.uc012 (sucʷ i)) (V.uc013 (sucʷ i)) (V.uc01 (sucʷ i))

    fT : (i : ℕʷ) (b : W0.At.Fb k (Γ i) σ) → W0.At.Wd' k (Γ i) σ (σ-id σ) b → W0.At.Fy k (Γ i) σ
    fT i b w = fst (GL0.At.Ext.third⁺ k (Γ i) σ (σ-id σ) (V.uc3 i) (V.Wc i) b w)

    hcan hgiv : (i : ℕʷ) (b : W0.At.Fb k (Γ i) σ) → W0.At.Wd' k (Γ i) σ (σ-id σ) b → GL0.At.H⁺ k (Γ i) σ (σ-id σ)
    hcan i b w = GL0.At.hy⁺ k (Γ i) σ (σ-id σ) (fT i b w)
    hgiv i b w = GL0.At.hw⁺ k (Γ i) σ (σ-id σ) b w

    κC : (i : ℕʷ) (b : W0.At.Fb k (Γ i) σ) (w : W0.At.Wd' k (Γ i) σ (σ-id σ) b) → hcan i b w ≡ hgiv i b w
    κC i b w = snd (GL0.At.Ext.third⁺ k (Γ i) σ (σ-id σ) (V.uc3 i) (V.Wc i) b w)

    pH : (i : ℕʷ) → GL0.At.H⁺ k (Γ (sucʷ i)) σ (σ-id σ) → GL0.At.H⁺ k (Γ i) σ (σ-id σ)
    pH i = GL0.Two.pH⁺ k (Γ i) (A i) σ (σ-id σ)

    -- the third face reads the base alone
    fB : (i : ℕʷ) → W0.At.Fb k (Γ i) σ → W0.At.Fy k (Γ i) σ
    fB i b = W0.At.ry k (Γ i) σ (inv (W0.At.ZEf k (Γ i) σ , V.uc3 i) b)

    module Step (i : ℕʷ) (b₁ : W0.At.Fb k (Γ (sucʷ i)) σ) (w₁ : W0.At.Wd' k (Γ (sucʷ i)) σ (σ-id σ) b₁)
                {b₀ : W0.At.Fb k (Γ i) σ} (w₀ : W0.At.Wd' k (Γ i) σ (σ-id σ) b₀) (q : b₀ ≡ fst b₁) where

      wsF : tr (W0.At.Wd' k (Γ i) σ (σ-id σ)) (sym q) (W1.Two.pW k (Γ i) (A i) σ (σ-id σ) b₁ w₁) ≡ w₀
      wsF = isContr→isProp (V.Wc i b₀) _ _

      wsG : _≡_ {A = Σ (W0.At.Fb k (Γ i) σ) (W0.At.Wd' k (Γ i) σ (σ-id σ))} (fst b₁ , W1.Two.pW k (Γ i) (A i) σ (σ-id σ) b₁ w₁) (b₀ , w₀)
      wsG = Σ-path (sym q) wsF

      qcG : pH i (hcan (sucʷ i) b₁ w₁) ≡ hcan i b₀ w₀
      qcG = GN1.Two.chy⁺ k (Γ i) (A i) σ (σ-id σ) (fT (sucʷ i) b₁ w₁) ∙ ap (GL0.At.hy⁺ k (Γ i) σ (σ-id σ)) (ap (λ u → fB i (fst u)) wsG)

      qgG : pH i (hgiv (sucʷ i) b₁ w₁) ≡ hgiv i b₀ w₀
      qgG = M5.Gen⁺.chw⁺ k (Γ i) (A i) σ (σ-id σ) b₁ w₁ ∙ ap (M5.Gen⁺.hwΣ⁺ k (Γ i) (A i) σ (σ-id σ)) wsG

      sCG : ap (pH i) (κC (sucʷ i) b₁ w₁) ∙ qgG ≡ qcG ∙ κC i b₀ w₀
      sCG = sq-re (GN1.Two.chy⁺ k (Γ i) (A i) σ (σ-id σ) (fT (sucʷ i) b₁ w₁)) (ap (GL0.At.hy⁺ k (Γ i) σ (σ-id σ)) (ap (λ u → fB i (fst u)) wsG))
                  (κC i b₀ w₀) (L⁺.square i b₁ w₁ wsG)
