{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- On cones of vertices and edges, the comparison commutes with restriction
-- to a triangle.
--
-- This is (ZC) of Joint.Step05: DependentSide.Tower's restriction, along a
-- face θ of dimension 2, of S₁'s comparison of a cone c over [n] is the
-- comparison of S₁'s own restriction restr c.
--
--   compat₂   res θ (eS₂ c) ≡ eS₂ (restr c)      (Assembly.Degrees01.compat
--             one dimension up), as a Σ-path: the vertex labellings by
--             Joint.Step06.AtC.P₁v, the edges by ΠTh-ext over the edges τ of
--             [2], each through the edge chain
--               tr-natF, ix-tab, coe-tr, coneE-ix, face₁-β, tr-comb,
--               Φ-nat (with Joint.Step07.Sq.sq τ), Dc-tr, face₁-β, coneE-ix;
--   zc-pf     (ZC), as ap e⁻¹ compat₂ ∙ η.
--
-- The chain meets eSk 2's unfolding, which spells the tower's lower
-- steps as projections of T₂, with lemmas spelled with T₁, P₁ and S₁;
-- --lossy-unification compares such applications argumentwise.
------------------------------------------------------------------------

module Cayley.Comparison.Assembly.Joint.Step10 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Thinnings using (_⊙_ ; ⊙-assoc)
open import Cayley.Comparison.DependentSide.Tower
open import Cayley.Comparison.DependentSide.ThinningProducts using (⌜_⌝ ; ⌜⊙⌝)
import Cayley.Correctness.Translation.Words as W
open import Cayley.Comparison.Assembly.Interface using (_≤ᵉ_ ; ≤r ; ≤p ; CSᵀ ; e< ; eSk ; ΠTh-ext ; ≡ᶠ→≡)
open import Cayley.Comparison.Assembly.Degrees01 using (T₂ ; Data₁)
open import Cayley.Comparison.Assembly.TowerHypotheses using (dim)
open import Cayley.Comparison.Assembly.Joint.Step03 using (module D1 ; compatG)
open import Cayley.Comparison.Assembly.Joint.Step05 using (restr ; ZC)
open import Cayley.Comparison.Assembly.Joint.Step06 using (tr-natF ; coe-tr ; tr-comb ; module AtC)
open import Cayley.Comparison.Assembly.Joint.Step07 using (module Sq)

module AtZ (L : Data₁) (n : ℕᵉ) (h' : dim W.zero ≤ᵉ n) (θ : Thᵉ (suc (dim W.zero)) (suc n))
           (c : CSᵀ (dim W.zero) T₂ L n h') where

  compat₂ : res (dim W.zero) (fst (e< (dim W.zero) T₂) L) θ (fst (eSk (dim W.zero) T₂ L n h') c)
          ≡ fst (eSk (dim W.zero) T₂ L (dim W.zero) ≤r) (restr L n h' θ c)
  compat₂ = Σ-path (AtC.P₁v L n h' θ c) (ΠTh-ext (suc (suc zero)) (suc (suc (suc zero))) _ _ (λ τ →
      tr-natF (λ ℓ → ΠTh (suc (suc zero)) (suc (suc (suc zero))) (λ θ₁ → Qd (res (suc zero) Dd θ₁ ℓ)))
              (λ ℓ → Qd (res (suc zero) Dd τ ℓ))
              (λ ℓ z → ix {suc (suc zero)} {suc (suc (suc zero))} {λ θ₁ → Qd (res (suc zero) Dd θ₁ ℓ)} z τ)
              (AtC.P₁v L n h' θ c) (snd (res (dim W.zero) (fst (e< (dim W.zero) T₂) L) θ (fst (eSk (dim W.zero) T₂ L n h') c)))
    ∙ ap (tr (λ ℓ → Qd (res (suc zero) Dd τ ℓ)) (AtC.P₁v L n h' θ c))
         (≡ᶠ→≡ (ix-tab {suc (suc zero)} {suc (suc (suc zero))} {λ τ' → Qd (res (suc zero) Dd τ' (res (suc zero) Dd θ ℓn))}
                       (λ τ' → coeᶠ (apᶠ Qd (res-⊙ (suc zero) Dd τ' θ ℓn)) (ixn (θ ⊙ᵉ τ'))) τ))
    ∙ ap (tr (λ ℓ → Qd (res (suc zero) Dd τ ℓ)) (AtC.P₁v L n h' θ c)) (coe-tr Qd (res-⊙ (suc zero) Dd τ θ ℓn) (ixn (θ ⊙ᵉ τ)))
    ∙ ap (λ z → tr (λ ℓ → Qd (res (suc zero) Dd τ ℓ)) (AtC.P₁v L n h' θ c) (tr Qd (≡ᶠ→≡ (res-⊙ (suc zero) Dd τ θ ℓn)) z))
         (AtC.ixE₁ L n h' θ c n h' (fst c) (snd c) (θ ⊙ᵉ τ)
          ∙ happly (D1.face₁-β L n h' (θ ⊙ᵉ τ) (fst c)) (snd c ⌜ θ ⊙ᵉ τ ⌝))
    ∙ tr-comb Qd (res (suc zero) Dd τ) (≡ᶠ→≡ (res-⊙ (suc zero) Dd τ θ ℓn)) (AtC.P₁v L n h' θ c) _
    ∙ D1.Φ-nat L (Sq.κ (fst L) n (≤p h') θ (fst c) τ)
                 (≡ᶠ→≡ (res-⊙ (suc zero) Dd τ θ ℓn) ∙ ap (res (suc zero) Dd τ) (AtC.P₁v L n h' θ c))
                 (compatG (fst L) n (≤p h') (suc zero) ≤r (θ ⊙ᵉ τ) (fst c))
                 (compatG (fst L) (suc (suc zero)) (≤p ≤r) (suc zero) ≤r τ (λ σ → fst c (⌜ θ ⌝ ⊙ σ)))
                 (Sq.sq (fst L) n (≤p h') θ (fst c) τ) (snd c ⌜ θ ⊙ᵉ τ ⌝)
    ∙ ap (fst (D1.Φ L _ _ (compatG (fst L) (suc (suc zero)) (≤p ≤r) (suc zero) ≤r τ (λ σ → fst c (⌜ θ ⌝ ⊙ σ)))))
         (AtC.Dc-tr L n h' θ c (⌜⊙⌝ θ τ) (λ σ → ap (fst c) (⊙-assoc ⌜ θ ⌝ ⌜ τ ⌝ σ)))
    ∙ sym (happly (D1.face₁-β L (dim W.zero) (≤r {dim W.zero}) τ (fst (restr L n h' θ c))) (snd (restr L n h' θ c) ⌜ τ ⌝))
    ∙ sym (AtC.ixE₁ L n h' θ c (dim W.zero) (≤r {dim W.zero}) (fst (restr L n h' θ c)) (snd (restr L n h' θ c)) τ)))
    where
      Dd : Dep< (suc zero)
      Dd = fst (fst (e< (dim W.zero) T₂) L)

      Qd : Sk (suc zero) Dd (suc zero) → Set
      Qd = snd (fst (e< (dim W.zero) T₂) L)

      ℓn : Sk (suc zero) Dd n
      ℓn = fst (fst (eSk (dim W.zero) T₂ L n h') c)

      ixn : (ψ : Thᵉ (suc (suc zero)) (suc n)) → Qd (res (suc zero) Dd ψ ℓn)
      ixn ψ = ix {suc (suc zero)} {suc n} {λ t → Qd (res (suc zero) Dd t ℓn)} (snd (fst (eSk (dim W.zero) T₂ L n h') c)) ψ

-- (ZC).
zc-pf : ZC
zc-pf L n h' θ c =
    ap (inv (eSk (dim W.zero) T₂ L (dim W.zero) ≤r)) (AtZ.compat₂ L n h' θ c)
  ∙ inv-η (eSk (dim W.zero) T₂ L (dim W.zero) ≤r) (restr L n h' θ c)
