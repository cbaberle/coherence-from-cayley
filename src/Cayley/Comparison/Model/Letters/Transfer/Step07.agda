{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- An equality of two boundaries at a 3-face, assembled from equalities at
-- its four vertices, six edges, and four triangles.
--
-- A level-3 boundary at a 3-face is a vertex part (four vertex labels),
-- six edge labels over it and four triangle labels over that, each part
-- a tab over the faces of the 3-simplex.  So a path of two such
-- boundaries is
--
--   ΣTabG     a path of the lower parts, then a path of the labels at
--             every face over it (generic in the dimensions);
--   cases14,  per-face paths given one by one at the four vertices and the
--   cases24   six edges of the 3-simplex (the remaining thinnings are
--             absurd);
--   Σ3        the whole path: vertices, then edges over the vertex
--             path, then triangles over the level-2 path;
--   Σ3v, Tri3v the same for two boundaries given as variables (a tab
--             at fixed dimensions is η-equal to the tab of its
--             projections, so Σ3 applies as it is), and the type of the
--             triangle part alone, so that a closure can be reduced to
--             its triangles when the vertices and edges are reflᶠ.
--
-- The families are implicit: against a goal whose two sides reduce to
-- pairs with tabs, lossy unification reads them off the goal (as in
-- Letters.Transfer.Step04.DB₂).
------------------------------------------------------------------------

module Cayley.Comparison.Model.Letters.Transfer.Step07 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; Thᵉ ; done ; keep ; skip ; _≡ᶠ_ ; reflᶠ ; apᶠ ; coeᶠ ;
                               ΠTh ; tab ; tab-cong ; ix)

-- A path of pairs whose second components are tabs.
ΣTabG : {a b : ℕᵉ} {B : Set} {F : B → Thᵉ a b → Set} {x y : B} (P : x ≡ᶠ y)
        {f : (υ : Thᵉ a b) → F x υ} {g : (υ : Thᵉ a b) → F y υ}
      → ((υ : Thᵉ a b) → coeᶠ (apᶠ (λ z → F z υ) P) (f υ) ≡ᶠ g υ)
      → _≡ᶠ_ {A = Σ B (λ z → ΠTh a b (F z))} (x , tab {a} {b} {F x} f) (y , tab {a} {b} {F y} g)
ΣTabG {a} {b} {F = F} {x} reflᶠ {f} {g} h = apᶠ (λ t → (x , t)) (tab-cong {a} {b} {F x} f g h)

------------------------------------------------------------------------
-- Per-face paths at the faces of the 3-simplex.

module _ {P : Thᵉ (suc zero) (suc (suc (suc (suc zero)))) → Set} {f g : (τ : Thᵉ (suc zero) (suc (suc (suc (suc zero))))) → P τ} where
  cases14 : f (keep (skip (skip (skip done)))) ≡ᶠ g (keep (skip (skip (skip done))))
          → f (skip (keep (skip (skip done)))) ≡ᶠ g (skip (keep (skip (skip done))))
          → f (skip (skip (keep (skip done)))) ≡ᶠ g (skip (skip (keep (skip done))))
          → f (skip (skip (skip (keep done)))) ≡ᶠ g (skip (skip (skip (keep done))))
          → (τ : Thᵉ (suc zero) (suc (suc (suc (suc zero))))) → f τ ≡ᶠ g τ
  cases14 e₀ e₁ e₂ e₃ (keep (skip (skip (skip done)))) = e₀
  cases14 e₀ e₁ e₂ e₃ (skip (keep (skip (skip done)))) = e₁
  cases14 e₀ e₁ e₂ e₃ (skip (skip (keep (skip done)))) = e₂
  cases14 e₀ e₁ e₂ e₃ (skip (skip (skip (keep done)))) = e₃
  cases14 e₀ e₁ e₂ e₃ (skip (skip (skip (skip ()))))

-- Edges in the order 01, 02, 03, 12, 13, 23.
module _ {P : Thᵉ (suc (suc zero)) (suc (suc (suc (suc zero)))) → Set} {f g : (τ : Thᵉ (suc (suc zero)) (suc (suc (suc (suc zero))))) → P τ} where
  cases24 : f (keep (keep (skip (skip done)))) ≡ᶠ g (keep (keep (skip (skip done))))
          → f (keep (skip (keep (skip done)))) ≡ᶠ g (keep (skip (keep (skip done))))
          → f (keep (skip (skip (keep done)))) ≡ᶠ g (keep (skip (skip (keep done))))
          → f (skip (keep (keep (skip done)))) ≡ᶠ g (skip (keep (keep (skip done))))
          → f (skip (keep (skip (keep done)))) ≡ᶠ g (skip (keep (skip (keep done))))
          → f (skip (skip (keep (keep done)))) ≡ᶠ g (skip (skip (keep (keep done))))
          → (τ : Thᵉ (suc (suc zero)) (suc (suc (suc (suc zero))))) → f τ ≡ᶠ g τ
  cases24 e₀₁ e₀₂ e₀₃ e₁₂ e₁₃ e₂₃ (keep (keep (skip (skip done)))) = e₀₁
  cases24 e₀₁ e₀₂ e₀₃ e₁₂ e₁₃ e₂₃ (keep (skip (keep (skip done)))) = e₀₂
  cases24 e₀₁ e₀₂ e₀₃ e₁₂ e₁₃ e₂₃ (keep (skip (skip (keep done)))) = e₀₃
  cases24 e₀₁ e₀₂ e₀₃ e₁₂ e₁₃ e₂₃ (skip (keep (keep (skip done)))) = e₁₂
  cases24 e₀₁ e₀₂ e₀₃ e₁₂ e₁₃ e₂₃ (skip (keep (skip (keep done)))) = e₁₃
  cases24 e₀₁ e₀₂ e₀₃ e₁₂ e₁₃ e₂₃ (skip (skip (keep (keep done)))) = e₂₃
  cases24 e₀₁ e₀₂ e₀₃ e₁₂ e₁₃ e₂₃ (keep (skip (skip (skip ()))))
  cases24 e₀₁ e₀₂ e₀₃ e₁₂ e₁₃ e₂₃ (skip (keep (skip (skip ()))))
  cases24 e₀₁ e₀₂ e₀₃ e₁₂ e₁₃ e₂₃ (skip (skip (skip (keep ()))))
  cases24 e₀₁ e₀₂ e₀₃ e₁₂ e₁₃ e₂₃ (skip (skip (skip (skip ()))))

------------------------------------------------------------------------
-- A path of level-3 boundaries at a 3-face.

Σ3 : {V : Thᵉ (suc zero) (suc (suc (suc (suc zero)))) → Set}
     {E : Σ ⊤ (λ _ → ΠTh (suc zero) (suc (suc (suc (suc zero)))) V) → Thᵉ (suc (suc zero)) (suc (suc (suc (suc zero)))) → Set}
     {T : Σ (Σ ⊤ (λ _ → ΠTh (suc zero) (suc (suc (suc (suc zero)))) V)) (λ z → ΠTh (suc (suc zero)) (suc (suc (suc (suc zero)))) (E z))
        → Thᵉ (suc (suc (suc zero))) (suc (suc (suc (suc zero)))) → Set}
     {fv gv : (τ : Thᵉ (suc zero) (suc (suc (suc (suc zero))))) → V τ}
     (hv : (τ : Thᵉ (suc zero) (suc (suc (suc (suc zero))))) → fv τ ≡ᶠ gv τ)
     {fe : (τ : Thᵉ (suc (suc zero)) (suc (suc (suc (suc zero))))) → E (tt , tab fv) τ}
     {ge : (τ : Thᵉ (suc (suc zero)) (suc (suc (suc (suc zero))))) → E (tt , tab gv) τ}
     (he : (τ : Thᵉ (suc (suc zero)) (suc (suc (suc (suc zero))))) → coeᶠ (apᶠ (λ z → E z τ) (ΣTabG {B = ⊤} reflᶠ hv)) (fe τ) ≡ᶠ ge τ)
     {ft : (τ : Thᵉ (suc (suc (suc zero))) (suc (suc (suc (suc zero))))) → T ((tt , tab fv) , tab fe) τ}
     {gt : (τ : Thᵉ (suc (suc (suc zero))) (suc (suc (suc (suc zero))))) → T ((tt , tab gv) , tab ge) τ}
     (ht : (τ : Thᵉ (suc (suc (suc zero))) (suc (suc (suc (suc zero))))) → coeᶠ (apᶠ (λ z → T z τ) (ΣTabG (ΣTabG {B = ⊤} reflᶠ hv) he)) (ft τ) ≡ᶠ gt τ)
   → _≡ᶠ_ {A = Σ (Σ (Σ ⊤ (λ _ → ΠTh (suc zero) (suc (suc (suc (suc zero)))) V)) (λ z → ΠTh (suc (suc zero)) (suc (suc (suc (suc zero)))) (E z)))
                 (λ z → ΠTh (suc (suc (suc zero))) (suc (suc (suc (suc zero)))) (T z))}
          (((tt , tab fv) , tab fe) , tab ft) (((tt , tab gv) , tab ge) , tab gt)
Σ3 hv he ht = ΣTabG (ΣTabG (ΣTabG {B = ⊤} reflᶠ hv) he) ht

------------------------------------------------------------------------
-- The same for boundaries given as variables.

module _ {V : Thᵉ (suc zero) (suc (suc (suc (suc zero)))) → Set}
         {E : Σ ⊤ (λ _ → ΠTh (suc zero) (suc (suc (suc (suc zero)))) V) → Thᵉ (suc (suc zero)) (suc (suc (suc (suc zero)))) → Set}
         {T : Σ (Σ ⊤ (λ _ → ΠTh (suc zero) (suc (suc (suc (suc zero)))) V)) (λ z → ΠTh (suc (suc zero)) (suc (suc (suc (suc zero)))) (E z))
            → Thᵉ (suc (suc (suc zero))) (suc (suc (suc (suc zero)))) → Set} where

  Tot3 : Set
  Tot3 = Σ (Σ (Σ ⊤ (λ _ → ΠTh (suc zero) (suc (suc (suc (suc zero)))) V)) (λ z → ΠTh (suc (suc zero)) (suc (suc (suc (suc zero)))) (E z)))
           (λ z → ΠTh (suc (suc (suc zero))) (suc (suc (suc (suc zero)))) (T z))

  -- The triangle part, over given vertex and edge paths.
  Tri3v : (x y : Tot3)
          (hv : (τ : Thᵉ (suc zero) (suc (suc (suc (suc zero))))) → ix {P = V} (snd (fst (fst x))) τ ≡ᶠ ix {P = V} (snd (fst (fst y))) τ)
          (he : (τ : Thᵉ (suc (suc zero)) (suc (suc (suc (suc zero)))))
              → coeᶠ (apᶠ (λ z → E z τ) (ΣTabG {B = ⊤} reflᶠ hv)) (ix {P = E (fst (fst x))} (snd (fst x)) τ) ≡ᶠ ix {P = E (fst (fst y))} (snd (fst y)) τ)
        → SSet
  Tri3v x y hv he = (τ : Thᵉ (suc (suc (suc zero))) (suc (suc (suc (suc zero)))))
                  → coeᶠ (apᶠ (λ z → T z τ) (ΣTabG (ΣTabG {B = ⊤} reflᶠ hv) he)) (ix {P = T (fst x)} (snd x) τ) ≡ᶠ ix {P = T (fst y)} (snd y) τ

  Σ3v : (x y : Tot3)
        (hv : (τ : Thᵉ (suc zero) (suc (suc (suc (suc zero))))) → ix {P = V} (snd (fst (fst x))) τ ≡ᶠ ix {P = V} (snd (fst (fst y))) τ)
        (he : (τ : Thᵉ (suc (suc zero)) (suc (suc (suc (suc zero)))))
            → coeᶠ (apᶠ (λ z → E z τ) (ΣTabG {B = ⊤} reflᶠ hv)) (ix {P = E (fst (fst x))} (snd (fst x)) τ) ≡ᶠ ix {P = E (fst (fst y))} (snd (fst y)) τ)
      → Tri3v x y hv he → x ≡ᶠ y
  Σ3v x y hv he ht = Σ3 hv he ht
