{-# OPTIONS --without-K #-}

------------------------------------------------------------------------
-- If a layered relation has a free face in every layer, then its total space
-- is contractible.
--
-- This is how the comparison contracts a face of a simplex.  The pairs to be
-- contracted are a cone c, in place of the boundary of the face's label, and
-- the data R ℓ c at the chains of faces through that face.  Both come in
-- layers by the length of the chain (labels, paths, squares, cubes, …), and
-- each layer of R has the same layer of c as a free face: the pairs of the
-- two form a contractible type, over anything below.  So the layers contract
-- one after the other.
--
--   Tel n          a telescope of n layers of types (the cones), each
--                  layer depending on the values of the layers below;
--   Pt n T         its points (the cones);
--   RelT n T       a layered relation over it: at each layer, a family
--                  over the layer's value, and the rest depending on
--                  both the value and the family's element (so the
--                  relation's layer i may depend on the cone's layers ≤ i
--                  and on its own layers < i);
--   Rel n T K c    the relation at a cone;
--   FFL n T K      the free-face property at every layer: Σ over the
--                  layer's value of the layer's family is contractible,
--                  over any values of the layers below;
--   layers         FFL n T K → isContr (Σ (Pt n T) (Rel n T K)), by
--                  interleaving the layers of the two;
--   layerΠ         one layer as a Π over the chains of its length, with
--                  the free-face property at each chain, so that all faces
--                  are treated at once.
--
-- The number of layers is an inner natural number, so a telescope built by
-- outer recursion on k : ℕᵉ has length ⌈ k ⌉ on the nose.
------------------------------------------------------------------------

module Cayley.Comparison.DependentSide.Layers where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.IteratedIdentity using (contr-≃ ; Σ-contr)

------------------------------------------------------------------------
-- Telescopes of layers, and layered relations over them.

Tel : ℕ → Set₁
Tel zero    = ⊤₁
Tel (suc n) = Σ Set (λ C → C → Tel n)

Pt : (n : ℕ) → Tel n → Set
Pt zero    T       = ⊤
Pt (suc n) (C , T) = Σ C (λ c → Pt n (T c))

RelT : (n : ℕ) → Tel n → Set₁
RelT zero    T       = ⊤₁
RelT (suc n) (C , T) = Σ (C → Set) (λ R → (c : C) → R c → RelT n (T c))

Rel : (n : ℕ) (T : Tel n) → RelT n T → Pt n T → Set
Rel zero    T       K       c        = ⊤
Rel (suc n) (C , T) (R , K) (c , c') = Σ (R c) (λ r → Rel n (T c) (K c r) c')

-- (FF) at every layer.
FFL : (n : ℕ) (T : Tel n) → RelT n T → Set
FFL zero    T       K       = ⊤
FFL (suc n) (C , T) (R , K) = isContr (Σ C R) × ((c : C) (r : R c) → FFL n (T c) (K c r))

------------------------------------------------------------------------
-- The layer argument.

private
  interleave : {C : Set} {R : C → Set} {P : C → Set} {S : (c : C) → R c → P c → Set}
             → Σ (Σ C P) (λ cp → Σ (R (fst cp)) (λ r → S (fst cp) r (snd cp)))
             ≃ Σ (Σ C R) (λ cr → Σ (P (fst cr)) (S (fst cr) (snd cr)))
  interleave = (λ { ((c , p) , r , s) → (c , r) , p , s })
             , qinv→isEquiv (λ { ((c , r) , p , s) → (c , p) , r , s }) (λ _ → refl) (λ _ → refl)

  unit-contr : isContr (⊤ × ⊤)
  unit-contr = (tt , tt) , (λ { (tt , tt) → refl })

layers : (n : ℕ) (T : Tel n) (K : RelT n T) → FFL n T K → isContr (Σ (Pt n T) (Rel n T K))
layers zero    T       K       h        = unit-contr
layers (suc n) (C , T) (R , K) (h₀ , h) =
  contr-≃ (interleave {C = C} {R = R} {P = λ c → Pt n (T c)} {S = λ c r → Rel n (T c) (K c r)})
          (Σ-contr h₀ (λ cr → layers n (T (fst cr)) (K (fst cr) (snd cr)) (h (fst cr) (snd cr))))

------------------------------------------------------------------------
-- One layer, as a Π over the chains of its length.

ΠΣE : {I : Set} {C : I → Set} {R : (i : I) → C i → Set}
    → Σ ((i : I) → C i) (λ c → (i : I) → R i (c i)) ≃ ((i : I) → Σ (C i) (R i))
ΠΣE = (λ { (c , r) i → c i , r i })
    , qinv→isEquiv (λ h → (λ i → fst (h i)) , (λ i → snd (h i))) (λ _ → refl) (λ _ → refl)

Πcontr : {I : Set} {A : I → Set} → ((i : I) → isContr (A i)) → isContr ((i : I) → A i)
Πcontr c = (λ i → fst (c i)) , (λ f → funext (λ i → snd (c i) (f i)))

layerΠ : (I : Set) (C : I → Set) (R : (i : I) → C i → Set)
       → ((i : I) → isContr (Σ (C i) (R i)))
       → isContr (Σ ((i : I) → C i) (λ c → (i : I) → R i (c i)))
layerΠ I C R ff = contr-≃ ΠΣE (Πcontr ff)
