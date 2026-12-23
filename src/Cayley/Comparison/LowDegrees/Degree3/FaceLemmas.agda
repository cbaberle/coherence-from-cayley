{-# OPTIONS --without-K #-}

------------------------------------------------------------------------
-- A triangle face of a cone, given its edges, is a triangle of the dependent
-- tower: the paths and squares that relate the two boundaries contract.
--
-- These are the lemmas for the boundary of a tetrahedron.
--
-- The types of edges and triangles here are total spaces
--   X₁ = Σ (V × V) E'        X₂ = Σ (B₂ (V , E)) T'
-- (as produced by the family–map equivalence, LowDegrees.Degree2).  For a
-- triangle of a cone, the data are an element t of X₂, paths from the
-- boundary vertices and edges to those of t, and six squares relating
-- them.  The squares contract the vertex components of the edge paths
-- (edgeSideE), and what remains is a path in B₂ from the boundary to the
-- boundary of t, which contracts with t (triLemma).
------------------------------------------------------------------------

module Cayley.Comparison.LowDegrees.Degree3.FaceLemmas where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences
open import Cayley.Foundations.IteratedIdentity using (×≡E)
open import Cayley.Comparison.LowDegrees.Degree2 using (B₂)

------------------------------------------------------------------------
-- Paths in a total space over a given path in the base.

module _ {B : Set} (E' : B → Set) where

  fibLemma : {b b' : B} (P : b ≡ b') (e : E' b) (e' : E' b')
           → Σ (_≡_ {A = Σ B E'} (b , e) (b' , e')) (λ s → P ≡ ap fst s) ≃ (tr E' P e ≡ e')
  fibLemma P e e' =
      Σ-fib (λ s → post∙ (sym (Σ≡-to-fst s)))
    ● Σ-base Σ≡E (λ pq → P ≡ fst pq)
    ● ( (λ { ((p , q) , r) → p , r , q })
      , qinv→isEquiv (λ { (p , r , q) → (p , q) , r }) (λ _ → refl) (λ _ → refl))
    ● Σ-singl-r {P = λ p → tr E' p e ≡ e'} P
    where
      post∙ : {A : Set} {x y z : A} (r : y ≡ z) → (x ≡ y) ≃ (x ≡ z)
      post∙ refl = ≃-refl

-- Paths of pairs of paths.
pairPathE : {A B : Set} {a a' : A} {b b' : B} (p : a ≡ a') (q : b ≡ b')
            (Q : _≡_ {A = A × B} (a , b) (a' , b'))
          → (×-path p q ≡ Q) ≃ ((p ≡ ap fst Q) × (q ≡ ap snd Q))
pairPathE p q refl = ≃-sym (apE ×≡E) ● ≃-sym ×≡E

------------------------------------------------------------------------
-- The tetrahedron lemmas, over a dependent tower in degrees ≤ 2.

module _ (V : Set) (E : V → V → Set) (T : (a b c : V) → E a b → E b c → E a c → Set) where

  E' : V × V → Set
  E' w = E (fst w) (snd w)

  X₁ : Set
  X₁ = Σ (V × V) E'

  T' : B₂ (V , E) → Set
  T' (a , b , c , x , y , z) = T a b c x y z

  X₂ : Set
  X₂ = Σ (B₂ (V , E)) T'

  src tgt : X₁ → V
  src y = fst (fst y)
  tgt y = snd (fst y)

  -- The vertices and edges of a triangle t.
  pv0 pv1 pv2 : X₂ → V
  pv0 t = fst (fst t)
  pv1 t = fst (snd (fst t))
  pv2 t = fst (snd (snd (fst t)))

  pe01 pe12 pe02 : X₂ → X₁
  pe01 t = (pv0 t , pv1 t) , fst (snd (snd (snd (fst t))))
  pe12 t = (pv1 t , pv2 t) , fst (snd (snd (snd (snd (fst t)))))
  pe02 t = (pv0 t , pv2 t) , snd (snd (snd (snd (snd (fst t)))))

  -- One edge of a triangle: the path of edges, with the two squares at
  -- its endpoints, is a path over the vertex paths.
  EdgeSide : (zi zj bi bj : V) (e : E zi zj) (u : E bi bj) (ri : zi ≡ bi) (rj : zj ≡ bj) → Set
  EdgeSide zi zj bi bj e u ri rj =
    Σ (_≡_ {A = X₁} ((zi , zj) , e) ((bi , bj) , u))
      (λ s → (ri ∙ refl ≡ ap src s) × (rj ∙ refl ≡ ap tgt s))

  edgeSideE : (zi zj bi bj : V) (e : E zi zj) (u : E bi bj) (ri : zi ≡ bi) (rj : zj ≡ bj)
            → EdgeSide zi zj bi bj e u ri rj ≃ (tr E' (×-path ri rj) e ≡ u)
  edgeSideE zi zj bi bj e u ri rj =
      Σ-fib (λ s → condE s)
    ● fibLemma E' (×-path ri rj) e u
    where
      condE : (s : _≡_ {A = X₁} ((zi , zj) , e) ((bi , bj) , u))
            → ((ri ∙ refl ≡ ap src s) × (rj ∙ refl ≡ ap tgt s)) ≃ (×-path ri rj ≡ ap fst s)
      condE s =
          ×-equiv (pre∙ (sym (∙-unitʳ ri)) ● post∙' (ap-∘ fst fst s))
                  (pre∙ (sym (∙-unitʳ rj)) ● post∙' (ap-∘ fst snd s))
        ● ≃-sym (pairPathE ri rj (ap fst s))
        where
          post∙' : {A : Set} {x y z : A} (r : y ≡ z) → (x ≡ y) ≃ (x ≡ z)
          post∙' refl = ≃-refl

  -- A triangle of a cone over a labelled boundary.
  TriData : (z0 z1 z2 : V) → E z0 z1 → E z1 z2 → E z0 z2 → Set
  TriData z0 z1 z2 e01 e12 e02 =
    Σ X₂ λ t →
    Σ (z0 ≡ pv0 t) λ r0 → Σ (z1 ≡ pv1 t) λ r1 → Σ (z2 ≡ pv2 t) λ r2 →
    Σ (((z0 , z1) , e01) ≡ pe01 t) λ s01 →
    Σ (((z1 , z2) , e12) ≡ pe12 t) λ s12 →
    Σ (((z0 , z2) , e02) ≡ pe02 t) λ s02 →
      (r0 ∙ refl ≡ ap src s01) × (r1 ∙ refl ≡ ap tgt s01)
    × (r1 ∙ refl ≡ ap src s12) × (r2 ∙ refl ≡ ap tgt s12)
    × (r0 ∙ refl ≡ ap src s02) × (r2 ∙ refl ≡ ap tgt s02)

  triLemma : (z0 z1 z2 : V) (e01 : E z0 z1) (e12 : E z1 z2) (e02 : E z0 z2)
           → TriData z0 z1 z2 e01 e12 e02 ≃ T z0 z1 z2 e01 e12 e02
  triLemma z0 z1 z2 e01 e12 e02 =
      regroup
    ● Σ-fib (λ t → Σ-fib (λ r0 → Σ-fib (λ r1 → Σ-fib (λ r2 →
        ×-equiv (edgeSideE z0 z1 (pv0 t) (pv1 t) e01 _ r0 r1)
          (×-equiv (edgeSideE z1 z2 (pv1 t) (pv2 t) e12 _ r1 r2)
                   (edgeSideE z0 z2 (pv0 t) (pv2 t) e02 _ r0 r2))))))
    ● final
    where
      regroup : TriData z0 z1 z2 e01 e12 e02
              ≃ Σ X₂ (λ t → Σ (z0 ≡ pv0 t) λ r0 → Σ (z1 ≡ pv1 t) λ r1 → Σ (z2 ≡ pv2 t) λ r2 →
                  EdgeSide z0 z1 (pv0 t) (pv1 t) e01 (fst (snd (snd (snd (fst t))))) r0 r1
                × EdgeSide z1 z2 (pv1 t) (pv2 t) e12 (fst (snd (snd (snd (snd (fst t)))))) r1 r2
                × EdgeSide z0 z2 (pv0 t) (pv2 t) e02 (snd (snd (snd (snd (snd (fst t)))))) r0 r2)
      regroup =
          (λ { (t , r0 , r1 , r2 , s01 , s12 , s02 , q1 , q2 , q3 , q4 , q5 , q6) →
                 t , r0 , r1 , r2 , (s01 , q1 , q2) , (s12 , q3 , q4) , (s02 , q5 , q6) })
        , qinv→isEquiv
            (λ { (t , r0 , r1 , r2 , (s01 , q1 , q2) , (s12 , q3 , q4) , (s02 , q5 , q6)) →
                   t , r0 , r1 , r2 , s01 , s12 , s02 , q1 , q2 , q3 , q4 , q5 , q6 })
            (λ _ → refl) (λ _ → refl)

      final : Σ X₂ (λ t → Σ (z0 ≡ pv0 t) λ r0 → Σ (z1 ≡ pv1 t) λ r1 → Σ (z2 ≡ pv2 t) λ r2 →
                  (tr E' (×-path r0 r1) e01 ≡ fst (snd (snd (snd (fst t)))))
                × (tr E' (×-path r1 r2) e12 ≡ fst (snd (snd (snd (snd (fst t))))))
                × (tr E' (×-path r0 r2) e02 ≡ snd (snd (snd (snd (snd (fst t)))))))
            ≃ T z0 z1 z2 e01 e12 e02
      final =
          (λ { (((_ , _ , _ , _ , _ , _) , τ) , refl , refl , refl , refl , refl , refl) → τ })
        , qinv→isEquiv
            (λ τ → ((z0 , z1 , z2 , e01 , e12 , e02) , τ) , refl , refl , refl , refl , refl , refl)
            (λ { (((_ , _ , _ , _ , _ , _) , τ) , refl , refl , refl , refl , refl , refl) → refl })
            (λ _ → refl)
