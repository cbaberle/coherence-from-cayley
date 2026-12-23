{-# OPTIONS --without-K #-}

------------------------------------------------------------------------
-- Rearrangements of the data at the faces of a 4-simplex, and the
-- contraction of an edge with paths from its given endpoints.
--
-- All of these are rearrangements of tuples, with pattern-matching
-- inverses (so that the round trips hold by refl), except edgeLemma,
-- which contracts an edge of the total space X₁ = Σ (V × V) E' with
-- paths from given endpoints (based path induction, as in
-- Degree3.ConesContracted.flatE).
------------------------------------------------------------------------

module Cayley.Comparison.LowDegrees.Degree4.Regroupings where

open import Cayley.Foundations.Prelude

Σ-assocE : {A : Set} {B : A → Set} {C : Σ A B → Set}
         → Σ A (λ a → Σ (B a) (λ b → C (a , b))) ≃ Σ (Σ A B) C
Σ-assocE = (λ { (a , b , c) → (a , b) , c })
         , qinv→isEquiv (λ { ((a , b) , c) → a , b , c }) (λ _ → refl) (λ _ → refl)

ΣUnit : Σ ⊤ (λ _ → ⊤) ≃ ⊤
ΣUnit = (λ _ → tt) , qinv→isEquiv (λ _ → tt , tt) (λ _ → refl) (λ _ → refl)

-- Six nested Σ-types over independent bases, as one Σ over their product.
curry6E : {A0 A1 A2 A3 A4 A5 : Set} {P : A0 → A1 → A2 → A3 → A4 → A5 → Set}
        → Σ A0 (λ a0 → Σ A1 (λ a1 → Σ A2 (λ a2 → Σ A3 (λ a3 → Σ A4 (λ a4 → Σ A5 (λ a5 → P a0 a1 a2 a3 a4 a5))))))
        ≃ Σ (A0 × A1 × A2 × A3 × A4 × A5)
            (λ a → P (fst a) (fst (snd a)) (fst (snd (snd a))) (fst (snd (snd (snd a))))
                     (fst (snd (snd (snd (snd a))))) (snd (snd (snd (snd (snd a))))))
curry6E = (λ { (a0 , a1 , a2 , a3 , a4 , a5 , p) → (a0 , a1 , a2 , a3 , a4 , a5) , p })
        , qinv→isEquiv (λ { ((a0 , a1 , a2 , a3 , a4 , a5) , p) → a0 , a1 , a2 , a3 , a4 , a5 , p })
                       (λ _ → refl) (λ _ → refl)

-- Five Σ-types, as one Σ over the product of their bases.
module _ {A0 A1 A2 A3 A4 : Set} {K0 : A0 → Set} {K1 : A1 → Set} {K2 : A2 → Set} {K3 : A3 → Set}
         {K4 : A4 → Set} where

  regroup5 : (Σ A0 K0 × Σ A1 K1 × Σ A2 K2 × Σ A3 K3 × Σ A4 K4)
           ≃ Σ (A0 × A1 × A2 × A3 × A4)
               (λ a → K0 (fst a) × K1 (fst (snd a)) × K2 (fst (snd (snd a))) × K3 (fst (snd (snd (snd a))))
                    × K4 (snd (snd (snd (snd a)))))
  regroup5 =
      (λ { ((a0 , k0) , (a1 , k1) , (a2 , k2) , (a3 , k3) , (a4 , k4)) →
             (a0 , a1 , a2 , a3 , a4) , (k0 , k1 , k2 , k3 , k4) })
    , qinv→isEquiv
        (λ { ((a0 , a1 , a2 , a3 , a4) , (k0 , k1 , k2 , k3 , k4)) →
               (a0 , k0) , (a1 , k1) , (a2 , k2) , (a3 , k3) , (a4 , k4) })
        (λ _ → refl) (λ _ → refl)

-- An edge of the total space, with paths from given endpoints, is an
-- edge between them.
edgeLemma : {V : Set} (E : V → V → Set) (z0 z1 : V)
          → Σ (Σ (V × V) (λ w → E (fst w) (snd w))) (λ t → Σ ((z0 ≡ fst (fst t)) × (z1 ≡ snd (fst t))) (λ _ → ⊤))
          ≃ E z0 z1
edgeLemma E z0 z1 =
    (λ { (((_ , _) , e) , (refl , refl) , _) → e })
  , qinv→isEquiv (λ e → ((z0 , z1) , e) , (refl , refl) , tt)
                 (λ { (((_ , _) , e) , (refl , refl) , _) → refl })
                 (λ _ → refl)
