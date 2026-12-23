{-# OPTIONS --without-K #-}

------------------------------------------------------------------------
-- The explicit base at level 1: functoriality witnesses are the same as
-- homomorphisms of composition laws, by an equivalence whose ends are
-- explicit.
--
-- It differs from the equivalence of Level2.Base only in how the two end
-- conditions are proved: by the structure identity principle
-- (Level3.IdentityPrinciple1), so that they can be read off at the next
-- level.
--
--   Θ₀ : isFunctor F m n ≃ Hom S₀ F (lift m) (lift n)
--
-- Its forward map sends φ to the normal-form section sec (nφ φ), as for
-- ΘInv, and its end paths to inv SIP₀ applied to the strict functoriality of
-- the two projections (λ … → refl): at ⊤ the domain projection of the
-- collage, at ⊥ the codomain projection, both strict homomorphisms out of a
-- normal-form composition law.
------------------------------------------------------------------------

module Cayley.LowLevels.Level3.Base0 (Ob : Set) where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences
open import Cayley.Collage.Base
open import Cayley.Recursion.Structures Ob
open import Cayley.LowLevels.Level1 Ob using (S₀ ; isFunctor)
open import Cayley.Collage.Glue
open import Cayley.LowLevels.GlueCompositionLaws Ob using (Y ; Φ ; C ; D ; Ψ)
open import Cayley.LowLevels.Level2.Base Ob
open import Cayley.LowLevels.Level3.IdentityPrinciple1 Ob

module _ {H K : Graph} (F : GMap H K) where

  open GlueSHP (Φ F) (C F) (D F)

  -- The two collage-end equivalences, as graph equivalences.
  Eᵀ : (a b : Ob) → GI (F a b) ⊤ₚ ≃ H a b
  Eᵀ a b = GI-⊤ (F a b)

  Eᴮ : (a b : Ob) → GI (F a b) ⊥ₚ ≃ K a b
  Eᴮ a b = GI-⊥ (F a b)

  module _ (m : Comp H) (n : Comp K) where

    -- The end conditions in relational form.
    RelEnds : ((p : hProp) → S₀ (GIG F p)) → Set
    RelEnds σ = isFunctor (fE Eᵀ) (lower (σ ⊤ₚ)) m × isFunctor (fE Eᴮ) (lower (σ ⊥ₚ)) n

    private
      TopN : N → Set
      TopN n' = (w : W F) → fst (snd n' (fst w) (snd w)) ≡ Mw F m n w

      D3 : Σ ((w : W F) → Fw F m n w) (λ d → (w : W F) → fst (d w) ≡ Mw F m n w)
         ≃ Σ ((y : Y F) → C F y) (λ c' →
             (c' ≡ cₙ F m n) × Σ ((w : W F) → Fwc F m n c' w) (λ d → (w : W F) → fst (d w) ≡ Mw F m n w))
      D3 = ≃-sym (Σ-singl-l {P = λ c' → Σ ((w : W F) → Fwc F m n c' w)
                                          (λ d → (w : W F) → fst (d w) ≡ Mw F m n w)}
                            (cₙ F m n))

      D4 : Σ ((y : Y F) → C F y) (λ c' →
             (c' ≡ cₙ F m n) × Σ ((w : W F) → Fwc F m n c' w) (λ d → (w : W F) → fst (d w) ≡ Mw F m n w))
         ≃ Σ N (λ n' → TopN n' × (fst n' ≡ cₙ F m n))
      D4 = (λ { (c' , q , d , t) → (c' , λ y e → d (y , e)) , t , q })
         , qinv→isEquiv (λ { ((c' , d') , t , q) → c' , q , (λ w → d' (fst w) (snd w)) , t })
                        (λ _ → refl) (λ _ → refl)

      Top-to : (n' : N) → TopN n' ≃ isFunctor (fE Eᵀ) (lower (sec F n' ⊤ₚ)) m
      Top-to n' =
          (λ r a b c g f → r ((a , b , c , fst g , fst f) , snd g tt , snd f tt))
        , qinv→isEquiv
            (λ { r' ((a , b , c , y₁ , y₂) , e₁ , e₂) → r' a b c (y₁ , λ _ → e₁) (y₂ , λ _ → e₂) })
            (λ _ → refl) (λ _ → refl)

      Bot-fst : (c' : (y : Y F) → C F y) (d' : (y : Y F) (e : Φ F y) → D F y (c' y) e)
              → (c' ≡ cₙ F m n) ≃ isFunctor (fE Eᴮ) (lower (sec F (c' , d') ⊥ₚ)) n
      Bot-fst c' d' =
          happlyE
        ● ( (λ r a b c y₁ y₂ → r (a , b , c , y₁ , y₂))
          , qinv→isEquiv (λ { r' (a , b , c , y₁ , y₂) → r' a b c y₁ y₂ }) (λ _ → refl) (λ _ → refl))
        ● Π-fib (λ a → Π-fib (λ b → Π-fib (λ c →
              Π-base (Eᴮ b c) (λ y₁ → (y₂ : K a b) → c' (a , b , c , y₁ , y₂) ≡ n a b c y₁ y₂)
            ● Π-fib (λ g →
                Π-base (Eᴮ a b) (λ y₂ → c' (a , b , c , fst g , y₂) ≡ n a b c (fst g) y₂)))))

      D5 : Σ N (λ n' → TopN n' × (fst n' ≡ cₙ F m n))
         ≃ Σ N (λ n' → RelEnds (sec F n'))
      D5 = Σ-fib (λ n' → ×-equiv (Top-to n') (Bot-fst (fst n') (snd n')))

      D6 : Σ N (λ n' → RelEnds (sec F n'))
         ≃ Σ ((p : hProp) → S₀ (GIG F p)) RelEnds
      D6 = Σ-base (GlueE ● ≃-sym (Π-fib (Ψ F))) RelEnds

      D7 : Σ ((p : hProp) → S₀ (GIG F p)) RelEnds ≃ Hom S₀ F (lift m) (lift n)
      D7 = Σ-fib (λ σ → ×-equiv (≃-sym (SIP₀ Eᵀ (lower (σ ⊤ₚ)) (lift m)))
                                (≃-sym (SIP₀ Eᴮ (lower (σ ⊥ₚ)) (lift n))))

    Θ₀ : isFunctor F m n ≃ Hom S₀ F (lift m) (lift n)
    Θ₀ = C1 F m n ● C2 F m n ● D3 ● D4 ● D5 ● D6 ● D7

    -- The same chain, stopping before the ends are turned into paths:
    -- the ends are the strict functoriality of the projections.
    Θ₀' : isFunctor F m n ≃ Σ ((p : hProp) → S₀ (GIG F p)) RelEnds
    Θ₀' = C1 F m n ● C2 F m n ● D3 ● D4 ● D5 ● D6

    Θ₀'-β : (φ : isFunctor F m n)
          → fst Θ₀' φ ≡ (sec F (nφ F m n φ) , (λ a b c g f → refl) , (λ a b c g f → refl))
    Θ₀'-β φ = refl

    -- The forward map, explicitly: the normal-form section, and ends that
    -- are inv SIP₀ of the strict functoriality of the projections.
    refl₀⊤ : (σ : (p : hProp) → S₀ (GIG F p)) → Set
    refl₀⊤ σ = isFunctor (fE Eᵀ) (lower (σ ⊤ₚ)) m

    Θ₀-β : (φ : isFunctor F m n)
         → fst Θ₀ φ ≡ ( sec F (nφ F m n φ)
                      , inv (SIP₀ Eᵀ (lower (sec F (nφ F m n φ) ⊤ₚ)) (lift m)) (λ a b c g f → refl)
                      , inv (SIP₀ Eᴮ (lower (sec F (nφ F m n φ) ⊥ₚ)) (lift n)) (λ a b c g f → refl))
    Θ₀-β φ = refl
