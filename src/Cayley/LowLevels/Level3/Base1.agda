{-# OPTIONS --without-K #-}

------------------------------------------------------------------------
-- Functoriality witnesses with hexagon fillers are the same as homomorphisms
-- of compositions with associators, by an explicit equivalence.
--
-- This is the core lemma of level 2 once more, in the explicit direction
-- (CoreA3'), and the equivalence Θ₁ that it gives on both layers together.
--
--   CoreA3' : Hex' F m n φ α α' ≃ HomD AssocFam F (Θ₀ φ) (lift α) (lift α')
--
-- The ends are analysed by SIP₁ instead of by backward transport: at ⊤
-- the end condition is the hexagon for the domain projection, which is a
-- strict homomorphism out of the normal-form section, so it says that
-- the domain component of the associator section is α; at ⊥ likewise
-- with the codomain projection and α'.  The rest is the normal-form
-- analysis of Level2.CoreLemma (E3, E4⊤, E4⊥, E5), now inverted.
--
--   Θ₁ : Σ φ (Hex' F m n φ α α')
--          ≃ Hom (ΣS AssocFam) F (lift m , lift α) (lift n , lift α')
--
-- whose forward map sends (φ , h) to the pair of normal-form sections
-- (sec (nφ φ) , fst Ξ ν_h), judgmentally (Θ₁-σ).
------------------------------------------------------------------------

module Cayley.LowLevels.Level3.Base1 (Ob : Set) where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences
open import Cayley.Collage.Base
open import Cayley.Recursion.Structures Ob
open import Cayley.Collage.HomSigma Ob
open import Cayley.LowLevels.Level1 Ob using (isFunctor ; Assoc)
open import Cayley.LowLevels.Level2.Explicit Ob using (AssocFam)
open import Cayley.LowLevels.Level2.Base Ob using (sec ; nφ)
open import Cayley.LowLevels.Level2.CoreLemma Ob
open import Cayley.LowLevels.Level3.IdentityPrinciple1 Ob
open import Cayley.LowLevels.Level3.Base0 Ob

module _ {H K : Graph} (F : GMap H K) (m : Comp H) (n : Comp K)
         (φ : isFunctor F m n) (α : Assoc m) (α' : Assoc n) where

  private
    σ = sec F (nφ F m n φ)

    to : {a b : Ob} → GI (F a b) ⊤ₚ → H a b
    to {a} {b} = fst (GI-⊤ (F a b))

    bt : {a b : Ob} → GI (F a b) ⊥ₚ → K a b
    bt {a} {b} = fst (GI-⊥ (F a b))

    flip⊤ : (β : Assoc (lower (σ ⊤ₚ)))
          → Hex' (fE (Eᵀ F)) (lower (σ ⊤ₚ)) m (λ a b c g f → refl) β α
          ≃ Top⊤ F m n φ α α' β
    flip⊤ β =
        ( (λ k a b d g f x h → k a b d x g f h)
        , qinv→isEquiv (λ k a b d x g f h → k a b d g f x h) (λ _ → refl) (λ _ → refl))
      ● Π-fib (λ a → Π-fib (λ b → Π-fib (λ d → Π-fib (λ g → Π-fib (λ f → Π-fib (λ x → Π-fib (λ h →
          symE ● pre∙ (sym (∙-unitʳ (ap to (β a b d g f x h)))))))))))

    flip⊥ : (β : Assoc (lower (σ ⊥ₚ)))
          → Hex' (fE (Eᴮ F)) (lower (σ ⊥ₚ)) n (λ a b c g f → refl) β α'
          ≃ Bot⊥ F m n φ α α' β
    flip⊥ β =
        ( (λ k a b d g f x h → k a b d x g f h)
        , qinv→isEquiv (λ k a b d x g f h → k a b d g f x h) (λ _ → refl) (λ _ → refl))
      ● Π-fib (λ a → Π-fib (λ b → Π-fib (λ d → Π-fib (λ g → Π-fib (λ f → Π-fib (λ x → Π-fib (λ h →
          symE ● pre∙ (sym (∙-unitʳ (ap bt (β a b d g f x h)))))))))))

    S⊤ = SIP₀ (Eᵀ F) (lower (σ ⊤ₚ)) (lift m)
    S⊥ = SIP₀ (Eᴮ F) (lower (σ ⊥ₚ)) (lift n)

    end⊤ : (τ⊤ : AssocFam (GIG F ⊤ₚ) (σ ⊤ₚ))
         → (tr (AssocFam H) (inv S⊤ (λ a b c g f → refl))
                (trD AssocFam (GIG-⊤ F) τ⊤) ≡ lift α)
         ≃ Top⊤ F m n φ α α' (lower τ⊤)
    end⊤ τ⊤ =
        SIP₁ (Eᵀ F) (lower (σ ⊤ₚ)) (lift m) (inv S⊤ (λ a b c g f → refl)) (lower τ⊤) α
      ● trE (λ ψ → Hex' (fE (Eᵀ F)) (lower (σ ⊤ₚ)) m ψ (lower τ⊤) α)
            (inv-ε S⊤ (λ a b c g f → refl))
      ● flip⊤ (lower τ⊤)

    end⊥ : (τ⊥ : AssocFam (GIG F ⊥ₚ) (σ ⊥ₚ))
         → (tr (AssocFam K) (inv S⊥ (λ a b c g f → refl))
                (trD AssocFam (GIG-⊥ F) τ⊥) ≡ lift α')
         ≃ Bot⊥ F m n φ α α' (lower τ⊥)
    end⊥ τ⊥ =
        SIP₁ (Eᴮ F) (lower (σ ⊥ₚ)) (lift n) (inv S⊥ (λ a b c g f → refl)) (lower τ⊥) α'
      ● trE (λ ψ → Hex' (fE (Eᴮ F)) (lower (σ ⊥ₚ)) n ψ (lower τ⊥) α')
            (inv-ε S⊥ (λ a b c g f → refl))
      ● flip⊥ (lower τ⊥)

  SIPends : HomD AssocFam F (fst (Θ₀ F m n) φ) (lift α) (lift α')
          ≃ Σ ((p : hProp) → AssocFam (GIG F p) (σ p))
              (λ τ → Top⊤ F m n φ α α' (lower (τ ⊤ₚ)) × Bot⊥ F m n φ α α' (lower (τ ⊥ₚ)))
  SIPends = Σ-fib (λ τ → ×-equiv (end⊤ (τ ⊤ₚ)) (end⊥ (τ ⊥ₚ)))

  CoreA3' : Hex' F m n φ α α' ≃ HomD AssocFam F (fst (Θ₀ F m n) φ) (lift α) (lift α')
  CoreA3' = ≃-sym ( SIPends
                  ● E3 F m n φ α α'
                  ● Σ-fib (λ ν → ×-equiv (E4⊤ F m n φ α α' ν) (E4⊥ F m n φ α α' ν))
                  ● E5 F m n φ α α')

  -- The normal data of the associator section attached to a hexagon.
  νh : Hex' F m n φ α α' → N' F m n φ α α'
  νh h = fst (inv (E5 F m n φ α α') h)

  CoreA3'-τ : (h : Hex' F m n φ α α') → fst (fst CoreA3' h) ≡ fst (Ξ F m n φ α α') (νh h)
  CoreA3'-τ h = refl

------------------------------------------------------------------------
-- The explicit base at level 2.

RHom₁ : {H K : Graph} (F : GMap H K) (m : Comp H) (n : Comp K) → Assoc m → Assoc n → Set
RHom₁ F m n α α' = Σ (isFunctor F m n) (λ φ → Hex' F m n φ α α')

E₁ : Graph → Set₁
E₁ = ΣS AssocFam

module _ {H K : Graph} (F : GMap H K) (m : Comp H) (n : Comp K) (α : Assoc m) (α' : Assoc n) where

  Θ₁ : RHom₁ F m n α α' ≃ Hom E₁ F (lift m , lift α) (lift n , lift α')
  Θ₁ = Σ-fib (λ φ → CoreA3' F m n φ α α')
     ● Σ-base (Θ₀ F m n) (λ k → HomD AssocFam F k (lift α) (lift α'))
     ● ≃-sym (Hom-Σ AssocFam F {s = lift m} {t = lift α} {s' = lift n} {t' = lift α'})

  -- The section of Θ₁ (φ , h) is the pair of normal-form sections.
  Θ₁-σ : (φ : isFunctor F m n) (h : Hex' F m n φ α α')
       → fst (fst Θ₁ (φ , h))
       ≡ (λ p → sec F (nφ F m n φ) p , fst (Ξ F m n φ α α') (νh F m n φ α α' h) p)
  Θ₁-σ φ h = refl
