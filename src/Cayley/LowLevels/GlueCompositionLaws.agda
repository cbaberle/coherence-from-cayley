{-# OPTIONS --without-K #-}

------------------------------------------------------------------------
-- The structure-homomorphism principle for composition laws also follows
-- from the general principle for glue types.
--
-- This is a check on the general principle; the direct proof is SHP-comp in
-- LowLevels.Level1.
--
-- Composition laws at the collage are the sections of a glue type (Ψ,
-- definitionally).  The general principle, SHP in Collage.GlueEnds, then
-- gives a relational condition Rel s t between the two ends, and the only
-- work specific to this case is making the ends explicit (tr-S₀-sym-ua),
-- after which Rel reindexes to functoriality.
------------------------------------------------------------------------

module Cayley.LowLevels.GlueCompositionLaws (Ob : Set) where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences
open import Cayley.Collage.Base
open import Cayley.Recursion.Structures Ob
open import Cayley.LowLevels.Level1 Ob using (S₀ ; conj ; graph-ua-idtoeqv)
open import Cayley.Collage.Glue
open import Cayley.Collage.GlueEnds Ob

------------------------------------------------------------------------
-- Transporting a composition law backwards along a path of graphs.

tr-S₀-sym : {G H : Graph} (P : G ≡ H) (c : Comp H)
          → tr S₀ (sym P) (lift c)
          ≡ lift (conj (λ a b → ≃-sym (idtoeqv (happly (happly P a) b))) c)
tr-S₀-sym refl c = refl

tr-S₀-sym-ua : {G H : Graph} (E : (a b : Ob) → G a b ≃ H a b) (c : Comp H)
             → tr S₀ (sym (graph-ua E)) (lift c) ≡ lift (conj (λ a b → ≃-sym (E a b)) c)
tr-S₀-sym-ua E c =
    tr-S₀-sym (graph-ua E) c
  ∙ ap (λ E' → lift (conj (λ a b → ≃-sym (E' a b)) c)) (graph-ua-idtoeqv E)

------------------------------------------------------------------------
-- Composition laws are glue-shaped.

module _ {H K : Graph} (F : GMap H K) where

  -- Codomain data of the two arguments, with their objects.
  Y : Set
  Y = Σ Ob (λ a → Σ Ob (λ b → Σ Ob (λ c → K b c × K a b)))

  Φ : Y → Set
  Φ (a , b , c , y₁ , y₂) = fib (F b c) y₁ × fib (F a b) y₂

  C : Y → Set
  C (a , b , c , _ , _) = K a c

  D : (y : Y) → C y → Φ y → Set
  D (a , b , c , _ , _) z _ = fib (F a c) z

  open GlueSHP Φ C D

  Ψ : (p : hProp) → S₀ (GIG F p) ≃ Fib p
  Ψ p = (λ { (lift τ) (a , b , c , y₁ , y₂) u →
               τ a b c (y₁ , λ π → fst (u π)) (y₂ , λ π → snd (u π)) })
      , qinv→isEquiv
          (λ g → lift (λ a b c w₁ w₂ →
                    g (a , b , c , fst w₁ , fst w₂) (λ π → snd w₁ π , snd w₂ π)))
          (λ _ → refl) (λ _ → refl)

  module _ (m : Comp H) (n : Comp K) where

    -- The explicit ends.
    s-m : End⊤
    s-m ((a , b , c , y₁ , y₂) , e₁ , e₂) =
      F a c (m a b c (fst e₁) (fst e₂)) , m a b c (fst e₁) (fst e₂) , refl

    t-n : End⊥
    t-n (a , b , c , y₁ , y₂) = n a b c y₁ y₂

    end⊤-β : end⊤ {S = S₀} F {Φ = Φ} {C = C} {D = D} Ψ (lift m) ≡ s-m
    end⊤-β = ap (λ z → fst E⊤ (fst (Ψ ⊤ₚ) z))
                (tr-S₀-sym-ua (λ a b → GI-⊤ (F a b)) m)

    end⊥-β : end⊥ {S = S₀} F {Φ = Φ} {C = C} {D = D} Ψ (lift n) ≡ t-n
    end⊥-β = ap (λ z → fst E⊥ (fst (Ψ ⊥ₚ) z))
                (tr-S₀-sym-ua (λ a b → GI-⊥ (F a b)) n)

    -- Reindexing: total elements of fibres are elements of the domain.
    private
      singl : {X' Y' : Set} (f : X' → Y') → X' ≃ Σ Y' (fib f)
      singl f = (λ x → f x , x , refl)
              , qinv→isEquiv (λ w → fst (snd w)) (λ _ → refl)
                  (λ { (_ , x , refl) → refl })

      reindex : Rel s-m t-n
              ≃ ((a b c : Ob) (g : H b c) (f : H a b)
                 → n a b c (F b c g) (F a b f) ≡ F a c (m a b c g f))
      reindex =
          ( (λ r a b c w₁ w₂ → r ((a , b , c , fst w₁ , fst w₂) , snd w₁ , snd w₂))
          , qinv→isEquiv (λ r' w → r' (fst (fst w)) (fst (snd (fst w))) (fst (snd (snd (fst w))))
                                     (fst (snd (snd (snd (fst w)))) , fst (snd w))
                                     (snd (snd (snd (snd (fst w)))) , snd (snd w)))
                         (λ _ → refl) (λ _ → refl))
        ● Π-fib (λ a → Π-fib (λ b → Π-fib (λ c →
            Π-base (singl (F b c)) _
          ● Π-fib (λ g → Π-base (singl (F a b)) _))))

    -- The level-0 structure-homomorphism principle, from the general one.
    SHP-comp′ : Hom S₀ F (lift m) (lift n)
              ≃ ((a b c : Ob) (g : H b c) (f : H a b)
                 → n a b c (F b c g) (F a b f) ≡ F a c (m a b c g f))
    SHP-comp′ =
        SHP {S = S₀} F {Φ = Φ} {C = C} {D = D} Ψ (lift m) (lift n)
      ● trE (λ z → Rel (fst z) (snd z)) (×-path end⊤-β end⊥-β)
      ● reindex
