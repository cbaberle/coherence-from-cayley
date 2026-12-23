{-# OPTIONS --without-K #-}

------------------------------------------------------------------------
-- Under the parametricity axiom, a homomorphism along f : X → Y for the
-- identity family, from a point a to a point b, is a path f a ≡ b.
--
-- This is the structure-homomorphism principle for the identity family, in
-- which a structure on a type is just a point of it.
--
-- Such a homomorphism (HomId) is a section of the collage of f with ends a
-- and b, and the theorem is SHP-id.  This is the first place where the
-- parametricity axiom is used: without it, for example under excluded
-- middle, where hProp ≃ Bool, the type of homomorphisms is degenerate.
------------------------------------------------------------------------

module Cayley.Collage.HomomorphismPrinciple where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Propositions
open import Cayley.Foundations.Equivalences
open import Cayley.Collage.Base
open import Cayley.Foundations.Parametricity

-- Dependent homs in the identity family over the collage of f.
HomId : {X Y : Set} (f : X → Y) → X → Y → Set₁
HomId f a b =
  Σ ((p : hProp) → GI f p)
    (λ σ → (tr id (GI-⊤-path f) (σ ⊤ₚ) ≡ a) × (tr id (GI-⊥-path f) (σ ⊥ₚ) ≡ b))

-- The type of inhabited propositions is contractible, with centre ⊤.
pointed-hProp-contr : isContr (Σ hProp ⟨_⟩)
pointed-hProp-contr = (⊤ₚ , tt) , λ { (p , w) →
  Σ-path (propext (λ _ → w) (λ _ → tt)) (snd p _ _) }

-- PA, as an equivalence.
const-equiv : (Y : Set) → Y ≃ (hProp → Y)
const-equiv Y = const , hProp-null Y

module _ {X Y : Set} (f : X → Y) (a : X) (b : Y) where

  -- Sections of the collage over inhabited propositions are determined
  -- by their value at ⊤.
  private
    ev⊤ : (y : hProp → Y)
        → ((p : hProp) → ⟨ p ⟩ → fib f (y p)) ≃ fib f (y ⊤ₚ)
    ev⊤ y = curry ● Π-contr {D = λ pw → fib f (y (fst pw))} pointed-hProp-contr
      where
        curry : ((p : hProp) → ⟨ p ⟩ → fib f (y p))
              ≃ ((pw : Σ hProp ⟨_⟩) → fib f (y (fst pw)))
        curry = (λ u pw → u (fst pw) (snd pw))
              , qinv→isEquiv (λ v p w → v (p , w)) (λ _ → refl) (λ _ → refl)

    -- Step 1: compute the transports at the two ends.
    E1 : HomId f a b
       ≃ Σ ((p : hProp) → GI f p)
           (λ σ → (fst (GI-⊤ f) (σ ⊤ₚ) ≡ a) × (fst (σ ⊥ₚ) ≡ b))
    E1 = Σ-fib (λ σ → ×-equiv (pre∙ (sym (tr-ua (GI-⊤ f) (σ ⊤ₚ))))
                              (pre∙ (sym (tr-ua (GI-⊥ f) (σ ⊥ₚ)))))

    -- Step 2: split a section into its Y-part and its fibre part.
    E2 : Σ ((p : hProp) → GI f p)
           (λ σ → (fst (GI-⊤ f) (σ ⊤ₚ) ≡ a) × (fst (σ ⊥ₚ) ≡ b))
       ≃ Σ (hProp → Y) (λ y →
           Σ ((p : hProp) → ⟨ p ⟩ → fib f (y p))
             (λ u → (fst (u ⊤ₚ tt) ≡ a) × (y ⊥ₚ ≡ b)))
    E2 = (λ { (σ , e) → (λ p → fst (σ p)) , (λ p → snd (σ p)) , e })
       , qinv→isEquiv (λ { (y , u , e) → (λ p → y p , u p) , e })
                      (λ _ → refl) (λ _ → refl)

    -- Step 3: the fibre part is determined by its value at ⊤.
    E3 : (y : hProp → Y)
       → Σ ((p : hProp) → ⟨ p ⟩ → fib f (y p))
             (λ u → (fst (u ⊤ₚ tt) ≡ a) × (y ⊥ₚ ≡ b))
       ≃ ((f a ≡ y ⊤ₚ) × (y ⊥ₚ ≡ b))
    E3 y = Σ-base (ev⊤ y) (λ w → (fst w ≡ a) × (y ⊥ₚ ≡ b)) ● reassoc ● Σ-singl-l a
      where
        reassoc : Σ (fib f (y ⊤ₚ)) (λ w → (fst w ≡ a) × (y ⊥ₚ ≡ b))
                ≃ Σ X (λ x → (x ≡ a) × ((f x ≡ y ⊤ₚ) × (y ⊥ₚ ≡ b)))
        reassoc = (λ { ((x , q) , r , s) → x , r , q , s })
                , qinv→isEquiv (λ { (x , r , q , s) → (x , q) , r , s })
                               (λ _ → refl) (λ _ → refl)

    -- Step 4 (PA): the Y-part is constant.
    E4 : Σ (hProp → Y) (λ y → (f a ≡ y ⊤ₚ) × (y ⊥ₚ ≡ b))
       ≃ Σ Y (λ y₀ → (f a ≡ y₀) × (y₀ ≡ b))
    E4 = ≃-sym (Σ-base (const-equiv Y) (λ y → (f a ≡ y ⊤ₚ) × (y ⊥ₚ ≡ b)))

  -- The theorem.
  SHP-id : HomId f a b ≃ (f a ≡ b)
  SHP-id = E1 ● E2 ● Σ-fib E3 ● E4 ● Σ-singl-r (f a)
