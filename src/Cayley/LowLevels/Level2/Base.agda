{-# OPTIONS --without-K #-}

------------------------------------------------------------------------
-- Homomorphisms of composition laws along a map of graphs are its
-- functoriality witnesses, by an equivalence whose forward map is explicit.
--
-- LowLevels.Level1 proves the same statement, but the homomorphism with a
-- given witness is not explicit there.  Here it is a concrete section in
-- normal form, over which the next layer of data can be analysed
-- (Level2.CoreLemma).
--
--   ΘInv : isFunctor F m n ≃ Hom S₀ F (lift m) (lift n)
--
-- is a chain of equivalences whose forward maps are explicit.  The
-- composition law at the collage associated to φ is rec of
--
--   c = n
--   d (y⃗ , (x₁ , w₁) , (x₂ , w₂)) = (m x₁ x₂ , φ x₁ x₂ ∙ ap₂ n w₁ w₂)
--
-- and its end paths are built from the inverse-η paths of the collage
-- ends.  (Going the other way, through the inverse of GlueE, would
-- produce transports along cone paths.)
------------------------------------------------------------------------

module Cayley.LowLevels.Level2.Base (Ob : Set) where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences
open import Cayley.Collage.Base
open import Cayley.Recursion.Structures Ob
open import Cayley.LowLevels.Level1 Ob using (S₀ ; conj ; isFunctor ; CompPathE)
open import Cayley.Collage.Glue
open import Cayley.Collage.GlueEnds Ob using (tr-adj)
open import Cayley.LowLevels.GlueCompositionLaws Ob using (Y ; Φ ; C ; D ; Ψ ; tr-S₀-sym-ua)

ap₂ : {A : Set ℓ} {B : Set ℓ'} {E : Set ℓ''} (g : A → B → E)
      {a a' : A} {b b' : B} → a ≡ a' → b ≡ b' → g a b ≡ g a' b'
ap₂ g refl refl = refl

post∙ : {A : Set ℓ} {x y z : A} (r : y ≡ z) → (x ≡ y) ≃ (x ≡ z)
post∙ refl = ≃-refl

module _ {H K : Graph} (F : GMap H K) where

  open GlueSHP (Φ F) (C F) (D F)

  W : Set
  W = Σ (Y F) (Φ F)

  -- The normal-form section of the composition law at the collage.
  sec : N → (p : hProp) → S₀ (GIG F p)
  sec n' p = inv (Ψ F p) (fst GlueE n' p)

  module _ (m : Comp H) (n : Comp K) where

    -- The fixed ends, transported back to the collage (explicit).
    μ̂ : Comp (GIG F ⊤ₚ)
    μ̂ = conj (λ a b → ≃-sym (GI-⊤ (F a b))) m

    ν̂ : Comp (GIG F ⊥ₚ)
    ν̂ = conj (λ a b → ≃-sym (GI-⊥ (F a b))) n

    cₙ : (y : Y F) → C F y
    cₙ (a , b , c , y₁ , y₂) = n a b c y₁ y₂

    --------------------------------------------------------------------
    -- C1: functoriality, at all total elements.

    Lw : W → Set
    Lw ((a , b , c , y₁ , y₂) , e₁ , e₂) = F a c (m a b c (fst e₁) (fst e₂)) ≡ n a b c y₁ y₂

    ψ-of : isFunctor F m n → (w : W) → Lw w
    ψ-of φ ((a , b , c , y₁ , y₂) , (x₁ , w₁) , (x₂ , w₂)) =
      φ a b c x₁ x₂ ∙ ap₂ (n a b c) w₁ w₂

    private
      bwd1 : ((w : W) → Lw w) → isFunctor F m n
      bwd1 ψ a b c g f = ψ ((a , b , c , F b c g , F a b f) , (g , refl) , (f , refl))

      lem1 : (ψ : (w : W) → Lw w) (a b c : Ob) (x₁ : H b c) (x₂ : H a b)
             {y₁ : K b c} {y₂ : K a b} (w₁ : F b c x₁ ≡ y₁) (w₂ : F a b x₂ ≡ y₂)
           → ψ-of (bwd1 ψ) ((a , b , c , y₁ , y₂) , (x₁ , w₁) , (x₂ , w₂))
           ≡ ψ ((a , b , c , y₁ , y₂) , (x₁ , w₁) , (x₂ , w₂))
      lem1 ψ a b c x₁ x₂ refl refl = ∙-unitʳ _

    C1 : isFunctor F m n ≃ ((w : W) → Lw w)
    C1 = ψ-of
       , qinv→isEquiv bwd1
           (λ φ → funext λ a → funext λ b → funext λ c → funext λ g → funext λ f →
                    ∙-unitʳ (φ a b c g f))
           (λ ψ → funext λ { ((a , b , c , y₁ , y₂) , (x₁ , w₁) , (x₂ , w₂)) →
                    lem1 ψ a b c x₁ x₂ w₁ w₂ })

    --------------------------------------------------------------------
    -- C2: fibre data with prescribed domain component.

    Xw : W → Set
    Xw ((a , b , c , _ , _) , _) = H a c

    Pw : (w : W) → Xw w → Set
    Pw ((a , b , c , y₁ , y₂) , _) x = F a c x ≡ n a b c y₁ y₂

    Mw : (w : W) → Xw w
    Mw ((a , b , c , _ , _) , e₁ , e₂) = m a b c (fst e₁) (fst e₂)

    Fw : W → Set
    Fw w = Σ (Xw w) (Pw w)

    C2 : ((w : W) → Lw w) ≃ Σ ((w : W) → Fw w) (λ d → (w : W) → fst (d w) ≡ Mw w)
    C2 = Π-fib (λ w → ≃-sym (Σ-singl-l {P = Pw w} (Mw w)))
       ● ( (λ k → (λ w → fst (k w) , snd (snd (k w))) , (λ w → fst (snd (k w))))
         , qinv→isEquiv (λ { (d , r) w → fst (d w) , r w , snd (d w) })
                        (λ _ → refl) (λ _ → refl))

    --------------------------------------------------------------------
    -- C3, C4: the end conditions at ⊤ and ⊥, for an arbitrary codomain
    -- part c'.

    Fwc : ((y : Y F) → C F y) → W → Set
    Fwc c' ((a , b , c , y₁ , y₂) , _) = fib (F a c) (c' (a , b , c , y₁ , y₂))

    secT : (c' : (y : Y F) → C F y) → ((w : W) → Fwc c' w)
         → Comp (GIG F ⊤ₚ)
    secT c' d a b c w₁ w₂ =
      c' (a , b , c , fst w₁ , fst w₂) , λ π → d ((a , b , c , fst w₁ , fst w₂) , snd w₁ π , snd w₂ π)

    secB : (c' : (y : Y F) → C F y) → ((w : W) → Fwc c' w)
         → Comp (GIG F ⊥ₚ)
    secB c' d a b c w₁ w₂ =
      c' (a , b , c , fst w₁ , fst w₂) , λ π → d ((a , b , c , fst w₁ , fst w₂) , snd w₁ π , snd w₂ π)

    TopCond : (c' : (y : Y F) → C F y) → ((w : W) → Fwc c' w) → Set
    TopCond c' d = (a b c : Ob) (w₁ : GI (F b c) ⊤ₚ) (w₂ : GI (F a b) ⊤ₚ)
                 → secT c' d a b c w₁ w₂ ≡ μ̂ a b c w₁ w₂

    BotCond : (c' : (y : Y F) → C F y) → ((w : W) → Fwc c' w) → Set
    BotCond c' d = (a b c : Ob) (w₁ : GI (F b c) ⊥ₚ) (w₂ : GI (F a b) ⊥ₚ)
                 → secB c' d a b c w₁ w₂ ≡ ν̂ a b c w₁ w₂

    C3 : Σ ((w : W) → Fw w) (λ d → (w : W) → fst (d w) ≡ Mw w)
       ≃ Σ ((w : W) → Fw w) (TopCond cₙ)
    C3 = Σ-fib (λ d →
           ( (λ r a b c w₁ w₂ → r ((a , b , c , fst w₁ , fst w₂) , snd w₁ tt , snd w₂ tt))
           , qinv→isEquiv
               (λ { r' ((a , b , c , y₁ , y₂) , e₁ , e₂) → r' a b c (y₁ , λ _ → e₁) (y₂ , λ _ → e₂) })
               (λ _ → refl) (λ _ → refl))
         ● Π-fib (λ a → Π-fib (λ b → Π-fib (λ c → Π-fib (λ w₁ → Π-fib (λ w₂ →
             ≃-sym (apE (GI-⊤ (F a c)))))))))

    private
      ΠE : (y : Y F) {A : Set} → ((u : ⊥ → Φ F y) → A) ≃ A
      ΠE y = (λ k → k ⊥-elim)
           , qinv→isEquiv (λ a _ → a)
               (λ k → funext (λ u → ap k (funext (λ ()))))
               (λ _ → refl)

    BotE : (c' : (y : Y F) → C F y) (d : (w : W) → Fwc c' w)
         → (c' ≡ cₙ) ≃ BotCond c' d
    BotE c' d =
        happlyE
      ● Π-fib (λ y → ≃-sym (ΠE y))
      ● ( (λ r a b c w₁ w₂ → r (a , b , c , fst w₁ , fst w₂) (λ π → snd w₁ π , snd w₂ π))
        , qinv→isEquiv
            (λ { r' (a , b , c , y₁ , y₂) u →
                 r' a b c (y₁ , λ π → fst (u π)) (y₂ , λ π → snd (u π)) })
            (λ _ → refl) (λ _ → refl))
      ● Π-fib (λ a → Π-fib (λ b → Π-fib (λ c → Π-fib (λ w₁ → Π-fib (λ w₂ →
          ≃-sym (apE (GI-⊥ (F a c))))))))

    C4 : Σ ((w : W) → Fw w) (TopCond cₙ)
       ≃ Σ ((y : Y F) → C F y) (λ c' →
           Σ (Σ ((w : W) → Fwc c' w) (TopCond c')) (λ dt → BotCond c' (fst dt)))
    C4 = ≃-sym (Σ-singl-l {P = λ c' → Σ ((w : W) → Fwc c' w) (TopCond c')} cₙ)
       ● Σ-fib (λ c' →
           ( (λ { (q , d , t) → d , t , q })
           , qinv→isEquiv (λ { (d , t , q) → q , d , t }) (λ _ → refl) (λ _ → refl))
         ● ( (λ { (d , t , q) → (d , t) , q })
           , qinv→isEquiv (λ { ((d , t) , q) → d , t , q }) (λ _ → refl) (λ _ → refl))
         ● Σ-fib (λ dt → BotE c' (fst dt)))

    --------------------------------------------------------------------
    -- C5, C6, C7: to normal data, to sections, to homs.

    C5 : Σ ((y : Y F) → C F y) (λ c' →
           Σ (Σ ((w : W) → Fwc c' w) (TopCond c')) (λ dt → BotCond c' (fst dt)))
       ≃ Σ N (λ n' → (sec n' ⊤ₚ ≡ lift μ̂) × (sec n' ⊥ₚ ≡ lift ν̂))
    C5 = ( (λ { (c' , (d , t) , b) → (c' , λ y e → d (y , e)) , t , b })
         , qinv→isEquiv (λ { ((c' , d') , t , b) → c' , (( λ w → d' (fst w) (snd w)) , t) , b })
                        (λ _ → refl) (λ _ → refl))
       ● Σ-fib (λ n' → ×-equiv (≃-sym (lift-pathE ● CompPathE))
                               (≃-sym (lift-pathE ● CompPathE)))

    C6 : Σ N (λ n' → (sec n' ⊤ₚ ≡ lift μ̂) × (sec n' ⊥ₚ ≡ lift ν̂))
       ≃ Σ ((p : hProp) → S₀ (GIG F p)) (λ σ → (σ ⊤ₚ ≡ lift μ̂) × (σ ⊥ₚ ≡ lift ν̂))
    C6 = Σ-base (GlueE ● ≃-sym (Π-fib (Ψ F)))
                (λ σ → (σ ⊤ₚ ≡ lift μ̂) × (σ ⊥ₚ ≡ lift ν̂))

    endA⊤ : (σ : (p : hProp) → S₀ (GIG F p))
          → (tr S₀ (GIG-⊤ F) (σ ⊤ₚ) ≡ lift m) ≃ (σ ⊤ₚ ≡ lift μ̂)
    endA⊤ σ = tr-adj S₀ (GIG-⊤ F) (σ ⊤ₚ) (lift m)
            ● post∙ (tr-S₀-sym-ua (λ a b → GI-⊤ (F a b)) m)

    endA⊥ : (σ : (p : hProp) → S₀ (GIG F p))
          → (tr S₀ (GIG-⊥ F) (σ ⊥ₚ) ≡ lift n) ≃ (σ ⊥ₚ ≡ lift ν̂)
    endA⊥ σ = tr-adj S₀ (GIG-⊥ F) (σ ⊥ₚ) (lift n)
            ● post∙ (tr-S₀-sym-ua (λ a b → GI-⊥ (F a b)) n)

    C7 : Σ ((p : hProp) → S₀ (GIG F p)) (λ σ → (σ ⊤ₚ ≡ lift μ̂) × (σ ⊥ₚ ≡ lift ν̂))
       ≃ Hom S₀ F (lift m) (lift n)
    C7 = Σ-fib (λ σ → ×-equiv (≃-sym (endA⊤ σ)) (≃-sym (endA⊥ σ)))

    -- The base equivalence.
    ΘInv : isFunctor F m n ≃ Hom S₀ F (lift m) (lift n)
    ΘInv = C1 ● C2 ● C3 ● C4 ● C5 ● C6 ● C7

    -- The section of the hom associated to φ is the explicit normal form.
    nφ : isFunctor F m n → N
    nφ φ = cₙ , λ y e → Mw (y , e) , ψ-of φ (y , e)

    ΘInv-σ : (φ : isFunctor F m n) → fst (fst ΘInv φ) ≡ sec (nφ φ)
    ΘInv-σ φ = refl
