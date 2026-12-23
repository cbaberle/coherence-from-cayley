{-# OPTIONS --without-K #-}

------------------------------------------------------------------------
-- The core lemma at level 2: along any map of graphs, homomorphisms between
-- associators are fillers of the hexagon.
--
-- An associator is a second layer over a composition law, so its
-- homomorphisms are dependent homs (Collage.HomSigma) over a homomorphism of
-- composition laws, which Level2.Base makes explicit.
--
-- Over the explicit hom ΘInv φ (normal-form composition law with
-- functoriality witness φ), the dependent homs of associators from α to α'
-- are the fillers of the hexagon Hex' (CoreA3): the image of α and the
-- associator α' agree, up to the two composite witnesses built from φ.
------------------------------------------------------------------------

module Cayley.LowLevels.Level2.CoreLemma (Ob : Set) where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences
open import Cayley.Collage.Base
open import Cayley.Recursion.Structures Ob
open import Cayley.Collage.HomSigma Ob using (HomD)
open import Cayley.LowLevels.Level1 Ob using (S₀ ; isFunctor ; CompPathE ; Assoc)
open import Cayley.LowLevels.Level2.Explicit Ob using (AssocFam)
open import Cayley.LowLevels.Level2.AssociatorTransport Ob using (actA ; tr-Assoc ; apL ; apR ; q' ; tr-AssocFam-lift)
open import Cayley.Collage.Glue
open import Cayley.LowLevels.GlueCompositionLaws Ob using (tr-S₀-sym-ua)
open import Cayley.LowLevels.Level2.Base Ob
open import Cayley.LowLevels.Level2.GlueAssociators Ob

-- Paths of associators are pointwise.
AssocPathE : {G : Graph} {c : Comp G} {β β' : Assoc c}
           → (β ≡ β') ≃ ((a b d : Ob) (g : G b d) (f : G a b) (x : Ob) (h : G x a)
                          → β a b d g f x h ≡ β' a b d g f x h)
AssocPathE = happlyE ● Π-fib (λ a → happlyE ● Π-fib (λ b → happlyE ● Π-fib (λ d →
             happlyE ● Π-fib (λ g → happlyE ● Π-fib (λ f → happlyE ● Π-fib (λ x → happlyE))))))

ap-const : {A : Set ℓ} {B : Set ℓ'} (b : B) {x y : A} (p : x ≡ y) → ap (λ _ → b) p ≡ refl
ap-const b refl = refl

-- The inverse-ε paths of the ⊥-end of a collage are trivial.
εGI⊥ : {X Y' : Set} (f : X → Y') (y : Y') → inv-ε (GI-⊥ f) y ≡ refl
εGI⊥ f y = ∙-unitʳ _ ∙ sym (ap-∘ (λ v → y , v) fst (funext (λ ()))) ∙ ap-const y (funext (λ ()))

module _ {H K : Graph} (F : GMap H K) (m : Comp H) (n : Comp K)
         (φ : isFunctor F m n) (α : Assoc m) (α' : Assoc n) where

  private
    n' = nφ F m n φ
    σ = sec F n'

  open Sides F n'

  private
    to : {a b : Ob} → GI (F a b) ⊤ₚ → H a b
    to {a} {b} = fst (GI-⊤ (F a b))

    μh = μ̂ F m n
    νh = ν̂ F m n

    τ̂ : Assoc μh
    τ̂ = actA (λ a b → ≃-sym (GI-⊤ (F a b))) m α

    τ̂' : Assoc νh
    τ̂' = actA (λ a b → ≃-sym (GI-⊥ (F a b))) n α'

    -- The end paths of the explicit hom, pointwise and whole.
    topPt : (a b c : Ob) (w₁ : GI (F b c) ⊤ₚ) (w₂ : GI (F a b) ⊤ₚ)
          → lower (σ ⊤ₚ) a b c w₁ w₂ ≡ μh a b c w₁ w₂
    topPt a b c w₁ w₂ = inv (apE (GI-⊤ (F a c))) refl

    botPt : (a b c : Ob) (w₁ : GI (F b c) ⊥ₚ) (w₂ : GI (F a b) ⊥ₚ)
          → lower (σ ⊥ₚ) a b c w₁ w₂ ≡ νh a b c w₁ w₂
    botPt a b c w₁ w₂ = inv (apE (GI-⊥ (F a c))) refl

    Q⊤' : lower (σ ⊤ₚ) ≡ μh
    Q⊤' = inv CompPathE topPt

    Q⊥' : lower (σ ⊥ₚ) ≡ νh
    Q⊥' = inv CompPathE botPt

    Q⊤ : σ ⊤ₚ ≡ lift μh
    Q⊤ = inv (lift-pathE ● CompPathE) topPt

    Q⊥ : σ ⊥ₚ ≡ lift νh
    Q⊥ = inv (lift-pathE ● CompPathE) botPt

  -- The explicit hom has these components, definitionally.
  ΘInv-β : fst (ΘInv F m n) φ ≡ (σ , inv (endA⊤ F m n σ) Q⊤ , inv (endA⊥ F m n σ) Q⊥)
  ΘInv-β = refl

  ----------------------------------------------------------------------
  -- E1: the end conditions, as plain transports at the collage.

  E1 : HomD AssocFam F (fst (ΘInv F m n) φ) (lift α) (lift α')
     ≃ Σ ((p : hProp) → AssocFam (GIG F p) (σ p))
         (λ τ → (tr (AssocFam (GIG F ⊤ₚ)) Q⊤ (τ ⊤ₚ) ≡ lift τ̂)
              × (tr (AssocFam (GIG F ⊥ₚ)) Q⊥ (τ ⊥ₚ) ≡ lift τ̂'))
  E1 = Σ-fib (λ τ → ×-equiv
         (endD AssocFam (GIG-⊤ F) (tr-S₀-sym-ua (λ a b → GI-⊤ (F a b)) m) Q⊤ (τ ⊤ₚ) (lift α)
          ● post∙ (tr-Assoc-sym-ua (λ a b → GI-⊤ (F a b)) m α))
         (endD AssocFam (GIG-⊥ F) (tr-S₀-sym-ua (λ a b → GI-⊥ (F a b)) n) Q⊥ (τ ⊥ₚ) (lift α')
          ● post∙ (tr-Assoc-sym-ua (λ a b → GI-⊥ (F a b)) n α')))

  ----------------------------------------------------------------------
  -- Pointwise analysis at ⊤: apply the domain projection.

  private
    cong∙ : {A : Set ℓ} {a b c : A} {p p' : a ≡ b} {q q' : b ≡ c}
          → p ≡ p' → q ≡ q' → p ∙ q ≡ p' ∙ q'
    cong∙ refl refl = refl

    qε⊤ : (a b d : Ob) (g : GI (F b d) ⊤ₚ) (f : GI (F a b) ⊤ₚ)
        → q' Q⊤' a b d g f ≡ topPt a b d g f
    qε⊤ a b d g f = happly (happly (happly (happly (happly (inv-ε CompPathE topPt) a) b) d) g) f

    triv⊤ : (x a d : Ob) (u : GI (F a d) ⊤ₚ) (h : GI (F x a) ⊤ₚ)
          → ap to (q' Q⊤' x a d u h) ≡ refl
    triv⊤ x a d u h = ap (ap to) (qε⊤ x a d u h) ∙ inv-ε (apE (GI-⊤ (F x d))) refl

    Ltriv⊤ : (a b d : Ob) (g : GI (F b d) ⊤ₚ) (f : GI (F a b) ⊤ₚ) (x : Ob) (h : GI (F x a) ⊤ₚ)
           → ap to (ap (λ c → c x a d (c a b d g f) h) Q⊤') ≡ refl
    Ltriv⊤ a b d g f x h =
        ap (ap to) (apL Q⊤' a b d g f x h)
      ∙ ap-∙ to (ap (λ u → lower (σ ⊤ₚ) x a d u h) (q' Q⊤' a b d g f))
                (q' Q⊤' x a d (μh a b d g f) h)
      ∙ cong∙ ( sym (ap-∘ (λ u → lower (σ ⊤ₚ) x a d u h) to (q' Q⊤' a b d g f))
              ∙ ap-∘ to (λ z → m x a d z (to h)) (q' Q⊤' a b d g f)
              ∙ ap (ap (λ z → m x a d z (to h))) (triv⊤ a b d g f))
              (triv⊤ x a d (μh a b d g f) h)

    Ctriv⊤ : (a b d : Ob) (g : GI (F b d) ⊤ₚ) (f : GI (F a b) ⊤ₚ) (x : Ob) (h : GI (F x a) ⊤ₚ)
           → ap to (ap (λ c → c x b d g (c x a b f h)) Q⊤') ≡ refl
    Ctriv⊤ a b d g f x h =
        ap (ap to) (apR Q⊤' a b d g f x h)
      ∙ ap-∙ to (ap (λ u → lower (σ ⊤ₚ) x b d g u) (q' Q⊤' x a b f h))
                (q' Q⊤' x b d g (μh x a b f h))
      ∙ cong∙ ( sym (ap-∘ (λ u → lower (σ ⊤ₚ) x b d g u) to (q' Q⊤' x a b f h))
              ∙ ap-∘ to (λ z → m x b d (to g) z) (q' Q⊤' x a b f h)
              ∙ ap (ap (λ z → m x b d (to g) z)) (triv⊤ x a b f h))
              (triv⊤ x b d g (μh x a b f h))

    L⊤ : (β : Assoc (lower (σ ⊤ₚ)))
         (a b d : Ob) (g : GI (F b d) ⊤ₚ) (f : GI (F a b) ⊤ₚ) (x : Ob) (h : GI (F x a) ⊤ₚ)
       → ap to (tr Assoc Q⊤' β a b d g f x h) ≡ ap to (β a b d g f x h)
    L⊤ β a b d g f x h =
        ap (ap to) (tr-Assoc Q⊤' β a b d g f x h)
      ∙ ap-∙ to (sym (ap (λ c → c x a d (c a b d g f) h) Q⊤'))
                (β a b d g f x h ∙ ap (λ c → c x b d g (c x a b f h)) Q⊤')
      ∙ cong∙ (ap-sym to (ap (λ c → c x a d (c a b d g f) h) Q⊤') ∙ ap sym (Ltriv⊤ a b d g f x h))
              ( ap-∙ to (β a b d g f x h) (ap (λ c → c x b d g (c x a b f h)) Q⊤')
              ∙ cong∙ {p = ap to (β a b d g f x h)} refl (Ctriv⊤ a b d g f x h))
      ∙ ∙-unitʳ (ap to (β a b d g f x h))

    R⊤ : (a b d : Ob) (g : GI (F b d) ⊤ₚ) (f : GI (F a b) ⊤ₚ) (x : Ob) (h : GI (F x a) ⊤ₚ)
       → ap to (τ̂ a b d g f x h) ≡ α a b d (to g) (to f) x (to h)
    R⊤ a b d g f x h =
        ap-∙ to (ap (inv (GI-⊤ (F x d))) (α a b d (to g) (to f) x (to h))) refl
      ∙ ∙-unitʳ _
      ∙ sym (ap-∘ (inv (GI-⊤ (F x d))) to (α a b d (to g) (to f) x (to h)))
      ∙ ap-id (α a b d (to g) (to f) x (to h))

  Top⊤ : Assoc (lower (σ ⊤ₚ)) → Set
  Top⊤ β = (a b d : Ob) (g : GI (F b d) ⊤ₚ) (f : GI (F a b) ⊤ₚ) (x : Ob) (h : GI (F x a) ⊤ₚ)
         → ap to (β a b d g f x h) ≡ α a b d (to g) (to f) x (to h)

  E2⊤ : (β : Assoc (lower (σ ⊤ₚ)))
      → (tr (AssocFam (GIG F ⊤ₚ)) Q⊤ (lift β) ≡ lift τ̂) ≃ Top⊤ β
  E2⊤ β =
      pre∙ (sym (tr-AssocFam-lift Q⊤ β))
    ● lift-pathE
    ● pre∙ (ap (λ Z → tr Assoc Z β) (sym (inv-ε lift-pathE Q⊤')))
    ● AssocPathE {c = μh}
    ● Π-fib (λ a → Π-fib (λ b → Π-fib (λ d → Π-fib (λ g → Π-fib (λ f → Π-fib (λ x → Π-fib (λ h →
        apE (apE (GI-⊤ (F x d))) ● pre∙ (sym (L⊤ β a b d g f x h)) ● post∙ (R⊤ a b d g f x h))))))))

  ----------------------------------------------------------------------
  -- Pointwise analysis at ⊥: apply the codomain projection.

  private
    bt : {a b : Ob} → GI (F a b) ⊥ₚ → K a b
    bt {a} {b} = fst (GI-⊥ (F a b))

    qε⊥ : (a b d : Ob) (g : GI (F b d) ⊥ₚ) (f : GI (F a b) ⊥ₚ)
        → q' Q⊥' a b d g f ≡ botPt a b d g f
    qε⊥ a b d g f = happly (happly (happly (happly (happly (inv-ε CompPathE botPt) a) b) d) g) f

    triv⊥ : (x a d : Ob) (u : GI (F a d) ⊥ₚ) (h : GI (F x a) ⊥ₚ)
          → ap bt (q' Q⊥' x a d u h) ≡ refl
    triv⊥ x a d u h = ap (ap bt) (qε⊥ x a d u h) ∙ inv-ε (apE (GI-⊥ (F x d))) refl

    Ltriv⊥ : (a b d : Ob) (g : GI (F b d) ⊥ₚ) (f : GI (F a b) ⊥ₚ) (x : Ob) (h : GI (F x a) ⊥ₚ)
           → ap bt (ap (λ c → c x a d (c a b d g f) h) Q⊥') ≡ refl
    Ltriv⊥ a b d g f x h =
        ap (ap bt) (apL Q⊥' a b d g f x h)
      ∙ ap-∙ bt (ap (λ u → lower (σ ⊥ₚ) x a d u h) (q' Q⊥' a b d g f))
                (q' Q⊥' x a d (νh a b d g f) h)
      ∙ cong∙ ( sym (ap-∘ (λ u → lower (σ ⊥ₚ) x a d u h) bt (q' Q⊥' a b d g f))
              ∙ ap-∘ bt (λ z → n x a d z (bt h)) (q' Q⊥' a b d g f)
              ∙ ap (ap (λ z → n x a d z (bt h))) (triv⊥ a b d g f))
              (triv⊥ x a d (νh a b d g f) h)

    Ctriv⊥ : (a b d : Ob) (g : GI (F b d) ⊥ₚ) (f : GI (F a b) ⊥ₚ) (x : Ob) (h : GI (F x a) ⊥ₚ)
           → ap bt (ap (λ c → c x b d g (c x a b f h)) Q⊥') ≡ refl
    Ctriv⊥ a b d g f x h =
        ap (ap bt) (apR Q⊥' a b d g f x h)
      ∙ ap-∙ bt (ap (λ u → lower (σ ⊥ₚ) x b d g u) (q' Q⊥' x a b f h))
                (q' Q⊥' x b d g (νh x a b f h))
      ∙ cong∙ ( sym (ap-∘ (λ u → lower (σ ⊥ₚ) x b d g u) bt (q' Q⊥' x a b f h))
              ∙ ap-∘ bt (λ z → n x b d (bt g) z) (q' Q⊥' x a b f h)
              ∙ ap (ap (λ z → n x b d (bt g) z)) (triv⊥ x a b f h))
              (triv⊥ x b d g (νh x a b f h))

    L⊥ : (β : Assoc (lower (σ ⊥ₚ)))
         (a b d : Ob) (g : GI (F b d) ⊥ₚ) (f : GI (F a b) ⊥ₚ) (x : Ob) (h : GI (F x a) ⊥ₚ)
       → ap bt (tr Assoc Q⊥' β a b d g f x h) ≡ ap bt (β a b d g f x h)
    L⊥ β a b d g f x h =
        ap (ap bt) (tr-Assoc Q⊥' β a b d g f x h)
      ∙ ap-∙ bt (sym (ap (λ c → c x a d (c a b d g f) h) Q⊥'))
                (β a b d g f x h ∙ ap (λ c → c x b d g (c x a b f h)) Q⊥')
      ∙ cong∙ (ap-sym bt (ap (λ c → c x a d (c a b d g f) h) Q⊥') ∙ ap sym (Ltriv⊥ a b d g f x h))
              ( ap-∙ bt (β a b d g f x h) (ap (λ c → c x b d g (c x a b f h)) Q⊥')
              ∙ cong∙ {p = ap bt (β a b d g f x h)} refl (Ctriv⊥ a b d g f x h))
      ∙ ∙-unitʳ (ap bt (β a b d g f x h))

    R⊥ : (a b d : Ob) (g : GI (F b d) ⊥ₚ) (f : GI (F a b) ⊥ₚ) (x : Ob) (h : GI (F x a) ⊥ₚ)
       → ap bt (τ̂' a b d g f x h) ≡ α' a b d (bt g) (bt f) x (bt h)
    R⊥ a b d g f x h =
        ap (ap bt)
           (cong∙ (ap (ap (λ u → inv (GI-⊥ (F x d)) (n x a d u (bt h))))
                      (εGI⊥ (F a d) (n a b d (bt g) (bt f))))
                  (cong∙ {p = ap (inv (GI-⊥ (F x d))) (α' a b d (bt g) (bt f) x (bt h))} refl
                         (ap sym (ap (ap (λ u → inv (GI-⊥ (F x d)) (n x b d (bt g) u)))
                                     (εGI⊥ (F x b) (n x a b (bt f) (bt h)))))))
      ∙ ap-∙ bt (ap (inv (GI-⊥ (F x d))) (α' a b d (bt g) (bt f) x (bt h))) refl
      ∙ ∙-unitʳ _
      ∙ sym (ap-∘ (inv (GI-⊥ (F x d))) bt (α' a b d (bt g) (bt f) x (bt h)))
      ∙ ap-id (α' a b d (bt g) (bt f) x (bt h))

  Bot⊥ : Assoc (lower (σ ⊥ₚ)) → Set
  Bot⊥ β = (a b d : Ob) (g : GI (F b d) ⊥ₚ) (f : GI (F a b) ⊥ₚ) (x : Ob) (h : GI (F x a) ⊥ₚ)
         → ap bt (β a b d g f x h) ≡ α' a b d (bt g) (bt f) x (bt h)

  E2⊥ : (β : Assoc (lower (σ ⊥ₚ)))
      → (tr (AssocFam (GIG F ⊥ₚ)) Q⊥ (lift β) ≡ lift τ̂') ≃ Bot⊥ β
  E2⊥ β =
      pre∙ (sym (tr-AssocFam-lift Q⊥ β))
    ● lift-pathE
    ● pre∙ (ap (λ Z → tr Assoc Z β) (sym (inv-ε lift-pathE Q⊥')))
    ● AssocPathE {c = νh}
    ● Π-fib (λ a → Π-fib (λ b → Π-fib (λ d → Π-fib (λ g → Π-fib (λ f → Π-fib (λ x → Π-fib (λ h →
        apE (apE (GI-⊥ (F x d))) ● pre∙ (sym (L⊥ β a b d g f x h)) ● post∙ (R⊥ a b d g f x h))))))))

  E2 : Σ ((p : hProp) → AssocFam (GIG F p) (σ p))
         (λ τ → (tr (AssocFam (GIG F ⊤ₚ)) Q⊤ (τ ⊤ₚ) ≡ lift τ̂)
              × (tr (AssocFam (GIG F ⊥ₚ)) Q⊥ (τ ⊥ₚ) ≡ lift τ̂'))
     ≃ Σ ((p : hProp) → AssocFam (GIG F p) (σ p))
         (λ τ → Top⊤ (lower (τ ⊤ₚ)) × Bot⊥ (lower (τ ⊥ₚ)))
  E2 = Σ-fib (λ τ → ×-equiv (E2⊤ (lower (τ ⊤ₚ))) (E2⊥ (lower (τ ⊥ₚ))))

  ----------------------------------------------------------------------
  -- E3: associator sections in normal form (the identity-glue type).

  N' : Set
  N' = GlueSHP.N (Φ₃ F) C' D'

  Ξ : N' ≃ ((p : hProp) → AssocFam (GIG F p) (σ p))
  Ξ = IdE ● ≃-sym curryE ● Π-fib (λ p → liftE)

  βν : N' → (p : hProp) → Assoc (lower (σ p))
  βν ν p = lower (fst Ξ ν p)

  E3 : Σ ((p : hProp) → AssocFam (GIG F p) (σ p))
         (λ τ → Top⊤ (lower (τ ⊤ₚ)) × Bot⊥ (lower (τ ⊥ₚ)))
     ≃ Σ N' (λ ν → Top⊤ (βν ν ⊤ₚ) × Bot⊥ (βν ν ⊥ₚ))
  E3 = ≃-sym (Σ-base Ξ (λ τ → Top⊤ (lower (τ ⊤ₚ)) × Bot⊥ (lower (τ ⊥ₚ))))

  ----------------------------------------------------------------------
  -- E4⊥: the ⊥-end condition says the codomain part is α'.

  c'₀ : (y : Y₃ F) → C' y
  c'₀ (a , b , d , x , yg , yf , yh) = α' a b d yg yf x yh

  private
    BotA : ((y : Y₃ F) → C' y) → Set
    BotA c' = (a b d : Ob) (g : GI (F b d) ⊥ₚ) (f : GI (F a b) ⊥ₚ) (x : Ob) (h : GI (F x a) ⊥ₚ)
            → c' (a , b , d , x , fst g , fst f , fst h) ≡ α' a b d (fst g) (fst f) x (fst h)

    BotB : ((y : Y₃ F) → C' y) → Set
    BotB c' = (a b d : Ob) (yg : K b d) (yf : K a b) (x : Ob) (yh : K x a)
            → c' (a , b , d , x , yg , yf , yh) ≡ α' a b d yg yf x yh

    BotAB : (c' : (y : Y₃ F) → C' y) → BotA c' ≃ BotB c'
    BotAB c' =
      Π-fib λ a → Π-fib λ b → Π-fib λ d →
          Π-base (≃-sym (GI-⊥ (F b d)))
                 (λ g → (f : GI (F a b) ⊥ₚ) (x : Ob) (h : GI (F x a) ⊥ₚ)
                      → c' (a , b , d , x , fst g , fst f , fst h) ≡ α' a b d (fst g) (fst f) x (fst h))
        ● Π-fib λ yg →
          Π-base (≃-sym (GI-⊥ (F a b)))
                 (λ f → (x : Ob) (h : GI (F x a) ⊥ₚ)
                      → c' (a , b , d , x , yg , fst f , fst h) ≡ α' a b d yg (fst f) x (fst h))
        ● Π-fib λ yf → Π-fib λ x →
          Π-base (≃-sym (GI-⊥ (F x a)))
                 (λ h → c' (a , b , d , x , yg , yf , fst h) ≡ α' a b d yg yf x (fst h))

    BotC : (c' : (y : Y₃ F) → C' y) → BotB c' ≃ (c' ≡ c'₀)
    BotC c' =
        ( (λ k → λ { (a , b , d , x , yg , yf , yh) → k a b d yg yf x yh })
        , qinv→isEquiv (λ k a b d yg yf x yh → k (a , b , d , x , yg , yf , yh))
                       (λ _ → refl) (λ _ → refl))
      ● ≃-sym happlyE

  E4⊥ : (ν : N') → Bot⊥ (βν ν ⊥ₚ) ≃ (fst ν ≡ c'₀)
  E4⊥ ν =
      Π-fib (λ a → Π-fib (λ b → Π-fib (λ d → Π-fib (λ g → Π-fib (λ f → Π-fib (λ x → Π-fib (λ h →
        pre∙ (sym (ap-fst-Σ≡ _)))))))))
    ● BotAB (fst ν)
    ● BotC (fst ν)

  ----------------------------------------------------------------------
  -- E4⊤: the ⊤-end condition, on total elements.

  T : (c' : (y : Y₃ F) → C' y) (y : Y₃ F) (e : Φ₃ F y) → D' y (c' y) e → Set
  T c' (a , b , d , x , yg , yf , yh) (eg , ef , eh) p =
    trfib (F x d) (c' (a , b , d , x , yg , yf , yh)) (snd nL (a , b , d , x , yg , yf , yh) (eg , ef , eh))
      ∙ ap fst p
    ≡ α a b d (fst eg) (fst ef) x (fst eh)

  TopY : (c' : (y : Y₃ F) → C' y) → ((y : Y₃ F) (e : Φ₃ F y) → D' y (c' y) e) → Set
  TopY c' d' = (y : Y₃ F) (e : Φ₃ F y) → T c' y e (d' y e)

  E4⊤ : (ν : N') → Top⊤ (βν ν ⊤ₚ) ≃ TopY (fst ν) (snd ν)
  E4⊤ ν =
      Π-fib (λ a → Π-fib (λ b → Π-fib (λ d → Π-fib (λ g → Π-fib (λ f → Π-fib (λ x → Π-fib (λ h →
        pre∙ (sym (apTo-Σ≡ (F x d) (fst ν (a , b , d , x , fst g , fst f , fst h))
                (λ π → snd nL (a , b , d , x , fst g , fst f , fst h) (snd g π , snd f π , snd h π))
                (λ π → snd nR (a , b , d , x , fst g , fst f , fst h) (snd g π , snd f π , snd h π))
                (λ π → snd ν (a , b , d , x , fst g , fst f , fst h) (snd g π , snd f π , snd h π)))))))))))
    ● ( (λ k → λ { (a , b , d , x , yg , yf , yh) (eg , ef , eh) →
                     k a b d (yg , λ _ → eg) (yf , λ _ → ef) x (yh , λ _ → eh) })
      , qinv→isEquiv (λ k a b d g f x h → k (a , b , d , x , fst g , fst f , fst h) (snd g tt , snd f tt , snd h tt))
                     (λ _ → refl) (λ _ → refl))

  ----------------------------------------------------------------------
  -- E5: contract the codomain part to α', solve the fibre part pointwise,
  -- and reindex to canonical points.

  Hx : (y : Y₃ F) (e : Φ₃ F y) → Set
  Hx (a , b , d , x , yg , yf , yh) (eg , ef , eh) =
      snd (snd nL (a , b , d , x , yg , yf , yh) (eg , ef , eh)) ∙ α' a b d yg yf x yh
    ≡ ap (F x d) (α a b d (fst eg) (fst ef) x (fst eh))
      ∙ snd (snd nR (a , b , d , x , yg , yf , yh) (eg , ef , eh))

  Pt : (y : Y₃ F) (e : Φ₃ F y) → Σ (D' y (c'₀ y) e) (T c'₀ y e) ≃ Hx y e
  Pt (a , b , d , x , yg , yf , yh) (eg , ef , eh) =
    FibPoint (F x d) (α' a b d yg yf x yh)
             (snd nL (a , b , d , x , yg , yf , yh) (eg , ef , eh))
             (snd nR (a , b , d , x , yg , yf , yh) (eg , ef , eh))
             (α a b d (fst eg) (fst ef) x (fst eh))

  -- The hexagon: the two composite functoriality witnesses, around the
  -- image of α and α' at the images of the arguments.
  Hex' : Set
  Hex' = (a b d x : Ob) (g : H b d) (f : H a b) (h : H x a)
       → (φ x a d (m a b d g f) h ∙ ap₂ (n x a d) (φ a b d g f ∙ ap₂ (n a b d) refl refl) refl)
           ∙ α' a b d (F b d g) (F a b f) x (F x a h)
       ≡ ap (F x d) (α a b d g f x h)
           ∙ (φ x b d g (m x a b f h) ∙ ap₂ (n x b d) refl (φ x a b f h ∙ ap₂ (n x a b) refl refl))

  private
    tot : {X Y' : Set} (f : X → Y') → X ≃ Σ Y' (fib f)
    tot f = (λ x → f x , x , refl)
          , qinv→isEquiv (λ z → fst (snd z)) (λ _ → refl) (λ { (y , x , refl) → refl })

    Dg : (a b d x : Ob) → Σ (K b d) (fib (F b d)) → Set
    Dg a b d x zg = (zf : Σ (K a b) (fib (F a b))) (zh : Σ (K x a) (fib (F x a)))
                  → Hx (a , b , d , x , fst zg , fst zf , fst zh) (snd zg , snd zf , snd zh)

    Reidx : ((y : Y₃ F) (e : Φ₃ F y) → Hx y e) ≃ Hex'
    Reidx =
        ( (λ k a b d x zg zf zh → k (a , b , d , x , fst zg , fst zf , fst zh) (snd zg , snd zf , snd zh))
        , qinv→isEquiv (λ k → λ { (a , b , d , x , yg , yf , yh) (eg , ef , eh) →
                                    k a b d x (yg , eg) (yf , ef) (yh , eh) })
                       (λ _ → refl) (λ _ → refl))
      ● Π-fib (λ a → Π-fib (λ b → Π-fib (λ d → Π-fib (λ x →
            Π-base (tot (F b d)) (Dg a b d x)
          ● Π-fib (λ g →
              Π-base (tot (F a b))
                     (λ zf → (zh : Σ (K x a) (fib (F x a)))
                           → Hx (a , b , d , x , F b d g , fst zf , fst zh) ((g , refl) , snd zf , snd zh))
            ● Π-fib (λ f →
                Π-base (tot (F x a))
                       (λ zh → Hx (a , b , d , x , F b d g , F a b f , fst zh) ((g , refl) , (f , refl) , snd zh))))))))

  E5 : Σ N' (λ ν → TopY (fst ν) (snd ν) × (fst ν ≡ c'₀)) ≃ Hex'
  E5 =
      ( (λ { ((c' , d') , t , q) → c' , q , d' , t })
      , qinv→isEquiv (λ { (c' , q , d' , t) → (c' , d') , t , q }) (λ _ → refl) (λ _ → refl))
    ● Σ-singl-l {P = λ c' → Σ ((y : Y₃ F) (e : Φ₃ F y) → D' y (c' y) e) (TopY c')} c'₀
    ● ( (λ { (d' , t) y e → d' y e , t y e })
      , qinv→isEquiv (λ k → (λ y e → fst (k y e)) , (λ y e → snd (k y e))) (λ _ → refl) (λ _ → refl))
    ● Π-fib (λ y → Π-fib (λ e → Pt y e))
    ● Reidx

  ----------------------------------------------------------------------
  -- The core lemma at level 2: over the explicit hom ΘInv φ, dependent
  -- homs of associators from α to α' are hexagon fillers.

  CoreA3 : HomD AssocFam F (fst (ΘInv F m n) φ) (lift α) (lift α') ≃ Hex'
  CoreA3 = E1 ● E2 ● E3 ● Σ-fib (λ ν → ×-equiv (E4⊤ ν) (E4⊥ ν)) ● E5

------------------------------------------------------------------------
-- Opaque copies of the explicit base equivalence and the core lemma.
-- Downstream (Level2.Correctness), only forward maps and the inverse laws of
-- ΘI are used, so the conversion checker never needs to unfold ΘInv.

abstract
  ΘI : {H K : Graph} (F : GMap H K) (m : Comp H) (n : Comp K)
     → isFunctor F m n ≃ Hom S₀ F (lift m) (lift n)
  ΘI = ΘInv

  CoreI : {H K : Graph} (F : GMap H K) (m : Comp H) (n : Comp K)
          (φ : isFunctor F m n) (α : Assoc m) (α' : Assoc n)
        → HomD AssocFam F (fst (ΘI F m n) φ) (lift α) (lift α') ≃ Hex' F m n φ α α'
  CoreI = CoreA3
