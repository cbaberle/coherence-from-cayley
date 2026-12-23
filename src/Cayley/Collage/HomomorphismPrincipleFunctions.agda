{-# OPTIONS --without-K #-}

------------------------------------------------------------------------
-- Under the parametricity axiom, a homomorphism between two functions is a
-- homotopy that makes the square with the maps on the carriers commute.
--
-- The uniqueness of the canonical towers uses this for operations of every
-- arity at once.
--
-- For f : X → Y and g : X' → Y', a section of p ↦ (GI f p → GI g p)
-- whose ⊤-end is α (a map X → X', up to the collage equivalences) and
-- whose ⊥-end is β (a map Y → Y') is exactly a homotopy g ∘ α ~ β ∘ f:
--
--   Sec (λ p → GI f p → GI g p) (α , β)  ≃  ((x : X) → g (α̂ x) ≡ β̂ (f x)).
--
-- Products of collages are collages (ΠGI), so with X and Y the types of
-- composable words this covers operations of every arity at once.  Uses PA,
-- through the cone lemma (Collage.ConeContraction).  Sections of a Π-family
-- split pointwise (Sec-Π).
------------------------------------------------------------------------

module Cayley.Collage.HomomorphismPrincipleFunctions where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences
open import Cayley.Collage.Base
open import Cayley.Collage.ConeContraction
open import Cayley.Collage.HomomorphismPrinciple using (pointed-hProp-contr)
open import Cayley.Foundations.IteratedIdentity

------------------------------------------------------------------------
-- Generalities

-- The fibre of a map that is a projection up to equivalence.
fib-proj : {P : Set ℓ} {E : Set ℓ'} {B : Set ℓ''} {C : B → Set ℓ'''}
           (Θ : P ≃ Σ B C) (evs : P → E) (ρ : E ≃ B)
           (hom : (τ : P) → fst ρ (evs τ) ≡ fst (fst Θ τ)) (e : E)
         → fib evs e ≃ C (fst ρ e)
fib-proj {C = C} Θ evs ρ hom e =
    Σ-fib (λ τ → apE ρ ● pre∙ (sym (hom τ)))
  ● Σ-base Θ (λ z → fst z ≡ fst ρ e)
  ● ( (λ { ((b , c) , q) → b , q , c })
    , qinv→isEquiv (λ { (b , q , c) → (b , c) , q }) (λ _ → refl) (λ _ → refl))
  ● Σ-singl-l {P = C} (fst ρ e)

-- Conjugating functions by equivalences.
conjE : {A A' : Set ℓ} {B B' : Set ℓ'} (eA : A ≃ A') (eB : B ≃ B')
      → (A → B) ≃ (A' → B')
conjE eA eB =
    (λ α a' → fst eB (α (inv eA a')))
  , qinv→isEquiv (λ α' a → inv eB (α' (fst eA a)))
      (λ α → funext λ a → inv-η eB _ ∙ ap α (inv-η eA a))
      (λ α' → funext λ a' → inv-ε eB _ ∙ ap α' (inv-ε eA a'))

-- Sections of a Π-family, with fixed ends, split pointwise.
Sec-Π : {I : Set ℓ} (E : I → hProp → Set ℓ')
        (α : (i : I) → E i ⊤ₚ) (β : (i : I) → E i ⊥ₚ)
      → Sec (λ p → (i : I) → E i p) (α , β) ≃ ((i : I) → Sec (E i) (α i , β i))
Sec-Π E α β =
    Σ-fib (λ τ → ≃-sym ×≡E ● ×-equiv happlyE happlyE)
  ● ( (λ { (τ , h⊤ , h⊥) → (λ i → (λ p → τ p i) , h⊤ i , h⊥ i) })
    , qinv→isEquiv
        (λ w → (λ p i → fst (w i) p) , (λ i → fst (snd (w i))) , (λ i → snd (snd (w i))))
        (λ _ → refl) (λ _ → refl))
  ● Π-fib (λ i → Σ-fib (λ τ → ×≡E))

------------------------------------------------------------------------
-- Products of collages are collages.

module _ {J : Set} {X Y : J → Set} (f : (j : J) → X j → Y j) where

  Πf : ((j : J) → X j) → (j : J) → Y j
  Πf xs j = f j (xs j)

  ΠGI : (p : hProp) → ((j : J) → GI (f j) p) ≃ GI Πf p
  ΠGI p = to , qinv→isEquiv from from-to to-from
    where
      to : ((j : J) → GI (f j) p) → GI Πf p
      to ws = (λ j → fst (ws j))
            , λ w → (λ j → fst (snd (ws j) w)) , funext (λ j → snd (snd (ws j) w))

      from : GI Πf p → (j : J) → GI (f j) p
      from (ys , u) j = ys j , λ w → fst (u w) j , happly (snd (u w)) j

      from-to : (ws : (j : J) → GI (f j) p) → from (to ws) ≡ ws
      from-to ws = funext λ j → ap (λ v → fst (ws j) , v) (funext λ w →
        ap (λ q → fst (snd (ws j) w) , q)
           (happly (happly-funext (λ j' → snd (snd (ws j') w))) j))

      to-from : (z : GI Πf p) → to (from z) ≡ z
      to-from (ys , u) = ap (λ v → ys , v) (funext λ w →
        ap (λ q → fst (u w) , q) (inv-η happlyE (snd (u w))))

------------------------------------------------------------------------
-- The principle

module SHPF {X Y X' Y' : Set} (f : X → Y) (g : X' → Y') where

  P : Set₁
  P = (p : hProp) → GI f p → GI g p

  -- The ends, as maps X → X' and Y → Y'.
  end⊤E : (GI f ⊤ₚ → GI g ⊤ₚ) ≃ (X → X')
  end⊤E = conjE (GI-⊤ f) (GI-⊤ g)

  end⊥E : (GI f ⊥ₚ → GI g ⊥ₚ) ≃ (Y → Y')
  end⊥E = conjE (GI-⊥ f) (GI-⊥ g)

  Law : (X → X') × (Y → Y') → Set
  Law (χ , n) = (x : X) → g (χ x) ≡ n (f x)

  private
    Ypart : Set₁
    Ypart = (p : hProp) (y : Y) (u : ⟨ p ⟩ → fib f y) → Y'

    Fpart : Ypart → Set₁
    Fpart ν = (p : hProp) (y : Y) (u : ⟨ p ⟩ → fib f y) → ⟨ p ⟩ → fib g (ν p y u)

    S1 : P ≃ Σ Ypart Fpart
    S1 = (λ τ → (λ p y u → fst (τ p (y , u))) , (λ p y u → snd (τ p (y , u))))
       , qinv→isEquiv (λ { (ν , φ) p (y , u) → ν p y u , φ p y u })
                      (λ _ → refl) (λ _ → refl)

    -- PA: the Y'-part is determined by its value on empty partial elements.
    cE : (Y → Y') ≃ Ypart
    cE = (λ n p y u → n y)
       , qinv→isEquiv (λ ν y → ν ⊥ₚ y ⊥-elim) (λ _ → refl)
           (λ ν → funext λ p → funext λ y → funext λ u →
              cone {A = fib f y} {B = ⊤} (λ p' u' _ → ν p' y u') p u (λ _ → tt))

    S2 : Σ Ypart Fpart ≃ Σ (Y → Y') (λ n → Fpart (fst cE n))
    S2 = ≃-sym (Σ-base cE Fpart)

    -- The fibre part over a fixed n is determined at ⊤.
    module _ (n : Y → Y') where
      C : Y → Set
      C y = fib g (n y)

      S3a : Fpart (fst cE n)
          ≃ ((pw : Σ hProp ⟨_⟩) (y : Y) (u : ⟨ fst pw ⟩ → fib f y) → C y)
      S3a = (λ φ pw y u → φ (fst pw) y u (snd pw))
          , qinv→isEquiv (λ ψ p y u w → ψ (p , w) y u) (λ _ → refl) (λ _ → refl)

      S3b : ((pw : Σ hProp ⟨_⟩) (y : Y) (u : ⟨ fst pw ⟩ → fib f y) → C y)
          ≃ ((y : Y) (u : ⊤ → fib f y) → C y)
      S3b = Π-contr {D = λ pw → (y : Y) (u : ⟨ fst pw ⟩ → fib f y) → C y}
                    pointed-hProp-contr

      constE : (y : Y) → fib f y ≃ (⊤ → fib f y)
      constE y = (λ v _ → v) , qinv→isEquiv (λ u → u tt) (λ _ → refl) (λ _ → refl)

      S3c : ((y : Y) (u : ⊤ → fib f y) → C y) ≃ ((y : Y) (v : fib f y) → C y)
      S3c = Π-fib (λ y → Π-base (constE y) (λ _ → C y))

      S3d : ((y : Y) (v : fib f y) → C y) ≃ ((x : X) → C (f x))
      S3d = (λ ψ x → ψ (f x) (x , refl))
          , qinv→isEquiv (λ χ y v → tr C (snd v) (χ (fst v)))
              (λ ψ → funext λ y → funext λ v → back ψ y (fst v) (snd v))
              (λ _ → refl)
        where
          back : (ψ : (y : Y) (v : fib f y) → C y) (y : Y) (x : X) (q : f x ≡ y)
               → tr C q (ψ (f x) (x , refl)) ≡ ψ y (x , q)
          back ψ .(f x) x refl = refl

      S4 : ((x : X) → C (f x)) ≃ Σ (X → X') (λ χ → Law (χ , n))
      S4 = (λ ψ → (λ x → fst (ψ x)) , (λ x → snd (ψ x)))
         , qinv→isEquiv (λ { (χ , h) x → χ x , h x }) (λ _ → refl) (λ _ → refl)

    reassoc : Σ (Y → Y') (λ n → Σ (X → X') (λ χ → Law (χ , n)))
            ≃ Σ ((X → X') × (Y → Y')) Law
    reassoc = (λ { (n , χ , h) → (χ , n) , h })
            , qinv→isEquiv (λ { ((χ , n) , h) → n , χ , h }) (λ _ → refl) (λ _ → refl)

    Θ : P ≃ Σ ((X → X') × (Y → Y')) Law
    Θ = S1 ● S2 ● Σ-fib (λ n → S3a n ● S3b n ● S3c n ● S3d n ● S4 n) ● reassoc

    -- Transport in Fpart does not move the first components.
    trfst : {ν₁ ν₂ : Ypart} (π : ν₁ ≡ ν₂) (φ : Fpart ν₁)
            (p : hProp) (y : Y) (u : ⟨ p ⟩ → fib f y) (w : ⟨ p ⟩)
          → fst (tr Fpart π φ p y u w) ≡ fst (φ p y u w)
    trfst refl φ p y u w = refl

    hom : (τ : P) → fst (×-equiv end⊤E end⊥E) (ev (λ p → GI f p → GI g p) τ)
                  ≡ fst (fst Θ τ)
    hom τ = ×-path
      (funext λ x → sym (trfst (sym (ε' cE (λ p y u → fst (τ p (y , u)))))
                               (λ p y u → snd (τ p (y , u))) ⊤ₚ (f x) (λ _ → x , refl) tt))
      (funext λ y → ap (λ v → fst (τ ⊥ₚ (y , v))) (funext (λ ())))

  -- The theorem.
  SHP-Sec : (α : GI f ⊤ₚ → GI g ⊤ₚ) (β : GI f ⊥ₚ → GI g ⊥ₚ)
          → Sec (λ p → GI f p → GI g p) (α , β) ≃ Law (fst end⊤E α , fst end⊥E β)
  SHP-Sec α β = fib-proj Θ (ev (λ p → GI f p → GI g p)) (×-equiv end⊤E end⊥E) hom (α , β)
