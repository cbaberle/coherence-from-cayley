{-# OPTIONS --without-K #-}

------------------------------------------------------------------------
-- Closure properties of equivalences under Σ, Π, and ×, with the path
-- algebra and the contractions of singletons that the correctness proofs
-- use.
------------------------------------------------------------------------

module Cayley.Foundations.Equivalences where

open import Cayley.Foundations.Prelude

------------------------------------------------------------------------
-- Path algebra

ap-id : {A : Set ℓ} {x y : A} (p : x ≡ y) → ap id p ≡ p
ap-id refl = refl

ap-∘ : {A : Set ℓ} {B : Set ℓ'} {C : Set ℓ''} (f : A → B) (g : B → C)
       {x y : A} (p : x ≡ y) → ap (g ∘ f) p ≡ ap g (ap f p)
ap-∘ f g refl = refl

nat-htpy : {A : Set ℓ} {B : Set ℓ'} {f g : A → B} (H : f ~ g)
           {x y : A} (p : x ≡ y) → H x ∙ ap g p ≡ ap f p ∙ H y
nat-htpy H {x} refl = ∙-unitʳ (H x)

cancelʳ : {A : Set ℓ} {x y z : A} (p q : x ≡ y) (r : y ≡ z)
        → p ∙ r ≡ q ∙ r → p ≡ q
cancelʳ p q refl e = sym (∙-unitʳ p) ∙ e ∙ ∙-unitʳ q

cancelˡ : {A : Set ℓ} {a b c : A} (r : a ≡ b) (s : b ≡ c) (t : a ≡ c)
        → r ∙ s ≡ t → s ≡ sym r ∙ t
cancelˡ refl s t e = e

htpy-id-comm : {A : Set ℓ} {f : A → A} (H : f ~ id) (x : A)
             → H (f x) ≡ ap f (H x)
htpy-id-comm {f = f} H x =
  cancelʳ (H (f x)) (ap f (H x)) (H x)
    (ap (λ q → H (f x) ∙ q) (sym (ap-id (H x))) ∙ nat-htpy H (H x))

tr-ap : {A : Set ℓ} {A' : Set ℓ'} (B : A' → Set ℓ'') (f : A → A')
        {x y : A} (p : x ≡ y) (u : B (f x)) → tr (B ∘ f) p u ≡ tr B (ap f p) u
tr-ap B f refl u = refl

tr-sym-cancel : {A : Set ℓ} (B : A → Set ℓ') {x y : A} (p : x ≡ y) (u : B y)
              → tr B p (tr B (sym p) u) ≡ u
tr-sym-cancel B refl u = refl

------------------------------------------------------------------------
-- Half-adjoint refinement of an equivalence

module _ {A : Set ℓ} {B : Set ℓ'} (e : A ≃ B) where
  private
    f = fst e
    g = inv e
    η = inv-η e
    ε = inv-ε e

  ε' : f ∘ g ~ id
  ε' b = sym (ε (f (g b))) ∙ ap f (η (g b)) ∙ ε b

  τ : (a : A) → ap f (η a) ≡ ε' (f a)
  τ a = cancelˡ (ε (f (g (f a)))) (ap f (η a)) (ap f (η (g (f a))) ∙ ε (f a)) square
    where
      p = ap f (η a)

      step₁ : ap f (η (g (f a))) ≡ ap (f ∘ g) p
      step₁ = ap (ap f) (htpy-id-comm η a)
            ∙ sym (ap-∘ (g ∘ f) f (η a))
            ∙ ap-∘ f (f ∘ g) (η a)

      square : ε (f (g (f a))) ∙ p ≡ ap f (η (g (f a))) ∙ ε (f a)
      square = ap (λ q → ε (f (g (f a))) ∙ q) (sym (ap-id p))
             ∙ nat-htpy ε p
             ∙ ap (λ q → q ∙ ε (f a)) (sym step₁)

------------------------------------------------------------------------
-- Σ-types

-- Fibrewise equivalence.
Σ-fib : {A : Set ℓ} {B : A → Set ℓ'} {C : A → Set ℓ''}
      → ((x : A) → B x ≃ C x) → Σ A B ≃ Σ A C
Σ-fib e = (λ { (x , b) → x , fst (e x) b })
        , qinv→isEquiv (λ { (x , c) → x , inv (e x) c })
            (λ { (x , b) → ap (λ v → x , v) (inv-η (e x) b) })
            (λ { (x , c) → ap (λ v → x , v) (inv-ε (e x) c) })

-- Change of base along an equivalence.
Σ-base : {A : Set ℓ} {A' : Set ℓ'} (e : A ≃ A') (B : A' → Set ℓ'')
       → Σ A (B ∘ fst e) ≃ Σ A' B
Σ-base {A = A} {A'} e B = to , qinv→isEquiv from from-to to-from
  where
    f = fst e
    g = inv e
    η = inv-η e

    to : Σ A (B ∘ f) → Σ A' B
    to (a , b) = f a , b

    from : Σ A' B → Σ A (B ∘ f)
    from (a' , b') = g a' , tr B (sym (ε' e a')) b'

    to-from : (w : Σ A' B) → to (from w) ≡ w
    to-from (a' , b') = Σ-path (ε' e a') (tr-sym-cancel B (ε' e a') b')

    from-to : (w : Σ A (B ∘ f)) → from (to w) ≡ w
    from-to (a , b) = Σ-path (η a)
      ( tr-ap B f (η a) _
      ∙ ap (λ q → tr B q (tr B (sym (ε' e (f a))) b)) (τ e a)
      ∙ tr-sym-cancel B (ε' e (f a)) b )

-- Contracting a singleton, on either side.
Σ-singl-r : {A : Set ℓ} {P : A → Set ℓ'} (a : A)
          → Σ A (λ x → (a ≡ x) × P x) ≃ P a
Σ-singl-r {A = A} {P} a = to , qinv→isEquiv from from-to (λ _ → refl)
  where
    to : Σ A (λ x → (a ≡ x) × P x) → P a
    to (x , p , u) = tr P (sym p) u
    from : P a → Σ A (λ x → (a ≡ x) × P x)
    from u = a , refl , u
    from-to : (w : Σ A (λ x → (a ≡ x) × P x)) → from (to w) ≡ w
    from-to (x , refl , u) = refl

Σ-singl-l : {A : Set ℓ} {P : A → Set ℓ'} (a : A)
          → Σ A (λ x → (x ≡ a) × P x) ≃ P a
Σ-singl-l {A = A} {P} a = to , qinv→isEquiv from from-to (λ _ → refl)
  where
    to : Σ A (λ x → (x ≡ a) × P x) → P a
    to (x , p , u) = tr P p u
    from : P a → Σ A (λ x → (x ≡ a) × P x)
    from u = a , refl , u
    from-to : (w : Σ A (λ x → (x ≡ a) × P x)) → from (to w) ≡ w
    from-to (x , refl , u) = refl

------------------------------------------------------------------------
-- Π-types

-- Functions out of a contractible type are determined by their value
-- at the centre.
Π-contr : {C : Set ℓ} {D : C → Set ℓ'} (h : isContr C)
        → ((c : C) → D c) ≃ D (fst h)
Π-contr {C = C} {D} (c₀ , h) = to , qinv→isEquiv from from-to to-from
  where
    k : (c : C) → c₀ ≡ c
    k c = sym (h c₀) ∙ h c

    to : ((c : C) → D c) → D c₀
    to φ = φ c₀

    from : D c₀ → (c : C) → D c
    from d c = tr D (k c) d

    to-from : (d : D c₀) → to (from d) ≡ d
    to-from d = ap (λ q → tr D q d) (∙-invˡ (h c₀))

    from-to : (φ : (c : C) → D c) → from (to φ) ≡ φ
    from-to φ = funext (λ c → apd φ (k c))

------------------------------------------------------------------------
-- Paths

pre∙ : {A : Set ℓ} {x y z : A} (p : x ≡ y) → (y ≡ z) ≃ (x ≡ z)
pre∙ refl = ≃-refl

×-equiv : {A : Set ℓ} {A' : Set ℓ'} {B : Set ℓ''} {B' : Set ℓ'''}
        → A ≃ A' → B ≃ B' → (A × B) ≃ (A' × B')
×-equiv e e' = (λ { (a , b) → fst e a , fst e' b })
             , qinv→isEquiv (λ { (a , b) → inv e a , inv e' b })
                 (λ { (a , b) → ×-path (inv-η e a) (inv-η e' b) })
                 (λ { (a , b) → ×-path (inv-ε e a) (inv-ε e' b) })

------------------------------------------------------------------------
-- More Π- and Σ-lemmas

-- Pointwise equivalence of Π-types.
Π-fib : {A : Set ℓ} {B : A → Set ℓ'} {C : A → Set ℓ''}
      → ((x : A) → B x ≃ C x) → ((x : A) → B x) ≃ ((x : A) → C x)
Π-fib e = (λ φ x → fst (e x) (φ x))
        , qinv→isEquiv (λ ψ x → inv (e x) (ψ x))
            (λ φ → funext (λ x → inv-η (e x) (φ x)))
            (λ ψ → funext (λ x → inv-ε (e x) (ψ x)))

-- Precomposition along an equivalence.
Π-base : {A : Set ℓ} {A' : Set ℓ'} (e : A ≃ A') (D : A' → Set ℓ'')
       → ((a' : A') → D a') ≃ ((a : A) → D (fst e a))
Π-base {A = A} {A'} e D = to , qinv→isEquiv from from-to to-from
  where
    f = fst e
    g = inv e
    η = inv-η e

    to : ((a' : A') → D a') → (a : A) → D (f a)
    to φ a = φ (f a)

    from : ((a : A) → D (f a)) → (a' : A') → D a'
    from ψ a' = tr D (ε' e a') (ψ (g a'))

    to-from : (ψ : (a : A) → D (f a)) → to (from ψ) ≡ ψ
    to-from ψ = funext (λ a →
        ap (λ q → tr D q (ψ (g (f a)))) (sym (τ e a))
      ∙ sym (tr-ap D f (η a) (ψ (g (f a))))
      ∙ apd ψ (η a))

    from-to : (φ : (a' : A') → D a') → from (to φ) ≡ φ
    from-to φ = funext (λ a' → apd φ (ε' e a'))

-- Function extensionality, as an equivalence.
happlyE : {A : Set ℓ} {B : A → Set ℓ'} {f g : (x : A) → B x}
        → (f ≡ g) ≃ (f ~ g)
happlyE = happly , funext-isEquiv

happly₂E : {A : Set ℓ} {B : A → Set ℓ'} {C : (x : A) → B x → Set ℓ''}
           {f g : (x : A) (y : B x) → C x y}
         → (f ≡ g) ≃ ((x : A) (y : B x) → f x y ≡ g x y)
happly₂E = happlyE ● Π-fib (λ x → happlyE)

-- Paths between lifted elements.
lift-pathE : {A : Set} {x y : A} → (lift x ≡ lift y) ≃ (x ≡ y)
lift-pathE = ap lower , qinv→isEquiv (ap lift) back forth
  where
    back : {u v : Lift₁ _} (q : u ≡ v) → ap lift (ap lower q) ≡ q
    back refl = refl
    forth : {x y : _} (p : x ≡ y) → ap lower (ap lift p) ≡ p
    forth refl = refl

liftE : {A : Set} → A ≃ Lift₁ A
liftE = lift , qinv→isEquiv lower (λ _ → refl) (λ _ → refl)

-- A Σ-type with contractible fibres is its base.
Σ-contr-fib : {A : Set ℓ} {P : A → Set ℓ'}
            → ((a : A) → isContr (P a)) → Σ A P ≃ A
Σ-contr-fib {P = P} c = fst , qinv→isEquiv (λ a → a , fst (c a))
                          (λ { (a , u) → ap (λ v → a , v) (snd (c a) u) })
                          (λ _ → refl)

------------------------------------------------------------------------
-- More path algebra

ap-∙ : {A : Set ℓ} {B : Set ℓ'} (f : A → B) {x y z : A} (p : x ≡ y) (q : y ≡ z)
     → ap f (p ∙ q) ≡ ap f p ∙ ap f q
ap-∙ f refl q = refl

ap-sym : {A : Set ℓ} {B : Set ℓ'} (f : A → B) {x y : A} (p : x ≡ y)
       → ap f (sym p) ≡ sym (ap f p)
ap-sym f refl = refl

cong3 : {A : Set ℓ} {a b c d : A} {p p' : a ≡ b} {q q' : b ≡ c} {r r' : c ≡ d}
      → p ≡ p' → q ≡ q' → r ≡ r' → p ∙ q ∙ r ≡ p' ∙ q' ∙ r'
cong3 refl refl refl = refl

-- Transport, as an equivalence.
trE : {A : Set ℓ} (P : A → Set ℓ') {x y : A} → x ≡ y → P x ≃ P y
trE P refl = ≃-refl

-- Equivalences induce equivalences of path types.
module _ {A : Set ℓ} {B : Set ℓ'} (e : A ≃ B) where
  private
    f = fst e
    g = inv e
    η = inv-η e

    nat-ε' : {b b' : B} (q : b ≡ b') → sym (ε' e b) ∙ ap (f ∘ g) q ∙ ε' e b' ≡ q
    nat-ε' {b} refl = ∙-invˡ (ε' e b)

    back : {x y : A} → f x ≡ f y → x ≡ y
    back {x} {y} q = sym (η x) ∙ ap g q ∙ η y

    back-ap : {x y : A} (p : x ≡ y) → back (ap f p) ≡ p
    back-ap {x} refl = ∙-invˡ (η x)

    ap-back : {x y : A} (q : f x ≡ f y) → ap f (back q) ≡ q
    ap-back {x} {y} q =
        ap-∙ f (sym (η x)) (ap g q ∙ η y)
      ∙ ap (λ r → ap f (sym (η x)) ∙ r) (ap-∙ f (ap g q) (η y))
      ∙ cong3 (ap-sym f (η x) ∙ ap sym (τ e x))
              (sym (ap-∘ g f q))
              (τ e y)
      ∙ nat-ε' q

  apE : {x y : A} → (x ≡ y) ≃ (f x ≡ f y)
  apE = ap f , qinv→isEquiv back back-ap ap-back

------------------------------------------------------------------------
-- Dependent transport, and paths in Σ-types

trD : {A : Set ℓ} {S : A → Set ℓ'} (T : (a : A) → S a → Set ℓ'')
      {x y : A} (P : x ≡ y) {u : S x} → T x u → T y (tr S P u)
trD T refl v = v

tr-Σ : {A : Set ℓ} {S : A → Set ℓ'} (T : (a : A) → S a → Set ℓ'')
       {x y : A} (P : x ≡ y) (u : S x) (v : T x u)
     → tr (λ a → Σ (S a) (T a)) P (u , v) ≡ (tr S P u , trD T P v)
tr-Σ T refl u v = refl

-- Fibrewise maps commute with dependent transport.
trD-nat : {A : Set ℓ} {S : A → Set ℓ'} (T T' : (a : A) → S a → Set ℓ'')
          (π : {a : A} {u : S a} → T a u → T' a u)
          {x y : A} (P : x ≡ y) {u : S x} (v : T x u)
        → trD T' P (π v) ≡ π (trD T P v)
trD-nat T T' π refl v = refl

tr-nat-dep : {A : Set ℓ} (T T' : A → Set ℓ') (π : {a : A} → T a → T' a)
             {x y : A} (q : x ≡ y) (v : T x)
           → tr T' q (π v) ≡ π (tr T q v)
tr-nat-dep T T' π refl v = refl

Σ≡-to : {A : Set ℓ} {B : A → Set ℓ'} {u v : Σ A B}
      → u ≡ v → Σ (fst u ≡ fst v) (λ q → tr B q (snd u) ≡ snd v)
Σ≡-to refl = refl , refl

Σ≡-from : {A : Set ℓ} {B : A → Set ℓ'} {u v : Σ A B}
        → Σ (fst u ≡ fst v) (λ q → tr B q (snd u) ≡ snd v) → u ≡ v
Σ≡-from {u = a , b} {v = .a , .b} (refl , refl) = refl

Σ≡-from-to : {A : Set ℓ} {B : A → Set ℓ'} {u v : Σ A B} (w : u ≡ v)
           → Σ≡-from (Σ≡-to w) ≡ w
Σ≡-from-to {u = a , b} refl = refl

Σ≡-to-from : {A : Set ℓ} {B : A → Set ℓ'} {u v : Σ A B}
             (z : Σ (fst u ≡ fst v) (λ q → tr B q (snd u) ≡ snd v))
           → Σ≡-to (Σ≡-from {u = u} {v = v} z) ≡ z
Σ≡-to-from {u = a , b} {v = .a , .b} (refl , refl) = refl

Σ≡E : {A : Set ℓ} {B : A → Set ℓ'} {u v : Σ A B}
    → (u ≡ v) ≃ Σ (fst u ≡ fst v) (λ q → tr B q (snd u) ≡ snd v)
Σ≡E = Σ≡-to , qinv→isEquiv Σ≡-from Σ≡-from-to Σ≡-to-from

Σ≡-to-fst : {A : Set ℓ} {B : A → Set ℓ'} {u v : Σ A B} (w : u ≡ v)
          → fst (Σ≡-to w) ≡ ap fst w
Σ≡-to-fst refl = refl

pre∙-β : {A : Set ℓ} {x y z : A} (p : x ≡ y) (q : y ≡ z) → fst (pre∙ p) q ≡ p ∙ q
pre∙-β refl q = refl
