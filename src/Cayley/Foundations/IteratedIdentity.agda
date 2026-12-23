{-# OPTIONS --without-K #-}

------------------------------------------------------------------------
-- Fixing the two ends of a section over hProp raises the dimension of a
-- family of iterated identity types by one.
--
-- This is the lemma behind the dimension theorem
-- (Recursion.TowerUniqueness), which says that the top cells at level n are
-- (n+1)-fold iterated identity types.  Each level of the recursion consists
-- of sections over hProp with fixed ends, so each level adds one dimension.
--
-- D d A T is the type of data exhibiting T as a d-fold iterated
-- identity type in A:
--
--   D 0     A T = (T ≃ A)
--   D (d+1) A T = Σ (B : Set₁). D d A B × Σ (x y : B). T ≃ (x ≡ y)
--
-- It is structure, not property: the intermediate types and end points
-- of a family of witnesses vary with the parameters.  Three closure
-- properties: invariance under equivalence, closure under Π (by function
-- extensionality), and contractibility over a contractible A (whatever
-- the boundary).
--
-- Sec T t is the type of sections of T : hProp → Set with given raw
-- values at ⊤ and ⊥.  The lifting lemma (lift-D): if fixing the ends of
-- sections of A raises "being A" to a 1-fold identity type in M, then
-- fixing the ends of sections of any family of d-fold identity types in
-- the A p gives a (d+1)-fold identity type in M.
--
-- Nothing here uses PA.
------------------------------------------------------------------------

module Cayley.Foundations.IteratedIdentity where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Propositions
open import Cayley.Foundations.Equivalences

------------------------------------------------------------------------
-- Generalities

record Up (A : Set₁) : Set₂ where
  constructor up
  field unup : A
open Up public

contr-≃ : {A : Set ℓ} {B : Set ℓ'} → A ≃ B → isContr B → isContr A
contr-≃ e (b , h) = inv e b , λ a → ap (inv e) (h (fst e a)) ∙ inv-η e a

Σ-contr : {A : Set ℓ} {B : A → Set ℓ'}
        → isContr A → ((a : A) → isContr (B a)) → isContr (Σ A B)
Σ-contr {B = B} (c , h) cB =
  (c , fst (cB c)) , λ { (a , b) → Σ-path (h a) (isContr→isProp (cB a) _ b) }

symE : {A : Set ℓ} {x y : A} → (x ≡ y) ≃ (y ≡ x)
symE = sym , qinv→isEquiv sym (λ { refl → refl }) (λ { refl → refl })

-- Paths in a product.
×≡E : {A : Set ℓ} {B : Set ℓ'} {a a' : A} {b b' : B}
    → ((a ≡ a') × (b ≡ b')) ≃ _≡_ {A = A × B} (a , b) (a' , b')
×≡E = (λ { (p , q) → ×-path p q })
    , qinv→isEquiv (λ w → ap fst w , ap snd w)
        (λ { (refl , refl) → refl }) (λ { refl → refl })

-- Transport and dependent transport are equivalences.
tr-isEquiv : {A : Set ℓ} (P : A → Set ℓ') {x y : A} (q : x ≡ y) → isEquiv (tr P q)
tr-isEquiv P refl = qinv→isEquiv id (λ _ → refl) (λ _ → refl)

trD-isEquiv : {A : Set ℓ} {S : A → Set ℓ'} (T : (a : A) → S a → Set ℓ'')
              {x y : A} (P : x ≡ y) {u : S x} → isEquiv (trD T P {u})
trD-isEquiv T refl = qinv→isEquiv id (λ _ → refl) (λ _ → refl)

------------------------------------------------------------------------
-- Iterated identity types

D : ℕ → Set₁ → Set₁ → Set₂
D zero    A T = Up (T ≃ A)
D (suc d) A T = Σ Set₁ (λ B → D d A B × Σ B (λ x → Σ B (λ y → T ≃ (x ≡ y))))

D-≃r : (d : ℕ) {A T T' : Set₁} → T' ≃ T → D d A T → D d A T'
D-≃r zero    e (up e')               = up (e ● e')
D-≃r (suc d) e (B , w , x , y , e')  = B , w , x , y , e ● e'

D-≃l : (d : ℕ) {A A' T : Set₁} → A ≃ A' → D d A T → D d A' T
D-≃l zero    e (up e')               = up (e' ● e)
D-≃l (suc d) e (B , w , x , y , e')  = B , D-≃l d e w , x , y , e'

-- Over a contractible A, every iterated identity type is contractible,
-- whatever its boundary.
D-contr : (d : ℕ) {A T : Set₁} → isContr A → D d A T → isContr T
D-contr zero    c (up e)              = contr-≃ e c
D-contr (suc d) c (B , w , x , y , e) = contr-≃ e (isContr-path (D-contr d c w) x y)

-- Closure under Π, for small and for large index types.
D-Π₀ : (d : ℕ) {I : Set} {A T : I → Set₁}
     → ((i : I) → D d (A i) (T i)) → D d ((i : I) → A i) ((i : I) → T i)
D-Π₀ zero    w = up (Π-fib (λ i → unup (w i)))
D-Π₀ (suc d) w =
    ((i : _) → fst (w i))
  , D-Π₀ d (λ i → fst (snd (w i)))
  , (λ i → fst (snd (snd (w i))))
  , (λ i → fst (snd (snd (snd (w i)))))
  , Π-fib (λ i → snd (snd (snd (snd (w i))))) ● ≃-sym happlyE

D-Π₁ : (d : ℕ) {I : Set₁} {A T : I → Set₁}
     → ((i : I) → D d (A i) (T i)) → D d ((i : I) → A i) ((i : I) → T i)
D-Π₁ zero    w = up (Π-fib (λ i → unup (w i)))
D-Π₁ (suc d) w =
    ((i : _) → fst (w i))
  , D-Π₁ d (λ i → fst (snd (w i)))
  , (λ i → fst (snd (snd (w i))))
  , (λ i → fst (snd (snd (snd (w i)))))
  , Π-fib (λ i → snd (snd (snd (snd (w i))))) ● ≃-sym happlyE

------------------------------------------------------------------------
-- Sections over hProp with fixed ends

ev : (T : hProp → Set ℓ) → ((p : hProp) → T p) → T ⊤ₚ × T ⊥ₚ
ev T σ = σ ⊤ₚ , σ ⊥ₚ

Sec : (T : hProp → Set ℓ) → T ⊤ₚ × T ⊥ₚ → Set (lsuc lzero ⊔ ℓ)
Sec T t = fib (ev T) t

-- A family of equivalences induces equivalences of section types,
-- moving the ends along the equivalences at ⊤ and ⊥.
Sec-≃ : {T : hProp → Set ℓ} {T' : hProp → Set ℓ'}
        (e : (p : hProp) → T p ≃ T' p) (t : T ⊤ₚ × T ⊥ₚ)
      → Sec T t ≃ Sec T' (fst (e ⊤ₚ) (fst t) , fst (e ⊥ₚ) (snd t))
Sec-≃ {T = T} {T'} e t =
    Σ-fib (λ σ → apE (×-equiv (e ⊤ₚ) (e ⊥ₚ)))
  ● Σ-base (Π-fib e) (λ σ' → ev T' σ' ≡ (fst (e ⊤ₚ) (fst t) , fst (e ⊥ₚ) (snd t)))

-- Ends given through equivalences.
ends-Sec : {T : hProp → Set ℓ} {X⊤ X⊥ : Set ℓ'}
           (φ⊤ : T ⊤ₚ → X⊤) (i⊤ : isEquiv φ⊤) (φ⊥ : T ⊥ₚ → X⊥) (i⊥ : isEquiv φ⊥)
           (x⊤ : X⊤) (x⊥ : X⊥)
         → Σ ((p : hProp) → T p) (λ σ → (φ⊤ (σ ⊤ₚ) ≡ x⊤) × (φ⊥ (σ ⊥ₚ) ≡ x⊥))
         ≃ Sec T (inv (φ⊤ , i⊤) x⊤ , inv (φ⊥ , i⊥) x⊥)
ends-Sec φ⊤ i⊤ φ⊥ i⊥ x⊤ x⊥ =
  Σ-fib (λ σ → ×-equiv (one φ⊤ i⊤ (σ ⊤ₚ) x⊤) (one φ⊥ i⊥ (σ ⊥ₚ) x⊥) ● ×≡E)
  where
    one : {ℓa ℓb : Level} {U : Set ℓa} {X : Set ℓb} (φ : U → X) (i : isEquiv φ) (u : U) (x : X)
        → (φ u ≡ x) ≃ (u ≡ inv (φ , i) x)
    one φ i u x = apE (≃-sym (φ , i)) ● pre∙ (sym (inv-η (φ , i) u))

-- Sections of a family of identity types, with fixed ends, form an
-- identity type in the fibre of the end-point map.
module _ (B : hProp → Set ℓ) (x y : (p : hProp) → B p) where

  private
    Fam : (r : x ≡ y) (t : (x ⊤ₚ ≡ y ⊤ₚ) × (x ⊥ₚ ≡ y ⊥ₚ)) → Set ℓ
    Fam r t = (happly r ⊤ₚ , happly r ⊥ₚ) ≡ t

    Fam' : (r : x ≡ y) (t : (x ⊤ₚ ≡ y ⊤ₚ) × (x ⊥ₚ ≡ y ⊥ₚ)) → Set ℓ
    Fam' r t = tr (λ u → ev B u ≡ ev B y) r (×-path (fst t) (snd t)) ≡ refl

    pt : {y : (p : hProp) → B p} (r : x ≡ y) (t : (x ⊤ₚ ≡ y ⊤ₚ) × (x ⊥ₚ ≡ y ⊥ₚ))
       → ((happly r ⊤ₚ , happly r ⊥ₚ) ≡ t)
       ≃ (tr (λ u → ev B u ≡ ev B y) r (×-path (fst t) (snd t)) ≡ refl)
    pt refl t = apE ×≡E ● symE

  Sec-Id : (t : (x ⊤ₚ ≡ y ⊤ₚ) × (x ⊥ₚ ≡ y ⊥ₚ))
         → Sec (λ p → x p ≡ y p) t
         ≃ _≡_ {A = Sec B (ev B y)} (x , ×-path (fst t) (snd t)) (y , refl)
  Sec-Id t = ≃-sym (Σ-base happlyE (λ r → (r ⊤ₚ , r ⊥ₚ) ≡ t))
           ● Σ-fib (λ r → pt r t)
           ● ≃-sym Σ≡E

------------------------------------------------------------------------
-- The lifting lemma

module _ {A : hProp → Set₁} {M : Set₁}
         (base : (a : A ⊤ₚ × A ⊥ₚ) → D 1 M (Sec A a)) where

  lift-D : (d : ℕ) (T : hProp → Set₁) → ((p : hProp) → D d (A p) (T p))
         → (t : T ⊤ₚ × T ⊥ₚ) → D (suc d) M (Sec T t)
  lift-D zero T w t =
    D-≃r 1 (Sec-≃ (λ p → unup (w p)) t) (base _)
  lift-D (suc d) T w t =
      Sec B (ev B y)
    , lift-D d B (λ p → fst (snd (w p))) (ev B y)
    , (x , ×-path (fst t') (snd t'))
    , (y , refl)
    , Sec-≃ e t ● Sec-Id B x y t'
    where
      B : hProp → Set₁
      B p = fst (w p)

      x y : (p : hProp) → B p
      x p = fst (snd (snd (w p)))
      y p = fst (snd (snd (snd (w p))))

      e : (p : hProp) → T p ≃ (x p ≡ y p)
      e p = snd (snd (snd (snd (w p))))

      t' : (x ⊤ₚ ≡ y ⊤ₚ) × (x ⊥ₚ ≡ y ⊥ₚ)
      t' = fst (e ⊤ₚ) (fst t) , fst (e ⊥ₚ) (snd t)
