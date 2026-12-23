{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- Lemmas on contractible total spaces: the fundamental theorem of identity
-- types, path induction over such a total space, and tables of paths.
--
-- Relations.Level, the later steps, and the runs Lower and Transfer use
-- them.
--
--   fundE, fundE-at   the fundamental theorem of identity types: if Σ A P is
--                     contractible and p₀ : P a₀, then P a ≃ (a₀ ≡ a); and
--                     its value at p₀;
--   contrJ            based path induction over a contractible total space;
--   contr-path        paths in a contractible type are unique;
--   pick              a preimage of a path under an equivalence, in the form
--                     the face step uses (Foundations.Equivalences.ε', τ);
--   tabPath, tabix    tables of paths, and tab ∘ ix;
--   Σ-contr, ΠThΣ-contr
--                     contractible Σs, and a ΠTh of contractible Σs.
------------------------------------------------------------------------

module Cayley.Comparison.Coherence.Relations.Step01 where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences using (ε' ; τ)
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; Thᵉ ; done ; keep ; skip ; ΠTh ; ix ; tab)

------------------------------------------------------------------------
-- Paths.

sym-sym : {A : Set} {x y : A} (p : x ≡ y) → sym (sym p) ≡ p
sym-sym refl = refl

∙-assoc : {A : Set} {x y z w : A} (p : x ≡ y) (q : y ≡ z) (r : z ≡ w) → (p ∙ q) ∙ r ≡ p ∙ (q ∙ r)
∙-assoc refl q r = refl

pair≡ : {A B : Set} {a a' : A} {b b' : B} → a ≡ a' → b ≡ b' → _≡_ {A = A × B} (a , b) (a' , b')
pair≡ refl refl = refl

trfst : {A : Set} {P : A → Set} {a₀ : A} {p₀ : P a₀} {z : Σ A P} (e : (a₀ , p₀) ≡ z) → tr P (ap fst e) p₀ ≡ snd z
trfst refl = refl

------------------------------------------------------------------------
-- Equivalences.

_≃∘_ : {A B C : Set} → B ≃ C → A ≃ B → A ≃ C
(g , eg) ≃∘ (f , ef) =
  (λ a → g (f a)) ,
  qinv→isEquiv (λ c → inv (f , ef) (inv (g , eg) c))
               (λ a → ap (inv (f , ef)) (inv-η (g , eg) (f a)) ∙ inv-η (f , ef) a)
               (λ c → ap g (inv-ε (f , ef) (inv (g , eg) c)) ∙ inv-ε (g , eg) c)

≃sym : {A B : Set} → A ≃ B → B ≃ A
≃sym (f , ef) = inv (f , ef) , qinv→isEquiv f (inv-ε (f , ef)) (inv-η (f , ef))

-- Precomposition with a path, as an equivalence of based path types.
pre∙ : {A : Set} {a b : A} (p : a ≡ b) (x : A) → (b ≡ x) ≃ (a ≡ x)
pre∙ refl x = (λ q → q) , qinv→isEquiv (λ q → q) (λ _ → refl) (λ _ → refl)

-- A preimage of a path under an equivalence, half-adjoint form.
pick : {A B : Set} (e : A ≃ B) (x : A) (r : B) (C : r ≡ fst e x)
     → Σ (x ≡ inv e r) (λ p → sym (ε' e r) ∙ ap (fst e) (sym p) ≡ C)
pick e x .(fst e x) refl =
  sym (inv-η e x) ,
  (ap (λ u → sym (ε' e (fst e x)) ∙ u) (ap (ap (fst e)) (sym-sym (inv-η e x)) ∙ τ e x) ∙ ∙-invˡ (ε' e (fst e x)))

------------------------------------------------------------------------
-- Contractible totals.

-- The fundamental theorem of identity types.
fundE : {A : Set} {P : A → Set} {a₀ : A} (p₀ : P a₀) → isContr (Σ A P) → (a : A) → P a ≃ (a₀ ≡ a)
fundE {A} {P} {a₀} p₀ (c , k) a =
  (λ p → ap fst (w (a , p))) , qinv→isEquiv (λ q → tr P q p₀) (λ p → trfst (w (a , p))) (tf a)
  where
    w : (z : Σ A P) → (a₀ , p₀) ≡ z
    w z = sym (k (a₀ , p₀)) ∙ k z
    tf : (a' : A) (q : a₀ ≡ a') → ap fst (w (a' , tr P q p₀)) ≡ q
    tf .a₀ refl = ap (ap fst) (∙-invˡ (k (a₀ , p₀)))

fundE-at : {A : Set} {P : A → Set} {a₀ : A} (p₀ : P a₀) (cP : isContr (Σ A P)) → fst (fundE p₀ cP a₀) p₀ ≡ refl
fundE-at p₀ (c , k) = ap (ap fst) (∙-invˡ (k (_ , p₀)))

-- Based path induction over a contractible total, and its β-rule.
contrJ : {A : Set} {B : A → Set} (cB : isContr (Σ A B)) (P : (a : A) → B a → Set) {a₀ : A} {b₀ : B a₀}
       → P a₀ b₀ → (a : A) (b : B a) → P a b
contrJ (c , k) P {a₀} {b₀} p a b = tr (λ z → P (fst z) (snd z)) (sym (k (a₀ , b₀)) ∙ k (a , b)) p

-- Paths in a contractible type are unique.
contr-canon : {A : Set} (cA : isContr A) {x y : A} (p : x ≡ y) → p ≡ sym (snd cA x) ∙ snd cA y
contr-canon cA {x} refl = sym (∙-invˡ (snd cA x))

contr-path : {A : Set} → isContr A → {x y : A} (p q : x ≡ y) → p ≡ q
contr-path cA p q = contr-canon cA p ∙ sym (contr-canon cA q)

Σ-contr : {A : Set} {B : A → Set} → isContr A → ((a : A) → isContr (B a)) → isContr (Σ A B)
Σ-contr {A} {B} (a₀ , ka) hb =
  (a₀ , fst (hb a₀)) , λ { (a , b) → lem a (ka a) b }
  where
    lem : (a : A) (p : a₀ ≡ a) (b : B a) → (a₀ , fst (hb a₀)) ≡ (a , b)
    lem .a₀ refl b = ap (λ b' → a₀ , b') (snd (hb a₀) b)

------------------------------------------------------------------------
-- Tables.

tabPath : {a b : ℕᵉ} {P : Thᵉ a b → Set} {f g : (θ : Thᵉ a b) → P θ}
        → ((θ : Thᵉ a b) → f θ ≡ g θ) → tab {a} {b} {P} f ≡ tab {a} {b} {P} g
tabPath {zero}  {zero}  e = e done
tabPath {suc a} {zero}  e = refl
tabPath {zero}  {suc b} {P} e = tabPath {zero} {b} {λ θ → P (skip θ)} (λ θ → e (skip θ))
tabPath {suc a} {suc b} {P} e =
  pair≡ (tabPath {a} {b} {λ θ → P (keep θ)} (λ θ → e (keep θ))) (tabPath {suc a} {b} {λ θ → P (skip θ)} (λ θ → e (skip θ)))

tabix : {a b : ℕᵉ} {P : Thᵉ a b → Set} (tw : ΠTh a b P) → tab {a} {b} {P} (ix {a} {b} {P} tw) ≡ tw
tabix {zero}  {zero}  tw = refl
tabix {suc a} {zero}  tw = refl
tabix {zero}  {suc b} {P} tw = tabix {zero} {b} {λ θ → P (skip θ)} tw
tabix {suc a} {suc b} {P} (t₁ , t₂) =
  pair≡ (tabix {a} {b} {λ θ → P (keep θ)} t₁) (tabix {suc a} {b} {λ θ → P (skip θ)} t₂)

-- A ΠTh of contractible Σs.
ΠThΣ-contr : {a b : ℕᵉ} {A : Thᵉ a b → Set} {B : (θ : Thᵉ a b) → A θ → Set}
           → ((θ : Thᵉ a b) → isContr (Σ (A θ) (B θ)))
           → isContr (Σ (ΠTh a b A) (λ w → ΠTh a b (λ θ → B θ (ix {a} {b} {A} w θ))))
ΠThΣ-contr {zero}  {zero}  h = h done
ΠThΣ-contr {suc a} {zero}  h = (tt , tt) , (λ _ → refl)
ΠThΣ-contr {zero}  {suc b} {A} {B} h = ΠThΣ-contr {zero} {b} {λ θ → A (skip θ)} {λ θ → B (skip θ)} (λ θ → h (skip θ))
ΠThΣ-contr {suc a} {suc b} {A} {B} h =
  ((fst C₁ , fst C₂) , (snd C₁ , snd C₂)) ,
  (λ { ((w₁ , w₂) , (p₁ , p₂)) →
       ap (λ (q : Σ _ _ × Σ _ _) → (fst (fst q) , fst (snd q)) , (snd (fst q) , snd (snd q)))
          (pair≡ (K₁ (w₁ , p₁)) (K₂ (w₂ , p₂))) })
  where
    r₁ = ΠThΣ-contr {a} {b} {λ θ → A (keep θ)} {λ θ → B (keep θ)} (λ θ → h (keep θ))
    r₂ = ΠThΣ-contr {suc a} {b} {λ θ → A (skip θ)} {λ θ → B (skip θ)} (λ θ → h (skip θ))
    C₁ = fst r₁
    K₁ = snd r₁
    C₂ = fst r₂
    K₂ = snd r₂
