{-# OPTIONS --without-K #-}

------------------------------------------------------------------------
-- The structure identity principle for composition laws and associators:
-- transport along an equivalence of graphs lands on a given structure
-- exactly when the equivalence is a homomorphism to it.
--
-- For a graph equivalence E : G ≃ H, transporting a structure on G along
-- graph-ua E lands on a given structure on H exactly when the forward maps
-- of E form an explicit (relational) hom between them:
--
--   SIP₀ : (tr S₀ (graph-ua E) (lift m) ≡ u) ≃ isFunctor (fE E) m (lower u)
--   SIP₁ : over a base path e₀,
--          (tr AssocFam e₀ (trD AssocFam (graph-ua E) (lift α)) ≡ lift α')
--          ≃ Hex' (fE E) m (lower u) (SIP₀ e₀) α α'
--
-- Proof: by path induction on graph paths (for E = gid P) and then on the
-- base path, the statement reduces to: relational homs along the identity,
-- over the identity hom, are paths.  General E follows along
-- graph-ua-idtoeqv.
--
-- This is how the ends of a hom are analysed in the induction: at the
-- ⊤-end the relevant equivalence is GI-⊤, whose forward map is a strict
-- homomorphism out of a normal-form structure, so its relational hom
-- data is explicit.
------------------------------------------------------------------------

module Cayley.LowLevels.Level3.IdentityPrinciple1 (Ob : Set) where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences
open import Cayley.Collage.Base
open import Cayley.Recursion.Structures Ob
open import Cayley.LowLevels.Level1 Ob using (S₀ ; isFunctor ; Assoc ; CompPathE ; graph-ua-idtoeqv)
open import Cayley.LowLevels.Level2.Explicit Ob using (AssocFam)
open import Cayley.LowLevels.Level2.AssociatorTransport Ob using (GEquiv ; gid)
open import Cayley.LowLevels.Level2.CoreLemma Ob using (Hex' ; AssocPathE)

fE : {G H : Graph} → GEquiv G H → GMap G H
fE E a b = fst (E a b)

symE : {A : Set ℓ} {x y : A} → (x ≡ y) ≃ (y ≡ x)
symE = sym , qinv→isEquiv sym ss ss
  where
    ss : {A : Set _} {x y : A} (p : x ≡ y) → sym (sym p) ≡ p
    ss refl = refl

-- Post-composition with a path, with an explicit forward map (so that
-- its value on refl is the path itself, judgmentally).
post∙ᵉ : {A : Set ℓ} {x y z : A} (r : y ≡ z) → (x ≡ y) ≃ (x ≡ z)
post∙ᵉ r = (λ e → e ∙ r) , qinv→isEquiv (λ e → e ∙ sym r) (lem₁ r) (lem₂ r)
  where
    lem₁ : {A : Set _} {x y z : A} (r : y ≡ z) (e : x ≡ y) → (e ∙ r) ∙ sym r ≡ e
    lem₁ refl e = ∙-unitʳ (e ∙ refl) ∙ ∙-unitʳ e
    lem₂ : {A : Set _} {x y z : A} (r : y ≡ z) (e : x ≡ z) → (e ∙ sym r) ∙ r ≡ e
    lem₂ refl e = ∙-unitʳ (e ∙ refl) ∙ ∙-unitʳ e

-- The unit cell of a path under the identity map.
U : {A : Set ℓ} {x y : A} (p : x ≡ y) → ap (λ z → z) p ∙ refl ≡ p
U p = ∙-unitʳ (ap (λ z → z) p) ∙ ap-id p

-- Dependent transport of an equivalence target along a path in the base.
trE-dep : {A : Set ℓ} (P : A → Set ℓ') (Q : (a : A) → P a → Set ℓ'')
          {a b : A} (p : a ≡ b) (x : P a)
        → Q a x ≃ Q b (fst (trE P p) x)
trE-dep P Q refl x = ≃-refl

------------------------------------------------------------------------
-- Level 0.

SIP₀ᴾ : {G H : Graph} (P : G ≡ H) (m : Comp G) (u : S₀ H)
      → (tr S₀ P (lift m) ≡ u) ≃ isFunctor (fE (gid P)) m (lower u)
SIP₀ᴾ refl m u = lift-pathE ● CompPathE

SIP₀ : {G H : Graph} (E : GEquiv G H) (m : Comp G) (u : S₀ H)
     → (tr S₀ (graph-ua E) (lift m) ≡ u) ≃ isFunctor (fE E) m (lower u)
SIP₀ E m u =
    SIP₀ᴾ (graph-ua E) m u
  ● trE (λ E' → isFunctor (fE E') m (lower u)) (graph-ua-idtoeqv E)

------------------------------------------------------------------------
-- Level 1: the hexagon along the identity over the identity is a path.

private
  reorder : {G : Graph} {A : (a b d : Ob) (g : G b d) (f : G a b) (x : Ob) (h : G x a) → Set}
          → ((a b d : Ob) (g : G b d) (f : G a b) (x : Ob) (h : G x a) → A a b d g f x h)
          ≃ ((a b d x : Ob) (g : G b d) (f : G a b) (h : G x a) → A a b d g f x h)
  reorder = (λ k a b d x g f h → k a b d g f x h)
          , qinv→isEquiv (λ k a b d g f x h → k a b d x g f h) (λ _ → refl) (λ _ → refl)

  unit-flip : {A : Set} {x y : A} (p : x ≡ y) (q : x ≡ y)
            → (p ≡ q) ≃ (q ≡ ap (λ z → z) p ∙ refl)
  unit-flip p q = symE ● post∙ᵉ (sym (U p))

Hex-id : {G : Graph} (m : Comp G) (α α' : Assoc m)
       → (lift α ≡ lift α') ≃ Hex' (λ a b z → z) m m (λ a b c g f → refl) α α'
Hex-id {G} m α α' =
    lift-pathE
  ● AssocPathE {c = m}
  ● Π-fib (λ a → Π-fib (λ b → Π-fib (λ d → Π-fib (λ g → Π-fib (λ f → Π-fib (λ x → Π-fib (λ h →
      unit-flip (α a b d g f x h) (α' a b d g f x h))))))))
  ● reorder

SIP₁ᴾ : {G H : Graph} (P : G ≡ H) (m : Comp G) (u : S₀ H) (e₀ : tr S₀ P (lift m) ≡ u)
        (α : Assoc m) (α' : Assoc (lower u))
      → (tr (AssocFam H) e₀ (trD AssocFam P (lift α)) ≡ lift α')
      ≃ Hex' (fE (gid P)) m (lower u) (fst (SIP₀ᴾ P m u) e₀) α α'
SIP₁ᴾ refl m .(lift m) refl α α' = Hex-id m α α'

SIP₁ : {G H : Graph} (E : GEquiv G H) (m : Comp G) (u : S₀ H)
       (e₀ : tr S₀ (graph-ua E) (lift m) ≡ u) (α : Assoc m) (α' : Assoc (lower u))
     → (tr (AssocFam H) e₀ (trD AssocFam (graph-ua E) (lift α)) ≡ lift α')
     ≃ Hex' (fE E) m (lower u) (fst (SIP₀ E m u) e₀) α α'
SIP₁ E m u e₀ α α' =
    SIP₁ᴾ (graph-ua E) m u e₀ α α'
  ● trE-dep (λ E' → isFunctor (fE E') m (lower u))
            (λ E' ψ → Hex' (fE E') m (lower u) ψ α α')
            (graph-ua-idtoeqv E) (fst (SIP₀ᴾ (graph-ua E) m u) e₀)

-- The identity relational datum at level 1: the image of refl.
Hex-id-refl : {G : Graph} (m : Comp G) (α : Assoc m)
            → fst (Hex-id m α α) refl ≡ (λ a b d x g f h → sym (U (α a b d g f x h)))
Hex-id-refl m α = refl
