{-# OPTIONS --without-K #-}

------------------------------------------------------------------------
-- Transporting an associator along the path of graphs that univalence gives
-- for an equivalence is conjugation by the equivalence.
--
-- A pointwise equivalence of graphs E : G ≃ H acts on composition laws by
-- conjugation (conj, in LowLevels.Level1) and on their associators by actA
-- below.  Dependent transport of an associator along the path of graphs that
-- univalence builds from E is this action, over the computation tr-Comp-ua
-- of the transport of the composition law.
--
-- This is the computation needed for the two end conditions of a dependent
-- hom of associators (Level2.CoreLemma): at the ⊤-end E is GI-⊤, at the
-- ⊥-end it is GI-⊥.
------------------------------------------------------------------------

module Cayley.LowLevels.Level2.AssociatorTransport (Ob : Set) where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences
open import Cayley.Collage.Base
open import Cayley.Recursion.Structures Ob
open import Cayley.LowLevels.Level1 Ob
open import Cayley.LowLevels.Level2.Explicit Ob using (AssocFam)

GEquiv : Graph → Graph → Set
GEquiv G H = (a b : Ob) → G a b ≃ H a b

-- The graph equivalence underlying a path of graphs.
gid : {G H : Graph} → G ≡ H → GEquiv G H
gid P a b = idtoeqv (happly (happly P a) b)

-- The action of a graph equivalence on associators.
actA : {G H : Graph} (E : GEquiv G H) (c : Comp G) → Assoc c → Assoc (conj E c)
actA E c τ a b d g f x h =
    ap (λ u → fst (E x d) (c x a d u (inv (E x a) h)))
       (inv-η (E a d) (c a b d (inv (E b d) g) (inv (E a b) f)))
  ∙ ap (fst (E x d)) (τ a b d (inv (E b d) g) (inv (E a b) f) x (inv (E x a) h))
  ∙ sym (ap (λ u → fst (E x d) (c x b d (inv (E b d) g) u))
            (inv-η (E x b) (c x a b (inv (E a b) f) (inv (E x a) h))))

-- On the identity equivalence, the action is the identity.
actA-id : {G : Graph} (c : Comp G) (τ : Assoc c)
        → τ ≡ actA (λ a b → ≃-refl) c τ
actA-id c τ =
  funext λ a → funext λ b → funext λ d → funext λ g → funext λ f →
  funext λ x → funext λ h →
    sym (∙-unitʳ (ap id (τ a b d g f x h)) ∙ ap-id (τ a b d g f x h))

tr-∙ : {A : Set ℓ} (P : A → Set ℓ') {x y z : A} (p : x ≡ y) (q : y ≡ z) (u : P x)
     → tr P (p ∙ q) u ≡ tr P q (tr P p u)
tr-∙ P refl q u = refl

-- Dependent transport along an arbitrary path of graphs.
tr-Assoc-path : {G H : Graph} (P : G ≡ H) (c : Comp G) (τ : Assoc c)
              → tr (AssocFam H) (tr-Comp-path P c) (trD AssocFam P (lift τ))
              ≡ lift (actA (gid P) c τ)
tr-Assoc-path refl c τ = ap lift (actA-id c τ)

-- Dependent transport along the path built by univalence.
tr-Assoc-ua : {G H : Graph} (E : GEquiv G H) (c : Comp G) (τ : Assoc c)
            → tr (AssocFam H) (tr-Comp-ua E c) (trD AssocFam (graph-ua E) (lift τ))
            ≡ lift (actA E c τ)
tr-Assoc-ua {H = H} E c τ =
    tr-∙ (AssocFam H) (tr-Comp-path (graph-ua E) c)
         (ap (λ E' → lift (conj E' c)) (graph-ua-idtoeqv E))
         (trD AssocFam (graph-ua E) (lift τ))
  ∙ ap (tr (AssocFam H) (ap (λ E' → lift (conj E' c)) (graph-ua-idtoeqv E)))
       (tr-Assoc-path (graph-ua E) c τ)
  ∙ along (graph-ua-idtoeqv E)
  where
    along : {E₀ E₁ : GEquiv _ H} (w : E₀ ≡ E₁)
          → tr (AssocFam H) (ap (λ E' → lift (conj E' c)) w) (lift (actA E₀ c τ))
          ≡ lift (actA E₁ c τ)
    along refl = refl

-- Transport of a lifted associator along a path of lifted composition laws.
tr-AssocFam-lift : {H : Graph} {c c' : Comp H} (e : lift c ≡ lift c') (β : Assoc c)
                 → tr (AssocFam H) e (lift β) ≡ lift (tr Assoc (ap lower e) β)
tr-AssocFam-lift refl β = refl

-- A path factors through any other path with the same source.
factor : {A : Set ℓ} {x y z : A} (t : x ≡ y) (e : x ≡ z) → e ≡ t ∙ (sym t ∙ e)
factor refl e = refl

-- The end condition of a dependent hom of associators, computed: along
-- the univalence path of E, with composition laws matched by e, the end
-- condition says that the conjugated associator, transported along the
-- matching of composition laws, is α.
endAssoc : {G H : Graph} (E : GEquiv G H) (c : Comp G) (τ : Assoc c)
           {m : Comp H} (e : tr S₀ (graph-ua E) (lift c) ≡ lift m) (α : Assoc m)
         → (tr (AssocFam H) e (trD AssocFam (graph-ua E) (lift τ)) ≡ lift α)
         ≃ (tr Assoc (ap lower (sym (tr-Comp-ua E c) ∙ e)) (actA E c τ) ≡ α)
endAssoc {H = H} E c τ e α = pre∙ (sym π) ● lift-pathE
  where
    t  = tr-Comp-ua E c
    e' = sym t ∙ e
    X  = trD AssocFam (graph-ua E) (lift τ)

    π : tr (AssocFam H) e X ≡ lift (tr Assoc (ap lower e') (actA E c τ))
    π = ap (λ r → tr (AssocFam H) r X) (factor t e)
      ∙ tr-∙ (AssocFam H) t e' X
      ∙ ap (tr (AssocFam H) e') (tr-Assoc-ua E c τ)
      ∙ tr-AssocFam-lift e' (actA E c τ)

------------------------------------------------------------------------
-- Transport of associators along a path of composition laws, pointwise.
-- (The companion of the step T2 of SHP-comp, which makes the end
-- conditions on composition laws pointwise.)

module _ {G : Graph} {c₁ c₂ : Comp G} (q : c₁ ≡ c₂) where

  -- The pointwise form of q.
  q' : (a b d : Ob) (g : G b d) (f : G a b) → c₁ a b d g f ≡ c₂ a b d g f
  q' a b d g f = happly (happly (happly (happly (happly q a) b) d) g) f

  apL : (a b d : Ob) (g : G b d) (f : G a b) (x : Ob) (h : G x a)
      → ap (λ c → c x a d (c a b d g f) h) q
      ≡ ap (λ u → c₁ x a d u h) (q' a b d g f) ∙ q' x a d (c₂ a b d g f) h
  apL a b d g f x h = lem q
    where
      lem : {c₂ : Comp G} (q : c₁ ≡ c₂)
          → ap (λ c → c x a d (c a b d g f) h) q
          ≡ ap (λ u → c₁ x a d u h)
               (happly (happly (happly (happly (happly q a) b) d) g) f)
            ∙ happly (happly (happly (happly (happly q x) a) d) (c₂ a b d g f)) h
      lem refl = refl

  apR : (a b d : Ob) (g : G b d) (f : G a b) (x : Ob) (h : G x a)
      → ap (λ c → c x b d g (c x a b f h)) q
      ≡ ap (λ u → c₁ x b d g u) (q' x a b f h) ∙ q' x b d g (c₂ x a b f h)
  apR a b d g f x h = lem q
    where
      lem : {c₂ : Comp G} (q : c₁ ≡ c₂)
          → ap (λ c → c x b d g (c x a b f h)) q
          ≡ ap (λ u → c₁ x b d g u)
               (happly (happly (happly (happly (happly q x) a) b) f) h)
            ∙ happly (happly (happly (happly (happly q x) b) d) g) (c₂ x a b f h)
      lem refl = refl

  -- Transport of an associator along q, pointwise.
  tr-Assoc : (β : Assoc c₁) (a b d : Ob) (g : G b d) (f : G a b) (x : Ob) (h : G x a)
           → tr Assoc q β a b d g f x h
           ≡ sym (ap (λ c → c x a d (c a b d g f) h) q)
             ∙ β a b d g f x h
             ∙ ap (λ c → c x b d g (c x a b f h)) q
  tr-Assoc β a b d g f x h = lem q
    where
      lem : {c₂ : Comp G} (q : c₁ ≡ c₂)
          → tr Assoc q β a b d g f x h
          ≡ sym (ap (λ c → c x a d (c a b d g f) h) q)
            ∙ β a b d g f x h
            ∙ ap (λ c → c x b d g (c x a b f h)) q
      lem refl = sym (∙-unitʳ (β a b d g f x h))
