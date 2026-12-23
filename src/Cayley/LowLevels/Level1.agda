{-# OPTIONS --without-K #-}

------------------------------------------------------------------------
-- Correctness at level 1: a structure of level 1 on a graph is a composition
-- law with an associator.
--
--  * SHP-comp: a homomorphism of level-0 structures (composition laws)
--    in the sense of the hom operator is exactly a functor:
--      Hom S₀ F (lift m) (lift n)
--        ≃  (∀ a b c g f → F (m g f) ≡ n (F g) (F f))
--
--  * S₁≃Assoc: a level-1 structure is exactly an associative composition:
--      S 1 H  ≃  Σ (m : Comp H). (∀ … → (g ∘ f) ∘ h ≡ g ∘ (f ∘ h))
--
-- The first uses PA (through Collage.HomomorphismPrincipleBinary); the
-- second follows from the first, because the Cayley map L m is a functor
-- into the strict target Yon H exactly when m is associative.  Ax∞ is not
-- used: the level-1 types do not mention any oracle.
------------------------------------------------------------------------

module Cayley.LowLevels.Level1 (Ob : Set) where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Propositions
open import Cayley.Foundations.Equivalences
open import Cayley.Collage.Base
open import Cayley.Collage.HomomorphismPrincipleBinary
open import Cayley.Recursion.Structures Ob

------------------------------------------------------------------------
-- Transport of a composition law along a path of graphs.

S₀ : Graph → Set₁
S₀ G = Lift₁ (Comp G)

conj : {G H : Graph} → ((a b : Ob) → G a b ≃ H a b) → Comp G → Comp H
conj e c a b d g f = fst (e a d) (c a b d (inv (e b d) g) (inv (e a b) f))

tr-Comp-path : {G H : Graph} (P : G ≡ H) (c : Comp G)
             → tr S₀ P (lift c) ≡ lift (conj (λ a b → idtoeqv (happly (happly P a) b)) c)
tr-Comp-path refl c = refl

graph-ua-idtoeqv : {G H : Graph} (e : (a b : Ob) → G a b ≃ H a b)
                 → (λ a b → idtoeqv (happly (happly (graph-ua e) a) b)) ≡ e
graph-ua-idtoeqv e = funext (λ a → funext (λ b →
    ap idtoeqv ( ap (λ q → happly q b)
                    (happly (happly-funext (λ a' → funext (λ b' → ua (e a' b')))) a)
               ∙ happly (happly-funext (λ b' → ua (e a b'))) b )
  ∙ ua-β (e a b)))

tr-Comp-ua : {G H : Graph} (e : (a b : Ob) → G a b ≃ H a b) (c : Comp G)
           → tr S₀ (graph-ua e) (lift c) ≡ lift (conj e c)
tr-Comp-ua e c = tr-Comp-path (graph-ua e) c
               ∙ ap (λ E → lift (conj E c)) (graph-ua-idtoeqv e)

-- Paths of composition laws are pointwise.
CompPathE : {G : Graph} {c c' : Comp G}
          → (c ≡ c') ≃ ((a b d : Ob) (g : G b d) (f : G a b) → c a b d g f ≡ c' a b d g f)
CompPathE = happlyE ● Π-fib (λ a → happlyE ● Π-fib (λ b → happlyE ● Π-fib (λ d → happly₂E)))

------------------------------------------------------------------------
-- The structure-homomorphism principle for composition laws.

isFunctor : {H K : Graph} → GMap H K → Comp H → Comp K → Set
isFunctor {H} F m n =
  (a b c : Ob) (g : H b c) (f : H a b) → F a c (m a b c g f) ≡ n a b c (F b c g) (F a b f)

module _ {H K : Graph} (F : GMap H K) (m : Comp H) (n : Comp K) where

  private
    e⊤ : (a b : Ob) → GIG F ⊤ₚ a b ≃ H a b
    e⊤ a b = GI-⊤ (F a b)

    e⊥ : (a b : Ob) → GIG F ⊥ₚ a b ≃ K a b
    e⊥ a b = GI-⊥ (F a b)

    liftΠ : ((p : hProp) → Comp (GIG F p)) ≃ ((p : hProp) → S₀ (GIG F p))
    liftΠ = (λ σ p → lift (σ p))
          , qinv→isEquiv (λ σ p → lower (σ p)) (λ _ → refl) (λ _ → refl)

    Ends : ((p : hProp) → S₀ (GIG F p)) → Set₁
    Ends σ = (tr S₀ (GIG-⊤ F) (σ ⊤ₚ) ≡ lift m) × (tr S₀ (GIG-⊥ F) (σ ⊥ₚ) ≡ lift n)

    T1 : Hom S₀ F (lift m) (lift n)
       ≃ Σ ((p : hProp) → Comp (GIG F p))
           (λ σ → (conj e⊤ (σ ⊤ₚ) ≡ m) × (conj e⊥ (σ ⊥ₚ) ≡ n))
    T1 = ≃-sym (Σ-base liftΠ Ends)
       ● Σ-fib (λ σ → ×-equiv (pre∙ (sym (tr-Comp-ua e⊤ (σ ⊤ₚ))) ● lift-pathE)
                              (pre∙ (sym (tr-Comp-ua e⊥ (σ ⊥ₚ))) ● lift-pathE))

    T2 = Σ-fib (λ (σ : (p : hProp) → Comp (GIG F p)) →
           ×-equiv (CompPathE {c = conj e⊤ (σ ⊤ₚ)} {c' = m})
                   (CompPathE {c = conj e⊥ (σ ⊥ₚ)} {c' = n}))

    T3 : Σ ((p : hProp) → Comp (GIG F p))
           (λ σ → ((a b d : Ob) (g : H b d) (f : H a b)
                     → conj e⊤ (σ ⊤ₚ) a b d g f ≡ m a b d g f)
                × ((a b d : Ob) (g : K b d) (f : K a b)
                     → conj e⊥ (σ ⊥ₚ) a b d g f ≡ n a b d g f))
       ≃ ((a b d : Ob) → Bin.BinHom (F b d) (F a b) (F a d) (m a b d) (n a b d))
    T3 = (λ { (σ , h⊤ , h⊥) a b d → (λ p → σ p a b d) , h⊤ a b d , h⊥ a b d })
       , qinv→isEquiv
           (λ k → (λ p a b d → fst (k a b d) p)
                , (λ a b d → fst (snd (k a b d)))
                , (λ a b d → snd (snd (k a b d))))
           (λ _ → refl) (λ _ → refl)

    T4 : ((a b d : Ob) → Bin.BinHom (F b d) (F a b) (F a d) (m a b d) (n a b d))
       ≃ isFunctor F m n
    T4 = Π-fib (λ a → Π-fib (λ b → Π-fib (λ d →
           Bin.SHP-bin (F b d) (F a b) (F a d) (m a b d) (n a b d))))

  -- (abstract: only the type of this equivalence is used downstream, and
  -- unfolding it during conversion checking is very expensive)
  abstract
    SHP-comp : Hom S₀ F (lift m) (lift n) ≃ isFunctor F m n
    SHP-comp = T1 ● T2 ● T3 ● T4

------------------------------------------------------------------------
-- Level 1: associativity.

Assoc : {H : Graph} → Comp H → Set
Assoc {H} m = (a b c : Ob) (g : H b c) (f : H a b) (x : Ob) (h : H x a)
            → m x a c (m a b c g f) h ≡ m x b c g (m x a b f h)

-- Hom data valued in the trivial structure is contractible.
Hom⊤-contr : {H K : Graph} (F : GMap H K) {s t : ⊤₁}
           → isContr (Hom (λ _ → ⊤₁) F s t)
Hom⊤-contr F = ((λ _ → tt₁) , refl , refl)
             , λ { (σ , e₁ , e₂) → Σ-path refl (×-path (sym (⊤₁-path e₁)) (sym (⊤₁-path e₂))) }

-- At level 0 the coherence condition on a top cell is vacuous.
Top₀E : {H : Graph} (m : Comp H)
      → Top stage₀ (lift m) ≃ Hom S₀ (L m) (lift m) (lift (famcomp (YonP H)))
Top₀E {H} m = Σ-contr-fib (λ h →
  isContr-path (Hom⊤-contr (L m)) (restrict (down stage₀) h) (ι stage₀ (lift m)))

-- Top cells over a composition law are associators.
abstract
  Top₀≃Assoc : {H : Graph} (m : Comp H) → Top stage₀ (lift m) ≃ Assoc m
  Top₀≃Assoc {H} m =
      Top₀E m
    ● SHP-comp (L m) m (famcomp (YonP H))
    ● Π-fib (λ a → Π-fib (λ b → Π-fib (λ c → Π-fib (λ g → Π-fib (λ f → happly₂E)))))

S₁≃Assoc : {H : Graph} → S 1 H ≃ Σ (Comp H) Assoc
S₁≃Assoc {H} =
    ≃-sym (Σ-base liftE (λ s → Top stage₀ {H} s))
  ● Σ-fib Top₀≃Assoc

------------------------------------------------------------------------
-- An explicit level-0 oracle: composition of functions is associative
-- by refl, so the canonical structures on family graphs have top cells.
-- (This is the existence half of the n = 1 instance of Ax∞; the
-- uniqueness half, for oracles polymorphic in Ob, is Level2.Oracle.)

oracle₀ : Oracle stage₀
oracle₀ Ob' P = inv (Top₀≃Assoc (famcomp P)) (λ a b c g f x h → refl)
