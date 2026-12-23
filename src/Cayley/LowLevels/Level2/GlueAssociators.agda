{-# OPTIONS --without-K #-}

------------------------------------------------------------------------
-- Associators of a composition law in normal form at the collage are the
-- sections of a glue type of paths.
--
-- This also has the analysis of paths in the fibres of a map: a path between
-- two points of fibres is a path in the domain with a 2-cell (FibPathE), and
-- once the path in the domain is prescribed, it is just the 2-cell
-- (FibPoint).
--
-- The parts: glue data with three arguments (g , f , h), the two normal-form
-- sides (g ∘ f) ∘ h and g ∘ (f ∘ h) of associativity over normal data n',
-- and the reduction of the end conditions of a dependent hom of associators
-- to identity-glue data.
------------------------------------------------------------------------

module Cayley.LowLevels.Level2.GlueAssociators (Ob : Set) where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences
open import Cayley.Collage.Base
open import Cayley.Recursion.Structures Ob
open import Cayley.LowLevels.Level1 Ob using (conj ; Assoc)
open import Cayley.LowLevels.Level2.Explicit Ob using (AssocFam)
open import Cayley.LowLevels.Level2.AssociatorTransport Ob using (actA ; actA-id ; tr-∙ ; GEquiv ; gid)
open import Cayley.Collage.Glue
open import Cayley.Collage.GlueEnds Ob using (tr-adj)
open import Cayley.LowLevels.GlueCompositionLaws Ob using (Φ ; C ; D ; tr-S₀-sym ; tr-S₀-sym-ua)
open import Cayley.LowLevels.Level1 Ob using (graph-ua-idtoeqv)
open import Cayley.LowLevels.Level2.Base Ob

------------------------------------------------------------------------
-- Backward transport of associators along univalence paths (explicit
-- ends for cells).

tr-Assoc-sym : {G H : Graph} (P : G ≡ H) (c : Comp H) (τ : Assoc c)
             → tr (AssocFam G) (tr-S₀-sym P c) (trD AssocFam (sym P) (lift τ))
             ≡ lift (actA (λ a b → ≃-sym (gid P a b)) c τ)
tr-Assoc-sym refl c τ = ap lift (actA-id c τ)

tr-Assoc-sym-ua : {G H : Graph} (E : GEquiv G H) (c : Comp H) (τ : Assoc c)
                → tr (AssocFam G) (tr-S₀-sym-ua E c) (trD AssocFam (sym (graph-ua E)) (lift τ))
                ≡ lift (actA (λ a b → ≃-sym (E a b)) c τ)
tr-Assoc-sym-ua {G = G} E c τ =
    tr-∙ (AssocFam G) (tr-S₀-sym (graph-ua E) c)
         (ap (λ E' → lift (conj (λ a b → ≃-sym (E' a b)) c)) (graph-ua-idtoeqv E))
         (trD AssocFam (sym (graph-ua E)) (lift τ))
  ∙ ap (tr (AssocFam G) (ap (λ E' → lift (conj (λ a b → ≃-sym (E' a b)) c)) (graph-ua-idtoeqv E)))
       (tr-Assoc-sym (graph-ua E) c τ)
  ∙ along (graph-ua-idtoeqv E)
  where
    along : {E₀ E₁ : GEquiv G _} (w : E₀ ≡ E₁)
          → tr (AssocFam G) (ap (λ E' → lift (conj (λ a b → ≃-sym (E' a b)) c)) w)
               (lift (actA (λ a b → ≃-sym (E₀ a b)) c τ))
          ≡ lift (actA (λ a b → ≃-sym (E₁ a b)) c τ)
    along refl = refl

------------------------------------------------------------------------
-- The end conditions of a dependent hom, over a hom whose end paths come
-- from the explicit chain: they become plain transports at the collage.

module _ {A : Set ℓ} {S : A → Set ℓ'} (T : (a : A) → S a → Set ℓ'') where

  endD : {x y : A} (P : x ≡ y) {u : S x} {s : S y} {s̃ : S x}
         (r : tr S (sym P) s ≡ s̃) (Q : u ≡ s̃) (v : T x u) (t : T y s)
       → (tr (T y) (inv (tr-adj S P u s ● post∙ r) Q) (trD T P v) ≡ t)
       ≃ (tr (T x) Q v ≡ tr (T x) r (trD T (sym P) t))
  endD refl refl Q v t = lemma Q v t
    where
      lemma : {u s : S _} (Q : u ≡ s) (v : T _ u) (t : T _ s)
            → (tr (T _) Q v ≡ t) ≃ (tr (T _) Q v ≡ t)
      lemma Q v t = ≃-refl

------------------------------------------------------------------------
-- Glue data with three arguments.

module _ {H K : Graph} (F : GMap H K) where

  Y₃ : Set
  Y₃ = Σ Ob (λ a → Σ Ob (λ b → Σ Ob (λ d → Σ Ob (λ x → K b d × K a b × K x a))))

  Φ₃ : Y₃ → Set
  Φ₃ (a , b , d , x , yg , yf , yh) = fib (F b d) yg × fib (F a b) yf × fib (F x a) yh

  C₃ : Y₃ → Set
  C₃ (a , b , d , x , _) = K x d

  D₃ : (y : Y₃) → C₃ y → Φ₃ y → Set
  D₃ (a , b , d , x , _) z _ = fib (F x d) z

  -- The two sides of associativity, for normal data n' of a composition
  -- law at the collage.
  module Sides (n' : GlueSHP.N (Φ F) (C F) (D F)) where

    private
      c = fst n'
      d = snd n'

    nL : GlueSHP.N Φ₃ C₃ D₃
    nL = (λ { (a , b , d' , x , yg , yf , yh) → c (x , a , d' , c (a , b , d' , yg , yf) , yh) })
       , (λ { (a , b , d' , x , yg , yf , yh) (eg , ef , eh) →
               d (x , a , d' , c (a , b , d' , yg , yf) , yh) (d (a , b , d' , yg , yf) (eg , ef) , eh) })

    nR : GlueSHP.N Φ₃ C₃ D₃
    nR = (λ { (a , b , d' , x , yg , yf , yh) → c (x , b , d' , yg , c (x , a , b , yf , yh)) })
       , (λ { (a , b , d' , x , yg , yf , yh) (eg , ef , eh) →
               d (x , b , d' , yg , c (x , a , b , yf , yh)) (eg , d (x , a , b , yf , yh) (ef , eh)) })

    open GlueId Φ₃ C₃ D₃ nL nR public

    -- Associators of the normal-form composition at the collage are
    -- sections of the identity-glue type.
    AssocSec : Set₁
    AssocSec = (p : hProp) → Assoc (lower (sec F n' p))

    curryE : AssocSec ≃ SecId
    curryE = Π-fib (λ p →
        (λ τ → λ { (a , b , d' , x , yg , yf , yh) u →
                     τ a b d' (yg , λ π → fst (u π)) (yf , λ π → fst (snd (u π))) x
                       (yh , λ π → snd (snd (u π))) })
      , qinv→isEquiv
          (λ τ' a b d' g f x h →
             τ' (a , b , d' , x , fst g , fst f , fst h)
                (λ π → snd g π , snd f π , snd h π))
          (λ _ → refl) (λ _ → refl))

------------------------------------------------------------------------
-- Generic lemmas on fibres and on paths in collages at the two ends.

-- The first component of a Σ-path built by Σ≡-from.
ap-fst-Σ≡ : {A : Set ℓ} {B : A → Set ℓ'} {u v : Σ A B}
            (z : Σ (fst u ≡ fst v) (λ q → tr B q (snd u) ≡ snd v))
          → ap fst (Σ≡-from {u = u} {v = v} z) ≡ fst z
ap-fst-Σ≡ {u = a , b} {v = .a , .b} (refl , refl) = refl

ap-ev-happly : {A : Set ℓ} {B : A → Set ℓ'} {g h : (x : A) → B x} (p : g ≡ h) (a : A)
             → ap (λ k → k a) p ≡ happly p a
ap-ev-happly refl a = refl

module _ {X Y' : Set} (f : X → Y') where

  -- Transport in fibres leaves the domain component unchanged.
  trfib : {c₁ c₂ : Y'} (q : c₁ ≡ c₂) (z : fib f c₁) → fst z ≡ fst (tr (fib f) q z)
  trfib refl z = refl

  private
    Ew : {c : Y'} {x₁ : X} (w₁ : f x₁ ≡ c) {x₂ : X} (a : x₁ ≡ x₂) (w₂ : f x₂ ≡ c)
       → (tr (λ x → f x ≡ c) a w₁ ≡ w₂) ≃ (w₁ ∙ refl ≡ ap f a ∙ w₂)
    Ew w₁ refl w₂ = pre∙ (∙-unitʳ w₁)

  -- Paths in fibres over a path in the codomain: a path in the domain and
  -- a 2-cell.
  FibPathE : {c₁ c₂ : Y'} (q : c₁ ≡ c₂) (z₁ : fib f c₁) (z₂ : fib f c₂)
           → (tr (fib f) q z₁ ≡ z₂)
           ≃ Σ (fst z₁ ≡ fst z₂) (λ a → snd z₁ ∙ q ≡ ap f a ∙ snd z₂)
  FibPathE refl (x₁ , w₁) (x₂ , w₂) = Σ≡E ● Σ-fib (λ a → Ew w₁ a w₂)

  FibPathE-fst : {c₁ c₂ : Y'} (q : c₁ ≡ c₂) (z₁ : fib f c₁) (z₂ : fib f c₂)
                 (p : tr (fib f) q z₁ ≡ z₂)
               → fst (fst (FibPathE q z₁ z₂) p) ≡ trfib q z₁ ∙ ap fst p
  FibPathE-fst refl (x₁ , w₁) (x₂ , w₂) p = Σ≡-to-fst p

  -- A path in fibres whose domain component is prescribed is a 2-cell.
  FibPoint : {c₁ c₂ : Y'} (q : c₁ ≡ c₂) (z₁ : fib f c₁) (z₂ : fib f c₂) (a₀ : fst z₁ ≡ fst z₂)
           → Σ (tr (fib f) q z₁ ≡ z₂) (λ p → trfib q z₁ ∙ ap fst p ≡ a₀)
           ≃ (snd z₁ ∙ q ≡ ap f a₀ ∙ snd z₂)
  FibPoint q z₁ z₂ a₀ =
      Σ-fib (λ p → pre∙ (FibPathE-fst q z₁ z₂ p))
    ● Σ-base (FibPathE q z₁ z₂) (λ s → fst s ≡ a₀)
    ● ( (λ { ((a , s) , r) → a , r , s })
      , qinv→isEquiv (λ { (a , r , s) → (a , s) , r }) (λ _ → refl) (λ _ → refl))
    ● Σ-singl-l {P = λ a → snd z₁ ∙ q ≡ ap f a ∙ snd z₂} a₀

  private
    to : GI f ⊤ₚ → X
    to = fst (GI-⊤ f)

    lemA : {c : Y'} {φ₁ φ₂ : ⊤ → fib f c} (k : φ₁ ≡ φ₂)
         → ap to (Σ≡-from {u = (c , φ₁)} {v = (c , φ₂)} (refl , k)) ≡ ap (λ φ → fst (φ tt)) k
    lemA refl = refl

    lemB : {c : Y'} {φ₁ φ₂ : ⊤ → fib f c} (r : (π : ⊤) → φ₁ π ≡ φ₂ π)
         → ap (λ φ → fst (φ tt)) (funext r) ≡ ap fst (r tt)
    lemB r = ap-∘ (λ φ → φ tt) fst (funext r)
           ∙ ap (ap fst) (ap-ev-happly (funext r) tt ∙ happly (happly-funext r) tt)

  -- The domain component, at ⊤, of an identity-glue path.
  apTo-Σ≡ : {c₁ c₂ : Y'} (q : c₁ ≡ c₂) (φ₁ : ⊤ → fib f c₁) (φ₂ : ⊤ → fib f c₂)
            (r : (π : ⊤) → tr (fib f) q (φ₁ π) ≡ φ₂ π)
          → ap to (Σ≡-from {u = (c₁ , φ₁)} {v = (c₂ , φ₂)}
                     (q , inv (pre∙ (sym (tr-Π-dom (λ c (π : ⊤) → fib f c) q φ₁))) (funext r)))
          ≡ trfib q (φ₁ tt) ∙ ap fst (r tt)
  apTo-Σ≡ refl φ₁ φ₂ r = lemA (funext r) ∙ lemB r
