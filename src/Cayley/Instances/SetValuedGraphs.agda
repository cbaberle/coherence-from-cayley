{-# OPTIONS --without-K #-}

------------------------------------------------------------------------
-- On a graph whose types of arrows are sets, an ∞-semicategory structure is
-- just an associative composition.
--
-- Let G be a graph whose hom-types are sets.  The proof is an internal
-- induction over the stages of the recursion, which shows that for every n:
--
--   (B) the map  mul : S n G → Comp G  is an embedding, and
--   (C) its fibre over every *associative* composition is inhabited.
--
-- So a level-n structure on G is the same thing as an associative
-- composition, for every n, and an associative composition on a set-valued
-- graph extends uniquely to an ∞-semicategory structure (SC-on).  In
-- particular the structure δ on Δ₊ᵒᵖ exists (Instances.SimplexStructure).
--
-- The proof needs neither the explicit description of the cells
-- (Correctness) nor the contractibility in Ax∞: it works for any choice of
-- oracles, i.e. for stageAt' n p and every partial tower p.
--
--   * Uniqueness.  A hom of level-n structures restricts, along mul, to a
--     hom of compositions, and those are functoriality witnesses
--     (Level2.Base.ΘInv, using PA), which into a set form a proposition.
--     Since mul is an embedding on the collage graphs, the section is
--     determined; its ends are paths in sets.  So top cells are
--     propositions, and the embedding property passes to the next level.
--   * Existence.  Given a structure s over an associative m, a top cell is
--     built pointwise on the collage of L m: at each p, the induction
--     hypothesis gives a structure over the normal-form composition at p.
--     That composition is associative, by the level-2 core lemma
--     (Level2.CoreLemma.CoreA3), because a hexagon of paths in a set always
--     has a filler.  The ends and the restriction condition hold because the
--     relevant types are propositions.
------------------------------------------------------------------------

module Cayley.Instances.SetValuedGraphs (Ob : Set) where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Propositions
open import Cayley.Foundations.Equivalences
open import Cayley.Collage.Base
open import Cayley.Recursion.Structures Ob
open import Cayley.LowLevels.Level1 Ob using (S₀ ; isFunctor ; Assoc)
open import Cayley.LowLevels.Level2.Explicit Ob using (refl-assoc)
open import Cayley.LowLevels.Level2.Base Ob using (ΘInv)
open import Cayley.LowLevels.Level2.CoreLemma Ob using (CoreA3)

------------------------------------------------------------------------
-- Sets.

isSet : Set ℓ → Set ℓ
isSet A = (x y : A) → isProp (x ≡ y)

isSetG : Graph → Set
isSetG G = (a b : Ob) → isSet (G a b)

prop→set : {A : Set ℓ} → isProp A → isSet A
prop→set h x y p q = isProp→isSet h p q

equiv-prop : {A : Set ℓ} {B : Set ℓ'} → A ≃ B → isProp B → isProp A
equiv-prop e hB x y = sym (inv-η e x) ∙ ap (inv e) (hB (fst e x) (fst e y)) ∙ inv-η e y

Σ-isProp : {A : Set ℓ} {B : A → Set ℓ'} → isProp A → ((a : A) → isProp (B a)) → isProp (Σ A B)
Σ-isProp hA hB (a , b) (a' , b') = Σ-path (hA a a') (hB a' _ b')

×-isProp : {A : Set ℓ} {B : Set ℓ'} → isProp A → isProp B → isProp (A × B)
×-isProp hA hB = Σ-isProp hA (λ _ → hB)

private
  Σ-split : {A : Set ℓ} {B : A → Set ℓ'} {u v : Σ A B} → u ≡ v
          → Σ (fst u ≡ fst v) (λ p → tr B p (snd u) ≡ snd v)
  Σ-split refl = refl , refl

  Σ-split-path : {A : Set ℓ} {B : A → Set ℓ'} {u v : Σ A B} (q : u ≡ v)
               → Σ-path (fst (Σ-split q)) (snd (Σ-split q)) ≡ q
  Σ-split-path {u = a , b} refl = refl

Σ-isSet : {A : Set ℓ} {B : A → Set ℓ'} → isSet A → ((a : A) → isSet (B a)) → isSet (Σ A B)
Σ-isSet hA hB u v q q' =
    sym (Σ-split-path q)
  ∙ ap (λ z → Σ-path (fst z) (snd z))
       (Σ-isProp (hA (fst u) (fst v)) (λ p → hB (fst v) _ _) (Σ-split q) (Σ-split q'))
  ∙ Σ-split-path q'

Π-isSet : {A : Set ℓ} {B : A → Set ℓ'} → ((x : A) → isSet (B x)) → isSet ((x : A) → B x)
Π-isSet h f g = equiv-prop happlyE (isProp-Π (λ x → h x (f x) (g x)))

Lift-isSet : {A : Set} → isSet A → isSet (Lift₁ A)
Lift-isSet h x y = equiv-prop lift-pathE (h (lower x) (lower y))

fib-isSet : {A : Set ℓ} {B : Set ℓ'} (f : A → B) (y : B) → isSet A → isSet B → isSet (fib f y)
fib-isSet f y hA hB = Σ-isSet hA (λ x → prop→set (hB (f x) y))

-- The fibre of f ∘ fst over c, for a family of propositions T.
fib-fst-prop : {A : Set ℓ} {T : A → Set ℓ'} {C : Set ℓ''} (f : A → C) (c : C)
             → isProp (fib f c) → ((a : A) → isProp (T a))
             → isProp (fib (λ (x : Σ A T) → f (fst x)) c)
fib-fst-prop {T = T} f c hf hT =
  equiv-prop ( (λ { ((a , t) , q) → (a , q) , t })
             , qinv→isEquiv (λ { ((a , q) , t) → (a , t) , q }) (λ _ → refl) (λ _ → refl))
             (Σ-isProp hf (λ z → hT (fst z)))

------------------------------------------------------------------------
-- Set-valued graphs.

Comp-isSet : {G : Graph} → isSetG G → isSet (Comp G)
Comp-isSet hG = Π-isSet λ a → Π-isSet λ b → Π-isSet λ c → Π-isSet λ _ → Π-isSet λ _ → hG a c

Yon-isSet : {G : Graph} → isSetG G → isSetG (Yon G)
Yon-isSet hG a b = Π-isSet λ x → Π-isSet λ _ → hG x b

GIG-isSet : {H K : Graph} → isSetG H → isSetG K → (F : GMap H K) (p : hProp) → isSetG (GIG F p)
GIG-isSet hH hK F p a b =
  Σ-isSet (hK a b) (λ y → Π-isSet (λ _ → fib-isSet (F a b) y (hH a b) (hK a b)))

isFunctor-isProp : {H K : Graph} → isSetG K → (F : GMap H K) (m : Comp H) (n : Comp K)
                 → isProp (isFunctor F m n)
isFunctor-isProp hK F m n =
  isProp-Π λ a → isProp-Π λ b → isProp-Π λ c → isProp-Π λ _ → isProp-Π λ _ → hK a c _ _

-- Homs of compositions into a set-valued graph form a proposition (PA).
HomS₀-isProp : {H K : Graph} → isSetG K → (F : GMap H K) (m : Comp H) (n : Comp K)
             → isProp (Hom S₀ F (lift m) (lift n))
HomS₀-isProp hK F m n = equiv-prop (≃-sym (ΘInv F m n)) (isFunctor-isProp hK F m n)

------------------------------------------------------------------------
-- What each stage satisfies on set-valued graphs.

record Good (st : Stage) : Set₁ where
  field
    gA : {G : Graph} → isSetG G → isSet (Str st G)
    gB : {G : Graph} → isSetG G → (m : Comp G) → isProp (fib (mul st) m)
    gC : {G : Graph} → isSetG G → (m : Comp G) → Assoc m → fib (mul st) m
    gD : {H K : Graph} → isSetG H → isSetG K → (F : GMap H K) (s : Str st H) (t : Str st K)
       → isProp (Hom (Prev st) F (down st s) (down st t))
    gE : (Ob' : Set) (P : Ob → Ob' → Set) → mul st (can st Ob' P) ≡ famcomp P

open Good

------------------------------------------------------------------------
-- Homs of structures are propositions, given (A) and (B).

module _ (st : Stage)
         (A : {G : Graph} → isSetG G → isSet (Str st G))
         (B : {G : Graph} → isSetG G → (m : Comp G) → isProp (fib (mul st) m)) where

  HomProp : {H K : Graph} → isSetG H → isSetG K → (F : GMap H K) (s : Str st H) (t : Str st K)
          → isProp (Hom (Str st) F s t)
  HomProp {H} {K} hH hK F s t (σ₁ , a₁ , b₁) (σ₂ , a₂ , b₂) =
    Σ-path σp (×-isProp (A hH _ _) (A hK _ _) _ _)
    where
      μ : {G : Graph} → Str st G → S₀ G
      μ x = lift (mul st x)

      r : (fst (restrict {S = Str st} {S' = S₀} μ (σ₁ , a₁ , b₁)))
        ≡ (fst (restrict {S = Str st} {S' = S₀} μ (σ₂ , a₂ , b₂)))
      r = ap fst (HomS₀-isProp hK F (mul st s) (mul st t)
                    (restrict {S = Str st} {S' = S₀} μ (σ₁ , a₁ , b₁))
                    (restrict {S = Str st} {S' = S₀} μ (σ₂ , a₂ , b₂)))

      q : (p : hProp) → mul st (σ₁ p) ≡ mul st (σ₂ p)
      q p = ap lower (happly r p)

      σp : σ₁ ≡ σ₂
      σp = funext λ p → ap fst (B (GIG-isSet hH hK F p) (mul st (σ₂ p)) (σ₁ p , q p) (σ₂ p , refl))

------------------------------------------------------------------------
-- Existence of top cells over associative compositions.

module _ (st : Stage) (g : Good st) where

  TopProp : {G : Graph} → isSetG G → (s : Str st G) → isProp (Top st s)
  TopProp {G} hG s =
    Σ-isProp (HomProp st (gA g) (gB g) hG (Yon-isSet hG) (L (mul st s)) s (can st Ob (YonP G)))
             (λ h → prop→set (gD g hG (Yon-isSet hG) (L (mul st s)) s (can st Ob (YonP G))) _ _)

  TopEx : {G : Graph} → isSetG G → (s : Str st G) → Assoc (mul st s) → Top st s
  TopEx {G} hG s α = h , gD g hG hY F s (can st Ob (YonP G)) _ _
    where
      m = mul st s
      F = L m
      n = famcomp (YonP G)
      hY = Yon-isSet hG

      φ : isFunctor F m n
      φ a b c g' f = funext λ x → funext λ k → α a b c g' f x k

      τc : Hom S₀ F (lift m) (lift n)
      τc = fst (ΘInv F m n) φ

      -- The normal-form compositions on the collage are associative: the
      -- hexagon of the level-2 core lemma is a 2-path in a set.
      assocColl : (p : hProp) → Assoc (lower (fst τc p))
      assocColl p =
        lower (fst (inv (CoreA3 F m n φ α (refl-assoc G))
                        (λ a b d x g' f k → hY x d _ _ _ _)) p)

      hC : (p : hProp) → isSetG (GIG F p)
      hC p = GIG-isSet hG hY F p

      σ : (p : hProp) → Str st (GIG F p)
      σ p = fst (gC g (hC p) (lower (fst τc p)) (assocColl p))

      σm : (p : hProp) → mul st (σ p) ≡ lower (fst τc p)
      σm p = snd (gC g (hC p) (lower (fst τc p)) (assocColl p))

      pathT : mul st (tr (Str st) (GIG-⊤ F) (σ ⊤ₚ)) ≡ m
      pathT = sym (tr-nat (Str st) Comp (mul st) (GIG-⊤ F) (σ ⊤ₚ))
            ∙ ap (tr Comp (GIG-⊤ F)) (σm ⊤ₚ)
            ∙ tr-nat S₀ Comp lower (GIG-⊤ F) (fst τc ⊤ₚ)
            ∙ ap lower (fst (snd τc))

      pathB : mul st (tr (Str st) (GIG-⊥ F) (σ ⊥ₚ)) ≡ n
      pathB = sym (tr-nat (Str st) Comp (mul st) (GIG-⊥ F) (σ ⊥ₚ))
            ∙ ap (tr Comp (GIG-⊥ F)) (σm ⊥ₚ)
            ∙ tr-nat S₀ Comp lower (GIG-⊥ F) (fst τc ⊥ₚ)
            ∙ ap lower (snd (snd τc))

      endT : tr (Str st) (GIG-⊤ F) (σ ⊤ₚ) ≡ s
      endT = ap fst (gB g hG m (tr (Str st) (GIG-⊤ F) (σ ⊤ₚ) , pathT) (s , refl))

      endB : tr (Str st) (GIG-⊥ F) (σ ⊥ₚ) ≡ can st Ob (YonP G)
      endB = ap fst (gB g hY n (tr (Str st) (GIG-⊥ F) (σ ⊥ₚ) , pathB)
                                (can st Ob (YonP G) , gE g Ob (YonP G)))

      h : Hom (Str st) F s (can st Ob (YonP G))
      h = σ , endT , endB

------------------------------------------------------------------------
-- The base stage and the inductive step.

good₀ : Good stage₀
gA good₀ hG = Lift-isSet (Comp-isSet hG)
gB good₀ hG m (x , p) (y , q) = Σ-path (ap lift (p ∙ sym q)) (Comp-isSet hG _ _ _ _)
gC good₀ hG m α = lift m , refl
gD good₀ hH hK F s t (σ , a , b) (σ' , a' , b') =
  Σ-path refl (×-isProp ⊤₁-path-prop ⊤₁-path-prop _ _)
gE good₀ Ob' P = refl

goodStep : (st : Stage) (c : Oracle st) → Good st → Good (step st c)
gA (goodStep st c g) hG = Σ-isSet (gA g hG) (λ s → prop→set (TopProp st g hG s))
gB (goodStep st c g) hG m = fib-fst-prop (mul st) m (gB g hG m) (TopProp st g hG)
gC (goodStep st c g) hG m α =
  let (s , e) = gC g hG m α
  in (s , TopEx st g hG s (tr Assoc (sym e) α)) , e
gD (goodStep st c g) hH hK F s t = HomProp st (gA g) (gB g) hH hK F (fst s) (fst t)
gE (goodStep st c g) Ob' P = gE g Ob' P

-- Every stage of every partial tower is good, at Ob.
good : (n : ℕ) (p : Partial' n) → Good (stageAt' n p Ob)
good zero    _       = good₀
good (suc n) (p , c) = goodStep (stageAt' n p Ob) (c Ob) (good n p)

------------------------------------------------------------------------
-- The theorem: on a set-valued graph, level-n structures over an
-- associative composition exist and are unique, for every n.

module _ {G : Graph} (hG : isSetG G) where

  S-unique : (n : ℕ) (m : Comp G) → isProp (fib (mul (Stage∞ n)) m)
  S-unique n = gB (good n (canon n)) hG

  S-exists : (n : ℕ) (m : Comp G) → Assoc m → fib (mul (Stage∞ n)) m
  S-exists n = gC (good n (canon n)) hG

  S-contr : (n : ℕ) (m : Comp G) → Assoc m → isContr (fib (mul (Stage∞ n)) m)
  S-contr n m α = inhab-prop→contr (S-unique n m) (S-exists n m α)

  -- An associative composition on a set-valued graph extends to an
  -- ∞-semicategory structure.
  SC-on : (m : Comp G) → Assoc m → Σ (SC G) (λ δ → lower (fst δ 0) ≡ m)
  SC-on m α = (s , compat) , snd (S-exists 0 m α)
    where
      s : (n : ℕ) → S n G
      s n = fst (S-exists n m α)

      compat : (n : ℕ) → fst (s (suc n)) ≡ s n
      compat n = ap fst (S-unique n m (fst (s (suc n)) , snd (S-exists (suc n) m α))
                                      (s n , snd (S-exists n m α)))

  -- … and the extension is unique.
  SC-unique : (m : Comp G) (α : Assoc m) (d : Σ (SC G) (λ δ → lower (fst δ 0) ≡ m))
            → SC-on m α ≡ d
  SC-unique m α ((s' , c') , e') =
    Σ-path (Σ-path (funext sp) (isProp-Π (λ n → gA (good n (canon n)) hG _ _) _ _))
           (Comp-isSet hG _ _ _ _)
    where
      s : (n : ℕ) → S n G
      s n = fst (S-exists n m α)

      mul' : (n : ℕ) → mul (Stage∞ n) (s' n) ≡ m
      mul' zero    = e'
      mul' (suc n) = ap (mul (Stage∞ n)) (c' n) ∙ mul' n

      sp : (n : ℕ) → s n ≡ s' n
      sp n = ap fst (S-unique n m (s n , snd (S-exists n m α)) (s' n , mul' n))

  SC-contr : (m : Comp G) → Assoc m → isContr (Σ (SC G) (λ δ → lower (fst δ 0) ≡ m))
  SC-contr m α = SC-on m α , SC-unique m α
