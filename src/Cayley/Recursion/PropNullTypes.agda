{-# OPTIONS --without-K #-}

------------------------------------------------------------------------
-- The Prop-null types form a universe that satisfies the parametricity axiom
-- in plain homotopy type theory, and the axiom holds for all small types
-- exactly when every small type is Prop-null.
--
-- A type is Prop-null if every map from hProp to it is constant, and null
-- for a type I if every map from I to it is constant (in both cases,
-- coherently: the map to the constant functions is an equivalence).  Weak
-- excluded middle says that for every proposition p, either ¬p or ¬¬p holds.
--
-- Nothing here uses the parametricity axiom.  The definition of weak
-- excluded middle is in Recursion.TowerUniquenessClassical, which does not
-- use the axiom either.
--
-- 1. For any type I with two points 0 and 1 and a small proposition
--    that holds at 1 and fails at 0 (an interval), the small I-null types
--    form a universe UI satisfying PA: every map UI → A with A I-null is
--    constant (PA-UI).
-- 2. With I := hProp, this holds in plain HoTT: the Prop-null types
--    always satisfy PA (PA-UProp).  So PA for the whole universe is
--    equivalent to every small type being Prop-null (PA→allNull,
--    allNull→PA).
-- 3. Bool is Prop-null exactly when weak excluded middle fails
--    (Bool-null→¬WLEM, ¬WLEM→Bool-null); then every type with
--    decidable equality is Prop-null (¬WLEM→dec-null).  An interval
--    refutes weak excluded middle in general (interval→¬WLEM).  Under
--    weak excluded middle the Prop-null types are the propositions
--    (WLEM→null-prop).
-- 4. Maximality: a subuniverse that contains every small proposition
--    and satisfies PA lies inside the Prop-null types (maximal).
-- 5. The null types of any interval are Prop-null
--    (interval-null→Prop-null).
-- 6. Without weak excluded middle, a type with a tight apartness is
--    Prop-null (¬WLEM→apart-null).
-- 7. A converse to the structure-homomorphism principle for the identity
--    family (Collage.HomomorphismPrinciple): if dependent homs in the
--    identity family over the collage of each point of Y give paths,
--    then Y is Prop-null (SHP-id→null).
--
-- "Interval" here means two points and a small proposition that holds at one
-- and fails at the other.  The paper's theory of an interval also asks for a
-- lattice structure, which is not needed here (and whose ∨ would need
-- truncation).
------------------------------------------------------------------------

module Cayley.Recursion.PropNullTypes where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Propositions
open import Cayley.Foundations.Equivalences using (happlyE ; Σ-fib ; ε' ; τ)
open import Cayley.Recursion.TowerUniquenessClassical using (_⊎_ ; inl ; inr ; ¬_ ; WLEM)
open import Cayley.Collage.Base using (GI ; GI-⊤-path ; GI-⊥-path ; GI-⊥)

------------------------------------------------------------------------
-- Being an equivalence is a proposition.

private
  contr-≃ : {A : Set ℓ} {B : Set ℓ'} → A ≃ B → isContr A → isContr B
  contr-≃ e (c , h) = fst e c , λ y → ap (fst e) (h (inv e y)) ∙ inv-ε e y

  Σc : {A : Set ℓ} {B : A → Set ℓ'} → isContr A → ((x : A) → isContr (B x)) → isContr (Σ A B)
  Σc {B = B} (c , h) k = (c , fst (k c)) , λ { (x , y) → Σ-path (h x) (isContr→isProp (k x) _ y) }

  tr-fib : {A : Set ℓ} {B : Set ℓ'} (f : A → B) {c : B} {x y : A} (q : x ≡ y) (r : f x ≡ c)
         → tr (λ z → f z ≡ c) q r ≡ sym (ap f q) ∙ r
  tr-fib f refl r = refl

  sym-cancel : {A : Set ℓ} {x y : A} (p : x ≡ y) → sym p ∙ p ≡ refl
  sym-cancel refl = refl

  post∘E : {A : Set ℓ} {B : Set ℓ'} {C : Set ℓ''} (e : A ≃ B) → (C → A) ≃ (C → B)
  post∘E e = (λ h → fst e ∘ h)
           , qinv→isEquiv (λ k → inv e ∘ k)
               (λ h → funext (λ c → inv-η e (h c)))
               (λ k → funext (λ c → inv-ε e (k c)))

  pre∘E : {A : Set ℓ} {B : Set ℓ'} {C : Set ℓ''} (e : A ≃ B) → (B → C) ≃ (A → C)
  pre∘E e = (λ k → k ∘ fst e)
          , qinv→isEquiv (λ m → m ∘ inv e)
              (λ k → funext (λ b → ap k (inv-ε e b)))
              (λ m → funext (λ a → ap m (inv-η e a)))

-- The fibres of an equivalence are contractible.
equiv-fib-contr : {A : Set ℓ} {B : Set ℓ'} (e : A ≃ B) (b : B) → isContr (fib (fst e) b)
equiv-fib-contr {A = A} {B} e b = (inv e b , ε' e b) , λ { (a , p) → ctr a p }
  where
    ctr : (a : A) {b : B} (p : fst e a ≡ b) → _≡_ {A = fib (fst e) b} (inv e b , ε' e b) (a , p)
    ctr a refl = Σ-path (inv-η e a)
                   ( tr-fib (fst e) (inv-η e a) (ε' e (fst e a))
                   ∙ ap (λ r → sym (ap (fst e) (inv-η e a)) ∙ r) (sym (τ e a))
                   ∙ sym-cancel (ap (fst e) (inv-η e a)) )

isEquiv-isProp : {A : Set ℓ} {B : Set ℓ'} (f : A → B) → isProp (isEquiv f)
isEquiv-isProp {A = A} {B} f e₀ = isContr→isProp (Σc Lc (λ _ → Rc)) e₀
  where
    e : A ≃ B
    e = f , e₀

    Lc : isContr (Σ (B → A) (λ g → g ∘ f ~ id))
    Lc = contr-≃ (Σ-fib (λ g → happlyE)) (equiv-fib-contr (pre∘E e) id)

    Rc : isContr (Σ (B → A) (λ h → f ∘ h ~ id))
    Rc = contr-≃ (Σ-fib (λ h → happlyE)) (equiv-fib-contr (post∘E e) id)

data Bool : Set where
  tru fls : Bool

------------------------------------------------------------------------
-- 1. The null types of an interval satisfy PA.

module NullUniverse {I : Set₁} (i0 i1 : I) (e1 : I → hProp)
                    (one : ⟨ e1 i1 ⟩) (zero : ¬ ⟨ e1 i0 ⟩) where

  isNull : Set → Set₁
  isNull X = isEquiv (λ (x : X) (_ : I) → x)

  null-prop : (X : Set) → isProp (isNull X)
  null-prop X = isEquiv-isProp _

  -- Every map from I to a null type is constant.
  null-const : {X : Set} → isNull X → (φ : I → X) (i j : I) → φ i ≡ φ j
  null-const n φ i j = sym (happly (inv-ε (_ , n) φ) i) ∙ happly (inv-ε (_ , n) φ) j

  null-→ : {X : Set} (T : Set) → isNull X → isNull (T → X)
  null-→ {X} T n =
    qinv→isEquiv (λ ψ t → inv e (λ i → ψ i t))
      (λ h → funext (λ t → inv-η e (h t)))
      (λ ψ → funext (λ i → funext (λ t → happly (inv-ε e (λ i' → ψ i' t)) i)))
    where
      e : X ≃ (I → X)
      e = (λ x _ → x) , n

  null-⊤ : isNull ⊤
  null-⊤ = qinv→isEquiv (λ _ → tt) (λ _ → refl) (λ φ → funext (λ i → refl))

  -- The universe of small I-null types.
  UI : Set₁
  UI = Σ Set isNull

  ⊤U : UI
  ⊤U = ⊤ , null-⊤

  private
    pathU : {X Y : Set} {n : isNull X} {m : isNull Y} → X ≃ Y → _≡_ {A = UI} (X , n) (Y , m)
    pathU {Y = Y} e = Σ-path (ua e) (null-prop Y _ _)

    E : UI → I → UI
    E (X , n) i = (⟨ e1 i ⟩ → X) , null-→ ⟨ e1 i ⟩ n

    E1 : {X : Set} → X ≃ (⟨ e1 i1 ⟩ → X)
    E1 = (λ x _ → x)
       , qinv→isEquiv (λ φ → φ one) (λ x → refl)
           (λ φ → funext (λ c → ap φ (snd (e1 i1) one c)))

    E0 : {X : Set} → (⟨ e1 i0 ⟩ → X) ≃ ⊤
    E0 = (λ _ → tt)
       , qinv→isEquiv (λ _ c → ⊥-elim (zero c))
           (λ φ → funext (λ c → ⊥-elim (zero c))) (λ _ → refl)

  -- Every map from UI to a null type is constant.
  UI-const : {A : Set} → isNull A → (g : UI → A) (X : UI) → g X ≡ g ⊤U
  UI-const nA g (X , n) =
      ap g (pathU E1)
    ∙ null-const nA (λ i → g (E (X , n) i)) i1 i0
    ∙ ap g (pathU E0)

  PA-UI : (A : Set) → isNull A → isEquiv (λ (a : A) (_ : UI) → a)
  PA-UI A nA = qinv→isEquiv (λ g → g ⊤U) (λ a → refl)
                 (λ g → funext (λ X → sym (UI-const nA g X)))

  -- An interval for which Bool is null refutes weak excluded middle.
  Bool-null→¬WLEM : isNull Bool → WLEM → ⊥
  Bool-null→¬WLEM nB w = bad (sym (at0 (w (e1 i0))) ∙ null-const nB g i0 i1 ∙ at1 (w (e1 i1)))
    where
      d : {p : hProp} → (¬ ⟨ p ⟩) ⊎ (¬ ¬ ⟨ p ⟩) → Bool
      d (inl _) = fls
      d (inr _) = tru

      g : I → Bool
      g i = d {e1 i} (w (e1 i))

      at0 : (x : (¬ ⟨ e1 i0 ⟩) ⊎ (¬ ¬ ⟨ e1 i0 ⟩)) → d {e1 i0} x ≡ fls
      at0 (inl _)  = refl
      at0 (inr nn) = ⊥-elim (nn zero)

      at1 : (x : (¬ ⟨ e1 i1 ⟩) ⊎ (¬ ¬ ⟨ e1 i1 ⟩)) → d {e1 i1} x ≡ tru
      at1 (inl n) = ⊥-elim (n one)
      at1 (inr _) = refl

      bad : fls ≡ tru → ⊥
      bad ()

------------------------------------------------------------------------
-- 2. The Prop-null types: hProp itself, with 0 := ⊥ and 1 := ⊤.

module P = NullUniverse ⊥ₚ ⊤ₚ (λ p → p) tt (λ x → x)

open P public renaming (isNull to isNullP ; UI to UProp ; ⊤U to ⊤P ; null-const to nullP-const)
  using ()

-- In plain HoTT, the Prop-null types satisfy PA.
PA-UProp : (A : Set) → isNullP A → isEquiv (λ (a : A) (_ : UProp) → a)
PA-UProp = P.PA-UI

-- Lord's axiom, as a statement.
PAStmt : Set₁
PAStmt = (A : Set) → isEquiv (λ (a : A) (_ : Set) → a)

-- PA is equivalent to every small type being Prop-null.
PA→allNull : PAStmt → (X : Set) → isNullP X
PA→allNull pa X = qinv→isEquiv (λ g → g ⊤ₚ) (λ a → refl) (λ g → funext (λ p → hp g ⊤ₚ p))
  where
    U-const : (G : Set → X) (Y Z : Set) → G Y ≡ G Z
    U-const G Y Z = sym (happly G≡ Y) ∙ happly G≡ Z
      where
        e : X ≃ (Set → X)
        e = (λ a _ → a) , pa X
        G≡ : (λ _ → inv e G) ≡ G
        G≡ = inv-ε e G

    hp : (g : hProp → X) (p q : hProp) → g p ≡ g q
    hp g p q = sym (ap g (contrₚ-on-prop p)) ∙ U-const (g ∘ contrₚ) ⟨ p ⟩ ⟨ q ⟩ ∙ ap g (contrₚ-on-prop q)

allNull→PA : ((X : Set) → isNullP X) → PAStmt
allNull→PA all A = qinv→isEquiv (λ G → G ⊤) (λ a → refl)
                     (λ G → funext (λ X → sym (P.UI-const (all A) (λ Y → G (fst Y)) (X , all X))))

------------------------------------------------------------------------
-- 3. Bool, and weak excluded middle.

Bool-null→¬WLEM : isNullP Bool → WLEM → ⊥
Bool-null→¬WLEM = P.Bool-null→¬WLEM

-- An interval in the general sense refutes weak excluded middle.
interval→¬WLEM : {I : Set₁} (i0 i1 : I) (e1 : I → hProp) (o1 : ⟨ e1 i1 ⟩) (z0 : ¬ ⟨ e1 i0 ⟩)
               → NullUniverse.isNull i0 i1 e1 o1 z0 Bool → WLEM → ⊥
interval→¬WLEM i0 i1 e1 o1 z0 = NullUniverse.Bool-null→¬WLEM i0 i1 e1 o1 z0

DecEq : Set → Set
DecEq A = (x y : A) → (x ≡ y) ⊎ (¬ (x ≡ y))

_∧_ : hProp → hProp → hProp
p ∧ q = (⟨ p ⟩ × ⟨ q ⟩) , λ { (a , b) (a' , b') → ×-path (snd p a a') (snd q b b') }

-- Without weak excluded middle, a map from hProp to a type with
-- decidable equality is constant.
module _ (nw : WLEM → ⊥) {A : Set} (dA : DecEq A) (f : hProp → A) where

  const-at-⊥ : (q : hProp) → f q ≡ f ⊥ₚ
  const-at-⊥ q = go (dA (f q) (f ⊥ₚ))
    where
      go : (f q ≡ f ⊥ₚ) ⊎ (¬ (f q ≡ f ⊥ₚ)) → f q ≡ f ⊥ₚ
      go (inl e)  = e
      go (inr ne) = ⊥-elim (nw w)
        where
          w : WLEM
          w p = cmp (dA (f (p ∧ q)) (f ⊥ₚ))
            where
              cmp : (f (p ∧ q) ≡ f ⊥ₚ) ⊎ (¬ (f (p ∧ q) ≡ f ⊥ₚ)) → (¬ ⟨ p ⟩) ⊎ (¬ ¬ ⟨ p ⟩)
              cmp (inl e)   = inl (λ x → ne (sym (ap f (propext {p ∧ q} {q} snd (λ b → x , b))) ∙ e))
              cmp (inr ne') = inr (λ np → ne' (ap f (propext {p ∧ q} {⊥ₚ} (λ c → np (fst c)) ⊥-elim)))

¬WLEM→dec-null : (WLEM → ⊥) → {A : Set} → DecEq A → isNullP A
¬WLEM→dec-null nw dA = qinv→isEquiv (λ f → f ⊥ₚ) (λ a → refl)
                          (λ f → funext (λ q → sym (const-at-⊥ nw dA f q)))

¬WLEM→Bool-null : (WLEM → ⊥) → isNullP Bool
¬WLEM→Bool-null nw = ¬WLEM→dec-null nw dB
  where
    dB : DecEq Bool
    dB tru tru = inl refl
    dB fls fls = inl refl
    dB tru fls = inr (λ ())
    dB fls tru = inr (λ ())

-- Under weak excluded middle, the Prop-null types are propositions.
WLEM→null-prop : WLEM → {X : Set} → isNullP X → isProp X
WLEM→null-prop w {X} n x y = sym (at⊥ (w ⊥ₚ)) ∙ nullP-const n φ ⊥ₚ ⊤ₚ ∙ at⊤ (w ⊤ₚ)
  where
    d : {p : hProp} → (¬ ⟨ p ⟩) ⊎ (¬ ¬ ⟨ p ⟩) → X
    d (inl _) = x
    d (inr _) = y

    φ : hProp → X
    φ p = d {p} (w p)

    at⊥ : (z : (¬ ⟨ ⊥ₚ ⟩) ⊎ (¬ ¬ ⟨ ⊥ₚ ⟩)) → d {⊥ₚ} z ≡ x
    at⊥ (inl _)  = refl
    at⊥ (inr nn) = ⊥-elim (nn (λ z → z))

    at⊤ : (z : (¬ ⟨ ⊤ₚ ⟩) ⊎ (¬ ¬ ⟨ ⊤ₚ ⟩)) → d {⊤ₚ} z ≡ y
    at⊤ (inl n) = ⊥-elim (n tt)
    at⊤ (inr _) = refl

------------------------------------------------------------------------
-- 4. Maximality.  A subuniverse that contains every small proposition
--    and satisfies PA lies inside the Prop-null types.

PA-for : (V : Set → Set₁) → Set₁
PA-for V = (A : Set) → V A → isEquiv (λ (a : A) (_ : Σ Set V) → a)

maximal : (V : Set → Set₁) → ((p : hProp) → V ⟨ p ⟩) → PA-for V
        → (A : Set) → V A → isNullP A
maximal V props pa A vA = qinv→isEquiv (λ g → g ⊤ₚ) (λ a → refl) (λ g → funext (λ p → gc g ⊤ₚ p))
  where
    V-const : (h : Σ Set V → A) (X Y : Σ Set V) → h X ≡ h Y
    V-const h X Y = sym (happly H≡ X) ∙ happly H≡ Y
      where
        e : A ≃ (Σ Set V → A)
        e = (λ a _ → a) , pa A vA
        H≡ : (λ _ → inv e h) ≡ h
        H≡ = inv-ε e h

    gc : (g : hProp → A) (p q : hProp) → g p ≡ g q
    gc g p q = sym (ap g (contrₚ-on-prop p))
             ∙ V-const (λ X → g (contrₚ (fst X))) (⟨ p ⟩ , props p) (⟨ q ⟩ , props q)
             ∙ ap g (contrₚ-on-prop q)

------------------------------------------------------------------------
-- 5. The null types of any interval are Prop-null.

module _ {I : Set₁} (i0 i1 : I) (e1 : I → hProp) (o1 : ⟨ e1 i1 ⟩) (z0 : ¬ ⟨ e1 i0 ⟩) where

  private module N = NullUniverse i0 i1 e1 o1 z0

  interval-null→Prop-null : {X : Set} → N.isNull X → isNullP X
  interval-null→Prop-null {X} n =
    qinv→isEquiv (λ f → f ⊥ₚ) (λ x → refl) (λ f → funext (λ q → sym (at f q)))
    where
      at : (f : hProp → X) (q : hProp) → f q ≡ f ⊥ₚ
      at f q = sym (ap f top) ∙ N.null-const n (λ i → f (e1 i ∧ q)) i1 i0 ∙ ap f bot
        where
          top : (e1 i1 ∧ q) ≡ q
          top = propext {e1 i1 ∧ q} {q} snd (λ b → o1 , b)
          bot : (e1 i0 ∧ q) ≡ ⊥ₚ
          bot = propext {e1 i0 ∧ q} {⊥ₚ} (λ c → z0 (fst c)) ⊥-elim

------------------------------------------------------------------------
-- 6. Without weak excluded middle, a type with a tight apartness is
--    Prop-null (the reals, Cantor space, Baire space, ...).

¬WLEM→apart-null : (WLEM → ⊥) → {A : Set} (_#_ : A → A → Set)
  → ((x : A) → ¬ (x # x))
  → ({x y : A} (z : A) → x # y → (x # z) ⊎ (z # y))
  → ({x y : A} → ¬ (x # y) → x ≡ y)
  → isNullP A
¬WLEM→apart-null nw {A} _#_ irr cot tight =
  qinv→isEquiv (λ f → f ⊥ₚ) (λ a → refl) (λ f → funext (λ q → sym (tight (no-apart f q))))
  where
    no-apart : (f : hProp → A) (q : hProp) → ¬ (f q # f ⊥ₚ)
    no-apart f q a = nw w
      where
        w : WLEM
        w p = cmp (cot (f (p ∧ q)) a)
          where
            cmp : (f q # f (p ∧ q)) ⊎ (f (p ∧ q) # f ⊥ₚ) → (¬ ⟨ p ⟩) ⊎ (¬ ¬ ⟨ p ⟩)
            cmp (inl b) = inl (λ x → irr (f q) (tr (λ r → f q # f r)
                              (propext {p ∧ q} {q} snd (λ c → x , c)) b))
            cmp (inr b) = inr (λ np → irr (f ⊥ₚ) (tr (λ r → f r # f ⊥ₚ)
                              (propext {p ∧ q} {⊥ₚ} (λ c → np (fst c)) ⊥-elim) b))

------------------------------------------------------------------------
-- 7. A converse to the structure-homomorphism principle for the
--    identity family: if dependent homs over
--    the collage of every point of Y give paths, then Y is Prop-null.

HomId : {X Y : Set} (f : X → Y) → X → Y → Set₁
HomId f a b =
  Σ ((p : hProp) → GI f p)
    (λ σ → (tr id (GI-⊤-path f) (σ ⊤ₚ) ≡ a) × (tr id (GI-⊥-path f) (σ ⊥ₚ) ≡ b))

SHP-id→null : (Y : Set) → ((y b : Y) → HomId (λ (_ : ⊤) → y) tt b → y ≡ b) → isNullP Y
SHP-id→null Y shp = qinv→isEquiv (λ g → g ⊥ₚ) (λ y → refl) (λ g → funext (λ p → sym (to⊥ g p)))
  where
    -- every map g : hProp → Y has g ⊤ ≡ g ⊥
    ends : (g : hProp → Y) → g ⊤ₚ ≡ g ⊥ₚ
    ends g = shp (g ⊤ₚ) (g ⊥ₚ) (σ , refl , tr-ua (GI-⊥ (λ _ → g ⊤ₚ)) (σ ⊥ₚ))
      where
        σ : (p : hProp) → GI (λ (_ : ⊤) → g ⊤ₚ) p
        σ p = g p , λ x → tt , ap g (propext {⊤ₚ} {p} (λ _ → x) (λ _ → tt))

    to⊥ : (g : hProp → Y) (p : hProp) → g p ≡ g ⊥ₚ
    to⊥ g p = sym (ap g top) ∙ ends (λ q → g (p ∧ q)) ∙ ap g bot
      where
        top : (p ∧ ⊤ₚ) ≡ p
        top = propext {p ∧ ⊤ₚ} {p} fst (λ x → x , tt)
        bot : (p ∧ ⊥ₚ) ≡ ⊥ₚ
        bot = propext {p ∧ ⊥ₚ} {⊥ₚ} snd ⊥-elim
