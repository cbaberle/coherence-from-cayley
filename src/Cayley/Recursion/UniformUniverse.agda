{-# OPTIONS --without-K #-}

------------------------------------------------------------------------
-- Under the parametricity axiom, composition is the only polymorphic m-fold
-- composition of functions between small types, for every natural number m
-- at once.
--
-- The uniqueness of the canonical towers (Recursion.TowerUniqueness) rests
-- on this theorem.
--
-- A quiver is *uniform* if, for every m : ℕ, the type of m-fold
-- compositions, (s : composable m-sequences) → Hom(first s, last s), is
-- contractible.  For the universe this reads
--
--   comp m  =  (Q : Fin (m+1) → Set) (f : Q 0 → Q 1, …, Q (m-1) → Q m)
--              → Q 0 → Q m,
--
-- and comp m is contractible, internally and uniformly in m, from PA
-- (universe-uniform).  The proof is a collage argument: collage every type
-- of the sequence along the image of the input point; at the ⊤-end every
-- type is contractible, at the ⊥-end the collage is the given sequence, and
-- the projection to the last type is a map hProp → Set-small, hence
-- constant.
--
-- The same holds for family graphs, polymorphically in the type of
-- objects (famComp-contr): a polymorphic m-fold composition in Fam P is
-- determined, by naturality in the objects (obj-nat) and in the
-- parameters (par-nat), by an m-fold composition in the universe.
--
-- So every family of cells at polymorphic composites is unique: the
-- families of loops and of 2-loops at the composite, polymorphic in the
-- data, are contractible (Ω-Π-contr, Ω²-Π-contr).  These are the types of
-- level-1 and level-2 oracles over the canonical structures (Level2.Oracle,
-- Level3.Oracle2).
------------------------------------------------------------------------

module Cayley.Recursion.UniformUniverse where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Propositions
open import Cayley.Foundations.Equivalences
open import Cayley.Collage.Base
open import Cayley.Foundations.Parametricity

------------------------------------------------------------------------
-- Generic tools.

private
  ≃-ind : {ℓ : Level} {X : Set} (Q : (Y : Set) → X ≃ Y → Set ℓ) → Q X ≃-refl
        → {Y : Set} (e : X ≃ Y) → Q Y e
  ≃-ind {X = X} Q q {Y} e = tr (Q Y) (inv-ε (idtoeqv , univalence) e) (J' Y (ua e))
    where
      J' : (Y : Set) (p : X ≡ Y) → Q Y (idtoeqv p)
      J' .X refl = q

  GI⊤-contr : {Y : Set} (k : ⊤ → Y) → isContr (GI k ⊤ₚ)
  GI⊤-contr k = inv (GI-⊤ k) tt , λ w → ap (inv (GI-⊤ k)) (⊤-isProp tt (fst (GI-⊤ k) w)) ∙ inv-η (GI-⊤ k) w

-- A retract of a contractible type is contractible.
retract-contr : {A : Set ℓ} {B : Set ℓ'} (r : B → A) (s : A → B)
              → ((a : A) → r (s a) ≡ a) → isContr B → isContr A
retract-contr r s rs (b₀ , h) = r b₀ , λ a → ap r (h (s a)) ∙ rs a

≃-contr : {A : Set ℓ} {B : Set ℓ'} → A ≃ B → isContr B → isContr A
≃-contr e = retract-contr (inv e) (fst e) (inv-η e)

-- Families of loops and of 2-loops at an element of a contractible
-- Π-type are contractible.
Ω-Π-contr : {Z : Set ℓ} {B : Z → Set ℓ'} (s : (z : Z) → B z)
          → isContr ((z : Z) → B z) → isContr ((z : Z) → s z ≡ s z)
Ω-Π-contr s c = retract-contr happly (inv happlyE) (inv-ε happlyE) (isContr-path c s s)

Ω²-Π-contr : {Z : Set ℓ} {B : Z → Set ℓ'} (s : (z : Z) → B z)
           → isContr ((z : Z) → B z)
           → isContr ((z : Z) → _≡_ {A = s z ≡ s z} refl refl)
Ω²-Π-contr s c =
  retract-contr happly (inv happlyE) (inv-ε happlyE)
    (isContr-path (Ω-Π-contr s c) (λ z → refl) (λ z → refl))

------------------------------------------------------------------------
-- Naturality of polymorphic families, from PA.

-- In the objects.  A family polymorphic in a type of objects Ob and a
-- K-valued family P on it, at an I-indexed sequence of objects x, is
-- determined by its value at the free objects I.  (K may be large.)
module _ {K : Set₁} {I : Set} (R : (I → K) → Set)
         (t : (Ob : Set) (P : Ob → K) (x : I → Ob) → R (λ i → P (x i))) where

  obj-equiv : {A Ob : Set} (e : A ≃ Ob) (P : Ob → K) (y : I → A)
            → t A (λ a → P (fst e a)) y ≡ t Ob P (λ i → fst e (y i))
  obj-equiv {A} e =
    ≃-ind (λ Ob e → (P : Ob → K) (y : I → A)
                  → t A (λ a → P (fst e a)) y ≡ t Ob P (λ i → fst e (y i)))
          (λ P y → refl) e

  obj-nat : (Ob : Set) (P : Ob → K) (x : I → Ob)
          → t Ob P x ≡ t I (λ i → P (x i)) (λ i → i)
  obj-nat Ob P x =
      sym (obj-equiv (GI-⊥ x) P (xp ⊥ₚ))
    ∙ hProp-const Φ ⊥ₚ ⊤ₚ
    ∙ sym (obj-equiv (≃-sym (GI-⊤ x)) (λ o → P (fst o)) (λ i → i))
    where
      xp : (p : hProp) → I → GI x p
      xp p i = x i , λ _ → i , refl

      Φ : hProp → R (λ i → P (x i))
      Φ p = t (GI x p) (λ o → P (fst o)) (xp p)

-- In the parameters.  A family polymorphic in a type of parameters Ob',
-- contravariant in it, is determined pointwise by its value at a single
-- parameter.  (J may be large.)
module _ {J : Set₁} (A B : J → Set)
         (t : (Ob' : Set) (Q : Ob' → J) (f : (y : Ob') → A (Q y)) (y : Ob') → B (Q y)) where

  par-equiv : {A' Ob' : Set} (e : A' ≃ Ob') (Q : Ob' → J) (f : (y : Ob') → A (Q y)) (w : A')
            → t A' (λ a → Q (fst e a)) (λ a → f (fst e a)) w ≡ t Ob' Q f (fst e w)
  par-equiv {A'} e =
    ≃-ind (λ Ob' e → (Q : Ob' → J) (f : (y : Ob') → A (Q y)) (w : A')
                   → t A' (λ a → Q (fst e a)) (λ a → f (fst e a)) w ≡ t Ob' Q f (fst e w))
          (λ Q f w → refl) e

  par-nat : (Ob' : Set) (Q : Ob' → J) (f : (y : Ob') → A (Q y)) (y : Ob')
          → t Ob' Q f y ≡ t ⊤ (λ _ → Q y) (λ _ → f y) tt
  par-nat Ob' Q f y =
      sym (par-equiv (GI-⊥ r) Q f (pt ⊥ₚ))
    ∙ hProp-const Φ ⊥ₚ ⊤ₚ
    ∙ sym (par-equiv (≃-sym (GI-⊤ r)) (λ w → Q (fst w)) (λ w → f (fst w)) tt)
    where
      r : ⊤ → Ob'
      r _ = y

      pt : (p : hProp) → GI r p
      pt p = y , λ _ → tt , refl

      Φ : hProp → B (Q y)
      Φ p = t (GI r p) (λ w → Q (fst w)) (λ w → f (fst w)) (pt p)

------------------------------------------------------------------------
-- Composable sequences of types.

data Fin : ℕ → Set where
  fz : {n : ℕ} → Fin (suc n)
  fs : {n : ℕ} → Fin n → Fin (suc n)

inj : {n : ℕ} → Fin n → Fin (suc n)
inj fz     = fz
inj (fs i) = fs (inj i)

last : (n : ℕ) → Fin (suc n)
last zero    = fz
last (suc n) = fs (last n)

-- The maps of a sequence Q 0 → Q 1 → … → Q m.
Maps : (m : ℕ) → (Fin (suc m) → Set) → Set
Maps m Q = (i : Fin m) → Q (inj i) → Q (fs i)

compose : (m : ℕ) (Q : Fin (suc m) → Set) → Maps m Q → Q fz → Q (last m)
compose zero    Q f u = u
compose (suc m) Q f u = compose m (λ i → Q (fs i)) (λ i → f (fs i)) (f fz u)

-- The type of polymorphic m-fold compositions of functions.
comp : ℕ → Set₁
comp m = (Q : Fin (suc m) → Set) → Maps m Q → Q fz → Q (last m)

-- The images of a point along a sequence.
pts : (m : ℕ) (Q : Fin (suc m) → Set) → Maps m Q → Q fz → (i : Fin (suc m)) → Q i
pts m       Q f u fz          = u
pts zero    Q f u (fs ())
pts (suc m) Q f u (fs i)      = pts m (λ i → Q (fs i)) (λ i → f (fs i)) (f fz u) i

pts-step : (m : ℕ) (Q : Fin (suc m) → Set) (f : Maps m Q) (u : Q fz) (i : Fin m)
         → f i (pts m Q f u (inj i)) ≡ pts m Q f u (fs i)
pts-step (suc m) Q f u fz     = refl
pts-step (suc m) Q f u (fs i) = pts-step m (λ i → Q (fs i)) (λ i → f (fs i)) (f fz u) i

pts-last : (m : ℕ) (Q : Fin (suc m) → Set) (f : Maps m Q) (u : Q fz)
         → pts m Q f u (last m) ≡ compose m Q f u
pts-last zero    Q f u = refl
pts-last (suc m) Q f u = pts-last m (λ i → Q (fs i)) (λ i → f (fs i)) (f fz u)

------------------------------------------------------------------------
-- Polymorphic compositions commute with fibrewise equivalences of
-- sequences that commute with the maps up to homotopy.

module _ {m : ℕ} (c : comp m) where

  private
    famE : {Q' Q : Fin (suc m) → Set} → (Q' ≡ Q) ≃ ((i : Fin (suc m)) → Q' i ≃ Q i)
    famE = happlyE ● Π-fib (λ i → idtoeqv , univalence)

    Stmt : (Q' Q : Fin (suc m) → Set) → ((i : Fin (suc m)) → Q' i ≃ Q i) → Set
    Stmt Q' Q e =
      (f' : Maps m Q') (f : Maps m Q)
      (H : (i : Fin m) (y : Q' (inj i)) → fst (e (fs i)) (f' i y) ≡ f i (fst (e (inj i)) y))
      (u : Q' fz) → fst (e (last m)) (c Q' f' u) ≡ c Q f (fst (e fz) u)

    byPath : (Q' Q : Fin (suc m) → Set) (π : Q' ≡ Q) → Stmt Q' Q (fst famE π)
    byPath Q .Q refl f' f H u = ap (λ g → c Q g u) (funext λ i → funext λ y → H i y)

  seq-nat : (Q' Q : Fin (suc m) → Set) (e : (i : Fin (suc m)) → Q' i ≃ Q i)
          → Stmt Q' Q e
  seq-nat Q' Q e = tr (Stmt Q' Q) (inv-ε famE e) (byPath Q' Q (inv famE e))

------------------------------------------------------------------------
-- The universe is uniform.

comp-unique : (m : ℕ) (c : comp m) (Q : Fin (suc m) → Set) (f : Maps m Q) (u : Q fz)
            → c Q f u ≡ compose m Q f u
comp-unique m c Q f u =
    sym (seq-nat c (Qp ⊥ₚ) Q (λ i → GI-⊥ (k i)) (fp ⊥ₚ) f (λ i w → refl) (pt ⊥ₚ))
  ∙ hProp-const Φ ⊥ₚ ⊤ₚ
  ∙ ap fst (isContr→isProp (GI⊤-contr (k (last m)))
                           (c (Qp ⊤ₚ) (fp ⊤ₚ) (pt ⊤ₚ)) (inv (GI-⊤ (k (last m))) tt))
  ∙ pts-last m Q f u
  where
    k : (i : Fin (suc m)) → ⊤ → Q i
    k i _ = pts m Q f u i

    -- Collage every type along the image of u.
    Qp : hProp → Fin (suc m) → Set
    Qp p i = GI (k i) p

    fp : (p : hProp) → Maps m (Qp p)
    fp p i (y , v) = f i y , λ π → fst (v π) , sym (pts-step m Q f u i) ∙ ap (f i) (snd (v π))

    pt : (p : hProp) → Qp p fz
    pt p = u , λ _ → tt , refl

    Φ : hProp → Q (last m)
    Φ p = fst (c (Qp p) (fp p) (pt p))

universe-uniform : (m : ℕ) → isContr (comp m)
universe-uniform m =
  compose m , λ c → funext λ Q → funext λ f → funext λ u → sym (comp-unique m c Q f u)

------------------------------------------------------------------------
-- Family graphs.

FamHom : {Ob Ob' : Set} → (Ob → Ob' → Set) → Ob → Ob → Set
FamHom {Ob' = Ob'} P a b = (y : Ob') → P a y → P b y

-- Polymorphic m-fold compositions in family graphs.
famComp : ℕ → Set₁
famComp m = (Ob Ob' : Set) (P : Ob → Ob' → Set) (x : Fin (suc m) → Ob)
          → ((i : Fin m) → FamHom P (x (inj i)) (x (fs i)))
          → FamHom P (x fz) (x (last m))

famCompose : (m : ℕ) → famComp m
famCompose m Ob Ob' P x f y = compose m (λ i → P (x i) y) (λ i → f i y)

famComp-unique : (m : ℕ) (c : famComp m) (Ob Ob' : Set) (P : Ob → Ob' → Set)
                 (x : Fin (suc m) → Ob) (f : (i : Fin m) → FamHom P (x (inj i)) (x (fs i)))
                 (y : Ob') (u : P (x fz) y)
               → c Ob Ob' P x f y u ≡ famCompose m Ob Ob' P x f y u
famComp-unique m c Ob Ob' P x f y u =
    happly (happly (happly (obj-nat R (λ Ob P x → c Ob Ob' P x) Ob P x) f) y) u
  ∙ happly (par-nat (Maps m) (λ S → S fz → S (last m)) t Ob' (λ y i → P (x i) y) (λ y i → f i y) y) u
  ∙ comp-unique m d (λ i → P (x i) y) (λ i → f i y) u
  where
    I = Fin (suc m)

    R : (I → (Ob' → Set)) → Set
    R Q = ((i : Fin m) → FamHom Q (inj i) (fs i)) → FamHom Q fz (last m)

    t : (Ob'' : Set) (Q : Ob'' → I → Set) (g : (y : Ob'') → Maps m (Q y)) (y : Ob'')
      → Q y fz → Q y (last m)
    t Ob'' Q g = c I Ob'' (λ i y' → Q y' i) (λ i → i) (λ i y' → g y' i)

    d : comp m
    d Q g = c I ⊤ (λ i _ → Q i) (λ i → i) (λ i _ → g i) tt

famComp-contr : (m : ℕ) → isContr (famComp m)
famComp-contr m =
    famCompose m
  , λ c → funext λ Ob → funext λ Ob' → funext λ P → funext λ x → funext λ f →
          funext λ y → funext λ u → sym (famComp-unique m c Ob Ob' P x f y u)
