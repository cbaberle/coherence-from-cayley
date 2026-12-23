{-# OPTIONS --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- Uniqueness of completion at a tetrahedron and at its faces through the
-- apex turns a label of the base face into a label of the third face.
--
-- This is the transfer of triangles in its general form: for chain 1, from
-- T_c = (c, T, T′) to T_L = (L, T, T′).
--
-- Everything is over a fixed base: the vertices c, T, T′, the edges (c, T),
-- (c, T′), (T, T′) (with n) and the base label (T_c(n)), fixed on the nose,
-- so no matches and no vertex coherences appear.  The data at L are families
-- over them:
--
--   C          the vertex L with the edge (L, c);
--   E₂, E₃     the edges (L, T), (L, T′);
--   LA, LA′    the labels of the apex faces (L, c, T), (L, c, T′);
--   LY         the label of the third face (L, T, T′);
--   LZ         the label of the tetrahedron (L, c, T, T′).
--
-- Uniqueness of completion (UC) at the faces through the apex is
-- contractibility of the fibres of the restrictions to their base faces:
--
--   uc01       UC at (L, c):        C;
--   ucA, ucA′  UC at (L, c, T), (L, c, T′);
--   ucZ        UC at the tetrahedron, over every base label.
--
--   transfer   over any given edges κ₀, e₂₀, e₃₀ at L and labels x, x′ of
--              the two apex faces, there is exactly one label of the third
--              face with a label of the tetrahedron over all four faces; so
--              T_c(n) → T_L(n), and also the tetrahedron itself;
--   Read       the transfer P for labels given in another form, through maps
--              that read them.
--
-- UC at the third face (L, T, T′) is not used.
------------------------------------------------------------------------

module Cayley.Comparison.Cube.TowerState.Step03 where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Propositions using (isProp→isSet)

------------------------------------------------------------------------
-- Generic lemmas.

-- A retract of a contractible type is contractible.
retract-contr : {A B : Set} (s : B → A) (g : A → B) → ((b : B) → g (s b) ≡ b) → isContr A → isContr B
retract-contr s g r (c , h) = g c , λ b → ap g (h (s b)) ∙ r b

-- The fibres of a contractible total space over a contractible base.
fibT : (T : Set) (D : T → Set) → isContr T → isContr (Σ T D) → (t : T) → isContr (D t)
fibT T D cT cS t = retract-contr s g r cS
  where
    s : D t → Σ T D
    s d = t , d

    g : Σ T D → D t
    g u = tr D (isContr→isProp cT (fst u) t) (snd u)

    r : (d : D t) → g (s d) ≡ d
    r d = ap (λ q → tr D q d) (isProp→isSet (isContr→isProp cT) (isContr→isProp cT t t) refl)

-- The same over a base of two and of three nested components.
fib2 : {A : Set} {B : A → Set} (D : (a : A) → B a → Set)
     → isContr (Σ A B) → isContr (Σ A (λ a → Σ (B a) (D a)))
     → (a : A) (b : B a) → isContr (D a b)
fib2 {A} {B} D cT cS a b =
  fibT (Σ A B) (λ t → D (fst t) (snd t)) cT
       (retract-contr (λ u → fst (fst u) , snd (fst u) , snd u)
                      (λ v → (fst v , fst (snd v)) , snd (snd v)) (λ _ → refl) cS)
       (a , b)

fib3 : {A : Set} {B : A → Set} {Cc : (a : A) → B a → Set} (D : (a : A) (b : B a) → Cc a b → Set)
     → isContr (Σ A (λ a → Σ (B a) (Cc a)))
     → isContr (Σ A (λ a → Σ (B a) (λ b → Σ (Cc a b) (D a b))))
     → (a : A) (b : B a) (c : Cc a b) → isContr (D a b c)
fib3 {A} {B} {Cc} D cT cS a b c =
  fibT (Σ A (λ a → Σ (B a) (Cc a))) (λ t → D (fst t) (fst (snd t)) (snd (snd t))) cT
       (retract-contr (λ u → fst (fst u) , fst (snd (fst u)) , snd (snd (fst u)) , snd u)
                      (λ v → (fst v , fst (snd v) , fst (snd (snd v))) , snd (snd (snd v))) (λ _ → refl) cS)
       (a , b , c)

------------------------------------------------------------------------
-- The relative face transfer in a tetrahedron (L, c, T, T′) with apex L.

module RelTet
  (C : Set)
  (E₂ E₃ : C → Set)
  (LA  : (κ : C) → E₂ κ → Set)
  (LA' : (κ : C) → E₃ κ → Set)
  (LY  : (κ : C) → E₂ κ → E₃ κ → Set)
  (LB  : Set)
  (LZ  : (κ : C) (e₂ : E₂ κ) (e₃ : E₃ κ) → LA κ e₂ → LA' κ e₃ → LY κ e₂ e₃ → LB → Set)
  (uc01 : isContr C)
  (ucA  : isContr (Σ C (λ κ → Σ (E₂ κ) (LA κ))))
  (ucA' : isContr (Σ C (λ κ → Σ (E₃ κ) (LA' κ))))
  -- level-major, as the simplicial model's skeleta: the L-star, the apex
  -- labels, the top
  (ucZ  : (b : LB) → isContr (Σ C (λ κ → Σ (E₂ κ) (λ e₂ → Σ (E₃ κ) (λ e₃ → Σ (LA κ e₂) (λ a →
                       Σ (LA' κ e₃) (λ a' → Σ (LY κ e₂ e₃) (λ y → LZ κ e₂ e₃ a a' y b))))))))
  where

  -- The rest of the tetrahedron over the L-horn of (L, c, T) and its label.
  Rest : LB → (κ : C) (e₂ : E₂ κ) → LA κ e₂ → Set
  Rest b κ e₂ a = Σ (E₃ κ) (λ e₃ → Σ (LA' κ e₃) (λ a' → Σ (LY κ e₂ e₃) (λ y → LZ κ e₂ e₃ a a' y b)))

  -- UC at (L, c, T′) over the fixed vertex L and edge (L, c).
  ucA'κ : (κ : C) → isContr (Σ (E₃ κ) (LA' κ))
  ucA'κ = fibT C (λ κ → Σ (E₃ κ) (LA' κ)) uc01 ucA'

  -- UC at the tetrahedron in face order (the edge (L, T′) after the label
  -- of (L, c, T)).
  ucZf : (b : LB) → isContr (Σ C (λ κ → Σ (E₂ κ) (λ e₂ → Σ (LA κ e₂) (Rest b κ e₂))))
  ucZf b = retract-contr (λ u → fst u , fst (snd u) , fst (snd (snd (snd u))) , fst (snd (snd u)) , snd (snd (snd (snd u))))
                         (λ v → fst v , fst (snd v) , fst (snd (snd (snd v))) , fst (snd (snd v)) , snd (snd (snd (snd v))))
                         (λ _ → refl) (ucZ b)

  -- The third face and the tetrahedron over the given faces.
  transfer : (κ₀ : C) (e₂₀ : E₂ κ₀) (e₃₀ : E₃ κ₀) (x : LA κ₀ e₂₀) (x' : LA' κ₀ e₃₀) (b : LB)
           → isContr (Σ (LY κ₀ e₂₀ e₃₀) (λ y → LZ κ₀ e₂₀ e₃₀ x x' y b))
  transfer κ₀ e₂₀ e₃₀ x x' b =
    fib2 (λ e₃ a' → Σ (LY κ₀ e₂₀ e₃) (λ y → LZ κ₀ e₂₀ e₃ x a' y b))
         (ucA'κ κ₀) (fib3 (Rest b) ucA (ucZf b) κ₀ e₂₀ x) e₃₀ x'

  third : (κ₀ : C) (e₂₀ : E₂ κ₀) (e₃₀ : E₃ κ₀) (x : LA κ₀ e₂₀) (x' : LA' κ₀ e₃₀) → LB → LY κ₀ e₂₀ e₃₀
  third κ₀ e₂₀ e₃₀ x x' b = fst (fst (transfer κ₀ e₂₀ e₃₀ x x' b))

  tet : (κ₀ : C) (e₂₀ : E₂ κ₀) (e₃₀ : E₃ κ₀) (x : LA κ₀ e₂₀) (x' : LA' κ₀ e₃₀) (b : LB)
      → LZ κ₀ e₂₀ e₃₀ x x' (third κ₀ e₂₀ e₃₀ x x' b) b
  tet κ₀ e₂₀ e₃₀ x x' b = snd (fst (transfer κ₀ e₂₀ e₃₀ x x' b))

------------------------------------------------------------------------
-- Reading: P1 from the base's and the third face's label readings (the
-- two directions of FL₂ at those faces), over every base edge n.  The
-- L-data and x, x′ do not depend on n; the base edge and labels do.

module Read
  (N : Set) (TB TY : N → Set)
  (C : Set) (E₂ E₃ : C → Set)
  (LA  : (κ : C) → E₂ κ → Set) (LA' : (κ : C) → E₃ κ → Set)
  (LY  : N → (κ : C) → E₂ κ → E₃ κ → Set) (LB : N → Set)
  (LZ  : (n : N) (κ : C) (e₂ : E₂ κ) (e₃ : E₃ κ) → LA κ e₂ → LA' κ e₃ → LY n κ e₂ e₃ → LB n → Set)
  (uc01 : isContr C)
  (ucA  : isContr (Σ C (λ κ → Σ (E₂ κ) (LA κ))))
  (ucA' : isContr (Σ C (λ κ → Σ (E₃ κ) (LA' κ))))
  (ucZ  : (n : N) (b : LB n) → isContr (Σ C (λ κ → Σ (E₂ κ) (λ e₂ → Σ (E₃ κ) (λ e₃ → Σ (LA κ e₂) (λ a →
                       Σ (LA' κ e₃) (λ a' → Σ (LY n κ e₂ e₃) (λ y → LZ n κ e₂ e₃ a a' y b))))))))
  -- the given L-data and apex labels (B, B′)
  (κ₀ : C) (e₂₀ : E₂ κ₀) (e₃₀ : E₃ κ₀) (x : LA κ₀ e₂₀) (x' : LA' κ₀ e₃₀)
  -- FL₂ at the base and at the third face
  (toB : (n : N) → TB n → LB n)
  (fromY : (n : N) → LY n κ₀ e₂₀ e₃₀ → TY n) where

  P : (n : N) → TB n → TY n
  P n t = fromY n (RelTet.third C E₂ E₃ LA LA' (LY n) (LB n) (LZ n) uc01 ucA ucA' (ucZ n) κ₀ e₂₀ e₃₀ x x' (toB n t))
