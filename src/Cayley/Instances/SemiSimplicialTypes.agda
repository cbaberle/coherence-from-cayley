{-# OPTIONS --without-K #-}

------------------------------------------------------------------------
-- Semi-simplicial types: families of types X₀, X₁, … with an ∞-functor from
-- the opposite of the semi-simplex category Δ₊ to the types X a → X b.
--
-- The definition is relative to an ∞-semicategory structure on Δ₊ᵒᵖ, which
-- Instances.SimplexStructure supplies.
--
-- Maps into the universe do not fix the type of objects, but they can be
-- replaced by maps that do: a presheaf X on a semicategory C is an
-- identity-on-objects ∞-functor C → C_X, where C_X has the same objects and
-- homs X a → X b.  This keeps the collage's object type constant, so the
-- universe's own (non-discrete) object type never has to vary.
------------------------------------------------------------------------

module Cayley.Instances.SemiSimplicialTypes where

open import Cayley.Foundations.Prelude
import Cayley.Recursion.Structures ℕ as R

------------------------------------------------------------------------
-- The semi-simplex semicategory Δ₊: non-identity order-preserving
-- injections [m] → [n] (so m < n).  Dropping identities matches the
-- non-unital recursion.

data _<_ : ℕ → ℕ → Set where
  z<s : {n : ℕ} → zero < suc n
  s<s : {m n : ℕ} → m < n → suc m < suc n

<-trans : {l m n : ℕ} → l < m → m < n → l < n
<-trans z<s       (s<s q) = z<s
<-trans (s<s p)   (s<s q) = s<s (<-trans p q)

data Fin : ℕ → Set where
  fzero : {n : ℕ} → Fin (suc n)
  fsuc  : {n : ℕ} → Fin n → Fin (suc n)

toℕ : {n : ℕ} → Fin n → ℕ
toℕ fzero    = zero
toℕ (fsuc i) = suc (toℕ i)

_<F_ : {n : ℕ} → Fin n → Fin n → Set
i <F j = toℕ i < toℕ j

isStrictMono : {m n : ℕ} → (Fin m → Fin n) → Set
isStrictMono {m} f = (i j : Fin m) → i <F j → f i <F f j

-- Δ₊ m n : face inclusions [m] ↪ [n] with m < n.
Δ₊ : ℕ → ℕ → Set
Δ₊ m n = Σ (Fin (suc m) → Fin (suc n)) (λ f → isStrictMono f × (m < n))

Δ₊-comp : {l m n : ℕ} → Δ₊ m n → Δ₊ l m → Δ₊ l n
Δ₊-comp (g , gm , m<n) (f , fm , l<m) =
  (g ∘ f) , (λ i j p → gm (f i) (f j) (fm i j p)) , <-trans l<m m<n

-- The opposite semicategory, as a graph with its composition.
Δ₊ᵒᵖ : R.Graph
Δ₊ᵒᵖ a b = Δ₊ b a

Δ₊ᵒᵖ-comp : R.Comp Δ₊ᵒᵖ
Δ₊ᵒᵖ-comp a b c g f = Δ₊-comp f g

------------------------------------------------------------------------
-- The family category of a ℕ-indexed family of types.

C[_] : (ℕ → Set) → R.Graph
C[ X ] = R.Fam {⊤} (λ a _ → X a)

------------------------------------------------------------------------
-- SSTs, relative to an ∞-semicategory structure δ on Δ₊ᵒᵖ extending its
-- composition.  Since the homs of Δ₊ᵒᵖ are sets, such a δ exists and is
-- unique: Instances.SimplexStructure constructs it and defines SST∞ := SST δΔ.

module _ (δ : R.SC Δ₊ᵒᵖ)
         (δ₀ : lower (fst δ 0) ≡ Δ₊ᵒᵖ-comp) where

  -- Face-map data: for each face inclusion δ : [b] ↪ [a], a map X a → X b.
  Faces : (ℕ → Set) → Set
  Faces X = R.GMap Δ₊ᵒᵖ C[ X ]

  -- A semi-simplicial type: a family of types with face maps, made into
  -- an identity-on-objects ∞-functor Δ₊ᵒᵖ → C[X].
  SST : Set₁
  SST = Σ (ℕ → Set) (λ X → Σ (Faces X) (λ F → R.Fun∞ F δ (R.canSC (λ a _ → X a))))
