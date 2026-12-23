{-# OPTIONS --two-level --without-K #-}

------------------------------------------------------------------------
-- The dependent tower Dep≤ N, for every outer N: in each degree n ≤ N, a
-- family of types over the labelled boundaries of an n-simplex.
--
-- This is the usual definition of semi-simplicial types up to degree N, and
-- the right-hand side of the comparison.  Families, boundaries, restriction
-- of a boundary to a face, and the functoriality of restriction are defined
-- together, by outer recursion on the degree.  Functoriality is a strict
-- (outer) equality, so it needs no coherences of its own.
--
--   Dep< k        the levels 0 … k-1 of a dependent tower (inner)
--   Sk k D n      labellings, by D, of the faces of [n] of dimension < k
--   res k D θ     restriction of a labelling along a face θ of [n]
--   res-⊙ k D     restriction is functorial, as an outer equality
--
--   Dep< (suc k)   = Σ (D : Dep< k). Sk k D k → Set
--   Sk (suc k) D n = Σ (ℓ : Sk k D n).
--                      Π (θ : face of dimension k). X_k (res θ ℓ)
--
-- so Dep≤ N = Dep< (suc N) is Σ (D : Dep< N). Bd N D → Set, with Bd N D the
-- boundary of an N-simplex, split by dimension as Degree4.SkeletonCones
-- splits cones.  Faces are outer thinnings Thᵉ (suc m) (suc n), and Π over
-- them is an iterated product (ΠTh, by outer recursion), with lookup ix and
-- tabulation tab.  Restriction along θ looks up the label of θ ⊙ᵉ τ and
-- coerces it along the functoriality one level down, so the definition is
-- Herbelin's, with the coherences as outer equalities and their coercions
-- irrelevant by K for outer equality (as in Syntax.Base).  At closed degrees
-- and faces every coherence is reflᶠ, so the tower computes: LowDegrees.Main
-- checks that in degrees ≤ 4 it is the explicit tower of LowDegrees.Degree2,
-- Degree3.DependentSide and Degree4.DependentSide, with both round trips by
-- refl.
------------------------------------------------------------------------

module Cayley.Comparison.DependentSide.Tower where

open import Cayley.Foundations.Prelude

------------------------------------------------------------------------
-- Outer naturals, outer equality.

data ℕᵉ : SSet where
  zero : ℕᵉ
  suc  : ℕᵉ → ℕᵉ

⌈_⌉ : ℕᵉ → ℕ
⌈ zero ⌉  = zero
⌈ suc n ⌉ = suc ⌈ n ⌉

-- Outer equality of elements of outer types.
data _≡ᵉ_ {A : SSet} (x : A) : A → SSet where
  reflᵉ : x ≡ᵉ x

-- Outer equality of elements of inner types.
data _≡ᶠ_ {ℓ : Level} {A : Set ℓ} (x : A) : A → SSet ℓ where
  reflᶠ : x ≡ᶠ x

infix 4 _≡ᵉ_ _≡ᶠ_

symᶠ : {ℓ : Level} {A : Set ℓ} {x y : A} → x ≡ᶠ y → y ≡ᶠ x
symᶠ reflᶠ = reflᶠ

trᶠ : {ℓ : Level} {A : Set ℓ} {x y z : A} → x ≡ᶠ y → y ≡ᶠ z → x ≡ᶠ z
trᶠ reflᶠ q = q

apᶠ : {ℓ ℓ' : Level} {A : Set ℓ} {B : Set ℓ'} (f : A → B) {x y : A} → x ≡ᶠ y → f x ≡ᶠ f y
apᶠ f reflᶠ = reflᶠ

coeᶠ : {A B : Set} → A ≡ᶠ B → A → B
coeᶠ reflᶠ a = a

-- Irrelevance of coercions (K for outer equality).
coe-irrᶠ : {A B : Set} (p q : A ≡ᶠ B) (x : A) → coeᶠ p x ≡ᶠ coeᶠ q x
coe-irrᶠ reflᶠ reflᶠ x = reflᶠ

------------------------------------------------------------------------
-- Outer thinnings, as DependentSide.Thinnings's inner ones: the outermost
-- constructor is position 0, and s ⊙ᵉ t is "first t, then s".

data Thᵉ : ℕᵉ → ℕᵉ → SSet where
  done : Thᵉ zero zero
  keep : {m n : ℕᵉ} → Thᵉ m n → Thᵉ (suc m) (suc n)
  skip : {m n : ℕᵉ} → Thᵉ m n → Thᵉ m (suc n)

infixr 9 _⊙ᵉ_

_⊙ᵉ_ : {m n k : ℕᵉ} → Thᵉ n k → Thᵉ m n → Thᵉ m k
done   ⊙ᵉ t      = t
keep s ⊙ᵉ keep t = keep (s ⊙ᵉ t)
keep s ⊙ᵉ skip t = skip (s ⊙ᵉ t)
skip s ⊙ᵉ t      = skip (s ⊙ᵉ t)

apᵉ : {A B : SSet} (f : A → B) {x y : A} → x ≡ᵉ y → f x ≡ᵉ f y
apᵉ f reflᵉ = reflᵉ

⊙ᵉ-assoc : {a b c d : ℕᵉ} (s : Thᵉ c d) (t : Thᵉ b c) (u : Thᵉ a b) → (s ⊙ᵉ t) ⊙ᵉ u ≡ᵉ s ⊙ᵉ (t ⊙ᵉ u)
⊙ᵉ-assoc done     t        u        = reflᵉ
⊙ᵉ-assoc (skip s) t        u        = apᵉ skip (⊙ᵉ-assoc s t u)
⊙ᵉ-assoc (keep s) (skip t) u        = apᵉ skip (⊙ᵉ-assoc s t u)
⊙ᵉ-assoc (keep s) (keep t) (skip u) = apᵉ skip (⊙ᵉ-assoc s t u)
⊙ᵉ-assoc (keep s) (keep t) (keep u) = apᵉ keep (⊙ᵉ-assoc s t u)

------------------------------------------------------------------------
-- Products over thinnings, as inner types: the faces through position
-- 0 first (keep), then the others (skip), so faces come in lexicographic
-- order.  Where no thinning is left (ΠTh (suc a) zero) the factor is ⊤.

ΠTh : (a b : ℕᵉ) → (Thᵉ a b → Set) → Set
ΠTh zero    zero    P = P done
ΠTh (suc a) zero    P = ⊤
ΠTh zero    (suc b) P = ΠTh zero b (λ θ → P (skip θ))
ΠTh (suc a) (suc b) P = ΠTh a b (λ θ → P (keep θ)) × ΠTh (suc a) b (λ θ → P (skip θ))

ix : {a b : ℕᵉ} {P : Thᵉ a b → Set} → ΠTh a b P → (θ : Thᵉ a b) → P θ
ix {zero}  {zero}  p done     = p
ix {zero}  {suc b} p (skip θ) = ix p θ
ix {suc a} {suc b} p (keep θ) = ix (fst p) θ
ix {suc a} {suc b} p (skip θ) = ix (snd p) θ

tab : {a b : ℕᵉ} {P : Thᵉ a b → Set} → ((θ : Thᵉ a b) → P θ) → ΠTh a b P
tab {zero}  {zero}  f = f done
tab {suc a} {zero}  f = tt
tab {zero}  {suc b} f = tab (λ θ → f (skip θ))
tab {suc a} {suc b} f = tab (λ θ → f (keep θ)) , tab (λ θ → f (skip θ))

ix-tab : {a b : ℕᵉ} {P : Thᵉ a b → Set} (f : (θ : Thᵉ a b) → P θ) (θ : Thᵉ a b) → ix (tab f) θ ≡ᶠ f θ
ix-tab {zero}  {zero}  f done     = reflᶠ
ix-tab {zero}  {suc b} f (skip θ) = ix-tab (λ θ → f (skip θ)) θ
ix-tab {suc a} {suc b} f (skip θ) = ix-tab (λ θ → f (skip θ)) θ
ix-tab {suc a} {suc b} f (keep θ) = ix-tab (λ θ → f (keep θ)) θ

ap₂ᶠ : {A B C : Set} (f : A → B → C) {a a' : A} {b b' : B} → a ≡ᶠ a' → b ≡ᶠ b' → f a b ≡ᶠ f a' b'
ap₂ᶠ f reflᶠ reflᶠ = reflᶠ

tab-cong : {a b : ℕᵉ} {P : Thᵉ a b → Set} (f g : (θ : Thᵉ a b) → P θ)
         → ((θ : Thᵉ a b) → f θ ≡ᶠ g θ) → tab f ≡ᶠ tab g
tab-cong {zero}  {zero}  f g e = e done
tab-cong {suc a} {zero}  f g e = reflᶠ
tab-cong {zero}  {suc b} f g e = tab-cong (λ θ → f (skip θ)) (λ θ → g (skip θ)) (λ θ → e (skip θ))
tab-cong {suc a} {suc b} f g e =
  ap₂ᶠ _,_ (tab-cong (λ θ → f (keep θ)) (λ θ → g (keep θ)) (λ θ → e (keep θ)))
           (tab-cong (λ θ → f (skip θ)) (λ θ → g (skip θ)) (λ θ → e (skip θ)))

------------------------------------------------------------------------
-- Generic lemmas for the coherence of restriction.

-- Two coercions of the components of a section at equal indices agree.
coe2 : {I : SSet} (Y : I → Set) (x : (i : I) → Y i) {i i' : I} → i ≡ᵉ i'
     → {C₁ C₂ C : Set} (p₁ : Y i ≡ᶠ C₁) (p₂ : C₁ ≡ᶠ C) (q₁ : Y i' ≡ᶠ C₂) (q₂ : C₂ ≡ᶠ C)
     → coeᶠ p₂ (coeᶠ p₁ (x i)) ≡ᶠ coeᶠ q₂ (coeᶠ q₁ (x i'))
coe2 Y x reflᵉ reflᶠ p₂ reflᶠ q₂ = coe-irrᶠ p₂ q₂ _

-- A path of pairs whose second components are tabulated.
pairTab : {S : Set} {a b : ℕᵉ} (Z : S → Thᵉ a b → Set) {s s' : S} (p : s ≡ᶠ s')
          (f : (θ : Thᵉ a b) → Z s θ) (g : (θ : Thᵉ a b) → Z s' θ)
        → ((θ : Thᵉ a b) → coeᶠ (apᶠ (λ σ → Z σ θ) p) (f θ) ≡ᶠ g θ)
        → _≡ᶠ_ {A = Σ S (λ σ → ΠTh a b (Z σ))} (s , tab f) (s' , tab g)
pairTab Z reflᶠ f g e = apᶠ (λ t → (_ , t)) (tab-cong f g e)

------------------------------------------------------------------------
-- The tower.

mutual
  Dep< : ℕᵉ → Set₁
  Dep< zero    = ⊤₁
  Dep< (suc k) = Σ (Dep< k) (λ D → Sk k D k → Set)

  Sk : (k : ℕᵉ) → Dep< k → ℕᵉ → Set
  Sk zero    D n = ⊤
  Sk (suc k) D n = Σ (Sk k (fst D) n) (λ ℓ → ΠTh (suc k) (suc n) (λ θ → snd D (res k (fst D) θ ℓ)))

  res : (k : ℕᵉ) (D : Dep< k) {m n : ℕᵉ} → Thᵉ (suc m) (suc n) → Sk k D n → Sk k D m
  res zero    D     θ ℓ = tt
  res (suc k) D {m} {n} θ ℓ =
      res k (fst D) θ (fst ℓ)
    , tab {suc k} {suc m} {λ τ → snd D (res k (fst D) τ (res k (fst D) θ (fst ℓ)))}
          (λ τ → coeᶠ (apᶠ (snd D) (res-⊙ k (fst D) τ θ (fst ℓ)))
                      (ix {suc k} {suc n} {λ t → snd D (res k (fst D) t (fst ℓ))} (snd ℓ) (θ ⊙ᵉ τ)))

  res-⊙ : (k : ℕᵉ) (D : Dep< k) {l m n : ℕᵉ} (τ : Thᵉ (suc l) (suc m)) (θ : Thᵉ (suc m) (suc n)) (ℓ : Sk k D n)
        → res k D (θ ⊙ᵉ τ) ℓ ≡ᶠ res k D τ (res k D θ ℓ)
  res-⊙ zero    D τ θ ℓ = reflᶠ
  res-⊙ (suc k) D {l} {m} {n} τ θ ℓ =
    pairTab (λ σ υ → snd D (res k (fst D) υ σ)) (res-⊙ k (fst D) τ θ (fst ℓ)) _ _
      (λ υ → trᶠ (coe2 (λ t → snd D (res k (fst D) t (fst ℓ)))
                       (ix {suc k} {suc n} {λ t → snd D (res k (fst D) t (fst ℓ))} (snd ℓ))
                       (⊙ᵉ-assoc θ τ υ)
                       (apᶠ (snd D) (res-⊙ k (fst D) υ (θ ⊙ᵉ τ) (fst ℓ)))
                       (apᶠ (λ σ → snd D (res k (fst D) υ σ)) (res-⊙ k (fst D) τ θ (fst ℓ)))
                       (apᶠ (snd D) (res-⊙ k (fst D) (τ ⊙ᵉ υ) θ (fst ℓ)))
                       (apᶠ (snd D) (res-⊙ k (fst D) υ τ (res k (fst D) θ (fst ℓ)))))
                 (symᶠ (apᶠ (coeᶠ (apᶠ (snd D) (res-⊙ k (fst D) υ τ (res k (fst D) θ (fst ℓ)))))
                             (ix-tab {suc k} {suc m} {λ τ' → snd D (res k (fst D) τ' (res k (fst D) θ (fst ℓ)))}
                                     (λ τ' → coeᶠ (apᶠ (snd D) (res-⊙ k (fst D) τ' θ (fst ℓ)))
                                                  (ix {suc k} {suc n} {λ t → snd D (res k (fst D) t (fst ℓ))}
                                                      (snd ℓ) (θ ⊙ᵉ τ')))
                                     (τ ⊙ᵉ υ)))))

------------------------------------------------------------------------
-- The dependent tower in degrees ≤ N, and the boundary of an N-simplex.

Dep≤ : ℕᵉ → Set₁
Dep≤ N = Dep< (suc N)

-- The boundaries of an N-simplex, labelled in D.
Bd : (N : ℕᵉ) → Dep< N → Set
Bd N D = Sk N D N
