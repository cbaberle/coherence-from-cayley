{-# OPTIONS --without-K #-}

------------------------------------------------------------------------
-- The strictly increasing maps between finite ordinals, presented as an
-- inductive type of thinnings whose composition computes.
--
-- Th m n is the type of order-preserving injections Fin m → Fin n: the
-- inclusions of the faces with m vertices in a simplex with n vertices.
-- Thinnings compose by recursion, so composites of closed thinnings compute,
-- and functions out of Th m n for numerals m and n can be defined by cases.
--
-- ThE : Th m n ≃ (strictly monotone maps Fin m → Fin n), and hence
-- ΔE : Th (suc m) (suc n) × (m < n) ≃ Δ₊ m n, carrying composition of
-- thinnings to the composition of Instances.SemiSimplicialTypes (ΔE-comp).
------------------------------------------------------------------------

module Cayley.Comparison.DependentSide.Thinnings where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences
open import Cayley.Instances.SemiSimplicialTypes
  using (_<_ ; z<s ; s<s ; <-trans ; Fin ; fzero ; fsuc ; toℕ ; isStrictMono ; Δ₊ ; Δ₊-comp)
open import Cayley.Instances.SimplexStructure using (Fin-isSet ; <-isProp ; mono-isProp)
open import Cayley.Instances.SetValuedGraphs ℕ using (isSet ; ×-isProp ; equiv-prop ; Σ-isSet ; Π-isSet ; prop→set)

------------------------------------------------------------------------
-- Thinnings and their action.

data Th : ℕ → ℕ → Set where
  done : Th zero zero
  keep : {m n : ℕ} → Th m n → Th (suc m) (suc n)
  skip : {m n : ℕ} → Th m n → Th m (suc n)

thf : {m n : ℕ} → Th m n → Fin m → Fin n
thf done     ()
thf (keep t) fzero    = fzero
thf (keep t) (fsuc i) = fsuc (thf t i)
thf (skip t) i        = fsuc (thf t i)

thf-mono : {m n : ℕ} (t : Th m n) → isStrictMono (thf t)
thf-mono done     ()       j        p
thf-mono (keep t) fzero    fzero    ()
thf-mono (keep t) fzero    (fsuc j) p       = z<s
thf-mono (keep t) (fsuc i) fzero    ()
thf-mono (keep t) (fsuc i) (fsuc j) (s<s p) = s<s (thf-mono t i j p)
thf-mono (skip t) i        j        p       = s<s (thf-mono t i j p)

-- Composition: s ⊙ t is "first t, then s".
infixr 9 _⊙_
_⊙_ : {m n k : ℕ} → Th n k → Th m n → Th m k
done   ⊙ t      = t
keep s ⊙ keep t = keep (s ⊙ t)
keep s ⊙ skip t = skip (s ⊙ t)
skip s ⊙ t      = skip (s ⊙ t)

thf-⊙ : {m n k : ℕ} (s : Th n k) (t : Th m n) (i : Fin m) → thf (s ⊙ t) i ≡ thf s (thf t i)
thf-⊙ done     done     ()
thf-⊙ (keep s) (keep t) fzero    = refl
thf-⊙ (keep s) (keep t) (fsuc i) = ap fsuc (thf-⊙ s t i)
thf-⊙ (keep s) (skip t) i        = ap fsuc (thf-⊙ s t i)
thf-⊙ (skip s) t        i        = ap fsuc (thf-⊙ s t i)

⊙-assoc : {m n k l : ℕ} (s : Th k l) (t : Th n k) (u : Th m n) → (s ⊙ t) ⊙ u ≡ s ⊙ (t ⊙ u)
⊙-assoc done     t        u        = refl
⊙-assoc (keep s) (keep t) (keep u) = ap keep (⊙-assoc s t u)
⊙-assoc (keep s) (keep t) (skip u) = ap skip (⊙-assoc s t u)
⊙-assoc (keep s) (skip t) u        = ap skip (⊙-assoc s t u)
⊙-assoc (skip s) t        u        = ap skip (⊙-assoc s t u)

------------------------------------------------------------------------
-- Every strictly monotone map is the action of a unique thinning.

private
  Fin0 : Fin zero → ⊥
  Fin0 ()

  fzero≢fsuc : {n : ℕ} {j : Fin n} → _≡_ {A = Fin (suc n)} fzero (fsuc j) → ⊥
  fzero≢fsuc {n} e = tr code e tt
    where
      code : Fin (suc n) → Set
      code fzero    = ⊤
      code (fsuc _) = ⊥

  fpred : {n : ℕ} (k : Fin (suc n)) → zero < toℕ k → Fin n
  fpred (fsuc j) _ = j

  fsuc-fpred : {n : ℕ} (k : Fin (suc n)) (p : zero < toℕ k) → fsuc (fpred k p) ≡ k
  fsuc-fpred (fsuc j) _ = refl

  fsuc-inj : {n : ℕ} {i j : Fin n} → _≡_ {A = Fin (suc n)} (fsuc i) (fsuc j) → i ≡ j
  fsuc-inj {i = i} q = ap (λ k → pr k i) q
    where
      pr : {n : ℕ} → Fin (suc n) → Fin n → Fin n
      pr fzero    d = d
      pr (fsuc i) d = i

  s<s-inv : {m n : ℕ} → suc m < suc n → m < n
  s<s-inv (s<s p) = p

  -- The order on Fin, read through toℕ, along paths of elements.
  <F-tr : {n : ℕ} {i i' j j' : Fin n} → i ≡ i' → j ≡ j' → toℕ i < toℕ j → toℕ i' < toℕ j'
  <F-tr refl refl p = p

  skips : (n : ℕ) → Th zero n
  skips zero    = done
  skips (suc n) = skip (skips n)

Build : (m n : ℕ) (f : Fin m → Fin n) → Set
Build m n f = Σ (Th m n) (λ t → (i : Fin m) → thf t i ≡ f i)

build : (m n : ℕ) (f : Fin m → Fin n) → isStrictMono f → Build m n f
build-case : (m n : ℕ) (f : Fin (suc m) → Fin (suc n)) → isStrictMono f
           → (k : Fin (suc n)) → f fzero ≡ k → Build (suc m) (suc n) f

build zero    n       f mf = skips n , λ ()
build (suc m) zero    f mf = ⊥-elim (Fin0 (f fzero))
build (suc m) (suc n) f mf = build-case m n f mf (f fzero) refl

build-case m n f mf fzero e = keep (fst r) , pt
  where
    pos : (i : Fin m) → zero < toℕ (f (fsuc i))
    pos i = <F-tr {i = f fzero} {i' = fzero} e refl (mf fzero (fsuc i) z<s)

    f' : Fin m → Fin n
    f' i = fpred (f (fsuc i)) (pos i)

    mf' : isStrictMono f'
    mf' i j p = s<s-inv (<F-tr (sym (fsuc-fpred _ (pos i))) (sym (fsuc-fpred _ (pos j)))
                               (mf (fsuc i) (fsuc j) (s<s p)))

    r : Build m n f'
    r = build m n f' mf'

    pt : (i : Fin (suc m)) → thf (keep (fst r)) i ≡ f i
    pt fzero    = sym e
    pt (fsuc i) = ap fsuc (snd r i) ∙ fsuc-fpred _ (pos i)

build-case m n f mf (fsuc j) e = skip (fst r) , pt
  where
    pos : (i : Fin (suc m)) → zero < toℕ (f i)
    pos fzero    = <F-tr {i = fzero} {i' = fzero} {j = fsuc j} {j' = f fzero} refl (sym e) z<s
    pos (fsuc i) = <-trans (pos fzero) (mf fzero (fsuc i) z<s)

    f' : Fin (suc m) → Fin n
    f' i = fpred (f i) (pos i)

    mf' : isStrictMono f'
    mf' i j p = s<s-inv (<F-tr (sym (fsuc-fpred _ (pos i))) (sym (fsuc-fpred _ (pos j))) (mf i j p))

    r : Build (suc m) n f'
    r = build (suc m) n f' mf'

    pt : (i : Fin (suc m)) → thf (skip (fst r)) i ≡ f i
    pt i = ap fsuc (snd r i) ∙ fsuc-fpred _ (pos i)

thf-inj : {m n : ℕ} (s t : Th m n) → ((i : Fin m) → thf s i ≡ thf t i) → s ≡ t
thf-inj done     done     h = refl
thf-inj (keep s) (keep t) h = ap keep (thf-inj s t (λ i → fsuc-inj (h (fsuc i))))
thf-inj (keep s) (skip t) h = ⊥-elim (fzero≢fsuc (h fzero))
thf-inj (skip s) (keep t) h = ⊥-elim (fzero≢fsuc (sym (h fzero)))
thf-inj (skip s) (skip t) h = ap skip (thf-inj s t (λ i → fsuc-inj (h i)))

ThE : {m n : ℕ} → Th m n ≃ Σ (Fin m → Fin n) isStrictMono
ThE {m} {n} =
    (λ t → thf t , thf-mono t)
  , qinv→isEquiv (λ { (f , mf) → fst (build m n f mf) })
      (λ t → thf-inj _ t (snd (build m n (thf t) (thf-mono t))))
      (λ { (f , mf) → Σ-path (funext (snd (build m n f mf))) (mono-isProp f _ _) })

Th-isSet : {m n : ℕ} → isSet (Th m n)
Th-isSet {m} {n} x y =
  equiv-prop (apE ThE)
    (Σ-isSet (Π-isSet (λ _ → Fin-isSet)) (λ f → prop→set (mono-isProp f)) (fst ThE x) (fst ThE y))

------------------------------------------------------------------------
-- Face inclusions as thinnings.

ΔE : {m n : ℕ} → (Th (suc m) (suc n) × (m < n)) ≃ Δ₊ m n
ΔE = ×-equiv ThE ≃-refl
   ● ( (λ { ((f , mf) , p) → f , mf , p })
     , qinv→isEquiv (λ { (f , mf , p) → (f , mf) , p }) (λ _ → refl) (λ _ → refl))

ΔE-β : {m n : ℕ} (t : Th (suc m) (suc n)) (p : m < n) → fst ΔE (t , p) ≡ (thf t , thf-mono t , p)
ΔE-β t p = refl

-- Composition of thinnings is composition of face inclusions.
ΔE-comp : {l m n : ℕ} (s : Th (suc m) (suc n)) (p : m < n) (t : Th (suc l) (suc m)) (q : l < m)
        → fst ΔE (s ⊙ t , <-trans q p) ≡ Δ₊-comp (fst ΔE (s , p)) (fst ΔE (t , q))
ΔE-comp s p t q =
  Σ-path (funext (thf-⊙ s t)) (×-isProp (mono-isProp _) <-isProp _ _)
