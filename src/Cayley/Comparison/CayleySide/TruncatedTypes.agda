{-# OPTIONS --without-K #-}

------------------------------------------------------------------------
-- SST≤ N, the Cayley definition of semi-simplicial types on the degrees 0 to
-- N, and its explicit form for N ≤ 2.
--
-- It is the paper's definition of semi-simplicial types, formed on the
-- finite graph of these degrees, with identities omitted.
--
-- Objects are Fin (suc N), with degrees deg N (CayleySide.TruncatedData),
-- and the homs are the face inclusions of Instances.SemiSimplicialTypes:
-- Δ≤ N a b = Δ₊ (deg b) (deg a).  As for SST∞, the ∞-semicategory structure
-- δ≤ on Δ≤ N is the unique extension of its composition (the homs are sets).
--
-- A composable word in Δ≤ N strictly decreases degree, so there are no
-- words longer than N.  By the bounded-words cutoff (Recursion.Cutoffs,
-- Fun∞-words), for N ≤ 2 the ∞-functor data are level-0 hom data, i.e.
-- (LowLevels.Level1, SHP-comp) a proof that the face maps preserve
-- composition.  Written out, this is the explicit Data N of
-- CayleySide.TruncatedData:
--
--   SST≤-Data : N < 3 → SST≤ N ≃ Data N
------------------------------------------------------------------------

open import Agda.Builtin.Nat using () renaming (Nat to ℕ)

module Cayley.Comparison.CayleySide.TruncatedTypes (N : ℕ) where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences
open import Cayley.Instances.SemiSimplicialTypes using (_<_ ; z<s ; s<s ; fzero ; fsuc ; Δ₊ ; Δ₊-comp)
open import Cayley.Instances.SimplexStructure using (Δ₊-isSet ; mono-isProp ; <-isProp)
open import Cayley.Comparison.DependentSide.Thinnings
open import Cayley.Comparison.CayleySide.TruncatedData
import Cayley.Recursion.Structures (Ob N) as R
open import Cayley.LowLevels.Level1 (Ob N) using (isFunctor ; SHP-comp ; Assoc)
open import Cayley.Instances.SetValuedGraphs (Ob N) using (isSetG ; SC-on ; ×-isProp)
import Cayley.Recursion.UniformUniverse as U
open import Cayley.Recursion.TowerUniqueness using (module AtOb)
open AtOb (Ob N) using (Words)
open import Cayley.Recursion.Cutoffs using (module Cor)
open Cor (Ob N) using (NoLong ; Fun∞-words)
open import Agda.Builtin.Nat using (_+_)

------------------------------------------------------------------------
-- The truncated semi-simplex semicategory (op).

Δ≤ : R.Graph
Δ≤ a b = Δ₊ (deg N b) (deg N a)

Δ≤-comp : R.Comp Δ≤
Δ≤-comp a b c g f = Δ₊-comp f g

Δ≤-isSet : isSetG Δ≤
Δ≤-isSet a b = Δ₊-isSet (deg N b) (deg N a)

Δ≤-assoc : Assoc Δ≤-comp
Δ≤-assoc a b c g f x h = Σ-path refl (×-isProp (mono-isProp _) <-isProp _ _)

δ≤ : Σ (R.SC Δ≤) (λ δ → lower (fst δ 0) ≡ Δ≤-comp)
δ≤ = SC-on Δ≤-isSet Δ≤-comp Δ≤-assoc

C≤[_] : (Ob N → Set) → R.Graph
C≤[ X ] = R.Fam {⊤} (λ a _ → X a)

SST≤ : Set₁
SST≤ = Σ (Ob N → Set) (λ X →
         Σ (R.GMap Δ≤ C≤[ X ]) (λ F → R.Fun∞ F (fst δ≤) (R.canSC (λ a _ → X a))))

------------------------------------------------------------------------
-- No composable words longer than N.

private
  s<s-inv : {m n : ℕ} → suc m < suc n → m < n
  s<s-inv (s<s p) = p

  le-lt : {k b a : ℕ} → k < suc b → b < a → k < a
  le-lt {zero}  p       z<s     = z<s
  le-lt {zero}  p       (s<s q) = z<s
  le-lt {suc k} (s<s ()) z<s
  le-lt {suc k} (s<s p) (s<s q) = s<s (le-lt p q)

  lt-le : {k d n : ℕ} → k < d → d < suc n → k < n
  lt-le z<s     (s<s z<s)     = z<s
  lt-le z<s     (s<s (s<s q)) = z<s
  lt-le (s<s p) (s<s (s<s q)) = s<s (lt-le p (s<s q))

  +-not-< : (L j : ℕ) → (L + j) < L → ⊥
  +-not-< (suc L) j (s<s p) = +-not-< L j p

chain : (k : ℕ) (x : U.Fin (suc k) → Ob N) → Words Δ≤ k x → k < suc (deg N (x U.fz))
chain zero    x w = z<s
chain (suc k) x w =
  s<s (le-lt (chain k (λ i → x (U.fs i)) (λ i → w (U.fs i))) (snd (snd (w U.fz))))

noLong : (L : ℕ) → N < suc L → NoLong L Δ≤
noLong L hN j x w =
  +-not-< L j (lt-le (lt-le (s<s-inv (chain (suc (L + j)) x w)) (deg-bound N (x U.fz))) hN)

------------------------------------------------------------------------
-- Changing presentations: families as nested tuples, face maps as
-- thinnings.

lookup-inv : (M : ℕ) → (Ob M → Set) → Fam M
lookup-inv zero    φ = φ fzero
lookup-inv (suc M) φ = φ fzero , lookup-inv M (λ i → φ (fsuc i))

lookup-η : (M : ℕ) (Xs : Fam M) → lookup-inv M (lookup Xs) ≡ Xs
lookup-η zero    X         = refl
lookup-η (suc M) (Xt , Xl) = ap (λ v → Xt , v) (lookup-η M Xl)

lookup-ε : (M : ℕ) (φ : Ob M → Set) → lookup (lookup-inv M φ) ≡ φ
lookup-ε zero    φ = funext (λ { fzero → refl ; (fsuc ()) })
lookup-ε (suc M) φ = funext (λ { fzero → refl ; (fsuc i) → happly (lookup-ε M (λ i → φ (fsuc i))) i })

lookupE : (M : ℕ) → Fam M ≃ (Ob M → Set)
lookupE M = lookup , qinv→isEquiv (lookup-inv M) (lookup-η M) (lookup-ε M)

module _ (Xs : Fam N) where

  private
    X : Ob N → Set
    X = lookup Xs

    P : Ob N → ⊤ → Set
    P a _ = X a

    ⊤-Π : {B : ⊤ → Set} → ((u : ⊤) → B u) ≃ B tt
    ⊤-Π = (λ φ → φ tt) , qinv→isEquiv (λ b _ → b) (λ _ → refl) (λ _ → refl)

  gmapE : R.GMap Δ≤ C≤[ X ] ≃ ThForm N Xs
  gmapE = Π-fib (λ a → Π-fib (λ b → Π-base ΔE (λ _ → ⊤ → X a → X b) ● Π-fib (λ _ → ⊤-Π)))

  isFunctorE : (F : R.GMap Δ≤ C≤[ X ]) → isFunctor F Δ≤-comp (R.famcomp P) ≃ Fn N (fst gmapE F)
  isFunctorE F =
    Π-fib (λ a → Π-fib (λ b → Π-fib (λ c →
        Π-base ΔE (λ g → (f : Δ≤ a b) → F a c (Δ₊-comp f g) ≡ R.famcomp P a b c (F b c g) (F a b f))
      ● Π-fib (λ g →
          Π-base ΔE (λ f → F a c (Δ₊-comp f (fst ΔE g)) ≡ R.famcomp P a b c (F b c (fst ΔE g)) (F a b f))
        ● Π-fib (λ f →
            pre∙ (ap (F a c) (ΔE-comp (fst f) (snd f) (fst g) (snd g)))
          ● happly₂E
          ● ⊤-Π)))))

  -- For N ≤ 2, the ∞-functor data are a proof that the face maps preserve
  -- composition.
  Fun∞-Fn : N < 3 → (F : R.GMap Δ≤ C≤[ X ])
          → R.Fun∞ F (fst δ≤) (R.canSC P) ≃ Fn N (fst gmapE F)
  Fun∞-Fn hN F =
      Fun∞-words 0 F (fst δ≤) (R.canSC P) (noLong 2 hN)
    ● SHP-comp F (lower (fst (fst δ≤) 0)) (R.famcomp P)
    ● trE (λ m → isFunctor F m (R.famcomp P)) (snd δ≤)
    ● isFunctorE F

-- Truncated semi-simplicial types in degrees ≤ 2 are the explicit data.
SST≤-Data : N < 3 → SST≤ ≃ Data N
SST≤-Data hN =
    ≃-sym (Σ-base (lookupE N) (λ X → Σ (R.GMap Δ≤ C≤[ X ]) (λ F → R.Fun∞ F (fst δ≤) (R.canSC (λ a _ → X a)))))
  ● Σ-fib (λ Xs →
        Σ-fib (Fun∞-Fn Xs hN)
      ● Σ-base (gmapE Xs) (Fn N))
