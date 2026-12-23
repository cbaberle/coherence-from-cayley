{-# OPTIONS --without-K #-}

------------------------------------------------------------------------
-- The dependent tower in degree 3: definitions of Dep≤3 and of the boundary
-- labellings of a tetrahedron.
--
--   Dep≤3 = Σ V E T. (a b c d : V) (ab : E a b) … (ad : E a d)
--                    → T a b c ab bc ac → T a b d ab bd ad
--                    → T a c d ac cd ad → T b c d bc cd bd → Set
--
-- and the level-1 version e2' : Dep≤2 ≃ Data1 2 of e2 (in degrees ≤ 2
-- there are no composable triples, so the squares are vacuous).
------------------------------------------------------------------------

module Cayley.Comparison.LowDegrees.Degree3.DependentSide where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences
open import Cayley.Instances.SemiSimplicialTypes using (_<_ ; z<s ; s<s)
open import Cayley.Comparison.CayleySide.TruncatedData
open import Cayley.Comparison.LowDegrees.TruncatedData1
open import Cayley.Comparison.LowDegrees.Degree2

------------------------------------------------------------------------
-- No composable triples in degrees ≤ 2.

private
  pos : {k l : ℕ} → k < l → zero < l
  pos z<s     = z<s
  pos (s<s _) = z<s

  up : {a b c : ℕ} → a < b → b < c → suc a < c
  up z<s     (s<s q) = s<s (pos q)
  up (s<s p) (s<s q) = s<s (up p q)

  lt-left : {a c : ℕ} → suc a < c → a < c
  lt-left (s<s z<s)     = z<s
  lt-left (s<s (s<s p)) = s<s (lt-left (s<s p))

  two< : (k : ℕ) {n : ℕ} → suc (suc k) < n → suc (suc zero) < n
  two< zero    p = p
  two< (suc k) p = two< k (lt-left p)

  not3 : {n : ℕ} → suc (suc zero) < n → n < suc (suc (suc zero)) → ⊥
  not3 (s<s (s<s z<s)) (s<s (s<s (s<s ())))

noTriple : {a b d x : Ob 2} → Hm 2 b d → Hm 2 a b → Hm 2 x a → ⊥
noTriple {x = x} (_ , p) (_ , q) (_ , r) = not3 (two< _ (up (up p q) r)) (deg-bound 2 x)

Sq2-contr : {Xs : Fam 2} (F : ThForm 2 Xs) (φ : Fn 2 F) → isContr (Sq 2 F φ)
Sq2-contr F φ =
    (λ a b d x g f h y → ⊥-elim (noTriple {a} {b} {d} {x} g f h))
  , λ s → funext λ a → funext λ b → funext λ d → funext λ x → funext λ g → funext λ f → funext λ h →
          funext λ y → ⊥-elim (noTriple {a} {b} {d} {x} g f h)

data1-2 : Data 2 ≃ Data1 2
data1-2 = Σ-fib (λ Xs → Σ-fib (λ F → ≃-sym (Σ-contr-fib (Sq2-contr F))))

e2' : Dep≤2 ≃ Data1 2
e2' = e2 ● data1-2

------------------------------------------------------------------------
-- The dependent tower in degree 3.

Dep≤3 : Set₁
Dep≤3 =
  Σ Set (λ V → Σ (V → V → Set) (λ E → Σ ((a b c : V) → E a b → E b c → E a c → Set) (λ T →
    (a b c d : V) (ab : E a b) (bc : E b c) (cd : E c d) (ac : E a c) (bd : E b d) (ad : E a d)
    → T a b c ab bc ac → T a b d ab bd ad → T a c d ac cd ad → T b c d bc cd bd → Set)))

-- The boundary of a tetrahedron in the dependent tower.
B₃ : Dep≤2 → Set
B₃ (V , E , T) =
  Σ V λ a → Σ V λ b → Σ V λ c → Σ V λ d →
  Σ (E a b) λ ab → Σ (E b c) λ bc → Σ (E c d) λ cd → Σ (E a c) λ ac → Σ (E b d) λ bd → Σ (E a d) λ ad →
  T a b c ab bc ac × T a b d ab bd ad × T a c d ac cd ad × T b c d bc cd bd
