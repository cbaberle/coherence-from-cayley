{-# OPTIONS --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- The graph of a cone restricted to one of its top faces θ: the only letter
-- from the top object to the second object is θ itself.
--
-- For a face θ of [n] of dimension M + 1, the graph of the ⊤⊤-model at θ
-- (Assembly.ConePeeling): the objects of Δ≤ (M+2), with the top object fzero
-- of degree n and the second object fsuc fzero of degree M + 1, as in
-- Assembly.ConeGraphs.Gr (M+1) n, except that the top's letters to the
-- second object are restricted to θ (one letter ι):
--
--   Grθ fzero (fsuc fzero)       = ⊤                (ι, standing for θ)
--   Grθ fzero (fsuc (fsuc b))    = Δ₊ (deg M b) n   (faces of [n])
--   Grθ (fsuc a) (fsuc b)        = Δ≤ (M+1) a b     (on the nose)
--   Grθ _ fzero                  = ⊥                (nothing into the top)
--
-- and g ∘ ι = θ ∘ g (as maps).  The map to Gr (M+1) n sending ι to θ is a
-- strict graph map, but not a full inclusion: for the split of a cone, (R2)
-- is naturality along it, followed by evaluation at the second object.
--
--   Grθ-comp, Grθ-isSet, Grθ-assoc, δGrθ   as Assembly.ConeGraphs's;
--   noLongGrθ   no composable words longer than M + 2 letters (ranks).
--
-- Plain HoTT.
------------------------------------------------------------------------

open import Agda.Builtin.Nat using (suc) renaming (Nat to ℕ)
open import Cayley.Instances.SemiSimplicialTypes using (Δ₊)

module Cayley.Comparison.Assembly.FaceGraphs (M n : ℕ) (θ : Δ₊ (suc M) n) where

open import Cayley.Foundations.Prelude
open import Cayley.Instances.SemiSimplicialTypes using (_<_ ; z<s ; s<s ; <-trans ; fzero ; fsuc ; Δ₊-comp)
open import Cayley.Instances.SimplexStructure using (Δ₊-isSet ; mono-isProp ; <-isProp)
open import Cayley.Comparison.CayleySide.TruncatedData using (Ob ; deg ; deg-bound ; <-irrefl)
import Cayley.Recursion.Structures (Ob (suc (suc M))) as R
open import Cayley.LowLevels.Level1 (Ob (suc (suc M))) using (Assoc)
open import Cayley.Instances.SetValuedGraphs (Ob (suc (suc M))) using (isSetG ; SC-on ; ×-isProp)
import Cayley.Recursion.UniformUniverse as U
open import Cayley.Recursion.TowerUniqueness using (module AtOb)
open AtOb (Ob (suc (suc M))) using (Words)
open import Cayley.Recursion.Cutoffs using (module Cor)
open Cor (Ob (suc (suc M))) using (NoLong)
open import Agda.Builtin.Nat using (_+_)

------------------------------------------------------------------------
-- The graph.

Grθ : R.Graph
Grθ fzero    fzero           = ⊥
Grθ fzero    (fsuc fzero)    = ⊤
Grθ fzero    (fsuc (fsuc b)) = Δ₊ (deg M b) n
Grθ (fsuc a) fzero           = ⊥
Grθ (fsuc a) (fsuc b)        = Δ₊ (deg (suc M) b) (deg (suc M) a)

-- No letter of Δ≤ (M+1) into its top object.
noTop : (a : Ob (suc M)) → Δ₊ (suc M) (deg (suc M) a) → ⊥
noTop a h = <-irrefl (lt-le' (snd (snd h)) (deg-bound (suc M) a))
  where
    lt-le' : {k d m : ℕ} → k < d → d < suc m → k < m
    lt-le' z<s     (s<s z<s)     = z<s
    lt-le' z<s     (s<s (s<s r)) = z<s
    lt-le' (s<s r) (s<s (s<s q)) = s<s (lt-le' r (s<s q))

Grθ-comp : R.Comp Grθ
Grθ-comp fzero    fzero           c               g f = ⊥-elim f
Grθ-comp fzero    (fsuc fzero)    fzero           g f = ⊥-elim g
Grθ-comp fzero    (fsuc fzero)    (fsuc fzero)    g f = ⊥-elim (noTop fzero g)
Grθ-comp fzero    (fsuc fzero)    (fsuc (fsuc c)) g f = Δ₊-comp θ g
Grθ-comp fzero    (fsuc (fsuc b)) fzero           g f = ⊥-elim g
Grθ-comp fzero    (fsuc (fsuc b)) (fsuc fzero)    g f = ⊥-elim (noTop (fsuc b) g)
Grθ-comp fzero    (fsuc (fsuc b)) (fsuc (fsuc c)) g f = Δ₊-comp f g
Grθ-comp (fsuc a) fzero           c               g f = ⊥-elim f
Grθ-comp (fsuc a) (fsuc b)        fzero           g f = ⊥-elim g
Grθ-comp (fsuc a) (fsuc b)        (fsuc c)        g f = Δ₊-comp f g

Grθ-isSet : isSetG Grθ
Grθ-isSet fzero    fzero           = λ x → ⊥-elim x
Grθ-isSet fzero    (fsuc fzero)    = λ { tt tt refl refl → refl }
Grθ-isSet fzero    (fsuc (fsuc b)) = Δ₊-isSet (deg M b) n
Grθ-isSet (fsuc a) fzero           = λ x → ⊥-elim x
Grθ-isSet (fsuc a) (fsuc b)        = Δ₊-isSet (deg (suc M) b) (deg (suc M) a)

private
  Δp : {l m : ℕ} {u v : Δ₊ l m} → fst u ≡ fst v → u ≡ v
  Δp {u = u} {v} refl = Σ-path refl (×-isProp (mono-isProp _) <-isProp _ _)

-- Every case is a composite of maps, or vacuous.
Grθ-assoc : Assoc Grθ-comp
Grθ-assoc fzero                  b                c                g f x        h = ⊥-elim (hz x h)
  where
    hz : (x : Ob (suc (suc M))) → Grθ x fzero → ⊥
    hz fzero    h = h
    hz (fsuc x) h = h
Grθ-assoc (fsuc a)               fzero            c                g f x        h = ⊥-elim f
Grθ-assoc (fsuc a)               (fsuc b)         fzero            g f x        h = ⊥-elim g
Grθ-assoc (fsuc fzero)           (fsuc fzero)     (fsuc c)         g f x        h = ⊥-elim (noTop fzero f)
Grθ-assoc (fsuc fzero)           (fsuc (fsuc b))  (fsuc fzero)     g f x        h = ⊥-elim (noTop (fsuc b) g)
Grθ-assoc (fsuc fzero)           (fsuc (fsuc b))  (fsuc (fsuc c))  g f fzero    h = Δp refl
Grθ-assoc (fsuc fzero)           (fsuc (fsuc b))  (fsuc (fsuc c))  g f (fsuc x) h = Δp refl
Grθ-assoc (fsuc (fsuc a))        (fsuc fzero)     c                g f x        h = ⊥-elim (noTop (fsuc a) f)
Grθ-assoc (fsuc (fsuc a))        (fsuc (fsuc b))  (fsuc fzero)     g f x        h = ⊥-elim (noTop (fsuc b) g)
Grθ-assoc (fsuc (fsuc a))        (fsuc (fsuc b))  (fsuc (fsuc c))  g f fzero    h = Δp refl
Grθ-assoc (fsuc (fsuc a))        (fsuc (fsuc b))  (fsuc (fsuc c))  g f (fsuc x) h = Δp refl

δGrθ : Σ (R.SC Grθ) (λ δ → lower (fst δ 0) ≡ Grθ-comp)
δGrθ = SC-on Grθ-isSet Grθ-comp Grθ-assoc

------------------------------------------------------------------------
-- No long words.

private
  n<sn : (m : ℕ) → m < suc m
  n<sn zero    = z<s
  n<sn (suc m) = s<s (n<sn m)

  s<s-inv : {m k : ℕ} → suc m < suc k → m < k
  s<s-inv (s<s p) = p

  le-lt : {k b a : ℕ} → k < suc b → b < a → k < a
  le-lt {zero}  p       z<s     = z<s
  le-lt {zero}  p       (s<s q) = z<s
  le-lt {suc k} (s<s ()) z<s
  le-lt {suc k} (s<s p) (s<s q) = s<s (le-lt p q)

  lt-le : {k d m : ℕ} → k < d → d < suc m → k < m
  lt-le z<s     (s<s z<s)     = z<s
  lt-le z<s     (s<s (s<s q)) = z<s
  lt-le (s<s p) (s<s (s<s q)) = s<s (lt-le p (s<s q))

  +-not-< : (L k : ℕ) → (L + k) < L → ⊥
  +-not-< (suc L) k (s<s p) = +-not-< L k p

rank : Ob (suc (suc M)) → ℕ
rank fzero    = suc (suc M)
rank (fsuc b) = deg (suc M) b

rank-bound : (a : Ob (suc (suc M))) → rank a < suc (suc (suc M))
rank-bound fzero    = n<sn (suc (suc M))
rank-bound (fsuc b) = <-trans (deg-bound (suc M) b) (n<sn (suc (suc M)))

-- Letters lower the rank.
rank-< : (a b : Ob (suc (suc M))) → Grθ a b → rank b < rank a
rank-< fzero    fzero           h = ⊥-elim h
rank-< fzero    (fsuc fzero)    h = n<sn (suc M)
rank-< fzero    (fsuc (fsuc b)) h = <-trans (deg-bound M b) (n<sn (suc M))
rank-< (fsuc a) fzero           h = ⊥-elim h
rank-< (fsuc a) (fsuc b)        h = snd (snd h)

chainGrθ : (k : ℕ) (x : U.Fin (suc k) → Ob (suc (suc M))) → Words Grθ k x → k < suc (rank (x U.fz))
chainGrθ zero    x w = z<s
chainGrθ (suc k) x w =
  s<s (le-lt (chainGrθ k (λ i → x (U.fs i)) (λ i → w (U.fs i))) (rank-< (x U.fz) (x (U.fs U.fz)) (w U.fz)))

noLongGrθ : (L : ℕ) → suc (suc M) < suc L → NoLong L Grθ
noLongGrθ L hL k x w =
  +-not-< L k (lt-le (lt-le (s<s-inv (chainGrθ (suc (L + k)) x w)) (rank-bound (x U.fz))) hL)
