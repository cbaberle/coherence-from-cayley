{-# OPTIONS --without-K #-}

------------------------------------------------------------------------
-- The graphs over which cones live: the truncated semi-simplex graph, with a
-- top object whose letters are the faces of a chosen simplex [n].
--
-- So a cone over the faces of [n] is part of the same kind of data as a
-- truncated semi-simplicial type, and the pointwise description of
-- CayleySide.Main applies to it as well.
--
-- A cone over the faces of [n] of dimension ≤ j' (in data of degrees
-- ≤ j') is the top data of a model over the graph Gr j' n: the objects of
-- Δ≤ (j'+1), with the top object given degree n instead of j'+1,
--
--   Gr j' n a b = Δ₊ (dg b) (dg a),   dg fzero = n,  dg (fsuc b) = deg j' b,
--
-- so a letter from the top to b is a face of [n] of dimension deg b, and
-- below the top Gr j' n is Δ≤ j' on the nose (Gr j' n (fsuc a) (fsuc b)
-- is Δ≤ j' a b).  At n = j' + 1 it is Δ≤ (j'+1) on the nose (deg (j'+1)
-- reduces to dg), so the cone of a (j'+1)-simplex is a case.
--
--   Gr-comp, Gr-isSet, Gr-assoc, δGr   as CayleySide.TruncatedTypes's
--                                      Δ≤-comp, …, δ≤;
--   noLongGr   no composable words longer than j' + 2 objects, if
--              j' < n: the top has rank j' + 1 (rank-<: letters lower the
--              rank; nothing maps into the top).
--
-- Plain HoTT.
------------------------------------------------------------------------

open import Agda.Builtin.Nat using () renaming (Nat to ℕ)

module Cayley.Comparison.Assembly.ConeGraphs (j' n : ℕ) where

open import Cayley.Foundations.Prelude
open import Cayley.Instances.SemiSimplicialTypes using (_<_ ; z<s ; s<s ; <-trans ; fzero ; fsuc ; Δ₊ ; Δ₊-comp)
open import Cayley.Instances.SimplexStructure using (Δ₊-isSet ; mono-isProp ; <-isProp)
open import Cayley.Comparison.CayleySide.TruncatedData using (Ob ; deg ; deg-bound ; <-irrefl)
import Cayley.Recursion.Structures (Ob (suc j')) as R
open import Cayley.LowLevels.Level1 (Ob (suc j')) using (Assoc)
open import Cayley.Instances.SetValuedGraphs (Ob (suc j')) using (isSetG ; SC-on ; ×-isProp)
import Cayley.Recursion.UniformUniverse as U
open import Cayley.Recursion.TowerUniqueness using (module AtOb)
open AtOb (Ob (suc j')) using (Words)
open import Cayley.Recursion.Cutoffs using (module Cor)
open Cor (Ob (suc j')) using (NoLong)
open import Agda.Builtin.Nat using (_+_)

------------------------------------------------------------------------
-- The graph.

dg : Ob (suc j') → ℕ
dg fzero    = n
dg (fsuc b) = deg j' b

Gr : R.Graph
Gr a b = Δ₊ (dg b) (dg a)

Gr-comp : R.Comp Gr
Gr-comp a b c g f = Δ₊-comp f g

Gr-isSet : isSetG Gr
Gr-isSet a b = Δ₊-isSet (dg b) (dg a)

Gr-assoc : Assoc Gr-comp
Gr-assoc a b c g f x h = Σ-path refl (×-isProp (mono-isProp _) <-isProp _ _)

δGr : Σ (R.SC Gr) (λ δ → lower (fst δ 0) ≡ Gr-comp)
δGr = SC-on Gr-isSet Gr-comp Gr-assoc

------------------------------------------------------------------------
-- No long words, if j' < n.

rank : Ob (suc j') → ℕ
rank fzero    = suc j'
rank (fsuc b) = deg j' b

rank-bound : (a : Ob (suc j')) → rank a < suc (suc j')
rank-bound fzero    = n<sn (suc j')
  where
    n<sn : (m : ℕ) → m < suc m
    n<sn zero    = z<s
    n<sn (suc m) = s<s (n<sn m)
rank-bound (fsuc b) = <-trans (deg-bound j' b) (n<sn' j')
  where
    n<sn' : (m : ℕ) → suc m < suc (suc m)
    n<sn' zero    = s<s z<s
    n<sn' (suc m) = s<s (n<sn' m)

private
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

module NoLongs (hn : j' < n) where

  -- Letters lower the rank.
  rank-< : (a b : Ob (suc j')) → Gr a b → rank b < rank a
  rank-< fzero    fzero    h = ⊥-elim (<-irrefl (snd (snd h)))
  rank-< fzero    (fsuc b) h = deg-bound j' b
  rank-< (fsuc a) fzero    h = ⊥-elim (<-irrefl (lt-le hn (<-trans (snd (snd h)) (deg-bound j' a))))
  rank-< (fsuc a) (fsuc b) h = snd (snd h)

  chainGr : (k : ℕ) (x : U.Fin (suc k) → Ob (suc j')) → Words Gr k x → k < suc (rank (x U.fz))
  chainGr zero    x w = z<s
  chainGr (suc k) x w =
    s<s (le-lt (chainGr k (λ i → x (U.fs i)) (λ i → w (U.fs i))) (rank-< (x U.fz) (x (U.fs U.fz)) (w U.fz)))

  noLongGr : (L : ℕ) → suc j' < suc L → NoLong L Gr
  noLongGr L hL k x w =
    +-not-< L k (lt-le (lt-le (s<s-inv (chainGr (suc (L + k)) x w)) (rank-bound (x U.fz))) hL)
