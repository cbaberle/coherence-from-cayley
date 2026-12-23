{-# OPTIONS --without-K #-}

------------------------------------------------------------------------
-- A check at one closed flag: the associator and pentagonator of thinnings
-- compute to refl, and the cube of Degree4.CayleySide is the plain one.
--
-- The flag is
--   [4] → [3] → [2] → [1] → [0]
-- given by closed thinnings.  There the associator (test) and the
-- pentagonator πTH (test2) are refl, and the cube that Degree4.CayleySide
-- produces is, judgmentally, the cube of Degree4.StrictCube for the plain
-- data, with no transport left (test3).
------------------------------------------------------------------------

module Cayley.Comparison.LowDegrees.Degree4.CayleySideClosed where

open import Cayley.Foundations.Prelude
open import Cayley.Instances.SemiSimplicialTypes using (z<s ; s<s ; fzero ; fsuc)
open import Cayley.Comparison.DependentSide.Thinnings
open import Cayley.Comparison.CayleySide.TruncatedData
open import Cayley.Comparison.LowDegrees.ThinningGraph 4

a4 a3 a2 a1 : Ob 4
a4 = fzero
a3 = fsuc fzero
a2 = fsuc (fsuc fzero)
a1 = fsuc (fsuc (fsuc fzero))

h : TH a4 a3
h = skip (keep (keep (keep (keep done)))) , s<s (s<s (s<s z<s))

f : TH a3 a2
f = keep (skip (keep (keep done))) , s<s (s<s z<s)

g : TH a2 a1
g = keep (keep (skip done)) , s<s z<s

test : TH-assoc a3 a2 a1 g f a4 h ≡ refl
test = refl

a0 : Ob 4
a0 = fsuc (fsuc (fsuc (fsuc fzero)))

k : TH a1 a0
k = keep (skip done) , z<s

open import Cayley.Comparison.LowDegrees.Degree4.CayleySide using (πTH)

-- πTH a b d x g f h z k, chain z →k x →h a →f b →g d
test2 : πTH a2 a1 a0 a3 k g f a4 h ≡ refl
test2 = refl

import Cayley.Recursion.Structures (Ob 4) as R
open import Cayley.LowLevels.Level1 (Ob 4) using (isFunctor)
open import Cayley.LowLevels.Level2.CoreLemma (Ob 4) using (Hex')
open import Cayley.LowLevels.Level3.TopEnd (Ob 4) using (reflA)
open import Cayley.Comparison.LowDegrees.Degree4.StrictCube (Ob 4) using (module Defs)
open import Cayley.Comparison.LowDegrees.Degree4.StrictCubeAnySource (Ob 4) using (module Gen)

module _ (P : Ob 4 → ⊤ → Set) (F : R.GMap TH (R.Fam P)) (φ : isFunctor F TH-comp (R.famcomp P))
         (hx : Hex' F TH-comp (R.famcomp P) φ TH-assoc (reflA P)) where

  -- chain z →k x →h a →f b →g d  =  a4 → a3 → a2 → a1 → a0
  kk = h ; hh = f ; ff = g ; gg = k
  gf = TH-comp a2 a1 a0 gg ff
  fh = TH-comp a3 a2 a1 ff hh
  hk = TH-comp a4 a3 a2 hh kk
  t₁ = TH-comp a4 a3 a1 fh kk
  y₁ = TH-comp a3 a2 a0 gf hh

  test3 : Gen.At.Cube P F TH-comp φ TH-assoc hx πTH a2 a1 a0 a3 gg ff hh a4 kk
        ≡ Defs.CubeAll P (F a4 a3 kk) (F a3 a2 hh) (F a2 a1 ff) (F a1 a0 gg)
                       (F a4 a2 hk) (F a3 a1 fh) (F a2 a0 gf) (F a4 a1 t₁) (F a3 a0 y₁)
                       (F a4 a0 (TH-comp a4 a3 a0 y₁ kk))
                       (φ a4 a3 a2 hh kk) (φ a3 a2 a1 ff hh) (φ a2 a1 a0 gg ff)
                       (φ a4 a3 a1 fh kk) (φ a4 a2 a1 ff hk) (φ a3 a2 a0 gf hh) (φ a3 a1 a0 gg fh)
                       (φ a4 a3 a0 y₁ kk) (φ a4 a2 a0 gf hk) (φ a4 a1 a0 gg t₁)
                       (hx a3 a2 a1 a4 ff hh kk) (hx a2 a1 a0 a3 gg ff hh) (hx a3 a2 a0 a4 gf hh kk)
                       (hx a3 a1 a0 a4 gg fh kk) (hx a2 a1 a0 a4 gg ff hk)
  test3 = refl
