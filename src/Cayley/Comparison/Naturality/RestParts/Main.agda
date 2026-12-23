{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- (R1) in the form that the assembly asks for: at every level, the rest
-- parts of the big model and of the cone over any top simplex are the
-- smaller ones.
--
-- At the Cayley side's level j, from the equivalences at each level
-- (RestParts.Tower) and the last level (RestParts.LastLevel):
--
--   r1big    for the big model along F : Δ≤ (M+1) → Fam X, against its
--            restriction to Δ≤ M, at Assembly.PeelingHypotheses's base
--            points;
--   r1N      for the ⊤-model over Assembly.ConeGraphs.Gr M n, at every top
--            degree n > M and every lower and top data, against the
--            lower data (Assembly.ConeStepBase.R1N j);
--   r1cone   its case n = M + 1 (Assembly.PeelingHypotheses.R1cone).
--
-- Both are the tower at any base points; the small model is the
-- restriction to fsuc on the nose (Δ≤ (M+1) and Gr M n agree with
-- Δ≤ M at fsuc objects).
------------------------------------------------------------------------

open import Cayley.Correctness.Translation.Words using (ℕᵉ ; suc)

module Cayley.Comparison.Naturality.RestParts.Main (j : ℕᵉ) where

open import Cayley.Foundations.Prelude
open import Cayley.Instances.SemiSimplicialTypes using (_<_ ; <-trans ; fzero ; fsuc)
open import Cayley.Comparison.CayleySide.TruncatedData using (Ob ; <-irrefl ; deg ; deg-bound)
import Cayley.Comparison.Assembly.ConeGraphs as ConeGraphs
import Cayley.Comparison.Assembly.PeelingHypotheses as PHyp
import Cayley.Comparison.Assembly.Cones as Cones
import Cayley.Comparison.Assembly.LevelZeroSplit as LevelZeroSplit
open import Cayley.Comparison.Assembly.PeelingInstance using (module Models)
open import Cayley.Comparison.Naturality.RestParts.Tower using (module Tower)
open import Cayley.Comparison.Naturality.RestParts.LastLevel using (module Last)

module PH = PHyp j
open PH using (M)
module Sp = LevelZeroSplit M
module Mo = Models M
module CN = Cones j

------------------------------------------------------------------------
-- The big model.

noInB : (a : Sp.ObB) → Sp.B.Δ≤ a fzero → ⊥
noInB fzero    h = <-irrefl (snd (snd h))
noInB (fsuc a) h = <-irrefl (<-trans (snd (snd h)) (deg-bound M a))

r1big : PH.R1big
r1big X F φ = T.r1 j (A.BB.pr j B.gX) B.C.gs , λ π → L.restContr j refl B.gX π
  where
    module B = PH.Big X F φ
    module A = Mo.AtX X F φ
    module T = Tower {M} Sp.B.Δ≤ Sp.B.Δ≤-comp Sp.B.Δ≤-isSet (Mo.Qof X) F φ noInB
    module L = Last {M} Sp.B.Δ≤ Sp.B.Δ≤-comp (Mo.Qof X) F φ (deg (suc M)) (λ a b h → snd (snd h)) (deg-bound M)

------------------------------------------------------------------------
-- The ⊤-models over Gr M n, at every top degree n > M (Assembly.ConeStepBase.R1N j,
-- which this is on the nose), and at n = M + 1 (R1cone).

r1N : (n : ℕ) (hn : M < n) (Xs : Sp.ObS → Set) (Fs : Sp.SmallF Xs) (φs : Sp.Smallφ Xs Fs)
      (t : CN.AtL.Ftop n hn Xs Fs φs) (p : CN.AtL.φtop n hn Xs Fs φs t)
    → CN.AtL.AtTop.R1c n hn Xs Fs φs t p
r1N n hn Xs Fs φs t p = T.r1 j (A.B⊤.pr j A.g⊤) A.gs , λ π → L.restContr j refl A.g⊤ π
  where
    module A = CN.AtL n hn Xs Fs φs
    module Gn = ConeGraphs M n
    noIn⊤ : (a : Ob (suc M)) → Gn.Gr a fzero → ⊥
    noIn⊤ fzero    h = <-irrefl (snd (snd h))
    noIn⊤ (fsuc a) h = <-irrefl (<-trans (Gn.NoLongs.rank-< hn (fsuc a) fzero h) (deg-bound M a))
    module T = Tower {M} Gn.Gr Gn.Gr-comp Gn.Gr-isSet A.Q⊤ (A.FT t) (A.φT t p) noIn⊤
    module L = Last {M} Gn.Gr Gn.Gr-comp A.Q⊤ (A.FT t) (A.φT t p) Gn.rank
                    (λ a b h → Gn.NoLongs.rank-< hn a b h) (deg-bound M)

r1cone : PH.R1cone
r1cone = r1N (suc M) (Mo.<-suc M)
