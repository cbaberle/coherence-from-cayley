{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- The first peel: data of degree M + 1 on the Cayley side are data of degree
-- M, a type of new simplices, and a map from it to the cones.
--
--   peelA : CayleySide.Main (suc j).Dataᴾ γδ
--             ≃ Σ (L : CayleySide.Main j .Dataᴾ γδ). Σ X. (X → ConeA L)
--
-- with ConeA L Assembly.Cones's cone over the faces of [M+1] of dimension
-- ≤ M at L (n = M + 1, index proof Assembly.PeelingInstance.Models.<-suc M
-- M).  The steps:
--
--   cellsStep   the big cells (level suc j) are the small cells (level j)
--               with a cone cell over them for each top simplex x
--               (Assembly.PeelingLastLevel.EvalTop.B1top at the models of
--               Assembly.PeelingInstance);
--   splitE      the level-0 data split along Fin, the top object against
--               the others, and the Π over the top simplices swapped
--               outward (Assembly.LevelZeroSplit).
--
-- Every forward map is a restriction, so the lower data of a big datum
-- is its restriction to the fsuc objects, its new simplices are X fzero,
-- and the cone of x is (Ftx x, φtx x, its cells over x).
--
-- Parameters: exactly the hypotheses consumed (Assembly.PeelingHypotheses):
-- (R1) for the cones and for the big model, and (R2), at the Cayley side's
-- base points.
------------------------------------------------------------------------

open import Cayley.Correctness.Translation.Words using (ℕᵉ ; suc)
import Cayley.Comparison.Assembly.PeelingHypotheses as PeelingHypotheses

module Cayley.Comparison.Assembly.PeelingStep (j : ℕᵉ) (ρ : PeelingHypotheses.R1cone j) (ρB : PeelingHypotheses.R1big j) (r2 : PeelingHypotheses.R2big j ρ ρB) where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences using (Σ-fib)
open import Cayley.Instances.SemiSimplicialTypes using (fzero)
import Cayley.Comparison.CayleySide.Main as CayleySide
open PeelingHypotheses j

module AS = CayleySide j

------------------------------------------------------------------------
-- The lower cells, and the cells of a cone over them.

Λ : (Xs : Sp.ObS → Set) (Fs : Sp.SmallF Xs) → Sp.Smallφ Xs Fs → Set
Λ Xs Fs φs = CN.AtL.TS.Pc (suc M) (Mo.<-suc M) Xs Fs φs j (CN.AtL.gs (suc M) (Mo.<-suc M) Xs Fs φs)

Cl : (Xs : Sp.ObS → Set) (Fs : Sp.SmallF Xs) (φs : Sp.Smallφ Xs Fs) (t : Sp.Ftop Xs) → Sp.φtop Xs Fs t → Λ Xs Fs φs → Set
Cl Xs Fs φs t p λ' = CN.AtL.AtTop.Cells (suc M) (Mo.<-suc M) Xs Fs φs t p (ρ Xs Fs φs t p) λ'

module SO = Sp.Over Λ Cl

------------------------------------------------------------------------
-- The data of degrees ≤ M + 1 and ≤ M, and the cone (the first peel's,
-- Assembly.Cones's at n = M + 1).

C' : Set₁
C' = AB.Dataᴾ AB.γδ

C : Set₁
C = AS.Dataᴾ AS.γδ

ConeA : C → Set
ConeA L = CN.AtL.Cone (suc M) (Mo.<-suc M) (fst L) (fst (snd L)) (fst (snd (snd L)))
                      (ρ (fst L) (fst (snd L)) (fst (snd (snd L)))) (snd (snd (snd L)))

------------------------------------------------------------------------
-- The first peel on the cells, Etop-shaped.

cellsStep : (X : Sp.ObB → Set) (F : Sp.BigF X) (φ : Sp.Bigφ X F)
          → Mo.AtX.TB.Pc X F φ (suc j) (Big.gX X F φ)
          ≃ SO.Body (X fzero) (Sp.rXs X) (λ x → Sp.rFt X F x) (Sp.rFs X F) (λ x → Sp.rφt X F φ x) (Sp.rφs X F φ)
cellsStep X F φ =
  Big.ET.B1top X F φ j (Big.gX X F φ) (Big.C.g⊤ X F φ) (Big.C.gs X F φ)
               (fst (ρB X F φ)) (snd (ρB X F φ))
               (λ x → fst (ρ (Sp.rXs X) (Sp.rFs X F) (Sp.rφs X F φ) (Sp.rFt X F x) (Sp.rφt X F φ x)))
               (r2 X F φ)

------------------------------------------------------------------------
-- B1.

peelA : C' ≃ Σ C (λ L → Σ Set (λ X → X → ConeA L))
peelA = Σ-fib (λ X → Σ-fib (λ F → Σ-fib (λ φ → cellsStep X F φ))) ● SO.splitE
