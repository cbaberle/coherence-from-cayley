{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- In every degree N = k + 2, SST≤ N is equivalent to explicit data: types of
-- simplices, face maps, functoriality witnesses, and cells read at
-- simplices.
--
-- This is the form of the Cayley side that the rest of the comparison uses.
-- SST≤ N is defined by the recursion, as ∞-functor data into a family graph
-- with its canonical structure.  By the first metatheorem, such data along a
-- map F are the relational reading of the tower of cells along F, and the
-- canonical structure is the strict one, so the data become explicit at
-- every level.
--
--   SST≃Dataᴾ γ : SST≤ ≃ Dataᴾ γ
--
-- for any point γ of the signature context Γₖ k over Δ≤ and its
-- composition (γδ is one), where
--
--   Dataᴾ γ = Σ X. Σ (F : GMap Δ≤ C≤[ X ]).
--               Σ (φ : isFunctor F Δ≤-comp famcomp).
--                 Cellsᴾ[F , φ] k γ (strictΓ ⊤ P) (strictω ⊤ P tt)
--
-- with P a _ = X a: the types of simplices, the face maps, the functoriality
-- witnesses, and the cells along F (Syntax.RelationalModel) from γ to the
-- strict cells of the explicit oracle on Fam P, read at the simplices as
-- worlds, over the fat cones of their flags, through the Ω lifts of the
-- strict cells (CayleySide.PointwiseCells).  The steps (chainᴾ):
--
--   cut       Recursion.Cutoffs.Cor.Fun∞-words ⌈ k ⌉ with
--             CayleySide.TruncatedTypes.noLong N: no composable word in Δ≤ N
--             is longer than N;
--   toRel     restriction along e (CayleySide.RestrictionLemmas.restrictE),
--             the inverse of the explicit base Θ, and the strict coordinates
--             of the target (canonS ⊤ P), from the metatheorem's interface
--             at level k (Induction.Assembly.allP … Correctness.Main.step);
--   moveSrc   the source point prj (e sδ) is (Δ≤-comp, γ) for any γ: its
--             composition is Δ≤-comp (e-m, the coherence of δ≤, and δ≤'s
--             level-0 composition), and Ctx k Δ≤ m is a proposition
--             (CayleySide.SetValuedCoordinates.Ctx-isProp: Δ≤ is
--             set-valued);
--   CPE       the relational cells read at points
--             (CayleySide.PointwiseCells).
--
-- Everything is stated over any set-valued source graph with its unique
-- ∞-structure and no long words (module Over), and instantiated at Δ≤ N
-- (opened publicly).
------------------------------------------------------------------------

open import Cayley.Correctness.Translation.Words using (ℕᵉ ; zero ; suc)

module Cayley.Comparison.CayleySide.Main (k : ℕᵉ) where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences using (Σ-fib ; trE)
open import Cayley.Correctness.Translation.Levels using (⌈_⌉)
open import Cayley.Instances.SemiSimplicialTypes using (_<_ ; z<s ; s<s)
open import Cayley.Comparison.CayleySide.TruncatedData using (Ob)
import Cayley.Comparison.CayleySide.TruncatedTypes
import Cayley.Recursion.Structures as Rec
import Cayley.Correctness.Evaluation.ExplicitTower as SPT
import Cayley.Correctness.Induction.Interface as Interface
import Cayley.Correctness.NormalForms.Main as NC
open import Cayley.Correctness.Induction.Assembly NC.nfi using (allP ; base)
import Cayley.Correctness.Main as SM
open import Cayley.Recursion.Cutoffs using (module Cor)
open import Cayley.Comparison.CayleySide.RestrictionLemmas using (restrictE ; mulSC)
open import Cayley.Comparison.CayleySide.SetValuedCoordinates using (Ctx-isProp)
open import Cayley.Comparison.CayleySide.LetterContraction using (module Letters)
open import Cayley.Comparison.CayleySide.PointwiseCells using (module PtWords)

------------------------------------------------------------------------
-- The degree, and the interface at level k.

N : ℕ
N = suc (suc ⌈ k ⌉)

X₀ : Set
X₀ = Ob N

open Cayley.Comparison.CayleySide.TruncatedTypes N using (Δ≤ ; Δ≤-comp ; Δ≤-isSet ; δ≤ ; C≤[_] ; noLong)
module R = Rec X₀
module T = SPT X₀
module SP = Interface X₀ NC.nfi
open import Cayley.LowLevels.Level1 X₀ using (isFunctor)
open Cor X₀ using (Fun∞-words ; NoLong)
open import Cayley.Instances.SetValuedGraphs X₀ using (isSetG)

-- The metatheorem's interface at level k, at the objects of Δ≤ N.
open SP.P (allP base SM.step k X₀)

<-suc : (n : ℕ) → n < suc n
<-suc zero    = z<s
<-suc (suc n) = s<s (<-suc n)

------------------------------------------------------------------------
-- Over any set-valued source graph G, with its unique ∞-structure δ
-- over its composition c and no composable words longer than N (Δ≤ N,
-- or the graph of thinnings TH of LowDegrees.ThinningGraph).

module Over (G : R.Graph) (c : R.Comp G) (hG : isSetG G) (δ : Σ (R.SC G) (λ δ' → lower (fst δ' 0) ≡ c))
            (nl : NoLong N G) where

  -- The truncated semi-simplicial types over G
  -- (CayleySide.TruncatedTypes.SST≤ at Δ≤ N, LowDegrees.ThinningGraph.SST≤TH
  -- at TH, on the nose).
  SSTG : Set₁
  SSTG = Σ (Ob N → Set) (λ X → Σ (R.GMap G C≤[ X ]) (λ F → R.Fun∞ F (fst δ) (R.canSC (λ a _ → X a))))

  ----------------------------------------------------------------------
  -- The source point.

  -- The level-k structure of δ.
  sδ : R.S ⌈ k ⌉ G
  sδ = fst (fst δ) ⌈ k ⌉

  -- Its composition is c.
  mδ : T.mOf k (fst e sδ) ≡ c
  mδ = e-m sδ ∙ mulSC X₀ (fst δ) ⌈ k ⌉ ∙ snd δ

  -- Its coordinates, over c.
  γδ : T.Ctx k G c
  γδ = tr (T.Ctx k G) mδ (T.γOf k (fst e sδ))

  -- Any point over c will do.
  moveSrc : (γ : T.Ctx k G c) → T.prj k (fst e sδ) ≡ (c , γ)
  moveSrc γ = Σ-path mδ (Ctx-isProp G c hG k _ γ)

  ----------------------------------------------------------------------
  -- At a type of simplices X and face maps F.

  module AtX (X : Ob N → Set) where

    P : Ob N → ⊤ → Set
    P a _ = X a

    canP : R.S ⌈ k ⌉ (R.Fam P)
    canP = R.can (R.Stage∞ ⌈ k ⌉) ⊤ P

    module AtF (γ : T.Ctx k G c) (F : R.GMap G C≤[ X ]) where

      open Letters G C≤[ X ] c (R.famcomp P) F
      open PtWords G c P F using (Cellsᴾ ; CPE)

      -- The bounded-words cutoff.
      cut : R.Fun∞ F (fst δ) (R.canSC P) ≃ R.Hom (R.S ⌈ k ⌉) F sδ canP
      cut = Fun∞-words ⌈ k ⌉ F (fst δ) (R.canSC P) nl

      -- To the relational data, with the strict target.
      toRel : R.Hom (R.S ⌈ k ⌉) F sδ canP ≃ T.RelPair k F (T.prj k (fst e sδ)) (R.famcomp P , strictΓ ⊤ P)
      toRel = restrictE X₀ {S = R.S ⌈ k ⌉} {S' = T.E k} (λ {G'} → e {G'}) {F = F} {s = sδ} {t = canP}
            ● ≃-sym (Θ F (fst e sδ) (fst e canP))
            ● trE (T.RelPair k F (T.prj k (fst e sδ))) (canonS ⊤ P)

      -- Pointwise, over the Ω lifts of the strict target at the
      -- simplices as worlds.
      chainᴾ : R.Fun∞ F (fst δ) (R.canSC P)
             ≃ Σ (isFunctor F c (R.famcomp P)) (λ φ → Cellsᴾ φ k γ (strictΓ ⊤ P) (strictω ⊤ P tt))
      chainᴾ = cut ● toRel
             ● trE (λ x → T.RelPair k F x (R.famcomp P , strictΓ ⊤ P)) (moveSrc γ)
             ● Σ-fib (λ φ → ≃-sym (CPE φ k))

  ----------------------------------------------------------------------
  -- The Cayley side in degree N.

  -- Pointwise: the relational cells read at the simplices, over fat
  -- cones.
  Dataᴾ : T.Ctx k G c → Set₁
  Dataᴾ γ =
    Σ (Ob N → Set) (λ X →
      Σ (R.GMap G C≤[ X ]) (λ F →
        Σ (isFunctor F c (R.famcomp (AtX.P X))) (λ φ →
          PtWords.Cellsᴾ G c (AtX.P X) F φ k γ (strictΓ ⊤ (AtX.P X)) (strictω ⊤ (AtX.P X) tt))))

  SST≃Dataᴾ : (γ : T.Ctx k G c) → SSTG ≃ Dataᴾ γ
  SST≃Dataᴾ γ = Σ-fib (λ X → Σ-fib (λ F → AtX.AtF.chainᴾ X γ F))

------------------------------------------------------------------------
-- At Δ≤ N: SST≤ is SSTG on the nose.

open Over Δ≤ Δ≤-comp Δ≤-isSet δ≤ (noLong N (<-suc N)) public
