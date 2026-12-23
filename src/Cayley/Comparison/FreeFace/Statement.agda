{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- The statement of (H1) at the model of a face, for any labels: the cells
-- one level up are products of lifts over the cells that start at the face.
--
-- It mentions no peel, so it can be proved once for all levels above 0
-- (FreeFace.Generic and FreeFace.Word).
--
-- At a face θ and values t, p, u, pu, q
-- (Assembly.FaceModels.AtTheta.AtValues), the ⊤⊤-model's cells split by root
-- at the top fzero (Tele) and the top-rooted part by second object at θ =
-- fsuc fzero (Assembly.SecondObject).  At a level ℓ, a base point g at level
-- ℓ + 2, a lower point π, and a level-ℓ top part X (the words rooted at the
-- top), the level-(ℓ + 1) cells at the words top → θ → … over the level-ℓ
-- cell inv spl (X , Y) are, for every rest part Y, a product of
-- Support.FreeFaceProperty's Lift at points δ ι that do not read Y, at the
-- value the sec-rooted part of Y (secOfV) has under one equivalence eS,
-- fixed before Y:
--
--   SecRV, secOfV   the level-ℓ cells rooted at θ, as FreeFace.RootSplit's
--                   SecR, secOf (the same definitions, over the values
--                   only);
--   GENT ℓ          Σ I δ eS. ∀ Y. Top2 (ℓ+1) g (π , inv spl (X , Y))
--                     ≃ Π ι. LiftA (δ ι) (eS (secOfV Y) ι).
--
-- The reason it holds is that the leaves read the level-ℓ cell only through
-- Next.κ, which reads it only at the words rooted at the top
-- (Support.CanonicalSubstitution.KF.Fact.κfact, at levels ℓ ≥ 1), and
-- through Next.u, the cell at the shorter word, rooted at θ.  GENT (suc n)
-- is a hypothesis of FreeFace.LevelStep, and FreeFace.Cells assembles (H1)
-- at the cells from it.  Level 0 has a statement of its own
-- (FreeFace.LevelZero).
------------------------------------------------------------------------

module Cayley.Comparison.FreeFace.Statement where

open import Cayley.Foundations.Prelude
open import Cayley.Instances.SemiSimplicialTypes using (fzero ; fsuc ; Δ₊)
open import Cayley.Comparison.CayleySide.TruncatedData using (Ob)
import Cayley.Comparison.CayleySide.TruncatedTypes as SL
import Cayley.Recursion.Step as RCo
open import Cayley.Correctness.Syntax.Base using (module Syntax)
open Syntax using (Πo ; Π ; hom ; oz ; oso)
open import Cayley.Correctness.Translation.Words using (ℕᵉ ; zero ; suc ; fstW)
open import Cayley.Correctness.Translation.Tower using (Lvl ; module Lvl ; tower)
import Cayley.Correctness.NormalForms.Main as NC
import Cayley.Comparison.Assembly.FaceGraphs as FaceGraphs
import Cayley.Comparison.Assembly.FaceModels as FaceModels
open import Cayley.Comparison.Assembly.PeelingInstance using (finDec)
open import Cayley.Comparison.Assembly.SecondObject using (module Sec)
open import Cayley.Comparison.Assembly.SupportForms using (module LiftF)

module G (k : ℕᵉ) where

  module TTk = FaceModels k
  open TTk using (M)

  module AtV (n : ℕ) (θ : Δ₊ (suc M) n) (X : Ob M → Set)
             (F : (a b : Ob M) → SL.Δ≤ M a b → RCo.Fam (Ob M) (λ a _ → X a) a b)
             (φ : (a b c : Ob M) (g : SL.Δ≤ M b c) (f : SL.Δ≤ M a b)
                → F a c (SL.Δ≤-comp M a b c g f) ≡ RCo.famcomp (Ob M) (λ a _ → X a) a b c (F b c g) (F a b f))
             (t : TTk.AtTheta.Lab n θ X F φ) (p : TTk.AtTheta.LabP n θ X F φ t)
             (u : TTk.AtTheta.LabT n θ X F φ) (pu : TTk.AtTheta.LabTP n θ X F φ u)
             (q : TTk.AtTheta.Qθ n θ X F φ t u) where

    module V = TTk.AtTheta.AtValues n θ X F φ t p u pu q
    module S2 = Sec (Ob (suc (suc M))) (FaceGraphs.Grθ M n θ) (FaceGraphs.Grθ-comp M n θ)
                    (TTk.AtTheta.QTT n θ X F φ) V.FTT V.φTT finDec fzero (fsuc fzero)
    module LF = LiftF (FaceGraphs.Grθ M n θ) (FaceGraphs.Grθ-comp M n θ) (TTk.AtTheta.QTT n θ X F φ) V.FTT V.φTT

    -- The ⊤⊤-model's level-i cells at the words rooted at θ.
    SecRV : (i : ℕᵉ) (g : V.BTT.G (suc i)) → V.TTT.Pc i (V.BTT.pr i g) → Set
    SecRV zero    g π =
      V.TTT.W.SrcL zero (Πo (Π (hom oz (oso (fstW zero))) (Lvl.B (tower zero))))
        (V.TTT.Rt.RootLeaf zero (Lvl.B (tower zero)) (V.TTT.W.PtLeaf (suc zero) (NC.bodyTw zero)) (fsuc fzero))
        (V.TTT.cpe zero g π) ⊤ (λ _ → fst (snd (snd g))) (snd (fst g))
    SecRV (suc i) g π =
      V.TTT.W.SrcL (Lvl.m (tower i)) (Πo (Π (hom oz (oso (fstW (Lvl.m (tower i))))) (Lvl.B (tower (suc i)))))
        (V.TTT.Rt.RootLeaf (Lvl.m (tower i)) (Lvl.B (tower (suc i)))
                           (V.TTT.W.PtLeaf (suc (Lvl.m (tower i))) (NC.bodyTw (suc i))) (fsuc fzero))
        (V.TTT.cpe (suc i) g π) ⊤ (λ _ → fst (snd (snd g))) (snd (fst g))

    secOfV : (i : ℕᵉ) (g : V.BTT.G (suc i)) (π : V.TTT.Pc i (V.BTT.pr i g)) → V.TTT.Rest i g π → SecRV i g π
    secOfV zero    g π x = x (fsuc fzero) (λ ())
    secOfV (suc i) g π x = x (fsuc fzero) (λ ())

    -- The generic core at level ℓ.
    GENT : ℕᵉ → Set₁
    GENT ℓ =
      (g : V.BTT.G (suc (suc ℓ))) (π : V.TTT.Pc ℓ (V.BTT.pr ℓ (V.BTT.pr (suc ℓ) g)))
      (X : V.TTT.Top ℓ (V.BTT.pr (suc ℓ) g) π)
      → Σ Set (λ I → Σ (I → LF.AtLevel.Arg ℓ) (λ δ →
          Σ (SecRV ℓ (V.BTT.pr (suc ℓ) g) π ≃ ((ι : I) → LF.AtLevel.PtA ℓ (δ ι))) (λ eS →
            (Y : V.TTT.Rest ℓ (V.BTT.pr (suc ℓ) g) π)
            → S2.Top2 (suc ℓ) g (π , inv (V.TTT.spl ℓ (V.BTT.pr (suc ℓ) g) π) (X , Y))
            ≃ ((ι : I) → LF.AtLevel.LiftA ℓ (δ ι) (fst eS (secOfV ℓ (V.BTT.pr (suc ℓ) g) π Y) ι)))))

  -- The hypothesis: the core at every level ≥ 1, every face, and all values.
  GenH : SSet₁
  GenH = (n : ℕ) (θ : Δ₊ (suc M) n) (X : Ob M → Set)
         (F : (a b : Ob M) → SL.Δ≤ M a b → RCo.Fam (Ob M) (λ a _ → X a) a b)
         (φ : (a b c : Ob M) (g : SL.Δ≤ M b c) (f : SL.Δ≤ M a b)
            → F a c (SL.Δ≤-comp M a b c g f) ≡ RCo.famcomp (Ob M) (λ a _ → X a) a b c (F b c g) (F a b f))
         (t : TTk.AtTheta.Lab n θ X F φ) (p : TTk.AtTheta.LabP n θ X F φ t)
         (u : TTk.AtTheta.LabT n θ X F φ) (pu : TTk.AtTheta.LabTP n θ X F φ u)
         (q : TTk.AtTheta.Qθ n θ X F φ t u) (ℓ : ℕᵉ)
       → AtV.GENT n θ X F φ t p u pu q (suc ℓ)
