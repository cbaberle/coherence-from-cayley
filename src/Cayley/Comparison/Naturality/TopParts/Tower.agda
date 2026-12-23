{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- (R2) at every level and at the last one, by recursion on the level,
-- together with the invariant that carries the recursion.
--
-- At big data X, F, φ, at any base points, with the (R1) towers of
-- TopParts.Invariant (RX, and R⊤ at every top simplex):
--
--   r2 i      Assembly.PeelingHypotheses's (R2) below level i, in its own
--             statement (Eval.R2 of Assembly.PeelingHypotheses.Big.ET): at
--             level i the top part is TopParts.Invariant.AtLvl.R2L at the
--             points inv E (λ' , τ) and inv E⊤ (λ' , EvE τ x), with the
--             invariant invX i there;
--   invX i    the invariant at every level, carried by
--             TopParts.Invariant.Step.step; its hypothesis (the ⊤ points'
--             top components are R2L of the big point's) holds by refl,
--             since EvE (suc i) reads the top part through r2 (suc i);
--   r2top j   Assembly.PeelingHypotheses's R2top: (R2) below level j and the
--             last level's top part, at a big base point one level up (AtLvl
--             at the small point itself).
--
-- The level is a variable throughout.
------------------------------------------------------------------------

open import Cayley.Correctness.Translation.Words using (ℕᵉ ; zero ; suc)

module Cayley.Comparison.Naturality.TopParts.Tower (j₀ : ℕᵉ) where

open import Cayley.Foundations.Prelude
open import Cayley.Instances.SemiSimplicialTypes using (fzero)
open import Cayley.Comparison.CayleySide.TruncatedData using (Ob)
import Cayley.Comparison.Assembly.PeelingHypotheses as PHyp
import Cayley.Comparison.Assembly.LevelZeroSplit as LevelZeroSplit
import Cayley.Comparison.Assembly.ConeGraphs as ConeGraphs
import Cayley.Comparison.Assembly.Cones as Cones
open import Cayley.Comparison.Assembly.PeelingInstance using (module Models)
import Cayley.Comparison.Naturality.TopParts.Invariant as WI

M : ℕ
M = PHyp.M j₀

module Sp = LevelZeroSplit M
module Mo = Models M
module Gn = ConeGraphs M (suc M)
module CN = Cones j₀

module AtX (X : Sp.ObB → Set) (F : Sp.BigF X) (φ : Sp.Bigφ X F)
           (nI : X fzero → (a : Ob (suc M)) → Gn.Gr a fzero → ⊥) where

  module A = CN.AtL (suc M) (Mo.<-suc M) (Sp.rXs X) (Sp.rFs X F) (Sp.rφs X F φ)

  -- TopParts.Invariant's towers, referenced with their parameters.
  GX GS : ℕᵉ → Set
  GX = WI.AtX.RX.T.Bb.G j₀ X F φ nI
  GS = WI.AtX.RX.T.Bs.G j₀ X F φ nI

  prX : (i : ℕᵉ) → GX (suc i) → GX i
  prX = WI.AtX.RX.T.Bb.pr j₀ X F φ nI

  prs : (i : ℕᵉ) → GS (suc i) → GS i
  prs = WI.AtX.RX.T.Bs.pr j₀ X F φ nI

  r1X : (i : ℕᵉ) (gX : GX i) (gs : GS i) → _
  r1X = WI.AtX.RX.T.r1 j₀ X F φ nI

  r1⊤ : (x : X fzero) (i : ℕᵉ) (g⊤ : A.B⊤.G i) (gs : GS i) → _
  r1⊤ x = WI.AtX.AtX₂.R⊤.T.r1 j₀ X F φ nI x

  ----------------------------------------------------------------------
  -- (R2) and the invariant, at every level.

  mutual
    r2 : (i : ℕᵉ) (gX : GX i) (g⊤ : A.B⊤.G i) (gs : GS i)
       → PHyp.Big.ET.R2 j₀ X F φ i gX g⊤ gs (r1X i gX gs) (λ x → r1⊤ x i g⊤ gs)
    r2 zero    gX g⊤ gs = tt
    r2 (suc i) gX g⊤ gs =
        r2 i (prX i gX) (A.B⊤.pr i g⊤) (prs i gs)
      , λ λ' τ → WI.AtX.AtLvl.R2L j₀ X F φ nI i gX g⊤ (prs i gs) λ' τ
                   (λ x → fst (PHyp.Big.ET.EvE j₀ X F φ i (prX i gX) (A.B⊤.pr i g⊤) (prs i gs)
                                                (r1X i (prX i gX) (prs i gs)) (λ x' → r1⊤ x' i (A.B⊤.pr i g⊤) (prs i gs))
                                                (r2 i (prX i gX) (A.B⊤.pr i g⊤) (prs i gs)) λ') τ x)
                   (invX i (prX i gX) (A.B⊤.pr i g⊤) (prs i gs) λ' τ)

    invX : (i : ℕᵉ) (gX : GX i) (g⊤ : A.B⊤.G i) (gs : GS i) (λ' : WI.AtX.RX.T.Ts.Pc j₀ X F φ nI i gs)
           (τ : WI.AtX.RX.CP.Tops j₀ X F φ nI i gX gs (r1X i gX gs) λ')
         → WI.AtX.InvAll j₀ X F φ nI i gX g⊤ gs λ' τ
             (λ x → fst (PHyp.Big.ET.EvE j₀ X F φ i gX g⊤ gs (r1X i gX gs) (λ x' → r1⊤ x' i g⊤ gs) (r2 i gX g⊤ gs) λ') τ x)
    invX zero    gX g⊤ gs λ' τ = WI.AtX.inA j₀ X F φ nI (λ x → tt , tt)
    invX (suc i) gX g⊤ gs λ'' τ'' =
      WI.AtX.Step.step j₀ X F φ nI i gX g⊤ gs λ'' τ''
        (λ x → fst (PHyp.Big.ET.EvE j₀ X F φ (suc i) gX g⊤ gs (r1X (suc i) gX gs) (λ x' → r1⊤ x' (suc i) g⊤ gs)
                                     (r2 (suc i) gX g⊤ gs) λ'') τ'' x)
        (invX i (prX i gX) (A.B⊤.pr i g⊤) (prs i gs) (fst λ'') (fst τ''))
        (λ x → refl)

  ----------------------------------------------------------------------
  -- (R2) below level j and at the last level j.

  r2top : (j : ℕᵉ) (gX : GX (suc j)) (g⊤ : A.B⊤.G (suc j)) (gs : GS j)
        → PHyp.Big.ET.R2top j₀ X F φ j gX g⊤ gs (r1X j (prX j gX) gs) (λ x → r1⊤ x j (A.B⊤.pr j g⊤) gs)
  r2top j gX g⊤ gs =
      r2 j (prX j gX) (A.B⊤.pr j g⊤) gs
    , λ λ' τ → WI.AtX.AtLvl.R2L j₀ X F φ nI j gX g⊤ gs λ' τ
                 (λ x → fst (PHyp.Big.ET.EvE j₀ X F φ j (prX j gX) (A.B⊤.pr j g⊤) gs
                                              (r1X j (prX j gX) gs) (λ x' → r1⊤ x' j (A.B⊤.pr j g⊤) gs)
                                              (r2 j (prX j gX) (A.B⊤.pr j g⊤) gs) λ') τ x)
                 (invX j (prX j gX) (A.B⊤.pr j g⊤) gs λ' τ)
