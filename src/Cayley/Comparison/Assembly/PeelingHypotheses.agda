{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- The hypotheses (R1) and (R2) that splitting off the top simplices
-- consumes, as types, at the Cayley side's own models.
--
-- They are stated in a module of their own so that Assembly.PeelingStep can
-- take them as parameters.  At level j the lower data have degree M =
-- CayleySide.Main.N j, and the big data degree M + 1.  The base points are:
--
--   gX   the big model's, at level suc j: CayleySide.Main (suc j)'s γδ, the
--        strict target of Fam X and its Ω lift (the base of CayleySide.Main
--        (suc j).Dataᴾ);
--   g⊤   the ⊤-model's, at level suc j (Assembly.Cones's, at n = M + 1);
--   gs   the small model's, at level j (Assembly.Cones's: CayleySide.Main
--        j's γδ and the strict target of the lower Fam X).
--
-- The hypotheses are Assembly.PeelingInstance's R1B and R1⊤ and
-- Assembly.Peeling's R2 at level j, and their last levels in the shape of
-- Assembly.Peeling.Etop:
--
--   R1cone   (R1⊤) for the cone at every lower data and every top data:
--            Assembly.Cones's R1c at n = M + 1, with the index proof
--            Assembly.PeelingInstance.Models.<-suc M M (so the cone is the
--            one of the first peel, on the nose).  Its first component at
--            the top data of a simplex x is Assembly.PeelingInstance's R1⊤ x
--            j;
--   R1big    (R1B) for the big model: Assembly.PeelingInstance's R1B j, and
--            a contractible rest part at the last level (as R1c has);
--   R2big    (R2) at every level below the last, and at the last level: the
--            top part of the big model is the product over x of the
--            ⊤-models' top parts (Assembly.PeelingLastLevel.EvalTop.R2top).
------------------------------------------------------------------------

open import Cayley.Correctness.Translation.Words using (ℕᵉ ; suc)

module Cayley.Comparison.Assembly.PeelingHypotheses (j : ℕᵉ) where

open import Cayley.Foundations.Prelude
open import Cayley.Instances.SemiSimplicialTypes using (fzero)
import Cayley.Correctness.Induction.Interface as Interface
import Cayley.Correctness.NormalForms.Main as NC
open import Cayley.Correctness.Induction.Assembly NC.nfi using (allP ; base)
import Cayley.Correctness.Main as SM
import Cayley.Comparison.CayleySide.Main as CayleySide
import Cayley.Comparison.Assembly.Cones as Cones
open import Cayley.Comparison.Assembly.PeelingInstance using (module Models)
open import Cayley.Comparison.Assembly.PeelingLastLevel using (module EvalTop)
import Cayley.Comparison.Assembly.LevelZeroSplit as LevelZeroSplit

-- The lower degree.
M : ℕ
M = CayleySide.N j

module Mo = Models M
module CN = Cones j
module AB = CayleySide (suc j)
module Sp = LevelZeroSplit M

-- The strict target at the big degree, spelled as CayleySide.Main (suc j)
-- spells it.
module SPX = Interface (CayleySide.X₀ (suc j)) NC.nfi
module IX  = SPX.P (allP base SM.step (suc j) (CayleySide.X₀ (suc j)))

------------------------------------------------------------------------
-- (R1) for the cone, at every lower data and every top data.

R1cone : Set₁
R1cone = (Xs : Sp.ObS → Set) (Fs : Sp.SmallF Xs) (φs : Sp.Smallφ Xs Fs) (t : Sp.Ftop Xs) (p : Sp.φtop Xs Fs t)
       → CN.AtL.AtTop.R1c (suc M) (Mo.<-suc M) Xs Fs φs t p

------------------------------------------------------------------------
-- At big data X, F, φ.

module Big (X : Sp.ObB → Set) (F : Sp.BigF X) (φ : Sp.Bigφ X F) where

  open Mo.AtX X F φ

  -- The cone's models, at the restriction.
  module C = CN.AtL (suc M) (Mo.<-suc M) (Sp.rXs X) (Sp.rFs X F) (Sp.rφs X F φ)

  -- The big model's base point.
  gX : BB.G (suc j)
  gX = AB.γδ , IX.strictΓ ⊤ (AB.AtX.P X) , IX.strictω ⊤ (AB.AtX.P X) tt

  -- Assembly.Peeling.Eval at Assembly.PeelingInstance's arguments, one level up.
  module ET = EvalTop (X fzero)
                      BS.G BS.pr TS.Pc TS.Ac TS.stc TS.zc
                      BB.G BB.pr TB.Pc TB.Ac TB.stc TB.zc TB.Top TB.Rest TB.spl
                      B⊤.G B⊤.pr (λ x → T⊤.Pc x) (λ x → T⊤.Ac x) (λ x → T⊤.stc x) (λ x → T⊤.zc x)
                      (λ x → T⊤.Top x) (λ x → T⊤.Rest x) (λ x → T⊤.spl x)

  R1big : Set
  R1big = Σ (R1B j (BB.pr j gX) C.gs) (λ h → (π : TB.Pc j (BB.pr j gX)) → isContr (TB.Rest j gX π))

  -- The cone's (R1) at the top data of a simplex x is
  -- Assembly.PeelingInstance's R1⊤ x j, on the nose.
  R1⊤-at : R1cone → (x : X fzero) → R1⊤ x j (B⊤.pr j C.g⊤) C.gs
  R1⊤-at ρ x = fst (ρ (Sp.rXs X) (Sp.rFs X F) (Sp.rφs X F φ) (Sp.rFt X F x) (Sp.rφt X F φ x))

  R2big : R1big → R1cone → Set
  R2big rB ρ = ET.R2top j gX C.g⊤ C.gs (fst rB) (R1⊤-at ρ)

R1big : Set₁
R1big = (X : Sp.ObB → Set) (F : Sp.BigF X) (φ : Sp.Bigφ X F) → Big.R1big X F φ

R2big : R1cone → R1big → Set₁
R2big ρ ρB = (X : Sp.ObB → Set) (F : Sp.BigF X) (φ : Sp.Bigφ X F) → Big.R2big X F φ (ρB X F φ) ρ
