{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- The hypotheses of the first peel, level by level, and the passage between
-- the two copies of the outer natural numbers.
--
-- One copy indexes the levels of the Cayley side (Translation.Words), and
-- the other the degrees of the dependent tower (DependentSide.Tower).
--
--   toW      DependentSide.Tower's ℕᵉ to Translation.Words's (the Cayley
--            side's levels): the degree 2 + K is the Cayley side's level toW
--            K, of degree CayleySide.Main.N (toW K);
--   dim      Translation.Words's ℕᵉ to DependentSide.Tower's: the tower's
--            dimension 2 + j at the Cayley side's level j (the tower
--            recurses on j); dimEq: dim (toW K) ≡ᵉ 2 + K, and coeD, Dep≤
--            along it; dimN: ⌈ dim j ⌉ ≡ CayleySide.Main.N j (for the
--            Cayley-side StepS's eK);
--   eqN      ⌈ toW K ⌉ (Translation.Levels) ≡ᶠ ⌈ K ⌉ (DependentSide.Tower),
--            by outer recursion; reflᶠ at closed K, so coercions along it
--            compute there;
--   degE     ⌈ 2 + K ⌉ ≡ᶠ CayleySide.Main.N (toW K), the target degree
--            spelled through CayleySide.Main.N;
--   coeS     CayleySide.TruncatedTypes.SST≤ along an outer equality of
--            degrees;
--   HypP     the hypotheses that the first peel at level j consumes
--            (Assembly.PeelingHypotheses's R1cone, R1big, R2big), bundled;
--   agree1   Dep≤ 1 is LowDegrees.Degree2.Dep≤1, both round trips by refl
--            (as LowDegrees.Main.agree1, restated to avoid importing
--            Degree4.Main).
--
-- The tower itself never needs a coercion: it recurses on the Cayley side's
-- level j, so the data of one level (CayleySide.Main (suc j)'s) are the
-- lower data of the next judgmentally and with the same spelling.
-- (Recursing on DependentSide.Tower's K with the Cayley side at toW K
-- instead, the comparison of CayleySide.Main (toW (suc K))'s data with
-- CayleySide.Main (suc (toW K))'s did not finish in 10 minutes: the checker
-- unfolds Dataᴾ and γδ before reducing toW.)  The two copies meet only in
-- the final statement, in the degrees of SST≤ and Dep≤ (coeS, coeD).
------------------------------------------------------------------------

module Cayley.Comparison.Assembly.TowerHypotheses where

open import Cayley.Foundations.Prelude
import Cayley.Correctness.Translation.Words as W
open import Cayley.Correctness.Translation.Levels using () renaming (⌈_⌉ to ⌈_⌉ʷ)
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; ⌈_⌉ ; _≡ᶠ_ ; reflᶠ ; apᶠ ; symᶠ ; _≡ᵉ_ ; reflᵉ ; apᵉ ; Dep≤)
import Cayley.Comparison.CayleySide.TruncatedTypes as SL
import Cayley.Comparison.CayleySide.Main as CayleySide
import Cayley.Comparison.Assembly.PeelingHypotheses as PeelingHypotheses
open import Cayley.Comparison.LowDegrees.Degree2 using (Dep≤1)

------------------------------------------------------------------------
-- The two copies of the outer naturals.

toW : ℕᵉ → W.ℕᵉ
toW zero    = W.zero
toW (suc K) = W.suc (toW K)

private
  sucℕ : ℕ → ℕ
  sucℕ m = suc m

  suc2 : ℕ → ℕ
  suc2 m = suc (suc m)

eqN : (K : ℕᵉ) → ⌈ toW K ⌉ʷ ≡ᶠ ⌈ K ⌉
eqN zero    = reflᶠ
eqN (suc K) = apᶠ sucℕ (eqN K)

-- The degree of the tower's dimension 2 + K, as the Cayley side spells it.
degE : (K : ℕᵉ) → ⌈ suc (suc K) ⌉ ≡ᶠ CayleySide.N (toW K)
degE K = apᶠ suc2 (symᶠ (eqN K))

-- The tower's dimension at the Cayley side's level j: 2 + j, by recursion on
-- j, so that dim (suc j) is suc (dim j) and the Cayley side's level suc j
-- stays spelled suc j (the tower recurses on j; see Joint.Tower).
dim : W.ℕᵉ → ℕᵉ
dim W.zero    = suc (suc zero)
dim (W.suc j) = suc (dim j)

dimEq : (K : ℕᵉ) → dim (toW K) ≡ᵉ suc (suc K)
dimEq zero    = reflᵉ
dimEq (suc K) = apᵉ sucᵉ (dimEq K)
  where
    sucᵉ : ℕᵉ → ℕᵉ
    sucᵉ n = suc n

-- The tower's dimension against the Cayley side's degree, as an inner path
-- (the form Assembly.ConeStepBase's eK takes: ⌈ dim (suc j) ⌉ ≡ suc
-- (CayleySide.Main.N j)).
dimN : (j : W.ℕᵉ) → ⌈ dim j ⌉ ≡ CayleySide.N j
dimN W.zero    = refl
dimN (W.suc j) = ap sucℕ (dimN j)

-- The dependent tower along an outer equality of degrees.
coeD : {a b : ℕᵉ} → a ≡ᵉ b → Dep≤ a ≃ Dep≤ b
coeD reflᵉ = ≃-refl

-- Truncated semi-simplicial types along an outer equality of degrees.
coeS : {m m' : ℕ} → m ≡ᶠ m' → SL.SST≤ m ≃ SL.SST≤ m'
coeS reflᶠ = ≃-refl

------------------------------------------------------------------------
-- The hypotheses of the stage-A StepP at level j (Assembly.PeelingStepInstance).

-- A Σ, not a record: as a record, the field types were analysed
-- (positivity) through R2big's definition, and the check ran out of
-- 24 GB.
HypP : W.ℕᵉ → Set₁
HypP j = Σ (PeelingHypotheses.R1cone j) (λ ρ → Σ (PeelingHypotheses.R1big j) (λ ρB → PeelingHypotheses.R2big j ρ ρB))

hρ : {j : W.ℕᵉ} → HypP j → PeelingHypotheses.R1cone j
hρ h = fst h

hρB : {j : W.ℕᵉ} → HypP j → PeelingHypotheses.R1big j
hρB h = fst (snd h)

hr2 : {j : W.ℕᵉ} (h : HypP j) → PeelingHypotheses.R2big j (hρ h) (hρB h)
hr2 h = snd (snd h)

------------------------------------------------------------------------
-- Degree 1 (LowDegrees.Main.agree1).

agree1 : Dep≤ (suc zero) ≃ Dep≤1
agree1 = to1 , qinv→isEquiv from1 (λ _ → refl) (λ _ → refl)
  where
    to1 : Dep≤ (suc zero) → Dep≤1
    to1 ((_ , X0) , X1) = X0 tt , (λ a b → X1 (tt , (a , (b , tt))))

    from1 : Dep≤1 → Dep≤ (suc zero)
    from1 (V , E) = (_ , (λ _ → V)) , (λ { (tt , (a , (b , tt))) → E a b })
