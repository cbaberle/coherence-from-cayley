{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- The proof that nothing maps into the top object, as the towers for (R1)
-- use it, given as a function of the top simplex.
--
--   nIH      the proof, read off the (R1) of the top simplices' cones
--            (Lvl.At.ρu) by unification at a bound simplex x.  In
--            RestParts.Main it is bound in a where block, so it cannot be
--            named; at x := fst (w θ) the unification would not succeed.
------------------------------------------------------------------------

module Cayley.Comparison.Cube.TowerState.Step17 where

open import Cayley.Foundations.Prelude
import Cayley.Correctness.Translation.Words as W
import Cayley.Comparison.DependentSide.Tower as DepN
open DepN using (suc)
open import Cayley.Instances.SemiSimplicialTypes using (fzero)
open import Cayley.Comparison.CayleySide.TruncatedData using (Ob)
open import Cayley.Comparison.Assembly.Interface using (_≤ᵉ_)
import Cayley.Comparison.Assembly.PeelingHypotheses as H
open import Cayley.Comparison.Assembly.ConeStepBase using (num ; ltA ; module Lvl)
open import Cayley.Comparison.Assembly.TowerHypotheses using (hr2)
import Cayley.Comparison.Assembly.ConePeeling as ConePeeling
import Cayley.Comparison.Assembly.ConeGraphs as ConeGraphs
import Cayley.Comparison.Naturality.TopParts.Main as HP
import Cayley.Comparison.Naturality.TopParts.Tower as R2T
import Cayley.Comparison.Naturality.SecondPeel.Main as WA
import Cayley.Comparison.Cube.Agreement.Main as Ag

-- The type of the proof, at the Cayley side's level j.
NIt : (j : W.ℕᵉ) → Set
NIt j = (a : Ob (suc (H.M j))) → ConeGraphs.Gr (H.M j) (suc (H.M j)) a fzero → ⊥

-- Its value, read off by unification.
pickν : (j : W.ℕᵉ) (K : DepN.ℕᵉ) (eK : DepN.⌈ K ⌉ ≡ suc (H.M j)) (n : DepN.ℕᵉ) (h : suc K ≤ᵉ n)
        (L' : Lvl.C' j (WA.AtJ.hp j (hr2 (HP.hP j)) K eK) (WA.AtJ.ρN j (hr2 (HP.hP j)) K eK) (WA.AtJ.ρ₊ j (hr2 (HP.hP j)) K eK) (WA.AtJ.ρN₊ j (hr2 (HP.hP j)) K eK) K eK) (ν : fst L' fzero → NIt j)
      → (λ (x : fst L' fzero) → fst (Lvl.At.ρu j (WA.AtJ.hp j (hr2 (HP.hP j)) K eK) (WA.AtJ.ρN j (hr2 (HP.hP j)) K eK) (WA.AtJ.ρ₊ j (hr2 (HP.hP j)) K eK) (WA.AtJ.ρN₊ j (hr2 (HP.hP j)) K eK) K eK n h L' x)) ≡ (λ x → (R2T.AtX.r1⊤ j (fst L') (fst (snd L')) (fst (snd (snd L'))) ν) x j ((ConePeeling.AtData.Tp.B⊤.pr j (num (suc (H.M (W.suc j))) h) (ltA (W.suc j) h) (fst L') (fst (snd L')) (fst (snd (snd L'))) (Ag.Sp.AtD.hM j (num (suc (H.M (W.suc j))) h) (ltA (W.suc j) h) (fst L') (fst (snd L')) (fst (snd (snd L'))))) j (ConePeeling.AtData.Tp.g⊤ j (num (suc (H.M (W.suc j))) h) (ltA (W.suc j) h) (fst L') (fst (snd L')) (fst (snd (snd L'))) (Ag.Sp.AtD.hM j (num (suc (H.M (W.suc j))) h) (ltA (W.suc j) h) (fst L') (fst (snd L')) (fst (snd (snd L')))))) (ConePeeling.AtData.Sm.gs j (num (suc (H.M (W.suc j))) h) (ltA (W.suc j) h) (fst L') (fst (snd L')) (fst (snd (snd L'))) (Ag.Sp.AtD.hM j (num (suc (H.M (W.suc j))) h) (ltA (W.suc j) h) (fst L') (fst (snd L')) (fst (snd (snd L'))))))
      → fst L' fzero → NIt j
pickν j K eK n h L' ν e = ν

nIH : (j : W.ℕᵉ) (K : DepN.ℕᵉ) (eK : DepN.⌈ K ⌉ ≡ suc (H.M j)) (n : DepN.ℕᵉ) (h : suc K ≤ᵉ n)
      (L' : Lvl.C' j (WA.AtJ.hp j (hr2 (HP.hP j)) K eK) (WA.AtJ.ρN j (hr2 (HP.hP j)) K eK) (WA.AtJ.ρ₊ j (hr2 (HP.hP j)) K eK) (WA.AtJ.ρN₊ j (hr2 (HP.hP j)) K eK) K eK) → fst L' fzero → NIt j
nIH j K eK n h L' = pickν j K eK n h L' _ refl
