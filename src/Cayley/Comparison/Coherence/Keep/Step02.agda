{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- The label of a cone at a face, as the splitting of the Cayley side reads
-- it, is the top data of the cone at the arrow for that face.
--
-- At Assembly.ConeStep.LvlS.AtS (any Assembly.ConeSplit hypotheses sh, any
-- datum L'):
--
--   trΠΣ-fst   transport in a family of Π's of Σ's with a constant first
--              factor keeps the first components (by J);
--   splitLab   the label at θ of a cone cw in the split (StepS.split,
--              LvlS.AtS.split = s1 ● s2 ● Σ-fib s3) is cw's top data at the
--              letter thΔ θ: s1 is Assembly.ConeSplit's split, whose labels
--              are labE's, i.e. Assembly.Labels's eR pointwise (refl after
--              unfolding); s2 moves the small cone along coneE, a transport
--              with a constant first factor (trΠΣ-fst); s3 is precomposition
--              with thΔ (refl);
--   thΔ-β      thΔ θ is the face inclusion ΔE of the degree-transported
--              thinning (thE, then Assembly.Labels.ThΔ = withProof ● ΔE),
--              the form in which Keep.Step03 needs the letters.
--
-- The pieces are opaque in Assembly.ConeStep and Assembly.Labels; the two
-- lemmas unfold them, so their consumers need not.
------------------------------------------------------------------------

module Cayley.Comparison.Coherence.Keep.Step02 where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences using (ε')
open import Cayley.Correctness.Translation.Words using (ℕᵉ ; suc)
import Cayley.Comparison.DependentSide.Tower as DepN
open DepN using (suc)
open import Cayley.Instances.SemiSimplicialTypes using (fzero)
open import Cayley.Comparison.DependentSide.Thinnings using (Th ; ΔE)
open import Cayley.Comparison.Assembly.Interface using (_≤ᵉ_)
import Cayley.Comparison.Assembly.PeelingHypotheses as H
open import Cayley.Comparison.Assembly.TowerHypotheses using (HypP)
open import Cayley.Comparison.Assembly.ConeStepBase using (R1N ; nP ; ThE ; ltA ; module Lvl)
open import Cayley.Comparison.Assembly.ConeStep using (module LvlS)
import Cayley.Comparison.Assembly.Labels as Labels

------------------------------------------------------------------------
-- Generic.

trΠΣ-fst : {A I X : Set} (B : A → I → X → Set) {a a' : A} (p : a ≡ a') (g : (i : I) → Σ X (B a i)) (i : I)
         → fst (tr (λ a → (i : I) → Σ X (B a i)) p g i) ≡ fst (g i)
trΠΣ-fst B refl g i = refl

------------------------------------------------------------------------
-- At the split.

module AtS (j : ℕᵉ) (hp : HypP j) (ρN : R1N j) (ρ₊ : H.R1cone (suc j)) (ρN₊ : R1N (suc j))
           (K : DepN.ℕᵉ) (eK : DepN.⌈ K ⌉ ≡ suc (H.M j))
           (sh : Lvl.SplitHyp j hp ρN ρ₊ ρN₊ K eK) (n : DepN.ℕᵉ) (h : suc K ≤ᵉ n)
           (L' : LvlS.C' j hp ρN ρ₊ ρN₊ K eK) where

  opaque
    unfolding LvlS.AtS.split LvlS.AtS.s1 LvlS.AtS.s2 LvlS.AtS.s3 Labels.labE

    splitLab : (cw : LvlS.CS' j hp ρN ρ₊ ρN₊ K eK L' n h) (θ : Th DepN.⌈ suc K ⌉ DepN.⌈ suc n ⌉)
             → fst (snd (fst (LvlS.AtS.split j hp ρN ρ₊ ρN₊ K eK sh n h L') cw) θ)
             ≡ fst cw fzero (fst (LvlS.AtS.thΔ j hp ρN ρ₊ ρN₊ K eK sh n h L') θ)
    splitLab cw θ =
      trΠΣ-fst (λ c δ x → LvlS.AtS.DΔ j hp ρN ρ₊ ρN₊ K eK sh n h L' δ c x)
               (sym (ε' (LvlS.AtS.coneE j hp ρN ρ₊ ρN₊ K eK sh n h L') (fst (fst (LvlS.AtS.s1 j hp ρN ρ₊ ρN₊ K eK sh n h L') cw))))
               (snd (fst (LvlS.AtS.s1 j hp ρN ρ₊ ρN₊ K eK sh n h L') cw))
               (fst (LvlS.AtS.thΔ j hp ρN ρ₊ ρN₊ K eK sh n h L') θ)

  -- The faces as letters: thE, then Assembly.Labels.ThΔ = withProof ● ΔE.
  opaque
    unfolding LvlS.AtS.thΔ Lvl.Asm.AtA.thE

    thΔ-β : (θ : Th DepN.⌈ suc K ⌉ DepN.⌈ suc n ⌉)
          → fst (LvlS.AtS.thΔ j hp ρN ρ₊ ρN₊ K eK sh n h L') θ
          ≡ fst ΔE (fst (ThE (ap suc eK) (ap suc (nP (H.M j) eK h))) θ , ltA (suc j) h)
    thΔ-β θ = refl
