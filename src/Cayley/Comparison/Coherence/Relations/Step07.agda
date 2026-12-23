{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- The comparison of the cones with the table cones at dimensions 2 and 3,
-- where the iteration of Step06 starts.
--
-- At dimension 2 the tables are those of the joint (Assembly.Joint), and
-- there are no parameters.  Dimension 3 follows by one step of Step06.
--
-- Dimension 2 (no parameters):
--   toAc     S₁'s cones (v, w) as Joint.Step04's tables: ΠE on the
--            labelling v (Σ-base), and on w then, at each edge θ,
--            transport along Joint.Step08's κ (Σ-fib, ΠTh-fib, trE);
--   toA-h    toAc is Joint.Step08.AtL.toA pointwise (ΠTh-ext over the
--            lookups: ix-ΠTh-fib, ΠE-ix, trE-β, ix-tab);
--   toAE     Joint.Step08.AtL.toA as an equivalence
--            (Foundations.SigmaSplitting.≃-htpy), so fst toAE is that toA on
--            the nose;
--   st₂      Relations.Step06's State at dimension 2 over
--            Assembly.Degrees01's T₂: the tables CS₂, eS₂, restr₂, compat₂ᶠ,
--            R₂ᶠ (Joint.Step04), toAE, and Joint.Step08's bridge as brA.
--
-- Over Assembly.Tower.InputsBuilt's parameters (module At):
--   base     the State at dimension 3: Ph2.next at T₂, P₂J, and the joint's
--            StepS (the tower of Assembly.Tower.Inputs at level 1 is (T₂ ,ᵉ
--            P₂J) ,ᵉ fstᵉ joint for every input), with exactly the type of
--            the parameter base of Relations.Hypotheses.
------------------------------------------------------------------------

module Cayley.Comparison.Coherence.Relations.Step07 where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences using (trE ; Σ-fib ; Σ-base)
open import Cayley.Foundations.SigmaSplitting using (≃-htpy)
open import Cayley.Comparison.DependentSide.Thinnings using (Th ; _⊙_)
open import Cayley.Comparison.DependentSide.Tower
open import Cayley.Comparison.DependentSide.ThinningProducts using (⌜_⌝ ; ΠE ; ΠE-ix)
open import Cayley.Comparison.Assembly.Interface using (_≤ᵉ_ ; ≤r ; ≤p ; CSᵀ ; ΠTh-fib ; ix-ΠTh-fib ; ΠTh-ext ; ≡ᶠ→≡ ; fstᵉ)
open import Cayley.Comparison.Assembly.Degrees01 using (T₂ ; Data₁)
import Cayley.Comparison.Assembly.Joint.Step03 as C1
import Cayley.Comparison.Assembly.Joint.Step04 as CJo
import Cayley.Comparison.Assembly.Joint.Step08 as CB
open import Cayley.Comparison.Coherence.Relations.Step06 using (State ; module Ph2)
import Cayley.Correctness.Translation.Words as W
open import Cayley.Comparison.Assembly.TowerHypotheses using (HypP ; hρ ; dim ; dimN)
open import Cayley.Comparison.Assembly.ConeStepBase using (R1N)
import Cayley.Comparison.Assembly.Tower.Inputs as Fill
import Cayley.Comparison.Assembly.Joint.Tower as Tw
open import Cayley.Comparison.Assembly.Joint.FaceModel using (H1J)
open import Cayley.Comparison.Assembly.Joint.Split using (R2J)
open import Cayley.Comparison.Assembly.Joint.LayeredRelation using (CJ)
open import Cayley.Comparison.Assembly.ConeStepFields using (module KI)
import Cayley.Comparison.Assembly.Tower.InputsBuilt as KC

------------------------------------------------------------------------
-- Generic lemma.

trE-β : {A : Set} (P : A → Set) {x y : A} (p : x ≡ y) (u : P x) → fst (trE P p) u ≡ tr P p u
trE-β P refl u = refl

------------------------------------------------------------------------
-- Dimension 2: Joint.Step08's toA as an equivalence.

module D2 (L : Data₁) where

  -- The edge data of S₁'s cones at a labelling v, as tables.
  fibE : (n : ℕᵉ) (h : suc (suc zero) ≤ᵉ n) (v : Th 1 ⌈ suc n ⌉ → CJo.AtL.X₀ L)
       → ((θ : Th 2 ⌈ suc n ⌉) → C1.D1.Dc L (λ σ → v (θ ⊙ σ)))
       ≃ ΠTh (suc (suc zero)) (suc n) (λ θ → CJo.AtL.Y L (CJo.AtL.restr₁ L θ ≤r (≤p h) (CB.AtL.tbl L n v)))
  fibE n h v =
      ΠE (suc (suc zero)) (suc n) (λ θ → C1.D1.Dc L (λ σ → v (θ ⊙ σ)))
    ● ΠTh-fib (suc (suc zero)) (suc n) {λ θ → C1.D1.Dc L (λ σ → v (⌜ θ ⌝ ⊙ σ))}
              {λ θ → CJo.AtL.Y L (CJo.AtL.restr₁ L θ ≤r (≤p h) (CB.AtL.tbl L n v))}
              (λ θ → trE (C1.D1.Dc L) (CB.AtL.AtE.κ L n h θ v))

  toAc : (n : ℕᵉ) (h : suc (suc zero) ≤ᵉ n) → CSᵀ (suc (suc zero)) T₂ L n h ≃ CJo.AtL.CS₂ L n h
  toAc n h =
      Σ-fib (λ v → fibE n h v)
    ● Σ-base (ΠE (suc zero) (suc n) (λ _ → CJo.AtL.X₀ L))
             (λ z → ΠTh (suc (suc zero)) (suc n) (λ θ → CJo.AtL.Y L (CJo.AtL.restr₁ L θ ≤r (≤p h) z)))

  toA-h : (n : ℕᵉ) (h : suc (suc zero) ≤ᵉ n) (vw : CSᵀ (suc (suc zero)) T₂ L n h)
        → fst (toAc n h) vw ≡ CB.AtL.toA L n h vw
  toA-h n h vw =
    ap (λ t → CB.AtL.tbl L n (fst vw) , t)
      (ΠTh-ext (suc (suc zero)) (suc n) {λ θ → CJo.AtL.Y L (CJo.AtL.restr₁ L θ ≤r (≤p h) (CB.AtL.tbl L n (fst vw)))} _ _
        (λ θ →
            ix-ΠTh-fib (suc (suc zero)) (suc n) {λ θ → C1.D1.Dc L (λ σ → fst vw (⌜ θ ⌝ ⊙ σ))}
                       {λ θ → CJo.AtL.Y L (CJo.AtL.restr₁ L θ ≤r (≤p h) (CB.AtL.tbl L n (fst vw)))}
                       (λ θ → trE (C1.D1.Dc L) (CB.AtL.AtE.κ L n h θ (fst vw)))
                       (fst (ΠE (suc (suc zero)) (suc n) (λ θ → C1.D1.Dc L (λ σ → fst vw (θ ⊙ σ)))) (snd vw)) θ
          ∙ ap (fst (trE (C1.D1.Dc L) (CB.AtL.AtE.κ L n h θ (fst vw))))
               (ΠE-ix (suc (suc zero)) (suc n) (λ θ → C1.D1.Dc L (λ σ → fst vw (θ ⊙ σ))) (snd vw) θ)
          ∙ trE-β (C1.D1.Dc L) (CB.AtL.AtE.κ L n h θ (fst vw)) (snd vw ⌜ θ ⌝)
          ∙ sym (≡ᶠ→≡ (ix-tab {suc (suc zero)} {suc n}
                              {λ θ → CJo.AtL.Y L (CJo.AtL.restr₁ L θ ≤r (≤p h) (CB.AtL.tbl L n (fst vw)))}
                              (λ θ → tr (C1.D1.Dc L) (CB.AtL.AtE.κ L n h θ (fst vw)) (snd vw ⌜ θ ⌝)) θ))))

  -- Joint.Step08's toA, with its inverse from toAc.
  toAE : (n : ℕᵉ) (h : suc (suc zero) ≤ᵉ n) → CSᵀ (suc (suc zero)) T₂ L n h ≃ CJo.AtL.CS₂ L n h
  toAE n h = CB.AtL.toA L n h , ≃-htpy (toAc n h) {CB.AtL.toA L n h} (toA-h n h)

-- The State at dimension 2.
st₂ : State (dim W.zero) T₂
st₂ = record
  { CSt      = λ L → CJo.AtL.CS₂ L
  ; eT       = λ L → CJo.AtL.eS₂ L
  ; restrT   = λ L → CJo.AtL.restr₂ L
  ; compatTᶠ = λ L → CJo.AtL.compat₂ᶠ L
  ; RTᶠ      = λ L → CJo.AtL.R₂ᶠ L
  ; toA      = λ L → D2.toAE L
  ; brA      = λ L → CB.AtL.bridge L }

------------------------------------------------------------------------
-- Over Tower.InputsBuilt's parameters: the base, and (C) from R(j, 1).

module At
  (hP : (j : W.ℕᵉ) → HypP j)
  (ρN : (j : W.ℕᵉ) → R1N j)
  (sh' : (j : W.ℕᵉ) → KI.SplitHyp' j (hP j) (ρN j) (hρ (hP (W.suc j))) (ρN (W.suc j)) (dim (W.suc j)) (dimN (W.suc j)))
  (r2J : R2J) (h1J : H1J) (cJ : CJ hP)
  (h1 : (j : W.ℕᵉ) → KI.WithS.H1Hyp j (hP j) (ρN j) (hρ (hP (W.suc j))) (ρN (W.suc j)) (dim (W.suc j)) (dimN (W.suc j)) (sh' j))
  where

  -- The State at dimension 3, over Fill's tower at level 1.
  base : (i : Fill.B.Ins hP ρN (KC.sh hP ρN sh' r2J h1J cJ h1) r2J h1J cJ (KC.Kθ hP ρN sh' r2J h1J cJ h1)
                         (KC.ffl hP ρN sh' r2J h1J cJ h1) (KC.dE hP ρN sh' r2J h1J cJ h1) (W.suc W.zero))
       → State (dim (W.suc W.zero))
               (Fill.B.twr hP ρN (KC.sh hP ρN sh' r2J h1J cJ h1) r2J h1J cJ (KC.Kθ hP ρN sh' r2J h1J cJ h1)
                           (KC.ffl hP ρN sh' r2J h1J cJ h1) (KC.dE hP ρN sh' r2J h1J cJ h1) (W.suc W.zero) i)
  base i =
    Ph2.next (dim W.zero) T₂ (Tw.P₂J hP)
      (fstᵉ (Fill.joint hP ρN (KC.sh hP ρN sh' r2J h1J cJ h1) r2J h1J cJ (KC.Kθ hP ρN sh' r2J h1J cJ h1)
                        (KC.ffl hP ρN sh' r2J h1J cJ h1) (KC.dE hP ρN sh' r2J h1J cJ h1)))
      st₂
