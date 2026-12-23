{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- At the lowest level too, a cone related to c by the data through θ has at
-- σ the label that c has at θ ⊙ σ.
--
-- The lowest level sits on the joint, in degree 2, where the splitting is
-- defined separately (Assembly.Joint).  This is Keep there.
--
-- The joint (Joint.Main, the StepS at dimension 2) is the step one level
-- below the lowest instance of (C), whose family is DGat 0.  We read DGat 0
-- through the joint's split, as Keep.Step03.keepDG reads DGat (1 + j)
-- through the split of LvlS j:
--
--   MLab.splitMLab  Joint.Split's splitM reads a big cone's labels as
--                   its top data at the letters LB.ThΔ θ (labE unfolded;
--                   one transport with a constant first factor);
--   JLab.splitLabJ  so does the joint's split Joint.Main.SpAt.split
--                   (splitM, then S₁'s cones and the faces moved along
--                   nJ), at the letters LB.ThΔ (thEJ θ);
--   LetterJ.letter  the composite letter Δ₊-comp (level 0's thΔ ⌜θ⌝)
--                   (the joint's letter of ⌜σ⌝), moved back along numP,
--                   is the joint's letter of ⌜θ ⊙ σ⌝ (degree transports
--                   of thinnings; ℕ is a set);
--   AtJt.kDJ        Keep at the joint's label faces
--                   (Keep.Step01.At.LFK.KeepDG at the joint, DG := DGat
--                   0): from the label part of DGat 0 (fst d fzero),
--                   Keep.Step03.AtLvl.coneLab at level 0, and the three
--                   lemmas above.
------------------------------------------------------------------------

module Cayley.Comparison.Coherence.NextLevel.Step09 where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences using (ε' ; trE)
import Cayley.Correctness.Translation.Words as W
import Cayley.Comparison.DependentSide.Tower as DepN
open DepN using (ℕᵉ ; suc ; Thᵉ ; _⊙ᵉ_ ; ⌈_⌉)
open import Cayley.Comparison.DependentSide.ThinningProducts using (⌜_⌝ ; ⌜⊙⌝)
open import Cayley.Instances.SemiSimplicialTypes using (_<_ ; fzero ; Δ₊ ; Δ₊-comp ; <-trans)
open import Cayley.Comparison.DependentSide.Thinnings using (Th ; ΔE ; ΔE-comp ; _⊙_)
open import Cayley.Comparison.Assembly.Interface using (StepSᵀ ; _≤ᵉ_ ; ≤r ; ≤p ; _,ᵉ_ ; fstᵉ)
import Cayley.Comparison.Assembly.PeelingHypotheses as H
open import Cayley.Comparison.Assembly.TowerHypotheses using (HypP ; hρ ; dim ; dimN)
open import Cayley.Comparison.Assembly.ConeStepBase using (R1N ; num ; nP ; numP ; ThE ; ltA ; ρat ; cellsC ; module Lvl)
open import Cayley.Comparison.Assembly.ConeStep using (module LvlS)
import Cayley.Comparison.Assembly.Tower.Inputs as Fill
open import Cayley.Comparison.Assembly.Joint.FaceModel using (H1J)
open import Cayley.Comparison.Assembly.Joint.Split using (R2J)
import Cayley.Comparison.Assembly.Joint.Split as JS
open import Cayley.Comparison.Assembly.Joint.LayeredRelation using (CJ ; C₂ ; module AD ; coneN ; thEJ ; nJ)
import Cayley.Comparison.Assembly.Joint.Main as SJ
open import Cayley.Comparison.Assembly.Degrees01 using (T₂)
import Cayley.Comparison.Assembly.Joint.Tower as Tw
import Cayley.Comparison.Assembly.Labels as Labels
open import Cayley.Comparison.Assembly.ConeStepFields using (module KI)
import Cayley.Comparison.Assembly.Tower.InputsBuilt as KC
open import Cayley.Comparison.Coherence.Relations.Step06 using (State)
import Cayley.Comparison.Coherence.Relations.Step07 as BB
import Cayley.Comparison.Coherence.Relations.Hypotheses as Br
import Cayley.Comparison.Coherence.Lower.Step09 as ReR1
import Cayley.Comparison.Coherence.Keep.Step01 as Kp0
import Cayley.Comparison.Coherence.Keep.Step02 as Kp1
import Cayley.Comparison.Coherence.Keep.Step03 as Kp3
import Cayley.Comparison.Coherence.NextLevel.Step05 as IC2

------------------------------------------------------------------------
-- Joint.Split's splitM reads the labels as top data.

module MLab (m : ℕ) (hm : H.M W.zero < m) (Xs : H.Sp.ObS W.zero → Set) (Fs : H.Sp.SmallF W.zero Xs)
            (φs : H.Sp.Smallφ W.zero Xs Fs) where

  open JS.AtData m hm Xs Fs φs

  module _ (r : (t' : Bg.Ftop) (p' : Bg.φtop t') → Bg.AtTop.R1c t' p') (λ' : Bg.TS.Pc W.zero Bg.gs) (r2 : R2T) where

    open In r λ' r2

    opaque
      unfolding Labels.labE

      splitΔLab : (cw : Bg.Cone r λ') (δ : Δ₊ (suc (suc zero)) m) → fst (snd (fst splitΔ cw) δ) ≡ fst cw fzero δ
      splitΔLab cw δ = refl

    splitMLab : (cw : Bg.Cone r λ') (θ : Th (suc (suc (suc zero))) (suc m))
              → fst (snd (fst splitM cw) θ) ≡ fst cw fzero (fst LB.ThΔ θ)
    splitMLab cw θ =
        Kp1.trΠΣ-fst (λ tp δ x → Dθ δ tp x) (sym (ε' RTm.toA (fst (fst splitΔ cw)))) (snd (fst splitΔ cw)) (fst LB.ThΔ θ)
      ∙ splitΔLab cw (fst LB.ThΔ θ)

------------------------------------------------------------------------
-- The joint's split reads the labels as top data.

module JLab (hP : (j : W.ℕᵉ) → HypP j) (ρN₀ : R1N W.zero) (r2J : R2J) (h1J : H1J) (cJ : CJ hP) where

  splitLabJ : (L' : C₂) (n : ℕᵉ) (h : suc (dim W.zero) ≤ᵉ n) (cw : SJ.CS'J hP ρN₀ r2J h1J cJ L' n h)
              (θ : Th (suc (suc (suc zero))) (suc ⌈ n ⌉))
            → fst (snd (fst (SJ.SpAt.split hP ρN₀ r2J h1J cJ L' n h) cw) θ)
            ≡ fst cw fzero (fst (AD.LB.ThΔ L' n h) (fst (thEJ n h) θ))
  splitLabJ L' n h cw θ =
      Kp1.trΠΣ-fst (λ c θ' x → AD.DS L' n h c θ' x)
                   (sym (ε' (coneN L' n h) (fst (fst (SJ.SpAt.I.splitM hP ρN₀ r2J h1J cJ L' n h) cw))))
                   (snd (fst (SJ.SpAt.I.splitM hP ρN₀ r2J h1J cJ L' n h) cw))
                   (fst (thEJ n h) θ)
    ∙ MLab.splitMLab (num (suc (H.M W.zero)) h) (ltA W.zero h) (fst L') (fst (snd L')) (fst (snd (snd L')))
                     (ρat W.zero (hρ (hP W.zero)) ρN₀ {suc (dim W.zero)} {n} h (fst L') (fst (snd L')) (fst (snd (snd L'))))
                     (cellsC W.zero L' (num (suc (H.M W.zero)) h) (ltA W.zero h))
                     (r2J (num (suc (H.M W.zero)) h) (ltA W.zero h) (fst L') (fst (snd L')) (fst (snd (snd L'))))
                     cw (fst (thEJ n h) θ)

------------------------------------------------------------------------
-- The composite letter.

-- the joint's face transport as a degree transport
trEJ : {a b b' : ℕ} (p : b ≡ b') (s : Th a (suc b)) → fst (trE (λ j → Th a (suc j)) p) s ≡ fst (ThE refl (ap suc p)) s
trEJ refl s = refl

module LetterJ (eK : ⌈ dim (W.suc W.zero) ⌉ ≡ suc (H.M W.zero)) {n : ℕᵉ} (h : suc (suc (dim W.zero)) ≤ᵉ n)
               (θ : Thᵉ (suc (suc (dim W.zero))) (suc n)) (σ : Thᵉ (suc (dim W.zero)) (suc (suc (dim W.zero))))
               (q₂ : H.M W.zero < suc (H.M W.zero)) (q₃ : H.M W.zero < num (suc (H.M W.zero)) (≤p h)) where

  letter : tr (λ c' → Δ₊ (H.M W.zero) c') (sym (numP (H.M W.zero) h))
              (Δ₊-comp (fst ΔE (fst (ThE (ap suc eK) (ap suc (nP (H.M W.zero) eK h))) ⌜ θ ⌝ , ltA (W.suc W.zero) h))
                       (fst ΔE (fst (thEJ (suc (dim W.zero)) ≤r) ⌜ σ ⌝ , q₂)))
         ≡ fst ΔE (fst (thEJ n (≤p h)) ⌜ θ ⊙ᵉ σ ⌝ , q₃)
  letter =
      ap (tr (λ c' → Δ₊ (H.M W.zero) c') (sym (numP (H.M W.zero) h)))
         (sym (ΔE-comp s₁ (ltA (W.suc W.zero) h) s₂ q₂))
    ∙ Kp3.trΔ (sym (numP (H.M W.zero) h)) (s₁ ⊙ s₂) (<-trans q₂ (ltA (W.suc W.zero) h)) q₃
    ∙ ap (λ s → fst ΔE (s , q₃)) th
    where
      s₁ = fst (ThE (ap suc eK) (ap suc (nP (H.M W.zero) eK h))) ⌜ θ ⌝
      s₂ = fst (thEJ (suc (dim W.zero)) ≤r) ⌜ σ ⌝

      th : fst (ThE refl (ap suc (sym (numP (H.M W.zero) h)))) (s₁ ⊙ s₂) ≡ fst (thEJ n (≤p h)) ⌜ θ ⊙ᵉ σ ⌝
      th =
          ap (λ u → fst (ThE refl (ap suc (sym (numP (H.M W.zero) h)))) (s₁ ⊙ u))
             (Kp3.ThE-irr refl refl refl (ap suc eK) ⌜ σ ⌝)
        ∙ ap (fst (ThE refl (ap suc (sym (numP (H.M W.zero) h)))))
             (ReR1.ThD-⊙ refl (ap suc eK) (ap suc (nP (H.M W.zero) eK h)) ⌜ θ ⌝ ⌜ σ ⌝)
        ∙ Kp3.ThE-∘ refl (ap suc (nP (H.M W.zero) eK h)) (ap suc (sym (numP (H.M W.zero) h))) (⌜ θ ⌝ ⊙ ⌜ σ ⌝)
        ∙ ap (fst (ThE refl (ap suc (nP (H.M W.zero) eK h) ∙ ap suc (sym (numP (H.M W.zero) h))))) (sym (⌜⊙⌝ θ σ))
        ∙ Kp3.ThE-irr refl refl (ap suc (nP (H.M W.zero) eK h) ∙ ap suc (sym (numP (H.M W.zero) h))) (ap suc (nJ (≤p h)))
                      ⌜ θ ⊙ᵉ σ ⌝
        ∙ sym (trEJ (nJ (≤p h)) ⌜ θ ⊙ᵉ σ ⌝)

------------------------------------------------------------------------
-- Keep at the joint's label faces.

module AtJt
  (hP : (j : W.ℕᵉ) → HypP j)
  (ρN : (j : W.ℕᵉ) → R1N j)
  (sh' : (j : W.ℕᵉ) → KI.SplitHyp' j (hP j) (ρN j) (hρ (hP (W.suc j))) (ρN (W.suc j)) (dim (W.suc j)) (dimN (W.suc j)))
  (r2J : R2J) (h1J : H1J) (cJ : CJ hP)
  (h1 : (j : W.ℕᵉ) → KI.WithS.H1Hyp j (hP j) (ρN j) (hρ (hP (W.suc j))) (ρN (W.suc j)) (dim (W.suc j)) (dimN (W.suc j)) (sh' j))
  (base : (i : Fill.B.Ins hP ρN (KC.sh hP ρN sh' r2J h1J cJ h1) r2J h1J cJ (KC.Kθ hP ρN sh' r2J h1J cJ h1)
                          (KC.ffl hP ρN sh' r2J h1J cJ h1) (KC.dE hP ρN sh' r2J h1J cJ h1) (W.suc W.zero))
        → State (dim (W.suc W.zero))
                (Fill.B.twr hP ρN (KC.sh hP ρN sh' r2J h1J cJ h1) r2J h1J cJ (KC.Kθ hP ρN sh' r2J h1J cJ h1)
                            (KC.ffl hP ρN sh' r2J h1J cJ h1) (KC.dE hP ρN sh' r2J h1J cJ h1) (W.suc W.zero) i))
  where

  -- The joint's StepS (Relations.Step07.At.base's).
  Sjt : StepSᵀ (dim W.zero) (T₂ ,ᵉ Tw.P₂J hP)
  Sjt = fstᵉ (Fill.joint hP ρN (KC.sh hP ρN sh' r2J h1J cJ h1) r2J h1J cJ (KC.Kθ hP ρN sh' r2J h1J cJ h1)
                         (KC.ffl hP ρN sh' r2J h1J cJ h1) (KC.dE hP ρN sh' r2J h1J cJ h1))

  -- Level 0's data and (C) family.
  C'' : Set₁
  C'' = Lvl.C' W.zero (hP W.zero) (ρN W.zero) (hρ (hP (W.suc W.zero))) (ρN (W.suc W.zero)) (dim (W.suc W.zero)) (dimN (W.suc W.zero))

  pL' : C'' → C₂
  pL' = LvlS.pL W.zero (hP W.zero) (ρN W.zero) (hρ (hP (W.suc W.zero))) (ρN (W.suc W.zero)) (dim (W.suc W.zero)) (dimN (W.suc W.zero))

  DG = Br.DGat hP ρN sh' r2J h1J cJ h1 base W.zero

  module K0 = Kp0.At (dim W.zero) T₂ (Tw.P₂J hP) Sjt BB.st₂

  InvP = IC2.Gen.InvP (dim W.zero) T₂ (Tw.P₂J hP) Sjt BB.st₂ C'' pL' DG

  shOf₀ = KC.sh hP ρN sh' r2J h1J cJ h1 W.zero

  kDJ : K0.LFK.KeepDG C'' pL' DG (λ L'' → InvP (pL' L''))
  kDJ L'' n h θ c z d σ =
      JLab.splitLabJ hP (ρN W.zero) r2J h1J cJ (pL' L'') (suc (dim W.zero)) ≤r z ⌜ σ ⌝
    ∙ sym (fst d fzero gσ)
    ∙ Kp3.AtLvl.coneLab W.zero (hP W.zero) (ρN W.zero) (hρ (hP (W.suc W.zero))) (ρN (W.suc W.zero))
                        (dim (W.suc W.zero)) (dimN (W.suc W.zero)) shOf₀ h L'' c
                        (Δ₊-comp (fst (LvlS.AtS.thΔ W.zero (hP W.zero) (ρN W.zero) (hρ (hP (W.suc W.zero))) (ρN (W.suc W.zero))
                                                    (dim (W.suc W.zero)) (dimN (W.suc W.zero)) shOf₀ n h L'') ⌜ θ ⌝) gσ)
    ∙ ap (λ θ' → fst c fzero (tr (λ c' → Δ₊ (H.M W.zero) c') (sym (numP (H.M W.zero) h)) (Δ₊-comp θ' gσ)))
         (Kp1.AtS.thΔ-β W.zero (hP W.zero) (ρN W.zero) (hρ (hP (W.suc W.zero))) (ρN (W.suc W.zero))
                        (dim (W.suc W.zero)) (dimN (W.suc W.zero)) shOf₀ n h L'' ⌜ θ ⌝)
    ∙ ap (fst c fzero) (LetterJ.letter (dimN (W.suc W.zero)) h θ σ _ _)
    ∙ sym (JLab.splitLabJ hP (ρN W.zero) r2J h1J cJ (pL' L'') n (≤p h) c ⌜ θ ⊙ᵉ σ ⌝)
    where
      gσ : Δ₊ (H.M W.zero) (suc (H.M W.zero))
      gσ = fst (AD.LB.ThΔ (pL' L'') (suc (dim W.zero)) ≤r) (fst (thEJ (suc (dim W.zero)) ≤r) ⌜ σ ⌝)
