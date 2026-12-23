{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- Above degree 2, the split of the cones and the layered relations at the
-- faces form a step of the induction, in the form that Assembly.Interface
-- asks for.
--
--   split      CS' L' n h
--                ≃ Σ (c : CS (pL L') n (≤p h)). Π θ. Σ (x : pX L'). D θ c x
--              as Assembly.ConeSplit's splitTh, then the small cone along
--              coneE, then the faces along thE.  Each piece has its type
--              given by name, and the pieces and the composite are opaque:
--              the composite as one expression, with the implicit types of
--              ●, Σ-base, and Π-base left to unification, ran past 16 GB.
--   LayT, KT   the types of the remaining fields: the layers of a cone
--              (lay), and the relation K through a face;
--   FFT, DET, CentreT
--              the types of what the induction needs from (H1), (R2), and
--              (C), the last over the comparison e, eS built so far;
--   stepSc     the step, from elements of these types.  Its cones CS' are
--              given separately (StepSc), so that the next level's cones
--              reduce.
------------------------------------------------------------------------

open import Cayley.Correctness.Translation.Words using (ℕᵉ ; suc)

module Cayley.Comparison.Assembly.ConeStep where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences using (Σ-fib ; Σ-base ; Π-base)
open import Cayley.Instances.SemiSimplicialTypes using (fzero ; Δ₊)
open import Cayley.Comparison.DependentSide.Thinnings using (Th)
import Cayley.Comparison.DependentSide.Tower as DepN
open DepN using (suc)
open import Cayley.Comparison.Assembly.Interface using (_≤ᵉ_ ; ≤r ; ≤p)
import Cayley.Comparison.CayleySide.Main as CayleySide
import Cayley.Comparison.Assembly.PeelingHypotheses as H
import Cayley.Comparison.Assembly.ConePeeling as ConePeeling
open import Cayley.Comparison.Assembly.TowerHypotheses using (HypP)
open import Cayley.Comparison.DependentSide.Layers using (Tel ; Pt ; RelT ; Rel ; FFL)
open import Cayley.Comparison.DependentSide.ThinningProducts using (⌜_⌝)
open import Cayley.Comparison.Assembly.ConeStepBase using (R1N ; num ; module Lvl)

------------------------------------------------------------------------
-- StepS with its cones CS' given: the other fields, and the StepS.  The
-- tower's next level reads its cones through StepS.CS', so a StepS whose
-- other fields are defined by cases on the level is built as mkS of a
-- StepSc, whose CS' is then the given one at every level (Tower.Inputs).

record StepSc (k : DepN.ℕᵉ) (C : Set₁) (CS : C → (n : DepN.ℕᵉ) → k ≤ᵉ n → Set) (e : C ≃ DepN.Dep< k)
              (eS : (L : C) (n : DepN.ℕᵉ) (h : k ≤ᵉ n) → CS L n h ≃ DepN.Sk k (fst e L) n)
              (C' : Set₁) (pL : C' → C) (pX : C' → Set) (pC : (L' : C') → pX L' → CS (pL L') k ≤r)
              (CS' : C' → (n : DepN.ℕᵉ) → suc k ≤ᵉ n → Set) : SSet₂ where
  field
    D      : (L' : C') (n : DepN.ℕᵉ) (h : suc k ≤ᵉ n) → Th DepN.⌈ suc k ⌉ DepN.⌈ suc n ⌉ → CS (pL L') n (≤p h) → pX L' → Set
    split  : (L' : C') (n : DepN.ℕᵉ) (h : suc k ≤ᵉ n)
           → CS' L' n h ≃ Σ (CS (pL L') n (≤p h)) (λ c → (θ : Th DepN.⌈ suc k ⌉ DepN.⌈ suc n ⌉) → Σ (pX L') (D L' n h θ c))
    nL     : C → ℕ
    TL     : (L : C) → Tel (nL L)
    lay    : (L : C) → CS L k ≤r ≃ Pt (nL L) (TL L)
    K      : (L' : C') (n : DepN.ℕᵉ) (h : suc k ≤ᵉ n) (θ : Th DepN.⌈ suc k ⌉ DepN.⌈ suc n ⌉) (c : CS (pL L') n (≤p h))
           → RelT (nL (pL L')) (TL (pL L'))
    ffl    : (L' : C') (n : DepN.ℕᵉ) (h : suc k ≤ᵉ n) (θ : Th DepN.⌈ suc k ⌉ DepN.⌈ suc n ⌉) (c : CS (pL L') n (≤p h))
           → FFL (nL (pL L')) (TL (pL L')) (K L' n h θ c)
    dE     : (L' : C') (n : DepN.ℕᵉ) (h : suc k ≤ᵉ n) (θ : Th DepN.⌈ suc k ⌉ DepN.⌈ suc n ⌉) (c : CS (pL L') n (≤p h)) (t : pX L')
           → D L' n h θ c t ≃ Rel (nL (pL L')) (TL (pL L')) (K L' n h θ c) (fst (lay (pL L')) (pC L' t))
    centre : (L' : C') (n : DepN.ℕᵉ) (h : suc k ≤ᵉ n) (θ : DepN.Thᵉ (suc k) (suc n)) (c : CS (pL L') n (≤p h))
           → Rel (nL (pL L')) (TL (pL L')) (K L' n h ⌜ θ ⌝ c)
                 (fst (lay (pL L')) (inv (eS (pL L') k ≤r) (DepN.res k (fst e (pL L')) θ (fst (eS (pL L') n (≤p h)) c))))

-- Two spellings of an outer index, bridged by matching on reflᵉ: the
-- checker compares only the indices (the cones at two spellings of
-- their implicit degree took more than 180 s).
brK : {X : SSet} (F : X → Set) {x y : X} → x DepN.≡ᵉ y → F x ≃ F y
brK F DepN.reflᵉ = ≃-refl

-- Transport along refl in an outer type: the checker compares only the
-- two points (the cone maps pL, pX, pC of Assembly.ConeStepBase.Lvl's StepP
-- and of the tower's), not the types built from them. Comparing the two
-- StepPs themselves did not finish in 160 s: their peels' equivalence proofs
-- contain cv.
data _≡₂_ {ℓ : Level} {A : SSet ℓ} (x : A) : A → SSet ℓ where
  refl₂ : x ≡₂ x

-- An inner type as an outer one.
record Bx (A : Set₁) : SSet₁ where
  constructor bx
  field
    ub : A
open Bx public

brP : {ℓ ℓ' : Level} {A : SSet ℓ} (F : A → SSet ℓ') (x y : A) → x ≡₂ y → F x → F y
brP F x .x refl₂ u = u

-- Transport along an outer reflᵉ: the value is the given one after one
-- step, and the checker compares only the two indices.  Used for the
-- tower's cv, whose type spells the cone's degrees as suc (dim j) and
-- dim (suc j).
trᵉ : {X : SSet} (F : X → Set) {x y : X} → x DepN.≡ᵉ y → F x → F y
trᵉ F DepN.reflᵉ u = u

------------------------------------------------------------------------
-- The StepS at the Cayley side's level j.

-- Names from Assembly.ConeStepBase are used qualified, applied to the module
-- parameters: opening Lvl, Asm, and AtA as module applications copied
-- their contents (Assembly.ConeSplit's hypotheses modules among them) and took
-- 33 s and 9.8 GB before any definition was checked.

module LvlS (j : ℕᵉ) (hp : HypP j) (ρN : R1N j) (ρ₊ : H.R1cone (suc j)) (ρN₊ : R1N (suc j))
            (K : DepN.ℕᵉ) (eK : DepN.⌈ K ⌉ ≡ suc (H.M j)) where

  C' : Set₁
  C' = Lvl.C' j hp ρN ρ₊ ρN₊ K eK

  CS : CayleySide.Dataᴾ j (CayleySide.γδ j) → (n : DepN.ℕᵉ) → K ≤ᵉ n → Set
  CS = Lvl.CS j hp ρN ρ₊ ρN₊ K eK

  CS' : C' → (n : DepN.ℕᵉ) → suc K ≤ᵉ n → Set
  CS' = Lvl.CS' j hp ρN ρ₊ ρN₊ K eK

  pL : C' → CayleySide.Dataᴾ j (CayleySide.γδ j)
  pL = Lvl.pL j hp ρN ρ₊ ρN₊ K eK

  pX : C' → Set
  pX = Lvl.pX j hp ρN ρ₊ ρN₊ K eK

  pC : (L' : C') → pX L' → CS (pL L') K ≤r
  pC = Lvl.pC j hp ρN ρ₊ ρN₊ K eK

  module AtS (sh : Lvl.SplitHyp j hp ρN ρ₊ ρN₊ K eK) (n : DepN.ℕᵉ) (h : suc K ≤ᵉ n) (L' : C') where

      -- The small cone in Assembly.ConeSplit's
      -- spelling.
      SmC : Set
      SmC = Lvl.At.B2.Sm.Cone j hp ρN ρ₊ ρN₊ K eK n h L'
              (ρN (num (suc (H.M (suc j))) h) (Lvl.At.B2.hn j hp ρN ρ₊ ρN₊ K eK n h L') (Lvl.At.B2.X j hp ρN ρ₊ ρN₊ K eK n h L')
                  (Lvl.At.B2.F j hp ρN ρ₊ ρN₊ K eK n h L') (Lvl.At.B2.φ j hp ρN ρ₊ ρN₊ K eK n h L'))
              (Lvl.At.λs j hp ρN ρ₊ ρN₊ K eK n h L')

      -- Assembly.ConeSplit's D (Hyps1.D), by faces of dimension M + 1.
      DΔ : Δ₊ (suc (ConePeeling.M j)) (num (suc (H.M (suc j))) h) → SmC → fst L' fzero → Set
      DΔ = Lvl.Asm.AtA.H1.D j hp ρN ρ₊ ρN₊ K eK sh n h L'

      coneE : CS (pL L') n (≤p h) ≃ SmC
      coneE = Lvl.Asm.AtA.coneE j hp ρN ρ₊ ρN₊ K eK sh n h L'

      -- The faces as DependentSide.Tower's thinnings: Assembly.ConeStepBase's
      -- thE, then Assembly.Labels's ThΔ.  Opaque, so that D below and the
      -- type of s3 spell the face the same way: AtA.D spells ThΔ through the
      -- copy that AtA opens, and comparing it with this spelling under
      -- Hyps1.D took 30 s (Hyps1.D unfolds before its arguments are
      -- compared).
      opaque
        thΔ : Th DepN.⌈ suc K ⌉ DepN.⌈ suc n ⌉ ≃ Δ₊ (suc (ConePeeling.M j)) (num (suc (H.M (suc j))) h)
        thΔ = Lvl.Asm.AtA.thE j hp ρN ρ₊ ρN₊ K eK sh n h L' ● Lvl.At.B2.LB.ThΔ j hp ρN ρ₊ ρN₊ K eK n h L'

      -- The data through θ with label x over the small cone c (StepS.D).
      D : Th DepN.⌈ suc K ⌉ DepN.⌈ suc n ⌉ → CS (pL L') n (≤p h) → pX L' → Set
      D θ c x = DΔ (fst thΔ θ) (fst coneE c) x

      FamΔ : SmC → Set
      FamΔ c = (δ : Δ₊ (suc (ConePeeling.M j)) (num (suc (H.M (suc j))) h)) → Σ (fst L' fzero) (DΔ δ c)

      Fam : CS (pL L') n (≤p h) → Set
      Fam c = (θ : Th DepN.⌈ suc K ⌉ DepN.⌈ suc n ⌉) → Σ (pX L') (D θ c)

      opaque
        s1 : CS' L' n h ≃ Σ SmC FamΔ
        s1 = Lvl.Asm.AtA.H2.split j hp ρN ρ₊ ρN₊ K eK sh n h L'

        s2 : Σ SmC FamΔ ≃ Σ (CS (pL L') n (≤p h)) (λ c → FamΔ (fst coneE c))
        s2 = ≃-sym (Σ-base {A = CS (pL L') n (≤p h)} {A' = SmC} coneE FamΔ)

        s3 : (c : CS (pL L') n (≤p h)) → FamΔ (fst coneE c) ≃ Fam c
        s3 c = Π-base {A = Th DepN.⌈ suc K ⌉ DepN.⌈ suc n ⌉} {A' = Δ₊ (suc (ConePeeling.M j)) (num (suc (H.M (suc j))) h)}
                      thΔ (λ δ → Σ (fst L' fzero) (DΔ δ (fst coneE c)))

        -- StepS.split.
        split : CS' L' n h ≃ Σ (CS (pL L') n (≤p h)) Fam
        split = s1 ● s2 ● Σ-fib {A = CS (pL L') n (≤p h)} {B = λ c → FamΔ (fst coneE c)} {C = Fam} s3

  ----------------------------------------------------------------------
  -- The layered relation's fields over D,
  -- by their types, the centre's type over the comparison e, eS built
  -- so far, and the StepS with CS' given.  Not a record: a record with
  -- these fields did not finish its declaration in 200 s.

  LayT : (nL : CayleySide.Dataᴾ j (CayleySide.γδ j) → ℕ) → ((L : CayleySide.Dataᴾ j (CayleySide.γδ j)) → Tel (nL L)) → Set₁
  LayT nL TL = (L : CayleySide.Dataᴾ j (CayleySide.γδ j)) → CS L K ≤r ≃ Pt (nL L) (TL L)

  KT : (nL : CayleySide.Dataᴾ j (CayleySide.γδ j) → ℕ) → ((L : CayleySide.Dataᴾ j (CayleySide.γδ j)) → Tel (nL L)) → SSet₁
  KT nL TL = (L' : C') (n : DepN.ℕᵉ) (h : suc K ≤ᵉ n) (θ : Th DepN.⌈ suc K ⌉ DepN.⌈ suc n ⌉) (c : CS (pL L') n (≤p h))
           → RelT (nL (pL L')) (TL (pL L'))

  module _ (nL : CayleySide.Dataᴾ j (CayleySide.γδ j) → ℕ) (TL : (L : CayleySide.Dataᴾ j (CayleySide.γδ j)) → Tel (nL L)) (Kθ : KT nL TL) where

    -- (H1)'s consumer.
    FFT : SSet₁
    FFT = (L' : C') (n : DepN.ℕᵉ) (h : suc K ≤ᵉ n) (θ : Th DepN.⌈ suc K ⌉ DepN.⌈ suc n ⌉) (c : CS (pL L') n (≤p h))
        → FFL (nL (pL L')) (TL (pL L')) (Kθ L' n h θ c)

    -- (R2)'s consumer.
    DET : Lvl.SplitHyp j hp ρN ρ₊ ρN₊ K eK → LayT nL TL → SSet₁
    DET sh lay = (L' : C') (n : DepN.ℕᵉ) (h : suc K ≤ᵉ n) (θ : Th DepN.⌈ suc K ⌉ DepN.⌈ suc n ⌉) (c : CS (pL L') n (≤p h)) (t : pX L')
               → AtS.D sh n h L' θ c t ≃ Rel (nL (pL L')) (TL (pL L')) (Kθ L' n h θ c) (fst (lay (pL L')) (pC L' t))

    module _ (lay : LayT nL TL) (e : CayleySide.Dataᴾ j (CayleySide.γδ j) ≃ DepN.Dep< K)
             (eS : (L : CayleySide.Dataᴾ j (CayleySide.γδ j)) (n : DepN.ℕᵉ) (h : K ≤ᵉ n) → CS L n h ≃ DepN.Sk K (fst e L) n) where

      -- (C), at the comparison built so far.
      CentreT : SSet₁
      CentreT = (L' : C') (n : DepN.ℕᵉ) (h : suc K ≤ᵉ n) (θ : DepN.Thᵉ (suc K) (suc n)) (c : CS (pL L') n (≤p h))
              → Rel (nL (pL L')) (TL (pL L')) (Kθ L' n h ⌜ θ ⌝ c)
                    (fst (lay (pL L')) (inv (eS (pL L') K ≤r) (DepN.res K (fst e (pL L')) θ (fst (eS (pL L') n (≤p h)) c))))

      stepSc : (sh : Lvl.SplitHyp j hp ρN ρ₊ ρN₊ K eK) → FFT → DET sh lay → CentreT
             → StepSc K (CayleySide.Dataᴾ j (CayleySide.γδ j)) CS e eS C' pL pX pC CS'
      stepSc sh ffl dE cen = record
        { D      = λ L' n h → AtS.D sh n h L'
        ; split  = λ L' n h → AtS.split sh n h L'
        ; nL     = nL
        ; TL     = TL
        ; lay    = lay
        ; K      = Kθ
        ; ffl    = ffl
        ; dE     = dE
        ; centre = cen }
