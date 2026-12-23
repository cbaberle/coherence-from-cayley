{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- The model at a face θ of a cone, in which the top object and θ both carry
-- the unit type, so that the model consists of labels and paths.
--
-- It lives over the graph Gr|θ of Assembly.FaceGraphs, for a face θ of [n]
-- of dimension M + 1 and lower data X, F, φ of degrees ≤ M.
--
-- Its objects are those of Δ≤ (M+2): the top fzero (the vertex [n]),
-- the second object fsuc fzero (the face θ), and the lower objects.  The
-- top and the second object both carry the unit type, so the model is
-- given by values:
--
--   t, p   the labels of the faces of [n] of dimension ≤ M and their
--          paths (the cone c over Gr M n: TopModel M n's Ftop, φtop);
--   u, pu  the labels of the faces of θ and their paths (the cone of the
--          label of θ, layers 0 and 1: TopModel M (M+1)'s Ftop, φtop at the
--          value of the top face maps,
--          Assembly.PeelingInstance.Models.AtX.Ftx);
--   q      paths from the labels of c at the faces of θ to u: layer 0
--          of the data through θ (in the big model, φtop at the faces of
--          dimension M + 1).
--
--   FTT, φTT   the face maps and their functoriality: φTT at ι then g is
--              q, at a letter from the top then g it is p, at a letter
--              from θ then g it is pu, below it is φ;
--   gTT        the Cayley side's base point at level suc (suc k)
--              (CayleySide.Main (k+2)'s Over at Gr|θ: the source
--              coordinates, the strict target of Fam QTT and its Ω lift), as
--              Assembly.Cones's g⊤.
--
-- Its cells split by root (Assembly.PeelingInstance.Tele at the top fzero)
-- and the top part by second object (Assembly.SecondObject at fsuc fzero):
-- the rest part is the cone of θ's label (the words rooted at θ: TopModel M
-- (M+1) at u, pu), the second-object-lower part is the cone c, and the
-- second-object-θ part is the data through θ (D in
-- Assembly.Interface.StepS).  (R1) is stated along the two inclusions of Ob
-- (M+1), and (R2) along Gr|θ → Gr (M+1) n.
------------------------------------------------------------------------

open import Cayley.Correctness.Translation.Words using (ℕᵉ ; zero ; suc)

module Cayley.Comparison.Assembly.FaceModels (k : ℕᵉ) where

open import Cayley.Foundations.Prelude
open import Cayley.Instances.SemiSimplicialTypes using (_<_ ; z<s ; s<s ; fzero ; fsuc ; Δ₊ ; Δ₊-comp)
open import Cayley.Comparison.CayleySide.TruncatedData using (Ob)
import Cayley.Comparison.CayleySide.TruncatedTypes as SL
import Cayley.Recursion.Step as RCo
import Cayley.Correctness.Induction.Interface as Interface
import Cayley.Correctness.NormalForms.Main as NC
open import Cayley.Correctness.Induction.Assembly NC.nfi using (allP ; base)
import Cayley.Correctness.Main as SM
import Cayley.Comparison.CayleySide.Main as CayleySide
import Cayley.Comparison.Assembly.ConeGraphs as ConeGraphs
import Cayley.Comparison.Assembly.FaceGraphs as FaceGraphs
open import Cayley.Comparison.Assembly.PeelingInstance using (module Base ; module Tele ; finDec)

-- The lower degree.
M : ℕ
M = CayleySide.N k

module ATT = CayleySide (suc (suc k))

module SPT = Interface (Ob (suc (suc M))) NC.nfi
module ITT = SPT.P (allP base SM.step (suc (suc k)) (Ob (suc (suc M))))

<-suc : (m : ℕ) → m < suc m
<-suc zero    = z<s
<-suc (suc m) = s<s (<-suc m)

module AtTheta (n : ℕ) (θ : Δ₊ (suc M) n) (X : Ob M → Set)
               (F : (a b : Ob M) → SL.Δ≤ M a b → RCo.Fam (Ob M) (λ a _ → X a) a b)
               (φ : (a b c : Ob M) (g : SL.Δ≤ M b c) (f : SL.Δ≤ M a b)
                  → F a c (SL.Δ≤-comp M a b c g f) ≡ RCo.famcomp (Ob M) (λ a _ → X a) a b c (F b c g) (F a b f)) where

  open FaceGraphs M n θ using (Grθ ; Grθ-comp ; Grθ-isSet ; δGrθ ; noLongGrθ ; noTop)
  module GN = ConeGraphs M n
  module G1 = ConeGraphs M (suc M)

  QTT : Ob (suc (suc M)) → ⊤ → Set
  QTT fzero           _ = ⊤
  QTT (fsuc fzero)    _ = ⊤
  QTT (fsuc (fsuc a)) _ = X a

  -- The values: the cone c's first two layers, the cone of θ's label's
  -- first two layers, and the paths between them at the faces of θ.
  Lab : Set
  Lab = (b : Ob M) → GN.Gr fzero (fsuc b) → X b

  LabP : Lab → Set
  LabP t = (b c : Ob M) (g : SL.Δ≤ M b c) (f : GN.Gr fzero (fsuc b))
         → t c (GN.Gr-comp fzero (fsuc b) (fsuc c) g f) ≡ F b c g tt (t b f)

  LabT : Set
  LabT = (b : Ob M) → G1.Gr fzero (fsuc b) → X b

  LabTP : LabT → Set
  LabTP u = (b c : Ob M) (g : SL.Δ≤ M b c) (f : G1.Gr fzero (fsuc b))
          → u c (G1.Gr-comp fzero (fsuc b) (fsuc c) g f) ≡ F b c g tt (u b f)

  Qθ : Lab → LabT → Set
  Qθ t u = (c : Ob M) (g : G1.Gr fzero (fsuc c)) → t c (Δ₊-comp θ g) ≡ u c g

  module AtValues (t : Lab) (p : LabP t) (u : LabT) (pu : LabTP u) (q : Qθ t u) where

    FTT : (a b : Ob (suc (suc M))) → Grθ a b → RCo.Fam (Ob (suc (suc M))) QTT a b
    FTT fzero           fzero           h     = ⊥-elim h
    FTT fzero           (fsuc fzero)    h z _ = tt
    FTT fzero           (fsuc (fsuc b)) h z _ = t b h
    FTT (fsuc a)        fzero           h     = ⊥-elim h
    FTT (fsuc fzero)    (fsuc fzero)    h     = ⊥-elim (noTop fzero h)
    FTT (fsuc fzero)    (fsuc (fsuc b)) h z _ = u b h
    FTT (fsuc (fsuc a)) (fsuc fzero)    h     = ⊥-elim (noTop (fsuc a) h)
    FTT (fsuc (fsuc a)) (fsuc (fsuc b)) h     = F a b h

    φTT : (a b c : Ob (suc (suc M))) (g : Grθ b c) (f : Grθ a b)
        → FTT a c (Grθ-comp a b c g f) ≡ RCo.famcomp (Ob (suc (suc M))) QTT a b c (FTT b c g) (FTT a b f)
    φTT fzero           fzero           c               g f = ⊥-elim f
    φTT fzero           (fsuc fzero)    fzero           g f = ⊥-elim g
    φTT fzero           (fsuc fzero)    (fsuc fzero)    g f = ⊥-elim (noTop fzero g)
    φTT fzero           (fsuc fzero)    (fsuc (fsuc c)) g f = funext (λ z → funext (λ _ → q c g))
    φTT fzero           (fsuc (fsuc b)) fzero           g f = ⊥-elim g
    φTT fzero           (fsuc (fsuc b)) (fsuc fzero)    g f = ⊥-elim (noTop (fsuc b) g)
    φTT fzero           (fsuc (fsuc b)) (fsuc (fsuc c)) g f = funext (λ z → funext (λ _ → p b c g f))
    φTT (fsuc a)        fzero           c               g f = ⊥-elim f
    φTT (fsuc a)        (fsuc b)        fzero           g f = ⊥-elim g
    φTT (fsuc fzero)    (fsuc fzero)    (fsuc c)        g f = ⊥-elim (noTop fzero f)
    φTT (fsuc fzero)    (fsuc (fsuc b)) (fsuc fzero)    g f = ⊥-elim (noTop (fsuc b) g)
    φTT (fsuc fzero)    (fsuc (fsuc b)) (fsuc (fsuc c)) g f = funext (λ z → funext (λ _ → pu b c g f))
    φTT (fsuc (fsuc a)) (fsuc fzero)    c               g f = ⊥-elim (noTop (fsuc a) f)
    φTT (fsuc (fsuc a)) (fsuc (fsuc b)) (fsuc fzero)    g f = ⊥-elim (noTop (fsuc b) g)
    φTT (fsuc (fsuc a)) (fsuc (fsuc b)) (fsuc (fsuc c)) g f = φ a b c g f

    -- the Cayley side's base point, and the model's telescope of pointwise
    -- cells split by root at the top.
    module BTT = Base (Ob (suc (suc M))) Grθ Grθ-comp QTT
    module OG  = ATT.Over Grθ Grθ-comp Grθ-isSet δGrθ (noLongGrθ (suc (suc M)) (<-suc (suc (suc M))))

    gTT : BTT.G (suc (suc k))
    gTT = OG.γδ , ITT.strictΓ ⊤ QTT , ITT.strictω ⊤ QTT tt

    module TTT = Tele (Ob (suc (suc M))) Grθ Grθ-comp QTT FTT φTT finDec fzero
