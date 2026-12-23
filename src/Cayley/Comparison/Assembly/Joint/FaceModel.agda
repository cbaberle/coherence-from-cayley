{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- The model at a triangle face θ of a cone, for lower data in degrees at
-- most 1: the data through θ, and the statement of (H1) at the joint.
--
-- It is the ⊤⊤-model of Assembly.FaceModels over Gr|θ (Assembly.FaceGraphs 1
-- n θ), at M = 1, which that module does not cover.  Its base point is the
-- one of the Cayley side at level 1 (CayleySide.Main (suc zero)'s Over at
-- Gr|θ, with objects Ob 3), the level of the joint's cones (g⊤ of
-- Assembly.Cones zero).
--
--   t, p    the labels of the vertices and edges of [n] and their paths
--           (TopModel 1 n's Ftop, φtop: the cone c in Cayley-side form);
--   u, pu   the labels of the faces of θ and their paths (TopModel 1 2's
--           Ftop, φtop: the cone of θ's label);
--   q       paths from the labels of c at the faces of θ to u.
--
-- The joint's cones have only level-0 cells, and every top-rooted word
-- of length 3 passes through the second object, so the data through θ
-- is the level-0 top part through ι:
--
--   Θ t p u pu q = S2.Top2 zero gTT tt      (opaque: compared by name)
--
-- (Assembly.SecondObject at top fzero, second object fsuc fzero).  At level
-- 0 its leaves are CayleySide.PointwiseSquare.Sq: squares relating q, pu,
-- p, and the face maps over Gr|θ's source associator.  The hypotheses that
-- read Θ are stated over it by name.
------------------------------------------------------------------------

module Cayley.Comparison.Assembly.Joint.FaceModel where

open import Cayley.Foundations.Prelude
open import Cayley.Instances.SemiSimplicialTypes using (_<_ ; z<s ; s<s ; fzero ; fsuc ; Δ₊ ; Δ₊-comp)
open import Cayley.Comparison.CayleySide.TruncatedData using (Ob)
import Cayley.Comparison.CayleySide.TruncatedTypes as SL
import Cayley.Recursion.Step as RCo
import Cayley.Correctness.Induction.Interface as Interface
import Cayley.Correctness.NormalForms.Main as NC
open import Cayley.Correctness.Induction.Assembly NC.nfi using (allP ; base)
import Cayley.Correctness.Main as SM
open import Cayley.Correctness.Translation.Words using (zero ; suc)
import Cayley.Comparison.CayleySide.Main as CayleySide
import Cayley.Comparison.Assembly.ConeGraphs as ConeGraphs
import Cayley.Comparison.Assembly.FaceGraphs as FaceGraphs
open import Cayley.Comparison.Assembly.PeelingInstance using (module Base ; finDec)
open import Cayley.Comparison.Assembly.SecondObject using (module Sec)

-- The lower degree.
M : ℕ
M = suc zero

module ATT = CayleySide (suc zero)

module SPT = Interface (Ob (suc (suc M))) NC.nfi
module ITT = SPT.P (allP base SM.step (suc zero) (Ob (suc (suc M))))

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

  -- The values (as Assembly.FaceModels.AtTheta).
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

    -- the Cayley side's base point at level 1, and the second-object split.
    module BTT = Base (Ob (suc (suc M))) Grθ Grθ-comp QTT
    module OG  = ATT.Over Grθ Grθ-comp Grθ-isSet δGrθ (noLongGrθ (suc (suc M)) (<-suc (suc (suc M))))

    gTT : BTT.G (suc zero)
    gTT = OG.γδ , ITT.strictΓ ⊤ QTT , ITT.strictω ⊤ QTT tt

    module S2 = Sec (Ob (suc (suc M))) Grθ Grθ-comp QTT FTT φTT finDec fzero (fsuc fzero)

    -- The data through θ: the level-0 top-rooted words through ι.
    opaque
      Θ : Set
      Θ = S2.Top2 zero gTT tt

  -- By name, over the values.
  ΘJ : (t : Lab) (p : LabP t) (u : LabT) (pu : LabTP u) → Qθ t u → Set
  ΘJ t p u pu q = AtValues.Θ t p u pu q

  -- The data through θ over the values of the cone of θ's label.
  BJ : (t : Lab) (p : LabP t) → Σ LabT LabTP → Set
  BJ t p up = Σ (Qθ t (fst up)) (λ q → ΘJ t p (fst up) (snd up) q)

------------------------------------------------------------------------
-- (H1) at level 0: over the labels t, p of the vertices and edges of
-- [n], the cone of θ's label (u, pu) with the data through θ (q, Θ) is
-- contractible (its centre: u the restriction of t along θ, q refl).

H1J : Set₁
H1J = (n : ℕ) (θ : Δ₊ (suc M) n) (X : Ob M → Set)
      (F : (a b : Ob M) → SL.Δ≤ M a b → RCo.Fam (Ob M) (λ a _ → X a) a b)
      (φ : (a b c : Ob M) (g : SL.Δ≤ M b c) (f : SL.Δ≤ M a b)
         → F a c (SL.Δ≤-comp M a b c g f) ≡ RCo.famcomp (Ob M) (λ a _ → X a) a b c (F b c g) (F a b f))
      (t : AtTheta.Lab n θ X F φ) (p : AtTheta.LabP n θ X F φ t)
    → isContr (Σ (Σ (AtTheta.LabT n θ X F φ) (AtTheta.LabTP n θ X F φ)) (AtTheta.BJ n θ X F φ t p))
