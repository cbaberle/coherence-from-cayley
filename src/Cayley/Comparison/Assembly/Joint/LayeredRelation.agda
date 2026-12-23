{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- At the joint, the data through a triangle form a relation with a single
-- layer over the cones of [2]; and the statement of (C) there.
--
-- The cones are those of Assembly.Degrees01's S₁, over the explicit data
-- Data₁, and the big data are those of Joint.Peeling.
--
--   nJ, thEJ, coneN   DependentSide.Tower's numeral ⌈ n ⌉ against the cone's
--                     top degree num 3 h (as Assembly.ConeStepBase.CSA
--                     spells it), and the faces and S₁'s cones along it
--                     (transports);
--   D                 Joint.Split's DS at the cone transported to [m]:
--                     the layer-0 paths q and the ⊤⊤-model's level-0
--                     part Θ at the cone of the label x (Ftx x, φtx x);
--   TL, lay           one layer: S₁'s cone over [2] itself;
--   R, K              the relation at a cone z of [2]: BS at the Cayley-side
--                     form of z (Joint.LowerCone.cEm⁻¹ at m = 2, opaque as
--                     Joint.Split.RT), so D θ c x is R θ c at x's cone up to
--                     cEm's round trip (dE, in Joint.Main; pC-β: x's cone is
--                     cEm at Ftx x, φtx x, by refl);
--   CJ                (C): an element of R at the cone corresponding to
--                     DependentSide.Tower's restriction of c, through the
--                     comparison built so far (Assembly.Degrees01's T₂).
--
-- One layer suffices: (H1) is then the contractibility of the whole
-- (Joint.FaceModel.H1J), which the layered form would imply.
------------------------------------------------------------------------

module Cayley.Comparison.Assembly.Joint.LayeredRelation where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences using (trE)
open import Cayley.Comparison.DependentSide.Thinnings using (Th ; _⊙_)
import Cayley.Correctness.Translation.Words as W
import Cayley.Comparison.DependentSide.Tower as DepN
open DepN using (ℕᵉ ; zero ; suc ; ⌈_⌉ ; Thᵉ ; res)
open import Cayley.Comparison.DependentSide.ThinningProducts using (⌜_⌝)
open import Cayley.Comparison.Assembly.Interface using (StepP ; module StepS ; _≤ᵉ_ ; ≤r ; ≤s ; ≤p ; CSᵀ ; e< ; eSk)
open import Cayley.Comparison.Assembly.Degrees01 using (T₂ ; S₁ ; Data₁)
open import Cayley.Comparison.Assembly.Joint.Peeling using (P₂A)
open import Cayley.Comparison.Assembly.TowerHypotheses using (dim ; HypP)
import Cayley.Comparison.Assembly.Joint.Tower as Tw
open import Cayley.Comparison.Assembly.ConeStepBase using (num ; ltA)
import Cayley.Comparison.CayleySide.Main as CayleySide
import Cayley.Comparison.Assembly.PeelingHypotheses as H
import Cayley.Comparison.Assembly.Joint.Split as JS
open import Cayley.Comparison.DependentSide.Layers using (Tel ; Pt ; RelT)
open import Cayley.Comparison.Assembly.Peeling using (Σ⊤)

-- the Cayley side's degree-2 data (Joint.Tower.Cj zero).
C₂ : Set₁
C₂ = CayleySide.Dataᴾ W.zero (CayleySide.γδ W.zero)

-- The big data at the cone of an index proof, as Assembly.ConeStepBase.CSA spells
-- its top degree and proof.
module AD (L' : C₂) (n : ℕᵉ) (h : suc (dim W.zero) ≤ᵉ n) =
  JS.AtData (num (suc (H.M W.zero)) h) (ltA W.zero h) (fst L') (fst (snd L')) (fst (snd (snd L')))

------------------------------------------------------------------------
-- DependentSide.Tower's numeral against the cone's top degree.

nJ : {n : ℕᵉ} (h : suc (dim W.zero) ≤ᵉ n) → ⌈ n ⌉ ≡ num (suc (H.M W.zero)) h
nJ ≤r     = refl
nJ (≤s h) = ap suc (nJ h)

thEJ : (n : ℕᵉ) (h : suc (dim W.zero) ≤ᵉ n)
     → Th (suc (suc (suc zero))) (suc ⌈ n ⌉) ≃ Th (suc (suc (suc zero))) (suc (num (suc (H.M W.zero)) h))
thEJ n h = trE (λ j → Th (suc (suc (suc zero))) (suc j)) (nJ h)

-- S₁'s cones over [j], at the lower data of L'.
ConeF : C₂ → ℕ → Set
ConeF L' j = Σ (Th 1 (suc j) → fst (StepP.pL P₂A L')) (λ v →
               (θ : Th 2 (suc j)) → Σ (fst (snd (StepP.pL P₂A L'))) (λ s →
                 (σ : Th 1 2) → snd (snd (StepP.pL P₂A L')) s σ ≡ v (θ ⊙ σ)))

coneN : (L' : C₂) (n : ℕᵉ) (h : suc (dim W.zero) ≤ᵉ n)
      → StepS.CS' S₁ (StepP.pL P₂A L') n (≤p h) ≃ AD.TC.ConeS₁ L' n h
coneN L' n h = trE (ConeF L') (nJ h)

------------------------------------------------------------------------
-- The data through a face θ of [n] of dimension 2 with label x, over
-- S₁'s cone c.

D : (L' : C₂) (n : ℕᵉ) (h : suc (dim W.zero) ≤ᵉ n) → Th (suc (suc (suc zero))) (suc ⌈ n ⌉)
  → StepS.CS' S₁ (StepP.pL P₂A L') n (≤p h) → StepP.pX P₂A L' → Set
D L' n h θ c x = AD.DS L' n h (fst (coneN L' n h) c) (fst (thEJ n h) θ) x

------------------------------------------------------------------------
-- One layer, and the relation.

TL : (L : Data₁) → Tel (suc zero)
TL L = CSᵀ (dim W.zero) T₂ L (dim W.zero) ≤r , (λ _ → tt₁)

lay : (L : Data₁) → CSᵀ (dim W.zero) T₂ L (dim W.zero) ≤r ≃ Pt (suc zero) (TL L)
lay L = ≃-sym Σ⊤

-- The relation at a cone z of [2]: the data through θ at z's stage-A
-- form (spelled as D is, through Joint.Split's BS).
R : (L' : C₂) (n : ℕᵉ) (h : suc (dim W.zero) ≤ᵉ n) → Th (suc (suc (suc zero))) (suc ⌈ n ⌉)
  → StepS.CS' S₁ (StepP.pL P₂A L') n (≤p h) → CSᵀ (dim W.zero) T₂ (StepP.pL P₂A L') (dim W.zero) ≤r → Set
R L' n h θ c z = AD.BS L' n h (fst (coneN L' n h) c) (fst (thEJ n h) θ) (fst (AD.RT2.toA L' n h) z)

K : (L' : C₂) (n : ℕᵉ) (h : suc (dim W.zero) ≤ᵉ n) → Th (suc (suc (suc zero))) (suc ⌈ n ⌉)
  → StepS.CS' S₁ (StepP.pL P₂A L') n (≤p h) → RelT (suc zero) (TL (StepP.pL P₂A L'))
K L' n h θ c = R L' n h θ c , (λ _ _ → tt₁)

-- D is R at the cone of the label, up to cEm's round trip (RT.toA-β):
-- the cone of x (P₂A's pC) is cEm at the values of the face maps at x,
-- on the nose.
pC-β : (L' : C₂) (n : ℕᵉ) (h : suc (dim W.zero) ≤ᵉ n) (x : StepP.pX P₂A L')
     → StepP.pC P₂A L' x ≡ fst (AD.T2.cEm L' n h) (AD.Ftx L' n h x , AD.φtx L' n h x)
pC-β L' n h x = refl

------------------------------------------------------------------------
-- (C): a reflexivity element of the relation at the cone corresponding
-- to DependentSide.Tower's restriction of c along θ, through the comparison
-- built so far (Assembly.Degrees01's tower T₂), as
-- Assembly.Interface.StepS.centre states it over the tower's prefix T₂ ,ᵉ
-- P₂J.  It mentions hP only through P₂J's spelling (P₂J does not depend on
-- hP): stated over P₂A instead, the centre compared the two spellings of the
-- restriction c₀ by evaluating them, past 13 GB.

CJ : ((j : W.ℕᵉ) → HypP j) → SSet₁
CJ hP = (L' : C₂) (n : ℕᵉ) (h : suc (dim W.zero) ≤ᵉ n) (θ : Thᵉ (suc (dim W.zero)) (suc n))
        (c : CSᵀ (dim W.zero) T₂ (StepP.pL (Tw.P₂J hP) L') n (≤p h))
      → R L' n h ⌜ θ ⌝ c
          (inv (eSk (dim W.zero) T₂ (StepP.pL (Tw.P₂J hP) L') (dim W.zero) ≤r)
               (res (dim W.zero) (fst (e< (dim W.zero) T₂) (StepP.pL (Tw.P₂J hP) L')) θ
                    (fst (eSk (dim W.zero) T₂ (StepP.pL (Tw.P₂J hP) L') n (≤p h)) c)))
