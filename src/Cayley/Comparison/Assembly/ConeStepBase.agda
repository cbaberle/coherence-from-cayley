{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- The setting for one step of the induction: the cones at each level, their
-- (R1), and the data through a face.
--
-- The step is at Assembly.Interface's dimension K (DependentSide.Tower's ℕᵉ)
-- and the Cayley side's level j, with lower degree M = H.M j, and ⌈ K ⌉ = M
-- + 1 given as eK.
--
--   num, ltA  the inner top degree of the cone at an index proof h : K ≤ᵉ n
--             (≤r ↦ M + 1, with Assembly.PeelingHypotheses's proof);
--   R1N, ρat  (R1) for the cones: the tower's HypP at ≤r, R1N above;
--   CSA, cvA  the cones at level i, and their comparison with the cone of
--             the first peel (Joint.Tower.Cv), through a transport along
--             refl (≃-refl: over 150 s);
--   Lvl       at level j, over the tower's StepP (Joint.Tower.PK, with
--             CS = CSA j and cv = cvA j on the nose): the cones CS' one
--             dimension up; At: the bridges λs, ρu, μx from
--             Assembly.PeelingStep's spelling to Assembly.ConeSplit's, along
--             refl, and SplitH, Assembly.ConeSplit's hypotheses at one big
--             cone, as a Σ; Asm.AtA: coneE, thE (the ℕᵉ coercion), and D.
--             The split itself is in Assembly.ConeStep.
--
-- Every argument of a cone or (R1) type is spelled exactly as the type it
-- meets spells it: a mismatch in any argument (CayleySide.Main.N j against
-- Assembly.PeelingHypotheses.M j, num h ≤r against suc M, an unsolved
-- implicit) made the checker unfold the cones, for minutes or past 16 GB.
------------------------------------------------------------------------

open import Cayley.Correctness.Translation.Words using (ℕᵉ ; suc)

module Cayley.Comparison.Assembly.ConeStepBase where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences using (trE)
open import Cayley.Instances.SemiSimplicialTypes using (_<_ ; z<s ; s<s ; fzero)
open import Cayley.Instances.SimplexStructure using (<-isProp)
open import Cayley.Comparison.DependentSide.Thinnings using (Th)
import Cayley.Comparison.DependentSide.Tower as DepN
open DepN using (suc)
open import Cayley.Comparison.Assembly.Interface using (StepP ; _≤ᵉ_ ; ≤r ; ≤s ; ≤p)
import Cayley.Comparison.CayleySide.Main as CayleySide
import Cayley.Comparison.Assembly.PeelingHypotheses as H
import Cayley.Comparison.Assembly.PeelingStep as PSt
import Cayley.Comparison.Assembly.PeelingStepInstance as PIn
import Cayley.Comparison.Assembly.ConePeeling as ConePeeling
import Cayley.Comparison.Assembly.ConeSplit as ConeSplit
open import Cayley.Comparison.Assembly.TowerHypotheses using (HypP ; hρ ; hρB ; hr2)

------------------------------------------------------------------------
-- The inner top degree at an index proof.

num : (b : ℕ) {k n : DepN.ℕᵉ} → k ≤ᵉ n → ℕ
num b ≤r     = b
num b (≤s h) = suc (num b h)

<-step : {m n : ℕ} → m < n → m < suc n
<-step z<s     = z<s
<-step (s<s p) = s<s (<-step p)

-- The two spellings of the degree of the small cone in B2.
numP : (m : ℕ) {k n : DepN.ℕᵉ} (h : suc k ≤ᵉ n) → num (suc m) (≤p h) ≡ num (suc (suc m)) h
numP m ≤r     = refl
numP m (≤s h) = ap suc (numP m h)

-- DependentSide.Tower's numeral of n against the Cayley side's.
nP : (m : ℕ) {k : DepN.ℕᵉ} → DepN.⌈ k ⌉ ≡ suc m → {n : DepN.ℕᵉ} (h : suc k ≤ᵉ n) → DepN.⌈ n ⌉ ≡ num (suc (suc m)) h
nP m eK ≤r     = ap suc eK
nP m eK (≤s h) = ap suc (nP m eK h)

ThE : {a a' b b' : ℕ} → a ≡ a' → b ≡ b' → Th a b ≃ Th a' b'
ThE refl refl = ≃-refl

pairLt : {m a b : ℕ} (p : a ≡ b) (x : m < a) (y : m < b) → _≡_ {A = Σ ℕ (λ c → m < c)} (a , x) (b , y)
pairLt refl x y = ap (λ z → _ , z) (<-isProp x y)

------------------------------------------------------------------------
-- (R1) for the cones at index i, at every top degree, and the cones.
-- Spelled as Assembly.PeelingHypotheses spells them (its M, its copy of
-- Assembly.Cones): with CayleySide.Main.N i for H.M i, ρ1 ran for minutes.

R1N : ℕᵉ → Set₁
R1N i = (n : ℕ) (hn : H.M i < n) (Xs : H.Sp.ObS i → Set) (Fs : H.Sp.SmallF i Xs) (φs : H.Sp.Smallφ i Xs Fs)
        (t : H.CN.AtL.Ftop i n hn Xs Fs φs) (p : H.CN.AtL.φtop i n hn Xs Fs φs t)
      → H.CN.AtL.AtTop.R1c i n hn Xs Fs φs t p

-- The cells of L in Assembly.Cones's spelling, at a variable level (at suc j
-- the comparison with CayleySide.Main's spelling ran past 8 GB).
cellsC : (i : ℕᵉ) (L : CayleySide.Dataᴾ i (CayleySide.γδ i)) (m : ℕ) (hm : H.M i < m)
       → H.CN.AtL.TS.Pc i m hm (fst L) (fst (snd L)) (fst (snd (snd L))) i (H.CN.AtL.gs i m hm (fst L) (fst (snd L)) (fst (snd (snd L))))
cellsC i L m hm = snd (snd (snd L))

-- The cone at a top degree m, at lower data L, with (R1) r.
ConeR : (i : ℕᵉ) (L : CayleySide.Dataᴾ i (CayleySide.γδ i)) (m : ℕ) (hm : H.M i < m)
      → ((t : H.CN.AtL.Ftop i m hm (fst L) (fst (snd L)) (fst (snd (snd L))))
         (p : H.CN.AtL.φtop i m hm (fst L) (fst (snd L)) (fst (snd (snd L))) t)
         → H.CN.AtL.AtTop.R1c i m hm (fst L) (fst (snd L)) (fst (snd (snd L))) t p)
      → Set
ConeR i L m hm r = H.CN.AtL.Cone i m hm (fst L) (fst (snd L)) (fst (snd (snd L))) r (cellsC i L m hm)

-- The proof of M < num h; at ≤r Assembly.PeelingHypotheses's (H.Mo.<-suc), as
-- ConeA spells it.
ltA : (i : ℕᵉ) {k n : DepN.ℕᵉ} (h : k ≤ᵉ n) → H.M i < num (suc (H.M i)) h
ltA i ≤r     = H.Mo.<-suc i (H.M i)
ltA i (≤s h) = <-step (ltA i h)

-- (R1) at the cone of an index proof: the first peel's (the tower's HypP) at
-- ≤r, R1N above.  At ≤r carried along refl over the top data, so that only
-- the top degree and its proof are compared.
module _ (i : ℕᵉ) (Xs : H.Sp.ObS i → Set) (Fs : H.Sp.SmallF i Xs) (φs : H.Sp.Smallφ i Xs Fs) where
  TP : Set
  TP = Σ ℕ (λ m → Σ (H.M i < m) (λ hm → Σ (H.CN.AtL.Ftop i m hm Xs Fs φs) (λ t → H.CN.AtL.φtop i m hm Xs Fs φs t)))

  R1P : TP → Set
  R1P (m , hm , t , p) = H.CN.AtL.AtTop.R1c i m hm Xs Fs φs t p

ρat : (i : ℕᵉ) → H.R1cone i → R1N i → {k n : DepN.ℕᵉ} (h : k ≤ᵉ n)
      (Xs : H.Sp.ObS i → Set) (Fs : H.Sp.SmallF i Xs) (φs : H.Sp.Smallφ i Xs Fs)
      (t : H.CN.AtL.Ftop i (num (suc (H.M i)) h) (ltA i h) Xs Fs φs) (p : H.CN.AtL.φtop i (num (suc (H.M i)) h) (ltA i h) Xs Fs φs t)
    → H.CN.AtL.AtTop.R1c i (num (suc (H.M i)) h) (ltA i h) Xs Fs φs t p
ρat i ρ ρN {k} ≤r Xs Fs φs t p =
  tr (R1P i Xs Fs φs) {x = suc (H.M i) , H.Mo.<-suc i (H.M i) , t , p} {y = num (suc (H.M i)) {k} ≤r , ltA i {k} ≤r , t , p}
     refl (ρ Xs Fs φs t p)
ρat i ρ ρN (≤s h) Xs Fs φs t p = ρN (num (suc (H.M i)) (≤s h)) (ltA i (≤s h)) Xs Fs φs t p

-- The cones at index i, at an index proof h : k ≤ᵉ n.
CSA : (i : ℕᵉ) → H.R1cone i → R1N i → CayleySide.Dataᴾ i (CayleySide.γδ i) → {k n : DepN.ℕᵉ} → k ≤ᵉ n → Set
CSA i ρ ρN L h = ConeR i L (num (suc (H.M i)) h) (ltA i h) (ρat i ρ ρN h (fst L) (fst (snd L)) (fst (snd (snd L))))

-- The first peel's cone (Assembly.PeelingStep.ConeA) is CSA at ≤r: on the
-- nose, but stated through a transport along refl, so that the cones'
-- arguments are compared rather than the cones (≃-refl unfolded both: over
-- 150 s).
cvA : (i : ℕᵉ) (ρ : H.R1cone i) (ρN : R1N i) {k : DepN.ℕᵉ} (ρB : H.R1big i) (r2 : H.R2big i ρ ρB)
      (L : CayleySide.Dataᴾ i (CayleySide.γδ i)) → PSt.ConeA i ρ ρB r2 L ≃ CSA i ρ ρN L {k} ≤r
cvA i ρ ρN {k} ρB r2 L =
  trE (λ (w : Σ (Σ ℕ (λ m → H.M i < m)) (λ mh →
                (t : H.CN.AtL.Ftop i (fst mh) (snd mh) (fst L) (fst (snd L)) (fst (snd (snd L))))
                (p : H.CN.AtL.φtop i (fst mh) (snd mh) (fst L) (fst (snd L)) (fst (snd (snd L))) t)
              → H.CN.AtL.AtTop.R1c i (fst mh) (snd mh) (fst L) (fst (snd L)) (fst (snd (snd L))) t p))
        → ConeR i L (fst (fst w)) (snd (fst w)) (snd w))
      {x = (suc (H.M i) , H.Mo.<-suc i (H.M i)) , ρ (fst L) (fst (snd L)) (fst (snd (snd L)))}
      {y = (num (suc (H.M i)) {k} ≤r , ltA i {k} ≤r) , ρat i ρ ρN {k} ≤r (fst L) (fst (snd L)) (fst (snd (snd L)))}
      refl

-- At ≤p h, ρat is R1N (both cases by refl).
ρp : (i : ℕᵉ) (ρ : H.R1cone i) (ρN : R1N i) {k n : DepN.ℕᵉ} (h : suc k ≤ᵉ n)
     (Xs : H.Sp.ObS i → Set) (Fs : H.Sp.SmallF i Xs) (φs : H.Sp.Smallφ i Xs Fs)
   → _≡_ {A = (t : H.CN.AtL.Ftop i (num (suc (H.M i)) (≤p h)) (ltA i (≤p h)) Xs Fs φs)
               (p : H.CN.AtL.φtop i (num (suc (H.M i)) (≤p h)) (ltA i (≤p h)) Xs Fs φs t)
             → H.CN.AtL.AtTop.R1c i (num (suc (H.M i)) (≤p h)) (ltA i (≤p h)) Xs Fs φs t p}
         (ρat i ρ ρN (≤p h) Xs Fs φs) (ρN (num (suc (H.M i)) (≤p h)) (ltA i (≤p h)) Xs Fs φs)
ρp i ρ ρN ≤r     Xs Fs φs = refl
ρp i ρ ρN (≤s h) Xs Fs φs = refl

------------------------------------------------------------------------
-- The stage-A StepS at level j (lower degree M = H.M j), at the core's
-- dimension K, over the tower's StepP (Joint.Tower.PK: the peel of
-- Assembly.PeelingStepInstance.stepP at the cones CS of the step below and
-- its cv).  CS is CSA j and cv is cvA j on the nose: the split reads the
-- labels of the cones of the top simplices through pC, so they must compute.

module Lvl (j : ℕᵉ) (hp : HypP j) (ρN : R1N j) (ρ₊ : H.R1cone (suc j)) (ρN₊ : R1N (suc j))
           (K : DepN.ℕᵉ) (eK : DepN.⌈ K ⌉ ≡ suc (H.M j)) where

  -- The cones of dimension < K (the step below's CS', on the nose), and
  -- the first peel's cv (the step below's cv₊).
  CS : CayleySide.Dataᴾ j (CayleySide.γδ j) → (n : DepN.ℕᵉ) → K ≤ᵉ n → Set
  CS L n h = CSA j (hρ hp) ρN L h

  cv : (L : CayleySide.Dataᴾ j (CayleySide.γδ j)) → PSt.ConeA j (hρ hp) (hρB hp) (hr2 hp) L ≃ CS L K ≤r
  cv L = cvA j (hρ hp) ρN {K} (hρB hp) (hr2 hp) L

  P : StepP K (CayleySide.Dataᴾ j (CayleySide.γδ j)) CS
  P = record { C' = CayleySide.Dataᴾ (suc j) (CayleySide.γδ (suc j))
             ; peel = StepP.peel (PIn.stepP j (hρ hp) (hρB hp) (hr2 hp) K CS cv) }

  open StepP P using (C' ; pL ; pX ; pC) public

  hM : H.M j < suc (H.M j)
  hM = H.Mo.<-suc j (H.M j)

  -- The cones of dimension ≤ K.
  CS' : C' → (n : DepN.ℕᵉ) → suc K ≤ᵉ n → Set
  CS' L' n h = CSA (suc j) ρ₊ ρN₊ L' h

  module At (n : DepN.ℕᵉ) (h : suc K ≤ᵉ n) (L' : C') where

    module B2 = ConePeeling.AtData j (num (suc (H.M (suc j))) h) (ltA (suc j) h) (fst L') (fst (snd L')) (fst (snd (snd L'))) hM
    module D0 = ConeSplit.AtD j (num (suc (H.M (suc j))) h) (ltA (suc j) h) (fst L') (fst (snd L')) (fst (snd (snd L'))) hM

    -- The small data and cells, as the first peel reads them and as
    -- Assembly.ConeSplit spells them, carried over along refl.
    Low : (m' : ℕ) → H.M j < m' → Set₁
    Low m' hm = Σ (H.Sp.ObS j → Set) (λ X → Σ (H.Sp.SmallF j X) (λ F → Σ (H.Sp.Smallφ j X F) (λ φ →
                  H.CN.AtL.TS.Pc j m' hm X F φ j (H.CN.AtL.gs j m' hm X F φ))))

    lowP : (m' : ℕ) (hm : H.M j < m') → Low m' hm
    lowP m' hm = fst (pL L') , fst (snd (pL L')) , fst (snd (snd (pL L'))) , cellsC j (pL L') m' hm

    λs : B2.Sm.TS.Pc j B2.Sm.gs
    λs = tr (λ d → H.CN.AtL.TS.Pc j (num (suc (H.M (suc j))) h) B2.hn (fst d) (fst (snd d)) (fst (snd (snd d))) j
                     (H.CN.AtL.gs j (num (suc (H.M (suc j))) h) B2.hn (fst d) (fst (snd d)) (fst (snd (snd d)))))
            {x = lowP (num (suc (H.M (suc j))) h) B2.hn} {y = B2.X , B2.F , B2.φ , cellsC j (pL L') (num (suc (H.M (suc j))) h) B2.hn}
            refl (cellsC j (pL L') (num (suc (H.M (suc j))) h) B2.hn)

    -- The cone of a top simplex x, at its labels.
    Tx : Set₁
    Tx = Σ ℕ (λ m' → Σ (H.M j < m') (λ hm → Σ (Low m' hm) (λ d →
           Σ (H.CN.AtL.Ftop j m' hm (fst d) (fst (snd d)) (fst (snd (snd d)))) (λ t →
             Σ (H.CN.AtL.φtop j m' hm (fst d) (fst (snd d)) (fst (snd (snd d))) t) (λ p →
               H.CN.AtL.AtTop.R1c j m' hm (fst d) (fst (snd d)) (fst (snd (snd d))) t p)))))

    Pμ : Tx → Set
    Pμ (m' , hm , (X , F , φ , λ') , t , p , r) = H.CN.AtL.AtTop.Cells j m' hm X F φ t p r λ'

    -- The first peel's (R1) at the cone of x (the tower's HypP), in
    -- Assembly.ConePeeling's spelling.
    ρu : (x : fst L' fzero) → B2.U.R1c x
    ρu x = tr (R1P j B2.X B2.F B2.φ) {x = suc (H.M j) , H.Mo.<-suc j (H.M j) , B2.Ftx x , B2.φtx x}
              {y = suc (ConePeeling.M j) , hM , B2.Ftx x , B2.φtx x} refl (hρ hp B2.X B2.F B2.φ (B2.Ftx x) (B2.φtx x))

    -- The first peel's cone of x.
    cx : (x : fst L' fzero) → CSA j (hρ hp) ρN (pL L') {K} ≤r
    cx x = pC L' x

    μx : (x : fst L' fzero) → B2.U.Cells x (ρu x) λs
    μx x = tr Pμ {x = num (suc (H.M j)) {K} ≤r , ltA j {K} ≤r , lowP (num (suc (H.M j)) {K} ≤r) (ltA j {K} ≤r)
                     , fst (cx x) , fst (snd (cx x))
                     , ρat j (hρ hp) ρN {K} ≤r (fst (pL L')) (fst (snd (pL L'))) (fst (snd (snd (pL L')))) (fst (cx x)) (fst (snd (cx x)))}
                 {y = suc (ConePeeling.M j) , hM , (B2.X , B2.F , B2.φ , λs) , B2.Ftx x , B2.φtx x , ρu x}
                 refl (snd (snd (cx x)))

    module I = D0.In (cellsC (suc j) L' (num (suc (H.M (suc j))) h) (ltA (suc j) h)) λs (ρN (num (suc (H.M (suc j))) h) B2.hn B2.X B2.F B2.φ)
                     (ρat (suc j) ρ₊ ρN₊ h (fst L') (fst (snd L')) (fst (snd (snd L')))) ρu μx

    -- Assembly.ConeSplit's hypotheses at this big cone: (R1) hT … cX, (R2)
    -- g2, q2, f2 (their types named in Assembly.ConeSplit: restated here,
    -- G2–F2 ran past 16 GB). A Σ, not a record: as a record, the declaration
    -- analysed the field types past 8 GB.
    SplitH : Set
    SplitH =
      Σ I.HT (λ hT → Σ (I.H⊤T hT) (λ h⊤ → Σ (I.R⊤T hT h⊤) (λ r⊤ →
        Σ (I.Hyps1.HXT hT h⊤ r⊤) (λ hX → Σ (I.Hyps1.RXT hT h⊤ r⊤ hX) (λ rX → Σ (I.Hyps1.CXT hT h⊤ r⊤) (λ cX →
          Σ (I.Hyps1.G2T hT h⊤ r⊤ hX) (λ g2 → Σ (I.Hyps1.Q2T hT h⊤ r⊤ hX g2) (λ q2 → I.Hyps1.F2T hT h⊤ r⊤ hX rX g2 q2))))))))

  SplitHyp : SSet₁
  SplitHyp = (n : DepN.ℕᵉ) (h : suc K ≤ᵉ n) (L' : C') → At.SplitH n h L'

  ----------------------------------------------------------------------
  -- CS', D, and the split, given Assembly.ConeSplit's hypotheses.

  module Asm (sh : SplitHyp) where

    module AtA (n : DepN.ℕᵉ) (h : suc K ≤ᵉ n) (L' : C') where
      open At n h L' public
      private
        H : SplitH
        H = sh n h L'
      module H1 = I.Hyps1 (fst H) (fst (snd H)) (fst (snd (snd H)))
      module H2 = H1.Hyps2 (fst (snd (snd (snd (H))))) (fst (snd (snd (snd (snd (H)))))) (fst (snd (snd (snd (snd (snd (H))))))) (fst (snd (snd (snd (snd (snd (snd (H)))))))) (fst (snd (snd (snd (snd (snd (snd (snd (H))))))))) (snd (snd (snd (snd (snd (snd (snd (snd (H)))))))))

      -- The small cone: CS at ≤p h, against Assembly.ConeSplit's at m.
      RW : Set₁
      RW = Σ (Low (num (suc (H.M (suc j))) h) B2.hn) (λ d →
             Σ (Σ ℕ (λ m' → H.M j < m')) (λ mh →
               (t : H.CN.AtL.Ftop j (fst mh) (snd mh) (fst d) (fst (snd d)) (fst (snd (snd d))))
               (p : H.CN.AtL.φtop j (fst mh) (snd mh) (fst d) (fst (snd d)) (fst (snd (snd d))) t)
               → H.CN.AtL.AtTop.R1c j (fst mh) (snd mh) (fst d) (fst (snd d)) (fst (snd (snd d))) t p))

      RF : RW → Set
      RF (d , mh , r) = H.CN.AtL.Cone j (fst mh) (snd mh) (fst d) (fst (snd d)) (fst (snd (snd d))) r (snd (snd (snd d)))

      numB : num (suc (H.M j)) (≤p h) ≡ num (suc (H.M (suc j))) h
      numB = numP (H.M j) h

      -- Opaque: only their types are read (the split ran past 16 GB with
      -- them transparent).
      opaque
        -- The faces against the Cayley side's.
        thE : Th DepN.⌈ suc K ⌉ DepN.⌈ suc n ⌉ ≃ Th (suc (suc (ConePeeling.M j))) (suc (num (suc (H.M (suc j))) h))
        thE = ThE (ap suc eK) (ap suc (nP (H.M j) eK h))

        coneE : CS (pL L') n (≤p h) ≃ B2.Sm.Cone (ρN (num (suc (H.M (suc j))) h) B2.hn B2.X B2.F B2.φ) λs
        coneE = trE (λ r → RF (lowP (num (suc (H.M j)) (≤p h)) (ltA j (≤p h)) , (num (suc (H.M j)) (≤p h) , ltA j (≤p h)) , r)) (ρp j (hρ hp) ρN h (fst (pL L')) (fst (snd (pL L'))) (fst (snd (snd (pL L')))))
              ● trE (λ mh → RF (lowP (fst mh) (snd mh) , mh , ρN (fst mh) (snd mh) (fst (pL L')) (fst (snd (pL L'))) (fst (snd (snd (pL L'))))))
                    (pairLt numB (ltA j (≤p h)) B2.hn)
              ● trE (λ d → RF (d , ((num (suc (H.M (suc j))) h) , B2.hn) , ρN (num (suc (H.M (suc j))) h) B2.hn (fst d) (fst (snd d)) (fst (snd (snd d)))))
                    {x = lowP (num (suc (H.M (suc j))) h) B2.hn} {y = B2.X , B2.F , B2.φ , λs} refl

      -- The split (Assembly.Interface.StepS.split) is not built here from
      -- coneE and thE.  Written out as
      --   H2.splitTh ● ≃-sym (Σ-base coneE _) ● Σ-fib (λ c → Π-base thE _),
      -- it runs past 16 GB; Assembly.ConeStep builds it in three steps.
