{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- The relation of the next level splits for every datum, if it keeps labels
-- and depends on the datum only through its lower part.
--
-- The lemma of Lower.Step08 asks for a relation at every family of labels,
-- but the relation of the next level is given only at data of that level.
-- We take a datum with no labels one level further up, and move the relation
-- back.
--
-- At a State, with R(j, 1) and a relation of level j (Transfer.Step04's
-- WithR), over the next level's data C'' with its peel (pL'' L'' its lower
-- part) and:
--
--   RInv, Ric  the relation of level j+1 on the tables, with contractible
--              totals (Transfer.Step04.Up.CS₊ L'' is Tab (bOf (pL'' L'')) on
--              the nose);
--   kpT        Keep on the tables (Keep.Step01.At.LFK.KeepT's statement);
--   fac        RInv moves along any path q : pL'' L''₁ ≡ pL'' L''₂.
--
-- Then:
--
--   bE        Λ ≃ B, B the lower data with labels and their table cones
--             (peel, then toA on the cones); Tab b, OStep's tables at b;
--   L''⊥ b    a datum over b with no labels one level up (both peels'
--             inverses), πb its path back to b;
--   Rb b      RInv at L''⊥ b, moved to Tab b along πb: a relation of level
--             j+1 for ANY labels; icb, keepb from Ric and kpT;
--   Inv₁, ic₁ Rb at the family form (Σ Z Q, fst), on Lev.Next's split
--             cones through coneE' (an equivalence, EqG):
--             Lower.Step08.Poly's inputs for every family Q; keepQ, its
--             Keep;
--   rsQ       RS(j, 1) for every family (Lower.Step08.Poly.RSP.rs, coneE-ε);
--   rsX       for any labels (X, cone): famMapInv's ε (univalence);
--   rsP2      the step's RS(j, 1): rsX at the labels of pL'' L'', then fac
--             along the path q with ap bOf q ≡ πb
--             (Foundations.Equivalences.apE).
------------------------------------------------------------------------

module Cayley.Comparison.Coherence.Transfer.Step05 where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences using (Σ-base ; Σ-fib ; tr-ap ; tr-sym-cancel ; apE)
open import Cayley.Foundations.IteratedIdentity using (contr-≃)
open import Cayley.Comparison.LowDegrees.Degree2 using (famMapInv ; postE)
open import Cayley.Comparison.DependentSide.Tower
open import Cayley.Comparison.Assembly.Interface using (StepP ; Tower ; Cᵀ ; CSᵀ ; e<P ; _≤ᵉ_ ; ≤r ; ≤p ; ≡ᶠ→≡)
open import Cayley.Comparison.Coherence.Relations.Step06 using (State)
open import Cayley.Comparison.Coherence.Relations.Step01 using (fundE ; tabPath ; tabix)
import Cayley.Comparison.Coherence.Transfer.Step04 as W0
import Cayley.Comparison.Coherence.Lower.Step08 as ReR0

-- Transport in two arguments.
tr2 : {A A' : Set} (B : A → A' → Set) {a a' : A} {b b' : A'} → a ≡ a' → b ≡ b' → B a b → B a' b'
tr2 B refl refl u = u

-- Transport is injective.
trInj : {A : Set₁} (P : A → Set) {x y : A} (p : x ≡ y) {a a' : P x} → tr P p a ≡ tr P p a' → a ≡ a'
trInj P refl e = e

module At (k : ℕᵉ) (T : Tower k) (st : State k T) (P : StepP k (Cᵀ k T) (CSᵀ k T))
          (RI : W0.Route1 k (W0.AtState.CSΛ k T st P))
          (R1 : W0.R1Ty k (W0.AtState.CSΛ k T st P) (W0.AtState.restrΛ k T st P) RI)
  where

  open State st
  open StepP P using (pL ; pX) renaming (C' to Λ)
  open W0.AtState k T st P
  open WithR RI R1
  open W0.Route1 RI

  ----------------------------------------------------------------------
  -- Lower data with labels, and OStep's tables over them.

  B : Set₁
  B = Σ (Cᵀ k T) (λ L → Σ Set (λ X → X → CSt L k ≤r))

  bE : Λ ≃ B
  bE = StepP.peel P ● Σ-fib (λ L → Σ-fib (λ X → postE (toA L k ≤r)))

  Tab : B → (n : ℕᵉ) → suc k ≤ᵉ n → Set
  Tab b n h = Σ (CSt (fst b) n (≤p h)) (λ c → ΠTh (suc k) (suc n)
                (λ θ → Σ (fst (snd b)) (λ t → restrT (fst b) θ ≤r (≤p h) c ≡ snd (snd b) t)))

  labTb : (b : B) {n : ℕᵉ} {h : suc k ≤ᵉ n} → Tab b n h → Thᵉ (suc k) (suc n) → fst (snd b)
  labTb b {n} {h} y σ =
    fst (ix {suc k} {suc n} {λ θ → Σ (fst (snd b)) (λ t → restrT (fst b) θ ≤r (≤p h) (fst y) ≡ snd (snd b) t)} (snd y) σ)

  labTr : {n : ℕᵉ} {h : suc k ≤ᵉ n} (σ : Thᵉ (suc k) (suc n)) {b b' : B} (p : b ≡ b') (y : Tab b n h)
        → labTb b' (tr (λ b₁ → Tab b₁ n h) p y) σ ≡ tr (λ b₁ → fst (snd b₁)) p (labTb b y σ)
  labTr σ refl y = refl

  ----------------------------------------------------------------------
  -- Lev.Next's coneE' is an equivalence, for any labels.

  module EqG (L' : Λ) (X : Set) (cn : X → CSΛ L' k ≤r) where

    open LevAt.Next L' X cn

    fw-η : {n : ℕᵉ} (hn : k ≤ᵉ n) (θ : Thᵉ (suc k) (suc n)) (c : CSΛ L' n hn) (u : W hn θ c) → fwi hn θ c (fwf hn θ c u) ≡ u
    fw-η hn θ c (t , d) = ap (λ v → t , v) (inv-η (fundE (R1 L' θ ≤r hn c) (ic L' θ ≤r hn c) (cn t)) d)

    coneE-η : (n : ℕᵉ) (h : suc k ≤ᵉ n) (cw : C' n h) → coneE⁻ n h (coneE' n h cw) ≡ cw
    coneE-η n h (c , w) =
      ap (λ u → c , u)
         (tabPath {suc k} {suc n} {λ θ → W (≤p h) θ c}
                  (λ θ → ≡ᶠ→≡ (apᶠ (fwi (≤p h) θ c)
                                    (ix-tab {suc k} {suc n} {λ θ → Y (restrΛ L' θ ≤r (≤p h) c)}
                                            (λ θ → fwf (≤p h) θ c (ix {suc k} {suc n} {λ θ → W (≤p h) θ c} w θ)) θ))
                         ∙ fw-η (≤p h) θ c (ix {suc k} {suc n} {λ θ → W (≤p h) θ c} w θ))
          ∙ tabix {suc k} {suc n} {λ θ → W (≤p h) θ c} w)

    coneEq : (n : ℕᵉ) (h : suc k ≤ᵉ n) → C' n h ≃ Tab (pL L' , X , cn) n h
    coneEq n h = coneE' n h , qinv→isEquiv (coneE⁻ n h) (coneE-η n h) (coneE-ε n h)

    -- coneE' keeps the labels
    labC : {n : ℕᵉ} (h : suc k ≤ᵉ n) (cw : C' n h) (σ : Thᵉ (suc k) (suc n))
         → labTb (pL L' , X , cn) (coneE' n h cw) σ ≡ fst (ix {suc k} {suc n} {λ θ → W (≤p h) θ (fst cw)} (snd cw) σ)
    labC {n} h (c , w) σ =
      ≡ᶠ→≡ (apᶠ fst (ix-tab {suc k} {suc n} {λ θ → Y (restrΛ L' θ ≤r (≤p h) c)}
                            (λ θ → fwf (≤p h) θ c (ix {suc k} {suc n} {λ θ → W (≤p h) θ c} w θ)) σ))

  ----------------------------------------------------------------------
  -- Over the simplicial model at level j+1, Keep on its tables, and (P1).

  module WithRI'
    -- the next level's data, peeled (any family of label cones Zc)
    (C'' : Set₁) {Zc : Λ → Set} (peel'' : C'' ≃ Σ Λ (λ L' → Σ Set (λ X → X → Zc L')))
    -- the simplicial model at level j+1 on the tables
    -- (Coherence.Transfer.Step04.Up.CS₊ L'' is Tab (bOf (pL'' L'')) on the
    -- nose), with contractible totals
    (RInv : (L'' : C'') {m n : ℕᵉ} (ψ : Thᵉ (suc m) (suc n)) (hm : suc k ≤ᵉ m) (hn : suc k ≤ᵉ n)
          → Tab (fst bE (fst (fst peel'' L''))) n hn → Tab (fst bE (fst (fst peel'' L''))) m hm → Set)
    (Ric : (L'' : C'') {m n : ℕᵉ} (ψ : Thᵉ (suc m) (suc n)) (hm : suc k ≤ᵉ m) (hn : suc k ≤ᵉ n)
           (y : Tab (fst bE (fst (fst peel'' L''))) n hn)
         → isContr (Σ (Tab (fst bE (fst (fst peel'' L''))) m hm) (RInv L'' ψ hm hn y)))
    (kpT : (L'' : C'') {m n : ℕᵉ} (ψ : Thᵉ (suc m) (suc n)) (hm : suc k ≤ᵉ m) (hn : suc k ≤ᵉ n)
           (y : Tab (fst bE (fst (fst peel'' L''))) n hn) (y' : Tab (fst bE (fst (fst peel'' L''))) m hm)
         → RInv L'' ψ hm hn y y' → (σ : Thᵉ (suc k) (suc m))
         → labTb (fst bE (fst (fst peel'' L''))) y' σ ≡ labTb (fst bE (fst (fst peel'' L''))) y (ψ ⊙ᵉ σ))
    (fac : (L''₁ L''₂ : C'') (q : fst (fst peel'' L''₁) ≡ fst (fst peel'' L''₂)) {m n : ℕᵉ} (ψ : Thᵉ (suc m) (suc n))
           (hm : suc k ≤ᵉ m) (hn : suc k ≤ᵉ n)
           (y : Tab (fst bE (fst (fst peel'' L''₁))) n hn) (y' : Tab (fst bE (fst (fst peel'' L''₁))) m hm)
         → RInv L''₁ ψ hm hn y y'
         → RInv L''₂ ψ hm hn (tr (λ L' → Tab (fst bE L') n hn) q y) (tr (λ L' → Tab (fst bE L') m hm) q y'))
    where

    pL'' : C'' → Λ
    pL'' L'' = fst (fst peel'' L'')

    -- A datum over b with no labels one level up.
    L''⊥ : B → C''
    L''⊥ b = inv peel'' (inv bE b , ⊥ , λ ())

    πb : (b : B) → fst bE (pL'' (L''⊥ b)) ≡ b
    πb b = ap (fst bE) (ap fst (inv-ε peel'' (inv bE b , ⊥ , λ ()))) ∙ inv-ε bE b

    trB : {b b' : B} (p : b ≡ b') {n : ℕᵉ} {h : suc k ≤ᵉ n} → Tab b n h → Tab b' n h
    trB p {n} {h} = tr (λ b₁ → Tab b₁ n h) p

    -- The simplicial model at level j+1 for any labels.
    Rb : (b : B) {m n : ℕᵉ} (ψ : Thᵉ (suc m) (suc n)) (hm : suc k ≤ᵉ m) (hn : suc k ≤ᵉ n) → Tab b n hn → Tab b m hm → Set
    Rb b ψ hm hn y y' = RInv (L''⊥ b) ψ hm hn (trB (sym (πb b)) y) (trB (sym (πb b)) y')

    trBE : {b b' : B} (p : b ≡ b') (n : ℕᵉ) (h : suc k ≤ᵉ n) → Tab b n h ≃ Tab b' n h
    trBE p n h = trB p , qinv→isEquiv (trB (sym p)) (η p) (tr-sym-cancel (λ b₁ → Tab b₁ n h) p)
      where
        η : {b b' : B} (p : b ≡ b') (u : Tab b n h) → trB (sym p) (trB p u) ≡ u
        η refl u = refl

    icb : (b : B) {m n : ℕᵉ} (ψ : Thᵉ (suc m) (suc n)) (hm : suc k ≤ᵉ m) (hn : suc k ≤ᵉ n) (y : Tab b n hn)
        → isContr (Σ (Tab b m hm) (Rb b ψ hm hn y))
    icb b {m} ψ hm hn y =
      contr-≃ (Σ-base (trBE (sym (πb b)) m hm) (RInv (L''⊥ b) ψ hm hn (trB (sym (πb b)) y)))
              (Ric (L''⊥ b) ψ hm hn (trB (sym (πb b)) y))

    keepb : (b : B) {m n : ℕᵉ} (ψ : Thᵉ (suc m) (suc n)) (hm : suc k ≤ᵉ m) (hn : suc k ≤ᵉ n) (y : Tab b n hn) (y' : Tab b m hm)
          → Rb b ψ hm hn y y' → (σ : Thᵉ (suc k) (suc m)) → labTb b y' σ ≡ labTb b y (ψ ⊙ᵉ σ)
    keepb b ψ hm hn y y' r σ =
      trInj (λ b₁ → fst (snd b₁)) (sym (πb b))
        (sym (labTr σ (sym (πb b)) y')
         ∙ kpT (L''⊥ b) ψ hm hn (trB (sym (πb b)) y) (trB (sym (πb b)) y') r σ
         ∙ labTr (ψ ⊙ᵉ σ) (sym (πb b)) y)

    ----------------------------------------------------------------------
    -- Lower.Step08.Poly's inputs, in family form.

    Z : Λ → Set
    Z L' = CSΛ L' k ≤r

    bQ : (L' : Λ) → (Z L' → Set) → B
    bQ L' Q = pL L' , Σ (Z L') Q , (λ t → fst t)

    Inv₁ : (L' : Λ) (Q : Z L' → Set) {m n : ℕᵉ} (ψ : Thᵉ (suc m) (suc n)) (hm : suc k ≤ᵉ m) (hn : suc k ≤ᵉ n)
         → LevAt.Next.C' L' (Σ (Z L') Q) (λ t → fst t) n hn → LevAt.Next.C' L' (Σ (Z L') Q) (λ t → fst t) m hm → Set
    Inv₁ L' Q {m} {n} ψ hm hn cw x =
      Rb (bQ L' Q) ψ hm hn (LevAt.Next.coneE' L' (Σ (Z L') Q) (λ t → fst t) n hn cw)
                           (LevAt.Next.coneE' L' (Σ (Z L') Q) (λ t → fst t) m hm x)

    ic₁ : (L' : Λ) (Q : Z L' → Set) {m n : ℕᵉ} (ψ : Thᵉ (suc m) (suc n)) (hm : suc k ≤ᵉ m) (hn : suc k ≤ᵉ n)
          (cw : LevAt.Next.C' L' (Σ (Z L') Q) (λ t → fst t) n hn)
        → isContr (Σ (LevAt.Next.C' L' (Σ (Z L') Q) (λ t → fst t) m hm) (Inv₁ L' Q ψ hm hn cw))
    ic₁ L' Q {m} {n} ψ hm hn cw =
      contr-≃ (Σ-base (EqG.coneEq L' (Σ (Z L') Q) (λ t → fst t) m hm)
                      (Rb (bQ L' Q) ψ hm hn (LevAt.Next.coneE' L' (Σ (Z L') Q) (λ t → fst t) n hn cw)))
              (icb (bQ L' Q) ψ hm hn (LevAt.Next.coneE' L' (Σ (Z L') Q) (λ t → fst t) n hn cw))

    fillP : (L' : Λ) {m n : ℕᵉ} (ψ : Thᵉ (suc m) (suc n)) (σ : Thᵉ (suc k) (suc m)) (hm : k ≤ᵉ m) (hn : k ≤ᵉ n)
            {c : CSΛ L' n hn} {c' : CSΛ L' m hm} (i : Inv L' ψ hm hn c c') {z : CSΛ L' k ≤r} (d : Inv L' (ψ ⊙ᵉ σ) ≤r hn c z)
          → isContr (Σ (Inv L' σ ≤r hm c' z) (λ j → TriX L' ψ σ ≤r hm hn i j d))
    fillP L' ψ σ hm hn i d = fill L' ψ σ hm hn i d

    -- Keep at Inv₁ (Lower.Step08.Poly.Keep), from kpT.
    keepQ : {m n : ℕᵉ} (ψ : Thᵉ (suc m) (suc n)) (hm : suc k ≤ᵉ m) (hn : suc k ≤ᵉ n)
          → ReR0.Poly.Keep k (e<P k T P) CSΛ (λ L' → eT (pL L')) (λ L' → eTq (pL L')) restrΛ (λ L' → compatTᶠ (pL L'))
                           (λ L' → RTᶠ (pL L')) Inv ic TriX R1 R2 fillP Inv₁ ic₁ ψ hm hn
    keepQ ψ hm hn L' Q cw x r σ =
        sym (EqG.labC L' (Σ (Z L') Q) (λ t → fst t) hm x σ)
      ∙ keepb (bQ L' Q) ψ hm hn (LevAt.Next.coneE' L' (Σ (Z L') Q) (λ t → fst t) _ hn cw)
              (LevAt.Next.coneE' L' (Σ (Z L') Q) (λ t → fst t) _ hm x) r σ
      ∙ EqG.labC L' (Σ (Z L') Q) (λ t → fst t) hn cw (ψ ⊙ᵉ σ)

    ----------------------------------------------------------------------
    -- RS(j, 1), for every family, for any labels, and at every datum.

    -- the statement for labels w over L'
    SΣ : (L' : Λ) {m n : ℕᵉ} (ψ : Thᵉ (suc m) (suc n)) (hm : suc k ≤ᵉ m) (hn : suc k ≤ᵉ n)
       → Σ Set (λ X → X → Z L') → Set
    SΣ L' {m} {n} ψ hm hn w =
      (y : Tab (pL L' , fst w , snd w) n hn) (y' : Tab (pL L' , fst w , snd w) m hm)
      → LevAt.Next.Inv' L' (fst w) (snd w) ψ hm hn (LevAt.Next.coneE⁻ L' (fst w) (snd w) n hn y)
                                                  (LevAt.Next.coneE⁻ L' (fst w) (snd w) m hm y')
      → Rb (pL L' , fst w , snd w) ψ hm hn y y'

    rsQ : (L' : Λ) {m n : ℕᵉ} (ψ : Thᵉ (suc m) (suc n)) (hm : suc k ≤ᵉ m) (hn : suc k ≤ᵉ n) (Q : Z L' → Set)
        → SΣ L' ψ hm hn (Σ (Z L') Q , (λ t → fst t))
    rsQ L' {m} {n} ψ hm hn Q y y' p =
      tr2 (Rb (bQ L' Q) ψ hm hn)
          (LevAt.Next.coneE-ε L' (Σ (Z L') Q) (λ t → fst t) n hn y)
          (LevAt.Next.coneE-ε L' (Σ (Z L') Q) (λ t → fst t) m hm y')
          (fst (ReR0.Poly.RSP.rs k (e<P k T P) CSΛ (λ L₁ → eT (pL L₁)) (λ L₁ → eTq (pL L₁)) restrΛ (λ L₁ → compatTᶠ (pL L₁))
                                 (λ L₁ → RTᶠ (pL L₁)) Inv ic TriX R1 R2 fillP Inv₁ ic₁ ψ hm hn (keepQ ψ hm hn)
                                 L' (fst (LevAt.Next.coneE⁻ L' (Σ (Z L') Q) (λ t → fst t) n hn y)) Q
                                 (snd (LevAt.Next.coneE⁻ L' (Σ (Z L') Q) (λ t → fst t) n hn y))
                                 (LevAt.Next.coneE⁻ L' (Σ (Z L') Q) (λ t → fst t) m hm y'))
               p)

    -- any labels are a family's total space (famMapInv's ε)
    rsX : (L' : Λ) {m n : ℕᵉ} (ψ : Thᵉ (suc m) (suc n)) (hm : suc k ≤ᵉ m) (hn : suc k ≤ᵉ n) (w : Σ Set (λ X → X → Z L'))
        → SΣ L' ψ hm hn w
    rsX L' ψ hm hn w = tr (SΣ L' ψ hm hn) (inv-ε famMapInv w) (rsQ L' ψ hm hn (inv famMapInv w))

    -- (P1) along the path whose image is πb
    back : (L' : Λ) → pL'' (L''⊥ (fst bE L')) ≡ L'
    back L' = inv (apE bE) (πb (fst bE L'))

    cancel : (L' : Λ) {n : ℕᵉ} (h : suc k ≤ᵉ n) (y : Tab (fst bE L') n h)
           → tr (λ L₁ → Tab (fst bE L₁) n h) (back L') (trB (sym (πb (fst bE L'))) y) ≡ y
    cancel L' {n} h y =
        tr-ap (λ b₁ → Tab b₁ n h) (fst bE) (back L') (trB (sym (πb (fst bE L'))) y)
      ∙ ap (λ p → trB p (trB (sym (πb (fst bE L'))) y)) (inv-ε (apE bE) (πb (fst bE L')))
      ∙ tr-sym-cancel (λ b₁ → Tab b₁ n h) (πb (fst bE L')) y

    -- The step's RS(j, 1): Coherence.Transfer.Step04.Up.RSTy at C'' := StepP.C' P',
    -- pL'' := StepP.pL P', RInv := Route1.Inv RI' (stated here without
    -- Up, so that no tower is compared with T ,ᵉ P ,ᵉ S).
    RSTy' : SSet₁
    RSTy' = (L'' : C'') {m n : ℕᵉ} (ψ : Thᵉ (suc m) (suc n)) (hm : suc k ≤ᵉ m) (hn : suc k ≤ᵉ n)
            (y : Tab (fst bE (pL'' L'')) n hn) (y' : Tab (fst bE (pL'' L'')) m hm)
          → N.Inv' (pL'' L'') ψ hm hn (N.coneE⁻ (pL'' L'') n hn y) (N.coneE⁻ (pL'' L'') m hm y')
          → RInv L'' ψ hm hn y y'

    rsP2 : RSTy'
    rsP2 L'' {m} {n} ψ hm hn y y' p =
      tr2 (RInv L'' ψ hm hn) (cancel (pL'' L'') hn y) (cancel (pL'' L'') hm y')
          (fac (L''⊥ (fst bE (pL'' L''))) L'' (back (pL'' L'')) ψ hm hn
               (trB (sym (πb (fst bE (pL'' L'')))) y) (trB (sym (πb (fst bE (pL'' L'')))) y')
               (rsX (pL'' L'') ψ hm hn (pX (pL'' L'') , cone (pL'' L'')) y y' p))
