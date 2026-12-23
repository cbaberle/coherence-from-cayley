{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- SST≤ N ≃ Dep≤ N by induction on the degree, over an interface that
-- describes the Cayley side one dimension at a time.
--
-- At dimension k the induction carries two equivalences: between the Cayley
-- data of degrees < k and the dependent tower Dep< k (e), and between cones
-- over the faces of [n] and boundaries in that tower (eS).  One step has
-- three parts:
--   1. split off the simplices of dimension k from the data;
--   2. split a cone over faces of dimension ≤ k into a smaller cone and, for
--      each new face θ, a label t with the data at the chains through θ;
--   3. contract each label with its data, which leaves the dependent family
--      at the restriction of the boundary to θ (Assembly.FaceStep).
-- The hypotheses below are used in the third part.  (R1) is used earlier,
-- when Assembly.ConeStep builds the interface.
--
-- The interface at dimension k, over the Cayley data C of degrees < k,
-- its cones CS L n over the faces of [n] of dimension < k, and the
-- comparison e : C ≃ Dep< k, eS : CS L n ≃ Sk k (e L) n built so far:
--
--   StepP   the data C' of degrees ≤ k, and the first peel:
--             C' ≃ Σ (L : C). Σ X. (X → CS L k)
--   StepS   the cones CS' of dimension ≤ k, and
--             split   CS' L' n ≃ Σ (c : CS L n).
--                       Π (θ : Th (k+1) (n+1)). Σ (t : X). D θ c t
--                     (D θ c t: the data at the chains through the new
--                     face θ, with its label t);
--             lay     the cones of a k-simplex in layers
--                     (DependentSide.Layers.Pt);
--             K       the data through θ as a layered relation;
--           and three hypotheses, all at the face θ and the outer cone c:
--             ffl     (H1): at every layer of K, the value is a free face;
--             dE      (R2): the data through θ at the label t are K at the
--                     layered cone of t, so they read t only through its
--                     cone;
--             centre  (C): an element of K at the cone that corresponds to
--                     DependentSide.Tower's restriction res θ of c.
--
-- Cones are indexed by n ≥ k (an outer proof h : k ≤ᵉ n; ≤p weakens
-- suc k ≤ᵉ n to k ≤ᵉ n): the recursion uses only eSk k (pL L') n and
-- eSk k _ k, and below k the Cayley side has no cone (its graph has
-- letters into the top and no identity face).
--
-- Tower k bundles the steps below k, and TowerP k adds the data of step k
-- (StepP).  By recursion:
--
--   e<  k T : Cᵀ k T ≃ Dep< k
--   eSk k T : CSᵀ k T L n ≃ Sk k (e< L) n
--   cmp N TP : C' ≃ Dep≤ N                 (the comparison in degrees ≤ N)
--
-- The step of eSk at one dimension (Face.coneE: ΠE, then the face step at
-- every outer face) is opaque, with its lookup Face.coneE-ix: compared under
-- the tower's outer layers, the composite unfolds.  The family of ix is
-- given explicitly wherever it is applied at (suc k) (suc n): left to
-- unification it is a non-pattern problem (P (keep θ)), and the checker runs
-- out of memory.
--
-- The new top level of Dep< (k + 1) is the fibre family of the labels' cones
-- (LowDegrees.Degree2.famMapInv), so its value at a boundary is Σ t. b ≡ e
-- (cone t) judgmentally (Qf), and the face step lands in it on the nose.
-- The centre is stated with the comparison built so far, so the steps form a
-- tower (Tower).
------------------------------------------------------------------------

module Cayley.Comparison.Assembly.Interface where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences using (Σ-fib ; Σ-base ; trE ; ×-equiv)
open import Cayley.Comparison.DependentSide.Thinnings using (Th)
open import Cayley.Comparison.DependentSide.Tower
open import Cayley.Comparison.DependentSide.ThinningProducts using (⌜_⌝ ; ΠE ; ΠE-ix)
open import Cayley.Comparison.LowDegrees.Degree2 using (famMapInv ; postE)
open import Cayley.Comparison.DependentSide.Layers using (Tel ; Pt ; RelT ; Rel ; FFL)
open import Cayley.Comparison.Assembly.FaceStep using (faceAt)

------------------------------------------------------------------------
-- Outer pairs and the outer unit (the interface quantifies over outer
-- degrees, so the steps and the tower are outer types).

record Σᵉ {ℓ ℓ' : Level} (A : SSet ℓ) (B : A → SSet ℓ') : SSet (ℓ ⊔ ℓ') where
  constructor _,ᵉ_
  field
    fstᵉ : A
    sndᵉ : B fstᵉ
open Σᵉ public
infixr 4 _,ᵉ_

record ⊤ᵉ : SSet₂ where
  constructor ttᵉ

------------------------------------------------------------------------
-- Products over outer thinnings, fibrewise.

ΠTh-fib : (a b : ℕᵉ) {P P' : Thᵉ a b → Set} → ((θ : Thᵉ a b) → P θ ≃ P' θ) → ΠTh a b P ≃ ΠTh a b P'
ΠTh-fib zero    zero    e = e done
ΠTh-fib (suc a) zero    e = ≃-refl
ΠTh-fib zero    (suc b) e = ΠTh-fib zero b (λ θ → e (skip θ))
ΠTh-fib (suc a) (suc b) e =
  ×-equiv (ΠTh-fib a b (λ θ → e (keep θ))) (ΠTh-fib (suc a) b (λ θ → e (skip θ)))

-- Lookup after ΠTh-fib.
ix-ΠTh-fib : (a b : ℕᵉ) {P P' : Thᵉ a b → Set} (e : (θ : Thᵉ a b) → P θ ≃ P' θ) (p : ΠTh a b P) (θ : Thᵉ a b)
           → ix (fst (ΠTh-fib a b e) p) θ ≡ fst (e θ) (ix p θ)
ix-ΠTh-fib zero    zero    e p done     = refl
ix-ΠTh-fib zero    (suc b) e p (skip θ) = ix-ΠTh-fib zero b (λ θ → e (skip θ)) p θ
ix-ΠTh-fib (suc a) (suc b) e p (keep θ) = ix-ΠTh-fib a b (λ θ → e (keep θ)) (fst p) θ
ix-ΠTh-fib (suc a) (suc b) e p (skip θ) = ix-ΠTh-fib (suc a) b (λ θ → e (skip θ)) (snd p) θ

pairPath : {A B : Set} {a a' : A} {b b' : B} → a ≡ a' → b ≡ b' → _≡_ {A = A × B} (a , b) (a' , b')
pairPath refl refl = refl

-- Elements of ΠTh are determined by their lookups.
ΠTh-ext : (a b : ℕᵉ) {P : Thᵉ a b → Set} (p q : ΠTh a b P) → ((θ : Thᵉ a b) → ix p θ ≡ ix q θ) → p ≡ q
ΠTh-ext zero    zero    p q e = e done
ΠTh-ext (suc a) zero    p q e = refl
ΠTh-ext zero    (suc b) p q e = ΠTh-ext zero b p q (λ θ → e (skip θ))
ΠTh-ext (suc a) (suc b) p q e =
  pairPath (ΠTh-ext a b (fst p) (fst q) (λ θ → e (keep θ))) (ΠTh-ext (suc a) b (snd p) (snd q) (λ θ → e (skip θ)))

≡ᶠ→≡ : {A : Set} {x y : A} → x ≡ᶠ y → x ≡ y
≡ᶠ→≡ reflᶠ = refl

------------------------------------------------------------------------
-- Cones are indexed by n ≥ k (outer), the recursion uses only these:
-- below k, the Cayley side has no cone (its graph has letters into the
-- top and no identity face).

data _≤ᵉ_ (k : ℕᵉ) : ℕᵉ → SSet where
  ≤r : k ≤ᵉ k
  ≤s : {n : ℕᵉ} → k ≤ᵉ n → k ≤ᵉ suc n

infix 4 _≤ᵉ_

≤p : {k n : ℕᵉ} → suc k ≤ᵉ n → k ≤ᵉ n
≤p ≤r     = ≤s ≤r
≤p (≤s h) = ≤s (≤p h)

------------------------------------------------------------------------
-- The interface at dimension k.

-- The first peel: the data of degrees ≤ k over the data of degrees < k.
record StepP (k : ℕᵉ) (C : Set₁) (CS : C → (n : ℕᵉ) → k ≤ᵉ n → Set) : SSet₂ where
  field
    C'   : Set₁
    peel : C' ≃ Σ C (λ L → Σ Set (λ X → X → CS L k ≤r))

  pL : C' → C
  pL L' = fst (fst peel L')

  pX : C' → Set
  pX L' = fst (snd (fst peel L'))

  pC : (L' : C') → pX L' → CS (pL L') k ≤r
  pC L' = snd (snd (fst peel L'))

-- The second peel's Cayley side, and the face step's inputs, given the
-- comparison so far.
record StepS (k : ℕᵉ) (C : Set₁) (CS : C → (n : ℕᵉ) → k ≤ᵉ n → Set) (e : C ≃ Dep< k)
             (eS : (L : C) (n : ℕᵉ) (h : k ≤ᵉ n) → CS L n h ≃ Sk k (fst e L) n)
             (C' : Set₁) (pL : C' → C) (pX : C' → Set) (pC : (L' : C') → pX L' → CS (pL L') k ≤r) : SSet₂ where
  field
    CS'    : C' → (n : ℕᵉ) → suc k ≤ᵉ n → Set
    D      : (L' : C') (n : ℕᵉ) (h : suc k ≤ᵉ n) → Th ⌈ suc k ⌉ ⌈ suc n ⌉ → CS (pL L') n (≤p h) → pX L' → Set
    split  : (L' : C') (n : ℕᵉ) (h : suc k ≤ᵉ n)
           → CS' L' n h ≃ Σ (CS (pL L') n (≤p h)) (λ c → (θ : Th ⌈ suc k ⌉ ⌈ suc n ⌉) → Σ (pX L') (D L' n h θ c))
    nL     : C → ℕ
    TL     : (L : C) → Tel (nL L)
    lay    : (L : C) → CS L k ≤r ≃ Pt (nL L) (TL L)
    K      : (L' : C') (n : ℕᵉ) (h : suc k ≤ᵉ n) (θ : Th ⌈ suc k ⌉ ⌈ suc n ⌉) (c : CS (pL L') n (≤p h))
           → RelT (nL (pL L')) (TL (pL L'))
    -- (H1)
    ffl    : (L' : C') (n : ℕᵉ) (h : suc k ≤ᵉ n) (θ : Th ⌈ suc k ⌉ ⌈ suc n ⌉) (c : CS (pL L') n (≤p h))
           → FFL (nL (pL L')) (TL (pL L')) (K L' n h θ c)
    -- (R2)
    dE     : (L' : C') (n : ℕᵉ) (h : suc k ≤ᵉ n) (θ : Th ⌈ suc k ⌉ ⌈ suc n ⌉) (c : CS (pL L') n (≤p h)) (t : pX L')
           → D L' n h θ c t ≃ Rel (nL (pL L')) (TL (pL L')) (K L' n h θ c) (fst (lay (pL L')) (pC L' t))
    -- (C)
    centre : (L' : C') (n : ℕᵉ) (h : suc k ≤ᵉ n) (θ : Thᵉ (suc k) (suc n)) (c : CS (pL L') n (≤p h))
           → Rel (nL (pL L')) (TL (pL L')) (K L' n h ⌜ θ ⌝ c)
                 (fst (lay (pL L')) (inv (eS (pL L') k ≤r) (res k (fst e (pL L')) θ (fst (eS (pL L') n (≤p h)) c))))

------------------------------------------------------------------------
-- The face step at one face: the labels of the face with the data through it
-- are the new level's fibre at DependentSide.Tower's restriction.

module Face (k : ℕᵉ) {C : Set₁} {CS : C → (n : ℕᵉ) → k ≤ᵉ n → Set} (e : C ≃ Dep< k)
            (eS : (L : C) (n : ℕᵉ) (h : k ≤ᵉ n) → CS L n h ≃ Sk k (fst e L) n)
            {C' : Set₁} (pL : C' → C) (pX : C' → Set) (pC : (L' : C') → pX L' → CS (pL L') k ≤r)
            (S : StepS k C CS e eS C' pL pX pC) where

  open StepS S

  -- The fibre family of the new level (Dep.famMapInv's inverse).
  Qf : (L' : C') → Sk k (fst e (pL L')) k → Set
  Qf L' w = Σ (pX L') (λ x → w ≡ fst (eS (pL L') k ≤r) (pC L' x))

  -- The labels are its total space.
  E : (L' : C') → pX L' ≃ Σ (Sk k (fst e (pL L')) k) (Qf L')
  E L' = (λ t → fst (eS (pL L') k ≤r) (pC L' t) , t , refl)
       , qinv→isEquiv (λ w → fst (snd w)) (λ _ → refl) ε
    where
      ε : (w : Σ (Sk k (fst e (pL L')) k) (Qf L'))
        → (fst (eS (pL L') k ≤r) (pC L' (fst (snd w))) , fst (snd w) , refl) ≡ w
      ε (w , t , refl) = refl

  face : (L' : C') (n : ℕᵉ) (h : suc k ≤ᵉ n) (θ : Thᵉ (suc k) (suc n)) (c : CS (pL L') n (≤p h))
       → Σ (pX L') (D L' n h ⌜ θ ⌝ c) ≃ Qf L' (res k (fst e (pL L')) θ (fst (eS (pL L') n (≤p h)) c))
  face L' n h θ c =
      Σ-fib (λ t → dE L' n h ⌜ θ ⌝ c t)
    ● Σ-fib (λ t → trE (λ b → Rel _ _ Kθ (fst (lay L) b)) (sym (inv-η (eS L k ≤r) (pC L' t))))
    ● Σ-base (E L') (λ bq → Rel _ _ Kθ (fst e' (fst bq)))
    ● faceAt (nL L) (TL L) e' (Qf L') Kθ (ffl L' n h ⌜ θ ⌝ c) c₀ (centre L' n h θ c)
    ● trE (Qf L') (ap (fst (eS L k ≤r)) (inv-η (lay L) (inv (eS L k ≤r) r)) ∙ inv-ε (eS L k ≤r) r)
    where
      L : C
      L = pL L'
      Kθ : RelT (nL L) (TL L)
      Kθ = K L' n h ⌜ θ ⌝ c
      e' : Sk k (fst e L) k ≃ Pt (nL L) (TL L)
      e' = ≃-sym (eS L k ≤r) ● lay L
      r : Sk k (fst e L) k
      r = res k (fst e L) θ (fst (eS L n (≤p h)) c)
      c₀ : Pt (nL L) (TL L)
      c₀ = fst (lay L) (inv (eS L k ≤r) r)

  -- The second peel: one dimension of the cones, against
  -- DependentSide.Tower.Sk through ΠE, with the face step at every new face.
  -- Opaque, with its lookup (coneE-ix): compared under the tower's outer
  -- layers, the composite unfolds.
  opaque
    coneE : (L' : C') (n : ℕᵉ) (h : suc k ≤ᵉ n) (c : CS (pL L') n (≤p h))
          → ((θ : Th ⌈ suc k ⌉ ⌈ suc n ⌉) → Σ (pX L') (D L' n h θ c))
          ≃ ΠTh (suc k) (suc n) (λ θ → Qf L' (res k (fst e (pL L')) θ (fst (eS (pL L') n (≤p h)) c)))
    coneE L' n h c =
        ΠE (suc k) (suc n) (λ θ → Σ (pX L') (D L' n h θ c))
      ● ΠTh-fib (suc k) (suc n) (λ θ → face L' n h θ c)

    coneE-ix : (L' : C') (n : ℕᵉ) (h : suc k ≤ᵉ n) (c : CS (pL L') n (≤p h))
               (w : (θ : Th ⌈ suc k ⌉ ⌈ suc n ⌉) → Σ (pX L') (D L' n h θ c)) (θ : Thᵉ (suc k) (suc n))
             → ix {suc k} {suc n} {λ θ → Qf L' (res k (fst e (pL L')) θ (fst (eS (pL L') n (≤p h)) c))}
                  (fst (coneE L' n h c) w) θ
             ≡ fst (face L' n h θ c) (w ⌜ θ ⌝)
    coneE-ix L' n h c w θ =
      _∙_ {y = fst (face L' n h θ c) (ix {suc k} {suc n} {λ θ → Σ (pX L') (D L' n h ⌜ θ ⌝ c)}
                                        (fst (ΠE (suc k) (suc n) (λ θ → Σ (pX L') (D L' n h θ c))) w) θ)}
          (ix-ΠTh-fib (suc k) (suc n) {λ θ → Σ (pX L') (D L' n h ⌜ θ ⌝ c)}
                      {λ θ → Qf L' (res k (fst e (pL L')) θ (fst (eS (pL L') n (≤p h)) c))}
                      (λ θ → face L' n h θ c)
                      (fst (ΠE (suc k) (suc n) (λ θ → Σ (pX L') (D L' n h θ c))) w) θ)
          (ap (fst (face L' n h θ c)) (ΠE-ix (suc k) (suc n) (λ θ → Σ (pX L') (D L' n h θ c)) w θ))

------------------------------------------------------------------------
-- The tower, and the comparison (the second peel, the face step, the
-- recursion).

mutual
  Tower : ℕᵉ → SSet₂
  Tower zero    = ⊤ᵉ
  Tower (suc k) = Σᵉ (TowerP k) (StepSᵀ k)

  TowerP : ℕᵉ → SSet₂
  TowerP k = Σᵉ (Tower k) (λ T → StepP k (Cᵀ k T) (CSᵀ k T))

  StepSᵀ : (k : ℕᵉ) → TowerP k → SSet₂
  StepSᵀ k (T ,ᵉ P) =
    StepS k (Cᵀ k T) (CSᵀ k T) (e< k T) (eSk k T) (StepP.C' P) (StepP.pL P) (StepP.pX P) (StepP.pC P)

  -- The Cayley data of degrees < k, and its cones.
  Cᵀ : (k : ℕᵉ) → Tower k → Set₁
  Cᵀ zero    T             = ⊤₁
  Cᵀ (suc k) ((T ,ᵉ P) ,ᵉ S) = StepP.C' P

  CSᵀ : (k : ℕᵉ) (T : Tower k) → Cᵀ k T → (n : ℕᵉ) → k ≤ᵉ n → Set
  CSᵀ zero    T             L n h = ⊤
  CSᵀ (suc k) ((T ,ᵉ P) ,ᵉ S)     = StepS.CS' S

  -- The recursion: one more level, through the first peel and the fibre
  -- family.
  e<P : (k : ℕᵉ) (T : Tower k) (P : StepP k (Cᵀ k T) (CSᵀ k T)) → StepP.C' P ≃ Dep< (suc k)
  e<P k T P =
      StepP.peel P
    ● Σ-fib (λ L → Σ-fib (λ X → postE (eSk k T L k ≤r)) ● ≃-sym famMapInv)
    ● Σ-base (e< k T) (λ D → Sk k D k → Set)

  e< : (k : ℕᵉ) (T : Tower k) → Cᵀ k T ≃ Dep< k
  e< zero    T        = ≃-refl
  e< (suc k) ((T ,ᵉ P) ,ᵉ S) = e<P k T P

  -- The second peel: the cones, one dimension at a time, with the face step
  -- at every new face.
  eSk : (k : ℕᵉ) (T : Tower k) (L : Cᵀ k T) (n : ℕᵉ) (h : k ≤ᵉ n) → CSᵀ k T L n h ≃ Sk k (fst (e< k T) L) n
  eSk zero    T             L  n h = ≃-refl
  eSk (suc k) ((T ,ᵉ P) ,ᵉ S) L' n h =
      StepS.split S L' n h
    ● Σ-fib (λ c → Face.coneE k (e< k T) (eSk k T) (StepP.pL P) (StepP.pX P) (StepP.pC P) S L' n h c)
    ● Σ-base (eSk k T (StepP.pL P L') n (≤p h))
             (λ ℓ → ΠTh (suc k) (suc n)
                       (λ θ → Face.Qf k (e< k T) (eSk k T) (StepP.pL P) (StepP.pX P) (StepP.pC P) S L'
                                       (res k (fst (e< k T) (StepP.pL P L')) θ ℓ)))

------------------------------------------------------------------------
-- The comparison in degree ≤ N.

cmp : (N : ℕᵉ) (TP : TowerP N) → StepP.C' (sndᵉ TP) ≃ Dep≤ N
cmp N TP = e<P N (fstᵉ TP) (sndᵉ TP)
