{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- Conversions between types of the simplicial model, their action on terms,
-- and their reflexivity, symmetry, and transitivity.
--
-- Rules such as A [id] ≈ A do not hold judgmentally in the model at a
-- variable level, and its types are outer data for which there is no
-- function extensionality.  So a conversion is not an equality, but a
-- relation with an action on boundaries and on terms:
--
--   Cv k Γ A B     a conversion below level k and, at each face, an outer
--                  equality of label families over the converted
--                  boundary: sndᵉ A σ s x q ≡ᶠ sndᵉ B σ s x (cvS e σ s q);
--   cvS, cvS-nat   its action on boundaries and the naturality of that
--                  action (φ and φ-nat with the identity map, so no
--                  first-layer coercion); the successor level is a
--                  module over the level below (CvStep), and cvS-nat's
--                  labels close by c-same;
--   coeT, coeT-dsk the action on terms (labels coerced along the label
--                  equality and coeT-dsk), and its boundary lemma;
--   cv-refl, cv-sym, cv-trans
--                  with cvS-refl, cvS-sym (cvS e ∘ cvS (cv-sym e) = id,
--                  the law cv-sym's recursion needs) and cvS-trans.
------------------------------------------------------------------------

module Cayley.Comparison.Model.Conversions.Base where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; _≡ᶠ_ ; reflᶠ ; symᶠ ; apᶠ ; coeᶠ ; Thᵉ ; _⊙ᵉ_ ; ΠTh ; ix ; tab ; ix-tab ; tab-cong)
open import Cayley.Comparison.Model.OuterTransport using (_∙ᶠ_)
open import Cayley.Comparison.Model.OuterSigma using (⊤ᵉ₁ ; ttᵉ ; Σᵉ ; _,ᵉ_ ; fstᵉ ; sndᵉ)
open import Cayley.Comparison.Model.OuterPairs using (pairᶠ ; coe-tab ; tab-ix)
open import Cayley.Comparison.Model.Contexts
open import Cayley.Comparison.Model.Terms using (DSec ; dsk ; dres-dsk)
open import Cayley.Comparison.Model.Reindexing using (CoeOf ; cmk ; c-co ; c-∘ ; c-eq ; c-same ; dlab-c)
open import Cayley.Comparison.Model.IdentityTypes using (module SM)

------------------------------------------------------------------------
-- The successor level, over the level below.

module CvStep (k : ℕᵉ) {d : ℕᵉ}
  (Cvk : (Γ : CTw k d) → DTw k Γ → DTw k Γ → SSet₁)
  (cvSk : {Γ : CTw k d} {A B : DTw k Γ} → Cvk Γ A B → {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (s : CS k Γ σ)
        → DSk k Γ A σ s → DSk k Γ B σ s)
  (cvNk : {Γ : CTw k d} {A B : DTw k Γ} (e : Cvk Γ A B) {m l : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (τ : Thᵉ (suc l) (suc m))
          (s : CS k Γ σ) (q : DSk k Γ A σ s)
        → cvSk e (σ ⊙ᵉ τ) (res k Γ σ τ s) (dres k Γ A σ τ s q) ≡ᶠ dres k Γ B σ τ s (cvSk e σ s q))
  {Γ : CTw (suc k) d} (A B : DTw (suc k) Γ) (e₀ : Cvk (fstᵉ Γ) (fstᵉ A) (fstᵉ B))
  (eL : (σ : Thᵉ (suc k) (suc d)) (s : CS k (fstᵉ Γ) σ) (x : LvlR.CL (sndᵉ Γ) σ s) (q : DSk k (fstᵉ Γ) (fstᵉ A) σ s)
      → sndᵉ A σ s x q ≡ᶠ sndᵉ B σ s x (cvSk e₀ σ s q)) where

  Γ₀ = fstᵉ Γ
  A₀ = fstᵉ A
  B₀ = fstᵉ B
  module L = LvlR (sndᵉ Γ)

  FA' : {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (s : CS (suc k) Γ σ) → DSk k Γ₀ A₀ σ (L.dec σ s) → Thᵉ (suc k) (suc m) → Set
  FA' σ s q τ = sndᵉ A (σ ⊙ᵉ τ) (res k Γ₀ σ τ (L.dec σ s)) (L.lab σ s τ) (dres k Γ₀ A₀ σ τ (L.dec σ s) q)

  FB' : {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (s : CS (suc k) Γ σ) → DSk k Γ₀ B₀ σ (L.dec σ s) → Thᵉ (suc k) (suc m) → Set
  FB' σ s q τ = sndᵉ B (σ ⊙ᵉ τ) (res k Γ₀ σ τ (L.dec σ s)) (L.lab σ s τ) (dres k Γ₀ B₀ σ τ (L.dec σ s) q)

  cvL : {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (s : CS (suc k) Γ σ) (q : DSk k Γ₀ A₀ σ (L.dec σ s)) (τ : Thᵉ (suc k) (suc m))
      → FA' σ s q τ → FB' σ s (cvSk e₀ σ (L.dec σ s) q) τ
  cvL σ s q τ z =
    coeᶠ (apᶠ (sndᵉ B (σ ⊙ᵉ τ) (res k Γ₀ σ τ (L.dec σ s)) (L.lab σ s τ)) (cvNk e₀ σ τ (L.dec σ s) q))
         (coeᶠ (eL (σ ⊙ᵉ τ) (res k Γ₀ σ τ (L.dec σ s)) (L.lab σ s τ) (dres k Γ₀ A₀ σ τ (L.dec σ s) q)) z)

  cvL-c : {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (s : CS (suc k) Γ σ) (q : DSk k Γ₀ A₀ σ (L.dec σ s)) (τ : Thᵉ (suc k) (suc m))
          (z : FA' σ s q τ) → CoeOf (cvL σ s q τ z) z
  cvL-c σ s q τ z = c-∘ (c-co _ _) (c-co _ _)

  cvSS : {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (s : CS (suc k) Γ σ) → DSk (suc k) Γ A σ s → DSk (suc k) Γ B σ s
  cvSS {m} σ s (q , Q) =
    cvSk e₀ σ (L.dec σ s) q ,
    tab {suc k} {suc m} {FB' σ s (cvSk e₀ σ (L.dec σ s) q)} (λ τ → cvL σ s q τ (ix {suc k} {suc m} {FA' σ s q} Q τ))

  cvNS : {m l : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (τ : Thᵉ (suc l) (suc m)) (s : CS (suc k) Γ σ) (q : DSk (suc k) Γ A σ s)
       → cvSS (σ ⊙ᵉ τ) (L.res' σ τ s) (dres (suc k) Γ A σ τ s q) ≡ᶠ dres (suc k) Γ B σ τ s (cvSS σ s q)
  cvNS {m} {l} σ τ s (q , Q) =
    pairᶠ {B = λ r → ΠTh (suc k) (suc l) (FB' (σ ⊙ᵉ τ) s' r)} first
          (coe-tab (FB' (σ ⊙ᵉ τ) s') first (λ υ → cvL (σ ⊙ᵉ τ) s' qA υ (ix {suc k} {suc l} {FA' (σ ⊙ᵉ τ) s' qA} QA υ))
           ∙ᶠ tab-cong {suc k} {suc l} {FB' (σ ⊙ᵉ τ) s' (dq₁ k Γ B₀ σ τ s q')} _ _ pt)
    where
      s' = L.res' σ τ s
      qA = dq₁ k Γ A₀ σ τ s q
      QA = snd (dres (suc k) Γ A σ τ s (q , Q))
      q' = cvSk e₀ σ (L.dec σ s) q
      Q' = snd (cvSS σ s (q , Q))
      first : cvSk e₀ (σ ⊙ᵉ τ) (L.dec (σ ⊙ᵉ τ) s') qA ≡ᶠ dq₁ k Γ B₀ σ τ s q'
      first =  natCoe (DSk k Γ₀ A₀ (σ ⊙ᵉ τ)) (DSk k Γ₀ B₀ (σ ⊙ᵉ τ)) (cvSk e₀ (σ ⊙ᵉ τ)) (symᶠ (L.dec-res σ τ s))
                      (dres k Γ₀ A₀ σ τ (L.dec σ s) q)
            ∙ᶠ apᶠ (coeᶠ (apᶠ (DSk k Γ₀ B₀ (σ ⊙ᵉ τ)) (symᶠ (L.dec-res σ τ s)))) (cvNk e₀ σ τ (L.dec σ s) q)
      pt : (υ : Thᵉ (suc k) (suc l))
         → coeᶠ (apᶠ (λ r → FB' (σ ⊙ᵉ τ) s' r υ) first) (cvL (σ ⊙ᵉ τ) s' qA υ (ix {suc k} {suc l} {FA' (σ ⊙ᵉ τ) s' qA} QA υ))
           ≡ᶠ dlab k Γ B₀ (sndᵉ B) σ τ υ s q' (ix {suc k} {suc m} {FB' σ s q'} Q' (τ ⊙ᵉ υ))
      pt υ = c-same
        (c-∘ (c-co (apᶠ (λ r → FB' (σ ⊙ᵉ τ) s' r υ) first) _)
             (c-∘ (cvL-c (σ ⊙ᵉ τ) s' qA υ (ix {suc k} {suc l} {FA' (σ ⊙ᵉ τ) s' qA} QA υ))
                  (c-eq (ix-tab {suc k} {suc l} {FA' (σ ⊙ᵉ τ) s' qA}
                                (λ υ' → dlab k Γ A₀ (sndᵉ A) σ τ υ' s q (ix {suc k} {suc m} {FA' σ s q} Q (τ ⊙ᵉ υ'))) υ)
                        (dlab-c k Γ A₀ (sndᵉ A) σ τ υ s q (ix {suc k} {suc m} {FA' σ s q} Q (τ ⊙ᵉ υ))))))
        (c-∘ (dlab-c k Γ B₀ (sndᵉ B) σ τ υ s q' (ix {suc k} {suc m} {FB' σ s q'} Q' (τ ⊙ᵉ υ)))
             (c-eq (ix-tab {suc k} {suc m} {FB' σ s q'} (λ τ' → cvL σ s q τ' (ix {suc k} {suc m} {FA' σ s q} Q τ')) (τ ⊙ᵉ υ))
                   (cvL-c σ s q (τ ⊙ᵉ υ) (ix {suc k} {suc m} {FA' σ s q} Q (τ ⊙ᵉ υ)))))

------------------------------------------------------------------------
-- Conversions.

mutual
  Cv : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw k d) → DTw k Γ → DTw k Γ → SSet₁
  cvS : (k : ℕᵉ) {d : ℕᵉ} {Γ : CTw k d} {A B : DTw k Γ} → Cv k Γ A B → {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (s : CS k Γ σ)
      → DSk k Γ A σ s → DSk k Γ B σ s
  cvS-nat : (k : ℕᵉ) {d : ℕᵉ} {Γ : CTw k d} {A B : DTw k Γ} (e : Cv k Γ A B) {m l : ℕᵉ} (σ : Thᵉ (suc m) (suc d))
            (τ : Thᵉ (suc l) (suc m)) (s : CS k Γ σ) (q : DSk k Γ A σ s)
          → cvS k e (σ ⊙ᵉ τ) (res k Γ σ τ s) (dres k Γ A σ τ s q) ≡ᶠ dres k Γ B σ τ s (cvS k e σ s q)

  Cv zero    Γ A B = ⊤ᵉ₁
  Cv (suc k) {d} Γ A B =
    Σᵉ (Cv k (fstᵉ Γ) (fstᵉ A) (fstᵉ B))
       (λ e → (σ : Thᵉ (suc k) (suc d)) (s : CS k (fstᵉ Γ) σ) (x : LvlR.CL (sndᵉ Γ) σ s) (q : DSk k (fstᵉ Γ) (fstᵉ A) σ s)
            → sndᵉ A σ s x q ≡ᶠ sndᵉ B σ s x (cvS k e σ s q))

  cvS zero    e σ s q = tt
  cvS (suc k) {Γ = Γ} {A} {B} e σ s q = CvStep.cvSS k (Cv k) (cvS k) (cvS-nat k) {Γ = Γ} A B (fstᵉ e) (sndᵉ e) σ s q

  cvS-nat zero    e σ τ s q = reflᶠ
  cvS-nat (suc k) {Γ = Γ} {A} {B} e σ τ s q = CvStep.cvNS k (Cv k) (cvS k) (cvS-nat k) {Γ = Γ} A B (fstᵉ e) (sndᵉ e) σ τ s q

------------------------------------------------------------------------
-- The action on terms.

mutual
  coeT : (k : ℕᵉ) {d : ℕᵉ} {Γ : CTw k d} {A B : DTw k Γ} → Cv k Γ A B → DSec k Γ A → DSec k Γ B
  coeT-dsk : (k : ℕᵉ) {d : ℕᵉ} {Γ : CTw k d} {A B : DTw k Γ} (e : Cv k Γ A B) (t : DSec k Γ A) {m : ℕᵉ}
             (σ : Thᵉ (suc m) (suc d)) (s : CS k Γ σ)
           → cvS k e σ s (dsk k Γ A t σ s) ≡ᶠ dsk k Γ B (coeT k e t) σ s

  coeT zero    e t = record {}
  coeT (suc k) {Γ = Γ} {A} {B} e t = coeT k (fstᵉ e) (fstᵉ t) ,ᵉ
    (λ σ s x → coeᶠ (apᶠ (sndᵉ B σ s x) (coeT-dsk k (fstᵉ e) (fstᵉ t) σ s))
                    (coeᶠ (sndᵉ e σ s x (dsk k (fstᵉ Γ) (fstᵉ A) (fstᵉ t) σ s)) (sndᵉ t σ s x)))

  coeT-dsk zero    e t σ s = reflᶠ
  coeT-dsk (suc k) {d} {Γ} {A} {B} e t {m} σ s =
    pairᶠ {B = λ r → ΠTh (suc k) (suc m) (CS.FB' σ s r)} first
          (coe-tab (CS.FB' σ s) first (λ τ → CS.cvL σ s q τ (ix {suc k} {suc m} {CS.FA' σ s q} Q τ))
           ∙ᶠ tab-cong {suc k} {suc m} {CS.FB' σ s (dsk k Γ₀ B₀ (coeT k e₀ t₀) σ (L.dec σ s))} _ _ pt)
    where
      Γ₀ = fstᵉ Γ
      A₀ = fstᵉ A
      B₀ = fstᵉ B
      e₀ = fstᵉ e
      t₀ = fstᵉ t
      module L = LvlR (sndᵉ Γ)
      module CS = CvStep k (Cv k) (cvS k) (cvS-nat k) {Γ = Γ} A B e₀ (sndᵉ e)
      q = dsk k Γ₀ A₀ t₀ σ (L.dec σ s)
      Q = snd (dsk (suc k) Γ A t σ s)
      first : cvS k e₀ σ (L.dec σ s) q ≡ᶠ dsk k Γ₀ B₀ (coeT k e₀ t₀) σ (L.dec σ s)
      first = coeT-dsk k e₀ t₀ σ (L.dec σ s)
      pt : (τ : Thᵉ (suc k) (suc m))
         → coeᶠ (apᶠ (λ r → CS.FB' σ s r τ) first) (CS.cvL σ s q τ (ix {suc k} {suc m} {CS.FA' σ s q} Q τ))
           ≡ᶠ coeᶠ (apᶠ (sndᵉ B (σ ⊙ᵉ τ) (res k Γ₀ σ τ (L.dec σ s)) (L.lab σ s τ))
                        (symᶠ (dres-dsk k Γ₀ B₀ (coeT k e₀ t₀) σ τ (L.dec σ s))))
                   (sndᵉ (coeT (suc k) {Γ = Γ} {A} {B} e t) (σ ⊙ᵉ τ) (res k Γ₀ σ τ (L.dec σ s)) (L.lab σ s τ))
      pt τ = c-same
        (c-∘ (c-co (apᶠ (λ r → CS.FB' σ s r τ) first) _)
             (c-∘ (CS.cvL-c σ s q τ (ix {suc k} {suc m} {CS.FA' σ s q} Q τ)) (SM.smQc k Γ A t σ s τ)))
        (c-∘ (c-co _ _) (c-∘ (c-co _ _) (c-co _ _)))

------------------------------------------------------------------------
-- Reflexivity.

mutual
  cv-refl : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw k d) (A : DTw k Γ) → Cv k Γ A A
  cvS-refl : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw k d) (A : DTw k Γ) {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (s : CS k Γ σ)
             (q : DSk k Γ A σ s) → cvS k (cv-refl k Γ A) σ s q ≡ᶠ q

  cv-refl zero    Γ A = ttᵉ
  cv-refl (suc k) Γ A = cv-refl k (fstᵉ Γ) (fstᵉ A) ,ᵉ
    (λ σ s x q → apᶠ (sndᵉ A σ s x) (symᶠ (cvS-refl k (fstᵉ Γ) (fstᵉ A) σ s q)))

  cvS-refl zero    Γ A σ s q = reflᶠ
  cvS-refl (suc k) {d} Γ A {m} σ s (q , Q) =
    pairᶠ {B = λ r → ΠTh (suc k) (suc m) (CS.FA' σ s r)} first
          (coe-tab (CS.FA' σ s) first (λ τ → CS.cvL σ s q τ (ix {suc k} {suc m} {CS.FA' σ s q} Q τ))
           ∙ᶠ tab-cong {suc k} {suc m} {CS.FA' σ s q} _ (ix {suc k} {suc m} {CS.FA' σ s q} Q) pt
           ∙ᶠ tab-ix {suc k} {suc m} {CS.FA' σ s q} Q)
    where
      module L = LvlR (sndᵉ Γ)
      module CS = CvStep k (Cv k) (cvS k) (cvS-nat k) {Γ = Γ} A A (fstᵉ (cv-refl (suc k) Γ A)) (sndᵉ (cv-refl (suc k) Γ A))
      first : cvS k (cv-refl k (fstᵉ Γ) (fstᵉ A)) σ (L.dec σ s) q ≡ᶠ q
      first = cvS-refl k (fstᵉ Γ) (fstᵉ A) σ (L.dec σ s) q
      pt : (τ : Thᵉ (suc k) (suc m))
         → coeᶠ (apᶠ (λ r → CS.FA' σ s r τ) first) (CS.cvL σ s q τ (ix {suc k} {suc m} {CS.FA' σ s q} Q τ))
           ≡ᶠ ix {suc k} {suc m} {CS.FA' σ s q} Q τ
      pt τ = c-same (c-∘ (c-co _ _) (CS.cvL-c σ s q τ (ix {suc k} {suc m} {CS.FA' σ s q} Q τ))) (cmk reflᶠ reflᶠ)

------------------------------------------------------------------------
-- Symmetry.

mutual
  cv-sym : (k : ℕᵉ) {d : ℕᵉ} {Γ : CTw k d} {A B : DTw k Γ} → Cv k Γ A B → Cv k Γ B A
  cvS-sym : (k : ℕᵉ) {d : ℕᵉ} {Γ : CTw k d} {A B : DTw k Γ} (e : Cv k Γ A B) {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d))
            (s : CS k Γ σ) (q : DSk k Γ B σ s) → cvS k e σ s (cvS k (cv-sym k e) σ s q) ≡ᶠ q

  cv-sym zero    e = ttᵉ
  cv-sym (suc k) {B = B} e = cv-sym k (fstᵉ e) ,ᵉ
    (λ σ s x q → apᶠ (sndᵉ B σ s x) (symᶠ (cvS-sym k (fstᵉ e) σ s q))
                 ∙ᶠ symᶠ (sndᵉ e σ s x (cvS k (cv-sym k (fstᵉ e)) σ s q)))

  cvS-sym zero    e σ s q = reflᶠ
  cvS-sym (suc k) {d} {Γ} {A} {B} e {m} σ s (q , Q) =
    pairᶠ {B = λ r → ΠTh (suc k) (suc m) (Ce.FB' σ s r)} first
          (coe-tab (Ce.FB' σ s) first (λ τ → Ce.cvL σ s q' τ (ix {suc k} {suc m} {Ce.FA' σ s q'} Q' τ))
           ∙ᶠ tab-cong {suc k} {suc m} {Ce.FB' σ s q} _ (ix {suc k} {suc m} {Ce.FB' σ s q} Q) pt
           ∙ᶠ tab-ix {suc k} {suc m} {Ce.FB' σ s q} Q)
    where
      module L = LvlR (sndᵉ Γ)
      module Ce = CvStep k (Cv k) (cvS k) (cvS-nat k) {Γ = Γ} A B (fstᵉ e) (sndᵉ e)
      module Cs = CvStep k (Cv k) (cvS k) (cvS-nat k) {Γ = Γ} B A (fstᵉ (cv-sym (suc k) {Γ = Γ} {A} {B} e)) (sndᵉ (cv-sym (suc k) {Γ = Γ} {A} {B} e))
      q' = cvS k (cv-sym k (fstᵉ e)) σ (L.dec σ s) q
      Q' = snd (cvS (suc k) {Γ = Γ} {B} {A} (cv-sym (suc k) {Γ = Γ} {A} {B} e) σ s (q , Q))
      first : cvS k (fstᵉ e) σ (L.dec σ s) q' ≡ᶠ q
      first = cvS-sym k (fstᵉ e) σ (L.dec σ s) q
      pt : (τ : Thᵉ (suc k) (suc m))
         → coeᶠ (apᶠ (λ r → Ce.FB' σ s r τ) first) (Ce.cvL σ s q' τ (ix {suc k} {suc m} {Ce.FA' σ s q'} Q' τ))
           ≡ᶠ ix {suc k} {suc m} {Ce.FB' σ s q} Q τ
      pt τ = c-same
        (c-∘ (c-co _ _)
             (c-∘ (Ce.cvL-c σ s q' τ (ix {suc k} {suc m} {Ce.FA' σ s q'} Q' τ))
                  (c-eq (ix-tab {suc k} {suc m} {Cs.FB' σ s q'} (λ τ' → Cs.cvL σ s q τ' (ix {suc k} {suc m} {Cs.FA' σ s q} Q τ')) τ)
                        (Cs.cvL-c σ s q τ (ix {suc k} {suc m} {Cs.FA' σ s q} Q τ)))))
        (cmk reflᶠ reflᶠ)

------------------------------------------------------------------------
-- Transitivity.

mutual
  cv-trans : (k : ℕᵉ) {d : ℕᵉ} {Γ : CTw k d} {A B C : DTw k Γ} → Cv k Γ A B → Cv k Γ B C → Cv k Γ A C
  cvS-trans : (k : ℕᵉ) {d : ℕᵉ} {Γ : CTw k d} {A B C : DTw k Γ} (e : Cv k Γ A B) (e' : Cv k Γ B C) {m : ℕᵉ}
              (σ : Thᵉ (suc m) (suc d)) (s : CS k Γ σ) (q : DSk k Γ A σ s)
            → cvS k (cv-trans k e e') σ s q ≡ᶠ cvS k e' σ s (cvS k e σ s q)

  cv-trans zero    e e' = ttᵉ
  cv-trans (suc k) {C = C} e e' = cv-trans k (fstᵉ e) (fstᵉ e') ,ᵉ
    (λ σ s x q → sndᵉ e σ s x q ∙ᶠ sndᵉ e' σ s x (cvS k (fstᵉ e) σ s q)
                 ∙ᶠ apᶠ (sndᵉ C σ s x) (symᶠ (cvS-trans k (fstᵉ e) (fstᵉ e') σ s q)))

  cvS-trans zero    e e' σ s q = reflᶠ
  cvS-trans (suc k) {d} {Γ} {A} {B} {C} e e' {m} σ s (q , Q) =
    pairᶠ {B = λ r → ΠTh (suc k) (suc m) (Ct.FB' σ s r)} first
          (coe-tab (Ct.FB' σ s) first (λ τ → Ct.cvL σ s q τ (ix {suc k} {suc m} {Ct.FA' σ s q} Q τ))
           ∙ᶠ tab-cong {suc k} {suc m} {Ct.FB' σ s q''} _ _ pt)
    where
      module L = LvlR (sndᵉ Γ)
      module Ce = CvStep k (Cv k) (cvS k) (cvS-nat k) {Γ = Γ} A B (fstᵉ e) (sndᵉ e)
      module Ce' = CvStep k (Cv k) (cvS k) (cvS-nat k) {Γ = Γ} B C (fstᵉ e') (sndᵉ e')
      module Ct = CvStep k (Cv k) (cvS k) (cvS-nat k) {Γ = Γ} A C (fstᵉ (cv-trans (suc k) {Γ = Γ} {A} {B} {C} e e')) (sndᵉ (cv-trans (suc k) {Γ = Γ} {A} {B} {C} e e'))
      q' = cvS k (fstᵉ e) σ (L.dec σ s) q
      Q' = snd (cvS (suc k) {Γ = Γ} {A} {B} e σ s (q , Q))
      q'' = cvS k (fstᵉ e') σ (L.dec σ s) q'
      first : cvS k (cv-trans k (fstᵉ e) (fstᵉ e')) σ (L.dec σ s) q ≡ᶠ q''
      first = cvS-trans k (fstᵉ e) (fstᵉ e') σ (L.dec σ s) q
      pt : (τ : Thᵉ (suc k) (suc m))
         → coeᶠ (apᶠ (λ r → Ct.FB' σ s r τ) first) (Ct.cvL σ s q τ (ix {suc k} {suc m} {Ct.FA' σ s q} Q τ))
           ≡ᶠ Ce'.cvL σ s q' τ (ix {suc k} {suc m} {Ce'.FA' σ s q'} Q' τ)
      pt τ = c-same
        (c-∘ (c-co _ _) (Ct.cvL-c σ s q τ (ix {suc k} {suc m} {Ct.FA' σ s q} Q τ)))
        (c-∘ (Ce'.cvL-c σ s q' τ (ix {suc k} {suc m} {Ce'.FA' σ s q'} Q' τ))
             (c-eq (ix-tab {suc k} {suc m} {Ce.FB' σ s q'} (λ τ' → Ce.cvL σ s q τ' (ix {suc k} {suc m} {Ce.FA' σ s q} Q τ')) τ)
                   (Ce.cvL-c σ s q τ (ix {suc k} {suc m} {Ce.FA' σ s q} Q τ))))
