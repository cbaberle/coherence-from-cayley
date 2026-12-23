{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- Substitution into terms, weakening, and variables in the simplicial model.
--
--   tx k f A t     t [f] : the reindexing of a term t of A along a map
--                  f : Δ → Γ, a term of A [f] (rx).  Its label at σ over
--                  (s , x) is t's label at (f s , mL x), coerced along
--                  tx-dsk: φ takes the reindexed term's boundary to t's
--                  boundary at f s (pairᶠ, and per label two coercion
--                  witnesses of t's label, c-sec along mL-lab);
--   wkm k Γ A      wk : Γ ▷ A → Γ, on skeleta (s , q) ↦ s, on labels
--                  (γ , y) ↦ γ (wkL, by cases on the level only to take
--                  the label apart); wk-S, its skeleton action at a pair;
--                  mL-lab by outer K (trF-K) on a loop;
--   vz k Γ A       the variable, a term of A [wk] over Γ ▷ A: its label at
--                  (s , q) over (γ , y) is y, coerced along vz-dsk (φ
--                  along wk takes vz's boundary at (s , q) to q).
------------------------------------------------------------------------

module Cayley.Comparison.Model.Substitution where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; reflᵉ ; _≡ᶠ_ ; reflᶠ ; symᶠ ; apᶠ ; coeᶠ ; coe-irrᶠ ; Thᵉ ; _⊙ᵉ_ ; ΠTh ; ix ; tab-cong)
open import Cayley.Comparison.Model.OuterTransport using (trF ; _∙ᶠ_)
open import Cayley.Comparison.Model.OuterSigma using (_,ᵉ_ ; fstᵉ ; sndᵉ)
open import Cayley.Comparison.Model.OuterPairs using (pairᶠ ; coe-tab ; tab-ix)
open import Cayley.Comparison.Model.Contexts
open import Cayley.Comparison.Model.Terms using (ext ; CLΣ ; pairCS ; decΣ ; labΣ ; DSec ; dsk ; dres-dsk)
open import Cayley.Comparison.Model.Reindexing using (CoeOf ; cmk ; c-co ; c-∘ ; c-same ; LvlM ; CMap ; cmS ; rx ; φ ; φ-nat ; module RxStep)
open import Cayley.Comparison.Model.BasedPaths using (c-sec)
open import Cayley.Comparison.Model.IdentityTypes using (trF-K ; module SM)

------------------------------------------------------------------------
-- Reindexing of terms.

mutual
  tx : (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw k d} (f : CMap k Δ Γ) (A : DTw k Γ) → DSec k Γ A → DSec k Δ (rx k f A)
  tx-dsk : (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw k d} (f : CMap k Δ Γ) (A : DTw k Γ) (t : DSec k Γ A) {m : ℕᵉ}
           (σ : Thᵉ (suc m) (suc d)) (s : CS k Δ σ)
         → φ k f A σ s (dsk k Δ (rx k f A) (tx k f A t) σ s) ≡ᶠ dsk k Γ A t σ (cmS k f σ s)

  tx zero    f A t = record {}
  tx (suc k) f A t = tx k (fstᵉ f) (fstᵉ A) (fstᵉ t) ,ᵉ
    (λ σ s x → coeᶠ (apᶠ (sndᵉ A σ (cmS k (fstᵉ f) σ s) (LvlM.mL (sndᵉ f) σ s x))
                          (symᶠ (tx-dsk k (fstᵉ f) (fstᵉ A) (fstᵉ t) σ s)))
                    (sndᵉ t σ (cmS k (fstᵉ f) σ s) (LvlM.mL (sndᵉ f) σ s x)))

  tx-dsk zero    f A t σ s = reflᶠ
  tx-dsk (suc k) {d} {Δ} {Γ} f A t {m} σ s =
    pairᶠ {B = λ r → ΠTh (suc k) (suc m) (F r)} first
          (coe-tab F first (λ τ → R.φL σ s q τ (ix {suc k} {suc m} {R.QF σ s q} Q τ))
           ∙ᶠ tab-cong {suc k} {suc m} {F (dsk k Γ₀ A₀ t₀ σ (LΓ.dec σ S))} _ _ pt)
    where
      Δ₀ = fstᵉ Δ
      Γ₀ = fstᵉ Γ
      f₀ = fstᵉ f
      A₀ = fstᵉ A
      t₀ = fstᵉ t
      module R = RxStep k (rx k) (φ k) (φ-nat k) f A
      module M = LvlM (sndᵉ f)
      module LΓ = LvlR (sndᵉ Γ)
      module LΔ = LvlR (sndᵉ Δ)
      S = M.mS σ s
      q = dsk k Δ₀ (rx k f₀ A₀) (tx k f₀ A₀ t₀) σ (LΔ.dec σ s)
      Q = snd (dsk (suc k) Δ (rx (suc k) f A) (tx (suc k) f A t) σ s)
      F : DSk k Γ₀ A₀ σ (LΓ.dec σ S) → Thᵉ (suc k) (suc m) → Set
      F r τ = sndᵉ A (σ ⊙ᵉ τ) (res k Γ₀ σ τ (LΓ.dec σ S)) (LΓ.lab σ S τ) (dres k Γ₀ A₀ σ τ (LΓ.dec σ S) r)
      first : R.φ₁ σ s q ≡ᶠ dsk k Γ₀ A₀ t₀ σ (LΓ.dec σ S)
      first = apᶠ (coeᶠ (apᶠ (DSk k Γ₀ A₀ σ) (symᶠ (M.mS-dec σ s)))) (tx-dsk k f₀ A₀ t₀ σ (LΔ.dec σ s))
              ∙ᶠ apdCoe (DSk k Γ₀ A₀ σ) (dsk k Γ₀ A₀ t₀ σ) (symᶠ (M.mS-dec σ s))
      pt : (τ : Thᵉ (suc k) (suc m))
         → coeᶠ (apᶠ (λ r → F r τ) first) (R.φL σ s q τ (ix {suc k} {suc m} {R.QF σ s q} Q τ))
           ≡ᶠ coeᶠ (apᶠ (sndᵉ A (σ ⊙ᵉ τ) (res k Γ₀ σ τ (LΓ.dec σ S)) (LΓ.lab σ S τ))
                        (symᶠ (dres-dsk k Γ₀ A₀ t₀ σ τ (LΓ.dec σ S))))
                   (sndᵉ t (σ ⊙ᵉ τ) (res k Γ₀ σ τ (LΓ.dec σ S)) (LΓ.lab σ S τ))
      pt τ = c-same
        (c-∘ (c-co (apᶠ (λ r → F r τ) first) _)
             (c-∘ (R.φL-c σ s q τ (ix {suc k} {suc m} {R.QF σ s q} Q τ))
                  (c-∘ (SM.smQc k Δ (rx (suc k) f A) (tx (suc k) f A t) σ s τ) (c-co _ _))))
        (c-∘ (c-co (apᶠ (sndᵉ A (σ ⊙ᵉ τ) (res k Γ₀ σ τ (LΓ.dec σ S)) (LΓ.lab σ S τ))
                        (symᶠ (dres-dsk k Γ₀ A₀ t₀ σ τ (LΓ.dec σ S)))) _)
             (c-sec {S = λ i → CS k Γ₀ i} {T = λ i c → LΓ.CL i c} (λ i c y → sndᵉ A i c y (dsk k Γ₀ A₀ t₀ i c))
                    (sndᵉ t) reflᵉ (R.pp σ s τ) (M.mL-lab σ s τ (R.pp σ s τ))))

------------------------------------------------------------------------
-- Weakening.

mutual
  wkm : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw k d) (A : DTw k Γ) → CMap k (ext k Γ A) Γ
  wk-S : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw k d) (A : DTw k Γ) {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (s : CS k Γ σ)
         (q : DSk k Γ A σ s) → cmS k (wkm k Γ A) σ (pairCS k Γ A σ s q) ≡ᶠ s
  wkL : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw (suc k) d) (A : DTw (suc k) Γ) (σ : Thᵉ (suc k) (suc d))
        (c : CS k (ext k (fstᵉ Γ) (fstᵉ A)) σ) → CLΣ k Γ A σ c → LvlR.CL (sndᵉ Γ) σ (cmS k (wkm k (fstᵉ Γ) (fstᵉ A)) σ c)
  wkLL : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw (suc k) d) (A : DTw (suc k) Γ) {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d))
         (sq : Σ (CS (suc k) Γ σ) (DSk (suc k) Γ A σ)) (τ : Thᵉ (suc k) (suc m))
         (p : cmS k (wkm k (fstᵉ Γ) (fstᵉ A)) (σ ⊙ᵉ τ) (res k (ext k (fstᵉ Γ) (fstᵉ A)) σ τ (decΣ k Γ A σ sq))
              ≡ᶠ res k (fstᵉ Γ) σ τ (LvlR.dec (sndᵉ Γ) σ (fst sq)))
       → trF {S = λ i → CS k (fstᵉ Γ) i} (λ i c → LvlR.CL (sndᵉ Γ) i c) reflᵉ p
             (wkL k Γ A (σ ⊙ᵉ τ) (res k (ext k (fstᵉ Γ) (fstᵉ A)) σ τ (decΣ k Γ A σ sq)) (labΣ k Γ A σ sq τ))
         ≡ᶠ LvlR.lab (sndᵉ Γ) σ (fst sq) τ

  wkm zero    Γ A = record {}
  wkm (suc k) Γ A = wkm k (fstᵉ Γ) (fstᵉ A) ,ᵉ record
    { mS     = λ σ sq → fst sq
    ; mS-res = λ σ τ sq → reflᶠ
    ; mS-dec = λ σ sq → symᶠ (wk-S k (fstᵉ Γ) (fstᵉ A) σ (LvlR.dec (sndᵉ Γ) σ (fst sq)) (fst (snd sq)))
    ; mL     = wkL k Γ A
    ; mL-lab = wkLL k Γ A }

  wk-S zero    Γ A σ s q = reflᶠ
  wk-S (suc k) Γ A σ s q = reflᶠ

  wkL zero    Γ A σ c x = fst x
  wkL (suc k) Γ A σ c x = fst x

  wkLL zero    Γ A σ sq τ p = trF-K {S = λ i → CS zero (fstᵉ Γ) i} (λ i c → LvlR.CL (sndᵉ Γ) i c) p _
  wkLL (suc k) Γ A σ sq τ p = trF-K {S = λ i → CS (suc k) (fstᵉ Γ) i} (λ i c → LvlR.CL (sndᵉ Γ) i c) p _

------------------------------------------------------------------------
-- The variable.

mutual
  vz : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw k d) (A : DTw k Γ) → DSec k (ext k Γ A) (rx k (wkm k Γ A) A)
  vz-dsk : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw k d) (A : DTw k Γ) {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (s : CS k Γ σ)
           (q : DSk k Γ A σ s)
         → coeᶠ (apᶠ (DSk k Γ A σ) (wk-S k Γ A σ s q))
                (φ k (wkm k Γ A) A σ (pairCS k Γ A σ s q)
                   (dsk k (ext k Γ A) (rx k (wkm k Γ A) A) (vz k Γ A) σ (pairCS k Γ A σ s q)))
           ≡ᶠ q
  vzL : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw (suc k) d) (A : DTw (suc k) Γ) (σ : Thᵉ (suc k) (suc d))
        (c : CS k (ext k (fstᵉ Γ) (fstᵉ A)) σ) (x : CLΣ k Γ A σ c)
      → sndᵉ (rx (suc k) (wkm (suc k) Γ A) A) σ c x
             (dsk k (ext k (fstᵉ Γ) (fstᵉ A)) (rx k (wkm k (fstᵉ Γ) (fstᵉ A)) (fstᵉ A)) (vz k (fstᵉ Γ) (fstᵉ A)) σ c)
  -- vz's labels at a restricted pair are coercions of the pair's labels.
  vzLc : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw (suc k) d) (A : DTw (suc k) Γ) {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d))
         (sq : Σ (CS (suc k) Γ σ) (DSk (suc k) Γ A σ)) (τ : Thᵉ (suc k) (suc m))
       → CoeOf (vzL k Γ A (σ ⊙ᵉ τ) (res k (ext k (fstᵉ Γ) (fstᵉ A)) σ τ (decΣ k Γ A σ sq)) (labΣ k Γ A σ sq τ))
               (ix {suc k} {suc m}
                   {λ u → sndᵉ A (σ ⊙ᵉ u) (res k (fstᵉ Γ) σ u (LvlR.dec (sndᵉ Γ) σ (fst sq))) (LvlR.lab (sndᵉ Γ) σ (fst sq) u)
                                 (dres k (fstᵉ Γ) (fstᵉ A) σ u (LvlR.dec (sndᵉ Γ) σ (fst sq)) (fst (snd sq)))}
                   (snd (snd sq)) τ)

  vz zero    Γ A = record {}
  vz (suc k) Γ A = vz k (fstᵉ Γ) (fstᵉ A) ,ᵉ vzL k Γ A

  vzL zero    Γ A σ c x = snd x
  vzL (suc k) Γ A σ c x =
    coeᶠ (apᶠ (sndᵉ A σ (fst c) (fst x)) (symᶠ (vz-dsk (suc k) (fstᵉ Γ) (fstᵉ A) σ (fst c) (snd c)))) (snd x)

  vzLc zero    Γ A σ sq τ = cmk reflᶠ reflᶠ
  vzLc (suc k) Γ A σ sq τ = c-co _ _

  vz-dsk zero    Γ A σ s q = reflᶠ
  vz-dsk (suc k) {d} Γ A {m} σ s (q₀ , Q₀) =
    pairᶠ {B = λ r → ΠTh (suc k) (suc m) (F r)} first
          (coe-tab F first (λ τ → R.φL σ sq q' τ (ix {suc k} {suc m} {R.QF σ sq q'} Q' τ))
           ∙ᶠ tab-cong {suc k} {suc m} {F q₀} _ (ix {suc k} {suc m} {F q₀} Q₀) pt
           ∙ᶠ tab-ix {suc k} {suc m} {F q₀} Q₀)
    where
      Γ₀ = fstᵉ Γ
      A₀ = fstᵉ A
      module LΓ = LvlR (sndᵉ Γ)
      sq : Σ (CS (suc k) Γ σ) (DSk (suc k) Γ A σ)
      sq = s , (q₀ , Q₀)
      module R = RxStep k (rx k) (φ k) (φ-nat k) (wkm (suc k) Γ A) A
      q' = dsk k (ext k Γ₀ A₀) (rx k (wkm k Γ₀ A₀) A₀) (vz k Γ₀ A₀) σ (decΣ k Γ A σ sq)
      Q' = snd (dsk (suc k) (ext (suc k) Γ A) (rx (suc k) (wkm (suc k) Γ A) A) (vz (suc k) Γ A) σ sq)
      F : DSk k Γ₀ A₀ σ (LΓ.dec σ s) → Thᵉ (suc k) (suc m) → Set
      F r τ = sndᵉ A (σ ⊙ᵉ τ) (res k Γ₀ σ τ (LΓ.dec σ s)) (LΓ.lab σ s τ) (dres k Γ₀ A₀ σ τ (LΓ.dec σ s) r)
      first : R.φ₁ σ sq q' ≡ᶠ q₀
      first = coe-irrᶠ (apᶠ (DSk k Γ₀ A₀ σ) (symᶠ (symᶠ (wk-S k Γ₀ A₀ σ (LΓ.dec σ s) q₀))))
                       (apᶠ (DSk k Γ₀ A₀ σ) (wk-S k Γ₀ A₀ σ (LΓ.dec σ s) q₀))
                       (φ k (wkm k Γ₀ A₀) A₀ σ (decΣ k Γ A σ sq) q')
              ∙ᶠ vz-dsk k Γ₀ A₀ σ (LΓ.dec σ s) q₀
      pt : (τ : Thᵉ (suc k) (suc m))
         → coeᶠ (apᶠ (λ r → F r τ) first) (R.φL σ sq q' τ (ix {suc k} {suc m} {R.QF σ sq q'} Q' τ))
           ≡ᶠ ix {suc k} {suc m} {F q₀} Q₀ τ
      pt τ = c-same
        (c-∘ (c-co (apᶠ (λ r → F r τ) first) _)
             (c-∘ (R.φL-c σ sq q' τ (ix {suc k} {suc m} {R.QF σ sq q'} Q' τ))
                  (c-∘ (SM.smQc k (ext (suc k) Γ A) (rx (suc k) (wkm (suc k) Γ A) A) (vz (suc k) Γ A) σ sq τ)
                       (vzLc k Γ A σ sq τ))))
        (cmk reflᶠ reflᶠ)
