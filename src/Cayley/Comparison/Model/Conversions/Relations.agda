{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- Conversions between terms and between substitutions in the simplicial
-- model; converting a substitution converts the types and terms it is
-- applied to.
--
--   Teq, teq-dsk   t ≈t t′ for terms of one tower: related below, and at
--                  each face the coerced label (along teq-dsk, the
--                  induced path of boundaries) is the other's.  Not an
--                  outer equality of DSec's: their top labels are outer
--                  functions of the face (no outer funext); teq-refl,
--                  teq-sym, teq-trans by c-same;
--   TeqH           t ≈[ e ] t′ := coeT e t ≈t t′ (heterogeneous);
--   Seq, seq-S     f ≈s g for maps of context towers: related below, and
--                  at each level a path of skeleton maps (mSp) and the
--                  label maps related over the lower path (mLp, as trF
--                  along reflᵉ, the form of mL-lab); seq-S reads the
--                  skeleton path at any level.  mS-res, mS-dec and
--                  mL-lab need no comparison (outer K);
--   rxEq, rxEq-φ   f ≈s g gives Cv (A [f]) (A [g]): labels along trG≡ of
--                  (seq-S, mLp, rxEq-φ); rxEq-φ compares φ f with
--                  φ g ∘ cvS (pairD / trG-tab as φ-nat, c-same);
--   txEq           t [f] ≈[ rxEq ] t [g] (c-sec along seq-S and mLp).
------------------------------------------------------------------------

module Cayley.Comparison.Model.Conversions.Relations where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; reflᵉ ; _≡ᶠ_ ; reflᶠ ; symᶠ ; apᶠ ; coeᶠ ; Thᵉ ; _⊙ᵉ_ ; ΠTh ; ix ; ix-tab ; tab-cong)
open import Cayley.Comparison.Model.OuterTransport using (trF ; trG ; trG≡ ; _∙ᶠ_)
open import Cayley.Comparison.Model.OuterSigma using (ttᵉ ; Σᵉ ; _,ᵉ_ ; fstᵉ ; sndᵉ ; trF⊤ ; pairD ; trG-tab)
open import Cayley.Comparison.Model.OuterPairs using (pairᶠ ; coe-tab)
open import Cayley.Comparison.Model.Contexts
open import Cayley.Comparison.Model.Terms using (⊤ₒ ; DSec ; dsk ; dres-dsk)
open import Cayley.Comparison.Model.Reindexing using (cmk ; c-co ; c-∘ ; c-eq ; c-same ; c-trF ; c-trG ; LvlM ; CMap ; cmS ; rx ; φ ; φ-nat ; module RxStep)
open import Cayley.Comparison.Model.BasedPaths using (c-sec)
open import Cayley.Comparison.Model.Substitution using (tx)
open import Cayley.Comparison.Model.Conversions.Base

------------------------------------------------------------------------
-- The term relation.

mutual
  Teq : (k : ℕᵉ) {d : ℕᵉ} {Γ : CTw k d} {A : DTw k Γ} → DSec k Γ A → DSec k Γ A → SSet
  teq-dsk : (k : ℕᵉ) {d : ℕᵉ} {Γ : CTw k d} {A : DTw k Γ} {t t' : DSec k Γ A} → Teq k t t' → {m : ℕᵉ}
            (σ : Thᵉ (suc m) (suc d)) (s : CS k Γ σ) → dsk k Γ A t σ s ≡ᶠ dsk k Γ A t' σ s

  Teq zero    t t' = ⊤ₒ
  Teq (suc k) {d} {Γ} {A} t t' =
    Σᵉ (Teq k (fstᵉ t) (fstᵉ t'))
       (λ h → (σ : Thᵉ (suc k) (suc d)) (s : CS k (fstᵉ Γ) σ) (x : LvlR.CL (sndᵉ Γ) σ s)
            → coeᶠ (apᶠ (sndᵉ A σ s x) (teq-dsk k h σ s)) (sndᵉ t σ s x) ≡ᶠ sndᵉ t' σ s x)

  teq-dsk zero    h σ s = reflᶠ
  teq-dsk (suc k) {d} {Γ} {A} {t} {t'} h {m} σ s =
    pairᶠ {B = λ r → ΠTh (suc k) (suc m) (F r)} first
          (coe-tab F first (λ τ → coeᶠ (apᶠ (sndᵉ A (σ ⊙ᵉ τ) (c τ) (y τ)) (symᶠ (dres-dsk k Γ₀ A₀ t₀ σ τ s₀))) (sndᵉ t (σ ⊙ᵉ τ) (c τ) (y τ)))
           ∙ᶠ tab-cong {suc k} {suc m} {F (dsk k Γ₀ A₀ t'₀ σ s₀)} _ _ pt)
    where
      Γ₀ = fstᵉ Γ
      A₀ = fstᵉ A
      t₀ = fstᵉ t
      t'₀ = fstᵉ t'
      module L = LvlR (sndᵉ Γ)
      s₀ = L.dec σ s
      c : (τ : Thᵉ (suc k) (suc m)) → CS k Γ₀ (σ ⊙ᵉ τ)
      c τ = res k Γ₀ σ τ s₀
      y : (τ : Thᵉ (suc k) (suc m)) → L.CL (σ ⊙ᵉ τ) (c τ)
      y τ = L.lab σ s τ
      F : DSk k Γ₀ A₀ σ s₀ → Thᵉ (suc k) (suc m) → Set
      F r τ = sndᵉ A (σ ⊙ᵉ τ) (c τ) (y τ) (dres k Γ₀ A₀ σ τ s₀ r)
      first : dsk k Γ₀ A₀ t₀ σ s₀ ≡ᶠ dsk k Γ₀ A₀ t'₀ σ s₀
      first = teq-dsk k (fstᵉ h) σ s₀
      pt : (τ : Thᵉ (suc k) (suc m))
         → coeᶠ (apᶠ (λ r → F r τ) first)
                (coeᶠ (apᶠ (sndᵉ A (σ ⊙ᵉ τ) (c τ) (y τ)) (symᶠ (dres-dsk k Γ₀ A₀ t₀ σ τ s₀))) (sndᵉ t (σ ⊙ᵉ τ) (c τ) (y τ)))
           ≡ᶠ coeᶠ (apᶠ (sndᵉ A (σ ⊙ᵉ τ) (c τ) (y τ)) (symᶠ (dres-dsk k Γ₀ A₀ t'₀ σ τ s₀))) (sndᵉ t' (σ ⊙ᵉ τ) (c τ) (y τ))
      pt τ = c-same
        (c-∘ (c-co _ _) (c-co _ _))
        (c-∘ (c-co _ _) (c-eq (symᶠ (sndᵉ h (σ ⊙ᵉ τ) (c τ) (y τ))) (c-co _ _)))

TeqH : (k : ℕᵉ) {d : ℕᵉ} {Γ : CTw k d} {A B : DTw k Γ} → Cv k Γ A B → DSec k Γ A → DSec k Γ B → SSet
TeqH k e t t' = Teq k (coeT k e t) t'

teq-refl : (k : ℕᵉ) {d : ℕᵉ} {Γ : CTw k d} {A : DTw k Γ} (t : DSec k Γ A) → Teq k t t
teq-refl zero    t = record {}
teq-refl (suc k) t = teq-refl k (fstᵉ t) ,ᵉ (λ σ s x → c-same (c-co _ _) (cmk reflᶠ reflᶠ))

teq-sym : (k : ℕᵉ) {d : ℕᵉ} {Γ : CTw k d} {A : DTw k Γ} {t t' : DSec k Γ A} → Teq k t t' → Teq k t' t
teq-sym zero    h = record {}
teq-sym (suc k) h = teq-sym k (fstᵉ h) ,ᵉ
  (λ σ s x → c-same (c-∘ (c-co _ _) (c-eq (symᶠ (sndᵉ h σ s x)) (c-co _ _))) (cmk reflᶠ reflᶠ))

teq-trans : (k : ℕᵉ) {d : ℕᵉ} {Γ : CTw k d} {A : DTw k Γ} {t t' t'' : DSec k Γ A} → Teq k t t' → Teq k t' t'' → Teq k t t''
teq-trans zero    h h' = record {}
teq-trans (suc k) h h' = teq-trans k (fstᵉ h) (fstᵉ h') ,ᵉ
  (λ σ s x → c-same (c-co _ _)
                    (c-∘ (c-eq (symᶠ (sndᵉ h' σ s x)) (c-co _ _)) (c-eq (symᶠ (sndᵉ h σ s x)) (c-co _ _))))

------------------------------------------------------------------------
-- The substitution relation.

record LvlEq (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw (suc k) d} (f g : CMap (suc k) Δ Γ)
             (p : {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (s : CS k (fstᵉ Δ) σ) → cmS k (fstᵉ f) σ s ≡ᶠ cmS k (fstᵉ g) σ s) : SSet where
  field
    mSp : {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (s : CS (suc k) Δ σ) → LvlM.mS (sndᵉ f) σ s ≡ᶠ LvlM.mS (sndᵉ g) σ s
    mLp : (σ : Thᵉ (suc k) (suc d)) (s : CS k (fstᵉ Δ) σ) (x : LvlR.CL (sndᵉ Δ) σ s)
        → trF {S = λ i → CS k (fstᵉ Γ) i} (λ i c → LvlR.CL (sndᵉ Γ) i c) reflᵉ (p σ s) (LvlM.mL (sndᵉ f) σ s x)
          ≡ᶠ LvlM.mL (sndᵉ g) σ s x

mutual
  Seq : (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw k d} → CMap k Δ Γ → CMap k Δ Γ → SSet
  seq-S : (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw k d} {f g : CMap k Δ Γ} → Seq k f g → {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d))
          (s : CS k Δ σ) → cmS k f σ s ≡ᶠ cmS k g σ s

  Seq zero    f g = ⊤ₒ
  Seq (suc k) f g = Σᵉ (Seq k (fstᵉ f) (fstᵉ g)) (λ h → LvlEq k f g (seq-S k h))

  seq-S zero    h σ s = reflᶠ
  seq-S (suc k) h σ s = LvlEq.mSp (sndᵉ h) σ s

------------------------------------------------------------------------
-- Reindexing along related maps.

mutual
  rxEq : (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw k d} {f g : CMap k Δ Γ} → Seq k f g → (A : DTw k Γ) → Cv k Δ (rx k f A) (rx k g A)
  rxEq-φ : (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw k d} {f g : CMap k Δ Γ} (h : Seq k f g) (A : DTw k Γ) {m : ℕᵉ}
           (σ : Thᵉ (suc m) (suc d)) (s : CS k Δ σ) (q : DSk k Δ (rx k f A) σ s)
         → trF {S = λ i → CS k Γ i} (λ i c → DSk k Γ A i c) reflᵉ (seq-S k h σ s) (φ k f A σ s q)
           ≡ᶠ φ k g A σ s (cvS k (rxEq k h A) σ s q)

  rxEq zero    h A = ttᵉ
  rxEq (suc k) {Δ = Δ} {Γ} {f} {g} h A = rxEq k (fstᵉ h) (fstᵉ A) ,ᵉ
    (λ σ s x q → trG≡ {S = λ i → CS k (fstᵉ Γ) i} {T = λ i c → LvlR.CL (sndᵉ Γ) i c} {U = λ i c → DSk k (fstᵉ Γ) (fstᵉ A) i c}
                      (sndᵉ A) reflᵉ (seq-S k (fstᵉ h) σ s) (LvlEq.mLp (sndᵉ h) σ s x) (rxEq-φ k (fstᵉ h) (fstᵉ A) σ s q))

  rxEq-φ zero    h A σ s q = reflᶠ
  rxEq-φ (suc k) {d} {Δ} {Γ} {f} {g} h A {m} σ s (q , Q) =
    pairD {S = λ i → CS (suc k) Γ i} {A = λ i c → DSk k Γ₀ A₀ i (LΓ.dec i c)} {B = λ i c r → ΠTh (suc k) (suc m) (Rf.GΓ i c r)}
          reflᵉ (H.mSp σ s) pa
          (trG-tab {S = λ i → CS (suc k) Γ i} {T = λ i c → DSk k Γ₀ A₀ i (LΓ.dec i c)} Rf.GΓ reflᵉ (H.mSp σ s) pa
                   (λ τ → Rf.φL σ s q τ (ix {suc k} {suc m} {Rf.QF σ s q} Q τ))
           ∙ᶠ tab-cong {suc k} {suc m} {Rf.GΓ σ (Mg.mS σ s) (Rg.φ₁ σ s q')} _ _ pt)
    where
      Δ₀ = fstᵉ Δ
      Γ₀ = fstᵉ Γ
      A₀ = fstᵉ A
      f₀ = fstᵉ f
      g₀ = fstᵉ g
      h₀ = fstᵉ h
      module H = LvlEq (sndᵉ h)
      module Rf = RxStep k (rx k) (φ k) (φ-nat k) f A
      module Rg = RxStep k (rx k) (φ k) (φ-nat k) g A
      module Mf = LvlM (sndᵉ f)
      module Mg = LvlM (sndᵉ g)
      module LΔ = LvlR (sndᵉ Δ)
      module LΓ = LvlR (sndᵉ Γ)
      e = rxEq (suc k) {Δ = Δ} {Γ} {f} {g} h A
      module CS = CvStep k (Cv k) (cvS k) (cvS-nat k) {Γ = Δ} (rx (suc k) f A) (rx (suc k) g A) (fstᵉ e) (sndᵉ e)
      q' = cvS k (rxEq k h₀ A₀) σ (LΔ.dec σ s) q
      Q'' = snd (cvS (suc k) {Γ = Δ} {rx (suc k) f A} {rx (suc k) g A} e σ s (q , Q))
      pa : trF {S = λ i → CS (suc k) Γ i} (λ i c → DSk k Γ₀ A₀ i (LΓ.dec i c)) reflᵉ (H.mSp σ s) (Rf.φ₁ σ s q) ≡ᶠ Rg.φ₁ σ s q'
      pa = c-same
        (c-∘ (c-trF {S = λ i → CS (suc k) Γ i} (λ i c → DSk k Γ₀ A₀ i (LΓ.dec i c)) reflᵉ (H.mSp σ s) (Rf.φ₁ σ s q)) (c-co _ _))
        (c-∘ (c-co _ _)
             (c-eq (symᶠ (rxEq-φ k h₀ A₀ σ (LΔ.dec σ s) q))
                   (c-trF {S = λ i → CS k Γ₀ i} (λ i c → DSk k Γ₀ A₀ i c) reflᵉ (seq-S k h₀ σ (LΔ.dec σ s))
                          (φ k f₀ A₀ σ (LΔ.dec σ s) q))))
      pt : (τ : Thᵉ (suc k) (suc m))
         → trG {S = λ i → CS (suc k) Γ i} {T = λ i c → DSk k Γ₀ A₀ i (LΓ.dec i c)} {U = λ _ _ → ⊤} (λ i c r _ → Rf.GΓ i c r τ)
               reflᵉ (H.mSp σ s) pa (trF⊤ {S = λ i → CS (suc k) Γ i} reflᵉ (H.mSp σ s))
               (Rf.φL σ s q τ (ix {suc k} {suc m} {Rf.QF σ s q} Q τ))
           ≡ᶠ Rg.φL σ s q' τ (ix {suc k} {suc m} {Rg.QF σ s q'} Q'' τ)
      pt τ = c-same
        (c-∘ (c-trG {S = λ i → CS (suc k) Γ i} {T = λ i c → DSk k Γ₀ A₀ i (LΓ.dec i c)} {U = λ _ _ → ⊤} (λ i c r _ → Rf.GΓ i c r τ)
                    reflᵉ (H.mSp σ s) pa (trF⊤ {S = λ i → CS (suc k) Γ i} reflᵉ (H.mSp σ s))
                    (Rf.φL σ s q τ (ix {suc k} {suc m} {Rf.QF σ s q} Q τ)))
             (Rf.φL-c σ s q τ (ix {suc k} {suc m} {Rf.QF σ s q} Q τ)))
        (c-∘ (Rg.φL-c σ s q' τ (ix {suc k} {suc m} {Rg.QF σ s q'} Q'' τ))
             (c-eq (ix-tab {suc k} {suc m} {CS.FB' σ s q'} (λ τ' → CS.cvL σ s q τ' (ix {suc k} {suc m} {CS.FA' σ s q} Q τ')) τ)
                   (CS.cvL-c σ s q τ (ix {suc k} {suc m} {CS.FA' σ s q} Q τ))))

------------------------------------------------------------------------
-- Reindexing of terms along related maps.

txEq : (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw k d} {f g : CMap k Δ Γ} (h : Seq k f g) (A : DTw k Γ) (t : DSec k Γ A)
     → TeqH k (rxEq k h A) (tx k f A t) (tx k g A t)
txEq zero    h A t = record {}
txEq (suc k) {Δ = Δ} {Γ} {f} {g} h A t = txEq k (fstᵉ h) (fstᵉ A) (fstᵉ t) ,ᵉ
  (λ σ s x → c-same
     (c-∘ (c-co _ _) (c-∘ (c-co _ _) (c-∘ (c-co _ _) (c-co _ _))))
     (c-∘ (c-co _ _)
          (c-sec {S = λ i → CS k (fstᵉ Γ) i} {T = λ i c → LvlR.CL (sndᵉ Γ) i c}
                 (λ i c y → sndᵉ A i c y (dsk k (fstᵉ Γ) (fstᵉ A) (fstᵉ t) i c)) (sndᵉ t)
                 reflᵉ (seq-S k (fstᵉ h) σ s) (LvlEq.mLp (sndᵉ h) σ s x))))
