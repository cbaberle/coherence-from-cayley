{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- A map into the context of one object is determined by its object labels.
--
-- No face is involved.  Step35 and Step66 use this to compare maps without
-- comparing their boundaries.
--
--   tO O g         the term of O [!] read off g : Θ → ε ▷ O through the
--                  variable: coe (εη) (coe ([∘]T⁻¹) (vz [g]));
--   ηO O g         g ≈s ⟨! , tO g⟩ (id∘, ηs, pm∘, pmC along εη);
--   tOc            tO g's label is a coercion of g's O-label (coeTc,
--                  txc, vzLs);
--   MLab, teqO     if at every level g′'s O-labels are coercions of g's,
--                  then tO g ≈t tO g′: one c-same per level;
--   seqε           hence g ≈s g′ (ηO, pmC, ηO).
-- The skeletons never enter: the boundaries of the two terms are related
-- by Teq's own teq-dsk, inside pmC.
------------------------------------------------------------------------

module Cayley.Comparison.Model.FaceRestriction.Step34 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; Thᵉ)
open import Cayley.Comparison.Model.OuterSigma using (⊤ᵉ₁ ; Σᵉ ; _,ᵉ_ ; fstᵉ ; sndᵉ)
open import Cayley.Comparison.Model.Contexts using (CTw ; CS ; DTw ; module LvlR)
open import Cayley.Comparison.Model.Terms using (ε ; ext ; DSec)
open import Cayley.Comparison.Model.Reindexing using (CoeOf ; c-co ; c-∘ ; c-inv ; c-same ; LvlM ; CMap ; cmS ; rx ; !m)
open import Cayley.Comparison.Model.SectionMaps using (pm)
open import Cayley.Comparison.Model.Substitution using (wkm ; vz ; tx)
open import Cayley.Comparison.Model.MapComposition using (cm∘)
open import Cayley.Comparison.Model.Conversions.Base using (coeT ; cv-sym)
open import Cayley.Comparison.Model.Conversions.Relations using (Teq ; Seq ; rxEq ; teq-refl)
open import Cayley.Comparison.Model.Conversions.Step01 using (compT ; seq-refl ; seq-sym ; seq-trans ; id∘)
open import Cayley.Comparison.Model.Conversions.Step03 using (sndΣ ; vzLs ; pmC ; pm∘ ; ηs ; ∘C ; εη)
open import Cayley.Comparison.Model.Conversions.Step04 using (txc ; coeTc)

tO : (k : ℕᵉ) {d : ℕᵉ} {Θ : CTw k d} (O' : DTw k (ε k {d})) (g : CMap k Θ (ext k (ε k) O'))
   → DSec k Θ (rx k (!m k Θ) O')
tO k {Θ = Θ} O' g =
  coeT k {Γ = Θ} {rx k (cm∘ k (wkm k (ε k) O') g) O'} {rx k (!m k Θ) O'} (rxEq k (εη k (cm∘ k (wkm k (ε k) O') g)) O')
    (coeT k {Γ = Θ} {rx k g (rx k (wkm k (ε k) O') O')} {rx k (cm∘ k (wkm k (ε k) O') g) O'}
          (cv-sym k {Γ = Θ} {rx k (cm∘ k (wkm k (ε k) O') g) O'} {rx k g (rx k (wkm k (ε k) O') O')}
                  (compT k (wkm k (ε k) O') g O'))
          (tx k g (rx k (wkm k (ε k) O') O') (vz k (ε k) O')))

ηO : (k : ℕᵉ) {d : ℕᵉ} {Θ : CTw k d} (O' : DTw k (ε k {d})) (g : CMap k Θ (ext k (ε k) O'))
   → Seq k g (pm k (!m k Θ) O' (tO k O' g))
ηO k {Θ = Θ} O' g =
  seq-trans k (seq-sym k (id∘ k g))
    (seq-trans k (∘C k (ηs k (ε k) O') (seq-refl k g))
      (seq-trans k (pm∘ k W O' V g e)
        (pmC k (εη k (cm∘ k W g)) O' (teq-refl k (tO k O' g)))))
  where
    W = wkm k (ε k) O'
    V = vz k (ε k) O'
    e = cv-sym k {Γ = Θ} {rx k (cm∘ k W g) O'} {rx k g (rx k W O')} (compT k W g O')

tOc : (k : ℕᵉ) {d : ℕᵉ} {Θ : CTw (suc k) d} (O' : DTw (suc k) (ε (suc k) {d})) (g : CMap (suc k) Θ (ext (suc k) (ε (suc k)) O'))
      (σ : Thᵉ (suc k) (suc d)) (s : CS k (fstᵉ Θ) σ) (x : LvlR.CL (sndᵉ Θ) σ s)
    → CoeOf (sndᵉ (tO (suc k) O' g) σ s x) (sndΣ k (ε (suc k)) O' σ (cmS k (fstᵉ g) σ s) (LvlM.mL (sndᵉ g) σ s x))
tOc k {Θ = Θ} O' g σ s x =
  c-∘ (coeTc k {Γ = Θ} {rx (suc k) (cm∘ (suc k) W g) O'} {rx (suc k) (!m (suc k) Θ) O'}
             (rxEq (suc k) (εη (suc k) (cm∘ (suc k) W g)) O') T σ s x)
      (c-∘ (coeTc k {Γ = Θ} {rx (suc k) g (rx (suc k) W O')} {rx (suc k) (cm∘ (suc k) W g) O'} e X σ s x)
           (c-∘ (txc k g (rx (suc k) W O') (vz (suc k) (ε (suc k)) O') σ s x)
                (vzLs k (ε (suc k)) O' σ (cmS k (fstᵉ g) σ s) (LvlM.mL (sndᵉ g) σ s x))))
  where
    W = wkm (suc k) (ε (suc k)) O'
    X = tx (suc k) g (rx (suc k) W O') (vz (suc k) (ε (suc k)) O')
    e = cv-sym (suc k) {Γ = Θ} {rx (suc k) (cm∘ (suc k) W g) O'} {rx (suc k) g (rx (suc k) W O')} (compT (suc k) W g O')
    T = coeT (suc k) {Γ = Θ} {rx (suc k) g (rx (suc k) W O')} {rx (suc k) (cm∘ (suc k) W g) O'} e X

-- g′'s O-labels are coercions of g's, at every level.
MLab : (k : ℕᵉ) {d : ℕᵉ} {Θ : CTw k d} (O' : DTw k (ε k {d})) (g g' : CMap k Θ (ext k (ε k) O')) → SSet₁
MLab zero    O' g g' = ⊤ᵉ₁
MLab (suc k) {d} {Θ} O' g g' =
  Σᵉ (MLab k (fstᵉ O') (fstᵉ g) (fstᵉ g'))
     (λ _ → (σ : Thᵉ (suc k) (suc d)) (s : CS k (fstᵉ Θ) σ) (x : LvlR.CL (sndᵉ Θ) σ s)
          → CoeOf (sndΣ k (ε (suc k)) O' σ (cmS k (fstᵉ g') σ s) (LvlM.mL (sndᵉ g') σ s x))
                  (sndΣ k (ε (suc k)) O' σ (cmS k (fstᵉ g) σ s) (LvlM.mL (sndᵉ g) σ s x)))

teqO : (k : ℕᵉ) {d : ℕᵉ} {Θ : CTw k d} (O' : DTw k (ε k {d})) (g g' : CMap k Θ (ext k (ε k) O'))
     → MLab k O' g g'
     → Teq k {Γ = Θ} {rx k (!m k Θ) O'}
           (coeT k {Γ = Θ} {rx k (!m k Θ) O'} {rx k (!m k Θ) O'} (rxEq k (seq-refl k (!m k Θ)) O') (tO k O' g)) (tO k O' g')
teqO zero    O' g g' ml = record {}
teqO (suc k) {Θ = Θ} O' g g' ml = teqO k (fstᵉ O') (fstᵉ g) (fstᵉ g') (fstᵉ ml) ,ᵉ
  (λ σ s x → c-same (c-co _ _)
     (c-∘ (tOc k O' g' σ s x)
          (c-∘ (sndᵉ ml σ s x)
               (c-inv (c-∘ (coeTc k {Γ = Θ} {rx (suc k) (!m (suc k) Θ) O'} {rx (suc k) (!m (suc k) Θ) O'}
                                  (rxEq (suc k) (seq-refl (suc k) (!m (suc k) Θ)) O') (tO (suc k) O' g) σ s x)
                           (tOc k O' g σ s x))))))

seqε : (k : ℕᵉ) {d : ℕᵉ} {Θ : CTw k d} (O' : DTw k (ε k {d})) (g g' : CMap k Θ (ext k (ε k) O'))
     → MLab k O' g g' → Seq k g g'
seqε k {Θ = Θ} O' g g' ml =
  seq-trans k (ηO k O' g)
    (seq-trans k (pmC k (seq-refl k (!m k Θ)) O' (teqO k O' g g' ml)) (seq-sym k (ηO k O' g')))
