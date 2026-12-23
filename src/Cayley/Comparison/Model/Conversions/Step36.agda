{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- The J rule for terms commutes with a morphism of based path spaces, as a
-- conversion between terms.
--
-- This puts together the vertices (JNlab0, Conversions.Step14) and the faces
-- of positive dimension (JNlabS, Conversions.Step18), by cases on the level
-- (JNlab); JNt is the conversion.
------------------------------------------------------------------------

module Cayley.Comparison.Model.Conversions.Step36 where

open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; Thᵉ)
open import Cayley.Comparison.Model.OuterSigma using (_,ᵉ_ ; fstᵉ ; sndᵉ)
open import Cayley.Comparison.Model.Contexts
open import Cayley.Comparison.Model.Terms using (DSec)
open import Cayley.Comparison.Model.Reindexing using (CoeOf ; c-co ; c-∘ ; c-same ; LvlM ; CMap ; cmS ; rx)
open import Cayley.Comparison.Model.Substitution using (tx)
open import Cayley.Comparison.Model.Reflexivity using (reflV)
open import Cayley.Comparison.Model.J using (Jt ; Jlab)
open import Cayley.Comparison.Model.Conversions.Base using (Cv ; coeT)
open import Cayley.Comparison.Model.Conversions.Relations using (Teq)
open import Cayley.Comparison.Model.Conversions.Step04 using (txc ; coeTc)
open import Cayley.Comparison.Model.Conversions.Step13
open import Cayley.Comparison.Model.Conversions.Step14
open import Cayley.Comparison.Model.Conversions.Step18 using (JNlabS)

------------------------------------------------------------------------
-- Jt along a morphism of based path spaces.

JNlab : (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw (suc k) d} (σ : CMap (suc k) Δ Γ) (A : DTw (suc k) Γ) (a : DSec (suc k) Γ A)
        (A' : DTw (suc k) Δ) (a' : DSec (suc k) Δ A') (eA : Cv (suc k) Δ A' (rx (suc k) σ A)) (ea : EaTy (suc k) σ A a A' a' eA)
        (X : XTy (suc k) σ A A' a') (Y : YTy (suc k) σ A a A' a' X)
        (C : DTw (suc k) (DppN (suc k) Γ A a)) (C' : DTw (suc k) (DppN (suc k) Δ A' a'))
        (eC : Cv (suc k) (DppN (suc k) Δ A' a') C' (rx (suc k) (JN2N (suc k) σ A a A' a' X Y) C))
        (d₁ : DSec (suc k) Γ (rx (suc k) (reflV (suc k) Γ A a) C)) (d₁' : DSec (suc k) Δ (rx (suc k) (reflV (suc k) Δ A' a') C'))
      → Teq k {Γ = fstᵉ (DppN (suc k) Δ A' a')} {fstᵉ (rx (suc k) (JN2N (suc k) σ A a A' a' X Y) C)}
            (fstᵉ (coeT (suc k) {Γ = DppN (suc k) Δ A' a'} {C'} {rx (suc k) (JN2N (suc k) σ A a A' a' X Y) C} eC (Jt (suc k) Δ A' a' C' d₁')))
            (fstᵉ (tx (suc k) (JN2N (suc k) σ A a A' a' X Y) C (Jt (suc k) Γ A a C d₁)))
      → SecRel (suc k) σ (rx (suc k) (reflV (suc k) Γ A a) C) (rx (suc k) (reflV (suc k) Δ A' a') C') d₁ d₁'
      → (σ' : Thᵉ (suc k) (suc d)) (c : CS k (fstᵉ (DppN (suc k) Δ A' a')) σ') (x : LvlR.CL (sndᵉ (DppN (suc k) Δ A' a')) σ' c)
      → CoeOf (Jlab k Δ A' a' C' d₁' σ' c x)
              (Jlab k Γ A a C d₁ σ' (cmS k (fstᵉ (JN2N (suc k) σ A a A' a' X Y)) σ' c) (LvlM.mL (sndᵉ (JN2N (suc k) σ A a A' a' X Y)) σ' c x))
JNlab zero    σ A a A' a' eA ea X Y C C' eC d₁ d₁' ih hd = JNlab0 σ A a A' a' eA ea X Y C C' eC d₁ d₁' hd
JNlab (suc k) σ A a A' a' eA ea X Y C C' eC d₁ d₁' ih hd = JNlabS k σ A a A' a' eA ea X Y C C' eC d₁ d₁' ih hd

JNt : (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw k d} (σ : CMap k Δ Γ) (A : DTw k Γ) (a : DSec k Γ A) (A' : DTw k Δ) (a' : DSec k Δ A')
      (eA : Cv k Δ A' (rx k σ A)) (ea : EaTy k σ A a A' a' eA) (X : XTy k σ A A' a') (Y : YTy k σ A a A' a' X)
      (C : DTw k (DppN k Γ A a)) (C' : DTw k (DppN k Δ A' a'))
      (eC : Cv k (DppN k Δ A' a') C' (rx k (JN2N k σ A a A' a' X Y) C))
      (d₁ : DSec k Γ (rx k (reflV k Γ A a) C)) (d₁' : DSec k Δ (rx k (reflV k Δ A' a') C'))
    → SecRel k σ (rx k (reflV k Γ A a) C) (rx k (reflV k Δ A' a') C') d₁ d₁'
    → Teq k {Γ = DppN k Δ A' a'} {rx k (JN2N k σ A a A' a' X Y) C}
          (coeT k {Γ = DppN k Δ A' a'} {C'} {rx k (JN2N k σ A a A' a' X Y) C} eC (Jt k Δ A' a' C' d₁'))
          (tx k (JN2N k σ A a A' a' X Y) C (Jt k Γ A a C d₁))
JNt zero    σ A a A' a' eA ea X Y C C' eC d₁ d₁' hd = record {}
JNt (suc k) {d} {Δ} {Γ} σ A a A' a' eA ea X Y C C' eC d₁ d₁' hd =
  ih ,ᵉ (λ σ' c x → c-same (c-∘ (c-co _ _)
                                (c-∘ (coeTc k {Γ = DppN (suc k) Δ A' a'} {C'} {rx (suc k) G C} eC J' σ' c x)
                                     (JNlab k σ A a A' a' eA ea X Y C C' eC d₁ d₁' ih hd σ' c x)))
                           (txc k G C J σ' c x))
  where
    G = JN2N (suc k) σ A a A' a' X Y
    J' = Jt (suc k) Δ A' a' C' d₁'
    J = Jt (suc k) Γ A a C d₁
    ih = JNt k (fstᵉ σ) (fstᵉ A) (fstᵉ a) (fstᵉ A') (fstᵉ a') (fstᵉ eA) (fstᵉ ea) (fstᵉ X) (fstᵉ Y) (fstᵉ C) (fstᵉ C') (fstᵉ eC)
             (fstᵉ d₁) (fstᵉ d₁') (fstᵉ hd)
