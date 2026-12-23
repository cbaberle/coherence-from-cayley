{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- The J rule for terms commutes with a morphism of based path spaces, at the
-- vertices of the simplex.
--
--   DppN, XTy, YTy, EaTy
--                  Δ ▷ A′ ▷ IdV A′ a′, and the types of JN's X, Y, ea;
--   JNlab0         at level zero both of Jt's labels are Interp's Jstd
--                  (Interp's J at vertices), related by
--                  Conversions.Step10.Jstd-rel: the base points by Hat, the
--                  motives by eC's label equality at JN2N's image (whose
--                  labels are coercions: coeTc, txc, vzLs), the base cases
--                  by SecRel.
-- The labels above level zero are in Conversions.Step15 to Step18; JNlab and
-- JNt, Jt along the morphism, are in Conversions.Step36.
------------------------------------------------------------------------

module Cayley.Comparison.Model.Conversions.Step14 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; _≡ᶠ_ ; reflᶠ ; apᶠ ; Thᵉ)
open import Cayley.Comparison.Model.OuterTransport using (_∙ᶠ_)
open import Cayley.Comparison.Model.OuterSigma using (fstᵉ ; sndᵉ)
open import Cayley.Comparison.Model.Contexts
open import Cayley.Comparison.Model.Terms using (ext ; DSec)
open import Cayley.Comparison.Model.Reindexing using (CoeOf ; c-∘ ; c-inv ; LvlM ; CMap ; cmS ; rx)
open import Cayley.Comparison.Model.Substitution using (tx ; wkm ; vz)
open import Cayley.Comparison.Model.MapComposition using (cm∘)
open import Cayley.Comparison.Model.BasedPaths using (P)
open import Cayley.Comparison.Model.Reflexivity using (reflV)
open import Cayley.Comparison.Model.J using (Jlab)
open import Cayley.Comparison.Model.Conversions.Base using (Cv ; coeT)
open import Cayley.Comparison.Model.Conversions.Relations using (Teq)
open import Cayley.Comparison.Model.Conversions.Step03 using (vzLs)
open import Cayley.Comparison.Model.Conversions.Step04 using (txc ; coeTc)
open import Cayley.Comparison.Model.Conversions.Step08
open import Cayley.Comparison.Model.Conversions.Step12
open import Cayley.Comparison.Model.Conversions.Step10 using (Jstd-rel)
open import Cayley.Comparison.Model.Conversions.Step13

------------------------------------------------------------------------
-- JN's data, named once.

DppN : (k : ℕᵉ) {d : ℕᵉ} (Δ : CTw k d) (A' : DTw k Δ) (a' : DSec k Δ A') → CTw k d
DppN k Δ A' a' = ext k (ext k Δ A') (P k Δ A' a')

XTy : (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw k d} (σ : CMap k Δ Γ) (A : DTw k Γ) (A' : DTw k Δ) (a' : DSec k Δ A') → SSet₁
XTy k {Δ = Δ} σ A A' a' =
  Cv k (DppN k Δ A' a') (rx k (wkm k (ext k Δ A') (P k Δ A' a')) (rx k (wkm k Δ A') A')) (rx k (cm∘ k σ (wk2N k Δ A' a')) A)

YTy : (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw k d} (σ : CMap k Δ Γ) (A : DTw k Γ) (a : DSec k Γ A) (A' : DTw k Δ) (a' : DSec k Δ A')
    → XTy k σ A A' a' → SSet₁
YTy k {Δ = Δ} {Γ} σ A a A' a' X =
  Cv k (DppN k Δ A' a') (rx k (wkm k (ext k Δ A') (P k Δ A' a')) (P k Δ A' a')) (rx k (JN1N k σ A A' a' X) (P k Γ A a))

EaTy : (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw k d} (σ : CMap k Δ Γ) (A : DTw k Γ) (a : DSec k Γ A) (A' : DTw k Δ) (a' : DSec k Δ A')
     → Cv k Δ A' (rx k σ A) → SSet
EaTy k {Δ = Δ} σ A a A' a' eA = Teq k {Γ = Δ} {rx k σ A} (coeT k {Γ = Δ} {A'} {rx k σ A} eA a') (tx k σ A a)

------------------------------------------------------------------------
-- Labels at level zero.

JNlab0 : {d : ℕᵉ} {Δ Γ : CTw (suc zero) d} (σ : CMap (suc zero) Δ Γ) (A : DTw (suc zero) Γ) (a : DSec (suc zero) Γ A)
         (A' : DTw (suc zero) Δ) (a' : DSec (suc zero) Δ A') (eA : Cv (suc zero) Δ A' (rx (suc zero) σ A))
         (ea : EaTy (suc zero) σ A a A' a' eA) (X : XTy (suc zero) σ A A' a') (Y : YTy (suc zero) σ A a A' a' X)
         (C : DTw (suc zero) (DppN (suc zero) Γ A a)) (C' : DTw (suc zero) (DppN (suc zero) Δ A' a'))
         (eC : Cv (suc zero) (DppN (suc zero) Δ A' a') C' (rx (suc zero) (JN2N (suc zero) σ A a A' a' X Y) C))
         (d₁ : DSec (suc zero) Γ (rx (suc zero) (reflV (suc zero) Γ A a) C))
         (d₁' : DSec (suc zero) Δ (rx (suc zero) (reflV (suc zero) Δ A' a') C'))
       → SecRel (suc zero) σ (rx (suc zero) (reflV (suc zero) Γ A a) C) (rx (suc zero) (reflV (suc zero) Δ A' a') C') d₁ d₁'
       → (σ' : Thᵉ (suc zero) (suc d)) (c : CS zero (fstᵉ (DppN (suc zero) Δ A' a')) σ')
         (x : LvlR.CL (sndᵉ (DppN (suc zero) Δ A' a')) σ' c)
       → CoeOf (Jlab zero Δ A' a' C' d₁' σ' c x)
               (Jlab zero Γ A a C d₁ σ' (cmS zero (fstᵉ (JN2N (suc zero) σ A a A' a' X Y)) σ' c)
                     (LvlM.mL (sndᵉ (JN2N (suc zero) σ A a A' a' X Y)) σ' c x))
JNlab0 {d} {Δ} {Γ} σ A a A' a' eA ea X Y C C' eC d₁ d₁' hd σ' c x =
  Jstd-rel (Hat zero σ A a A' a' eA ea σ' tt γ {tt} reflᶠ {γ*} reflᶠ)
           {P' = λ z r → sndᵉ C' σ' tt ((γ , z) , r) tt} {P = λ z r → sndᵉ C σ' tt ((γ* , z) , r) tt}
           hCf {sndᵉ d₁' σ' tt γ} {sndᵉ d₁ σ' tt γ*} (c-inv (sndᵉ hd σ' tt γ)) (snd x) _ (hyG c x) (hpG c x)
  where
    G = JN2N (suc zero) σ A a A' a' X Y
    γ = fst (fst x)
    γ* = fst (fst (LvlM.mL (sndᵉ G) σ' c x))
    hyG : (c' : CS zero (fstᵉ (DppN (suc zero) Δ A' a')) σ') (x' : LvlR.CL (sndᵉ (DppN (suc zero) Δ A' a')) σ' c')
        → CoeOf (sndᵉ (coeT (suc zero) {Γ = DppN (suc zero) Δ A' a'}
                              {rx (suc zero) (wkm (suc zero) (ext (suc zero) Δ A') (P (suc zero) Δ A' a')) (rx (suc zero) (wkm (suc zero) Δ A') A')}
                              {rx (suc zero) (cm∘ (suc zero) σ (wk2N (suc zero) Δ A' a')) A} X (vz1N (suc zero) Δ A' a')) σ' c' x')
                (snd (fst x'))
    hyG c' x' =
      c-∘ (coeTc zero {Γ = DppN (suc zero) Δ A' a'}
                 {rx (suc zero) (wkm (suc zero) (ext (suc zero) Δ A') (P (suc zero) Δ A' a')) (rx (suc zero) (wkm (suc zero) Δ A') A')}
                 {rx (suc zero) (cm∘ (suc zero) σ (wk2N (suc zero) Δ A' a')) A} X (vz1N (suc zero) Δ A' a') σ' c' x')
          (c-∘ (txc zero (wkm (suc zero) (ext (suc zero) Δ A') (P (suc zero) Δ A' a')) (rx (suc zero) (wkm (suc zero) Δ A') A')
                    (vz (suc zero) Δ A') σ' c' x')
               (vzLs zero Δ A' σ' tt (fst x')))
    hpG : (c' : CS zero (fstᵉ (DppN (suc zero) Δ A' a')) σ') (x' : LvlR.CL (sndᵉ (DppN (suc zero) Δ A' a')) σ' c')
        → CoeOf (sndᵉ (coeT (suc zero) {Γ = DppN (suc zero) Δ A' a'}
                              {rx (suc zero) (wkm (suc zero) (ext (suc zero) Δ A') (P (suc zero) Δ A' a')) (P (suc zero) Δ A' a')}
                              {rx (suc zero) (JN1N (suc zero) σ A A' a' X) (P (suc zero) Γ A a)} Y
                              (vz (suc zero) (ext (suc zero) Δ A') (P (suc zero) Δ A' a'))) σ' c' x')
                (snd x')
    hpG c' x' =
      c-∘ (coeTc zero {Γ = DppN (suc zero) Δ A' a'}
                 {rx (suc zero) (wkm (suc zero) (ext (suc zero) Δ A') (P (suc zero) Δ A' a')) (P (suc zero) Δ A' a')}
                 {rx (suc zero) (JN1N (suc zero) σ A A' a' X) (P (suc zero) Γ A a)} Y
                 (vz (suc zero) (ext (suc zero) Δ A') (P (suc zero) Δ A' a')) σ' c' x')
          (vzLs zero (ext (suc zero) Δ A') (P (suc zero) Δ A' a') σ' c' x')
    hCf : (y₁ : sndᵉ A' σ' tt γ tt) (p₁ : sndᵉ a' σ' tt γ ≡ y₁) (y₂ : sndᵉ A σ' tt γ* tt) (p₂ : sndᵉ a σ' tt γ* ≡ y₂)
        → CoeOf y₂ y₁ → CoeOf p₂ p₁
        → sndᵉ C' σ' tt ((γ , y₁) , p₁) tt ≡ᶠ sndᵉ C σ' tt ((γ* , y₂) , p₂) tt
    hCf y₁ p₁ y₂ p₂ h₁ h₂ =
      sndᵉ eC σ' tt ((γ , y₁) , p₁) tt
      ∙ᶠ apᶠ (λ z → sndᵉ C σ' tt z tt)
             (pair≡ (pair≡ reflᶠ (c-∘ h₁ (c-inv (hyG tt ((γ , y₁) , p₁))))) (c-∘ h₂ (c-inv (hpG tt ((γ , y₁) , p₁)))))
