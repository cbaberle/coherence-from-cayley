{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- The J rule for terms commutes with a morphism of based path spaces, at
-- triangles, and so at every face of positive dimension.
--
-- JL2 compares At's JT on both sides by Conversions.Step11.JT-rel:
--   CFe, CFd       C's labels at JN2N's image (the triangle motive), over
--                  equal (CFe) or DCo-related (CFd) skeleta;
--   TriM, TriCΔ,   the triangle's skeleta, P-labels and C-skeleta at JT's
--   TriCΓ, hCT     variables, in At's own form (TΔ.Cᵀ is TriCΔ's form by
--                  reflᶠ), so that no component is left to unification;
--   dT             the triangle base (dᵀ-c, SecRel);
--   dqO … hp'      JN2N's image's DCo and label coercions (JLB's dq, dr,
--                  hyG, hpG), carried to the package pk along ePk (tr4),
--                  each stated in At's names;
--   TR, lab-res    Jt's label at the image is At's at pk (capd4 along ePk).
-- JNlabS: levels 1 / 2 / ≥ 3 are Conversions.Step15.JL1, JL2,
-- Conversions.Step15.JLT with PLeq.
------------------------------------------------------------------------

module Cayley.Comparison.Model.Conversions.Step18 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; _≡ᶠ_ ; reflᶠ ; symᶠ ; apᶠ ; coeᶠ ; Thᵉ ; _⊙ᵉ_)
open import Cayley.Comparison.Model.OuterSigma using (ttᵉ ; _,ᵉ_ ; fstᵉ ; sndᵉ)
open import Cayley.Comparison.Model.Contexts
open import Cayley.Comparison.Model.Terms using (ext ; DSec)
open import Cayley.Comparison.Model.Reindexing using (CoeOf ; c-co ; c-∘ ; c-inv ; LvlM ; CMap ; cmS ; rx)
open import Cayley.Comparison.Model.Substitution using (tx)
open import Cayley.Comparison.Model.BasedPaths using (Plab)
open import Cayley.Comparison.Model.Reflexivity using (reflV)
open import Cayley.Comparison.Model.J using (Jt ; Jlab)
open import Cayley.Comparison.Model.JTriangles using (e01 ; e12 ; e02 ; v₀ ; v₁ ; v₂)
open import Cayley.Comparison.Model.Conversions.Base using (Cv ; coeT)
open import Cayley.Comparison.Model.Conversions.Relations using (Teq)
open import Cayley.Comparison.Model.Conversions.Step08
open import Cayley.Comparison.Model.Conversions.Step09
open import Cayley.Comparison.Model.Conversions.Step12
open import Cayley.Comparison.Model.Conversions.Step13
open import Cayley.Comparison.Model.Conversions.Step14
open import Cayley.Comparison.Model.Conversions.Step10 using (three ; three₂)
open import Cayley.Comparison.Model.Conversions.Step11 using (TRel ; JT-rel)
open import Cayley.Comparison.Model.Conversions.Step15
open import Cayley.Comparison.Model.Conversions.Step16
open import Cayley.Comparison.Model.Conversions.Step17
open import Cayley.Correctness.Syntax.RelationalModel using (PathOver2)
open import Cayley.Comparison.Naturality.Triangles.Generic using (PO3)
open import Cayley.Comparison.Model.JUpToEquality using (coe-sym)
open import Cayley.Comparison.Model.IdentityLayers using (ap3ᶠ)
open import Cayley.Comparison.Model.JTriangles using (PF2s-unf)

module JL2 {d : ℕᵉ} {Δ Γ : CTw (suc (suc (suc zero))) d} (σ : CMap (suc (suc (suc zero))) Δ Γ) (A : DTw (suc (suc (suc zero))) Γ)
         (a : DSec (suc (suc (suc zero))) Γ A) (A' : DTw (suc (suc (suc zero))) Δ) (a' : DSec (suc (suc (suc zero))) Δ A')
         (eA : Cv (suc (suc (suc zero))) Δ A' (rx (suc (suc (suc zero))) σ A)) (ea : EaTy (suc (suc (suc zero))) σ A a A' a' eA)
         (X : XTy (suc (suc (suc zero))) σ A A' a') (Y : YTy (suc (suc (suc zero))) σ A a A' a' X)
         (C : DTw (suc (suc (suc zero))) (DppN (suc (suc (suc zero))) Γ A a)) (C' : DTw (suc (suc (suc zero))) (DppN (suc (suc (suc zero))) Δ A' a'))
         (eC : Cv (suc (suc (suc zero))) (DppN (suc (suc (suc zero))) Δ A' a') C' (rx (suc (suc (suc zero))) (JN2N (suc (suc (suc zero))) σ A a A' a' X Y) C))
         (d₁ : DSec (suc (suc (suc zero))) Γ (rx (suc (suc (suc zero))) (reflV (suc (suc (suc zero))) Γ A a) C))
         (d₁' : DSec (suc (suc (suc zero))) Δ (rx (suc (suc (suc zero))) (reflV (suc (suc (suc zero))) Δ A' a') C'))
         (ih : Teq (suc (suc zero)) {Γ = fstᵉ (DppN (suc (suc (suc zero))) Δ A' a')}
             {fstᵉ (rx (suc (suc (suc zero))) (JN2N (suc (suc (suc zero))) σ A a A' a' X Y) C)}
             (fstᵉ (coeT (suc (suc (suc zero))) {Γ = DppN (suc (suc (suc zero))) Δ A' a'} {C'} {rx (suc (suc (suc zero))) (JN2N (suc (suc (suc zero))) σ A a A' a' X Y) C}
                         eC (Jt (suc (suc (suc zero))) Δ A' a' C' d₁')))
             (fstᵉ (tx (suc (suc (suc zero))) (JN2N (suc (suc (suc zero))) σ A a A' a' X Y) C (Jt (suc (suc (suc zero))) Γ A a C d₁))))
         (hd : SecRel (suc (suc (suc zero))) σ (rx (suc (suc (suc zero))) (reflV (suc (suc (suc zero))) Γ A a) C) (rx (suc (suc (suc zero))) (reflV (suc (suc (suc zero))) Δ A' a') C') d₁ d₁')
         (σ' : Thᵉ (suc (suc (suc zero))) (suc d)) (c : CS (suc (suc zero)) (fstᵉ (DppN (suc (suc (suc zero))) Δ A' a')) σ')
         (x : LvlR.CL (sndᵉ (DppN (suc (suc (suc zero))) Δ A' a')) σ' c) where
  open JLB (suc zero) {d} {Δ} {Γ} σ A a A' a' eA ea X Y C C' eC d₁ d₁' ih hd σ' c x
  open JL2A {d} {Δ} {Γ} σ A a A' a' eA ea X Y C C' eC d₁ d₁' ih hd σ' c x

  ------------------------------------------------------------------
  -- The triangle.

  -- C's labels at JN2N's image (the triangle motive), with the boundary
  -- lemma, at related skeleta (JL1's CFe one level up).
  CFe : (q' : DSk (suc (suc zero)) Δ₀ A'₀ σ' s₀) (r' : DSk (suc (suc zero)) (ext (suc (suc zero)) Δ₀ A'₀) P'₀ σ' (s₀ , q'))
        (y' : sndᵉ A' σ' s₀ γ q') (p' : Plab (suc (suc zero)) Δ A' a' σ' (s₀ , q') (γ , y') r')
        (k' : DSk (suc (suc zero)) Dpp₀ C'₀ σ' ((s₀ , q') , r'))
        (q'* : DSk (suc (suc zero)) Γ₀ A₀ σ' sΓ) (r'* : DSk (suc (suc zero)) (ext (suc (suc zero)) Γ₀ A₀) P₀ σ' (sΓ , q'*))
        (y'' : sndᵉ A σ' sΓ γ* q'*) (p'' : Plab (suc (suc zero)) Γ A a σ' (sΓ , q'*) (γ* , y'') r'*)
        (k'' : DSk (suc (suc zero)) DppΓ₀ C₀ σ' ((sΓ , q'*) , r'*))
        (e₁ : Φ̃ q' r' ≡ᶠ q'*)
      → coeᶠ (apᶠ (DSk (suc (suc zero)) (ext (suc (suc zero)) Γ₀ A₀) P₀ σ') (apᶠ (λ z → _,_ {B = DSk (suc (suc zero)) Γ₀ A₀ σ'} sΓ z) e₁))
             (Ψ̃ q' r') ≡ᶠ r'*
      → CoeOf y'' y' → CoeOf p'' p'
      → DCo (suc (suc zero)) {Γ = DppΓ₀} {Dpp₀} {C₀} {C'₀} {suc (suc zero)} {σ'} {(sΓ , q'*) , r'*} {(s₀ , q') , r'} k'' k'
      → sndᵉ C' σ' ((s₀ , q') , r') ((γ , y') , p') k' ≡ᶠ sndᵉ C σ' ((sΓ , q'*) , r'*) ((γ* , y'') , p'') k''
  CFe q' r' y' p' k' .(Φ̃ q' r') .(Ψ̃ q' r') y'' p'' k'' reflᶠ reflᶠ hy' hp' hk =
    HAt (suc (suc zero)) {Δ = Dpp} {DppΓ} G C C' eC σ' ((s₀ , q') , r') ((γ , y') , p') reflᶠ
        (pair≡ (pair≡ reflᶠ (c-∘ hy' (c-inv (hyG ((s₀ , q') , r') ((γ , y') , p')))))
               (c-∘ hp' (c-inv (hpG ((s₀ , q') , r') ((γ , y') , p')))))
        k' k'' hk

  -- CFe over DCo-related skeleta (e₁, e₂ applied to variables here, so
  -- that the triangle motive never compares e₁ at concrete DCo data).
  CFd : (q' : DSk (suc (suc zero)) Δ₀ A'₀ σ' s₀) (r' : DSk (suc (suc zero)) (ext (suc (suc zero)) Δ₀ A'₀) P'₀ σ' (s₀ , q'))
        (y' : sndᵉ A' σ' s₀ γ q') (p' : Plab (suc (suc zero)) Δ A' a' σ' (s₀ , q') (γ , y') r')
        (k' : DSk (suc (suc zero)) Dpp₀ C'₀ σ' ((s₀ , q') , r'))
        (q'* : DSk (suc (suc zero)) Γ₀ A₀ σ' sΓ) (r'* : DSk (suc (suc zero)) (ext (suc (suc zero)) Γ₀ A₀) P₀ σ' (sΓ , q'*))
        (y'' : sndᵉ A σ' sΓ γ* q'*) (p'' : Plab (suc (suc zero)) Γ A a σ' (sΓ , q'*) (γ* , y'') r'*)
        (k'' : DSk (suc (suc zero)) DppΓ₀ C₀ σ' ((sΓ , q'*) , r'*))
        (h₁ : DCo (suc (suc zero)) {Γ = Γ₀} {Δ₀} {A₀} {A'₀} {suc (suc zero)} {σ'} {sΓ} {s₀} q'* q')
      → DCo (suc (suc zero)) {Γ = ext (suc (suc zero)) Γ₀ A₀} {ext (suc (suc zero)) Δ₀ A'₀} {P₀} {P'₀} {suc (suc zero)} {σ'}
            {sΓ , q'*} {s₀ , q'} r'* r'
      → CoeOf y'' y' → CoeOf p'' p'
      → DCo (suc (suc zero)) {Γ = DppΓ₀} {Dpp₀} {C₀} {C'₀} {suc (suc zero)} {σ'} {(sΓ , q'*) , r'*} {(s₀ , q') , r'} k'' k'
      → sndᵉ C' σ' ((s₀ , q') , r') ((γ , y') , p') k' ≡ᶠ sndᵉ C σ' ((sΓ , q'*) , r'*) ((γ* , y'') , p'') k''
  CFd q' r' y' p' k' q'* r'* y'' p'' k'' h₁ h₂ hy hp hk =
    CFe q' r' y' p' k' q'* r'* y'' p'' k'' (e₁ q' r' q'* h₁) (e₂ q' r' q'* r'* h₁ h₂) hy hp hk

  qΔ : (z₀ : TΔ.Vv v₀) (z₁ : TΔ.Vv v₁) (z₂ : TΔ.Vv v₂) (z₀₁ : TΔ.E01.Rt z₀ z₁) (z₁₂ : TΔ.E12.Rt z₁ z₂) (z₀₂ : TΔ.E02.Rt z₀ z₂)
       → DSk (suc (suc zero)) Δ₀ A'₀ σ' s₀
  qΔ z₀ z₁ z₂ z₀₁ z₁₂ z₀₂ = (tt , (z₀ , (z₁ , (z₂ , tt)))) , ((z₀₁ , (z₀₂ , tt)) , ((z₁₂ , tt) , (tt , tt)))

  rΔ : (z₀ : TΔ.Vv v₀) (z₁ : TΔ.Vv v₁) (z₂ : TΔ.Vv v₂) (z₀₁ : TΔ.E01.Rt z₀ z₁) (z₁₂ : TΔ.E12.Rt z₁ z₂) (z₀₂ : TΔ.E02.Rt z₀ z₂)
         (r₀ : TΔ.aff (σ' ⊙ᵉ v₀) (TΔ.γv v₀) ≡ z₀) (r₁ : TΔ.aff (σ' ⊙ᵉ v₁) (TΔ.γv v₁) ≡ z₁) (r₂ : TΔ.aff (σ' ⊙ᵉ v₂) (TΔ.γv v₂) ≡ z₂)
         (r₀₁ : PathOver2 TΔ.E01.Rt r₀ r₁ TΔ.E01.at z₀₁) (r₁₂ : PathOver2 TΔ.E12.Rt r₁ r₂ TΔ.E12.at z₁₂)
         (r₀₂ : PathOver2 TΔ.E02.Rt r₀ r₂ TΔ.E02.at z₀₂)
       → DSk (suc (suc zero)) (ext (suc (suc zero)) Δ₀ A'₀) P'₀ σ' (s₀ , qΔ z₀ z₁ z₂ z₀₁ z₁₂ z₀₂)
  rΔ z₀ z₁ z₂ z₀₁ z₁₂ z₀₂ r₀ r₁ r₂ r₀₁ r₁₂ r₀₂ =
    (tt , (r₀ , (r₁ , (r₂ , tt)))) , ((coeᶠ (symᶠ (TΔ.E01.cvq r₀ r₁ z₀₁)) r₀₁ , (coeᶠ (symᶠ (TΔ.E02.cvq r₀ r₂ z₀₂)) r₀₂ , tt)) ,
                                      ((coeᶠ (symᶠ (TΔ.E12.cvq r₁ r₂ z₁₂)) r₁₂ , tt) , (tt , tt)))

  qΓ : (z₀ : TΓ.Vv v₀) (z₁ : TΓ.Vv v₁) (z₂ : TΓ.Vv v₂) (z₀₁ : TΓ.E01.Rt z₀ z₁) (z₁₂ : TΓ.E12.Rt z₁ z₂) (z₀₂ : TΓ.E02.Rt z₀ z₂)
       → DSk (suc (suc zero)) Γ₀ A₀ σ' sΓ
  qΓ z₀ z₁ z₂ z₀₁ z₁₂ z₀₂ = (tt , (z₀ , (z₁ , (z₂ , tt)))) , ((z₀₁ , (z₀₂ , tt)) , ((z₁₂ , tt) , (tt , tt)))

  rΓ : (z₀ : TΓ.Vv v₀) (z₁ : TΓ.Vv v₁) (z₂ : TΓ.Vv v₂) (z₀₁ : TΓ.E01.Rt z₀ z₁) (z₁₂ : TΓ.E12.Rt z₁ z₂) (z₀₂ : TΓ.E02.Rt z₀ z₂)
         (r₀ : TΓ.aff (σ' ⊙ᵉ v₀) (TΓ.γv v₀) ≡ z₀) (r₁ : TΓ.aff (σ' ⊙ᵉ v₁) (TΓ.γv v₁) ≡ z₁) (r₂ : TΓ.aff (σ' ⊙ᵉ v₂) (TΓ.γv v₂) ≡ z₂)
         (r₀₁ : PathOver2 TΓ.E01.Rt r₀ r₁ TΓ.E01.at z₀₁) (r₁₂ : PathOver2 TΓ.E12.Rt r₁ r₂ TΓ.E12.at z₁₂)
         (r₀₂ : PathOver2 TΓ.E02.Rt r₀ r₂ TΓ.E02.at z₀₂)
       → DSk (suc (suc zero)) (ext (suc (suc zero)) Γ₀ A₀) P₀ σ' (sΓ , qΓ z₀ z₁ z₂ z₀₁ z₁₂ z₀₂)
  rΓ z₀ z₁ z₂ z₀₁ z₁₂ z₀₂ r₀ r₁ r₂ r₀₁ r₁₂ r₀₂ =
    (tt , (r₀ , (r₁ , (r₂ , tt)))) , ((coeᶠ (symᶠ (TΓ.E01.cvq r₀ r₁ z₀₁)) r₀₁ , (coeᶠ (symᶠ (TΓ.E02.cvq r₀ r₂ z₀₂)) r₀₂ , tt)) ,
                                      ((coeᶠ (symᶠ (TΓ.E12.cvq r₁ r₂ z₁₂)) r₁₂ , tt) , (tt , tt)))

  hqT : (z₀' : TΔ.Vv v₀) (z₁' : TΔ.Vv v₁) (z₂' : TΔ.Vv v₂) (z₀₁' : TΔ.E01.Rt z₀' z₁') (z₁₂' : TΔ.E12.Rt z₁' z₂') (z₀₂' : TΔ.E02.Rt z₀' z₂')
          (z₀ : TΓ.Vv v₀) (z₁ : TΓ.Vv v₁) (z₂ : TΓ.Vv v₂) (z₀₁ : TΓ.E01.Rt z₀ z₁) (z₁₂ : TΓ.E12.Rt z₁ z₂) (z₀₂ : TΓ.E02.Rt z₀ z₂)
        → CoeOf z₀ z₀' → CoeOf z₁ z₁' → CoeOf z₂ z₂' → CoeOf z₀₁ z₀₁' → CoeOf z₁₂ z₁₂' → CoeOf z₀₂ z₀₂'
        → DCo (suc (suc zero)) {Γ = Γ₀} {Δ₀} {A₀} {A'₀} {suc (suc zero)} {σ'} {sΓ} {s₀}
              (qΓ z₀ z₁ z₂ z₀₁ z₁₂ z₀₂) (qΔ z₀' z₁' z₂' z₀₁' z₁₂' z₀₂')
  hqT z₀' z₁' z₂' z₀₁' z₁₂' z₀₂' z₀ z₁ z₂ z₀₁ z₁₂ z₀₂ hz₀ hz₁ hz₂ hz₀₁ hz₁₂ hz₀₂ =
    (ttᵉ ,ᵉ three hz₀ hz₁ hz₂) ,ᵉ three₂ hz₀₁ hz₀₂ hz₁₂

  -- The triangle's data at related variables (JT-rel's triangle motive).
  module TriM (z₀' : TΔ.Vv v₀) (z₁' : TΔ.Vv v₁) (z₂' : TΔ.Vv v₂)
              (z₀₁' : TΔ.E01.Rt z₀' z₁') (z₁₂' : TΔ.E12.Rt z₁' z₂') (z₀₂' : TΔ.E02.Rt z₀' z₂')
              (r₀' : TΔ.aff (σ' ⊙ᵉ v₀) (TΔ.γv v₀) ≡ z₀') (r₁' : TΔ.aff (σ' ⊙ᵉ v₁) (TΔ.γv v₁) ≡ z₁')
              (r₂' : TΔ.aff (σ' ⊙ᵉ v₂) (TΔ.γv v₂) ≡ z₂')
              (r₀₁' : PathOver2 TΔ.E01.Rt r₀' r₁' TΔ.E01.at z₀₁') (r₁₂' : PathOver2 TΔ.E12.Rt r₁' r₂' TΔ.E12.at z₁₂')
              (r₀₂' : PathOver2 TΔ.E02.Rt r₀' r₂' TΔ.E02.at z₀₂')
              (z₀ : TΓ.Vv v₀) (z₁ : TΓ.Vv v₁) (z₂ : TΓ.Vv v₂)
              (z₀₁ : TΓ.E01.Rt z₀ z₁) (z₁₂ : TΓ.E12.Rt z₁ z₂) (z₀₂ : TΓ.E02.Rt z₀ z₂)
              (r₀ : TΓ.aff (σ' ⊙ᵉ v₀) (TΓ.γv v₀) ≡ z₀) (r₁ : TΓ.aff (σ' ⊙ᵉ v₁) (TΓ.γv v₁) ≡ z₁)
              (r₂ : TΓ.aff (σ' ⊙ᵉ v₂) (TΓ.γv v₂) ≡ z₂)
              (r₀₁ : PathOver2 TΓ.E01.Rt r₀ r₁ TΓ.E01.at z₀₁) (r₁₂ : PathOver2 TΓ.E12.Rt r₁ r₂ TΓ.E12.at z₁₂)
              (r₀₂ : PathOver2 TΓ.E02.Rt r₀ r₂ TΓ.E02.at z₀₂)
              (hz₀ : CoeOf z₀ z₀') (hz₁ : CoeOf z₁ z₁') (hz₂ : CoeOf z₂ z₂')
              (hz₀₁ : CoeOf z₀₁ z₀₁') (hz₁₂ : CoeOf z₁₂ z₁₂') (hz₀₂ : CoeOf z₀₂ z₀₂')
              (hr₀ : CoeOf r₀ r₀') (hr₁ : CoeOf r₁ r₁') (hr₂ : CoeOf r₂ r₂')
              (hr₀₁ : CoeOf r₀₁ r₀₁') (hr₁₂ : CoeOf r₁₂ r₁₂') (hr₀₂ : CoeOf r₀₂ r₀₂') where
    q' = qΔ z₀' z₁' z₂' z₀₁' z₁₂' z₀₂'
    r' = rΔ z₀' z₁' z₂' z₀₁' z₁₂' z₀₂' r₀' r₁' r₂' r₀₁' r₁₂' r₀₂'
    q'' = qΓ z₀ z₁ z₂ z₀₁ z₁₂ z₀₂
    r'' = rΓ z₀ z₁ z₂ z₀₁ z₁₂ z₀₂ r₀ r₁ r₂ r₀₁ r₁₂ r₀₂
    hq = hqT z₀' z₁' z₂' z₀₁' z₁₂' z₀₂' z₀ z₁ z₂ z₀₁ z₁₂ z₀₂ hz₀ hz₁ hz₂ hz₀₁ hz₁₂ hz₀₂
    hr : DCo (suc (suc zero)) {Γ = ext (suc (suc zero)) Γ₀ A₀} {ext (suc (suc zero)) Δ₀ A'₀} {P₀} {P'₀} {suc (suc zero)} {σ'}
             {sΓ , q''} {s₀ , q'} r'' r'
    hr = (ttᵉ ,ᵉ three hr₀ hr₁ hr₂) ,ᵉ three₂ (c-∘ (c-co _ _) (c-∘ hr₀₁ (c-inv (c-co _ _)))) (c-∘ (c-co _ _) (c-∘ hr₀₂ (c-inv (c-co _ _))))
                                             (c-∘ (c-co _ _) (c-∘ hr₁₂ (c-inv (c-co _ _))))

  -- The triangle motive's P-label and C-skeleton at JT's variables, as
  -- TΔ.Cᵀ builds them (TΔ.Cᵀ is then this form by reflᶠ).
  module TriCΔ (z₀ : TΔ.Vv v₀) (z₁ : TΔ.Vv v₁) (z₂ : TΔ.Vv v₂)
              (z₀₁ : TΔ.E01.Rt z₀ z₁) (z₁₂ : TΔ.E12.Rt z₁ z₂) (z₀₂ : TΔ.E02.Rt z₀ z₂) (zᵀ : TΔ.Aᵀ z₀ z₁ z₂ z₀₁ z₁₂ z₀₂)
              (r₀ : TΔ.aff (σ' ⊙ᵉ v₀) (TΔ.γv v₀) ≡ z₀) (r₁ : TΔ.aff (σ' ⊙ᵉ v₁) (TΔ.γv v₁) ≡ z₁)
              (r₂ : TΔ.aff (σ' ⊙ᵉ v₂) (TΔ.γv v₂) ≡ z₂)
              (r₀₁ : PathOver2 TΔ.E01.Rt r₀ r₁ TΔ.E01.at z₀₁) (r₁₂ : PathOver2 TΔ.E12.Rt r₁ r₂ TΔ.E12.at z₁₂)
              (r₀₂ : PathOver2 TΔ.E02.Rt r₀ r₂ TΔ.E02.at z₀₂)
              (rᵀ : PO3 TΔ.Aᵀ r₀ r₁ r₂ r₀₁ r₁₂ r₀₂ (sndᵉ a' σ' s₀ γ) zᵀ)
              (c₀ : TΔ.Cv v₀ z₀ r₀) (c₁ : TΔ.Cv v₁ z₁ r₁) (c₂ : TΔ.Cv v₂ z₂ r₂)
              (c₀₁ : TΔ.E01.Ct z₀ z₁ z₀₁ r₀ r₁ r₀₁ c₀ c₁) (c₁₂ : TΔ.E12.Ct z₁ z₂ z₁₂ r₁ r₂ r₁₂ c₁ c₂)
              (c₀₂ : TΔ.E02.Ct z₀ z₂ z₀₂ r₀ r₂ r₀₂ c₀ c₂) where
    qq = qΔ z₀ z₁ z₂ z₀₁ z₁₂ z₀₂
    rr = rΔ z₀ z₁ z₂ z₀₁ z₁₂ z₀₂ r₀ r₁ r₂ r₀₁ r₁₂ r₀₂
    unfP = ap3ᶠ (λ k₀₁ k₁₂ k₀₂ → PO3 TΔ.Aᵀ r₀ r₁ r₂ k₀₁ k₁₂ k₀₂ (sndᵉ a' σ' s₀ γ) zᵀ)
                (coe-sym (TΔ.E01.cvq r₀ r₁ z₀₁) r₀₁) (coe-sym (TΔ.E12.cvq r₁ r₂ z₁₂) r₁₂) (coe-sym (TΔ.E02.cvq r₀ r₂ z₀₂) r₀₂)
    unfS = PF2s-unf Δ A' a' σ' s₀ qq γ zᵀ rr
    PP : Plab (suc (suc zero)) Δ A' a' σ' (s₀ , qq) (γ , zᵀ) rr
    PP = coeᶠ (symᶠ unfS) (coeᶠ (symᶠ unfP) rᵀ)
    hPP : CoeOf PP rᵀ
    hPP = c-∘ (c-co (symᶠ unfS) (coeᶠ (symᶠ unfP) rᵀ)) (c-co (symᶠ unfP) rᵀ)
    kk : DSk (suc (suc zero)) Dpp₀ C'₀ σ' ((s₀ , qq) , rr)
    kk = (tt , (c₀ , (c₁ , (c₂ , tt)))) , ((c₀₁ , (c₀₂ , tt)) , ((c₁₂ , tt) , (tt , tt)))

  -- The triangle motive's P-label and C-skeleton at JT's variables, as
  -- TΓ.Cᵀ builds them (TΓ.Cᵀ is then this form by reflᶠ).
  module TriCΓ (z₀ : TΓ.Vv v₀) (z₁ : TΓ.Vv v₁) (z₂ : TΓ.Vv v₂)
              (z₀₁ : TΓ.E01.Rt z₀ z₁) (z₁₂ : TΓ.E12.Rt z₁ z₂) (z₀₂ : TΓ.E02.Rt z₀ z₂) (zᵀ : TΓ.Aᵀ z₀ z₁ z₂ z₀₁ z₁₂ z₀₂)
              (r₀ : TΓ.aff (σ' ⊙ᵉ v₀) (TΓ.γv v₀) ≡ z₀) (r₁ : TΓ.aff (σ' ⊙ᵉ v₁) (TΓ.γv v₁) ≡ z₁)
              (r₂ : TΓ.aff (σ' ⊙ᵉ v₂) (TΓ.γv v₂) ≡ z₂)
              (r₀₁ : PathOver2 TΓ.E01.Rt r₀ r₁ TΓ.E01.at z₀₁) (r₁₂ : PathOver2 TΓ.E12.Rt r₁ r₂ TΓ.E12.at z₁₂)
              (r₀₂ : PathOver2 TΓ.E02.Rt r₀ r₂ TΓ.E02.at z₀₂)
              (rᵀ : PO3 TΓ.Aᵀ r₀ r₁ r₂ r₀₁ r₁₂ r₀₂ (sndᵉ a σ' sΓ γ*) zᵀ)
              (c₀ : TΓ.Cv v₀ z₀ r₀) (c₁ : TΓ.Cv v₁ z₁ r₁) (c₂ : TΓ.Cv v₂ z₂ r₂)
              (c₀₁ : TΓ.E01.Ct z₀ z₁ z₀₁ r₀ r₁ r₀₁ c₀ c₁) (c₁₂ : TΓ.E12.Ct z₁ z₂ z₁₂ r₁ r₂ r₁₂ c₁ c₂)
              (c₀₂ : TΓ.E02.Ct z₀ z₂ z₀₂ r₀ r₂ r₀₂ c₀ c₂) where
    qq = qΓ z₀ z₁ z₂ z₀₁ z₁₂ z₀₂
    rr = rΓ z₀ z₁ z₂ z₀₁ z₁₂ z₀₂ r₀ r₁ r₂ r₀₁ r₁₂ r₀₂
    unfP = ap3ᶠ (λ k₀₁ k₁₂ k₀₂ → PO3 TΓ.Aᵀ r₀ r₁ r₂ k₀₁ k₁₂ k₀₂ (sndᵉ a σ' sΓ γ*) zᵀ)
                (coe-sym (TΓ.E01.cvq r₀ r₁ z₀₁) r₀₁) (coe-sym (TΓ.E12.cvq r₁ r₂ z₁₂) r₁₂) (coe-sym (TΓ.E02.cvq r₀ r₂ z₀₂) r₀₂)
    unfS = PF2s-unf Γ A a σ' sΓ qq γ* zᵀ rr
    PP : Plab (suc (suc zero)) Γ A a σ' (sΓ , qq) (γ* , zᵀ) rr
    PP = coeᶠ (symᶠ unfS) (coeᶠ (symᶠ unfP) rᵀ)
    hPP : CoeOf PP rᵀ
    hPP = c-∘ (c-co (symᶠ unfS) (coeᶠ (symᶠ unfP) rᵀ)) (c-co (symᶠ unfP) rᵀ)
    kk : DSk (suc (suc zero)) DppΓ₀ C₀ σ' ((sΓ , qq) , rr)
    kk = (tt , (c₀ , (c₁ , (c₂ , tt)))) , ((c₀₁ , (c₀₂ , tt)) , ((c₁₂ , tt) , (tt , tt)))

  hCT : TRel TΔ.Cᵀ TΓ.Cᵀ
  hCT z₀' z₁' z₂' z₀₁' z₁₂' z₀₂' zᵀ' r₀' r₁' r₂' r₀₁' r₁₂' r₀₂' rᵀ' c₀' c₁' c₂' c₀₁' c₁₂' c₀₂'
      z₀ z₁ z₂ z₀₁ z₁₂ z₀₂ zᵀ r₀ r₁ r₂ r₀₁ r₁₂ r₀₂ rᵀ c₀ c₁ c₂ c₀₁ c₁₂ c₀₂
      hz₀ hz₁ hz₂ hz₀₁ hz₁₂ hz₀₂ hzᵀ hr₀ hr₁ hr₂ hr₀₁ hr₁₂ hr₀₂ hrᵀ hc₀ hc₁ hc₂ hc₀₁ hc₁₂ hc₀₂ =
    CFd M.q' M.r' zᵀ' NΔ.PP NΔ.kk M.q'' M.r'' zᵀ NΓ.PP NΓ.kk M.hq M.hr hzᵀ (c-∘ NΓ.hPP (c-∘ hrᵀ (c-inv NΔ.hPP)))
        ((ttᵉ ,ᵉ three hc₀ hc₁ hc₂) ,ᵉ three₂ hc₀₁ hc₀₂ hc₁₂)
    where module M = TriM z₀' z₁' z₂' z₀₁' z₁₂' z₀₂' r₀' r₁' r₂' r₀₁' r₁₂' r₀₂' z₀ z₁ z₂ z₀₁ z₁₂ z₀₂ r₀ r₁ r₂ r₀₁ r₁₂ r₀₂
                          hz₀ hz₁ hz₂ hz₀₁ hz₁₂ hz₀₂ hr₀ hr₁ hr₂ hr₀₁ hr₁₂ hr₀₂
          module NΔ = TriCΔ z₀' z₁' z₂' z₀₁' z₁₂' z₀₂' zᵀ' r₀' r₁' r₂' r₀₁' r₁₂' r₀₂' rᵀ' c₀' c₁' c₂' c₀₁' c₁₂' c₀₂'
          module NΓ = TriCΓ z₀ z₁ z₂ z₀₁ z₁₂ z₀₂ zᵀ r₀ r₁ r₂ r₀₁ r₁₂ r₀₂ rᵀ c₀ c₁ c₂ c₀₁ c₁₂ c₀₂

  dT : CoeOf BΔ.dᵀ BΓ.dᵀ
  dT = c-∘ BΔ.dᵀ-c (c-∘ (c-∘ JD.hb' (c-∘ (c-inv JD.hdS) (c-inv JD.hb))) (c-inv BΓ.dᵀ-c))
    where module JD = JLD (suc zero) {d} {Δ} {Γ} σ A a A' a' eA ea X Y C C' eC d₁ d₁' ih hd σ' c x

  -- JT-rel's coercions, each stated in At's form (TΔ, TΓ), so that JT-rel's
  -- implicit arguments are read off At's names.
  ha₀ : CoeOf (TΓ.aff (σ' ⊙ᵉ v₀) (TΓ.γv v₀)) (TΔ.aff (σ' ⊙ᵉ v₀) (TΔ.γv v₀))
  ha₀ = sndᵉ (fstᵉ hd₀) v₀
  ha₁ : CoeOf (TΓ.aff (σ' ⊙ᵉ v₁) (TΓ.γv v₁)) (TΔ.aff (σ' ⊙ᵉ v₁) (TΔ.γv v₁))
  ha₁ = sndᵉ (fstᵉ hd₀) v₁
  ha₂ : CoeOf (TΓ.aff (σ' ⊙ᵉ v₂) (TΓ.γv v₂)) (TΔ.aff (σ' ⊙ᵉ v₂) (TΔ.γv v₂))
  ha₂ = sndᵉ (fstᵉ hd₀) v₂
  -- JLB's DCo of the image and its labels' coercions, carried to pk along ePk.
  dqO = tr4 (λ q₁ r₁ y₁ p₁ → DCo (suc (suc zero)) {Γ = Γ₀} {Δ₀} {A₀} {A'₀} {suc (suc zero)} {σ'} {sΓ} {s₀} q₁ q) ePk dq
  drO = tr4 (λ q₁ r₁ y₁ p₁ → DCo (suc (suc zero)) {Γ = ext (suc (suc zero)) Γ₀ A₀} {ext (suc (suc zero)) Δ₀ A'₀} {P₀} {P'₀}
                                 {suc (suc zero)} {σ'} {sΓ , q₁} {fst c} r₁ r) ePk dr
  hyO = tr4 (λ q₁ r₁ y₁ p₁ → CoeOf y₁ (snd (fst x))) ePk (hyG c x)
  hpO = tr4 (λ q₁ r₁ y₁ p₁ → CoeOf p₁ (snd x)) ePk (hpG c x)
  hq₀ : CoeOf (fst (snd (fst TΓ.q))) (fst (snd (fst TΔ.q)))
  hq₀ = sndᵉ (fstᵉ dqO) v₀
  hq₁ : CoeOf (fst (snd (snd (fst TΓ.q)))) (fst (snd (snd (fst TΔ.q))))
  hq₁ = sndᵉ (fstᵉ dqO) v₁
  hq₂ : CoeOf (fst (snd (snd (snd (fst TΓ.q))))) (fst (snd (snd (snd (fst TΔ.q)))))
  hq₂ = sndᵉ (fstᵉ dqO) v₂
  hq01 : CoeOf TΓ.z01 TΔ.z01
  hq01 = sndᵉ dqO e01
  hq12 : CoeOf TΓ.z12 TΔ.z12
  hq12 = sndᵉ dqO e12
  hq02 : CoeOf TΓ.z02 TΔ.z02
  hq02 = sndᵉ dqO e02
  hqT' : CoeOf TΓ.y TΔ.y
  hqT' = hyO
  hg₀ : CoeOf TΓ.g₀ TΔ.g₀
  hg₀ = sndᵉ (fstᵉ drO) v₀
  hg₁ : CoeOf TΓ.g₁ TΔ.g₁
  hg₁ = sndᵉ (fstᵉ drO) v₁
  hg₂ : CoeOf TΓ.g₂ TΔ.g₂
  hg₂ = sndᵉ (fstᵉ drO) v₂
  hc01 : CoeOf TΓ.cv01 TΔ.cv01
  hc01 = c-∘ (c-co (TΓ.E01.cvq TΓ.g₀ TΓ.g₁ TΓ.z01) TΓ.Re01) (c-∘ (sndᵉ drO e01) (c-inv (c-co (TΔ.E01.cvq TΔ.g₀ TΔ.g₁ TΔ.z01) TΔ.Re01)))
  hc12 : CoeOf TΓ.cv12 TΔ.cv12
  hc12 = c-∘ (c-co (TΓ.E12.cvq TΓ.g₁ TΓ.g₂ TΓ.z12) TΓ.Re12) (c-∘ (sndᵉ drO e12) (c-inv (c-co (TΔ.E12.cvq TΔ.g₁ TΔ.g₂ TΔ.z12) TΔ.Re12)))
  hc02 : CoeOf TΓ.cv02 TΔ.cv02
  hc02 = c-∘ (c-co (TΓ.E02.cvq TΓ.g₀ TΓ.g₂ TΓ.z02) TΓ.Re02) (c-∘ (sndᵉ drO e02) (c-inv (c-co (TΔ.E02.cvq TΔ.g₀ TΔ.g₂ TΔ.z02) TΔ.Re02)))
  hp' : CoeOf TΓ.p' TΔ.p'
  hp' = c-∘ (c-co (PF2s-unf Γ A a σ' sΓ (fst pk) γ* (fst (snd (snd pk))) (fst (snd pk))) (snd (snd (snd pk))))
            (c-∘ hpO (c-inv (c-co (PF2s-unf Δ A' a' σ' s₀ q γ y r) p)))
  haT : CoeOf (sndᵉ a σ' TΓ.s TΓ.γ) (sndᵉ a' σ' TΔ.s TΔ.γ)
  haT = Hat (suc (suc zero)) {Δ = Δ} {Γ} σ A a A' a' eA ea σ' s₀ γ {sΓ} reflᶠ {γ*} reflᶠ

  JTr : CoeOf BΔ.JTpre BΓ.JTpre
  JTr =
    JT-rel ha₀ ha₁ ha₂ hA01 hA12 hA02 ca01 ca12 ca02
           (λ x₀' x₁' x₂' x₀₁' x₁₂' x₀₂' x₀ x₁ x₂ x₀₁ x₁₂ x₀₂ c₀ c₁ c₂ c₀₁ c₁₂ c₀₂ →
              Py ((tt , (x₀' , (x₁' , (x₂' , tt)))) , ((x₀₁' , (x₀₂' , tt)) , ((x₁₂' , tt) , (tt , tt)))) ((tt , (x₀ , (x₁ , (x₂ , tt)))) , ((x₀₁ , (x₀₂ , tt)) , ((x₁₂ , tt) , (tt , tt))))
                 ((ttᵉ ,ᵉ three c₀ c₁ c₂) ,ᵉ three₂ c₀₁ c₀₂ c₁₂))
           haT
           (hCv v₀) (hCv v₁) (hCv v₂) hE01 hE12 hE02 hCT
           (dmv v₀) (dmv v₁) (dmv v₂) d01 d12 d02 dT
           TΔ.g₀ TΔ.g₁ TΔ.g₂ TΔ.cv01 TΔ.cv12 TΔ.cv02 TΔ.p' TΓ.g₀ TΓ.g₁ TΓ.g₂ TΓ.cv01 TΓ.cv12 TΓ.cv02 TΓ.p'
           hq₀ hq₁ hq₂ hq01 hq12 hq02 hqT' hg₀ hg₁ hg₂ hc01 hc12 hc02 hp'

  -- Jt's label at JN2N's image is At's at pk, along ePk.
  TR : CoeOf (Jlab (suc (suc zero)) Γ A a C d₁ σ' c* x*) (Jlab (suc (suc zero)) Γ A a C d₁ σ' cO xO)
  TR = capd4 (λ q₁ r₁ y₁ p₁ → Jlab (suc (suc zero)) Γ A a C d₁ σ' ((sΓ , q₁) , r₁) ((γ* , y₁) , p₁)) ePk

  lab-res : CoeOf (Jlab (suc (suc zero)) Δ A' a' C' d₁' σ' c x) (Jlab (suc (suc zero)) Γ A a C d₁ σ' c* x*)
  lab-res = c-∘ BΔ.Jlab2-c (c-∘ JTr (c-∘ (c-inv BΓ.Jlab2-c) (c-inv TR)))

------------------------------------------------------------------------
-- Jt's labels along the morphism, by cases on the level.

JNlabS : (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw (suc (suc k)) d} (σ : CMap (suc (suc k)) Δ Γ) (A : DTw (suc (suc k)) Γ)
         (a : DSec (suc (suc k)) Γ A) (A' : DTw (suc (suc k)) Δ) (a' : DSec (suc (suc k)) Δ A')
         (eA : Cv (suc (suc k)) Δ A' (rx (suc (suc k)) σ A)) (ea : EaTy (suc (suc k)) σ A a A' a' eA)
         (X : XTy (suc (suc k)) σ A A' a') (Y : YTy (suc (suc k)) σ A a A' a' X)
         (C : DTw (suc (suc k)) (DppN (suc (suc k)) Γ A a)) (C' : DTw (suc (suc k)) (DppN (suc (suc k)) Δ A' a'))
         (eC : Cv (suc (suc k)) (DppN (suc (suc k)) Δ A' a') C' (rx (suc (suc k)) (JN2N (suc (suc k)) σ A a A' a' X Y) C))
         (d₁ : DSec (suc (suc k)) Γ (rx (suc (suc k)) (reflV (suc (suc k)) Γ A a) C))
         (d₁' : DSec (suc (suc k)) Δ (rx (suc (suc k)) (reflV (suc (suc k)) Δ A' a') C'))
       → Teq (suc k) {Γ = fstᵉ (DppN (suc (suc k)) Δ A' a')} {fstᵉ (rx (suc (suc k)) (JN2N (suc (suc k)) σ A a A' a' X Y) C)}
            (fstᵉ (coeT (suc (suc k)) {Γ = DppN (suc (suc k)) Δ A' a'} {C'} {rx (suc (suc k)) (JN2N (suc (suc k)) σ A a A' a' X Y) C} eC (Jt (suc (suc k)) Δ A' a' C' d₁')))
            (fstᵉ (tx (suc (suc k)) (JN2N (suc (suc k)) σ A a A' a' X Y) C (Jt (suc (suc k)) Γ A a C d₁)))
      → SecRel (suc (suc k)) σ (rx (suc (suc k)) (reflV (suc (suc k)) Γ A a) C) (rx (suc (suc k)) (reflV (suc (suc k)) Δ A' a') C') d₁ d₁'
       → (σ' : Thᵉ (suc (suc k)) (suc d)) (c : CS (suc k) (fstᵉ (DppN (suc (suc k)) Δ A' a')) σ') (x : LvlR.CL (sndᵉ (DppN (suc (suc k)) Δ A' a')) σ' c)
       → CoeOf (Jlab (suc k) Δ A' a' C' d₁' σ' c x)
               (Jlab (suc k) Γ A a C d₁ σ' (cmS (suc k) (fstᵉ (JN2N (suc (suc k)) σ A a A' a' X Y)) σ' c)
                     (LvlM.mL (sndᵉ (JN2N (suc (suc k)) σ A a A' a' X Y)) σ' c x))
JNlabS zero {d} {Δ} {Γ} σ A a A' a' eA ea X Y C C' eC d₁ d₁' ih hd σ' c x =
  JL1.lab-res {d} {Δ} {Γ} σ A a A' a' eA ea X Y C C' eC d₁ d₁' ih hd σ' c x
JNlabS (suc zero) {d} {Δ} {Γ} σ A a A' a' eA ea X Y C C' eC d₁ d₁' ih hd σ' c x =
  JL2.lab-res {d} {Δ} {Γ} σ A a A' a' eA ea X Y C C' eC d₁ d₁' ih hd σ' c x
JNlabS (suc (suc k)) {d} {Δ} {Γ} σ A a A' a' eA ea X Y C C' eC d₁ d₁' ih hd σ' c x =
  JLT.lab-res (suc (suc k)) {d} {Δ} {Γ} σ A a A' a' eA ea X Y C C' eC d₁ d₁' ih hd σ' c x
              (λ q' r' y' q'* r'* y'* → PLeq (suc (suc (suc k))) {Δ = Δ} {Γ} σ A a A' a' eA ea σ' (fst (fst c)) (fst (fst x)) reflᶠ reflᶠ
                                              q' r' y' q'* r'* y'*)
