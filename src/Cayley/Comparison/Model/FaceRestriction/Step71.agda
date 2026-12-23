{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- Two J-terms over two simplices have the same label at a triangle, if all
-- their data there are related.
--
-- JTG takes two sets of J data (towers at arities d₂ and d₁), a 2-face on
-- each side (σ, ρ), a closure and a label on each side, and At on both
-- (TΔ, TΓ).  Given JT-rel's vertex and edge data in At's names (ha, hA,
-- ca, hCv, hE, dmv, d01 …: FaceRestriction.Step70 gives them across a face),
-- the triangle relation of C over any related skeleta (hC₂), of A (hAT), a's
-- and the base's labels (haT, hb), and the closure and label relations
-- (dq, dr, hy, hp), H.lab-res compares the two Jt labels by
-- Conversions.Step11.JT-rel, as Conversions.Step18.JL2 does along a
-- morphism:
--   TriM, TriCΔ, TriCΓ, hCT   the triangle's skeleta, P-labels and
--                             C-skeleta at JT's variables, in At's form;
--   dT                        the triangle base (dᵀ-c, hb);
--   hq… hp″                   the closure and label components.
-- Stated over abstract towers so that At's tuples are checked against the
-- towers' skeleton types once, generically: over the restricted towers
-- (Rτ₃ Γ, …) the same triangle part took 85 s and 7.4 GB before JT-rel was
-- reached (the restricted dres of a concrete tuple is normalised).
------------------------------------------------------------------------

module Cayley.Comparison.Model.FaceRestriction.Step71 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; _≡ᶠ_ ; symᶠ ; coeᶠ ; Thᵉ ; _⊙ᵉ_)
open import Cayley.Comparison.Model.OuterSigma using (ttᵉ ; _,ᵉ_ ; fstᵉ ; sndᵉ)
open import Cayley.Comparison.Model.Contexts using (LvlR ; CTw ; CS ; DTw ; DSk)
open import Cayley.Comparison.Model.Terms using (ext ; DSec)
open import Cayley.Comparison.Model.Reindexing using (CoeOf ; c-co ; c-∘ ; c-inv ; rx)
open import Cayley.Comparison.Model.BasedPaths using (P ; Plab)
open import Cayley.Comparison.Model.Reflexivity using (reflV)
open import Cayley.Comparison.Model.J using (Jlab ; b₀)
open import Cayley.Comparison.Model.JTriangles using (module T2 ; e01 ; e12 ; e02 ; v₀ ; v₁ ; v₂ ; PF2s-unf)
open import Cayley.Comparison.Model.Conversions.Step14 using (DppN)
open import Cayley.Comparison.Model.Conversions.Step10 using (three ; three₂)
open import Cayley.Comparison.Model.Conversions.Step11 using (VRel ; ERel ; TRel ; JT-rel)
open import Cayley.Correctness.Syntax.RelationalModel using (PathOver2)
open import Cayley.Comparison.Naturality.Triangles.Generic using (PO3)
open import Cayley.Comparison.Model.JUpToEquality using (coe-sym)
open import Cayley.Comparison.Model.IdentityLayers using (ap3ᶠ)
open import Cayley.Comparison.Model.FaceRestriction.Step03 using (N1 ; N2 ; N3)
open import Cayley.Comparison.Model.FaceRestriction.Step05 using (DCoX)

-- The base b₀ (suc k) is a coercion of the base section's label (stated
-- once, generically: c-co _ _ at an instance unifies with b₀'s unfolded
-- body; cf. Triangle.Step21.b₀c).
b₀c : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw (suc (suc k)) d) (A : DTw (suc (suc k)) Γ) (a : DSec (suc (suc k)) Γ A)
      (C : DTw (suc (suc k)) (DppN (suc (suc k)) Γ A a))
      (d' : DSec (suc (suc k)) Γ (rx (suc (suc k)) (reflV (suc (suc k)) Γ A a) C)) (σ : Thᵉ (suc (suc k)) (suc d))
      (s : CS (suc k) (fstᵉ Γ) σ) (γ : LvlR.CL (sndᵉ Γ) σ s)
    → CoeOf (b₀ (suc k) Γ A a C d' σ s γ) (sndᵉ d' σ s γ)
b₀c k Γ A a C d' σ s γ = c-co _ _

module JTG {d₁ d₂ : ℕᵉ}
  (ΓΔ : CTw N3 d₂) (AΔ : DTw N3 ΓΔ) (aΔ : DSec N3 ΓΔ AΔ) (CΔ : DTw N3 (DppN N3 ΓΔ AΔ aΔ))
  (dΔ : DSec N3 ΓΔ (rx N3 (reflV N3 ΓΔ AΔ aΔ) CΔ))
  (ΓΓ : CTw N3 d₁) (AΓ : DTw N3 ΓΓ) (aΓ : DSec N3 ΓΓ AΓ) (CΓ : DTw N3 (DppN N3 ΓΓ AΓ aΓ))
  (dΓ : DSec N3 ΓΓ (rx N3 (reflV N3 ΓΓ AΓ aΓ) CΓ))
  (σ : Thᵉ N3 (suc d₂)) (ρ : Thᵉ N3 (suc d₁))
  (cΔ : CS N2 (fstᵉ (DppN N3 ΓΔ AΔ aΔ)) σ) (xΔ : LvlR.CL (sndᵉ (DppN N3 ΓΔ AΔ aΔ)) σ cΔ)
  (cΓ : CS N2 (fstᵉ (DppN N3 ΓΓ AΓ aΓ)) ρ) (xΓ : LvlR.CL (sndᵉ (DppN N3 ΓΓ AΓ aΓ)) ρ cΓ) where

  ΓΔ₀ = fstᵉ ΓΔ
  AΔ₀ = fstᵉ AΔ
  aΔ₀ = fstᵉ aΔ
  ΓΓ₀ = fstᵉ ΓΓ
  AΓ₀ = fstᵉ AΓ
  aΓ₀ = fstᵉ aΓ
  CΔ₀ = fstᵉ CΔ
  CΓ₀ = fstᵉ CΓ
  PΔ₀ = P N2 ΓΔ₀ AΔ₀ aΔ₀
  PΓ₀ = P N2 ΓΓ₀ AΓ₀ aΓ₀
  sΔ = fst (fst cΔ)
  qΔ' = snd (fst cΔ)
  rΔ' = snd cΔ
  γΔ = fst (fst xΔ)
  yΔ = snd (fst xΔ)
  pΔ = snd xΔ
  sΓ = fst (fst cΓ)
  qΓ' = snd (fst cΓ)
  rΓ' = snd cΓ
  γΓ = fst (fst xΓ)
  yΓ = snd (fst xΓ)
  pΓ = snd xΓ

  -- At and B at exactly Jlab 2's arguments (Model.J), so that Jlab 2
  -- and B.Jlab2 agree syntactically: a spelling with abbreviations (or N1
  -- for suc zero) is compared by η-expanding the bases and unfolding
  -- b₀ (suc zero), 22 s.
  module TΔ = T2.L1.At ΓΔ AΔ aΔ CΔ (b₀ zero (fstᵉ (fstᵉ ΓΔ)) (fstᵉ (fstᵉ AΔ)) (fstᵉ (fstᵉ aΔ)) (fstᵉ (fstᵉ CΔ)) (fstᵉ (fstᵉ dΔ)))
                       (b₀ (suc zero) (fstᵉ ΓΔ) (fstᵉ AΔ) (fstᵉ aΔ) (fstᵉ CΔ) (fstᵉ dΔ)) σ cΔ xΔ
  module TΓ = T2.L1.At ΓΓ AΓ aΓ CΓ (b₀ zero (fstᵉ (fstᵉ ΓΓ)) (fstᵉ (fstᵉ AΓ)) (fstᵉ (fstᵉ aΓ)) (fstᵉ (fstᵉ CΓ)) (fstᵉ (fstᵉ dΓ)))
                       (b₀ (suc zero) (fstᵉ ΓΓ) (fstᵉ AΓ) (fstᵉ aΓ) (fstᵉ CΓ) (fstᵉ dΓ)) ρ cΓ xΓ
  module BΔ = TΔ.B (b₀ (suc (suc zero)) ΓΔ AΔ aΔ CΔ dΔ σ (fst (fst cΔ)) (fst (fst xΔ)))
  module BΓ = TΓ.B (b₀ (suc (suc zero)) ΓΓ AΓ aΓ CΓ dΓ ρ (fst (fst cΓ)) (fst (fst xΓ)))

  ----------------------------------------------------------------------
  -- The triangle's skeleta at JT's variables.

  qΔ : (z₀ : TΔ.Vv v₀) (z₁ : TΔ.Vv v₁) (z₂ : TΔ.Vv v₂) (z₀₁ : TΔ.E01.Rt z₀ z₁) (z₁₂ : TΔ.E12.Rt z₁ z₂) (z₀₂ : TΔ.E02.Rt z₀ z₂)
     → DSk N2 ΓΔ₀ AΔ₀ σ sΔ
  qΔ z₀ z₁ z₂ z₀₁ z₁₂ z₀₂ = (tt , (z₀ , (z₁ , (z₂ , tt)))) , ((z₀₁ , (z₀₂ , tt)) , ((z₁₂ , tt) , (tt , tt)))

  rΔ : (z₀ : TΔ.Vv v₀) (z₁ : TΔ.Vv v₁) (z₂ : TΔ.Vv v₂) (z₀₁ : TΔ.E01.Rt z₀ z₁) (z₁₂ : TΔ.E12.Rt z₁ z₂) (z₀₂ : TΔ.E02.Rt z₀ z₂)
       (r₀ : TΔ.aff (σ ⊙ᵉ v₀) (TΔ.γv v₀) ≡ z₀) (r₁ : TΔ.aff (σ ⊙ᵉ v₁) (TΔ.γv v₁) ≡ z₁) (r₂ : TΔ.aff (σ ⊙ᵉ v₂) (TΔ.γv v₂) ≡ z₂)
       (r₀₁ : PathOver2 TΔ.E01.Rt r₀ r₁ TΔ.E01.at z₀₁) (r₁₂ : PathOver2 TΔ.E12.Rt r₁ r₂ TΔ.E12.at z₁₂)
       (r₀₂ : PathOver2 TΔ.E02.Rt r₀ r₂ TΔ.E02.at z₀₂)
     → DSk N2 (ext N2 ΓΔ₀ AΔ₀) PΔ₀ σ (sΔ , qΔ z₀ z₁ z₂ z₀₁ z₁₂ z₀₂)
  rΔ z₀ z₁ z₂ z₀₁ z₁₂ z₀₂ r₀ r₁ r₂ r₀₁ r₁₂ r₀₂ =
    (tt , (r₀ , (r₁ , (r₂ , tt)))) , ((coeᶠ (symᶠ (TΔ.E01.cvq r₀ r₁ z₀₁)) r₀₁ , (coeᶠ (symᶠ (TΔ.E02.cvq r₀ r₂ z₀₂)) r₀₂ , tt)) ,
                                      ((coeᶠ (symᶠ (TΔ.E12.cvq r₁ r₂ z₁₂)) r₁₂ , tt) , (tt , tt)))

  qΓ : (z₀ : TΓ.Vv v₀) (z₁ : TΓ.Vv v₁) (z₂ : TΓ.Vv v₂) (z₀₁ : TΓ.E01.Rt z₀ z₁) (z₁₂ : TΓ.E12.Rt z₁ z₂) (z₀₂ : TΓ.E02.Rt z₀ z₂)
     → DSk N2 ΓΓ₀ AΓ₀ ρ sΓ
  qΓ z₀ z₁ z₂ z₀₁ z₁₂ z₀₂ = (tt , (z₀ , (z₁ , (z₂ , tt)))) , ((z₀₁ , (z₀₂ , tt)) , ((z₁₂ , tt) , (tt , tt)))

  rΓ : (z₀ : TΓ.Vv v₀) (z₁ : TΓ.Vv v₁) (z₂ : TΓ.Vv v₂) (z₀₁ : TΓ.E01.Rt z₀ z₁) (z₁₂ : TΓ.E12.Rt z₁ z₂) (z₀₂ : TΓ.E02.Rt z₀ z₂)
       (r₀ : TΓ.aff (ρ ⊙ᵉ v₀) (TΓ.γv v₀) ≡ z₀) (r₁ : TΓ.aff (ρ ⊙ᵉ v₁) (TΓ.γv v₁) ≡ z₁) (r₂ : TΓ.aff (ρ ⊙ᵉ v₂) (TΓ.γv v₂) ≡ z₂)
       (r₀₁ : PathOver2 TΓ.E01.Rt r₀ r₁ TΓ.E01.at z₀₁) (r₁₂ : PathOver2 TΓ.E12.Rt r₁ r₂ TΓ.E12.at z₁₂)
       (r₀₂ : PathOver2 TΓ.E02.Rt r₀ r₂ TΓ.E02.at z₀₂)
     → DSk N2 (ext N2 ΓΓ₀ AΓ₀) PΓ₀ ρ (sΓ , qΓ z₀ z₁ z₂ z₀₁ z₁₂ z₀₂)
  rΓ z₀ z₁ z₂ z₀₁ z₁₂ z₀₂ r₀ r₁ r₂ r₀₁ r₁₂ r₀₂ =
    (tt , (r₀ , (r₁ , (r₂ , tt)))) , ((coeᶠ (symᶠ (TΓ.E01.cvq r₀ r₁ z₀₁)) r₀₁ , (coeᶠ (symᶠ (TΓ.E02.cvq r₀ r₂ z₀₂)) r₀₂ , tt)) ,
                                      ((coeᶠ (symᶠ (TΓ.E12.cvq r₁ r₂ z₁₂)) r₁₂ , tt) , (tt , tt)))

  module TriM (z₀' : TΔ.Vv v₀) (z₁' : TΔ.Vv v₁) (z₂' : TΔ.Vv v₂)
              (z₀₁' : TΔ.E01.Rt z₀' z₁') (z₁₂' : TΔ.E12.Rt z₁' z₂') (z₀₂' : TΔ.E02.Rt z₀' z₂')
              (r₀' : TΔ.aff (σ ⊙ᵉ v₀) (TΔ.γv v₀) ≡ z₀') (r₁' : TΔ.aff (σ ⊙ᵉ v₁) (TΔ.γv v₁) ≡ z₁')
              (r₂' : TΔ.aff (σ ⊙ᵉ v₂) (TΔ.γv v₂) ≡ z₂')
              (r₀₁' : PathOver2 TΔ.E01.Rt r₀' r₁' TΔ.E01.at z₀₁') (r₁₂' : PathOver2 TΔ.E12.Rt r₁' r₂' TΔ.E12.at z₁₂')
              (r₀₂' : PathOver2 TΔ.E02.Rt r₀' r₂' TΔ.E02.at z₀₂')
              (z₀ : TΓ.Vv v₀) (z₁ : TΓ.Vv v₁) (z₂ : TΓ.Vv v₂)
              (z₀₁ : TΓ.E01.Rt z₀ z₁) (z₁₂ : TΓ.E12.Rt z₁ z₂) (z₀₂ : TΓ.E02.Rt z₀ z₂)
              (r₀ : TΓ.aff (ρ ⊙ᵉ v₀) (TΓ.γv v₀) ≡ z₀) (r₁ : TΓ.aff (ρ ⊙ᵉ v₁) (TΓ.γv v₁) ≡ z₁)
              (r₂ : TΓ.aff (ρ ⊙ᵉ v₂) (TΓ.γv v₂) ≡ z₂)
              (r₀₁ : PathOver2 TΓ.E01.Rt r₀ r₁ TΓ.E01.at z₀₁) (r₁₂ : PathOver2 TΓ.E12.Rt r₁ r₂ TΓ.E12.at z₁₂)
              (r₀₂ : PathOver2 TΓ.E02.Rt r₀ r₂ TΓ.E02.at z₀₂)
              (hz₀ : CoeOf z₀ z₀') (hz₁ : CoeOf z₁ z₁') (hz₂ : CoeOf z₂ z₂')
              (hz₀₁ : CoeOf z₀₁ z₀₁') (hz₁₂ : CoeOf z₁₂ z₁₂') (hz₀₂ : CoeOf z₀₂ z₀₂')
              (hr₀ : CoeOf r₀ r₀') (hr₁ : CoeOf r₁ r₁') (hr₂ : CoeOf r₂ r₂')
              (hr₀₁ : CoeOf r₀₁ r₀₁') (hr₁₂ : CoeOf r₁₂ r₁₂') (hr₀₂ : CoeOf r₀₂ r₀₂') where
    hq : DCoX N2 {Γ = ΓΓ₀} {ΓΔ₀} {AΓ₀} {AΔ₀} {N2} {ρ} {σ} {sΓ} {sΔ}
              (qΓ z₀ z₁ z₂ z₀₁ z₁₂ z₀₂) (qΔ z₀' z₁' z₂' z₀₁' z₁₂' z₀₂')
    hq = (ttᵉ ,ᵉ three hz₀ hz₁ hz₂) ,ᵉ three₂ hz₀₁ hz₀₂ hz₁₂
    hr : DCoX N2 {Γ = ext N2 ΓΓ₀ AΓ₀} {ext N2 ΓΔ₀ AΔ₀} {PΓ₀} {PΔ₀} {N2} {ρ} {σ}
              {sΓ , qΓ z₀ z₁ z₂ z₀₁ z₁₂ z₀₂} {sΔ , qΔ z₀' z₁' z₂' z₀₁' z₁₂' z₀₂'}
              (rΓ z₀ z₁ z₂ z₀₁ z₁₂ z₀₂ r₀ r₁ r₂ r₀₁ r₁₂ r₀₂) (rΔ z₀' z₁' z₂' z₀₁' z₁₂' z₀₂' r₀' r₁' r₂' r₀₁' r₁₂' r₀₂')
    hr = (ttᵉ ,ᵉ three hr₀ hr₁ hr₂) ,ᵉ three₂ (c-∘ (c-co _ _) (c-∘ hr₀₁ (c-inv (c-co _ _))))
                                               (c-∘ (c-co _ _) (c-∘ hr₀₂ (c-inv (c-co _ _))))
                                               (c-∘ (c-co _ _) (c-∘ hr₁₂ (c-inv (c-co _ _))))

  module TriCΔ (z₀ : TΔ.Vv v₀) (z₁ : TΔ.Vv v₁) (z₂ : TΔ.Vv v₂)
               (z₀₁ : TΔ.E01.Rt z₀ z₁) (z₁₂ : TΔ.E12.Rt z₁ z₂) (z₀₂ : TΔ.E02.Rt z₀ z₂) (zᵀ : TΔ.Aᵀ z₀ z₁ z₂ z₀₁ z₁₂ z₀₂)
               (r₀ : TΔ.aff (σ ⊙ᵉ v₀) (TΔ.γv v₀) ≡ z₀) (r₁ : TΔ.aff (σ ⊙ᵉ v₁) (TΔ.γv v₁) ≡ z₁)
               (r₂ : TΔ.aff (σ ⊙ᵉ v₂) (TΔ.γv v₂) ≡ z₂)
               (r₀₁ : PathOver2 TΔ.E01.Rt r₀ r₁ TΔ.E01.at z₀₁) (r₁₂ : PathOver2 TΔ.E12.Rt r₁ r₂ TΔ.E12.at z₁₂)
               (r₀₂ : PathOver2 TΔ.E02.Rt r₀ r₂ TΔ.E02.at z₀₂)
               (rᵀ : PO3 TΔ.Aᵀ r₀ r₁ r₂ r₀₁ r₁₂ r₀₂ (sndᵉ aΔ σ sΔ γΔ) zᵀ)
               (c₀ : TΔ.Cv v₀ z₀ r₀) (c₁ : TΔ.Cv v₁ z₁ r₁) (c₂ : TΔ.Cv v₂ z₂ r₂)
               (c₀₁ : TΔ.E01.Ct z₀ z₁ z₀₁ r₀ r₁ r₀₁ c₀ c₁) (c₁₂ : TΔ.E12.Ct z₁ z₂ z₁₂ r₁ r₂ r₁₂ c₁ c₂)
               (c₀₂ : TΔ.E02.Ct z₀ z₂ z₀₂ r₀ r₂ r₀₂ c₀ c₂) where
    qq = qΔ z₀ z₁ z₂ z₀₁ z₁₂ z₀₂
    rr = rΔ z₀ z₁ z₂ z₀₁ z₁₂ z₀₂ r₀ r₁ r₂ r₀₁ r₁₂ r₀₂
    unfP = ap3ᶠ (λ k₀₁ k₁₂ k₀₂ → PO3 TΔ.Aᵀ r₀ r₁ r₂ k₀₁ k₁₂ k₀₂ (sndᵉ aΔ σ sΔ γΔ) zᵀ)
                (coe-sym (TΔ.E01.cvq r₀ r₁ z₀₁) r₀₁) (coe-sym (TΔ.E12.cvq r₁ r₂ z₁₂) r₁₂) (coe-sym (TΔ.E02.cvq r₀ r₂ z₀₂) r₀₂)
    unfS = PF2s-unf ΓΔ AΔ aΔ σ sΔ qq γΔ zᵀ rr
    PP : Plab N2 ΓΔ AΔ aΔ σ (sΔ , qq) (γΔ , zᵀ) rr
    PP = coeᶠ (symᶠ unfS) (coeᶠ (symᶠ unfP) rᵀ)
    hPP : CoeOf PP rᵀ
    hPP = c-∘ (c-co (symᶠ unfS) (coeᶠ (symᶠ unfP) rᵀ)) (c-co (symᶠ unfP) rᵀ)
    kk : DSk N2 (DppN N2 ΓΔ₀ AΔ₀ aΔ₀) CΔ₀ σ ((sΔ , qq) , rr)
    kk = (tt , (c₀ , (c₁ , (c₂ , tt)))) , ((c₀₁ , (c₀₂ , tt)) , ((c₁₂ , tt) , (tt , tt)))

  module TriCΓ (z₀ : TΓ.Vv v₀) (z₁ : TΓ.Vv v₁) (z₂ : TΓ.Vv v₂)
               (z₀₁ : TΓ.E01.Rt z₀ z₁) (z₁₂ : TΓ.E12.Rt z₁ z₂) (z₀₂ : TΓ.E02.Rt z₀ z₂) (zᵀ : TΓ.Aᵀ z₀ z₁ z₂ z₀₁ z₁₂ z₀₂)
               (r₀ : TΓ.aff (ρ ⊙ᵉ v₀) (TΓ.γv v₀) ≡ z₀) (r₁ : TΓ.aff (ρ ⊙ᵉ v₁) (TΓ.γv v₁) ≡ z₁)
               (r₂ : TΓ.aff (ρ ⊙ᵉ v₂) (TΓ.γv v₂) ≡ z₂)
               (r₀₁ : PathOver2 TΓ.E01.Rt r₀ r₁ TΓ.E01.at z₀₁) (r₁₂ : PathOver2 TΓ.E12.Rt r₁ r₂ TΓ.E12.at z₁₂)
               (r₀₂ : PathOver2 TΓ.E02.Rt r₀ r₂ TΓ.E02.at z₀₂)
               (rᵀ : PO3 TΓ.Aᵀ r₀ r₁ r₂ r₀₁ r₁₂ r₀₂ (sndᵉ aΓ ρ sΓ γΓ) zᵀ)
               (c₀ : TΓ.Cv v₀ z₀ r₀) (c₁ : TΓ.Cv v₁ z₁ r₁) (c₂ : TΓ.Cv v₂ z₂ r₂)
               (c₀₁ : TΓ.E01.Ct z₀ z₁ z₀₁ r₀ r₁ r₀₁ c₀ c₁) (c₁₂ : TΓ.E12.Ct z₁ z₂ z₁₂ r₁ r₂ r₁₂ c₁ c₂)
               (c₀₂ : TΓ.E02.Ct z₀ z₂ z₀₂ r₀ r₂ r₀₂ c₀ c₂) where
    qq = qΓ z₀ z₁ z₂ z₀₁ z₁₂ z₀₂
    rr = rΓ z₀ z₁ z₂ z₀₁ z₁₂ z₀₂ r₀ r₁ r₂ r₀₁ r₁₂ r₀₂
    unfP = ap3ᶠ (λ k₀₁ k₁₂ k₀₂ → PO3 TΓ.Aᵀ r₀ r₁ r₂ k₀₁ k₁₂ k₀₂ (sndᵉ aΓ ρ sΓ γΓ) zᵀ)
                (coe-sym (TΓ.E01.cvq r₀ r₁ z₀₁) r₀₁) (coe-sym (TΓ.E12.cvq r₁ r₂ z₁₂) r₁₂) (coe-sym (TΓ.E02.cvq r₀ r₂ z₀₂) r₀₂)
    unfS = PF2s-unf ΓΓ AΓ aΓ ρ sΓ qq γΓ zᵀ rr
    PP : Plab N2 ΓΓ AΓ aΓ ρ (sΓ , qq) (γΓ , zᵀ) rr
    PP = coeᶠ (symᶠ unfS) (coeᶠ (symᶠ unfP) rᵀ)
    hPP : CoeOf PP rᵀ
    hPP = c-∘ (c-co (symᶠ unfS) (coeᶠ (symᶠ unfP) rᵀ)) (c-co (symᶠ unfP) rᵀ)
    kk : DSk N2 (DppN N2 ΓΓ₀ AΓ₀ aΓ₀) CΓ₀ ρ ((sΓ , qq) , rr)
    kk = (tt , (c₀ , (c₁ , (c₂ , tt)))) , ((c₀₁ , (c₀₂ , tt)) , ((c₁₂ , tt) , (tt , tt)))

  ----------------------------------------------------------------------
  -- The comparison, over JT-rel's data.

  module H (ha₀ : CoeOf (TΓ.aff (ρ ⊙ᵉ v₀) (TΓ.γv v₀)) (TΔ.aff (σ ⊙ᵉ v₀) (TΔ.γv v₀)))
           (ha₁ : CoeOf (TΓ.aff (ρ ⊙ᵉ v₁) (TΓ.γv v₁)) (TΔ.aff (σ ⊙ᵉ v₁) (TΔ.γv v₁)))
           (ha₂ : CoeOf (TΓ.aff (ρ ⊙ᵉ v₂) (TΓ.γv v₂)) (TΔ.aff (σ ⊙ᵉ v₂) (TΔ.γv v₂)))
           (hA01 : (x₁' : TΔ.Vv v₀) (x₂' : TΔ.Vv v₁) (x₁ : TΓ.Vv v₀) (x₂ : TΓ.Vv v₁) → CoeOf x₁ x₁' → CoeOf x₂ x₂'
                 → TΔ.E01.Rt x₁' x₂' ≡ᶠ TΓ.E01.Rt x₁ x₂)
           (hA12 : (x₁' : TΔ.Vv v₁) (x₂' : TΔ.Vv v₂) (x₁ : TΓ.Vv v₁) (x₂ : TΓ.Vv v₂) → CoeOf x₁ x₁' → CoeOf x₂ x₂'
                 → TΔ.E12.Rt x₁' x₂' ≡ᶠ TΓ.E12.Rt x₁ x₂)
           (hA02 : (x₁' : TΔ.Vv v₀) (x₂' : TΔ.Vv v₂) (x₁ : TΓ.Vv v₀) (x₂ : TΓ.Vv v₂) → CoeOf x₁ x₁' → CoeOf x₂ x₂'
                 → TΔ.E02.Rt x₁' x₂' ≡ᶠ TΓ.E02.Rt x₁ x₂)
           (ca01 : CoeOf TΓ.E01.at TΔ.E01.at) (ca12 : CoeOf TΓ.E12.at TΔ.E12.at) (ca02 : CoeOf TΓ.E02.at TΔ.E02.at)
           (hCv₀ : VRel (TΔ.Cv v₀) (TΓ.Cv v₀)) (hCv₁ : VRel (TΔ.Cv v₁) (TΓ.Cv v₁)) (hCv₂ : VRel (TΔ.Cv v₂) (TΓ.Cv v₂))
           (hE01 : ERel TΔ.E01.Ct TΓ.E01.Ct) (hE12 : ERel TΔ.E12.Ct TΓ.E12.Ct) (hE02 : ERel TΔ.E02.Ct TΓ.E02.Ct)
           (dm₀ : CoeOf (TΔ.Dm (σ ⊙ᵉ v₀) (TΔ.γv v₀)) (TΓ.Dm (ρ ⊙ᵉ v₀) (TΓ.γv v₀)))
           (dm₁ : CoeOf (TΔ.Dm (σ ⊙ᵉ v₁) (TΔ.γv v₁)) (TΓ.Dm (ρ ⊙ᵉ v₁) (TΓ.γv v₁)))
           (dm₂ : CoeOf (TΔ.Dm (σ ⊙ᵉ v₂) (TΔ.γv v₂)) (TΓ.Dm (ρ ⊙ᵉ v₂) (TΓ.γv v₂)))
           (d01 : CoeOf TΔ.d01 TΓ.d01) (d12 : CoeOf TΔ.d12 TΓ.d12) (d02 : CoeOf TΔ.d02 TΓ.d02)
           (hAT : (u' : DSk N2 ΓΔ₀ AΔ₀ σ sΔ) (u : DSk N2 ΓΓ₀ AΓ₀ ρ sΓ)
                → DCoX N2 {Γ = ΓΓ₀} {ΓΔ₀} {AΓ₀} {AΔ₀} {N2} {ρ} {σ} {sΓ} {sΔ} u u'
                → sndᵉ AΔ σ sΔ γΔ u' ≡ᶠ sndᵉ AΓ ρ sΓ γΓ u)
           (haT : CoeOf (sndᵉ aΓ ρ sΓ γΓ) (sndᵉ aΔ σ sΔ γΔ))
           (hC₂ : (q : DSk N2 ΓΓ₀ AΓ₀ ρ sΓ) (r : DSk N2 (ext N2 ΓΓ₀ AΓ₀) PΓ₀ ρ (sΓ , q))
                  (k : DSk N2 (DppN N2 ΓΓ₀ AΓ₀ aΓ₀) CΓ₀ ρ ((sΓ , q) , r))
                  (y : sndᵉ AΓ ρ sΓ γΓ q) (p : Plab N2 ΓΓ AΓ aΓ ρ (sΓ , q) (γΓ , y) r)
                  (q' : DSk N2 ΓΔ₀ AΔ₀ σ sΔ) (r' : DSk N2 (ext N2 ΓΔ₀ AΔ₀) PΔ₀ σ (sΔ , q'))
                  (k' : DSk N2 (DppN N2 ΓΔ₀ AΔ₀ aΔ₀) CΔ₀ σ ((sΔ , q') , r'))
                  (y' : sndᵉ AΔ σ sΔ γΔ q') (p' : Plab N2 ΓΔ AΔ aΔ σ (sΔ , q') (γΔ , y') r')
                → DCoX N2 {Γ = ΓΓ₀} {ΓΔ₀} {AΓ₀} {AΔ₀} {N2} {ρ} {σ} {sΓ} {sΔ} q q'
                → DCoX N2 {Γ = ext N2 ΓΓ₀ AΓ₀} {ext N2 ΓΔ₀ AΔ₀} {PΓ₀} {PΔ₀} {N2} {ρ} {σ} {sΓ , q} {sΔ , q'} r r'
                → DCoX N2 {Γ = DppN N2 ΓΓ₀ AΓ₀ aΓ₀} {DppN N2 ΓΔ₀ AΔ₀ aΔ₀} {CΓ₀} {CΔ₀} {N2} {ρ} {σ}
                          {(sΓ , q) , r} {(sΔ , q') , r'} k k'
                → CoeOf y y' → CoeOf p p'
                → sndᵉ CΔ σ ((sΔ , q') , r') ((γΔ , y') , p') k' ≡ᶠ sndᵉ CΓ ρ ((sΓ , q) , r) ((γΓ , y) , p) k)
           (hb : CoeOf (sndᵉ dΓ ρ sΓ γΓ) (sndᵉ dΔ σ sΔ γΔ))
           (dq : DCoX N2 {Γ = ΓΓ₀} {ΓΔ₀} {AΓ₀} {AΔ₀} {N2} {ρ} {σ} {sΓ} {sΔ} qΓ' qΔ')
           (dr : DCoX N2 {Γ = ext N2 ΓΓ₀ AΓ₀} {ext N2 ΓΔ₀ AΔ₀} {PΓ₀} {PΔ₀} {N2} {ρ} {σ} {sΓ , qΓ'} {sΔ , qΔ'} rΓ' rΔ')
           (hy : CoeOf yΓ yΔ) (hp : CoeOf pΓ pΔ) where

    hCT : TRel TΔ.Cᵀ TΓ.Cᵀ
    hCT z₀' z₁' z₂' z₀₁' z₁₂' z₀₂' zᵀ' r₀' r₁' r₂' r₀₁' r₁₂' r₀₂' rᵀ' c₀' c₁' c₂' c₀₁' c₁₂' c₀₂'
        z₀ z₁ z₂ z₀₁ z₁₂ z₀₂ zᵀ r₀ r₁ r₂ r₀₁ r₁₂ r₀₂ rᵀ c₀ c₁ c₂ c₀₁ c₁₂ c₀₂
        hz₀ hz₁ hz₂ hz₀₁ hz₁₂ hz₀₂ hzᵀ hr₀ hr₁ hr₂ hr₀₁ hr₁₂ hr₀₂ hrᵀ hc₀ hc₁ hc₂ hc₀₁ hc₁₂ hc₀₂ =
      hC₂ NΓ.qq NΓ.rr NΓ.kk zᵀ NΓ.PP NΔ.qq NΔ.rr NΔ.kk zᵀ' NΔ.PP M.hq M.hr
          ((ttᵉ ,ᵉ three hc₀ hc₁ hc₂) ,ᵉ three₂ hc₀₁ hc₀₂ hc₁₂) hzᵀ (c-∘ NΓ.hPP (c-∘ hrᵀ (c-inv NΔ.hPP)))
      where module M = TriM z₀' z₁' z₂' z₀₁' z₁₂' z₀₂' r₀' r₁' r₂' r₀₁' r₁₂' r₀₂' z₀ z₁ z₂ z₀₁ z₁₂ z₀₂ r₀ r₁ r₂ r₀₁ r₁₂ r₀₂
                            hz₀ hz₁ hz₂ hz₀₁ hz₁₂ hz₀₂ hr₀ hr₁ hr₂ hr₀₁ hr₁₂ hr₀₂
            module NΔ = TriCΔ z₀' z₁' z₂' z₀₁' z₁₂' z₀₂' zᵀ' r₀' r₁' r₂' r₀₁' r₁₂' r₀₂' rᵀ' c₀' c₁' c₂' c₀₁' c₁₂' c₀₂'
            module NΓ = TriCΓ z₀ z₁ z₂ z₀₁ z₁₂ z₀₂ zᵀ r₀ r₁ r₂ r₀₁ r₁₂ r₀₂ rᵀ c₀ c₁ c₂ c₀₁ c₁₂ c₀₂

    dT : CoeOf BΔ.dᵀ BΓ.dᵀ
    dT = c-∘ BΔ.dᵀ-c (c-∘ (b₀c N1 ΓΔ AΔ aΔ CΔ dΔ σ sΔ γΔ)
                     (c-∘ (c-inv hb) (c-∘ (c-inv (b₀c N1 ΓΓ AΓ aΓ CΓ dΓ ρ sΓ γΓ)) (c-inv BΓ.dᵀ-c))))

    hc01 : CoeOf TΓ.cv01 TΔ.cv01
    hc01 = c-∘ (c-co (TΓ.E01.cvq TΓ.g₀ TΓ.g₁ TΓ.z01) TΓ.Re01) (c-∘ (sndᵉ dr e01) (c-inv (c-co (TΔ.E01.cvq TΔ.g₀ TΔ.g₁ TΔ.z01) TΔ.Re01)))
    hc12 : CoeOf TΓ.cv12 TΔ.cv12
    hc12 = c-∘ (c-co (TΓ.E12.cvq TΓ.g₁ TΓ.g₂ TΓ.z12) TΓ.Re12) (c-∘ (sndᵉ dr e12) (c-inv (c-co (TΔ.E12.cvq TΔ.g₁ TΔ.g₂ TΔ.z12) TΔ.Re12)))
    hc02 : CoeOf TΓ.cv02 TΔ.cv02
    hc02 = c-∘ (c-co (TΓ.E02.cvq TΓ.g₀ TΓ.g₂ TΓ.z02) TΓ.Re02) (c-∘ (sndᵉ dr e02) (c-inv (c-co (TΔ.E02.cvq TΔ.g₀ TΔ.g₂ TΔ.z02) TΔ.Re02)))
    hp'' : CoeOf TΓ.p' TΔ.p'
    hp'' = c-∘ (c-co (PF2s-unf ΓΓ AΓ aΓ ρ sΓ qΓ' γΓ yΓ rΓ') pΓ)
               (c-∘ hp (c-inv (c-co (PF2s-unf ΓΔ AΔ aΔ σ sΔ qΔ' γΔ yΔ rΔ') pΔ)))

    JTr : CoeOf BΔ.JTpre BΓ.JTpre
    JTr =
      JT-rel ha₀ ha₁ ha₂ hA01 hA12 hA02 ca01 ca12 ca02
             (λ x₀' x₁' x₂' x₀₁' x₁₂' x₀₂' x₀ x₁ x₂ x₀₁ x₁₂ x₀₂ c₀ c₁ c₂ c₀₁ c₁₂ c₀₂ →
                hAT ((tt , (x₀' , (x₁' , (x₂' , tt)))) , ((x₀₁' , (x₀₂' , tt)) , ((x₁₂' , tt) , (tt , tt))))
                    ((tt , (x₀ , (x₁ , (x₂ , tt)))) , ((x₀₁ , (x₀₂ , tt)) , ((x₁₂ , tt) , (tt , tt))))
                    ((ttᵉ ,ᵉ three c₀ c₁ c₂) ,ᵉ three₂ c₀₁ c₀₂ c₁₂))
             haT
             hCv₀ hCv₁ hCv₂ hE01 hE12 hE02 hCT
             dm₀ dm₁ dm₂ d01 d12 d02 dT
             TΔ.g₀ TΔ.g₁ TΔ.g₂ TΔ.cv01 TΔ.cv12 TΔ.cv02 TΔ.p' TΓ.g₀ TΓ.g₁ TΓ.g₂ TΓ.cv01 TΓ.cv12 TΓ.cv02 TΓ.p'
             (sndᵉ (fstᵉ dq) v₀) (sndᵉ (fstᵉ dq) v₁) (sndᵉ (fstᵉ dq) v₂) (sndᵉ dq e01) (sndᵉ dq e12) (sndᵉ dq e02) hy
             (sndᵉ (fstᵉ dr) v₀) (sndᵉ (fstᵉ dr) v₁) (sndᵉ (fstᵉ dr) v₂) hc01 hc12 hc02 hp''

    lab-res : CoeOf (Jlab (suc (suc zero)) ΓΔ AΔ aΔ CΔ dΔ σ cΔ xΔ) (Jlab (suc (suc zero)) ΓΓ AΓ aΓ CΓ dΓ ρ cΓ xΓ)
    lab-res = c-∘ BΔ.Jlab2-c (c-∘ JTr (c-inv BΓ.Jlab2-c))
