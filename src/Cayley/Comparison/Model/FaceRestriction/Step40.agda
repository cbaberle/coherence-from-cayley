{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- Restriction to a face commutes with Π, triangles included.
--
--   ΠR-φ₂          the boundary lemma at level 2 (FaceRestriction.Step39's
--                  ΠR-φ₁ one level up, Conversions.Step24.ΠSub-φ's pattern).
--                  The first components are ΠR-φ₁ on the nose (ι▷'s mS-dec
--                  is reflᶠ, and the restricted dec is the original one at
--                  τ ⊙ σ).  Each edge label by one c-same, both sides read
--                  as coercions of the given Π-label applied to the
--                  A-boundary ρD₁ r and the given A-label:
--                    left   hY (FaceRestriction.Step03's N2.hY-c), φL,
--                           app∗L-c, the conversion's cvL undone by c-appΠF,
--                           appD-Rτ (FaceRestriction.Step37) and c-appΠ′,
--                           with the codomains related by ΠR-φ₁ and cvS-nat;
--                    right  app∗L-c, ix-tab, and c-hY-app: the D2.hY of
--                           a Π-label and of its A-label cancel under
--                           appD, along ρD₁-nat for both boundaries.
--                  The pieces live in module At with their types
--                  stated (the left chain in four steps Lc1–Lc4);
--                  every where-definition has a type signature: an
--                  untyped pair leaves its Σ family unsolved, and a
--                  wrong implicit family (CvStep.FB′ at the unconverted
--                  boundary) fails only after minutes, not at once;
--   ΠR₃           Cv (RτD (Π A B)) (Π (RτD A) ((RτD B) [ι▷ Γ A])) at
--                  K = 3: ΠR₂ below, the triangle labels symᶠ of
--                  ΠD-Rτ₂ with the codomains by Πcong and ΠR-φ₂.
------------------------------------------------------------------------

module Cayley.Comparison.Model.FaceRestriction.Step40 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; suc ; _≡ᵉ_ ; reflᵉ ; _≡ᶠ_ ; reflᶠ ; symᶠ ; apᶠ ; coeᶠ ; Thᵉ ; _⊙ᵉ_ ; ⊙ᵉ-assoc ; ΠTh ; ix ; ix-tab ; tab-cong)
open import Cayley.Comparison.Model.OuterTransport using (trᵉ ; trF ; _∙ᶠ_)
open import Cayley.Comparison.Model.OuterSigma using (_,ᵉ_ ; fstᵉ ; sndᵉ)
open import Cayley.Comparison.Model.OuterPairs using (pairᶠ ; coe-tab ; tab-ix)
open import Cayley.Comparison.Model.Contexts using (LvlR ; CTw ; CS ; res ; DTw ; DSk ; dres)
open import Cayley.Comparison.Model.Terms using (ext ; labΣ)
open import Cayley.Comparison.Model.Reindexing using (CoeOf ; cmk ; c-co ; c-∘ ; c-eq ; c-inv ; c-same ; CMap ; rx ; φ ; φ-nat ; module RxStep)
open import Cayley.Comparison.Model.Pi using (ΠT ; app∗ ; appD)
open import Cayley.Comparison.Model.Conversions.Base using (Cv ; cvS ; cvS-nat ; module CvStep)
open import Cayley.Comparison.Model.Conversions.Step19 using (Πcong ; c-ap2)
open import Cayley.Comparison.Model.Conversions.Step24 using (ΠFam ; app∗L-c ; c-appΠF ; c-appΠ' ; coe-sym-inv)
open import Cayley.Comparison.Model.FaceRestriction.Restriction using (module Restr)
open import Cayley.Comparison.Model.FaceRestriction.Step03 using (N1 ; N2 ; N3 ; module RI)
open import Cayley.Comparison.Model.FaceRestriction.Step11 using (module IX)
open import Cayley.Comparison.Model.FaceRestriction.Step37 using (module VD)
open import Cayley.Comparison.Model.FaceRestriction.Step39 using (module VP)

module VQ {d d' : ℕᵉ} (τ : Thᵉ (suc d') (suc d)) where
  open Restr τ
  open RI τ
  open IX τ
  open VD τ
  open VP τ

  ----------------------------------------------------------------------
  -- K = 2: the boundary lemma.

  module R2 (Γ : CTw N2 d) (A : DTw N2 Γ) (B : DTw N2 (ext N2 Γ A)) where
    private
      Γ₀ = fstᵉ Γ
      A₀ = fstᵉ A
      B₀ = fstᵉ B
      module G = LvlR (sndᵉ Γ)
      module E1 = Q1 Γ₀ A₀ B₀
    open Q2 Γ A B public

    -- The D2.hY's of a Π-label and of its A-label cancel under appD.
    c-hY-app : {i j : Thᵉ N2 (suc d)} (a : i ≡ᵉ j) {x : CS N1 Γ₀ i} (l : G.CL i x)
               {u₂ : DSk N1 Γ₀ E1.ΠΓ i x} (u₁ : DSk N1 Γ₀ E1.ΠΓ j (trᵉ (λ i → CS N1 Γ₀ i) a x))
               (Pu : trF {S = λ i → CS N1 Γ₀ i} (λ i c → DSk N1 Γ₀ E1.ΠΓ i c) a reflᶠ u₂ ≡ᶠ u₁)
               {q₂ : DSk N1 Γ₀ A₀ i x} (q₁ : DSk N1 Γ₀ A₀ j (trᵉ (λ i → CS N1 Γ₀ i) a x))
               (Pq : trF {S = λ i → CS N1 Γ₀ i} (λ i c → DSk N1 Γ₀ A₀ i c) a reflᶠ q₂ ≡ᶠ q₁)
               (F : sndᵉ ΠΓ j (trᵉ (λ i → CS N1 Γ₀ i) a x) (Ls.hLB (sndᵉ Γ) a l) u₁)
               (z : sndᵉ A j (trᵉ (λ i → CS N1 Γ₀ i) a x) (Ls.hLB (sndᵉ Γ) a l) q₁)
             → CoeOf (appD N1 Γ₀ A₀ i x {ΠFam N1 Γ A B i x l u₂} (D2.hY Γ ΠΓ a l u₁ Pu F) q₂ (D2.hY Γ A a l q₁ Pq z))
                     (appD N1 Γ₀ A₀ j (trᵉ (λ i → CS N1 Γ₀ i) a x) {ΠFam N1 Γ A B j (trᵉ (λ i → CS N1 Γ₀ i) a x) (Ls.hLB (sndᵉ Γ) a l) u₁}
                           F q₁ z)
    c-hY-app reflᵉ l u₁ reflᶠ q₁ reflᶠ F z = cmk reflᶠ reflᶠ

    module At {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d')) (s : CS N2 (Rτ₂ Γ) σ)
              (u₀ : DSk N1 (Rτ₁ Γ₀) (RτD₁ Γ₀ E1.ΠΓ) σ (G.dec (τ ⊙ᵉ σ) s))
              (U : ΠTh N2 (suc m) (λ υ → sndᵉ (RτD₂ Γ ΠΓ) (σ ⊙ᵉ υ) (res N1 (Rτ₁ Γ₀) σ υ (G.dec (τ ⊙ᵉ σ) s)) (LvlR.lab (sndᵉ (Rτ₂ Γ)) σ s υ)
                                         (dres N1 (Rτ₁ Γ₀) (RτD₁ Γ₀ E1.ΠΓ) σ υ (G.dec (τ ⊙ᵉ σ) s) u₀)))
              (r₀ : DSk N1 (Rτ₁ Γ₀) (RτD₁ Γ₀ A₀) σ (G.dec (τ ⊙ᵉ σ) s))
              (R : ΠTh N2 (suc m) (λ υ → sndᵉ (RτD₂ Γ A) (σ ⊙ᵉ υ) (res N1 (Rτ₁ Γ₀) σ υ (G.dec (τ ⊙ᵉ σ) s)) (LvlR.lab (sndᵉ (Rτ₂ Γ)) σ s υ)
                                         (dres N1 (Rτ₁ Γ₀) (RτD₁ Γ₀ A₀) σ υ (G.dec (τ ⊙ᵉ σ) s) r₀))) where
      RΓ = Rτ₂ Γ
      RA = RτD₂ Γ A
      RΓ₀ = Rτ₁ Γ₀
      RA₀ = RτD₁ Γ₀ A₀
      s₀ = G.dec (τ ⊙ᵉ σ) s
      r : DSk N2 RΓ RA σ s
      r = r₀ , R
      u : DSk N2 RΓ (RτD₂ Γ ΠΓ) σ s
      u = u₀ , U
      sr : DSk N2 Γ A (τ ⊙ᵉ σ) s
      sr = D2.ρD₂ Γ A σ s r
      su : DSk N2 Γ ΠΓ (τ ⊙ᵉ σ) s
      su = D2.ρD₂ Γ ΠΓ σ s u
      c₀ : CS N1 (ext N1 Γ₀ A₀) (τ ⊙ᵉ σ)
      c₀ = s₀ , D1.ρD₁ Γ₀ A₀ σ s₀ r₀
      module CS = CvStep N1 (Cv N1) (cvS N1) (cvS-nat N1) {Γ = RΓ} (RτD₂ Γ ΠΓ) ΠR E1.ΠR₁ (sndᵉ ΠR₂)
      u' : DSk N2 RΓ ΠR σ s
      u' = cvS N2 {Γ = RΓ} {RτD₂ Γ ΠΓ} {ΠR} ΠR₂ σ s u
      W : DSk N2 (ext N2 RΓ RA) B' σ (s , r)
      W = app∗ N2 RΓ RA B' σ s u' r
      module Rι = RxStep N1 (rx N1) (φ N1) (φ-nat N1) ι RB
      qφ : DSk N1 (Rτ₁ (ext N1 Γ₀ A₀)) (RτD₁ (ext N1 Γ₀ A₀) B₀) σ c₀
      qφ = Rι.φ₁ σ (s , r) (fst W)
      RHS : DSk N2 (ext N2 Γ A) B (τ ⊙ᵉ σ) (s , sr)
      RHS = app∗ N2 Γ A B (τ ⊙ᵉ σ) s su sr
      YR = snd RHS
      BF : DSk N1 (ext N1 Γ₀ A₀) B₀ (τ ⊙ᵉ σ) c₀ → Thᵉ N2 (suc m) → Set
      BF w υ = sndᵉ B ((τ ⊙ᵉ σ) ⊙ᵉ υ) (res N1 (ext N1 Γ₀ A₀) (τ ⊙ᵉ σ) υ c₀) (labΣ N1 Γ A (τ ⊙ᵉ σ) (s , sr) υ)
                      (dres N1 (ext N1 Γ₀ A₀) B₀ (τ ⊙ᵉ σ) υ c₀ w)
      first : D1.ρD₁ (ext N1 Γ₀ A₀) B₀ σ c₀ qφ ≡ᶠ fst RHS
      first = E1.ΠR-φ σ s₀ u₀ r₀
      Qφ = snd (φ N2 ι RB σ (s , r) W)
      hYB : (υ : Thᵉ N2 (suc m)) → BF (D1.ρD₁ (ext N1 Γ₀ A₀) B₀ σ c₀ qφ) υ
      hYB υ = D2.hY (ext N2 Γ A) B (⊙ᵉ-assoc τ σ υ) (labΣ N1 Γ A (τ ⊙ᵉ σ) (s , sr) υ) _
                    (D1.ρD₁-nat (ext N1 Γ₀ A₀) B₀ σ υ c₀ qφ) (ix {N2} {suc m} {Rι.GΓ σ (s , sr) qφ} Qφ υ)
      -- The restricted face.
      s' : (υ : Thᵉ N2 (suc m)) → CS N1 RΓ₀ (σ ⊙ᵉ υ)
      s' υ = res N1 RΓ₀ σ υ s₀
      x' : (υ : Thᵉ N2 (suc m)) → LvlR.CL (sndᵉ RΓ) (σ ⊙ᵉ υ) (s' υ)
      x' υ = LvlR.lab (sndᵉ RΓ) σ s υ
      r₁ : (υ : Thᵉ N2 (suc m)) → DSk N1 RΓ₀ RA₀ (σ ⊙ᵉ υ) (s' υ)
      r₁ υ = dres N1 RΓ₀ RA₀ σ υ s₀ r₀
      u₁ : (υ : Thᵉ N2 (suc m)) → DSk N1 RΓ₀ (RτD₁ Γ₀ E1.ΠΓ) (σ ⊙ᵉ υ) (s' υ)
      u₁ υ = dres N1 RΓ₀ (RτD₁ Γ₀ E1.ΠΓ) σ υ s₀ u₀
      b' : (υ : Thᵉ N2 (suc m)) → DSk N1 RΓ₀ E1.ΠR (σ ⊙ᵉ υ) (s' υ)
      b' υ = dres N1 RΓ₀ E1.ΠR σ υ s₀ (fst u')
      PAᴿ : Thᵉ N2 (suc m) → Set
      PAᴿ υ = sndᵉ RA (σ ⊙ᵉ υ) (s' υ) (x' υ) (r₁ υ)
      PΠᴿ : Thᵉ N2 (suc m) → Set
      PΠᴿ υ = sndᵉ (RτD₂ Γ ΠΓ) (σ ⊙ᵉ υ) (s' υ) (x' υ) (u₁ υ)
      zU : (υ : Thᵉ N2 (suc m)) → PΠᴿ υ
      zU υ = ix {N2} {suc m} {PΠᴿ} U υ
      zR : (υ : Thᵉ N2 (suc m)) → PAᴿ υ
      zR υ = ix {N2} {suc m} {PAᴿ} R υ
      -- The conversion's label path at the restricted face.
      PDR : (υ : Thᵉ N2 (suc m)) → _
      PDR υ = P1.ΠD-Rτ Γ₀ A₀ (σ ⊙ᵉ υ) (s' υ)
                       {ΠFam N1 RΓ RA B' (σ ⊙ᵉ υ) (s' υ) (x' υ) (cvS N1 {Γ = RΓ₀} {RτD₁ Γ₀ E1.ΠΓ} {E1.ΠR} E1.ΠR₁ (σ ⊙ᵉ υ) (s' υ) (u₁ υ))}
                       {ΠFam N1 Γ A B (τ ⊙ᵉ (σ ⊙ᵉ υ)) (s' υ) (x' υ) (D1.ρD₁ Γ₀ E1.ΠΓ (σ ⊙ᵉ υ) (s' υ) (u₁ υ))}
                       (H (σ ⊙ᵉ υ) (s' υ) (x' υ) (u₁ υ))
      ρr₁ : (υ : Thᵉ N2 (suc m)) → DSk N1 Γ₀ A₀ (τ ⊙ᵉ (σ ⊙ᵉ υ)) (s' υ)
      ρr₁ υ = D1.ρD₁ Γ₀ A₀ (σ ⊙ᵉ υ) (s' υ) (r₁ υ)
      -- The common point.
      base : (υ : Thᵉ N2 (suc m))
           → sndᵉ B (τ ⊙ᵉ (σ ⊙ᵉ υ)) (s' υ , ρr₁ υ) (x' υ , zR υ)
                    (app∗ N1 Γ₀ A₀ B₀ (τ ⊙ᵉ (σ ⊙ᵉ υ)) (s' υ) (D1.ρD₁ Γ₀ E1.ΠΓ (σ ⊙ᵉ υ) (s' υ) (u₁ υ)) (ρr₁ υ))
      base υ = appD N1 Γ₀ A₀ (τ ⊙ᵉ (σ ⊙ᵉ υ)) (s' υ)
                    {ΠFam N1 Γ A B (τ ⊙ᵉ (σ ⊙ᵉ υ)) (s' υ) (x' υ) (D1.ρD₁ Γ₀ E1.ΠΓ (σ ⊙ᵉ υ) (s' υ) (u₁ υ))}
                    (zU υ) (ρr₁ υ) (zR υ)
      L6 : (υ : Thᵉ N2 (suc m))
         → CoeOf (appD N1 RΓ₀ RA₀ (σ ⊙ᵉ υ) (s' υ) {ΠFam N1 RΓ RA B' (σ ⊙ᵉ υ) (s' υ) (x' υ) (b' υ)} (CS.cvL σ s u₀ υ (zU υ)) (r₁ υ))
                 (appD N1 Γ₀ A₀ (τ ⊙ᵉ (σ ⊙ᵉ υ)) (s' υ)
                       {ΠFam N1 Γ A B (τ ⊙ᵉ (σ ⊙ᵉ υ)) (s' υ) (x' υ) (D1.ρD₁ Γ₀ E1.ΠΓ (σ ⊙ᵉ υ) (s' υ) (u₁ υ))}
                       (zU υ) (ρr₁ υ))
      L6 υ =
        c-∘ (c-appΠF N1 RΓ RA B' (σ ⊙ᵉ υ) (s' υ) (x' υ) (cvS-nat N1 {Γ = RΓ₀} {RτD₁ Γ₀ E1.ΠΓ} {E1.ΠR} E1.ΠR₁ σ υ s₀ u₀)
                     (coeᶠ (symᶠ (PDR υ)) (zU υ)) (r₁ υ))
            (c-∘ (c-inv (P1.appD-Rτ Γ₀ A₀ (σ ⊙ᵉ υ) (s' υ) (H (σ ⊙ᵉ υ) (s' υ) (x' υ) (u₁ υ)) (coeᶠ (symᶠ (PDR υ)) (zU υ)) (r₁ υ)))
                 (c-eq (apᶠ (λ Z → appD N1 Γ₀ A₀ (τ ⊙ᵉ (σ ⊙ᵉ υ)) (s' υ)
                                        {ΠFam N1 Γ A B (τ ⊙ᵉ (σ ⊙ᵉ υ)) (s' υ) (x' υ) (D1.ρD₁ Γ₀ E1.ΠΓ (σ ⊙ᵉ υ) (s' υ) (u₁ υ))}
                                        Z (ρr₁ υ))
                            (coe-sym-inv (PDR υ) (zU υ)))
                       (cmk reflᶠ reflᶠ)))
      hcod : (υ : Thᵉ N2 (suc m)) (a : PAᴿ υ) → _
      hcod υ a =
        apᶠ (sndᵉ B (τ ⊙ᵉ (σ ⊙ᵉ υ)) (s' υ , ρr₁ υ) (x' υ , a))
            (symᶠ (E1.ΠR-φ (σ ⊙ᵉ υ) (s' υ) (u₁ υ) (r₁ υ))
             ∙ᶠ apᶠ (λ b → D1.ρD₁ (ext N1 Γ₀ A₀) B₀ (σ ⊙ᵉ υ) (s' υ , ρr₁ υ)
                                  (φ N1 E1.ι E1.RB (σ ⊙ᵉ υ) (s' υ , r₁ υ) (app∗ N1 RΓ₀ RA₀ E1.B' (σ ⊙ᵉ υ) (s' υ) b (r₁ υ))))
                    (cvS-nat N1 {Γ = RΓ₀} {RτD₁ Γ₀ E1.ΠΓ} {E1.ΠR} E1.ΠR₁ σ υ s₀ u₀))
      y6 : (υ : Thᵉ N2 (suc m)) → _
      y6 υ = appD N1 RΓ₀ RA₀ (σ ⊙ᵉ υ) (s' υ) {ΠFam N1 RΓ RA B' (σ ⊙ᵉ υ) (s' υ) (x' υ) (b' υ)} (CS.cvL σ s u₀ υ (zU υ)) (r₁ υ) (zR υ)
      Lc1 : (υ : Thᵉ N2 (suc m)) → CoeOf (coeᶠ (apᶠ (λ w → BF w υ) first) (hYB υ)) (ix {N2} {suc m} {Rι.GΓ σ (s , sr) qφ} Qφ υ)
      Lc1 υ =
        c-∘ (c-co (apᶠ (λ w → BF w υ) first) (hYB υ))
            (N2.hY-c (ext N2 Γ A) B (⊙ᵉ-assoc τ σ υ) (labΣ N1 Γ A (τ ⊙ᵉ σ) (s , sr) υ) _
                     (D1.ρD₁-nat (ext N1 Γ₀ A₀) B₀ σ υ c₀ qφ) (ix {N2} {suc m} {Rι.GΓ σ (s , sr) qφ} Qφ υ))
      Lc2 : (υ : Thᵉ N2 (suc m)) → CoeOf (ix {N2} {suc m} {Rι.GΓ σ (s , sr) qφ} Qφ υ) (ix {N2} {suc m} {Rι.QF σ (s , r) (fst W)} (snd W) υ)
      Lc2 υ =
        c-eq (ix-tab {N2} {suc m} {Rι.GΓ σ (s , sr) qφ}
                     (λ υ' → Rι.φL σ (s , r) (fst W) υ' (ix {N2} {suc m} {Rι.QF σ (s , r) (fst W)} (snd W) υ')) υ)
             (Rι.φL-c σ (s , r) (fst W) υ (ix {N2} {suc m} {Rι.QF σ (s , r) (fst W)} (snd W) υ))
      y5 : (υ : Thᵉ N2 (suc m)) → _
      y5 υ = appD N1 RΓ₀ RA₀ (σ ⊙ᵉ υ) (s' υ) {ΠFam N1 RΓ RA B' (σ ⊙ᵉ υ) (s' υ) (x' υ) (b' υ)}
                  (ix {N2} {suc m} {CS.FB' σ s (fst u')} (snd u') υ) (r₁ υ) (zR υ)
      Lc3a : (υ : Thᵉ N2 (suc m)) → CoeOf (ix {N2} {suc m} {Rι.QF σ (s , r) (fst W)} (snd W) υ) (y5 υ)
      Lc3a υ = app∗L-c N1 RΓ RA B' σ s (fst u') (snd u') r₀ R υ
      Lc3b : (υ : Thᵉ N2 (suc m)) → CoeOf (y5 υ) (y6 υ)
      Lc3b υ = c-eq (apᶠ (λ Z → appD N1 RΓ₀ RA₀ (σ ⊙ᵉ υ) (s' υ) {ΠFam N1 RΓ RA B' (σ ⊙ᵉ υ) (s' υ) (x' υ) (b' υ)} Z (r₁ υ) (zR υ))
                         (ix-tab {N2} {suc m} {CS.FB' σ s (fst u')} (λ τ' → CS.cvL σ s u₀ τ' (ix {N2} {suc m} {CS.FA' σ s u₀} U τ')) υ))
                    (cmk reflᶠ reflᶠ)
      Lc3 : (υ : Thᵉ N2 (suc m)) → CoeOf (ix {N2} {suc m} {Rι.QF σ (s , r) (fst W)} (snd W) υ) (y6 υ)
      Lc3 υ = c-∘ (Lc3a υ) (Lc3b υ)
      Lc4 : (υ : Thᵉ N2 (suc m)) → CoeOf (y6 υ) (base υ)
      Lc4 υ = c-appΠ' (hcod υ) (L6 υ) (zR υ)
      Lc : (υ : Thᵉ N2 (suc m)) → CoeOf (coeᶠ (apᶠ (λ w → BF w υ) first) (hYB υ)) (base υ)
      Lc υ = c-∘ (Lc1 υ) (c-∘ (Lc2 υ) (c-∘ (Lc3 υ) (Lc4 υ)))
      -- The right side.
      x₀ : (υ : Thᵉ N2 (suc m)) → CS N1 Γ₀ ((τ ⊙ᵉ σ) ⊙ᵉ υ)
      x₀ υ = res N1 Γ₀ (τ ⊙ᵉ σ) υ s₀
      l₀ : (υ : Thᵉ N2 (suc m)) → G.CL ((τ ⊙ᵉ σ) ⊙ᵉ υ) (x₀ υ)
      l₀ υ = G.lab (τ ⊙ᵉ σ) s υ
      u₂ : (υ : Thᵉ N2 (suc m)) → DSk N1 Γ₀ E1.ΠΓ ((τ ⊙ᵉ σ) ⊙ᵉ υ) (x₀ υ)
      u₂ υ = dres N1 Γ₀ E1.ΠΓ (τ ⊙ᵉ σ) υ s₀ (fst su)
      q₂ : (υ : Thᵉ N2 (suc m)) → DSk N1 Γ₀ A₀ ((τ ⊙ᵉ σ) ⊙ᵉ υ) (x₀ υ)
      q₂ υ = dres N1 Γ₀ A₀ (τ ⊙ᵉ σ) υ s₀ (fst sr)
      PΠ : Thᵉ N2 (suc m) → Set
      PΠ υ = sndᵉ ΠΓ ((τ ⊙ᵉ σ) ⊙ᵉ υ) (x₀ υ) (l₀ υ) (u₂ υ)
      PA : Thᵉ N2 (suc m) → Set
      PA υ = sndᵉ A ((τ ⊙ᵉ σ) ⊙ᵉ υ) (x₀ υ) (l₀ υ) (q₂ υ)
      hΠ : (υ : Thᵉ N2 (suc m)) → PΠ υ
      hΠ υ = D2.hY Γ ΠΓ (⊙ᵉ-assoc τ σ υ) (l₀ υ) _ (D1.ρD₁-nat Γ₀ E1.ΠΓ σ υ s₀ u₀) (zU υ)
      hA : (υ : Thᵉ N2 (suc m)) → PA υ
      hA υ = D2.hY Γ A (⊙ᵉ-assoc τ σ υ) (l₀ υ) _ (D1.ρD₁-nat Γ₀ A₀ σ υ s₀ r₀) (zR υ)
      Rc : (υ : Thᵉ N2 (suc m)) → CoeOf (ix {N2} {suc m} {BF (fst RHS)} YR υ) (base υ)
      Rc υ =
        c-∘ (app∗L-c N1 Γ A B (τ ⊙ᵉ σ) s (fst su) (snd su) (fst sr) (snd sr) υ)
        (c-∘ (c-ap2 {X = PΠ υ} {Y = PA υ}
                    {W = λ y → sndᵉ B ((τ ⊙ᵉ σ) ⊙ᵉ υ) (x₀ υ , q₂ υ) (l₀ υ , y) (app∗ N1 Γ₀ A₀ B₀ ((τ ⊙ᵉ σ) ⊙ᵉ υ) (x₀ υ) (u₂ υ) (q₂ υ))}
                    (λ Z Z' → appD N1 Γ₀ A₀ ((τ ⊙ᵉ σ) ⊙ᵉ υ) (x₀ υ) {ΠFam N1 Γ A B ((τ ⊙ᵉ σ) ⊙ᵉ υ) (x₀ υ) (l₀ υ) (u₂ υ)} Z (q₂ υ) Z')
                    (symᶠ (ix-tab {N2} {suc m} {PΠ} hΠ υ)) (symᶠ (ix-tab {N2} {suc m} {PA} hA υ)))
             (c-hY-app (⊙ᵉ-assoc τ σ υ) (l₀ υ) _ (D1.ρD₁-nat Γ₀ E1.ΠΓ σ υ s₀ u₀) _ (D1.ρD₁-nat Γ₀ A₀ σ υ s₀ r₀) (zU υ) (zR υ)))

    ΠR-φ : {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d')) (s : CS N2 (Rτ₂ Γ) σ) (u : DSk N2 (Rτ₂ Γ) (RτD₂ Γ ΠΓ) σ s)
           (r : DSk N2 (Rτ₂ Γ) (RτD₂ Γ A) σ s)
         → D2.ρD₂ (ext N2 Γ A) B σ (s , D2.ρD₂ Γ A σ s r)
                  (φ N2 ι RB σ (s , r) (app∗ N2 (Rτ₂ Γ) (RτD₂ Γ A) B' σ s (cvS N2 {Γ = Rτ₂ Γ} {RτD₂ Γ ΠΓ} {ΠR} ΠR₂ σ s u) r))
           ≡ᶠ app∗ N2 Γ A B (τ ⊙ᵉ σ) s (D2.ρD₂ Γ ΠΓ σ s u) (D2.ρD₂ Γ A σ s r)
    ΠR-φ {m} σ s (u₀ , U) (r₀ , R) =
      pairᶠ {B = λ w → ΠTh N2 (suc m) (X.BF w)} X.first
            (coe-tab X.BF X.first X.hYB
             ∙ᶠ tab-cong {N2} {suc m} {X.BF (fst X.RHS)} _ (λ υ → ix {N2} {suc m} {X.BF (fst X.RHS)} X.YR υ) (λ υ → c-same (X.Lc υ) (X.Rc υ))
             ∙ᶠ tab-ix {N2} {suc m} {X.BF (fst X.RHS)} X.YR)
      where module X = At σ s u₀ U r₀ R

  ----------------------------------------------------------------------
  -- K = 3.

  module R3 (Γ : CTw N3 d) (A : DTw N3 Γ) (B : DTw N3 (ext N3 Γ A)) where
    private
      Γ₀ = fstᵉ Γ
      A₀ = fstᵉ A
      B₀ = fstᵉ B
      module G = LvlR (sndᵉ Γ)
      module E2 = R2 Γ₀ A₀ B₀

    ι : CMap N3 (ext N3 (Rτ₃ Γ) (RτD₃ Γ A)) (Rτ₃ (ext N3 Γ A))
    ι = ι▷ Γ A

    RB : DTw N3 (Rτ₃ (ext N3 Γ A))
    RB = RτD₃ (ext N3 Γ A) B

    B' : DTw N3 (ext N3 (Rτ₃ Γ) (RτD₃ Γ A))
    B' = rx N3 ι RB

    ΠΓ : DTw N3 Γ
    ΠΓ = ΠT N3 Γ A B

    ΠR : DTw N3 (Rτ₃ Γ)
    ΠR = ΠT N3 (Rτ₃ Γ) (RτD₃ Γ A) B'

    H : (σ : Thᵉ N3 (suc d')) (s : CS N2 Γ₀ (τ ⊙ᵉ σ)) (x : G.CL (τ ⊙ᵉ σ) s)
        (u : DSk N2 (Rτ₂ Γ₀) (RτD₂ Γ₀ E2.ΠΓ) σ s) (r : DSk N2 (Rτ₂ Γ₀) (RτD₂ Γ₀ A₀) σ s)
      → ΠFam N2 (Rτ₃ Γ) (RτD₃ Γ A) B' σ s x (cvS N2 {Γ = Rτ₂ Γ₀} {RτD₂ Γ₀ E2.ΠΓ} {E2.ΠR} E2.ΠR₂ σ s u) r
        ≡ᶠ ΠFam N2 Γ A B (τ ⊙ᵉ σ) s x (D2.ρD₂ Γ₀ E2.ΠΓ σ s u) (D2.ρD₂ Γ₀ A₀ σ s r)
    H σ s x u r =
      Πcong reflᶠ (λ a → apᶠ (sndᵉ B (τ ⊙ᵉ σ) (s , D2.ρD₂ Γ₀ A₀ σ s r) (x , a)) (E2.ΠR-φ σ s u r))

    -- The comparison for Π at K = 3.
    ΠR₃ : Cv N3 (Rτ₃ Γ) (RτD₃ Γ ΠΓ) ΠR
    ΠR₃ = E2.ΠR₂ ,ᵉ
      (λ σ s x u → symᶠ (P2.ΠD-Rτ Γ₀ A₀ σ s
                           {ΠFam N2 (Rτ₃ Γ) (RτD₃ Γ A) B' σ s x (cvS N2 {Γ = Rτ₂ Γ₀} {RτD₂ Γ₀ E2.ΠΓ} {E2.ΠR} E2.ΠR₂ σ s u)}
                           {ΠFam N2 Γ A B (τ ⊙ᵉ σ) s x (D2.ρD₂ Γ₀ E2.ΠΓ σ s u)}
                           (H σ s x u)))
