{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- Restriction to a face commutes with Π, at vertices and edges.
--
-- For Γ, A, B over Δ^d and a face τ, with B′ := (RτD B)[ι▷ Γ A]:
--
--   ΠR₁            Cv (RτD (Π A B)) (Π (RτD A) B′) at K = 1: every
--                  label is reflᶠ (a vertex's Π-label is a plain Π over
--                  A's label, and ρD, ι▷ are the identity on vertex
--                  labels);
--   ΠR-φ₁          the boundary lemma, in app∗ form (Conversions.Step24's
--                  ΠSub-φ): ρD of ι▷'s φ of an application of the
--                  converted Π-boundary is the application of the ρD's.
--                  The first components are ⊤; each label by one
--                  c-same, both sides read as coercions of the given
--                  function label at the given argument label (left:
--                  hY, φL, app∗L-c, cvL; right: app∗L-c, ix-tab, and
--                  c-hY-app, the hY's of a function and of its argument
--                  cancel);
--   ΠR₂            the edge labels: symᶠ of ΠD-Rτ (FaceRestriction.Step37)
--                  with the codomains related by Πcong over the same domain
--                  and ΠR-φ₁.
------------------------------------------------------------------------

module Cayley.Comparison.Model.FaceRestriction.Step39 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; _≡ᵉ_ ; reflᵉ ; _≡ᶠ_ ; reflᶠ ; symᶠ ; apᶠ ; Thᵉ ; _⊙ᵉ_ ; ⊙ᵉ-assoc ; ix ; ix-tab ; tab-cong)
open import Cayley.Comparison.Model.OuterTransport using (_∙ᶠ_)
open import Cayley.Comparison.Model.OuterSigma using (ttᵉ ; _,ᵉ_ ; fstᵉ ; sndᵉ)
open import Cayley.Comparison.Model.OuterPairs using (tab-ix)
open import Cayley.Comparison.Model.Contexts using (LvlR ; CTw ; CS ; DTw ; DSk)
open import Cayley.Comparison.Model.Terms using (ext ; labΣ)
open import Cayley.Comparison.Model.Reindexing using (CoeOf ; cmk ; c-∘ ; c-eq ; c-same ; CMap ; rx ; φ ; φ-nat ; module RxStep)
open import Cayley.Comparison.Model.Pi using (ΠT ; app∗)
open import Cayley.Comparison.Model.Conversions.Base using (Cv ; cvS ; cvS-nat ; module CvStep)
open import Cayley.Comparison.Model.Conversions.Step19 using (Πcong ; c-ap2)
open import Cayley.Comparison.Model.Conversions.Step24 using (ΠFam ; app∗L-c)
open import Cayley.Comparison.Model.FaceRestriction.Restriction using (module Restr)
open import Cayley.Comparison.Model.FaceRestriction.Step03 using (N1 ; N2 ; module RI)
open import Cayley.Comparison.Model.FaceRestriction.Step11 using (module IX)
open import Cayley.Comparison.Model.FaceRestriction.Step37 using (module VD)

module VP {d d' : ℕᵉ} (τ : Thᵉ (suc d') (suc d)) where
  open Restr τ
  open RI τ
  open IX τ
  open VD τ

  ----------------------------------------------------------------------
  -- K = 1.

  module Q1 (Γ : CTw N1 d) (A : DTw N1 Γ) (B : DTw N1 (ext N1 Γ A)) where

    ι : CMap N1 (ext N1 (Rτ₁ Γ) (RτD₁ Γ A)) (Rτ₁ (ext N1 Γ A))
    ι = I1.ι▷₁ Γ A

    RB : DTw N1 (Rτ₁ (ext N1 Γ A))
    RB = RτD₁ (ext N1 Γ A) B

    B' : DTw N1 (ext N1 (Rτ₁ Γ) (RτD₁ Γ A))
    B' = rx N1 ι RB

    ΠΓ : DTw N1 Γ
    ΠΓ = ΠT N1 Γ A B

    ΠR : DTw N1 (Rτ₁ Γ)
    ΠR = ΠT N1 (Rτ₁ Γ) (RτD₁ Γ A) B'

    ΠR₁ : Cv N1 (Rτ₁ Γ) (RτD₁ Γ ΠΓ) ΠR
    ΠR₁ = ttᵉ ,ᵉ (λ σ s x u → reflᶠ)

    -- The hY's of a function label and of its argument cancel.
    c-hY-app : {i j : Thᵉ N1 (suc d)} (a : i ≡ᵉ j) (l : LvlR.CL (sndᵉ Γ) i tt)
               (F : sndᵉ ΠΓ j tt (L0.hLB (sndᵉ Γ) a l) tt) (z : sndᵉ A j tt (L0.hLB (sndᵉ Γ) a l) tt)
             → CoeOf (D1.hY Γ ΠΓ a l F (D1.hY Γ A a l z)) (F z)
    c-hY-app reflᵉ l F z = cmk reflᶠ reflᶠ

    ΠR-φ : {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d')) (s : CS N1 (Rτ₁ Γ) σ) (u : DSk N1 (Rτ₁ Γ) (RτD₁ Γ ΠΓ) σ s)
           (r : DSk N1 (Rτ₁ Γ) (RτD₁ Γ A) σ s)
         → D1.ρD₁ (ext N1 Γ A) B σ (s , D1.ρD₁ Γ A σ s r)
                  (φ N1 ι RB σ (s , r) (app∗ N1 (Rτ₁ Γ) (RτD₁ Γ A) B' σ s (cvS N1 {Γ = Rτ₁ Γ} {RτD₁ Γ ΠΓ} {ΠR} ΠR₁ σ s u) r))
           ≡ᶠ app∗ N1 Γ A B (τ ⊙ᵉ σ) s (D1.ρD₁ Γ ΠΓ σ s u) (D1.ρD₁ Γ A σ s r)
    ΠR-φ {m} σ s (u₀ , U) (r₀ , R) =
      apᶠ (λ Z → (tt , Z)) (tab-cong {N1} {suc m} {BF} _ (λ υ → ix {N1} {suc m} {BF} YR υ) (λ υ → c-same (Lc υ) (Rc υ))
                            ∙ᶠ tab-ix {N1} {suc m} {BF} YR)
      where
        RΓ = Rτ₁ Γ
        RA = RτD₁ Γ A
        module G = LvlR (sndᵉ Γ)
        module CS = CvStep zero (Cv zero) (cvS zero) (cvS-nat zero) {Γ = RΓ} (RτD₁ Γ ΠΓ) ΠR ttᵉ (sndᵉ ΠR₁)
        u' = cvS N1 {Γ = RΓ} {RτD₁ Γ ΠΓ} {ΠR} ΠR₁ σ s (u₀ , U)
        W = app∗ N1 RΓ RA B' σ s u' (r₀ , R)
        module Rι = RxStep zero (rx zero) (φ zero) (φ-nat zero) ι RB
        sr = D1.ρD₁ Γ A σ s (r₀ , R)
        YR = snd (app∗ N1 Γ A B (τ ⊙ᵉ σ) s (D1.ρD₁ Γ ΠΓ σ s (u₀ , U)) sr)
        BF : Thᵉ N1 (suc m) → Set
        BF υ = sndᵉ B ((τ ⊙ᵉ σ) ⊙ᵉ υ) tt (labΣ zero Γ A (τ ⊙ᵉ σ) (s , sr) υ) tt
        PΠ : Thᵉ N1 (suc m) → Set
        PΠ υ = sndᵉ ΠΓ ((τ ⊙ᵉ σ) ⊙ᵉ υ) tt (G.lab (τ ⊙ᵉ σ) s υ) tt
        PA : Thᵉ N1 (suc m) → Set
        PA υ = sndᵉ A ((τ ⊙ᵉ σ) ⊙ᵉ υ) tt (G.lab (τ ⊙ᵉ σ) s υ) tt
        PΠᴿ : Thᵉ N1 (suc m) → Set
        PΠᴿ υ = sndᵉ ΠΓ (τ ⊙ᵉ (σ ⊙ᵉ υ)) tt (L0.hLB (sndᵉ Γ) (⊙ᵉ-assoc τ σ υ) (G.lab (τ ⊙ᵉ σ) s υ)) tt
        PAᴿ : Thᵉ N1 (suc m) → Set
        PAᴿ υ = sndᵉ A (τ ⊙ᵉ (σ ⊙ᵉ υ)) tt (L0.hLB (sndᵉ Γ) (⊙ᵉ-assoc τ σ υ) (G.lab (τ ⊙ᵉ σ) s υ)) tt
        hΠ : (υ : Thᵉ N1 (suc m)) → PΠ υ
        hΠ υ = D1.hY Γ ΠΓ (⊙ᵉ-assoc τ σ υ) (G.lab (τ ⊙ᵉ σ) s υ) (ix {N1} {suc m} {PΠᴿ} U υ)
        hA : (υ : Thᵉ N1 (suc m)) → PA υ
        hA υ = D1.hY Γ A (⊙ᵉ-assoc τ σ υ) (G.lab (τ ⊙ᵉ σ) s υ) (ix {N1} {suc m} {PAᴿ} R υ)
        Lc : (υ : Thᵉ N1 (suc m)) → CoeOf _ (ix {N1} {suc m} {PΠᴿ} U υ (ix {N1} {suc m} {PAᴿ} R υ))
        Lc υ =
          c-∘ (D1.hY-c (ext N1 Γ A) B (⊙ᵉ-assoc τ σ υ) (labΣ zero Γ A (τ ⊙ᵉ σ) (s , sr) υ) _)
              (c-eq (ix-tab {N1} {suc m} {Rι.GΓ σ (s , sr) (Rι.φ₁ σ (s , (r₀ , R)) (fst W))}
                            (λ υ' → Rι.φL σ (s , (r₀ , R)) (fst W) υ' (ix {N1} {suc m} {Rι.QF σ (s , (r₀ , R)) (fst W)} (snd W) υ')) υ)
               (c-∘ (Rι.φL-c σ (s , (r₀ , R)) (fst W) υ (ix {N1} {suc m} {Rι.QF σ (s , (r₀ , R)) (fst W)} (snd W) υ))
                (c-∘ (app∗L-c zero RΓ RA B' σ s (fst u') (snd u') r₀ R υ)
                     (c-eq (apᶠ (λ G' → G' (ix {N1} {suc m} {PAᴿ} R υ))
                                (ix-tab {N1} {suc m} {CS.FB' σ s (fst u')}
                                        (λ τ' → CS.cvL σ s u₀ τ' (ix {N1} {suc m} {CS.FA' σ s u₀} U τ')) υ))
                           (cmk reflᶠ reflᶠ)))))
        Rc : (υ : Thᵉ N1 (suc m)) → CoeOf _ (ix {N1} {suc m} {PΠᴿ} U υ (ix {N1} {suc m} {PAᴿ} R υ))
        Rc υ =
          c-∘ (app∗L-c zero Γ A B (τ ⊙ᵉ σ) s tt (snd (D1.ρD₁ Γ ΠΓ σ s (u₀ , U))) tt (snd sr) υ)
              (c-∘ (c-ap2 {X = PΠ υ} {Y = PA υ} {W = λ y → sndᵉ B ((τ ⊙ᵉ σ) ⊙ᵉ υ) tt (G.lab (τ ⊙ᵉ σ) s υ , y) tt}
                          (λ Z Z' → Z Z') (symᶠ (ix-tab {N1} {suc m} {PΠ} hΠ υ)) (symᶠ (ix-tab {N1} {suc m} {PA} hA υ)))
                   (c-hY-app (⊙ᵉ-assoc τ σ υ) (G.lab (τ ⊙ᵉ σ) s υ) (ix {N1} {suc m} {PΠᴿ} U υ) (ix {N1} {suc m} {PAᴿ} R υ)))

  ----------------------------------------------------------------------
  -- K = 2: the edge labels.

  module Q2 (Γ : CTw N2 d) (A : DTw N2 Γ) (B : DTw N2 (ext N2 Γ A)) where
    private
      Γ₀ = fstᵉ Γ
      A₀ = fstᵉ A
      B₀ = fstᵉ B
      module G = LvlR (sndᵉ Γ)
      module E1 = Q1 Γ₀ A₀ B₀

    ι : CMap N2 (ext N2 (Rτ₂ Γ) (RτD₂ Γ A)) (Rτ₂ (ext N2 Γ A))
    ι = I2.ι▷₂ Γ A

    RB : DTw N2 (Rτ₂ (ext N2 Γ A))
    RB = RτD₂ (ext N2 Γ A) B

    B' : DTw N2 (ext N2 (Rτ₂ Γ) (RτD₂ Γ A))
    B' = rx N2 ι RB

    ΠΓ : DTw N2 Γ
    ΠΓ = ΠT N2 Γ A B

    ΠR : DTw N2 (Rτ₂ Γ)
    ΠR = ΠT N2 (Rτ₂ Γ) (RτD₂ Γ A) B'

    -- The codomains, pointwise.
    H : (σ : Thᵉ N2 (suc d')) (s : CS N1 Γ₀ (τ ⊙ᵉ σ)) (x : G.CL (τ ⊙ᵉ σ) s)
        (u : DSk N1 (Rτ₁ Γ₀) (RτD₁ Γ₀ E1.ΠΓ) σ s) (r : DSk N1 (Rτ₁ Γ₀) (RτD₁ Γ₀ A₀) σ s)
      → ΠFam N1 (Rτ₂ Γ) (RτD₂ Γ A) B' σ s x (cvS N1 {Γ = Rτ₁ Γ₀} {RτD₁ Γ₀ E1.ΠΓ} {E1.ΠR} E1.ΠR₁ σ s u) r
        ≡ᶠ ΠFam N1 Γ A B (τ ⊙ᵉ σ) s x (D1.ρD₁ Γ₀ E1.ΠΓ σ s u) (D1.ρD₁ Γ₀ A₀ σ s r)
    H σ s x u r =
      Πcong reflᶠ (λ a → apᶠ (sndᵉ B (τ ⊙ᵉ σ) (s , D1.ρD₁ Γ₀ A₀ σ s r) (x , a)) (E1.ΠR-φ σ s u r))

    ΠR₂ : Cv N2 (Rτ₂ Γ) (RτD₂ Γ ΠΓ) ΠR
    ΠR₂ = E1.ΠR₁ ,ᵉ
      (λ σ s x u → symᶠ (P1.ΠD-Rτ Γ₀ A₀ σ s
                           {ΠFam N1 (Rτ₂ Γ) (RτD₂ Γ A) B' σ s x (cvS N1 {Γ = Rτ₁ Γ₀} {RτD₁ Γ₀ E1.ΠΓ} {E1.ΠR} E1.ΠR₁ σ s u)}
                           {ΠFam N1 Γ A B (τ ⊙ᵉ σ) s x (D1.ρD₁ Γ₀ E1.ΠΓ σ s u)}
                           (H σ s x u)))
