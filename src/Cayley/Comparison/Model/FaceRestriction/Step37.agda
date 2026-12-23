{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- The curried products over boundaries that make up Π are unchanged by
-- restriction to a face, and so is their application.
--
-- Π's label at a face is a curried product ΠD over the A-boundaries
-- (Model.Pi).  On the restricted tower RτD A (FaceRestriction.Restriction)
-- the binders are A's labels at τ ⊙ (σ ⊙ υ) over ρD of the restricted
-- boundary, on the original tower at (τ ⊙ σ) ⊙ υ over the original boundary;
-- ρD moves each binder along one type path (hY≡: the path D1.hY, D2.hY
-- coerce along).  So, as for reindexing (Conversions.Step19.ΠD-rx),
--
--   ΠD-Rτ          ΠD (Rτ Γ) (RτD A) σ T′ = ΠD Γ A (τ ⊙ σ) T
--                  when T′ r = T (ρD r),
--   appD-Rτ        and the application of a coerced function at ρD r
--                  is a coercion of the application at r,
--
-- at K = 1 and 2 (the boundary levels Π's labels need at K = 3).  The
-- hybrid binder order (Model.Pi.ΠThW) is the same on both sides (it
-- depends on the dimensions only), so ΠThW-cong and appThW-coe apply
-- as they are.  The skeleton component needs no transport: the
-- restricted dec is the original one at τ ⊙ σ judgmentally.
------------------------------------------------------------------------

module Cayley.Comparison.Model.FaceRestriction.Step37 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; suc ; _≡ᵉ_ ; reflᵉ ; _≡ᶠ_ ; reflᶠ ; symᶠ ; apᶠ ; coeᶠ ; Thᵉ ; _⊙ᵉ_ ; ⊙ᵉ-assoc ; ΠTh ; ix ; tab ; tab-cong)
open import Cayley.Comparison.Model.OuterTransport using (trᵉ ; trF ; _∙ᶠ_)
open import Cayley.Comparison.Model.OuterSigma using (fstᵉ ; sndᵉ)
open import Cayley.Comparison.Model.Contexts using (LvlR ; CTw ; CS ; res ; DTw ; DSk ; dres)
open import Cayley.Comparison.Model.Reindexing using (CoeOf ; c-∘)
open import Cayley.Comparison.Model.Pi using (ΠThW ; appThW ; ΠD ; appD)
open import Cayley.Comparison.Model.Conversions.Step19 using (ΠThW-cong ; appThW-coe ; c-ap2)
open import Cayley.Comparison.Model.FaceRestriction.Restriction using (module Restr)
open import Cayley.Comparison.Model.FaceRestriction.Step03 using (N1 ; N2 ; module RI)

module VD {d d' : ℕᵉ} (τ : Thᵉ (suc d') (suc d)) where
  open Restr τ
  open RI τ

  ----------------------------------------------------------------------
  -- K = 1.

  module P1 (Γ : CTw N1 d) (A : DTw N1 Γ) where
    private
      module G = LvlR (sndᵉ Γ)
      A₀ = sndᵉ A

    hY≡ : {i j : Thᵉ N1 (suc d)} (a : i ≡ᵉ j) (l : G.CL i tt) → A₀ j tt (L0.hLB (sndᵉ Γ) a l) tt ≡ᶠ A₀ i tt l tt
    hY≡ reflᵉ l = reflᶠ

    hYe : {i j : Thᵉ N1 (suc d)} (a : i ≡ᵉ j) (l : G.CL i tt) (z : A₀ j tt (L0.hLB (sndᵉ Γ) a l) tt)
        → D1.hY Γ A a l z ≡ᶠ coeᶠ (hY≡ a l) z
    hYe reflᵉ l z = reflᶠ

    -- The binder families: restricted (Pᴿ) and original (Pᴼ).
    Pᴿ : {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d')) (s : CS N1 (Rτ₁ Γ) σ) → Thᵉ N1 (suc m) → Set
    Pᴿ σ s υ = A₀ (τ ⊙ᵉ (σ ⊙ᵉ υ)) tt (L0.hLB (sndᵉ Γ) (⊙ᵉ-assoc τ σ υ) (G.lab (τ ⊙ᵉ σ) s υ)) tt

    Pᴼ : {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d')) (s : CS N1 (Rτ₁ Γ) σ) → Thᵉ N1 (suc m) → Set
    Pᴼ σ s υ = A₀ ((τ ⊙ᵉ σ) ⊙ᵉ υ) tt (G.lab (τ ⊙ᵉ σ) s υ) tt

    E : {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d')) (s : CS N1 (Rτ₁ Γ) σ) (υ : Thᵉ N1 (suc m)) → Pᴿ σ s υ ≡ᶠ Pᴼ σ s υ
    E σ s υ = hY≡ (⊙ᵉ-assoc τ σ υ) (G.lab (τ ⊙ᵉ σ) s υ)

    tabE : {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d')) (s : CS N1 (Rτ₁ Γ) σ) (q : ⊤) (Q : ΠTh N1 (suc m) (Pᴿ σ s))
         → snd (D1.ρD₁ Γ A σ s (q , Q)) ≡ᶠ tab {N1} {suc m} {Pᴼ σ s} (λ υ → coeᶠ (E σ s υ) (ix {N1} {suc m} {Pᴿ σ s} Q υ))
    tabE {m} σ s q Q = tab-cong {N1} {suc m} {Pᴼ σ s} _ _
                                (λ υ → hYe (⊙ᵉ-assoc τ σ υ) (G.lab (τ ⊙ᵉ σ) s υ) (ix {N1} {suc m} {Pᴿ σ s} Q υ))

    ΠD-Rτ : {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d')) (s : CS N1 (Rτ₁ Γ) σ)
            {T' : DSk N1 (Rτ₁ Γ) (RτD₁ Γ A) σ s → Set} {T : DSk N1 Γ A (τ ⊙ᵉ σ) s → Set}
          → ((r : DSk N1 (Rτ₁ Γ) (RτD₁ Γ A) σ s) → T' r ≡ᶠ T (D1.ρD₁ Γ A σ s r))
          → ΠD N1 (Rτ₁ Γ) (RτD₁ Γ A) σ s T' ≡ᶠ ΠD N1 Γ A (τ ⊙ᵉ σ) s T
    ΠD-Rτ {m} σ s {T'} {T} h =
      ΠThW-cong N1 (suc m) {Pᴿ σ s} {Pᴼ σ s} (E σ s) {λ Q → T' (tt , Q)} {λ Q → T (tt , Q)}
                (λ Q → h (tt , Q) ∙ᶠ apᶠ (λ Z → T (tt , Z)) (tabE σ s tt Q))

    appD-Rτ : {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d')) (s : CS N1 (Rτ₁ Γ) σ)
              {T' : DSk N1 (Rτ₁ Γ) (RτD₁ Γ A) σ s → Set} {T : DSk N1 Γ A (τ ⊙ᵉ σ) s → Set}
              (h : (r : DSk N1 (Rτ₁ Γ) (RτD₁ Γ A) σ s) → T' r ≡ᶠ T (D1.ρD₁ Γ A σ s r))
              (F : ΠD N1 (Rτ₁ Γ) (RτD₁ Γ A) σ s T') (r : DSk N1 (Rτ₁ Γ) (RτD₁ Γ A) σ s)
            → CoeOf (appD N1 Γ A (τ ⊙ᵉ σ) s {T} (coeᶠ (ΠD-Rτ σ s {T'} {T} h) F) (D1.ρD₁ Γ A σ s r))
                    (appD N1 (Rτ₁ Γ) (RτD₁ Γ A) σ s {T'} F r)
    appD-Rτ {m} σ s {T'} {T} h F (q , Q) =
      c-∘ (c-ap2 (λ G Z → appThW {N1} {suc m} {Pᴼ σ s} {λ Z' → T (tt , Z')} G Z) reflᶠ (symᶠ (tabE σ s q Q)))
          (appThW-coe N1 (suc m) {Pᴿ σ s} {Pᴼ σ s} (E σ s) {λ Q' → T' (tt , Q')} {λ Q' → T (tt , Q')}
                      (λ Q' → h (tt , Q') ∙ᶠ apᶠ (λ Z → T (tt , Z)) (tabE σ s tt Q')) F Q)

  ----------------------------------------------------------------------
  -- K = 2.

  module P2 (Γ : CTw N2 d) (A : DTw N2 Γ) where
    private
      Γ₀ = fstᵉ Γ
      A₀ = fstᵉ A
      A₁ = sndᵉ A
      module G = LvlR (sndᵉ Γ)

    hY≡ : {i j : Thᵉ N2 (suc d)} (a : i ≡ᵉ j) {x : CS N1 Γ₀ i} (l : G.CL i x)
          {q₂ : DSk N1 Γ₀ A₀ i x} (q₁ : DSk N1 Γ₀ A₀ j (trᵉ (λ i → CS N1 Γ₀ i) a x))
        → trF {S = λ i → CS N1 Γ₀ i} (λ i c → DSk N1 Γ₀ A₀ i c) a reflᶠ q₂ ≡ᶠ q₁
        → A₁ j (trᵉ (λ i → CS N1 Γ₀ i) a x) (Ls.hLB (sndᵉ Γ) a l) q₁ ≡ᶠ A₁ i x l q₂
    hY≡ reflᵉ l q₁ reflᶠ = reflᶠ

    hYe : {i j : Thᵉ N2 (suc d)} (a : i ≡ᵉ j) {x : CS N1 Γ₀ i} (l : G.CL i x)
          {q₂ : DSk N1 Γ₀ A₀ i x} (q₁ : DSk N1 Γ₀ A₀ j (trᵉ (λ i → CS N1 Γ₀ i) a x))
          (P : trF {S = λ i → CS N1 Γ₀ i} (λ i c → DSk N1 Γ₀ A₀ i c) a reflᶠ q₂ ≡ᶠ q₁)
          (z : A₁ j (trᵉ (λ i → CS N1 Γ₀ i) a x) (Ls.hLB (sndᵉ Γ) a l) q₁)
        → D2.hY Γ A a l q₁ P z ≡ᶠ coeᶠ (hY≡ a l q₁ P) z
    hYe reflᵉ l q₁ reflᶠ z = reflᶠ

    Pᴿ : {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d')) (s : CS N2 (Rτ₂ Γ) σ) → DSk N1 (Rτ₁ Γ₀) (RτD₁ Γ₀ A₀) σ (G.dec (τ ⊙ᵉ σ) s)
       → Thᵉ N2 (suc m) → Set
    Pᴿ σ s q υ = sndᵉ (RτD₂ Γ A) (σ ⊙ᵉ υ) (res N1 (Rτ₁ Γ₀) σ υ (G.dec (τ ⊙ᵉ σ) s)) (LvlR.lab (Ls.RL (sndᵉ Γ)) σ s υ)
                     (dres N1 (Rτ₁ Γ₀) (RτD₁ Γ₀ A₀) σ υ (G.dec (τ ⊙ᵉ σ) s) q)

    Pᴼ : {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d')) (s : CS N2 (Rτ₂ Γ) σ) → DSk N1 Γ₀ A₀ (τ ⊙ᵉ σ) (G.dec (τ ⊙ᵉ σ) s)
       → Thᵉ N2 (suc m) → Set
    Pᴼ σ s q' υ = A₁ ((τ ⊙ᵉ σ) ⊙ᵉ υ) (res N1 Γ₀ (τ ⊙ᵉ σ) υ (G.dec (τ ⊙ᵉ σ) s)) (G.lab (τ ⊙ᵉ σ) s υ)
                     (dres N1 Γ₀ A₀ (τ ⊙ᵉ σ) υ (G.dec (τ ⊙ᵉ σ) s) q')

    E : {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d')) (s : CS N2 (Rτ₂ Γ) σ) (q : DSk N1 (Rτ₁ Γ₀) (RτD₁ Γ₀ A₀) σ (G.dec (τ ⊙ᵉ σ) s))
        (υ : Thᵉ N2 (suc m)) → Pᴿ σ s q υ ≡ᶠ Pᴼ σ s (D1.ρD₁ Γ₀ A₀ σ (G.dec (τ ⊙ᵉ σ) s) q) υ
    E σ s q υ = hY≡ (⊙ᵉ-assoc τ σ υ) (G.lab (τ ⊙ᵉ σ) s υ) _ (D1.ρD₁-nat Γ₀ A₀ σ υ (G.dec (τ ⊙ᵉ σ) s) q)

    tabE : {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d')) (s : CS N2 (Rτ₂ Γ) σ)
           (q : DSk N1 (Rτ₁ Γ₀) (RτD₁ Γ₀ A₀) σ (G.dec (τ ⊙ᵉ σ) s)) (Q : ΠTh N2 (suc m) (Pᴿ σ s q))
         → snd (D2.ρD₂ Γ A σ s (q , Q))
           ≡ᶠ tab {N2} {suc m} {Pᴼ σ s (D1.ρD₁ Γ₀ A₀ σ (G.dec (τ ⊙ᵉ σ) s) q)}
                  (λ υ → coeᶠ (E σ s q υ) (ix {N2} {suc m} {Pᴿ σ s q} Q υ))
    tabE {m} σ s q Q =
      tab-cong {N2} {suc m} {Pᴼ σ s (D1.ρD₁ Γ₀ A₀ σ (G.dec (τ ⊙ᵉ σ) s) q)} _ _
               (λ υ → hYe (⊙ᵉ-assoc τ σ υ) (G.lab (τ ⊙ᵉ σ) s υ) _ (D1.ρD₁-nat Γ₀ A₀ σ υ (G.dec (τ ⊙ᵉ σ) s) q)
                          (ix {N2} {suc m} {Pᴿ σ s q} Q υ))

    ΠD-Rτ : {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d')) (s : CS N2 (Rτ₂ Γ) σ)
            {T' : DSk N2 (Rτ₂ Γ) (RτD₂ Γ A) σ s → Set} {T : DSk N2 Γ A (τ ⊙ᵉ σ) s → Set}
          → ((r : DSk N2 (Rτ₂ Γ) (RτD₂ Γ A) σ s) → T' r ≡ᶠ T (D2.ρD₂ Γ A σ s r))
          → ΠD N2 (Rτ₂ Γ) (RτD₂ Γ A) σ s T' ≡ᶠ ΠD N2 Γ A (τ ⊙ᵉ σ) s T
    ΠD-Rτ {m} σ s {T'} {T} h =
      P1.ΠD-Rτ Γ₀ A₀ σ (G.dec (τ ⊙ᵉ σ) s)
               {λ q → ΠThW N2 (suc m) (Pᴿ σ s q) (λ Q → T' (q , Q))}
               {λ q' → ΠThW N2 (suc m) (Pᴼ σ s q') (λ Q → T (q' , Q))}
               (λ q → ΠThW-cong N2 (suc m) {Pᴿ σ s q} {Pᴼ σ s (D1.ρD₁ Γ₀ A₀ σ (G.dec (τ ⊙ᵉ σ) s) q)} (E σ s q)
                                {λ Q → T' (q , Q)} {λ Q → T (D1.ρD₁ Γ₀ A₀ σ (G.dec (τ ⊙ᵉ σ) s) q , Q)}
                                (λ Q → h (q , Q) ∙ᶠ apᶠ (λ Z → T (D1.ρD₁ Γ₀ A₀ σ (G.dec (τ ⊙ᵉ σ) s) q , Z)) (tabE σ s q Q)))
