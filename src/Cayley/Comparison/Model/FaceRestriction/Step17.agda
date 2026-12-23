{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- The map that restriction induces on boundaries has an inverse, natural in
-- the face.
--
-- For a face τ, a context Γ, and a type Y over it, at levels 1 to 3:
--
--   ρUₖ σ s : DSk k Γ Y (τ ⊙ σ) s → DSk k (Rτ Γ) (RτD Y) σ s,
--
-- defined as ρDₖ with each label moved the other way (hU): along
-- ⊙ᵉ-assoc, and along Pu, the path ρDₖ₋₁-nat after the lower round trip
-- ρDρUₖ₋₁;
--
--   ρDρUₖ, ρUρDₖ   the two round trips, as outer equalities: the first
--                  components by the lower round trip (pairᶠ), each label
--                  a coercion of the given one (c-same, tab-ix);
--   ρUₖ-nat        naturality of ρUₖ, from ρDₖ-nat and the round trips.
------------------------------------------------------------------------

module Cayley.Comparison.Model.FaceRestriction.Step17 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; suc ; _≡ᵉ_ ; reflᵉ ; _≡ᶠ_ ; reflᶠ ; symᶠ ; apᶠ ; Thᵉ ; _⊙ᵉ_ ; ⊙ᵉ-assoc ; ΠTh ; ix ; tab ; ix-tab ; tab-cong)
open import Cayley.Comparison.Model.OuterTransport using (trᵉ ; trF ; _∙ᶠ_)
open import Cayley.Comparison.Model.OuterSigma using (fstᵉ ; sndᵉ)
open import Cayley.Comparison.Model.OuterPairs using (pairᶠ ; coe-tab ; tab-ix)
open import Cayley.Comparison.Model.Contexts using (LvlR ; CTw ; CS ; res ; DTw ; DSk ; dres)
open import Cayley.Comparison.Model.Reindexing using (CoeOf ; cmk ; c-co ; c-∘ ; c-eq ; c-same)
open import Cayley.Comparison.Model.FaceRestriction.Restriction using (module Restr)
open import Cayley.Comparison.Model.FaceRestriction.Step03 using (N1 ; N2 ; N3 ; module RI)

module RU {d d' : ℕᵉ} (τ : Thᵉ (suc d') (suc d)) where
  open Restr τ
  open RI τ

  ----------------------------------------------------------------------
  -- Level 1.

  module U1 (Γ : CTw N1 d) (Y : DTw N1 Γ) where
    private
      module G = LvlR (sndᵉ Γ)

    hU : {i j : Thᵉ N1 (suc d)} (a : i ≡ᵉ j) (l : G.CL i tt) → sndᵉ Y i tt l tt → sndᵉ Y j tt (L0.hLB (sndᵉ Γ) a l) tt
    hU reflᵉ l z = z

    hU-c : {i j : Thᵉ N1 (suc d)} (a : i ≡ᵉ j) (l : G.CL i tt) (z : sndᵉ Y i tt l tt) → CoeOf (hU a l z) z
    hU-c reflᵉ l z = cmk reflᶠ reflᶠ

    module F {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d')) (s : CS N1 (Rτ₁ Γ) σ) where
      F : Thᵉ N1 (suc m) → Set
      F υ = sndᵉ Y ((τ ⊙ᵉ σ) ⊙ᵉ υ) tt (G.lab (τ ⊙ᵉ σ) s υ) tt
      Fᴿ : Thᵉ N1 (suc m) → Set
      Fᴿ υ = sndᵉ Y (τ ⊙ᵉ (σ ⊙ᵉ υ)) tt (L0.hLB (sndᵉ Γ) (⊙ᵉ-assoc τ σ υ) (G.lab (τ ⊙ᵉ σ) s υ)) tt

    ρU₁ : {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d')) (s : CS N1 (Rτ₁ Γ) σ)
        → DSk N1 Γ Y (τ ⊙ᵉ σ) s → DSk N1 (Rτ₁ Γ) (RτD₁ Γ Y) σ s
    ρU₁ {m} σ s (q , Q) =
      q , tab {N1} {suc m} {F.Fᴿ σ s} (λ υ → hU (⊙ᵉ-assoc τ σ υ) (G.lab (τ ⊙ᵉ σ) s υ) (ix {N1} {suc m} {F.F σ s} Q υ))

    ρDρU₁ : {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d')) (s : CS N1 (Rτ₁ Γ) σ) (q : DSk N1 Γ Y (τ ⊙ᵉ σ) s)
          → D1.ρD₁ Γ Y σ s (ρU₁ σ s q) ≡ᶠ q
    ρDρU₁ {m} σ s (q , Q) =
      apᶠ (λ t → (q , t))
          (tab-cong {N1} {suc m} {F.F σ s} _ _ (λ υ → c-same
             (c-∘ (D1.hY-c Γ Y (⊙ᵉ-assoc τ σ υ) (G.lab (τ ⊙ᵉ σ) s υ) (ix {N1} {suc m} {F.Fᴿ σ s} (tab {N1} {suc m} {F.Fᴿ σ s} hUs) υ))
                  (c-eq (ix-tab {N1} {suc m} {F.Fᴿ σ s} hUs υ)
                        (hU-c (⊙ᵉ-assoc τ σ υ) (G.lab (τ ⊙ᵉ σ) s υ) (ix {N1} {suc m} {F.F σ s} Q υ))))
             (cmk reflᶠ reflᶠ))
           ∙ᶠ tab-ix {N1} {suc m} {F.F σ s} Q)
      where
        hUs : (υ : Thᵉ N1 (suc m)) → F.Fᴿ σ s υ
        hUs υ = hU (⊙ᵉ-assoc τ σ υ) (G.lab (τ ⊙ᵉ σ) s υ) (ix {N1} {suc m} {F.F σ s} Q υ)

    ρUρD₁ : {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d')) (s : CS N1 (Rτ₁ Γ) σ) (q : DSk N1 (Rτ₁ Γ) (RτD₁ Γ Y) σ s)
          → ρU₁ σ s (D1.ρD₁ Γ Y σ s q) ≡ᶠ q
    ρUρD₁ {m} σ s (q , Q) =
      apᶠ (λ t → (q , t))
          (tab-cong {N1} {suc m} {F.Fᴿ σ s} _ _ (λ υ → c-same
             (c-∘ (hU-c (⊙ᵉ-assoc τ σ υ) (G.lab (τ ⊙ᵉ σ) s υ) (ix {N1} {suc m} {F.F σ s} (tab {N1} {suc m} {F.F σ s} hYs) υ))
                  (c-eq (ix-tab {N1} {suc m} {F.F σ s} hYs υ)
                        (D1.hY-c Γ Y (⊙ᵉ-assoc τ σ υ) (G.lab (τ ⊙ᵉ σ) s υ) (ix {N1} {suc m} {F.Fᴿ σ s} Q υ))))
             (cmk reflᶠ reflᶠ))
           ∙ᶠ tab-ix {N1} {suc m} {F.Fᴿ σ s} Q)
      where
        hYs : (υ : Thᵉ N1 (suc m)) → F.F σ s υ
        hYs υ = D1.hY Γ Y (⊙ᵉ-assoc τ σ υ) (G.lab (τ ⊙ᵉ σ) s υ) (ix {N1} {suc m} {F.Fᴿ σ s} Q υ)

    ρU₁-nat : {m l : ℕᵉ} (σ : Thᵉ (suc m) (suc d')) (υ : Thᵉ (suc l) (suc m)) (s : CS N1 (Rτ₁ Γ) σ)
              (q : DSk N1 Γ Y (τ ⊙ᵉ σ) s)
            → ρU₁ (σ ⊙ᵉ υ) (res N1 (Rτ₁ Γ) σ υ s)
                  (trF {S = λ i → CS N1 Γ i} (λ i c → DSk N1 Γ Y i c) (⊙ᵉ-assoc τ σ υ) reflᶠ (dres N1 Γ Y (τ ⊙ᵉ σ) υ s q))
              ≡ᶠ dres N1 (Rτ₁ Γ) (RτD₁ Γ Y) σ υ s (ρU₁ σ s q)
    ρU₁-nat σ υ s q =
         apᶠ (λ r → ρU₁ (σ ⊙ᵉ υ) (res N1 (Rτ₁ Γ) σ υ s)
                        (trF {S = λ i → CS N1 Γ i} (λ i c → DSk N1 Γ Y i c) (⊙ᵉ-assoc τ σ υ) reflᶠ (dres N1 Γ Y (τ ⊙ᵉ σ) υ s r)))
             (symᶠ (ρDρU₁ σ s q))
      ∙ᶠ apᶠ (ρU₁ (σ ⊙ᵉ υ) (res N1 (Rτ₁ Γ) σ υ s)) (D1.ρD₁-nat Γ Y σ υ s (ρU₁ σ s q))
      ∙ᶠ ρUρD₁ (σ ⊙ᵉ υ) (res N1 (Rτ₁ Γ) σ υ s) (dres N1 (Rτ₁ Γ) (RτD₁ Γ Y) σ υ s (ρU₁ σ s q))

  ----------------------------------------------------------------------
  -- Level 2.

  module U2 (Γ : CTw N2 d) (Y : DTw N2 Γ) where
    private
      module G = LvlR (sndᵉ Γ)

    hU : {i j : Thᵉ N2 (suc d)} (a : i ≡ᵉ j) {x : CS N1 (fstᵉ Γ) i} (l : G.CL i x)
         {q₂ : DSk N1 (fstᵉ Γ) (fstᵉ Y) i x} (q₁ : DSk N1 (fstᵉ Γ) (fstᵉ Y) j (trᵉ (λ i → CS N1 (fstᵉ Γ) i) a x))
       → trF {S = λ i → CS N1 (fstᵉ Γ) i} (λ i c → DSk N1 (fstᵉ Γ) (fstᵉ Y) i c) a reflᶠ q₂ ≡ᶠ q₁
       → sndᵉ Y i x l q₂ → sndᵉ Y j (trᵉ (λ i → CS N1 (fstᵉ Γ) i) a x) (Ls.hLB (sndᵉ Γ) a l) q₁
    hU reflᵉ l q₁ reflᶠ z = z

    hU-c : {i j : Thᵉ N2 (suc d)} (a : i ≡ᵉ j) {x : CS N1 (fstᵉ Γ) i} (l : G.CL i x)
           {q₂ : DSk N1 (fstᵉ Γ) (fstᵉ Y) i x} (q₁ : DSk N1 (fstᵉ Γ) (fstᵉ Y) j (trᵉ (λ i → CS N1 (fstᵉ Γ) i) a x))
           (P : trF {S = λ i → CS N1 (fstᵉ Γ) i} (λ i c → DSk N1 (fstᵉ Γ) (fstᵉ Y) i c) a reflᶠ q₂ ≡ᶠ q₁)
           (z : sndᵉ Y i x l q₂) → CoeOf (hU a l q₁ P z) z
    hU-c reflᵉ l q₁ reflᶠ z = cmk reflᶠ reflᶠ

    -- The path along which hU moves the labels.
    Pu : {m l : ℕᵉ} (σ : Thᵉ (suc m) (suc d')) (υ : Thᵉ (suc l) (suc m)) (s₀ : CS N1 (fstᵉ Γ) (τ ⊙ᵉ σ))
         (q : DSk N1 (fstᵉ Γ) (fstᵉ Y) (τ ⊙ᵉ σ) s₀)
       → trF {S = λ i → CS N1 (fstᵉ Γ) i} (λ i c → DSk N1 (fstᵉ Γ) (fstᵉ Y) i c) (⊙ᵉ-assoc τ σ υ) reflᶠ
             (dres N1 (fstᵉ Γ) (fstᵉ Y) (τ ⊙ᵉ σ) υ s₀ q)
         ≡ᶠ D1.ρD₁ (fstᵉ Γ) (fstᵉ Y) (σ ⊙ᵉ υ) (res N1 (Rτ₁ (fstᵉ Γ)) σ υ s₀)
                   (dres N1 (Rτ₁ (fstᵉ Γ)) (RτD₁ (fstᵉ Γ) (fstᵉ Y)) σ υ s₀ (U1.ρU₁ (fstᵉ Γ) (fstᵉ Y) σ s₀ q))
    Pu σ υ s₀ q =
         apᶠ (λ r → trF {S = λ i → CS N1 (fstᵉ Γ) i} (λ i c → DSk N1 (fstᵉ Γ) (fstᵉ Y) i c) (⊙ᵉ-assoc τ σ υ) reflᶠ
                        (dres N1 (fstᵉ Γ) (fstᵉ Y) (τ ⊙ᵉ σ) υ s₀ r))
             (symᶠ (U1.ρDρU₁ (fstᵉ Γ) (fstᵉ Y) σ s₀ q))
      ∙ᶠ D1.ρD₁-nat (fstᵉ Γ) (fstᵉ Y) σ υ s₀ (U1.ρU₁ (fstᵉ Γ) (fstᵉ Y) σ s₀ q)

    module F {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d')) (s : CS N2 (Rτ₂ Γ) σ) where
      Fd : DSk N1 (fstᵉ Γ) (fstᵉ Y) (τ ⊙ᵉ σ) (G.dec (τ ⊙ᵉ σ) s) → Thᵉ N2 (suc m) → Set
      Fd r υ = sndᵉ Y ((τ ⊙ᵉ σ) ⊙ᵉ υ) (res N1 (fstᵉ Γ) (τ ⊙ᵉ σ) υ (G.dec (τ ⊙ᵉ σ) s)) (G.lab (τ ⊙ᵉ σ) s υ)
                      (dres N1 (fstᵉ Γ) (fstᵉ Y) (τ ⊙ᵉ σ) υ (G.dec (τ ⊙ᵉ σ) s) r)
      Fu : DSk N1 (Rτ₁ (fstᵉ Γ)) (RτD₁ (fstᵉ Γ) (fstᵉ Y)) σ (G.dec (τ ⊙ᵉ σ) s) → Thᵉ N2 (suc m) → Set
      Fu r υ = sndᵉ (RτD₂ Γ Y) (σ ⊙ᵉ υ) (res N1 (Rτ₁ (fstᵉ Γ)) σ υ (G.dec (τ ⊙ᵉ σ) s)) (LvlR.lab (Ls.RL (sndᵉ Γ)) σ s υ)
                      (dres N1 (Rτ₁ (fstᵉ Γ)) (RτD₁ (fstᵉ Γ) (fstᵉ Y)) σ υ (G.dec (τ ⊙ᵉ σ) s) r)

    ρU₂ : {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d')) (s : CS N2 (Rτ₂ Γ) σ)
        → DSk N2 Γ Y (τ ⊙ᵉ σ) s → DSk N2 (Rτ₂ Γ) (RτD₂ Γ Y) σ s
    ρU₂ {m} σ s (q , Q) =
      U1.ρU₁ (fstᵉ Γ) (fstᵉ Y) σ (G.dec (τ ⊙ᵉ σ) s) q ,
      tab {N2} {suc m} {F.Fu σ s (U1.ρU₁ (fstᵉ Γ) (fstᵉ Y) σ (G.dec (τ ⊙ᵉ σ) s) q)}
          (λ υ → hU (⊙ᵉ-assoc τ σ υ) (G.lab (τ ⊙ᵉ σ) s υ) _ (Pu σ υ (G.dec (τ ⊙ᵉ σ) s) q) (ix {N2} {suc m} {F.Fd σ s q} Q υ))

    module RT {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d')) (s : CS N2 (Rτ₂ Γ) σ) where
      s₀ = G.dec (τ ⊙ᵉ σ) s

      ρDρU₂ : (q : DSk N2 Γ Y (τ ⊙ᵉ σ) s) → D2.ρD₂ Γ Y σ s (ρU₂ σ s q) ≡ᶠ q
      ρDρU₂ (q , Q) =
        pairᶠ {B = λ r → ΠTh N2 (suc m) (F.Fd σ s r)} (U1.ρDρU₁ (fstᵉ Γ) (fstᵉ Y) σ s₀ q)
              (coe-tab (F.Fd σ s) (U1.ρDρU₁ (fstᵉ Γ) (fstᵉ Y) σ s₀ q) hYs
               ∙ᶠ tab-cong {N2} {suc m} {F.Fd σ s q} _ _ (λ υ → c-same
                    (c-∘ (c-co (apᶠ (λ r → F.Fd σ s r υ) (U1.ρDρU₁ (fstᵉ Γ) (fstᵉ Y) σ s₀ q)) (hYs υ))
                         (c-∘ (N2.hY-c Γ Y (⊙ᵉ-assoc τ σ υ) (G.lab (τ ⊙ᵉ σ) s υ) _ (D1.ρD₁-nat (fstᵉ Γ) (fstᵉ Y) σ υ s₀ q')
                                       (ix {N2} {suc m} {F.Fu σ s q'} (tab {N2} {suc m} {F.Fu σ s q'} hUs) υ))
                              (c-eq (ix-tab {N2} {suc m} {F.Fu σ s q'} hUs υ)
                                    (hU-c (⊙ᵉ-assoc τ σ υ) (G.lab (τ ⊙ᵉ σ) s υ) _ (Pu σ υ s₀ q) (ix {N2} {suc m} {F.Fd σ s q} Q υ)))))
                    (cmk reflᶠ reflᶠ))
               ∙ᶠ tab-ix {N2} {suc m} {F.Fd σ s q} Q)
        where
          q' = U1.ρU₁ (fstᵉ Γ) (fstᵉ Y) σ s₀ q
          hUs : (υ : Thᵉ N2 (suc m)) → F.Fu σ s q' υ
          hUs υ = hU (⊙ᵉ-assoc τ σ υ) (G.lab (τ ⊙ᵉ σ) s υ) _ (Pu σ υ s₀ q) (ix {N2} {suc m} {F.Fd σ s q} Q υ)
          hYs : (υ : Thᵉ N2 (suc m)) → F.Fd σ s (D1.ρD₁ (fstᵉ Γ) (fstᵉ Y) σ s₀ q') υ
          hYs υ = D2.hY Γ Y (⊙ᵉ-assoc τ σ υ) (G.lab (τ ⊙ᵉ σ) s υ) _ (D1.ρD₁-nat (fstᵉ Γ) (fstᵉ Y) σ υ s₀ q')
                        (ix {N2} {suc m} {F.Fu σ s q'} (tab {N2} {suc m} {F.Fu σ s q'} hUs) υ)

      ρUρD₂ : (q : DSk N2 (Rτ₂ Γ) (RτD₂ Γ Y) σ s) → ρU₂ σ s (D2.ρD₂ Γ Y σ s q) ≡ᶠ q
      ρUρD₂ (q , Q) =
        pairᶠ {B = λ r → ΠTh N2 (suc m) (F.Fu σ s r)} (U1.ρUρD₁ (fstᵉ Γ) (fstᵉ Y) σ s₀ q)
              (coe-tab (F.Fu σ s) (U1.ρUρD₁ (fstᵉ Γ) (fstᵉ Y) σ s₀ q) hUs
               ∙ᶠ tab-cong {N2} {suc m} {F.Fu σ s q} _ _ (λ υ → c-same
                    (c-∘ (c-co (apᶠ (λ r → F.Fu σ s r υ) (U1.ρUρD₁ (fstᵉ Γ) (fstᵉ Y) σ s₀ q)) (hUs υ))
                         (c-∘ (hU-c (⊙ᵉ-assoc τ σ υ) (G.lab (τ ⊙ᵉ σ) s υ) _ (Pu σ υ s₀ q')
                                    (ix {N2} {suc m} {F.Fd σ s q'} (tab {N2} {suc m} {F.Fd σ s q'} hYs) υ))
                              (c-eq (ix-tab {N2} {suc m} {F.Fd σ s q'} hYs υ)
                                    (N2.hY-c Γ Y (⊙ᵉ-assoc τ σ υ) (G.lab (τ ⊙ᵉ σ) s υ) _ (D1.ρD₁-nat (fstᵉ Γ) (fstᵉ Y) σ υ s₀ q)
                                             (ix {N2} {suc m} {F.Fu σ s q} Q υ)))))
                    (cmk reflᶠ reflᶠ))
               ∙ᶠ tab-ix {N2} {suc m} {F.Fu σ s q} Q)
        where
          q' = D1.ρD₁ (fstᵉ Γ) (fstᵉ Y) σ s₀ q
          hYs : (υ : Thᵉ N2 (suc m)) → F.Fd σ s q' υ
          hYs υ = D2.hY Γ Y (⊙ᵉ-assoc τ σ υ) (G.lab (τ ⊙ᵉ σ) s υ) _ (D1.ρD₁-nat (fstᵉ Γ) (fstᵉ Y) σ υ s₀ q)
                        (ix {N2} {suc m} {F.Fu σ s q} Q υ)
          hUs : (υ : Thᵉ N2 (suc m)) → F.Fu σ s (U1.ρU₁ (fstᵉ Γ) (fstᵉ Y) σ s₀ q') υ
          hUs υ = hU (⊙ᵉ-assoc τ σ υ) (G.lab (τ ⊙ᵉ σ) s υ) _ (Pu σ υ s₀ q') (ix {N2} {suc m} {F.Fd σ s q'} (tab {N2} {suc m} {F.Fd σ s q'} hYs) υ)

    ρDρU₂ : {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d')) (s : CS N2 (Rτ₂ Γ) σ) (q : DSk N2 Γ Y (τ ⊙ᵉ σ) s)
          → D2.ρD₂ Γ Y σ s (ρU₂ σ s q) ≡ᶠ q
    ρDρU₂ σ s q = RT.ρDρU₂ σ s q

    ρUρD₂ : {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d')) (s : CS N2 (Rτ₂ Γ) σ) (q : DSk N2 (Rτ₂ Γ) (RτD₂ Γ Y) σ s)
          → ρU₂ σ s (D2.ρD₂ Γ Y σ s q) ≡ᶠ q
    ρUρD₂ σ s q = RT.ρUρD₂ σ s q

    ρU₂-nat : {m l : ℕᵉ} (σ : Thᵉ (suc m) (suc d')) (υ : Thᵉ (suc l) (suc m)) (s : CS N2 (Rτ₂ Γ) σ)
              (q : DSk N2 Γ Y (τ ⊙ᵉ σ) s)
            → ρU₂ (σ ⊙ᵉ υ) (res N2 (Rτ₂ Γ) σ υ s)
                  (trF {S = λ i → CS N2 Γ i} (λ i c → DSk N2 Γ Y i c) (⊙ᵉ-assoc τ σ υ) reflᶠ (dres N2 Γ Y (τ ⊙ᵉ σ) υ s q))
              ≡ᶠ dres N2 (Rτ₂ Γ) (RτD₂ Γ Y) σ υ s (ρU₂ σ s q)
    ρU₂-nat σ υ s q =
         apᶠ (λ r → ρU₂ (σ ⊙ᵉ υ) (res N2 (Rτ₂ Γ) σ υ s)
                        (trF {S = λ i → CS N2 Γ i} (λ i c → DSk N2 Γ Y i c) (⊙ᵉ-assoc τ σ υ) reflᶠ (dres N2 Γ Y (τ ⊙ᵉ σ) υ s r)))
             (symᶠ (ρDρU₂ σ s q))
      ∙ᶠ apᶠ (ρU₂ (σ ⊙ᵉ υ) (res N2 (Rτ₂ Γ) σ υ s)) (N2.ρD₂-nat Γ Y σ υ s (ρU₂ σ s q))
      ∙ᶠ ρUρD₂ (σ ⊙ᵉ υ) (res N2 (Rτ₂ Γ) σ υ s) (dres N2 (Rτ₂ Γ) (RτD₂ Γ Y) σ υ s (ρU₂ σ s q))

  ----------------------------------------------------------------------
  -- Level 3.

  module U3 (Γ : CTw N3 d) (Y : DTw N3 Γ) where
    private
      module G = LvlR (sndᵉ Γ)

    hU : {i j : Thᵉ N3 (suc d)} (a : i ≡ᵉ j) {x : CS N2 (fstᵉ Γ) i} (l : G.CL i x)
         {q₂ : DSk N2 (fstᵉ Γ) (fstᵉ Y) i x} (q₁ : DSk N2 (fstᵉ Γ) (fstᵉ Y) j (trᵉ (λ i → CS N2 (fstᵉ Γ) i) a x))
       → trF {S = λ i → CS N2 (fstᵉ Γ) i} (λ i c → DSk N2 (fstᵉ Γ) (fstᵉ Y) i c) a reflᶠ q₂ ≡ᶠ q₁
       → sndᵉ Y i x l q₂ → sndᵉ Y j (trᵉ (λ i → CS N2 (fstᵉ Γ) i) a x) (Ls.hLB (sndᵉ Γ) a l) q₁
    hU reflᵉ l q₁ reflᶠ z = z

    hU-c : {i j : Thᵉ N3 (suc d)} (a : i ≡ᵉ j) {x : CS N2 (fstᵉ Γ) i} (l : G.CL i x)
           {q₂ : DSk N2 (fstᵉ Γ) (fstᵉ Y) i x} (q₁ : DSk N2 (fstᵉ Γ) (fstᵉ Y) j (trᵉ (λ i → CS N2 (fstᵉ Γ) i) a x))
           (P : trF {S = λ i → CS N2 (fstᵉ Γ) i} (λ i c → DSk N2 (fstᵉ Γ) (fstᵉ Y) i c) a reflᶠ q₂ ≡ᶠ q₁)
           (z : sndᵉ Y i x l q₂) → CoeOf (hU a l q₁ P z) z
    hU-c reflᵉ l q₁ reflᶠ z = cmk reflᶠ reflᶠ

    -- The path along which hU moves the labels.
    Pu : {m l : ℕᵉ} (σ : Thᵉ (suc m) (suc d')) (υ : Thᵉ (suc l) (suc m)) (s₀ : CS N2 (fstᵉ Γ) (τ ⊙ᵉ σ))
         (q : DSk N2 (fstᵉ Γ) (fstᵉ Y) (τ ⊙ᵉ σ) s₀)
       → trF {S = λ i → CS N2 (fstᵉ Γ) i} (λ i c → DSk N2 (fstᵉ Γ) (fstᵉ Y) i c) (⊙ᵉ-assoc τ σ υ) reflᶠ
             (dres N2 (fstᵉ Γ) (fstᵉ Y) (τ ⊙ᵉ σ) υ s₀ q)
         ≡ᶠ D2.ρD₂ (fstᵉ Γ) (fstᵉ Y) (σ ⊙ᵉ υ) (res N2 (Rτ₂ (fstᵉ Γ)) σ υ s₀)
                   (dres N2 (Rτ₂ (fstᵉ Γ)) (RτD₂ (fstᵉ Γ) (fstᵉ Y)) σ υ s₀ (U2.ρU₂ (fstᵉ Γ) (fstᵉ Y) σ s₀ q))
    Pu σ υ s₀ q =
         apᶠ (λ r → trF {S = λ i → CS N2 (fstᵉ Γ) i} (λ i c → DSk N2 (fstᵉ Γ) (fstᵉ Y) i c) (⊙ᵉ-assoc τ σ υ) reflᶠ
                        (dres N2 (fstᵉ Γ) (fstᵉ Y) (τ ⊙ᵉ σ) υ s₀ r))
             (symᶠ (U2.ρDρU₂ (fstᵉ Γ) (fstᵉ Y) σ s₀ q))
      ∙ᶠ N2.ρD₂-nat (fstᵉ Γ) (fstᵉ Y) σ υ s₀ (U2.ρU₂ (fstᵉ Γ) (fstᵉ Y) σ s₀ q)

    module F {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d')) (s : CS N3 (Rτ₃ Γ) σ) where
      Fd : DSk N2 (fstᵉ Γ) (fstᵉ Y) (τ ⊙ᵉ σ) (G.dec (τ ⊙ᵉ σ) s) → Thᵉ N3 (suc m) → Set
      Fd r υ = sndᵉ Y ((τ ⊙ᵉ σ) ⊙ᵉ υ) (res N2 (fstᵉ Γ) (τ ⊙ᵉ σ) υ (G.dec (τ ⊙ᵉ σ) s)) (G.lab (τ ⊙ᵉ σ) s υ)
                      (dres N2 (fstᵉ Γ) (fstᵉ Y) (τ ⊙ᵉ σ) υ (G.dec (τ ⊙ᵉ σ) s) r)
      Fu : DSk N2 (Rτ₂ (fstᵉ Γ)) (RτD₂ (fstᵉ Γ) (fstᵉ Y)) σ (G.dec (τ ⊙ᵉ σ) s) → Thᵉ N3 (suc m) → Set
      Fu r υ = sndᵉ (RτD₃ Γ Y) (σ ⊙ᵉ υ) (res N2 (Rτ₂ (fstᵉ Γ)) σ υ (G.dec (τ ⊙ᵉ σ) s)) (LvlR.lab (Ls.RL (sndᵉ Γ)) σ s υ)
                      (dres N2 (Rτ₂ (fstᵉ Γ)) (RτD₂ (fstᵉ Γ) (fstᵉ Y)) σ υ (G.dec (τ ⊙ᵉ σ) s) r)

    ρU₃ : {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d')) (s : CS N3 (Rτ₃ Γ) σ)
        → DSk N3 Γ Y (τ ⊙ᵉ σ) s → DSk N3 (Rτ₃ Γ) (RτD₃ Γ Y) σ s
    ρU₃ {m} σ s (q , Q) =
      U2.ρU₂ (fstᵉ Γ) (fstᵉ Y) σ (G.dec (τ ⊙ᵉ σ) s) q ,
      tab {N3} {suc m} {F.Fu σ s (U2.ρU₂ (fstᵉ Γ) (fstᵉ Y) σ (G.dec (τ ⊙ᵉ σ) s) q)}
          (λ υ → hU (⊙ᵉ-assoc τ σ υ) (G.lab (τ ⊙ᵉ σ) s υ) _ (Pu σ υ (G.dec (τ ⊙ᵉ σ) s) q) (ix {N3} {suc m} {F.Fd σ s q} Q υ))

    module RT {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d')) (s : CS N3 (Rτ₃ Γ) σ) where
      s₀ = G.dec (τ ⊙ᵉ σ) s

      ρDρU₃ : (q : DSk N3 Γ Y (τ ⊙ᵉ σ) s) → D3.ρD₃ Γ Y σ s (ρU₃ σ s q) ≡ᶠ q
      ρDρU₃ (q , Q) =
        pairᶠ {B = λ r → ΠTh N3 (suc m) (F.Fd σ s r)} (U2.ρDρU₂ (fstᵉ Γ) (fstᵉ Y) σ s₀ q)
              (coe-tab (F.Fd σ s) (U2.ρDρU₂ (fstᵉ Γ) (fstᵉ Y) σ s₀ q) hYs
               ∙ᶠ tab-cong {N3} {suc m} {F.Fd σ s q} _ _ (λ υ → c-same
                    (c-∘ (c-co (apᶠ (λ r → F.Fd σ s r υ) (U2.ρDρU₂ (fstᵉ Γ) (fstᵉ Y) σ s₀ q)) (hYs υ))
                         (c-∘ (D3.hY-c Γ Y (⊙ᵉ-assoc τ σ υ) (G.lab (τ ⊙ᵉ σ) s υ) _ (N2.ρD₂-nat (fstᵉ Γ) (fstᵉ Y) σ υ s₀ q')
                                       (ix {N3} {suc m} {F.Fu σ s q'} (tab {N3} {suc m} {F.Fu σ s q'} hUs) υ))
                              (c-eq (ix-tab {N3} {suc m} {F.Fu σ s q'} hUs υ)
                                    (hU-c (⊙ᵉ-assoc τ σ υ) (G.lab (τ ⊙ᵉ σ) s υ) _ (Pu σ υ s₀ q) (ix {N3} {suc m} {F.Fd σ s q} Q υ)))))
                    (cmk reflᶠ reflᶠ))
               ∙ᶠ tab-ix {N3} {suc m} {F.Fd σ s q} Q)
        where
          q' = U2.ρU₂ (fstᵉ Γ) (fstᵉ Y) σ s₀ q
          hUs : (υ : Thᵉ N3 (suc m)) → F.Fu σ s q' υ
          hUs υ = hU (⊙ᵉ-assoc τ σ υ) (G.lab (τ ⊙ᵉ σ) s υ) _ (Pu σ υ s₀ q) (ix {N3} {suc m} {F.Fd σ s q} Q υ)
          hYs : (υ : Thᵉ N3 (suc m)) → F.Fd σ s (D2.ρD₂ (fstᵉ Γ) (fstᵉ Y) σ s₀ q') υ
          hYs υ = D3.hY Γ Y (⊙ᵉ-assoc τ σ υ) (G.lab (τ ⊙ᵉ σ) s υ) _ (N2.ρD₂-nat (fstᵉ Γ) (fstᵉ Y) σ υ s₀ q')
                        (ix {N3} {suc m} {F.Fu σ s q'} (tab {N3} {suc m} {F.Fu σ s q'} hUs) υ)

      ρUρD₃ : (q : DSk N3 (Rτ₃ Γ) (RτD₃ Γ Y) σ s) → ρU₃ σ s (D3.ρD₃ Γ Y σ s q) ≡ᶠ q
      ρUρD₃ (q , Q) =
        pairᶠ {B = λ r → ΠTh N3 (suc m) (F.Fu σ s r)} (U2.ρUρD₂ (fstᵉ Γ) (fstᵉ Y) σ s₀ q)
              (coe-tab (F.Fu σ s) (U2.ρUρD₂ (fstᵉ Γ) (fstᵉ Y) σ s₀ q) hUs
               ∙ᶠ tab-cong {N3} {suc m} {F.Fu σ s q} _ _ (λ υ → c-same
                    (c-∘ (c-co (apᶠ (λ r → F.Fu σ s r υ) (U2.ρUρD₂ (fstᵉ Γ) (fstᵉ Y) σ s₀ q)) (hUs υ))
                         (c-∘ (hU-c (⊙ᵉ-assoc τ σ υ) (G.lab (τ ⊙ᵉ σ) s υ) _ (Pu σ υ s₀ q')
                                    (ix {N3} {suc m} {F.Fd σ s q'} (tab {N3} {suc m} {F.Fd σ s q'} hYs) υ))
                              (c-eq (ix-tab {N3} {suc m} {F.Fd σ s q'} hYs υ)
                                    (D3.hY-c Γ Y (⊙ᵉ-assoc τ σ υ) (G.lab (τ ⊙ᵉ σ) s υ) _ (N2.ρD₂-nat (fstᵉ Γ) (fstᵉ Y) σ υ s₀ q)
                                             (ix {N3} {suc m} {F.Fu σ s q} Q υ)))))
                    (cmk reflᶠ reflᶠ))
               ∙ᶠ tab-ix {N3} {suc m} {F.Fu σ s q} Q)
        where
          q' = D2.ρD₂ (fstᵉ Γ) (fstᵉ Y) σ s₀ q
          hYs : (υ : Thᵉ N3 (suc m)) → F.Fd σ s q' υ
          hYs υ = D3.hY Γ Y (⊙ᵉ-assoc τ σ υ) (G.lab (τ ⊙ᵉ σ) s υ) _ (N2.ρD₂-nat (fstᵉ Γ) (fstᵉ Y) σ υ s₀ q)
                        (ix {N3} {suc m} {F.Fu σ s q} Q υ)
          hUs : (υ : Thᵉ N3 (suc m)) → F.Fu σ s (U2.ρU₂ (fstᵉ Γ) (fstᵉ Y) σ s₀ q') υ
          hUs υ = hU (⊙ᵉ-assoc τ σ υ) (G.lab (τ ⊙ᵉ σ) s υ) _ (Pu σ υ s₀ q') (ix {N3} {suc m} {F.Fd σ s q'} (tab {N3} {suc m} {F.Fd σ s q'} hYs) υ)

    ρDρU₃ : {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d')) (s : CS N3 (Rτ₃ Γ) σ) (q : DSk N3 Γ Y (τ ⊙ᵉ σ) s)
          → D3.ρD₃ Γ Y σ s (ρU₃ σ s q) ≡ᶠ q
    ρDρU₃ σ s q = RT.ρDρU₃ σ s q

    ρUρD₃ : {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d')) (s : CS N3 (Rτ₃ Γ) σ) (q : DSk N3 (Rτ₃ Γ) (RτD₃ Γ Y) σ s)
          → ρU₃ σ s (D3.ρD₃ Γ Y σ s q) ≡ᶠ q
    ρUρD₃ σ s q = RT.ρUρD₃ σ s q

    ρU₃-nat : {m l : ℕᵉ} (σ : Thᵉ (suc m) (suc d')) (υ : Thᵉ (suc l) (suc m)) (s : CS N3 (Rτ₃ Γ) σ)
              (q : DSk N3 Γ Y (τ ⊙ᵉ σ) s)
            → ρU₃ (σ ⊙ᵉ υ) (res N3 (Rτ₃ Γ) σ υ s)
                  (trF {S = λ i → CS N3 Γ i} (λ i c → DSk N3 Γ Y i c) (⊙ᵉ-assoc τ σ υ) reflᶠ (dres N3 Γ Y (τ ⊙ᵉ σ) υ s q))
              ≡ᶠ dres N3 (Rτ₃ Γ) (RτD₃ Γ Y) σ υ s (ρU₃ σ s q)
    ρU₃-nat σ υ s q =
         apᶠ (λ r → ρU₃ (σ ⊙ᵉ υ) (res N3 (Rτ₃ Γ) σ υ s)
                        (trF {S = λ i → CS N3 Γ i} (λ i c → DSk N3 Γ Y i c) (⊙ᵉ-assoc τ σ υ) reflᶠ (dres N3 Γ Y (τ ⊙ᵉ σ) υ s r)))
             (symᶠ (ρDρU₃ σ s q))
      ∙ᶠ apᶠ (ρU₃ (σ ⊙ᵉ υ) (res N3 (Rτ₃ Γ) σ υ s)) (N3.ρD₃-nat Γ Y σ υ s (ρU₃ σ s q))
      ∙ᶠ ρUρD₃ (σ ⊙ᵉ υ) (res N3 (Rτ₃ Γ) σ υ s) (dres N3 (Rτ₃ Γ) (RτD₃ Γ Y) σ υ s (ρU₃ σ s q))
