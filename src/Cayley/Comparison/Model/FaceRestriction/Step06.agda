{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- Restriction of terms to a face; the boundary of a restricted term is the
-- restriction of the term's boundary.
--
-- For a face τ : Δ^{d'} → Δ^d and a term t of A over Γ (DSec, the
-- model's Tmᴹ), the restricted term RτS t of RτD A over Rτ Γ
-- (FaceRestriction.Restriction):
--
--   RτS₁ t         t's label at τ ⊙ σ, on the nose (RτD₁ A's label at σ
--                  is A's at τ ⊙ σ);
--   RτSₖ₊₁ t       t's label at τ ⊙ σ, coerced along ρD-dskₖ: the
--                  restricted boundary ρD (dsk (RτS t) σ s) is t's
--                  boundary at τ ⊙ σ;
--   dcoX-ρDₖ       ρD is a levelwise coercion (D1.hY-c, RI's hY-c);
--   dsk-RτSₖ       the boundary of RτS t at σ is a levelwise coercion of
--                  t's at τ ⊙ σ across the arities: each label is t's at
--                  τ ⊙ (σ ⊙ υ) over the moved closure and label (smQc,
--                  then c-co), which is t's at (τ ⊙ σ) ⊙ υ by c-sec along
--                  ⊙ᵉ-assoc (the move is trF, trF-hLB);
--   ρD-dskₖ        hence the outer equality, by dcoX-same.
------------------------------------------------------------------------

module Cayley.Comparison.Model.FaceRestriction.Step06 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; _≡ᵉ_ ; reflᵉ ; _≡ᶠ_ ; reflᶠ ; symᶠ ; apᶠ ; coeᶠ ; Thᵉ ; _⊙ᵉ_ ; ⊙ᵉ-assoc ; ix ; ix-tab)
open import Cayley.Comparison.Model.OuterTransport using (trᵉ ; trF)
open import Cayley.Comparison.Model.OuterSigma using (ttᵉ ; _,ᵉ_ ; fstᵉ ; sndᵉ)
open import Cayley.Comparison.Model.Contexts using (LvlR ; CTw ; CS ; res ; DTw ; DSk ; dres ; trT)
open import Cayley.Comparison.Model.Terms using (DSec ; dsk)
open import Cayley.Comparison.Model.Reindexing using (c-co ; c-∘ ; c-eq ; c-inv)
open import Cayley.Comparison.Model.BasedPaths using (c-sec)
open import Cayley.Comparison.Model.IdentityTypes using (module SM)
open import Cayley.Comparison.Model.FaceRestriction.Restriction using (module Restr)
open import Cayley.Comparison.Model.FaceRestriction.Step03 using (N1 ; N2 ; N3 ; module RI)
open import Cayley.Comparison.Model.FaceRestriction.Step05 using (DCoX ; dcoX-inv ; dcoX-same)

module RS {d d' : ℕᵉ} (τ : Thᵉ (suc d') (suc d)) where
  open Restr τ
  open RI τ

  ----------------------------------------------------------------------
  -- The move of labels along a path of faces is trF.

  trF-hLB₀ : (L : LvlR zero {d} (λ _ → ⊤) (λ _ _ _ → tt)) {i j : Thᵉ N1 (suc d)} (a : i ≡ᵉ j)
             (p : trᵉ (λ _ → ⊤) a tt ≡ᶠ tt) (l : LvlR.CL L i tt)
           → trF {S = λ _ → ⊤} (λ i c → LvlR.CL L i c) a p l ≡ᶠ L0.hLB L a l
  trF-hLB₀ L reflᵉ reflᶠ l = reflᶠ

  trF-hLB : {k : ℕᵉ} {S : {m : ℕᵉ} → Thᵉ (suc m) (suc d) → Set}
            {r : {m l : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (υ : Thᵉ (suc l) (suc m)) → S σ → S (σ ⊙ᵉ υ)}
            (L : LvlR k S r) {i j : Thᵉ (suc k) (suc d)} (a : i ≡ᵉ j) {x : S i} (l : LvlR.CL L i x)
          → trF {S = λ i → S i} (λ i c → LvlR.CL L i c) a reflᶠ l ≡ᶠ Ls.hLB L a l
  trF-hLB L reflᵉ l = reflᶠ

  ----------------------------------------------------------------------
  -- K = 1.

  RτS₁ : (Γ : CTw N1 d) (A : DTw N1 Γ) → DSec N1 Γ A → DSec N1 (Rτ₁ Γ) (RτD₁ Γ A)
  RτS₁ Γ A t = record {} ,ᵉ (λ σ s x → sndᵉ t (τ ⊙ᵉ σ) s x)

  dcoX-ρD₁ : (Γ : CTw N1 d) (Y : DTw N1 Γ) {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d')) (s : CS N1 (Rτ₁ Γ) σ)
             (q : DSk N1 (Rτ₁ Γ) (RτD₁ Γ Y) σ s)
           → DCoX N1 {Γ = Γ} {Rτ₁ Γ} {Y} {RτD₁ Γ Y} {m} {τ ⊙ᵉ σ} {σ} {s} {s} (D1.ρD₁ Γ Y σ s q) q
  dcoX-ρD₁ Γ Y {m} σ s (q , Q) =
    ttᵉ ,ᵉ (λ υ → c-eq (ix-tab {N1} {suc m} {F} f υ) (D1.hY-c Γ Y (⊙ᵉ-assoc τ σ υ) (G.lab (τ ⊙ᵉ σ) s υ) (ix {N1} {suc m} {Fᴿ} Q υ)))
    where
      module G = LvlR (sndᵉ Γ)
      F : Thᵉ N1 (suc m) → Set
      F υ = sndᵉ Y ((τ ⊙ᵉ σ) ⊙ᵉ υ) tt (G.lab (τ ⊙ᵉ σ) s υ) tt
      Fᴿ : Thᵉ N1 (suc m) → Set
      Fᴿ υ = sndᵉ Y (τ ⊙ᵉ (σ ⊙ᵉ υ)) tt (L0.hLB (sndᵉ Γ) (⊙ᵉ-assoc τ σ υ) (G.lab (τ ⊙ᵉ σ) s υ)) tt
      f : (υ : Thᵉ N1 (suc m)) → F υ
      f υ = D1.hY Γ Y (⊙ᵉ-assoc τ σ υ) (G.lab (τ ⊙ᵉ σ) s υ) (ix {N1} {suc m} {Fᴿ} Q υ)

  dsk-RτS₁ : (Γ : CTw N1 d) (A : DTw N1 Γ) (t : DSec N1 Γ A) {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d')) (s : CS N1 (Rτ₁ Γ) σ)
           → DCoX N1 {Γ = Rτ₁ Γ} {Γ} {RτD₁ Γ A} {A} {m} {σ} {τ ⊙ᵉ σ} {s} {s}
                  (dsk N1 (Rτ₁ Γ) (RτD₁ Γ A) (RτS₁ Γ A t) σ s) (dsk N1 Γ A t (τ ⊙ᵉ σ) s)
  dsk-RτS₁ Γ A t σ s =
    ttᵉ ,ᵉ (λ υ → c-∘ (SM.smQc zero (Rτ₁ Γ) (RτD₁ Γ A) (RτS₁ Γ A t) σ s υ)
                      (c-∘ (c-sec {S = λ _ → ⊤} {T = λ i c → LvlR.CL (sndᵉ Γ) i c}
                                  (λ i c y → sndᵉ A i c y (dsk zero (fstᵉ Γ) (fstᵉ A) (fstᵉ t) i c)) (sndᵉ t)
                                  (⊙ᵉ-assoc τ σ υ) (trT (⊙ᵉ-assoc τ σ υ))
                                  (trF-hLB₀ (sndᵉ Γ) (⊙ᵉ-assoc τ σ υ) (trT (⊙ᵉ-assoc τ σ υ)) (LvlR.lab (sndᵉ Γ) (τ ⊙ᵉ σ) s υ)))
                           (c-inv (SM.smQc zero Γ A t (τ ⊙ᵉ σ) s υ))))

  ρD-dsk₁ : (Γ : CTw N1 d) (A : DTw N1 Γ) (t : DSec N1 Γ A) {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d')) (s : CS N1 (Rτ₁ Γ) σ)
          → D1.ρD₁ Γ A σ s (dsk N1 (Rτ₁ Γ) (RτD₁ Γ A) (RτS₁ Γ A t) σ s) ≡ᶠ dsk N1 Γ A t (τ ⊙ᵉ σ) s
  ρD-dsk₁ Γ A t σ s =
    dcoX-same N1 (D1.ρD₁ Γ A σ s (dsk N1 (Rτ₁ Γ) (RτD₁ Γ A) (RτS₁ Γ A t) σ s)) (dsk N1 Γ A t (τ ⊙ᵉ σ) s)
              (dsk N1 (Rτ₁ Γ) (RτD₁ Γ A) (RτS₁ Γ A t) σ s)
              (dcoX-ρD₁ Γ A σ s (dsk N1 (Rτ₁ Γ) (RτD₁ Γ A) (RτS₁ Γ A t) σ s))
              (dcoX-inv N1 (dsk-RτS₁ Γ A t σ s))

  ----------------------------------------------------------------------
  -- K = 2.

  RτS₂ : (Γ : CTw N2 d) (A : DTw N2 Γ) → DSec N2 Γ A → DSec N2 (Rτ₂ Γ) (RτD₂ Γ A)
  RτS₂ Γ A t = RτS₁ (fstᵉ Γ) (fstᵉ A) (fstᵉ t) ,ᵉ
    (λ σ s x → coeᶠ (apᶠ (sndᵉ A (τ ⊙ᵉ σ) s x) (symᶠ (ρD-dsk₁ (fstᵉ Γ) (fstᵉ A) (fstᵉ t) σ s))) (sndᵉ t (τ ⊙ᵉ σ) s x))

  dcoX-ρD₂ : (Γ : CTw N2 d) (Y : DTw N2 Γ) {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d')) (s : CS N2 (Rτ₂ Γ) σ)
             (q : DSk N2 (Rτ₂ Γ) (RτD₂ Γ Y) σ s)
           → DCoX N2 {Γ = Γ} {Rτ₂ Γ} {Y} {RτD₂ Γ Y} {m} {τ ⊙ᵉ σ} {σ} {s} {s} (D2.ρD₂ Γ Y σ s q) q
  dcoX-ρD₂ Γ Y {m} σ s (q , Q) =
    dcoX-ρD₁ Γ₀ Y₀ σ s₀ q ,ᵉ
    (λ υ → c-eq (ix-tab {N2} {suc m} {F} f υ)
                (N2.hY-c Γ Y (⊙ᵉ-assoc τ σ υ) (G.lab (τ ⊙ᵉ σ) s υ) _ (D1.ρD₁-nat Γ₀ Y₀ σ υ s₀ q) (ix {N2} {suc m} {Pᴿ} Q υ)))
    where
      Γ₀ = fstᵉ Γ
      Y₀ = fstᵉ Y
      module G = LvlR (sndᵉ Γ)
      s₀ = G.dec (τ ⊙ᵉ σ) s
      F : Thᵉ N2 (suc m) → Set
      F υ = sndᵉ Y ((τ ⊙ᵉ σ) ⊙ᵉ υ) (res N1 Γ₀ (τ ⊙ᵉ σ) υ s₀) (G.lab (τ ⊙ᵉ σ) s υ)
                   (dres N1 Γ₀ Y₀ (τ ⊙ᵉ σ) υ s₀ (D1.ρD₁ Γ₀ Y₀ σ s₀ q))
      Pᴿ : Thᵉ N2 (suc m) → Set
      Pᴿ υ = sndᵉ (RτD₂ Γ Y) (σ ⊙ᵉ υ) (res N1 (Rτ₁ Γ₀) σ υ s₀) (LvlR.lab (Ls.RL (sndᵉ Γ)) σ s υ)
                   (dres N1 (Rτ₁ Γ₀) (RτD₁ Γ₀ Y₀) σ υ s₀ q)
      f : (υ : Thᵉ N2 (suc m)) → F υ
      f υ = D2.hY Γ Y (⊙ᵉ-assoc τ σ υ) (G.lab (τ ⊙ᵉ σ) s υ) _ (D1.ρD₁-nat Γ₀ Y₀ σ υ s₀ q) (ix {N2} {suc m} {Pᴿ} Q υ)

  dsk-RτS₂ : (Γ : CTw N2 d) (A : DTw N2 Γ) (t : DSec N2 Γ A) {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d')) (s : CS N2 (Rτ₂ Γ) σ)
           → DCoX N2 {Γ = Rτ₂ Γ} {Γ} {RτD₂ Γ A} {A} {m} {σ} {τ ⊙ᵉ σ} {s} {s}
                  (dsk N2 (Rτ₂ Γ) (RτD₂ Γ A) (RτS₂ Γ A t) σ s) (dsk N2 Γ A t (τ ⊙ᵉ σ) s)
  dsk-RτS₂ Γ A t σ s =
    dsk-RτS₁ Γ₀ A₀ t₀ σ s₀ ,ᵉ
    (λ υ → c-∘ (SM.smQc N1 (Rτ₂ Γ) (RτD₂ Γ A) (RτS₂ Γ A t) σ s υ)
               (c-∘ (c-co (apᶠ (sndᵉ A (τ ⊙ᵉ (σ ⊙ᵉ υ)) (res N1 (Rτ₁ Γ₀) σ υ s₀) (LvlR.lab (Ls.RL (sndᵉ Γ)) σ s υ))
                               (symᶠ (ρD-dsk₁ Γ₀ A₀ t₀ (σ ⊙ᵉ υ) (res N1 (Rτ₁ Γ₀) σ υ s₀))))
                          (sndᵉ t (τ ⊙ᵉ (σ ⊙ᵉ υ)) (res N1 (Rτ₁ Γ₀) σ υ s₀) (LvlR.lab (Ls.RL (sndᵉ Γ)) σ s υ)))
                    (c-∘ (c-sec {S = λ i → CS N1 Γ₀ i} {T = λ i c → LvlR.CL (sndᵉ Γ) i c}
                                (λ i c y → sndᵉ A i c y (dsk N1 Γ₀ A₀ t₀ i c)) (sndᵉ t)
                                (⊙ᵉ-assoc τ σ υ) reflᶠ (trF-hLB (sndᵉ Γ) (⊙ᵉ-assoc τ σ υ) (G.lab (τ ⊙ᵉ σ) s υ)))
                         (c-inv (SM.smQc N1 Γ A t (τ ⊙ᵉ σ) s υ)))))
    where
      Γ₀ = fstᵉ Γ
      A₀ = fstᵉ A
      t₀ = fstᵉ t
      module G = LvlR (sndᵉ Γ)
      s₀ = G.dec (τ ⊙ᵉ σ) s

  ρD-dsk₂ : (Γ : CTw N2 d) (A : DTw N2 Γ) (t : DSec N2 Γ A) {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d')) (s : CS N2 (Rτ₂ Γ) σ)
          → D2.ρD₂ Γ A σ s (dsk N2 (Rτ₂ Γ) (RτD₂ Γ A) (RτS₂ Γ A t) σ s) ≡ᶠ dsk N2 Γ A t (τ ⊙ᵉ σ) s
  ρD-dsk₂ Γ A t σ s =
    dcoX-same N2 (D2.ρD₂ Γ A σ s (dsk N2 (Rτ₂ Γ) (RτD₂ Γ A) (RτS₂ Γ A t) σ s)) (dsk N2 Γ A t (τ ⊙ᵉ σ) s)
              (dsk N2 (Rτ₂ Γ) (RτD₂ Γ A) (RτS₂ Γ A t) σ s)
              (dcoX-ρD₂ Γ A σ s (dsk N2 (Rτ₂ Γ) (RτD₂ Γ A) (RτS₂ Γ A t) σ s))
              (dcoX-inv N2 (dsk-RτS₂ Γ A t σ s))

  ----------------------------------------------------------------------
  -- K = 3.

  RτS₃ : (Γ : CTw N3 d) (A : DTw N3 Γ) → DSec N3 Γ A → DSec N3 (Rτ₃ Γ) (RτD₃ Γ A)
  RτS₃ Γ A t = RτS₂ (fstᵉ Γ) (fstᵉ A) (fstᵉ t) ,ᵉ
    (λ σ s x → coeᶠ (apᶠ (sndᵉ A (τ ⊙ᵉ σ) s x) (symᶠ (ρD-dsk₂ (fstᵉ Γ) (fstᵉ A) (fstᵉ t) σ s))) (sndᵉ t (τ ⊙ᵉ σ) s x))

  dcoX-ρD₃ : (Γ : CTw N3 d) (Y : DTw N3 Γ) {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d')) (s : CS N3 (Rτ₃ Γ) σ)
             (q : DSk N3 (Rτ₃ Γ) (RτD₃ Γ Y) σ s)
           → DCoX N3 {Γ = Γ} {Rτ₃ Γ} {Y} {RτD₃ Γ Y} {m} {τ ⊙ᵉ σ} {σ} {s} {s} (D3.ρD₃ Γ Y σ s q) q
  dcoX-ρD₃ Γ Y {m} σ s (q , Q) =
    dcoX-ρD₂ Γ₀ Y₀ σ s₀ q ,ᵉ
    (λ υ → c-eq (ix-tab {N3} {suc m} {F} f υ)
                (D3.hY-c Γ Y (⊙ᵉ-assoc τ σ υ) (G.lab (τ ⊙ᵉ σ) s υ) _ (N2.ρD₂-nat Γ₀ Y₀ σ υ s₀ q) (ix {N3} {suc m} {Pᴿ} Q υ)))
    where
      Γ₀ = fstᵉ Γ
      Y₀ = fstᵉ Y
      module G = LvlR (sndᵉ Γ)
      s₀ = G.dec (τ ⊙ᵉ σ) s
      F : Thᵉ N3 (suc m) → Set
      F υ = sndᵉ Y ((τ ⊙ᵉ σ) ⊙ᵉ υ) (res N2 Γ₀ (τ ⊙ᵉ σ) υ s₀) (G.lab (τ ⊙ᵉ σ) s υ)
                   (dres N2 Γ₀ Y₀ (τ ⊙ᵉ σ) υ s₀ (D2.ρD₂ Γ₀ Y₀ σ s₀ q))
      Pᴿ : Thᵉ N3 (suc m) → Set
      Pᴿ υ = sndᵉ (RτD₃ Γ Y) (σ ⊙ᵉ υ) (res N2 (Rτ₂ Γ₀) σ υ s₀) (LvlR.lab (Ls.RL (sndᵉ Γ)) σ s υ)
                   (dres N2 (Rτ₂ Γ₀) (RτD₂ Γ₀ Y₀) σ υ s₀ q)
      f : (υ : Thᵉ N3 (suc m)) → F υ
      f υ = D3.hY Γ Y (⊙ᵉ-assoc τ σ υ) (G.lab (τ ⊙ᵉ σ) s υ) _ (N2.ρD₂-nat Γ₀ Y₀ σ υ s₀ q) (ix {N3} {suc m} {Pᴿ} Q υ)

  dsk-RτS₃ : (Γ : CTw N3 d) (A : DTw N3 Γ) (t : DSec N3 Γ A) {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d')) (s : CS N3 (Rτ₃ Γ) σ)
           → DCoX N3 {Γ = Rτ₃ Γ} {Γ} {RτD₃ Γ A} {A} {m} {σ} {τ ⊙ᵉ σ} {s} {s}
                  (dsk N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A t) σ s) (dsk N3 Γ A t (τ ⊙ᵉ σ) s)
  dsk-RτS₃ Γ A t σ s =
    dsk-RτS₂ Γ₀ A₀ t₀ σ s₀ ,ᵉ
    (λ υ → c-∘ (SM.smQc N2 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A t) σ s υ)
               (c-∘ (c-co (apᶠ (sndᵉ A (τ ⊙ᵉ (σ ⊙ᵉ υ)) (res N2 (Rτ₂ Γ₀) σ υ s₀) (LvlR.lab (Ls.RL (sndᵉ Γ)) σ s υ))
                               (symᶠ (ρD-dsk₂ Γ₀ A₀ t₀ (σ ⊙ᵉ υ) (res N2 (Rτ₂ Γ₀) σ υ s₀))))
                          (sndᵉ t (τ ⊙ᵉ (σ ⊙ᵉ υ)) (res N2 (Rτ₂ Γ₀) σ υ s₀) (LvlR.lab (Ls.RL (sndᵉ Γ)) σ s υ)))
                    (c-∘ (c-sec {S = λ i → CS N2 Γ₀ i} {T = λ i c → LvlR.CL (sndᵉ Γ) i c}
                                (λ i c y → sndᵉ A i c y (dsk N2 Γ₀ A₀ t₀ i c)) (sndᵉ t)
                                (⊙ᵉ-assoc τ σ υ) reflᶠ (trF-hLB (sndᵉ Γ) (⊙ᵉ-assoc τ σ υ) (G.lab (τ ⊙ᵉ σ) s υ)))
                         (c-inv (SM.smQc N2 Γ A t (τ ⊙ᵉ σ) s υ)))))
    where
      Γ₀ = fstᵉ Γ
      A₀ = fstᵉ A
      t₀ = fstᵉ t
      module G = LvlR (sndᵉ Γ)
      s₀ = G.dec (τ ⊙ᵉ σ) s

  ρD-dsk₃ : (Γ : CTw N3 d) (A : DTw N3 Γ) (t : DSec N3 Γ A) {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d')) (s : CS N3 (Rτ₃ Γ) σ)
          → D3.ρD₃ Γ A σ s (dsk N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A t) σ s) ≡ᶠ dsk N3 Γ A t (τ ⊙ᵉ σ) s
  ρD-dsk₃ Γ A t σ s =
    dcoX-same N3 (D3.ρD₃ Γ A σ s (dsk N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A t) σ s)) (dsk N3 Γ A t (τ ⊙ᵉ σ) s)
              (dsk N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A t) σ s)
              (dcoX-ρD₃ Γ A σ s (dsk N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A t) σ s))
              (dcoX-inv N3 (dsk-RτS₃ Γ A t σ s))

  -- The model's Tmᴹ at K = 3.
  RτS : (Γ : CTw N3 d) (A : DTw N3 Γ) → DSec N3 Γ A → DSec N3 (Rτ₃ Γ) (RτD₃ Γ A)
  RτS = RτS₃
