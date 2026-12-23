{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- A relation, level by level, between boundaries over faces of two different
-- simplices, and the identity types along it.
--
-- It is needed because a restricted boundary lives over a face of the
-- smaller simplex and the original over a face of the larger one.
--
-- Conversions.Step09's DCo relates two dependent skeleta at one face σ of
-- one Δ^d.  Restriction along a face τ : Δ^{d'} → Δ^d compares a skeleton at
-- τ ⊙ σ over a context at arity d with one at σ over a context at arity d'
-- (the restricted context), so the relation is generalised:
--
--   DCoX k u v     u (at σ₁ in Δ^{d₁}) and v (at σ₂ in Δ^{d₂}, the same
--                  dimension m) are related levelwise: lower parts by
--                  DCoX, top labels by CoeOf.  DCo is its diagonal
--                  (dco→X);
--   dcoX-inv, dcoX-∘, dcoX-same
--                  as Conversions.Step09's, with the same proofs;
--   PF1s-relX, PF2b-relX, PF2s-relX
--                  Conversions.Step10's PF1s-rel, PF2b-rel, PF2s-rel with
--                  the two sides at different arities and faces: the proofs
--                  (po2-coe, po3-gen, pack2, pack3) never look at σ.
------------------------------------------------------------------------

module Cayley.Comparison.Model.FaceRestriction.Step05 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; _≡ᶠ_ ; reflᶠ ; Thᵉ ; done ; keep ; skip ; _⊙ᵉ_ ; ΠTh ; ix)
open import Cayley.Comparison.Model.OuterSigma using (⊤ᵉ₁ ; ttᵉ ; Σᵉ ; _,ᵉ_ ; fstᵉ ; sndᵉ)
open import Cayley.Comparison.Model.Contexts
open import Cayley.Comparison.Model.Terms using (ext ; pairCS ; DSec ; dsk)
open import Cayley.Comparison.Model.Reindexing using (CoeOf ; c-co ; c-∘ ; c-inv ; dlab-c)
open import Cayley.Comparison.Model.BasedPaths using (FA)
open import Cayley.Comparison.Model.IdentityLayers using (po2-coe ; P1s ; P2s ; PF1s ; PF2s ; PF2b)
open import Cayley.Comparison.Model.Conversions.Step08 using (c-tup ; pair≡)
open import Cayley.Comparison.Model.Conversions.Step09 using (DCo)
open import Cayley.Comparison.Model.Conversions.Step10 using (pack2 ; pack3 ; po3-gen ; two ; three ; three₂)

------------------------------------------------------------------------
-- Levelwise coercions across arities.

DCoX : (k : ℕᵉ) {d₁ d₂ : ℕᵉ} {Γ : CTw k d₁} {Δ : CTw k d₂} {A : DTw k Γ} {B : DTw k Δ} {m : ℕᵉ}
       {σ₁ : Thᵉ (suc m) (suc d₁)} {σ₂ : Thᵉ (suc m) (suc d₂)} {s : CS k Γ σ₁} {s' : CS k Δ σ₂}
     → DSk k Γ A σ₁ s → DSk k Δ B σ₂ s' → SSet₁
DCoX zero    u v = ⊤ᵉ₁
DCoX (suc k) {Γ = Γ} {Δ} {A} {B} {m} {σ₁} {σ₂} {s} {s'} u v =
  Σᵉ (DCoX k {Γ = fstᵉ Γ} {fstᵉ Δ} {fstᵉ A} {fstᵉ B} {m} {σ₁} {σ₂} {LvlR.dec (sndᵉ Γ) σ₁ s} {LvlR.dec (sndᵉ Δ) σ₂ s'}
           (fst u) (fst v))
     (λ _ → (τ : Thᵉ (suc k) (suc m)) → CoeOf (ix {suc k} {suc m} {FA k Γ A σ₁ s (fst u)} (snd u) τ)
                                              (ix {suc k} {suc m} {FA k Δ B σ₂ s' (fst v)} (snd v) τ))

dco→X : (k : ℕᵉ) {d : ℕᵉ} {Γ Δ : CTw k d} {A : DTw k Γ} {B : DTw k Δ} {m : ℕᵉ} {σ : Thᵉ (suc m) (suc d)}
        {s : CS k Γ σ} {s' : CS k Δ σ} {u : DSk k Γ A σ s} {v : DSk k Δ B σ s'}
      → DCo k {Γ = Γ} {Δ} {A} {B} {m} {σ} {s} {s'} u v → DCoX k {Γ = Γ} {Δ} {A} {B} {m} {σ} {σ} {s} {s'} u v
dco→X zero    h = ttᵉ
dco→X (suc k) h = dco→X k (fstᵉ h) ,ᵉ sndᵉ h

dcoX-inv : (k : ℕᵉ) {d₁ d₂ : ℕᵉ} {Γ : CTw k d₁} {Δ : CTw k d₂} {A : DTw k Γ} {B : DTw k Δ} {m : ℕᵉ}
           {σ₁ : Thᵉ (suc m) (suc d₁)} {σ₂ : Thᵉ (suc m) (suc d₂)} {s : CS k Γ σ₁} {s' : CS k Δ σ₂}
           {u : DSk k Γ A σ₁ s} {v : DSk k Δ B σ₂ s'}
         → DCoX k {Γ = Γ} {Δ} {A} {B} {m} {σ₁} {σ₂} {s} {s'} u v → DCoX k {Γ = Δ} {Γ} {B} {A} {m} {σ₂} {σ₁} {s'} {s} v u
dcoX-inv zero    h = ttᵉ
dcoX-inv (suc k) h = dcoX-inv k (fstᵉ h) ,ᵉ (λ τ → c-inv (sndᵉ h τ))

dcoX-∘ : (k : ℕᵉ) {d₁ d₂ d₃ : ℕᵉ} {Γ : CTw k d₁} {Δ : CTw k d₂} {Θ : CTw k d₃} {A : DTw k Γ} {B : DTw k Δ} {C : DTw k Θ}
         {m : ℕᵉ} {σ₁ : Thᵉ (suc m) (suc d₁)} {σ₂ : Thᵉ (suc m) (suc d₂)} {σ₃ : Thᵉ (suc m) (suc d₃)}
         {s : CS k Γ σ₁} {s' : CS k Δ σ₂} {s'' : CS k Θ σ₃} {u : DSk k Γ A σ₁ s} {v : DSk k Δ B σ₂ s'} {w : DSk k Θ C σ₃ s''}
       → DCoX k {Γ = Γ} {Δ} {A} {B} {m} {σ₁} {σ₂} {s} {s'} u v → DCoX k {Γ = Δ} {Θ} {B} {C} {m} {σ₂} {σ₃} {s'} {s''} v w
       → DCoX k {Γ = Γ} {Θ} {A} {C} {m} {σ₁} {σ₃} {s} {s''} u w
dcoX-∘ zero    h h' = ttᵉ
dcoX-∘ (suc k) h h' = dcoX-∘ k (fstᵉ h) (fstᵉ h') ,ᵉ (λ τ → c-∘ (sndᵉ h τ) (sndᵉ h' τ))

-- Related to the same skeleton, two skeleta of one type are equal.
dcoX-same : (k : ℕᵉ) {d₁ d₂ : ℕᵉ} {Γ : CTw k d₁} {Δ : CTw k d₂} {A : DTw k Γ} {B : DTw k Δ} {m : ℕᵉ}
            {σ₁ : Thᵉ (suc m) (suc d₁)} {σ₂ : Thᵉ (suc m) (suc d₂)} {s : CS k Γ σ₁} {s' : CS k Δ σ₂}
            (u v : DSk k Γ A σ₁ s) (w : DSk k Δ B σ₂ s')
          → DCoX k {Γ = Γ} {Δ} {A} {B} {m} {σ₁} {σ₂} {s} {s'} u w → DCoX k {Γ = Γ} {Δ} {A} {B} {m} {σ₁} {σ₂} {s} {s'} v w
          → u ≡ᶠ v
dcoX-same zero    u       v       w       hu         hv         = reflᶠ
dcoX-same (suc k) {Γ = Γ} {Δ} {A} {B} {m} {σ₁} {σ₂} {s} {s'} (u , U) (v , V) (w , W) (hu ,ᵉ HU) (hv ,ᵉ HV) =
  pair≡ {V = λ z → ΠTh (suc k) (suc m) (FA k Γ A σ₁ s z)} (dcoX-same k u v w hu hv)
        (c-tup (suc k) (suc m) {FA k Γ A σ₁ s u} {FA k Γ A σ₁ s v} U V (λ τ → c-∘ (HV τ) (c-inv (HU τ))))

------------------------------------------------------------------------
-- The edge layer across arities.

PF1s-relX : {d₁ d₂ : ℕᵉ} {Γ₁ : CTw (suc (suc zero)) d₁} {Γ₂ : CTw (suc (suc zero)) d₂}
            {A₁ : DTw (suc (suc zero)) Γ₁} {A₂ : DTw (suc (suc zero)) Γ₂}
            {a₁ : DSec (suc (suc zero)) Γ₁ A₁} {a₂ : DSec (suc (suc zero)) Γ₂ A₂}
            {σ₁ : Thᵉ (suc (suc zero)) (suc d₁)} {σ₂ : Thᵉ (suc (suc zero)) (suc d₂)}
            {s₁ : CS (suc zero) (fstᵉ Γ₁) σ₁} {s₂ : CS (suc zero) (fstᵉ Γ₂) σ₂}
            {q₁ : DSk (suc zero) (fstᵉ Γ₁) (fstᵉ A₁) σ₁ s₁} {q₂ : DSk (suc zero) (fstᵉ Γ₂) (fstᵉ A₂) σ₂ s₂}
            {γ₁ : LvlR.CL (sndᵉ Γ₁) σ₁ s₁} {γ₂ : LvlR.CL (sndᵉ Γ₂) σ₂ s₂} {y₁ : sndᵉ A₁ σ₁ s₁ γ₁ q₁} {y₂ : sndᵉ A₂ σ₂ s₂ γ₂ q₂}
            {r₁ : DSk (suc zero) (ext (suc zero) (fstᵉ Γ₁) (fstᵉ A₁)) (P1s (fstᵉ Γ₁) (fstᵉ A₁) (fstᵉ a₁)) σ₁
                      (pairCS (suc zero) (fstᵉ Γ₁) (fstᵉ A₁) σ₁ s₁ q₁)}
            {r₂ : DSk (suc zero) (ext (suc zero) (fstᵉ Γ₂) (fstᵉ A₂)) (P1s (fstᵉ Γ₂) (fstᵉ A₂) (fstᵉ a₂)) σ₂
                      (pairCS (suc zero) (fstᵉ Γ₂) (fstᵉ A₂) σ₂ s₂ q₂)}
          → ((u : DSk (suc zero) (fstᵉ Γ₁) (fstᵉ A₁) σ₁ s₁) (v : DSk (suc zero) (fstᵉ Γ₂) (fstᵉ A₂) σ₂ s₂)
             → DCoX (suc zero) {Γ = fstᵉ Γ₂} {fstᵉ Γ₁} {fstᵉ A₂} {fstᵉ A₁} {suc zero} {σ₂} {σ₁} {s₂} {s₁} v u
             → sndᵉ A₁ σ₁ s₁ γ₁ u ≡ᶠ sndᵉ A₂ σ₂ s₂ γ₂ v)
          → DCoX (suc zero) {Γ = fstᵉ Γ₂} {fstᵉ Γ₁} {fstᵉ A₂} {fstᵉ A₁} {suc zero} {σ₂} {σ₁} {s₂} {s₁} q₂ q₁
          → DCoX (suc zero) {Γ = ext (suc zero) (fstᵉ Γ₂) (fstᵉ A₂)} {ext (suc zero) (fstᵉ Γ₁) (fstᵉ A₁)}
                 {P1s (fstᵉ Γ₂) (fstᵉ A₂) (fstᵉ a₂)} {P1s (fstᵉ Γ₁) (fstᵉ A₁) (fstᵉ a₁)} {suc zero} {σ₂} {σ₁}
                 {pairCS (suc zero) (fstᵉ Γ₂) (fstᵉ A₂) σ₂ s₂ q₂} {pairCS (suc zero) (fstᵉ Γ₁) (fstᵉ A₁) σ₁ s₁ q₁} r₂ r₁
          → DCoX (suc zero) {Γ = fstᵉ Γ₂} {fstᵉ Γ₁} {fstᵉ A₂} {fstᵉ A₁} {suc zero} {σ₂} {σ₁} {s₂} {s₁}
                 (dsk (suc zero) (fstᵉ Γ₂) (fstᵉ A₂) (fstᵉ a₂) σ₂ s₂) (dsk (suc zero) (fstᵉ Γ₁) (fstᵉ A₁) (fstᵉ a₁) σ₁ s₁)
          → CoeOf (sndᵉ a₂ σ₂ s₂ γ₂) (sndᵉ a₁ σ₁ s₁ γ₁) → CoeOf y₂ y₁
          → PF1s Γ₁ A₁ a₁ σ₁ s₁ q₁ γ₁ y₁ r₁ ≡ᶠ PF1s Γ₂ A₂ a₂ σ₂ s₂ q₂ γ₂ y₂ r₂
PF1s-relX hA hq hr hav ha hy =
  po2-coe (sndᵉ hav v₀) (sndᵉ hav v₁) (sndᵉ hq v₀) (sndᵉ hq v₁)
          (pack2 (CoeOf.cp (sndᵉ hq v₀)) (CoeOf.cp (sndᵉ hq v₁))
                 (λ x₀ x₁ x₀' x₁' c₀ c₁ → hA (tt , (x₀ , (x₁ , tt))) (tt , (x₀' , (x₁' , tt))) (ttᵉ ,ᵉ two c₀ c₁)))
          (sndᵉ hr v₀) (sndᵉ hr v₁) ha hy
  where
    v₀ v₁ : Thᵉ (suc zero) (suc (suc zero))
    v₀ = keep (skip done)
    v₁ = skip (keep done)

------------------------------------------------------------------------
-- The triangle layer across arities: PF2b relationally, then PF2s.

Lay2 : SSet₁
Lay2 = {d : ℕᵉ} (Γ : CTw (suc (suc (suc zero))) d) (A : DTw (suc (suc (suc zero))) Γ) (a : DSec (suc (suc (suc zero))) Γ A)
       (σ : Thᵉ (suc (suc (suc zero))) (suc d)) (s : CS (suc (suc zero)) (fstᵉ Γ) σ)
       (q : DSk (suc (suc zero)) (fstᵉ Γ) (fstᵉ A) σ s) (γ : LvlR.CL (sndᵉ Γ) σ s) (y : sndᵉ A σ s γ q)
     → DSk (suc (suc zero)) (ext (suc (suc zero)) (fstᵉ Γ) (fstᵉ A)) (P2s (fstᵉ Γ) (fstᵉ A) (fstᵉ a)) σ
           (pairCS (suc (suc zero)) (fstᵉ Γ) (fstᵉ A) σ s q) → Set

Rel2X : Lay2 → SSet₁
Rel2X F =
  {d₁ d₂ : ℕᵉ} {Γ₁ : CTw (suc (suc (suc zero))) d₁} {Γ₂ : CTw (suc (suc (suc zero))) d₂}
  {A₁ : DTw (suc (suc (suc zero))) Γ₁} {A₂ : DTw (suc (suc (suc zero))) Γ₂}
  {a₁ : DSec (suc (suc (suc zero))) Γ₁ A₁} {a₂ : DSec (suc (suc (suc zero))) Γ₂ A₂}
  {σ₁ : Thᵉ (suc (suc (suc zero))) (suc d₁)} {σ₂ : Thᵉ (suc (suc (suc zero))) (suc d₂)}
  {s₁ : CS (suc (suc zero)) (fstᵉ Γ₁) σ₁} {s₂ : CS (suc (suc zero)) (fstᵉ Γ₂) σ₂}
  {q₁ : DSk (suc (suc zero)) (fstᵉ Γ₁) (fstᵉ A₁) σ₁ s₁} {q₂ : DSk (suc (suc zero)) (fstᵉ Γ₂) (fstᵉ A₂) σ₂ s₂}
  {γ₁ : LvlR.CL (sndᵉ Γ₁) σ₁ s₁} {γ₂ : LvlR.CL (sndᵉ Γ₂) σ₂ s₂} {y₁ : sndᵉ A₁ σ₁ s₁ γ₁ q₁} {y₂ : sndᵉ A₂ σ₂ s₂ γ₂ q₂}
  {r₁ : DSk (suc (suc zero)) (ext (suc (suc zero)) (fstᵉ Γ₁) (fstᵉ A₁)) (P2s (fstᵉ Γ₁) (fstᵉ A₁) (fstᵉ a₁)) σ₁
            (pairCS (suc (suc zero)) (fstᵉ Γ₁) (fstᵉ A₁) σ₁ s₁ q₁)}
  {r₂ : DSk (suc (suc zero)) (ext (suc (suc zero)) (fstᵉ Γ₂) (fstᵉ A₂)) (P2s (fstᵉ Γ₂) (fstᵉ A₂) (fstᵉ a₂)) σ₂
            (pairCS (suc (suc zero)) (fstᵉ Γ₂) (fstᵉ A₂) σ₂ s₂ q₂)}
  → ((u : DSk (suc (suc zero)) (fstᵉ Γ₁) (fstᵉ A₁) σ₁ s₁) (v : DSk (suc (suc zero)) (fstᵉ Γ₂) (fstᵉ A₂) σ₂ s₂)
     → DCoX (suc (suc zero)) {Γ = fstᵉ Γ₂} {fstᵉ Γ₁} {fstᵉ A₂} {fstᵉ A₁} {suc (suc zero)} {σ₂} {σ₁} {s₂} {s₁} v u
     → sndᵉ A₁ σ₁ s₁ γ₁ u ≡ᶠ sndᵉ A₂ σ₂ s₂ γ₂ v)
  → ((υ : Thᵉ (suc (suc zero)) (suc (suc (suc zero))))
     (u : DSk (suc zero) (fstᵉ (fstᵉ Γ₁)) (fstᵉ (fstᵉ A₁)) (σ₁ ⊙ᵉ υ)
              (res (suc zero) (fstᵉ (fstᵉ Γ₁)) σ₁ υ (LvlR.dec (sndᵉ (fstᵉ Γ₁)) σ₁ s₁)))
     (v : DSk (suc zero) (fstᵉ (fstᵉ Γ₂)) (fstᵉ (fstᵉ A₂)) (σ₂ ⊙ᵉ υ)
              (res (suc zero) (fstᵉ (fstᵉ Γ₂)) σ₂ υ (LvlR.dec (sndᵉ (fstᵉ Γ₂)) σ₂ s₂)))
     → DCoX (suc zero) {Γ = fstᵉ (fstᵉ Γ₂)} {fstᵉ (fstᵉ Γ₁)} {fstᵉ (fstᵉ A₂)} {fstᵉ (fstᵉ A₁)} {suc zero} {σ₂ ⊙ᵉ υ} {σ₁ ⊙ᵉ υ}
            {res (suc zero) (fstᵉ (fstᵉ Γ₂)) σ₂ υ (LvlR.dec (sndᵉ (fstᵉ Γ₂)) σ₂ s₂)}
            {res (suc zero) (fstᵉ (fstᵉ Γ₁)) σ₁ υ (LvlR.dec (sndᵉ (fstᵉ Γ₁)) σ₁ s₁)} v u
     → sndᵉ (fstᵉ A₁) (σ₁ ⊙ᵉ υ) (res (suc zero) (fstᵉ (fstᵉ Γ₁)) σ₁ υ (LvlR.dec (sndᵉ (fstᵉ Γ₁)) σ₁ s₁))
            (LvlR.lab (sndᵉ (fstᵉ Γ₁)) σ₁ s₁ υ) u
       ≡ᶠ sndᵉ (fstᵉ A₂) (σ₂ ⊙ᵉ υ) (res (suc zero) (fstᵉ (fstᵉ Γ₂)) σ₂ υ (LvlR.dec (sndᵉ (fstᵉ Γ₂)) σ₂ s₂))
              (LvlR.lab (sndᵉ (fstᵉ Γ₂)) σ₂ s₂ υ) v)
  → DCoX (suc (suc zero)) {Γ = fstᵉ Γ₂} {fstᵉ Γ₁} {fstᵉ A₂} {fstᵉ A₁} {suc (suc zero)} {σ₂} {σ₁} {s₂} {s₁} q₂ q₁
  → DCoX (suc (suc zero)) {Γ = ext (suc (suc zero)) (fstᵉ Γ₂) (fstᵉ A₂)} {ext (suc (suc zero)) (fstᵉ Γ₁) (fstᵉ A₁)}
         {P2s (fstᵉ Γ₂) (fstᵉ A₂) (fstᵉ a₂)} {P2s (fstᵉ Γ₁) (fstᵉ A₁) (fstᵉ a₁)} {suc (suc zero)} {σ₂} {σ₁}
         {pairCS (suc (suc zero)) (fstᵉ Γ₂) (fstᵉ A₂) σ₂ s₂ q₂} {pairCS (suc (suc zero)) (fstᵉ Γ₁) (fstᵉ A₁) σ₁ s₁ q₁} r₂ r₁
  → DCoX (suc (suc zero)) {Γ = fstᵉ Γ₂} {fstᵉ Γ₁} {fstᵉ A₂} {fstᵉ A₁} {suc (suc zero)} {σ₂} {σ₁} {s₂} {s₁}
         (dsk (suc (suc zero)) (fstᵉ Γ₂) (fstᵉ A₂) (fstᵉ a₂) σ₂ s₂) (dsk (suc (suc zero)) (fstᵉ Γ₁) (fstᵉ A₁) (fstᵉ a₁) σ₁ s₁)
  → CoeOf (sndᵉ a₂ σ₂ s₂ γ₂) (sndᵉ a₁ σ₁ s₁ γ₁) → CoeOf y₂ y₁
  → F Γ₁ A₁ a₁ σ₁ s₁ q₁ γ₁ y₁ r₁ ≡ᶠ F Γ₂ A₂ a₂ σ₂ s₂ q₂ γ₂ y₂ r₂

PF2b-relX : Rel2X PF2b
PF2b-relX {Γ₁ = Γ₁} {Γ₂} {A₁} {A₂} {σ₁ = σ₁} {σ₂} {s₁} {s₂} hT hE hq hr hav ha hy =
  po3-gen (sndᵉ (fstᵉ hav) v₀) (sndᵉ (fstᵉ hav) v₁) (sndᵉ (fstᵉ hav) v₂)
          (sndᵉ (fstᵉ hq) v₀) (sndᵉ (fstᵉ hq) v₁) (sndᵉ (fstᵉ hq) v₂)
          (pack3 (CoeOf.cp (sndᵉ (fstᵉ hq) v₀)) (CoeOf.cp (sndᵉ (fstᵉ hq) v₁)) (CoeOf.cp (sndᵉ (fstᵉ hq) v₂))
                 (λ x₀ x₁ x₀' x₁' c₀ c₁ →
                    hE e01 (tt , (dl₁ e01 w₀ x₀ , (dl₁ e01 w₁ x₁ , tt))) (tt , (dl₂ e01 w₀ x₀' , (dl₂ e01 w₁ x₁' , tt)))
                       (ttᵉ ,ᵉ two (c-∘ (dc₂ e01 w₀ x₀') (c-∘ c₀ (c-inv (dc₁ e01 w₀ x₀))))
                                   (c-∘ (dc₂ e01 w₁ x₁') (c-∘ c₁ (c-inv (dc₁ e01 w₁ x₁))))))
                 (λ x₁ x₂ x₁' x₂' c₁ c₂ →
                    hE e12 (tt , (dl₁ e12 w₀ x₁ , (dl₁ e12 w₁ x₂ , tt))) (tt , (dl₂ e12 w₀ x₁' , (dl₂ e12 w₁ x₂' , tt)))
                       (ttᵉ ,ᵉ two (c-∘ (dc₂ e12 w₀ x₁') (c-∘ c₁ (c-inv (dc₁ e12 w₀ x₁))))
                                   (c-∘ (dc₂ e12 w₁ x₂') (c-∘ c₂ (c-inv (dc₁ e12 w₁ x₂))))))
                 (λ x₀ x₂ x₀' x₂' c₀ c₂ →
                    hE e02 (tt , (dl₁ e02 w₀ x₀ , (dl₁ e02 w₁ x₂ , tt))) (tt , (dl₂ e02 w₀ x₀' , (dl₂ e02 w₁ x₂' , tt)))
                       (ttᵉ ,ᵉ two (c-∘ (dc₂ e02 w₀ x₀') (c-∘ c₀ (c-inv (dc₁ e02 w₀ x₀))))
                                   (c-∘ (dc₂ e02 w₁ x₂') (c-∘ c₂ (c-inv (dc₁ e02 w₁ x₂))))))
                 (λ x₀ x₁ x₂ x₀₁ x₁₂ x₀₂ x₀' x₁' x₂' x₀₁' x₁₂' x₀₂' c₀ c₁ c₂ c₀₁ c₁₂ c₀₂ →
                    hT ((tt , (x₀ , (x₁ , (x₂ , tt)))) , ((x₀₁ , (x₀₂ , tt)) , ((x₁₂ , tt) , (tt , tt))))
                       ((tt , (x₀' , (x₁' , (x₂' , tt)))) , ((x₀₁' , (x₀₂' , tt)) , ((x₁₂' , tt) , (tt , tt))))
                       ((ttᵉ ,ᵉ three c₀ c₁ c₂) ,ᵉ three₂ c₀₁ c₀₂ c₁₂)))
          (sndᵉ hav e01) (sndᵉ hav e12) (sndᵉ hav e02)
          (sndᵉ hq e01) (sndᵉ hq e12) (sndᵉ hq e02)
          (sndᵉ (fstᵉ hr) v₀) (sndᵉ (fstᵉ hr) v₁) (sndᵉ (fstᵉ hr) v₂)
          (c-∘ (c-co _ _) (c-∘ (sndᵉ hr e01) (c-inv (c-co _ _))))
          (c-∘ (c-co _ _) (c-∘ (sndᵉ hr e12) (c-inv (c-co _ _))))
          (c-∘ (c-co _ _) (c-∘ (sndᵉ hr e02) (c-inv (c-co _ _))))
          ha hy
  where
    v₀ v₁ v₂ : Thᵉ (suc zero) (suc (suc (suc zero)))
    v₀ = keep (skip (skip done))
    v₁ = skip (keep (skip done))
    v₂ = skip (skip (keep done))
    e01 e12 e02 : Thᵉ (suc (suc zero)) (suc (suc (suc zero)))
    e01 = keep (keep (skip done))
    e12 = skip (keep (keep done))
    e02 = keep (skip (keep done))
    w₀ w₁ : Thᵉ (suc zero) (suc (suc zero))
    w₀ = keep (skip done)
    w₁ = skip (keep done)
    G₁ = fstᵉ (fstᵉ Γ₁)
    G₂ = fstᵉ (fstᵉ Γ₂)
    V₁ = fstᵉ (fstᵉ A₁)
    V₂ = fstᵉ (fstᵉ A₂)
    t₁ = LvlR.dec (sndᵉ (fstᵉ Γ₁)) σ₁ s₁
    t₂ = LvlR.dec (sndᵉ (fstᵉ Γ₂)) σ₂ s₂
    dl₁ = λ υ w → dlab zero G₁ (fstᵉ V₁) (sndᵉ V₁) σ₁ υ w t₁ tt
    dl₂ = λ υ w → dlab zero G₂ (fstᵉ V₂) (sndᵉ V₂) σ₂ υ w t₂ tt
    dc₁ = λ υ w → dlab-c zero G₁ (fstᵉ V₁) (sndᵉ V₁) σ₁ υ w t₁ tt
    dc₂ = λ υ w → dlab-c zero G₂ (fstᵉ V₂) (sndᵉ V₂) σ₂ υ w t₂ tt

opaque
  unfolding PF2s
  PF2s-relX : Rel2X PF2s
  PF2s-relX = PF2b-relX
