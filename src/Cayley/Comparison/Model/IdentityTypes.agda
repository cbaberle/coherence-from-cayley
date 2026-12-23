{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- Identity types in the simplicial model: Id A s t is the based path type at
-- s, substituted along the term t.
--
--   sm k Γ A t     ⟨t⟩ : Γ → Γ ▷ A for a term t of A: on skeleta
--                  s ↦ (s , dsk t s), on labels x ↦ (x , t's label).
--                  This is Model.SectionMaps's pm at the identity (A[id] is
--                  not A at a variable level); its label naturality by
--                  cases on the level, each label a coercion of t's
--                  (CoeOf), the loop on the lower skeleton by outer K;
--   IdT k Γ A s t  Id A s t := IdV A s [⟨t⟩] (Model.BasedPaths.P reindexed).
------------------------------------------------------------------------

module Cayley.Comparison.Model.IdentityTypes where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; reflᵉ ; _≡ᶠ_ ; reflᶠ ; symᶠ ; apᶠ ; Thᵉ ; _⊙ᵉ_ ; ix ; ix-tab)
open import Cayley.Comparison.Model.OuterTransport using (trᵉ ; trF ; _∙ᶠ_)
open import Cayley.Comparison.Model.OuterSigma using (_,ᵉ_ ; fstᵉ ; sndᵉ ; trF⊤ ; pairD ; trF-fst)
open import Cayley.Comparison.Model.Contexts
open import Cayley.Comparison.Model.Terms using (ext ; CLΣ ; pairCS ; decΣ ; labΣ ; DSec ; dsk ; dres-dsk ; fstP)
open import Cayley.Comparison.Model.Reindexing using (CoeOf ; c-co ; c-eq ; c-same ; c-trG ; CMap ; cmS ; rx)
open import Cayley.Comparison.Model.SectionMaps using (trF-nd)
open import Cayley.Comparison.Model.BasedPaths using (FA ; xs ; P)

-- trF along a loop of points (outer K).
trF-K : {I : SSet} {S : I → Set} (F : (i : I) → S i → Set) {i : I} {s : S i} (p : trᵉ S reflᵉ s ≡ᶠ s) (x : F i s)
      → trF {S = S} F reflᵉ p x ≡ᶠ x
trF-K F reflᶠ x = reflᶠ

------------------------------------------------------------------------
-- The successor level of ⟨t⟩, before the knot.

module SM (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw (suc k) d) (A : DTw (suc k) Γ) (t : DSec (suc k) Γ A) where

  smS : {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) → CS (suc k) Γ σ → Σ (CS (suc k) Γ σ) (DSk (suc k) Γ A σ)
  smS σ s = s , dsk (suc k) Γ A t σ s

  smRes : {m l : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (τ : Thᵉ (suc l) (suc m)) (s : CS (suc k) Γ σ)
        → smS (σ ⊙ᵉ τ) (LvlR.res' (sndᵉ Γ) σ τ s)
          ≡ᶠ (LvlR.res' (sndᵉ Γ) σ τ s , dres (suc k) Γ A σ τ s (dsk (suc k) Γ A t σ s))
  smRes σ τ s = apᶠ (λ z → (LvlR.res' (sndᵉ Γ) σ τ s , z)) (symᶠ (dres-dsk (suc k) Γ A t σ τ s))

  -- The top labels of dsk t are coercions of t's labels.
  smQc : {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (s : CS (suc k) Γ σ) (τ : Thᵉ (suc k) (suc m))
       → CoeOf (ix {suc k} {suc m} {FA k Γ A σ s (dsk k (fstᵉ Γ) (fstᵉ A) (fstᵉ t) σ (LvlR.dec (sndᵉ Γ) σ s))}
                   (snd (dsk (suc k) Γ A t σ s)) τ)
               (sndᵉ t (σ ⊙ᵉ τ) (res k (fstᵉ Γ) σ τ (LvlR.dec (sndᵉ Γ) σ s)) (LvlR.lab (sndᵉ Γ) σ s τ))
  smQc {m} σ s τ =
    c-eq (ix-tab {suc k} {suc m} {FA k Γ A σ s (dsk k (fstᵉ Γ) (fstᵉ A) (fstᵉ t) σ (LvlR.dec (sndᵉ Γ) σ s))} (xs k Γ A t σ s) τ)
         (c-co (apᶠ (sndᵉ A (σ ⊙ᵉ τ) (res k (fstᵉ Γ) σ τ (LvlR.dec (sndᵉ Γ) σ s)) (LvlR.lab (sndᵉ Γ) σ s τ))
                    (symᶠ (dres-dsk k (fstᵉ Γ) (fstᵉ A) (fstᵉ t) σ τ (LvlR.dec (sndᵉ Γ) σ s))))
               (sndᵉ t (σ ⊙ᵉ τ) (res k (fstᵉ Γ) σ τ (LvlR.dec (sndᵉ Γ) σ s)) (LvlR.lab (sndᵉ Γ) σ s τ)))

------------------------------------------------------------------------
-- ⟨t⟩.

mutual
  sm : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw k d) (A : DTw k Γ) → DSec k Γ A → CMap k Γ (ext k Γ A)
  sm-S : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw k d) (A : DTw k Γ) (t : DSec k Γ A) {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (s : CS k Γ σ)
       → cmS k (sm k Γ A t) σ s ≡ᶠ pairCS k Γ A σ s (dsk k Γ A t σ s)
  smL : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw (suc k) d) (A : DTw (suc k) Γ) (t : DSec (suc k) Γ A) (σ : Thᵉ (suc k) (suc d))
        (s : CS k (fstᵉ Γ) σ) → LvlR.CL (sndᵉ Γ) σ s → CLΣ k Γ A σ (cmS k (sm k (fstᵉ Γ) (fstᵉ A) (fstᵉ t)) σ s)
  smLL : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw (suc k) d) (A : DTw (suc k) Γ) (t : DSec (suc k) Γ A) {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d))
         (s : CS (suc k) Γ σ) (τ : Thᵉ (suc k) (suc m))
         (p : cmS k (sm k (fstᵉ Γ) (fstᵉ A) (fstᵉ t)) (σ ⊙ᵉ τ) (res k (fstᵉ Γ) σ τ (LvlR.dec (sndᵉ Γ) σ s))
              ≡ᶠ res k (ext k (fstᵉ Γ) (fstᵉ A)) σ τ (decΣ k Γ A σ (SM.smS k Γ A t σ s)))
       → trF {S = λ i → CS k (ext k (fstᵉ Γ) (fstᵉ A)) i} (λ i c → CLΣ k Γ A i c) reflᵉ p
             (smL k Γ A t (σ ⊙ᵉ τ) (res k (fstᵉ Γ) σ τ (LvlR.dec (sndᵉ Γ) σ s)) (LvlR.lab (sndᵉ Γ) σ s τ))
         ≡ᶠ labΣ k Γ A σ (SM.smS k Γ A t σ s) τ

  sm zero    Γ A t = record {}
  sm (suc k) Γ A t = sm k (fstᵉ Γ) (fstᵉ A) (fstᵉ t) ,ᵉ record
    { mS     = SM.smS k Γ A t
    ; mS-res = SM.smRes k Γ A t
    ; mS-dec = λ σ s → symᶠ (sm-S k (fstᵉ Γ) (fstᵉ A) (fstᵉ t) σ (LvlR.dec (sndᵉ Γ) σ s))
    ; mL     = smL k Γ A t
    ; mL-lab = smLL k Γ A t }

  sm-S zero    Γ A t σ s = reflᶠ
  sm-S (suc k) Γ A t σ s = reflᶠ

  smL zero    Γ A t σ s x = x , sndᵉ t σ s x
  smL (suc k) Γ A t σ s x = x , sndᵉ t σ s x

  smLL zero {d} Γ A t σ s τ p =
    pairD {S = λ i → ⊤} {A = λ i c → LvlR.CL (sndᵉ Γ) i tt} {B = λ i c x → sndᵉ A i tt x tt} reflᵉ p pa
          (c-same (c-trG {S = λ i → ⊤} {T = λ i c → LvlR.CL (sndᵉ Γ) i tt} {U = λ _ _ → ⊤} (λ i c x _ → sndᵉ A i tt x tt) reflᵉ p
                         pa (trF⊤ {S = λ i → ⊤} reflᵉ p) (sndᵉ t (σ ⊙ᵉ τ) tt (LvlR.lab (sndᵉ Γ) σ s τ)))
                  (SM.smQc zero Γ A t σ s τ))
    where pa = trF-nd {S = λ i → ⊤} (λ i → LvlR.CL (sndᵉ Γ) i tt) reflᵉ p (LvlR.lab (sndᵉ Γ) σ s τ)
  smLL (suc k) {d} Γ A t σ s τ p =
    pairD {S = λ i → Σ (CS (suc k) Γ₀ i) (DSk (suc k) Γ₀ A₀ i)} {A = λ i c → LvlR.CL (sndᵉ Γ) i (fst c)}
          {B = λ i c x → sndᵉ A i (fst c) x (snd c)} reflᵉ p pa
          (c-same (c-trG {S = λ i → Σ (CS (suc k) Γ₀ i) (DSk (suc k) Γ₀ A₀ i)} {T = λ i c → LvlR.CL (sndᵉ Γ) i (fst c)} {U = λ _ _ → ⊤}
                         (λ i c x _ → sndᵉ A i (fst c) x (snd c)) reflᵉ p pa
                         (trF⊤ {S = λ i → Σ (CS (suc k) Γ₀ i) (DSk (suc k) Γ₀ A₀ i)} reflᵉ p)
                         (sndᵉ t (σ ⊙ᵉ τ) (res (suc k) Γ₀ σ τ (LvlR.dec (sndᵉ Γ) σ s)) (LvlR.lab (sndᵉ Γ) σ s τ)))
                  (SM.smQc (suc k) Γ A t σ s τ))
    where
      Γ₀ = fstᵉ Γ
      A₀ = fstᵉ A
      p₁ = fstP {S₁ = λ i → CS (suc k) Γ₀ i} {S₂ = λ i c → DSk (suc k) Γ₀ A₀ i c} reflᵉ p
      pa = trF-fst {S₁ = λ i → CS (suc k) Γ₀ i} {S₂ = λ i c → DSk (suc k) Γ₀ A₀ i c} (λ i c → LvlR.CL (sndᵉ Γ) i c) reflᵉ p p₁
                   (LvlR.lab (sndᵉ Γ) σ s τ)
           ∙ᶠ trF-K {S = λ i → CS (suc k) Γ₀ i} (λ i c → LvlR.CL (sndᵉ Γ) i c) p₁ (LvlR.lab (sndᵉ Γ) σ s τ)

------------------------------------------------------------------------
-- Id A s t := IdV A s [⟨t⟩].

IdT : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw k d) (A : DTw k Γ) → DSec k Γ A → DSec k Γ A → DTw k Γ
IdT k Γ A s t = rx k (sm k Γ A t) (P k Γ A s)

------------------------------------------------------------------------
-- d = 1: Id's edge label against NatI's.

ₑ0 ₑ1 ₑ2 : ℕᵉ
ₑ0 = zero
ₑ1 = suc ₑ0
ₑ2 = suc ₑ1

module D1 (Γ : CTw ₑ2 ₑ1) (A : DTw ₑ2 Γ) (s t : DSec ₑ2 Γ A) where
