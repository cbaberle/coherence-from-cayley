{-# OPTIONS --two-level --without-K --termination-depth=3 --lossy-unification #-}

------------------------------------------------------------------------
-- Reflexivity in the simplicial model: the term refl, and the substitution
-- that a J motive is restricted along.
--
--   reflT k Γ A a  refl : Id A a a, a term over Γ.  Its label at a face
--                  over (s , x) is refl at a's label, coerced along RE;
--   RE             Id A a a's label at reflT's own boundary is
--                  a's label ≡ a's label: by cases, zero reflᶠ; one
--                  (the PathOver2 layer) from φrefl one level down; two
--                  (the PO3 layer) from φrefl and β2s; ≥ 3 from φrefl
--                  and JD-β;
--   φrefl          reindexing (φ along ⟨a⟩) takes reflT's boundary to the
--                  reflexive diagram reflD: lower part φrefl below, top
--                  labels by CoeOf (both coercions of refl at a's label);
--   reflV          ⟨⟨id , a⟩ , refl⟩ : Γ → Γ ▷ A ▷ IdV A a, the map
--                  Syntax.Base's reflV is interpreted by (pm of
--                  Model.SectionMaps).
------------------------------------------------------------------------

module Cayley.Comparison.Model.Reflexivity where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; _≡ᶠ_ ; reflᶠ ; symᶠ ; apᶠ ; coeᶠ ; coe-irrᶠ ; Thᵉ ; _⊙ᵉ_ ; ΠTh ; ix ; tab ; tab-cong)
open import Cayley.Comparison.Model.OuterTransport using (_∙ᶠ_)
open import Cayley.Comparison.Model.OuterSigma using (_,ᵉ_ ; fstᵉ ; sndᵉ)
open import Cayley.Comparison.Model.OuterPairs using (pairᶠ ; coe-tab)
open import Cayley.Comparison.Model.JUpToEquality using (reflΠ)
open import Cayley.Comparison.Model.JOnTuples using (happ)
open import Cayley.Comparison.Model.Contexts
open import Cayley.Comparison.Model.Terms using (ext ; pairCS ; DSec ; dsk)
open import Cayley.Comparison.Model.Reindexing using (c-co ; c-∘ ; c-same ; CMap ; rx ; φ ; φ-nat ; module RxStep)
open import Cayley.Comparison.Model.SectionMaps using (pm)
open import Cayley.Comparison.Model.IdentityLayers using (PF1s ; PF2s ; β2s)
open import Cayley.Comparison.Model.BasedPaths using (FA ; xs ; crefl ; P ; TG ; reflD ; JD ; JD-β ; E)
open import Cayley.Comparison.Model.IdentityTypes using (sm ; sm-S ; IdT ; module SM)

mutual
  reflT : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw k d) (A : DTw k Γ) (a : DSec k Γ A) → DSec k Γ (IdT k Γ A a a)
  RE : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw (suc k) d) (A : DTw (suc k) Γ) (a : DSec (suc k) Γ A) (σ : Thᵉ (suc k) (suc d))
       (s : CS k (fstᵉ Γ) σ) (x : LvlR.CL (sndᵉ Γ) σ s)
     → sndᵉ (IdT (suc k) Γ A a a) σ s x
            (dsk k (fstᵉ Γ) (IdT k (fstᵉ Γ) (fstᵉ A) (fstᵉ a) (fstᵉ a)) (reflT k (fstᵉ Γ) (fstᵉ A) (fstᵉ a)) σ s)
       ≡ᶠ (sndᵉ a σ s x ≡ sndᵉ a σ s x)
  φrefl : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw k d) (A : DTw k Γ) (a : DSec k Γ A) {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (s : CS k Γ σ)
        → coeᶠ (apᶠ (DSk k (ext k Γ A) (P k Γ A a) σ) (sm-S k Γ A a σ s))
               (φ k (sm k Γ A a) (P k Γ A a) σ s (dsk k Γ (IdT k Γ A a a) (reflT k Γ A a) σ s))
          ≡ᶠ reflD k Γ A a σ s

  reflT zero    Γ A a = record {}
  reflT (suc k) Γ A a = reflT k (fstᵉ Γ) (fstᵉ A) (fstᵉ a) ,ᵉ (λ σ s x → coeᶠ (symᶠ (RE k Γ A a σ s x)) refl)

  RE zero    Γ A a σ s x = reflᶠ
  RE (suc zero) Γ A a σ s x =
    apᶠ (λ r → PF1s Γ A a σ s (dsk (suc zero) (fstᵉ Γ) (fstᵉ A) (fstᵉ a) σ s) x (sndᵉ a σ s x) r)
        (φrefl (suc zero) (fstᵉ Γ) (fstᵉ A) (fstᵉ a) σ s)
  RE (suc (suc zero)) Γ A a σ s x =
    apᶠ (λ r → PF2s Γ A a σ s (dsk (suc (suc zero)) (fstᵉ Γ) (fstᵉ A) (fstᵉ a) σ s) x (sndᵉ a σ s x) r)
        (φrefl (suc (suc zero)) (fstᵉ Γ) (fstᵉ A) (fstᵉ a) σ s)
    ∙ᶠ β2s Γ A a σ s x (sndᵉ a σ s x) _ _ _
  RE (suc (suc (suc k))) Γ A a σ s x =
    apᶠ (λ r → JD (suc (suc (suc k))) (fstᵉ Γ) (fstᵉ A) (fstᵉ a) σ s M b (dsk (suc (suc (suc k))) (fstᵉ Γ) (fstᵉ A) (fstᵉ a) σ s) r (sndᵉ a σ s x))
        (φrefl (suc (suc (suc k))) (fstᵉ Γ) (fstᵉ A) (fstᵉ a) σ s)
    ∙ᶠ happ (JD-β (suc (suc (suc k))) (fstᵉ Γ) (fstᵉ A) (fstᵉ a) σ s M b) (sndᵉ a σ s x)
    where
      M : (q : DSk (suc (suc (suc k))) (fstᵉ Γ) (fstᵉ A) σ s)
        → DSk (suc (suc (suc k))) (ext (suc (suc (suc k))) (fstᵉ Γ) (fstᵉ A)) (P (suc (suc (suc k))) (fstᵉ Γ) (fstᵉ A) (fstᵉ a)) σ (pairCS (suc (suc (suc k))) (fstᵉ Γ) (fstᵉ A) σ s q) → Set₁
      M q r = sndᵉ A σ s x q → Set
      b : sndᵉ A σ s x (dsk (suc (suc (suc k))) (fstᵉ Γ) (fstᵉ A) (fstᵉ a) σ s) → Set
      b y' = sndᵉ a σ s x ≡ y'

  φrefl zero    Γ A a σ s = reflᶠ
  φrefl (suc k) Γ A a {m} σ s =
    pairᶠ {B = λ r → ΠTh (suc k) (suc m) (TG k Γ A a σ s d₀ r (tab xσ))} first
          (coe-tab (λ r τ → TG k Γ A a σ s d₀ r (tab xσ) τ) first (λ τ → R.φL σ s q τ (ix {suc k} {suc m} {R.QF σ s q} Q τ))
           ∙ᶠ tab-cong {suc k} {suc m} {TG k Γ A a σ s d₀ r₀ (tab xσ)} _ _ pt)
    where
      Γ₀ = fstᵉ Γ
      A₀ = fstᵉ A
      a₀ = fstᵉ a
      s₀ = LvlR.dec (sndᵉ Γ) σ s
      d₀ = dsk k Γ₀ A₀ a₀ σ s₀
      r₀ = reflD k Γ₀ A₀ a₀ σ s₀
      xσ = xs k Γ A a σ s
      module R = RxStep k (rx k) (φ k) (φ-nat k) (sm (suc k) Γ A a) (P (suc k) Γ A a)
      q = dsk k Γ₀ (IdT k Γ₀ A₀ a₀ a₀) (reflT k Γ₀ A₀ a₀) σ s₀
      Q = snd (dsk (suc k) Γ (IdT (suc k) Γ A a a) (reflT (suc k) Γ A a) σ s)
      first : R.φ₁ σ s q ≡ᶠ r₀
      first = coe-irrᶠ (apᶠ (DSk k (ext k Γ₀ A₀) (P k Γ₀ A₀ a₀) σ) (symᶠ (symᶠ (sm-S k Γ₀ A₀ a₀ σ s₀))))
                       (apᶠ (DSk k (ext k Γ₀ A₀) (P k Γ₀ A₀ a₀) σ) (sm-S k Γ₀ A₀ a₀ σ s₀))
                       (φ k (sm k Γ₀ A₀ a₀) (P k Γ₀ A₀ a₀) σ s₀ q)
              ∙ᶠ φrefl k Γ₀ A₀ a₀ σ s₀
      pt : (τ : Thᵉ (suc k) (suc m))
         → coeᶠ (apᶠ (λ r → TG k Γ A a σ s d₀ r (tab xσ) τ) first) (R.φL σ s q τ (ix {suc k} {suc m} {R.QF σ s q} Q τ))
           ≡ᶠ coeᶠ (symᶠ (E k Γ A a σ s (tab xσ) τ))
                   (ix {suc k} {suc m} {λ u → xσ u ≡ ix {suc k} {suc m} {FA k Γ A σ s d₀} (tab xσ) u} (reflΠ xσ) τ)
      pt τ = c-same
        (c-∘ (c-co (apᶠ (λ r → TG k Γ A a σ s d₀ r (tab xσ) τ) first) (R.φL σ s q τ (ix {suc k} {suc m} {R.QF σ s q} Q τ)))
         (c-∘ (R.φL-c σ s q τ (ix {suc k} {suc m} {R.QF σ s q} Q τ))
          (c-∘ (SM.smQc k Γ (IdT (suc k) Γ A a a) (reflT (suc k) Γ A a) σ s τ)
               (c-co (symᶠ (RE k Γ A a (σ ⊙ᵉ τ) (res k Γ₀ σ τ s₀) (LvlR.lab (sndᵉ Γ) σ s τ))) refl))))
        (c-∘ (c-co (symᶠ (E k Γ A a σ s (tab xσ) τ)) _) (crefl k Γ A a σ s τ))

-- ⟨⟨id , a⟩ , refl⟩ : Γ → Γ ▷ A ▷ IdV A a.
reflV : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw k d) (A : DTw k Γ) (a : DSec k Γ A) → CMap k Γ (ext k (ext k Γ A) (P k Γ A a))
reflV k Γ A a = pm k (sm k Γ A a) (P k Γ A a) (reflT k Γ A a)
