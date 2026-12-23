{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- Substitution into a type preserves FC, the property that a value over a
-- face is determined by its value at the first vertex, stated level by
-- level.
--
--   FCrec-coe   along an outer path of closures (J);
--   FCrec-rx    FCrec for A at the mapped closure, with c pushed by φ,
--               gives FCrec for A[f] (by induction on the level):
--                 lower part   the induction, after FCrec-coe along
--                              mS-dec (φ₁ is φ followed by that
--                              coercion);
--                 cone faces   cρ' for A[f] followed by Φ (φ at the face,
--                              then the label transport; an equivalence
--                              by φ-equiv, trF-equiv, trG-equiv) is cρ'
--                              for A, up to RxStep.pq and ix-tab (outer).
--
-- So FC of the object tower O (over ε) and of the letter tower H (over
-- 𝕆 × 𝕆) gives FC of the binders O[!] and hom a b of the cell words.
------------------------------------------------------------------------

module Cayley.Comparison.Model.Uniqueness.Step06 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; reflᵉ ; _≡ᶠ_ ; reflᶠ ; symᶠ ; apᶠ ; coeᶠ ; Thᵉ ; keep ; _⊙ᵉ_ ; ix ; ix-tab)
open import Cayley.Comparison.Model.OuterTransport using (trᵉ ; trF ; trG ; _∙ᶠ_)
open import Cayley.Comparison.Model.OuterSigma using (_,ᵉ_ ; fstᵉ ; sndᵉ)
open import Cayley.Comparison.Model.Contexts
open import Cayley.Comparison.Model.Reindexing using (CMap ; cmS ; rx ; φ ; φ-nat ; module RxStep ; module LvlM)
open import Cayley.Comparison.Model.Uniqueness.Statement using (inn)
open import Cayley.Comparison.Model.Uniqueness.Step01 using (isEquiv-htpy)
open import Cayley.Comparison.Model.Uniqueness.Step02 using (equiv-∘ ; equiv-cancelˡ ; Σ-equiv ; trF-equiv ; trG-equiv ; φ-equiv)
open import Cayley.Comparison.Model.Uniqueness.Step05 using (cρ' ; FCrec)

------------------------------------------------------------------------
-- Generic.

FCrec-coe : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw k d) (A : DTw k Γ) {n : ℕᵉ} (σ : Thᵉ (suc (suc n)) (suc d))
            {γ γ' : CS k Γ σ} (p : γ ≡ᶠ γ') (X : Set) (c : X → DSk k Γ A σ γ)
          → FCrec k Γ A σ γ' X (λ x → coeᶠ (apᶠ (DSk k Γ A σ) p) (c x)) → FCrec k Γ A σ γ X c
FCrec-coe k Γ A σ reflᶠ X c fc = fc

-- A pair whose second component is moved along the path of its first.
pairT : {I : SSet} {S : I → Set} {T U : (i : I) → S i → Set} (G : (i : I) (s : S i) → T i s → U i s → Set)
        {i : I} {s t : S i} (p : trᵉ S reflᵉ s ≡ᶠ t) {x : T i s} {x' : T i t} (px : trF T reflᵉ p x ≡ᶠ x')
        {u : U i s} {u' : U i t} (pu : trF U reflᵉ p u ≡ᶠ u') (z : G i s x u)
      → _≡ᶠ_ {A = Σ (U i t) (G i t x')} (trF U reflᵉ p u , trG G reflᵉ p px reflᶠ z) (u' , trG G reflᵉ p px pu z)
pairT G p px reflᶠ z = reflᶠ

------------------------------------------------------------------------
-- The cone faces, one level up.

module ConeRx (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw (suc k) d} (f : CMap (suc k) Δ Γ) (A : DTw (suc k) Γ)
              {n : ℕᵉ} (σ : Thᵉ (suc (suc n)) (suc d)) (s : CS (suc k) Δ σ) (X : Set)
              (c : X → DSk (suc k) Δ (rx (suc k) f A) σ s) (τ₁ : Thᵉ k (suc n)) where

  module R = RxStep k (rx k) (φ k) (φ-nat k) f A
  open R using (Δ₀ ; Γ₀ ; f₀ ; A₀ ; Ak ; R₀ ; rxF ; φ₁ ; pp ; pq ; φL)

  ρ = keep τ₁
  sΔ = R.LΔ.dec σ s
  sΓ = R.LΓ.dec σ (R.M.mS σ s)

  ASecΔ ASecΓ : Set
  ASecΔ = Σ (DSk k Δ₀ R₀ (σ ⊙ᵉ ρ) (res k Δ₀ σ ρ sΔ)) (rxF (σ ⊙ᵉ ρ) (res k Δ₀ σ ρ sΔ) (R.LΔ.lab σ s ρ))
  ASecΓ = Σ (DSk k Γ₀ A₀ (σ ⊙ᵉ ρ) (res k Γ₀ σ ρ sΓ)) (Ak (σ ⊙ᵉ ρ) (res k Γ₀ σ ρ sΓ) (R.LΓ.lab σ (R.M.mS σ s) ρ))

  Φ₁ : DSk k Δ₀ R₀ (σ ⊙ᵉ ρ) (res k Δ₀ σ ρ sΔ) → DSk k Γ₀ A₀ (σ ⊙ᵉ ρ) (res k Γ₀ σ ρ sΓ)
  Φ₁ q' = trF {S = λ i → CS k Γ₀ i} (λ i c' → DSk k Γ₀ A₀ i c') reflᵉ (pp σ s ρ) (φ k f₀ A₀ (σ ⊙ᵉ ρ) (res k Δ₀ σ ρ sΔ) q')

  Φ₂ : (q' : DSk k Δ₀ R₀ (σ ⊙ᵉ ρ) (res k Δ₀ σ ρ sΔ)) → rxF (σ ⊙ᵉ ρ) (res k Δ₀ σ ρ sΔ) (R.LΔ.lab σ s ρ) q'
     → Ak (σ ⊙ᵉ ρ) (res k Γ₀ σ ρ sΓ) (R.LΓ.lab σ (R.M.mS σ s) ρ) (Φ₁ q')
  Φ₂ q' z = trG {S = λ i → CS k Γ₀ i} {T = λ i c' → R.LΓ.CL i c'} {U = λ i c' → DSk k Γ₀ A₀ i c'} Ak reflᵉ
                (pp σ s ρ) (R.M.mL-lab σ s ρ (pp σ s ρ)) reflᶠ z

  Φ : ASecΔ → ASecΓ
  Φ y = Φ₁ (fst y) , Φ₂ (fst y) (snd y)

  eΦ : isEquiv Φ
  eΦ = Σ-equiv Φ₁ Φ₂
               (equiv-∘ (φ k f₀ A₀ (σ ⊙ᵉ ρ) (res k Δ₀ σ ρ sΔ)) (trF {S = λ i → CS k Γ₀ i} (λ i c' → DSk k Γ₀ A₀ i c') reflᵉ (pp σ s ρ))
                        (φ-equiv k f₀ A₀ (σ ⊙ᵉ ρ) (res k Δ₀ σ ρ sΔ)) (trF-equiv (λ i c' → DSk k Γ₀ A₀ i c') (pp σ s ρ)))
               (λ q' → trG-equiv {S = λ i → CS k Γ₀ i} {T = λ i c' → R.LΓ.CL i c'} {U = λ i c' → DSk k Γ₀ A₀ i c'} Ak
                                 (pp σ s ρ) (R.M.mL-lab σ s ρ (pp σ s ρ)) reflᶠ)

  cA : X → DSk (suc k) Γ A σ (cmS (suc k) f σ s)
  cA x = φ (suc k) f A σ s (c x)

  ht : (x : X) → Φ (cρ' k Δ (rx (suc k) f A) σ s X c τ₁ x) ≡ cρ' k Γ A σ (cmS (suc k) f σ s) X cA τ₁ x
  ht x = inn (  pairT {S = λ i → CS k Γ₀ i} {T = λ i c' → R.LΓ.CL i c'} {U = λ i c' → DSk k Γ₀ A₀ i c'} Ak
                      (pp σ s ρ) (R.M.mL-lab σ s ρ (pp σ s ρ)) (pq σ s (fst (c x)) ρ)
                      (ix {k} {suc n} {λ t → rxF (σ ⊙ᵉ keep t) (res k Δ₀ σ (keep t) sΔ) (R.LΔ.lab σ s (keep t))
                                                 (dres k Δ₀ R₀ σ (keep t) sΔ (fst (c x)))} (fst (snd (c x))) τ₁)
             ∙ᶠ apᶠ (λ w → dres k Γ₀ A₀ σ ρ sΓ (φ₁ σ s (fst (c x))) , w)
                    (symᶠ (ix-tab {k} {suc n} {λ t → Ak (σ ⊙ᵉ keep t) (res k Γ₀ σ (keep t) sΓ) (R.LΓ.lab σ (R.M.mS σ s) (keep t))
                                                         (dres k Γ₀ A₀ σ (keep t) sΓ (φ₁ σ s (fst (c x))))}
                                  (λ t → φL σ s (fst (c x)) (keep t)
                                            (ix {k} {suc n} {λ t' → rxF (σ ⊙ᵉ keep t') (res k Δ₀ σ (keep t') sΔ) (R.LΔ.lab σ s (keep t'))
                                                                        (dres k Δ₀ R₀ σ (keep t') sΔ (fst (c x)))}
                                                (fst (snd (c x))) t))
                                  τ₁)))

  cone-rx : isEquiv (cρ' k Γ A σ (cmS (suc k) f σ s) X cA τ₁) → isEquiv (cρ' k Δ (rx (suc k) f A) σ s X c τ₁)
  cone-rx e = equiv-cancelˡ (cρ' k Δ (rx (suc k) f A) σ s X c τ₁) Φ eΦ
                            (isEquiv-htpy _ (cρ' k Γ A σ (cmS (suc k) f σ s) X cA τ₁) ht e)

------------------------------------------------------------------------
-- The transfer.

FCrec-rx : (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw k d} (f : CMap k Δ Γ) (A : DTw k Γ)
           {n : ℕᵉ} (σ : Thᵉ (suc (suc n)) (suc d)) (s : CS k Δ σ) (X : Set) (c : X → DSk k Δ (rx k f A) σ s)
         → FCrec k Γ A σ (cmS k f σ s) X (λ x → φ k f A σ s (c x)) → FCrec k Δ (rx k f A) σ s X c
FCrec-rx zero    f A σ s X c fc = fc
FCrec-rx (suc k) {d} {Δ} {Γ} f A σ s X c fc =
     FCrec-rx k (fstᵉ f) (fstᵉ A) σ (LvlR.dec (sndᵉ Δ) σ s) X (λ x → fst (c x))
              (FCrec-coe k (fstᵉ Γ) (fstᵉ A) σ (symᶠ (LvlM.mS-dec (sndᵉ f) σ s)) X
                         (λ x → φ k (fstᵉ f) (fstᵉ A) σ (LvlR.dec (sndᵉ Δ) σ s) (fst (c x))) (fstᵉ fc))
  ,ᵉ (λ τ₁ → ConeRx.cone-rx k f A σ s X c τ₁ (sndᵉ fc τ₁))

------------------------------------------------------------------------
-- FC with X the sections themselves (c = id), and its transfer: what
-- the binders of the cell words need from O and H.

FCrec-pre : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw k d) (A : DTw k Γ) {n : ℕᵉ} (σ : Thᵉ (suc (suc n)) (suc d)) (γ : CS k Γ σ)
            {X Y : Set} (e : Y → X) → isEquiv e → (c : X → DSk k Γ A σ γ)
          → FCrec k Γ A σ γ X c → FCrec k Γ A σ γ Y (λ y → c (e y))
FCrec-pre zero    Γ A σ γ e ee c fc = fc
FCrec-pre (suc k) Γ A σ γ e ee c fc =
     FCrec-pre k (fstᵉ Γ) (fstᵉ A) σ (LvlR.dec (sndᵉ Γ) σ γ) e ee (λ x → fst (c x)) (fstᵉ fc)
  ,ᵉ (λ τ₁ → equiv-∘ e (cρ' k Γ A σ γ _ c τ₁) ee (sndᵉ fc τ₁))

FCid : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw k d) (A : DTw k Γ) {n : ℕᵉ} (σ : Thᵉ (suc (suc n)) (suc d)) (γ : CS k Γ σ) → SSet
FCid k Γ A σ γ = FCrec k Γ A σ γ (DSk k Γ A σ γ) (λ q → q)

FCid-rx : (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw k d} (f : CMap k Δ Γ) (A : DTw k Γ)
          {n : ℕᵉ} (σ : Thᵉ (suc (suc n)) (suc d)) (s : CS k Δ σ)
        → FCid k Γ A σ (cmS k f σ s) → FCid k Δ (rx k f A) σ s
FCid-rx k {Δ = Δ} f A σ s fc =
  FCrec-rx k f A σ s (DSk k Δ (rx k f A) σ s) (λ q → q)
           (FCrec-pre k _ A σ (cmS k f σ s) (φ k f A σ s) (φ-equiv k f A σ s) (λ q → q) fc)
