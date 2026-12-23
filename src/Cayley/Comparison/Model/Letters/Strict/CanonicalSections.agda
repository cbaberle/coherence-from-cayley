{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- Outer lemmas about canonical sections of a type in the model: sections
-- whose labels are all coercions of one base element.
--
-- Nothing here is about arrows; HigherLevels and the numbered steps use it.
--
--   agreeC2   two maps that are coercions agree on a two-level section
--             (outer face index, inner generator) at outer-equal
--             generators (Model.OuterTransport.agreeC with an inner fibre;
--             outer K);
--   pair×     coercion of a pair in a product family along a path;
--   coe-pt    coercion of a skeleton (lower part , tabulated labels)
--             along a path of closures: the lower part along dec, each
--             label along the pair path (closure , lower part);
--   dlabP, dlab-coe
--             the restriction of a top label is a coercion (dlab is a
--             trG).
------------------------------------------------------------------------

module Cayley.Comparison.Model.Letters.Strict.CanonicalSections where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; suc ; _≡ᵉ_ ; reflᵉ ; _≡ᶠ_ ; reflᶠ ; symᶠ ; trᶠ ; apᶠ ; coeᶠ ; coe-irrᶠ ; Thᵉ ; _⊙ᵉ_ ; ⊙ᵉ-assoc ; tab)
open import Cayley.Comparison.Model.OuterTransport using (symᵉ ; trᵉ ; trG≡ ; trG-coe ; _∙ᶠ_)
open import Cayley.Comparison.Model.OuterSigma using (fstᵉ ; sndᵉ)
open import Cayley.Comparison.Model.Contexts
open import Cayley.Comparison.Model.OuterPairs using (pairᶠ)

agreeC2 : {I : SSet} {Y : I → Set} (B : (i : I) → Y i → Set) (x : (i : I) (y : Y i) → B i y)
          {i₁ i₂ : I} (e : i₁ ≡ᵉ i₂) {y₁ : Y i₁} {y₂ : Y i₂} → trᵉ Y e y₁ ≡ᶠ y₂
        → {T : Set} (f : B i₁ y₁ → T) (g : B i₂ y₂ → T) (cf : B i₁ y₁ ≡ᶠ T) (cg : B i₂ y₂ ≡ᶠ T)
        → ((z : B i₁ y₁) → f z ≡ᶠ coeᶠ cf z) → ((z : B i₂ y₂) → g z ≡ᶠ coeᶠ cg z)
        → f (x i₁ y₁) ≡ᶠ g (x i₂ y₂)
agreeC2 B x reflᵉ reflᶠ f g cf cg hf hg = hf _ ∙ᶠ coe-irrᶠ cf cg _ ∙ᶠ symᶠ (hg _)

pair× : {C : Set} (L R : C → Set) {c c' : C} (P : c ≡ᶠ c') {l : L c} {r : R c} {l' : L c'} {r' : R c'}
      → coeᶠ (apᶠ L P) l ≡ᶠ l' → coeᶠ (apᶠ R P) r ≡ᶠ r' → coeᶠ (apᶠ (λ c₀ → L c₀ × R c₀) P) (l , r) ≡ᶠ (l' , r')
pair× L R reflᶠ reflᶠ reflᶠ = reflᶠ

-- Two coercions compose.
coe2 : {A B C : Set} (p : A ≡ᶠ B) (q : B ≡ᶠ C) (x : A) → coeᶠ q (coeᶠ p x) ≡ᶠ coeᶠ (trᶠ p q) x
coe2 reflᶠ q x = reflᶠ

coe3 : {A B C D : Set} (p : A ≡ᶠ B) (q : B ≡ᶠ C) (r : C ≡ᶠ D) (x : A)
     → coeᶠ r (coeᶠ q (coeᶠ p x)) ≡ᶠ coeᶠ (trᶠ (trᶠ p q) r) x
coe3 reflᶠ reflᶠ r x = reflᶠ

coe-pt : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw (suc k) d) (A : DTw (suc k) Γ) {m : ℕᵉ} (ρ : Thᵉ (suc m) (suc d))
         {c c' : CS (suc k) Γ ρ} (C : c ≡ᶠ c') (q : DSk k (fstᵉ Γ) (fstᵉ A) ρ (LvlR.dec (sndᵉ Γ) ρ c))
         (f : (υ : Thᵉ (suc k) (suc m)) → sndᵉ A (ρ ⊙ᵉ υ) (res k (fstᵉ Γ) ρ υ (LvlR.dec (sndᵉ Γ) ρ c)) (LvlR.lab (sndᵉ Γ) ρ c υ)
                                              (dres k (fstᵉ Γ) (fstᵉ A) ρ υ (LvlR.dec (sndᵉ Γ) ρ c) q))
       → coeᶠ (apᶠ (DSk (suc k) Γ A ρ) C) (q , tab f)
         ≡ᶠ ( coeᶠ (apᶠ (λ c₀ → DSk k (fstᵉ Γ) (fstᵉ A) ρ (LvlR.dec (sndᵉ Γ) ρ c₀)) C) q
            , tab (λ υ → coeᶠ (apᶠ (λ (w : Σ (CS (suc k) Γ ρ) (λ c₀ → DSk k (fstᵉ Γ) (fstᵉ A) ρ (LvlR.dec (sndᵉ Γ) ρ c₀)))
                                     → sndᵉ A (ρ ⊙ᵉ υ) (res k (fstᵉ Γ) ρ υ (LvlR.dec (sndᵉ Γ) ρ (fst w))) (LvlR.lab (sndᵉ Γ) ρ (fst w) υ)
                                              (dres k (fstᵉ Γ) (fstᵉ A) ρ υ (LvlR.dec (sndᵉ Γ) ρ (fst w)) (snd w)))
                                  (pairᶠ {B = λ c₀ → DSk k (fstᵉ Γ) (fstᵉ A) ρ (LvlR.dec (sndᵉ Γ) ρ c₀)} C reflᶠ))
                              (f υ)))
coe-pt k Γ A ρ reflᶠ q f = reflᶠ

dlabP : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw (suc k) d) (Y₀ : DTw k (fstᵉ Γ))
        (Yk : (σ₀ : Thᵉ (suc k) (suc d)) (s₀ : CS k (fstᵉ Γ) σ₀) → LvlR.CL (sndᵉ Γ) σ₀ s₀ → DSk k (fstᵉ Γ) Y₀ σ₀ s₀ → Set)
        {m l : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (τ : Thᵉ (suc l) (suc m)) (υ : Thᵉ (suc k) (suc l)) (s : CS (suc k) Γ σ)
        (q : DSk k (fstᵉ Γ) Y₀ σ (LvlR.dec (sndᵉ Γ) σ s))
      → Yk (σ ⊙ᵉ (τ ⊙ᵉ υ)) (res k (fstᵉ Γ) σ (τ ⊙ᵉ υ) (LvlR.dec (sndᵉ Γ) σ s)) (LvlR.lab (sndᵉ Γ) σ s (τ ⊙ᵉ υ))
           (dres k (fstᵉ Γ) Y₀ σ (τ ⊙ᵉ υ) (LvlR.dec (sndᵉ Γ) σ s) q)
        ≡ᶠ Yk ((σ ⊙ᵉ τ) ⊙ᵉ υ) (res k (fstᵉ Γ) (σ ⊙ᵉ τ) υ (LvlR.dec (sndᵉ Γ) (σ ⊙ᵉ τ) (LvlR.res' (sndᵉ Γ) σ τ s)))
              (LvlR.lab (sndᵉ Γ) (σ ⊙ᵉ τ) (LvlR.res' (sndᵉ Γ) σ τ s) υ)
              (dres k (fstᵉ Γ) Y₀ (σ ⊙ᵉ τ) υ (LvlR.dec (sndᵉ Γ) (σ ⊙ᵉ τ) (LvlR.res' (sndᵉ Γ) σ τ s)) (dq₁ k Γ Y₀ σ τ s q))
dlabP k Γ Y₀ Yk σ τ υ s q =
  trG≡ {S = λ i → CS k (fstᵉ Γ) i} {T = λ i c → LvlR.CL (sndᵉ Γ) i c} {U = λ i c → DSk k (fstᵉ Γ) Y₀ i c} Yk
       (symᵉ (⊙ᵉ-assoc σ τ υ)) (Pth k Γ σ τ υ s) (LvlR.lab-res (sndᵉ Γ) σ τ υ s (Pth k Γ σ τ υ s)) (dpu k Γ Y₀ σ τ υ s q)

dlab-coe : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw (suc k) d) (Y₀ : DTw k (fstᵉ Γ))
           (Yk : (σ₀ : Thᵉ (suc k) (suc d)) (s₀ : CS k (fstᵉ Γ) σ₀) → LvlR.CL (sndᵉ Γ) σ₀ s₀ → DSk k (fstᵉ Γ) Y₀ σ₀ s₀ → Set)
           {m l : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (τ : Thᵉ (suc l) (suc m)) (υ : Thᵉ (suc k) (suc l)) (s : CS (suc k) Γ σ)
           (q : DSk k (fstᵉ Γ) Y₀ σ (LvlR.dec (sndᵉ Γ) σ s))
           (z : Yk (σ ⊙ᵉ (τ ⊙ᵉ υ)) (res k (fstᵉ Γ) σ (τ ⊙ᵉ υ) (LvlR.dec (sndᵉ Γ) σ s)) (LvlR.lab (sndᵉ Γ) σ s (τ ⊙ᵉ υ))
                   (dres k (fstᵉ Γ) Y₀ σ (τ ⊙ᵉ υ) (LvlR.dec (sndᵉ Γ) σ s) q))
         → dlab k Γ Y₀ Yk σ τ υ s q z ≡ᶠ coeᶠ (dlabP k Γ Y₀ Yk σ τ υ s q) z
dlab-coe k Γ Y₀ Yk σ τ υ s q z =
  trG-coe {S = λ i → CS k (fstᵉ Γ) i} {T = λ i c → LvlR.CL (sndᵉ Γ) i c} {U = λ i c → DSk k (fstᵉ Γ) Y₀ i c} Yk
          (symᵉ (⊙ᵉ-assoc σ τ υ)) (Pth k Γ σ τ υ s) (LvlR.lab-res (sndᵉ Γ) σ τ υ s (Pth k Γ σ τ υ s)) (dpu k Γ Y₀ σ τ υ s q) z
