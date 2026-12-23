{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- Extension of a substitution by a term, and products of contexts, in the
-- simplicial model.
--
--   pm k f A t     ⟨f , t⟩ : Δ → Γ ▷ A for f : Δ → Γ and a term t of
--                  A[f] over Δ: on skeleta s ↦ (f s , φ (dsk t s)), on
--                  labels x ↦ (mL x , t's label); its naturality from
--                  φ-nat and dres-dsk, its compatibility with dec and lab
--                  by cases on the level only where CLΣ/labΣ need it, each
--                  label a coercion of t's (CoeOf);
--   prod, pr       the product Γ₁ × Γ₂ of context towers (skeleta and
--                  labels pairs, judgmentally at every level; projections
--                  and pairing of lower skeleta by cases) and
--                  the pairing ⟨f, g⟩ : Ξ → Γ₁ × Γ₂ of maps.
--
-- With !m this gives the object maps ⟨! , a⟩ : Γ → ε ▷ O and their
-- pairs, over which the arrow types are reindexed (Model.ClausesObjects).
------------------------------------------------------------------------

module Cayley.Comparison.Model.SectionMaps where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; _≡ᵉ_ ; reflᵉ ; _≡ᶠ_ ; reflᶠ ; symᶠ ; apᶠ ; coeᶠ ; Thᵉ ; _⊙ᵉ_ ; ⊙ᵉ-assoc ; ix ; ix-tab)
open import Cayley.Comparison.Model.OuterTransport using (symᵉ ; trᵉ ; trF ; _∙ᶠ_ ; pairE)
open import Cayley.Comparison.Model.OuterSigma using (ttᵉ ; _,ᵉ_ ; fstᵉ ; sndᵉ ; trF⊤ ; pairD ; trF-fst)
open import Cayley.Comparison.Model.OuterPairs using (pairᶠ ; ap₂ᶠ')
open import Cayley.Comparison.Model.Contexts
open import Cayley.Comparison.Model.Terms using (ext ; CLΣ ; pairCS ; decΣ ; labΣ ; DSec ; dsk ; dres-dsk ; fstP)
open import Cayley.Comparison.Model.Reindexing

apd2 : {C E : Set} (D : C → Set) (g : (c : C) → D c → E) {a b : C} (P : a ≡ᶠ b) (x : D a) → g b (coeᶠ (apᶠ D P) x) ≡ᶠ g a x
apd2 D g reflᶠ x = reflᶠ

------------------------------------------------------------------------
-- The successor level of ⟨f , t⟩, before the knot.

module PM (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw (suc k) d} (f : CMap (suc k) Δ Γ) (A : DTw (suc k) Γ)
          (t : DSec (suc k) Δ (rx (suc k) f A)) where

  module R = RxStep k (rx k) (φ k) (φ-nat k) f A
  open R using (Δ₀ ; Γ₀ ; A₀ ; R₀ ; RX ; rxF ; QF ; GΓ ; φ₁ ; φL ; φL-c)
  module LΔ = LvlR (sndᵉ Δ)
  module LΓ = LvlR (sndᵉ Γ)
  module M = LvlM (sndᵉ f)

  t₀ = fstᵉ t

  q₀ : {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (s : CS (suc k) Δ σ) → DSk k Δ₀ R₀ σ (LΔ.dec σ s)
  q₀ σ s = dsk k Δ₀ R₀ t₀ σ (LΔ.dec σ s)

  pmS : {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) → CS (suc k) Δ σ → Σ (CS (suc k) Γ σ) (DSk (suc k) Γ A σ)
  pmS σ s = M.mS σ s , φ (suc k) f A σ s (dsk (suc k) Δ RX t σ s)

  pmRes : {m l : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (τ : Thᵉ (suc l) (suc m)) (s : CS (suc k) Δ σ)
        → pmS (σ ⊙ᵉ τ) (LΔ.res' σ τ s)
          ≡ᶠ (LΓ.res' σ τ (M.mS σ s) , dres (suc k) Γ A σ τ (M.mS σ s) (φ (suc k) f A σ s (dsk (suc k) Δ RX t σ s)))
  pmRes σ τ s =
    pairᶠ {B = DSk (suc k) Γ A (σ ⊙ᵉ τ)} (M.mS-res σ τ s)
          (c-same (c-eq (apᶠ (λ z → coeᶠ (apᶠ (DSk (suc k) Γ A (σ ⊙ᵉ τ)) (M.mS-res σ τ s)) (φ (suc k) f A (σ ⊙ᵉ τ) (LΔ.res' σ τ s) z))
                             (symᶠ (dres-dsk (suc k) Δ RX t σ τ s)))
                        (c-co (apᶠ (DSk (suc k) Γ A (σ ⊙ᵉ τ)) (M.mS-res σ τ s)) (φ (suc k) f A (σ ⊙ᵉ τ) (LΔ.res' σ τ s) Y)))
                  (c-eq (symᶠ (φ-nat (suc k) f A σ τ s (dsk (suc k) Δ RX t σ s)))
                        (c-trF {S = λ i → CS (suc k) Γ i} (λ i c → DSk (suc k) Γ A i c) reflᵉ (M.mS-res σ τ s)
                               (φ (suc k) f A (σ ⊙ᵉ τ) (LΔ.res' σ τ s) Y))))
    where Y = dres (suc k) Δ RX σ τ s (dsk (suc k) Δ RX t σ s)

  -- The top labels of pmS are coercions of t's labels.
  pmQc : {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (s : CS (suc k) Δ σ) (τ : Thᵉ (suc k) (suc m))
       → CoeOf (ix {suc k} {suc m} {GΓ σ (M.mS σ s) (φ₁ σ s (q₀ σ s))} (snd (snd (pmS σ s))) τ)
               (sndᵉ t (σ ⊙ᵉ τ) (res k Δ₀ σ τ (LΔ.dec σ s)) (LΔ.lab σ s τ))
  pmQc {m} σ s τ =
    c-eq (ix-tab {suc k} {suc m} {GΓ σ (M.mS σ s) (φ₁ σ s (q₀ σ s))}
                 (λ τ' → φL σ s (q₀ σ s) τ' (ix {suc k} {suc m} {QF σ s (q₀ σ s)} Q₀ τ')) τ)
         (c-∘ (φL-c σ s (q₀ σ s) τ (ix {suc k} {suc m} {QF σ s (q₀ σ s)} Q₀ τ))
              (c-eq (ix-tab {suc k} {suc m} {QF σ s (q₀ σ s)} Q₀f τ)
                    (c-co (apᶠ (rxF (σ ⊙ᵉ τ) (res k Δ₀ σ τ (LΔ.dec σ s)) (LΔ.lab σ s τ)) (symᶠ (dres-dsk k Δ₀ R₀ t₀ σ τ (LΔ.dec σ s))))
                          (sndᵉ t (σ ⊙ᵉ τ) (res k Δ₀ σ τ (LΔ.dec σ s)) (LΔ.lab σ s τ)))))
    where
      Q₀ = snd (dsk (suc k) Δ RX t σ s)
      Q₀f : (τ' : Thᵉ (suc k) (suc m)) → QF σ s (q₀ σ s) τ'
      Q₀f τ' = coeᶠ (apᶠ (rxF (σ ⊙ᵉ τ') (res k Δ₀ σ τ' (LΔ.dec σ s)) (LΔ.lab σ s τ')) (symᶠ (dres-dsk k Δ₀ R₀ t₀ σ τ' (LΔ.dec σ s))))
                    (sndᵉ t (σ ⊙ᵉ τ') (res k Δ₀ σ τ' (LΔ.dec σ s)) (LΔ.lab σ s τ'))

------------------------------------------------------------------------
-- ⟨f , t⟩.

mutual
  pm : (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw k d} (f : CMap k Δ Γ) (A : DTw k Γ) → DSec k Δ (rx k f A) → CMap k Δ (ext k Γ A)
  pm-S : (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw k d} (f : CMap k Δ Γ) (A : DTw k Γ) (t : DSec k Δ (rx k f A)) {m : ℕᵉ}
         (σ : Thᵉ (suc m) (suc d)) (s : CS k Δ σ)
       → cmS k (pm k f A t) σ s ≡ᶠ pairCS k Γ A σ (cmS k f σ s) (φ k f A σ s (dsk k Δ (rx k f A) t σ s))
  pmL : (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw (suc k) d} (f : CMap (suc k) Δ Γ) (A : DTw (suc k) Γ) (t : DSec (suc k) Δ (rx (suc k) f A))
        (σ : Thᵉ (suc k) (suc d)) (s : CS k (fstᵉ Δ) σ) → LvlR.CL (sndᵉ Δ) σ s
      → CLΣ k Γ A σ (cmS k (pm k (fstᵉ f) (fstᵉ A) (fstᵉ t)) σ s)
  pmLL : (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw (suc k) d} (f : CMap (suc k) Δ Γ) (A : DTw (suc k) Γ) (t : DSec (suc k) Δ (rx (suc k) f A))
         {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (s : CS (suc k) Δ σ) (τ : Thᵉ (suc k) (suc m))
         (p : cmS k (pm k (fstᵉ f) (fstᵉ A) (fstᵉ t)) (σ ⊙ᵉ τ) (res k (fstᵉ Δ) σ τ (LvlR.dec (sndᵉ Δ) σ s))
              ≡ᶠ res k (ext k (fstᵉ Γ) (fstᵉ A)) σ τ (decΣ k Γ A σ (PM.pmS k f A t σ s)))
       → trF {S = λ i → CS k (ext k (fstᵉ Γ) (fstᵉ A)) i} (λ i c → CLΣ k Γ A i c) reflᵉ p
             (pmL k f A t (σ ⊙ᵉ τ) (res k (fstᵉ Δ) σ τ (LvlR.dec (sndᵉ Δ) σ s)) (LvlR.lab (sndᵉ Δ) σ s τ))
         ≡ᶠ labΣ k Γ A σ (PM.pmS k f A t σ s) τ

  pm zero    f A t = record {}
  pm (suc k) {d} {Δ} {Γ} f A t = pm k (fstᵉ f) (fstᵉ A) (fstᵉ t) ,ᵉ record
    { mS     = PM.pmS k f A t
    ; mS-res = PM.pmRes k f A t
    ; mS-dec = λ σ s →
        apd2 (DSk k (fstᵉ Γ) (fstᵉ A) σ) (pairCS k (fstᵉ Γ) (fstᵉ A) σ) (symᶠ (LvlM.mS-dec (sndᵉ f) σ s))
             (φ k (fstᵉ f) (fstᵉ A) σ (LvlR.dec (sndᵉ Δ) σ s) (PM.q₀ k f A t σ s))
        ∙ᶠ symᶠ (pm-S k (fstᵉ f) (fstᵉ A) (fstᵉ t) σ (LvlR.dec (sndᵉ Δ) σ s))
    ; mL     = pmL k f A t
    ; mL-lab = pmLL k f A t }

  pm-S zero    f A t σ s = reflᶠ
  pm-S (suc k) f A t σ s = reflᶠ

  pmL zero    f A t σ s x = LvlM.mL (sndᵉ f) σ s x , sndᵉ t σ s x
  pmL (suc k) f A t σ s x = LvlM.mL (sndᵉ f) σ s x , sndᵉ t σ s x

  pmLL zero {d} {Δ} {Γ} f A t σ s τ p =
    pairD {S = λ i → ⊤} {A = λ i c → LvlR.CL (sndᵉ Γ) i tt} {B = λ i c x → sndᵉ A i tt x tt} reflᵉ p
          (LvlM.mL-lab (sndᵉ f) σ s τ p)
          (c-same (c-trG {S = λ i → ⊤} {T = λ i c → LvlR.CL (sndᵉ Γ) i tt} {U = λ _ _ → ⊤} (λ i c x _ → sndᵉ A i tt x tt) reflᵉ p
                         (LvlM.mL-lab (sndᵉ f) σ s τ p) (trF⊤ {S = λ i → ⊤} reflᵉ p)
                         (sndᵉ t (σ ⊙ᵉ τ) tt (LvlR.lab (sndᵉ Δ) σ s τ)))
                  (PM.pmQc zero f A t σ s τ))
  pmLL (suc k) {d} {Δ} {Γ} f A t σ s τ p =
    pairD {S = λ i → Σ (CS (suc k) Γ₀ i) (DSk (suc k) Γ₀ A₀ i)} {A = λ i c → LvlR.CL (sndᵉ Γ) i (fst c)}
          {B = λ i c x → sndᵉ A i (fst c) x (snd c)} reflᵉ p pa
          (c-same (c-trG {S = λ i → Σ (CS (suc k) Γ₀ i) (DSk (suc k) Γ₀ A₀ i)} {T = λ i c → LvlR.CL (sndᵉ Γ) i (fst c)} {U = λ _ _ → ⊤}
                         (λ i c x _ → sndᵉ A i (fst c) x (snd c)) reflᵉ p pa
                         (trF⊤ {S = λ i → Σ (CS (suc k) Γ₀ i) (DSk (suc k) Γ₀ A₀ i)} reflᵉ p)
                         (sndᵉ t (σ ⊙ᵉ τ) (res (suc k) (fstᵉ Δ) σ τ (LvlR.dec (sndᵉ Δ) σ s)) (LvlR.lab (sndᵉ Δ) σ s τ)))
                  (PM.pmQc (suc k) f A t σ s τ))
    where
      Γ₀ = fstᵉ Γ
      A₀ = fstᵉ A
      p₁ = fstP {S₁ = λ i → CS (suc k) Γ₀ i} {S₂ = λ i c → DSk (suc k) Γ₀ A₀ i c} reflᵉ p
      pa = trF-fst {S₁ = λ i → CS (suc k) Γ₀ i} {S₂ = λ i c → DSk (suc k) Γ₀ A₀ i c} (λ i c → LvlR.CL (sndᵉ Γ) i c) reflᵉ p p₁
                   (LvlM.mL (sndᵉ f) (σ ⊙ᵉ τ) _ (LvlR.lab (sndᵉ Δ) σ s τ))
           ∙ᶠ LvlM.mL-lab (sndᵉ f) σ s τ p₁

------------------------------------------------------------------------
-- Products of context towers.

trP : {I : SSet} {S S₁ : I → Set} (g : (i : I) → S i → S₁ i) {i j : I} (e : i ≡ᵉ j) {s : S i} {t : S j}
    → trᵉ S e s ≡ᶠ t → trᵉ S₁ e (g i s) ≡ᶠ g j t
trP g reflᵉ p = apᶠ (g _) p

trF-× : {I : SSet} {S S₁ S₂ : I → Set} (g₁ : (i : I) → S i → S₁ i) (g₂ : (i : I) → S i → S₂ i)
        (T₁ : (i : I) → S₁ i → Set) (T₂ : (i : I) → S₂ i → Set) {i j : I} (e : i ≡ᵉ j) {s : S i} {t : S j}
        (p : trᵉ S e s ≡ᶠ t) (x₁ : T₁ i (g₁ i s)) (x₂ : T₂ i (g₂ i s))
      → trF {S = S} (λ i c → T₁ i (g₁ i c) × T₂ i (g₂ i c)) e p (x₁ , x₂)
        ≡ᶠ (trF {S = S₁} T₁ e (trP g₁ e p) x₁ , trF {S = S₂} T₂ e (trP g₂ e p) x₂)
trF-× g₁ g₂ T₁ T₂ reflᵉ reflᶠ x₁ x₂ = reflᶠ

trF-nd : {I : SSet} {S : I → Set} (T : I → Set) {i j : I} (e : i ≡ᵉ j) {s : S i} {t : S j}
         (p : trᵉ S e s ≡ᶠ t) (b : T i) → trF {S = S} (λ i _ → T i) e p b ≡ᶠ trᵉ T e b
trF-nd T reflᵉ reflᶠ b = reflᶠ

mutual
  prod : (k : ℕᵉ) {d : ℕᵉ} → CTw k d → CTw k d → CTw k d
  prL : (k : ℕᵉ) {d : ℕᵉ} (Γ₁ Γ₂ : CTw (suc k) d) → LvlR k (CS k (prod k (fstᵉ Γ₁) (fstᵉ Γ₂))) (res k (prod k (fstᵉ Γ₁) (fstᵉ Γ₂)))
  pc : (k : ℕᵉ) {d : ℕᵉ} (Γ₁ Γ₂ : CTw k d) {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) → CS k Γ₁ σ → CS k Γ₂ σ → CS k (prod k Γ₁ Γ₂) σ
  p₁ : (k : ℕᵉ) {d : ℕᵉ} (Γ₁ Γ₂ : CTw k d) {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) → CS k (prod k Γ₁ Γ₂) σ → CS k Γ₁ σ
  p₂ : (k : ℕᵉ) {d : ℕᵉ} (Γ₁ Γ₂ : CTw k d) {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) → CS k (prod k Γ₁ Γ₂) σ → CS k Γ₂ σ
  pc-res : (k : ℕᵉ) {d : ℕᵉ} (Γ₁ Γ₂ : CTw k d) {m l : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (τ : Thᵉ (suc l) (suc m))
           (a : CS k Γ₁ σ) (b : CS k Γ₂ σ)
         → pc k Γ₁ Γ₂ (σ ⊙ᵉ τ) (res k Γ₁ σ τ a) (res k Γ₂ σ τ b) ≡ᶠ res k (prod k Γ₁ Γ₂) σ τ (pc k Γ₁ Γ₂ σ a b)
  prLab : (k : ℕᵉ) {d : ℕᵉ} (Γ₁ Γ₂ : CTw (suc k) d) {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d))
          (s : LvlR.CS' (sndᵉ Γ₁) σ × LvlR.CS' (sndᵉ Γ₂) σ) (τ : Thᵉ (suc k) (suc m))
        → LvlR.CL (sndᵉ Γ₁) (σ ⊙ᵉ τ) (p₁ k (fstᵉ Γ₁) (fstᵉ Γ₂) (σ ⊙ᵉ τ)
                    (res k (prod k (fstᵉ Γ₁) (fstᵉ Γ₂)) σ τ
                         (pc k (fstᵉ Γ₁) (fstᵉ Γ₂) σ (LvlR.dec (sndᵉ Γ₁) σ (fst s)) (LvlR.dec (sndᵉ Γ₂) σ (snd s))))) ×
          LvlR.CL (sndᵉ Γ₂) (σ ⊙ᵉ τ) (p₂ k (fstᵉ Γ₁) (fstᵉ Γ₂) (σ ⊙ᵉ τ)
                    (res k (prod k (fstᵉ Γ₁) (fstᵉ Γ₂)) σ τ
                         (pc k (fstᵉ Γ₁) (fstᵉ Γ₂) σ (LvlR.dec (sndᵉ Γ₁) σ (fst s)) (LvlR.dec (sndᵉ Γ₂) σ (snd s)))))
  prLabRes : (k : ℕᵉ) {d : ℕᵉ} (Γ₁ Γ₂ : CTw (suc k) d) {m l : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (τ : Thᵉ (suc l) (suc m))
             (υ : Thᵉ (suc k) (suc l)) (s : LvlR.CS' (sndᵉ Γ₁) σ × LvlR.CS' (sndᵉ Γ₂) σ)
             (p : trᵉ (λ i → CS k (prod k (fstᵉ Γ₁) (fstᵉ Γ₂)) i) (symᵉ (⊙ᵉ-assoc σ τ υ))
                      (res k (prod k (fstᵉ Γ₁) (fstᵉ Γ₂)) σ (τ ⊙ᵉ υ)
                           (pc k (fstᵉ Γ₁) (fstᵉ Γ₂) σ (LvlR.dec (sndᵉ Γ₁) σ (fst s)) (LvlR.dec (sndᵉ Γ₂) σ (snd s))))
                  ≡ᶠ res k (prod k (fstᵉ Γ₁) (fstᵉ Γ₂)) (σ ⊙ᵉ τ) υ
                         (pc k (fstᵉ Γ₁) (fstᵉ Γ₂) (σ ⊙ᵉ τ) (LvlR.dec (sndᵉ Γ₁) (σ ⊙ᵉ τ) (LvlR.res' (sndᵉ Γ₁) σ τ (fst s)))
                             (LvlR.dec (sndᵉ Γ₂) (σ ⊙ᵉ τ) (LvlR.res' (sndᵉ Γ₂) σ τ (snd s)))))
           → trF {S = λ i → CS k (prod k (fstᵉ Γ₁) (fstᵉ Γ₂)) i}
                 (λ i c → LvlR.CL (sndᵉ Γ₁) i (p₁ k (fstᵉ Γ₁) (fstᵉ Γ₂) i c) × LvlR.CL (sndᵉ Γ₂) i (p₂ k (fstᵉ Γ₁) (fstᵉ Γ₂) i c))
                 (symᵉ (⊙ᵉ-assoc σ τ υ)) p (prLab k Γ₁ Γ₂ σ s (τ ⊙ᵉ υ))
             ≡ᶠ prLab k Γ₁ Γ₂ (σ ⊙ᵉ τ) (LvlR.res' (sndᵉ Γ₁) σ τ (fst s) , LvlR.res' (sndᵉ Γ₂) σ τ (snd s)) υ

  prod zero    Γ₁ Γ₂ = ttᵉ
  prod (suc k) Γ₁ Γ₂ = prod k (fstᵉ Γ₁) (fstᵉ Γ₂) ,ᵉ prL k Γ₁ Γ₂

  prL k Γ₁ Γ₂ = record
    { CL      = λ σ c → LvlR.CL (sndᵉ Γ₁) σ (p₁ k (fstᵉ Γ₁) (fstᵉ Γ₂) σ c) × LvlR.CL (sndᵉ Γ₂) σ (p₂ k (fstᵉ Γ₁) (fstᵉ Γ₂) σ c)
    ; CS'     = λ σ → LvlR.CS' (sndᵉ Γ₁) σ × LvlR.CS' (sndᵉ Γ₂) σ
    ; res'    = λ σ τ s → LvlR.res' (sndᵉ Γ₁) σ τ (fst s) , LvlR.res' (sndᵉ Γ₂) σ τ (snd s)
    ; res'-⊙  = λ σ τ υ s → pairE {A = λ i → LvlR.CS' (sndᵉ Γ₁) i} {B = λ i _ → LvlR.CS' (sndᵉ Γ₂) i} (symᵉ (⊙ᵉ-assoc σ τ υ))
                                   (LvlR.res'-⊙ (sndᵉ Γ₁) σ τ υ (fst s))
                                   (trF-nd {S = λ i → LvlR.CS' (sndᵉ Γ₁) i} (λ i → LvlR.CS' (sndᵉ Γ₂) i) (symᵉ (⊙ᵉ-assoc σ τ υ))
                                           (LvlR.res'-⊙ (sndᵉ Γ₁) σ τ υ (fst s)) (LvlR.res' (sndᵉ Γ₂) σ (τ ⊙ᵉ υ) (snd s))
                                    ∙ᶠ LvlR.res'-⊙ (sndᵉ Γ₂) σ τ υ (snd s))
    ; dec     = λ σ s → pc k (fstᵉ Γ₁) (fstᵉ Γ₂) σ (LvlR.dec (sndᵉ Γ₁) σ (fst s)) (LvlR.dec (sndᵉ Γ₂) σ (snd s))
    ; dec-res = λ σ τ s → ap₂ᶠ' (pc k (fstᵉ Γ₁) (fstᵉ Γ₂) (σ ⊙ᵉ τ)) (LvlR.dec-res (sndᵉ Γ₁) σ τ (fst s)) (LvlR.dec-res (sndᵉ Γ₂) σ τ (snd s))
                          ∙ᶠ pc-res k (fstᵉ Γ₁) (fstᵉ Γ₂) σ τ (LvlR.dec (sndᵉ Γ₁) σ (fst s)) (LvlR.dec (sndᵉ Γ₂) σ (snd s))
    ; lab     = prLab k Γ₁ Γ₂
    ; lab-res = prLabRes k Γ₁ Γ₂ }

  pc zero    Γ₁ Γ₂ σ a b = tt
  pc (suc k) Γ₁ Γ₂ σ a b = a , b

  p₁ zero    Γ₁ Γ₂ σ c = tt
  p₁ (suc k) Γ₁ Γ₂ σ c = fst c

  p₂ zero    Γ₁ Γ₂ σ c = tt
  p₂ (suc k) Γ₁ Γ₂ σ c = snd c

  pc-res zero    Γ₁ Γ₂ σ τ a b = reflᶠ
  pc-res (suc k) Γ₁ Γ₂ σ τ a b = reflᶠ

  prLab zero    Γ₁ Γ₂ σ s τ = LvlR.lab (sndᵉ Γ₁) σ (fst s) τ , LvlR.lab (sndᵉ Γ₂) σ (snd s) τ
  prLab (suc k) Γ₁ Γ₂ σ s τ = LvlR.lab (sndᵉ Γ₁) σ (fst s) τ , LvlR.lab (sndᵉ Γ₂) σ (snd s) τ

  prLabRes zero    Γ₁ Γ₂ σ τ υ s p =
       trF-× {S = λ i → ⊤} (λ i c → tt) (λ i c → tt) (λ i c → LvlR.CL (sndᵉ Γ₁) i c) (λ i c → LvlR.CL (sndᵉ Γ₂) i c)
             (symᵉ (⊙ᵉ-assoc σ τ υ)) p (LvlR.lab (sndᵉ Γ₁) σ (fst s) (τ ⊙ᵉ υ)) (LvlR.lab (sndᵉ Γ₂) σ (snd s) (τ ⊙ᵉ υ))
    ∙ᶠ ap₂ᶠ' _,_ (LvlR.lab-res (sndᵉ Γ₁) σ τ υ (fst s) _) (LvlR.lab-res (sndᵉ Γ₂) σ τ υ (snd s) _)
  prLabRes (suc k) Γ₁ Γ₂ σ τ υ s p =
       trF-× {S = λ i → CS (suc k) (prod (suc k) (fstᵉ Γ₁) (fstᵉ Γ₂)) i} (λ i c → fst c) (λ i c → snd c)
             (λ i c → LvlR.CL (sndᵉ Γ₁) i c) (λ i c → LvlR.CL (sndᵉ Γ₂) i c)
             (symᵉ (⊙ᵉ-assoc σ τ υ)) p (LvlR.lab (sndᵉ Γ₁) σ (fst s) (τ ⊙ᵉ υ)) (LvlR.lab (sndᵉ Γ₂) σ (snd s) (τ ⊙ᵉ υ))
    ∙ᶠ ap₂ᶠ' _,_ (LvlR.lab-res (sndᵉ Γ₁) σ τ υ (fst s) _) (LvlR.lab-res (sndᵉ Γ₂) σ τ υ (snd s) _)

------------------------------------------------------------------------
-- Pairing of maps into a product.

mutual
  pr : (k : ℕᵉ) {d : ℕᵉ} {Ξ Γ₁ Γ₂ : CTw k d} → CMap k Ξ Γ₁ → CMap k Ξ Γ₂ → CMap k Ξ (prod k Γ₁ Γ₂)
  pr-S : (k : ℕᵉ) {d : ℕᵉ} {Ξ Γ₁ Γ₂ : CTw k d} (f : CMap k Ξ Γ₁) (g : CMap k Ξ Γ₂) {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (s : CS k Ξ σ)
       → cmS k (pr k f g) σ s ≡ᶠ pc k Γ₁ Γ₂ σ (cmS k f σ s) (cmS k g σ s)
  prML : (k : ℕᵉ) {d : ℕᵉ} {Ξ Γ₁ Γ₂ : CTw (suc k) d} (f : CMap (suc k) Ξ Γ₁) (g : CMap (suc k) Ξ Γ₂)
         (σ : Thᵉ (suc k) (suc d)) (s : CS k (fstᵉ Ξ) σ) → LvlR.CL (sndᵉ Ξ) σ s
       → LvlR.CL (prL k Γ₁ Γ₂) σ (cmS k (pr k (fstᵉ f) (fstᵉ g)) σ s)
  prMLL : (k : ℕᵉ) {d : ℕᵉ} {Ξ Γ₁ Γ₂ : CTw (suc k) d} (f : CMap (suc k) Ξ Γ₁) (g : CMap (suc k) Ξ Γ₂)
          {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (s : CS (suc k) Ξ σ) (τ : Thᵉ (suc k) (suc m))
          (p : cmS k (pr k (fstᵉ f) (fstᵉ g)) (σ ⊙ᵉ τ) (res k (fstᵉ Ξ) σ τ (LvlR.dec (sndᵉ Ξ) σ s))
               ≡ᶠ res k (prod k (fstᵉ Γ₁) (fstᵉ Γ₂)) σ τ
                      (pc k (fstᵉ Γ₁) (fstᵉ Γ₂) σ (LvlR.dec (sndᵉ Γ₁) σ (LvlM.mS (sndᵉ f) σ s)) (LvlR.dec (sndᵉ Γ₂) σ (LvlM.mS (sndᵉ g) σ s))))
        → trF {S = λ i → CS k (prod k (fstᵉ Γ₁) (fstᵉ Γ₂)) i} (λ i c → LvlR.CL (prL k Γ₁ Γ₂) i c) reflᵉ p
              (prML k f g (σ ⊙ᵉ τ) (res k (fstᵉ Ξ) σ τ (LvlR.dec (sndᵉ Ξ) σ s)) (LvlR.lab (sndᵉ Ξ) σ s τ))
          ≡ᶠ prLab k Γ₁ Γ₂ σ (LvlM.mS (sndᵉ f) σ s , LvlM.mS (sndᵉ g) σ s) τ

  pr zero    f g = record {}
  pr (suc k) {d} {Ξ} {Γ₁} {Γ₂} f g = pr k (fstᵉ f) (fstᵉ g) ,ᵉ record
    { mS     = λ σ s → LvlM.mS (sndᵉ f) σ s , LvlM.mS (sndᵉ g) σ s
    ; mS-res = λ σ τ s → ap₂ᶠ' _,_ (LvlM.mS-res (sndᵉ f) σ τ s) (LvlM.mS-res (sndᵉ g) σ τ s)
    ; mS-dec = λ σ s → ap₂ᶠ' (pc k (fstᵉ Γ₁) (fstᵉ Γ₂) σ) (LvlM.mS-dec (sndᵉ f) σ s) (LvlM.mS-dec (sndᵉ g) σ s)
                       ∙ᶠ symᶠ (pr-S k (fstᵉ f) (fstᵉ g) σ (LvlR.dec (sndᵉ Ξ) σ s))
    ; mL     = prML k f g
    ; mL-lab = prMLL k f g }

  pr-S zero    f g σ s = reflᶠ
  pr-S (suc k) f g σ s = reflᶠ

  prML zero    f g σ s x = LvlM.mL (sndᵉ f) σ s x , LvlM.mL (sndᵉ g) σ s x
  prML (suc k) f g σ s x = LvlM.mL (sndᵉ f) σ s x , LvlM.mL (sndᵉ g) σ s x

  prMLL zero {d} {Ξ} {Γ₁} {Γ₂} f g σ s τ p =
       trF-× {S = λ i → ⊤} (λ i c → tt) (λ i c → tt) (λ i c → LvlR.CL (sndᵉ Γ₁) i c) (λ i c → LvlR.CL (sndᵉ Γ₂) i c) reflᵉ p
             (LvlM.mL (sndᵉ f) (σ ⊙ᵉ τ) tt (LvlR.lab (sndᵉ Ξ) σ s τ)) (LvlM.mL (sndᵉ g) (σ ⊙ᵉ τ) tt (LvlR.lab (sndᵉ Ξ) σ s τ))
    ∙ᶠ ap₂ᶠ' _,_ (LvlM.mL-lab (sndᵉ f) σ s τ _) (LvlM.mL-lab (sndᵉ g) σ s τ _)
  prMLL (suc k) {d} {Ξ} {Γ₁} {Γ₂} f g σ s τ p =
       trF-× {S = λ i → CS (suc k) (prod (suc k) (fstᵉ Γ₁) (fstᵉ Γ₂)) i} (λ i c → fst c) (λ i c → snd c)
             (λ i c → LvlR.CL (sndᵉ Γ₁) i c) (λ i c → LvlR.CL (sndᵉ Γ₂) i c) reflᵉ p
             (LvlM.mL (sndᵉ f) (σ ⊙ᵉ τ) _ (LvlR.lab (sndᵉ Ξ) σ s τ)) (LvlM.mL (sndᵉ g) (σ ⊙ᵉ τ) _ (LvlR.lab (sndᵉ Ξ) σ s τ))
    ∙ᶠ ap₂ᶠ' _,_ (LvlM.mL-lab (sndᵉ f) σ s τ _) (LvlM.mL-lab (sndᵉ g) σ s τ _)
