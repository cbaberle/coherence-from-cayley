{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- Substitution into types respects identity and composition, and composition
-- of substitutions is unital and associative.
--
-- These are the conversions [id]T, [∘]T, id∘, ∘id, and ∘∘ of the outer
-- language.
--
--   idT, idT-φ     [id]T : Cv (A [id]) A, with its boundary lemma
--                  (φ along id, moved along id-S, is cvS);
--   compT, compT-φ [∘]T : Cv (A [f ∘ g]) (A [f] [g]), with its boundary
--                  lemma (φ along f ∘ g, moved along ∘-S, is φ f ∘ φ g ∘
--                  cvS).  Labels by trG≡ of (the skeleton path, the label
--                  path from idLc / ∘Lc, the boundary lemma below);
--   seq-refl, seq-sym, seq-trans, id∘, ∘id, ∘assoc
--                  ≈s rules: the skeleton maps agree judgmentally (or by
--                  the given paths), labels by one c-same each (idLc,
--                  ∘Lc, c-app along id-S / ∘-S).
------------------------------------------------------------------------

module Cayley.Comparison.Model.Conversions.Step01 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; reflᵉ ; _≡ᶠ_ ; reflᶠ ; symᶠ ; apᶠ ; coeᶠ ; Thᵉ ; ΠTh ; ix ; ix-tab ; tab-cong)
open import Cayley.Comparison.Model.OuterTransport using (trF ; trG≡ ; _∙ᶠ_)
open import Cayley.Comparison.Model.OuterSigma using (ttᵉ ; _,ᵉ_ ; fstᵉ ; sndᵉ)
open import Cayley.Comparison.Model.OuterPairs using (pairᶠ ; coe-tab)
open import Cayley.Comparison.Model.Contexts
open import Cayley.Comparison.Model.Reindexing using (cmk ; c-co ; c-∘ ; c-eq ; c-inv ; c-same ; c-trF ; LvlM ; CMap ; cmS ; rx ; φ ; φ-nat ; module RxStep)
open import Cayley.Comparison.Model.MapComposition using (c-app ; idm ; id-S ; idL ; idLc ; cm∘ ; ∘-S ; ∘L ; ∘Lc)
open import Cayley.Comparison.Model.Conversions.Base
open import Cayley.Comparison.Model.Conversions.Relations using (LvlEq ; Seq)

------------------------------------------------------------------------
-- Label paths of id and ∘, in trF form.

idL-tr : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw (suc k) d) (σ : Thᵉ (suc k) (suc d)) (s : CS k (fstᵉ Γ) σ) (x : LvlR.CL (sndᵉ Γ) σ s)
       → trF {S = λ i → CS k (fstᵉ Γ) i} (λ i c → LvlR.CL (sndᵉ Γ) i c) reflᵉ (id-S k (fstᵉ Γ) σ s) (idL k Γ σ s x) ≡ᶠ x
idL-tr k Γ σ s x =
  c-same (c-∘ (c-trF {S = λ i → CS k (fstᵉ Γ) i} (λ i c → LvlR.CL (sndᵉ Γ) i c) reflᵉ (id-S k (fstᵉ Γ) σ s) (idL k Γ σ s x))
              (idLc k Γ σ s x))
         (cmk reflᶠ reflᶠ)

∘L-tr : (k : ℕᵉ) {d : ℕᵉ} {Θ Δ Γ : CTw (suc k) d} (f : CMap (suc k) Δ Γ) (g : CMap (suc k) Θ Δ)
        (σ : Thᵉ (suc k) (suc d)) (s : CS k (fstᵉ Θ) σ) (x : LvlR.CL (sndᵉ Θ) σ s)
      → trF {S = λ i → CS k (fstᵉ Γ) i} (λ i c → LvlR.CL (sndᵉ Γ) i c) reflᵉ (∘-S k (fstᵉ f) (fstᵉ g) σ s) (∘L k f g σ s x)
        ≡ᶠ LvlM.mL (sndᵉ f) σ (cmS k (fstᵉ g) σ s) (LvlM.mL (sndᵉ g) σ s x)
∘L-tr k {Γ = Γ} f g σ s x =
  c-same (c-∘ (c-trF {S = λ i → CS k (fstᵉ Γ) i} (λ i c → LvlR.CL (sndᵉ Γ) i c) reflᵉ (∘-S k (fstᵉ f) (fstᵉ g) σ s) (∘L k f g σ s x))
              (∘Lc k f g σ s x))
         (cmk reflᶠ reflᶠ)

------------------------------------------------------------------------
-- [id]T.

mutual
  idT : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw k d) (A : DTw k Γ) → Cv k Γ (rx k (idm k Γ) A) A
  idT-φ : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw k d) (A : DTw k Γ) {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (s : CS k Γ σ)
          (q : DSk k Γ (rx k (idm k Γ) A) σ s)
        → trF {S = λ i → CS k Γ i} (λ i c → DSk k Γ A i c) reflᵉ (id-S k Γ σ s) (φ k (idm k Γ) A σ s q)
          ≡ᶠ cvS k (idT k Γ A) σ s q

  idT zero    Γ A = ttᵉ
  idT (suc k) Γ A = idT k (fstᵉ Γ) (fstᵉ A) ,ᵉ
    (λ σ s x q → trG≡ {S = λ i → CS k (fstᵉ Γ) i} {T = λ i c → LvlR.CL (sndᵉ Γ) i c} {U = λ i c → DSk k (fstᵉ Γ) (fstᵉ A) i c}
                      (sndᵉ A) reflᵉ (id-S k (fstᵉ Γ) σ s) (idL-tr k Γ σ s x) (idT-φ k (fstᵉ Γ) (fstᵉ A) σ s q))

  idT-φ zero    Γ A σ s q = reflᶠ
  idT-φ (suc k) {d} Γ A {m} σ s (q , Q) =
    pairᶠ {B = λ r → ΠTh (suc k) (suc m) (R.GΓ σ s r)} first
          (coe-tab (R.GΓ σ s) first (λ τ → R.φL σ s q τ (ix {suc k} {suc m} {R.QF σ s q} Q τ))
           ∙ᶠ tab-cong {suc k} {suc m} {R.GΓ σ s (cvS k (idT k Γ₀ A₀) σ (L.dec σ s) q)} _ _ pt)
    where
      Γ₀ = fstᵉ Γ
      A₀ = fstᵉ A
      module L = LvlR (sndᵉ Γ)
      module R = RxStep k (rx k) (φ k) (φ-nat k) (idm (suc k) Γ) A
      module CS = CvStep k (Cv k) (cvS k) (cvS-nat k) {Γ = Γ} (rx (suc k) (idm (suc k) Γ) A) A
                         (fstᵉ (idT (suc k) Γ A)) (sndᵉ (idT (suc k) Γ A))
      first : R.φ₁ σ s q ≡ᶠ cvS k (idT k Γ₀ A₀) σ (L.dec σ s) q
      first = c-same (c-co _ _)
                     (c-eq (symᶠ (idT-φ k Γ₀ A₀ σ (L.dec σ s) q))
                           (c-trF {S = λ i → CS k Γ₀ i} (λ i c → DSk k Γ₀ A₀ i c) reflᵉ (id-S k Γ₀ σ (L.dec σ s))
                                  (φ k (idm k Γ₀) A₀ σ (L.dec σ s) q)))
      pt : (τ : Thᵉ (suc k) (suc m))
         → coeᶠ (apᶠ (λ r → R.GΓ σ s r τ) first) (R.φL σ s q τ (ix {suc k} {suc m} {R.QF σ s q} Q τ))
           ≡ᶠ CS.cvL σ s q τ (ix {suc k} {suc m} {CS.FA' σ s q} Q τ)
      pt τ = c-same (c-∘ (c-co _ _) (R.φL-c σ s q τ (ix {suc k} {suc m} {R.QF σ s q} Q τ)))
                    (CS.cvL-c σ s q τ (ix {suc k} {suc m} {CS.FA' σ s q} Q τ))

------------------------------------------------------------------------
-- [∘]T.

mutual
  compT : (k : ℕᵉ) {d : ℕᵉ} {Θ Δ Γ : CTw k d} (f : CMap k Δ Γ) (g : CMap k Θ Δ) (A : DTw k Γ)
        → Cv k Θ (rx k (cm∘ k f g) A) (rx k g (rx k f A))
  compT-φ : (k : ℕᵉ) {d : ℕᵉ} {Θ Δ Γ : CTw k d} (f : CMap k Δ Γ) (g : CMap k Θ Δ) (A : DTw k Γ) {m : ℕᵉ}
            (σ : Thᵉ (suc m) (suc d)) (s : CS k Θ σ) (q : DSk k Θ (rx k (cm∘ k f g) A) σ s)
          → trF {S = λ i → CS k Γ i} (λ i c → DSk k Γ A i c) reflᵉ (∘-S k f g σ s) (φ k (cm∘ k f g) A σ s q)
            ≡ᶠ φ k f A σ (cmS k g σ s) (φ k g (rx k f A) σ s (cvS k (compT k f g A) σ s q))

  compT zero    f g A = ttᵉ
  compT (suc k) {Γ = Γ} f g A = compT k (fstᵉ f) (fstᵉ g) (fstᵉ A) ,ᵉ
    (λ σ s x q → trG≡ {S = λ i → CS k (fstᵉ Γ) i} {T = λ i c → LvlR.CL (sndᵉ Γ) i c} {U = λ i c → DSk k (fstᵉ Γ) (fstᵉ A) i c}
                      (sndᵉ A) reflᵉ (∘-S k (fstᵉ f) (fstᵉ g) σ s) (∘L-tr k f g σ s x)
                      (compT-φ k (fstᵉ f) (fstᵉ g) (fstᵉ A) σ s q))

  compT-φ zero    f g A σ s q = reflᶠ
  compT-φ (suc k) {d} {Θ} {Δ} {Γ} f g A {m} σ s (q , Q) =
    pairᶠ {B = λ r → ΠTh (suc k) (suc m) (Rfg.GΓ σ S'' r)} first
          (coe-tab (Rfg.GΓ σ S'') first (λ τ → Rfg.φL σ s q τ (ix {suc k} {suc m} {Rfg.QF σ s q} Q τ))
           ∙ᶠ tab-cong {suc k} {suc m} {Rfg.GΓ σ S'' (Rf.φ₁ σ S' (Rg.φ₁ σ s q'))} _ _ pt)
    where
      Θ₀ = fstᵉ Θ
      Δ₀ = fstᵉ Δ
      Γ₀ = fstᵉ Γ
      f₀ = fstᵉ f
      g₀ = fstᵉ g
      A₀ = fstᵉ A
      module LΘ = LvlR (sndᵉ Θ)
      module LΔ = LvlR (sndᵉ Δ)
      module G = LvlM (sndᵉ g)
      module F = LvlM (sndᵉ f)
      e = compT (suc k) {Θ = Θ} {Δ} {Γ} f g A
      module Rfg = RxStep k (rx k) (φ k) (φ-nat k) (cm∘ (suc k) f g) A
      module Rf = RxStep k (rx k) (φ k) (φ-nat k) f A
      module Rg = RxStep k (rx k) (φ k) (φ-nat k) g (rx (suc k) f A)
      module CS = CvStep k (Cv k) (cvS k) (cvS-nat k) {Γ = Θ} (rx (suc k) (cm∘ (suc k) f g) A) (rx (suc k) g (rx (suc k) f A))
                         (fstᵉ e) (sndᵉ e)
      S' = G.mS σ s
      S'' = F.mS σ S'
      q' = cvS k (compT k f₀ g₀ A₀) σ (LΘ.dec σ s) q
      Q' = snd (cvS (suc k) {Γ = Θ} {rx (suc k) (cm∘ (suc k) f g) A} {rx (suc k) g (rx (suc k) f A)} e σ s (q , Q))
      Q₂ = snd (φ (suc k) g (rx (suc k) f A) σ s (q' , Q'))
      first : Rfg.φ₁ σ s q ≡ᶠ Rf.φ₁ σ S' (Rg.φ₁ σ s q')
      first = c-same
        (c-co _ _)
        (c-∘ (c-co _ _)
             (c-∘ (c-eq (natCoe (DSk k Δ₀ (rx k f₀ A₀) σ) (λ c → DSk k Γ₀ A₀ σ (cmS k f₀ σ c)) (λ c → φ k f₀ A₀ σ c)
                                (symᶠ (G.mS-dec σ s)) (φ k g₀ (rx k f₀ A₀) σ (LΘ.dec σ s) q'))
                        (c-co _ _))
                  (c-eq (symᶠ (compT-φ k f₀ g₀ A₀ σ (LΘ.dec σ s) q))
                        (c-trF {S = λ i → CS k Γ₀ i} (λ i c → DSk k Γ₀ A₀ i c) reflᵉ (∘-S k f₀ g₀ σ (LΘ.dec σ s))
                               (φ k (cm∘ k f₀ g₀) A₀ σ (LΘ.dec σ s) q)))))
      pt : (τ : Thᵉ (suc k) (suc m))
         → coeᶠ (apᶠ (λ r → Rfg.GΓ σ S'' r τ) first) (Rfg.φL σ s q τ (ix {suc k} {suc m} {Rfg.QF σ s q} Q τ))
           ≡ᶠ Rf.φL σ S' (Rg.φ₁ σ s q') τ (ix {suc k} {suc m} {Rf.QF σ S' (Rg.φ₁ σ s q')} Q₂ τ)
      pt τ = c-same
        (c-∘ (c-co _ _) (Rfg.φL-c σ s q τ (ix {suc k} {suc m} {Rfg.QF σ s q} Q τ)))
        (c-∘ (Rf.φL-c σ S' (Rg.φ₁ σ s q') τ (ix {suc k} {suc m} {Rf.QF σ S' (Rg.φ₁ σ s q')} Q₂ τ))
             (c-∘ (c-eq (ix-tab {suc k} {suc m} {Rg.GΓ σ S' (Rg.φ₁ σ s q')}
                                (λ τ' → Rg.φL σ s q' τ' (ix {suc k} {suc m} {Rg.QF σ s q'} Q' τ')) τ)
                        (Rg.φL-c σ s q' τ (ix {suc k} {suc m} {Rg.QF σ s q'} Q' τ)))
                  (c-eq (ix-tab {suc k} {suc m} {CS.FB' σ s q'} (λ τ' → CS.cvL σ s q τ' (ix {suc k} {suc m} {CS.FA' σ s q} Q τ')) τ)
                        (CS.cvL-c σ s q τ (ix {suc k} {suc m} {CS.FA' σ s q} Q τ)))))

------------------------------------------------------------------------
-- ≈s rules.

seq-refl : (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw k d} (f : CMap k Δ Γ) → Seq k f f
seq-refl zero    f = record {}
seq-refl (suc k) {Γ = Γ} f = seq-refl k (fstᵉ f) ,ᵉ record
  { mSp = λ σ s → reflᶠ
  ; mLp = λ σ s x → c-same (c-trF {S = λ i → CS k (fstᵉ Γ) i} (λ i c → LvlR.CL (sndᵉ Γ) i c) reflᵉ _ _) (cmk reflᶠ reflᶠ) }

seq-sym : (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw k d} {f g : CMap k Δ Γ} → Seq k f g → Seq k g f
seq-sym zero    h = record {}
seq-sym (suc k) {Γ = Γ} h = seq-sym k (fstᵉ h) ,ᵉ record
  { mSp = λ σ s → symᶠ (LvlEq.mSp (sndᵉ h) σ s)
  ; mLp = λ σ s x → c-same (c-∘ (c-trF {S = λ i → CS k (fstᵉ Γ) i} (λ i c → LvlR.CL (sndᵉ Γ) i c) reflᵉ _ _)
                                (c-eq (symᶠ (LvlEq.mLp (sndᵉ h) σ s x))
                                      (c-trF {S = λ i → CS k (fstᵉ Γ) i} (λ i c → LvlR.CL (sndᵉ Γ) i c) reflᵉ _ _)))
                           (cmk reflᶠ reflᶠ) }

seq-trans : (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw k d} {f g h : CMap k Δ Γ} → Seq k f g → Seq k g h → Seq k f h
seq-trans zero    e e' = record {}
seq-trans (suc k) {Γ = Γ} e e' = seq-trans k (fstᵉ e) (fstᵉ e') ,ᵉ record
  { mSp = λ σ s → LvlEq.mSp (sndᵉ e) σ s ∙ᶠ LvlEq.mSp (sndᵉ e') σ s
  ; mLp = λ σ s x → c-same (c-trF {S = λ i → CS k (fstᵉ Γ) i} (λ i c → LvlR.CL (sndᵉ Γ) i c) reflᵉ _ _)
                           (c-∘ (c-eq (symᶠ (LvlEq.mLp (sndᵉ e') σ s x))
                                      (c-trF {S = λ i → CS k (fstᵉ Γ) i} (λ i c → LvlR.CL (sndᵉ Γ) i c) reflᵉ _ _))
                                (c-eq (symᶠ (LvlEq.mLp (sndᵉ e) σ s x))
                                      (c-trF {S = λ i → CS k (fstᵉ Γ) i} (λ i c → LvlR.CL (sndᵉ Γ) i c) reflᵉ _ _))) }

id∘ : (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw k d} (f : CMap k Δ Γ) → Seq k (cm∘ k (idm k Γ) f) f
id∘ zero    f = record {}
id∘ (suc k) {Γ = Γ} f = id∘ k (fstᵉ f) ,ᵉ record
  { mSp = λ σ s → reflᶠ
  ; mLp = λ σ s x → c-same (c-∘ (c-trF {S = λ i → CS k (fstᵉ Γ) i} (λ i c → LvlR.CL (sndᵉ Γ) i c) reflᵉ _ _)
                                (c-∘ (∘Lc k (idm (suc k) Γ) f σ s x)
                                     (idLc k Γ σ (cmS k (fstᵉ f) σ s) (LvlM.mL (sndᵉ f) σ s x))))
                           (cmk reflᶠ reflᶠ) }

∘id : (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw k d} (f : CMap k Δ Γ) → Seq k (cm∘ k f (idm k Δ)) f
∘id zero    f = record {}
∘id (suc k) {Δ = Δ} {Γ} f = ∘id k (fstᵉ f) ,ᵉ record
  { mSp = λ σ s → reflᶠ
  ; mLp = λ σ s x → c-same (c-∘ (c-trF {S = λ i → CS k (fstᵉ Γ) i} (λ i c → LvlR.CL (sndᵉ Γ) i c) reflᵉ _ _)
                                (c-∘ (∘Lc k f (idm (suc k) Δ) σ s x)
                                     (c-inv (c-eq (apᶠ (LvlM.mL (sndᵉ f) σ s) (symᶠ (idL-tr k Δ σ s x)))
                                                  (c-app {S = λ i → CS k (fstᵉ Δ) i} (λ i c → LvlR.CL (sndᵉ Δ) i c)
                                                         (λ i c → LvlR.CL (sndᵉ Γ) i (cmS k (fstᵉ f) i c))
                                                         (LvlM.mL (sndᵉ f) σ) (id-S k (fstᵉ Δ) σ s) (idL k Δ σ s x))))))
                           (cmk reflᶠ reflᶠ) }

∘assoc : (k : ℕᵉ) {d : ℕᵉ} {Ξ Θ Δ Γ : CTw k d} (f : CMap k Δ Γ) (g : CMap k Θ Δ) (h : CMap k Ξ Θ)
       → Seq k (cm∘ k (cm∘ k f g) h) (cm∘ k f (cm∘ k g h))
∘assoc zero    f g h = record {}
∘assoc (suc k) {Ξ = Ξ} {Θ} {Δ} {Γ} f g h = ∘assoc k (fstᵉ f) (fstᵉ g) (fstᵉ h) ,ᵉ record
  { mSp = λ σ s → reflᶠ
  ; mLp = λ σ s x →
      c-same (c-∘ (c-trF {S = λ i → CS k (fstᵉ Γ) i} (λ i c → LvlR.CL (sndᵉ Γ) i c) reflᵉ _ _)
                  (c-∘ (∘Lc k (cm∘ (suc k) f g) h σ s x)
                       (∘Lc k f g σ (cmS k (fstᵉ h) σ s) (LvlM.mL (sndᵉ h) σ s x))))
             (c-∘ (∘Lc k f (cm∘ (suc k) g h) σ s x)
                  (c-inv (c-eq (apᶠ (LvlM.mL (sndᵉ f) σ (cmS k (fstᵉ g) σ (cmS k (fstᵉ h) σ s))) (symᶠ (∘L-tr k g h σ s x)))
                               (c-app {S = λ i → CS k (fstᵉ Δ) i} (λ i c → LvlR.CL (sndᵉ Δ) i c)
                                      (λ i c → LvlR.CL (sndᵉ Γ) i (cmS k (fstᵉ f) i c))
                                      (LvlM.mL (sndᵉ f) σ) (∘-S k (fstᵉ g) (fstᵉ h) σ s) (∘L k g h σ s x))))) }
