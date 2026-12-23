{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- λ-abstraction and its inverse respect conversion of terms, over types and
-- over objects.
--
-- The rules over objects are the instances at O [!].
--
--   appTeq         appD of related Π-labels: the second is the first
--                  coerced along teq-dsk, so appDcoe applies;
--   unlamCL        unlam's labels of related terms, by cases on the
--                  level (as unlamL reads the extended closure);
--   unlamC, lamC   unlamC : t ≈t t′ → unlam t ≈t unlam t′ (no funext);
--                  lamC : t ≈t t′ → lam t ≈t lam t′, by c-curD and c-λ
--                  (Conversions.Step07, Evaluation.OuterFunext.funextᶠ).
------------------------------------------------------------------------

module Cayley.Comparison.Model.Conversions.Step28 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; symᶠ ; apᶠ ; Thᵉ)
open import Cayley.Comparison.Model.OuterSigma using (_,ᵉ_ ; fstᵉ ; sndᵉ)
open import Cayley.Comparison.Model.Contexts
open import Cayley.Comparison.Model.Terms using (ext ; CLΣ ; pairCS ; DSec ; dsk)
open import Cayley.Comparison.Model.Pi using (appD ; pairCL ; ΠT ; ΠF ; app∗)
open import Cayley.Comparison.Model.Reindexing using (CoeOf ; c-co ; c-∘ ; c-eq ; c-inv ; c-same)
open import Cayley.Comparison.Model.Lambda using (appDcoe ; lam ; unlam ; unlamL ; unlamLp)
open import Cayley.Comparison.Model.Conversions.Relations using (Teq ; teq-dsk)
open import Cayley.Comparison.Model.Conversions.Step05 using (teqL)
open import Cayley.Comparison.Model.Conversions.Step07 using (c-λ ; c-curD)

appTeq : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw (suc k) d) (A : DTw (suc k) Γ) (B : DTw (suc k) (ext (suc k) Γ A))
         {t t' : DSec (suc k) Γ (ΠT (suc k) Γ A B)} (h : Teq (suc k) {Γ = Γ} {ΠT (suc k) Γ A B} t t')
         (σ : Thᵉ (suc k) (suc d)) (s : CS k (fstᵉ Γ) σ) (q : DSk k (fstᵉ Γ) (fstᵉ A) σ s)
         (x : LvlR.CL (sndᵉ Γ) σ s) (a : sndᵉ A σ s x q)
       → CoeOf (appD k (fstᵉ Γ) (fstᵉ A) σ s (sndᵉ t' σ s x) q a) (appD k (fstᵉ Γ) (fstᵉ A) σ s (sndᵉ t σ s x) q a)
appTeq k Γ A B {t} {t'} h σ s q x a =
  c-eq (apᶠ (λ (F : ΠF k Γ A B σ s x (dsk k (fstᵉ Γ) (ΠT k (fstᵉ Γ) (fstᵉ A) (fstᵉ B)) (fstᵉ t') σ s))
               → appD k (fstᵉ Γ) (fstᵉ A) σ s F q a)
            (symᶠ (sndᵉ h σ s x)))
       (appDcoe k (fstᵉ Γ) (fstᵉ A) σ s (λ q' → sndᵉ A σ s x q')
                (λ f q' a' → sndᵉ B σ (pairCS k (fstᵉ Γ) (fstᵉ A) σ s q') (pairCL k Γ A σ s q' x a')
                                    (app∗ k (fstᵉ Γ) (fstᵉ A) (fstᵉ B) σ s f q'))
                (teq-dsk k (fstᵉ h) σ s) (sndᵉ t σ s x) q a)

unlamCL : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw (suc k) d) (A : DTw (suc k) Γ) (B : DTw (suc k) (ext (suc k) Γ A))
          {t t' : DSec (suc k) Γ (ΠT (suc k) Γ A B)} (h : Teq (suc k) {Γ = Γ} {ΠT (suc k) Γ A B} t t')
          (σ : Thᵉ (suc k) (suc d)) (c : CS k (ext k (fstᵉ Γ) (fstᵉ A)) σ) (y : CLΣ k Γ A σ c)
        → CoeOf (unlamL k Γ A B t' σ c y) (unlamL k Γ A B t σ c y)
unlamCL zero    Γ A B {t} {t'} h σ c y =
  c-∘ (unlamLp zero Γ A B t' σ tt tt (fst y) (snd y))
      (c-∘ (appTeq zero Γ A B h σ tt tt (fst y) (snd y)) (c-inv (unlamLp zero Γ A B t σ tt tt (fst y) (snd y))))
unlamCL (suc k) Γ A B {t} {t'} h σ c y =
  c-∘ (unlamLp (suc k) Γ A B t' σ (fst c) (snd c) (fst y) (snd y))
      (c-∘ (appTeq (suc k) Γ A B h σ (fst c) (snd c) (fst y) (snd y))
           (c-inv (unlamLp (suc k) Γ A B t σ (fst c) (snd c) (fst y) (snd y))))

unlamC : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw k d) (A : DTw k Γ) (B : DTw k (ext k Γ A)) {t t' : DSec k Γ (ΠT k Γ A B)}
       → Teq k {Γ = Γ} {ΠT k Γ A B} t t' → Teq k {Γ = ext k Γ A} {B} (unlam k Γ A B t) (unlam k Γ A B t')
unlamC zero    Γ A B h = record {}
unlamC (suc k) Γ A B h = unlamC k (fstᵉ Γ) (fstᵉ A) (fstᵉ B) (fstᵉ h) ,ᵉ
  (λ σ c y → c-same (c-co _ _) (unlamCL k Γ A B h σ c y))

lamC : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw k d) (A : DTw k Γ) (B : DTw k (ext k Γ A)) {t t' : DSec k (ext k Γ A) B}
     → Teq k {Γ = ext k Γ A} {B} t t' → Teq k {Γ = Γ} {ΠT k Γ A B} (lam k Γ A B t) (lam k Γ A B t')
lamC zero    Γ A B h = record {}
lamC (suc k) Γ A B {t} {t'} h = lamC k (fstᵉ Γ) (fstᵉ A) (fstᵉ B) (fstᵉ h) ,ᵉ
  (λ σ s x → c-same (c-co _ _)
                    (c-curD k (fstᵉ Γ) (fstᵉ A) σ s _ _
                            (λ q → c-λ _ _ (λ a → c-∘ (c-co _ _)
                                                       (c-∘ (teqL k {Γ = ext (suc k) Γ A} {B} {t} {t'} h σ
                                                                  (pairCS k (fstᵉ Γ) (fstᵉ A) σ s q) (pairCL k Γ A σ s q x a))
                                                            (c-inv (c-co _ _)))))))
