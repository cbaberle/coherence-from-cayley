{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- The β- and η-rules for λ-abstraction, over types and over objects.
--
-- The rules over objects are the instances at O [!].
--
--   appLam, βL     unlam (lam t)'s label at a pair is appD of lam t's
--                  curried label, a coercion of t's label (appD-cur);
--                  βL reads the extended closure by cases (as unlamL);
--   unlam-lam      β : unlam (lam t) ≈t t, one c-same per label;
--   curTh-app, curD-app
--                  the converse of appTh-cur / appD-cur, by the same
--                  recursion: curD (appD f) = f;
--   curThV-app, curThW-app
--                  the same over the hybrid curried products (Model.Pi's
--                  Vw): reflᶠ at v23 (η), curTh-app else; curD-app is
--                  over ΠThW;
--   c-λ, c-curD    a λ (an inner binder, or curD) of pointwise coercions
--                  is a coercion of the λ;
--   lam-unlam      η : lam (unlam t) ≈t t.  lam's label is curD of
--                  coerced labels, the coercions under the binders q and
--                  a; c-curD and c-λ move them out, curD-app closes.
--
-- curD-app, c-λ, and c-curD, and so the η-rule, need function extensionality
-- for the outer equality (Evaluation.OuterFunext.funextᶠ, carried to
-- DependentSide.Tower's outer equality as funextᴺ): they rewrite under
-- curTh's binder, and under λ.  The β-rule does not need it.
------------------------------------------------------------------------

module Cayley.Comparison.Model.Conversions.Step07 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; _≡ᶠ_ ; reflᶠ ; symᶠ ; apᶠ ; coeᶠ ; Thᵉ ; keep ; skip ; _⊙ᵉ_ ; ΠTh)
open import Cayley.Comparison.Model.OuterTransport using (_∙ᶠ_)
open import Cayley.Comparison.Model.OuterSigma using (_,ᵉ_ ; fstᵉ ; sndᵉ)
open import Cayley.Comparison.Model.Contexts
open import Cayley.Comparison.Model.Terms using (ext ; CLΣ ; pairCS ; DSec ; dsk)
open import Cayley.Comparison.Model.Pi using (ΠThD ; appTh ; pairCL ;
                                    Vw ; v23 ; vgen ; vw ; ΠThV ; appThV ; ΠThW ; appThW ; ΠD ; appD ; ΠT ; app∗)
open import Cayley.Comparison.Model.Reindexing using (CoeOf ; cmk ; c-co ; c-∘ ; c-eq ; c-same)
open import Cayley.Comparison.Model.Lambda using (curTh ; curThV ; curThW ; curD ; appD-cur ; lam ; lam-dsk ; unlam ; unlamL ; unlamLp)
open import Cayley.Comparison.Model.Conversions.Relations using (Teq)
open import Cayley.Correctness.Evaluation.OuterFunext using (funextᶠ)
import Cayley.Correctness.Syntax.Base as S

------------------------------------------------------------------------
-- Outer funext for DependentSide.Tower's outer equality.

private
  toS : {ℓ : Level} {A : Set ℓ} {x y : A} → x ≡ᶠ y → S._≡ᶠ_ x y
  toS reflᶠ = S.reflᶠ

  fromS : {ℓ : Level} {A : Set ℓ} {x y : A} → S._≡ᶠ_ x y → x ≡ᶠ y
  fromS S.reflᶠ = reflᶠ

funextᴺ : {ℓ ℓ' : Level} {A : Set ℓ} {B : A → Set ℓ'} {f g : (a : A) → B a} → ((a : A) → f a ≡ᶠ g a) → f ≡ᶠ g
funextᴺ h = fromS (funextᶠ (λ a → toS (h a)))

------------------------------------------------------------------------
-- β.

appLam : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw (suc k) d) (A : DTw (suc k) Γ) (B : DTw (suc k) (ext (suc k) Γ A))
         (t : DSec (suc k) (ext (suc k) Γ A) B) (σ : Thᵉ (suc k) (suc d)) (s : CS k (fstᵉ Γ) σ)
         (q : DSk k (fstᵉ Γ) (fstᵉ A) σ s) (x : LvlR.CL (sndᵉ Γ) σ s) (a : sndᵉ A σ s x q)
       → CoeOf (appD k (fstᵉ Γ) (fstᵉ A) σ s (sndᵉ (lam (suc k) Γ A B t) σ s x) q a)
               (sndᵉ t σ (pairCS k (fstᵉ Γ) (fstᵉ A) σ s q) (pairCL k Γ A σ s q x a))
appLam k Γ A B t σ s q x a = c-eq (apᶠ (λ h → h a) (appD-cur k (fstᵉ Γ) (fstᵉ A) σ s G q)) (c-co _ _)
  where
    G : (q' : DSk k (fstᵉ Γ) (fstᵉ A) σ s) (a' : sndᵉ A σ s x q')
      → sndᵉ B σ (pairCS k (fstᵉ Γ) (fstᵉ A) σ s q') (pairCL k Γ A σ s q' x a')
               (app∗ k (fstᵉ Γ) (fstᵉ A) (fstᵉ B) σ s (dsk k (fstᵉ Γ) (ΠT k (fstᵉ Γ) (fstᵉ A) (fstᵉ B))
                                                         (lam k (fstᵉ Γ) (fstᵉ A) (fstᵉ B) (fstᵉ t)) σ s) q')
    G q' a' = coeᶠ (apᶠ (sndᵉ B σ (pairCS k (fstᵉ Γ) (fstᵉ A) σ s q') (pairCL k Γ A σ s q' x a'))
                        (symᶠ (lam-dsk k (fstᵉ Γ) (fstᵉ A) (fstᵉ B) (fstᵉ t) σ s q')))
                   (sndᵉ t σ (pairCS k (fstᵉ Γ) (fstᵉ A) σ s q') (pairCL k Γ A σ s q' x a'))

βL : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw (suc k) d) (A : DTw (suc k) Γ) (B : DTw (suc k) (ext (suc k) Γ A))
     (t : DSec (suc k) (ext (suc k) Γ A) B) (σ : Thᵉ (suc k) (suc d)) (c : CS k (ext k (fstᵉ Γ) (fstᵉ A)) σ)
     (y : CLΣ k Γ A σ c)
   → CoeOf (unlamL k Γ A B (lam (suc k) Γ A B t) σ c y) (sndᵉ t σ c y)
βL zero    Γ A B t σ c y =
  c-∘ (unlamLp zero Γ A B (lam (suc zero) Γ A B t) σ tt tt (fst y) (snd y)) (appLam zero Γ A B t σ tt tt (fst y) (snd y))
βL (suc k) Γ A B t σ c y =
  c-∘ (unlamLp (suc k) Γ A B (lam (suc (suc k)) Γ A B t) σ (fst c) (snd c) (fst y) (snd y))
      (appLam (suc k) Γ A B t σ (fst c) (snd c) (fst y) (snd y))

unlam-lam : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw k d) (A : DTw k Γ) (B : DTw k (ext k Γ A)) (t : DSec k (ext k Γ A) B)
          → Teq k {Γ = ext k Γ A} {B} (unlam k Γ A B (lam k Γ A B t)) t
unlam-lam zero    Γ A B t = record {}
unlam-lam (suc k) Γ A B t = unlam-lam k (fstᵉ Γ) (fstᵉ A) (fstᵉ B) (fstᵉ t) ,ᵉ
  (λ σ c y → c-same (c-∘ (c-co _ _) (βL k Γ A B t σ c y)) (cmk reflᶠ reflᶠ))

------------------------------------------------------------------------
-- curD (appD f) = f.

curTh-app : {a b : ℕᵉ} {P : Thᵉ a b → Set} {T : ΠTh a b P → Set} (f : ΠThD a b P T)
          → curTh {a} {b} {P} {T} (appTh {a} {b} {P} {T} f) ≡ᶠ f
curTh-app {zero}  {zero}  f = reflᶠ
curTh-app {suc a} {zero}  f = reflᶠ
curTh-app {zero}  {suc b} {P} f = curTh-app {zero} {b} {λ θ → P (skip θ)} f
curTh-app {suc a} {suc b} {P} {T} f =
     apᶠ (curTh {a} {b} {λ θ → P (keep θ)} {λ x → ΠThD (suc a) b (λ θ → P (skip θ)) (λ y → T (x , y))})
         (funextᴺ (λ x → curTh-app {suc a} {b} {λ θ → P (skip θ)} {λ y → T (x , y)}
                            (appTh {a} {b} {λ θ → P (keep θ)} {λ x' → ΠThD (suc a) b (λ θ → P (skip θ)) (λ y → T (x' , y))} f x)))
  ∙ᶠ curTh-app {a} {b} {λ θ → P (keep θ)} {λ x → ΠThD (suc a) b (λ θ → P (skip θ)) (λ y → T (x , y))} f

-- The hybrid curried products (Model.Pi's Vw): at v23 by reflᶠ (η), else
-- by the ΠThD lemma.
curThV-app : {a b : ℕᵉ} (v : Vw a b) {P : Thᵉ a b → Set} {T : ΠTh a b P → Set} (f : ΠThV a b v P T)
           → curThV v {P} {T} (appThV v {P} {T} f) ≡ᶠ f
curThV-app v23        f = reflᶠ
curThV-app (vgen a b) {P} {T} f = curTh-app {a} {b} {P} {T} f

curThW-app : {a b : ℕᵉ} {P : Thᵉ a b → Set} {T : ΠTh a b P → Set} (f : ΠThW a b P T)
           → curThW {a} {b} {P} {T} (appThW {a} {b} {P} {T} f) ≡ᶠ f
curThW-app {a} {b} = curThV-app (vw a b)

curD-app : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw k d) (A : DTw k Γ) {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (s : CS k Γ σ)
           {T : DSk k Γ A σ s → Set} (f : ΠD k Γ A σ s T)
         → curD k Γ A σ s {T} (appD k Γ A σ s {T} f) ≡ᶠ f
curD-app zero    Γ A σ s f = reflᶠ
curD-app (suc k) Γ A {m} σ s {T} f =
     apᶠ (curD k (fstᵉ Γ) (fstᵉ A) σ s₀ {λ q → ΠThW (suc k) (suc m) (FQ q) (λ Q → T (q , Q))})
         (funextᴺ (λ q → curThW-app {suc k} {suc m} {FQ q} {λ Q → T (q , Q)}
                            (appD k (fstᵉ Γ) (fstᵉ A) σ s₀ {λ q' → ΠThW (suc k) (suc m) (FQ q') (λ Q → T (q' , Q))} f q)))
  ∙ᶠ curD-app k (fstᵉ Γ) (fstᵉ A) σ s₀ {λ q → ΠThW (suc k) (suc m) (FQ q) (λ Q → T (q , Q))} f
  where
    s₀ = LvlR.dec (sndᵉ Γ) σ s
    FQ : DSk k (fstᵉ Γ) (fstᵉ A) σ s₀ → Thᵉ (suc k) (suc m) → Set
    FQ q τ = sndᵉ A (σ ⊙ᵉ τ) (res k (fstᵉ Γ) σ τ s₀) (LvlR.lab (sndᵉ Γ) σ s τ) (dres k (fstᵉ Γ) (fstᵉ A) σ τ s₀ q)

------------------------------------------------------------------------
-- Pointwise coercions under a binder.

private
  c-λ′ : {X : Set} {T T' : X → Set} → T ≡ᶠ T' → (g : (x : X) → T x) (g' : (x : X) → T' x)
       → ((x : X) → CoeOf (g' x) (g x)) → CoeOf {(x : X) → T x} {(x : X) → T' x} g' g
  c-λ′ reflᶠ g g' h = cmk reflᶠ (funextᴺ (λ x → c-same (h x) (cmk reflᶠ reflᶠ)))

c-λ : {X : Set} {T T' : X → Set} (g : (x : X) → T x) (g' : (x : X) → T' x)
    → ((x : X) → CoeOf (g' x) (g x)) → CoeOf {(x : X) → T x} {(x : X) → T' x} g' g
c-λ g g' h = c-λ′ (funextᴺ (λ x → CoeOf.cp (h x))) g g' h

c-curD : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw k d) (A : DTw k Γ) {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (s : CS k Γ σ)
         {T T' : DSk k Γ A σ s → Set} (g : (q : DSk k Γ A σ s) → T q) (g' : (q : DSk k Γ A σ s) → T' q)
       → ((q : DSk k Γ A σ s) → CoeOf (g' q) (g q)) → CoeOf (curD k Γ A σ s {T'} g') (curD k Γ A σ s {T} g)
c-curD k Γ A σ s {T} {T'} g g' h = aux (funextᴺ (λ q → CoeOf.cp (h q))) g g' h
  where
    aux : {U U' : DSk k Γ A σ s → Set} → U ≡ᶠ U' → (g : (q : DSk k Γ A σ s) → U q) (g' : (q : DSk k Γ A σ s) → U' q)
        → ((q : DSk k Γ A σ s) → CoeOf (g' q) (g q)) → CoeOf (curD k Γ A σ s {U'} g') (curD k Γ A σ s {U} g)
    aux {U} reflᶠ g g' h = cmk reflᶠ (apᶠ (curD k Γ A σ s {U}) (funextᴺ (λ q → c-same (h q) (cmk reflᶠ reflᶠ))))

------------------------------------------------------------------------
-- η.

lam-unlam : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw k d) (A : DTw k Γ) (B : DTw k (ext k Γ A)) (t : DSec k Γ (ΠT k Γ A B))
          → Teq k {Γ = Γ} {ΠT k Γ A B} (lam k Γ A B (unlam k Γ A B t)) t
lam-unlam zero    Γ A B t = record {}
lam-unlam (suc k) Γ A B t = lam-unlam k (fstᵉ Γ) (fstᵉ A) (fstᵉ B) (fstᵉ t) ,ᵉ
  (λ σ s x → c-same (c-∘ (c-co _ _)
                         (c-∘ (c-curD k (fstᵉ Γ) (fstᵉ A) σ s (λ q → appD k (fstᵉ Γ) (fstᵉ A) σ s (sndᵉ t σ s x) q) _
                                      (λ q → c-λ _ _ (λ a → c-∘ (c-co _ _) (unlamLp k Γ A B t σ s q x a))))
                              (c-eq (curD-app k (fstᵉ Γ) (fstᵉ A) σ s (sndᵉ t σ s x)) (cmk reflᶠ reflᶠ))))
                    (cmk reflᶠ reflᶠ))
