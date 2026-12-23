{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- An object of the model is determined by its value at the first vertex, at
-- every face of positive dimension and every level above that dimension.
--
-- The property used here (FC, in the form FCid) says that restricting a
-- section to any face through the first vertex loses nothing.  The first
-- half of the module is about any type in the model: over a face of
-- dimension m, the data at level m + 1 are the lower data and one top label,
-- and the levels above add nothing.
--
-- Generic, for any tower A over any context Γ:
--   Ge, Leq          outer orders on ℕᵉ;
--   ΠTh-contr        ΠTh (suc a) b P is contractible when b ≤ a (a face
--                    has no faces of higher dimension);
--   ΠTh-top-equiv    ΠTh a a P ≃ P (topᵉ a);
--   topT, topT-equiv at an m-face σ, level m+1: the full sections are the
--                    lower part restricted along topᵉ with the top label
--                    (Uniqueness.Step08.top-equiv);
--   FCrec-tr         FCrec along an equivalence of the parameter type
--                    (2-out-of-3 at every cone face).
--
-- The object nerve (module FCO, over Nerve.Uniqueness.FC's data X g gc cmp
-- gid):
--   FCrecφ           FCrec at every level for c := φ (the canonical
--                    sections, Nerve.Uniqueness.FCface);
--   φ-equiv          at a face σ of dimension n+1 and every level
--                    K ≥ n+2, φ K σ γ is an equivalence (its top cone
--                    face is topT ∘ φ; above, units);
--   fcO              hence FCid K (ε K) (O K) σ γ for K ≥ dim σ + 1.
------------------------------------------------------------------------

module Cayley.Comparison.Model.Letters.Uniqueness.Step02 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; _≡ᶠ_ ; Thᵉ ; keep ; skip ; _⊙ᵉ_ ; ⊙ᵉ-assoc ; ΠTh ; ix ; ix-tab)
open import Cayley.Comparison.Model.OuterTransport using (symᵉ ; trᵉ)
open import Cayley.Comparison.Model.OuterSigma using (_,ᵉ_ ; fstᵉ ; sndᵉ)
open import Cayley.Comparison.Model.Contexts
open import Cayley.Comparison.Model.Terms using (ε ; εpt)
open import Cayley.Comparison.Model.Uniqueness.Statement using (inn ; ν₀)
open import Cayley.Comparison.Model.JOnTuples using (topᵉ)
open import Cayley.Comparison.Model.Uniqueness.Step01 using (isEquiv-htpy)
open import Cayley.Comparison.Model.Uniqueness.Step02 using (equiv-∘ ; equiv-cancelˡ ; Σ-equiv)
open import Cayley.Comparison.Model.Uniqueness.Step05 using (cρ' ; FCrec)
open import Cayley.Comparison.Model.Uniqueness.Step06 using (FCid)
open import Cayley.Comparison.Model.Uniqueness.Step08 using (top-equiv)
open import Cayley.Foundations.Equivalences using (Σ-contr-fib)
open import Cayley.Comparison.Model.Nerve.Base using (module Nerve ; module Mv)
open import Cayley.Comparison.Model.Nerve.Uniqueness using (module FC)
open import Cayley.Comparison.Model.Nerve.FaceLemmas using (id-equiv ; Σ-contr)

------------------------------------------------------------------------
-- Orders.

data Leq : ℕᵉ → ℕᵉ → SSet where
  z≤ : {a : ℕᵉ} → Leq zero a
  s≤ : {a b : ℕᵉ} → Leq b a → Leq (suc b) (suc a)

leq-suc : {a b : ℕᵉ} → Leq b a → Leq b (suc a)
leq-suc z≤     = z≤
leq-suc (s≤ l) = s≤ (leq-suc l)

leq-refl : (a : ℕᵉ) → Leq a a
leq-refl zero    = z≤
leq-refl (suc a) = s≤ (leq-refl a)

-- K ≥ m, by steps from m.
data Ge (m : ℕᵉ) : ℕᵉ → SSet where
  ge-refl : Ge m m
  ge-suc  : {K : ℕᵉ} → Ge m K → Ge m (suc K)

ge-leq : {m K : ℕᵉ} → Ge m K → Leq m K
ge-leq {m} ge-refl = leq-refl m
ge-leq (ge-suc g)  = leq-suc (ge-leq g)

------------------------------------------------------------------------
-- ΠTh over thinnings.

ΠTh-contr : {a b : ℕᵉ} (P : Thᵉ (suc a) b → Set) → Leq b a → isContr (ΠTh (suc a) b P)
ΠTh-contr {a}     {zero}  P l      = tt , λ _ → refl
ΠTh-contr {suc a} {suc b} P (s≤ l) =
  Σ-contr (ΠTh-contr (λ θ → P (keep θ)) l) (λ _ → ΠTh-contr (λ θ → P (skip θ)) (leq-suc l))

ΠTh-top-equiv : (a : ℕᵉ) (P : Thᵉ a a → Set) → isEquiv (λ (p : ΠTh a a P) → ix {a} {a} {P} p (topᵉ a))
ΠTh-top-equiv zero    P = id-equiv
ΠTh-top-equiv (suc a) P =
  equiv-∘ fst (λ q → ix {a} {a} {λ θ → P (keep θ)} q (topᵉ a))
          (snd (Σ-contr-fib (λ _ → ΠTh-contr (λ θ → P (skip θ)) (leq-refl a))))
          (ΠTh-top-equiv a (λ θ → P (keep θ)))

-- 2-out-of-3, on the right.
equiv-cancelʳ : {A B C : Set} (f : A → B) (g : B → C) → isEquiv f → isEquiv (λ a → g (f a)) → isEquiv g
equiv-cancelʳ f g ef egf =
  isEquiv-htpy g (λ b → g (f (inv (f , ef) b))) (λ b → ap g (sym (inv-ε (f , ef) b)))
               (equiv-∘ (inv (f , ef)) (λ a → g (f a)) (snd (≃-sym (f , ef))) egf)

------------------------------------------------------------------------
-- Generic: the top layer, cone faces above the dimension, transfer.

module _ (m : ℕᵉ) {d : ℕᵉ} (Γ : CTw (suc m) d) (A : DTw (suc m) Γ) (σ : Thᵉ (suc m) (suc d)) (γ : CS (suc m) Γ σ) where

  private
    s = LvlR.dec (sndᵉ Γ) σ γ
    top = topᵉ (suc m)
    F : DSk m (fstᵉ Γ) (fstᵉ A) σ s → Thᵉ (suc m) (suc m) → Set
    F q τ = sndᵉ A (σ ⊙ᵉ τ) (res m (fstᵉ Γ) σ τ s) (LvlR.lab (sndᵉ Γ) σ γ τ) (dres m (fstᵉ Γ) (fstᵉ A) σ τ s q)

  topT : DSk (suc m) Γ A σ γ
       → Σ (DSk m (fstᵉ Γ) (fstᵉ A) (σ ⊙ᵉ top) (res m (fstᵉ Γ) σ top s))
           (sndᵉ A (σ ⊙ᵉ top) (res m (fstᵉ Γ) σ top s) (LvlR.lab (sndᵉ Γ) σ γ top))
  topT w = dres m (fstᵉ Γ) (fstᵉ A) σ top s (fst w) , ix {suc m} {suc m} {F (fst w)} (snd w) top

  topT-equiv : isEquiv topT
  topT-equiv =
    equiv-∘ (λ w → fst w , ix {suc m} {suc m} {F (fst w)} (snd w) top) (λ z → dres m (fstᵉ Γ) (fstᵉ A) σ top s (fst z) , snd z)
            (Σ-equiv (λ q → q) (λ q p → ix {suc m} {suc m} {F q} p top) id-equiv (λ q → ΠTh-top-equiv (suc m) (F q)))
            (Σ-equiv (dres m (fstᵉ Γ) (fstᵉ A) σ top s) (λ q z → z) (top-equiv m (fstᵉ Γ) (fstᵉ A) σ s) (λ q → id-equiv))

FCrec-tr : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw k d) (A : DTw k Γ) {n : ℕᵉ} (σ : Thᵉ (suc (suc n)) (suc d)) (γ : CS k Γ σ)
           {X Y : Set} (h : X → Y) → isEquiv h → (c : Y → DSk k Γ A σ γ)
         → FCrec k Γ A σ γ X (λ x → c (h x)) → FCrec k Γ A σ γ Y c
FCrec-tr zero    Γ A σ γ h he c f = f
FCrec-tr (suc k) Γ A σ γ {X} {Y} h he c f =
     FCrec-tr k (fstᵉ Γ) (fstᵉ A) σ (LvlR.dec (sndᵉ Γ) σ γ) h he (λ y → fst (c y)) (fstᵉ f)
  ,ᵉ λ τ₁ → equiv-cancelʳ h (cρ' k Γ A σ γ Y c τ₁) he (sndᵉ f τ₁)

------------------------------------------------------------------------
-- FC of the object nerve.

module FCO {d : ℕᵉ} (X : Thᵉ (suc zero) (suc d) → Set)
           (g : {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (v : Thᵉ (suc zero) (suc m)) → X (σ ⊙ᵉ ν₀ m) → X (σ ⊙ᵉ v))
           (gc : {m l : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (τ : Thᵉ (suc l) (suc m)) (v : Thᵉ (suc zero) (suc l))
                 (x : X (σ ⊙ᵉ ν₀ m))
               → trᵉ X (symᵉ (⊙ᵉ-assoc σ τ v)) (g σ (τ ⊙ᵉ v) x)
                 ≡ᶠ g (σ ⊙ᵉ τ) v (trᵉ X (symᵉ (⊙ᵉ-assoc σ τ (ν₀ l))) (g σ (τ ⊙ᵉ ν₀ l) x)))
           (cmp : Mv.CmpTy X g)
           (gid : {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (x : X (σ ⊙ᵉ ν₀ m)) → g σ (ν₀ m) x ≡ᶠ x) where

  open Nerve X g gc cmp
  open FC X g gc cmp gid using (FCface)

  -- FCrec at the canonical sections.
  FCrecφ : (K : ℕᵉ) {n : ℕᵉ} (σ : Thᵉ (suc (suc n)) (suc d)) (γ : CS K (ε K {d}) σ)
         → FCrec K (ε K) (O K) σ γ (X (σ ⊙ᵉ ν₀ (suc n))) (φ K σ γ)
  FCrecφ zero    σ γ = record {}
  FCrecφ (suc k) {n} σ γ =
       FCrecφ k σ (εpt k σ)
    ,ᵉ λ τ₁ → isEquiv-htpy (cρ' k (ε (suc k)) (O (suc k)) σ γ (X (σ ⊙ᵉ ν₀ (suc n))) (φ (suc k) σ γ) τ₁) _
                (λ x → ap (λ z → (dres k (ε k) (O k) σ (keep τ₁) (εpt k σ) (φ k σ (εpt k σ) x) , z))
                          (inn (ix-tab {P = λ t → Lab k (σ ⊙ᵉ keep t) (res k (ε k) σ (keep t) (εpt k σ)) tt
                                                      (dres k (ε k) (O k) σ (keep t) (εpt k σ) (φ k σ (εpt k σ) x))}
                                       (λ θ → can k σ (keep θ) x) τ₁)))
                (FCface k σ τ₁)

  -- φ is an equivalence at and above the face's own level.
  φ-equiv : (K : ℕᵉ) {n : ℕᵉ} (σ : Thᵉ (suc (suc n)) (suc d)) (γ : CS (suc K) (ε (suc K) {d}) σ) → Ge (suc n) K
          → isEquiv (φ (suc K) σ γ)
  φ-equiv K {n} σ γ ge-refl =
    equiv-cancelˡ (φ (suc K) σ γ) (topT (suc n) (ε (suc (suc n))) (O (suc (suc n))) σ γ)
                  (topT-equiv (suc n) (ε (suc (suc n))) (O (suc (suc n))) σ γ)
                  (sndᵉ (FCrecφ (suc (suc n)) σ γ) (topᵉ (suc n)))
  φ-equiv (suc K) {n} σ γ (ge-suc g) =
    equiv-cancelˡ (φ (suc (suc K)) σ γ) fst
                  (snd (Σ-contr-fib (λ q → ΠTh-contr _ (s≤ (ge-leq g)))))
                  (φ-equiv K σ (εpt (suc K) σ) g)

  -- FC of O in the form FCid, at every level K ≥ dim σ + 1.
  fcO : (K : ℕᵉ) {n : ℕᵉ} (σ : Thᵉ (suc (suc n)) (suc d)) (γ : CS (suc K) (ε (suc K) {d}) σ) → Ge (suc n) K
      → FCid (suc K) (ε (suc K)) (O (suc K)) σ γ
  fcO K σ γ ge = FCrec-tr (suc K) (ε (suc K)) (O (suc K)) σ γ (φ (suc K) σ γ) (φ-equiv K σ γ ge) (λ w → w) (FCrecφ (suc K) σ γ)
