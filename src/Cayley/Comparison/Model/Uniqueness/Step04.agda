{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- At the faces through the first vertex, a function is a family, indexed by
-- the argument's value there, of values of the codomain.
--
-- This is the main step for uniqueness at Π-types: it turns a function on
-- whole boundaries into a function of one value.
--
-- At a face σ (dimension ≥ 1) over a closure γ of Γ, the level-k layer
-- of a Π A B skeleton splits judgmentally (ΠTh's keep/skip order) into
-- its cone part (the k-faces through σ's first vertex, keep τ₁) and its
-- base part (skip τ₁).  Given any X with c : X → Sec_σ(A)(γ) (the
-- inverse of FC at σ, in use), the cone part of app∗ (f , F) (c x) at
-- keep τ₁ is
--     trG (…) (appD (F at keep τ₁) (c x restricted to keep τ₁)),
-- so it depends only on F's cone part and on c x's restriction to the
-- face.  Hence (coneΠ-equiv):
--
--   if, at every cone face keep τ₁, x ↦ c x restricted to it (as its
--   lower skeleton and label, FCΠ) is an equivalence, then
--     F ↦ (λ x → cone part of app∗ (f , F) (c x))
--   is an equivalence from Π A B's cone layer over f to the product over
--   x of B's cone layers over the app∗ boundaries.
--
-- This re-indexes the curried labels of Π at every cone face by the value x,
-- coherently with app∗ and with restriction (through FCΠ), at variable faces
-- and level.
--
-- Generic: appTh-equiv, appD-equiv (currying over tuples and dependent
-- skeleta), appThV-equiv / appThW-equiv (over the hybrid curried
-- products of Model.Pi: at v23 a reordering of three binders, inverse
-- by reflᶠ), mapswap-equiv (a tuple of functions as a function of tuples).
------------------------------------------------------------------------

module Cayley.Comparison.Model.Uniqueness.Step04 where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences using (Π-fib ; Π-base)
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; reflᵉ ; Thᵉ ; keep ; skip ; _⊙ᵉ_ ; ΠTh ; ix ; tab)
open import Cayley.Comparison.Model.OuterTransport using (trG)
open import Cayley.Comparison.Model.OuterSigma using (fstᵉ ; sndᵉ)
open import Cayley.Comparison.Model.Contexts
open import Cayley.Comparison.Model.Terms using (ext ; CLΣ ; pairCS ; labΣ)
open import Cayley.Comparison.Model.Pi using (ΠThD ; appTh ; rp ; labeq ; Vw ; v23 ; vgen ; vw ; appThV ; ΠThW ; appThW ; appD ; ΠT ; ΠF ; app∗ ; app∗-nat)
open import Cayley.Comparison.Model.Uniqueness.Step02 using (equiv-∘ ; ×-equiv ; trG-equiv)

------------------------------------------------------------------------
-- Currying.

uncurry-equiv : {A : Set} {B : A → Set} {T : Σ A B → Set}
              → isEquiv (λ (g : (a : A) (b : B a) → T (a , b)) (z : Σ A B) → g (fst z) (snd z))
uncurry-equiv = qinv→isEquiv (λ h a b → h (a , b)) (λ _ → refl) (λ _ → refl)

appTh-equiv : {a b : ℕᵉ} {P : Thᵉ a b → Set} {T : ΠTh a b P → Set} → isEquiv (appTh {a} {b} {P} {T})
appTh-equiv {zero}  {zero}  = qinv→isEquiv (λ g → g) (λ _ → refl) (λ _ → refl)
appTh-equiv {suc a} {zero}  = qinv→isEquiv (λ g → g tt) (λ _ → refl) (λ _ → refl)
appTh-equiv {zero}  {suc b} {P} {T} = appTh-equiv {zero} {b} {λ θ → P (skip θ)} {T}
appTh-equiv {suc a} {suc b} {P} {T} =
  equiv-∘ (λ f → λ x y → appTh {suc a} {b} {λ θ → P (skip θ)} {λ y' → T (x , y')}
                           (appTh {a} {b} {λ θ → P (keep θ)} {λ x' → ΠThD (suc a) b (λ θ → P (skip θ)) (λ y' → T (x' , y'))} f x) y)
          (λ g z → g (fst z) (snd z))
          (equiv-∘ (appTh {a} {b} {λ θ → P (keep θ)} {λ x' → ΠThD (suc a) b (λ θ → P (skip θ)) (λ y' → T (x' , y'))})
                   (λ g x → appTh {suc a} {b} {λ θ → P (skip θ)} {λ y' → T (x , y')} (g x))
                   (appTh-equiv {a} {b} {λ θ → P (keep θ)} {λ x' → ΠThD (suc a) b (λ θ → P (skip θ)) (λ y' → T (x' , y'))})
                   (snd (Π-fib (λ x → appTh {suc a} {b} {λ θ → P (skip θ)} {λ y' → T (x , y')}
                                    , appTh-equiv {suc a} {b} {λ θ → P (skip θ)} {λ y' → T (x , y')}))))
          uncurry-equiv

-- The hybrid curried products: at v23 a reordering of three binders.
appThV-equiv : {a b : ℕᵉ} (v : Vw a b) {P : Thᵉ a b → Set} {T : ΠTh a b P → Set} → isEquiv (appThV v {P} {T})
appThV-equiv v23 = qinv→isEquiv (λ h x01 x12 x02 → h ((x01 , (x02 , tt)) , ((x12 , tt) , (tt , tt)))) (λ _ → refl) (λ _ → refl)
appThV-equiv (vgen a b) {P} {T} = appTh-equiv {a} {b} {P} {T}

appThW-equiv : {a b : ℕᵉ} {P : Thᵉ a b → Set} {T : ΠTh a b P → Set} → isEquiv (appThW {a} {b} {P} {T})
appThW-equiv {a} {b} = appThV-equiv (vw a b)

appD-equiv : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw k d) (A : DTw k Γ) {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (s : CS k Γ σ)
             {T : DSk k Γ A σ s → Set} → isEquiv (appD k Γ A σ s {T})
appD-equiv zero    Γ A σ s = qinv→isEquiv (λ g → g tt) (λ _ → refl) (λ _ → refl)
appD-equiv (suc k) Γ A {m} σ s {T} =
  equiv-∘ (λ f q Q → appThW {suc k} {suc m} {F q} {λ Q' → T (q , Q')} (appD k (fstᵉ Γ) (fstᵉ A) σ s₀ {Tq} f q) Q)
          (λ g z → g (fst z) (snd z))
          (equiv-∘ (appD k (fstᵉ Γ) (fstᵉ A) σ s₀ {Tq})
                   (λ g q → appThW {suc k} {suc m} {F q} {λ Q' → T (q , Q')} (g q))
                   (appD-equiv k (fstᵉ Γ) (fstᵉ A) σ s₀ {Tq})
                   (snd (Π-fib (λ q → appThW {suc k} {suc m} {F q} {λ Q' → T (q , Q')}
                                    , appThW-equiv {suc k} {suc m} {F q} {λ Q' → T (q , Q')}))))
          uncurry-equiv
  where
    s₀ = LvlR.dec (sndᵉ Γ) σ s
    F : DSk k (fstᵉ Γ) (fstᵉ A) σ s₀ → Thᵉ (suc k) (suc m) → Set
    F q τ = sndᵉ A (σ ⊙ᵉ τ) (res k (fstᵉ Γ) σ τ s₀) (LvlR.lab (sndᵉ Γ) σ s τ) (dres k (fstᵉ Γ) (fstᵉ A) σ τ s₀ q)
    Tq : DSk k (fstᵉ Γ) (fstᵉ A) σ s₀ → Set
    Tq q = ΠThW (suc k) (suc m) (F q) (λ Q' → T (q , Q'))

------------------------------------------------------------------------
-- A tuple of functions as a function of tuples.

pair-equiv : {X : Set} {A B : X → Set} → isEquiv (λ (uv : ((x : X) → A x) × ((x : X) → B x)) (x : X) → fst uv x , snd uv x)
pair-equiv = qinv→isEquiv (λ w → (λ x → fst (w x)) , (λ x → snd (w x))) (λ _ → refl) (λ _ → refl)

mapswap-equiv : {a b : ℕᵉ} {X : Set} {F : Thᵉ a b → Set} {G : Thᵉ a b → X → Set}
                (h : (θ : Thᵉ a b) (x : X) → F θ → G θ x) → ((θ : Thᵉ a b) → isEquiv (λ y x → h θ x y))
              → isEquiv (λ (Q : ΠTh a b F) (x : X) → tab {a} {b} {λ θ → G θ x} (λ θ → h θ x (ix {a} {b} {F} Q θ)))
mapswap-equiv {zero}  {zero}  h e = e _
mapswap-equiv {suc a} {zero}  h e = qinv→isEquiv (λ _ → tt) (λ _ → refl) (λ _ → refl)
mapswap-equiv {zero}  {suc b} h e = mapswap-equiv {zero} {b} (λ θ → h (skip θ)) (λ θ → e (skip θ))
mapswap-equiv {suc a} {suc b} {X} {F} {G} h e =
  equiv-∘ _ (λ uv x → fst uv x , snd uv x)
          (×-equiv _ _ (mapswap-equiv {a} {b} (λ θ → h (keep θ)) (λ θ → e (keep θ)))
                       (mapswap-equiv {suc a} {b} (λ θ → h (skip θ)) (λ θ → e (skip θ))))
          (pair-equiv {X} {λ x → ΠTh a b (λ θ → G (keep θ) x)} {λ x → ΠTh (suc a) b (λ θ → G (skip θ) x)})

------------------------------------------------------------------------
-- The cone layer of Π.

module ConeΠ (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw (suc k) d) (A : DTw (suc k) Γ) (B : DTw (suc k) (ext (suc k) Γ A))
             {n : ℕᵉ} (σ : Thᵉ (suc (suc n)) (suc d)) (γ : CS (suc k) Γ σ)
             (X : Set) (c : X → DSk (suc k) Γ A σ γ) where

  Γ₀ = fstᵉ Γ
  A₀ = fstᵉ A
  B₀ = fstᵉ B
  Π₀ = ΠT k Γ₀ A₀ B₀
  γ₀ = LvlR.dec (sndᵉ Γ) σ γ

  -- A's sections at a cone face, as lower skeleton and label.
  ASec : Thᵉ k (suc n) → Set
  ASec τ₁ = Σ (DSk k Γ₀ A₀ (σ ⊙ᵉ keep τ₁) (res k Γ₀ σ (keep τ₁) γ₀))
              (sndᵉ A (σ ⊙ᵉ keep τ₁) (res k Γ₀ σ (keep τ₁) γ₀) (LvlR.lab (sndᵉ Γ) σ γ (keep τ₁)))

  cρ : (τ₁ : Thᵉ k (suc n)) → X → ASec τ₁
  cρ τ₁ x = dres k Γ₀ A₀ σ (keep τ₁) γ₀ (fst (c x))
          , ix {k} {suc n} {λ t → sndᵉ A (σ ⊙ᵉ keep t) (res k Γ₀ σ (keep t) γ₀) (LvlR.lab (sndᵉ Γ) σ γ (keep t))
                                        (dres k Γ₀ A₀ σ (keep t) γ₀ (fst (c x)))}
               (fst (snd (c x))) τ₁

  -- FC at the cone faces, through c.
  FCΠ : SSet
  FCΠ = (τ₁ : Thᵉ k (suc n)) → isEquiv (cρ τ₁)

  module _ (f : DSk k Γ₀ Π₀ σ γ₀) where

    -- Π's cone layer over f.
    CΠ : Thᵉ k (suc n) → Set
    CΠ τ₁ = ΠF k Γ A B (σ ⊙ᵉ keep τ₁) (res k Γ₀ σ (keep τ₁) γ₀) (LvlR.lab (sndᵉ Γ) σ γ (keep τ₁))
               (dres k Γ₀ Π₀ σ (keep τ₁) γ₀ f)

    -- B's cone layer over (γ , c x), at the app∗ boundary.
    CB : Thᵉ k (suc n) → X → Set
    CB τ₁ x = sndᵉ B (σ ⊙ᵉ keep τ₁)
                (res k (ext k Γ₀ A₀) σ (keep τ₁) (pairCS k Γ₀ A₀ σ γ₀ (fst (c x))))
                (labΣ k Γ A σ (γ , c x) (keep τ₁))
                (dres k (ext k Γ₀ A₀) B₀ σ (keep τ₁) (pairCS k Γ₀ A₀ σ γ₀ (fst (c x)))
                      (app∗ k Γ₀ A₀ B₀ σ γ₀ f (fst (c x))))

    -- The cone label of app∗ (f , F) (c x) at keep τ₁.
    hc : (τ₁ : Thᵉ k (suc n)) (x : X) → CΠ τ₁ → CB τ₁ x
    hc τ₁ x F =
      trG {S = λ i → CS k (ext k Γ₀ A₀) i} {T = λ i c' → CLΣ k Γ A i c'}
          {U = λ i c' → DSk k (ext k Γ₀ A₀) B₀ i c'} (sndᵉ B) reflᵉ
          (rp k Γ₀ A₀ σ (keep τ₁) γ₀ (fst (c x))) (labeq k Γ A σ (keep τ₁) γ (fst (c x)) (snd (c x)))
          (app∗-nat k Γ₀ A₀ B₀ σ (keep τ₁) γ₀ f (fst (c x)))
          (appD k Γ₀ A₀ (σ ⊙ᵉ keep τ₁) (res k Γ₀ σ (keep τ₁) γ₀) F (fst (cρ τ₁ x)) (snd (cρ τ₁ x)))

    coneΠ : ΠTh k (suc n) CΠ → (x : X) → ΠTh k (suc n) (λ τ₁ → CB τ₁ x)
    coneΠ F x = tab {k} {suc n} {λ τ₁ → CB τ₁ x} (λ τ₁ → hc τ₁ x (ix {k} {suc n} {CΠ} F τ₁))

    -- One cone face.
    face-equiv : FCΠ → (τ₁ : Thᵉ k (suc n)) → isEquiv (λ (F : CΠ τ₁) (x : X) → hc τ₁ x F)
    face-equiv fc τ₁ =
      equiv-∘ (λ F x → appD k Γ₀ A₀ (σ ⊙ᵉ keep τ₁) (res k Γ₀ σ (keep τ₁) γ₀) F (fst (cρ τ₁ x)) (snd (cρ τ₁ x)))
              (λ g x → trG {S = λ i → CS k (ext k Γ₀ A₀) i} {T = λ i c' → CLΣ k Γ A i c'}
                           {U = λ i c' → DSk k (ext k Γ₀ A₀) B₀ i c'} (sndᵉ B) reflᵉ
                           (rp k Γ₀ A₀ σ (keep τ₁) γ₀ (fst (c x))) (labeq k Γ A σ (keep τ₁) γ (fst (c x)) (snd (c x)))
                           (app∗-nat k Γ₀ A₀ B₀ σ (keep τ₁) γ₀ f (fst (c x))) (g x))
              (equiv-∘ (λ F z → appD k Γ₀ A₀ (σ ⊙ᵉ keep τ₁) (res k Γ₀ σ (keep τ₁) γ₀) F (fst z) (snd z))
                       (λ g x → g (cρ τ₁ x))
                       (equiv-∘ (appD k Γ₀ A₀ (σ ⊙ᵉ keep τ₁) (res k Γ₀ σ (keep τ₁) γ₀)) (λ g z → g (fst z) (snd z))
                                (appD-equiv k Γ₀ A₀ (σ ⊙ᵉ keep τ₁) (res k Γ₀ σ (keep τ₁) γ₀)) uncurry-equiv)
                       (snd (Π-base (cρ τ₁ , fc τ₁) _)))
              (snd (Π-fib (λ x → _ , trG-equiv {S = λ i → CS k (ext k Γ₀ A₀) i} {T = λ i c' → CLΣ k Γ A i c'}
                                                {U = λ i c' → DSk k (ext k Γ₀ A₀) B₀ i c'} (sndᵉ B)
                                                (rp k Γ₀ A₀ σ (keep τ₁) γ₀ (fst (c x)))
                                                (labeq k Γ A σ (keep τ₁) γ (fst (c x)) (snd (c x)))
                                                (app∗-nat k Γ₀ A₀ B₀ σ (keep τ₁) γ₀ f (fst (c x))))))

    coneΠ-equiv : FCΠ → isEquiv coneΠ
    coneΠ-equiv fc = mapswap-equiv {k} {suc n} {X} {CΠ} {CB} hc (face-equiv fc)
