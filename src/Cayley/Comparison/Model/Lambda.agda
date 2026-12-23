{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- λ-abstraction in the simplicial model, and its inverse, the application of
-- a function to a variable.
--
--   curTh, curD    currying over a tuple (ΠThD) and over a dependent
--                  skeleton (ΠD), inverse to appTh and appD
--                  (appTh-cur, appD-cur, by the same recursion);
--   curThV, curThW currying over the hybrid curried products (Model.Pi's
--                  Vw): at v23 it builds the tuple from NatTri's order
--                  (01, 12, 02), so appThV-cur is reflᶠ there by η; else
--                  curTh.  curD curries over ΠThW;
--   appDcoe       appD of a function coerced along a path of
--                  boundaries is a coercion of the application;
--   lam k Γ A B t  lam t : Π A B over Γ for t : B over Γ ▷ A.  Its label
--                  at σ over (s , x) is the curried function
--                  q a ↦ t's label at (pairCS s q , pairCL x a), coerced
--                  along lam-dsk: app∗ takes lam t's boundary at s,
--                  applied to q, to t's boundary at the pair (pairᶠ of
--                  lam-dsk one level down, labels by c-same: both sides
--                  coercions of t's label at the restricted pair, by
--                  appDcoe, appD-cur, and c-sec along rp/labeq);
--   unlam k Γ A B t
--                  unlam t : B over Γ ▷ A for t : Π A B.  The label reads
--                  the extended closure by cases (unlamL)
--                  into the one-clause body unlamF: t's label applied
--                  (appD) to the boundary and the label, coerced along
--                  unlam-dsk (the converse boundary lemma, same shape).
-- lamo/unlamo are lam/unlam at O [!] (Model.ClausesObjects).
------------------------------------------------------------------------

module Cayley.Comparison.Model.Lambda where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; reflᵉ ; _≡ᶠ_ ; reflᶠ ; symᶠ ; apᶠ ; coeᶠ ; Thᵉ ; keep ; skip ; _⊙ᵉ_ ; ΠTh ; ix ; ix-tab ; tab-cong)
open import Cayley.Comparison.Model.OuterTransport using (trG ; _∙ᶠ_)
open import Cayley.Comparison.Model.OuterSigma using (_,ᵉ_ ; fstᵉ ; sndᵉ)
open import Cayley.Comparison.Model.OuterPairs using (pairᶠ ; coe-tab)
open import Cayley.Comparison.Model.Contexts
open import Cayley.Comparison.Model.Terms using (ext ; CLΣ ; pairCS ; labΣ ; DSec ; dsk ; dres-dsk)
open import Cayley.Comparison.Model.Pi using (ΠThD ; appTh ; pairCL ; rp ; labeq ;
                                    Vw ; v23 ; vgen ; vw ; ΠThV ; appThV ; ΠThW ; appThW ; ΠD ; appD ; ΠT ; ΠF ; app∗ ; app∗-nat)
open import Cayley.Comparison.Model.Reindexing using (CoeOf ; cmk ; c-co ; c-∘ ; c-eq ; c-same ; c-trG)
open import Cayley.Comparison.Model.BasedPaths using (c-sec ; FA ; xs)

------------------------------------------------------------------------
-- Currying.

curTh : {a b : ℕᵉ} {P : Thᵉ a b → Set} {T : ΠTh a b P → Set} → ((x : ΠTh a b P) → T x) → ΠThD a b P T
curTh {zero}  {zero}  g = λ x → g x
curTh {suc a} {zero}  g = g tt
curTh {zero}  {suc b} {P} g = curTh {zero} {b} {λ θ → P (skip θ)} g
curTh {suc a} {suc b} {P} {T} g =
  curTh {a} {b} {λ θ → P (keep θ)} (λ x → curTh {suc a} {b} {λ θ → P (skip θ)} (λ y → g (x , y)))

appTh-cur : {a b : ℕᵉ} {P : Thᵉ a b → Set} {T : ΠTh a b P → Set} (g : (x : ΠTh a b P) → T x) (x : ΠTh a b P)
          → appTh {a} {b} {P} {T} (curTh {a} {b} {P} {T} g) x ≡ᶠ g x
appTh-cur {zero}  {zero}  g x = reflᶠ
appTh-cur {suc a} {zero}  g x = reflᶠ
appTh-cur {zero}  {suc b} {P} g x = appTh-cur {zero} {b} {λ θ → P (skip θ)} g x
appTh-cur {suc a} {suc b} {P} {T} g (x , y) =
     apᶠ (λ z → appTh {suc a} {b} {λ θ → P (skip θ)} {λ y' → T (x , y')} z y)
         (appTh-cur {a} {b} {λ θ → P (keep θ)}
                    {λ x' → ΠThD (suc a) b (λ θ → P (skip θ)) (λ y' → T (x' , y'))}
                    (λ x' → curTh {suc a} {b} {λ θ → P (skip θ)} (λ y' → g (x' , y'))) x)
  ∙ᶠ appTh-cur {suc a} {b} {λ θ → P (skip θ)} {λ y' → T (x , y')} (λ y' → g (x , y')) y

-- The hybrid curried products (Model.Pi's Vw): at v23 by reflᶠ (η), else
-- by the ΠThD lemma.
curThV : {a b : ℕᵉ} (v : Vw a b) {P : Thᵉ a b → Set} {T : ΠTh a b P → Set} → ((x : ΠTh a b P) → T x) → ΠThV a b v P T
curThV v23        g = λ x01 x12 x02 → g ((x01 , (x02 , tt)) , ((x12 , tt) , (tt , tt)))
curThV (vgen a b) {P} {T} g = curTh {a} {b} {P} {T} g

appThV-cur : {a b : ℕᵉ} (v : Vw a b) {P : Thᵉ a b → Set} {T : ΠTh a b P → Set} (g : (x : ΠTh a b P) → T x) (x : ΠTh a b P)
           → appThV v {P} {T} (curThV v {P} {T} g) x ≡ᶠ g x
appThV-cur v23        g x = reflᶠ
appThV-cur (vgen a b) {P} {T} g x = appTh-cur {a} {b} {P} {T} g x

curThW : {a b : ℕᵉ} {P : Thᵉ a b → Set} {T : ΠTh a b P → Set} → ((x : ΠTh a b P) → T x) → ΠThW a b P T
curThW {a} {b} = curThV (vw a b)

appThW-cur : {a b : ℕᵉ} {P : Thᵉ a b → Set} {T : ΠTh a b P → Set} (g : (x : ΠTh a b P) → T x) (x : ΠTh a b P)
           → appThW {a} {b} {P} {T} (curThW {a} {b} {P} {T} g) x ≡ᶠ g x
appThW-cur {a} {b} = appThV-cur (vw a b)

curD : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw k d) (A : DTw k Γ) {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (s : CS k Γ σ)
       {T : DSk k Γ A σ s → Set} → ((q : DSk k Γ A σ s) → T q) → ΠD k Γ A σ s T
curD zero    Γ A σ s g = g tt
curD (suc k) Γ A {m} σ s {T} g =
  curD k (fstᵉ Γ) (fstᵉ A) σ (LvlR.dec (sndᵉ Γ) σ s)
       {λ q → ΠThW (suc k) (suc m) (λ τ → sndᵉ A (σ ⊙ᵉ τ) (res k (fstᵉ Γ) σ τ (LvlR.dec (sndᵉ Γ) σ s)) (LvlR.lab (sndᵉ Γ) σ s τ)
                                            (dres k (fstᵉ Γ) (fstᵉ A) σ τ (LvlR.dec (sndᵉ Γ) σ s) q))
                     (λ Q → T (q , Q))}
       (λ q → curThW {suc k} {suc m}
                {λ τ → sndᵉ A (σ ⊙ᵉ τ) (res k (fstᵉ Γ) σ τ (LvlR.dec (sndᵉ Γ) σ s)) (LvlR.lab (sndᵉ Γ) σ s τ)
                              (dres k (fstᵉ Γ) (fstᵉ A) σ τ (LvlR.dec (sndᵉ Γ) σ s) q)}
                {λ Q → T (q , Q)} (λ Q → g (q , Q)))

appD-cur : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw k d) (A : DTw k Γ) {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (s : CS k Γ σ)
           {T : DSk k Γ A σ s → Set} (g : (q : DSk k Γ A σ s) → T q) (q : DSk k Γ A σ s)
         → appD k Γ A σ s {T} (curD k Γ A σ s {T} g) q ≡ᶠ g q
appD-cur zero    Γ A σ s g q = reflᶠ
appD-cur (suc k) Γ A {m} σ s {T} g (q , Q) =
     apᶠ (λ z → appThW {suc k} {suc m} {FQ} {λ Q' → T (q , Q')} z Q)
         (appD-cur k (fstᵉ Γ) (fstᵉ A) σ (LvlR.dec (sndᵉ Γ) σ s) {λ q' → ΠThW (suc k) (suc m) (FQ' q') (λ Q' → T (q' , Q'))}
                   (λ q' → curThW {suc k} {suc m} {FQ' q'} {λ Q' → T (q' , Q')} (λ Q' → g (q' , Q'))) q)
  ∙ᶠ appThW-cur {suc k} {suc m} {FQ} {λ Q' → T (q , Q')} (λ Q' → g (q , Q')) Q
  where
    FQ' : DSk k (fstᵉ Γ) (fstᵉ A) σ (LvlR.dec (sndᵉ Γ) σ s) → Thᵉ (suc k) (suc m) → Set
    FQ' q' τ = sndᵉ A (σ ⊙ᵉ τ) (res k (fstᵉ Γ) σ τ (LvlR.dec (sndᵉ Γ) σ s)) (LvlR.lab (sndᵉ Γ) σ s τ)
                      (dres k (fstᵉ Γ) (fstᵉ A) σ τ (LvlR.dec (sndᵉ Γ) σ s) q')
    FQ = FQ' q

appDcoe : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw k d) (A : DTw k Γ) {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (s : CS k Γ σ) {X : Set}
          (Aq : DSk k Γ A σ s → Set) (Bq : X → (q : DSk k Γ A σ s) → Aq q → Set) {f₁ f₂ : X} (P : f₁ ≡ᶠ f₂)
          (g : ΠD k Γ A σ s (λ q → (a : Aq q) → Bq f₁ q a)) (q : DSk k Γ A σ s) (a : Aq q)
        → CoeOf (appD k Γ A σ s {λ q → (a : Aq q) → Bq f₂ q a}
                      (coeᶠ (apᶠ (λ f → ΠD k Γ A σ s (λ q → (a : Aq q) → Bq f q a)) P) g) q a)
                (appD k Γ A σ s {λ q → (a : Aq q) → Bq f₁ q a} g q a)
appDcoe k Γ A σ s Aq Bq reflᶠ g q a = cmk reflᶠ reflᶠ

------------------------------------------------------------------------
-- λ.

mutual
  lam : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw k d) (A : DTw k Γ) (B : DTw k (ext k Γ A)) → DSec k (ext k Γ A) B → DSec k Γ (ΠT k Γ A B)
  lam-dsk : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw k d) (A : DTw k Γ) (B : DTw k (ext k Γ A)) (t : DSec k (ext k Γ A) B)
            {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (s : CS k Γ σ) (q : DSk k Γ A σ s)
          → app∗ k Γ A B σ s (dsk k Γ (ΠT k Γ A B) (lam k Γ A B t) σ s) q ≡ᶠ dsk k (ext k Γ A) B t σ (pairCS k Γ A σ s q)

  lam zero    Γ A B t = record {}
  lam (suc k) Γ A B t = lam k (fstᵉ Γ) (fstᵉ A) (fstᵉ B) (fstᵉ t) ,ᵉ
    (λ σ s x → curD k (fstᵉ Γ) (fstᵉ A) σ s
      (λ q a → coeᶠ (apᶠ (sndᵉ B σ (pairCS k (fstᵉ Γ) (fstᵉ A) σ s q) (pairCL k Γ A σ s q x a))
                         (symᶠ (lam-dsk k (fstᵉ Γ) (fstᵉ A) (fstᵉ B) (fstᵉ t) σ s q)))
                    (sndᵉ t σ (pairCS k (fstᵉ Γ) (fstᵉ A) σ s q) (pairCL k Γ A σ s q x a))))

  lam-dsk zero    Γ A B t σ s q = reflᶠ
  lam-dsk (suc k) {d} Γ A B t {m} σ s (q , Q) =
    pairᶠ {B = λ r → ΠTh (suc k) (suc m) (BF r)} first
          (coe-tab BF first lhs ∙ᶠ tab-cong {suc k} {suc m} {BF (dsk k ΓA₀ B₀ t₀ σ (pairCS k Γ₀ A₀ σ s₀ q))} _ _ pt)
    where
      Γ₀ = fstᵉ Γ
      A₀ = fstᵉ A
      B₀ = fstᵉ B
      t₀ = fstᵉ t
      module LΓ = LvlR (sndᵉ Γ)
      Π₀ = ΠT k Γ₀ A₀ B₀
      Π = ΠT (suc k) Γ A B
      ΓA₀ = ext k Γ₀ A₀
      s₀ = LΓ.dec σ s
      f₀ = dsk k Γ₀ Π₀ (lam k Γ₀ A₀ B₀ t₀) σ s₀
      sqQ : Σ (CS (suc k) Γ σ) (DSk (suc k) Γ A σ)
      sqQ = s , (q , Q)
      BF : DSk k ΓA₀ B₀ σ (pairCS k Γ₀ A₀ σ s₀ q) → Thᵉ (suc k) (suc m) → Set
      BF r τ = sndᵉ B (σ ⊙ᵉ τ) (res k ΓA₀ σ τ (pairCS k Γ₀ A₀ σ s₀ q)) (labΣ k Γ A σ sqQ τ)
                      (dres k ΓA₀ B₀ σ τ (pairCS k Γ₀ A₀ σ s₀ q) r)
      first : app∗ k Γ₀ A₀ B₀ σ s₀ f₀ q ≡ᶠ dsk k ΓA₀ B₀ t₀ σ (pairCS k Γ₀ A₀ σ s₀ q)
      first = lam-dsk k Γ₀ A₀ B₀ t₀ σ s₀ q
      FF : Thᵉ (suc k) (suc m) → Set
      FF u = ΠF k Γ A B (σ ⊙ᵉ u) (res k Γ₀ σ u s₀) (LΓ.lab σ s u) (dres k Γ₀ Π₀ σ u s₀ f₀)
      QF : Thᵉ (suc k) (suc m) → Set
      QF u = sndᵉ A (σ ⊙ᵉ u) (res k Γ₀ σ u s₀) (LΓ.lab σ s u) (dres k Γ₀ A₀ σ u s₀ q)
      F = snd (dsk (suc k) Γ Π (lam (suc k) Γ A B t) σ s)
      lhs : (τ : Thᵉ (suc k) (suc m)) → BF (app∗ k Γ₀ A₀ B₀ σ s₀ f₀ q) τ
      lhs τ = trG {S = λ i → CS k ΓA₀ i} {T = λ i c → CLΣ k Γ A i c} {U = λ i c → DSk k ΓA₀ B₀ i c} (sndᵉ B) reflᵉ
                  (rp k Γ₀ A₀ σ τ s₀ q) (labeq k Γ A σ τ s q Q) (app∗-nat k Γ₀ A₀ B₀ σ τ s₀ f₀ q)
                  (appD k Γ₀ A₀ (σ ⊙ᵉ τ) (res k Γ₀ σ τ s₀) (ix {suc k} {suc m} {FF} F τ) (dres k Γ₀ A₀ σ τ s₀ q)
                        (ix {suc k} {suc m} {QF} Q τ))
      pt : (τ : Thᵉ (suc k) (suc m))
         → coeᶠ (apᶠ (λ r → BF r τ) first) (lhs τ)
           ≡ᶠ coeᶠ (apᶠ (sndᵉ B (σ ⊙ᵉ τ) (res k ΓA₀ σ τ (pairCS k Γ₀ A₀ σ s₀ q)) (labΣ k Γ A σ sqQ τ))
                        (symᶠ (dres-dsk k ΓA₀ B₀ t₀ σ τ (pairCS k Γ₀ A₀ σ s₀ q))))
                   (sndᵉ t (σ ⊙ᵉ τ) (res k ΓA₀ σ τ (pairCS k Γ₀ A₀ σ s₀ q)) (labΣ k Γ A σ sqQ τ))
      pt τ = c-same
        (c-∘ (c-co (apᶠ (λ r → BF r τ) first) (lhs τ))
         (c-∘ (c-trG {S = λ i → CS k ΓA₀ i} {T = λ i c → CLΣ k Γ A i c} {U = λ i c → DSk k ΓA₀ B₀ i c} (sndᵉ B) reflᵉ
                     (rp k Γ₀ A₀ σ τ s₀ q) (labeq k Γ A σ τ s q Q) (app∗-nat k Γ₀ A₀ B₀ σ τ s₀ f₀ q) _)
          (c-∘ (c-eq (apᶠ (λ g → appD k Γ₀ A₀ (σ ⊙ᵉ τ) c' g (dres k Γ₀ A₀ σ τ s₀ q) (ix {suc k} {suc m} {QF} Q τ))
                          (ix-tab {suc k} {suc m} {FA k Γ Π σ s f₀} (xs k Γ Π (lam (suc k) Γ A B t) σ s) τ))
                     (appDcoe k Γ₀ A₀ (σ ⊙ᵉ τ) c' (λ q' → sndᵉ A (σ ⊙ᵉ τ) c' (LΓ.lab σ s τ) q')
                              (λ f q' a → sndᵉ B (σ ⊙ᵉ τ) (pairCS k Γ₀ A₀ (σ ⊙ᵉ τ) c' q') (pairCL k Γ A (σ ⊙ᵉ τ) c' q' (LΓ.lab σ s τ) a)
                                                 (app∗ k Γ₀ A₀ B₀ (σ ⊙ᵉ τ) c' f q'))
                              (symᶠ (dres-dsk k Γ₀ Π₀ (lam k Γ₀ A₀ B₀ t₀) σ τ s₀))
                              (sndᵉ (lam (suc k) Γ A B t) (σ ⊙ᵉ τ) c' (LΓ.lab σ s τ)) (dres k Γ₀ A₀ σ τ s₀ q)
                              (ix {suc k} {suc m} {QF} Q τ)))
               (c-eq (apᶠ (λ h → h (ix {suc k} {suc m} {QF} Q τ)) (appD-cur k Γ₀ A₀ (σ ⊙ᵉ τ) c' {TL} gL (dres k Γ₀ A₀ σ τ s₀ q)))
                     (c-co _ _)))))
        (c-∘ (c-co _ _)
             (c-sec {S = λ i → CS k ΓA₀ i} {T = λ i c → CLΣ k Γ A i c} (λ i c y → sndᵉ B i c y (dsk k ΓA₀ B₀ t₀ i c))
                    (sndᵉ t) reflᵉ (rp k Γ₀ A₀ σ τ s₀ q) (labeq k Γ A σ τ s q Q)))
        where
          c' = res k Γ₀ σ τ s₀
          TL : DSk k Γ₀ A₀ (σ ⊙ᵉ τ) c' → Set
          TL q' = (a : sndᵉ A (σ ⊙ᵉ τ) c' (LΓ.lab σ s τ) q')
                → sndᵉ B (σ ⊙ᵉ τ) (pairCS k Γ₀ A₀ (σ ⊙ᵉ τ) c' q') (pairCL k Γ A (σ ⊙ᵉ τ) c' q' (LΓ.lab σ s τ) a)
                         (app∗ k Γ₀ A₀ B₀ (σ ⊙ᵉ τ) c' (dsk k Γ₀ Π₀ (lam k Γ₀ A₀ B₀ t₀) (σ ⊙ᵉ τ) c') q')
          gL : (q' : DSk k Γ₀ A₀ (σ ⊙ᵉ τ) c') → TL q'
          gL q' a = coeᶠ (apᶠ (sndᵉ B (σ ⊙ᵉ τ) (pairCS k Γ₀ A₀ (σ ⊙ᵉ τ) c' q') (pairCL k Γ A (σ ⊙ᵉ τ) c' q' (LΓ.lab σ s τ) a))
                              (symᶠ (lam-dsk k Γ₀ A₀ B₀ t₀ (σ ⊙ᵉ τ) c' q')))
                         (sndᵉ t (σ ⊙ᵉ τ) (pairCS k Γ₀ A₀ (σ ⊙ᵉ τ) c' q') (pairCL k Γ A (σ ⊙ᵉ τ) c' q' (LΓ.lab σ s τ) a))

------------------------------------------------------------------------
-- unlam.

mutual
  unlam : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw k d) (A : DTw k Γ) (B : DTw k (ext k Γ A)) → DSec k Γ (ΠT k Γ A B) → DSec k (ext k Γ A) B
  unlam-dsk : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw k d) (A : DTw k Γ) (B : DTw k (ext k Γ A)) (t : DSec k Γ (ΠT k Γ A B))
              {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (s : CS k Γ σ) (q : DSk k Γ A σ s)
            → dsk k (ext k Γ A) B (unlam k Γ A B t) σ (pairCS k Γ A σ s q) ≡ᶠ app∗ k Γ A B σ s (dsk k Γ (ΠT k Γ A B) t σ s) q
  -- The body, at a pair.
  unlamF : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw (suc k) d) (A : DTw (suc k) Γ) (B : DTw (suc k) (ext (suc k) Γ A))
           (t : DSec (suc k) Γ (ΠT (suc k) Γ A B)) (σ : Thᵉ (suc k) (suc d)) (s : CS k (fstᵉ Γ) σ)
           (q : DSk k (fstᵉ Γ) (fstᵉ A) σ s) (x : LvlR.CL (sndᵉ Γ) σ s) (a : sndᵉ A σ s x q)
         → sndᵉ B σ (pairCS k (fstᵉ Γ) (fstᵉ A) σ s q) (pairCL k Γ A σ s q x a)
                  (dsk k (ext k (fstᵉ Γ) (fstᵉ A)) (fstᵉ B) (unlam k (fstᵉ Γ) (fstᵉ A) (fstᵉ B) (fstᵉ t)) σ (pairCS k (fstᵉ Γ) (fstᵉ A) σ s q))
  -- The reader: takes the extended closure apart, by cases.
  unlamL : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw (suc k) d) (A : DTw (suc k) Γ) (B : DTw (suc k) (ext (suc k) Γ A))
           (t : DSec (suc k) Γ (ΠT (suc k) Γ A B)) (σ : Thᵉ (suc k) (suc d)) (c : CS k (ext k (fstᵉ Γ) (fstᵉ A)) σ)
           (y : CLΣ k Γ A σ c)
         → sndᵉ B σ c y (dsk k (ext k (fstᵉ Γ) (fstᵉ A)) (fstᵉ B) (unlam k (fstᵉ Γ) (fstᵉ A) (fstᵉ B) (fstᵉ t)) σ c)
  unlamLp : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw (suc k) d) (A : DTw (suc k) Γ) (B : DTw (suc k) (ext (suc k) Γ A))
            (t : DSec (suc k) Γ (ΠT (suc k) Γ A B)) (σ : Thᵉ (suc k) (suc d)) (s : CS k (fstᵉ Γ) σ)
            (q : DSk k (fstᵉ Γ) (fstᵉ A) σ s) (x : LvlR.CL (sndᵉ Γ) σ s) (a : sndᵉ A σ s x q)
          → CoeOf (unlamL k Γ A B t σ (pairCS k (fstᵉ Γ) (fstᵉ A) σ s q) (pairCL k Γ A σ s q x a))
                  (appD k (fstᵉ Γ) (fstᵉ A) σ s (sndᵉ t σ s x) q a)

  unlam zero    Γ A B t = record {}
  unlam (suc k) Γ A B t = unlam k (fstᵉ Γ) (fstᵉ A) (fstᵉ B) (fstᵉ t) ,ᵉ unlamL k Γ A B t

  unlamF k Γ A B t σ s q x a =
    coeᶠ (apᶠ (sndᵉ B σ (pairCS k (fstᵉ Γ) (fstᵉ A) σ s q) (pairCL k Γ A σ s q x a))
              (symᶠ (unlam-dsk k (fstᵉ Γ) (fstᵉ A) (fstᵉ B) (fstᵉ t) σ s q)))
         (appD k (fstᵉ Γ) (fstᵉ A) σ s (sndᵉ t σ s x) q a)

  unlamL zero    Γ A B t σ c y = unlamF zero Γ A B t σ tt tt (fst y) (snd y)
  unlamL (suc k) Γ A B t σ c y = unlamF (suc k) Γ A B t σ (fst c) (snd c) (fst y) (snd y)

  unlamLp zero    Γ A B t σ s q x a = c-co _ _
  unlamLp (suc k) Γ A B t σ s q x a = c-co _ _

  unlam-dsk zero    Γ A B t σ s q = reflᶠ
  unlam-dsk (suc k) {d} Γ A B t {m} σ s (q , Q) =
    pairᶠ {B = λ r → ΠTh (suc k) (suc m) (BF r)} first
          (coe-tab BF first lhs ∙ᶠ tab-cong {suc k} {suc m} {BF (app∗ k Γ₀ A₀ B₀ σ s₀ f₀ q)} _ _ pt)
    where
      Γ₀ = fstᵉ Γ
      A₀ = fstᵉ A
      B₀ = fstᵉ B
      t₀ = fstᵉ t
      module LΓ = LvlR (sndᵉ Γ)
      Π₀ = ΠT k Γ₀ A₀ B₀
      Π = ΠT (suc k) Γ A B
      ΓA₀ = ext k Γ₀ A₀
      s₀ = LΓ.dec σ s
      f₀ = dsk k Γ₀ Π₀ t₀ σ s₀
      u₀ = unlam k Γ₀ A₀ B₀ t₀
      sqQ : Σ (CS (suc k) Γ σ) (DSk (suc k) Γ A σ)
      sqQ = s , (q , Q)
      BF : DSk k ΓA₀ B₀ σ (pairCS k Γ₀ A₀ σ s₀ q) → Thᵉ (suc k) (suc m) → Set
      BF r τ = sndᵉ B (σ ⊙ᵉ τ) (res k ΓA₀ σ τ (pairCS k Γ₀ A₀ σ s₀ q)) (labΣ k Γ A σ sqQ τ)
                      (dres k ΓA₀ B₀ σ τ (pairCS k Γ₀ A₀ σ s₀ q) r)
      first : dsk k ΓA₀ B₀ u₀ σ (pairCS k Γ₀ A₀ σ s₀ q) ≡ᶠ app∗ k Γ₀ A₀ B₀ σ s₀ f₀ q
      first = unlam-dsk k Γ₀ A₀ B₀ t₀ σ s₀ q
      FF : Thᵉ (suc k) (suc m) → Set
      FF u = ΠF k Γ A B (σ ⊙ᵉ u) (res k Γ₀ σ u s₀) (LΓ.lab σ s u) (dres k Γ₀ Π₀ σ u s₀ f₀)
      QF : Thᵉ (suc k) (suc m) → Set
      QF u = sndᵉ A (σ ⊙ᵉ u) (res k Γ₀ σ u s₀) (LΓ.lab σ s u) (dres k Γ₀ A₀ σ u s₀ q)
      F = snd (dsk (suc k) Γ Π t σ s)
      lhs : (τ : Thᵉ (suc k) (suc m)) → BF (dsk k ΓA₀ B₀ u₀ σ (pairCS k Γ₀ A₀ σ s₀ q)) τ
      lhs τ = coeᶠ (apᶠ (sndᵉ B (σ ⊙ᵉ τ) (res k ΓA₀ σ τ (pairCS k Γ₀ A₀ σ s₀ q)) (labΣ k Γ A σ sqQ τ))
                        (symᶠ (dres-dsk k ΓA₀ B₀ u₀ σ τ (pairCS k Γ₀ A₀ σ s₀ q))))
                   (unlamL k Γ A B t (σ ⊙ᵉ τ) (res k ΓA₀ σ τ (pairCS k Γ₀ A₀ σ s₀ q)) (labΣ k Γ A σ sqQ τ))
      pt : (τ : Thᵉ (suc k) (suc m))
         → coeᶠ (apᶠ (λ r → BF r τ) first) (lhs τ)
           ≡ᶠ trG {S = λ i → CS k ΓA₀ i} {T = λ i c → CLΣ k Γ A i c} {U = λ i c → DSk k ΓA₀ B₀ i c} (sndᵉ B) reflᵉ
                  (rp k Γ₀ A₀ σ τ s₀ q) (labeq k Γ A σ τ s q Q) (app∗-nat k Γ₀ A₀ B₀ σ τ s₀ f₀ q)
                  (appD k Γ₀ A₀ (σ ⊙ᵉ τ) (res k Γ₀ σ τ s₀) (ix {suc k} {suc m} {FF} F τ) (dres k Γ₀ A₀ σ τ s₀ q)
                        (ix {suc k} {suc m} {QF} Q τ))
      pt τ = c-same
        (c-∘ (c-co (apᶠ (λ r → BF r τ) first) (lhs τ))
         (c-∘ (c-co _ _)
          (c-∘ (c-sec {S = λ i → CS k ΓA₀ i} {T = λ i c → CLΣ k Γ A i c}
                      (λ i c y → sndᵉ B i c y (dsk k ΓA₀ B₀ u₀ i c)) (unlamL k Γ A B t) reflᵉ
                      (rp k Γ₀ A₀ σ τ s₀ q) (labeq k Γ A σ τ s q Q))
               (unlamLp k Γ A B t (σ ⊙ᵉ τ) c' (dres k Γ₀ A₀ σ τ s₀ q) (LΓ.lab σ s τ) (ix {suc k} {suc m} {QF} Q τ)))))
        (c-∘ (c-trG {S = λ i → CS k ΓA₀ i} {T = λ i c → CLΣ k Γ A i c} {U = λ i c → DSk k ΓA₀ B₀ i c} (sndᵉ B) reflᵉ
                    (rp k Γ₀ A₀ σ τ s₀ q) (labeq k Γ A σ τ s q Q) (app∗-nat k Γ₀ A₀ B₀ σ τ s₀ f₀ q) _)
             (c-eq (apᶠ (λ g → appD k Γ₀ A₀ (σ ⊙ᵉ τ) c' g (dres k Γ₀ A₀ σ τ s₀ q) (ix {suc k} {suc m} {QF} Q τ))
                        (ix-tab {suc k} {suc m} {FA k Γ Π σ s f₀} (xs k Γ Π t σ s) τ))
                   (appDcoe k Γ₀ A₀ (σ ⊙ᵉ τ) c' (λ q' → sndᵉ A (σ ⊙ᵉ τ) c' (LΓ.lab σ s τ) q')
                            (λ f q' a → sndᵉ B (σ ⊙ᵉ τ) (pairCS k Γ₀ A₀ (σ ⊙ᵉ τ) c' q') (pairCL k Γ A (σ ⊙ᵉ τ) c' q' (LΓ.lab σ s τ) a)
                                               (app∗ k Γ₀ A₀ B₀ (σ ⊙ᵉ τ) c' f q'))
                            (symᶠ (dres-dsk k Γ₀ Π₀ t₀ σ τ s₀))
                            (sndᵉ t (σ ⊙ᵉ τ) c' (LΓ.lab σ s τ)) (dres k Γ₀ A₀ σ τ s₀ q) (ix {suc k} {suc m} {QF} Q τ))))
        where c' = res k Γ₀ σ τ s₀
