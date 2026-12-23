{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- Π-types in the simplicial model, and the application of a function's
-- boundary to the boundary of its argument.
--
--   ΠThD, appTh     curried products over a tuple (ΠTh), skipping the
--                   ⊤ factors of empty tuples, and their application;
--   Vw, vw          an outer view of an index pair (a , b): v23 at (2 , 3),
--                   the edges of a 2-face, and vgen a b everywhere else
--                   (one special constructor, so the dispatch reduces at
--                   concrete indices);
--   ΠThV, ΠThW      the hybrid curried product over a tuple: at v23 in
--                   NatTri's order (01, 12, 02), else ΠThD (the Reedy
--                   order (01, 02, 12)); ΠThW a b := ΠThV a b (vw a b);
--   appThV, appThW  their application; at v23 it reads the projections in
--                   NatTri's order (the binder swap E₂), else appTh;
--   ΠD, appD        curried products over a dependent skeleton DSk, over
--                   ΠThW: at a 2-face (layer 1) the edge binders come in
--                   NatTri's order, every other layer as in ΠThD;
--   ΠT k Γ A B      Π A B for A : DTw k Γ, B : DTw k (Γ ▷ A).  Its label
--                   at a face σ over a closure (s, x) of Γ and its own
--                   boundary f∂ is (ΠF)
--                     ∀ (q : A-boundary at σ, curried) (a : A-label) →
--                       B-label at σ over (s , q) (x , a) (app∗ f∂ q);
--   app∗            the skeleton action: a boundary of Π A B applied to an
--                   A-boundary gives a B-boundary, layer by layer, each
--                   label applied to the restricted argument (appD) and
--                   moved along the naturality of the layer below;
--   app∗-nat        app∗ commutes with restriction: outer, at a variable
--                   level, from the naturality below, dpu, and trG-app
--                   (a transported function applied to transported
--                   arguments is a transport of the application), by
--                   outer K.
--
-- At closed d = 1 the edge label of Π is NatI's ΠR clause by reflᶠ, and at
-- the closed triangle of d = 2 the label is NatTri's ΠTᶠ on the raw
-- components by reflᶠ.  The change of order of the edges enters only through
-- appThV and the currying (Model.Lambda), whose inverse laws are reflᶠ by η.
------------------------------------------------------------------------

module Cayley.Comparison.Model.Pi where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; _≡ᵉ_ ; reflᵉ ; _≡ᶠ_ ; reflᶠ ; symᶠ ; trᶠ ; apᶠ ; coeᶠ ; coe-irrᶠ ;
                               Thᵉ ; done ; keep ; skip ; _⊙ᵉ_ ; ⊙ᵉ-assoc ; ΠTh ; ix ; tab ; ix-tab ; tab-cong)
open import Cayley.Comparison.Model.OuterTransport using (symᵉ ; trᵉ ; trF ; trF≡ ; trF-coe ; trG ; trG≡ ; trG-coe ; _∙ᶠ_ ; coe-trᶠ)
open import Cayley.Comparison.Model.OuterSigma using (ttᵉ ; _,ᵉ_ ; fstᵉ ; sndᵉ)
open import Cayley.Comparison.Model.OuterPairs using (pairᶠ ; coe-tab)
open import Cayley.Comparison.Model.Contexts
open import Cayley.Comparison.Model.Terms

------------------------------------------------------------------------
-- Generic outer lemmas.

-- A transported function at transported arguments (any coercion of the
-- result type; outer K).
trG-app : {I : SSet} {S : I → Set} {T U Q : (i : I) → S i → Set}
          (G : (i : I) (c : S i) → T i c → U i c → Set) (Aa : (i : I) (c : S i) → T i c → Q i c → Set)
          (R : (i : I) (c : S i) (y : T i c) → U i c → (q : Q i c) → Aa i c y q → Set)
          (ap : (i : I) (c : S i) (y : T i c) (u : U i c) → G i c y u → (q : Q i c) (a : Aa i c y q) → R i c y u q a)
          {i j : I} (e : i ≡ᵉ j) {c : S i} {c' : S j} (p : trᵉ S e c ≡ᶠ c')
          {y : T i c} {y' : T j c'} (py : trF T e p y ≡ᶠ y') {u : U i c} {u' : U j c'} (pu : trF U e p u ≡ᶠ u')
          {g : G i c y u} {g' : G j c' y' u'} (pg : trG G e p py pu g ≡ᶠ g')
          {q : Q i c} {q' : Q j c'} (pq : trF Q e p q ≡ᶠ q')
          {a : Aa i c y q} {a' : Aa j c' y' q'} (pa : trG Aa e p py pq a ≡ᶠ a')
          (C : R i c y u q a ≡ᶠ R j c' y' u' q' a')
        → ap j c' y' u' g' q' a' ≡ᶠ coeᶠ C (ap i c y u g q a)
trG-app G Aa R ap reflᵉ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ = reflᶠ

-- A function of a point at coerced arguments.
appCoe : {C : Set} (F Q : C → Set) (R : (c : C) → Q c → Set) (h : (c : C) → F c → (q : Q c) → R c q)
         {a b : C} (P : a ≡ᶠ b) (f : F a) (q : Q a) (Cq : R a q ≡ᶠ R b (coeᶠ (apᶠ Q P) q))
       → h b (coeᶠ (apᶠ F P) f) (coeᶠ (apᶠ Q P) q) ≡ᶠ coeᶠ Cq (h a f q)
appCoe F Q R h reflᶠ f q reflᶠ = reflᶠ

------------------------------------------------------------------------
-- Curried products over tuples.

ΠThD : (a b : ℕᵉ) (P : Thᵉ a b → Set) → (ΠTh a b P → Set) → Set
ΠThD zero    zero    P T = (x : P done) → T x
ΠThD (suc a) zero    P T = T tt
ΠThD zero    (suc b) P T = ΠThD zero b (λ θ → P (skip θ)) T
ΠThD (suc a) (suc b) P T =
  ΠThD a b (λ θ → P (keep θ)) (λ x → ΠThD (suc a) b (λ θ → P (skip θ)) (λ y → T (x , y)))

appTh : {a b : ℕᵉ} {P : Thᵉ a b → Set} {T : ΠTh a b P → Set} → ΠThD a b P T → (x : ΠTh a b P) → T x
appTh {zero}  {zero}  f x = f x
appTh {suc a} {zero}  f x = f
appTh {zero}  {suc b} {P} f x = appTh {zero} {b} {λ θ → P (skip θ)} f x
appTh {suc a} {suc b} {P} {T} f (x , y) =
  appTh {suc a} {b} {λ θ → P (skip θ)} {λ y' → T (x , y')}
        (appTh {a} {b} {λ θ → P (keep θ)} {λ x' → ΠThD (suc a) b (λ θ → P (skip θ)) (λ y' → T (x' , y'))} f x) y

------------------------------------------------------------------------
-- The hybrid curried products: an outer view of the index pair, with
-- NatTri's order at (2 , 3) and ΠThD's everywhere else.

data Vw : ℕᵉ → ℕᵉ → SSet where
  v23  : Vw (suc (suc zero)) (suc (suc (suc zero)))
  vgen : (a b : ℕᵉ) → Vw a b

vw : (a b : ℕᵉ) → Vw a b
vw (suc (suc zero)) (suc (suc (suc zero))) = v23
vw a b = vgen a b

-- The edges of a 2-face.
t01 t12 t02 : Thᵉ (suc (suc zero)) (suc (suc (suc zero)))
t01 = keep (keep (skip done))
t12 = skip (keep (keep done))
t02 = keep (skip (keep done))

ΠThV : (a b : ℕᵉ) → Vw a b → (P : Thᵉ a b → Set) → (ΠTh a b P → Set) → Set
ΠThV _ _ v23 P T = (x01 : P t01) (x12 : P t12) (x02 : P t02) → T ((x01 , (x02 , tt)) , ((x12 , tt) , (tt , tt)))
ΠThV _ _ (vgen a b) P T = ΠThD a b P T

appThV : {a b : ℕᵉ} (v : Vw a b) {P : Thᵉ a b → Set} {T : ΠTh a b P → Set} → ΠThV a b v P T → (x : ΠTh a b P) → T x
appThV v23        f x = f (fst (fst x)) (fst (fst (snd x))) (fst (snd (fst x)))
appThV (vgen a b) {P} {T} f x = appTh {a} {b} {P} {T} f x

ΠThW : (a b : ℕᵉ) (P : Thᵉ a b → Set) → (ΠTh a b P → Set) → Set
ΠThW a b = ΠThV a b (vw a b)

appThW : {a b : ℕᵉ} {P : Thᵉ a b → Set} {T : ΠTh a b P → Set} → ΠThW a b P T → (x : ΠTh a b P) → T x
appThW {a} {b} = appThV (vw a b)

------------------------------------------------------------------------
-- Curried products over dependent skeleta, over ΠThW.

ΠD : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw k d) (A : DTw k Γ) {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (s : CS k Γ σ)
   → (DSk k Γ A σ s → Set) → Set
ΠD zero    Γ A σ s T = T tt
ΠD (suc k) Γ A {m} σ s T =
  ΠD k (fstᵉ Γ) (fstᵉ A) σ (LvlR.dec (sndᵉ Γ) σ s) (λ q →
    ΠThW (suc k) (suc m) (λ τ → sndᵉ A (σ ⊙ᵉ τ) (res k (fstᵉ Γ) σ τ (LvlR.dec (sndᵉ Γ) σ s)) (LvlR.lab (sndᵉ Γ) σ s τ)
                                       (dres k (fstᵉ Γ) (fstᵉ A) σ τ (LvlR.dec (sndᵉ Γ) σ s) q))
         (λ Q → T (q , Q)))

appD : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw k d) (A : DTw k Γ) {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (s : CS k Γ σ)
       {T : DSk k Γ A σ s → Set} → ΠD k Γ A σ s T → (q : DSk k Γ A σ s) → T q
appD zero    Γ A σ s f q = f
appD (suc k) Γ A {m} σ s {T} f (q , Q) =
  appThW {suc k} {suc m} {λ τ → sndᵉ A (σ ⊙ᵉ τ) (res k (fstᵉ Γ) σ τ (LvlR.dec (sndᵉ Γ) σ s)) (LvlR.lab (sndᵉ Γ) σ s τ)
                                      (dres k (fstᵉ Γ) (fstᵉ A) σ τ (LvlR.dec (sndᵉ Γ) σ s) q)}
        {λ Q' → T (q , Q')}
        (appD k (fstᵉ Γ) (fstᵉ A) σ (LvlR.dec (sndᵉ Γ) σ s)
              {λ q' → ΠThW (suc k) (suc m) (λ τ → sndᵉ A (σ ⊙ᵉ τ) (res k (fstᵉ Γ) σ τ (LvlR.dec (sndᵉ Γ) σ s)) (LvlR.lab (sndᵉ Γ) σ s τ)
                                                         (dres k (fstᵉ Γ) (fstᵉ A) σ τ (LvlR.dec (sndᵉ Γ) σ s) q'))
                                (λ Q' → T (q' , Q'))}
              f q)
        Q

------------------------------------------------------------------------
-- Pairs in an extended context, by cases on the level.

pairCL : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw (suc k) d) (A : DTw (suc k) Γ) (σ : Thᵉ (suc k) (suc d)) (s : CS k (fstᵉ Γ) σ)
         (q : DSk k (fstᵉ Γ) (fstᵉ A) σ s) (x : LvlR.CL (sndᵉ Γ) σ s) → sndᵉ A σ s x q
       → CLΣ k Γ A σ (pairCS k (fstᵉ Γ) (fstᵉ A) σ s q)
pairCL zero    Γ A σ s q x a = x , a
pairCL (suc k) Γ A σ s q x a = x , a

rp : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw k d) (A : DTw k Γ) {m l : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (τ : Thᵉ (suc l) (suc m))
     (s : CS k Γ σ) (q : DSk k Γ A σ s)
   → trᵉ (λ i → CS k (ext k Γ A) i) reflᵉ (pairCS k Γ A (σ ⊙ᵉ τ) (res k Γ σ τ s) (dres k Γ A σ τ s q))
     ≡ᶠ res k (ext k Γ A) σ τ (pairCS k Γ A σ s q)
rp zero    Γ A σ τ s q = reflᶠ
rp (suc k) Γ A σ τ s q = reflᶠ

labeq : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw (suc k) d) (A : DTw (suc k) Γ) {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (τ : Thᵉ (suc k) (suc m))
        (s : CS (suc k) Γ σ) (q : DSk k (fstᵉ Γ) (fstᵉ A) σ (LvlR.dec (sndᵉ Γ) σ s))
        (Q : ΠTh (suc k) (suc m) (λ u → sndᵉ A (σ ⊙ᵉ u) (res k (fstᵉ Γ) σ u (LvlR.dec (sndᵉ Γ) σ s)) (LvlR.lab (sndᵉ Γ) σ s u)
                                            (dres k (fstᵉ Γ) (fstᵉ A) σ u (LvlR.dec (sndᵉ Γ) σ s) q)))
      → trF {S = λ i → CS k (ext k (fstᵉ Γ) (fstᵉ A)) i} (λ i c → CLΣ k Γ A i c) reflᵉ
            (rp k (fstᵉ Γ) (fstᵉ A) σ τ (LvlR.dec (sndᵉ Γ) σ s) q)
            (pairCL k Γ A (σ ⊙ᵉ τ) (res k (fstᵉ Γ) σ τ (LvlR.dec (sndᵉ Γ) σ s)) (dres k (fstᵉ Γ) (fstᵉ A) σ τ (LvlR.dec (sndᵉ Γ) σ s) q)
                    (LvlR.lab (sndᵉ Γ) σ s τ)
                    (ix {suc k} {suc m} {λ u → sndᵉ A (σ ⊙ᵉ u) (res k (fstᵉ Γ) σ u (LvlR.dec (sndᵉ Γ) σ s)) (LvlR.lab (sndᵉ Γ) σ s u)
                                                 (dres k (fstᵉ Γ) (fstᵉ A) σ u (LvlR.dec (sndᵉ Γ) σ s) q)} Q τ))
        ≡ᶠ labΣ k Γ A σ (s , (q , Q)) τ
labeq zero    Γ A σ τ s q Q = reflᶠ
labeq (suc k) Γ A σ τ s q Q = reflᶠ

------------------------------------------------------------------------
-- Π, its skeleton action, and the action's naturality.

mutual
  ΠT : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw k d) (A : DTw k Γ) → DTw k (ext k Γ A) → DTw k Γ
  ΠF : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw (suc k) d) (A : DTw (suc k) Γ) (B : DTw (suc k) (ext (suc k) Γ A))
       (σ : Thᵉ (suc k) (suc d)) (s : CS k (fstᵉ Γ) σ) → LvlR.CL (sndᵉ Γ) σ s
     → DSk k (fstᵉ Γ) (ΠT k (fstᵉ Γ) (fstᵉ A) (fstᵉ B)) σ s → Set
  app∗ : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw k d) (A : DTw k Γ) (B : DTw k (ext k Γ A)) {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d))
         (s : CS k Γ σ) → DSk k Γ (ΠT k Γ A B) σ s → (q : DSk k Γ A σ s) → DSk k (ext k Γ A) B σ (pairCS k Γ A σ s q)
  app∗-nat : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw k d) (A : DTw k Γ) (B : DTw k (ext k Γ A)) {m l : ℕᵉ} (σ : Thᵉ (suc m) (suc d))
             (τ : Thᵉ (suc l) (suc m)) (s : CS k Γ σ) (f : DSk k Γ (ΠT k Γ A B) σ s) (q : DSk k Γ A σ s)
           → trF {S = λ i → CS k (ext k Γ A) i} (λ i c → DSk k (ext k Γ A) B i c) reflᵉ (rp k Γ A σ τ s q)
                 (app∗ k Γ A B (σ ⊙ᵉ τ) (res k Γ σ τ s) (dres k Γ (ΠT k Γ A B) σ τ s f) (dres k Γ A σ τ s q))
             ≡ᶠ dres k (ext k Γ A) B σ τ (pairCS k Γ A σ s q) (app∗ k Γ A B σ s f q)

  ΠT zero    Γ A B = ttᵉ
  ΠT (suc k) Γ A B = ΠT k (fstᵉ Γ) (fstᵉ A) (fstᵉ B) ,ᵉ ΠF k Γ A B

  ΠF k Γ A B σ s x f =
    ΠD k (fstᵉ Γ) (fstᵉ A) σ s (λ q → (a : sndᵉ A σ s x q) →
      sndᵉ B σ (pairCS k (fstᵉ Γ) (fstᵉ A) σ s q) (pairCL k Γ A σ s q x a) (app∗ k (fstᵉ Γ) (fstᵉ A) (fstᵉ B) σ s f q))

  app∗ zero    Γ A B σ s f q = tt
  app∗ (suc k) Γ A B {m} σ s (f , F) (q , Q) =
      app∗ k (fstᵉ Γ) (fstᵉ A) (fstᵉ B) σ (LvlR.dec (sndᵉ Γ) σ s) f q
    , tab {suc k} {suc m}
          {λ τ → sndᵉ B (σ ⊙ᵉ τ) (res k (ext k (fstᵉ Γ) (fstᵉ A)) σ τ (pairCS k (fstᵉ Γ) (fstᵉ A) σ (LvlR.dec (sndᵉ Γ) σ s) q))
                        (labΣ k Γ A σ (s , (q , Q)) τ)
                        (dres k (ext k (fstᵉ Γ) (fstᵉ A)) (fstᵉ B) σ τ (pairCS k (fstᵉ Γ) (fstᵉ A) σ (LvlR.dec (sndᵉ Γ) σ s) q)
                              (app∗ k (fstᵉ Γ) (fstᵉ A) (fstᵉ B) σ (LvlR.dec (sndᵉ Γ) σ s) f q))}
          (λ τ → trG {S = λ i → CS k (ext k (fstᵉ Γ) (fstᵉ A)) i} {T = λ i c → CLΣ k Γ A i c}
                     {U = λ i c → DSk k (ext k (fstᵉ Γ) (fstᵉ A)) (fstᵉ B) i c} (sndᵉ B) reflᵉ
                     (rp k (fstᵉ Γ) (fstᵉ A) σ τ (LvlR.dec (sndᵉ Γ) σ s) q) (labeq k Γ A σ τ s q Q)
                     (app∗-nat k (fstᵉ Γ) (fstᵉ A) (fstᵉ B) σ τ (LvlR.dec (sndᵉ Γ) σ s) f q)
                     (appD k (fstᵉ Γ) (fstᵉ A) (σ ⊙ᵉ τ) (res k (fstᵉ Γ) σ τ (LvlR.dec (sndᵉ Γ) σ s))
                           (ix {suc k} {suc m}
                               {λ u → ΠF k Γ A B (σ ⊙ᵉ u) (res k (fstᵉ Γ) σ u (LvlR.dec (sndᵉ Γ) σ s)) (LvlR.lab (sndᵉ Γ) σ s u)
                                                 (dres k (fstᵉ Γ) (ΠT k (fstᵉ Γ) (fstᵉ A) (fstᵉ B)) σ u (LvlR.dec (sndᵉ Γ) σ s) f)} F τ)
                           (dres k (fstᵉ Γ) (fstᵉ A) σ τ (LvlR.dec (sndᵉ Γ) σ s) q)
                           (ix {suc k} {suc m}
                               {λ u → sndᵉ A (σ ⊙ᵉ u) (res k (fstᵉ Γ) σ u (LvlR.dec (sndᵉ Γ) σ s)) (LvlR.lab (sndᵉ Γ) σ s u)
                                             (dres k (fstᵉ Γ) (fstᵉ A) σ u (LvlR.dec (sndᵉ Γ) σ s) q)} Q τ)))

  app∗-nat zero    Γ A B σ τ s f q = reflᶠ
  app∗-nat (suc k) {d} Γ A B {m} {l} σ τ s (f , F) (q , Q) =
    pairᶠ {B = λ b → ΠTh (suc k) (suc l) (BF b)} pfst
          (coe-tab BF pfst LHS₂ ∙ᶠ tab-cong {suc k} {suc l} {BF (dq₁ k (ext (suc k) Γ A) B₀ σ τ (s , (q , Q)) X₀)} _ _ pt)
    where
      Γ₀ = fstᵉ Γ
      A₀ = fstᵉ A
      B₀ = fstᵉ B
      Bk = sndᵉ B
      open LvlR (sndᵉ Γ)
      Π₀ = ΠT k Γ₀ A₀ B₀
      ΓA = ext (suc k) Γ A
      ΓA₀ = ext k Γ₀ A₀
      s₀ = dec σ s
      s₁ = dec (σ ⊙ᵉ τ) (res' σ τ s)
      X₀ = app∗ k Γ₀ A₀ B₀ σ s₀ f q
      -- The family of the top layer of B's boundary at the restricted point.
      BF : DSk k ΓA₀ B₀ (σ ⊙ᵉ τ) (pairCS k Γ₀ A₀ (σ ⊙ᵉ τ) s₁ (dq₁ k Γ A₀ σ τ s q)) → Thᵉ (suc k) (suc l) → Set
      BF b υ = Bk ((σ ⊙ᵉ τ) ⊙ᵉ υ) (res k ΓA₀ (σ ⊙ᵉ τ) υ (pairCS k Γ₀ A₀ (σ ⊙ᵉ τ) s₁ (dq₁ k Γ A₀ σ τ s q)))
                  (labΣ k Γ A (σ ⊙ᵉ τ) (res' σ τ s , dres (suc k) Γ A σ τ s (q , Q)) υ)
                  (dres k ΓA₀ B₀ (σ ⊙ᵉ τ) υ (pairCS k Γ₀ A₀ (σ ⊙ᵉ τ) s₁ (dq₁ k Γ A₀ σ τ s q)) b)
      FF : Thᵉ (suc k) (suc m) → Set
      FF u = ΠF k Γ A B (σ ⊙ᵉ u) (res k Γ₀ σ u s₀) (lab σ s u) (dres k Γ₀ Π₀ σ u s₀ f)
      QF : Thᵉ (suc k) (suc m) → Set
      QF u = sndᵉ A (σ ⊙ᵉ u) (res k Γ₀ σ u s₀) (lab σ s u) (dres k Γ₀ A₀ σ u s₀ q)
      DLΠ : Thᵉ (suc k) (suc l) → Set
      DLΠ υ = ΠF k Γ A B ((σ ⊙ᵉ τ) ⊙ᵉ υ) (res k Γ₀ (σ ⊙ᵉ τ) υ s₁) (lab (σ ⊙ᵉ τ) (res' σ τ s) υ) (dres k Γ₀ Π₀ (σ ⊙ᵉ τ) υ s₁ (dq₁ k Γ Π₀ σ τ s f))
      DLA : Thᵉ (suc k) (suc l) → Set
      DLA υ = sndᵉ A ((σ ⊙ᵉ τ) ⊙ᵉ υ) (res k Γ₀ (σ ⊙ᵉ τ) υ s₁) (lab (σ ⊙ᵉ τ) (res' σ τ s) υ) (dres k Γ₀ A₀ (σ ⊙ᵉ τ) υ s₁ (dq₁ k Γ A₀ σ τ s q))
      GBF : Thᵉ (suc k) (suc m) → Set
      GBF u = Bk (σ ⊙ᵉ u) (res k ΓA₀ σ u (pairCS k Γ₀ A₀ σ s₀ q)) (labΣ k Γ A σ (s , (q , Q)) u) (dres k ΓA₀ B₀ σ u (pairCS k Γ₀ A₀ σ s₀ q) X₀)
      dlΠ : (υ : Thᵉ (suc k) (suc l)) → DLΠ υ
      dlΠ υ = dlab k Γ Π₀ (ΠF k Γ A B) σ τ υ s f (ix {suc k} {suc m} {FF} F (τ ⊙ᵉ υ))
      dlA : (υ : Thᵉ (suc k) (suc l)) → DLA υ
      dlA υ = dlab k Γ A₀ (sndᵉ A) σ τ υ s q (ix {suc k} {suc m} {QF} Q (τ ⊙ᵉ υ))
      -- The value at the restricted index, before any transport.
      g₀ : (u : Thᵉ (suc k) (suc m)) → _
      g₀ u = appD k Γ₀ A₀ (σ ⊙ᵉ u) (res k Γ₀ σ u s₀) (ix {suc k} {suc m} {FF} F u) (dres k Γ₀ A₀ σ u s₀ q) (ix {suc k} {suc m} {QF} Q u)
      -- The labels of each side.
      LHS₂ : (υ : Thᵉ (suc k) (suc l)) → _
      LHS₂ υ = trG {S = λ i → CS k ΓA₀ i} {T = λ i c → CLΣ k Γ A i c} {U = λ i c → DSk k ΓA₀ B₀ i c} Bk reflᵉ
                   (rp k Γ₀ A₀ (σ ⊙ᵉ τ) υ s₁ (dq₁ k Γ A₀ σ τ s q))
                   (labeq k Γ A (σ ⊙ᵉ τ) υ (res' σ τ s) (dq₁ k Γ A₀ σ τ s q) (tab {suc k} {suc l} {DLA} dlA))
                   (app∗-nat k Γ₀ A₀ B₀ (σ ⊙ᵉ τ) υ s₁ (dq₁ k Γ Π₀ σ τ s f) (dq₁ k Γ A₀ σ τ s q))
                   (appD k Γ₀ A₀ ((σ ⊙ᵉ τ) ⊙ᵉ υ) (res k Γ₀ (σ ⊙ᵉ τ) υ s₁) (ix {suc k} {suc l} {DLΠ} (tab {suc k} {suc l} {DLΠ} dlΠ) υ)
                         (dres k Γ₀ A₀ (σ ⊙ᵉ τ) υ s₁ (dq₁ k Γ A₀ σ τ s q)) (ix {suc k} {suc l} {DLA} (tab {suc k} {suc l} {DLA} dlA) υ))
      cB₁ : (υ : Thᵉ (suc k) (suc l)) → _
      cB₁ υ = trG≡ {S = λ i → CS k ΓA₀ i} {T = λ i c → CLΣ k Γ A i c} {U = λ i c → DSk k ΓA₀ B₀ i c} Bk reflᵉ
                   (rp k Γ₀ A₀ (σ ⊙ᵉ τ) υ s₁ (dq₁ k Γ A₀ σ τ s q))
                   (labeq k Γ A (σ ⊙ᵉ τ) υ (res' σ τ s) (dq₁ k Γ A₀ σ τ s q) (tab {suc k} {suc l} {DLA} dlA))
                   (app∗-nat k Γ₀ A₀ B₀ (σ ⊙ᵉ τ) υ s₁ (dq₁ k Γ Π₀ σ τ s f) (dq₁ k Γ A₀ σ τ s q))
      gB : (u : Thᵉ (suc k) (suc m)) → GBF u
      gB u = trG {S = λ i → CS k ΓA₀ i} {T = λ i c → CLΣ k Γ A i c} {U = λ i c → DSk k ΓA₀ B₀ i c} Bk reflᵉ
                 (rp k Γ₀ A₀ σ u s₀ q) (labeq k Γ A σ u s q Q) (app∗-nat k Γ₀ A₀ B₀ σ u s₀ f q) (g₀ u)
      gB≡ : (u : Thᵉ (suc k) (suc m)) → _
      gB≡ u = trG≡ {S = λ i → CS k ΓA₀ i} {T = λ i c → CLΣ k Γ A i c} {U = λ i c → DSk k ΓA₀ B₀ i c} Bk reflᵉ
                   (rp k Γ₀ A₀ σ u s₀ q) (labeq k Γ A σ u s q Q) (app∗-nat k Γ₀ A₀ B₀ σ u s₀ f q)
      dl≡ : (υ : Thᵉ (suc k) (suc l)) → _
      dl≡ υ = trG≡ {S = λ i → CS k ΓA₀ i} {T = λ i c → CLΣ k Γ A i c} {U = λ i c → DSk k ΓA₀ B₀ i c} Bk (symᵉ (⊙ᵉ-assoc σ τ υ))
                   (Pth k ΓA σ τ υ (s , (q , Q))) (labresΣ k Γ A σ τ υ (s , (q , Q)) (Pth k ΓA σ τ υ (s , (q , Q))))
                   (dpu k ΓA B₀ σ τ υ (s , (q , Q)) X₀)
      -- The lower part.
      c₁ = apᶠ (DSk k ΓA₀ B₀ (σ ⊙ᵉ τ)) (symᶠ (decresΣ k Γ A σ τ (s , (q , Q))))
      cN = trF≡ {S = λ i → CS k ΓA₀ i} (λ i c → DSk k ΓA₀ B₀ i c) reflᵉ (rp k Γ₀ A₀ σ τ s₀ q)
      Y₀ = app∗ k Γ₀ A₀ B₀ (σ ⊙ᵉ τ) (res k Γ₀ σ τ s₀) (dres k Γ₀ Π₀ σ τ s₀ f) (dres k Γ₀ A₀ σ τ s₀ q)
      pfst : app∗ k Γ₀ A₀ B₀ (σ ⊙ᵉ τ) s₁ (dq₁ k Γ Π₀ σ τ s f) (dq₁ k Γ A₀ σ τ s q) ≡ᶠ dq₁ k ΓA B₀ σ τ (s , (q , Q)) X₀
      pfst =
           appCoe (λ c → DSk k Γ₀ Π₀ (σ ⊙ᵉ τ) c) (λ c → DSk k Γ₀ A₀ (σ ⊙ᵉ τ) c)
                  (λ c q' → DSk k ΓA₀ B₀ (σ ⊙ᵉ τ) (pairCS k Γ₀ A₀ (σ ⊙ᵉ τ) c q'))
                  (λ c f' q' → app∗ k Γ₀ A₀ B₀ (σ ⊙ᵉ τ) c f' q') (symᶠ (dec-res σ τ s))
                  (dres k Γ₀ Π₀ σ τ s₀ f) (dres k Γ₀ A₀ σ τ s₀ q) (trᶠ cN c₁)
        ∙ᶠ symᶠ (coe-trᶠ cN c₁ Y₀)
        ∙ᶠ apᶠ (coeᶠ c₁) (symᶠ (trF-coe {S = λ i → CS k ΓA₀ i} (λ i c → DSk k ΓA₀ B₀ i c) reflᵉ (rp k Γ₀ A₀ σ τ s₀ q) Y₀)
                          ∙ᶠ app∗-nat k Γ₀ A₀ B₀ σ τ s₀ f q)
      -- The labels: both sides are coercions of g₀ (τ ⊙ υ).
      pt : (υ : Thᵉ (suc k) (suc l))
         → coeᶠ (apᶠ (λ b → BF b υ) pfst) (LHS₂ υ)
           ≡ᶠ dlab k ΓA B₀ Bk σ τ υ (s , (q , Q)) X₀ (ix {suc k} {suc m} {GBF} (tab {suc k} {suc m} {GBF} gB) (τ ⊙ᵉ υ))
      pt υ =
           apᶠ (coeᶠ (apᶠ (λ b → BF b υ) pfst))
               (trG-coe {S = λ i → CS k ΓA₀ i} {T = λ i c → CLΣ k Γ A i c} {U = λ i c → DSk k ΓA₀ B₀ i c} Bk reflᵉ
                        (rp k Γ₀ A₀ (σ ⊙ᵉ τ) υ s₁ (dq₁ k Γ A₀ σ τ s q))
                        (labeq k Γ A (σ ⊙ᵉ τ) υ (res' σ τ s) (dq₁ k Γ A₀ σ τ s q) (tab {suc k} {suc l} {DLA} dlA))
                        (app∗-nat k Γ₀ A₀ B₀ (σ ⊙ᵉ τ) υ s₁ (dq₁ k Γ Π₀ σ τ s f) (dq₁ k Γ A₀ σ τ s q)) _
                ∙ᶠ apᶠ (coeᶠ (cB₁ υ))
                       (trG-app {S = λ i → CS k Γ₀ i} {T = λ i c → CL i c} {U = λ i c → DSk k Γ₀ Π₀ i c} {Q = λ i c → DSk k Γ₀ A₀ i c}
                                (ΠF k Γ A B) (sndᵉ A)
                                (λ i c y u q' a → Bk i (pairCS k Γ₀ A₀ i c q') (pairCL k Γ A i c q' y a) (app∗ k Γ₀ A₀ B₀ i c u q'))
                                (λ i c y u g q' a → appD k Γ₀ A₀ i c g q' a)
                                (symᵉ (⊙ᵉ-assoc σ τ υ)) (Pth k Γ σ τ υ s) (lab-res σ τ υ s (Pth k Γ σ τ υ s))
                                (dpu k Γ Π₀ σ τ υ s f) (symᶠ (ix-tab {suc k} {suc l} {DLΠ} dlΠ υ)) (dpu k Γ A₀ σ τ υ s q) (symᶠ (ix-tab {suc k} {suc l} {DLA} dlA υ))
                                (trᶠ (trᶠ (gB≡ (τ ⊙ᵉ υ)) (dl≡ υ)) (symᶠ (trᶠ (cB₁ υ) (apᶠ (λ b → BF b υ) pfst))))))
        ∙ᶠ coe-trᶠ (cB₁ υ) (apᶠ (λ b → BF b υ) pfst) _
        ∙ᶠ coe-trᶠ (trᶠ (trᶠ (gB≡ (τ ⊙ᵉ υ)) (dl≡ υ)) (symᶠ (trᶠ (cB₁ υ) (apᶠ (λ b → BF b υ) pfst))))
                   (trᶠ (cB₁ υ) (apᶠ (λ b → BF b υ) pfst)) (g₀ (τ ⊙ᵉ υ))
        ∙ᶠ coe-irrᶠ _ (trᶠ (gB≡ (τ ⊙ᵉ υ)) (dl≡ υ)) (g₀ (τ ⊙ᵉ υ))
        ∙ᶠ symᶠ (coe-trᶠ (gB≡ (τ ⊙ᵉ υ)) (dl≡ υ) (g₀ (τ ⊙ᵉ υ)))
        ∙ᶠ symᶠ (trG-coe {S = λ i → CS k ΓA₀ i} {T = λ i c → CLΣ k Γ A i c} {U = λ i c → DSk k ΓA₀ B₀ i c} Bk (symᵉ (⊙ᵉ-assoc σ τ υ))
                          (Pth k ΓA σ τ υ (s , (q , Q))) (labresΣ k Γ A σ τ υ (s , (q , Q)) (Pth k ΓA σ τ υ (s , (q , Q))))
                          (dpu k ΓA B₀ σ τ υ (s , (q , Q)) X₀) (gB (τ ⊙ᵉ υ))
                 ∙ᶠ apᶠ (coeᶠ (dl≡ υ))
                        (trG-coe {S = λ i → CS k ΓA₀ i} {T = λ i c → CLΣ k Γ A i c} {U = λ i c → DSk k ΓA₀ B₀ i c} Bk reflᵉ
                                 (rp k Γ₀ A₀ σ (τ ⊙ᵉ υ) s₀ q) (labeq k Γ A σ (τ ⊙ᵉ υ) s q Q) (app∗-nat k Γ₀ A₀ B₀ σ (τ ⊙ᵉ υ) s₀ f q)
                                 (g₀ (τ ⊙ᵉ υ))))
        ∙ᶠ apᶠ (dlab k ΓA B₀ Bk σ τ υ (s , (q , Q)) X₀) (symᶠ (ix-tab {suc k} {suc m} {GBF} gB (τ ⊙ᵉ υ)))
