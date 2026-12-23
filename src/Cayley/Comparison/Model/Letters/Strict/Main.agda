{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- A chain of maps of graphs over a chain of functions gives strictly
-- composing maps of letters between the vertices of every face.
--
-- These are the data (G, gc', gid') from which Step03 and Step04 build the
-- canonical arrows.
--
--   LChain        letter maps between consecutive vertex graphs,
--                 dependent over the object chain (by cone recursion, as
--                 Chain): extracting G from a chain of ∫-maps does not
--                 work at a variable face, so the letters are given
--                 dependently and G's object part is Ch.g on the nose;
--   hdL, Gc       the letter composites from vertex 0 and from a face's
--                 first vertex, as Ch.hd and Ch.g;
--   c∫            the induced chain of ∫-letter maps;
--   hdEq, ∫gEq    ∫g of (Ch.g, Gc) is the ∫-chain's g, componentwise
--                 (trXI: transport in ∫L is componentwise);
--   gc'Ch, gid'Ch Strict.HigherLevels's GcTy and Strict.Step03's gid', from
--                 Ch.gc and Ch.gid of the ∫-chain.
------------------------------------------------------------------------

module Cayley.Comparison.Model.Letters.Strict.Main where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; _≡ᵉ_ ; reflᵉ ; apᵉ ; _≡ᶠ_ ; reflᶠ ; symᶠ ; apᶠ ; Thᵉ ; keep ; skip ; _⊙ᵉ_ ; ⊙ᵉ-assoc)
open import Cayley.Comparison.Model.OuterTransport using (symᵉ ; trᵉ ; _∙ᶠ_)
open import Cayley.Comparison.Model.OuterSigma using (Σᵉ ; _,ᵉ_)
open import Cayley.Comparison.Model.Terms using (⊤ₒ)
open import Cayley.Comparison.Model.Uniqueness.Statement using (ν₀ ; none ; none-⊙)
open import Cayley.Comparison.Model.Nerve.Uniqueness using (none-uniq)
open import Cayley.Comparison.Model.Nerve.Chains using (Chain ; fn)
import Cayley.Comparison.Model.Nerve.Chains as Ch
open import Cayley.Comparison.Model.Letters.Base using (ₑ1)
open import Cayley.Comparison.Model.Letters.Strict.HigherLevels using (∫L ; ∫g ; GcTy)

------------------------------------------------------------------------
-- Letters along an outer path of indices.

trHI : {J : SSet} (Xj : J → Set) (Hj : (j : J) → Xj j → Xj j → Set) {j j' : J} (e : j ≡ᵉ j') {a b : Xj j}
     → Hj j a b → Hj j' (trᵉ Xj e a) (trᵉ Xj e b)
trHI Xj Hj reflᵉ u = u

trXI : {J : SSet} (Xj : J → Set) (Hj : (j : J) → Xj j → Xj j → Set) {j j' : J} (e : j ≡ᵉ j')
       (y : Σ (Xj j) (λ a → Σ (Xj j) (λ b → Hj j a b)))
     → trᵉ (λ i → Σ (Xj i) (λ a → Σ (Xj i) (λ b → Hj i a b))) e y
       ≡ᶠ (trᵉ Xj e (fst y) , (trᵉ Xj e (fst (snd y)) , trHI Xj Hj e (snd (snd y))))
trXI Xj Hj reflᵉ y = reflᶠ

------------------------------------------------------------------------
-- Chains of letter maps.

record FnL {A B : Set} (HA : A → A → Set) (HB : B → B → Set) (f : A → B) : SSet where
  constructor fnL
  field appL : {a b : A} → HA a b → HB (f a) (f b)

LChain : (d : ℕᵉ) (X : Thᵉ ₑ1 (suc d) → Set) (Hv : (v : Thᵉ ₑ1 (suc d)) → X v → X v → Set) → Chain d X → SSet
LChain zero    X Hv c            = ⊤ₒ
LChain (suc d) X Hv (fn f ,ᵉ c) =
  Σᵉ (FnL (Hv (keep (none (suc d)))) (Hv (skip (keep (none d)))) f) (λ _ → LChain d (λ v → X (skip v)) (λ v → Hv (skip v)) c)

hdL : (d : ℕᵉ) (X : Thᵉ ₑ1 (suc d) → Set) (Hv : (v : Thᵉ ₑ1 (suc d)) → X v → X v → Set) (c : Chain d X) → LChain d X Hv c
    → (v : Thᵉ ₑ1 (suc d)) {a b : X (ν₀ d)} → Hv (ν₀ d) a b → Hv v (Ch.hd d X c v a) (Ch.hd d X c v b)
hdL d       X Hv c           lc               (keep t) u = trHI (λ t → X (keep t)) (λ t → Hv (keep t)) (none-uniq t) u
hdL zero    X Hv c           lc               (skip ()) u
hdL (suc d) X Hv (fn f ,ᵉ c) (fnL F ,ᵉ lc) (skip v) u = hdL d (λ w → X (skip w)) (λ w → Hv (skip w)) c lc v (F u)

Gc : (d : ℕᵉ) (X : Thᵉ ₑ1 (suc d) → Set) (Hv : (v : Thᵉ ₑ1 (suc d)) → X v → X v → Set) (c : Chain d X) → LChain d X Hv c
   → {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (v : Thᵉ ₑ1 (suc m)) {a b : X (σ ⊙ᵉ ν₀ m)}
   → Hv (σ ⊙ᵉ ν₀ m) a b → Hv (σ ⊙ᵉ v) (Ch.g d X c σ v a) (Ch.g d X c σ v b)
Gc d       X Hv c           lc               (keep σ') v u = hdL d X Hv c lc (keep σ' ⊙ᵉ v) (trHI X Hv (apᵉ keep (none-⊙ σ')) u)
Gc zero    X Hv c           lc               (skip ()) v u
Gc (suc d) X Hv (fn f ,ᵉ c) (fnL F ,ᵉ lc) (skip σ') v u = Gc d (λ w → X (skip w)) (λ w → Hv (skip w)) c lc σ' v u

-- The chain of ∫-letter maps.
c∫ : (d : ℕᵉ) (X : Thᵉ ₑ1 (suc d) → Set) (Hv : (v : Thᵉ ₑ1 (suc d)) → X v → X v → Set) (c : Chain d X) → LChain d X Hv c
   → Chain d (∫L X Hv)
c∫ zero    X Hv c            lc               = record {}
c∫ (suc d) X Hv (fn f ,ᵉ c) (fnL F ,ᵉ lc) =
  fn (λ y → f (fst y) , (f (fst (snd y)) , F (snd (snd y)))) ,ᵉ c∫ d (λ w → X (skip w)) (λ w → Hv (skip w)) c lc

hdEq : (d : ℕᵉ) (X : Thᵉ ₑ1 (suc d) → Set) (Hv : (v : Thᵉ ₑ1 (suc d)) → X v → X v → Set) (c : Chain d X) (lc : LChain d X Hv c)
       (v : Thᵉ ₑ1 (suc d)) (y : ∫L X Hv (ν₀ d))
     → _≡ᶠ_ {A = ∫L X Hv v} (Ch.hd d X c v (fst y) , (Ch.hd d X c v (fst (snd y)) , hdL d X Hv c lc v (snd (snd y))))
                            (Ch.hd d (∫L X Hv) (c∫ d X Hv c lc) v y)
hdEq d       X Hv c           lc               (keep t) y = symᶠ (trXI (λ t → X (keep t)) (λ t → Hv (keep t)) (none-uniq t) y)
hdEq zero    X Hv c           lc               (skip ()) y
hdEq (suc d) X Hv (fn f ,ᵉ c) (fnL F ,ᵉ lc) (skip v) y =
  hdEq d (λ w → X (skip w)) (λ w → Hv (skip w)) c lc v (f (fst y) , (f (fst (snd y)) , F (snd (snd y))))

∫gEq : (d : ℕᵉ) (X : Thᵉ ₑ1 (suc d) → Set) (Hv : (v : Thᵉ ₑ1 (suc d)) → X v → X v → Set) (c : Chain d X) (lc : LChain d X Hv c)
       {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (v : Thᵉ ₑ1 (suc m)) (y : ∫L X Hv (σ ⊙ᵉ ν₀ m))
     → ∫g X Hv (Ch.g d X c) (Gc d X Hv c lc) σ v y ≡ᶠ Ch.g d (∫L X Hv) (c∫ d X Hv c lc) σ v y
∫gEq d       X Hv c           lc               (keep σ') v y =
     apᶠ (λ y' → Ch.hd d X c (keep σ' ⊙ᵉ v) (fst y') , (Ch.hd d X c (keep σ' ⊙ᵉ v) (fst (snd y')) , hdL d X Hv c lc (keep σ' ⊙ᵉ v) (snd (snd y'))))
         (symᶠ (trXI X Hv (apᵉ keep (none-⊙ σ')) y))
  ∙ᶠ hdEq d X Hv c lc (keep σ' ⊙ᵉ v) (trᵉ (∫L X Hv) (apᵉ keep (none-⊙ σ')) y)
∫gEq zero    X Hv c           lc               (skip ()) v y
∫gEq (suc d) X Hv (fn f ,ᵉ c) (fnL F ,ᵉ lc) (skip σ') v y = ∫gEq d (λ w → X (skip w)) (λ w → Hv (skip w)) c lc σ' v y

------------------------------------------------------------------------
-- The ∫-nerve data of a letter chain.

module LCh (d : ℕᵉ) (X : Thᵉ ₑ1 (suc d) → Set) (Hv : (v : Thᵉ ₑ1 (suc d)) → X v → X v → Set) (c : Chain d X)
           (lc : LChain d X Hv c) where

  G : {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (v : Thᵉ ₑ1 (suc m)) {a b : X (σ ⊙ᵉ ν₀ m)}
    → Hv (σ ⊙ᵉ ν₀ m) a b → Hv (σ ⊙ᵉ v) (Ch.g d X c σ v a) (Ch.g d X c σ v b)
  G = Gc d X Hv c lc

  E : {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (v : Thᵉ ₑ1 (suc m)) (y : ∫L X Hv (σ ⊙ᵉ ν₀ m))
    → ∫g X Hv (Ch.g d X c) G σ v y ≡ᶠ Ch.g d (∫L X Hv) (c∫ d X Hv c lc) σ v y
  E = ∫gEq d X Hv c lc

  gc'Ch : GcTy X Hv (Ch.g d X c) G
  gc'Ch {l = l} σ τ v x =
       apᶠ (trᵉ (∫L X Hv) (symᵉ (⊙ᵉ-assoc σ τ v))) (E σ (τ ⊙ᵉ v) x)
    ∙ᶠ Ch.gc d (∫L X Hv) (c∫ d X Hv c lc) σ τ v x
    ∙ᶠ apᶠ (λ z → Ch.g d (∫L X Hv) (c∫ d X Hv c lc) (σ ⊙ᵉ τ) v (trᵉ (∫L X Hv) (symᵉ (⊙ᵉ-assoc σ τ (ν₀ l))) z))
           (symᶠ (E σ (τ ⊙ᵉ ν₀ l) x))
    ∙ᶠ symᶠ (E (σ ⊙ᵉ τ) v (trᵉ (∫L X Hv) (symᵉ (⊙ᵉ-assoc σ τ (ν₀ l))) (∫g X Hv (Ch.g d X c) G σ (τ ⊙ᵉ ν₀ l) x)))

  gid'Ch : {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (y : ∫L X Hv (σ ⊙ᵉ ν₀ m)) → ∫g X Hv (Ch.g d X c) G σ (ν₀ m) y ≡ᶠ y
  gid'Ch σ y = E σ (ν₀ _) y ∙ᶠ Ch.gid d (∫L X Hv) (c∫ d X Hv c lc) σ y
