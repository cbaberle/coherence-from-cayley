{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- A chain of maps X₀ → X₁ → … → X_d gives a strict diagram over the vertices
-- of the simplex, and so a nerve.
--
--   Chain d X     maps between consecutive vertex types, by cone
--                 recursion: the map out of vertex 0, then a chain on
--                 the base (vertices skip v);
--   hd v          the composite from vertex 0 to v;
--   g σ v         from σ's first vertex to its vertex v: hd after a
--                 transport when σ contains vertex 0, the base's g
--                 otherwise;
--   gc, gid       Nerve.Base's hypotheses: hd along equal vertices is a
--                 transport (hd-path), g after hd is hd (hd-func), and
--                 every loop transport is the identity (outer K).
--   ChainNerve    Nerve.Base.Nerve and Nerve.Uniqueness.FC at the chain, for
--                 a given composite equation cmp (at a closed triangle,
--                 reflᶠ does).
--
-- At d = 1 the edge map is ι on the nose.
------------------------------------------------------------------------

module Cayley.Comparison.Model.Nerve.Chains where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; _≡ᵉ_ ; reflᵉ ; apᵉ ; _≡ᶠ_ ; reflᶠ ; symᶠ ; apᶠ ; Thᵉ ; keep ; skip ; _⊙ᵉ_ ; ⊙ᵉ-assoc)
open import Cayley.Comparison.Model.OuterTransport using (symᵉ ; trᵉ ; _∙ᶠ_)
open import Cayley.Comparison.Model.OuterSigma using (Σᵉ ; _,ᵉ_)
open import Cayley.Comparison.Model.Terms using (⊤ₒ)
open import Cayley.Comparison.Model.Uniqueness.Statement using (ν₀ ; none ; none-⊙)
open import Cayley.Comparison.Model.Nerve.Base
open import Cayley.Comparison.Model.Nerve.Uniqueness using (module FC ; none-uniq)

------------------------------------------------------------------------
-- Generic lemmas.

loopᵉ : {I : SSet} (S : I → Set) {i : I} (e : i ≡ᵉ i) (z : S i) → trᵉ S e z ≡ᶠ z
loopᵉ S reflᵉ z = reflᶠ

trᵉ-sym-ap : {I J : SSet} (S : J → Set) (f : I → J) {i j : I} (e : i ≡ᵉ j) (z : S (f j))
           → trᵉ S (symᵉ (apᵉ f e)) z ≡ᶠ trᵉ (λ i → S (f i)) (symᵉ e) z
trᵉ-sym-ap S f reflᵉ z = reflᶠ

-- A transport along e' (through f) and then e is a loop transport.
loop2 : {I J : SSet} (S : J → Set) (f : I → J) {i i' : I} (e' : i ≡ᵉ i') (e : f i' ≡ᵉ f i) (z : S (f i))
      → trᵉ S e (trᵉ (λ t → S (f t)) e' z) ≡ᶠ z
loop2 S f e' e z = apᶠ (trᵉ S e) (trᵉ-ap S f e' z) ∙ᶠ trᵉ-∙ S (apᵉ f e') e z ∙ᶠ loopᵉ S (apᵉ f e' ∙ᵉ e) z

-- The same with the transports the other way round.
loop2' : {I J : SSet} (S : J → Set) (f : I → J) {i i' : I} (e : f i ≡ᵉ f i') (e' : i' ≡ᵉ i) (z : S (f i))
       → trᵉ (λ t → S (f t)) e' (trᵉ S e z) ≡ᶠ z
loop2' S f e e' z = trᵉ-ap S f e' _ ∙ᶠ trᵉ-∙ S e (apᵉ f e') z ∙ᶠ loopᵉ S (e ∙ᵉ apᵉ f e') z

record Fn (A B : Set) : SSet where
  constructor fn
  field app : A → B
open Fn

------------------------------------------------------------------------
-- Chains.

Chain : (d : ℕᵉ) → (Thᵉ (suc zero) (suc d) → Set) → SSet
Chain zero    X = ⊤ₒ
Chain (suc d) X = Σᵉ (Fn (X (keep (none (suc d)))) (X (skip (keep (none d))))) (λ _ → Chain d (λ v → X (skip v)))

hd : (d : ℕᵉ) (X : Thᵉ (suc zero) (suc d) → Set) → Chain d X → (v : Thᵉ (suc zero) (suc d)) → X (ν₀ d) → X v
hd d       X c              (keep t) x = trᵉ (λ t → X (keep t)) (none-uniq t) x
hd zero    X c              (skip ()) x
hd (suc d) X (fn f ,ᵉ c)    (skip v) x = hd d (λ w → X (skip w)) c v (f x)

g : (d : ℕᵉ) (X : Thᵉ (suc zero) (suc d) → Set) → Chain d X
  → {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (v : Thᵉ (suc zero) (suc m)) → X (σ ⊙ᵉ ν₀ m) → X (σ ⊙ᵉ v)
g d       X c           (keep σ') v x = hd d X c (keep σ' ⊙ᵉ v) (trᵉ X (apᵉ keep (none-⊙ σ')) x)
g zero    X c           (skip ()) v x
g (suc d) X (fn f ,ᵉ c) (skip σ') v x = g d (λ w → X (skip w)) c σ' v x

hd-path : (d : ℕᵉ) (X : Thᵉ (suc zero) (suc d) → Set) (c : Chain d X) {w w' : Thᵉ (suc zero) (suc d)} (e : w ≡ᵉ w')
          (y : X (ν₀ d)) → trᵉ X e (hd d X c w y) ≡ᶠ hd d X c w' y
hd-path d X c reflᵉ y = reflᶠ

hd-func : (d : ℕᵉ) (X : Thᵉ (suc zero) (suc d) → Set) (c : Chain d X) {l : ℕᵉ} (ρ : Thᵉ (suc l) (suc d))
          (v : Thᵉ (suc zero) (suc l)) (y : X (ν₀ d))
        → g d X c ρ v (hd d X c (ρ ⊙ᵉ ν₀ l) y) ≡ᶠ hd d X c (ρ ⊙ᵉ v) y
hd-func d       X c           {l} (keep ρ') v y =
  apᶠ (hd d X c (keep ρ' ⊙ᵉ v)) (loop2 X keep (none-uniq (ρ' ⊙ᵉ none l)) (apᵉ keep (none-⊙ ρ')) y)
hd-func zero    X c           (skip ()) v y
hd-func (suc d) X (fn f ,ᵉ c) (skip ρ') v y = hd-func d (λ w → X (skip w)) c ρ' v (f y)

gc : (d : ℕᵉ) (X : Thᵉ (suc zero) (suc d) → Set) (c : Chain d X)
     {m l : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (τ : Thᵉ (suc l) (suc m)) (v : Thᵉ (suc zero) (suc l)) (x : X (σ ⊙ᵉ ν₀ m))
   → trᵉ X (symᵉ (⊙ᵉ-assoc σ τ v)) (g d X c σ (τ ⊙ᵉ v) x)
     ≡ᶠ g d X c (σ ⊙ᵉ τ) v (trᵉ X (symᵉ (⊙ᵉ-assoc σ τ (ν₀ l))) (g d X c σ (τ ⊙ᵉ ν₀ l) x))
gc d X c {l = l} (keep σ') τ v x =
     hd-path d X c (symᵉ (⊙ᵉ-assoc (keep σ') τ v)) x'
  ∙ᶠ symᶠ (   apᶠ (g d X c (keep σ' ⊙ᵉ τ) v) (hd-path d X c (symᵉ (⊙ᵉ-assoc (keep σ') τ (ν₀ l))) x')
           ∙ᶠ hd-func d X c (keep σ' ⊙ᵉ τ) v x')
  where x' = trᵉ X (apᵉ keep (none-⊙ σ')) x
gc zero    X c           (skip ()) τ v x
gc (suc d) X (fn f ,ᵉ c) {l = l} (skip σ') τ v x =
     trᵉ-sym-ap X skip (⊙ᵉ-assoc σ' τ v) _
  ∙ᶠ gc d (λ w → X (skip w)) c σ' τ v x
  ∙ᶠ apᶠ (g d (λ w → X (skip w)) c (σ' ⊙ᵉ τ) v) (symᶠ (trᵉ-sym-ap X skip (⊙ᵉ-assoc σ' τ (ν₀ l)) _))

gid : (d : ℕᵉ) (X : Thᵉ (suc zero) (suc d) → Set) (c : Chain d X) {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d))
      (x : X (σ ⊙ᵉ ν₀ m)) → g d X c σ (ν₀ m) x ≡ᶠ x
gid d       X c           {m} (keep σ') x = loop2' X keep (apᵉ keep (none-⊙ σ')) (none-uniq (σ' ⊙ᵉ none m)) x
gid zero    X c           (skip ()) x
gid (suc d) X (fn f ,ᵉ c) (skip σ') x = gid d (λ w → X (skip w)) c σ' x

------------------------------------------------------------------------
-- The nerve of a chain, and FC.

module ChainNerve (d : ℕᵉ) (X : Thᵉ (suc zero) (suc d) → Set) (c : Chain d X) (cmp : Mv.CmpTy X (g d X c)) where
  open Nerve X (g d X c) (gc d X c) cmp public
  open FC X (g d X c) (gc d X c) cmp (gid d X c) public using (FCface)
