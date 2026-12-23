{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- The nerve of a commuting diagram of maps between types, as a closed type
-- of the simplicial model.
--
-- At an edge it is the type of paths g x₀ ≡ x₁, and at a triangle the type
-- of triangles of such paths.  With the types of objects of a chain of
-- graphs as vertices, this is the model's type of objects.
--
-- Data (module Nerve): vertex types X v, and for every face σ and vertex
-- v of σ a map g σ v from σ's first vertex to v, strictly functorial up
-- to transport along ⊙ᵉ-assoc (gc), and at every 2-face σ the composite
-- equation cmp (Mv.CmpTy: the moved 02 map is the composite of the moved
-- 01 and 12 maps, outer, as functions; reflᶠ at closed faces of a chain).
-- A chain of functions gives such data (Nerve.Chains); so do the face
-- embeddings.
--
--   O K          the tower: at a vertex v the label is X v; at an edge
--                σ over (x₀, x₁) it is  g σ ν₁ x₀ ≡ x₁  (for d = 1 this
--                is  ι o₁ ≡ o₂); at a 2-face σ it is
--                NatTri's TriO (Triangles.Objects.ObjT) at the boundary's
--                edge paths moved to σ's vertices (01, 12, and 02 moved
--                further along cmp σ: Letters.Base's P01, P12, P02), so at a
--                closed triangle with cmp := reflᶠ it is TriO on the raw
--                paths; at a face of dimension ≥ 3 over a boundary q it is
--                the fibre of the canonical boundary map:  Σ a. φ σ s a ≡ q;
--   φ K σ s x    the canonical boundary over σ at a first-vertex value
--                x, at every closure s of ε (closures of ε are stuck at
--                a variable level, so φ is defined at all of them);
--   can          its labels: g at vertices, inn of an outer path at
--                edges, at 2-faces baseG (tri3 of triO-inn at the edge
--                paths, Letters.Base's base) at the face's own canonical
--                boundary coerced along nat, (transported value , inn
--                nat) above;
--   nat          φ commutes with restriction (outer):
--                  φ (σ ⊙ τ) (res s) (tr0 σ τ x) ≡ᶠ dres σ τ s (φ σ s x),
--                by recursion on the level: the lower part by apdCoe
--                along ε's dec-res, each label by gc and outer K; at 2-faces
--                both sides are baseG coerced along outer paths (coe2,
--                trG-can), equal by outer K; no other coherence is needed.
--
-- NerveB holds the parts that do not need cmp (tr0, pa3, vtx, edgeP;
-- Strict.HigherLevels's ∫-nerve uses it).  Inside the mutual block every use
-- of the tower is inline: a helper without the level argument would break
-- the termination checker's size-change cycles.  The labels of dimension ≥ 3
-- are fibres and the 2-face labels are triangles of paths over the edges, so
-- their sections are determined by the first vertex (FC, Nerve.Uniqueness).
------------------------------------------------------------------------

module Cayley.Comparison.Model.Nerve.Base where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; _≡ᵉ_ ; reflᵉ ; apᵉ ; _≡ᶠ_ ; reflᶠ ; symᶠ ; apᶠ ; coeᶠ ; Thᵉ ; done ; keep ; skip ; _⊙ᵉ_ ; ⊙ᵉ-assoc ; ix ; tab ; ix-tab ; tab-cong)
open import Cayley.Comparison.Model.OuterTransport using (symᵉ ; trᵉ ; trF ; trG ; _∙ᶠ_)
open import Cayley.Comparison.Model.OuterSigma using (ttᵉ ; _,ᵉ_)
open import Cayley.Comparison.Model.OuterPairs using (pairᶠ ; coe-tab)
open import Cayley.Comparison.Model.Contexts
open import Cayley.Comparison.Model.Terms using (ε ; εpt ; εdr)
open import Cayley.Comparison.Model.Uniqueness.Statement using (inn ; ν₀)
open import Cayley.Comparison.Naturality.Triangles.Objects using (module ObjT)
open import Cayley.Comparison.Model.Nerve.Coercions using (module PkgX ; triO-inn ; tri3)

------------------------------------------------------------------------
-- Generic outer lemmas.

-- Inner paths from outer equalities are canonical (outer K).
inn-irr : {A : Set} {x y : A} (h h' : x ≡ᶠ y) → inn h ≡ᶠ inn h'
inn-irr reflᶠ reflᶠ = reflᶠ

_∙ᵉ_ : {A : SSet} {x y z : A} → x ≡ᵉ y → y ≡ᵉ z → x ≡ᵉ z
reflᵉ ∙ᵉ q = q

trᵉ-∙ : {I : SSet} (S : I → Set) {i j k : I} (e : i ≡ᵉ j) (e' : j ≡ᵉ k) (z : S i)
      → trᵉ S e' (trᵉ S e z) ≡ᶠ trᵉ S (e ∙ᵉ e') z
trᵉ-∙ S reflᵉ e' z = reflᶠ

trᵉ-ap : {I J : SSet} (S : J → Set) (f : I → J) {i j : I} (e : i ≡ᵉ j) (z : S (f i))
       → trᵉ (λ i → S (f i)) e z ≡ᶠ trᵉ S (apᵉ f e) z
trᵉ-ap S f reflᵉ z = reflᶠ

-- Two composites of transports with the same endpoints agree (outer K).
tt2 : {I : SSet} (S : I → Set) {i j j' k : I} (e₁ : i ≡ᵉ j) (e₂ : j ≡ᵉ k) (e₃ : i ≡ᵉ j') (e₄ : j' ≡ᵉ k) (z : S i)
    → trᵉ S e₂ (trᵉ S e₁ z) ≡ᶠ trᵉ S e₄ (trᵉ S e₃ z)
tt2 S reflᵉ reflᵉ reflᵉ reflᵉ z = reflᶠ

-- A family G constant in the point and values.
trG-cst : {I : SSet} {S : I → Set} {T U : (i : I) → S i → Set} (A : I → Set) {i j : I} (e : i ≡ᵉ j)
          {s : S i} {s' : S j} (p : trᵉ S e s ≡ᶠ s') {t : T i s} {t' : T j s'} (pt : trF T e p t ≡ᶠ t')
          {u : U i s} {u' : U j s'} (pu : trF U e p u ≡ᶠ u') (z : A i)
        → trG {T = T} {U = U} (λ i _ _ _ → A i) e p pt pu z ≡ᶠ trᵉ A e z
trG-cst A reflᵉ reflᶠ reflᶠ reflᶠ z = reflᶠ

coe-cst : {C : Set} (A : Set) {q q' : C} (P : q ≡ᶠ q') (z : A) → coeᶠ (apᶠ (λ _ → A) P) z ≡ᶠ z
coe-cst A reflᶠ z = reflᶠ

-- Families of identity types: an inn goes to an inn.
coeI : {C : Set} {W : C → Set} (L R : (q : C) → W q) {a a' : C} → a ≡ᶠ a' → L a ≡ᶠ R a → L a' ≡ᶠ R a'
coeI L R reflᶠ h = h

coe-inn : {C : Set} {W : C → Set} (L R : (q : C) → W q) {a a' : C} (P : a ≡ᶠ a') (h : L a ≡ᶠ R a)
        → coeᶠ (apᶠ (λ q → L q ≡ R q) P) (inn h) ≡ᶠ inn (coeI L R P h)
coe-inn L R reflᶠ h = reflᶠ

trG-inn : {I : SSet} {S : I → Set} {T U : (i : I) → S i → Set} {W : (i : I) (s : S i) → T i s → U i s → Set}
          (L R : (i : I) (s : S i) (t : T i s) (u : U i s) → W i s t u)
          {i j : I} (e : i ≡ᵉ j) {s : S i} {s' : S j} (p : trᵉ S e s ≡ᶠ s') {t : T i s} {t' : T j s'} (pt : trF T e p t ≡ᶠ t')
          {u : U i s} {u' : U j s'} (pu : trF U e p u ≡ᶠ u') (h : L i s t u ≡ᶠ R i s t u) (h' : L j s' t' u' ≡ᶠ R j s' t' u')
        → trG {T = T} {U = U} (λ i s t u → L i s t u ≡ R i s t u) e p pt pu (inn h) ≡ᶠ inn h'
trG-inn L R reflᵉ reflᶠ reflᶠ reflᶠ h h' = inn-irr h h'

-- Fibre families: (value , inn path) goes to (value , inn path).
coe-fib : {C C' : Set} (A : Set) (F : A → C') (H : C → C') {q q' : C} (P : q ≡ᶠ q') (a : A) (h : F a ≡ᶠ H q)
          (h' : F a ≡ᶠ H q')
        → coeᶠ (apᶠ (λ q → Σ A (λ a → F a ≡ H q)) P) (a , inn h) ≡ᶠ (a , inn h')
coe-fib A F H reflᶠ a h h' = apᶠ (λ z → (a , z)) (inn-irr h h')

trG-fib : {I : SSet} {S : I → Set} {T U : (i : I) → S i → Set} (A : I → Set) (F : (i : I) (s : S i) → A i → U i s)
          {i j : I} (e : i ≡ᵉ j) {s : S i} {s' : S j} (p : trᵉ S e s ≡ᶠ s') {t : T i s} {t' : T j s'} (pt : trF T e p t ≡ᶠ t')
          {u : U i s} {u' : U j s'} (pu : trF U e p u ≡ᶠ u') (a : A i) (h : F i s a ≡ᶠ u) (a' : A j)
          (pa : trᵉ A e a ≡ᶠ a') (h' : F j s' a' ≡ᶠ u')
        → trG {T = T} {U = U} (λ i s t u → Σ (A i) (λ a → F i s a ≡ u)) e p pt pu (a , inn h) ≡ᶠ (a' , inn h')
trG-fib A F reflᵉ reflᶠ reflᶠ reflᶠ a h a' reflᶠ h' = apᶠ (λ z → (a , z)) (inn-irr h h')

-- Coercions along two outer paths with the same ends agree (outer K).
coe-irr : {D : Set} (L : D → Set) {a b : D} (N N' : a ≡ᶠ b) (z : L a) → coeᶠ (apᶠ L N) z ≡ᶠ coeᶠ (apᶠ L N') z
coe-irr L reflᶠ reflᶠ z = reflᶠ

-- Labels coerced along an outer path from a canonical boundary: a further
-- coercion (along a family through f) is one such coercion.
coe2 : {C D : Set} (L : D → Set) (f : C → D) {a : D} {c c' : C} (N : a ≡ᶠ f c) (P : c ≡ᶠ c') (N' : a ≡ᶠ f c') (z : L a)
     → coeᶠ (apᶠ (λ q → L (f q)) P) (coeᶠ (apᶠ L N) z) ≡ᶠ coeᶠ (apᶠ L N') z
coe2 L f N reflᶠ N' z = coe-irr L N N' z

-- … and so is its transport by trG (dlab), for a base section b uniform in
-- the face.
trG-can : {I : SSet} {S : I → Set} {T U : (i : I) → S i → Set} {A : I → Set}
          (G : (i : I) (s : S i) → T i s → U i s → Set) (F : (i : I) (s : S i) → A i → U i s)
          (b : (i : I) (s : S i) (t : T i s) (a : A i) → G i s t (F i s a))
          {i j : I} (e : i ≡ᵉ j) {s : S i} {s' : S j} (p : trᵉ S e s ≡ᶠ s') {t : T i s} {t' : T j s'} (pt : trF T e p t ≡ᶠ t')
          {u : U i s} {u' : U j s'} (pu : trF U e p u ≡ᶠ u') (a : A i) (N : F i s a ≡ᶠ u) (a' : A j)
          (pa : trᵉ A e a ≡ᶠ a') (N' : F j s' a' ≡ᶠ u')
        → trG G e p pt pu (coeᶠ (apᶠ (G i s t) N) (b i s t a)) ≡ᶠ coeᶠ (apᶠ (G j s' t') N') (b j s' t' a')
trG-can G F b reflᵉ reflᶠ reflᶠ reflᶠ a N a' reflᶠ N' = coe-irr (G _ _ _) N N' (b _ _ _ a)

-- The second vertex of an edge.
ν₁' : Thᵉ (suc zero) (suc (suc zero))
ν₁' = skip (keep done)

-- Indices of a 2-face (Letters.Base re-exports them).
module NvIx where
  ₑ1 ₑ2 ₑ3 : ℕᵉ
  ₑ1 = suc zero
  ₑ2 = suc ₑ1
  ₑ3 = suc ₑ2

  e01 e02 e12 : Thᵉ ₑ2 ₑ3
  e01 = keep (keep (skip done))
  e02 = keep (skip (keep done))
  e12 = skip (keep (keep done))

open NvIx

-- The maps of a 2-face's edges, moved to its vertices, and the composite
-- equation cmp (Letters.Base re-exports these).
module Mv {d : ℕᵉ} (X : Thᵉ ₑ1 (suc d) → Set)
          (g : {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (v : Thᵉ ₑ1 (suc m)) → X (σ ⊙ᵉ ν₀ m) → X (σ ⊙ᵉ v)) where

  a₀ : (σ : Thᵉ ₑ3 (suc d)) (e : Thᵉ ₑ2 ₑ3) → σ ⊙ᵉ (e ⊙ᵉ ν₀ ₑ1) ≡ᵉ (σ ⊙ᵉ e) ⊙ᵉ ν₀ ₑ1
  a₀ σ e = symᵉ (⊙ᵉ-assoc σ e (ν₀ ₑ1))

  a₁ : (σ : Thᵉ ₑ3 (suc d)) (e : Thᵉ ₑ2 ₑ3) → σ ⊙ᵉ (e ⊙ᵉ ν₁') ≡ᵉ (σ ⊙ᵉ e) ⊙ᵉ ν₁'
  a₁ σ e = symᵉ (⊙ᵉ-assoc σ e ν₁')

  ισ : (σ : Thᵉ ₑ3 (suc d)) (e : Thᵉ ₑ2 ₑ3) → X (σ ⊙ᵉ (e ⊙ᵉ ν₀ ₑ1)) → X (σ ⊙ᵉ (e ⊙ᵉ ν₁'))
  ισ σ e = PkgX.trι X (a₀ σ e) (a₁ σ e) (g (σ ⊙ᵉ e) ν₁')

  -- The composite of the 01- and 12-maps.
  ι₁₃ : (σ : Thᵉ ₑ3 (suc d)) → X (σ ⊙ᵉ (e01 ⊙ᵉ ν₀ ₑ1)) → X (σ ⊙ᵉ (e12 ⊙ᵉ ν₁'))
  ι₁₃ σ a = ισ σ e12 (ισ σ e01 a)

  CmpTy : SSet
  CmpTy = (σ : Thᵉ ₑ3 (suc d)) → ισ σ e02 ≡ᶠ ι₁₃ σ

------------------------------------------------------------------------
-- The nerve.

module NerveB {d : ℕᵉ} (X : Thᵉ (suc zero) (suc d) → Set)
             (g : {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (v : Thᵉ (suc zero) (suc m)) → X (σ ⊙ᵉ ν₀ m) → X (σ ⊙ᵉ v))
             (gc : {m l : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (τ : Thᵉ (suc l) (suc m)) (v : Thᵉ (suc zero) (suc l))
                   (x : X (σ ⊙ᵉ ν₀ m))
                 → trᵉ X (symᵉ (⊙ᵉ-assoc σ τ v)) (g σ (τ ⊙ᵉ v) x)
                   ≡ᶠ g (σ ⊙ᵉ τ) v (trᵉ X (symᵉ (⊙ᵉ-assoc σ τ (ν₀ l))) (g σ (τ ⊙ᵉ ν₀ l) x))) where

  -- The first vertex of σ ⊙ τ, reached from σ's.
  tr0 : {m l : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (τ : Thᵉ (suc l) (suc m)) → X (σ ⊙ᵉ ν₀ m) → X ((σ ⊙ᵉ τ) ⊙ᵉ ν₀ l)
  tr0 {m} {l} σ τ x = trᵉ X (symᵉ (⊙ᵉ-assoc σ τ (ν₀ l))) (g σ (τ ⊙ᵉ ν₀ l) x)

  -- g along an equality of vertices.
  g-path : {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) {w w' : Thᵉ (suc zero) (suc m)} (P : w ≡ᵉ w') (x : X (σ ⊙ᵉ ν₀ m))
         → trᵉ X (apᵉ (σ ⊙ᵉ_) P) (g σ w x) ≡ᶠ g σ w' x
  g-path σ reflᵉ x = reflᶠ

  -- The first values along σ, τ, υ agree.
  pa3 : {m l n : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (τ : Thᵉ (suc l) (suc m)) (υ : Thᵉ (suc n) (suc l)) (x : X (σ ⊙ᵉ ν₀ m))
      → trᵉ (λ i → X (i ⊙ᵉ ν₀ n)) (symᵉ (⊙ᵉ-assoc σ τ υ)) (tr0 σ (τ ⊙ᵉ υ) x) ≡ᶠ tr0 (σ ⊙ᵉ τ) υ (tr0 σ τ x)
  pa3 {n = n} σ τ υ x =
       trᵉ-ap X (_⊙ᵉ ν₀ n) (symᵉ (⊙ᵉ-assoc σ τ υ)) _
    ∙ᶠ tt2 X (symᵉ (⊙ᵉ-assoc σ (τ ⊙ᵉ υ) (ν₀ n))) (apᵉ (_⊙ᵉ ν₀ n) (symᵉ (⊙ᵉ-assoc σ τ υ)))
             (apᵉ (σ ⊙ᵉ_) (⊙ᵉ-assoc τ υ (ν₀ n)) ∙ᵉ symᵉ (⊙ᵉ-assoc σ τ (υ ⊙ᵉ ν₀ n))) (symᵉ (⊙ᵉ-assoc (σ ⊙ᵉ τ) υ (ν₀ n)))
             (g σ ((τ ⊙ᵉ υ) ⊙ᵉ ν₀ n) x)
    ∙ᶠ apᶠ (trᵉ X (symᵉ (⊙ᵉ-assoc (σ ⊙ᵉ τ) υ (ν₀ n))))
           (symᶠ (trᵉ-∙ X (apᵉ (σ ⊙ᵉ_) (⊙ᵉ-assoc τ υ (ν₀ n))) (symᵉ (⊙ᵉ-assoc σ τ (υ ⊙ᵉ ν₀ n))) (g σ ((τ ⊙ᵉ υ) ⊙ᵉ ν₀ n) x))
            ∙ᶠ apᶠ (trᵉ X (symᵉ (⊙ᵉ-assoc σ τ (υ ⊙ᵉ ν₀ n)))) (g-path σ (⊙ᵉ-assoc τ υ (ν₀ n)) x)
            ∙ᶠ gc σ τ (υ ⊙ᵉ ν₀ n) x)

  -- The vertex labels of a restricted canonical boundary.
  vtx : {m l : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (τ : Thᵉ (suc l) (suc m)) (υ : Thᵉ (suc zero) (suc l))
        (s : CS (suc zero) (ε (suc zero) {d}) σ) (x : X (σ ⊙ᵉ ν₀ m))
      → dlab zero (ε (suc zero)) ttᵉ (λ i _ _ _ → X i) σ τ υ s tt (ix {suc zero} {suc m} {λ t → X (σ ⊙ᵉ t)} (tab (λ τ' → g σ τ' x)) (τ ⊙ᵉ υ))
        ≡ᶠ trᵉ X (symᵉ (⊙ᵉ-assoc σ τ υ)) (g σ (τ ⊙ᵉ υ) x)
  vtx σ τ υ s x =
       apᶠ (dlab zero (ε (suc zero)) ttᵉ (λ i _ _ _ → X i) σ τ υ s tt) (ix-tab {P = λ t → X (σ ⊙ᵉ t)} (λ τ' → g σ τ' x) (τ ⊙ᵉ υ))
    ∙ᶠ trG-cst X (symᵉ (⊙ᵉ-assoc σ τ υ)) _ _ _ (g σ (τ ⊙ᵉ υ) x)

  edgeP : {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (τ : Thᵉ (suc (suc zero)) (suc m)) (x : X (σ ⊙ᵉ ν₀ m))
        → g (σ ⊙ᵉ τ) ν₁' (dlab zero (ε (suc zero)) ttᵉ (λ i _ _ _ → X i) σ τ (keep (skip done)) (εpt (suc zero) σ) tt
                               (ix {suc zero} {suc m} {λ t → X (σ ⊙ᵉ t)} (tab (λ τ' → g σ τ' x)) (τ ⊙ᵉ keep (skip done))))
          ≡ᶠ dlab zero (ε (suc zero)) ttᵉ (λ i _ _ _ → X i) σ τ ν₁' (εpt (suc zero) σ) tt (ix {suc zero} {suc m} {λ t → X (σ ⊙ᵉ t)} (tab (λ τ' → g σ τ' x)) (τ ⊙ᵉ ν₁'))
  edgeP σ τ x =
       apᶠ (g (σ ⊙ᵉ τ) ν₁') (vtx σ τ (keep (skip done)) (εpt (suc zero) σ) x)
    ∙ᶠ symᶠ (gc σ τ ν₁' x)
    ∙ᶠ symᶠ (vtx σ τ ν₁' (εpt (suc zero) σ) x)

module Nerve {d : ℕᵉ} (X : Thᵉ (suc zero) (suc d) → Set)
             (g : {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (v : Thᵉ (suc zero) (suc m)) → X (σ ⊙ᵉ ν₀ m) → X (σ ⊙ᵉ v))
             (gc : {m l : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (τ : Thᵉ (suc l) (suc m)) (v : Thᵉ (suc zero) (suc l))
                   (x : X (σ ⊙ᵉ ν₀ m))
                 → trᵉ X (symᵉ (⊙ᵉ-assoc σ τ v)) (g σ (τ ⊙ᵉ v) x)
                   ≡ᶠ g (σ ⊙ᵉ τ) v (trᵉ X (symᵉ (⊙ᵉ-assoc σ τ (ν₀ l))) (g σ (τ ⊙ᵉ ν₀ l) x)))
             (cmp : Mv.CmpTy X g) where

  open NerveB X g gc public
  open Mv X g
  open PkgX X

  -- The canonical triangle label (Letters.Base's base), from outer edge
  -- paths, at any moved vertex values.
  baseG : (σ : Thᵉ ₑ3 (suc d))
          {x₀ : X (σ ⊙ᵉ (e01 ⊙ᵉ ν₀ ₑ1))} {x₁ : X (σ ⊙ᵉ (e01 ⊙ᵉ ν₁'))} {x₂ : X (σ ⊙ᵉ (e12 ⊙ᵉ ν₁'))}
          {y₀ : X ((σ ⊙ᵉ e01) ⊙ᵉ ν₀ ₑ1)} {y₁ : X ((σ ⊙ᵉ e01) ⊙ᵉ ν₁')}
          {z₀ : X ((σ ⊙ᵉ e12) ⊙ᵉ ν₀ ₑ1)} {z₁ : X ((σ ⊙ᵉ e12) ⊙ᵉ ν₁')}
          {w₀ : X ((σ ⊙ᵉ e02) ⊙ᵉ ν₀ ₑ1)} {w₁ : X ((σ ⊙ᵉ e02) ⊙ᵉ ν₁')}
          (p₀ : trᵉ X (a₀ σ e01) x₀ ≡ᶠ y₀) (p₁ : trᵉ X (a₁ σ e01) x₁ ≡ᶠ y₁)
          (q₀ : trᵉ X (a₀ σ e12) x₁ ≡ᶠ z₀) (q₁ : trᵉ X (a₁ σ e12) x₂ ≡ᶠ z₁)
          (r₀ : trᵉ X (a₀ σ e02) x₀ ≡ᶠ w₀) (r₁ : trᵉ X (a₁ σ e02) x₂ ≡ᶠ w₁)
          (h01 : g (σ ⊙ᵉ e01) ν₁' y₀ ≡ᶠ y₁) (h12 : g (σ ⊙ᵉ e12) ν₁' z₀ ≡ᶠ z₁) (h02 : g (σ ⊙ᵉ e02) ν₁' w₀ ≡ᶠ w₁)
        → ObjT.TriO (ισ σ e01) (ισ σ e12) (trp (a₀ σ e01) (a₁ σ e01) (g (σ ⊙ᵉ e01) ν₁') p₀ p₁ (inn h01))
                                          (trp (a₀ σ e12) (a₁ σ e12) (g (σ ⊙ᵉ e12) ν₁') q₀ q₁ (inn h12))
                                          (trpc (cmp σ) (trp (a₀ σ e02) (a₁ σ e02) (g (σ ⊙ᵉ e02) ν₁') r₀ r₁ (inn h02)))
  baseG σ p₀ p₁ q₀ q₁ r₀ r₁ h01 h12 h02 =
    tri3 (ισ σ e01) (ισ σ e12)
         (trp-inn (a₀ σ e01) (a₁ σ e01) (g (σ ⊙ᵉ e01) ν₁') p₀ p₁ h01)
         (trp-inn (a₀ σ e12) (a₁ σ e12) (g (σ ⊙ᵉ e12) ν₁') q₀ q₁ h12)
         (apᶠ (trpc (cmp σ)) (trp-inn (a₀ σ e02) (a₁ σ e02) (g (σ ⊙ᵉ e02) ν₁') r₀ r₁ h02) ∙ᶠ trpc-inn (cmp σ) _)
         (triO-inn (ισ σ e01) (ισ σ e12) _ _ _)

  mutual
    O : (K : ℕᵉ) → DTw K (ε K {d})
    O zero    = ttᵉ
    O (suc K) = O K ,ᵉ Lab K

    Lab : (K : ℕᵉ) (σ : Thᵉ (suc K) (suc d)) (s : CS K (ε K {d}) σ) → ⊤ → DSk K (ε K) (O K) σ s → Set
    Lab zero             σ s t q = X σ
    Lab (suc zero)       σ s t q = g σ ν₁' (fst (snd q)) ≡ fst (snd (snd q))
    Lab (suc (suc zero)) σ s t q =
      ObjT.TriO (ισ σ e01) (ισ σ e12)
        (trp (a₀ σ e01) (a₁ σ e01) (g (σ ⊙ᵉ e01) ν₁') (symᶠ (trG-cst X _ _ _ _ _)) (symᶠ (trG-cst X _ _ _ _ _)) (fst (fst (snd q))))
        (trp (a₀ σ e12) (a₁ σ e12) (g (σ ⊙ᵉ e12) ν₁') (symᶠ (trG-cst X _ _ _ _ _)) (symᶠ (trG-cst X _ _ _ _ _)) (fst (fst (snd (snd q)))))
        (trpc (cmp σ) (trp (a₀ σ e02) (a₁ σ e02) (g (σ ⊙ᵉ e02) ν₁') (symᶠ (trG-cst X _ _ _ _ _)) (symᶠ (trG-cst X _ _ _ _ _))
                           (fst (snd (fst (snd q))))))
    Lab (suc (suc (suc j))) σ s t q = Σ (X (σ ⊙ᵉ ν₀ (suc (suc (suc j))))) (λ a → φ (suc (suc (suc j))) σ s a ≡ q)

    φ : (K : ℕᵉ) {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (s : CS K (ε K {d}) σ) → X (σ ⊙ᵉ ν₀ m) → DSk K (ε K) (O K) σ s
    φ zero    σ s x = tt
    φ (suc K) σ s x = φ K σ (εpt K σ) x , tab (λ τ → can K σ τ x)

    can : (K : ℕᵉ) {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (τ : Thᵉ (suc K) (suc m)) (x : X (σ ⊙ᵉ ν₀ m))
        → Lab K (σ ⊙ᵉ τ) (res K (ε K) σ τ (εpt K σ)) tt (dres K (ε K) (O K) σ τ (εpt K σ) (φ K σ (εpt K σ) x))
    can zero          σ τ x = g σ τ x
    can (suc zero)    σ τ x = inn (edgeP σ τ x)
    can (suc (suc zero)) σ τ x =
      coeᶠ (apᶠ (Lab (suc (suc zero)) (σ ⊙ᵉ τ) (res (suc (suc zero)) (ε (suc (suc zero))) σ τ (εpt (suc (suc zero)) σ)) tt) (nat (suc (suc zero)) σ τ (εpt (suc (suc zero)) σ) x))
           (baseG (σ ⊙ᵉ τ) _ _ _ _ _ _ (edgeP (σ ⊙ᵉ τ) e01 (tr0 σ τ x)) (edgeP (σ ⊙ᵉ τ) e12 (tr0 σ τ x))
                  (edgeP (σ ⊙ᵉ τ) e02 (tr0 σ τ x)))
    can (suc (suc (suc j))) σ τ x = tr0 σ τ x , inn (nat (suc (suc (suc j))) σ τ (εpt (suc (suc (suc j))) σ) x)

    nat : (K : ℕᵉ) {m l : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (τ : Thᵉ (suc l) (suc m)) (s : CS K (ε K {d}) σ)
          (x : X (σ ⊙ᵉ ν₀ m))
        → φ K (σ ⊙ᵉ τ) (res K (ε K) σ τ s) (tr0 σ τ x) ≡ᶠ dres K (ε K) (O K) σ τ s (φ K σ s x)
    nat zero    σ τ s x = reflᶠ
    nat (suc K) {m} {l} σ τ s x =
      pairᶠ P₁ (coe-tab (λ q' υ → Lab K ((σ ⊙ᵉ τ) ⊙ᵉ υ) (res K (ε K) (σ ⊙ᵉ τ) υ (εpt K (σ ⊙ᵉ τ))) tt
                                          (dres K (ε K) (O K) (σ ⊙ᵉ τ) υ (εpt K (σ ⊙ᵉ τ)) q'))
                        P₁ (λ υ → can K (σ ⊙ᵉ τ) υ (tr0 σ τ x))
                ∙ᶠ tab-cong {suc K} {suc l} _ _ (λ υ → step K σ τ υ s x P₁))
      where
        D = DSk K (ε K) (O K) (σ ⊙ᵉ τ)
        P₁ : φ K (σ ⊙ᵉ τ) (εpt K (σ ⊙ᵉ τ)) (tr0 σ τ x) ≡ᶠ dq₁ K (ε (suc K)) (O K) σ τ s (φ K σ (εpt K σ) x)
        P₁ =   symᶠ (apdCoe D (λ c → φ K (σ ⊙ᵉ τ) c (tr0 σ τ x)) (symᶠ (εdr K σ τ)))
            ∙ᶠ apᶠ (coeᶠ (apᶠ D (symᶠ (εdr K σ τ)))) (nat K σ τ (εpt K σ) x)

    step : (K : ℕᵉ) {m l : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (τ : Thᵉ (suc l) (suc m)) (υ : Thᵉ (suc K) (suc l))
           (s : CS (suc K) (ε (suc K) {d}) σ) (x : X (σ ⊙ᵉ ν₀ m))
           (P : φ K (σ ⊙ᵉ τ) (εpt K (σ ⊙ᵉ τ)) (tr0 σ τ x) ≡ᶠ dq₁ K (ε (suc K)) (O K) σ τ s (φ K σ (εpt K σ) x))
         → coeᶠ (apᶠ (λ q' → Lab K ((σ ⊙ᵉ τ) ⊙ᵉ υ) (res K (ε K) (σ ⊙ᵉ τ) υ (εpt K (σ ⊙ᵉ τ))) tt
                                 (dres K (ε K) (O K) (σ ⊙ᵉ τ) υ (εpt K (σ ⊙ᵉ τ)) q')) P)
                 (can K (σ ⊙ᵉ τ) υ (tr0 σ τ x))
           ≡ᶠ dlab K (ε (suc K)) (O K) (Lab K) σ τ υ s (φ K σ (εpt K σ) x) (ix {suc K} {suc m} {λ t → Lab K (σ ⊙ᵉ t) (res K (ε K) σ t (εpt K σ)) tt (dres K (ε K) (O K) σ t (εpt K σ) (φ K σ (εpt K σ) x))}
                  (tab (λ τ' → can K σ τ' x)) (τ ⊙ᵉ υ))
    step zero σ τ υ s x P =
         coe-cst (X ((σ ⊙ᵉ τ) ⊙ᵉ υ)) P (g (σ ⊙ᵉ τ) υ (tr0 σ τ x))
      ∙ᶠ symᶠ (gc σ τ υ x)
      ∙ᶠ symᶠ (vtx σ τ υ s x)
    step (suc zero) σ τ υ s x P =
         coe-inn (λ q' → g ((σ ⊙ᵉ τ) ⊙ᵉ υ) ν₁' (fst (snd (dres (suc zero) (ε (suc zero)) (O (suc zero)) (σ ⊙ᵉ τ) υ (εpt (suc zero) (σ ⊙ᵉ τ)) q'))))
                 (λ q' → fst (snd (snd (dres (suc zero) (ε (suc zero)) (O (suc zero)) (σ ⊙ᵉ τ) υ (εpt (suc zero) (σ ⊙ᵉ τ)) q'))))
                 P (edgeP (σ ⊙ᵉ τ) υ (tr0 σ τ x))
      ∙ᶠ symᶠ (   apᶠ (dlab (suc zero) (ε (suc (suc zero))) (O (suc zero)) (Lab (suc zero)) σ τ υ s (φ (suc zero) σ (εpt (suc zero) σ) x))
                      (ix-tab {P = λ t → Lab (suc zero) (σ ⊙ᵉ t) (res (suc zero) (ε (suc zero)) σ t (εpt (suc zero) σ)) tt (dres (suc zero) (ε (suc zero)) (O (suc zero)) σ t (εpt (suc zero) σ) (φ (suc zero) σ (εpt (suc zero) σ) x))}
                              (λ τ' → can (suc zero) σ τ' x) (τ ⊙ᵉ υ))
               ∙ᶠ trG-inn (λ i s t u → g i ν₁' (fst (snd u))) (λ i s t u → fst (snd (snd u)))
                          (symᵉ (⊙ᵉ-assoc σ τ υ)) _ _ _ (edgeP σ (τ ⊙ᵉ υ) x) _)
    step (suc (suc zero)) σ τ υ s x P =
         coe2 (Lab (suc (suc zero)) ((σ ⊙ᵉ τ) ⊙ᵉ υ) (res (suc (suc zero)) (ε (suc (suc zero))) (σ ⊙ᵉ τ) υ (εpt (suc (suc zero)) (σ ⊙ᵉ τ))) tt)
              (dres (suc (suc zero)) (ε (suc (suc zero))) (O (suc (suc zero))) (σ ⊙ᵉ τ) υ (εpt (suc (suc zero)) (σ ⊙ᵉ τ)))
              (nat (suc (suc zero)) (σ ⊙ᵉ τ) υ (εpt (suc (suc zero)) (σ ⊙ᵉ τ)) (tr0 σ τ x)) P (nat (suc (suc zero)) (σ ⊙ᵉ τ) υ (εpt (suc (suc zero)) (σ ⊙ᵉ τ)) (tr0 σ τ x) ∙ᶠ apᶠ (dres (suc (suc zero)) (ε (suc (suc zero))) (O (suc (suc zero))) (σ ⊙ᵉ τ) υ (εpt (suc (suc zero)) (σ ⊙ᵉ τ))) P)
              (baseG ((σ ⊙ᵉ τ) ⊙ᵉ υ) _ _ _ _ _ _ (edgeP ((σ ⊙ᵉ τ) ⊙ᵉ υ) e01 (tr0 (σ ⊙ᵉ τ) υ (tr0 σ τ x))) (edgeP ((σ ⊙ᵉ τ) ⊙ᵉ υ) e12 (tr0 (σ ⊙ᵉ τ) υ (tr0 σ τ x)))
                     (edgeP ((σ ⊙ᵉ τ) ⊙ᵉ υ) e02 (tr0 (σ ⊙ᵉ τ) υ (tr0 σ τ x))))
      ∙ᶠ symᶠ (   apᶠ (dlab (suc (suc zero)) (ε (suc (suc (suc zero)))) (O (suc (suc zero))) (Lab (suc (suc zero))) σ τ υ s (φ (suc (suc zero)) σ (εpt (suc (suc zero)) σ) x))
                      (ix-tab {P = λ t → Lab (suc (suc zero)) (σ ⊙ᵉ t) (res (suc (suc zero)) (ε (suc (suc zero))) σ t (εpt (suc (suc zero)) σ)) tt (dres (suc (suc zero)) (ε (suc (suc zero))) (O (suc (suc zero))) σ t (εpt (suc (suc zero)) σ) (φ (suc (suc zero)) σ (εpt (suc (suc zero)) σ) x))}
                              (λ τ' → can (suc (suc zero)) σ τ' x) (τ ⊙ᵉ υ))
               ∙ᶠ trG-can (Lab (suc (suc zero))) (λ i c a → φ (suc (suc zero)) i c a)
                          (λ i c t a → baseG i _ _ _ _ _ _ (edgeP i e01 a) (edgeP i e12 a) (edgeP i e02 a))
                          (symᵉ (⊙ᵉ-assoc σ τ υ)) _ _ _ (tr0 σ (τ ⊙ᵉ υ) x) (nat (suc (suc zero)) σ (τ ⊙ᵉ υ) (εpt (suc (suc zero)) σ) x) (tr0 (σ ⊙ᵉ τ) υ (tr0 σ τ x))
                          (pa3 σ τ υ x) (nat (suc (suc zero)) (σ ⊙ᵉ τ) υ (εpt (suc (suc zero)) (σ ⊙ᵉ τ)) (tr0 σ τ x) ∙ᶠ apᶠ (dres (suc (suc zero)) (ε (suc (suc zero))) (O (suc (suc zero))) (σ ⊙ᵉ τ) υ (εpt (suc (suc zero)) (σ ⊙ᵉ τ))) P))
    step (suc (suc (suc j))) σ τ υ s x P =
         coe-fib (X (((σ ⊙ᵉ τ) ⊙ᵉ υ) ⊙ᵉ ν₀ (suc (suc (suc j)))))
                 (φ (suc (suc (suc j))) ((σ ⊙ᵉ τ) ⊙ᵉ υ) (res (suc (suc (suc j))) (ε (suc (suc (suc j)))) (σ ⊙ᵉ τ) υ (εpt (suc (suc (suc j))) (σ ⊙ᵉ τ))))
                 (dres (suc (suc (suc j))) (ε (suc (suc (suc j)))) (O (suc (suc (suc j)))) (σ ⊙ᵉ τ) υ (εpt (suc (suc (suc j))) (σ ⊙ᵉ τ)))
                 P (tr0 (σ ⊙ᵉ τ) υ (tr0 σ τ x)) _
                 (nat (suc (suc (suc j))) (σ ⊙ᵉ τ) υ (εpt (suc (suc (suc j))) (σ ⊙ᵉ τ)) (tr0 σ τ x)
                ∙ᶠ apᶠ (dres (suc (suc (suc j))) (ε (suc (suc (suc j)))) (O (suc (suc (suc j)))) (σ ⊙ᵉ τ) υ (εpt (suc (suc (suc j))) (σ ⊙ᵉ τ))) P)
      ∙ᶠ symᶠ (   apᶠ (dlab (suc (suc (suc j))) (ε (suc (suc (suc (suc j))))) (O (suc (suc (suc j)))) (Lab (suc (suc (suc j)))) σ τ υ s
                            (φ (suc (suc (suc j))) σ (εpt (suc (suc (suc j))) σ) x))
                      (ix-tab {P = λ t → Lab (suc (suc (suc j))) (σ ⊙ᵉ t) (res (suc (suc (suc j))) (ε (suc (suc (suc j)))) σ t (εpt (suc (suc (suc j))) σ)) tt (dres (suc (suc (suc j))) (ε (suc (suc (suc j)))) (O (suc (suc (suc j)))) σ t (εpt (suc (suc (suc j))) σ) (φ (suc (suc (suc j))) σ (εpt (suc (suc (suc j))) σ) x))}
                              (λ τ' → can (suc (suc (suc j))) σ τ' x) (τ ⊙ᵉ υ))
               ∙ᶠ trG-fib (λ i → X (i ⊙ᵉ ν₀ (suc (suc (suc j))))) (λ i s a → φ (suc (suc (suc j))) i s a)
                          (symᵉ (⊙ᵉ-assoc σ τ υ)) _ _ _ (tr0 σ (τ ⊙ᵉ υ) x) _ (tr0 (σ ⊙ᵉ τ) υ (tr0 σ τ x))
                          (pa3 σ τ υ x)
                          (nat (suc (suc (suc j))) (σ ⊙ᵉ τ) υ (εpt (suc (suc (suc j))) (σ ⊙ᵉ τ)) (tr0 σ τ x)
                ∙ᶠ apᶠ (dres (suc (suc (suc j))) (ε (suc (suc (suc j)))) (O (suc (suc (suc j)))) (σ ⊙ᵉ τ) υ (εpt (suc (suc (suc j))) (σ ⊙ᵉ τ))) P))
