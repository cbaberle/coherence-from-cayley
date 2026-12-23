{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- The relation along faces can be given separately at the faces that carry a
-- new label and at the higher ones, and the strict restriction can be
-- checked on each part.
--
-- Relations.Level asks for one relation Inv along all faces.  Hypothesis (C)
-- is stated only at the faces of the lowest dimension, which carry the
-- labels of the next level, as a family G.  Here the two presentations are
-- matched.
--
-- The cones of Relations.Level are indexed by hn : k ≤ᵉ n, but the data at
-- the label faces by h : suc k ≤ᵉ n, with the cone at ≤p h.  Since ≤p h is
-- stuck at a variable h, no definition by cases makes Inv θ ≤r (≤p h) reduce
-- to G h.  Instead (module LabelFaces):
--
--   up, pu, up-p   up : k ≤ᵉ n → suc k ≤ᵉ suc n with outer paths
--                  ≤s hn ≡ˢ ≤p (up hn) and up (≤p h) ≡ˢ ≤s h (outer
--                  equality of index proofs, with K);
--   Inv            by cases: at a label face (hm = ≤r) and hn = ≤s hn',
--                  G (up hn') at the cone moved along pu hn'; at
--                  hn = ≤r, the path to the restriction; above the label
--                  faces (hm = ≤s _), a parameter InvH;
--   Inv-β          Inv θ ≤r (≤p h) c z ≃ G h θ c z, by cases on h (≃-refl
--                  at ≤r; lemG, K on the two paths, at ≤s);
--   R.R1           the strict restriction satisfies Inv, by the same cases,
--                  from its G form (R1G) and a parameter above the label
--                  faces (R1H).
------------------------------------------------------------------------

module Cayley.Comparison.Coherence.Relations.Step03 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower
open import Cayley.Comparison.Assembly.Interface using (_≤ᵉ_ ; ≤r ; ≤s ; ≤p)

------------------------------------------------------------------------
-- Outer equality of outer terms.

data _≡ˢ_ {A : SSet} (x : A) : A → SSet where
  reflˢ : x ≡ˢ x

apˢ : {A B : SSet} (f : A → B) {x y : A} → x ≡ˢ y → f x ≡ˢ f y
apˢ f reflˢ = reflˢ

trˢ : {A : SSet} (P : A → Set) {x y : A} → x ≡ˢ y → P x → P y
trˢ P reflˢ u = u

------------------------------------------------------------------------
-- Index proofs.

up : {k n : ℕᵉ} → k ≤ᵉ n → suc k ≤ᵉ suc n
up ≤r     = ≤r
up (≤s h) = ≤s (up h)

pu : {k n : ℕᵉ} (h : k ≤ᵉ n) → ≤s h ≡ˢ ≤p (up h)
pu ≤r     = reflˢ
pu (≤s h) = apˢ ≤s (pu h)

up-p : {k n : ℕᵉ} (h : suc k ≤ᵉ n) → up (≤p h) ≡ˢ ≤s h
up-p ≤r     = reflˢ
up-p (≤s h) = apˢ ≤s (up-p h)

------------------------------------------------------------------------
-- Lev's Inv with label faces in G form.

module LabelFaces (k : ℕᵉ)
  (CS : (n : ℕᵉ) → k ≤ᵉ n → Set)
  (restr : {m n : ℕᵉ} (θ : Thᵉ (suc m) (suc n)) (hm : k ≤ᵉ m) (hn : k ≤ᵉ n) → CS n hn → CS m hm)
  -- the label-face data
  (G : {n : ℕᵉ} (h : suc k ≤ᵉ n) (θ : Thᵉ (suc k) (suc n)) → CS n (≤p h) → CS k ≤r → Set)
  -- above the label faces
  (InvH : {m n : ℕᵉ} (θ : Thᵉ (suc (suc m)) (suc n)) (hm : k ≤ᵉ m) (hn : k ≤ᵉ n) → CS n hn → CS (suc m) (≤s hm) → Set)
  where

  Inv : {m n : ℕᵉ} (θ : Thᵉ (suc m) (suc n)) (hm : k ≤ᵉ m) (hn : k ≤ᵉ n) → CS n hn → CS m hm → Set
  Inv θ ≤r ≤r       c z = restr θ ≤r ≤r c ≡ z
  Inv θ ≤r (≤s hn)  c z = G (up hn) θ (trˢ (CS _) (pu hn) c) z
  Inv θ (≤s hm) hn  c z = InvH θ hm hn c z

  -- Moving the label-face data along a pair of paths of index proofs.
  lemG : {n : ℕᵉ} (x h : suc k ≤ᵉ n) (q : x ≡ˢ h) (r : ≤p h ≡ˢ ≤p x) (θ : Thᵉ (suc k) (suc n))
         (c : CS n (≤p h)) (z : CS k ≤r)
       → G x θ (trˢ (CS n) r c) z ≃ G h θ c z
  lemG x .x reflˢ reflˢ θ c z = ≃-refl

  Inv-β : {n : ℕᵉ} (h : suc k ≤ᵉ n) (θ : Thᵉ (suc k) (suc n)) (c : CS n (≤p h)) (z : CS k ≤r)
        → Inv θ ≤r (≤p h) c z ≃ G h θ c z
  Inv-β ≤r     θ c z = ≃-refl
  Inv-β (≤s h) θ c z = lemG (up (≤p h)) (≤s h) (up-p h) (pu (≤p h)) θ c z

  -- The restriction does not see the path.
  lemR : {n : ℕᵉ} (θ : Thᵉ (suc k) (suc n)) {a b : k ≤ᵉ n} (r : a ≡ˢ b) (c : CS n a)
       → restr θ ≤r b (trˢ (CS n) r c) ≡ restr θ ≤r a c
  lemR θ reflˢ c = refl

  module R (icG : {n : ℕᵉ} (h : suc k ≤ᵉ n) (θ : Thᵉ (suc k) (suc n)) (c : CS n (≤p h)) → isContr (Σ (CS k ≤r) (G h θ c)))
           (R1G : {n : ℕᵉ} (h : suc k ≤ᵉ n) (θ : Thᵉ (suc k) (suc n)) (c : CS n (≤p h)) → G h θ c (restr θ ≤r (≤p h) c))
           (icH : {m n : ℕᵉ} (θ : Thᵉ (suc (suc m)) (suc n)) (hm : k ≤ᵉ m) (hn : k ≤ᵉ n) (c : CS n hn)
                → isContr (Σ (CS (suc m) (≤s hm)) (InvH θ hm hn c)))
           (R1H : {m n : ℕᵉ} (θ : Thᵉ (suc (suc m)) (suc n)) (hm : k ≤ᵉ m) (hn : k ≤ᵉ n) (c : CS n hn)
                → InvH θ hm hn c (restr θ (≤s hm) hn c)) where

    R1 : {m n : ℕᵉ} (θ : Thᵉ (suc m) (suc n)) (hm : k ≤ᵉ m) (hn : k ≤ᵉ n) (c : CS n hn) → Inv θ hm hn c (restr θ hm hn c)
    R1 θ ≤r ≤r      c = refl
    R1 θ ≤r (≤s hn) c =
      tr (G (up hn) θ (trˢ (CS _) (pu hn) c)) (lemR θ (pu hn) c) (R1G (up hn) θ (trˢ (CS _) (pu hn) c))
    R1 θ (≤s hm) hn c = R1H θ hm hn c
