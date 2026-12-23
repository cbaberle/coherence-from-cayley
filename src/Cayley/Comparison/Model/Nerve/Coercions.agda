{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- Paths and arrows moved along outer equalities of their endpoints, for
-- comparing the edges of a triangle with the triangle's own vertices.
--
-- They are used for the triangles of the nerve (Nerve.Base) and of the type
-- of arrows (Letters.Base), over any family of vertex types Xf, of graphs Hf
-- over them, and of compositions mf.
--
-- PkgX (vertex types only; Nerve.Base's triangle labels use it):
--
--   trι, trp, trpᶠ   a map, an inner and an outer object path moved
--                    along outer equalities of its two vertices;
--   trpc, trpcᶠ      a path moved along an outer equality of maps;
--   trp-inn,         a moved inn is an inn.
--   trpc-inn
--
-- Pkg (opens PkgX publicly): a NatI package at an edge is a letter
-- relation S along a map ι with closure Sm (Rel, Clo: NatI's S and Sm
-- types).
--
--   trS, trSm        the package moved along outer equalities of its two
--                    vertices (at a 2-face σ, from the edge σ ⊙ e to σ's
--                    own vertices, along symᵉ (⊙ᵉ-assoc σ e v));
--   trH              a letter moved likewise;
--   coeE             the edge's NatI label (homN) as the moved package's,
--                    given the moved points and letters; the identity at
--                    reflexive arguments, so at closed faces;
--   trSc, trSmc,     the same along an outer equality of maps (the 02
--   coeC             edge's moved map against the composite ι₂ ∘ ι₁).
--
-- trG-H: dlab's transport of a vertex letter (a trG over the product of
-- two object labels) is trH.  triO-inn: three inns of outer paths form a
-- TriO (outer K); tri3: TriO along outer equalities of its paths.  TlmTy:
-- the type of HomT's Tlm.
------------------------------------------------------------------------

module Cayley.Comparison.Model.Nerve.Coercions where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (_≡ᵉ_ ; reflᵉ ; _≡ᶠ_ ; reflᶠ)
open import Cayley.Comparison.Model.OuterTransport using (symᵉ ; trᵉ ; trF ; trG)
open import Cayley.Comparison.Model.Uniqueness.Statement using (inn)
open import Cayley.Comparison.Naturality.Relation using (module NatI)
open import Cayley.Comparison.Naturality.Triangles.Objects using (module ObjT)
open import Cayley.Comparison.Naturality.Triangles.Generic using (Tri)

-- The moves of points and inner paths, which need only the vertex types
-- (Nerve.Base uses them for the nerve's triangle labels).

module PkgX {I : SSet} (Xf : I → Set) where

  -- Moving a map along outer equalities of its two vertices.
  trι : {i i' j j' : I} → i' ≡ᵉ i → j' ≡ᵉ j → (Xf i → Xf j) → Xf i' → Xf j'
  trι e₀ e₁ ι a = trᵉ Xf (symᵉ e₁) (ι (trᵉ Xf e₀ a))

  trp : {i i' j j' : I} (e₀ : i' ≡ᵉ i) (e₁ : j' ≡ᵉ j) (ι : Xf i → Xf j) {x₀ : Xf i'} {x₁ : Xf j'} {x₀' : Xf i} {x₁' : Xf j}
      → trᵉ Xf e₀ x₀ ≡ᶠ x₀' → trᵉ Xf e₁ x₁ ≡ᶠ x₁' → ι x₀' ≡ x₁' → trι e₀ e₁ ι x₀ ≡ x₁
  trp reflᵉ reflᵉ ι reflᶠ reflᶠ p = p

  trpᶠ : {i i' j j' : I} (e₀ : i' ≡ᵉ i) (e₁ : j' ≡ᵉ j) (ι : Xf i → Xf j) {x₀ : Xf i'} {x₁ : Xf j'} {x₀' : Xf i} {x₁' : Xf j}
       → trᵉ Xf e₀ x₀ ≡ᶠ x₀' → trᵉ Xf e₁ x₁ ≡ᶠ x₁' → ι x₀' ≡ᶠ x₁' → trι e₀ e₁ ι x₀ ≡ᶠ x₁
  trpᶠ reflᵉ reflᵉ ι reflᶠ reflᶠ p = p

  trp-inn : {i i' j j' : I} (e₀ : i' ≡ᵉ i) (e₁ : j' ≡ᵉ j) (ι : Xf i → Xf j) {x₀ : Xf i'} {x₁ : Xf j'} {x₀' : Xf i} {x₁' : Xf j}
            (p₀ : trᵉ Xf e₀ x₀ ≡ᶠ x₀') (p₁ : trᵉ Xf e₁ x₁ ≡ᶠ x₁') (P : ι x₀' ≡ᶠ x₁')
          → trp e₀ e₁ ι p₀ p₁ (inn P) ≡ᶠ inn (trpᶠ e₀ e₁ ι p₀ p₁ P)
  trp-inn reflᵉ reflᵉ ι reflᶠ reflᶠ P = reflᶠ

  -- Moving a path along an outer equality of its map.
  trpc : {i j : I} {ι ι' : Xf i → Xf j} → ι ≡ᶠ ι' → {x₀ : Xf i} {x₁ : Xf j} → ι x₀ ≡ x₁ → ι' x₀ ≡ x₁
  trpc reflᶠ p = p

  trpcᶠ : {i j : I} {ι ι' : Xf i → Xf j} → ι ≡ᶠ ι' → {x₀ : Xf i} {x₁ : Xf j} → ι x₀ ≡ᶠ x₁ → ι' x₀ ≡ᶠ x₁
  trpcᶠ reflᶠ p = p

  trpc-inn : {i j : I} {ι ι' : Xf i → Xf j} (E : ι ≡ᶠ ι') {x₀ : Xf i} {x₁ : Xf j} (P : ι x₀ ≡ᶠ x₁)
           → trpc E (inn P) ≡ᶠ inn (trpcᶠ E P)
  trpc-inn reflᶠ P = reflᶠ

module Pkg {I : SSet} (Xf : I → Set) (Hf : (i : I) → Xf i → Xf i → Set)
           (mf : (i : I) (a b c : Xf i) → Hf i b c → Hf i a b → Hf i a c) where

  open PkgX Xf public

  -- A letter relation along ι, and its closure under composition (NatI's S, Sm).
  Rel : (i j : I) → (Xf i → Xf j) → Set₁
  Rel i j ι = (a b : Xf i) → Hf i a b → Hf j (ι a) (ι b) → Set

  Clo : (i j : I) (ι : Xf i → Xf j) → Rel i j ι → Set
  Clo i j ι S = (a b c : Xf i) {g' : Hf i b c} {g : Hf j (ι b) (ι c)} {f' : Hf i a b} {f : Hf j (ι a) (ι b)}
              → S b c g' g → S a b f' f → S a c (mf i a b c g' f') (mf j (ι a) (ι b) (ι c) g f)

  trS : {i i' j j' : I} (e₀ : i' ≡ᵉ i) (e₁ : j' ≡ᵉ j) (ι : Xf i → Xf j) → Rel i j ι → Rel i' j' (trι e₀ e₁ ι)
  trS reflᵉ reflᵉ ι S = S

  trSm : {i i' j j' : I} (e₀ : i' ≡ᵉ i) (e₁ : j' ≡ᵉ j) (ι : Xf i → Xf j) (S : Rel i j ι)
       → Clo i j ι S → Clo i' j' (trι e₀ e₁ ι) (trS e₀ e₁ ι S)
  trSm reflᵉ reflᵉ ι S Sm = Sm

  trH : {i i' : I} (e : i' ≡ᵉ i) {x y : Xf i'} {x' y' : Xf i} → trᵉ Xf e x ≡ᶠ x' → trᵉ Xf e y ≡ᶠ y' → Hf i' x y → Hf i x' y'
  trH reflᵉ reflᶠ reflᶠ u = u

  -- The native edge label as the label of the moved package.
  coeE : {i i' j j' : I} (e₀ : i' ≡ᵉ i) (e₁ : j' ≡ᵉ j) (ι : Xf i → Xf j) (S : Rel i j ι) (Sm : Clo i j ι S)
         {x₀ y₀ : Xf i'} {x₁ y₁ : Xf j'} {x₀' y₀' : Xf i} {x₁' y₁' : Xf j}
         (px₀ : trᵉ Xf e₀ x₀ ≡ᶠ x₀') (py₀ : trᵉ Xf e₀ y₀ ≡ᶠ y₀') (px₁ : trᵉ Xf e₁ x₁ ≡ᶠ x₁') (py₁ : trᵉ Xf e₁ y₁ ≡ᶠ y₁')
         (p : ι x₀' ≡ x₁') (q : ι y₀' ≡ y₁')
         {u₀ : Hf i' x₀ y₀} {u₁ : Hf j' x₁ y₁} {u₀' : Hf i x₀' y₀'} {u₁' : Hf j x₁' y₁'}
       → trH e₀ px₀ py₀ u₀ ≡ᶠ u₀' → trH e₁ px₁ py₁ u₁ ≡ᶠ u₁'
       → NatI.homN ι (Hf i) (Hf j) (mf i) (mf j) S Sm p q u₀' u₁'
       → NatI.homN (trι e₀ e₁ ι) (Hf i') (Hf j') (mf i') (mf j') (trS e₀ e₁ ι S) (trSm e₀ e₁ ι S Sm)
                   (trp e₀ e₁ ι px₀ px₁ p) (trp e₀ e₁ ι py₀ py₁ q) u₀ u₁
  coeE reflᵉ reflᵉ ι S Sm reflᶠ reflᶠ reflᶠ reflᶠ p q reflᶠ reflᶠ h = h

  -- Moving a package along an outer equality of its map.
  trSc : {i j : I} {ι ι' : Xf i → Xf j} → ι ≡ᶠ ι' → Rel i j ι → Rel i j ι'
  trSc reflᶠ S = S

  trSmc : {i j : I} {ι ι' : Xf i → Xf j} (E : ι ≡ᶠ ι') (S : Rel i j ι) → Clo i j ι S → Clo i j ι' (trSc E S)
  trSmc reflᶠ S Sm = Sm

  coeC : {i j : I} {ι ι' : Xf i → Xf j} (E : ι ≡ᶠ ι') (S : Rel i j ι) (Sm : Clo i j ι S)
         {x₀ y₀ : Xf i} {x₁ y₁ : Xf j} (p : ι x₀ ≡ x₁) (q : ι y₀ ≡ y₁) {u₀ : Hf i x₀ y₀} {u₁ : Hf j x₁ y₁}
       → NatI.homN ι (Hf i) (Hf j) (mf i) (mf j) S Sm p q u₀ u₁
       → NatI.homN ι' (Hf i) (Hf j) (mf i) (mf j) (trSc E S) (trSmc E S Sm) (trpc E p) (trpc E q) u₀ u₁
  coeC reflᶠ S Sm p q h = h

------------------------------------------------------------------------
-- Vertex letters: dlab's transport of a letter is trH.

trG-H : {I : SSet} (Xf : I → Set) (Hf : (i : I) → Xf i → Xf i → Set) (mf : (i : I) (a b c : Xf i) → Hf i b c → Hf i a b → Hf i a c)
        {S : I → Set} {U : (i : I) → S i → Set}
        {i j : I} (e : j ≡ᵉ i) {s : S j} {t : S i} (p : trᵉ S e s ≡ᶠ t)
        {l : Σ ⊤ (λ _ → Xf j) × Σ ⊤ (λ _ → Xf j)} {l' : Σ ⊤ (λ _ → Xf i) × Σ ⊤ (λ _ → Xf i)}
        (pl : trF {S = S} (λ i _ → Σ ⊤ (λ _ → Xf i) × Σ ⊤ (λ _ → Xf i)) e p l ≡ᶠ l')
        {u : U j s} {u' : U i t} (pu : trF {S = S} U e p u ≡ᶠ u')
        (px : trᵉ Xf e (snd (fst l)) ≡ᶠ snd (fst l')) (py : trᵉ Xf e (snd (snd l)) ≡ᶠ snd (snd l'))
        (z : Hf j (snd (fst l)) (snd (snd l)))
      → trG {S = S} {T = λ i _ → Σ ⊤ (λ _ → Xf i) × Σ ⊤ (λ _ → Xf i)} {U = U}
            (λ i _ l _ → Hf i (snd (fst l)) (snd (snd l))) e p pl pu z
        ≡ᶠ Pkg.trH Xf Hf mf e px py z
trG-H Xf Hf mf reflᵉ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ z = reflᶠ

------------------------------------------------------------------------
-- Triangles of object paths.

module _ {O₁ O₂ O₃ : Set} (ι₁ : O₁ → O₂) (ι₂ : O₂ → O₃) where
  open ObjT ι₁ ι₂

  triO-inn : {x₀ : O₁} {x₁ : O₂} {x₂ : O₃} (P : ι₁ x₀ ≡ᶠ x₁) (Q : ι₂ x₁ ≡ᶠ x₂) (R : ι₂ (ι₁ x₀) ≡ᶠ x₂)
           → TriO (inn P) (inn Q) (inn R)
  triO-inn reflᶠ reflᶠ reflᶠ = refl

  tri3 : {x₀ : O₁} {x₁ : O₂} {x₂ : O₃} {p p' : ι₁ x₀ ≡ x₁} {q q' : ι₂ x₁ ≡ x₂} {r r' : ι₂ (ι₁ x₀) ≡ x₂}
       → p ≡ᶠ p' → q ≡ᶠ q' → r ≡ᶠ r' → TriO p' q' r' → TriO p q r
  tri3 reflᶠ reflᶠ reflᶠ t = t

------------------------------------------------------------------------
-- The type of HomT's Tlm (NatTri's), for given parameters.

TlmTy : {Ob₁ Ob₂ Ob₃ : Set} (ι₁ : Ob₁ → Ob₂) (ι₂ : Ob₂ → Ob₃)
        (H₁ : Ob₁ → Ob₁ → Set) (H₂ : Ob₂ → Ob₂ → Set) (H₃ : Ob₃ → Ob₃ → Set)
        (m₁ : (a b c : Ob₁) → H₁ b c → H₁ a b → H₁ a c) (m₂ : (a b c : Ob₂) → H₂ b c → H₂ a b → H₂ a c)
        (m₃ : (a b c : Ob₃) → H₃ b c → H₃ a b → H₃ a c)
        (S₁ : (a b : Ob₁) → H₁ a b → H₂ (ι₁ a) (ι₁ b) → Set)
        (Sm₁ : (a b c : Ob₁) {g' : H₁ b c} {g : H₂ (ι₁ b) (ι₁ c)} {f' : H₁ a b} {f : H₂ (ι₁ a) (ι₁ b)}
             → S₁ b c g' g → S₁ a b f' f → S₁ a c (m₁ a b c g' f') (m₂ (ι₁ a) (ι₁ b) (ι₁ c) g f))
        (S₂ : (a b : Ob₂) → H₂ a b → H₃ (ι₂ a) (ι₂ b) → Set)
        (Sm₂ : (a b c : Ob₂) {g' : H₂ b c} {g : H₃ (ι₂ b) (ι₂ c)} {f' : H₂ a b} {f : H₃ (ι₂ a) (ι₂ b)}
             → S₂ b c g' g → S₂ a b f' f → S₂ a c (m₂ a b c g' f') (m₃ (ι₂ a) (ι₂ b) (ι₂ c) g f))
        (S₁₃ : (a b : Ob₁) → H₁ a b → H₃ (ι₂ (ι₁ a)) (ι₂ (ι₁ b)) → Set)
        (Sm₁₃ : (a b c : Ob₁) {g' : H₁ b c} {g : H₃ (ι₂ (ι₁ b)) (ι₂ (ι₁ c))} {f' : H₁ a b} {f : H₃ (ι₂ (ι₁ a)) (ι₂ (ι₁ b))}
              → S₁₃ b c g' g → S₁₃ a b f' f → S₁₃ a c (m₁ a b c g' f') (m₃ (ι₂ (ι₁ a)) (ι₂ (ι₁ b)) (ι₂ (ι₁ c)) g f))
        (Tl : (a b : Ob₁) → Tri (S₁ a b) (S₂ (ι₁ a) (ι₁ b)) (S₁₃ a b)) → Set
TlmTy {Ob₁} ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl =
  (a b c : Ob₁) {g₁ : H₁ b c} {g₂ : H₂ (ι₁ b) (ι₁ c)} {g₃ : H₃ (ι₂ (ι₁ b)) (ι₂ (ι₁ c))}
  {f₁ : H₁ a b} {f₂ : H₂ (ι₁ a) (ι₁ b)} {f₃ : H₃ (ι₂ (ι₁ a)) (ι₂ (ι₁ b))}
  {g₁₂ : S₁ b c g₁ g₂} {g₂₃ : S₂ (ι₁ b) (ι₁ c) g₂ g₃} {g₁₃ : S₁₃ b c g₁ g₃}
  {f₁₂ : S₁ a b f₁ f₂} {f₂₃ : S₂ (ι₁ a) (ι₁ b) f₂ f₃} {f₁₃ : S₁₃ a b f₁ f₃}
  → Tl b c g₁ g₂ g₃ g₁₂ g₂₃ g₁₃ → Tl a b f₁ f₂ f₃ f₁₂ f₂₃ f₁₃
  → Tl a c (m₁ a b c g₁ f₁) (m₂ (ι₁ a) (ι₁ b) (ι₁ c) g₂ f₂) (m₃ (ι₂ (ι₁ a)) (ι₂ (ι₁ b)) (ι₂ (ι₁ c)) g₃ f₃)
          (Sm₁ a b c g₁₂ f₁₂) (Sm₂ (ι₁ a) (ι₁ b) (ι₁ c) g₂₃ f₂₃) (Sm₁₃ a b c g₁₃ f₁₃)
