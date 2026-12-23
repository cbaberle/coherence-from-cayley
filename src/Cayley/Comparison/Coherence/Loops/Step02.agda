{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- If polymorphic loops are trivial, a restriction of cones that satisfies
-- the relation along single faces satisfies it along composites of two
-- faces.
--
-- In the notation of Relations.Level, R(j, 2) follows from R(j, 1).
--
-- R(j, 1) is a section over the data: it holds at every datum L'
-- (Relations.Hypotheses.R1T).  Two sections of a relation with contractible
-- totals, through the same point, differ by a family of loops at that point,
-- polymorphic in the data:
--
--   Sections.uniq        if every such family of loops is refl (PL), any
--                        two sections agree;
--
--   AtLev.Tr.R2          R2 of Relations.Level.Lev, at every datum and every
--                        cone, from a section R1, the unique fillers of
--                        triangles (fill: the middle edge is unique), and PL
--                        at the composite's vertex restr υ (restr θ c).
------------------------------------------------------------------------

module Cayley.Comparison.Coherence.Loops.Step02 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; suc ; Thᵉ ; _⊙ᵉ_ ; _≡ᶠ_ ; apᶠ ; coeᶠ)
open import Cayley.Comparison.Assembly.Interface using (_≤ᵉ_)
open import Cayley.Comparison.Coherence.Loops.Step01 using (snd≡)

------------------------------------------------------------------------
-- Sections through a point of a relation with contractible totals.

module Sections {ℓ₀ : Level} {I : Set ℓ₀} (V : I → Set) (Rl : (x : I) → V x → Set)
                (ic : (x : I) → isContr (Σ (V x) (Rl x))) (z : (x : I) → V x) where

  -- polymorphic loops at the point are trivial
  PL : Set ℓ₀
  PL = (t : (x : I) → z x ≡ z x) (x : I) → t x ≡ refl

  uniq : PL → (j₀ j₁ : (x : I) → Rl x (z x)) (x : I) → j₀ x ≡ j₁ x
  uniq pl j₀ j₁ x = tr (λ σ → tr (Rl x) σ (j₀ x) ≡ j₁ x) (pl lp x) (snd≡ (π x))
    where
      π : (y : I) → _≡_ {A = Σ (V y) (Rl y)} (z y , j₀ y) (z y , j₁ y)
      π y = isContr→isProp (ic y) _ _

      lp : (y : I) → z y ≡ z y
      lp y = ap fst (π y)

------------------------------------------------------------------------
-- At Relations.Level.Lev's types, over a type Λ of data (L' : C').

module AtLev (k : ℕᵉ) {Λ : Set₁}
  (CS : Λ → (n : ℕᵉ) → k ≤ᵉ n → Set)
  (restr : (L : Λ) {m n : ℕᵉ} (θ : Thᵉ (suc m) (suc n)) (hm : k ≤ᵉ m) (hn : k ≤ᵉ n) → CS L n hn → CS L m hm)
  (Rᶠ : (L : Λ) {l m n : ℕᵉ} (θ : Thᵉ (suc m) (suc n)) (υ : Thᵉ (suc l) (suc m)) (hl : k ≤ᵉ l) (hm : k ≤ᵉ m) (hn : k ≤ᵉ n)
        (c : CS L n hn) → restr L (θ ⊙ᵉ υ) hl hn c ≡ᶠ restr L υ hl hm (restr L θ hm hn c))
  (Inv : (L : Λ) {m n : ℕᵉ} (θ : Thᵉ (suc m) (suc n)) (hm : k ≤ᵉ m) (hn : k ≤ᵉ n) → CS L n hn → CS L m hm → Set)
  (ic : (L : Λ) {m n : ℕᵉ} (θ : Thᵉ (suc m) (suc n)) (hm : k ≤ᵉ m) (hn : k ≤ᵉ n) (c : CS L n hn)
      → isContr (Σ (CS L m hm) (Inv L θ hm hn c)))
  (Tri : (L : Λ) {l m n : ℕᵉ} (θ : Thᵉ (suc m) (suc n)) (υ : Thᵉ (suc l) (suc m)) (hl : k ≤ᵉ l) (hm : k ≤ᵉ m) (hn : k ≤ᵉ n)
         {c : CS L n hn} {c' : CS L m hm} {c'' : CS L l hl}
       → Inv L θ hm hn c c' → Inv L υ hl hm c' c'' → Inv L (θ ⊙ᵉ υ) hl hn c c'' → Set)
  -- R(j, 1), a section over the data
  (R1 : (L : Λ) {m n : ℕᵉ} (θ : Thᵉ (suc m) (suc n)) (hm : k ≤ᵉ m) (hn : k ≤ᵉ n) (c : CS L n hn)
      → Inv L θ hm hn c (restr L θ hm hn c))
  where

  -- At one triangle (θ, υ); Lev.Next.R1' uses R2 only at hl = ≤r, where
  -- Lev.Contr's fill is exactly the parameter below.
  module Tr {l m n : ℕᵉ} (θ : Thᵉ (suc m) (suc n)) (υ : Thᵉ (suc l) (suc m)) (hl : k ≤ᵉ l) (hm : k ≤ᵉ m) (hn : k ≤ᵉ n)
    -- the simplicial model's UC at the triangle: given the first edge and the
    -- composite, the middle edge with its cell is unique
    (fill : (L : Λ) {c : CS L n hn} {c' : CS L m hm} {z : CS L l hl} (i : Inv L θ hm hn c c') (d : Inv L (θ ⊙ᵉ υ) hl hn c z)
          → isContr (Σ (Inv L υ hl hm c' z) (λ j → Tri L θ υ hl hm hn i j d)))
    where

    I : Set₁
    I = Σ Λ (λ L → CS L n hn)

    vx : (x : I) → CS (fst x) l hl
    vx x = restr (fst x) υ hl hm (restr (fst x) θ hm hn (snd x))

    module S = Sections {I = I} (λ x → CS (fst x) l hl) (λ x → Inv (fst x) υ hl hm (restr (fst x) θ hm hn (snd x)))
                        (λ x → ic (fst x) υ hl hm (restr (fst x) θ hm hn (snd x))) vx

    -- the composite's R1, moved along Rᶠ (Lev's spelling)
    d : (x : I) → Inv (fst x) (θ ⊙ᵉ υ) hl hn (snd x) (vx x)
    d x = coeᶠ (apᶠ (Inv (fst x) (θ ⊙ᵉ υ) hl hn (snd x)) (Rᶠ (fst x) θ υ hl hm hn (snd x))) (R1 (fst x) (θ ⊙ᵉ υ) hl hn (snd x))

    F : (x : I) → isContr (Σ (Inv (fst x) υ hl hm (restr (fst x) θ hm hn (snd x)) (vx x))
                              (λ j → Tri (fst x) θ υ hl hm hn (R1 (fst x) θ hm hn (snd x)) j (d x)))
    F x = fill (fst x) (R1 (fst x) θ hm hn (snd x)) (d x)

    -- R(j, 2), with Relations.Level.Lev's R2 type at L
    R2 : S.PL → (L : Λ) (c : CS L n hn)
       → Tri L θ υ hl hm hn (R1 L θ hm hn c) (R1 L υ hl hm (restr L θ hm hn c))
             (coeᶠ (apᶠ (Inv L (θ ⊙ᵉ υ) hl hn c) (Rᶠ L θ υ hl hm hn c)) (R1 L (θ ⊙ᵉ υ) hl hn c))
    R2 pl L c =
      tr (λ j → Tri L θ υ hl hm hn (R1 L θ hm hn c) j (d (L , c)))
         (S.uniq pl (λ x → fst (fst (F x))) (λ x → R1 (fst x) υ hl hm (restr (fst x) θ hm hn (snd x))) (L , c))
         (snd (fst (F (L , c))))
