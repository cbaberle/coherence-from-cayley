{-# OPTIONS --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- Moving a triangle along a path of contexts, its lower edges carried along,
-- commutes with projecting it from one level of the tower to the level
-- below.
--
-- Chain 1's two given apex faces, (L, c, T) and (L, c, T′), come from two
-- different squares of naturality relations, so their triangles have to be
-- moved to one point of the small cone c.  This is the reason why the moved
-- triangles still step from level to level (Step05, Step10).  Everything is
-- stated for arbitrary families of types, in plain homotopy type theory.
--
--   tr3           transport of a family in three edge arguments;
--   tr3-∙, tr3-∙₁ along composites, in two stages;
--   trT           transport of a triangle along a path of contexts,
--                 its lower edges carried along (the relocation of
--                 Tower.Step19.relC applied to a whole triangle, with
--                 its edges on the nose);
--   Step          two levels: contexts Z₁ over Z₀ (pj), the edge
--                 families and triangles at each, and their
--                 projections (fP, fQ, fE, fT: the first components),
--                 with the edges' projection steps (stP, stQ: in the
--                 instance, SecondPeel.BigTower.relRB-step, refl at refl):
--     stepA       the projection of a transported triangle is the
--                 transport of its projection along ap pj w, over stP
--                 and stQ;
--     stepB       along a 2-path of level-0 paths;
--     stepC       naturality of trT in the edges;
--     AtW.step    the level step: along w and a coherence α : ap pj w
--                 ≡ w₀, over the edge steps stepP (stP, α, and the
--                 (L, c) edge's own step sp) and stepQ (stQ and α: in
--                 the instance, Tower.Step19.eCW-step on the nose), and
--                 the L-edge's step se, the projected transported
--                 triangle is the transported level-0 triangle moved
--                 along sp and se.
------------------------------------------------------------------------

module Cayley.Comparison.Cube.GivenWedges.Step01 where

open import Cayley.Foundations.Prelude

------------------------------------------------------------------------
-- Generic lemmas.

ap₂ : {A B C : Set} (f : A → B → C) {a a' : A} {b b' : B} → a ≡ a' → b ≡ b' → f a b ≡ f a' b'
ap₂ f refl refl = refl

-- transport of a family in three edge arguments
tr3 : {X Y W : Set} (F : X → Y → W → Set) {x x' : X} {y y' : Y} {w w' : W}
    → x ≡ x' → y ≡ y' → w ≡ w' → F x y w → F x' y' w'
tr3 F refl refl refl t = t

tr3-∙ : {X Y W : Set} (F : X → Y → W → Set) {x x' x'' : X} {y y' y'' : Y} {w w' : W}
        (a : x ≡ x') (a' : x' ≡ x'') (b : y ≡ y') (b' : y' ≡ y'') (c : w ≡ w') (t : F x y w)
      → tr3 F (a ∙ a') (b ∙ b') c t ≡ tr3 F a' b' c (tr3 F a b refl t)
tr3-∙ F refl a' refl b' c t = refl

tr3-∙₁ : {X Y W : Set} (F : X → Y → W → Set) {x x' x'' : X} {y y' : Y} {w w' : W}
         (a : x ≡ x') (a' : x' ≡ x'') (b : y ≡ y') (c : w ≡ w') (t : F x y w)
       → tr3 F (a ∙ a') b c t ≡ tr3 F a' refl c (tr3 F a b refl t)
tr3-∙₁ F refl a' refl c t = refl

-- transport of a triangle along a path of contexts, its two lower edges
-- carried along, its third edge fixed
trT : {Z : Set} (P Q : Z → Set) {E : Set} (T : (z : Z) → P z → Q z → E → Set)
      {u v : Z} (w : u ≡ v) {p : P u} {q : Q u} {e : E}
    → T u p q e → T v (tr P w p) (tr Q w q) e
trT P Q T refl t = t

------------------------------------------------------------------------
-- Two levels.

module Step {Z₀ Z₁ : Set} (pj : Z₁ → Z₀)
  (P₀ Q₀ : Z₀ → Set) {E₀ : Set} (T₀ : (z : Z₀) → P₀ z → Q₀ z → E₀ → Set)
  (P₁ Q₁ : Z₁ → Set) {E₁ : Set} (T₁ : (z : Z₁) → P₁ z → Q₁ z → E₁ → Set)
  (fP : (z : Z₁) → P₁ z → P₀ (pj z)) (fQ : (z : Z₁) → Q₁ z → Q₀ (pj z)) (fE : E₁ → E₀)
  (fT : (z : Z₁) (p : P₁ z) (q : Q₁ z) (e : E₁) → T₁ z p q e → T₀ (pj z) (fP z p) (fQ z q) (fE e))
  -- the edges' projection steps, refl at refl
  (stP : {u v : Z₁} (w : u ≡ v) (p : P₁ u) → fP v (tr P₁ w p) ≡ tr P₀ (ap pj w) (fP u p))
  (stP-refl : {u : Z₁} (p : P₁ u) → stP refl p ≡ refl)
  (stQ : {u v : Z₁} (w : u ≡ v) (q : Q₁ u) → fQ v (tr Q₁ w q) ≡ tr Q₀ (ap pj w) (fQ u q))
  (stQ-refl : {u : Z₁} (q : Q₁ u) → stQ refl q ≡ refl) where

  stepA : {u v : Z₁} (w : u ≡ v) {p : P₁ u} {q : Q₁ u} {e : E₁} (t : T₁ u p q e)
        → tr3 (T₀ (pj v)) (stP w p) (stQ w q) refl (fT v (tr P₁ w p) (tr Q₁ w q) e (trT P₁ Q₁ T₁ w t))
          ≡ trT P₀ Q₀ T₀ (ap pj w) (fT u p q e t)
  stepA {u} refl {p} {q} {e} t = ap₂ (λ a b → tr3 (T₀ (pj u)) a b refl (fT u p q e t)) (stP-refl p) (stQ-refl q)

  stepB : {u₀ v₀ : Z₀} {w₀ w₀' : u₀ ≡ v₀} (α : w₀ ≡ w₀') {p : P₀ u₀} {q : Q₀ u₀} {e : E₀} (t : T₀ u₀ p q e)
        → tr3 (T₀ v₀) (ap (λ w' → tr P₀ w' p) α) (ap (λ w' → tr Q₀ w' q) α) refl (trT P₀ Q₀ T₀ w₀ t)
          ≡ trT P₀ Q₀ T₀ w₀' t
  stepB refl t = refl

  stepC : {u₀ v₀ : Z₀} (w₀ : u₀ ≡ v₀) {p p' : P₀ u₀} {q : Q₀ u₀} {e e' : E₀} (sp : p ≡ p') (se : e ≡ e') (t : T₀ u₀ p q e)
        → tr3 (T₀ v₀) (ap (tr P₀ w₀) sp) refl se (trT P₀ Q₀ T₀ w₀ t)
          ≡ trT P₀ Q₀ T₀ w₀ (tr3 (T₀ u₀) sp refl se t)
  stepC w₀ refl refl t = refl

  -- The level step along a relocation path w, with its coherence α.
  module AtW {u v : Z₁} (w : u ≡ v) {w₀ : pj u ≡ pj v} (α : ap pj w ≡ w₀)
             {p : P₁ u} {q : Q₁ u} {e : E₁} (t : T₁ u p q e)
             {p₀ : P₀ (pj u)} {e₀ : E₀} (sp : fP u p ≡ p₀) (se : fE e ≡ e₀) where

    -- the edges' steps
    stepP : fP v (tr P₁ w p) ≡ tr P₀ w₀ p₀
    stepP = stP w p ∙ ap (λ w' → tr P₀ w' (fP u p)) α ∙ ap (tr P₀ w₀) sp

    stepQ : fQ v (tr Q₁ w q) ≡ tr Q₀ w₀ (fQ u q)
    stepQ = stQ w q ∙ ap (λ w' → tr Q₀ w' (fQ u q)) α

    step : tr3 (T₀ (pj v)) stepP stepQ se (fT v (tr P₁ w p) (tr Q₁ w q) e (trT P₁ Q₁ T₁ w t))
           ≡ trT P₀ Q₀ T₀ w₀ (tr3 (T₀ (pj u)) sp refl se (fT u p q e t))
    step =
        tr3-∙ (T₀ (pj v)) (stP w p) (ap (λ w' → tr P₀ w' (fP u p)) α ∙ ap (tr P₀ w₀) sp)
              (stQ w q) (ap (λ w' → tr Q₀ w' (fQ u q)) α) se (fT v (tr P₁ w p) (tr Q₁ w q) e (trT P₁ Q₁ T₁ w t))
      ∙ ap (tr3 (T₀ (pj v)) (ap (λ w' → tr P₀ w' (fP u p)) α ∙ ap (tr P₀ w₀) sp) (ap (λ w' → tr Q₀ w' (fQ u q)) α) se)
           (stepA w t)
      ∙ tr3-∙₁ (T₀ (pj v)) (ap (λ w' → tr P₀ w' (fP u p)) α) (ap (tr P₀ w₀) sp) (ap (λ w' → tr Q₀ w' (fQ u q)) α) se
               (trT P₀ Q₀ T₀ (ap pj w) (fT u p q e t))
      ∙ ap (tr3 (T₀ (pj v)) (ap (tr P₀ w₀) sp) refl se) (stepB α (fT u p q e t))
      ∙ stepC w₀ sp se (fT u p q e t)
