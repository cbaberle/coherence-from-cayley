{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- Path-induction lemmas that carry the step of the six vertices and edges of
-- (L, U, T′) from one spelling of them to another.
--
-- The path between the two spellings is Chain3.Step59.Q.
--
--   mv2       a path between projections of two data, along paths of both;
--   ap-∘      the image under a composite;
--   edge₁₄    the (L, T′) edge's step;
--   cngP      a family P of such paths, along paths of its data;
--   Low.gTT   Chain3.Step43's path of three triangles, on (L, U, T′);
--   Mv6.mvL   the third slot (U, T′) of an ap3 moved, after a bridge step;
--   mvb, mvb-Q, finQ   a path L that moves to st along named paths is
--             Chain3.Step59.mv of st along Q, when Q's first component
--             is the composite of the named paths.
------------------------------------------------------------------------

module Cayley.Comparison.Cube.Chain3.Step71 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.Cube.Horns.Step18 using (ap3)
open import Cayley.Comparison.Cube.Chain3.Step59 using (mv)
import Cayley.Comparison.Cube.Chain3.Step43 as V2
open V2 using (tr3ᵛ ; ap₂ᵛ)
import Cayley.Comparison.Naturality.SecondPeel.BigConeGlue as GlH

mv2 : {W V A : Set} (f : W → A) (g : V → A) {w w' : W} (e₁ : w ≡ w') {v v' : V} (e₀ : v ≡ v') → f w ≡ g v → f w' ≡ g v'
mv2 f g refl refl q = q

ap-∘ : {A B C : Set} (f : B → C) (g : A → B) {a a' : A} (p : a ≡ a') → ap (λ x → f (g x)) p ≡ ap f (ap g p)
ap-∘ f g refl = refl

-- the (L, T′) edge's step, in the form of the state's (GlH.stepLT, twice
-- reversed; GlH's ap₂ is its own function)
edge₁₄ : {A B C : Set} (f : A → B → C) {a a' : A} {b b' : B} (p : a ≡ a') (q : b ≡ b')
       → ap₂ᵛ f p q ≡ sym (sym (GlH.ap₂ f p q))
edge₁₄ f refl refl = refl

cng₂ : {A B C : Set} (f : A → B → C) {a a' : A} {b b' : B} → a ≡ a' → b ≡ b' → f a b ≡ f a' b'
cng₂ f refl refl = refl

cngP : {W X L : Set} (pr : W → X) (f : W → L) (g : X → L) (P : (w : W) (x : X) → pr w ≡ x → f w ≡ g x)
       {w w' : W} (e₁ : w ≡ w') {x x' : X} (e₀ : x ≡ x') {s : pr w ≡ x} {s' : pr w' ≡ x'}
     → mv2 pr (λ z → z) e₁ e₀ s ≡ s' → mv2 f g e₁ e₀ (P w x s) ≡ P w' x' s'
cngP pr f g P refl refl refl = refl

-- the path of three triangles (Chain3.Step43's pathTT), read on the vertices and
-- edges of its first, second and fourth vertices
module Low {P₁ P₂ P₃ P₄ : Set}
           (R₁₂ : P₁ → P₂ → Set) (R₂₃ : P₂ → P₃ → Set) (R₁₃ : P₁ → P₃ → Set)
           (R₃₄ : P₃ → P₄ → Set) (R₂₄ : P₂ → P₄ → Set) (R₁₄ : P₁ → P₄ → Set)
           (TD : (γ₁ : P₁) (γ₂ : P₂) (γ₃ : P₃) → R₁₂ γ₁ γ₂ → R₂₃ γ₂ γ₃ → R₁₃ γ₁ γ₃ → Set)
           (TX : (γ₂ : P₂) (γ₃ : P₃) (γ₄ : P₄) → R₂₃ γ₂ γ₃ → R₃₄ γ₃ γ₄ → R₂₄ γ₂ γ₄ → Set)
           (TA : (γ₁ : P₁) (γ₃ : P₃) (γ₄ : P₄) → R₁₃ γ₁ γ₃ → R₃₄ γ₃ γ₄ → R₁₄ γ₁ γ₄ → Set) where

  gG : V2.PTT.TTg R₁₂ R₂₃ R₁₃ R₃₄ R₂₄ R₁₄ TD TX TA
     → Σ P₂ (λ γ₂ → Σ P₄ (λ γ₄ → Σ (R₂₄ γ₂ γ₄) (λ _ → Σ P₁ (λ γ₁ → Σ (R₁₂ γ₁ γ₂) (λ _ → R₁₄ γ₁ γ₄)))))
  gG (γ₁ , γ₂ , γ₃ , γ₄ , γ₁₂ , γ₂₃ , γ₁₃ , γ₃₄ , γ₂₄ , γ₁₄ , _) = γ₂ , γ₄ , γ₂₄ , γ₁ , γ₁₂ , γ₁₄

  opaque
    unfolding tr3ᵛ V2.PTT.pathTT
    gTT : {γ₁ : P₁} {γ₂ : P₂} {γ₃ : P₃} {γ₄ : P₄}
          {x₁₂ y₁₂ : R₁₂ γ₁ γ₂} {x₂₃ y₂₃ : R₂₃ γ₂ γ₃} {x₁₃ y₁₃ : R₁₃ γ₁ γ₃}
          {x₃₄ y₃₄ : R₃₄ γ₃ γ₄} {x₂₄ y₂₄ : R₂₄ γ₂ γ₄} {x₁₄ y₁₄ : R₁₄ γ₁ γ₄}
          {e₁₂ : x₁₂ ≡ y₁₂} {e₂₃ : x₂₃ ≡ y₂₃} {e₁₃ : x₁₃ ≡ y₁₃} {e₃₄ : x₃₄ ≡ y₃₄} {e₂₄ : x₂₄ ≡ y₂₄} {e₁₄ : x₁₄ ≡ y₁₄}
          {d : TD γ₁ γ₂ γ₃ x₁₂ x₂₃ x₁₃} {d' : TD γ₁ γ₂ γ₃ y₁₂ y₂₃ y₁₃}
          {x : TX γ₂ γ₃ γ₄ x₂₃ x₃₄ x₂₄} {x' : TX γ₂ γ₃ γ₄ y₂₃ y₃₄ y₂₄}
          {a : TA γ₁ γ₃ γ₄ x₁₃ x₃₄ x₁₄} {a' : TA γ₁ γ₃ γ₄ y₁₃ y₃₄ y₁₄}
          {s₁ : tr3ᵛ (TD γ₁ γ₂ γ₃) e₁₂ e₂₃ e₁₃ d ≡ d'}
          {s₂ : tr3ᵛ (TX γ₂ γ₃ γ₄) e₂₃ e₃₄ e₂₄ x ≡ x'}
          {s₃ : tr3ᵛ (TA γ₁ γ₃ γ₄) e₁₃ e₃₄ e₁₄ a ≡ a'}
          {o₂₄ : x₂₄ ≡ y₂₄} {o₁₂ : x₁₂ ≡ y₁₂} {o₁₄ : x₁₄ ≡ y₁₄}
        → e₂₄ ≡ o₂₄ → e₁₂ ≡ o₁₂ → e₁₄ ≡ o₁₄
        → ap gG (V2.PTT.pathTT R₁₂ R₂₃ R₁₃ R₃₄ R₂₄ R₁₄ TD TX TA e₁₂ e₂₃ e₁₃ e₃₄ e₂₄ e₁₄ s₁ s₂ s₃)
          ≡ ap3 (λ u v w → γ₂ , γ₄ , u , γ₁ , v , w) o₂₄ o₁₂ o₁₄
    gTT {e₁₂ = refl} {refl} {refl} {refl} {refl} {refl} {s₁ = refl} {refl} {refl} refl refl refl = refl

module Mv6 {P₁ P₂ P₄ : Set} (R₂₄ R⁺ : P₂ → P₄ → Set) (R₁₂ : P₁ → P₂ → Set) (R₁₄ : P₁ → P₄ → Set)
           (br : {γ₂ : P₂} {γ₄ : P₄} → R₂₄ γ₂ γ₄ → R⁺ γ₂ γ₄) where

  T₆ : (P₂ → P₄ → Set) → Set
  T₆ R = Σ P₂ (λ γ₂ → Σ P₄ (λ γ₄ → Σ (R γ₂ γ₄) (λ _ → Σ P₁ (λ γ₁ → Σ (R₁₂ γ₁ γ₂) (λ _ → R₁₄ γ₁ γ₄)))))

  brL : T₆ R₂₄ → T₆ R⁺
  brL (γ₂ , γ₄ , u , r) = γ₂ , γ₄ , br u , r

  mvL : {γ₂ : P₂} {γ₄ : P₄} {γ₁ : P₁} {z : R⁺ γ₂ γ₄} {u u' : R₂₄ γ₂ γ₄} {v v' : R₁₂ γ₁ γ₂} {w w' : R₁₄ γ₁ γ₄}
        (β : z ≡ br u) (p : u ≡ u') (q : v ≡ v') (r : w ≡ w')
      → _≡_ {A = _≡_ {A = T₆ R⁺} (γ₂ , γ₄ , z , γ₁ , v , w) (γ₂ , γ₄ , br u' , γ₁ , v' , w')}
          (ap (λ x → γ₂ , γ₄ , x , γ₁ , v , w) β ∙ ap brL (ap3 (λ x y s → γ₂ , γ₄ , x , γ₁ , y , s) p q r))
          (ap3 (λ x y s → γ₂ , γ₄ , x , γ₁ , y , s) (β ∙ ap br p) q r)
  mvL refl refl refl refl = refl

-- mv, by a path between the ends themselves
mvb : {X Z : Set} (f : X → Z) {u u' : X} {v v' : Z} → u ≡ u' → v ≡ v' → f u' ≡ v' → f u ≡ v
mvb f refl refl s = s

mvb-Q : {X Z : Set} {A : X → Set} {B : Z → Set} (f : X → Z) {a a' : Σ X A} (q⁺ : a ≡ a') {c c' : Σ Z B} (q : c ≡ c')
        (s : f (fst a') ≡ fst c') → mv (λ z → f (fst z)) fst q⁺ q s ≡ mvb f (ap fst q⁺) (ap fst q) s
mvb-Q f refl refl s = refl

finQ : {W V X Z : Set} {A : X → Set} {B : Z → Set} (f : X → Z) (m⁺ : W → X) (m : V → Z)
       {w w' : W} (κ⁺ : w ≡ w') {x x' : V} (κ : x ≡ x') {l⁺ : X} (λ⁺ : m⁺ w' ≡ l⁺) {l : Z} (λ₀ : m x' ≡ l)
       {t : A (m⁺ w)} {t' : A l⁺} (q⁺ : (m⁺ w , t) ≡ (l⁺ , t')) {r : B (m x)} {r' : B l} (q : (m x , r) ≡ (l , r'))
     → ap fst q⁺ ≡ ap m⁺ κ⁺ ∙ λ⁺ → ap fst q ≡ ap m κ ∙ λ₀
     → (L : f (m⁺ w) ≡ m x) {s : f (m⁺ w') ≡ m x'} {s' : f l⁺ ≡ l}
     → mv2 (λ z → f (m⁺ z)) m κ⁺ κ L ≡ s → mv2 f (λ z → z) λ⁺ λ₀ s ≡ s'
     → L ≡ mv (λ z → f (fst z)) fst q⁺ q s'
finQ f m⁺ m refl refl refl refl q⁺ q h⁺ h L refl refl =
  sym (mvb-Q f q⁺ q L ∙ ap (λ e → mvb f e (ap fst q) L) h⁺ ∙ ap (λ e → mvb f refl e L) h)
