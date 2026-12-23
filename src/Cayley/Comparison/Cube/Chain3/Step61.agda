{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- Path-induction lemmas on the steps of a triangle whose data are known
-- under two sets of names, or whose edges step along other paths.
--
-- They serve the rest of this folder, which builds a step sT of chain 3's
-- given triangles (Chain3.Step73) over the edge steps that the coherence
-- state uses: SecondPeel.LabelConeGlue.stepLU for (L, U), Tower.Step25's
-- NxU-step for (U, U′), and the step of β for (L, U′).
--
--   asc₀        associativity, after a path that is refl;
--   s0stepN     the (R2) invariant's step, over the image of its β-law;
--   JN.jst      KJ's junction on a triangle that steps already;
--   Cng         a step moved along paths of its data (the data are the
--               same under two spellings; the paths are refl at a variable
--               level, and used at suc i and at i);
--   Fin1.fin1   the same for the step of a triangle, its three edges'
--               steps replaced along 2-paths; wh, whiskering;
--   edge₂₄      the step of the edge (U, T′), after a bridge step, in the
--               state's form.
--
-- All by path induction.
------------------------------------------------------------------------

module Cayley.Comparison.Cube.Chain3.Step61 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.Naturality.Triangles.Generic using (Tri)
open import Cayley.Comparison.Naturality.TopParts.Relocation using (trTri)
open import Cayley.Comparison.Naturality.SecondPeel.LabelConeGlue using (ap₂)
import Cayley.Comparison.Cube.Tower.Junction as KJ
import Cayley.Comparison.Cube.Chain3.Step43 as V2
open import Cayley.Comparison.Cube.Chain3.Step48 using (trTr3₂)
open V2 using (tr3ᵛ ; ap₂ᵛ)

asc₀ : {A : Set} {x y z w : A} {r : x ≡ x} (r₀ : r ≡ refl) (p : x ≡ y) (q : y ≡ z) (s : z ≡ w)
     → r ∙ ((p ∙ q) ∙ s) ≡ p ∙ (q ∙ s)
asc₀ refl refl q s = refl

-- the (R2) invariant's step (Chain3.Step43.s0step), its middle slot the
-- first projection of the pair of maps g, not ap fst of ap g
opaque
  unfolding V2.tr3ᵛ
  s0stepN : {A₁ A₂ A₃ : Set} {R₁₂ : A₁ → A₂ → Set} {R₂₃ : A₂ → A₃ → Set} {R₁₃ : A₁ → A₃ → Set}
            (T : Tri R₁₂ R₂₃ R₁₃) {a₁ : A₁} {a₂ : A₂} {a₃ : A₃}
            {x₁₂ y₁₂ : R₁₂ a₁ a₂} {x₁₃ y₁₃ : R₁₃ a₁ a₃} (e₁₂ : x₁₂ ≡ y₁₂) (e₁₃ : x₁₃ ≡ y₁₃)
            {H : Set} (g : H → Σ (R₂₃ a₂ a₃) (λ n → T a₁ a₂ a₃ x₁₂ n x₁₃)) {h₁ h₀ : H} (o : h₁ ≡ h₀)
            (t₀ : T a₁ a₂ a₃ y₁₂ (fst (g h₀)) y₁₃) → snd (g h₀) ≡ trTri T (sym e₁₂) (sym e₁₃) t₀
          → tr3ᵛ (T a₁ a₂ a₃) e₁₂ (ap (λ z → fst (g z)) o) e₁₃ (snd (g h₁)) ≡ t₀
  s0stepN T refl refl g refl t₀ c = c

-- the junction on a triangle that steps already (Chain3.Step43.KJTStep)
module JN {NI Xθ : Set} (pNI : isProp NI) (x₀ : Xθ) (ν : Xθ → NI)
           (C C' : NI → Set) (pC : {n : NI} → C' n → C n) (D D' : Set) (pD : D' → D)
           (R : (μ : Xθ → NI) → C (μ x₀) → D → Set) (R' : (μ : Xθ → NI) → C' (μ x₀) → D' → Set)
           (pR : (μ : Xθ → NI) {c : C' (μ x₀)} {d : D'} → R' μ c d → R μ (pC c) (pD d))
           (Lp Lp' : Set) (pL : Lp' → Lp)
           (N₁ : (n : NI) → Lp → C n → Set) (N₁' : (n : NI) → Lp' → C' n → Set)
           (pN : (n : NI) {l : Lp'} {c : C' n} → N₁' n l c → N₁ n (pL l) (pC c))
           (R₁₃ : Lp → D → Set) (R₁₃' : Lp' → D' → Set) (p₁₃ : {l : Lp'} {d : D'} → R₁₃' l d → R₁₃ (pL l) (pD d))
           (T : (μ : Xθ → NI) (l : Lp) (c : C (μ x₀)) (d : D) → N₁ (μ x₀) l c → R μ c d → R₁₃ l d → Set)
           (T' : (μ : Xθ → NI) (l : Lp') (c : C' (μ x₀)) (d : D') → N₁' (μ x₀) l c → R' μ c d → R₁₃' l d → Set)
           (pT : (μ : Xθ → NI) {l : Lp'} {c : C' (μ x₀)} {d : D'} {r₁₂ : N₁' (μ x₀) l c} {r : R' μ c d} {r₁₃ : R₁₃' l d}
               → T' μ l c d r₁₂ r r₁₃ → T μ (pL l) (pC c) (pD d) (pN (μ x₀) r₁₂) (pR μ r) (p₁₃ r₁₃)) where

  module K = V2.KJTStep pNI x₀ ν C C' pC D D' pD R R' pR Lp Lp' pL N₁ N₁' pN R₁₃ R₁₃' p₁₃ T T' pT

  jst : {l : Lp'} {c : C' (ν x₀)} {d : D'} {r₁₂ : N₁' (ν x₀) l c} {r : R' ν c d} {r₁₃ : R₁₃' l d}
        {y₁₂ : N₁ (ν x₀) (pL l) (pC c)} {r⁰ : R ν (pC c) (pD d)} {y₁₃ : R₁₃ (pL l) (pD d)}
        (e₁₂ : pN (ν x₀) r₁₂ ≡ y₁₂) (h : pR ν r ≡ r⁰) (e₁₃ : p₁₃ r₁₃ ≡ y₁₃)
        (t : T' ν l c d r₁₂ r r₁₃) {t⁰ : T ν (pL l) (pC c) (pD d) y₁₂ r⁰ y₁₃}
      → tr3ᵛ (T ν (pL l) (pC c) (pD d)) e₁₂ h e₁₃ (pT ν t) ≡ t⁰
      → tr3ᵛ (T (λ _ → ν x₀) (pL l) (pC c) (pD d)) e₁₂
             (KJ.Junc.Two.Jstep pNI x₀ ν C C' pC D D' pD R R' pR r ∙ ap (KJ.Junc.One.J pNI x₀ ν C D R) h) e₁₃
             (pT (λ _ → ν x₀) (V2.KJT.JT pNI x₀ ν C' D' R' Lp' N₁' R₁₃' T' t))
        ≡ V2.KJT.JT pNI x₀ ν C D R Lp N₁ R₁₃ T t⁰
  jst e₁₂ h e₁₃ t s =
    V2.po3-∙ (T (λ _ → ν x₀) _ _ _) refl _ refl e₁₂ (ap (KJ.Junc.One.J pNI x₀ ν C D R) h) e₁₃
      (trTr3₂ (T (λ _ → ν x₀) _ _ _) _ (K.JTstep t))
      (V2.apo3-₂ (T ν _ _ _) (T (λ _ → ν x₀) _ _ _) (KJ.Junc.One.J pNI x₀ ν C D R)
                 (V2.KJT.JT pNI x₀ ν C D R Lp N₁ R₁₃ T) e₁₂ h e₁₃ s)

module Cng {W : Set} {X₀ : W → Set} (p : (w : W) → X₀ w) where

  -- a step p w ≡ x₀ (from the projection of w to a value one level down)
  mvS : {w w' : W} (e₁ : w ≡ w') {x₀ : X₀ w} {x₀' : X₀ w'} (e₀ : tr X₀ e₁ x₀ ≡ x₀') → p w ≡ x₀ → p w' ≡ x₀'
  mvS refl refl s = s

  mvY : {Y : W → Set} {F : (w : W) → Y w} {G : (w : W) → X₀ w → Y w} {w w' : W} (e₁ : w ≡ w') {x₀ : X₀ w} {x₀' : X₀ w'}
        (e₀ : tr X₀ e₁ x₀ ≡ x₀') → F w ≡ G w x₀ → F w' ≡ G w' x₀'
  mvY refl refl q = q

  cng : {Y : W → Set} {F : (w : W) → Y w} {G : (w : W) → X₀ w → Y w} (P : (w : W) (x₀ : X₀ w) → p w ≡ x₀ → F w ≡ G w x₀)
        {w w' : W} (e₁ : w ≡ w') {x₀ : X₀ w} {x₀' : X₀ w'} (e₀ : tr X₀ e₁ x₀ ≡ x₀') {s : p w ≡ x₀} {s' : p w' ≡ x₀'}
      → mvS e₁ e₀ s ≡ s' → mvY {Y} {F} {G} e₁ e₀ (P w x₀ s) ≡ P w' x₀' s'
  cng P refl refl refl = refl

-- The step of a triangle moved along paths of all its data (its points
-- included): S w v a b c is the step, over the edges' steps a, b, c.
module Fin1 {L U D L₀ U₀ D₀ : Set} (πl : L → L₀) (πu : U → U₀) (πd : D → D₀)
            (R₁₂ : L → U → Set) (R₂₃ : U → D → Set) (R₁₃ : L → D → Set)
            (Q₁₂ : L₀ → U₀ → Set) (Q₂₃ : U₀ → D₀ → Set) (Q₁₃ : L₀ → D₀ → Set)
            (p₁₂ : {l : L} {u : U} → R₁₂ l u → Q₁₂ (πl l) (πu u)) (p₂₃ : {u : U} {d : D} → R₂₃ u d → Q₂₃ (πu u) (πd d))
            (p₁₃ : {l : L} {d : D} → R₁₃ l d → Q₁₃ (πl l) (πd d))
            (T : (l : L) (u : U) (d : D) → R₁₂ l u → R₂₃ u d → R₁₃ l d → Set)
            (T₀ : (l : L₀) (u : U₀) (d : D₀) → Q₁₂ l u → Q₂₃ u d → Q₁₃ l d → Set)
            (pT : {l : L} {u : U} {d : D} {a : R₁₂ l u} {b : R₂₃ u d} {c : R₁₃ l d} → T l u d a b c → T₀ (πl l) (πu u) (πd d) (p₁₂ a) (p₂₃ b) (p₁₃ c)) where

  W : Set
  W = Σ L (λ l → Σ U (λ u → Σ D (λ d → Σ (R₁₂ l u) (λ a → Σ (R₂₃ u d) (λ b → Σ (R₁₃ l d) (T l u d a b))))))

  V : W → Set
  V (l , u , d , _) = Σ (Q₁₂ (πl l) (πu u)) (λ a → Σ (Q₂₃ (πu u) (πd d)) (λ b → Σ (Q₁₃ (πl l) (πd d)) (T₀ (πl l) (πu u) (πd d) a b)))

  q₁₂ q₂₃ q₁₃ : (w : W) → V w → Set
  q₁₂ (_ , _ , _ , a , _) v = p₁₂ a ≡ fst v
  q₂₃ (_ , _ , _ , _ , b , _) v = p₂₃ b ≡ fst (snd v)
  q₁₃ (_ , _ , _ , _ , _ , c , _) v = p₁₃ c ≡ fst (snd (snd v))

  S : (w : W) (v : V w) → q₁₂ w v → q₂₃ w v → q₁₃ w v → Set
  S (l , u , d , _ , _ , _ , t) v a b c = V2.tr3ᵛ (T₀ (πl l) (πu u) (πd d)) a b c (pT t) ≡ snd (snd (snd v))

  mv : (q : (w : W) → V w → Set) {w w' : W} (e₁ : w ≡ w') {v : V w} {v' : V w'} (e₀ : tr V e₁ v ≡ v') → q w v → q w' v'
  mv q refl refl s = s

  fin1 : {w w' : W} (e₁ : w ≡ w') {v : V w} {v' : V w'} (e₀ : tr V e₁ v ≡ v') {a : q₁₂ w v} {b : q₂₃ w v} {c : q₁₃ w v} {a' : q₁₂ w' v'} {b' : q₂₃ w' v'} {c' : q₁₃ w' v'}
       → mv q₁₂ e₁ e₀ a ≡ a' → mv q₂₃ e₁ e₀ b ≡ b' → mv q₁₃ e₁ e₀ c ≡ c' → S w v a b c → S w' v' a' b' c'
  fin1 refl refl refl refl refl s = s

-- a 2-path composed with a path on the right
wh : {A : Set} {a b c : A} (r : b ≡ c) {q q' : a ≡ b} → q ≡ q' → q ∙ r ≡ q' ∙ r
wh r refl = refl

-- a bridge step, then the image of the composite's step
edge₂₄ : {A B C D : Set} (br : C → D) (f : A → B → C) {a a' : A} {b b' : B} (p : a ≡ a') (q : b ≡ b')
         {d : D} (β : d ≡ br (f a b)) {s : br (f a' b') ≡ d}
       → s ≡ ap₂ (λ x y → br (f x y)) (sym p) (sym q) ∙ sym β
       → β ∙ ap br (ap₂ᵛ f p q) ≡ sym s
edge₂₄ br f refl refl refl refl = refl
