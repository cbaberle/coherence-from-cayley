{-# OPTIONS --without-K #-}

------------------------------------------------------------------------
-- A path between two labelled cones on a triangle of maps amounts to three
-- paths between vertices, three squares, and one cube.
--
-- This is the cube that the dependent side of the comparison produces at one
-- maximal flag in degree 4.
--
-- Given g : B → C, h : C → D, j : B → D and θ : j ∼ h ∘ g, a labelled
-- cone is a point of
--   E = Σ b c d, (c ≡ g b) × (d ≡ h c) × (d ≡ j b)
-- with a square in  W (b,c,d,p,q,r) = (q ∙ ap h p ≡ r ∙ θ b).
-- A path of cones (e , S) ≡ (e' , S') amounts to paths u v w between the
-- vertices, three squares P Q R relating the edges, and a cube: the two
-- pastings of six squares, with the same two ends,
--   S , N(u) , R    and    h_*P , Q , S'
-- where N(u) is naturality of θ along u.
--
-- Conventions.  _∙_ computes on a reflexivity on the left, _∙'_ on the
-- right; each square puts its vertical sides where they compute.  With
-- these conventions every face is reflexivity, and every vertex path is
-- its unpadded form, at the reflexive path, so the cube lemma holds by
-- path induction with no unit bookkeeping.  (Any other conventions are
-- related to these by the usual unit and associativity cells.)
------------------------------------------------------------------------

module Cayley.Comparison.LowDegrees.Degree4.CubeLemma where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences

infixr 30 _∙'_
_∙'_ : {A : Set ℓ} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
p ∙' refl = p

ap-∙' : {A : Set ℓ} {B : Set ℓ'} (f : A → B) {x y z : A} (p : x ≡ y) (q : y ≡ z)
      → ap f (p ∙' q) ≡ ap f p ∙' ap f q
ap-∙' f p refl = refl

module _ {B C D : Set} (g : B → C) (h : C → D) (j : B → D) (θ : (b : B) → j b ≡ h (g b)) where

  E : Set
  E = Σ B (λ b → Σ C (λ c → Σ D (λ d → (c ≡ g b) × (d ≡ h c) × (d ≡ j b))))

  W : E → Set
  W (b , c , d , p , q , r) = q ∙ ap h p ≡ r ∙ θ b

  -- Naturality of θ.
  N : {b b' : B} (u : b ≡ b') → θ b ∙' ap h (ap g u) ≡ ap j u ∙ θ b'
  N refl = refl

  -- The components of a path of labelled cones.
  Comps : E → E → Set
  Comps (b , c , d , p , q , r) (b' , c' , d' , p' , q' , r') =
    Σ (b ≡ b') (λ u → Σ (c ≡ c') (λ v → Σ (d ≡ d') (λ w →
      (p ∙' ap g u ≡ v ∙ p') × (q ∙' ap h v ≡ w ∙ q') × (r ∙' ap j u ≡ w ∙ r'))))

  comps : (e e' : E) → e ≡ e' → Comps e e'
  comps e .e refl = refl , refl , refl , refl , refl , refl

  private
    mk : (e e' : E) → Comps e e' → e ≡ e'
    mk (b , c , d , p , q , r) (.b , .c , .d , .p , .q , .r) (refl , refl , refl , refl , refl , refl) = refl

    mk-comps : (e e' : E) (l : e ≡ e') → mk e e' (comps e e' l) ≡ l
    mk-comps e .e refl = refl

    comps-mk : (e e' : E) (k : Comps e e') → comps e e' (mk e e' k) ≡ k
    comps-mk (b , c , d , p , q , r) (.b , .c , .d , .p , .q , .r) (refl , refl , refl , refl , refl , refl) = refl

  compsE : (e e' : E) → (e ≡ e') ≃ Comps e e'
  compsE e e' = comps e e' , qinv→isEquiv (mk e e') (mk-comps e e') (comps-mk e e')

  -- The six faces, each a function of the data it depends on.
  module Faces {b b' : B} {c c' : C} {d d' : D} (p : c ≡ g b) (q : d ≡ h c) (r : d ≡ j b)
               (p' : c' ≡ g b') (q' : d' ≡ h c') (r' : d' ≡ j b')
               (u : b ≡ b') (v : c ≡ c') (w : d ≡ d') where

    -- The six vertices: the paths d ≡ h (g b'), one for each order of
    -- opening the three cuts.
    L321 = q ∙ (ap h p ∙' ap h (ap g u))
    L231 = r ∙ (θ b ∙' ap h (ap g u))
    L213 = r ∙ (ap j u ∙ θ b')
    L123 = w ∙ (r' ∙ θ b')
    L312 = q ∙ (ap h v ∙ ap h p')
    L132 = w ∙ (q' ∙ ap h p')

    -- S with its suffix.
    FS : (q ∙ ap h p ≡ r ∙ θ b) → L321 ≡ L231
    FS S = sufS S (ap h (ap g u))
      where
        sufS : {y : D} → (q ∙ ap h p ≡ r ∙ θ b) → (z : h (g b) ≡ y)
             → q ∙ (ap h p ∙' z) ≡ r ∙ (θ b ∙' z)
        sufS S refl = S

    -- N(u) with its prefix.
    FN : L231 ≡ L213
    FN = ap (λ X → r ∙ X) (N u)

    -- R with its suffix.
    FR : (r ∙' ap j u ≡ w ∙ r') → L213 ≡ L123
    FR R = sufR (ap j u) w R
      where
        sufR : {y : D} {d₁ : D} (y' : j b ≡ y) (w₁ : d ≡ d₁) {r₁ : d₁ ≡ y} {t : y ≡ h (g b')}
             → (r ∙' y' ≡ w₁ ∙ r₁) → r ∙ (y' ∙ t) ≡ w₁ ∙ (r₁ ∙ t)
        sufR refl refl R₁ = ap (λ X → X ∙ _) R₁

    -- The image of P under h, with its prefix.
    FP : (p ∙' ap g u ≡ v ∙ p') → L321 ≡ L312
    FP P = ap (λ X → q ∙ X) (sym (ap-∙' h p (ap g u)) ∙ (ap (ap h) P ∙ ap-∙ h v p'))

    -- Q with its suffix.
    FQ : (q ∙' ap h v ≡ w ∙ q') → L312 ≡ L132
    FQ Q = sufQ (ap h v) w Q
      where
        sufQ : {y : D} {d₁ : D} (y' : h c ≡ y) (w₁ : d ≡ d₁) {q₁ : d₁ ≡ y} {t : y ≡ h (g b')}
             → (q ∙' y' ≡ w₁ ∙ q₁) → q ∙ (y' ∙ t) ≡ w₁ ∙ (q₁ ∙ t)
        sufQ refl refl Q₁ = ap (λ X → X ∙ _) Q₁

    -- S' with its prefix.
    FS' : (q' ∙ ap h p' ≡ r' ∙ θ b') → L132 ≡ L123
    FS' S' = preS w S'
      where
        preS : {d₀ : D} (w₁ : d₀ ≡ d') → (q' ∙ ap h p' ≡ r' ∙ θ b')
             → w₁ ∙ (q' ∙ ap h p') ≡ w₁ ∙ (r' ∙ θ b')
        preS refl S₁ = S₁

    -- The cube: the two pastings agree.
    Cube : (q ∙ ap h p ≡ r ∙ θ b) → (q' ∙ ap h p' ≡ r' ∙ θ b')
         → (p ∙' ap g u ≡ v ∙ p') → (q ∙' ap h v ≡ w ∙ q') → (r ∙' ap j u ≡ w ∙ r') → Set
    Cube S S' P Q R = (FS S ∙' FN) ∙' FR R ≡ FP P ∙ (FQ Q ∙ FS' S')

  CubeOf : (e e' : E) → W e → W e' → Comps e e' → Set
  CubeOf (b , c , d , p , q , r) (b' , c' , d' , p' , q' , r') S S' (u , v , w , P , Q , R) =
    Faces.Cube p q r p' q' r' u v w S S' P Q R

  -- The cube lemma: over a path of labelled cones, the comparison of the
  -- squares is the cube.  At the reflexive path both sides are S ≡ S'.
  cubeLemma : (e e' : E) (l : e ≡ e') (S : W e) (S' : W e')
            → (tr W l S ≡ S') ≃ CubeOf e e' S S' (comps e e' l)
  cubeLemma e .e refl S S' = ≃-refl

  -- Paths of cones.
  Cone : Set
  Cone = Σ E W

  conePathE : (e e' : E) (S : W e) (S' : W e')
            → _≡_ {A = Cone} (e , S) (e' , S') ≃ Σ (Comps e e') (CubeOf e e' S S')
  conePathE e e' S S' =
      Σ≡E
    ● Σ-fib (λ l → cubeLemma e e' l S S')
    ● Σ-base (compsE e e') (CubeOf e e' S S')
