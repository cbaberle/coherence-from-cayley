{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- A criterion, for arbitrary data, for the canonical end of κ at one level
-- to project to the canonical end of the level below.
--
-- The canonical end E compares the canonical closure's lower data with the
-- reading of its horn.  The criterion needs the path between the two forms
-- of the closure to project (hF), and all other pieces to come from outer
-- paths.
--
--   inv-ε≡ε', injE-ap     the two counits of an equivalence agree, and
--               Links.Step08.injE is a section of ap;
--   Zinv.zproj  two sections of one restriction ZE, joined by injE of
--               their base paths: one extension up (TowerState.Step04.
--               ΣMap), the join projects to the join, when the second
--               section's base path does;
--   PE          the first-projection step of the canonical end
--               (Chain1.Step03.pET₁), abstractly.  E b is a face path,
--               read (ap can (face b)), then the reading's own end R b at
--               the third face.  The step holds as soon as
--                 hF   the face path one level up projects to the face
--                      path, along lay and m1;
--                 …O   the other pieces are strongly IsO: the closure's
--                      own splitting c1, m1, chy, the end R, and the
--                      reading's level compatibility Lπ at the horns of
--                      third faces (so the end one level up projects to the
--                      end: hR);
--               provided that the closure's step Pz is ap Xc (sym q) ∙ sym
--               lay, and that the canonical horn's projection qc moves the
--               third face along the same path q: this is what the step
--               forces on qc;
--   HF          hF from the projection of the join of the two sections
--               (Zinv.zproj) and strong pieces at every 3-face closure.
------------------------------------------------------------------------

module Cayley.Comparison.Cube.Horns.Step20 where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences using (ε' ; τ ; ap-∙ ; ap-∘ ; ap-sym ; apE)
import Cayley.Comparison.Cube.TowerState.Step04 as U0
import Cayley.Comparison.Cube.ContextWedges.Step17 as W0
import Cayley.Comparison.Cube.Links.Step08 as LY2
open import Cayley.Comparison.Cube.ContextWedges.Step18 using (IsOs ; isos-∙ ; isos-sym ; isos-ap ; isos-eq)

------------------------------------------------------------------------
-- Equivalences.

inv-ε≡ε' : {A B : Set} (e : A ≃ B) (b : B) → inv-ε e b ≡ ε' e b
inv-ε≡ε' {A} {B} e b = go (snd (snd (snd e)) b)
  where
    go : {a : A} {b' : B} (q : fst e a ≡ b')
       → ap (λ y → fst e (inv e y)) (sym q) ∙ ap (fst e) (inv-η e a) ∙ q ≡ ε' e b'
    go {a} refl = ∙-unitʳ (ap (fst e) (inv-η e a)) ∙ τ e a

-- Links.Step08.injE is a section of ap
injE-ap : {A B : Set} (f : A → B) (e : isEquiv f) {x y : A} (q : f x ≡ f y) → ap f (LY2.injE f e q) ≡ q
injE-ap {A} {B} f e {x} {y} q =
    ap-∙ f (sym (inv-η E x)) (ap (inv E) q ∙ inv-η E y)
  ∙ ap2' (ap-sym f (inv-η E x) ∙ ap sym (τ E x)) (ap-∙ f (ap (inv E) q) (inv-η E y) ∙ ap2' (sym (ap-∘ (inv E) f q)) (τ E y))
  ∙ go q
  where
    E = f , e
    ap2' : {X : Set} {a b c : X} {p p' : a ≡ b} {r r' : b ≡ c} → p ≡ p' → r ≡ r' → p ∙ r ≡ p' ∙ r'
    ap2' refl refl = refl
    go : {b b' : B} (q : b ≡ b') → sym (ε' E b) ∙ (ap (λ y → f (inv E y)) q ∙ ε' E b') ≡ q
    go {b} refl = ∙-invˡ (ε' E b)

-- paths with the same image under an equivalence are equal
ap-inj : {A B : Set} (f : A → B) (e : isEquiv f) {x y : A} (p q : x ≡ y) → ap f p ≡ ap f q → p ≡ q
ap-inj f e p q H = sym (inv-η (apE (f , e)) p) ∙ ap (inv (apE (f , e))) H ∙ inv-η (apE (f , e)) q

------------------------------------------------------------------------
-- Two sections of a restriction, one extension up.

module Zinv {Z B : Set} {Z' : Z → Set} {B' : B → Set} (f : Z → B) (g : (z : Z) → Z' z → B' (f z))
            (e : isEquiv f) (eg : (z : Z) → isEquiv (g z)) where

  private
    module S = W0.ΣMapε {B = Z'} {B' = B'} (f , e) g eg

  -- the counit one extension up projects to the counit
  inv-εΣ : (b : Σ B B') → ap fst (inv-ε S.E' b) ≡ inv-ε (f , e) (fst b)
  inv-εΣ b = ap (ap fst) (inv-ε≡ε' S.E' b) ∙ S.εΣ b ∙ sym (inv-ε≡ε' (f , e) (fst b))

  -- an equivalence E₁ that is ΣMap's, with its types and projections (at a
  -- chain all five have their own names: one conversion, at Is); its
  -- inverse, projected; and the base path of a section z₁ that is that
  -- inverse up to u₁, over a section z₀ that is the lower one up to u₀
  Pk : Set₁
  Pk = Σ Set (λ A⁺ → Σ Set (λ B⁺ → Σ (A⁺ → Z) (λ _ → Σ (B⁺ → B) (λ _ → A⁺ ≃ B⁺))))

  Is : {A⁺ B⁺ : Set} (pA : A⁺ → Z) (pB : B⁺ → B) (E₁ : A⁺ ≃ B⁺) → Set₁
  Is {A⁺} {B⁺} pA pB E₁ = _≡_ {A = Pk} (A⁺ , B⁺ , pA , pB , E₁) (Σ Z Z' , Σ B B' , fst , fst , S.E')

  wr : {A⁺ B⁺ : Set} {pA : A⁺ → Z} {pB : B⁺ → B} {E₁ : A⁺ ≃ B⁺} → Is pA pB E₁ → (b : B⁺) → pA (inv E₁ b) ≡ inv (f , e) (pB b)
  wr refl b = refl

  st : {A⁺ B⁺ : Set} {pA : A⁺ → Z} {pB : B⁺ → B} {E₁ : A⁺ ≃ B⁺} → Is pA pB E₁ → (z : A⁺) → pB (fst E₁ z) ≡ f (pA z)
  st refl z = refl

  secε : {A⁺ B⁺ : Set} {pA : A⁺ → Z} {pB : B⁺ → B} {E₁ : A⁺ ≃ B⁺} (q : Is pA pB E₁) (b : B⁺) {z₁ : A⁺} {z₀ : Z}
         (p₁ : fst E₁ z₁ ≡ b) (p₀ : f z₀ ≡ pB b) (zr : pA z₁ ≡ z₀)
         (u₁ : Σ (z₁ ≡ inv E₁ b) (λ u → p₁ ≡ ap (fst E₁) u ∙ ε' E₁ b)) (u₀ : Σ (z₀ ≡ inv (f , e) (pB b)) (λ u → p₀ ≡ ap f u ∙ ε' (f , e) (pB b)))
       → zr ≡ ap pA (fst u₁) ∙ wr q b ∙ sym (fst u₀)
       → ap pB p₁ ≡ st q z₁ ∙ ap f zr ∙ p₀
  secε refl b _ _ _ (refl , refl) (refl , refl) refl = S.εΣ b

  -- a second section s with its base path sε, at the two levels
  zproj : (b : Σ B B') (z₁ : Σ Z Z') (z₀ : Z) (s₁ : U0.ΣMap.F {B = Z'} {B' = B'} f g e eg z₁ ≡ b) (s₀ : f z₀ ≡ fst b)
          (zr : fst z₁ ≡ z₀) → ap fst s₁ ≡ ap f zr ∙ s₀
        → ap fst (LY2.injE (U0.ΣMap.F {B = Z'} {B' = B'} f g e eg) (U0.ΣMap.isEquivF {B = Z'} {B' = B'} f g e eg) {z₁} {inv S.E' b}
                        (s₁ ∙ sym (inv-ε S.E' b)))
          ≡ zr ∙ LY2.injE f e {z₀} {inv (f , e) (fst b)} (s₀ ∙ sym (inv-ε (f , e) (fst b)))
  zproj b z₁ z₀ s₁ s₀ refl H =
    ap-inj f e _ _
      ( sym (ap-∘ fst f (LY2.injE (fst S.E') (snd S.E') q₁))
      ∙ ap-∘ (fst S.E') fst (LY2.injE (fst S.E') (snd S.E') q₁)
      ∙ ap (ap fst) (injE-ap (fst S.E') (snd S.E') q₁)
      ∙ ap-∙ fst s₁ (sym (inv-ε S.E' b))
      ∙ ap (λ r → r ∙ ap fst (sym (inv-ε S.E' b))) H
      ∙ ap (λ r → s₀ ∙ r) (ap-sym fst (inv-ε S.E' b) ∙ ap sym (inv-εΣ b))
      ∙ sym (injE-ap f e q₀))
    where
      q₁ = s₁ ∙ sym (inv-ε S.E' b)
      q₀ = s₀ ∙ sym (inv-ε (f , e) (fst b))

  -- the same at any UC term equal to ΣMap's
  zprojN : (e₁ : isEquiv (U0.ΣMap.F {B = Z'} {B' = B'} f g e eg)) → e₁ ≡ U0.ΣMap.isEquivF {B = Z'} {B' = B'} f g e eg
         → (b : Σ B B') (z₁ : Σ Z Z') (z₀ : Z) (s₁ : U0.ΣMap.F {B = Z'} {B' = B'} f g e eg z₁ ≡ b) (s₀ : f z₀ ≡ fst b)
           (zr : fst z₁ ≡ z₀) → ap fst s₁ ≡ ap f zr ∙ s₀
         → Σ (fst (inv (U0.ΣMap.F {B = Z'} {B' = B'} f g e eg , e₁) b) ≡ inv (f , e) (fst b)) (λ iv →
             ap fst (LY2.injE (U0.ΣMap.F {B = Z'} {B' = B'} f g e eg) e₁ {z₁} {inv (U0.ΣMap.F {B = Z'} {B' = B'} f g e eg , e₁) b}
                              (s₁ ∙ sym (inv-ε (U0.ΣMap.F {B = Z'} {B' = B'} f g e eg , e₁) b))) ∙ iv
             ≡ zr ∙ LY2.injE f e {z₀} {inv (f , e) (fst b)} (s₀ ∙ sym (inv-ε (f , e) (fst b))))
  zprojN _ refl b z₁ z₀ s₁ s₀ zr H = refl , (∙-unitʳ _ ∙ zproj b z₁ z₀ s₁ s₀ zr H)

------------------------------------------------------------------------
-- The first-projection step of the canonical end.

-- lower data and cells; closures; third faces; bases; horns, at a level
-- and one level up
module PE {B : Set} {BA : B → Set} {B⁺ : Set} (sp : B⁺ → Σ B BA)
          {X X⁺ : Set} (px : X⁺ → X) (can : X → B) (can⁺ : X⁺ → B⁺)
          (c1 : (Z : X⁺) → fst (sp (can⁺ Z)) ≡ can (px Z))
          {Fy : Set} {Fy′ : Fy → Set} (CM : Fy → X) (CM⁺ : Σ Fy Fy′ → X⁺) (m1 : (y : Σ Fy Fy′) → px (CM⁺ y) ≡ CM (fst y))
          {H H⁺ : Set} (pH : H⁺ → H) (hy : Fy → H) (hy⁺ : Σ Fy Fy′ → H⁺) (chy : (y : Σ Fy Fy′) → pH (hy⁺ y) ≡ hy (fst y))
          (L : H → B) (L⁺ : H⁺ → B⁺) (Lπ : (h : H⁺) → fst (sp (L⁺ h)) ≡ L (pH h))
          -- bases (with a wedge), the closures over them, the third faces
          {U U⁺ : Set} (pu : U⁺ → U) (Xc : U → X) (Xc⁺ : U⁺ → X⁺) (lay : (b : U⁺) → px (Xc⁺ b) ≡ Xc (pu b))
          (fT : U → Fy) (fT′ : (b : U⁺) → Fy′ (fT (pu b)))
          (face : (b : U) → Xc b ≡ CM (fT b)) (face⁺ : (b : U⁺) → Xc⁺ b ≡ CM⁺ (fT (pu b) , fT′ b))
          (hF : (b : U⁺) → sym (lay b) ∙ ap px (face⁺ b) ∙ m1 (fT (pu b) , fT′ b) ≡ face (pu b))
          (R : (b : U) → can (CM (fT b)) ≡ L (hy (fT b))) (R⁺ : (b : U⁺) → can⁺ (CM⁺ (fT (pu b) , fT′ b)) ≡ L⁺ (hy⁺ (fT (pu b) , fT′ b)))
          -- their strengths
          (c1O : (Z : X⁺) → IsOs (c1 Z)) (m1O : (y : Σ Fy Fy′) → IsOs (m1 y)) (chyO : (y : Σ Fy Fy′) → IsOs (chy y))
          (LπO : (y : Σ Fy Fy′) → IsOs (Lπ (hy⁺ y))) (RO : (b : U) → IsOs (R b)) (R⁺O : (b : U⁺) → IsOs (R⁺ b)) where

  -- the end one level up projects to the end: every piece is strongly IsO
  hR : (b : U⁺) → sym (c1 (CM⁺ (fT (pu b) , fT′ b))) ∙ ap (λ u → fst (sp u)) (R⁺ b) ∙ (Lπ (hy⁺ (fT (pu b) , fT′ b)) ∙ ap L (chy (fT (pu b) , fT′ b)))
                ≡ ap can (m1 (fT (pu b) , fT′ b)) ∙ R (pu b)
  hR b = isos-eq (isos-∙ (isos-sym (c1O _)) (isos-∙ (isos-ap (λ u → fst (sp u)) (R⁺O b)) (isos-∙ (LπO _) (isos-ap L (chyO _)))))
                 (isos-∙ (isos-ap can (m1O _)) (RO (pu b)))

  private
    c1nat : {Z Z' : X⁺} (r : Z ≡ Z') → sym (c1 Z) ∙ ap (λ u → fst (sp u)) (ap can⁺ r) ≡ ap can (ap px r) ∙ sym (c1 Z')
    c1nat {Z} refl = ∙-unitʳ (sym (c1 Z))

  -- the end over a base, at a level and one level up
  E : (b : U) → can (Xc b) ≡ L (hy (fT b))
  E b = ap can (face b) ∙ R b

  E⁺ : (b : U⁺) → can⁺ (Xc⁺ b) ≡ L⁺ (hy⁺ (fT (pu b) , fT′ b))
  E⁺ b = ap can⁺ (face⁺ b) ∙ R⁺ b

  -- the canonical horn's projection at a base path q
  qc : {b₀ : U} (b₁ : U⁺) (q : pu b₁ ≡ b₀) → pH (hy⁺ (fT (pu b₁) , fT′ b₁)) ≡ hy (fT b₀)
  qc b₁ q = chy (fT (pu b₁) , fT′ b₁) ∙ ap hy (ap fT q)

  -- over the base, all but the final move
  core : (b₁ : U⁺)
       → ap can (sym (lay b₁)) ∙ sym (c1 (Xc⁺ b₁)) ∙ ap (λ u → fst (sp u)) (E⁺ b₁) ∙ (Lπ (hy⁺ (fT (pu b₁) , fT′ b₁)) ∙ ap L (chy (fT (pu b₁) , fT′ b₁)))
         ≡ E (pu b₁)
  core b₁ = a1 (ap can (sym (lay b₁))) (sym (c1 (Xc⁺ b₁))) (ap can⁺ (face⁺ b₁)) (R⁺ b₁) (Lπ (hy⁺ y₁) ∙ ap L (chy y₁))
              {d = ap can (ap px (face⁺ b₁))} {c' = sym (c1 (CM⁺ y₁))} (c1nat (face⁺ b₁)) (hR b₁)
          ∙ a2 (sym (lay b₁)) (ap px (face⁺ b₁)) (m1 y₁) (R (pu b₁))
          ∙ ap (λ r → ap can r ∙ R (pu b₁)) (hF b₁)
    where
      y₁ = fT (pu b₁) , fT′ b₁

      a1 : {x₀ x₁ x₂ v : B} {u₀ u₁ u₂ : B⁺} (a : x₀ ≡ x₁) (c : x₁ ≡ fst (sp u₀)) (p : u₀ ≡ u₁) (r : u₁ ≡ u₂) (l : fst (sp u₂) ≡ v)
           {d : x₁ ≡ x₂} {c' : x₂ ≡ fst (sp u₁)} {n : x₂ ≡ v}
         → c ∙ ap (λ u → fst (sp u)) p ≡ d ∙ c' → c' ∙ ap (λ u → fst (sp u)) r ∙ l ≡ n
         → a ∙ c ∙ ap (λ u → fst (sp u)) (p ∙ r) ∙ l ≡ a ∙ (d ∙ n)
      a1 refl c refl refl l {d = refl} s₁ s₂ = ap (λ r → r ∙ l) (sym (∙-unitʳ c) ∙ s₁) ∙ s₂

      a2 : {x₀ x₁ x₂ x₃ : X} {v : B} (p₁ : x₀ ≡ x₁) (p₂ : x₁ ≡ x₂) (p₃ : x₂ ≡ x₃) (w : can x₃ ≡ v)
         → ap can p₁ ∙ (ap can p₂ ∙ (ap can p₃ ∙ w)) ≡ ap can (p₁ ∙ p₂ ∙ p₃) ∙ w
      a2 refl refl refl w = refl

  -- the step: Pz is q read through Xc, reversed, then lay; the split end n0 lies
  -- over c1 and Pz; the reading's splitting m over Lπ and qc
  step : {b₀ : U} (b₁ : U⁺) (q : pu b₁ ≡ b₀) {vc : BA (can (Xc b₀))} {vl : BA (L (hy (fT b₀)))}
         (n0 : sp (can⁺ (Xc⁺ b₁)) ≡ (can (Xc b₀) , vc)) (m : sp (L⁺ (hy⁺ (fT (pu b₁) , fT′ b₁))) ≡ (L (hy (fT b₀)) , vl))
       → ap fst n0 ≡ c1 (Xc⁺ b₁) ∙ ap can (sym (ap Xc (sym q) ∙ sym (lay b₁)))
       → ap fst m ≡ Lπ (hy⁺ (fT (pu b₁) , fT′ b₁)) ∙ ap L (qc b₁ q)
       → ap fst (sym n0 ∙ ap sp (E⁺ b₁) ∙ m) ≡ E b₀
  step b₁ refl n0 m H₀ Hm =
      ap-∙ fst (sym n0) (ap sp (E⁺ b₁) ∙ m)
    ∙ ap (λ r → ap fst (sym n0) ∙ r) (ap-∙ fst (ap sp (E⁺ b₁)) m)
    ∙ b1 (ap fst (sym n0)) {a' = ap can (sym (lay b₁))} {a'' = sym (c1 (Xc⁺ b₁))} (sym (ap-∘ sp fst (E⁺ b₁)))
         (ap-sym fst n0 ∙ ap sym H₀ ∙ b2 (c1 (Xc⁺ b₁)) (lay b₁)) Hm
         (ap (λ r → Lπ (hy⁺ (fT (pu b₁) , fT′ b₁)) ∙ ap L r) (∙-unitʳ (chy (fT (pu b₁) , fT′ b₁))))
    ∙ core b₁
    where
      b1 : {x t y z w : B} (a : x ≡ y) {a' : x ≡ t} {a'' : t ≡ y} {p p' : y ≡ z} {r r' r'' : z ≡ w}
         → p ≡ p' → a ≡ a' ∙ a'' → r ≡ r' → r' ≡ r'' → a ∙ (p ∙ r) ≡ a' ∙ a'' ∙ p' ∙ r''
      b1 a {refl} {refl} refl refl refl refl = refl
      b2 : {u : B} {x y : X} (c : u ≡ can x) (l : x ≡ y) → sym (c ∙ ap can (sym (refl ∙ sym l))) ≡ ap can (sym l) ∙ sym c
      b2 refl refl = refl

------------------------------------------------------------------------
-- The face path's projection (PE's hF), from the join of two sections'.

module HF {Z Z⁺ X X⁺ : Set} (pz : Z⁺ → Z) (px : X⁺ → X) (G N : Z → X) (G⁺ N⁺ : Z⁺ → X⁺)
          (g : (z : Z⁺) → px (G⁺ z) ≡ G (pz z)) (m : (z : Z⁺) → px (N⁺ z) ≡ N (pz z))
          (r : (z : Z) → G z ≡ N z) (r⁺ : (z : Z⁺) → G⁺ z ≡ N⁺ z)
          (gO : (z : Z⁺) → IsOs (g z)) (mO : (z : Z⁺) → IsOs (m z)) (rO : (z : Z) → IsOs (r z)) (r⁺O : (z : Z⁺) → IsOs (r⁺ z)) where

  K : (z : Z⁺) → sym (g z) ∙ ap px (r⁺ z) ∙ m z ≡ r (pz z)
  K z = isos-eq (isos-∙ (isos-sym (gO z)) (isos-∙ (isos-ap px (r⁺O z)) (mO z))) (rO (pz z))

  hF : {z w : Z⁺} (ζ⁺ : z ≡ w) {z₀ : Z} (zr : pz z ≡ z₀) (ζ : z₀ ≡ pz w) → ap pz ζ⁺ ≡ zr ∙ ζ
     → sym (g z ∙ ap G zr) ∙ ap px (ap G⁺ ζ⁺ ∙ r⁺ w) ∙ m w ≡ ap G ζ ∙ r (pz w)
  hF {z} refl refl ζ refl = ap (λ q → sym q ∙ ap px (r⁺ z) ∙ m z) (∙-unitʳ (g z)) ∙ K z

-- a composite read through a map
ap-spl : {Z Y X : Set} (F : Z → Y) (C : Y → X) {z w : Z} (ζ : z ≡ w) {y : Y} (t : F w ≡ y) → ap C (ap F ζ ∙ t) ≡ ap (λ z → C (F z)) ζ ∙ ap C t
ap-spl F C refl t = refl
