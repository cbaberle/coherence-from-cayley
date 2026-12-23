{-# OPTIONS --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- Over a base, a contractible type of wedges determines the third face with
-- a path between horns; one level up, both project to the level below.
--
-- A 3-face is determined by its base (uniqueness of completion), so its
-- third face can be read off a wedge.  The point is that the horn path is
-- compatible with the levels.  Plain homotopy type theory; the three chains
-- use it at their own face patterns.
--
-- One extension up, contexts are Σ-types and the 3-face's uniqueness of
-- completion is TowerState.Step04.ΣMap.  Here:
--
--   Sq.sqCoh     a square of equivalences e₁ over e₀: if η of e₁
--                projects to η of e₀, so does ε';
--   ΣMapε.εΣ     the ε′-coherence of ΣMap: ap fst (ε' E (b , b')) ≡
--                ε' e b, from η of the two factors (stepF, stepS) by Sq;
--   Core         the third face (third) over the data it reads: the
--                3-face's UC, the contractible wedges, a tetrahedron's
--                wedge and third face, and the horn maps;
--   Lev          two levels: contexts Σ Z₀ Z′, bases Σ Fb₀ Fb′ with UC
--                the ΣMap of the level-0 UC and fibrewise UC; third faces
--                Σ Fy₀ Fy′; wedges and horns with any projections pW, pH
--                commuting with hy, hw (chy, chw) and with hy-wz (chywz,
--                the squares projecting):
--     horn       the level-1 horn path projects to the level-0 horn path
--                at the projected wedge (uniqueness of paths in Σ Fb₀ Wd₀
--                over their base paths, and εΣ).
--
-- So a tower of third faces needs no datum beyond the squares' projection:
-- the level-(i+1) third face projects to the level-i third face over the
-- given level-i wedge up to ap hw of the wedge step, which is unique because
-- the wedges are contractible.
------------------------------------------------------------------------

module Cayley.Comparison.Cube.ContextWedges.Step17 where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences using (ε' ; τ ; ap-∘ ; ap-∙ ; ap-sym ; apE ; Σ-fib ; Σ-base ; Σ-contr-fib)
import Cayley.Comparison.Cube.TowerState.Step04 as U0

------------------------------------------------------------------------
-- Path lemmas.

ap-refl-path : {A B : Set} (f : A → B) {x : A} (q : x ≡ x) → refl ≡ q → refl ≡ ap f q
ap-refl-path f q refl = refl

∙-invʳ : {A : Set} {x y : A} (p : x ≡ y) → p ∙ sym p ≡ refl
∙-invʳ refl = refl

ap-fst-pair : {A : Set} {B : A → Set} {x : A} {b b' : B x} (q : b ≡ b')
            → ap fst (ap (λ v → _,_ {B = B} x v) q) ≡ refl
ap-fst-pair refl = refl

ap-fst-Σp : {A : Set} {B : A → Set} {u v : Σ A B} (p : fst u ≡ fst v) (q : tr B p (snd u) ≡ snd v)
          → ap fst (Σ-path {B = B} {u = u} {v = v} p q) ≡ p
ap-fst-Σp {u = a , b} {v = .a , .b} refl refl = refl

-- Paths in a Σ-type with contractible fibres agree when their base paths
-- do (a transparent TopParts.Relocation.Lift.unique).
uniqΣ : {A : Set} {B : A → Set} (c : (a : A) → isContr (B a)) {u v : Σ A B} (p q : u ≡ v)
      → ap fst p ≡ ap fst q → p ≡ q
uniqΣ c p q H = sym (inv-η (apE (Σ-contr-fib c)) p) ∙ ap (inv (apE (Σ-contr-fib c))) H ∙ inv-η (apE (Σ-contr-fib c)) q

------------------------------------------------------------------------
-- The square lemma (TopParts.CounitCoherence.Sq, plain): a square of equivalences
-- e₁ over e₀; if η of e₁ projects to η of e₀, so does ε'.

module Sq {A₁ B₁ A₀ B₀ : Set} (e₁ : A₁ ≃ B₁) (e₀ : A₀ ≃ B₀) (pA : A₁ → A₀) (pB : B₁ → B₀)
          (n : (a : A₁) → pB (fst e₁ a) ≡ fst e₀ (pA a))
          (m : (b : B₁) → pA (inv e₁ b) ≡ inv e₀ (pB b)) where

  L00 : {x y : A₀} (M : x ≡ y) (η' : y ≡ x) → refl ≡ M ∙ η' → refl ≡ ap (fst e₀) M ∙ ap (fst e₀) η'
  L00 refl η' H = ap-refl-path (fst e₀) η' H

  L0 : {c : B₀} {x : A₀} (q : c ≡ fst e₀ x) (M : x ≡ inv e₀ c)
     → refl ≡ M ∙ ap (inv e₀) q ∙ inv-η e₀ x → refl ≡ q ∙ ap (fst e₀) M ∙ ε' e₀ c
  L0 {x = x} refl M H = L00 M (inv-η e₀ x) H ∙ ap (λ z → ap (fst e₀) M ∙ z) (τ e₀ x)

  Lem : {a' a : A₁} (P : a' ≡ a) (M : pA a' ≡ inv e₀ (pB (fst e₁ a)))
      → ap pA P ≡ M ∙ ap (inv e₀) (n a) ∙ inv-η e₀ (pA a)
      → ap pB (ap (fst e₁) P) ≡ n a' ∙ ap (fst e₀) M ∙ ε' e₀ (pB (fst e₁ a))
  Lem {a = a} refl M H = L0 (n a) M H

  sqCoh : ((a : A₁) → ap pA (inv-η e₁ a) ≡ m (fst e₁ a) ∙ ap (inv e₀) (n a) ∙ inv-η e₀ (pA a))
        → (b : B₁) → ap pB (ε' e₁ b) ≡ n (inv e₁ b) ∙ ap (fst e₀) (m b) ∙ ε' e₀ (pB b)
  sqCoh hη b = tr S (ε' e₁ b) (atF (inv e₁ b))
    where
      S : B₁ → Set
      S b' = ap pB (ε' e₁ b') ≡ n (inv e₁ b') ∙ ap (fst e₀) (m b') ∙ ε' e₀ (pB b')

      atF : (a : A₁) → S (fst e₁ a)
      atF a = ap (ap pB) (sym (τ e₁ a)) ∙ Lem (inv-η e₁ a) (m (fst e₁ a)) (hη a)

------------------------------------------------------------------------
-- The ε′-coherence of ΣMap.

module ΣMapε {A A' : Set} {B : A → Set} {B' : A' → Set} (e : A ≃ A') (g : (x : A) → B x → B' (fst e x))
             (eg : (x : A) → isEquiv (g x)) where

  open U0.ΣMap {B = B} {B' = B'} (fst e) g (snd e) eg using (F ; isEquivF)

  -- the UC one extension up (TowerState.Step18.ucExt's equivalence)
  E' : Σ A B ≃ Σ A' B'
  E' = F , isEquivF

  stepF : (w : Σ A B) {u : Σ A (λ x → B' (fst e x))} (P : u ≡ fst (Σ-fib (λ x → g x , eg x)) w)
        → ap fst (ap (inv (Σ-fib (λ x → g x , eg x))) P ∙ inv-η (Σ-fib (λ x → g x , eg x)) w) ≡ ap fst P
  stepF w refl = ap-fst-pair (inv-η (g (fst w) , eg (fst w)) (snd w))

  stepS : (u : Σ A (λ x → B' (fst e x))) → ap fst (inv-η (Σ-base (fst e , snd e) B') u) ≡ inv-η e (fst u)
  stepS u = ap-fst-Σp (inv-η e (fst u)) _

  -- η one extension up projects to η.
  hη : (w : Σ A B) → ap fst (inv-η E' w) ≡ inv-η e (fst w)
  hη w = stepF w (inv-η (Σ-base (fst e , snd e) B') (fst (Σ-fib (λ x → g x , eg x)) w))
       ∙ stepS (fst (Σ-fib (λ x → g x , eg x)) w)

  -- Hence ε′ (Sq).
  εΣ : (b : Σ A' B') → ap fst (ε' E' b) ≡ ε' e (fst b)
  εΣ = Sq.sqCoh E' e fst fst (λ _ → refl) (λ _ → refl) hη

------------------------------------------------------------------------
-- Third's construction, over the data it reads.

module Core {Z Fb Fy H : Set} (ZE : Z ≃ Fb) (Wd : Fb → Set) (Wc : (b : Fb) → isContr (Wd b))
            (wz : (z : Z) → Wd (fst ZE z)) (ry : Z → Fy) (hy : Fy → H) (hw : (b : Fb) → Wd b → H)
            (hywz : (z : Z) → hy (ry z) ≡ hw (fst ZE z) (wz z)) where

  hwΣ : Σ Fb Wd → H
  hwΣ u = hw (fst u) (snd u)

  P : (b : Fb) (wg : Wd b) → _≡_ {A = Σ Fb Wd} (fst ZE (inv ZE b) , wz (inv ZE b)) (b , wg)
  P b wg = Σ-path (ε' ZE b) (isContr→isProp (Wc b) _ wg)

  third : (b : Fb) (wg : Wd b) → Σ Fy (λ x → hy x ≡ hw b wg)
  third b wg = ry (inv ZE b) , hywz (inv ZE b) ∙ ap hwΣ (P b wg)

------------------------------------------------------------------------
-- Two levels.

-- The rearrangement at the end of horn.
alg : {Y : Set} {a b b₀ y w e₁ e₀ : Y}
      (L : a ≡ b) (cs : b ≡ b₀) (R : b₀ ≡ e₀) (ce : e₁ ≡ e₀)
      (cy : a ≡ y) (h0 : y ≡ w) (Cw : w ≡ b₀) (P0 : w ≡ e₀)
    → L ∙ cs ≡ cy ∙ h0 ∙ Cw → R ≡ sym Cw ∙ P0
    → L ∙ (cs ∙ R ∙ sym ce) ≡ cy ∙ (h0 ∙ P0) ∙ sym ce
alg L cs .refl refl cy h0 refl refl A refl =
  ap (λ r → L ∙ r) (∙-unitʳ cs) ∙ A ∙ ap (λ r → cy ∙ r) (sym (∙-unitʳ (h0 ∙ refl)))

module Lev {Z₀ Fb₀ Fy₀ H₀ : Set} {Z' : Z₀ → Set} {Fb' : Fb₀ → Set}
  -- level 0
  (ZE₀ : Z₀ ≃ Fb₀) (Wd₀ : Fb₀ → Set) (Wc₀ : (b : Fb₀) → isContr (Wd₀ b))
  (wz₀ : (z : Z₀) → Wd₀ (fst ZE₀ z)) (ry₀ : Z₀ → Fy₀) (hy₀ : Fy₀ → H₀) (hw₀ : (b : Fb₀) → Wd₀ b → H₀)
  (hywz₀ : (z : Z₀) → hy₀ (ry₀ z) ≡ hw₀ (fst ZE₀ z) (wz₀ z))
  -- the 3-face's UC one extension up: fibrewise
  (ZE' : (z : Z₀) → Z' z → Fb' (fst ZE₀ z)) (eZE' : (z : Z₀) → isEquiv (ZE' z)) where

  module ε₁ = ΣMapε {B = Z'} {B' = Fb'} ZE₀ ZE' eZE'
  open ε₁ using () renaming (E' to ZE₁)

  module At {Fy' : Fy₀ → Set} {H₁ : Set}
    (Wd₁ : Σ Fb₀ Fb' → Set) (Wc₁ : (b : Σ Fb₀ Fb') → isContr (Wd₁ b))
    (wz₁ : (z : Σ Z₀ Z') → Wd₁ (fst ZE₁ z)) (ry' : (z : Σ Z₀ Z') → Fy' (ry₀ (fst z)))
    (hy₁ : Σ Fy₀ Fy' → H₁) (hw₁ : (b : Σ Fb₀ Fb') → Wd₁ b → H₁)
    (hywz₁ : (z : Σ Z₀ Z') → hy₁ (ry₀ (fst z) , ry' z) ≡ hw₁ (fst ZE₁ z) (wz₁ z))
    -- projections of wedges and horns
    (pW : (b : Σ Fb₀ Fb') → Wd₁ b → Wd₀ (fst b)) (pH : H₁ → H₀)
    (chy : (y : Σ Fy₀ Fy') → pH (hy₁ y) ≡ hy₀ (fst y))
    (chw : (b : Σ Fb₀ Fb') (w : Wd₁ b) → pH (hw₁ b w) ≡ hw₀ (fst b) (pW b w))
    -- the squares project: hy-wz one level up is hy-wz below, up to the
    -- projected tetrahedron wedge (the wedges are contractible)
    (chywz : (z : Σ Z₀ Z') → ap pH (hywz₁ z) ∙ chw (fst ZE₁ z) (wz₁ z)
                           ≡ chy (ry₀ (fst z) , ry' z) ∙ hywz₀ (fst z)
                             ∙ ap (hw₀ (fst ZE₀ (fst z))) (isContr→isProp (Wc₀ (fst ZE₀ (fst z))) (wz₀ (fst z)) (pW (fst ZE₁ z) (wz₁ z)))) where

    ry₁ : Σ Z₀ Z' → Σ Fy₀ Fy'
    ry₁ z = ry₀ (fst z) , ry' z

    module C₀ = Core ZE₀ Wd₀ Wc₀ wz₀ ry₀ hy₀ hw₀ hywz₀
    module C₁ = Core ZE₁ Wd₁ Wc₁ wz₁ ry₁ hy₁ hw₁ hywz₁

    pΣ : Σ (Σ Fb₀ Fb') Wd₁ → Σ Fb₀ Wd₀
    pΣ u = fst (fst u) , pW (fst u) (snd u)

    chwΣ : (u : Σ (Σ Fb₀ Fb') Wd₁) → pH (C₁.hwΣ u) ≡ C₀.hwΣ (pΣ u)
    chwΣ u = chw (fst u) (snd u)

    natH : {u v : Σ (Σ Fb₀ Fb') Wd₁} (P : u ≡ v) → ap pH (ap C₁.hwΣ P) ≡ chwΣ u ∙ ap C₀.hwΣ (ap pΣ P) ∙ sym (chwΣ v)
    natH {u} refl = sym (∙-invʳ (chwΣ u))

    -- The projected wedge path.
    wpath : (b : Σ Fb₀ Fb') (wg : Wd₁ b)
          → ap pΣ (C₁.P b wg)
            ≡ ap (λ v → _,_ {B = Wd₀} (fst ZE₀ (inv ZE₀ (fst b))) v)
                 (sym (isContr→isProp (Wc₀ (fst ZE₀ (inv ZE₀ (fst b)))) (wz₀ (inv ZE₀ (fst b))) (pW (fst ZE₁ (inv ZE₁ b)) (wz₁ (inv ZE₁ b)))))
              ∙ C₀.P (fst b) (pW b wg)
    wpath b wg =
      uniqΣ Wc₀ (ap pΣ (C₁.P b wg)) (ap pr (sym cw) ∙ C₀.P (fst b) (pW b wg))
        ( sym (ap-∘ pΣ fst (C₁.P b wg))
        ∙ ap-∘ fst fst (C₁.P b wg)
        ∙ ap (ap fst) (ap-fst-Σp {B = Wd₁} (ε' ZE₁ b) (isContr→isProp (Wc₁ b) _ wg))
        ∙ ε₁.εΣ b
        ∙ sym (ap-fst-Σp {B = Wd₀} (ε' ZE₀ (fst b)) (isContr→isProp (Wc₀ (fst b)) _ (pW b wg)))
        ∙ sym ( ap-∙ fst (ap pr (sym cw)) (C₀.P (fst b) (pW b wg))
              ∙ ap (λ r → r ∙ ap fst (C₀.P (fst b) (pW b wg))) (ap-fst-pair {B = Wd₀} (sym cw))))
      where
        z₀ = inv ZE₀ (fst b)
        pr = λ v → _,_ {B = Wd₀} (fst ZE₀ z₀) v
        cw = isContr→isProp (Wc₀ (fst ZE₀ z₀)) (wz₀ z₀) (pW (fst ZE₁ (inv ZE₁ b)) (wz₁ (inv ZE₁ b)))

    -- The level-1 horn path projects to the level-0 horn path at the
    -- projected wedge.
    horn : (b : Σ Fb₀ Fb') (wg : Wd₁ b)
         → ap pH (snd (C₁.third b wg)) ≡ chy (fst (C₁.third b wg)) ∙ snd (C₀.third (fst b) (pW b wg)) ∙ sym (chw b wg)
    horn b wg =
        ap-∙ pH (hywz₁ z) (ap C₁.hwΣ (C₁.P b wg))
      ∙ ap (λ r → ap pH (hywz₁ z) ∙ r) (natH (C₁.P b wg))
      ∙ alg (ap pH (hywz₁ z)) (chw (fst ZE₁ z) (wz₁ z)) (ap C₀.hwΣ (ap pΣ (C₁.P b wg))) (chw b wg)
            (chy (ry₁ z)) (hywz₀ (fst z)) (ap (hw₀ (fst ZE₀ (fst z))) cw) (ap C₀.hwΣ (C₀.P (fst b) (pW b wg)))
            (chywz z)
            ( ap (ap C₀.hwΣ) (wpath b wg)
            ∙ ap-∙ C₀.hwΣ (ap pr (sym cw)) (C₀.P (fst b) (pW b wg))
            ∙ ap (λ r → r ∙ ap C₀.hwΣ (C₀.P (fst b) (pW b wg)))
                 (sym (ap-∘ pr C₀.hwΣ (sym cw)) ∙ ap-sym (hw₀ (fst ZE₀ (fst z))) cw))
      where
        z = inv ZE₁ b
        pr = λ v → _,_ {B = Wd₀} (fst ZE₀ (fst z)) v
        cw = isContr→isProp (Wc₀ (fst ZE₀ (fst z))) (wz₀ (fst z)) (pW (fst ZE₁ z) (wz₁ z))
