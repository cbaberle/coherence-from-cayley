{-# OPTIONS --without-K #-}

------------------------------------------------------------------------
-- Evaluated at a further arrow, a hexagon for the Cayley map is a pentagon,
-- and the top face of the multiplihedron J₄ is a pentagon composed with that
-- arrow.
--
-- * Square algebra: rewriting the sides of a square composes (conjSq-∙),
--   cancels (conjSq-cancel), and commutes with pasting (paste-conj);
--   whiskering is natural in the whiskering path (whSq₂-nat).
-- * Evaluation: the map from 2-paths of binary functions to evaluated
--   squares with rewritten sides is an equivalence (convE), and the top
--   face of J₄ evaluates to the whiskered pentagon (topLemma).
-- * HEL: an evaluated hexagon for the Cayley map, with its sides rewritten
--   canonically (HP-ca, HP-cb), is its pentagon, as a square.
------------------------------------------------------------------------

module Cayley.LowLevels.Level3.MultiplihedronValues (Ob : Set) where

open import Cayley.Foundations.Prelude
open import Cayley.Recursion.Structures Ob
open import Cayley.LowLevels.Level1 Ob using (isFunctor)
open import Cayley.LowLevels.Level2.Explicit Ob using (refl-assoc)
open import Cayley.LowLevels.Level2.Base Ob using (ap₂)
open import Cayley.LowLevels.Level2.CoreLemma Ob using (Hex')
open import Cayley.LowLevels.Level2.Correctness Ob using (hA ; HexPent ; H2 ; H2-∙ ; H2-ap ; PathPathE ; HP-ca ; HP-cb ; HexPent-ev)
open import Cayley.LowLevels.Level3.Multiplihedron Ob using (paste)
open import Cayley.LowLevels.Level3.PointwisePaths Ob using (ev₂ ; Fe ; evSq)
open import Cayley.LowLevels.Level3.MacLaneK5 Ob

------------------------------------------------------------------------
-- Square algebra.

module _ {X Y : Set} (F' : X → Y) {xa xb : X} {ya yb : Y} {A : xa ≡ xb} {B : ya ≡ yb} where

  conjSq-refl : {Va : F' xa ≡ ya} {Vb : F' xb ≡ yb} (S : Va ∙ B ≡ ap F' A ∙ Vb)
              → conjSq F' {A = A} {B = B} refl refl S ≡ S
  conjSq-refl S = ∙-unitʳ S

  conjSq-∙ : {Va Va' Va'' : F' xa ≡ ya} {Vb Vb' Vb'' : F' xb ≡ yb}
             (c : Va ≡ Va') (d : Va' ≡ Va'') (c' : Vb ≡ Vb') (d' : Vb' ≡ Vb'') (S : Va ∙ B ≡ ap F' A ∙ Vb)
           → conjSq F' {A = A} {B = B} (c ∙ d) (c' ∙ d') S
           ≡ conjSq F' {A = A} {B = B} d d' (conjSq F' {A = A} {B = B} c c' S)
  conjSq-∙ refl refl refl refl S = sym (∙-unitʳ (S ∙ refl))

  conjSq-cancel : {Va W W' : F' xa ≡ ya} {Vb W₂ W₂' : F' xb ≡ yb}
                  (c : Va ≡ W) (e : W ≡ W') (c' : Vb ≡ W₂) (e' : W₂ ≡ W₂') (S : Va ∙ B ≡ ap F' A ∙ Vb)
                → conjSq F' {A = A} {B = B} (sym e) (sym e') (conjSq F' {A = A} {B = B} (c ∙ e) (c' ∙ e') S)
                ≡ conjSq F' {A = A} {B = B} c c' S
  conjSq-cancel refl refl refl refl S = ∙-unitʳ (S ∙ refl)

paste-conj : {X Y : Set} (F' : X → Y) {xa xb xc : X} {ya yb yc : Y}
             {Φa Φa' : F' xa ≡ ya} {Φb Φb' : F' xb ≡ yb} {Φc Φc' : F' xc ≡ yc}
             {A₁ : xa ≡ xb} {A₂ : xb ≡ xc} {B₁ : ya ≡ yb} {B₂ : yb ≡ yc}
             (ca : Φa ≡ Φa') (cb : Φb ≡ Φb') (cc : Φc ≡ Φc')
             (S₁ : Φa ∙ B₁ ≡ ap F' A₁ ∙ Φb) (S₂ : Φb ∙ B₂ ≡ ap F' A₂ ∙ Φc)
           → paste F' {Φa = Φa'} {Φb = Φb'} {Φc = Φc'} {A₁ = A₁} {A₂ = A₂} {B₁ = B₁} {B₂ = B₂}
                   (conjSq F' {A = A₁} {B = B₁} ca cb S₁) (conjSq F' {A = A₂} {B = B₂} cb cc S₂)
           ≡ conjSq F' {A = A₁ ∙ A₂} {B = B₁ ∙ B₂} ca cc
                   (paste F' {Φa = Φa} {Φb = Φb} {Φc = Φc} {A₁ = A₁} {A₂ = A₂} {B₁ = B₁} {B₂ = B₂} S₁ S₂)
paste-conj F' {Φa = Φa} {Φb = Φb} {Φc = Φc} {A₁ = A₁} {A₂ = A₂} {B₁ = B₁} {B₂ = B₂} refl refl refl S₁ S₂ =
    ap₂ (λ s t → paste F' {Φa = Φa} {Φb = Φb} {Φc = Φc} {A₁ = A₁} {A₂ = A₂} {B₁ = B₁} {B₂ = B₂} s t)
        (∙-unitʳ S₁) (∙-unitʳ S₂)
  ∙ sym (∙-unitʳ (paste F' {Φa = Φa} {Φb = Φb} {Φc = Φc} {A₁ = A₁} {A₂ = A₂} {B₁ = B₁} {B₂ = B₂} S₁ S₂))

module _ {X Y : Set} (F' : X → Y) where

  -- Whiskering is natural in the whiskering path.
  whSq₂-nat : {xa xb : X} {y₀ y₀' y y' : Y} {p : F' xa ≡ y₀} {q : y₀ ≡ y} {p' : F' xb ≡ y₀'} {q' : y₀' ≡ y}
              {A : xa ≡ xb} {w w' : y ≡ y'} (ε : w ≡ w')
              (S : (p ∙ q) ∙ refl ≡ ap F' A ∙ (p' ∙ q'))
            → conjSq F' {A = A} {B = refl} (ap (λ V → p ∙ (q ∙ V)) ε) (ap (λ V → p' ∙ (q' ∙ V)) ε)
                     (whSq₂ F' {p = p} {q = q} {p' = p'} {q' = q'} {A = A} w S)
            ≡ whSq₂ F' {p = p} {q = q} {p' = p'} {q' = q'} {A = A} w' S
  whSq₂-nat {p = p} {q} {p'} {q'} {A} {w} refl S =
    conjSq-refl F' {A = A} {B = refl} (whSq₂ F' {p = p} {q = q} {p' = p'} {q' = q'} {A = A} w S)

------------------------------------------------------------------------
-- Conjugation by fixed paths is an equivalence of path types.

conjE : {W : Set} {u u' v v' : W} (p : u' ≡ u) (q : v ≡ v') → (u ≡ v) ≃ (u' ≡ v')
conjE p q = (λ E → p ∙ E ∙ q) , qinv→isEquiv (λ E' → sym p ∙ E' ∙ sym q) (η p q) (ε p q)
  where
    η : {W : Set} {u u' v v' : W} (p : u' ≡ u) (q : v ≡ v') (E : u ≡ v) → sym p ∙ (p ∙ E ∙ q) ∙ sym q ≡ E
    η refl refl E = ∙-unitʳ (E ∙ refl) ∙ ∙-unitʳ E
    ε : {W : Set} {u u' v v' : W} (p : u' ≡ u) (q : v ≡ v') (E : u' ≡ v') → p ∙ (sym p ∙ E ∙ sym q) ∙ q ≡ E
    ε refl refl E = ∙-unitʳ (E ∙ refl) ∙ ∙-unitʳ E

------------------------------------------------------------------------
-- Evaluation.

module _ {A : Set} {B : A → Set} {C : (a : A) → B a → Set} where

  PP-ev : {f g : (a : A) (b : B a) → C a b} {P Q : f ≡ g} (Θ : P ≡ Q) (a : A) (b : B a)
        → fst PathPathE Θ a b ≡ ev₂ Θ a b
  PP-ev refl a b = refl

  H2u : {f g : (a : A) (b : B a) → C a b} (P : f ≡ g) (a : A) (b : B a) → H2 (P ∙ refl) a b ≡ H2 P a b
  H2u P a b = ap (λ R → H2 R a b) (∙-unitʳ P)

  H2-∙-unit : {f g : (a : A) (b : B a) → C a b} (P : f ≡ g) (a : A) (b : B a)
            → H2-∙ P refl a b ∙ ∙-unitʳ (H2 P a b) ≡ H2u P a b
  H2-∙-unit refl a b = refl

  module _ {X : Set} (F' : X → (a : A) (b : B a) → C a b) (a : A) (b : B a) where

    -- evSq, on an evaluated 2-path.
    evSq' : {xa xb : X} {ya yb : (a : A) (b : B a) → C a b} {Φa : F' xa ≡ ya} {Φb : F' xb ≡ yb}
            {A₁ : xa ≡ xb} {B₁ : ya ≡ yb}
          → H2 (Φa ∙ B₁) a b ≡ H2 (ap F' A₁ ∙ Φb) a b
          → H2 Φa a b ∙ H2 B₁ a b ≡ ap (Fe F' a b) A₁ ∙ H2 Φb a b
    evSq' {Φa = Φa} {Φb} {A₁} {B₁} E =
      sym (H2-∙ Φa B₁ a b) ∙ E ∙ H2-∙ (ap F' A₁) Φb a b ∙ ap (λ Z → Z ∙ H2 Φb a b) (H2-ap F' A₁ a b)

    -- Evaluating and rewriting the sides is an equivalence.
    convE : {xa xb : X} {ya yb : (a : A) (b : B a) → C a b} {Φa : F' xa ≡ ya} {Φb : F' xb ≡ yb}
            {A₁ : xa ≡ xb} {B₁ : ya ≡ yb} {Va : Fe F' a b xa ≡ ya a b} {Vb : Fe F' a b xb ≡ yb a b}
            (ca : H2 Φa a b ≡ Va) (cb : H2 Φb a b ≡ Vb)
          → (H2 (Φa ∙ B₁) a b ≡ H2 (ap F' A₁ ∙ Φb) a b) ≃ (Va ∙ H2 B₁ a b ≡ ap (Fe F' a b) A₁ ∙ Vb)
    convE {Φa = Φa} {Φb} {A₁} {B₁} ca cb =
        conjE (sym (H2-∙ Φa B₁ a b))
              (H2-∙ (ap F' A₁) Φb a b ∙ ap (λ Z → Z ∙ H2 Φb a b) (H2-ap F' A₁ a b))
      ● conjE (ap (λ V → V ∙ H2 B₁ a b) (sym ca)) (ap (λ V → ap (Fe F' a b) A₁ ∙ V) cb)

    -- The top face: whiskering a square by a 2-path between top edges.
    topLemma : {xa xb : X} {ya yb : (a : A) (b : B a) → C a b} {Φa : F' xa ≡ ya} {Φb : F' xb ≡ yb}
               {B₁ : ya ≡ yb} {Va : Fe F' a b xa ≡ ya a b} {Vb : Fe F' a b xb ≡ yb a b}
               (ca : H2 Φa a b ≡ Va) (cb : H2 Φb a b ≡ Vb)
               {A₁ A₂ : xa ≡ xb} (E : H2 (Φa ∙ B₁) a b ≡ H2 (ap F' A₁ ∙ Φb) a b) (θ : A₁ ≡ A₂)
             → conjSq (Fe F' a b) {A = A₂} {B = H2 B₁ a b} ca cb
                      (evSq' {Φa = Φa} {Φb = Φb} {A₁ = A₂} {B₁ = B₁}
                             (E ∙ ap (λ R → H2 R a b) (ap (λ P → ap F' P ∙ Φb) θ)))
             ≡ conjSq (Fe F' a b) {A = A₁} {B = H2 B₁ a b} ca cb (evSq' {Φa = Φa} {Φb = Φb} {A₁ = A₁} {B₁ = B₁} E)
               ∙ ap (λ P → ap (Fe F' a b) P ∙ Vb) θ
    topLemma {Φa = Φa} {Φb} {B₁} ca cb {A₁} E refl =
        ap (λ E' → conjSq (Fe F' a b) {A = A₁} {B = H2 B₁ a b} ca cb
                          (evSq' {Φa = Φa} {Φb = Φb} {A₁ = A₁} {B₁ = B₁} E'))
           (∙-unitʳ E)
      ∙ sym (∙-unitʳ (conjSq (Fe F' a b) {A = A₁} {B = H2 B₁ a b} ca cb
                             (evSq' {Φa = Φa} {Φb = Φb} {A₁ = A₁} {B₁ = B₁} E)))

------------------------------------------------------------------------
-- HEL: the evaluated hexagon is the pentagon.

-- The groupoid identity behind it.
private
  GH : {W : Set} {o o' : W} {v₀ w : o ≡ o'} {u e e₁ e₂ e₃ : o ≡ o'}
       (s : u ≡ v₀ ∙ refl) {t : u ≡ v₀} (st : s ∙ ∙-unitʳ v₀ ≡ t) (ca : v₀ ≡ w)
       (E : u ≡ e) {E'' : u ≡ e} (pE : E'' ≡ E) (r₁ : e ≡ e₁) (r₂ : e₁ ≡ e₂) (cb' : e₂ ≡ e₃)
     → ap (λ V → V ∙ refl) (sym ca) ∙ ((sym s ∙ E ∙ r₁ ∙ r₂) ∙ cb')
     ≡ ∙-unitʳ w ∙ ((sym (t ∙ ca) ∙ E'') ∙ (r₁ ∙ (r₂ ∙ cb')))
  GH {v₀ = refl} refl refl refl refl refl refl refl refl = refl

module _ {H : Graph} (m : Comp H) (φ : isFunctor (L m) m (famcomp (YonP H)))
         (hx : Hex' (L m) m (famcomp (YonP H)) φ (hA m φ) (refl-assoc H)) where

  HEL : (a b d x : Ob) (g : H b d) (f : H a b) (h : H x a) (z : Ob) (k : H z x)
      → conjSq (Fe (L m x d) z k) {A = hA m φ a b d g f x h} {B = refl}
               (HP-ca m φ a b d x g f h z k) (HP-cb m φ a b d x g f h z k)
               (evSq (L m x d) z k
                     {Φa = φ x a d (m a b d g f) h ∙ ap₂ (famcomp (YonP H) x a d) (φ a b d g f ∙ refl) (refl {x = L m x a h})}
                     {Φb = φ x b d g (m x a b f h) ∙ ap₂ (famcomp (YonP H) x b d) (refl {x = L m b d g}) (φ x a b f h ∙ refl)}
                     {A₁ = hA m φ a b d g f x h} {B₁ = refl}
                     (hx a b d x g f h))
      ≡ psq m (hA m φ) (fst (HexPent m φ) hx) a b d x z g f h k
  HEL a b d x g f h z k =
      GH (H2-∙ (φ x a d (m a b d g f) h ∙ ap₂ (famcomp (YonP H) x a d) (φ a b d g f ∙ refl) (refl {x = L m x a h})) refl z k)
         (H2-∙-unit (φ x a d (m a b d g f) h ∙ ap₂ (famcomp (YonP H) x a d) (φ a b d g f ∙ refl) (refl {x = L m x a h})) z k)
         (HP-ca m φ a b d x g f h z k)
         (ev₂ (hx a b d x g f h) z k)
         (PP-ev (hx a b d x g f h) z k)
         (H2-∙ (ap (L m x d) (hA m φ a b d g f x h))
               (φ x b d g (m x a b f h) ∙ ap₂ (famcomp (YonP H) x b d) (refl {x = L m b d g}) (φ x a b f h ∙ refl)) z k)
         (ap (λ Z → Z ∙ H2 (φ x b d g (m x a b f h) ∙ ap₂ (famcomp (YonP H) x b d) (refl {x = L m b d g}) (φ x a b f h ∙ refl)) z k)
             (H2-ap (L m x d) (hA m φ a b d g f x h) z k))
         (ap (λ V → ap (λ u → m z x d u k) (hA m φ a b d g f x h) ∙ V) (HP-cb m φ a b d x g f h z k))
    ∙ ap (λ P → ∙-unitʳ (hA m φ x a d (m a b d g f) h z k ∙ hA m φ a b d g f z (m z x a h k)) ∙ P)
         (sym (HexPent-ev m φ hx a b d x g f h z k))
