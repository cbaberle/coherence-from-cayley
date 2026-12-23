{-# OPTIONS --without-K #-}

------------------------------------------------------------------------
-- At the canonical points of the collage, the two sides of the pentagon
-- evaluate to the two pastings of hexagons in the boundary of the
-- multiplihedron J₄.
--
-- At a canonical point of the collage (all fibre points of the form
-- (g , refl)), the 2-cells (FibPoint) of the two sides of the pentagon of
-- the level-2 normal data are the two pastings CL and CR of the relational
-- cell J₄ (Level3.Multiplihedron), built from the hexagon h whose normal
-- data it is.  The hexagons enter at the three non-canonical vertices by
-- J-transport along the composite functoriality witnesses (J1, J2, J4'), and
-- whiskered (whR) at the other two: this is FibPoint-∙ and FibPoint-wh
-- (Level3.FibrePoints), and path induction on the witnesses (Jk₁, Jk₂, Jk₄)
-- for an arbitrary family k of hexagon cells over all points.
------------------------------------------------------------------------

module Cayley.LowLevels.Level3.CanonicalPoints (Ob : Set) where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences
open import Cayley.Collage.Base
open import Cayley.Recursion.Structures Ob
open import Cayley.LowLevels.Level1 Ob using (isFunctor ; Assoc)
open import Cayley.Collage.Glue
open import Cayley.LowLevels.Level2.Base Ob using (nφ ; ap₂)
open import Cayley.LowLevels.Level2.GlueAssociators Ob using (Y₃ ; Φ₃ ; FibPoint ; module Sides)
open import Cayley.LowLevels.Level2.CoreLemma Ob using (Hex' ; N' ; c'₀ ; TopY ; Hx ; Pt)
open import Cayley.LowLevels.Level3.Multiplihedron Ob
open import Cayley.LowLevels.Level3.Pentagonators Ob
open import Cayley.LowLevels.Level3.FibrePoints Ob
open import Cayley.LowLevels.Level3.EndProjections Ob
open import Cayley.LowLevels.Level3.TopEnd Ob using (reflA)

module _ {H : Graph} {Ob' : Set} (P : Ob → Ob' → Set) (F : GMap H (Fam P)) (m : Comp H)
         (φ : isFunctor F m (famcomp P)) (α : Assoc m) where

  private
    n = famcomp P
    α' = reflA P
    n' = nφ F m n φ

  open Sides F n'

  ----------------------------------------------------------------------
  -- Hexagon cells at non-canonical vertices, by path induction.

  module _ (hh : Hex' F m n φ α α') (k₀ : (y : Y₃ F) (e : Φ₃ F y) → Hx F m n φ α α' y e)
           (a b d x z : Ob) (g : H b d) (f : H a b) (h : H x a) (k : H z x) where

    open Args F m n φ α α' hh a b d x z g f h k

    Jk₁ : {u : Fam P a d} (w : F a d gf ≡ u)
        → k₀ (x , a , d , z , u , Fh , Fk) ((gf , w) , (h , refl) , (k , refl))
        ≡ J1 w (k₀ (x , a , d , z , F a d gf , Fh , Fk) ((gf , refl) , (h , refl) , (k , refl)))
    Jk₁ refl = refl

    Jk₂ : {u : Fam P z a} (w : F z a hk ≡ u)
        → k₀ (a , b , d , z , Fg , Ff , u) ((g , refl) , (f , refl) , (hk , w))
        ≡ J2 w (k₀ (a , b , d , z , Fg , Ff , F z a hk) ((g , refl) , (f , refl) , (hk , refl)))
    Jk₂ refl = refl

    Jk₄ : {u : Fam P x b} (w : F x b fh ≡ u)
        → k₀ (x , b , d , z , Fg , u , Fk) ((g , refl) , (fh , w) , (k , refl))
        ≡ J4' w (k₀ (x , b , d , z , Fg , F x b fh , Fk) ((g , refl) , (fh , refl) , (k , refl)))
    Jk₄ refl = refl

------------------------------------------------------------------------
-- Whiskering on the left by a normal-form map (u , w) ↦ (mk u , φk u ∙ ap₂ g₂
-- refl w).

module WhL {X₀ X₁ C₀ Ck C₁ : Set} (f₀ : X₀ → C₀) (f₁ : X₁ → C₁) (mk : X₀ → X₁)
           (g₂ : Ck → C₀ → C₁) (yk : Ck) (φk : (u : X₀) → f₁ (mk u) ≡ g₂ yk (f₀ u)) where

  G : C₀ → C₁
  G c = g₂ yk c

  Mf : {c : C₀} → fib f₀ c → fib f₁ (G c)
  Mf (u , w) = mk u , φk u ∙ ap₂ g₂ refl w

  Wfst : {c : C₀} {z₁ z₂ : fib f₀ c} (d : z₁ ≡ z₂) → ap fst (ap Mf d) ≡ ap mk (ap fst d)
  Wfst refl = refl

  private
    aux : {A : Set} {a b : A} (P : a ≡ b)
        → fst (pre∙ (∙-unitʳ (P ∙ refl))) refl ≡ (∙-assoc P refl refl ∙ refl) ∙ refl
    aux refl = refl

  FibPoint-whL : {c : C₀} {z₁ z₂ : fib f₀ c} (d : z₁ ≡ z₂) {A : fst z₁ ≡ fst z₂} (t : ap fst d ≡ A)
               → fst (FibPoint f₁ refl (Mf z₁) (Mf z₂) (ap mk A)) (ap Mf d , Wfst d ∙ ap (ap mk) t)
               ≡ ap (λ W → (φk (fst z₁) ∙ W) ∙ refl) (ap₂-l g₂ (snd z₁))
                 ∙ whR f₀ f₁ mk G φk (snd z₁) refl A (snd z₂)
                       (fst (FibPoint f₀ refl z₁ z₂ A) (d , t))
                 ∙ ap (λ W → ap f₁ (ap mk A) ∙ (φk (fst z₂) ∙ W)) (sym (ap₂-l g₂ (snd z₂)))
  FibPoint-whL {z₁ = u , refl} refl refl = aux (φk u)

-- The whiskered fibre maps of TopMap (the ⊤-projection of a path map)
-- and of Wh / WhL agree; their first-component lemmas agree by J.
module WeqR {X₀ X₁ C₀ Ck C₁ : Set} (f₀ : X₀ → C₀) (f₁ : X₁ → C₁) (mk : X₀ → X₁)
            (g₂ : C₀ → Ck → C₁) (yk : Ck) (φk : (u : X₀) → f₁ (mk u) ≡ g₂ (f₀ u) yk) where

  module TM = TopMap f₀ f₁ (λ c → g₂ c yk) mk (λ c ε → φk (fst ε) ∙ ap₂ g₂ (snd ε) refl)
  module WW = Wh f₀ f₁ mk g₂ yk φk

  Weq : {c : C₀} {ε₁ ε₂ : fib f₀ c} (d : ε₁ ≡ ε₂) → TM.WfstM d ≡ WW.Wfst d
  Weq refl = refl

module WeqL {X₀ X₁ C₀ Ck C₁ : Set} (f₀ : X₀ → C₀) (f₁ : X₁ → C₁) (mk : X₀ → X₁)
            (g₂ : Ck → C₀ → C₁) (yk : Ck) (φk : (u : X₀) → f₁ (mk u) ≡ g₂ yk (f₀ u)) where

  module TM = TopMap f₀ f₁ (λ c → g₂ yk c) mk (λ c ε → φk (fst ε) ∙ ap₂ g₂ refl (snd ε))
  module WW = WhL f₀ f₁ mk g₂ yk φk

  Weq : {c : C₀} {ε₁ ε₂ : fib f₀ c} (d : ε₁ ≡ ε₂) → TM.WfstM d ≡ WW.Wfst d
  Weq refl = refl

------------------------------------------------------------------------
-- The two sides at a canonical point.

module _ {H : Graph} {Ob' : Set} (P : Ob → Ob' → Set) (F : GMap H (Fam P)) (m : Comp H)
         (φ : isFunctor F m (famcomp P)) (α : Assoc m) where

  private
    n = famcomp P
    α' = reflA P
    n' = nφ F m n φ
    cc = fst n'
    dd = snd n'

  open Sides F n'

  module _ (d' : (y : Y₃ F) (e : Φ₃ F y) → D' y (c'₀ F m n φ α α' y) e)
           (tt' : TopY F m n φ α α' (c'₀ F m n φ α α') d')
           (hh : Hex' F m n φ α α')
           (hkk : (a b d x : Ob) (g : H b d) (f : H a b) (h : H x a)
               → fst (Pt F m n φ α α' (a , b , d , x , F b d g , F a b f , F x a h) ((g , refl) , (f , refl) , (h , refl)))
                     (d' (a , b , d , x , F b d g , F a b f , F x a h) ((g , refl) , (f , refl) , (h , refl))
                     , tt' (a , b , d , x , F b d g , F a b f , F x a h) ((g , refl) , (f , refl) , (h , refl)))
                 ≡ hh a b d x g f h)
           (a b d x z : Ob) (g : H b d) (f : H a b) (h : H x a) (k : H z x) where

    ν : N' F m n φ α α'
    ν = c'₀ F m n φ α α' , d'

    k₀ : (y : Y₃ F) (e : Φ₃ F y) → Hx F m n φ α α' y e
    k₀ y e = fst (Pt F m n φ α α' y e) (d' y e , tt' y e)

    open Args F m n φ α α' hh a b d x z g f h k

    y : Y₄ F m n φ α α'
    y = (a , b , d , x , z , Fg , Ff , Fh , Fk)

    e : Φ₄ F m n φ α α' y
    e = (g , refl) , (f , refl) , (h , refl) , (k , refl)

    z₁ = dV1 F m n φ α α' y e
    z₂ = dV3 F m n φ α α' y e

    PL = snd (νL F m n φ α α' ν) y e
    PR = snd (νR F m n φ α α' ν) y e

    y₁ y₂ y₃ y₄ y₅ : Y₃ F
    y₁ = (x , a , d , z , cc (a , b , d , Fg , Ff) , Fh , Fk)
    y₂ = (a , b , d , z , Fg , Ff , cc (z , x , a , Fh , Fk))
    y₃ = (a , b , d , x , Fg , Ff , Fh)
    y₄ = (x , b , d , z , Fg , cc (x , a , b , Ff , Fh) , Fk)
    y₅ = (x , a , b , z , Ff , Fh , Fk)

    e₁ : Φ₃ F y₁
    e₁ = dd (a , b , d , Fg , Ff) ((g , refl) , (f , refl)) , (h , refl) , (k , refl)
    e₂ : Φ₃ F y₂
    e₂ = (g , refl) , (f , refl) , dd (z , x , a , Fh , Fk) ((h , refl) , (k , refl))
    e₃ : Φ₃ F y₃
    e₃ = (g , refl) , (f , refl) , (h , refl)
    e₄ : Φ₃ F y₄
    e₄ = (g , refl) , dd (x , a , b , Ff , Fh) ((f , refl) , (h , refl)) , (k , refl)
    e₅ : Φ₃ F y₅
    e₅ = (f , refl) , (h , refl) , (k , refl)

    d₁ = d' y₁ e₁
    d₂ = d' y₂ e₂
    d₃ = d' y₃ e₃
    d₄ = d' y₄ e₄
    d₅ = d' y₅ e₅

    t₁ = tt' y₁ e₁
    t₂ = tt' y₂ e₂
    t₃ = tt' y₃ e₃
    t₄ = tt' y₄ e₄
    t₅ = tt' y₅ e₅

    module W3 = Wh (F x d) (F z d) (λ u → m z x d u k) (n z x d) Fk (λ u → φ z x d u k)
    module W5 = WhL (F z b) (F z d) (m z b d g) (n z b d) Fg (λ u → φ z b d g u)

    ΩLc = Ωc (F z d) d₁ d₂ ∙ cong∙ t₁ t₂

    matchL : fst (FibPoint (F z d) refl z₁ z₂ (A1 ∙ A2)) (PL , ΩLc) ≡ CL
    matchL =
        FibPoint-∙ (F z d) d₁ d₂ t₁ t₂
      ∙ ap₂ (λ s₁ s₂ → paste (F z d) {Φa = ΦV1} {Φb = ΦV2} {Φc = ΦV3} {A₁ = A1} {A₂ = A2}
                             {B₁ = B1} {B₂ = B2} s₁ s₂)
            (Jk₁ P F m φ α hh k₀ a b d x z g f h k Φgf ∙ ap (J1 Φgf) (hkk x a d z gf h k))
            (Jk₂ P F m φ α hh k₀ a b d x z g f h k Φhk ∙ ap (J2 Φhk) (hkk a b d z g f hk))
      ∙ sym CL-β

    ΩRc = Ωc (F z d) (ap W3.Mf d₃) (ap (λ u → u) d₄ ∙ ap W5.Mf d₅)
        ∙ cong∙ (W3.Wfst d₃ ∙ ap (ap (λ u → m z x d u k)) t₃)
                (Ωc (F z d) d₄ (ap W5.Mf d₅) ∙ cong∙ t₄ (W5.Wfst d₅ ∙ ap (ap (m z b d g)) t₅))

    matchR : fst (FibPoint (F z d) refl z₁ z₂ (ap (λ u → m z x d u k) A3 ∙ (A4 ∙ ap (m z b d g) A5)))
                 (PR , ΩRc)
           ≡ CR
    matchR =
        FibPoint-∙ (F z d) (ap W3.Mf d₃) (ap (λ u → u) d₄ ∙ ap W5.Mf d₅)
                   (W3.Wfst d₃ ∙ ap (ap (λ u → m z x d u k)) t₃)
                   (Ωc (F z d) d₄ (ap W5.Mf d₅) ∙ cong∙ t₄ (W5.Wfst d₅ ∙ ap (ap (m z b d g)) t₅))
      ∙ ap₂ (λ s₁ s₂ → paste (F z d) {Φa = ΦV1} {Φb = ΦV4} {Φc = ΦV3}
                             {A₁ = ap (λ u → m z x d u k) A3} {A₂ = A4 ∙ ap (m z b d g) A5}
                             {B₁ = ap (λ u → n z x d u Fk) B3} {B₂ = B4 ∙ ap (n z b d Fg) B5} s₁ s₂)
            ( W3.FibPoint-wh d₃ t₃
            ∙ ap (λ s → ap (λ W → (φ z x d (m x a d gf h) k ∙ W) ∙ refl) (ap₂-r (n z x d) Φgf-h)
                       ∙ whR (F x d) (F z d) (λ u → m z x d u k) W3.G (λ u → φ z x d u k)
                             Φgf-h refl A3 Φg-fh s
                       ∙ ap (λ W → ap (F z d) (ap (λ u → m z x d u k) A3) ∙ (φ z x d (m x b d g fh) k ∙ W))
                            (sym (ap₂-r (n z x d) Φg-fh)))
                 (hkk a b d x g f h))
            ( FibPoint-∙ (F z d) d₄ (ap W5.Mf d₅) t₄ (W5.Wfst d₅ ∙ ap (ap (m z b d g)) t₅)
            ∙ ap₂ (λ s₁ s₂ → paste (F z d) {Φa = ΦV4} {Φb = ΦV5} {Φc = ΦV3}
                                   {A₁ = A4} {A₂ = ap (m z b d g) A5}
                                   {B₁ = B4} {B₂ = ap (n z b d Fg) B5} s₁ s₂)
                  (Jk₄ P F m φ α hh k₀ a b d x z g f h k Φfh ∙ ap (J4' Φfh) (hkk x b d z g fh k))
                  ( W5.FibPoint-whL d₅ t₅
                  ∙ ap (λ s → ap (λ W → (φ z b d g (m z x b fh k) ∙ W) ∙ refl) (ap₂-l (n z b d) Φfh-k)
                             ∙ whR (F z b) (F z d) (m z b d g) W5.G (λ u → φ z b d g u)
                                   Φfh-k refl A5 Φf-hk s
                             ∙ ap (λ W → ap (F z d) (ap (m z b d g) A5) ∙ (φ z b d g (m z a b f hk) ∙ W))
                                  (sym (ap₂-l (n z b d) Φf-hk)))
                       (hkk x a b z f h k)))
      ∙ sym CR-β

    -- The same, with the first-component lemmas of TopMap (the form in
    -- which the ⊤-end of the core lemma produces it).
    module V3 = WeqR (F x d) (F z d) (λ u → m z x d u k) (n z x d) Fk (λ u → φ z x d u k)
    module V5 = WeqL (F z b) (F z d) (m z b d g) (n z b d) Fg (λ u → φ z b d g u)

    ΩRf : ap fst (ap W3.Mf d₃) ≡ ap (λ u → m z x d u k) (ap fst d₃)
        → ap fst (ap W5.Mf d₅) ≡ ap (m z b d g) (ap fst d₅)
        → _
    ΩRf u v = Ωc (F z d) (ap W3.Mf d₃) (ap (λ u → u) d₄ ∙ ap W5.Mf d₅)
            ∙ cong∙ (u ∙ ap (ap (λ u → m z x d u k)) t₃)
                    (Ωc (F z d) d₄ (ap W5.Mf d₅) ∙ cong∙ t₄ (v ∙ ap (ap (m z b d g)) t₅))

    ΩRc' = ΩRf (V3.TM.WfstM d₃) (V5.TM.WfstM d₅)

    matchR' : fst (FibPoint (F z d) refl z₁ z₂ (ap (λ u → m z x d u k) A3 ∙ (A4 ∙ ap (m z b d g) A5)))
                  (PR , ΩRc')
            ≡ CR
    matchR' = ap (λ Ω → fst (FibPoint (F z d) refl z₁ z₂ (ap (λ u → m z x d u k) A3 ∙ (A4 ∙ ap (m z b d g) A5)))
                              (PR , Ω))
                 (ap₂ ΩRf (V3.Weq d₃) (V5.Weq d₅))
            ∙ matchR
