{-# OPTIONS --without-K #-}

------------------------------------------------------------------------
-- The K₅ computed from the Cayley translation is equivalent to Mac Lane's
-- K₅, the one with which correctness at level 3 is stated.
--
-- The two differ in how paths are composed and how squares are presented:
-- the translation uses one-sided squares and a composition that is right
-- unital (Cells.Squares).  The proof converts the squares, first in general
-- and then at the faces of K₅; the result is K₅≃K5.
--
-- First, the generic part, by path induction over free paths.
--   * Φ: a one-sided square SqL F Z Z' e, with its sides and its edge
--     converted (Z ≡ V, Z' ≡ V', e ≡ A), as a padded square
--     V ∙ refl ≡ ap F A ∙ V'; it is an equivalence (ΦE, ΦE-β).  Φ is
--     defined explicitly, not by induction, so that once the edge is
--     refl it no longer mentions F.
--   * Φ commutes with pasting (pasteʳL and pasteˡL against paste in
--     Level3.Multiplihedron) and with the top cell of K₅ (Φ-top).
--   * The base cases: Φ of the pentagonator in the form of Cells.K4K5K6,
--     against the form used by psq in Level3.MacLaneK5 (B3), by the base
--     of whSq₂ there (B1), and by the bases of ext₃ (B2) and ext₂ (B4) in
--     Cells.K5FromK4.
--   * natTL against natPaste in Level3.MacLaneK5 (F3a), and against
--     natPaste of apSq (F5a).
--   Where a path between two applied points is left after the
--   inductions, a residual lemma states the same goal for constant
--   families, where the path is free.
------------------------------------------------------------------------

module Cayley.LowLevels.Cells.K5Comparison (Ob : Set) where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences
open import Cayley.LowLevels.Level2.Base Ob using (ap₂ ; post∙)
open import Cayley.LowLevels.Level3.Multiplihedron Ob using (paste ; ∙-assoc)
import Cayley.LowLevels.Level3.MacLaneK5 Ob as O
open import Cayley.LowLevels.Cells.Squares
open import Cayley.Recursion.Structures Ob using (Graph ; Comp)
open import Cayley.LowLevels.Level1 Ob using (Assoc)
open import Cayley.LowLevels.Level2.Correctness Ob using (Pent)
import Cayley.LowLevels.Cells.K5FromK4 Ob as M5
import Cayley.LowLevels.Cells.K4K5K6 Ob as M6

------------------------------------------------------------------------
-- The conversion of squares.

module _ {X Y : Set} (F : X → Y) where

  rhsΦ : {xa xb : X} {y : Y} {Z' V' : F xb ≡ y} {e A : xa ≡ xb} → e ≡ A → Z' ≡ V' → ap F e ∙ Z' ≡ ap F A ∙ V'
  rhsΦ {e = e} refl c' = ap (λ W → ap F e ∙ W) c'

  Φ : {xa xb : X} {y : Y} {Z V : F xa ≡ y} {Z' V' : F xb ≡ y} {e A : xa ≡ xb}
    → Z ≡ V → Z' ≡ V' → e ≡ A → SqL F Z Z' e → V ∙ refl ≡ ap F A ∙ V'
  Φ {V = V} c c' ce S = ∙-unitʳ V ∙ (sym c ∙ (S ∙ rhsΦ ce c'))

  ΦE : {xa xb : X} {y : Y} {Z V : F xa ≡ y} {Z' V' : F xb ≡ y} {e A : xa ≡ xb}
     → Z ≡ V → Z' ≡ V' → e ≡ A → SqL F Z Z' e ≃ (V ∙ refl ≡ ap F A ∙ V')
  ΦE {V = V} c c' ce = pre∙ (∙-unitʳ V ∙ sym c) ● post∙ (rhsΦ ce c')

  ΦE-β : {xa xb : X} {y : Y} {Z V : F xa ≡ y} {Z' V' : F xb ≡ y} {e A : xa ≡ xb}
         (c : Z ≡ V) (c' : Z' ≡ V') (ce : e ≡ A) (S : SqL F Z Z' e)
       → fst (ΦE c c' ce) S ≡ Φ c c' ce S
  ΦE-β {Z = refl} {e = refl} refl refl refl S = sym (∙-unitʳ S)

  -- The conversions of composite edges.
  cʳ : {xa xb xc : X} {e₁ A₁ : xa ≡ xb} {e₂ A₂ : xb ≡ xc} → e₁ ≡ A₁ → e₂ ≡ A₂ → e₁ ∙ʳ e₂ ≡ A₁ ∙ A₂
  cʳ {e₁ = e₁} {e₂ = e₂} refl refl = ∙ʳ≡∙ e₁ e₂

  cˡ : {xa xb xc : X} {e₁ A₁ : xa ≡ xb} {e₂ A₂ : xb ≡ xc} → e₁ ≡ A₁ → e₂ ≡ A₂ → e₁ ∙ e₂ ≡ A₁ ∙ A₂
  cˡ {e₁ = e₁} refl ce₂ = ap (e₁ ∙_) ce₂

  -- Φ commutes with pasting.
  Φ-pasteʳ : {xa xb xc : X} {y : Y} {Z₁ V₁ : F xa ≡ y} {Z₂ V₂ : F xb ≡ y} {Z₃ V₃ : F xc ≡ y}
             {e₁ A₁ : xa ≡ xb} {e₂ A₂ : xb ≡ xc}
             (c₁ : Z₁ ≡ V₁) (c₂ : Z₂ ≡ V₂) (c₃ : Z₃ ≡ V₃) (ce₁ : e₁ ≡ A₁) (ce₂ : e₂ ≡ A₂)
             (S : SqL F Z₁ Z₂ e₁) (T : SqL F Z₂ Z₃ e₂)
           → Φ c₁ c₃ (cʳ ce₁ ce₂) (pasteʳL {e₁ = e₁} {e₂ = e₂} S T)
           ≡ paste F {Φa = V₁} {Φb = V₂} {Φc = V₃} {A₁ = A₁} {A₂ = A₂} {B₁ = refl} {B₂ = refl}
                   (Φ c₁ c₂ ce₁ S) (Φ c₂ c₃ ce₂ T)
  Φ-pasteʳ {Z₁ = refl} {e₁ = refl} {e₂ = refl} refl refl refl refl refl refl refl = refl

  Φ-pasteˡ : {xa xb xc : X} {y : Y} {Z₁ V₁ : F xa ≡ y} {Z₂ V₂ : F xb ≡ y} {Z₃ V₃ : F xc ≡ y}
             {e₁ A₁ : xa ≡ xb} {e₂ A₂ : xb ≡ xc}
             (c₁ : Z₁ ≡ V₁) (c₂ : Z₂ ≡ V₂) (c₃ : Z₃ ≡ V₃) (ce₁ : e₁ ≡ A₁) (ce₂ : e₂ ≡ A₂)
             (S : SqL F Z₁ Z₂ e₁) (T : SqL F Z₂ Z₃ e₂)
           → Φ c₁ c₃ (cˡ ce₁ ce₂) (pasteˡL {e₁ = e₁} {e₂ = e₂} S T)
           ≡ paste F {Φa = V₁} {Φb = V₂} {Φc = V₃} {A₁ = A₁} {A₂ = A₂} {B₁ = refl} {B₂ = refl}
                   (Φ c₁ c₂ ce₁ S) (Φ c₂ c₃ ce₂ T)
  Φ-pasteˡ {Z₁ = refl} {e₁ = refl} {e₂ = refl} refl refl refl refl refl refl refl = refl

  -- Φ commutes with the top cell: a square followed by ap along the
  -- R-type family of a path P' of edges.
  Φ-top : {xa xb : X} {y : Y} {Z V : F xa ≡ y} {Z' V' : F xb ≡ y} {e₁ e₂ A₁ A₂ : xa ≡ xb}
          (c : Z ≡ V) (c' : Z' ≡ V') (ce₁ : e₁ ≡ A₁) (ce₂ : e₂ ≡ A₂)
          (S : SqL F Z Z' e₁) (P' : e₁ ≡ e₂)
        → Φ c c' ce₂ (S ∙ʳ ap (λ e → ap F e ∙ Z') P')
        ≡ Φ c c' ce₁ S ∙ ap (λ P → ap F P ∙ V') (sym ce₁ ∙ P' ∙ ce₂)
  Φ-top {Z = refl} {e₁ = refl} refl refl refl refl S refl = sym (∙-unitʳ (∙-unitʳ refl ∙ (refl ∙ (S ∙ refl))))

------------------------------------------------------------------------
-- The pentagonator in the old form, and the conversions of vertical
-- paths.

module _ {X Y : Set} (F : X → Y) {xa xb : X} {y₀ y₀' y : Y} where

  unconvG : (p : F xa ≡ y₀) (q : y₀ ≡ y) (p' : F xb ≡ y₀') (q' : y₀' ≡ y) (A : xa ≡ xb)
          → p ∙ʳ q ≡ ap F A ∙ (p' ∙ʳ q') → p ∙ q ≡ ap F A ∙ (p' ∙ q')
  unconvG p q p' q' A P' = sym (∙ʳ≡∙ p q) ∙ (P' ∙ ap (λ W → ap F A ∙ W) (∙ʳ≡∙ p' q'))

module _ {Y : Set} where

  c1 : {a b c d : Y} (p : a ≡ b) (q : b ≡ c) (w : c ≡ d) → p ∙ʳ (q ∙ʳ w) ≡ p ∙ (q ∙ w)
  c1 p q w = ∙ʳ≡∙ p (q ∙ʳ w) ∙ ap (p ∙_) (∙ʳ≡∙ q w)

  c2 : {a b c d : Y} (p : a ≡ b) (q : b ≡ c) (w : c ≡ d) → (p ∙ʳ q) ∙ʳ w ≡ p ∙ (q ∙ w)
  c2 p q w = ∙ʳ≡∙ (p ∙ʳ q) w ∙ (ap (_∙ w) (∙ʳ≡∙ p q) ∙ ∙-assoc p q w)

cRg : {W Y : Set} (G : W → Y) {a : Y} {u v z : W} (p : a ≡ G u) (α' : u ≡ v) (s : v ≡ z)
    → p ∙ʳ ap G (α' ∙ʳ s) ≡ p ∙ ap G (α' ∙ s)
cRg G p α' s = ∙ʳ≡∙ p (ap G (α' ∙ʳ s)) ∙ ap (p ∙_) (ap (ap G) (∙ʳ≡∙ α' s))

------------------------------------------------------------------------
-- The base cases.

module _ {X Y : Set} (F : X → Y) where

  -- The pentagonator, at the base of Level3.MacLaneK5.psq.
  B3 : {xa xb : X} {y₀ y₀' y : Y} (p : F xa ≡ y₀) (q : y₀ ≡ y) (p' : F xb ≡ y₀') (q' : y₀' ≡ y) (A : xa ≡ xb)
       (P' : p ∙ʳ q ≡ ap F A ∙ (p' ∙ʳ q'))
     → Φ F (∙ʳ≡∙ p q) (∙ʳ≡∙ p' q') refl P' ≡ ∙-unitʳ (p ∙ q) ∙ unconvG F p q p' q' A P'
  B3 refl refl p' refl refl refl = refl

  -- … at the base of Level3.MacLaneK5.whSq₂ (the face Ŝ1).
  B1 : {xa xb : X} {y₀ y₀' y : Y} (p : F xa ≡ y₀) (q : y₀ ≡ y) (p' : F xb ≡ y₀') (q' : y₀' ≡ y) (A : xa ≡ xb)
       (P' : p ∙ʳ q ≡ ap F A ∙ (p' ∙ʳ q'))
     → Φ F (c1 p q refl) (c2 p' q' refl) refl P'
     ≡ O.whSq₂ F {p = p} {q = q} {p' = p'} {q' = q'} {A = A} refl (∙-unitʳ (p ∙ q) ∙ unconvG F p q p' q' A P')
  B1 refl refl p' refl refl refl = refl

-- Residual lemmas, for constant families.
module _ {Y : Set} {a b : Y} where

  private
    Fa Fb : ⊤ → Y
    Fa _ = a
    Fb _ = b

  B2r : (p p' : a ≡ b) (P' : p ≡ p')
      → Φ Fa {xa = tt} {xb = tt} (c2 p refl refl) (cRg Fb p' refl refl) refl P'
      ≡ O.conjSq Fa {xa = tt} {xb = tt} {Va = p ∙ refl} {Va' = p ∙ refl} {Vb = p' ∙ ap Fb refl}
                 {Vb' = p' ∙ ap Fb (refl ∙ refl)} {A = refl} {B = refl}
                 refl (ap (λ W → p' ∙ ap Fb W) (sym (∙-unitʳ refl)))
                 (∙-unitʳ (p ∙ refl) ∙ unconvG Fa p refl p' (ap Fb refl) refl P')
  B2r refl _ refl = refl

  B4r : (p p' : a ≡ b) (P' : p ≡ p')
      → Φ Fa {xa = tt} {xb = tt} (c1 p refl refl) (cRg Fb p' refl refl) refl P'
      ≡ O.conjSq Fa {xa = tt} {xb = tt} {Va = p ∙ refl} {Va' = p ∙ (refl ∙ refl)} {Vb = p' ∙ ap Fb refl}
                 {Vb' = p' ∙ ap Fb (refl ∙ refl)} {A = refl} {B = refl}
                 (sym (ap (λ W → p ∙ W) (∙-unitʳ refl))) (ap (λ W → p' ∙ ap Fb W) (sym (∙-unitʳ refl)))
                 (∙-unitʳ (p ∙ refl) ∙ unconvG Fa p refl p' (ap Fb refl) refl P')
  B4r refl _ refl = refl

  F3r : {y : Y} (n : a ≡ b) {Z V₁ V₂ : b ≡ y} (cz₁ : Z ≡ V₁) (cz₂ : Z ≡ V₂)
      → Φ Fa {xa = tt} {xb = tt} (∙ʳ≡∙ n Z ∙ ap (n ∙_) cz₁) (∙ʳ≡∙ n Z ∙ ap (n ∙_) cz₂) refl refl
      ≡ O.natPaste Fa (λ _ → tt) Fb (λ _ → n) refl (Φ Fb {xa = tt} {xb = tt} cz₁ cz₂ refl refl)
  F3r refl {Z = refl} refl refl = refl

  F5r : (n : a ≡ b)
      → Φ Fa {xa = tt} {xb = tt} (∙ʳ≡∙ n refl ∙ refl) (∙ʳ≡∙ n refl ∙ refl) refl refl
      ≡ O.natPaste Fa (λ _ → tt) Fb (λ _ → n) refl refl
  F5r refl = refl

module _ {X W Y : Set} (F : X → Y) (G : W → Y) where

  -- … at the base of Cells.K5FromK4's ext₃ (the face Ŝ2).
  B2 : {xa xb : X} {y₀ : Y} {w₀ w₁ : W} (p : F xa ≡ y₀) (q : y₀ ≡ G w₁) (p' : F xb ≡ G w₀) (α' : w₀ ≡ w₁)
       (A : xa ≡ xb) (P' : p ∙ʳ q ≡ ap F A ∙ (p' ∙ʳ ap G α'))
     → Φ F (c2 p refl q) (cRg G p' α' refl) refl P'
     ≡ O.conjSq F {Va = p ∙ q} {Va' = p ∙ q} {Vb = p' ∙ ap G α'} {Vb' = p' ∙ ap G (α' ∙ refl)} {A = A} {B = refl}
                refl (ap (λ W → p' ∙ ap G W) (sym (∙-unitʳ α'))) (∙-unitʳ (p ∙ q) ∙ unconvG F p q p' (ap G α') A P')
  B2 p refl p' refl refl P' = B2r p p' P'

  -- … at the base of Cells.K5FromK4's ext₂ (the face Ŝ4).
  B4 : {xa xb : X} {y₀ : Y} {w₀ v₀ : W} (p : F xa ≡ y₀) (q : y₀ ≡ G v₀) (p' : F xb ≡ G w₀) (α'' : w₀ ≡ v₀)
       (A : xa ≡ xb) (P' : p ∙ʳ q ≡ ap F A ∙ (p' ∙ʳ ap G α''))
     → Φ F (c1 p q refl) (cRg G p' α'' refl) refl P'
     ≡ O.conjSq F {Va = p ∙ q} {Va' = p ∙ (q ∙ refl)} {Vb = p' ∙ ap G α''} {Vb' = p' ∙ ap G (α'' ∙ refl)}
                {A = A} {B = refl}
                (sym (ap (λ W → p ∙ W) (∙-unitʳ q))) (ap (λ W → p' ∙ ap G W) (sym (∙-unitʳ α'')))
                (∙-unitʳ (p ∙ q) ∙ unconvG F p q p' (ap G α'') A P')
  B4 p refl p' refl refl P' = B4r p p' P'

------------------------------------------------------------------------
-- natTL against Level3.MacLaneK5.natPaste.

module _ {X₁ X₀ Y : Set} (Fe : X₀ → Y) (c : X₁ → X₀) (G : X₁ → Y) (N : (u : X₁) → Fe (c u) ≡ G u) where

  cN : {u : X₁} {y : Y} {Z V : G u ≡ y} → Z ≡ V → N u ∙ʳ Z ≡ N u ∙ V
  cN {u} {Z = Z} cz = ∙ʳ≡∙ (N u) Z ∙ ap (N u ∙_) cz

  F3a : {u₁ u₂ : X₁} {y : Y} {Z₁ V₁ : G u₁ ≡ y} {Z₂ V₂ : G u₂ ≡ y} {e : u₁ ≡ u₂}
        (cz₁ : Z₁ ≡ V₁) (cz₂ : Z₂ ≡ V₂) (S' : SqL G Z₁ Z₂ e)
      → Φ Fe (cN cz₁) (cN cz₂) refl (natTL {L₁ = G} {L₀ = Fe} c (λ {u} ρ → N u ∙ʳ ρ) {e = e} S')
      ≡ O.natPaste Fe c G N e (Φ G cz₁ cz₂ refl S')
  F3a {u₁} {e = refl} cz₁ cz₂ refl = F3r (N u₁) cz₁ cz₂

module _ {X₁ X₀ W Y : Set} (Fe : X₀ → Y) (c : X₁ → X₀) (F' : X₁ → W) (h : W → Y)
         (N : (u : X₁) → Fe (c u) ≡ h (F' u)) where

  cN5 : {u : X₁} {w : W} {Z V : F' u ≡ w} → Z ≡ V → N u ∙ʳ ap h Z ≡ N u ∙ ap h V
  cN5 {u} {Z = Z} cz = ∙ʳ≡∙ (N u) (ap h Z) ∙ ap (N u ∙_) (ap (ap h) cz)

  F5a : {u₁ u₂ : X₁} {w : W} {Z₁ V₁ : F' u₁ ≡ w} {Z₂ V₂ : F' u₂ ≡ w} {e : u₁ ≡ u₂}
        (cz₁ : Z₁ ≡ V₁) (cz₂ : Z₂ ≡ V₂) (S' : SqL F' Z₁ Z₂ e)
      → Φ Fe (cN5 cz₁) (cN5 cz₂) refl (natTL {L₁ = F'} {L₀ = Fe} c (λ {u} ρ → N u ∙ʳ ap h ρ) {e = e} S')
      ≡ O.natPaste Fe c (λ u → h (F' u)) N e (O.apSq F' h e (Φ F' cz₁ cz₂ refl S'))
  F5a {u₁} {Z₁ = refl} {e = refl} refl refl refl = F5r (N u₁)

------------------------------------------------------------------------
-- Part 2: at the Cayley data.  For a new-form pentagonator π' (Cells.K4K5K6)
-- and the old-form π = unconv π', each face of the new K₅ is, after Φ,
-- the corresponding face of Cells.K5FromK4's K5T, and so the new K₅ is K5T,
-- hence Level3.MacLaneK5.K5.

module Cmp {H : Graph} (m : Comp H) (α : Assoc m) where

  open M6.Cells m using (_·_ ; lt ; _⊗_)

  A : {a b c x : Ob} (g : H b c) (f : H a b) (h : H x a) → (g · f) · h ≡ g · (f · h)
  A = M6.Cells.A m α

  K₄ : Set
  K₄ = M6.Cells.K₄ m α

  -- The old form of a new-form pentagonator.
  unconv : K₄ → Pent m α
  unconv π' a b d x g f h z k =
    unconvG (λ u → m z x d u k) (α x a d (m a b d g f) h z k) (α a b d g f z (m z x a h k))
            (α x b d g (m x a b f h) z k) (ap (m z b d g) (α x a b f h z k)) (α a b d g f x h) (π' g f h k)

  module _ (π' : K₄) where

    private
      π : Pent m α
      π = unconv π'

    module Faces {a b d x z y : Ob} (g : H b d) (f : H a b) (h : H x a) (k : H z x) (l : H y z) where

      module NB = M6.Cells.K5B m α π' (lt g _) (lt f _) (lt h _) (lt k l)
      module OB = O.K5Args m α π a b d x g f h z k y l
      module TB = M5.K5T-Args m α π a b d x g f h z k y l

      -- The paths that make up the five vertical paths.
      p₁ = A ((g · f) · h) k l ; q₁ = A (g · f) h (k · l) ; w₁ = A g f (h · (k · l))
      p₂ = A (g · f) (h · k) l ; q₂ = ap ((g · f) ·_) (A h k l)
      p₃ = A g (f · (h · k)) l ; α₃ = A f (h · k) l ; r₃ = A h k l
      p₄ = A (g · (f · h)) k l ; q₄ = A g (f · h) (k · l) ; r₄ = A f h (k · l)
      p₅ = A g ((f · h) · k) l ; α₅ = A (f · h) k l

      -- Their conversions, new to old.
      cv1 = c1 p₁ q₁ w₁
      cv2 = c2 p₂ q₂ w₁
      cv3 = cRg (g ·_) p₃ α₃ (ap (f ·_) r₃)
      cv4 = c1 p₄ q₄ (ap (g ·_) r₄)
      cv5 = cRg (g ·_) p₅ α₅ r₄

      -- The face over α(gf,h,k): the J-extension of π at the lift of gf,
      -- against Level3.MacLaneK5's whiskering.
      L1 : {ν : H y d} (w : (g · f) · (h · (k · l)) ≡ ν)
         → Φ (_· l) (c1 p₁ q₁ w) (c2 p₂ q₂ w) refl (M6.Cells.ext m α π' (g · f) h k l refl refl w)
         ≡ O.whSq₂ OB.Fe {p = p₁} {q = q₁} {p' = p₂} {q' = q₂} {A = OB.A1} w (O.psq m α π x a d z y (g · f) h k l)
      L1 refl = B1 (_· l) p₁ q₁ p₂ q₂ (A (g · f) h k) (π' (g · f) h k l)

      FL1 : Φ (_· l) cv1 cv2 refl NB.Ŝ1 ≡ OB.Ŝ1
      FL1 = L1 w₁

      -- The face over α(g,f,hk): the J-extension of π at the lift of hk,
      -- against Cells.K5FromK4's ext₃.
      L2 : {ν : H y a} (r : (h · k) · l ≡ ν)
         → Φ (_· l) (c2 p₂ (ap ((g · f) ·_) r) (A g f ν)) (cRg (g ·_) p₃ α₃ (ap (f ·_) r)) refl
             (M6.Cells.ext m α π' g f (h · k) l r refl refl)
         ≡ M5.X3.ext₃ m α π a b d z y g f (h · k) l r
      L2 refl = B2 (_· l) (g ·_) p₂ (A g f ((h · k) · l)) p₃ α₃ (A g f (h · k)) (π' g f (h · k) l)

      FL2 : Φ (_· l) cv2 cv3 refl NB.Ŝ2 ≡ TB.Ŝ2T
      FL2 = L2 r₃

      -- The face over α(g,fh,k): the J-extension of π at the lift of fh,
      -- against Cells.K5FromK4's ext₂.
      L4 : {ν : H y b} (r : (f · h) · (k · l) ≡ ν)
         → Φ (_· l) (c1 p₄ q₄ (ap (g ·_) r)) (cRg (g ·_) p₅ α₅ r) refl
             (M6.Cells.ext m α π' g (f · h) k l refl r refl)
         ≡ M5.X2.ext₂ m α π x b d z y g (f · h) k l r
      L4 refl = B4 (_· l) (g ·_) p₄ q₄ p₅ α₅ (A g (f · h) k) (π' g (f · h) k l)

      FL4 : Φ (_· l) cv4 cv5 refl NB.Ŝ4 ≡ TB.Ŝ4T
      FL4 = L4 r₄

      -- The face over ap (· k) α(g,f,h): natTL against natPaste.
      FL3 : Φ (_· l) cv1 cv4 refl NB.Ŝ3 ≡ OB.Ŝ3
      FL3 = F3a (_· l) (_· k) (_· (k · l)) (λ u → A u k l) (∙ʳ≡∙ q₁ w₁) (∙ʳ≡∙ q₄ (ap (g ·_) r₄)) (π' g f h (k · l))
          ∙ ap (O.natPaste (_· l) (_· k) (_· (k · l)) (λ u → A u k l) (A g f h))
               (B3 (_· (k · l)) q₁ w₁ q₄ (ap (g ·_) r₄) (A g f h) (π' g f h (k · l)))

      -- The face over ap (g ·) α(f,h,k): natTL against natPaste of apSq.
      FL5 : Φ (_· l) cv5 cv3 refl NB.Ŝ5 ≡ OB.Ŝ5
      FL5 = F5a (_· l) (g ·_) (_· l) (g ·_) (λ u → A g u l) (∙ʳ≡∙ α₅ r₄) (∙ʳ≡∙ α₃ (ap (f ·_) r₃)) (π' f h k l)
          ∙ ap (λ S → O.natPaste (_· l) (g ·_) (λ u → g · (u · l)) (λ u → A g u l) (A f h k)
                        (O.apSq (_· l) (g ·_) (A f h k) S))
               (B3 (_· l) α₅ r₄ α₃ (ap (f ·_) r₃) (A f h k) (π' f h k l))

      -- The two hemispheres.
      cL₄ = cʳ (_· l) {e₁ = A (g · f) h k} {e₂ = A g f (h · k)} refl refl
      cR₄ = cˡ (_· l) {e₁ = ap (_· k) (A g f h)} refl (cʳ (_· l) {e₁ = A g (f · h) k} {e₂ = ap (g ·_) (A f h k)} refl refl)

      HL : Φ (_· l) cv1 cv3 cL₄ NB.CL₄
         ≡ paste OB.Fe {Φa = OB.V1} {Φb = OB.V2} {Φc = OB.V3} {A₁ = OB.A1} {A₂ = OB.A2} {B₁ = refl} {B₂ = refl}
                 OB.Ŝ1 TB.Ŝ2T
      HL = Φ-pasteʳ (_· l) cv1 cv2 cv3 refl refl NB.Ŝ1 NB.Ŝ2
         ∙ ap₂ (paste OB.Fe {Φa = OB.V1} {Φb = OB.V2} {Φc = OB.V3} {A₁ = OB.A1} {A₂ = OB.A2} {B₁ = refl} {B₂ = refl})
               FL1 FL2

      HR : Φ (_· l) cv1 cv3 cR₄ NB.CR₄
         ≡ paste OB.Fe {Φa = OB.V1} {Φb = OB.V4} {Φc = OB.V3}
                 {A₁ = ap (λ u → m z x d u k) OB.A3} {A₂ = OB.A4 ∙ ap (m z b d g) OB.A5} {B₁ = refl} {B₂ = refl}
                 OB.Ŝ3
                 (paste OB.Fe {Φa = OB.V4} {Φb = OB.V5} {Φc = OB.V3}
                        {A₁ = OB.A4} {A₂ = ap (m z b d g) OB.A5} {B₁ = refl} {B₂ = refl} TB.Ŝ4T OB.Ŝ5)
      HR = Φ-pasteˡ (_· l) cv1 cv4 cv3 refl (cʳ (_· l) {e₁ = A g (f · h) k} {e₂ = ap (g ·_) (A f h k)} refl refl) NB.Ŝ3
                    (pasteʳL {e₁ = A g (f · h) k} {e₂ = ap (g ·_) (A f h k)} NB.Ŝ4 NB.Ŝ5)
         ∙ ap₂ (paste OB.Fe {Φa = OB.V1} {Φb = OB.V4} {Φc = OB.V3}
                     {A₁ = ap (λ u → m z x d u k) OB.A3} {A₂ = OB.A4 ∙ ap (m z b d g) OB.A5} {B₁ = refl} {B₂ = refl})
               FL3
               (Φ-pasteʳ (_· l) cv4 cv5 cv3 refl refl NB.Ŝ4 NB.Ŝ5
                ∙ ap₂ (paste OB.Fe {Φa = OB.V4} {Φb = OB.V5} {Φc = OB.V3}
                             {A₁ = OB.A4} {A₂ = ap (m z b d g) OB.A5} {B₁ = refl} {B₂ = refl})
                      FL4 FL5)

      -- The two sides of the body, converted.
      eqL : fst (ΦE (_· l) cv1 cv3 cR₄) (NB.CL₄ ∙ʳ ap NB.R₂ (π' g f h k))
          ≡ paste OB.Fe {Φa = OB.V1} {Φb = OB.V2} {Φc = OB.V3} {A₁ = OB.A1} {A₂ = OB.A2} {B₁ = refl} {B₂ = refl}
                  OB.Ŝ1 TB.Ŝ2T
            ∙ ap (λ P → ap OB.Fe P ∙ OB.V3) (π a b d x g f h z k)
      eqL = ΦE-β (_· l) cv1 cv3 cR₄ (NB.CL₄ ∙ʳ ap NB.R₂ (π' g f h k))
          ∙ (Φ-top (_· l) cv1 cv3 cL₄ cR₄ NB.CL₄ (π' g f h k)
             ∙ ap (λ S → S ∙ ap (λ P → ap OB.Fe P ∙ OB.V3) (π a b d x g f h z k)) HL)

      eqR : fst (ΦE (_· l) cv1 cv3 cR₄) NB.CR₄
          ≡ paste OB.Fe {Φa = OB.V1} {Φb = OB.V4} {Φc = OB.V3}
                  {A₁ = ap (λ u → m z x d u k) OB.A3} {A₂ = OB.A4 ∙ ap (m z b d g) OB.A5} {B₁ = refl} {B₂ = refl}
                  OB.Ŝ3
                  (paste OB.Fe {Φa = OB.V4} {Φb = OB.V5} {Φc = OB.V3}
                         {A₁ = OB.A4} {A₂ = ap (m z b d g) OB.A5} {B₁ = refl} {B₂ = refl} TB.Ŝ4T OB.Ŝ5)
      eqR = ΦE-β (_· l) cv1 cv3 cR₄ NB.CR₄ ∙ HR

      -- The new body is K5T's body.
      bodyE : NB.Body ≃ TB.Body TB.Ŝ2T TB.Ŝ4T
      bodyE = apE (ΦE (_· l) cv1 cv3 cR₄) ● pre∙ (sym eqL) ● post∙ eqR

    -- The new K₅ at π' is K5T, hence Mac Lane's K₅ as written in Level3.MacLaneK5,
    -- at the old form of π'.
    K₅≃K5 : M6.Cells.K₅ m α π' ≃ O.K5 m α (unconv π')
    K₅≃K5 = reorder
          ● Π-fib (λ a → Π-fib λ b → Π-fib λ d → Π-fib λ x → Π-fib λ g → Π-fib λ f → Π-fib λ h →
                   Π-fib λ z → Π-fib λ k → Π-fib λ y → Π-fib λ l → Faces.bodyE g f h k l)
          ● M5.K5T≃K5 m α (unconv π')
      where
        reorder : M6.Cells.K₅ m α π'
                ≃ ((a b d x : Ob) (g : H b d) (f : H a b) (h : H x a) (z : Ob) (k : H z x) (y : Ob) (l : H y z)
                   → Faces.NB.Body g f h k l)
        reorder = (λ φ a b d x g f h z k y l → φ g f h k l)
                , qinv→isEquiv (λ ψ {y} {a} {b} {d} {x} {z} g f h k l → ψ a b d x g f h z k y l)
                               (λ _ → refl) (λ _ → refl)

  ----------------------------------------------------------------------
  -- K₄ is Pent, by conjugation with the comparisons of ∙ʳ and ∙.

  private
    conjE : {B : Set} {X X' Y Y' : B} (c : X ≡ X') (c' : Y ≡ Y') → (X ≡ Y) ≃ (X' ≡ Y')
    conjE c c' = (λ P → sym c ∙ (P ∙ c'))
               , qinv→isEquiv (λ Q → c ∙ (Q ∙ sym c')) (η c c') (ε c c')
      where
        η : {B : Set} {X X' Y Y' : B} (c : X ≡ X') (c' : Y ≡ Y') (P : X ≡ Y)
          → c ∙ ((sym c ∙ (P ∙ c')) ∙ sym c') ≡ P
        η refl refl refl = refl
        ε : {B : Set} {X X' Y Y' : B} (c : X ≡ X') (c' : Y ≡ Y') (Q : X' ≡ Y')
          → sym c ∙ ((c ∙ (Q ∙ sym c')) ∙ c') ≡ Q
        ε refl refl refl = refl

  unconvE : K₄ ≃ Pent m α
  unconvE = reorder
          ● Π-fib (λ a → Π-fib λ b → Π-fib λ d → Π-fib λ x → Π-fib λ g → Π-fib λ f → Π-fib λ h →
                   Π-fib λ z → Π-fib λ k →
                   conjE (∙ʳ≡∙ (α x a d (m a b d g f) h z k) (α a b d g f z (m z x a h k)))
                         (ap (λ W → ap (λ u → m z x d u k) (α a b d g f x h) ∙ W)
                             (∙ʳ≡∙ (α x b d g (m x a b f h) z k) (ap (m z b d g) (α x a b f h z k)))))
    where
      reorder : K₄ ≃ ((a b d x : Ob) (g : H b d) (f : H a b) (h : H x a) (z : Ob) (k : H z x)
                      → SqL (_· k) (M6.Cells.V m α ((lt g _ ⊗ lt f _) ⊗ lt h k))
                                   (M6.Cells.V m α (lt g _ ⊗ (lt f _ ⊗ lt h k))) (A g f h))
      reorder = (λ φ a b d x g f h z k → φ g f h k)
              , qinv→isEquiv (λ ψ {a} {b} {d} {x} {z} g f h k → ψ a b d x g f h z k) (λ _ → refl) (λ _ → refl)

  unconvE-β : (π' : K₄) → fst unconvE π' ≡ unconv π'
  unconvE-β π' = refl

  -- Level-3 structures in the new conventions and in the old agree.
  ΣK₅≃ΣK5 : Σ K₄ (M6.Cells.K₅ m α) ≃ Σ (Pent m α) (O.K5 m α)
  ΣK₅≃ΣK5 = Σ-fib K₅≃K5 ● Σ-base unconvE (O.K5 m α)
