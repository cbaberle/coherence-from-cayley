{-# OPTIONS --without-K #-}

------------------------------------------------------------------------
-- The cells K₄, K₅, and K₆, computed as iterated Cayley translations, clause
-- by clause.
--
-- This works out the paper's definition of the cells in low dimensions,
-- without the syntax of Correctness.Translation: the types here are ordinary
-- types, over a composition law m, an associator α, a pentagonator π, and a
-- filler c₅ of K₅.  Correctness.K5 compares the tower's K₅ with the one
-- here.
--
-- A bracketing is an inner tree Tr y a b u v ν whose leaves are *lifted
-- letters*: an arrow with a strict value at its world and a lift to it.  The
-- tree is indexed by its value u, its world v and its strict value ν, so the
-- world of each leaf is the strict value of what is to its right.  A letter
-- is the leaf with lift refl (lt), and the lift V has one clause for
-- composites, with no letter/composite distinction.  So a letter is
-- literally a lifted letter with lift refl, and every J-extension below has
-- the next cell as its base case on the nose.
--
-- Level 1 (K₃, K₄, K₅).
--   * K₃ is Assoc and K₄ is Pent with ∙ʳ in the vertical paths, by refl
--     (K₃-β, K₄-β).
--   * ext, the J-extension of π, translates the associator at three
--     lifted letters; Cα applies it to three trees.
--   * K5B: the translation of K₄ at π, at any four trees: the five
--     lateral faces (Cα at the three edges with a composite argument,
--     natTL of Cα at the two edges under ap), the hemispheres CL₄, CR₄,
--     and Body.  K₅ is Body at letters.
--
-- Level 2 (K₆), at six letters g, f, h, k, l, w.
--   * CV: the translation at w of the lift V T of any tree of letters,
--     by recursion on T.
--   * L2, N2: the translations of pasteʳL, pasteˡL and natTL themselves
--     (pasteʳL², pasteˡL², natTL²), each one path induction returning its
--     input.
--   * ext5, the J-extension of c₅; Cπ applies it to four trees.
--   * cS1, cS2, cS4: the translations of the J-extensions of π at a
--     composite first, third and second argument, by induction on the lift r
--     and its translation Cr; the base case is ext5 on the nose.
--   * K6B: the translations of the five lateral faces of K₅, of its two
--     hemispheres, and Body.  K₆ is Body at letters.
--
-- The faces of K₆ and the fourteen facets of Stasheff's K₆.  This is the
-- facet correspondence of the paper; a facet is named by its block of
-- letters.  The seven K₅-facets appear literally, as instances of c₅; the
-- seven pentagonal prisms are the naturality cells that the inductions
-- produce, along a pair (associator, its translation π) or (edge, square).
--
--   clause    K₅-facet                 prisms
--   ap L₃ c₅  gfhkl  c₅(g,f,h,k,l)·w   —
--   CapR₂π    lw     c₅(g,f,h,k,lw)    gfhk  α(−,l,w) along π(g,f,h,k)
--   CŜ1       gf     c₅(gf,h,k,l,w)    —     (whiskering, as Ŝ1 in K₅)
--   CŜ4       fh     c₅(g,fh,k,l,w)    —     (as Ŝ4 in K₅)
--   CŜ2       hk     c₅(g,f,hk,l,w)    hkl   π(g,f,−,w) along α(h,k,l)
--                                      hklw  α(g,f,−) along π(h,k,l,w)
--   CŜ3       kl     c₅(g,f,h,kl,w)    gfh   π(−,k,l,w) along α(g,f,h)
--                                      klw   π(g,f,h,−) along α(k,l,w)
--   CŜ5       fhklw  g·c₅(f,h,k,l,w)   fhk   π(g,−,l,w) along α(f,h,k)
--                                      fhkl  α(g,−,w) along π(f,h,k,l)
--
-- Each block of length 2 or 5 gives a K₅ and each block of length 3 or 4 a
-- prism, each once: 7 + 7 = 14.  The K₅-column is checked by the types (each
-- c₅ instance is an argument or a base case).  The prism column is read off
-- the inductions; Cells.FacetsK6 splits each of them into explicit pastings.
------------------------------------------------------------------------

module Cayley.LowLevels.Cells.K4K5K6 (Ob : Set) where

open import Cayley.Foundations.Prelude
open import Cayley.Recursion.Structures Ob using (Graph ; Comp)
open import Cayley.LowLevels.Level1 Ob using (Assoc)
open import Cayley.LowLevels.Cells.Squares

module Cells {H : Graph} (m : Comp H) where

  infixr 8 _·_
  _·_ : {a b c : Ob} → H b c → H a b → H a c
  _·_ {a} {b} {c} g f = m a b c g f

  -- Trees of lifted letters, indexed by value u, world v : H y a and
  -- strict value ν.
  infixr 6 _⊗_
  data Tr (y : Ob) : (a b : Ob) → H a b → H y a → H y b → Set where
    lf  : {a b : Ob} (u : H a b) {v : H y a} {ν : H y b} → u · v ≡ ν → Tr y a b u v ν
    _⊗_ : {a b c : Ob} {t : H b c} {s : H a b} {v : H y a} {μ : H y b} {ν : H y c}
        → Tr y b c t μ ν → Tr y a b s v μ → Tr y a c (t · s) v ν

  -- A letter: the leaf with lift refl.
  lt : {y a b : Ob} (u : H a b) (v : H y a) → Tr y a b u v (u · v)
  lt u v = lf u refl

  module _ (α : Assoc m) where

    A : {a b c x : Ob} (g : H b c) (f : H a b) (h : H x a) → (g · f) · h ≡ g · (f · h)
    A {a} {b} {c} {x} g f h = α a b c g f x h

    -- The lifts: one clause for composites, lifts at the right ends.
    V : {y a b : Ob} {u : H a b} {v : H y a} {ν : H y b} → Tr y a b u v ν → u · v ≡ ν
    V (lf u r) = r
    V (_⊗_ {t = t} {s} {v} T S) = A t s v ∙ʳ ap (t ·_) (V S) ∙ʳ V T

    -- Flattening a tree to one lifted leaf.
    flat : {y a b : Ob} {u : H a b} {v : H y a} {ν : H y b} → Tr y a b u v ν → Tr y a b u v ν
    flat {u = u} T = lf u (V T)

    -- K₃ is Assoc: the lift of g ⊗ f at a letter w is the associator.
    K₃-β : (a b c : Ob) (g : H b c) (f : H a b) (x : Ob) (w : H x a)
         → V (lt g (f · w) ⊗ lt f w) ≡ α a b c g f x w
    K₃-β a b c g f x w = refl

    -- K₄: the translation of Id (L₃ , R₃) at the associator.
    K₄ : Set
    K₄ = {a b d x z : Ob} (g : H b d) (f : H a b) (h : H x a) (k : H z x)
       → SqL (_· k) (V ((lt g _ ⊗ lt f _) ⊗ lt h k)) (V (lt g _ ⊗ (lt f _ ⊗ lt h k))) (A g f h)

    -- … which is Mac Lane's pentagon with ∙ʳ in the vertical paths.
    Pentʳ : Set
    Pentʳ = (a b d x : Ob) (g : H b d) (f : H a b) (h : H x a) (z : Ob) (k : H z x)
          → α x a d (m a b d g f) h z k ∙ʳ α a b d g f z (m z x a h k)
          ≡ ap (λ u → m z x d u k) (α a b d g f x h)
            ∙ (α x b d g (m x a b f h) z k ∙ʳ ap (m z b d g) (α x a b f h z k))

    K₄-β : (π : K₄) → Pentʳ
    K₄-β π a b d x g f h z k = π g f h k

    module _ (π : K₄) where

      --------------------------------------------------------------
      -- The J-extension of π: the translation of the associator at
      -- three lifted letters, at a world l.

      ext : {y a b d z : Ob} (u₁ : H b d) (u₂ : H a b) (u₃ : H z a) (l : H y z)
            {ν₃ : H y a} {ν₂ : H y b} {ν₁ : H y d}
            (r₃ : u₃ · l ≡ ν₃) (r₂ : u₂ · ν₃ ≡ ν₂) (r₁ : u₁ · ν₂ ≡ ν₁)
          → SqL (_· l) (V ((lf u₁ r₁ ⊗ lf u₂ r₂) ⊗ lf u₃ r₃)) (V (lf u₁ r₁ ⊗ (lf u₂ r₂ ⊗ lf u₃ r₃)))
                (A u₁ u₂ u₃)
      ext u₁ u₂ u₃ l refl refl refl = π u₁ u₂ u₃ l

      -- The translation of the associator at three trees.
      Cα : {y a b d z : Ob} {u₁ : H b d} {u₂ : H a b} {u₃ : H z a}
           {l : H y z} {ν₃ : H y a} {ν₂ : H y b} {ν₁ : H y d}
           (T₁ : Tr y b d u₁ ν₂ ν₁) (T₂ : Tr y a b u₂ ν₃ ν₂) (T₃ : Tr y z a u₃ l ν₃)
         → SqL (_· l) (V ((T₁ ⊗ T₂) ⊗ T₃)) (V (T₁ ⊗ (T₂ ⊗ T₃))) (A u₁ u₂ u₃)
      Cα {u₁ = u₁} {u₂} {u₃} {l} T₁ T₂ T₃ = ext u₁ u₂ u₃ l (V T₃) (V T₂) (V T₁)

      -- At letters, the translation of the associator is π, on the nose.
      Cα-β : {y a b d z : Ob} (g : H b d) (f : H a b) (h : H z a) (l : H y z)
           → Cα (lt g _) (lt f _) (lt h l) ≡ π g f h l
      Cα-β g f h l = refl

      --------------------------------------------------------------
      -- The translation of K₄ at π, at four trees G, F, Hh, Kk at a
      -- world l: its five lateral faces, its two hemispheres, and the
      -- type of fillers.

      module K5B {y a b d x z : Ob} {g : H b d} {f : H a b} {h : H x a} {k : H z x}
                 {l : H y z} {νk : H y x} {νh : H y a} {νf : H y b} {νg : H y d}
                 (G : Tr y b d g νf νg) (F : Tr y a b f νh νf) (Hh : Tr y x a h νk νh) (Kk : Tr y z x k l νk) where

        -- The lateral faces: the translations at l of the five edges of
        -- the pentagon on g, f, h, k.
        Ŝ1 : SqL (_· l) (V (((G ⊗ F) ⊗ Hh) ⊗ Kk)) (V ((G ⊗ F) ⊗ (Hh ⊗ Kk))) (A (g · f) h k)
        Ŝ1 = Cα (G ⊗ F) Hh Kk                              -- α(gf,h,k)

        Ŝ2 : SqL (_· l) (V ((G ⊗ F) ⊗ (Hh ⊗ Kk))) (V (G ⊗ (F ⊗ (Hh ⊗ Kk)))) (A g f (h · k))
        Ŝ2 = Cα G F (Hh ⊗ Kk)                              -- α(g,f,hk)

        T₃ : {u : H x d} → u · νk ≡ νg → (u · k) · l ≡ νg
        T₃ {u} ρ = A u k l ∙ʳ ap (u ·_) (V Kk) ∙ʳ ρ

        Ŝ3 : SqL (_· l) (V (((G ⊗ F) ⊗ Hh) ⊗ Kk)) (V ((G ⊗ (F ⊗ Hh)) ⊗ Kk)) (ap (_· k) (A g f h))
        Ŝ3 = natTL {L₁ = _· νk} {L₀ = _· l} (_· k) T₃ {e = A g f h} (Cα G F Hh)   -- ap (· k) α(g,f,h)

        Ŝ4 : SqL (_· l) (V ((G ⊗ (F ⊗ Hh)) ⊗ Kk)) (V (G ⊗ ((F ⊗ Hh) ⊗ Kk))) (A g (f · h) k)
        Ŝ4 = Cα G (F ⊗ Hh) Kk                              -- α(g,fh,k)

        T₅ : {u : H z b} → u · l ≡ νf → (g · u) · l ≡ νg
        T₅ {u} ρ = A g u l ∙ʳ ap (g ·_) ρ ∙ʳ V G

        Ŝ5 : SqL (_· l) (V (G ⊗ ((F ⊗ Hh) ⊗ Kk))) (V (G ⊗ (F ⊗ (Hh ⊗ Kk)))) (ap (g ·_) (A f h k))
        Ŝ5 = natTL {L₁ = _· l} {L₀ = _· l} (g ·_) T₅ {e = A f h k} (Cα F Hh Kk)  -- ap (g ·) α(f,h,k)

        -- The vertical paths at the two ends of the pentagon.
        V1 = V (((G ⊗ F) ⊗ Hh) ⊗ Kk)
        V3 = V (G ⊗ (F ⊗ (Hh ⊗ Kk)))

        -- The two hemispheres of the pentagon, at the world k, and their
        -- translations at l.
        L₄ R₄ : ((g · f) · h) · k ≡ g · (f · (h · k))
        L₄ = A (g · f) h k ∙ʳ A g f (h · k)
        R₄ = ap (_· k) (A g f h) ∙ (A g (f · h) k ∙ʳ ap (g ·_) (A f h k))

        CL₄ : SqL (_· l) V1 V3 L₄
        CL₄ = pasteʳL {e₁ = A (g · f) h k} {e₂ = A g f (h · k)} Ŝ1 Ŝ2

        CR₄ : SqL (_· l) V1 V3 R₄
        CR₄ = pasteˡL {e₁ = ap (_· k) (A g f h)} {e₂ = A g (f · h) k ∙ʳ ap (g ·_) (A f h k)} Ŝ3
                      (pasteʳL {e₁ = A g (f · h) k} {e₂ = ap (g ·_) (A f h k)} Ŝ4 Ŝ5)

        -- The R-type family of squares between V1 and V3.
        R₂ : ((g · f) · h) · k ≡ g · (f · (h · k)) → (((g · f) · h) · k) · l ≡ νg
        R₂ e = ap (_· l) e ∙ V3

        -- The type of fillers: the translation of Id (L₄ , R₄) at π.
        Body : Set
        Body = SqR R₂ CL₄ CR₄ (π g f h k)

      -- K₅, filled: the translation of K₄ at π, at letters.
      K₅ : Set
      K₅ = {y a b d x z : Ob} (g : H b d) (f : H a b) (h : H x a) (k : H z x) (l : H y z)
         → K5B.Body (lt g _) (lt f _) (lt h _) (lt k l)

      ------------------------------------------------------------------
      -- Level 2, step A: the translation at a world w of the lifts V t.
      --
      -- A tree T at a world v becomes, one level up, the tree up T v̄ of
      -- the same letters at the strict value v̄ of v at w, with lifts refl;
      -- its strict value there is nfv T v̄.  Given the lift ρv : v · w ≡ v̄
      -- of the world, nfL T ρv is the lift at w of the strict value of T,
      -- and CV T ρv is the translation at w of the path V T: a square
      -- from the lift of u · v to the lift of the strict value, over V T.
      -- All by recursion on T, for trees of letters (lifts refl).

      module _ {y' y : Ob} (w : H y' y) where

        nfv : {a b : Ob} {u : H a b} {v : H y a} {ν : H y b} → Tr y a b u v ν → H y' a → H y' b
        nfv (lf u r) v̄ = u · v̄
        nfv (T ⊗ S)  v̄ = nfv T (nfv S v̄)

        up : {a b : Ob} {u : H a b} {v : H y a} {ν : H y b} (T : Tr y a b u v ν) (v̄ : H y' a)
           → Tr y' a b u v̄ (nfv T v̄)
        up (lf u r) v̄ = lt u v̄
        up (T ⊗ S)  v̄ = up T (nfv S v̄) ⊗ up S v̄

        nfL : {a b : Ob} {u : H a b} {v : H y a} {ν : H y b} (T : Tr y a b u v ν) {v̄ : H y' a}
            → v · w ≡ v̄ → ν · w ≡ nfv T v̄
        nfL (lf u {v} refl) ρv = A u v w ∙ʳ ap (u ·_) ρv
        nfL (T ⊗ S) ρv = nfL T (nfL S ρv)

        -- The translation at w of V T, for a tree T of letters.
        CV : {a b : Ob} {u : H a b} {v : H y a} {ν : H y b} (T : Tr y a b u v ν) {v̄ : H y' a} (ρv : v · w ≡ v̄)
           → SqL (_· w) (A u v w ∙ʳ ap (u ·_) ρv ∙ʳ V (up T v̄)) (nfL T ρv) (V T)
        CV (lf u refl) ρv = refl
        CV (_⊗_ {t = t} {s} {v} T S) {v̄} ρv =
          pasteʳL {e₁ = A t s v ∙ʳ ap (t ·_) (V S)} {e₂ = V T}
            (pasteʳL {e₁ = A t s v} {e₂ = ap (t ·_) (V S)}
               (Cα (up T (nfv S v̄)) (up S v̄) (lf v ρv))
               (natTL {L₁ = _· w} {L₀ = _· w} (t ·_)
                      (λ {x} ρ → A t x w ∙ʳ ap (t ·_) ρ ∙ʳ V (up T (nfv S v̄))) {e = V S} (CV S ρv)))
            (CV T (nfL S ρv))

      ----------------------------------------------------------------
      -- Level 2, step B: the translations of the level-1 operations.
      --
      -- Fix a level-1 family (_· v) with strict point ν, and its data at
      -- w: the lift ρv : v · w ≡ v̄ of the world and ρν : ν · w ≡ μ of the
      -- strict point.  A source point u is lifted one level up by
      -- ρu : u · v̄ ≡ μ, so that u · v is lifted by lam ρu; a fibre element
      -- Z : u · v ≡ ν by a square CZ; an edge e by a square Ce at v̄; and
      -- a level-1 square S over e by a square of squares CSq S Ce CZ₁ CZ₂.

      module L2 {y' y s t : Ob} (w : H y' y) (v : H y s) {v̄ : H y' s} (ρv : v · w ≡ v̄)
                {ν : H y t} {μ : H y' t} (ρν : ν · w ≡ μ) where

        lam : {u : H s t} → u · v̄ ≡ μ → (u · v) · w ≡ μ
        lam {u} ρ = A u v w ∙ʳ ap (u ·_) ρv ∙ʳ ρ

        Rν : {u : H s t} → u · v ≡ ν → (u · v) · w ≡ μ
        Rν q = ap (_· w) q ∙ ρν

        CSq : {u₁ u₂ : H s t} {Z₁ : u₁ · v ≡ ν} {Z₂ : u₂ · v ≡ ν} {e : u₁ ≡ u₂}
              {ρu₁ : u₁ · v̄ ≡ μ} {ρu₂ : u₂ · v̄ ≡ μ}
            → SqL (_· v) Z₁ Z₂ e → SqL (_· v̄) ρu₁ ρu₂ e
            → SqL (_· w) (lam ρu₁) ρν Z₁ → SqL (_· w) (lam ρu₂) ρν Z₂ → Set
        CSq {Z₂ = Z₂} {e} S Ce CZ₁ CZ₂ =
          SqR Rν CZ₁ (pasteˡL {e₁ = ap (_· v) e} {e₂ = Z₂}
                              (natTL {L₁ = _· v̄} {L₀ = _· w} (_· v) lam {e = e} Ce) CZ₂) S

        -- The translation of pasteʳL.
        pasteʳL² : {u₁ u₂ u₃ : H s t} {Z₁ : u₁ · v ≡ ν} {Z₂ : u₂ · v ≡ ν} {Z₃ : u₃ · v ≡ ν}
                   {e₁ : u₁ ≡ u₂} {e₂ : u₂ ≡ u₃}
                   {ρu₁ : u₁ · v̄ ≡ μ} {ρu₂ : u₂ · v̄ ≡ μ} {ρu₃ : u₃ · v̄ ≡ μ}
                   {S₁ : SqL (_· v) Z₁ Z₂ e₁} {S₂ : SqL (_· v) Z₂ Z₃ e₂}
                   {Ce₁ : SqL (_· v̄) ρu₁ ρu₂ e₁} {Ce₂ : SqL (_· v̄) ρu₂ ρu₃ e₂}
                   {CZ₁ : SqL (_· w) (lam ρu₁) ρν Z₁} {CZ₂ : SqL (_· w) (lam ρu₂) ρν Z₂}
                   {CZ₃ : SqL (_· w) (lam ρu₃) ρν Z₃}
                 → CSq S₁ Ce₁ CZ₁ CZ₂ → CSq S₂ Ce₂ CZ₂ CZ₃
                 → CSq (pasteʳL {e₁ = e₁} {e₂ = e₂} S₁ S₂) (pasteʳL {e₁ = e₁} {e₂ = e₂} Ce₁ Ce₂) CZ₁ CZ₃
        pasteʳL² {e₂ = refl} {S₂ = refl} {Ce₂ = refl} X refl = X

        -- The translation of pasteˡL.
        pasteˡL² : {u₁ u₂ u₃ : H s t} {Z₁ : u₁ · v ≡ ν} {Z₂ : u₂ · v ≡ ν} {Z₃ : u₃ · v ≡ ν}
                   {e₁ : u₁ ≡ u₂} {e₂ : u₂ ≡ u₃}
                   {ρu₁ : u₁ · v̄ ≡ μ} {ρu₂ : u₂ · v̄ ≡ μ} {ρu₃ : u₃ · v̄ ≡ μ}
                   {S₁ : SqL (_· v) Z₁ Z₂ e₁} {S₂ : SqL (_· v) Z₂ Z₃ e₂}
                   {Ce₁ : SqL (_· v̄) ρu₁ ρu₂ e₁} {Ce₂ : SqL (_· v̄) ρu₂ ρu₃ e₂}
                   {CZ₁ : SqL (_· w) (lam ρu₁) ρν Z₁} {CZ₂ : SqL (_· w) (lam ρu₂) ρν Z₂}
                   {CZ₃ : SqL (_· w) (lam ρu₃) ρν Z₃}
                 → CSq S₁ Ce₁ CZ₁ CZ₂ → CSq S₂ Ce₂ CZ₂ CZ₃
                 → CSq (pasteˡL {e₁ = e₁} {e₂ = e₂} S₁ S₂) (pasteˡL {e₁ = e₁} {e₂ = e₂} Ce₁ Ce₂) CZ₁ CZ₃
        pasteˡL² {e₁ = refl} {S₁ = refl} {Ce₁ = refl} refl X = X

      -- The translation of natTL, between two level-1 families, given the
      -- translation Cc of c on lifts and CT of T on translated fibres.
      module N2 {y' y s₁ t₁ s₀ t₀ : Ob} (w : H y' y)
                (v₁ : H y s₁) {v̄₁ : H y' s₁} (ρv₁ : v₁ · w ≡ v̄₁) {ν₁ : H y t₁} {μ₁ : H y' t₁} (ρν₁ : ν₁ · w ≡ μ₁)
                (v₀ : H y s₀) {v̄₀ : H y' s₀} (ρv₀ : v₀ · w ≡ v̄₀) {ν₀ : H y t₀} {μ₀ : H y' t₀} (ρν₀ : ν₀ · w ≡ μ₀)
                (c : H s₁ t₁ → H s₀ t₀)
                (T : {u : H s₁ t₁} → u · v₁ ≡ ν₁ → c u · v₀ ≡ ν₀)
                (Cc : {u : H s₁ t₁} → u · v̄₁ ≡ μ₁ → c u · v̄₀ ≡ μ₀)
                (CT : {u : H s₁ t₁} {ρu : u · v̄₁ ≡ μ₁} {Z : u · v₁ ≡ ν₁}
                    → SqL (_· w) (L2.lam w v₁ ρv₁ ρν₁ ρu) ρν₁ Z
                    → SqL (_· w) (L2.lam w v₀ ρv₀ ρν₀ (Cc ρu)) ρν₀ (T Z)) where

        module S₁ = L2 w v₁ ρv₁ ρν₁
        module S₀ = L2 w v₀ ρv₀ ρν₀

        natTL² : {u₁ u₂ : H s₁ t₁} {Z₁ : u₁ · v₁ ≡ ν₁} {Z₂ : u₂ · v₁ ≡ ν₁} {e : u₁ ≡ u₂}
                 {ρu₁ : u₁ · v̄₁ ≡ μ₁} {ρu₂ : u₂ · v̄₁ ≡ μ₁}
                 {S : SqL (_· v₁) Z₁ Z₂ e} {Ce : SqL (_· v̄₁) ρu₁ ρu₂ e}
                 {CZ₁ : SqL (_· w) (S₁.lam ρu₁) ρν₁ Z₁} {CZ₂ : SqL (_· w) (S₁.lam ρu₂) ρν₁ Z₂}
               → S₁.CSq S Ce CZ₁ CZ₂
               → S₀.CSq (natTL {L₁ = _· v₁} {L₀ = _· v₀} c T {e = e} S)
                        (natTL {L₁ = _· v̄₁} {L₀ = _· v̄₀} c Cc {e = e} Ce) (CT CZ₁) (CT CZ₂)
        natTL² {e = refl} {S = refl} {Ce = refl} refl = refl

      module _ (c₅ : K₅) where

        --------------------------------------------------------------
        -- Level 2, step C: the J-extension of c₅, the translation of π
        -- at four lifted letters, and at four trees.

        ext5 : {y a b d x z : Ob} (u₁ : H b d) (u₂ : H a b) (u₃ : H x a) (u₄ : H z x) (l : H y z)
               {ν₄ : H y x} {ν₃ : H y a} {ν₂ : H y b} {ν₁ : H y d}
               (r₄ : u₄ · l ≡ ν₄) (r₃ : u₃ · ν₄ ≡ ν₃) (r₂ : u₂ · ν₃ ≡ ν₂) (r₁ : u₁ · ν₂ ≡ ν₁)
             → K5B.Body (lf u₁ r₁) (lf u₂ r₂) (lf u₃ r₃) (lf u₄ r₄)
        ext5 u₁ u₂ u₃ u₄ l refl refl refl refl = c₅ u₁ u₂ u₃ u₄ l

        Cπ : {y a b d x z : Ob} {g : H b d} {f : H a b} {h : H x a} {k : H z x}
             {l : H y z} {νk : H y x} {νh : H y a} {νf : H y b} {νg : H y d}
             (G : Tr y b d g νf νg) (F : Tr y a b f νh νf) (Hh : Tr y x a h νk νh) (Kk : Tr y z x k l νk)
           → K5B.Body G F Hh Kk
        Cπ {g = g} {f} {h} {k} {l} G F Hh Kk = ext5 g f h k l (V Kk) (V Hh) (V F) (V G)

        --------------------------------------------------------------
        -- Level 2, step D: the translations at w of the J-extensions of
        -- π at one composite argument (the faces Ŝ1, Ŝ4, Ŝ2 of K₅).
        -- Each is by induction on the lift r of the composite argument
        -- and on its translation Cr; the base case is ext5, with the lift
        -- ρ of the composite argument one level up left free.

        module _ {y' y z x a d : Ob} (w : H y' y) (l : H y z) (k : H z x) (h : H x a) where

          -- Composite first argument u₁ (Ŝ1: u₁ = g · f).
          cS1 : {u₁ : H a d} {ν₁ : H y d} (r₁ : u₁ · (h · (k · l)) ≡ ν₁)
                {m : H y' d} (ρ₁ : u₁ · (h · (k · (l · w))) ≡ m) (ρν₁ : ν₁ · w ≡ m)
                (Cr₁ : SqL (_· w) (V (lf u₁ ρ₁ ⊗ (lt h _ ⊗ (lt k _ ⊗ lt l w)))) ρν₁ r₁)
              → L2.CSq w l refl ρν₁ (ext u₁ h k l refl refl r₁)
                  (Cα (lf u₁ ρ₁) (lt h _) (lt k (l · w)))
                  (pasteʳL {e₁ = A (u₁ · h) k l} {e₂ = A u₁ h (k · l) ∙ʳ r₁}
                     (Cα (lf u₁ ρ₁ ⊗ lt h _) (lt k _) (lt l w))
                     (pasteʳL {e₁ = A u₁ h (k · l)} {e₂ = r₁} (Cα (lf u₁ ρ₁) (lt h _) (lt k _ ⊗ lt l w)) Cr₁))
                  (pasteʳL {e₁ = A u₁ (h · k) l ∙ʳ ap (u₁ ·_) (A h k l)} {e₂ = r₁}
                     (pasteʳL {e₁ = A u₁ (h · k) l} {e₂ = ap (u₁ ·_) (A h k l)}
                        (Cα (lf u₁ ρ₁) (lt h _ ⊗ lt k _) (lt l w))
                        (natTL {L₁ = _· w} {L₀ = _· w} (u₁ ·_) (λ {q} ρ → A u₁ q w ∙ʳ ap (u₁ ·_) ρ ∙ʳ ρ₁)
                               {e = A h k l} (Cα (lt h _) (lt k _) (lt l w))))
                     Cr₁)
          cS1 {u₁} refl ρ₁ _ refl = ext5 u₁ h k l w refl refl refl ρ₁

        module _ {y' y z a b d : Ob} (w : H y' y) (l : H y z) (g : H b d) (f : H a b) where

          -- Composite third argument u₃ (Ŝ2: u₃ = h · k).
          cS2 : {u₃ : H z a} {ν₃ : H y a} (r₃ : u₃ · l ≡ ν₃)
                {m₃ : H y' a} (ρ₃ : u₃ · (l · w) ≡ m₃) (ρν₃ : ν₃ · w ≡ m₃)
                (Cr₃ : SqL (_· w) (V (lf u₃ ρ₃ ⊗ lt l w)) ρν₃ r₃)
              → L2.CSq w l refl (V (lt g _ ⊗ (lt f _ ⊗ lf _ ρν₃))) (ext g f u₃ l r₃ refl refl)
                  (Cα (lt g _) (lt f _) (lf u₃ ρ₃))
                  (pasteʳL {e₁ = A (g · f) u₃ l ∙ʳ ap ((g · f) ·_) r₃} {e₂ = A g f _}
                     (pasteʳL {e₁ = A (g · f) u₃ l} {e₂ = ap ((g · f) ·_) r₃}
                        (Cα (lt g _ ⊗ lt f _) (lf u₃ ρ₃) (lt l w))
                        (natTL {L₁ = _· w} {L₀ = _· w} ((g · f) ·_)
                               (λ {q} ρ → A (g · f) q w ∙ʳ ap ((g · f) ·_) ρ ∙ʳ V (lt g _ ⊗ lt f _))
                               {e = r₃} Cr₃))
                     (Cα (lt g _) (lt f _) (lf _ ρν₃)))
                  (pasteʳL {e₁ = A g (f · u₃) l} {e₂ = ap (g ·_) (A f u₃ l ∙ʳ ap (f ·_) r₃)}
                     (Cα (lt g _) (lt f _ ⊗ lf u₃ ρ₃) (lt l w))
                     (natTL {L₁ = _· w} {L₀ = _· w} (g ·_) (λ {q} ρ → A g q w ∙ʳ ap (g ·_) ρ)
                            {e = A f u₃ l ∙ʳ ap (f ·_) r₃}
                            (pasteʳL {e₁ = A f u₃ l} {e₂ = ap (f ·_) r₃}
                               (Cα (lt f _) (lf u₃ ρ₃) (lt l w))
                               (natTL {L₁ = _· w} {L₀ = _· w} (f ·_) (λ {q} ρ → A f q w ∙ʳ ap (f ·_) ρ)
                                      {e = r₃} Cr₃))))
          cS2 {u₃} refl ρ₃ _ refl = ext5 g f u₃ l w refl ρ₃ refl refl

        module _ {y' y z x b d : Ob} (w : H y' y) (l : H y z) (k : H z x) (g : H b d) where

          -- Composite second argument u₂ (Ŝ4: u₂ = f · h).
          cS4 : {u₂ : H x b} {ν₂ : H y b} (r₂ : u₂ · (k · l) ≡ ν₂)
                {m₂ : H y' b} (ρ₂ : u₂ · (k · (l · w)) ≡ m₂) (ρν₂ : ν₂ · w ≡ m₂)
                (Cr₂ : SqL (_· w) (V (lf u₂ ρ₂ ⊗ (lt k _ ⊗ lt l w))) ρν₂ r₂)
              → L2.CSq w l refl (V (lt g _ ⊗ lf _ ρν₂)) (ext g u₂ k l refl r₂ refl)
                  (Cα (lt g _) (lf u₂ ρ₂) (lt k (l · w)))
                  (pasteʳL {e₁ = A (g · u₂) k l} {e₂ = A g u₂ (k · l) ∙ʳ ap (g ·_) r₂}
                     (Cα (lt g _ ⊗ lf u₂ ρ₂) (lt k _) (lt l w))
                     (pasteʳL {e₁ = A g u₂ (k · l)} {e₂ = ap (g ·_) r₂}
                        (Cα (lt g _) (lf u₂ ρ₂) (lt k _ ⊗ lt l w))
                        (natTL {L₁ = _· w} {L₀ = _· w} (g ·_) (λ {q} ρ → A g q w ∙ʳ ap (g ·_) ρ)
                               {e = r₂} Cr₂)))
                  (pasteʳL {e₁ = A g (u₂ · k) l} {e₂ = ap (g ·_) (A u₂ k l ∙ʳ r₂)}
                     (Cα (lt g _) (lf u₂ ρ₂ ⊗ lt k _) (lt l w))
                     (natTL {L₁ = _· w} {L₀ = _· w} (g ·_) (λ {q} ρ → A g q w ∙ʳ ap (g ·_) ρ)
                            {e = A u₂ k l ∙ʳ r₂}
                            (pasteʳL {e₁ = A u₂ k l} {e₂ = r₂} (Cα (lf u₂ ρ₂) (lt k _) (lt l w)) Cr₂)))
          cS4 {u₂} refl ρ₂ _ refl = ext5 g u₂ k l w refl refl ρ₂ refl

        --------------------------------------------------------------
        -- Level 2, step E: K₆, the translation of K₅ at c₅, at six
        -- letters g, f, h, k, l, w.

        module K6B {y' y a b d x z : Ob} (g : H b d) (f : H a b) (h : H x a) (k : H z x) (l : H y z) (w : H y' y) where

          -- K₅ at the world l, and at the world l · w.
          module B  = K5B (lt g _) (lt f _) (lt h _) (lt k l)
          module B' = K5B (lt g _) (lt f _) (lt h _) (lt k (l · w))

          T₀ = lt g _ ⊗ (lt f _ ⊗ (lt h _ ⊗ lt k l))
          T₁ = ((lt g _ ⊗ lt f _) ⊗ lt h _) ⊗ lt k l

          -- The lift at w of the strict point g(f(h(kl))).
          ρνg = nfL w T₀ refl

          open L2 w l refl ρνg

          -- The translations at w of the two ends V1, V3.
          CV1 = CV w T₁ refl
          CV3 = CV w T₀ refl

          -- The translations of the five lateral faces of K₅.
          ρw : (h · (k · l)) · w ≡ h · (k · (l · w))
          ρw = nfL w (lt h _ ⊗ lt k l) refl

          CŜ1 = cS1 w l k h {u₁ = g · f} (V (lt g _ ⊗ lt f (h · (k · l)))) (V (lt g _ ⊗ lt f (h · (k · (l · w))))) (nfL w (lt g _ ⊗ lt f _) ρw)
                    (CV w (lt g _ ⊗ lt f _) ρw)
          CŜ2 = cS2 w l g f {u₃ = h · k} (V (lt h _ ⊗ lt k l)) (V (lt h _ ⊗ lt k (l · w))) (nfL w (lt h _ ⊗ lt k l) refl)
                    (CV w (lt h _ ⊗ lt k l) refl)
          CŜ4 = cS4 w l k g {u₂ = f · h} (V (lt f _ ⊗ lt h (k · l))) (V (lt f _ ⊗ lt h (k · (l · w)))) (nfL w (lt f _ ⊗ lt h _) (nfL w (lt k l) refl))
                    (CV w (lt f _ ⊗ lt h _) (nfL w (lt k l) refl))

          module N3 = N2 w (k · l) (nfL w (lt k l) refl) ρνg l refl ρνg (_· k) B.T₃
                        (λ {u} ρ → A u k (l · w) ∙ʳ ρ)
                        (λ {u} {ρu} {Z} CZ → pasteʳL {e₁ = A u k l} {e₂ = Z} (Cα (lf u ρu) (lt k _) (lt l w)) CZ)
          CŜ3 = N3.natTL² {e = A g f h} {S = Cα (lt g _) (lt f _) (lt h (k · l))}
                        {Ce = Cα (lt g _) (lt f _) (lt h (k · (l · w)))}
                        {CZ₁ = CV w ((lt g _ ⊗ lt f _) ⊗ lt h (k · l)) (nfL w (lt k l) refl)}
                        {CZ₂ = CV w (lt g _ ⊗ (lt f _ ⊗ lt h (k · l))) (nfL w (lt k l) refl)}
                        (Cπ (lt g _) (lt f _) (lt h _) (lt k _ ⊗ lt l w))

          module N5 = N2 w l refl (nfL w (lt f _ ⊗ (lt h _ ⊗ lt k l)) refl) l refl ρνg (g ·_) B.T₅
                        (λ {u} ρ → A g u (l · w) ∙ʳ ap (g ·_) ρ)
                        (λ {u} {ρu} {Z} CZ → pasteʳL {e₁ = A g u l} {e₂ = ap (g ·_) Z} (Cα (lt g _) (lf u ρu) (lt l w))
                                               (natTL {L₁ = _· w} {L₀ = _· w} (g ·_) (λ {q} ρ → A g q w ∙ʳ ap (g ·_) ρ)
                                                      {e = Z} CZ))
          CŜ5 = N5.natTL² {e = A f h k} {S = Cα (lt f _) (lt h _) (lt k l)}
                        {Ce = Cα (lt f _) (lt h _) (lt k (l · w))}
                        {CZ₁ = CV w ((lt f _ ⊗ lt h _) ⊗ lt k l) refl}
                        {CZ₂ = CV w (lt f _ ⊗ (lt h _ ⊗ lt k l)) refl}
                        (c₅ f h k l w)

          -- The translations at w of the two hemispheres of K₅.
          CV2 = CV w ((lt g _ ⊗ lt f _) ⊗ (lt h _ ⊗ lt k l)) refl
          CV4 = CV w ((lt g _ ⊗ (lt f _ ⊗ lt h _)) ⊗ lt k l) refl
          CV5 = CV w (lt g _ ⊗ ((lt f _ ⊗ lt h _) ⊗ lt k l)) refl

          CCL₄ : CSq B.CL₄ B'.CL₄ CV1 CV3
          CCL₄ = pasteʳL² {S₁ = B.Ŝ1} {S₂ = B.Ŝ2} {Ce₁ = B'.Ŝ1} {Ce₂ = B'.Ŝ2} {CZ₁ = CV1} {CZ₂ = CV2} {CZ₃ = CV3}
                          CŜ1 CŜ2

          CCR₄ : CSq B.CR₄ B'.CR₄ CV1 CV3
          CCR₄ = pasteˡL² {S₁ = B.Ŝ3} {S₂ = pasteʳL {e₁ = A g (f · h) k} {e₂ = ap (g ·_) (A f h k)} B.Ŝ4 B.Ŝ5}
                          {Ce₁ = B'.Ŝ3} {Ce₂ = pasteʳL {e₁ = A g (f · h) k} {e₂ = ap (g ·_) (A f h k)} B'.Ŝ4 B'.Ŝ5}
                          {CZ₁ = CV1} {CZ₂ = CV4} {CZ₃ = CV3}
                          CŜ3
                          (pasteʳL² {S₁ = B.Ŝ4} {S₂ = B.Ŝ5} {Ce₁ = B'.Ŝ4} {Ce₂ = B'.Ŝ5}
                                    {CZ₁ = CV4} {CZ₂ = CV5} {CZ₃ = CV3} CŜ4 CŜ5)

          -- The translation of R₂ on fibres, and of ap R₂ π: the naturality
          -- of the translation of the composition with l, along π, filled
          -- by c₅ at the world l · w.
          T₂ : {p : ((g · f) · h) · k ≡ g · (f · (h · k))}
             → B'.V1 ≡ B'.R₂ p → lam B'.V1 ≡ Rν (B.R₂ p)
          T₂ {p} X = pasteˡL {e₁ = ap (_· l) p} {e₂ = B.V3}
                             (natTL {L₁ = _· (l · w)} {L₀ = _· w} (_· l) lam {e = p} X) CV3

          CapR₂π : SqR Rν (T₂ B'.CL₄) (T₂ B'.CR₄) (ap B.R₂ (π g f h k))
          CapR₂π = natTR {R₁ = B'.R₂} {R₀ = Rν} B.R₂ T₂ {e = π g f h k} (c₅ g f h k (l · w))

          -- The two hemispheres of K₅ and their translations.
          L₅ R₅ : B.V1 ≡ B.R₂ B.R₄
          L₅ = B.CL₄ ∙ʳ ap B.R₂ (π g f h k)
          R₅ = B.CR₄

          CL₅ : SqR Rν CV1 (T₂ B'.CR₄) L₅
          CL₅ = pasteʳR {R = Rν} {e₁ = B.CL₄} {e₂ = ap B.R₂ (π g f h k)} CCL₄ CapR₂π

          CR₅ : SqR Rν CV1 (T₂ B'.CR₄) R₅
          CR₅ = CCR₄

          -- The L-type family of cubes between CV1 and T₂ B'.CR₄.
          L₃ : B.V1 ≡ B.R₂ B.R₄ → lam B'.V1 ≡ Rν (B.R₂ B.R₄)
          L₃ Q = CV1 ∙ʳ ap Rν Q

          -- The type of fillers: the translation of Id (L₅ , R₅) at c₅.
          Body : Set
          Body = SqL L₃ CL₅ CR₅ (c₅ g f h k l)

        -- K₆, filled: the translation of K₅ at c₅, at letters.
        K₆ : Set
        K₆ = {y' y a b d x z : Ob} (g : H b d) (f : H a b) (h : H x a) (k : H z x) (l : H y z) (w : H y' y)
           → K6B.Body g f h k l w
