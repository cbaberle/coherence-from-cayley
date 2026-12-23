{-# OPTIONS --without-K #-}

------------------------------------------------------------------------
-- The faces of K₅ and K₆ that combine several facets split into pastings of
-- single facets, so that the fourteen facets of K₆ each appear once.
--
-- Cells.K4K5K6 builds each face of K₅ and K₆ by one path induction, and some
-- of these inductions bundle several facets.  Here each such face is shown
-- equal to a pasting of single-facet cells, each defined on its own, with a
-- type that exhibits its boundary, glued by structural operations.  Every
-- proof is a path induction whose base case is refl (or ∙-invˡ).
--
-- Generic splits.
--   * natTL-split, natTR-split (any families, hence at every dimension):
--     the translation of ap along c is the image of the square under the
--     fibre map T, then (or after) the naturality cell of T along the
--     edge (natL, natR).
--   * NS (natTL² of Cells.K4K5K6, the same one level up): split, the image
--     cube img, then the naturality cube nat² along the edge, pasted by
--     pasteˡL²; img-split, the image cube is natR of the translated fibre
--     map CT along the fibre square (natCT), then the image of the cube
--     under CT, then a compatibility cell (compat).
--   * JX: a J-extension of c₅ along the lift of a composite last letter
--     is c₅ J-extended with the moving pentagon face frozen (extT), then
--     the prism apd π(g,f,h,−) along the lift (prism).
--   * CS2: Cells.K4K5K6's cS2, the same with two faces frozen in two levels:
--     c₅ J-extended with the translated α(g,f,ν₃) face frozen (cS2T),
--     then that face's variation, which is Φ' applied along prism₁ (apd
--     of π(g,f,−,w) along r₃) and prism₂ (the square apd α(g,f,−) moved
--     along (r₃, Cr₃)), up to the structural φeq, φeqF.
--
-- K₅.  Ŝ3-split, Ŝ5-split: a pentagon (the image of π) and a naturality
-- square (natL along α(g,f,h), resp. α(f,h,k)).
--
-- K₆.  K6F.K6≃ : K6B.Body ≃ K6X, where K6X is K₆'s body (BodyX; Body-β by
-- refl) at the split faces.  Its fourteen facets, one per block (the tables
-- of Cells.Facets, CŜ1-tbl … CapR₂π-tbl, K₆-tbl):
--
--   block  facet                     cell in K6X
--   gfhkl  c₅(g,f,h,k,l)·w (top)     c₅ g f h k l, K6X's top edge
--   lw     c₅(g,f,h,k,lw)            ap T₂ (c₅ g f h k (l·w))    CapR₂πX
--   gfhk   α(−,l,w) along π(g,f,h,k) natR B.R₂ T₂ (π g f h k) _  CapR₂πX
--   gf     c₅(gf,h,k,l,w)            CŜ1 (Cells.K4K5K6's cS1)
--   fh     c₅(g,fh,k,l,w)            CŜ4 (Cells.K4K5K6's cS4)
--   hk     c₅(g,f,hk,l,w)            CS2i.cS2T                   CŜ2X
--   hkl    π(g,f,−,w) along α(h,k,l) CS2i.prism₁                 CŜ2X
--   hklw   α(g,f,−) along π(h,k,l,w) CS2i.prism₂                 CŜ2X
--   kl     c₅(g,f,h,kl,w)            JX.extT                     CŜ3X (X3X)
--   klw    π(g,f,h,−) along α(k,l,w) JX.prism                    CŜ3X (X3X)
--   gfh    π(−,k,l,w) along α(g,f,h) NS3.nat²                    CŜ3X
--   fhklw  g·c₅(f,h,k,l,w)           ap CT₅ (c₅ f h k l w)       CŜ5X (imgR)
--   fhkl   α(g,−,w) along π(f,h,k,l) NS5.natCT                   CŜ5X (imgR)
--   fhk    π(g,−,l,w) along α(f,h,k) NS5.nat²                    CŜ5X
--
-- Everything else in K6X is glue: the pastings of Cells.Squares and
-- Cells.K4K5K6 (pasteʳL, pasteˡL, pasteʳR, pasteʳL², pasteˡL²), transports
-- along the structural equalities fL, fC, φeq, φeqF, the cells compat and
-- back, natCT for CŜ3 (CT₃, the fibre map CT at Ŝ3, only pastes a fixed
-- square; CT₅ is the one at Ŝ5), and the J-extensions' sweeps of lower cells
-- along lifts.  That this glue is degenerate, that is, that there is no
-- further 3-cell of the structure in it, is read off the definitions, not
-- proved.
------------------------------------------------------------------------

module Cayley.LowLevels.Cells.FacetsK6 (Ob : Set) where

open import Cayley.Foundations.Prelude
open import Cayley.Recursion.Structures Ob using (Graph ; Comp)
open import Cayley.LowLevels.Level1 Ob using (Assoc)
open import Cayley.LowLevels.Cells.Squares
open import Cayley.LowLevels.Cells.K4K5K6 Ob

------------------------------------------------------------------------
-- Generic splits.

ap₂' : {X Y Z : Set} (F : X → Y → Z) {x x' : X} {y₀ y₁ : Y} → x ≡ x' → y₀ ≡ y₁ → F x y₀ ≡ F x' y₁
ap₂' F refl refl = refl

ap₄ : {A₁ A₂ A₃ A₄ : Set} {C : Set₁} (F : A₁ → A₂ → A₃ → A₄ → C)
      {a₁ b₁ : A₁} {a₂ b₂ : A₂} {a₃ b₃ : A₃} {a₄ b₄ : A₄}
    → a₁ ≡ b₁ → a₂ ≡ b₂ → a₃ ≡ b₃ → a₄ ≡ b₄ → F a₁ a₂ a₃ a₄ ≡ F b₁ b₂ b₃ b₄
ap₄ F refl refl refl refl = refl

module _ {X Y X₀ Y₀ : Set} {L₁ : X → Y} {b₁ : Y} {L₀ : X₀ → Y₀} {b₀ : Y₀}
         (c : X → X₀) (T : {a : X} → L₁ a ≡ b₁ → L₀ (c a) ≡ b₀) where

  -- The naturality cell of T along e.
  natL : {a₁ a₂ : X} (e : a₁ ≡ a₂) (Z : L₁ a₂ ≡ b₁) → SqL L₀ (T (ap L₁ e ∙ Z)) (T Z) (ap c e)
  natL refl Z = refl

  natTL-split : {a₁ a₂ : X} {Z₁ : L₁ a₁ ≡ b₁} {Z₂ : L₁ a₂ ≡ b₁} {e : a₁ ≡ a₂} (S : SqL L₁ Z₁ Z₂ e)
              → natTL {L₁ = L₁} {L₀ = L₀} c T {e = e} S ≡ ap (λ Z → T Z) S ∙ natL e Z₂
  natTL-split {e = refl} refl = refl

module _ {X Y X₀ Y₀ : Set} {R₁ : X → Y} {b₁ : Y} {R₀ : X₀ → Y₀} {b₀ : Y₀}
         (c : X → X₀) (T : {a : X} → b₁ ≡ R₁ a → b₀ ≡ R₀ (c a)) where

  -- The naturality cell of T along e.
  natR : {a₁ a₂ : X} (e : a₁ ≡ a₂) (Z : b₁ ≡ R₁ a₁) → SqR R₀ (T Z) (T (Z ∙ʳ ap R₁ e)) (ap c e)
  natR refl Z = refl

  natTR-split : {a₁ a₂ : X} {Z₁ : b₁ ≡ R₁ a₁} {Z₂ : b₁ ≡ R₁ a₂} {e : a₁ ≡ a₂} (S : SqR R₁ Z₁ Z₂ e)
              → natTR {R₁ = R₁} {R₀ = R₀} c T {e = e} S ≡ natR e Z₁ ∙ ap (λ Z → T Z) S
  natTR-split {e = refl} refl = refl

------------------------------------------------------------------------
-- The instances.

module _ {H : Graph} (m : Comp H) (α : Assoc m) where

  open Cells m

  module _ (π : K₄ α) where

    -- K₅: the faces over the two edges under ap.
    module _ {y a b d x z : Ob} (g : H b d) (f : H a b) (h : H x a) (k : H z x) (l : H y z) where

      open K5B α π (lt g _) (lt f _) (lt h _) (lt k l)

      -- Ŝ3: the pentagon π(g,f,h,kl), then the square α(−,k,l) along α(g,f,h).
      Ŝ3-split : Ŝ3 ≡ ap (λ Z → T₃ Z) (π g f h (k · l)) ∙ natL (_· k) T₃ (A α g f h) _
      Ŝ3-split = natTL-split (_· k) T₃ (π g f h (k · l))

      -- Ŝ5: the pentagon π(f,h,k,l) under g ·, then the square α(g,−,l)
      -- along α(f,h,k).
      Ŝ5-split : Ŝ5 ≡ ap (λ Z → T₅ Z) (π f h k l) ∙ natL (g ·_) T₅ (A α f h k) _
      Ŝ5-split = natTL-split (g ·_) T₅ (π f h k l)

    module _ (c₅ : K₅ α π) {y' y a b d x z : Ob}
             (g : H b d) (f : H a b) (h : H x a) (k : H z x) (l : H y z) (w : H y' y) where

      open K6B α π c₅ g f h k l w

      -- K₆, the translation of the top face π(g,f,h,k)·l: the prism
      -- α(−,l,w) along π(g,f,h,k), then the facet c₅(g,f,h,k,lw).
      CapR₂π-split : CapR₂π ≡ natR B.R₂ T₂ (π g f h k) B'.CL₄ ∙ ap (λ Z → T₂ Z) (c₅ g f h k (l · w))
      CapR₂π-split = natTR-split B.R₂ T₂ (c₅ g f h k (l · w))

------------------------------------------------------------------------
-- The translation of natTL (Cells.K4K5K6's natTL², at level 2) splits the same
-- way, one dimension up: the image of the cube under the translated
-- fibre maps, then the naturality cube of the translated fibre maps
-- along the edge (the prism), pasted by Cells.K4K5K6's pasteˡL².

module _ {H : Graph} (m : Comp H) (α : Assoc m) where

  open Cells m

  module _ (π : K₄ α) where

    module NS {y' y s₁ t₁ s₀ t₀ : Ob} (w : H y' y)
              (v₁ : H y s₁) {v̄₁ : H y' s₁} (ρv₁ : v₁ · w ≡ v̄₁) {ν₁ : H y t₁} {μ₁ : H y' t₁} (ρν₁ : ν₁ · w ≡ μ₁)
              (v₀ : H y s₀) {v̄₀ : H y' s₀} (ρv₀ : v₀ · w ≡ v̄₀) {ν₀ : H y t₀} {μ₀ : H y' t₀} (ρν₀ : ν₀ · w ≡ μ₀)
              (c : H s₁ t₁ → H s₀ t₀)
              (T : {u : H s₁ t₁} → u · v₁ ≡ ν₁ → c u · v₀ ≡ ν₀)
              (Cc : {u : H s₁ t₁} → u · v̄₁ ≡ μ₁ → c u · v̄₀ ≡ μ₀)
              (CT : {u : H s₁ t₁} {ρu : u · v̄₁ ≡ μ₁} {Z : u · v₁ ≡ ν₁}
                  → SqL (_· w) (L2.lam α π w v₁ ρv₁ ρν₁ ρu) ρν₁ Z
                  → SqL (_· w) (L2.lam α π w v₀ ρv₀ ρν₀ (Cc ρu)) ρν₀ (T Z)) where

      open N2 α π w v₁ ρv₁ ρν₁ v₀ ρv₀ ρν₀ c T Cc CT

      -- A translated fibre element moved back along an edge, with its lift.
      back : {u₁ u₂ : H s₁ t₁} (e : u₁ ≡ u₂) {ρu₂ : u₂ · v̄₁ ≡ μ₁} {Z₂ : u₂ · v₁ ≡ ν₁}
           → SqL (_· w) (S₁.lam ρu₂) ρν₁ Z₂
           → SqL (_· w) (S₁.lam (ap (_· v̄₁) e ∙ ρu₂)) ρν₁ (ap (_· v₁) e ∙ Z₂)
      back refl CZ = CZ

      -- The image of a cube under the translated fibre maps, over the
      -- trivial edge.
      img : {u₁ u₂ : H s₁ t₁} {Z₁ : u₁ · v₁ ≡ ν₁} {Z₂ : u₂ · v₁ ≡ ν₁} {e : u₁ ≡ u₂}
            {ρu₁ : u₁ · v̄₁ ≡ μ₁} {ρu₂ : u₂ · v̄₁ ≡ μ₁}
            {S : SqL (_· v₁) Z₁ Z₂ e} {Ce : SqL (_· v̄₁) ρu₁ ρu₂ e}
            {CZ₁ : SqL (_· w) (S₁.lam ρu₁) ρν₁ Z₁} {CZ₂ : SqL (_· w) (S₁.lam ρu₂) ρν₁ Z₂}
          → S₁.CSq S Ce CZ₁ CZ₂
          → S₀.CSq {e = refl} (ap (λ Z → T Z) S) (ap (λ ρ → Cc ρ) Ce) (CT CZ₁) (CT (back e CZ₂))
      img {e = refl} {S = refl} {Ce = refl} refl = refl

      -- The naturality cube of the translated fibre maps along e: the
      -- prism of the facet.
      nat² : {u₁ u₂ : H s₁ t₁} (e : u₁ ≡ u₂) {ρu₂ : u₂ · v̄₁ ≡ μ₁} {Z₂ : u₂ · v₁ ≡ ν₁}
             (CZ₂ : SqL (_· w) (S₁.lam ρu₂) ρν₁ Z₂)
           → S₀.CSq {e = ap c e} (natL c T e Z₂) (natL c Cc e ρu₂) (CT (back e CZ₂)) (CT CZ₂)
      nat² refl CZ₂ = refl

      -- The faces: natTL-split, with the pasting of Cells.Squares.
      fL : {u₁ u₂ : H s₁ t₁} {Z₁ : u₁ · v₁ ≡ ν₁} {Z₂ : u₂ · v₁ ≡ ν₁} {e : u₁ ≡ u₂} (S : SqL (_· v₁) Z₁ Z₂ e)
         → natTL {L₁ = _· v₁} {L₀ = _· v₀} c T S
         ≡ pasteˡL {e₁ = refl} {e₂ = ap c e} (ap (λ Z → T Z) S) (natL c T e Z₂)
      fL {e = refl} refl = refl

      fC : {u₁ u₂ : H s₁ t₁} {ρu₁ : u₁ · v̄₁ ≡ μ₁} {ρu₂ : u₂ · v̄₁ ≡ μ₁} {e : u₁ ≡ u₂} (Ce : SqL (_· v̄₁) ρu₁ ρu₂ e)
         → natTL {L₁ = _· v̄₁} {L₀ = _· v̄₀} c Cc Ce
         ≡ pasteˡL {e₁ = refl} {e₂ = ap c e} (ap (λ ρ → Cc ρ) Ce) (natL c Cc e ρu₂)
      fC {e = refl} refl = refl

      -- The image cube is the translation of ap along T on the fibres of
      -- the R-family Rν (natTR, so natR along S, then the image of X under
      -- CT), followed by the compatibility of CT with moving CZ₂ back.
      compat : {u₁ u₂ : H s₁ t₁} {Z₂ : u₂ · v₁ ≡ ν₁} {e : u₁ ≡ u₂}
               {ρu₁ : u₁ · v̄₁ ≡ μ₁} {ρu₂ : u₂ · v̄₁ ≡ μ₁} (Ce : SqL (_· v̄₁) ρu₁ ρu₂ e)
               (CZ₂ : SqL (_· w) (S₁.lam ρu₂) ρν₁ Z₂)
             → CT (pasteˡL {e₁ = ap (_· v₁) e} {e₂ = Z₂} (natTL {L₁ = _· v̄₁} {L₀ = _· w} (_· v₁) S₁.lam {e = e} Ce) CZ₂)
             ≡ pasteˡL {e₁ = refl} {e₂ = T (ap (_· v₁) e ∙ Z₂)}
                       (natTL {L₁ = _· v̄₀} {L₀ = _· w} (_· v₀) S₀.lam {e = refl} (ap (λ ρ → Cc ρ) Ce)) (CT (back e CZ₂))
      compat {e = refl} refl CZ₂ = refl

      -- The naturality cell of CT along the fibre square S (natR, with T
      -- as the base map): where a prism of the facet lives when CT moves
      -- an edge along S.
      natCT : {u₁ u₂ : H s₁ t₁} {Z₁ : u₁ · v₁ ≡ ν₁} {Z₂ : u₂ · v₁ ≡ ν₁} {e : u₁ ≡ u₂}
              {ρu₁ : u₁ · v̄₁ ≡ μ₁} (S : SqL (_· v₁) Z₁ Z₂ e) (CZ₁ : SqL (_· w) (S₁.lam ρu₁) ρν₁ Z₁)
            → SqR S₀.Rν (CT CZ₁) (CT (CZ₁ ∙ʳ ap S₁.Rν S)) (ap (λ Z → T Z) S)
      natCT {ρu₁ = ρu₁} S CZ₁ = natR {R₁ = S₁.Rν} {R₀ = S₀.Rν} (λ Z → T Z) (λ CZ → CT {ρu = ρu₁} CZ) S CZ₁

      imgR : {u₁ u₂ : H s₁ t₁} {Z₁ : u₁ · v₁ ≡ ν₁} {Z₂ : u₂ · v₁ ≡ ν₁} {e : u₁ ≡ u₂}
             {ρu₁ : u₁ · v̄₁ ≡ μ₁} {ρu₂ : u₂ · v̄₁ ≡ μ₁}
             {S : SqL (_· v₁) Z₁ Z₂ e} {Ce : SqL (_· v̄₁) ρu₁ ρu₂ e}
             {CZ₁ : SqL (_· w) (S₁.lam ρu₁) ρν₁ Z₁} {CZ₂ : SqL (_· w) (S₁.lam ρu₂) ρν₁ Z₂}
             (X : S₁.CSq S Ce CZ₁ CZ₂)
           → S₀.CSq {e = refl} (ap (λ Z → T Z) S) (ap (λ ρ → Cc ρ) Ce) (CT CZ₁) (CT (back e CZ₂))
      imgR {e = e} {ρu₁ = ρu₁} {S = S} {Ce = Ce} {CZ₁ = CZ₁} {CZ₂ = CZ₂} X =
        (natCT {e = e} S CZ₁ ∙ ap (λ CZ → CT {ρu = ρu₁} CZ) X) ∙ compat {e = e} Ce CZ₂

      img-split : {u₁ u₂ : H s₁ t₁} {Z₁ : u₁ · v₁ ≡ ν₁} {Z₂ : u₂ · v₁ ≡ ν₁} {e : u₁ ≡ u₂}
                  {ρu₁ : u₁ · v̄₁ ≡ μ₁} {ρu₂ : u₂ · v̄₁ ≡ μ₁}
                  {S : SqL (_· v₁) Z₁ Z₂ e} {Ce : SqL (_· v̄₁) ρu₁ ρu₂ e}
                  {CZ₁ : SqL (_· w) (S₁.lam ρu₁) ρν₁ Z₁} {CZ₂ : SqL (_· w) (S₁.lam ρu₂) ρν₁ Z₂}
                  (X : S₁.CSq S Ce CZ₁ CZ₂)
                → img {e = e} {S = S} {Ce = Ce} {CZ₁ = CZ₁} {CZ₂ = CZ₂} X
                ≡ imgR {e = e} {S = S} {Ce = Ce} {CZ₁ = CZ₁} {CZ₂ = CZ₂} X
      img-split {e = refl} {S = refl} {Ce = refl} refl = refl

      -- natTL², split, with any image cube in the first place.
      splitWith : {u₁ u₂ : H s₁ t₁} {Z₁ : u₁ · v₁ ≡ ν₁} {Z₂ : u₂ · v₁ ≡ ν₁} {e : u₁ ≡ u₂}
                  {ρu₁ : u₁ · v̄₁ ≡ μ₁} {ρu₂ : u₂ · v̄₁ ≡ μ₁}
                  {S : SqL (_· v₁) Z₁ Z₂ e} {Ce : SqL (_· v̄₁) ρu₁ ρu₂ e}
                  {CZ₁ : SqL (_· w) (S₁.lam ρu₁) ρν₁ Z₁} {CZ₂ : SqL (_· w) (S₁.lam ρu₂) ρν₁ Z₂}
                → S₀.CSq {e = refl} (ap (λ Z → T Z) S) (ap (λ ρ → Cc ρ) Ce) (CT CZ₁) (CT (back e CZ₂))
                → S₀.CSq {e = ap c e} (natTL {L₁ = _· v₁} {L₀ = _· v₀} c T S)
                         (natTL {L₁ = _· v̄₁} {L₀ = _· v̄₀} c Cc Ce) (CT CZ₁) (CT CZ₂)
      splitWith {u₁} {u₂} {Z₁} {Z₂} {e} {ρu₁} {ρu₂} {S} {Ce} {CZ₁} {CZ₂} i =
        tr₂ (λ P Q → S₀.CSq {e = ap c e} P Q (CT CZ₁) (CT CZ₂)) (sym (fL S)) (sym (fC Ce))
            (S₀.pasteˡL² {u₁ = c u₁} {u₂ = c u₁} {u₃ = c u₂}
                         {Z₁ = T Z₁} {Z₂ = T (ap (_· v₁) e ∙ Z₂)} {Z₃ = T Z₂}
                         {e₁ = refl} {e₂ = ap c e}
                         {ρu₁ = Cc ρu₁} {ρu₂ = Cc (ap (_· v̄₁) e ∙ ρu₂)} {ρu₃ = Cc ρu₂}
                         {S₁ = ap (λ Z → T Z) S} {S₂ = natL c T e Z₂}
                         {Ce₁ = ap (λ ρ → Cc ρ) Ce} {Ce₂ = natL c Cc e ρu₂}
                         {CZ₁ = CT CZ₁} {CZ₂ = CT (back e CZ₂)} {CZ₃ = CT CZ₂}
                         i (nat² e CZ₂))

      splitR splitRX : {u₁ u₂ : H s₁ t₁} {Z₁ : u₁ · v₁ ≡ ν₁} {Z₂ : u₂ · v₁ ≡ ν₁} {e : u₁ ≡ u₂}
                       {ρu₁ : u₁ · v̄₁ ≡ μ₁} {ρu₂ : u₂ · v̄₁ ≡ μ₁}
                       {S : SqL (_· v₁) Z₁ Z₂ e} {Ce : SqL (_· v̄₁) ρu₁ ρu₂ e}
                       {CZ₁ : SqL (_· w) (S₁.lam ρu₁) ρν₁ Z₁} {CZ₂ : SqL (_· w) (S₁.lam ρu₂) ρν₁ Z₂}
                     → S₁.CSq S Ce CZ₁ CZ₂
                     → S₀.CSq {e = ap c e} (natTL {L₁ = _· v₁} {L₀ = _· v₀} c T S)
                              (natTL {L₁ = _· v̄₁} {L₀ = _· v̄₀} c Cc Ce) (CT CZ₁) (CT CZ₂)
      splitR  {e = e} {S = S} {Ce = Ce} {CZ₁ = CZ₁} {CZ₂ = CZ₂} X =
        splitWith {e = e} {S = S} {Ce = Ce} {CZ₁ = CZ₁} {CZ₂ = CZ₂} (img {e = e} {S = S} {Ce = Ce} {CZ₁ = CZ₁} {CZ₂ = CZ₂} X)
      -- With the image cube in explicit form.
      splitRX {e = e} {S = S} {Ce = Ce} {CZ₁ = CZ₁} {CZ₂ = CZ₂} X =
        splitWith {e = e} {S = S} {Ce = Ce} {CZ₁ = CZ₁} {CZ₂ = CZ₂} (imgR {e = e} {S = S} {Ce = Ce} {CZ₁ = CZ₁} {CZ₂ = CZ₂} X)

      splitR≡X : {u₁ u₂ : H s₁ t₁} {Z₁ : u₁ · v₁ ≡ ν₁} {Z₂ : u₂ · v₁ ≡ ν₁} {e : u₁ ≡ u₂}
                 {ρu₁ : u₁ · v̄₁ ≡ μ₁} {ρu₂ : u₂ · v̄₁ ≡ μ₁}
                 {S : SqL (_· v₁) Z₁ Z₂ e} {Ce : SqL (_· v̄₁) ρu₁ ρu₂ e}
                 {CZ₁ : SqL (_· w) (S₁.lam ρu₁) ρν₁ Z₁} {CZ₂ : SqL (_· w) (S₁.lam ρu₂) ρν₁ Z₂}
                 (X : S₁.CSq S Ce CZ₁ CZ₂)
               → splitR {e = e} {S = S} {Ce = Ce} {CZ₁ = CZ₁} {CZ₂ = CZ₂} X
               ≡ splitRX {e = e} {S = S} {Ce = Ce} {CZ₁ = CZ₁} {CZ₂ = CZ₂} X
      splitR≡X {e = e} {S = S} {Ce = Ce} {CZ₁ = CZ₁} {CZ₂ = CZ₂} X =
        ap (splitWith {e = e} {S = S} {Ce = Ce} {CZ₁ = CZ₁} {CZ₂ = CZ₂}) (img-split X)

      split : {u₁ u₂ : H s₁ t₁} {Z₁ : u₁ · v₁ ≡ ν₁} {Z₂ : u₂ · v₁ ≡ ν₁} {e : u₁ ≡ u₂}
              {ρu₁ : u₁ · v̄₁ ≡ μ₁} {ρu₂ : u₂ · v̄₁ ≡ μ₁}
              {S : SqL (_· v₁) Z₁ Z₂ e} {Ce : SqL (_· v̄₁) ρu₁ ρu₂ e}
              {CZ₁ : SqL (_· w) (S₁.lam ρu₁) ρν₁ Z₁} {CZ₂ : SqL (_· w) (S₁.lam ρu₂) ρν₁ Z₂}
              (X : S₁.CSq S Ce CZ₁ CZ₂)
            → natTL² {e = e} {S = S} {Ce = Ce} X ≡ splitR {e = e} {S = S} {Ce = Ce} {CZ₁ = CZ₁} {CZ₂ = CZ₂} X
      split {e = refl} {S = refl} {Ce = refl} refl = refl

    ----------------------------------------------------------------------
    -- A J-extension of c₅ along the lift of a composite last letter
    -- (Lemma F's third row at K₆): the cell c₅ at the composite letter,
    -- J-extended in the family whose pentagon face over α(g,f,h) is
    -- frozen, then the prism π(g,f,h,−) along the lift (apd), pasted on
    -- that face by transport.

    module JX (c₅ : K₅ α π) {y a b d x z : Ob} (g : H b d) (f : H a b) (h : H x a) (u : H z x) (w : H y z) where

      -- The type of the pentagon π(g,f,h,ν), as ν varies.
      PT : H y x → Set
      PT ν = SqL (_· ν) (V α ((lt g _ ⊗ lt f _) ⊗ lt h ν)) (V α (lt g _ ⊗ (lt f _ ⊗ lt h ν))) (A α g f h)

      -- The body of K₅ at g, f, h and the lifted letter (u, r), with the
      -- pentagon of the face over α(g,f,h) replaced by P.
      BodyP : {ν : H y x} (r : u · w ≡ ν) → PT ν → Set
      BodyP {ν} r P =
        SqR R₂ CL₄ (pasteˡL {e₁ = ap (_· u) (A α g f h)} {e₂ = A α g (f · h) u ∙ʳ ap (g ·_) (A α f h u)}
                            (natTL {L₁ = _· ν} {L₀ = _· w} (_· u) T₃ {e = A α g f h} P)
                            (pasteʳL {e₁ = A α g (f · h) u} {e₂ = ap (g ·_) (A α f h u)} Ŝ4 Ŝ5))
            (π g f h u)
        where open K5B α π (lt g _) (lt f _) (lt h ν) (lf u r)

      -- c₅ at the composite letter u, J-extended along r with the pentagon
      -- frozen (moved along r by transport, not replaced by π(g,f,h,ν)).
      extT : {ν : H y x} (r : u · w ≡ ν) → BodyP r (tr PT r (π g f h (u · w)))
      extT refl = c₅ g f h u w

      -- The prism π(g,f,h,−) along r.
      prism : {ν : H y x} (r : u · w ≡ ν) → tr PT r (π g f h (u · w)) ≡ π g f h ν
      prism r = apd (λ ν → π g f h ν) r

      split : {ν : H y x} (r : u · w ≡ ν)
            → ext5 α π c₅ g f h u w r refl refl refl ≡ tr (BodyP r) (prism r) (extT r)
      split refl = refl

    ----------------------------------------------------------------------
    -- K₆: the face CŜ2, the translation of the J-extension of π along the
    -- lift of a composite third letter (Cells.K4K5K6's cS2, by induction on the
    -- lift r₃ and its translation Cr₃).  Two faces frozen, in two levels.
    --
    -- Level 1.  The face Φ = Cα(g, f, (ν₃, ρν₃)), the translated α(g,f,ν₃),
    -- moves with (r₃, Cr₃).  cS2 is c₅ at the composite letter, J-extended
    -- with Φ frozen (cS2T), transported along the variation of Φ (apdΦ).
    --
    -- Level 2.  At K₅'s level, Φ is the pentagon π(g,f,ν₃,w) J-extended with
    -- its α(g,f,−) face frozen, transported along the square apd α(g,f,−)
    -- (Φ', φeq).  So apdΦ is, up to the structural φeq and φeqF, Φ' applied
    -- along two cells: prism₁, the prism π(g,f,−,w) along r₃ (apd of the
    -- pentagon family), and prism₂, the variation of the square
    -- apd α(g,f,−) along (r₃, Cr₃), the prism α(g,f,−) along Cr₃.

    module CS2 (c₅ : K₅ α π) {y' y z a b d : Ob} (w : H y' y) (l : H y z) (g : H b d) (f : H a b)
               {u₃ : H z a} {m₃ : H y' a} (ρ₃ : u₃ · (l · w) ≡ m₃) where

      -- The lift of the composite u₃ · l at w, at the base.
      Vb : (u₃ · l) · w ≡ m₃
      Vb = V α (lf u₃ ρ₃ ⊗ lt l w)

      -- K₅'s level, at the world w.
      QT : H y' a → Set
      QT μ = (g · f) · μ ≡ g · (f · μ)

      -- The type of the J-extended pentagon at (ν, ρ), with its α(g,f,μ)
      -- face replaced by Q.
      BodyP₄ : {ν : H y a} {μ : H y' a} (ρ : ν · w ≡ μ) → QT μ → Set
      BodyP₄ {ν} ρ Q = SqL (_· w) (A α (g · f) ν w ∙ʳ ap ((g · f) ·_) ρ ∙ʳ Q)
                               (V α (lt g _ ⊗ (lt f _ ⊗ lf ν ρ))) (A α g f ν)

      -- The type of π(g,f,ν,w).
      PT₄ : H y a → Set
      PT₄ ν = BodyP₄ {ν} refl (A α g f (ν · w))

      -- A pentagon P, J-extended along ρ with its α face frozen.
      E' : {ν : H y a} {μ : H y' a} (ρ : ν · w ≡ μ) → PT₄ ν → BodyP₄ ρ (tr QT ρ (A α g f (ν · w)))
      E' refl P = P

      -- The face, and its form from a square Q and a pentagon P.
      Φ : {ν : H y a} {μ : H y' a} (ρ : ν · w ≡ μ) → BodyP₄ ρ (A α g f μ)
      Φ {ν} ρ = Cα α π (lt g _) (lt f _) (lf ν ρ)

      Φ' : {ν : H y a} {μ : H y' a} (ρ : ν · w ≡ μ)
         → tr QT ρ (A α g f (ν · w)) ≡ A α g f μ → PT₄ ν → BodyP₄ ρ (A α g f μ)
      Φ' ρ Q P = tr (BodyP₄ ρ) Q (E' ρ P)

      φeq : {ν : H y a} {μ : H y' a} (ρ : ν · w ≡ μ) → Φ' ρ (apd (A α g f) ρ) (π g f ν w) ≡ Φ ρ
      φeq refl = refl

      -- The cube family of cS2, with the face Φ replaced by P.
      B : {ν₃ : H y a} (r₃ : u₃ · l ≡ ν₃) (ρν₃ : ν₃ · w ≡ m₃) (Cr₃ : SqL (_· w) Vb ρν₃ r₃)
        → BodyP₄ ρν₃ (A α g f m₃) → Set
      B r₃ ρν₃ Cr₃ P =
        L2.CSq α π w l refl (V α (lt g _ ⊗ (lt f _ ⊗ lf _ ρν₃))) (ext α π g f u₃ l r₃ refl refl)
          (Cα α π (lt g _) (lt f _) (lf u₃ ρ₃))
          (pasteʳL {e₁ = A α (g · f) u₃ l ∙ʳ ap ((g · f) ·_) r₃} {e₂ = A α g f _}
             (pasteʳL {e₁ = A α (g · f) u₃ l} {e₂ = ap ((g · f) ·_) r₃}
                (Cα α π (lt g _ ⊗ lt f _) (lf u₃ ρ₃) (lt l w))
                (natTL {L₁ = _· w} {L₀ = _· w} ((g · f) ·_)
                       (λ {q} ρ → A α (g · f) q w ∙ʳ ap ((g · f) ·_) ρ ∙ʳ V α (lt g _ ⊗ lt f _))
                       {e = r₃} Cr₃))
             P)
          (pasteʳL {e₁ = A α g (f · u₃) l} {e₂ = ap (g ·_) (A α f u₃ l ∙ʳ ap (f ·_) r₃)}
             (Cα α π (lt g _) (lt f _ ⊗ lf u₃ ρ₃) (lt l w))
             (natTL {L₁ = _· w} {L₀ = _· w} (g ·_) (λ {q} ρ → A α g q w ∙ʳ ap (g ·_) ρ)
                    {e = A α f u₃ l ∙ʳ ap (f ·_) r₃}
                    (pasteʳL {e₁ = A α f u₃ l} {e₂ = ap (f ·_) r₃}
                       (Cα α π (lt f _) (lf u₃ ρ₃) (lt l w))
                       (natTL {L₁ = _· w} {L₀ = _· w} (f ·_) (λ {q} ρ → A α f q w ∙ʳ ap (f ·_) ρ)
                              {e = r₃} Cr₃))))

      -- Level 1: the face Φ frozen along (r₃, Cr₃), its variation, and c₅
      -- at the composite letter J-extended in the frozen family.
      frz : {ν₃ : H y a} (r₃ : u₃ · l ≡ ν₃) (ρν₃ : ν₃ · w ≡ m₃) (Cr₃ : SqL (_· w) Vb ρν₃ r₃)
          → BodyP₄ ρν₃ (A α g f m₃)
      frz refl _ refl = Φ Vb

      apdΦ : {ν₃ : H y a} (r₃ : u₃ · l ≡ ν₃) (ρν₃ : ν₃ · w ≡ m₃) (Cr₃ : SqL (_· w) Vb ρν₃ r₃)
           → frz r₃ ρν₃ Cr₃ ≡ Φ ρν₃
      apdΦ refl _ refl = refl

      cS2T : {ν₃ : H y a} (r₃ : u₃ · l ≡ ν₃) (ρν₃ : ν₃ · w ≡ m₃) (Cr₃ : SqL (_· w) Vb ρν₃ r₃)
           → B r₃ ρν₃ Cr₃ (frz r₃ ρν₃ Cr₃)
      cS2T refl _ refl = ext5 α π c₅ g f u₃ l w refl ρ₃ refl refl

      split₁ : {ν₃ : H y a} (r₃ : u₃ · l ≡ ν₃) (ρν₃ : ν₃ · w ≡ m₃) (Cr₃ : SqL (_· w) Vb ρν₃ r₃)
             → cS2 α π c₅ w l g f r₃ ρ₃ ρν₃ Cr₃ ≡ tr (B r₃ ρν₃ Cr₃) (apdΦ r₃ ρν₃ Cr₃) (cS2T r₃ ρν₃ Cr₃)
      split₁ refl _ refl = refl

      -- Level 2: the square and the pentagon in Φ, frozen, and the two
      -- prisms.
      frzQ : {ν₃ : H y a} (r₃ : u₃ · l ≡ ν₃) (ρν₃ : ν₃ · w ≡ m₃) (Cr₃ : SqL (_· w) Vb ρν₃ r₃)
           → tr QT ρν₃ (A α g f (ν₃ · w)) ≡ A α g f m₃
      frzQ refl _ refl = apd (A α g f) Vb

      -- The prism α(g,f,−) along Cr₃: the square apd α(g,f,−), moved
      -- along (r₃, Cr₃).
      prism₂ : {ν₃ : H y a} (r₃ : u₃ · l ≡ ν₃) (ρν₃ : ν₃ · w ≡ m₃) (Cr₃ : SqL (_· w) Vb ρν₃ r₃)
             → frzQ r₃ ρν₃ Cr₃ ≡ apd (A α g f) ρν₃
      prism₂ refl _ refl = refl

      frzP : {ν₃ : H y a} (r₃ : u₃ · l ≡ ν₃) → PT₄ ν₃
      frzP r₃ = tr PT₄ r₃ (π g f (u₃ · l) w)

      -- The prism π(g,f,−,w) along r₃.
      prism₁ : {ν₃ : H y a} (r₃ : u₃ · l ≡ ν₃) → frzP r₃ ≡ π g f ν₃ w
      prism₁ r₃ = apd (λ ν → π g f ν w) r₃

      φeqF : {ν₃ : H y a} (r₃ : u₃ · l ≡ ν₃) (ρν₃ : ν₃ · w ≡ m₃) (Cr₃ : SqL (_· w) Vb ρν₃ r₃)
           → Φ' ρν₃ (frzQ r₃ ρν₃ Cr₃) (frzP r₃) ≡ frz r₃ ρν₃ Cr₃
      φeqF refl _ refl = φeq Vb

      split₂ : {ν₃ : H y a} (r₃ : u₃ · l ≡ ν₃) (ρν₃ : ν₃ · w ≡ m₃) (Cr₃ : SqL (_· w) Vb ρν₃ r₃)
             → apdΦ r₃ ρν₃ Cr₃
             ≡ sym (φeqF r₃ ρν₃ Cr₃) ∙ (ap₂' (Φ' ρν₃) (prism₂ r₃ ρν₃ Cr₃) (prism₁ r₃) ∙ φeq ρν₃)
      split₂ refl _ refl = sym (∙-invˡ (φeq Vb))

      split : {ν₃ : H y a} (r₃ : u₃ · l ≡ ν₃) (ρν₃ : ν₃ · w ≡ m₃) (Cr₃ : SqL (_· w) Vb ρν₃ r₃)
            → cS2 α π c₅ w l g f r₃ ρ₃ ρν₃ Cr₃
            ≡ tr (B r₃ ρν₃ Cr₃)
                 (sym (φeqF r₃ ρν₃ Cr₃) ∙ (ap₂' (Φ' ρν₃) (prism₂ r₃ ρν₃ Cr₃) (prism₁ r₃) ∙ φeq ρν₃))
                 (cS2T r₃ ρν₃ Cr₃)
      split r₃ ρν₃ Cr₃ = split₁ r₃ ρν₃ Cr₃ ∙ ap (λ q → tr (B r₃ ρν₃ Cr₃) q (cS2T r₃ ρν₃ Cr₃)) (split₂ r₃ ρν₃ Cr₃)

    ----------------------------------------------------------------------
    -- K₆: the faces CŜ3, CŜ5 and CŜ2 at their arguments, and the assembly.

    module K6F (c₅ : K₅ α π) {y' y a b d x z : Ob}
               (g : H b d) (f : H a b) (h : H x a) (k : H z x) (l : H y z) (w : H y' y) where

      open K6B α π c₅ g f h k l w

      -- CŜ3, the translation of Ŝ3 (over α(g,f,h)·k): the image of its
      -- argument X3, then the prism π(−,k,l,w) along α(g,f,h) (NS3.nat²).
      module NS3 = NS w (k · l) (nfL α π w (lt k l) refl) ρνg l refl ρνg (_· k) B.T₃
                      (λ {u} ρ → A α u k (l · w) ∙ʳ ρ)
                      (λ {u} {ρu} {Z} CZ → pasteʳL {e₁ = A α u k l} {e₂ = Z}
                                                   (Cα α π (lf u ρu) (lt k _) (lt l w)) CZ)

      -- The argument: c₅ at the composite fourth letter kl, J-extended
      -- along its lift α(k,l,w).
      X3 = Cπ α π c₅ (lt g _) (lt f _) (lt h _) (lt k _ ⊗ lt l w)

      CŜ3-split : CŜ3 ≡ NS3.splitR {e = A α g f h} {S = Cα α π (lt g _) (lt f _) (lt h (k · l))}
                                   {Ce = Cα α π (lt g _) (lt f _) (lt h (k · (l · w)))}
                                   {CZ₁ = CV α π w ((lt g _ ⊗ lt f _) ⊗ lt h (k · l)) (nfL α π w (lt k l) refl)}
                                   {CZ₂ = CV α π w (lt g _ ⊗ (lt f _ ⊗ lt h (k · l))) (nfL α π w (lt k l) refl)}
                                   X3
      CŜ3-split = NS3.split X3

      -- CŜ3's argument, split: c₅(g,f,h,kl,w), then the prism π(g,f,h,−)
      -- along α(k,l,w).
      X3-split : Cπ α π c₅ (lt g _) (lt f _) (lt h _) (lt k _ ⊗ lt l w)
               ≡ tr (JX.BodyP c₅ g f h (k · l) w (A α k l w)) (JX.prism c₅ g f h (k · l) w (A α k l w))
                    (JX.extT c₅ g f h (k · l) w (A α k l w))
      X3-split = JX.split c₅ g f h (k · l) w (A α k l w)

      -- CŜ5, the translation of Ŝ5 (over g·α(f,h,k)): its argument is
      -- c₅(f,h,k,l,w), and CT₅ contains natTL (g ·_) along the fibre's edge.
      module NS5 = NS w l refl (nfL α π w (lt f _ ⊗ (lt h _ ⊗ lt k l)) refl) l refl ρνg (g ·_) B.T₅
                      (λ {u} ρ → A α g u (l · w) ∙ʳ ap (g ·_) ρ)
                      (λ {u} {ρu} {Z} CZ → pasteʳL {e₁ = A α g u l} {e₂ = ap (g ·_) Z}
                                             (Cα α π (lt g _) (lf u ρu) (lt l w))
                                             (natTL {L₁ = _· w} {L₀ = _· w} (g ·_)
                                                    (λ {q} ρ → A α g q w ∙ʳ ap (g ·_) ρ) {e = Z} CZ))

      CŜ5-split : CŜ5 ≡ NS5.splitR {e = A α f h k} {S = Cα α π (lt f _) (lt h _) (lt k l)}
                                   {Ce = Cα α π (lt f _) (lt h _) (lt k (l · w))}
                                   {CZ₁ = CV α π w ((lt f _ ⊗ lt h _) ⊗ lt k l) refl}
                                   {CZ₂ = CV α π w (lt f _ ⊗ (lt h _ ⊗ lt k l)) refl}
                                   (c₅ f h k l w)
      CŜ5-split = NS5.split (c₅ f h k l w)

      -- Its image cube: the prism α(g,−,w) along π(f,h,k,l) (natR of CT₅
      -- along the pentagon), then g·c₅(f,h,k,l,w) (the image of c₅ under
      -- CT₅), then the compatibility cell.
      CŜ5-img : NS5.img {e = A α f h k} {S = Cα α π (lt f _) (lt h _) (lt k l)}
                        {Ce = Cα α π (lt f _) (lt h _) (lt k (l · w))}
                        {CZ₁ = CV α π w ((lt f _ ⊗ lt h _) ⊗ lt k l) refl}
                        {CZ₂ = CV α π w (lt f _ ⊗ (lt h _ ⊗ lt k l)) refl}
                        (c₅ f h k l w)
              ≡ NS5.imgR {e = A α f h k} {S = Cα α π (lt f _) (lt h _) (lt k l)}
                         {Ce = Cα α π (lt f _) (lt h _) (lt k (l · w))}
                         {CZ₁ = CV α π w ((lt f _ ⊗ lt h _) ⊗ lt k l) refl}
                         {CZ₂ = CV α π w (lt f _ ⊗ (lt h _ ⊗ lt k l)) refl}
                         (c₅ f h k l w)
      CŜ5-img = NS5.img-split (c₅ f h k l w)

      -- And CŜ3's image cube likewise (its natR is degenerate: CT₃ only
      -- pastes a fixed square, whose edge does not move along S).
      CŜ3-img : NS3.img {e = A α g f h} {S = Cα α π (lt g _) (lt f _) (lt h (k · l))}
                        {Ce = Cα α π (lt g _) (lt f _) (lt h (k · (l · w)))}
                        {CZ₁ = CV α π w ((lt g _ ⊗ lt f _) ⊗ lt h (k · l)) (nfL α π w (lt k l) refl)}
                        {CZ₂ = CV α π w (lt g _ ⊗ (lt f _ ⊗ lt h (k · l))) (nfL α π w (lt k l) refl)}
                        X3
              ≡ NS3.imgR {e = A α g f h} {S = Cα α π (lt g _) (lt f _) (lt h (k · l))}
                         {Ce = Cα α π (lt g _) (lt f _) (lt h (k · (l · w)))}
                         {CZ₁ = CV α π w ((lt g _ ⊗ lt f _) ⊗ lt h (k · l)) (nfL α π w (lt k l) refl)}
                         {CZ₂ = CV α π w (lt g _ ⊗ (lt f _ ⊗ lt h (k · l))) (nfL α π w (lt k l) refl)}
                         X3
      CŜ3-img = NS3.img-split X3

      -- CŜ2 at its lifts: r₃ = α(h,k,l), its translation Cr₃ (the pentagon
      -- π(h,k,l,w), as a square over r₃), and ρ₃ = α(h,k,lw).
      module CS2i = CS2 c₅ w l g f {u₃ = h · k} (V α (lt h _ ⊗ lt k (l · w)))

      r₃ = V α (lt h _ ⊗ lt k l)
      ρν₃ = nfL α π w (lt h _ ⊗ lt k l) refl
      Cr₃ = CV α π w (lt h _ ⊗ lt k l) refl

      -- c₅(g,f,hk,l,w) (CS2i.cS2T), the prism α(g,f,−) along π(h,k,l,w)
      -- (CS2i.prism₂) and the prism π(g,f,−,w) along α(h,k,l)
      -- (CS2i.prism₁), with the structural CS2i.φeqF and CS2i.φeq.
      CŜ2-split : CŜ2 ≡ tr (CS2i.B r₃ ρν₃ Cr₃)
                           (sym (CS2i.φeqF r₃ ρν₃ Cr₃)
                            ∙ (ap₂' (CS2i.Φ' ρν₃) (CS2i.prism₂ r₃ ρν₃ Cr₃) (CS2i.prism₁ r₃) ∙ CS2i.φeq ρν₃))
                           (CS2i.cS2T r₃ ρν₃ Cr₃)
      CŜ2-split = CS2i.split r₃ ρν₃ Cr₃

      ----------------------------------------------------------------------
      -- The assembly: the body of K₆ with every face in split form.

      open L2 α π w l refl ρνg using (CSq ; pasteʳL² ; pasteˡL² ; Rν)

      -- The faces, explicitly.
      X3X = tr (JX.BodyP c₅ g f h (k · l) w (A α k l w)) (JX.prism c₅ g f h (k · l) w (A α k l w))
               (JX.extT c₅ g f h (k · l) w (A α k l w))

      CŜ3X : CSq {e = ap (_· k) (A α g f h)} B.Ŝ3 B'.Ŝ3 CV1 CV4
      CŜ3X = NS3.splitRX {e = A α g f h} {S = Cα α π (lt g _) (lt f _) (lt h (k · l))}
                         {Ce = Cα α π (lt g _) (lt f _) (lt h (k · (l · w)))}
                         {CZ₁ = CV α π w ((lt g _ ⊗ lt f _) ⊗ lt h (k · l)) (nfL α π w (lt k l) refl)}
                         {CZ₂ = CV α π w (lt g _ ⊗ (lt f _ ⊗ lt h (k · l))) (nfL α π w (lt k l) refl)}
                         X3X

      CŜ3≡X : CŜ3 ≡ CŜ3X
      CŜ3≡X = CŜ3-split
            ∙ (NS3.splitR≡X {e = A α g f h} {S = Cα α π (lt g _) (lt f _) (lt h (k · l))}
                                    {Ce = Cα α π (lt g _) (lt f _) (lt h (k · (l · w)))}
                                    {CZ₁ = CV α π w ((lt g _ ⊗ lt f _) ⊗ lt h (k · l)) (nfL α π w (lt k l) refl)}
                                    {CZ₂ = CV α π w (lt g _ ⊗ (lt f _ ⊗ lt h (k · l))) (nfL α π w (lt k l) refl)}
                    X3
               ∙ ap (NS3.splitRX {e = A α g f h} {S = Cα α π (lt g _) (lt f _) (lt h (k · l))}
                                 {Ce = Cα α π (lt g _) (lt f _) (lt h (k · (l · w)))}
                                 {CZ₁ = CV α π w ((lt g _ ⊗ lt f _) ⊗ lt h (k · l)) (nfL α π w (lt k l) refl)}
                                 {CZ₂ = CV α π w (lt g _ ⊗ (lt f _ ⊗ lt h (k · l))) (nfL α π w (lt k l) refl)})
                    X3-split)

      CŜ5X : CSq {e = ap (g ·_) (A α f h k)} B.Ŝ5 B'.Ŝ5 CV5 CV3
      CŜ5X = NS5.splitRX {e = A α f h k} {S = Cα α π (lt f _) (lt h _) (lt k l)}
                         {Ce = Cα α π (lt f _) (lt h _) (lt k (l · w))}
                         {CZ₁ = CV α π w ((lt f _ ⊗ lt h _) ⊗ lt k l) refl}
                         {CZ₂ = CV α π w (lt f _ ⊗ (lt h _ ⊗ lt k l)) refl}
                         (c₅ f h k l w)

      CŜ5≡X : CŜ5 ≡ CŜ5X
      CŜ5≡X = CŜ5-split ∙ NS5.splitR≡X {e = A α f h k} {S = Cα α π (lt f _) (lt h _) (lt k l)}
                                    {Ce = Cα α π (lt f _) (lt h _) (lt k (l · w))}
                                    {CZ₁ = CV α π w ((lt f _ ⊗ lt h _) ⊗ lt k l) refl}
                                    {CZ₂ = CV α π w (lt f _ ⊗ (lt h _ ⊗ lt k l)) refl}
                    (c₅ f h k l w)

      CŜ2X : CSq {e = A α g f (h · k)} B.Ŝ2 B'.Ŝ2 CV2 CV3
      CŜ2X = tr (CS2i.B r₃ ρν₃ Cr₃)
                (sym (CS2i.φeqF r₃ ρν₃ Cr₃)
                 ∙ (ap₂' (CS2i.Φ' ρν₃) (CS2i.prism₂ r₃ ρν₃ Cr₃) (CS2i.prism₁ r₃) ∙ CS2i.φeq ρν₃))
                (CS2i.cS2T r₃ ρν₃ Cr₃)

      CapR₂πX : SqR Rν (T₂ B'.CL₄) (T₂ B'.CR₄) (ap B.R₂ (π g f h k))
      CapR₂πX = natR {R₁ = B'.R₂} {R₀ = Rν} B.R₂ T₂ (π g f h k) B'.CL₄ ∙ ap (λ Z → T₂ Z) (c₅ g f h k (l · w))

      -- The body of K₆ as a function of the four faces that bundle
      -- several facets (CŜ1 and CŜ4 hold one facet each).
      BodyX : CSq {e = A α g f (h · k)} B.Ŝ2 B'.Ŝ2 CV2 CV3
            → CSq {e = ap (_· k) (A α g f h)} B.Ŝ3 B'.Ŝ3 CV1 CV4
            → CSq {e = ap (g ·_) (A α f h k)} B.Ŝ5 B'.Ŝ5 CV5 CV3
            → SqR Rν (T₂ B'.CL₄) (T₂ B'.CR₄) (ap B.R₂ (π g f h k))
            → Set
      BodyX x2 x3 x5 xR =
        SqL L₃ (pasteʳR {R = Rν} {e₁ = B.CL₄} {e₂ = ap B.R₂ (π g f h k)}
                        (pasteʳL² {S₁ = B.Ŝ1} {S₂ = B.Ŝ2} {Ce₁ = B'.Ŝ1} {Ce₂ = B'.Ŝ2}
                                  {CZ₁ = CV1} {CZ₂ = CV2} {CZ₃ = CV3} CŜ1 x2)
                        xR)
               (pasteˡL² {S₁ = B.Ŝ3} {S₂ = pasteʳL {e₁ = A α g (f · h) k} {e₂ = ap (g ·_) (A α f h k)} B.Ŝ4 B.Ŝ5}
                         {Ce₁ = B'.Ŝ3} {Ce₂ = pasteʳL {e₁ = A α g (f · h) k} {e₂ = ap (g ·_) (A α f h k)} B'.Ŝ4 B'.Ŝ5}
                         {CZ₁ = CV1} {CZ₂ = CV4} {CZ₃ = CV3}
                         x3
                         (pasteʳL² {S₁ = B.Ŝ4} {S₂ = B.Ŝ5} {Ce₁ = B'.Ŝ4} {Ce₂ = B'.Ŝ5}
                                   {CZ₁ = CV4} {CZ₂ = CV5} {CZ₃ = CV3} CŜ4 x5))
               (c₅ g f h k l)

      Body-β : Body ≡ BodyX CŜ2 CŜ3 CŜ5 CapR₂π
      Body-β = refl

      -- K₆ at six letters, with its fourteen facets separately defined.
      K6X : Set
      K6X = BodyX CŜ2X CŜ3X CŜ5X CapR₂πX

      K6≃ : Body ≃ K6X
      K6≃ = idtoeqv (ap₄ BodyX CŜ2-split CŜ3≡X CŜ5≡X (natTR-split {R₁ = B'.R₂} {R₀ = Rν} B.R₂ T₂ (c₅ g f h k (l · w))))
