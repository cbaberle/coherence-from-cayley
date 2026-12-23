{-# OPTIONS --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- A face's level step can be moved onto the normal form of its shared edge,
-- so that two faces that step over different edges step over a common one.
--
-- The apex faces (L, c, T) and (L, c, T′) step over the steps of their own
-- (L, c) edges (Step11, Step09), and those steps commute with the paths to a
-- common normal form (Step12, Step07).  From this the wedge's step is
-- assembled.  Plain homotopy type theory.
--
--   moveStep    a face's level step over L, moved along the normal-form
--               paths n₁ (level suc i) and n₀ (level i), is a step over
--               N, given the 2-cell  L ∙ n₀ ≡ ap fX n₁ ∙ N  (J on n₁,
--               n₀; stated over free paths);
--   retype      a face's step over a′ (one square's spelling) moved to
--               one over a (the other's), along endpoint paths q₁, q₀
--               and a 2-cell stated with transports;
--   Lev         two levels of GivenWedges.Step02.Wedge with their level
--               projections (fst at the instance):
--     proj, π   the projection of wedges, then moved along the base
--               edges' steps b₂, b₃ (π is GivenWedges.Step02.Fib's input);
--     projH, nat   the projection of horns, and π's horn naturality
--               (Step02.Wedge.horn-tr);
--     F         GivenWedges.Step02.Fib at π;
--     step      the given wedge's level step over one (L, c) step
--               (Step02.Wedge.step at the projected wedge);
--     G         GivenWedges.Step02.Fib.Given at it;
--     given     its cell wedge w′g as a function, the level-i data left
--               to unification (GivenT: its type, named);
--   WStep       Step02.Wedge.step with its statement named (StepT).
------------------------------------------------------------------------

module Cayley.Comparison.Cube.GivenWedges.Step03 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.Cube.GivenWedges.Step01 using (tr3)
import Cayley.Comparison.Cube.GivenWedges.Step02 as KK11

------------------------------------------------------------------------
-- Generic lemmas over free paths.

-- a face's step over L, moved onto the normal forms (MoveT: its
-- statement, named, so that an instance's level-i data can be left to
-- unification from the 2-cell and the step)
MoveT : {X₁ Y₁ W₁ X₀ Y₀ W₀ : Set} (T₁ : X₁ → Y₁ → W₁ → Set) (T₀ : X₀ → Y₀ → W₀ → Set)
        (fX : X₁ → X₀) (fY : Y₁ → Y₀) (fW : W₁ → W₀)
        (fT : (x : X₁) (y : Y₁) (w : W₁) → T₁ x y w → T₀ (fX x) (fY y) (fW w))
        {x₁ x₁' : X₁} (n₁ : x₁ ≡ x₁') {y₁ : Y₁} {w₁ : W₁} (t₁ : T₁ x₁ y₁ w₁)
        {x₀ x₀' : X₀} (n₀ : x₀ ≡ x₀') {y₀ : Y₀} {w₀ : W₀} {t₀ : T₀ x₀ y₀ w₀}
        (L : fX x₁ ≡ x₀) (C : fY y₁ ≡ y₀) (E : fW w₁ ≡ w₀) (N : fX x₁' ≡ x₀')
      → L ∙ n₀ ≡ ap fX n₁ ∙ N
      → tr3 T₀ L C E (fT x₁ y₁ w₁ t₁) ≡ t₀
      → Set
MoveT T₁ T₀ fX fY fW fT {x₁' = x₁'} n₁ {y₁} {w₁} t₁ n₀ {t₀ = t₀} L C E N two s =
  tr3 T₀ N C E (fT x₁' y₁ w₁ (tr3 T₁ n₁ refl refl t₁)) ≡ tr3 T₀ n₀ refl refl t₀

moveStep : {X₁ Y₁ W₁ X₀ Y₀ W₀ : Set} (T₁ : X₁ → Y₁ → W₁ → Set) (T₀ : X₀ → Y₀ → W₀ → Set)
           (fX : X₁ → X₀) (fY : Y₁ → Y₀) (fW : W₁ → W₀)
           (fT : (x : X₁) (y : Y₁) (w : W₁) → T₁ x y w → T₀ (fX x) (fY y) (fW w))
           {x₁ x₁' : X₁} (n₁ : x₁ ≡ x₁') {y₁ : Y₁} {w₁ : W₁} (t₁ : T₁ x₁ y₁ w₁)
           {x₀ x₀' : X₀} (n₀ : x₀ ≡ x₀') {y₀ : Y₀} {w₀ : W₀} {t₀ : T₀ x₀ y₀ w₀}
           (L : fX x₁ ≡ x₀) (C : fY y₁ ≡ y₀) (E : fW w₁ ≡ w₀) (N : fX x₁' ≡ x₀')
           (two : L ∙ n₀ ≡ ap fX n₁ ∙ N)
           (s : tr3 T₀ L C E (fT x₁ y₁ w₁ t₁) ≡ t₀)
         → MoveT T₁ T₀ fX fY fW fT n₁ t₁ n₀ L C E N two s
moveStep T₁ T₀ fX fY fW fT {x₁} refl {y₁} {w₁} t₁ refl L C E N two s =
  ap (λ l → tr3 T₀ l C E (fT x₁ y₁ w₁ t₁)) (sym two ∙ ∙-unitʳ L) ∙ s

-- a face's step over a′, moved to a step over a, where a and a′ are
-- steps between different spellings of the same edges, related by paths
-- q₁, q₀ of their endpoints and a 2-cell stated with transports (so
-- that it is proved by computation when q₁, q₀ are refl)
retype : {X Y W : Set} (T : X → Y → W → Set) {x₁ x₁′ x₀ x₀′ : X} (q₁ : x₁ ≡ x₁′) (q₀ : x₀ ≡ x₀′)
         (a : x₁ ≡ x₀) (a′ : x₁′ ≡ x₀′)
       → tr (λ y → x₁ ≡ y) q₀ a ≡ tr (λ x → x ≡ x₀′) (sym q₁) a′
       → {y y′ : Y} {w w′ : W} (b : y ≡ y′) (c : w ≡ w′) (t : T x₁ y w) (t₀ : T x₀ y′ w′)
       → tr3 T a′ b c (tr3 T q₁ refl refl t) ≡ tr3 T q₀ refl refl t₀
       → tr3 T a b c t ≡ t₀
retype T refl refl a a′ h b c t t₀ s = ap (λ z → tr3 T z b c t) h ∙ s

------------------------------------------------------------------------
-- Two levels of wedges, with the level projections.

module Lev
  -- level suc i
  {Lp₁ : Set} (K₁ L₂₁ L₃₁ : Lp₁ → Set) {E₂₁ E₃₁ : Set}
  (T₂₁ : (ℓ : Lp₁) → K₁ ℓ → E₂₁ → L₂₁ ℓ → Set)
  (T₃₁ : (ℓ : Lp₁) → K₁ ℓ → E₃₁ → L₃₁ ℓ → Set)
  -- level i
  {Lp₀ : Set} (K₀ L₂₀ L₃₀ : Lp₀ → Set) {E₂₀ E₃₀ : Set}
  (T₂₀ : (ℓ : Lp₀) → K₀ ℓ → E₂₀ → L₂₀ ℓ → Set)
  (T₃₀ : (ℓ : Lp₀) → K₀ ℓ → E₃₀ → L₃₀ ℓ → Set)
  -- the projections
  (pL : Lp₁ → Lp₀) (pK : (ℓ : Lp₁) → K₁ ℓ → K₀ (pL ℓ))
  (pE₂ : E₂₁ → E₂₀) (pE₃ : E₃₁ → E₃₀)
  (pL₂ : (ℓ : Lp₁) → L₂₁ ℓ → L₂₀ (pL ℓ)) (pL₃ : (ℓ : Lp₁) → L₃₁ ℓ → L₃₀ (pL ℓ))
  (pT₂ : (ℓ : Lp₁) (κ : K₁ ℓ) (e : E₂₁) (l : L₂₁ ℓ) → T₂₁ ℓ κ e l → T₂₀ (pL ℓ) (pK ℓ κ) (pE₂ e) (pL₂ ℓ l))
  (pT₃ : (ℓ : Lp₁) (κ : K₁ ℓ) (e : E₃₁) (l : L₃₁ ℓ) → T₃₁ ℓ κ e l → T₃₀ (pL ℓ) (pK ℓ κ) (pE₃ e) (pL₃ ℓ l))
  -- the base edges at both levels, and their steps
  (e₂₁ : E₂₁) (e₃₁ : E₃₁) (e₂₀ : E₂₀) (e₃₀ : E₃₀) (b₂ : pE₂ e₂₁ ≡ e₂₀) (b₃ : pE₃ e₃₁ ≡ e₃₀) where

  module W₁ = KK11.Wedge K₁ L₂₁ L₃₁ T₂₁ T₃₁
  module W₀ = KK11.Wedge K₀ L₂₀ L₃₀ T₂₀ T₃₀

  proj : W₁.W e₂₁ e₃₁ → W₀.W (pE₂ e₂₁) (pE₃ e₃₁)
  proj u = pL (fst u) , pK (fst u) (fst (snd u))
         , (pL₂ (fst u) (fst (fst (snd (snd u)))) , pT₂ (fst u) (fst (snd u)) e₂₁ (fst (fst (snd (snd u)))) (snd (fst (snd (snd u)))))
         , (pL₃ (fst u) (fst (snd (snd (snd u)))) , pT₃ (fst u) (fst (snd u)) e₃₁ (fst (snd (snd (snd u)))) (snd (snd (snd (snd u)))))

  π : W₁.W e₂₁ e₃₁ → W₀.W e₂₀ e₃₀
  π u = tr₂ W₀.W b₂ b₃ (proj u)

  projH : W₁.H → W₀.H
  projH h = pL (fst h) , pL₂ (fst h) (fst (snd h)) , pL₃ (fst h) (snd (snd h))

  nat : (u : W₁.W e₂₁ e₃₁) → projH (W₁.horn u) ≡ W₀.horn (π u)
  nat u = sym (W₀.horn-tr b₂ b₃ (proj u))

  module F = KK11.Fib π projH W₁.horn W₀.horn nat

  -- The given wedge's step: both faces' steps over ONE (L, c) step a.
  module AtGiven (ℓ₁ : Lp₁) (κ₁ : K₁ ℓ₁) (l₂₁ : L₂₁ ℓ₁) (t₂₁ : T₂₁ ℓ₁ κ₁ e₂₁ l₂₁) (l₃₁ : L₃₁ ℓ₁) (t₃₁ : T₃₁ ℓ₁ κ₁ e₃₁ l₃₁)
                 (κ₀ : K₀ (pL ℓ₁)) (l₂₀ : L₂₀ (pL ℓ₁)) (t₂₀ : T₂₀ (pL ℓ₁) κ₀ e₂₀ l₂₀) (l₃₀ : L₃₀ (pL ℓ₁)) (t₃₀ : T₃₀ (pL ℓ₁) κ₀ e₃₀ l₃₀)
                 (a : pK ℓ₁ κ₁ ≡ κ₀) (c₂ : pL₂ ℓ₁ l₂₁ ≡ l₂₀) (c₃ : pL₃ ℓ₁ l₃₁ ≡ l₃₀)
                 (s₂ : tr3 (T₂₀ (pL ℓ₁)) a b₂ c₂ (pT₂ ℓ₁ κ₁ e₂₁ l₂₁ t₂₁) ≡ t₂₀)
                 (s₃ : tr3 (T₃₀ (pL ℓ₁)) a b₃ c₃ (pT₃ ℓ₁ κ₁ e₃₁ l₃₁ t₃₁) ≡ t₃₀) where

    wg₁ : W₁.W e₂₁ e₃₁
    wg₁ = ℓ₁ , κ₁ , (l₂₁ , t₂₁) , (l₃₁ , t₃₁)

    wg₀ : W₀.W e₂₀ e₃₀
    wg₀ = pL ℓ₁ , κ₀ , (l₂₀ , t₂₀) , (l₃₀ , t₃₀)

    step : π wg₁ ≡ wg₀
    step = W₀.step a b₂ c₂ b₃ c₃ s₂ s₃

    module G = F.Given wg₁ wg₀ step

  -- the given cell wedge as a function, its level-i data left to
  -- unification from the faces' steps (GivenT: its type, named)
  GivenT : (ℓ₁ : Lp₁) (κ₁ : K₁ ℓ₁) (l₂₁ : L₂₁ ℓ₁) (t₂₁ : T₂₁ ℓ₁ κ₁ e₂₁ l₂₁) (l₃₁ : L₃₁ ℓ₁) (t₃₁ : T₃₁ ℓ₁ κ₁ e₃₁ l₃₁)
           {κ₀ : K₀ (pL ℓ₁)} {l₂₀ : L₂₀ (pL ℓ₁)} {t₂₀ : T₂₀ (pL ℓ₁) κ₀ e₂₀ l₂₀} {l₃₀ : L₃₀ (pL ℓ₁)} {t₃₀ : T₃₀ (pL ℓ₁) κ₀ e₃₀ l₃₀}
           (a : pK ℓ₁ κ₁ ≡ κ₀) (c₂ : pL₂ ℓ₁ l₂₁ ≡ l₂₀) (c₃ : pL₃ ℓ₁ l₃₁ ≡ l₃₀)
         → tr3 (T₂₀ (pL ℓ₁)) a b₂ c₂ (pT₂ ℓ₁ κ₁ e₂₁ l₂₁ t₂₁) ≡ t₂₀
         → tr3 (T₃₀ (pL ℓ₁)) a b₃ c₃ (pT₃ ℓ₁ κ₁ e₃₁ l₃₁ t₃₁) ≡ t₃₀ → Set
  GivenT ℓ₁ κ₁ l₂₁ t₂₁ l₃₁ t₃₁ {κ₀} {l₂₀} {t₂₀} {l₃₀} {t₃₀} a c₂ c₃ s₂ s₃ = F.W' (pL ℓ₁ , κ₀ , (l₂₀ , t₂₀) , (l₃₀ , t₃₀))

  given : (ℓ₁ : Lp₁) (κ₁ : K₁ ℓ₁) (l₂₁ : L₂₁ ℓ₁) (t₂₁ : T₂₁ ℓ₁ κ₁ e₂₁ l₂₁) (l₃₁ : L₃₁ ℓ₁) (t₃₁ : T₃₁ ℓ₁ κ₁ e₃₁ l₃₁)
          {κ₀ : K₀ (pL ℓ₁)} {l₂₀ : L₂₀ (pL ℓ₁)} {t₂₀ : T₂₀ (pL ℓ₁) κ₀ e₂₀ l₂₀} {l₃₀ : L₃₀ (pL ℓ₁)} {t₃₀ : T₃₀ (pL ℓ₁) κ₀ e₃₀ l₃₀}
          (a : pK ℓ₁ κ₁ ≡ κ₀) (c₂ : pL₂ ℓ₁ l₂₁ ≡ l₂₀) (c₃ : pL₃ ℓ₁ l₃₁ ≡ l₃₀)
          (s₂ : tr3 (T₂₀ (pL ℓ₁)) a b₂ c₂ (pT₂ ℓ₁ κ₁ e₂₁ l₂₁ t₂₁) ≡ t₂₀)
          (s₃ : tr3 (T₃₀ (pL ℓ₁)) a b₃ c₃ (pT₃ ℓ₁ κ₁ e₃₁ l₃₁ t₃₁) ≡ t₃₀)
        → GivenT ℓ₁ κ₁ l₂₁ t₂₁ l₃₁ t₃₁ a c₂ c₃ s₂ s₃
  given ℓ₁ κ₁ l₂₁ t₂₁ l₃₁ t₃₁ {κ₀} {l₂₀} {t₂₀} {l₃₀} {t₃₀} a c₂ c₃ s₂ s₃ =
    AtGiven.G.w'g ℓ₁ κ₁ l₂₁ t₂₁ l₃₁ t₃₁ κ₀ l₂₀ t₂₀ l₃₀ t₃₀ a c₂ c₃ s₂ s₃

------------------------------------------------------------------------
-- KK11.Wedge.step with its statement named (StepT), so that an
-- instance's wedges can be left to unification from the faces' steps.

module WStep {Lp : Set} (K L₂ L₃ : Lp → Set) {E₂ E₃ : Set}
             (T₂ : (ℓ : Lp) → K ℓ → E₂ → L₂ ℓ → Set)
             (T₃ : (ℓ : Lp) → K ℓ → E₃ → L₃ ℓ → Set) where

  open KK11.Wedge K L₂ L₃ T₂ T₃

  StepT : {ℓ : Lp} {κ' κ : K ℓ} {e₂' e₂ : E₂} {e₃' e₃ : E₃} {l₂' l₂ : L₂ ℓ} {l₃' l₃ : L₃ ℓ}
          {t₂' : T₂ ℓ κ' e₂' l₂'} {t₂ : T₂ ℓ κ e₂ l₂} {t₃' : T₃ ℓ κ' e₃' l₃'} {t₃ : T₃ ℓ κ e₃ l₃}
          (a : κ' ≡ κ) (b₂ : e₂' ≡ e₂) (c₂ : l₂' ≡ l₂) (b₃ : e₃' ≡ e₃) (c₃ : l₃' ≡ l₃)
        → tr3 (T₂ ℓ) a b₂ c₂ t₂' ≡ t₂ → tr3 (T₃ ℓ) a b₃ c₃ t₃' ≡ t₃ → Set
  StepT {ℓ} {κ'} {κ} {l₂' = l₂'} {l₂} {l₃'} {l₃} {t₂'} {t₂} {t₃'} {t₃} a b₂ c₂ b₃ c₃ s₂ s₃ =
    tr₂ W b₂ b₃ (ℓ , κ' , (l₂' , t₂') , (l₃' , t₃')) ≡ (ℓ , κ , (l₂ , t₂) , (l₃ , t₃))
