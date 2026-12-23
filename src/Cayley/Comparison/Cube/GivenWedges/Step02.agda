{-# OPTIONS --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- If two given faces step from level to level, over one step of their shared
-- edge, then so does the wedge that they form.
--
-- A wedge here consists of a point ℓ of L, an edge κ from ℓ to c, and the
-- two apex faces (L, c, T) and (L, c, T′) over κ; its horn forgets κ and the
-- two triangles.  A tower of given wedges with level steps is what the
-- comparison with the canonical third face needs at every level.  Plain
-- homotopy type theory.
--
--   Wedge      one level's wedges over the base data (the c → T and
--              c → T′ edges e₂, e₃): an L-point ℓ, one (L, c) edge κ,
--              and the two apex faces (L, c, T), (L, c, T′) over κ with
--              their L-edges; horn: the L-horn (ℓ, L → T, L → T′):
--      step   from the two faces' level steps, over one step a of the
--             (L, c) edge, the wedge's level step: the projected wedge,
--             moved along the base edges' steps (tr₂ W), is the given one;
--      horn-tr  moving along base edges keeps the horn;
--   Fib        two consecutive levels of a tower of wedges:
--     W′       the cell wedges over a context wedge are the fibre of the
--              projection;
--     Given    the given cell wedge (w′g) is the next level's given wedge
--              with its level step;
--   NF2        one side of the common (L, c) edge: a level step over the
--              relocation paths commutes with the paths to the normal form
--              (two).
------------------------------------------------------------------------

module Cayley.Comparison.Cube.GivenWedges.Step02 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.Cube.GivenWedges.Step01 using (tr3)

------------------------------------------------------------------------
-- One level's wedges over the base data.

module Wedge {Lp : Set} (K L₂ L₃ : Lp → Set) {E₂ E₃ : Set}
             (T₂ : (ℓ : Lp) → K ℓ → E₂ → L₂ ℓ → Set)
             (T₃ : (ℓ : Lp) → K ℓ → E₃ → L₃ ℓ → Set) where

  W : E₂ → E₃ → Set
  W e₂ e₃ = Σ Lp (λ ℓ → Σ (K ℓ) (λ κ → Σ (L₂ ℓ) (T₂ ℓ κ e₂) × Σ (L₃ ℓ) (T₃ ℓ κ e₃)))

  H : Set
  H = Σ Lp (λ ℓ → L₂ ℓ × L₃ ℓ)

  horn : {e₂ : E₂} {e₃ : E₃} → W e₂ e₃ → H
  horn w = fst w , fst (fst (snd (snd w))) , fst (snd (snd (snd w)))

  -- moving a wedge along base-edge paths keeps its horn
  horn-tr : {e₂ e₂' : E₂} {e₃ e₃' : E₃} (b₂ : e₂ ≡ e₂') (b₃ : e₃ ≡ e₃') (w : W e₂ e₃)
          → horn (tr₂ W b₂ b₃ w) ≡ horn w
  horn-tr refl refl w = refl

  -- the level step, from the faces' steps over one (L, c) edge step
  step : {ℓ : Lp} {κ' κ : K ℓ} {e₂' e₂ : E₂} {e₃' e₃ : E₃} {l₂' l₂ : L₂ ℓ} {l₃' l₃ : L₃ ℓ}
         {t₂' : T₂ ℓ κ' e₂' l₂'} {t₂ : T₂ ℓ κ e₂ l₂} {t₃' : T₃ ℓ κ' e₃' l₃'} {t₃ : T₃ ℓ κ e₃ l₃}
         (a : κ' ≡ κ) (b₂ : e₂' ≡ e₂) (c₂ : l₂' ≡ l₂) (b₃ : e₃' ≡ e₃) (c₃ : l₃' ≡ l₃)
       → tr3 (T₂ ℓ) a b₂ c₂ t₂' ≡ t₂ → tr3 (T₃ ℓ) a b₃ c₃ t₃' ≡ t₃
       → tr₂ W b₂ b₃ (ℓ , κ' , (l₂' , t₂') , (l₃' , t₃')) ≡ (ℓ , κ , (l₂ , t₂) , (l₃ , t₃))
  step refl refl refl refl refl refl refl = refl

------------------------------------------------------------------------
-- One level of a tower of wedges, as KK0.Over's inputs.

module Fib {W₁ W₀ H₁ H₀ : Set} (π : W₁ → W₀) (πH : H₁ → H₀) (horn₁ : W₁ → H₁) (horn₀ : W₀ → H₀)
           (nat : (u : W₁) → πH (horn₁ u) ≡ horn₀ (π u)) where

  W' : W₀ → Set
  W' w = fib π w

  -- the given wedges
  module Given (wg₁ : W₁) (wg₀ : W₀) (st : π wg₁ ≡ wg₀) where

    w'g : W' wg₀
    w'g = wg₁ , st

------------------------------------------------------------------------
-- A level step against the normal forms of a relocation (one side of
-- the common (L, c) edge's 2-cell).
--
-- E₁ σ ε (E₀ σ₀ ε₀) is the relocated edge one level up (at the level),
-- started at the top σ (σ₀) and moved along ε (ε₀) to the target; N₁,
-- N₀ the paths to the normal forms (relocation along refl at the
-- target), refl at refl; Step any level step over the relocation paths
-- and their coherence.  Then the step commutes with the normal forms,
-- over the step at the normal form NFStep (J on coh, then on ε₁).

module NF2 {T₁ T₀ : Set} (fst' : T₁ → T₀) (σt : T₁) {X₁ X₀ : Set} (fP : X₁ → X₀)
           (E₁ : (σ : T₁) → σ ≡ σt → X₁) (E₀ : (σ₀ : T₀) → σ₀ ≡ fst' σt → X₀)
           (N₁ : (σ : T₁) (ε : σ ≡ σt) → E₁ σ ε ≡ E₁ σt refl) (N₁-refl : N₁ σt refl ≡ refl)
           (N₀ : (σ₀ : T₀) (ε₀ : σ₀ ≡ fst' σt) → E₀ σ₀ ε₀ ≡ E₀ (fst' σt) refl) (N₀-refl : N₀ (fst' σt) refl ≡ refl)
           (Step : (σ : T₁) (ε₁ : σ ≡ σt) (ε₀ : fst' σ ≡ fst' σt) → ap fst' ε₁ ≡ ε₀ → fP (E₁ σ ε₁) ≡ E₀ (fst' σ) ε₀) where

  NFStep : fP (E₁ σt refl) ≡ E₀ (fst' σt) refl
  NFStep = Step σt refl refl refl

  two : (σ : T₁) (ε₁ : σ ≡ σt) (ε₀ : fst' σ ≡ fst' σt) (coh : ap fst' ε₁ ≡ ε₀)
      → Step σ ε₁ ε₀ coh ∙ N₀ (fst' σ) ε₀ ≡ ap fP (N₁ σ ε₁) ∙ NFStep
  two _ refl _ refl =
      ap (λ n → NFStep ∙ n) N₀-refl
    ∙ ∙-unitʳ NFStep
    ∙ sym (ap (λ n → ap fP n ∙ NFStep) N₁-refl)
