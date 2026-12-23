{-# OPTIONS --two-level --without-K --lossy-unification --termination-depth=2 #-}

------------------------------------------------------------------------
-- Restricting the J-extension of a cell to the canonical points gives the
-- cell back.
--
-- The restriction is that of Evaluation.Restriction, and the statement is
-- used in Evaluation.NextLevel to pass from one level of the tower to the
-- next.
--
--   JβR γ₁ a₁ a₁'  :  fst (restrict (γ₁ , a₁)) (ĉD γ₁ a₁ a₁') ≡ a₁'
--
-- is an inner path, where ĉD γ₁ a₁ a₁' sends a base object y to the
-- interpretation of the J-extension Next.ĉ at (((γ₁ , a₁) , a₁') , y), moved
-- into the domain of restrict by changing only the coercion on a₁ (by
-- coe-irrᶠ).  The pieces:
--
--   * words, semantically: baseW, AppW (application through the binders
--     of ΠW), AppW≅, ΠWmapβ (ΠWmap of Evaluation.Restriction, applied),
--     rebaseW (a word over another base) with fstReb, baseReb, rebSelf,
--     liftReb (liftW at a rebased word), wkWsem, and appLsem
--     (⟦ appL n σ t ⟧ is t applied along the lifted word);
--   * ΠWext: inner funext through the binders of a word;
--   * EvT≅, ev1, app2≅: congruences;
--   * AtL L, at a level of the tower:
--       - bκ: the base of ⟦ κ n ⟧ is ⟦ θ ⟧ at the word's new object;
--       - StepPt, BasePt: the chosen points of the layers in
--         Evaluation.Restriction are the components of ⟦ κ ⟧ (ptE, ptE₀);
--       - VE: the value of κ's cell,
--         AppF n (⟦ κ n ⟧ R⁺) F ≡ᶠ ⟦ uC n X c ⟧ R⁺;
--       - SB: AppW (suc n) R⁺ (fst (stage n X c _) G)
--         ≅ᶠ EvT n (⟦ κ n ⟧ R⁺) F v, by induction (ΠWmapβ, VE);
--       - Pt: at a word R⁺ = ((R , z) , k) and a₁', the point
--         p := (R rebased at ((P₀ , a₁') , z) , k) of Ψ₀ in JCell, with
--         ⟦ ν₀ ⟧ p ≡ᶠ R⁺ (Fa) and the telescope's base
--         baseT (⟦ ψ ⟧ p) ≡ᶠ ((P₀ , a₁') , z) (bT); then the chain
--           the value of restrict at R⁺
--             ≅ᶠ  EvT at ⟦ κ ⟧ R⁺                    (SB)
--             ≅ᶠ  AppTel at ⟦ ψ ⟧ p                  (tpb, F1)
--             ≅ᶠ  ⟦ appL (suc m) Pk tk ⟧ (⟦ ι' ⟧ p)  (JβSem)
--             ≅ᶠ  a₁' at R⁺                          (appLsem, Fa),
--         with tpb from Evaluation.TelescopeBeta and JβSem from
--         Evaluation.JBeta;
--       - JβR: ΠWext over the words R⁺ with their base, by J.
--
-- Everything is generic in the level.  Function extensionality for outer
-- equality enters here, through Evaluation.TelescopeBeta.
------------------------------------------------------------------------

module Cayley.Correctness.Evaluation.JBetaRestricted where

open import Agda.Primitive
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
open import Cayley.Foundations.Prelude using (_≃_ ; funext)
open import Cayley.Foundations.Equivalences using (Π-fib)
open import Cayley.Correctness.Syntax.Base
open Syntax
open import Cayley.Correctness.Syntax.Conversions
open import Cayley.Correctness.Translation.Translation
open import Cayley.Correctness.Translation.Words
import Cayley.Correctness.Translation.CanonicalSubstitution as SC
open import Cayley.Correctness.Translation.PulledBackTelescope
open import Cayley.Correctness.Translation.Application using (appL)
open import Cayley.Correctness.Evaluation.Generic using (_≅ᶠ_ ; hᶠ ; coe≅ᶠ ; ≡→≅ᶠ ; ≅→≡ᶠ ; ≅ᶠ-sym ; ≅ᶠ-tr)
open import Cayley.Correctness.Evaluation.Restriction using (module Sem ; pairᶠ ; ≡ᶠ→≡ ; apˢᶠ ; hapd)
open import Cayley.Correctness.Translation.Tower using (Lvl ; module Lvl ; module Next)
open import Cayley.Correctness.Evaluation.TelescopeBeta using (baseC ; AppF ; EvT ; tpb ; π₂ ; fstΣ ; sndΣ)
import Cayley.Correctness.Translation.CanonicalPoint as CP
open import Cayley.Correctness.Evaluation.JBeta using (baseT ; JβSem)

module _ {Ob : Set} (H : Ob → Ob → Set) (m : (a b c : Ob) → H b c → H a b → H a c) where

  open Interp H m

  apdᶠ : {A : Set} {B : A → Set} (f : (x : A) → B x) {x y : A} → x ≡ᶠ y → f x ≅ᶠ f y
  apdᶠ f reflᶠ = hᶠ reflᶠ reflᶠ

  ----------------------------------------------------------------------
  -- Words over a context, semantically.

  baseW : {Ξ₀ : Con} (n : ℕᵉ) → ⟦ Ξ₀ ▷W n ⟧C → ⟦ Ξ₀ ⟧C
  baseW zero (((((P , a) , b) , c) , g) , f) = P
  baseW (suc n) ((R , x) , h) = baseW n R

  AppW : {Ξ₀ : Con} (n : ℕᵉ) {D : Ty (Ξ₀ ▷W n)} (R : ⟦ Ξ₀ ▷W n ⟧C) → ⟦ ΠW n D ⟧T (baseW n R) → ⟦ D ⟧T R
  AppW zero (((((P , a) , b) , c) , g) , f) G = G a b c g f
  AppW (suc n) ((R , x) , h) G = AppW n R G x h

  AppW≅ : {Ξ₀ : Con} (n : ℕᵉ) {D : Ty (Ξ₀ ▷W n)} {R₁ R₂ : ⟦ Ξ₀ ▷W n ⟧C} → R₁ ≡ᶠ R₂
        → {G₁ : ⟦ ΠW n D ⟧T (baseW n R₁)} {G₂ : ⟦ ΠW n D ⟧T (baseW n R₂)} → G₁ ≅ᶠ G₂
        → AppW n R₁ G₁ ≅ᶠ AppW n R₂ G₂
  AppW≅ n reflᶠ (hᶠ reflᶠ reflᶠ) = hᶠ reflᶠ reflᶠ

  -- Inner function extensionality through the binders of a word.
  ΠWext : {Ξ₀ : Con} (n : ℕᵉ) (D : Ty (Ξ₀ ▷W n)) (P : ⟦ Ξ₀ ⟧C) (G₁ G₂ : ⟦ ΠW n D ⟧T P)
        → ((R : ⟦ Ξ₀ ▷W n ⟧C) (q : baseW n R ≡ᶠ P)
           → AppW n R (coeᶠ (apᶠ ⟦ ΠW n D ⟧T (symᶠ q)) G₁) ≡ AppW n R (coeᶠ (apᶠ ⟦ ΠW n D ⟧T (symᶠ q)) G₂))
        → G₁ ≡ G₂
  ΠWext zero D P G₁ G₂ e =
    funext λ a → funext λ b → funext λ c → funext λ g → funext λ f → e (((((P , a) , b) , c) , g) , f) reflᶠ
  ΠWext (suc n) D P G₁ G₂ e =
    ΠWext n (Πo (Π (hom oz (oso (fstW n))) D)) P G₁ G₂
          (λ R q → funext λ x → funext λ h → e ((R , x) , h) q)

  -- The forward map of ΠWmap, applied.
  open Sem H m using (ΠWmap)

  ΠWmapβ : {Ξ₀ : Con} (n : ℕᵉ) (D₁ D₂ : Ty (Ξ₀ ▷W n)) (e : (R : ⟦ Ξ₀ ▷W n ⟧C) → ⟦ D₁ ⟧T R ≃ ⟦ D₂ ⟧T R)
           (R : ⟦ Ξ₀ ▷W n ⟧C) (Ψ : ⟦ ΠW n D₁ ⟧T (baseW n R))
         → AppW n R (fst (ΠWmap n D₁ D₂ e (baseW n R)) Ψ) ≡ᶠ fst (e R) (AppW n R Ψ)
  ΠWmapβ zero D₁ D₂ e R Ψ = reflᶠ
  ΠWmapβ {Ξ₀} (suc n) D₁ D₂ e ((R , x) , h) Ψ =
    apᶠ (λ φ → φ x h) (ΠWmapβ n _ _ (λ R' → Π-fib' R') R Ψ)
    where
      Π-fib' : (R' : ⟦ Ξ₀ ▷W n ⟧C) → ⟦ Πo (Π (hom oz (oso (fstW n))) D₁) ⟧T R' ≃ ⟦ Πo (Π (hom oz (oso (fstW n))) D₂) ⟧T R'
      Π-fib' R' = Π-fib (λ x' → Π-fib (λ h' → e ((R' , x') , h')))

  ----------------------------------------------------------------------
  -- A word with its base replaced.

  rebaseW : {Ξ₁ Ξ₂ : Con} (n : ℕᵉ) → ⟦ Ξ₁ ▷W n ⟧C → ⟦ Ξ₂ ⟧C → ⟦ Ξ₂ ▷W n ⟧C
  fstReb : {Ξ₁ Ξ₂ : Con} (n : ℕᵉ) (R : ⟦ Ξ₁ ▷W n ⟧C) (P' : ⟦ Ξ₂ ⟧C) → ⟦ fstW n ⟧o (rebaseW n R P') ≡ᶠ ⟦ fstW n ⟧o R
  rebaseW zero (((((P , a) , b) , c) , g) , f) P' = ((((P' , a) , b) , c) , g) , f
  rebaseW (suc n) ((R , x) , h) P' = (rebaseW n R P' , x) , coeᶠ (apᶠ (H x) (symᶠ (fstReb n R P'))) h
  fstReb zero R P' = reflᶠ
  fstReb (suc n) R P' = reflᶠ

  baseReb : {Ξ₁ Ξ₂ : Con} (n : ℕᵉ) (R : ⟦ Ξ₁ ▷W n ⟧C) (P' : ⟦ Ξ₂ ⟧C) → baseW n (rebaseW n R P') ≡ᶠ P'
  baseReb zero R P' = reflᶠ
  baseReb (suc n) ((R , x) , h) P' = baseReb n R P'

  rebSelf : {Ξ₁ : Con} (n : ℕᵉ) (R : ⟦ Ξ₁ ▷W n ⟧C) → rebaseW n R (baseW n R) ≡ᶠ R
  rebSelf zero R = reflᶠ
  rebSelf (suc n) ((R , x) , h) = pairᶠ (pairᶠ (rebSelf n R) (hᶠ reflᶠ reflᶠ)) (coe≅ᶠ _ h)

  liftReb : {Ξ₁ Γ₀ Δ : Con} (n : ℕᵉ) (σ : Sub Δ Γ₀) (R : ⟦ Ξ₁ ▷W n ⟧C) (P' : ⟦ Δ ⟧C)
          → ⟦ liftW n σ ⟧S (rebaseW n R P') ≡ᶠ rebaseW n R (⟦ σ ⟧S P')
  liftReb zero σ (((((P , a) , b) , c) , g) , f) P' =
    pairᶠ (pairᶠ reflᶠ (coe≅ᶠ _ _)) (coe≅ᶠ _ _)
  liftReb (suc n) σ ((R , x) , h) P' =
    pairᶠ (pairᶠ (liftReb n σ R P') (hᶠ reflᶠ reflᶠ))
          (≅ᶠ-tr (coe≅ᶠ _ _) (≅ᶠ-tr (coe≅ᶠ _ _) (≅ᶠ-sym (coe≅ᶠ _ h))))

  wkWsem : {Ξ₀ : Con} (n : ℕᵉ) (W : ⟦ Ξ₀ ▷W n ⟧C) → ⟦ SC.wkW n ⟧S W ≡ᶠ baseW n W
  wkWsem zero W = reflᶠ
  wkWsem (suc n) ((W , x) , h) = wkWsem n W

  app≡ : {A : Ob → Set} {B : (x : Ob) → A x → Set} {φ₁ φ₂ : (x : Ob) (y : A x) → B x y} → φ₁ ≡ᶠ φ₂
       → (x : Ob) {y₁ y₂ : A x} → y₁ ≡ᶠ y₂ → φ₁ x y₁ ≅ᶠ φ₂ x y₂
  app≡ reflᶠ x reflᶠ = hᶠ reflᶠ reflᶠ

  -- A function applied to a word along a substitution.
  appLsem : {Γ₀ Y₀ : Con} (n : ℕᵉ) {X : Ty (Γ₀ ▷W n)} (σ : Sub Y₀ Γ₀) (t : Tm Y₀ (ΠW n X [ σ ]T)) (W : ⟦ Y₀ ▷W n ⟧C)
            {G : ⟦ ΠW n X ⟧T (baseW n (⟦ liftW n σ ⟧S W))} → G ≅ᶠ ⟦ t ⟧t (baseW n W)
          → ⟦ appL n σ t ⟧t W ≅ᶠ AppW n (⟦ liftW n σ ⟧S W) G
  appLsem zero σ t W eG = AppW≅ zero reflᶠ (≅ᶠ-sym eG)
  appLsem (suc n) σ t ((W , x) , h) eG =
    app≡ (≅→≡ᶠ (appLsem n σ t W eG)) x (≅→≡ᶠ (≅ᶠ-tr (coe≅ᶠ _ _) (≅ᶠ-sym (coe≅ᶠ _ _))))

  ----------------------------------------------------------------------
  -- Congruences for the evaluation of translated cells.

  EvT≅ : {Γ' : Con} (n : ℕᵉ) {X : Ty (Γ' ▷W n)} {δ₁ δ₂ : ⟦ 𝒞C (Γ' ▷W n) ⟧C} → δ₁ ≡ᶠ δ₂
       → {F₁ : ⟦ ΠW n X ⟧T (⟦ 𝒞p Γ' ⟧S (baseC H m n δ₁))} {F₂ : ⟦ ΠW n X ⟧T (⟦ 𝒞p Γ' ⟧S (baseC H m n δ₂))} → F₁ ≅ᶠ F₂
       → {v₁ : ⟦ 𝒞T (ΠW n X) ⟧T (baseC H m n δ₁ , F₁)} {v₂ : ⟦ 𝒞T (ΠW n X) ⟧T (baseC H m n δ₂ , F₂)} → v₁ ≅ᶠ v₂
       → EvT H m n δ₁ F₁ v₁ ≅ᶠ EvT H m n δ₂ F₂ v₂
  EvT≅ n reflᶠ (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) = hᶠ reflᶠ reflᶠ

  ev1 : {Γ' : Con} {A' : Ty (Γ' ▷o)} {X : Ty (Γ' ▷o ▷ A')} (δ : ⟦ 𝒞C Γ' ⟧C)
        {u₁ u₂ : ⟦ Πo (Π A' X) ⟧T (⟦ 𝒞p Γ' ⟧S δ)} → u₁ ≡ᶠ u₂
      → {Φ₁ : ⟦ 𝒞T (Πo (Π A' X)) ⟧T (δ , u₁)} {Φ₂ : ⟦ 𝒞T (Πo (Π A' X)) ⟧T (δ , u₂)} → Φ₁ ≅ᶠ Φ₂
      → (x : Ob) (ô : H (⟦ 𝒞y Γ' ⟧o δ) x) (h : ⟦ A' ⟧T (⟦ 𝒞p (Γ' ▷o) ⟧S ((δ , x) , ô)))
        (ĥ : ⟦ 𝒞T A' ⟧T (((δ , x) , ô) , h))
      → Φ₁ x ô h ĥ ≅ᶠ Φ₂ x ô h ĥ
  ev1 δ reflᶠ (hᶠ reflᶠ reflᶠ) x ô h ĥ = hᶠ reflᶠ reflᶠ

  app2≅ : {A₁ A₂ : Set} {C : A₁ → A₂ → Set} (φ : (x : A₁) (y : A₂) → C x y) {x x' : A₁} {y y' : A₂}
        → x ≡ᶠ x' → y ≡ᶠ y' → φ x y ≅ᶠ φ x' y'
  app2≅ φ reflᶠ reflᶠ = hᶠ reflᶠ reflᶠ

  -- The base of a lifted telescope point.
  baseTLift : {Γ₀ Z : Con} (b : PB Γ₀) (χ₀ : Sub Z (Y b)) (n : ℕᵉ) (tw : Sub Z (𝒞C (Γ₀ ▷W n)))
              (c : ρ b ∘ χ₀ ≈s CP.baseE n tw) (γ : ⟦ Z ⟧C)
            → baseT H m n b (⟦ CP.Lift b χ₀ n tw c ⟧S γ) ≡ᶠ ⟦ χ₀ ⟧S γ
  baseTLift b χ₀ zero tw c γ = reflᶠ
  baseTLift b χ₀ (suc n) tw c γ = baseTLift b χ₀ n (CP.prefS n tw) c γ

  ----------------------------------------------------------------------
  -- At a level: the restriction's forward map, applied (stage-β), and
  -- the value of the canonical substitution's cell (VE).

  open Sem H m using (coeᵗ ; substhᶠ ; vhᶠ ; wkhᶠ ; coeK ; reflCong ; SPairᶠ ; mCong ; appCoe ; appCoe0 ; module AtLevel)

  module AtL (L : Lvl) where

    open Lvl L using (Γ ; B ; θ ; yl ; nθ) renaming (m to mL)
    open Next L using (Ξ)
    module AL = AtLevel L
    open AL using (κn ; fC ; uC ; Dom ; stage ; restrict)

    -- The base of the canonical substitution.
    bκ : (n : ℕᵉ) (R⁺ : ⟦ Ξ ▷W suc n ⟧C) → baseC H m n (⟦ κn n ⟧S R⁺) ≡ᶠ ⟦ θ ⟧S (baseW (suc n) R⁺ , snd (fst R⁺))
    bκ zero R⁺ = reflᶠ
    bκ (suc n) ((((R , x) , h₀) , z) , k') = bκ n ((R , z) , m z x (⟦ fstW n ⟧o R) h₀ k')

    -- The chosen points of a step layer are the canonical substitution's.
    module StepPt (n : ℕᵉ) (X : Ty (Γ ▷W suc n)) (c : Tm Ξ (ΠW (suc n) X [ wk ]T)) (R : ⟦ Ξ ▷W n ⟧C)
                  (x : Ob) (h₀ : H x (⟦ fstW n ⟧o R)) (z : Ob) (k' : H z x) where
      module LS = AL.LocalStep n X c R
      P : ⟦ Ξ ▷W suc (suc n) ⟧C
      P = (((R , x) , h₀) , z) , k'
      k₀ : H z (⟦ fstW n ⟧o R)
      k₀ = LS.k₀ x h₀ z k'
      δ₁ : ⟦ 𝒞C (Γ ▷W n) ⟧C
      δ₁ = ⟦ κn n ⟧S ((R , z) , k₀)
      ptE : _≡ᶠ_ {A = ⟦ 𝒞C (Γ ▷W suc n) ⟧C}
                 ((((δ₁ , x) , LS.G.cô z k₀ x k') , LS.G.ch z k₀ x h₀) , LS.ĥ₀ x h₀ z k') (⟦ κn (suc n) ⟧S P)
      ptE = pairᶠ (pairᶠ (pairᶠ reflᶠ ôE) hE) ĥE
        where
          ôE = ≅ᶠ-tr (coe≅ᶠ _ k') (≅ᶠ-sym (≅ᶠ-tr (coeᵗ (sym≈ hom[]) _ P) (≅ᶠ-tr (substhᶠ _ _ (SC.kvar n) P) (vhᶠ P))))
          hE = ≅ᶠ-tr (coe≅ᶠ _ h₀)
                     (≅ᶠ-sym (≅ᶠ-tr (coeᵗ (sym≈ (tr≈ ([]≈ hom[]) hom[])) _ P) (≅ᶠ-tr (substhᶠ _ _ (SC.hvar n) P)
                       (≅ᶠ-tr (wkhᶠ (Check.vh {Ξ ▷W n ▷o} {oz} {oso (fstW n)}) (wko ∘ wk) P) (vhᶠ ((R , x) , h₀))))))
          ĥE = ≅ᶠ-tr (coe≅ᶠ _ refl)
                     (≅ᶠ-sym (≅ᶠ-tr (coeK (SC.StepG.ĥ n (κn n) (SC.Canon.ylκ θ yl n) (SC.Canon.fκ θ yl n)
                                                         (SC.Canon.wκ θ yl n)) reflˢ P)
                                    (reflCong (hᶠ reflᶠ reflᶠ))))

    -- The chosen points of the base layer are the canonical substitution's.
    module BasePt (X : Ty (Γ ▷W zero)) (c : Tm Ξ (ΠW zero X [ wk ]T)) (P₀ : ⟦ Ξ ⟧C)
                  (a b c' : Ob) (g : H b c') (f : H a b) (z : Ob) (k : H z a) where
      module LB = AL.LocalBase X c P₀
      P : ⟦ Ξ ▷W suc zero ⟧C
      P = ((((((P₀ , a) , b) , c') , g) , f) , z) , k
      tuple₁ : ⟦ 𝒞C (Γ ▷W zero) ⟧C
      tuple₁ = (((((((((LB.δb z , a) , LB.G.cw z k) , b) , LB.G.cw z (m z a b f k)) , c')
                , LB.G.cw z (m z b c' g (m z a b f k))) , g) , LB.G.ĝ₀ z b (m z a b f k) c' g) , f) , LB.G.f̂₀ z a k b f
      ptE₀ : tuple₁ ≡ᶠ ⟦ κn zero ⟧S P
      ptE₀ = pairᶠ (pairᶠ (pairᶠ (pairᶠ (pairᶠ (pairᶠ (pairᶠ (pairᶠ (pairᶠ reflᶠ
               âE) (hᶠ reflᶠ reflᶠ)) b̂E) (hᶠ reflᶠ reflᶠ)) ĉE) gE) ĝE) fE) f̂E
        where
          hE' : ⟦ SC.Base.h θ yl ⟧t P ≅ᶠ k
          hE' = vhᶠ P
          fE' : ⟦ SC.Base.f θ yl ⟧t P ≅ᶠ f
          fE' = ≅ᶠ-tr (wkhᶠ (Check.vh {Ξ ▷o ▷o ▷o ▷ hom (oso oz) oz} {os (oso (oso oz))} {os (oso oz)}) (wko ∘ wk) P)
                      (vhᶠ _)
          gE' : ⟦ SC.Base.g θ yl ⟧t P ≅ᶠ g
          gE' = ≅ᶠ-tr (wkhᶠ (Check.vh {Ξ ▷o ▷o ▷o} {oso oz} {oz}) (wk ∘ wko ∘ wk) P) (vhᶠ _)
          fhE : ⟦ SC.Base.f θ yl · SC.Base.h θ yl ⟧t P ≅ᶠ m z a b f k
          fhE = mCong reflᶠ reflᶠ fE' hE'
          gfhE : ⟦ SC.Base.g θ yl · (SC.Base.f θ yl · SC.Base.h θ yl) ⟧t P ≅ᶠ m z b c' g (m z a b f k)
          gfhE = mCong reflᶠ reflᶠ gE' fhE
          âE = ≅ᶠ-tr (coe≅ᶠ _ k)
                     (≅ᶠ-sym (≅ᶠ-tr (SPairᶠ (𝒞y Γ) (SC.Prefix.θW θ yl zero) (SC.Base.a θ yl) (SC.Prefix.ylW θ yl zero)
                                             (SC.Base.h θ yl) P) hE'))
          b̂E = ≅ᶠ-tr (coe≅ᶠ _ _)
                     (≅ᶠ-sym (≅ᶠ-tr (SPairᶠ (𝒞y (Γ ▷o)) (SC.Base.σa θ yl) (SC.Base.b θ yl) (SC.Prefix.ylW θ yl zero)
                                             (SC.Base.f θ yl · SC.Base.h θ yl) P) fhE))
          ĉE = ≅ᶠ-tr (coe≅ᶠ _ _)
                     (≅ᶠ-sym (≅ᶠ-tr (SPairᶠ (𝒞y (Γ ▷o ▷o)) (SC.Base.σb θ yl) (SC.Base.c θ yl) (SC.Prefix.ylW θ yl zero)
                                             (SC.Base.g θ yl · (SC.Base.f θ yl · SC.Base.h θ yl)) P) gfhE))
          gE = ≅ᶠ-sym (≅ᶠ-tr (coeK (SC.Base.g' θ yl) reflˢ P) gE')
          fE = ≅ᶠ-sym (≅ᶠ-tr (coeK (SC.Base.f' θ yl) reflˢ P) fE')
          ĝE = ≅ᶠ-tr (coe≅ᶠ _ refl) (≅ᶠ-sym (≅ᶠ-tr (coeK (SC.Base.ĝ θ yl) reflˢ P) (reflCong gfhE)))
          f̂E = ≅ᶠ-tr (coe≅ᶠ _ refl) (≅ᶠ-sym (≅ᶠ-tr (coeK (SC.Base.f̂ θ yl) reflˢ P) (reflCong fhE)))
      gE* : g ≅ᶠ snd (fst (fst (fst (⟦ κn zero ⟧S P))))
      gE* = sndΣ H m (fstΣ H m (fstΣ H m (fstΣ H m ptE₀)))
      fE* : f ≅ᶠ snd (fst (⟦ κn zero ⟧S P))
      fE* = sndΣ H m (fstΣ H m ptE₀)

    VE : (n : ℕᵉ) (X : Ty (Γ ▷W n)) (c : Tm Ξ (ΠW n X [ wk ]T)) (R⁺ : ⟦ Ξ ▷W suc n ⟧C)
         {Fv : ⟦ ΠW n X [ 𝒞p Γ ]T ⟧T (baseC H m n (⟦ κn n ⟧S R⁺))}
       → Fv ≅ᶠ ⟦ fC n X c ⟧t (baseW (suc n) R⁺ , snd (fst R⁺))
       → AppF H m n (⟦ κn n ⟧S R⁺) Fv ≡ᶠ ⟦ uC n X c ⟧t R⁺
    VE zero X c (((((((P₀ , a) , b) , c') , g) , f) , z) , k) {Fv} eF =
      ≅→≡ᶠ (≅ᶠ-tr (app2≅ (Fv a b c') (≅→≡ᶠ (≅ᶠ-sym BP.gE*)) (≅→≡ᶠ (≅ᶠ-sym BP.fE*)))
             (≅ᶠ-tr (≡→≅ᶠ (apᶠ (λ φ → φ a b c' g f) (≅→≡ᶠ eF)))
                    (≅ᶠ-tr (appCoe0 {Z = Ξ ▷o} {Γ' = Γ} X (symᶠ ⟦ nθ ⟧≈s) (P₀ , z) (⟦ c ⟧t P₀) a b c' g f)
                           (≅ᶠ-sym (coeK (uC zero X c) reflˢ BP.P)))))
      where module BP = BasePt X c P₀ a b c' g f z k
    VE (suc n) X c ((((R , x) , h₀) , z) , k') {Fv} eF =
      ≅→≡ᶠ (≅ᶠ-tr (≡→≅ᶠ (apᶠ (λ φ → φ x hs) (VE n (Πo (Π (hom oz (oso (fstW n))) X)) c ((R , z) , SP.k₀) eF)))
             (≅ᶠ-tr (appCoe {Z = Ξ ▷W suc n} {Γ' = Γ} n X (symᶠ ⟦ SC.NatK.natκ θ yl wk nθ n ⟧≈s)
                            ((R , z) , SP.k₀) (⟦ appL n wk c ⟧t R) x e₁)
                    (≅ᶠ-sym (coeK (uC (suc n) X c) reflˢ SP.P))))
      where
        module SP = StepPt n X c R x h₀ z k'
        hs = snd (fst (⟦ κn (suc n) ⟧S SP.P))
        hsE : hs ≅ᶠ h₀
        hsE = ≅ᶠ-tr (≅ᶠ-sym (sndΣ H m (fstΣ H m SP.ptE))) (coe≅ᶠ _ h₀)
        e₁ = ≅ᶠ-tr (coe≅ᶠ _ h₀) (≅ᶠ-sym hsE)

    -- (stage-β) The restriction's forward map, applied to a word: the
    -- translated cell at the word's new object, evaluated at the
    -- canonical substitution.
    SB : (n : ℕᵉ) (X : Ty (Γ ▷W n)) (c : Tm Ξ (ΠW n X [ wk ]T)) (R⁺ : ⟦ Ξ ▷W suc n ⟧C)
         (G : ⟦ Dom n X c ⟧T (baseW (suc n) R⁺))
         {Fv : ⟦ ΠW n X [ 𝒞p Γ ]T ⟧T (baseC H m n (⟦ κn n ⟧S R⁺))}
       → Fv ≅ᶠ ⟦ fC n X c ⟧t (baseW (suc n) R⁺ , snd (fst R⁺))
       → {v : ⟦ 𝒞T (ΠW n X) ⟧T (baseC H m n (⟦ κn n ⟧S R⁺) , Fv)} → v ≅ᶠ G (snd (fst R⁺))
       → AppW (suc n) R⁺ (fst (stage n X c (baseW (suc n) R⁺)) G) ≅ᶠ EvT H m n (⟦ κn n ⟧S R⁺) Fv v
    SB zero X c (((((((P₀ , a) , b) , c') , g) , f) , z) , k) G {Fv} eF {v} ev =
      ≅ᶠ-tr (coe≅ᶠ _ _) (EvT≅ zero BP.ptE₀ (≅ᶠ-sym eF) (≅ᶠ-sym ev))
      where module BP = BasePt X c P₀ a b c' g f z k
    SB (suc n) X c ((((R , x) , h₀) , z) , k') G {Fv} eF {v} ev =
      ≅ᶠ-tr (≡→≅ᶠ (apᶠ (λ φ → φ x h₀ z k') (ΠWmapβ n D₁ D₂ (λ R' → AL.LocalStep.res n X c R') R Ψ)))
       (≅ᶠ-tr (coe≅ᶠ _ _)
        (≅ᶠ-tr (ev1 SP.δ₁ (symᶠ (VE n X⁺ c ((R , z) , SP.k₀) eF)) (SB n X⁺ c ((R , z) , SP.k₀) G eF ev)
                    x (SP.LS.G.cô z SP.k₀ x k') (SP.LS.G.ch z SP.k₀ x h₀) (SP.LS.ĥ₀ x h₀ z k'))
               (EvT≅ (suc n) SP.ptE (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ))))
      where
        module SP = StepPt n X c R x h₀ z k'
        X⁺ : Ty (Γ ▷W n)
        X⁺ = Πo (Π (hom oz (oso (fstW n))) X)
        D₁ D₂ : Ty (Ξ ▷W n)
        D₁ = Πo (Π (hom oz (oso (fstW n))) (𝒞T X⁺ [ κn n , uC n X⁺ c ]T))
        D₂ = Πo (Π (hom oz (oso (fstW n))) (Πo (Π (hom oz (oso (fstW (suc n)))) (𝒞T X [ κn (suc n) , uC (suc n) X c ]T))))
        Ψ : ⟦ ΠW n D₁ ⟧T (baseW n R)
        Ψ = fst (stage n X⁺ c (baseW n R)) G

    ----------------------------------------------------------------------
    -- The computation rule of the J-extension, at the canonical points.

    open Next L using (Ξ' ; s ; K' ; B' ; ns ; f ; b ; Pk ; tk ; ι' ; ν₀ ; ĉ ; κ)
    module CPL = CP.AtLevel L

    Qθ : (γ₁ : ⟦ Γ ⟧C) (a₁ : ⟦ ΠW mL B ⟧T γ₁) (y : Ob)
       → ⟦ ΠW mL B ⟧T γ₁ ≡ᶠ ⟦ ΠW mL B ⟧T (⟦ 𝒞p Γ ⟧S (⟦ θ ⟧S ((γ₁ , a₁) , y)))
    Qθ γ₁ a₁ y = hap ⟦ []sq (sym≈s nθ) ⟧≈ ((γ₁ , a₁) , y)

    QF : (γ₁ : ⟦ Γ ⟧C) (a₁ : ⟦ ΠW mL B ⟧T γ₁) (a₁' : ⟦ K' ⟧T (γ₁ , a₁)) (y : Ob)
       → ⟦ ΠW mL B ⟧T γ₁ ≡ᶠ ⟦ ΠW mL B ⟧T (⟦ 𝒞p Γ ⟧S (⟦ θ ⟧S ((γ₁ , a₁) , y)))
    QF γ₁ a₁ a₁' y = hap ⟦ []sq (sym≈s ns) ⟧≈ (((γ₁ , a₁) , a₁') , y)

    ĉv : (γ₁ : ⟦ Γ ⟧C) (a₁ : ⟦ ΠW mL B ⟧T γ₁) (a₁' : ⟦ K' ⟧T (γ₁ , a₁)) (y : Ob)
       → ⟦ 𝒞T (ΠW mL B) ⟧T (⟦ θ ⟧S ((γ₁ , a₁) , y) , coeᶠ (QF γ₁ a₁ a₁' y) a₁)
    ĉv γ₁ a₁ a₁' y = ⟦ ĉ ⟧t (((γ₁ , a₁) , a₁') , y)

    -- The J-extension, moved into the restriction's domain.
    ĉD : (γ₁ : ⟦ Γ ⟧C) (a₁ : ⟦ ΠW mL B ⟧T γ₁) (a₁' : ⟦ K' ⟧T (γ₁ , a₁)) → ⟦ Dom mL B vz ⟧T (γ₁ , a₁)
    ĉD γ₁ a₁ a₁' y = coeᶠ (apᶠ (λ v → ⟦ 𝒞T (ΠW mL B) ⟧T (⟦ θ ⟧S ((γ₁ , a₁) , y) , v))
                               (coe-irrᶠ (QF γ₁ a₁ a₁' y) (Qθ γ₁ a₁ y) a₁))
                          (ĉv γ₁ a₁ a₁' y)

    -- The base world, read through θ.
    eyz : (P₀ : ⟦ Ξ ⟧C) (z : Ob) → ⟦ 𝒞y Γ ⟧o (⟦ θ ⟧S (P₀ , z)) ≡ᶠ z
    eyz P₀ z = trᶠ (hapd (oL (𝒞y Γ) θ) (P₀ , z)) (apˢᶠ (λ o → ⟦ o ⟧o (P₀ , z)) yl)

    -- The point of the chain's base over a word, with a₁' (the rebase).
    module Pt (R : ⟦ Ξ ▷W mL ⟧C) (z : Ob) (k : H z (⟦ fstW mL ⟧o R)) (a₁' : ⟦ K' ⟧T (baseW mL R)) where
      P₀ : ⟦ Ξ ⟧C
      P₀ = baseW mL R
      R⁺ : ⟦ Ξ ▷W suc mL ⟧C
      R⁺ = (R , z) , k
      P' : ⟦ Ξ' ▷o ⟧C
      P' = (P₀ , a₁') , z
      Wb : ⟦ Y b ▷W mL ⟧C
      Wb = rebaseW mL R P'
      eWb : ⟦ SC.wkW mL ⟧S Wb ≡ᶠ P'
      eWb = trᶠ (wkWsem mL Wb) (baseReb mL R P')
      eY : z ≡ᶠ ⟦ 𝒞y Γ [ θ ∘ s ]o [ SC.wkW mL ]o ⟧o Wb
      eY = trᶠ (symᶠ (eyz P₀ z))
               (trᶠ (apᶠ (λ q → ⟦ 𝒞y Γ ⟧o (⟦ θ ∘ s ⟧S q)) (symᶠ eWb))
                    (trᶠ (hapd (oL (𝒞y Γ) (θ ∘ s)) (⟦ SC.wkW mL ⟧S Wb)) (hapd (oL (𝒞y Γ [ θ ∘ s ]o) (SC.wkW mL)) Wb)))
      kk : H (⟦ 𝒞y Γ [ θ ∘ s ]o [ SC.wkW mL ]o ⟧o Wb) (⟦ fstW mL ⟧o Wb)
      kk = coeᶠ (ap₂H eY (symᶠ (fstReb mL R P'))) k
        where
          ap₂H : {x x' y y' : Ob} → x ≡ᶠ x' → y ≡ᶠ y' → H x y ≡ᶠ H x' y'
          ap₂H reflᶠ reflᶠ = reflᶠ
      p : ⟦ CPL.J.Ψ₀ ⟧C
      p = Wb , kk
      -- The word of p is R⁺.
      Fa : ⟦ ν₀ ⟧S p ≡ᶠ R⁺
      Fa = pairᶠ (pairᶠ (trᶠ (liftReb mL Pk R P') (rebSelf mL R))
                        (≡→≅ᶠ (trᶠ (symᶠ (hapd (oL (𝒞y Γ [ θ ∘ s ]o [ SC.wkW mL ]o) wk) p)) (symᶠ eY))))
                 (≅ᶠ-tr (coe≅ᶠ _ _) (≅ᶠ-tr (coe≅ᶠ _ _) (coe≅ᶠ _ k)))
      -- The telescope's base is ((P₀ , a₁') , z).
      Q : ⟦ Y (PBW mL b) ⟧C
      Q = ⟦ CPL.ψ ⟧S p
      bT : baseT H m mL b Q ≡ᶠ P'
      bT = trᶠ (baseTLift b CPL.χ₀ mL (κ ∘ ν₀) CPL.cψ p) eWb
      -- The chain.
      G₀ : ⟦ Dom mL B vz ⟧T P₀
      G₀ = ĉD (fst P₀) (snd P₀) a₁'
      Fv : ⟦ ΠW mL B [ 𝒞p Γ ]T ⟧T (baseC H m mL (⟦ κ ⟧S R⁺))
      Fv = coeᶠ (apᶠ ⟦ ΠW mL B [ 𝒞p Γ ]T ⟧T (symᶠ (bκ mL R⁺))) (⟦ fC mL B vz ⟧t (P₀ , z))
      v : ⟦ 𝒞T (ΠW mL B) ⟧T (baseC H m mL (⟦ κ ⟧S R⁺) , Fv)
      v = coeᶠ (apᶠ ⟦ 𝒞T (ΠW mL B) ⟧T (pairᶠ (symᶠ (bκ mL R⁺)) (≅ᶠ-sym (coe≅ᶠ _ _)))) (G₀ z)
      Rest : Ty (Y (PBW mL b))
      Rest = 𝒞T B [ ρ (PBW mL b) , appPB mL b B f ]T
      G' : ⟦ ΠPBW mL b Rest ⟧T (baseT H m mL b Q)
      G' = coeᶠ (hap ⟦ TPB mL b B f ⟧≈ (baseT H m mL b Q)) (⟦ ĉ ⟧t (baseT H m mL b Q))
      eδ : ⟦ κ ⟧S R⁺ ≡ᶠ ⟦ ρ (PBW mL b) ⟧S Q
      eδ = trᶠ (apᶠ ⟦ κ ⟧S (symᶠ Fa)) (symᶠ (hapd ⟦ CPL.F1 ⟧≈s p))
      eFt : Fv ≅ᶠ ⟦ f ⟧t (baseT H m mL b Q)
      eFt = ≅ᶠ-tr (coe≅ᶠ _ _) (≅ᶠ-tr (coe≅ᶠ _ (snd P₀)) (≅ᶠ-sym (≅ᶠ-tr (apdᶠ ⟦ f ⟧t bT) (coe≅ᶠ _ (snd P₀)))))
      vG : v ≅ᶠ G'
      vG = ≅ᶠ-tr (coe≅ᶠ _ _) (≅ᶠ-tr (coe≅ᶠ _ _) (≅ᶠ-tr (≅ᶠ-sym (apdᶠ ⟦ ĉ ⟧t bT)) (≅ᶠ-sym (coe≅ᶠ _ _))))
      Gk : ⟦ K' ⟧T (baseW (suc mL) (⟦ ν₀ ⟧S p))
      Gk = coeᶠ (apᶠ ⟦ K' ⟧T (apᶠ (baseW (suc mL)) (symᶠ Fa))) a₁'
      eGk : Gk ≅ᶠ ⟦ tk ⟧t (baseW (suc mL) (⟦ ι' ⟧S p))
      eGk = ≅ᶠ-tr (coe≅ᶠ _ a₁') (≅ᶠ-sym (≅ᶠ-tr (apdᶠ ⟦ tk ⟧t (baseReb mL R P')) (coe≅ᶠ _ a₁')))

      chain : AppW (suc mL) R⁺ (fst (restrict P₀) G₀) ≅ᶠ AppW (suc mL) R⁺ a₁'
      chain = ≅ᶠ-tr (SB mL B vz R⁺ G₀ (coe≅ᶠ _ _) (coe≅ᶠ _ _))
              (≅ᶠ-tr (π₂ (tpb H m mL b B f Rest refl≈ Q (⟦ κ ⟧S R⁺) eδ eFt v G' vG))
              (≅ᶠ-tr (JβSem H m L p)
              (≅ᶠ-tr (appLsem (suc mL) Pk tk (⟦ ι' ⟧S p) eGk)
                     (AppW≅ (suc mL) Fa (coe≅ᶠ _ a₁')))))

      pw : AppW (suc mL) R⁺ (fst (restrict P₀) G₀) ≡ AppW (suc mL) R⁺ a₁'
      pw = ≡ᶠ→≡ (≅→≡ᶠ chain)

    hyp : (P : ⟦ Ξ ⟧C) (a₁' : ⟦ K' ⟧T P) (R⁺ : ⟦ Ξ ▷W suc mL ⟧C) (q : baseW (suc mL) R⁺ ≡ᶠ P)
        → AppW (suc mL) R⁺ (coeᶠ (apᶠ ⟦ K' ⟧T (symᶠ q)) (fst (restrict P) (ĉD (fst P) (snd P) a₁')))
          ≡ AppW (suc mL) R⁺ (coeᶠ (apᶠ ⟦ K' ⟧T (symᶠ q)) a₁')
    hyp .(baseW mL R) a₁' ((R , z) , k) reflᶠ = Pt.pw R z k a₁'

    -- (Jβ): the restriction sends the J-extension to the cell it extends.
    JβR : (γ₁ : ⟦ Γ ⟧C) (a₁ : ⟦ ΠW mL B ⟧T γ₁) (a₁' : ⟦ K' ⟧T (γ₁ , a₁))
        → fst (restrict (γ₁ , a₁)) (ĉD γ₁ a₁ a₁') ≡ a₁'
    JβR γ₁ a₁ a₁' = ΠWext (suc mL) B' (γ₁ , a₁) _ _ (hyp (γ₁ , a₁) a₁')
