{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- The three given triangles of a state step from level to level as one path,
-- and what is computed from them follows along that path.
--
-- These are general lemmas, for both chains.  The state's lower-data path
-- and its base reading are such computed data.
--
--   Trip        the three given triangles of a state over their varying
--               edges, as one record TT: the apex edge κ, the edges e₂, e₃
--               of the base triangle tc, the edges l₂, l₃ of the face
--               {0,2,3}, and the apex triangles a₂, a₃;
--     path      the triangles' step, from the apex faces' steps (tr3) and
--               the base triangle carried along its edges' paths
--               (TopParts.Relocation.trTri: Tower.State.StepAt.trc);
--     path-low  a function of l₂, l₃ along the step (lp: the state's
--               lower-data path is the lower data along the step,
--               reversed);
--     path-tc   a function of the base triangle along the step is
--               CoherenceState.Step15.trTri-irr;
--   QF.qf       two projections of the given wedge's horn, along two paths
--               of a base with contractible fibres, differ by the horn
--               along the step as soon as the base paths do (qf).
------------------------------------------------------------------------

module Cayley.Comparison.Cube.Horns.Step28 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.Naturality.Triangles.Generic using (Tri)
open import Cayley.Comparison.Naturality.TopParts.Relocation using (trTri)
open import Cayley.Comparison.Cube.TowerState.Step01 using (contr-paths)
open import Cayley.Comparison.Cube.GivenWedges.Step01 using (tr3)
open import Cayley.Comparison.Cube.CoherenceState.Step03 using (ap2)
import Cayley.Comparison.Cube.CoherenceState.Step15 as TW2

------------------------------------------------------------------------
-- The three given triangles, and their step.

module Trip {K L₂ L₃ A₁ A₂ A₃ : Set} {R₁₂ : A₁ → A₂ → Set} {R₂₃ : A₂ → A₃ → Set} {R₁₃ : A₁ → A₃ → Set}
            (Tc : Tri R₁₂ R₂₃ R₁₃) (v₁ : A₁) (v₂ : A₂) (v₃ : A₃) (r₂₃ : R₂₃ v₂ v₃)
            (T₂ : K → R₁₂ v₁ v₂ → L₂ → Set) (T₃ : K → R₁₃ v₁ v₃ → L₃ → Set) where

  record TT : Set where
    constructor tt₃
    field
      {κ} : K
      {e₂} : R₁₂ v₁ v₂
      {e₃} : R₁₃ v₁ v₃
      {l₂} : L₂
      {l₃} : L₃
      a₂ : T₂ κ e₂ l₂
      a₃ : T₃ κ e₃ l₃
      tc : Tc v₁ v₂ v₃ e₂ r₂₃ e₃

  path : {κ' κ : K} {e₂' e₂ : R₁₂ v₁ v₂} {e₃' e₃ : R₁₃ v₁ v₃} {l₂' l₂ : L₂} {l₃' l₃ : L₃}
         {t₂' : T₂ κ' e₂' l₂'} {t₂ : T₂ κ e₂ l₂} {t₃' : T₃ κ' e₃' l₃'} {t₃ : T₃ κ e₃ l₃}
         (a : κ' ≡ κ) (b₂ : e₂' ≡ e₂) (c₂ : l₂' ≡ l₂) (b₃ : e₃' ≡ e₃) (c₃ : l₃' ≡ l₃)
         (s₂ : tr3 T₂ a b₂ c₂ t₂' ≡ t₂) (s₃ : tr3 T₃ a b₃ c₃ t₃' ≡ t₃)
         (p₂ : e₂ ≡ e₂') (p₃ : e₃ ≡ e₃') (h₂ : b₂ ≡ sym p₂) (h₃ : b₃ ≡ sym p₃)
         (x : Tc v₁ v₂ v₃ e₂ r₂₃ e₃)
       → tt₃ t₂' t₃' (trTri Tc p₂ p₃ x) ≡ tt₃ t₂ t₃ x
  path refl _ refl _ refl refl refl refl refl refl refl x = refl

  path-low : {B : Set} (f : L₂ → L₃ → B)
         {κ' κ : K} {e₂' e₂ : R₁₂ v₁ v₂} {e₃' e₃ : R₁₃ v₁ v₃} {l₂' l₂ : L₂} {l₃' l₃ : L₃}
         {t₂' : T₂ κ' e₂' l₂'} {t₂ : T₂ κ e₂ l₂} {t₃' : T₃ κ' e₃' l₃'} {t₃ : T₃ κ e₃ l₃}
         (a : κ' ≡ κ) (b₂ : e₂' ≡ e₂) (c₂ : l₂' ≡ l₂) (b₃ : e₃' ≡ e₃) (c₃ : l₃' ≡ l₃)
         (s₂ : tr3 T₂ a b₂ c₂ t₂' ≡ t₂) (s₃ : tr3 T₃ a b₃ c₃ t₃' ≡ t₃)
         (p₂ : e₂ ≡ e₂') (p₃ : e₃ ≡ e₃') (h₂ : b₂ ≡ sym p₂) (h₃ : b₃ ≡ sym p₃)
         (x : Tc v₁ v₂ v₃ e₂ r₂₃ e₃)
         (q₂ : l₂ ≡ l₂') (q₃ : l₃ ≡ l₃') → c₂ ≡ sym q₂ → c₃ ≡ sym q₃
       → ap2 f q₂ q₃ ≡ sym (ap (λ t → f (TT.l₂ t) (TT.l₃ t)) (path a b₂ c₂ b₃ c₃ s₂ s₃ p₂ p₃ h₂ h₃ x))
  path-low f refl _ _ _ _ refl refl refl refl refl refl x refl refl refl refl = refl

  path-tc : {R : Set} (rd : {x₁₂ : R₁₂ v₁ v₂} {x₁₃ : R₁₃ v₁ v₃} → Tc v₁ v₂ v₃ x₁₂ r₂₃ x₁₃ → R)
         {κ' κ : K} {e₂' e₂ : R₁₂ v₁ v₂} {e₃' e₃ : R₁₃ v₁ v₃} {l₂' l₂ : L₂} {l₃' l₃ : L₃}
         {t₂' : T₂ κ' e₂' l₂'} {t₂ : T₂ κ e₂ l₂} {t₃' : T₃ κ' e₃' l₃'} {t₃ : T₃ κ e₃ l₃}
         (a : κ' ≡ κ) (b₂ : e₂' ≡ e₂) (c₂ : l₂' ≡ l₂) (b₃ : e₃' ≡ e₃) (c₃ : l₃' ≡ l₃)
         (s₂ : tr3 T₂ a b₂ c₂ t₂' ≡ t₂) (s₃ : tr3 T₃ a b₃ c₃ t₃' ≡ t₃)
         (p₂ : e₂ ≡ e₂') (p₃ : e₃ ≡ e₃') (h₂ : b₂ ≡ sym p₂) (h₃ : b₃ ≡ sym p₃)
         (x : Tc v₁ v₂ v₃ e₂ r₂₃ e₃)
       → ap (λ t → rd (TT.tc t)) (path a b₂ c₂ b₃ c₃ s₂ s₃ p₂ p₃ h₂ h₃ x) ≡ TW2.trTri-irr Tc rd p₂ p₃ x
  path-tc rd refl _ refl _ refl refl refl refl refl refl refl x = refl

------------------------------------------------------------------------
-- The horn's projection along two paths of the base.

module QF {Fb : Set} {Wd : Fb → Set} (Wc : (b : Fb) → isContr (Wd b)) {Hc : Set} (hw : Σ Fb Wd → Hc)
          {T : Set} (bw : T → Σ Fb Wd) where

  Σ-uniq : {u v : Σ Fb Wd} (p q : fst u ≡ fst v) (a : tr Wd p (snd u) ≡ snd v) (b : tr Wd q (snd u) ≡ snd v)
         → p ≡ q → Σ-path {B = Wd} {u = u} {v = v} p a ≡ Σ-path q b
  Σ-uniq {v = v} p .p a b refl = ap (Σ-path p) (contr-paths (Wc (fst v)) a b)

  qf : {h : Hc} {u : Σ Fb Wd} (c : h ≡ hw u) {t₀ t₁ : T} (P : t₀ ≡ t₁)
       (st : fst u ≡ fst (bw t₀)) (wS : tr Wd st (snd u) ≡ snd (bw t₀))
       (irr : fst (bw t₀) ≡ fst (bw t₁)) (rf : fst u ≡ fst (bw t₀)) (wF : tr Wd (sym (sym irr ∙ sym rf)) (snd u) ≡ snd (bw t₁))
     → rf ≡ st → ap (λ t → fst (bw t)) P ≡ irr
     → c ∙ ap hw (Σ-path {B = Wd} {u = u} {v = bw t₁} (sym (sym irr ∙ sym rf)) wF)
       ≡ (c ∙ ap hw (Σ-path {B = Wd} {u = u} {v = bw t₀} st wS)) ∙ ap (λ t → hw (bw t)) P
  qf c refl st wS _ .st wF refl refl =
      ap (λ q → c ∙ ap hw q) (Σ-uniq (sym (sym st)) st wF wS (ss st))
    ∙ sym (∙-unitʳ _)
    where
      ss : {A : Set} {x y : A} (q : x ≡ y) → sym (sym q) ≡ q
      ss refl = refl
