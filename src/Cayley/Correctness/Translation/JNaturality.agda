{-# OPTIONS --two-level --without-K #-}

------------------------------------------------------------------------
-- The translated eliminator J is natural: it commutes with the translations
-- of substitutions.
--
-- This is the clause of the translation for the conversion JN, which moves J
-- along a morphism of based path spaces.
--
--   * IdVLift2: the translated IdV type along a lift, with a conversion of
--     the translated type (generalising IdVLift of
--     Translation.TypeNaturality).
--   * JTNat: JTr.JT is natural along the lift Lz of a substitution ρ to the
--     translated based path spaces.  Through the exchange, JT is J on the
--     based path space at a₀, applied; along Lz it is J along the morphism
--     κ of based path spaces (JNM.Jκ, the rule JN in the target), whose base
--     case is again J along the inner morphism (Jκ again), at â.
--   * JNC.JNG: the clause.  The translated substitution of the source
--     morphism, its parts, and every term the clause's goal shares with
--     the statement are left to the goal; the facts about them are trailing
--     hypotheses, proved in the clause by the small facts at the end of this
--     module (hvP, hY, hX, hP1, hP2), stated over constructors so that
--     unification only assigns.
------------------------------------------------------------------------

module Cayley.Correctness.Translation.JNaturality where

open import Agda.Primitive
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
open import Agda.Builtin.Unit
open import Cayley.Correctness.Syntax.Base
open Syntax
open import Cayley.Correctness.Syntax.Conversions
open import Cayley.Correctness.Translation.Generic
open import Cayley.Correctness.Translation.ConversionLemmas
open import Cayley.Correctness.Translation.Kernel
open import Cayley.Correctness.Translation.Lambda
open import Cayley.Correctness.Translation.JBeta

------------------------------------------------------------------------
-- The translated IdV type along a lift, with a conversion of the
-- translated type (IdVLift has T₀' = T₀ [ ρ ↑ ∘ cc e ]).

module IdVLift2 {X Y : Con} {A₀ : Ty X} (T₀ : Ty (X ▷ A₀)) (a₀ : Tm X A₀) (â : Tm X (T₀ [ ⟨ a₀ ⟩ ]T))
                (ρ : Sub Y X) {B₀ : Ty Y} (e : B₀ ≈ A₀ [ ρ ]T) (T₀' : Ty (Y ▷ B₀)) (eT : T₀' ≈ T₀ [ ρ ↑ ∘ cc e ]T)
                (b₀ : Tm Y B₀) (b̂ : Tm Y (T₀' [ ⟨ b₀ ⟩ ]T))
                (pb : b₀ ≅ a₀ [ ρ ]t) (pb̂ : b̂ ≅ â [ ρ ]t) where

  module M₁ = IdVTr T₀ a₀ â
  module M₂ = IdVTr T₀' b₀ b̂

  L : Sub (Y ▷ B₀) (X ▷ A₀)
  L = ρ ↑ ∘ cc e

  Lρ : Sub M₂.X' M₁.X'
  Lρ = L ↑ ∘ cc eT

  S1 : ρ ∘ M₂.w2 ≈s M₁.w2 ∘ Lρ
  S1 = sym≈s (∘∘ ∙s ∘C refl≈s wkL ∙s sym≈s ∘∘ ∙s ∘C wkL refl≈s ∙s ∘∘)

  eA : B₀ [ M₂.w2 ]T ≈ A₀ [ M₁.w2 ]T [ Lρ ]T
  eA = tr≈ ([]≈ e) (tr≈ [∘] (tr≈ ([≈s] S1) (sym≈ [∘])))

  es : coe eA M₂.s₁ ≈t M₁.s₁ [ Lρ ]t
  es = ≅→≈t (≅coe ≅∙ ≅[] pb ≅∙ ≅[∘] ≅∙ ≅[≈s] S1 ≅∙ ≅sym ≅[∘])

  et : coe eA M₂.t₁ ≈t M₁.t₁ [ Lρ ]t
  et = ≅→≈t (≅coe ≅∙ ≅coe ≅∙ ≅sym (≅[] ≅coe ≅∙ ≅[∘] ≅∙ ≅[≈s] wkL ≅∙ ≅sym ≅[∘] ≅∙ ≅[] (vzL ≅∙ ≅coe)))

  eTT : M₂.T₁ ≈ M₁.T₁ [ Lρ ↑ ∘ cc eA ]T
  eTT = tr≈ ([]≈ eT) (tr≈ [∘] (tr≈ ([≈s] Q) (sym≈ [∘])))
    where
      Q : L ∘ (M₂.w2 ↑) ≈s (M₁.w2 ↑) ∘ (Lρ ↑ ∘ cc eA)
      Q = ≈sV (sym≈s ∘∘ ∙s ∘C wkL refl≈s ∙s ∘∘ ∙s ∘C refl≈s wk∘↑
               ∙s sym≈s (sym≈s ∘∘ ∙s ∘C wk∘↑ refl≈s ∙s ∘∘ ∙s ∘C refl≈s wkL ∙s sym≈s ∘∘
                         ∙s ∘C (sym≈s S1) refl≈s ∙s ∘∘))
              (≅sym ≅[∘] ≅∙ ≅[] (vzL ≅∙ ≅coe) ≅∙ ≅vz↑ ≅∙ ≅sym (≅sym ≅[∘] ≅∙ ≅[] ≅vz↑ ≅∙ vzL ≅∙ ≅coe))

  pŝ : M₂.ŝ₁ ≅ M₁.ŝ₁ [ Lρ ]t
  pŝ = ≅coe ≅∙ ≅[] pb̂ ≅∙ ≅[∘] ≅∙ ≅[≈s] S1 ≅∙ ≅sym ≅[∘] ≅∙ ≅sym (≅[] ≅coe)

  pt̂ : M₂.t̂₁ ≅ M₁.t̂₁ [ Lρ ]t
  pt̂ = ≅coe ≅∙ ≅sym (≅[] ≅coe ≅∙ vzL ≅∙ ≅coe)

  module N = IdTrN Lρ M₁.T₁ M₁.s₁ M₁.t₁ M₁.ŝ₁ M₁.t̂₁ M₂.T₁ M₂.s₁ M₂.t₁ M₂.ŝ₁ M₂.t̂₁ eA es et eTT pŝ pt̂

  tr : {K₁ : Ty M₁.X'} (EV₁ : K₁ ≈ IdV A₀ a₀ [ wk ]T) {K₂ K₂' : Ty M₂.X'} (eK : K₂ ≈ K₁ [ Lρ ]T)
       (EV₂ : K₂' ≈ IdV B₀ b₀ [ wk ]T) (d : K₂ ≈ K₂')
     → M₁.IdVT [ cc EV₁ ]T [ Lρ ↑ ∘ cc eK ]T ≈ M₂.IdVT [ cc EV₂ ]T [ cc d ]T
  tr EV₁ eK EV₂ d =
    tr≈ [∘]₃ (tr≈ ([≈s] Sq) (sym≈ (tr≈ ([]≈ ([]≈ ([]≈ N.nat))) (tr≈ [∘] (tr≈ [∘] [∘])))))
    where
      Sq = ≈sV (wkcc ∙s wkcc ∙s wkL
                ∙s sym≈s (sym≈s ∘∘ ∙s ∘C wk∘, refl≈s ∙s ∘∘ ∙s ∘C refl≈s (wkcc ∙s wkcc ∙s wk∘,)))
               (vzcc∘ ≅∙ vzcc∘ ≅∙ vzL ≅∙ ≅coe
                ≅∙ ≅sym (≅sym ≅[∘] ≅∙ ≅[] (≅vz ≅∙ ≅coe) ≅∙ vzcc∘ ≅∙ vzcc∘ ≅∙ ≅vzcc))

  -- The based path type along the lift.
  IdVL : IdV B₀ b₀ ≈ IdV A₀ a₀ [ L ]T
  IdVL = tr≈ IdVη (tr≈ (IdC eW (≅→≈t (≅coe ≅∙ ≅[] pb ≅∙ ≅[∘] ≅∙ ≅[≈s] (sym≈s wkL)))
                            (≅→≈t (≅coe ≅∙ ≅sym (≅coe ≅∙ vzL ≅∙ ≅coe))))
                       (sym≈ IdV[]))
    where
      eW : B₀ [ wk ]T ≈ A₀ [ wk ∘ L ]T
      eW = tr≈ ([]≈ e) (tr≈ [∘] ([≈s] (sym≈s wkL)))

------------------------------------------------------------------------
-- Generic pieces.

-- IdV along a lift.
IdVLg : {X Y : Con} {A : Ty X} {a : Tm X A} (ρ : Sub Y X) {B : Ty Y} (e : B ≈ A [ ρ ]T) {b : Tm Y B}
      → b ≅ a [ ρ ]t → IdV B b ≈ IdV A a [ ρ ↑ ∘ cc e ]T
IdVLg ρ e pb = tr≈ IdVη (tr≈ (IdC eW (≅→≈t (≅coe ≅∙ ≅[] pb ≅∙ ≅[∘] ≅∙ ≅[≈s] (sym≈s wkL)))
                                   (≅→≈t (≅coe ≅∙ ≅sym (≅coe ≅∙ vzL ≅∙ ≅coe))))
                              (sym≈ IdV[]))
  where
    eW = tr≈ ([]≈ e) (tr≈ [∘] ([≈s] (sym≈s wkL)))

-- ΠΠ along a lift.
ΠΠSub : {Γ Δ : Con} (ρ : Sub Δ Γ) {A : Ty Γ} {C : Ty (Γ ▷ A)} {D : Ty (Γ ▷ A ▷ C)}
        {A' : Ty Δ} (eA : A' ≈ A [ ρ ]T) {C' : Ty (Δ ▷ A')} (eC : C' ≈ C [ ρ ↑ ∘ cc eA ]T)
        {D' : Ty (Δ ▷ A' ▷ C')} (eD : D' ≈ D [ (ρ ↑ ∘ cc eA) ↑ ∘ cc eC ]T)
      → Π A' (Π C' D') ≈ Π A (Π C D) [ ρ ]T
ΠΠSub ρ {C = C} {D} eA eC eD =
  tr≈ (ΠC eA (tr≈ (ΠC d₂ e₂) (sym≈ Π[]))) (sym≈ (tr≈ Π[] (ΠC₂ Π[])))
  where
    d₂ = tr≈ eC (sym≈ [∘])
    SQ : (ρ ↑ ∘ cc eA) ↑ ∘ cc eC ≈s ((ρ ↑) ↑ ∘ cc eA ↑) ∘ cc d₂
    SQ = ≈sV (wkL ∙s sym≈s (sym≈s ∘∘ ∙s ∘C (sym≈s ∘∘ ∙s ∘C wk∘↑ refl≈s ∙s ∘∘ ∙s ∘C refl≈s wk∘↑ ∙s sym≈s ∘∘) refl≈s
                             ∙s ∘∘ ∙s ∘C refl≈s wk∘,))
             (vzL ≅∙ ≅coe ≅∙ ≅sym (≅sym ≅[∘] ≅∙ ≅[] (≅sym ≅[∘] ≅∙ ≅[] ≅vz↑ ≅∙ ≅vz↑) ≅∙ ≅vzcc))
    e₂ = tr≈ eD (tr≈ ([≈s] SQ) (sym≈ (tr≈ ([]≈ [∘]) [∘])))

------------------------------------------------------------------------
-- Naturality of JT along a lift of ρ.

module JTNat {X Y : Con} {A₀ : Ty X} (T₀ : Ty (X ▷ A₀)) (a₀ : Tm X A₀) (â : Tm X (T₀ [ ⟨ a₀ ⟩ ]T))
             {Q : Ty (X ▷ A₀ ▷ T₀)} (E : Q ≈ IdV A₀ a₀ [ wk ]T)
             (rq : Tm X (Q [ ⟨ a₀ ⟩ , â ]T)) (prq : rq ≅ rfl a₀)
             (ρ : Sub Y X) {B₀ : Ty Y} (e : B₀ ≈ A₀ [ ρ ]T) (T₀' : Ty (Y ▷ B₀)) (eT : T₀' ≈ T₀ [ ρ ↑ ∘ cc e ]T)
             (b₀ : Tm Y B₀) (b̂ : Tm Y (T₀' [ ⟨ b₀ ⟩ ]T)) (pb : b₀ ≅ a₀ [ ρ ]t) (pb̂ : b̂ ≅ â [ ρ ]t)
             {Q' : Ty (Y ▷ B₀ ▷ T₀')} (E' : Q' ≈ IdV B₀ b₀ [ wk ]T)
             (rq' : Tm Y (Q' [ ⟨ b₀ ⟩ , b̂ ]T)) (prq' : rq' ≅ rfl b₀) where

  module L₁ = IdVLift2 T₀ a₀ â ρ e T₀' eT b₀ b̂ pb pb̂
  module J₁ = JTr T₀ a₀ â E rq prq
  module J₂ = JTr T₀' b₀ b̂ E' rq' prq'
  module B₁ = JTβ T₀ a₀ â E rq prq
  module B₂ = JTβ T₀' b₀ b̂ E' rq' prq'
  module K = JNM ρ a₀ b₀ e (≅→≈t (≅coe ≅∙ pb))

  L = L₁.L
  ρ₂ = L₁.Lρ

  -- The lift of ρ to the translated based path spaces.
  eQ : Q' ≈ Q [ ρ₂ ]T
  eQ = tr≈ E' (tr≈ ([]≈ L₁.IdVL) (tr≈ [∘] (tr≈ ([≈s] (sym≈s wkL)) (tr≈ (sym≈ [∘]) (sym≈ ([]≈ E))))))

  ρ₃ : Sub (L₁.M₂.X' ▷ Q') (L₁.M₁.X' ▷ Q)
  ρ₃ = ρ₂ ↑ ∘ cc eQ

  eQ̂ : J₂.Q̂ ≈ J₁.Q̂ [ ρ₃ ]T
  eQ̂ = sym≈ (tr≈ (L₁.tr E eQ E' refl≈) (tr≈ ([≈s] cc-id) [id]))

  Lz : Sub J₂.Z J₁.Z
  Lz = ρ₃ ↑ ∘ cc eQ̂

  -- The lift on the exchanged side.
  Lκ : L ∘ wk ≈s K.κ₁
  Lκ = ≈sV (sym≈s ∘∘ ∙s ∘C wkL refl≈s ∙s ∘∘ ∙s sym≈s wk∘,)
           (≅sym ≅[∘] ≅∙ ≅[] (vzL ≅∙ ≅coe) ≅∙ ≅sym (≅vz ≅∙ ≅coe))

  g₁ : T₀' [ wk ]T ≈ T₀ [ wk ]T [ K.κ ]T
  g₁ = tr≈ ([]≈ eT) (tr≈ [∘] (tr≈ ([≈s] (Lκ ∙s sym≈s wk∘,)) (sym≈ [∘])))

  κ' : Sub (J₂.V ▷ T₀' [ wk ]T) (J₁.V ▷ T₀ [ wk ]T)
  κ' = K.κ ↑ ∘ cc g₁

  E2b : wk ↑ ∘ κ' ≈s ρ₂ ∘ wk ↑
  E2b = ≈sV ((sym≈s ∘∘ ∙s ∘C wk∘↑ refl≈s ∙s ∘∘ ∙s ∘C refl≈s wkL ∙s sym≈s ∘∘ ∙s ∘C wk∘, refl≈s)
             ∙s sym≈s (sym≈s ∘∘ ∙s ∘C wkL refl≈s ∙s ∘∘ ∙s ∘C refl≈s wk∘↑ ∙s sym≈s ∘∘ ∙s ∘C Lκ refl≈s))
            (≅sym ≅[∘] ≅∙ ≅[] ≅vz↑ ≅∙ vzL ≅∙ ≅coe ≅∙ ≅sym (≅sym ≅[∘] ≅∙ ≅[] (vzL ≅∙ ≅coe) ≅∙ ≅vz↑))

  E2a : J₁.ex₄ ∘ κ' ≈s ρ₃ ∘ J₂.ex₄
  E2a = ≈sV (sym≈s ∘∘ ∙s ∘C wk∘, refl≈s ∙s E2b
             ∙s sym≈s (sym≈s ∘∘ ∙s ∘C wkL refl≈s ∙s ∘∘ ∙s ∘C refl≈s wk∘,))
            (≅sym ≅[∘] ≅∙ ≅[] (≅vz ≅∙ ≅coe) ≅∙ ≅[∘] ≅∙ ≅[≈s] wkL ≅∙ ≅sym ≅[∘] ≅∙ ≅[] (≅vz ≅∙ ≅coe)
             ≅∙ ≅sym (≅sym ≅[∘] ≅∙ ≅[] (vzL ≅∙ ≅coe) ≅∙ ≅vz ≅∙ ≅coe))

  g₂ : J₂.Q̂ [ J₂.ex₄ ]T ≈ J₁.Q̂ [ J₁.ex₄ ]T [ κ' ]T
  g₂ = tr≈ ([]≈ eQ̂) (tr≈ [∘] (tr≈ ([≈s] (sym≈s E2a)) (sym≈ [∘])))

  Lv : Sub (J₂.V ▷ T₀' [ wk ]T ▷ J₂.Q̂ [ J₂.ex₄ ]T) (J₁.V ▷ T₀ [ wk ]T ▷ J₁.Q̂ [ J₁.ex₄ ]T)
  Lv = κ' ↑ ∘ cc g₂

  E2 : J₁.ex ∘ Lv ≈s Lz ∘ J₂.ex
  E2 = ≈sV (sym≈s ∘∘ ∙s ∘C wk∘↑ refl≈s ∙s ∘∘ ∙s ∘C refl≈s wkL ∙s sym≈s ∘∘ ∙s ∘C E2a refl≈s ∙s ∘∘
            ∙s sym≈s (sym≈s ∘∘ ∙s ∘C wkL refl≈s ∙s ∘∘ ∙s ∘C refl≈s wk∘↑))
           (≅sym ≅[∘] ≅∙ ≅[] ≅vz↑ ≅∙ vzL ≅∙ ≅coe ≅∙ ≅sym (≅sym ≅[∘] ≅∙ ≅[] (vzL ≅∙ ≅coe) ≅∙ ≅vz↑))

  E5 : B₁.ex⁺ ∘ Lz ≈s Lv ∘ B₂.ex⁺
  E5 = sym≈s ∘id ∙s ∘C refl≈s (sym≈s J₂.exB) ∙s sym≈s ∘∘
       ∙s ∘C (∘∘ ∙s ∘C refl≈s (sym≈s E2) ∙s sym≈s ∘∘ ∙s ∘C B₁.exC refl≈s ∙s id∘) refl≈s

  -- The inner based path space, at â.
  SL : L ∘ ⟨ b₀ ⟩ ≈s ⟨ a₀ ⟩ ∘ ρ
  SL = ≈sV (sym≈s ∘∘ ∙s ∘C wkL refl≈s ∙s ∘∘ ∙s ∘C refl≈s wk∘, ∙s ∘id
            ∙s sym≈s (sym≈s ∘∘ ∙s ∘C wk∘, refl≈s ∙s id∘))
           (≅sym ≅[∘] ≅∙ ≅[] (vzL ≅∙ ≅coe) ≅∙ ≅vz ≅∙ ≅coe ≅∙ pb ≅∙ ≅sym (≅sym ≅[∘] ≅∙ ≅[] (≅vz ≅∙ ≅coe)))

  eAi : J₂.T̂ ≈ J₁.T̂ [ ρ ]T
  eAi = tr≈ ([]≈ eT) (tr≈ [∘] (tr≈ ([≈s] SL) (sym≈ [∘])))

  eCi : IdV J₂.T̂ b̂ ≈ IdV J₁.T̂ â [ ρ ↑ ∘ cc eAi ]T
  eCi = IdVLg ρ eAi pb̂

  module Ki = JNM ρ â b̂ eAi (≅→≈t (≅coe ≅∙ pb̂))

  κ₂ : Sub (Y ▷ J₂.T̂ ▷ IdV J₂.T̂ b̂) (X ▷ J₁.T̂ ▷ IdV J₁.T̂ â)
  κ₂ = (ρ ↑ ∘ cc eAi) ↑ ∘ cc eCi

  K2 : Ki.κ ≈s κ₂
  K2 = ≈sV (wk∘, ∙s sym≈s Lκi ∙s sym≈s wkL) (≅vz ≅∙ ≅coe ≅∙ ≅sym (vzL ≅∙ ≅coe))
    where
      Lκi : (ρ ↑ ∘ cc eAi) ∘ wk ≈s Ki.κ₁
      Lκi = ≈sV (sym≈s ∘∘ ∙s ∘C wkL refl≈s ∙s ∘∘ ∙s sym≈s wk∘,)
                (≅sym ≅[∘] ≅∙ ≅[] (vzL ≅∙ ≅coe) ≅∙ ≅sym (≅vz ≅∙ ≅coe))

  -- Reflexivity commutes with the lifts.
  E3a : (reflV a₀ ↑ ∘ cc J₁.E₁) ∘ Ki.κ₁ ≈s κ' ∘ ((reflV b₀ ↑ ∘ cc J₂.E₁) ∘ wk)
  E3a = ≈sV (sym≈s ∘∘ ∙s ∘C wkL refl≈s ∙s ∘∘ ∙s ∘C refl≈s wk∘, ∙s sym≈s ∘∘
             ∙s sym≈s (sym≈s ∘∘ ∙s ∘C wkL refl≈s ∙s ∘∘ ∙s ∘C refl≈s (sym≈s ∘∘ ∙s ∘C wkL refl≈s ∙s ∘∘)
                       ∙s sym≈s ∘∘ ∙s ∘C K.κR refl≈s))
            (≅sym ≅[∘] ≅∙ ≅[] (vzL ≅∙ ≅coe) ≅∙ ≅vz ≅∙ ≅coe
             ≅∙ ≅sym (≅sym ≅[∘] ≅∙ ≅[] (vzL ≅∙ ≅coe) ≅∙ ≅sym ≅[∘] ≅∙ ≅[] (vzL ≅∙ ≅coe)))

  E3 : B₁.S₁ ∘ Ki.κ ≈s Lv ∘ B₂.S₁
  E3 = ≈sV (sym≈s ∘∘ ∙s ∘C wkL refl≈s ∙s ∘∘ ∙s ∘C refl≈s wk∘, ∙s E3a
            ∙s sym≈s (sym≈s ∘∘ ∙s ∘C wkL refl≈s ∙s ∘∘ ∙s ∘C refl≈s wkL))
           (≅sym ≅[∘] ≅∙ ≅[] (vzL ≅∙ ≅coe) ≅∙ ≅vz ≅∙ ≅coe
            ≅∙ ≅sym (≅sym ≅[∘] ≅∙ ≅[] (vzL ≅∙ ≅coe) ≅∙ vzL ≅∙ ≅coe))

  module _ (D : Ty J₁.Z) (D' : Ty J₂.Z) (eDz : D' ≈ D [ Lz ]T) where

    eDv : D' [ J₂.ex ]T ≈ D [ J₁.ex ]T [ Lv ]T
    eDv = tr≈ ([]≈ eDz) (tr≈ [∘] (tr≈ ([≈s] (sym≈s E2)) (sym≈ [∘])))

    eΠ : J₂.C₁ D' ≈ J₁.C₁ D [ K.κ ]T
    eΠ = ΠΠSub K.κ g₁ g₂ eDv

    eG : J₂.G₂ D' ≈ J₁.G₂ D [ Ki.κ ]T
    eG = tr≈ (B₂.eD₁ D') (tr≈ ([]≈ eDv) (tr≈ [∘] (tr≈ ([≈s] (sym≈s E3))
                                          (tr≈ (sym≈ [∘]) (sym≈ ([]≈ (B₁.eD₁ D)))))))

    JTN' : (dd : Tm X (D [ J₁.ρr ]T)) (dd' : Tm Y (D' [ J₂.ρr ]T)) (pd : dd' ≅ dd [ ρ ]t)
           (dE : Tm X (J₁.G₂ D [ reflV â ]T)) (pE : dE ≅ dd)
           (dE' : Tm Y (J₂.G₂ D' [ reflV b̂ ]T)) (pE' : dE' ≅ dd')
           (Bb : Tm X (J₁.C₁ D [ reflV a₀ ]T)) (pB : Bb ≅ lam (lam (J (J₁.G₂ D) dE)))
           (Bb' : Tm Y (J₂.C₁ D' [ reflV b₀ ]T)) (pB' : Bb' ≅ lam (lam (J (J₂.G₂ D') dE')))
           {K : Ty J₁.Z} (Qc : K ≈ D) (u : Tm J₁.Z K)
           (pu : u ≅ appS (appS (J (J₁.C₁ D) Bb [ J₁.ex⁻ ]t) J₁.ŷz) J₁.q̂z)
           {K' : Ty J₂.Z} (Qc' : K' ≈ D') (u' : Tm J₂.Z K')
           (pu' : u' ≅ appS (appS (J (J₂.C₁ D') Bb' [ J₂.ex⁻ ]t) J₂.ŷz) J₂.q̂z)
         → coe Qc' u' ≅ coe Qc u [ Lz ]t
    JTN' dd dd' pd dE pE dE' pE' Bb pB Bb' pB' Qc u pu Qc' u' pu' =
      ≅coe ≅∙ pu' ≅∙ app2 (J (J₂.C₁ D') Bb') J₂.ex⁻ J₂.ŷz J₂.q̂z ≅∙ ≅[] Pv ≅∙ ≅[∘] ≅∙ ≅[≈s] (sym≈s E5)
      ≅∙ ≅sym ≅[∘] ≅∙ ≅[] (≅sym (app2 (J (J₁.C₁ D) Bb) J₁.ex⁻ J₁.ŷz J₁.q̂z) ≅∙ ≅sym pu ≅∙ ≅sym ≅coe)
      where
        W = J (J₁.G₂ D) dE
        PW : J (J₂.G₂ D') dE' ≅ W [ κ₂ ]t
        PW = Ki.Jκ eG (pE' ≅∙ pd ≅∙ ≅[] (≅sym pE)) ≅∙ ≅[≈s] K2
        PB : Bb' ≅ Bb [ ρ ]t
        PB = pB' ≅∙ ≅lam (≅lam PW) ≅∙ ≅sym (lamSub2 ρ W eAi eCi) ≅∙ ≅sym (≈t→≅ lam[] ≅∙ ≅coe)
             ≅∙ ≅[] (≅sym pB)
        Pv : unlam (unlam (J (J₂.C₁ D') Bb')) ≅ unlam (unlam (J (J₁.C₁ D) Bb)) [ Lv ]t
        Pv = unlam²Sub K.κ (J (J₁.C₁ D) Bb) g₁ g₂ eDv (J (J₂.C₁ D') Bb') (K.Jκ eΠ PB)

    JTN : (dd : Tm X (D [ J₁.ρr ]T)) (dd' : Tm Y (D' [ J₂.ρr ]T)) (pd : dd' ≅ dd [ ρ ]t)
        → J₂.JT D' dd' ≅ J₁.JT D dd [ Lz ]t
    JTN dd dd' pd = JTN' dd dd' pd _ ≅coe _ ≅coe _ ≅coe _ ≅coe _ _ ≅refl _ _ ≅refl

------------------------------------------------------------------------
-- The clause for JN.

module JNC {Γ Δ X Y : Con} {A : Ty Γ} {a : Tm Γ A} (C : Ty (Γ ▷ A ▷ IdV A a))
           {D : Ty Γ} (eJ : D ≈ C [ reflV a ]T) (d : Tm Γ D)
           {A' : Ty Δ} {a' : Tm Δ A'} (C' : Ty (Δ ▷ A' ▷ IdV A' a'))
           {D' : Ty Δ} (eJ' : D' ≈ C' [ reflV a' ]T) (d' : Tm Δ D') {σ : Sub Δ Γ}
           (eA : A' ≈ A [ σ ]T) (ea : coe eA a' ≈t a [ σ ]t)
           (Xc : A' [ wk ]T [ wk ]T ≈ A [ σ ∘ (wk ∘ wk) ]T)
           (Yc : IdV A' a' [ wk ]T ≈ IdV A a [ σ ∘ (wk ∘ wk) , coe Xc (vz [ wk ]t) ]T)
           (eC : C' ≈ C [ (σ ∘ (wk ∘ wk) , coe Xc (vz [ wk ]t)) , coe Yc vz ]T)
           (eD : D' ≈ D [ σ ]T) (ed : coe eD d' ≈t d [ σ ]t)
           (p : Sub X Γ) (p' : Sub Y Δ) (ρ : Sub Y X) (nσ : p ∘ ρ ≈s σ ∘ p')
           (e₀ : A [ σ ]T [ p' ]T ≈ A [ p ]T [ ρ ]T)
           (T : Ty (X ▷ A [ p ]T)) (T' : Ty (Y ▷ A' [ p' ]T)) (ÊA : T' ≈ T [ ρ ↑ ∘ cc e₀ ]T [ cc ([]≈ eA) ]T)
           (â : Tm X (T [ ⟨ a [ p ]t ⟩ ]T)) (â' : Tm Y (T' [ ⟨ a' [ p' ]t ⟩ ]T))
           (pqa : coeG eA a' p' T' (T [ ρ ↑ ∘ (wk , coe ([]≈ e₀) vz) ]T) ÊA â' ≅ subG a σ p p' T ρ e₀ nσ â) where

  -- (The translated endpoint, stated head for head with the clause's
  -- 𝒞≈t ea, so that the clause leaves nothing to infer.)
  pâ : â' ≅ â [ ρ ]t
  pâ = ≅sym ≅coe ≅∙ pqa ≅∙ ≅coe

  τ₁ : Sub (Δ ▷ A' ▷ IdV A' a') (Γ ▷ A)
  τ₁ = σ ∘ (wk ∘ wk) , coe Xc (vz [ wk ]t)

  τ : Sub (Δ ▷ A' ▷ IdV A' a') (Γ ▷ A ▷ IdV A a)
  τ = τ₁ , coe Yc vz

  P₁ : Sub (X ▷ A [ p ]T ▷ T) (Γ ▷ A)
  P₁ = p ↑ ∘ wk

  P₁' : Sub (Y ▷ A' [ p' ]T ▷ T') (Δ ▷ A')
  P₁' = p' ↑ ∘ wk

  TQ : Ty (X ▷ A [ p ]T ▷ T ▷ IdV A a [ P₁ ]T)
  TQ = IdVTr.IdVT T (a [ p ]t) â [ cc (EV a p T) ]T

  TQ' : Ty (Y ▷ A' [ p' ]T ▷ T' ▷ IdV A' a' [ P₁' ]T)
  TQ' = IdVTr.IdVT T' (a' [ p' ]t) â' [ cc (EV a' p' T') ]T

  P' : Sub (X ▷ A [ p ]T ▷ T ▷ IdV A a [ P₁ ]T ▷ TQ) (Γ ▷ A ▷ IdV A a)
  P' = _↑ {A = IdV A a} P₁ ∘ wk

  P'' : Sub (Y ▷ A' [ p' ]T ▷ T' ▷ IdV A' a' [ P₁' ]T ▷ TQ') (Δ ▷ A' ▷ IdV A' a')
  P'' = _↑ {A = IdV A' a'} P₁' ∘ wk

  e : A' [ p' ]T ≈ A [ p ]T [ ρ ]T
  e = tr≈ ([]≈ eA) e₀

  eT : T' ≈ T [ ρ ↑ ∘ cc e ]T
  eT = tr≈ ÊA (tr≈ [∘] ([≈s] (∘∘ ∙s ∘C refl≈s cc∘cc)))

  pb : a' [ p' ]t ≅ a [ p ]t [ ρ ]t
  pb = ≅[] (≅sym ≅coe ≅∙ ≈t→≅ ea) ≅∙ ≅[∘] ≅∙ ≅[≈s] (sym≈s nσ) ≅∙ ≅sym ≅[∘]

  -- (Direct applications: the module application JTNat … copies every
  -- nested module and exhausts the heap.)
  Z₁ = JTr.Z T (a [ p ]t) â (EV a p T) (rVG p a â) ≅coe
  Z₂ = JTr.Z T' (a' [ p' ]t) â' (EV a' p' T') (rVG p' a' â') ≅coe

  ρ₂ : Sub (Y ▷ A' [ p' ]T ▷ T') (X ▷ A [ p ]T ▷ T)
  ρ₂ = JTNat.ρ₂ T (a [ p ]t) â (EV a p T) (rVG p a â) ≅coe ρ e T' eT (a' [ p' ]t) â' pb pâ (EV a' p' T') (rVG p' a' â') ≅coe

  ρ₃ = JTNat.ρ₃ T (a [ p ]t) â (EV a p T) (rVG p a â) ≅coe ρ e T' eT (a' [ p' ]t) â' pb pâ (EV a' p' T') (rVG p' a' â') ≅coe

  Lz : Sub Z₂ Z₁
  Lz = JTNat.Lz T (a [ p ]t) â (EV a p T) (rVG p a â) ≅coe ρ e T' eT (a' [ p' ]t) â' pb pâ (EV a' p' T') (rVG p' a' â') ≅coe

  JTN = JTNat.JTN T (a [ p ]t) â (EV a p T) (rVG p a â) ≅coe ρ e T' eT (a' [ p' ]t) â' pb pâ (EV a' p' T') (rVG p' a' â') ≅coe

  -- The naturality of the projection, at the morphism of based path spaces.
  n₀ : p ∘ (ρ ∘ ((wk ∘ wk) ∘ (wk ∘ wk))) ≈s (σ ∘ (wk ∘ wk)) ∘ P''
  n₀ = sym≈s ∘∘ ∙s ∘C nσ refl≈s ∙s ∘∘
       ∙s ∘C refl≈s (sym≈s ∘∘ ∙s ∘C (sym≈s ∘∘ ∙s ∘C (sym≈s wk∘↑) refl≈s ∙s ∘∘) refl≈s ∙s ∘∘
                     ∙s ∘C refl≈s (sym≈s ∘∘ ∙s ∘C (sym≈s wk∘↑) refl≈s ∙s ∘∘) ∙s sym≈s ∘∘)
       ∙s sym≈s ∘∘

  Lm : Sub (Y ▷ A' [ p' ]T) (X ▷ A [ p ]T)
  Lm = ρ ↑ ∘ cc e

  -- The projections commute with the lift Lz (the naturality of the
  -- projection at τ), derived from nσ.
  W2L : wk ∘ ((ρ₂ ∘ wk) ∘ wk {A = TQ'}) ≈s ((Lm ∘ wk) ∘ wk) ∘ wk
  W2L = sym≈s ∘∘ ∙s ∘C (sym≈s ∘∘ ∙s ∘C wkL refl≈s) refl≈s

  W1L : wk ∘ (((Lm ∘ wk) ∘ wk) ∘ wk {A = TQ'}) ≈s (((ρ ∘ wk) ∘ wk) ∘ wk) ∘ wk
  W1L = sym≈s ∘∘ ∙s ∘C (sym≈s ∘∘ ∙s ∘C (sym≈s ∘∘ ∙s ∘C wkL refl≈s) refl≈s) refl≈s

  A4 : ρ ∘ ((wk ∘ wk) ∘ (wk ∘ wk {A = TQ'})) ≈s (((ρ ∘ wk) ∘ wk) ∘ wk) ∘ wk
  A4 = sym≈s ∘∘ ∙s ∘C (sym≈s ∘∘) refl≈s ∙s sym≈s ∘∘

  G0 : (σ ∘ (wk ∘ wk)) ∘ P'' ≈s ((p ∘ wk) ∘ wk) ∘ ((ρ₂ ∘ wk) ∘ wk)
  G0 = sym≈s n₀ ∙s sym≈s (∘∘ ∙s ∘∘ ∙s ∘C refl≈s (∘C refl≈s W2L ∙s W1L ∙s sym≈s A4))

  G1 : τ₁ ∘ P'' ≈s P₁ ∘ ((ρ₂ ∘ wk) ∘ wk)
  G1 = ≈sV (sym≈s ∘∘ ∙s ∘C wk∘, refl≈s ∙s G0 ∙s sym≈s (sym≈s ∘∘ ∙s ∘C (sym≈s ∘∘ ∙s ∘C wk∘↑ refl≈s) refl≈s))
           (≅sym ≅[∘] ≅∙ ≅[] (≅vz ≅∙ ≅coe) ≅∙ ≅[∘] ≅∙ ≅[≈s] (sym≈s ∘∘ ∙s ∘C wk∘↑ refl≈s ∙s ∘∘ ∙s ∘∘)
            ≅∙ ≅sym ≅[∘] ≅∙ ≅[] ≅vz↑
            ≅∙ ≅sym (≅sym ≅[∘] ≅∙ ≅[] (≅sym ≅[∘] ≅∙ ≅[] ≅vz↑) ≅∙ ≅[∘] ≅∙ ≅[≈s] W2L
                     ≅∙ ≅[≈s] (∘∘ ∙s ∘∘) ≅∙ ≅sym ≅[∘] ≅∙ ≅[] (vzL ≅∙ ≅coe)))

  G2 : τ ∘ P'' ≈s P' ∘ Lz
  G2 = ≈sV (sym≈s ∘∘ ∙s ∘C wk∘, refl≈s ∙s G1
            ∙s sym≈s (sym≈s ∘∘ ∙s ∘C (sym≈s ∘∘ ∙s ∘C wk∘↑ refl≈s) refl≈s ∙s ∘∘ ∙s ∘∘
                      ∙s ∘C refl≈s (∘C refl≈s wkL ∙s sym≈s ∘∘ ∙s ∘C wkL refl≈s)))
           (≅sym ≅[∘] ≅∙ ≅[] (≅vz ≅∙ ≅coe) ≅∙ ≅sym ≅[∘] ≅∙ ≅[] ≅vz↑
            ≅∙ ≅sym (≅sym ≅[∘] ≅∙ ≅[] (≅sym ≅[∘] ≅∙ ≅[] ≅vz↑) ≅∙ ≅[∘] ≅∙ ≅[≈s] wkL ≅∙ ≅sym ≅[∘]
                     ≅∙ ≅[] (vzL ≅∙ ≅coe)))

  PX : Jc C' eJ' d' [ P'' ]t ≅ Jc C eJ d [ P' ]t [ Lz ]t
  PX = ≅[] (≅sym ≅coe ≅∙ ≈t→≅ (JN eA ea Xc Yc eC eD ed)) ≅∙ ≅[∘] ≅∙ ≅[≈s] G2 ≅∙ ≅sym ≅[∘]

  -- The clause.  The translated substitution S, its parts S₃ S₂ S₁, and
  -- every term the goal shares with this statement are left to the
  -- clause's goal; the facts about them come last.
  JNG : (TC : Ty (Z₁ ▷ C [ P' ]T)) (TC' : Ty (Z₂ ▷ C' [ P'' ]T))
        (natR : P' ∘ SReflG a p T â ≈s reflV a ∘ p)
        (eN : C [ reflV a ]T [ p ]T ≈ C [ P' ]T [ SReflG a p T â ]T)
        (natR' : P'' ∘ SReflG a' p' T' â' ≈s reflV a' ∘ p')
        (eN' : C' [ reflV a' ]T [ p' ]T ≈ C' [ P'' ]T [ SReflG a' p' T' â' ]T)
        (TD : Ty (X ▷ D [ p ]T)) (TD' : Ty (Y ▷ D' [ p' ]T))
        (ÊJ : TD ≈ TC [ SReflG a p T â ↑ ∘ (wk , coe ([]≈ eN) vz) ]T [ cc ([]≈ eJ) ]T)
        (ÊJ' : TD' ≈ TC' [ SReflG a' p' T' â' ↑ ∘ (wk , coe ([]≈ eN') vz) ]T [ cc ([]≈ eJ') ]T)
        (ĉd : Tm X (TD [ ⟨ d [ p ]t ⟩ ]T)) (ĉd' : Tm Y (TD' [ ⟨ d' [ p' ]t ⟩ ]T))
        {S : Sub Z₂ Z₁} {K K' : Ty Z₂} (Ec : TC' [ ⟨ Jc C' eJ' d' [ P'' ]t ⟩ ]T ≈ K')
        (Es : TC [ ⟨ Jc C eJ d [ P' ]t ⟩ ]T [ S ]T ≈ K)
        {NS : C [ τ ]T [ P'' ]T ≈ C [ P' ]T [ S ]T}
        (ÊC : TC' ≈ TC [ S ↑ ∘ (wk , coe ([]≈ NS) vz) ]T [ cc ([]≈ eC) ]T)
        {eNd : D [ σ ]T [ p' ]T ≈ D [ p ]T [ ρ ]T}
        (ÊD : TD' ≈ TD [ ρ ↑ ∘ (wk , coe ([]≈ eNd) vz) ]T [ cc ([]≈ eD) ]T)
        (pqd : coeG eD d' p' TD' (TD [ ρ ↑ ∘ (wk , coe ([]≈ eNd) vz) ]T) ÊD ĉd' ≅ subG d σ p p' TD ρ eNd nσ ĉd)
        {S₃ : Sub Z₂ (X ▷ A [ p ]T ▷ T ▷ IdV A a [ P₁ ]T)} {S₂ : Sub Z₂ (X ▷ A [ p ]T ▷ T)}
        {S₁ : Sub Z₂ (X ▷ A [ p ]T)}
        (hW4 : wk ∘ S ≈s S₃) (h4 : vz [ S ]t ≅ vz {A = TQ'})
        (hW3 : wk ∘ S₃ ≈s S₂) (h3 : vz [ S₃ ]t ≅ vz {A = IdV A' a' [ P₁' ]T} [ wk {A = TQ'} ]t)
        (hW2 : wk ∘ S₂ ≈s S₁) (h2 : vz [ S₂ ]t ≅ vz {A = T'} [ wk ∘ wk {A = TQ'} ]t)
        (hW1 : wk ∘ S₁ ≈s ρ ∘ ((wk ∘ wk) ∘ (wk ∘ wk {A = TQ'})))
        (h1 : vz [ S₁ ]t ≅ vz {A = A' [ p' ]T} [ wk ∘ (wk ∘ wk {A = TQ'}) ]t)
      → coe Ec (JG C' eJ' d' p' T' â' TC' natR' eN' TD' ÊJ' ĉd') ≅ coe Es (JG C eJ d p T â TC natR eN TD ÊJ ĉd [ S ]t)
  JNG TC TC' natR eN natR' eN' TD TD' ÊJ ÊJ' ĉd ĉd' {S} Ec Es {NS} ÊC ÊD pqd hW4 h4 hW3 h3 hW2 h2 hW1 h1 =
    ≅coe ≅∙ JTN (TC [ ⟨ Jc C eJ d [ P' ]t ⟩ ]T) (TC' [ ⟨ Jc C' eJ' d' [ P'' ]t ⟩ ]T) eDz _ _
                (≅coe ≅∙ ≅coe ≅∙ ≅sym ≅coe ≅∙ pqd ≅∙ ≅coe ≅∙ ≅[] (≅sym (≅coe ≅∙ ≅coe)))
    ≅∙ ≅[≈s] (sym≈s SLz) ≅∙ ≅sym ≅coe
    where
      SL1 = ≈sV (hW1 ∙s A4 ∙s sym≈s W1L)
                (h1 ≅∙ ≅sym (≅[≈s] (∘∘ ∙s ∘∘) ≅∙ ≅sym ≅[∘] ≅∙ ≅[] (vzL ≅∙ ≅coe)))
      SL2 = ≈sV (hW2 ∙s SL1 ∙s sym≈s W2L)
                (h2 ≅∙ ≅sym (≅[≈s] ∘∘ ≅∙ ≅sym ≅[∘] ≅∙ ≅[] (vzL ≅∙ ≅coe)))
      SL3 = ≈sV (hW3 ∙s SL2 ∙s sym≈s (sym≈s ∘∘ ∙s ∘C wkL refl≈s))
                (h3 ≅∙ ≅sym (≅sym ≅[∘] ≅∙ ≅[] (vzL ≅∙ ≅coe)))
      SLz : S ≈s Lz
      SLz = ≈sV (hW4 ∙s SL3 ∙s sym≈s wkL) (h4 ≅∙ ≅sym (vzL ≅∙ ≅coe))
      SX : (S ↑ ∘ (wk , coe ([]≈ NS) vz)) ∘ (cc ([]≈ eC) ∘ ⟨ Jc C' eJ' d' [ P'' ]t ⟩) ≈s ⟨ Jc C eJ d [ P' ]t ⟩ ∘ Lz
      SX = ≈sV (sym≈s ∘∘ ∙s ∘C wkL refl≈s ∙s ∘∘ ∙s ∘C refl≈s (wkcc ∙s wk∘,) ∙s ∘id ∙s SLz
                ∙s sym≈s (sym≈s ∘∘ ∙s ∘C wk∘, refl≈s ∙s id∘))
               (≅sym ≅[∘] ≅∙ ≅[] (vzL ≅∙ ≅coe) ≅∙ vzcc∘ ≅∙ ≅vz ≅∙ ≅coe ≅∙ PX
                ≅∙ ≅sym (≅sym ≅[∘] ≅∙ ≅[] (≅vz ≅∙ ≅coe)))
      eDz : TC' [ ⟨ Jc C' eJ' d' [ P'' ]t ⟩ ]T ≈ TC [ ⟨ Jc C eJ d [ P' ]t ⟩ ]T [ Lz ]T
      eDz = tr≈ ([]≈ ÊC) (tr≈ ([]≈ [∘]) (tr≈ [∘] (tr≈ ([≈s] (∘∘ ∙s SX)) (sym≈ [∘]))))

------------------------------------------------------------------------
-- Small generic facts for the clause JN (each keeps the clause's
-- elaborated term small).

hvP : {Γ Δ : Con} {A : Ty Γ} {σ : Sub Δ Γ} {B : Ty Δ} {e : B ≈ A [ σ ]T} {u : Tm Δ B} {Z : Ty Δ} {x : Tm Δ Z}
    → u ≅ x → vz [ σ , coe e u ]t ≅ x
hvP h = ≅vz ≅∙ ≅coe ≅∙ h

-- (Stated over the constructor coe, so that unification only assigns.)
hY : {Γ : Con} {A B C : Ty Γ} {e : B ≈ C} {e' : A ≈ B} {v : Tm Γ A} → coe e (coe e' v) ≅ v
hY = ≅coe ≅∙ ≅coe

hX : {Γ Δ : Con} {ρ : Sub Δ Γ} {A A₀ : Ty Γ} {B C : Ty Δ} {e : B ≈ C} {e' : A₀ [ ρ ]T ≈ B} {e'' : A ≈ A₀}
     {v : Tm Γ A} → coe e (coe e' (coe e'' v [ ρ ]t)) ≅ v [ ρ ]t
hX = ≅coe ≅∙ ≅coe ≅∙ ≅[] ≅coe

hP2 : {Δ Y : Con} {A' : Ty Δ} {a' : Tm Δ A'} {p' : Sub Y Δ} {T' : Ty (Y ▷ A' [ p' ]T)} {TQ : Ty (Y ▷ A' [ p' ]T ▷ T' ▷ IdV A' a' [ p' ↑ ∘ wk ]T)}
      {K : Ty (Δ ▷ A' ▷ IdV A' a')} {Yc : IdV A' a' [ wk ]T ≈ K}
    → coe Yc vz [ _↑ {A = IdV A' a'} (p' ↑ ∘ wk) ∘ wk {A = TQ} ]t ≅ vz {A = IdV A' a' [ p' ↑ ∘ wk ]T} [ wk {A = TQ} ]t
hP2 = ≅[] ≅coe ≅∙ ≅sym ≅[∘] ≅∙ ≅[] ≅vz↑

hP1 : {Δ Y : Con} {A' : Ty Δ} {a' : Tm Δ A'} {p' : Sub Y Δ} {T' : Ty (Y ▷ A' [ p' ]T)} {TQ : Ty (Y ▷ A' [ p' ]T ▷ T' ▷ IdV A' a' [ p' ↑ ∘ wk ]T)}
      {K : Ty (Δ ▷ A' ▷ IdV A' a')} {Xc : A' [ wk ]T [ wk ]T ≈ K}
    → coe Xc (vz [ wk ]t) [ _↑ {A = IdV A' a'} (p' ↑ ∘ wk) ∘ wk {A = TQ} ]t
      ≅ vz {A = A' [ p' ]T} [ wk ∘ (wk ∘ wk {A = TQ}) ]t
hP1 = ≅[] ≅coe ≅∙ ≅[∘] ≅∙ ≅[≈s] (sym≈s ∘∘ ∙s ∘C wk∘↑ refl≈s ∙s ∘∘ ∙s ∘∘) ≅∙ ≅sym ≅[∘] ≅∙ ≅[] ≅vz↑
