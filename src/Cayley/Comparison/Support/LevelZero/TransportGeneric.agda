{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- The lifts at a translated identity type can be carried along a type
-- conversion and along a substitution: the generic part of the level-0
-- transport.
--
--   LΣ          the lifts at a point over a source lift
--               (Support.FreeFaceProperty.Lift's Σ, for any family read in
--               the four models);
--   LΣ-conv     along the four interpretations of a type conversion,
--               LΣ is LΣ at the coerced source lift (an outer equality);
--   ptMap       the base point carried by cc e (vz along []≈ e), read
--               componentwise, as Interp, Syntax.RelationalModel and
--               Evaluation.StrictLifts read it;
--   ptMapE      it is an equivalence (the conversions matched on reflᶠ,
--               as Support.FreeFaceGeneric.cmpSub);
--   GrG T       the free-face property for the family T over A
--               (Support.FreeFaceProperty.Gr, for any T);
--   grHomG      GrG for homT p y wa wb (Support.FreeFaceProperty.grHom, for
--               any p, y, wa, wb: the translated hom at a substitution);
--   AtG.rdG     the identity step's datum (LevelZero.Statement.IdArg) of
--               IdTr.IdT T s t ŝ t̂ at a point, for any pieces T, s, t, ŝ,
--               t̂;
--   AtG.bridgeG LΣ of IdTr.IdT at (γ , z) is IdLift (rdG) z;
--   TrG         the transport along any ρ : Sub X Y, for a point type K' ≈
--               Id A s t [ ρ ] and a family C' ≈ IdTr.IdT … [ ρ ↑ ∘ cc eK ]:
--               at a point δ of X, the Cmp-points of K' are IdPt of rdG at ⟦
--               ρ ⟧ δ (ptE), and LΣ of C' at a point z is IdLift there at
--               ptE z (liftE).  Stated generically and instantiated once
--               (LevelZero.Transport): applying the interpretations directly
--               to a closed substitution such as dX took 30 s and 9 GB per
--               occurrence.
--
-- LevelZero.Transport instantiates the pieces at V (LevelZero.Body), where
-- they read no associator.
------------------------------------------------------------------------

module Cayley.Comparison.Support.LevelZero.TransportGeneric where

open import Cayley.Foundations.Prelude hiding (⟨_⟩ ; id ; _∘_)
open import Cayley.Foundations.Equivalences using (Σ-fib ; Σ-base ; ×-equiv)
open import Cayley.Foundations.IteratedIdentity using (contr-≃)
open import Cayley.Correctness.Syntax.Base
open Syntax
open import Cayley.Correctness.Syntax.Conversions using (⟨_⟩ ; cc)
open import Cayley.Correctness.Translation.Generic using (module IdTr)
open import Cayley.Correctness.Translation.Kernel using (homT)
open import Cayley.Correctness.Evaluation.Generic using (module Ev)
open import Cayley.Correctness.Syntax.RelationalModel using (RelF ; rx ; hap5 ; ΣR ; subR ; module RelModel)
open import Cayley.Correctness.Evaluation.RelationalIdentityType using (module IdTᴿ)
open import Cayley.Correctness.Evaluation.StrictLifts using (PredF ; px ; hapΩ ; ΣΩ ; subΩ ; module OmegaF)
import Cayley.Recursion.Step as RCo
open import Cayley.Comparison.Support.FreeFaceGeneric using (module IdTot ; module HomTot ; cmpHom)
open import Cayley.Comparison.Support.FreeFaceProperty using (coeE ; ≡ᶠ→≃ ; assoc3)
open import Cayley.Comparison.Support.FreeFaceIdentityType using (module IdTΩ)
open import Cayley.Comparison.Support.LevelZero.Statement using (IdArg ; IdPt ; IdLift)

------------------------------------------------------------------------
-- Lifts over a point, along conversions.

module _ {X₁ X₂ : Set} {Xᵣ : X₁ → X₂ → Set} {Xω : X₂ → Set} where

  LΣ : {F₁ : X₁ → Set} (F₂ : X₂ → Set) (R : RelF Xᵣ F₁ F₂) (P : PredF Xω F₂)
       {x₁ : X₁} {x₂ : X₂} → Xᵣ x₁ x₂ → Xω x₂ → F₁ x₁ → Set
  LΣ F₂ R P {x₁} {x₂} xᵣ xω l₁ = Σ (F₂ x₂) (λ l₂ → R x₁ x₂ xᵣ l₁ l₂ × P x₂ xω l₂)

  LΣ-conv : {F₁ G₁ : X₁ → Set} {F₂ G₂ : X₂ → Set} {R : RelF Xᵣ F₁ F₂} {R' : RelF Xᵣ G₁ G₂}
            {P : PredF Xω F₂} {P' : PredF Xω G₂}
            (p₁ : F₁ ≡ᶠ G₁) (p₂ : F₂ ≡ᶠ G₂) (pᵣ : R ≡ᶠ rx p₁ p₂ R') (pω : P ≡ᶠ px p₂ P')
            {x₁ : X₁} {x₂ : X₂} (xᵣ : Xᵣ x₁ x₂) (xω : Xω x₂) (l₁ : F₁ x₁)
          → LΣ F₂ R P xᵣ xω l₁ ≡ᶠ LΣ G₂ R' P' xᵣ xω (coeᶠ (hap p₁ x₁) l₁)
  LΣ-conv reflᶠ reflᶠ reflᶠ reflᶠ xᵣ xω l₁ = reflᶠ

  -- The base point carried by cc e.
  ptMap : {A₁ B₁ : X₁ → Set} {A₂ B₂ : X₂ → Set} {Aᵣ : RelF Xᵣ A₁ A₂} {Bᵣ : RelF Xᵣ B₁ B₂}
          {Aω : PredF Xω A₂} {Bω : PredF Xω B₂}
          (P₁ : A₁ ≡ᶠ B₁) (P₂ : A₂ ≡ᶠ B₂) (Pᵣ : Aᵣ ≡ᶠ rx P₁ P₂ Bᵣ) (PΩ : Aω ≡ᶠ px P₂ Bω)
          {x₁ : X₁} {x₂ : X₂} (xᵣ : Xᵣ x₁ x₂) (xω : Xω x₂) (z₁ : A₁ x₁)
        → Σ (A₂ x₂) (λ z₂ → Aᵣ x₁ x₂ xᵣ z₁ z₂ × Aω x₂ xω z₂)
        → Σ (B₂ x₂) (λ b₂ → Bᵣ x₁ x₂ xᵣ (coeᶠ (hap (apᶠ (λ K γ → K (fst γ)) P₁) (x₁ , z₁)) z₁) b₂ × Bω x₂ xω b₂)
  ptMap {Aᵣ = Aᵣ} {Bᵣ} {Aω} {Bω} P₁ P₂ Pᵣ PΩ {x₁} {x₂} xᵣ xω z₁ (z₂ , zᵣ , ž) =
      coeᶠ (hap (apᶠ (λ K γ → K (fst γ)) P₂) (x₂ , z₂)) z₂
    , coeᶠ (hap5 {Xᵣ = ΣR Xᵣ Aᵣ}
                 (subR {Yᵣ = ΣR Xᵣ Aᵣ} {Xᵣ = Xᵣ} (λ γ → fst γ) (λ γ → fst γ) (λ γ₁ γ₂ γᵣ → fst γᵣ) P₁ P₂ {RA = Aᵣ} {RB = Bᵣ} Pᵣ)
                 (x₁ , z₁) (x₂ , z₂) (xᵣ , zᵣ) z₁ z₂) zᵣ
    , coeᶠ (hapΩ {Xω = ΣΩ Xω Aω}
                 (subΩ {Yω = ΣΩ Xω Aω} {Xω = Xω} (λ γ → fst γ) (λ γ ω → fst ω) P₂ {PA = Aω} {PB = Bω} PΩ)
                 (x₂ , z₂) (xω , ž) z₂) ž

  ptMapE : {A₁ B₁ : X₁ → Set} {A₂ B₂ : X₂ → Set} {Aᵣ : RelF Xᵣ A₁ A₂} {Bᵣ : RelF Xᵣ B₁ B₂}
           {Aω : PredF Xω A₂} {Bω : PredF Xω B₂}
           (P₁ : A₁ ≡ᶠ B₁) (P₂ : A₂ ≡ᶠ B₂) (Pᵣ : Aᵣ ≡ᶠ rx P₁ P₂ Bᵣ) (PΩ : Aω ≡ᶠ px P₂ Bω)
           {x₁ : X₁} {x₂ : X₂} (xᵣ : Xᵣ x₁ x₂) (xω : Xω x₂) (z₁ : A₁ x₁)
         → isEquiv (ptMap {Aᵣ = Aᵣ} {Bᵣ} {Aω} {Bω} P₁ P₂ Pᵣ PΩ xᵣ xω z₁)
  ptMapE reflᶠ reflᶠ reflᶠ reflᶠ xᵣ xω z₁ = qinv→isEquiv (λ z → z) (λ _ → refl) (λ _ → refl)

------------------------------------------------------------------------
-- At a model.

module GenB {Ob : Set} (H : Ob → Ob → Set) (m : (a b c : Ob) → H b c → H a b → H a c)
            (Q : Ob → ⊤ → Set)
            (F : (a b : Ob) → H a b → RCo.Fam Ob Q a b)
            (φ : (a b c : Ob) (g : H b c) (f : H a b)
               → F a c (m a b c g f) ≡ RCo.famcomp Ob Q a b c (F b c g) (F a b f)) where

  open RelModel H (RCo.Fam Ob Q) m (RCo.famcomp Ob Q) F φ
  open OmegaF Q tt using (ΩC ; ΩT ; Ωt ; ΩS ; Ω≈)
  open HomTot H m Q F φ using (HomLift ; homTot)

  -- (FF) for a family T over A.  The points are explicit, so that a
  -- closed instance is never compared through implicit insertion.
  GrG : {X : Con} {A : Ty X} → Ty (X ▷ A) → Set
  GrG {X} {A} T = (γ₁ : I₁.⟦ X ⟧C) (γ₂ : I₂.⟦ X ⟧C) (γᵣ : ⟦ X ⟧Cᴿ γ₁ γ₂) (γω : ΩC X γ₂)
                  (a₁ : I₁.⟦ A ⟧T γ₁) (l₁ : I₁.⟦ T ⟧T (γ₁ , a₁))
                → isContr (IdTot.Tot (⟦ A ⟧Tᴿ γᵣ) (ΩT A γω) (λ a → I₁.⟦ T ⟧T (γ₁ , a)) (λ a → I₂.⟦ T ⟧T (γ₂ , a))
                                     (λ a₁' a₂ aᵣ → ⟦ T ⟧Tᴿ (γᵣ , aᵣ)) (λ a₂ ǎ → ΩT T (γω , ǎ)) a₁ l₁)

  -- The translated hom at a substitution p (Support.FreeFaceProperty.grHom at
  -- p, y, wa, wb).
  grHomG : {Γ X : Con} {a b : Obj Γ} (p : Sub X Γ) (y : Obj X)
           (wa : Tm X (hom y (a [ p ]o))) (wb : Tm X (hom y (b [ p ]o)))
         → GrG (homT {a = a} {b = b} p y wa wb)
  grHomG {Γ} {X} {a} {b} p y wa wb δ₁ δ₂ δᵣ δω z₁ l₁ =
    contr-≃ (assoc3 {D = λ z₂ zᵣ ž → Σ (I₂.⟦ homT {a = a} {b = b} p y wa wb ⟧T (δ₂ , z₂)) (λ l₂ →
                                        ⟦ homT {a = a} {b = b} p y wa wb ⟧Tᴿ (δᵣ , zᵣ) l₁ l₂
                                        × ΩT (homT {a = a} {b = b} p y wa wb) (δω , ž) l₂)})
            (cmpHom {Xᵣ = ⟦ X ⟧Cᴿ} {Xω = ΩC X}
                    {Aᵣ = λ γ₁ γ₂ γᵣ → ⟦ hom a b [ p ]T ⟧Tᴿ γᵣ}
                    {Bᵣ = λ γ₁ γ₂ γᵣ → ⟦ hom (a [ p ]o) (b [ p ]o) ⟧Tᴿ γᵣ}
                    {Aω = λ γ ω → ΩT (hom a b [ p ]T) ω}
                    {Bω = λ γ ω → ΩT (hom (a [ p ]o) (b [ p ]o)) ω}
                    (I₁.⟦ hom[] {a = a} {b} {p} ⟧≈) (I₂.⟦ hom[] {a = a} {b} {p} ⟧≈)
                    (⟦ hom[] {a = a} {b} {p} ⟧≈ᴿ) (Ω≈ (hom[] {a = a} {b} {p}))
                    δᵣ δω z₁
                    (HomLift (⟦ y ⟧oᴿ δᵣ) (⟦ a [ p ]o ⟧oᴿ δᵣ) (⟦ b [ p ]o ⟧oᴿ δᵣ) _
                             (⟦ wa ⟧tᴿ δᵣ) (⟦ wb ⟧tᴿ δᵣ) l₁ (Ωt wa δω) (Ωt wb δω))
                    (homTot (⟦ y ⟧oᴿ δᵣ) (⟦ a [ p ]o ⟧oᴿ δᵣ) (⟦ b [ p ]o ⟧oᴿ δᵣ) _
                            (⟦ wa ⟧tᴿ δᵣ) (⟦ wb ⟧tᴿ δᵣ) l₁ (Ωt wa δω) (Ωt wb δω)))

  -- The identity step's datum of IdTr.IdT T s t ŝ t̂ at a point, and its
  -- lift family.
  module AtG {X : Con} {A : Ty X} (T : Ty (X ▷ A)) (s t : Tm X A)
             (ŝ : Tm X (T [ ⟨ s ⟩ ]T)) (t̂ : Tm X (T [ ⟨ t ⟩ ]T)) (gA : GrG T)
             {γ₁ : I₁.⟦ X ⟧C} {γ₂ : I₂.⟦ X ⟧C} (γᵣ : ⟦ X ⟧Cᴿ γ₁ γ₂) (γω : ΩC X γ₂)
             (q₁ : I₁.⟦ s ⟧t γ₁ ≡ I₁.⟦ t ⟧t γ₁) (l₁ : I₁.⟦ IdTr.IdT T s t ŝ t̂ ⟧T (γ₁ , q₁)) where

    rdG : IdArg
    rdG = record
      { A₁ = I₁.⟦ A ⟧T γ₁ ; A₂ = I₂.⟦ A ⟧T γ₂
      ; R = ⟦ A ⟧Tᴿ γᵣ ; Pω = ΩT A γω
      ; T₁ = λ a → I₁.⟦ T ⟧T (γ₁ , a) ; T₂ = λ a → I₂.⟦ T ⟧T (γ₂ , a)
      ; Tᵣ = λ a₁ a₂ aᵣ → ⟦ T ⟧Tᴿ (γᵣ , aᵣ) ; Tω = λ a₂ ǎ → ΩT T (γω , ǎ)
      ; gA = gA γ₁ γ₂ γᵣ γω
      ; s₁ = I₁.⟦ s ⟧t γ₁ ; t₁ = I₁.⟦ t ⟧t γ₁ ; p₁ = q₁
      ; s₂ = I₂.⟦ s ⟧t γ₂ ; t₂ = I₂.⟦ t ⟧t γ₂
      ; sᵣ = ⟦ s ⟧tᴿ γᵣ ; tᵣ = ⟦ t ⟧tᴿ γᵣ
      ; š = Ωt s γω ; ť = Ωt t γω
      ; Ŝ₁ = I₁.⟦ ŝ ⟧t γ₁ ; T̂₁ = I₁.⟦ t̂ ⟧t γ₁ ; Ŝ₂ = I₂.⟦ ŝ ⟧t γ₂ ; T̂₂ = I₂.⟦ t̂ ⟧t γ₂
      ; Ŝᵣ = ⟦ ŝ ⟧tᴿ γᵣ ; T̂ᵣ = ⟦ t̂ ⟧tᴿ γᵣ ; Ŝω = Ωt ŝ γω ; T̂ω = Ωt t̂ γω
      ; lf₁ = coeᶠ (Ev.IdT-β H m T s t ŝ t̂ γ₁ q₁) l₁ }

    bridgeG : (z : IdPt rdG)
            → LΣ (I₂.⟦ IdTr.IdT T s t ŝ t̂ ⟧T) (λ w₁ w₂ wᵣ → ⟦ IdTr.IdT T s t ŝ t̂ ⟧Tᴿ {w₁} {w₂} wᵣ) (λ w ω → ΩT (IdTr.IdT T s t ŝ t̂) {w} ω)
                 {γ₁ , q₁} {γ₂ , fst z} (γᵣ , fst (snd z)) (γω , snd (snd z)) l₁
            ≃ IdLift rdG z
    bridgeG (z₂ , zᵣ , ž) =
        Σ-fib (λ l₂ → ×-equiv (≡ᶠ→≃ (IdTᴿ.IdT-βᴿ H (RCo.Fam Ob Q) m (RCo.famcomp Ob Q) F φ T s t ŝ t̂ γᵣ zᵣ l₁ l₂))
                              (≡ᶠ→≃ (IdTΩ.IdT-βΩ Q T s t ŝ t̂ γω ž l₂)))
      ● Σ-base (coeE (Ev.IdT-β (RCo.Fam Ob Q) (RCo.famcomp Ob Q) T s t ŝ t̂ γ₂ z₂)) _

  ----------------------------------------------------------------------
  -- The transport along a substitution ρ : Sub X Y, for a point type K'
  -- and a lift family C' over X with K' ≈ Id A s t [ ρ ] and
  -- C' ≈ IdTr.IdT T s t ŝ t̂ [ ρ ↑ ∘ cc eK ], at a point δ of X.

  module TrG {X Y : Con} (ρ : Sub X Y) {K' : Ty X} (C' : Ty (X ▷ K'))
             {A : Ty Y} (T : Ty (Y ▷ A)) (s t : Tm Y A)
             (ŝ : Tm Y (T [ ⟨ s ⟩ ]T)) (t̂ : Tm Y (T [ ⟨ t ⟩ ]T)) (gA : GrG T)
             (eK : K' ≈ Id A s t [ ρ ]T) (e' : C' ≈ IdTr.IdT T s t ŝ t̂ [ ρ ↑ ∘ cc eK ]T)
             {δ₁ : I₁.⟦ X ⟧C} {δ₂ : I₂.⟦ X ⟧C} (δᵣ : ⟦ X ⟧Cᴿ δ₁ δ₂) (δω : ΩC X δ₂)
             (z₁ : I₁.⟦ K' ⟧T δ₁) (l₁ : I₁.⟦ C' ⟧T (δ₁ , z₁)) where

    -- The source point and lift, carried to Y.
    ẑ₁ : I₁.⟦ Id A s t ⟧T (I₁.⟦ ρ ⟧S δ₁)
    ẑ₁ = coeᶠ (hap (apᶠ (λ K (γ : Σ (I₁.⟦ X ⟧C) I₁.⟦ K' ⟧T) → K (fst γ)) I₁.⟦ eK ⟧≈) (δ₁ , z₁)) z₁

    l̂₁ : I₁.⟦ IdTr.IdT T s t ŝ t̂ ⟧T (I₁.⟦ ρ ⟧S δ₁ , ẑ₁)
    l̂₁ = coeᶠ (hap I₁.⟦ e' ⟧≈ (δ₁ , z₁)) l₁

    -- The datum over Y, at ⟦ ρ ⟧ δ.
    rd̂ : IdArg
    rd̂ = AtG.rdG T s t ŝ t̂ gA {I₁.⟦ ρ ⟧S δ₁} {I₂.⟦ ρ ⟧S δ₂} (⟦ ρ ⟧Sᴿ δᵣ) (ΩS ρ δω) ẑ₁ l̂₁

    -- The Cmp-points of K' at δ.
    CmpPt : Set
    CmpPt = Σ (I₂.⟦ K' ⟧T δ₂) (λ z₂ → ⟦ K' ⟧Tᴿ δᵣ z₁ z₂ × ΩT K' δω z₂)

    ptE : CmpPt ≃ IdPt rd̂
    ptE = ptMap {Xᵣ = ⟦ X ⟧Cᴿ} {Xω = ΩC X} {Aᵣ = λ γ₁ γ₂ γᵣ → ⟦ K' ⟧Tᴿ {γ₁} {γ₂} γᵣ} {Bᵣ = λ γ₁ γ₂ γᵣ → ⟦ Id A s t [ ρ ]T ⟧Tᴿ {γ₁} {γ₂} γᵣ}
                {Aω = λ γ ω → ΩT K' {γ} ω} {Bω = λ γ ω → ΩT (Id A s t [ ρ ]T) {γ} ω}
                I₁.⟦ eK ⟧≈ I₂.⟦ eK ⟧≈ ⟦ eK ⟧≈ᴿ (Ω≈ eK) {δ₁} {δ₂} δᵣ δω z₁
        , ptMapE {Xᵣ = ⟦ X ⟧Cᴿ} {Xω = ΩC X} {Aᵣ = λ γ₁ γ₂ γᵣ → ⟦ K' ⟧Tᴿ {γ₁} {γ₂} γᵣ} {Bᵣ = λ γ₁ γ₂ γᵣ → ⟦ Id A s t [ ρ ]T ⟧Tᴿ {γ₁} {γ₂} γᵣ}
                {Aω = λ γ ω → ΩT K' {γ} ω} {Bω = λ γ ω → ΩT (Id A s t [ ρ ]T) {γ} ω}
                I₁.⟦ eK ⟧≈ I₂.⟦ eK ⟧≈ ⟦ eK ⟧≈ᴿ (Ω≈ eK) {δ₁} {δ₂} δᵣ δω z₁

    -- The lift family of C' at δ.
    LiftC : CmpPt → Set
    LiftC z = LΣ (I₂.⟦ C' ⟧T) (λ w₁ w₂ wᵣ → ⟦ C' ⟧Tᴿ {w₁} {w₂} wᵣ) (λ w ω → ΩT C' {w} ω)
                 {δ₁ , z₁} {δ₂ , fst z} (δᵣ , fst (snd z)) (δω , snd (snd z)) l₁

    liftE : (z : CmpPt) → LiftC z ≃ IdLift rd̂ (fst ptE z)
    liftE (z₂ , zᵣ , ž) =
        ≡ᶠ→≃ (LΣ-conv {Xᵣ = ⟦ X ▷ K' ⟧Cᴿ} {Xω = ΩC (X ▷ K')}
                      {R = λ w₁ w₂ wᵣ → ⟦ C' ⟧Tᴿ {w₁} {w₂} wᵣ}
                      {R' = λ w₁ w₂ wᵣ → ⟦ IdTr.IdT T s t ŝ t̂ [ ρ ↑ ∘ cc eK ]T ⟧Tᴿ {w₁} {w₂} wᵣ}
                      {P = λ w ω → ΩT C' {w} ω} {P' = λ w ω → ΩT (IdTr.IdT T s t ŝ t̂ [ ρ ↑ ∘ cc eK ]T) {w} ω}
                      I₁.⟦ e' ⟧≈ I₂.⟦ e' ⟧≈ ⟦ e' ⟧≈ᴿ (Ω≈ e') {δ₁ , z₁} {δ₂ , z₂} (δᵣ , zᵣ) (δω , ž) l₁)
      ● AtG.bridgeG T s t ŝ t̂ gA {I₁.⟦ ρ ⟧S δ₁} {I₂.⟦ ρ ⟧S δ₂} (⟦ ρ ⟧Sᴿ δᵣ) (ΩS ρ δω) ẑ₁ l̂₁ (fst ptE (z₂ , zᵣ , ž))

  ----------------------------------------------------------------------
  -- Constancy: at a point whose relational reading along ρ is a given vᵣ
  -- (an inner path pv), the datum is rdG at vᵣ, which does not read δᵣ.
  -- This is the form the level-0 core needs: δ i := rdG at vᵣ i, fixed
  -- before the free face, while δᵣ varies with it.

  rdG-path : {X : Con} {A : Ty X} (T : Ty (X ▷ A)) (s t : Tm X A)
             (ŝ : Tm X (T [ ⟨ s ⟩ ]T)) (t̂ : Tm X (T [ ⟨ t ⟩ ]T)) (gA : GrG T)
             {γ₁ : I₁.⟦ X ⟧C} {γ₂ : I₂.⟦ X ⟧C} {γᵣ γᵣ' : ⟦ X ⟧Cᴿ γ₁ γ₂} (pv : γᵣ ≡ γᵣ') (γω : ΩC X γ₂)
             (q₁ : I₁.⟦ s ⟧t γ₁ ≡ I₁.⟦ t ⟧t γ₁) (l₁ : I₁.⟦ IdTr.IdT T s t ŝ t̂ ⟧T (γ₁ , q₁))
           → Σ (IdPt (AtG.rdG T s t ŝ t̂ gA {γ₁} {γ₂} γᵣ γω q₁ l₁) ≃ IdPt (AtG.rdG T s t ŝ t̂ gA {γ₁} {γ₂} γᵣ' γω q₁ l₁)) (λ e →
               (z : IdPt (AtG.rdG T s t ŝ t̂ gA {γ₁} {γ₂} γᵣ γω q₁ l₁))
             → IdLift (AtG.rdG T s t ŝ t̂ gA {γ₁} {γ₂} γᵣ γω q₁ l₁) z ≃ IdLift (AtG.rdG T s t ŝ t̂ gA {γ₁} {γ₂} γᵣ' γω q₁ l₁) (fst e z))
  rdG-path T s t ŝ t̂ gA refl γω q₁ l₁ = ≃-refl , (λ z → ≃-refl)

  module TrC {X Y : Con} (ρ : Sub X Y) {K' : Ty X} (C' : Ty (X ▷ K'))
             {A : Ty Y} (T : Ty (Y ▷ A)) (s t : Tm Y A)
             (ŝ : Tm Y (T [ ⟨ s ⟩ ]T)) (t̂ : Tm Y (T [ ⟨ t ⟩ ]T)) (gA : GrG T)
             (eK : K' ≈ Id A s t [ ρ ]T) (e' : C' ≈ IdTr.IdT T s t ŝ t̂ [ ρ ↑ ∘ cc eK ]T)
             {δ₁ : I₁.⟦ X ⟧C} {δ₂ : I₂.⟦ X ⟧C} (δᵣ : ⟦ X ⟧Cᴿ δ₁ δ₂) (δω : ΩC X δ₂)
             (z₁ : I₁.⟦ K' ⟧T δ₁) (l₁ : I₁.⟦ C' ⟧T (δ₁ , z₁))
             (vᵣ : ⟦ Y ⟧Cᴿ (I₁.⟦ ρ ⟧S δ₁) (I₂.⟦ ρ ⟧S δ₂)) (pv : ⟦ ρ ⟧Sᴿ δᵣ ≡ vᵣ) where

    -- The datum at vᵣ.
    rdV : IdArg
    rdV = AtG.rdG T s t ŝ t̂ gA {I₁.⟦ ρ ⟧S δ₁} {I₂.⟦ ρ ⟧S δ₂} vᵣ (ΩS ρ δω)
                  (TrG.ẑ₁ ρ C' T s t ŝ t̂ gA eK e' δᵣ δω z₁ l₁) (TrG.l̂₁ ρ C' T s t ŝ t̂ gA eK e' δᵣ δω z₁ l₁)

    private
      P = rdG-path T s t ŝ t̂ gA {I₁.⟦ ρ ⟧S δ₁} {I₂.⟦ ρ ⟧S δ₂} pv (ΩS ρ δω)
                   (TrG.ẑ₁ ρ C' T s t ŝ t̂ gA eK e' δᵣ δω z₁ l₁) (TrG.l̂₁ ρ C' T s t ŝ t̂ gA eK e' δᵣ δω z₁ l₁)

    ptV : TrG.CmpPt ρ C' T s t ŝ t̂ gA eK e' δᵣ δω z₁ l₁ ≃ IdPt rdV
    ptV = TrG.ptE ρ C' T s t ŝ t̂ gA eK e' δᵣ δω z₁ l₁ ● fst P

    liftV : (z : TrG.CmpPt ρ C' T s t ŝ t̂ gA eK e' δᵣ δω z₁ l₁)
          → TrG.LiftC ρ C' T s t ŝ t̂ gA eK e' δᵣ δω z₁ l₁ z ≃ IdLift rdV (fst ptV z)
    liftV z = TrG.liftE ρ C' T s t ŝ t̂ gA eK e' δᵣ δω z₁ l₁ z
            ● snd P (fst (TrG.ptE ρ C' T s t ŝ t̂ gA eK e' δᵣ δω z₁ l₁) z)
