{-# OPTIONS --two-level --without-K #-}

------------------------------------------------------------------------
-- The relational interpretation of a translated identity type is a type of
-- paths over, computed at generic terms.
--
-- Evaluated directly, it does not fit in memory, even at generic syntax: the
-- transport and the inverse inside IdT are coercions along conversion
-- derivations (≅→≈t chains), and the relational interpretation of a
-- conversion re-evaluates both sides' interpretations at every node.  So the
-- six coercions are named here, opaque (IdTN: Eτ, E₀, PTa, Eτ', Ed, Eπ); the
-- inverse and the transport in IdTr are these named terms by reflˢ (tπ-def).
-- Relational evaluation then stops at once at each named coercion, which is
-- discarded by K; the two sides' Interp values are outer equalities proved
-- apart, with the conversions unfolded.
------------------------------------------------------------------------

module Cayley.Correctness.Evaluation.RelationalIdentityType where

open import Agda.Primitive
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
open import Agda.Builtin.Unit
open import Cayley.Correctness.Syntax.Base
open Syntax
open import Cayley.Correctness.Syntax.Conversions
open import Cayley.Correctness.Translation.Generic using (module IdTr ; PathTo ; PathTo-at)
open import Cayley.Correctness.Evaluation.K4Template using (symJ ; trJ)
open import Cayley.Correctness.Syntax.RelationalModel
open import Cayley.Correctness.Evaluation.Generic using (module Ev ; _≅ᶠ_ ; hᶠ ; coe≅ᶠ ; ≅ᶠ-tr)
open import Cayley.Correctness.Evaluation.RelationalGeneric

------------------------------------------------------------------------
-- IdTr's inverse and transport, with their coercions named.

module IdTN {X : Con} {A' : Ty X} (T : Ty (X ▷ A')) (s t : Tm X A') where

  Y : Con
  Y = X ▷ Id A' s t

  wkY : Sub Y X
  wkY = wk

  opaque
    Eτ : Id A' s t [ wkY ]T ≈ IdV A' s [ wkY , t [ wkY ]t ]T
    Eτ = tr≈ Id[] (sym≈ (tr≈ IdV[] (IdC ([≈s] wk∘,) (≅→≈t (≅coe ≅∙ ≅[≈s] wk∘,)) (≅→≈t (≅coe ≅∙ ≅coe ≅∙ ≅vz)))))

  τN : Sub Y (X ▷ A' ▷ IdV A' s)
  τN = (wk , t [ wk ]t) , coe Eτ vz

  opaque
    E₀ : Id A' s s ≈ PathTo s s [ reflV s ]T
    E₀ = tr≈ (IdC (sym≈ [id]) refl≈t (≅→≈t (≅coe ≅∙ ≅sym ≅[id]))) (sym≈ (PathTo-at wk∘reflV))

    PTa : PathTo s s [ τN ]T ≈ Id (A' [ wk ]T) (t [ wk ]t) (s [ wk ]t)
    PTa = PathTo-at wk∘,

  symπN : Tm Y (Id (A' [ wk ]T) (t [ wk ]t) (s [ wk ]t))
  symπN = coe PTa (J (PathTo s s) (coe E₀ (rfl s)) [ τN ]t)

  opaque
    Eτ' : Id (A' [ wkY ]T) (t [ wkY ]t) (s [ wkY ]t) ≈ IdV A' t [ wkY , s [ wkY ]t ]T
    Eτ' = tr≈ (IdC refl≈ coe-refl coe-refl)
              (sym≈ (tr≈ IdV[] (IdC ([≈s] wk∘,) (≅→≈t (≅coe ≅∙ ≅[≈s] wk∘,)) (≅→≈t (≅coe ≅∙ ≅coe ≅∙ ≅vz)))))

  τ'N : Sub Y (X ▷ A' ▷ IdV A' t)
  τ'N = (wk , s [ wk ]t) , coe Eτ' symπN

  opaque
    Ed : T [ ⟨ t ⟩ ]T ≈ T [ wk ]T [ reflV t ]T
    Ed = sym≈ (tr≈ [∘] ([≈s] wk∘reflV))

    Eπ : T [ wk ]T [ τ'N ]T ≈ T [ ⟨ s ⟩ ]T [ wk ]T
    Eπ = tr≈ [∘] (tr≈ ([≈s] Q) (sym≈ [∘]))
      where
        Q : wk ∘ τ'N ≈s ⟨ s ⟩ ∘ wk
        Q = wk∘, ∙s sym≈s (,∘ ∙s ,C≅ id∘ (≅coe ≅∙ ≅[] ≅coe))

  tπN : (t̂ : Tm X (T [ ⟨ t ⟩ ]T)) → Tm Y (T [ ⟨ s ⟩ ]T [ wk ]T)
  tπN t̂ = coe Eπ (J (T [ wk ]T) (coe Ed t̂) [ τ'N ]t)

  -- IdTr's terms are these.
  opaque
    unfolding Eτ E₀ PTa Eτ' Ed Eπ
    tπ-def : (ŝ : Tm X (T [ ⟨ s ⟩ ]T)) (t̂ : Tm X (T [ ⟨ t ⟩ ]T)) → IdTr.tπ T s t ŝ t̂ ≡ˢ tπN t̂
    tπ-def ŝ t̂ = reflˢ

------------------------------------------------------------------------
-- The congruence of relational J in its base case and its path, by K.

JR≅ : {A₁ A₂ : Set} (R : A₁ → A₂ → Set) {a₁ : A₁} {a₂ : A₂} (aᵣ : R a₁ a₂)
      (C₁ : (y : A₁) → a₁ ≡ y → Set) (C₂ : (y : A₂) → a₂ ≡ y → Set)
      (Cᵣ : (y₁ : A₁) (y₂ : A₂) (yᵣ : R y₁ y₂) (q₁ : a₁ ≡ y₁) (q₂ : a₂ ≡ y₂)
          → PathOver2 R q₁ q₂ aᵣ yᵣ → C₁ y₁ q₁ → C₂ y₂ q₂ → Set)
      {d₁ d₁' : C₁ a₁ refl} {d₂ d₂' : C₂ a₂ refl}
      {dᵣ : Cᵣ a₁ a₂ aᵣ refl refl refl d₁ d₂} {dᵣ' : Cᵣ a₁ a₂ aᵣ refl refl refl d₁' d₂'}
      {y₁ : A₁} {y₂ : A₂} {yᵣ yᵣ' : R y₁ y₂} {q₁ q₁' : a₁ ≡ y₁} {q₂ q₂' : a₂ ≡ y₂}
      {qᵣ : PathOver2 R q₁ q₂ aᵣ yᵣ} {qᵣ' : PathOver2 R q₁' q₂' aᵣ yᵣ'}
    → d₁ ≡ᶠ d₁' → d₂ ≡ᶠ d₂' → dᵣ ≅ᶠ dᵣ' → yᵣ ≡ᶠ yᵣ' → q₁ ≡ᶠ q₁' → q₂ ≡ᶠ q₂' → qᵣ ≅ᶠ qᵣ'
    → JR R aᵣ C₁ C₂ Cᵣ dᵣ q₁ q₂ qᵣ ≅ᶠ JR R aᵣ C₁ C₂ Cᵣ dᵣ' q₁' q₂' qᵣ'
JR≅ R aᵣ C₁ C₂ Cᵣ reflᶠ reflᶠ (hᶠ reflᶠ reflᶠ) reflᶠ reflᶠ reflᶠ (hᶠ reflᶠ reflᶠ) = hᶠ reflᶠ reflᶠ

-- A path over, with its end moved along outer equalities of its value and
-- its path read through two coercions, by K.
PO2-tr : {A₁ A₂ : Set} (R : A₁ → A₂ → Set) {a₁ b₁ b₁' : A₁} {a₂ b₂ b₂' : A₂}
         (e₁ : b₁ ≡ᶠ b₁') (e₂ : b₂ ≡ᶠ b₂') {S₁ S₂ : Set}
         (W₁ : S₁ ≡ᶠ (a₁ ≡ b₁)) (W₂ : S₂ ≡ᶠ (a₂ ≡ b₂)) (E₁ : S₁ ≡ᶠ (a₁ ≡ b₁')) (E₂ : S₂ ≡ᶠ (a₂ ≡ b₂'))
         (P₁ : S₁) (P₂ : S₂) (x : R a₁ a₂) {y : R b₁ b₂} {y' : R b₁' b₂'} → y ≅ᶠ y'
       → PathOver2 R (coeᶠ W₁ P₁) (coeᶠ W₂ P₂) x y ≡ᶠ PathOver2 R (coeᶠ E₁ P₁) (coeᶠ E₂ P₂) x y'
PO2-tr R reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ P₁ P₂ x (hᶠ reflᶠ reflᶠ) = reflᶠ

------------------------------------------------------------------------

module _ {Ob : Set} (H K : Ob → Ob → Set)
         (m : (a b c : Ob) → H b c → H a b → H a c) (n : (a b c : Ob) → K b c → K a b → K a c)
         (F : (a b : Ob) → H a b → K a b)
         (φ : (a b c : Ob) (g : H b c) (f : H a b) → F a c (m a b c g f) ≡ n a b c (F b c g) (F a b f)) where

  open RelModel {Ob} H K m n F φ
  open TmplR H K m n F φ

  ≡ˢ→≅ᴿ : {Γ : Con} {A : Ty Γ} {t t' : Tm Γ A} → t ≡ˢ t' → {γ₁ : I₁.⟦ Γ ⟧C} {γ₂ : I₂.⟦ Γ ⟧C} (γᵣ : ⟦ Γ ⟧Cᴿ γ₁ γ₂)
        → ⟦ t ⟧tᴿ γᵣ ≅ᶠ ⟦ t' ⟧tᴿ γᵣ
  ≡ˢ→≅ᴿ reflˢ γᵣ = hᶠ reflᶠ reflᶠ

  module IdTᴿ {X : Con} {A' : Ty X} (T : Ty (X ▷ A')) (s t : Tm X A') (ŝ : Tm X (T [ ⟨ s ⟩ ]T)) (t̂ : Tm X (T [ ⟨ t ⟩ ]T))
              {γ₁ : I₁.⟦ X ⟧C} {γ₂ : I₂.⟦ X ⟧C} (γᵣ : ⟦ X ⟧Cᴿ γ₁ γ₂)
              {q₁ : I₁.⟦ s ⟧t γ₁ ≡ I₁.⟦ t ⟧t γ₁} {q₂ : I₂.⟦ s ⟧t γ₂ ≡ I₂.⟦ t ⟧t γ₂}
              (qᵣ : PathOver2 (⟦ A' ⟧Tᴿ γᵣ) q₁ q₂ (⟦ s ⟧tᴿ γᵣ) (⟦ t ⟧tᴿ γᵣ)) where

    open IdTN T s t

    -- The two sides, with the conversions unfolded.
    opaque
      unfolding lazyᶠ Eτ E₀ PTa Eτ' Ed
      Fτ₁ : I₁.⟦ coe Eτ vz ⟧t (γ₁ , q₁) ≡ᶠ q₁
      Fτ₁ = reflᶠ
      Fτ₂ : I₂.⟦ coe Eτ vz ⟧t (γ₂ , q₂) ≡ᶠ q₂
      Fτ₂ = reflᶠ
      F₀₁ : I₁.⟦ coe E₀ (rfl s) ⟧t γ₁ ≡ᶠ refl
      F₀₁ = reflᶠ
      F₀₂ : I₂.⟦ coe E₀ (rfl s) ⟧t γ₂ ≡ᶠ refl
      F₀₂ = reflᶠ
      Fσ₁ : I₁.⟦ coe Eτ' symπN ⟧t (γ₁ , q₁) ≡ᶠ symJ q₁
      Fσ₁ = reflᶠ
      Fσ₂ : I₂.⟦ coe Eτ' symπN ⟧t (γ₂ , q₂) ≡ᶠ symJ q₂
      Fσ₂ = reflᶠ
      Fd₁ : I₁.⟦ coe Ed t̂ ⟧t γ₁ ≡ᶠ I₁.⟦ t̂ ⟧t γ₁
      Fd₁ = reflᶠ
      Fd₂ : I₂.⟦ coe Ed t̂ ⟧t γ₂ ≡ᶠ I₂.⟦ t̂ ⟧t γ₂
      Fd₂ = reflᶠ

    -- The inverse, relationally.
    symπᴿ : ⟦ coe Eτ' symπN ⟧tᴿ {γ₁ , q₁} {γ₂ , q₂} (γᵣ , qᵣ) ≅ᶠ symJR (⟦ A' ⟧Tᴿ γᵣ) q₁ q₂ qᵣ
    symπᴿ =
      ≅ᶠ-tr (coeᴿ≅ Eτ' symπN {γ₁ , q₁} {γ₂ , q₂} (γᵣ , qᵣ))
      (≅ᶠ-tr (coeᴿ≅ PTa (J (PathTo s s) (coe E₀ (rfl s)) [ τN ]t) {γ₁ , q₁} {γ₂ , q₂} (γᵣ , qᵣ))
             (JR≅ (⟦ A' ⟧Tᴿ γᵣ) (⟦ s ⟧tᴿ γᵣ) _ _ _ F₀₁ F₀₂ (coe≅ᶠ _ _) reflᶠ Fτ₁ Fτ₂ (coe≅ᶠ _ _)))

    -- The transport, relationally.
    tπᴿ : ⟦ IdTr.tπ T s t ŝ t̂ ⟧tᴿ {γ₁ , q₁} {γ₂ , q₂} (γᵣ , qᵣ)
          ≅ᶠ trJR (⟦ A' ⟧Tᴿ γᵣ) (λ z → I₁.⟦ T ⟧T (γ₁ , z)) (λ z → I₂.⟦ T ⟧T (γ₂ , z))
                  (λ z₁ z₂ zᵣ → ⟦ T ⟧Tᴿ {γ₁ , z₁} {γ₂ , z₂} (γᵣ , zᵣ))
                  (symJ q₁) (symJ q₂) (symJR (⟦ A' ⟧Tᴿ γᵣ) q₁ q₂ qᵣ) (⟦ t̂ ⟧tᴿ γᵣ)
    tπᴿ =
      ≅ᶠ-tr (≡ˢ→≅ᴿ (tπ-def ŝ t̂) {γ₁ , q₁} {γ₂ , q₂} (γᵣ , qᵣ))
      (≅ᶠ-tr (coeᴿ≅ Eπ (J (T [ wk ]T) (coe Ed t̂) [ τ'N ]t) {γ₁ , q₁} {γ₂ , q₂} (γᵣ , qᵣ))
             (JR≅ (⟦ A' ⟧Tᴿ γᵣ) (⟦ t ⟧tᴿ γᵣ) _ _ _ Fd₁ Fd₂ (coe≅ᶠ _ _) reflᶠ Fσ₁ Fσ₂ symπᴿ))

    -- The transport on each side, with the conversions unfolded.
    opaque
      unfolding lazyᶠ
      Tπ₁ : I₁.⟦ IdTr.tπ T s t ŝ t̂ ⟧t (γ₁ , q₁) ≡ᶠ trJ (λ z → I₁.⟦ T ⟧T (γ₁ , z)) (symJ q₁) (I₁.⟦ t̂ ⟧t γ₁)
      Tπ₁ = reflᶠ
      Tπ₂ : I₂.⟦ IdTr.tπ T s t ŝ t̂ ⟧t (γ₂ , q₂) ≡ᶠ trJ (λ z → I₂.⟦ T ⟧T (γ₂ , z)) (symJ q₂) (I₂.⟦ t̂ ⟧t γ₂)
      Tπ₂ = reflᶠ

    -- The translated identity type at q: paths over q from ŝ to the
    -- transport of t̂ back along q (pointwise, each side read through
    -- Evaluation.Generic's IdT-β).  lazyᶠ stays folded here: unfolded, it lets the
    -- relational coercions along IdC conversions evaluate.
    opaque
      unfolding IdTr.IdT
      IdT-βᴿ : (P₁ : I₁.⟦ IdTr.IdT T s t ŝ t̂ ⟧T (γ₁ , q₁)) (P₂ : I₂.⟦ IdTr.IdT T s t ŝ t̂ ⟧T (γ₂ , q₂))
             → ⟦ IdTr.IdT T s t ŝ t̂ ⟧Tᴿ {γ₁ , q₁} {γ₂ , q₂} (γᵣ , qᵣ) P₁ P₂
               ≡ᶠ PathOver2 (⟦ T ⟧Tᴿ (γᵣ , ⟦ s ⟧tᴿ γᵣ))
                            (coeᶠ (Ev.IdT-β H m T s t ŝ t̂ γ₁ q₁) P₁) (coeᶠ (Ev.IdT-β K n T s t ŝ t̂ γ₂ q₂) P₂)
                            (⟦ ŝ ⟧tᴿ γᵣ)
                            (trJR (⟦ A' ⟧Tᴿ γᵣ) (λ z → I₁.⟦ T ⟧T (γ₁ , z)) (λ z → I₂.⟦ T ⟧T (γ₂ , z))
                                  (λ z₁ z₂ zᵣ → ⟦ T ⟧Tᴿ {γ₁ , z₁} {γ₂ , z₂} (γᵣ , zᵣ))
                                  (symJ q₁) (symJ q₂) (symJR (⟦ A' ⟧Tᴿ γᵣ) q₁ q₂ qᵣ) (⟦ t̂ ⟧tᴿ γᵣ))
      IdT-βᴿ P₁ P₂ = PO2-tr (⟦ T ⟧Tᴿ (γᵣ , ⟦ s ⟧tᴿ γᵣ)) Tπ₁ Tπ₂ reflᶠ reflᶠ
                            (Ev.IdT-β H m T s t ŝ t̂ γ₁ q₁) (Ev.IdT-β K n T s t ŝ t̂ γ₂ q₂) P₁ P₂ (⟦ ŝ ⟧tᴿ γᵣ) tπᴿ
