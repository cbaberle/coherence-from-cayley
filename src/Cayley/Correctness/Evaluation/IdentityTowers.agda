{-# OPTIONS --two-level --without-K --lossy-unification --termination-depth=2 #-}

------------------------------------------------------------------------
-- At an iterated identity type over a type of arrows, the evaluation
-- relation is a one-to-one correspondence over the worlds.
--
-- Fam: a context Γ with a fixed relational point γᵣ over (x , γ₂) and a root
-- object r; for every world i = (y , w) of r, a translated point δ i whose
-- source projection is x along E i, an Ω point ω i whose root world is w (ωr
-- i), and evidence e i at the base world y.  CorrA A says that the
-- evaluation relation at A, read at the fixed relational point (Qx), is a
-- correspondence (Corr in Evaluation.Correspondences) over these worlds.
--
--   * CorrHom: at hom r d, from HomBase in Evaluation.Correspondences
--     through the relational object paths (corrP), EvHomΩ with all its paths
--     free (HomPt; the coercion of the translated hom may depend on the
--     source value, and its loops are reflᶠ by outer K), and E and the
--     root's Ω world matched (HomX);
--   * CorrId: at Id A s t, by IdCorr' in Evaluation.Correspondences at the
--     ends' fundamental lemma (sᴱx), read through IdT-β (fTx, fQx);
--   * CorrConv: along a conversion, through ⟦ e ⟧≈ᴿ, Ω≈, 𝒞≈ and Ev≈
--     (CorrCong);
--   * CorrTw: at every identity tower over hom out of r (Tw in
--     Translation.CellShapes).
--
-- Everything is generic in the context and the family; at a level of
-- the tower the family is the canonical evidence over the free first
-- world.
------------------------------------------------------------------------

module Cayley.Correctness.Evaluation.IdentityTowers where

open import Agda.Primitive
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
open import Cayley.Correctness.Syntax.Base
open Syntax
open import Cayley.Correctness.Translation.Translation
open import Cayley.Correctness.Syntax.RelationalModel
open import Cayley.Correctness.Evaluation.StrictLifts using (PO ; module Omega ; hapΩ)
open import Cayley.Correctness.Evaluation.EvaluationRelation
open import Cayley.Correctness.Evaluation.Generic using (module Ev ; coe≅ᶠ ; ≅ᶠ-sym)
open import Cayley.Correctness.Evaluation.K4Template using (symJ ; trJ)
open import Cayley.Foundations.Prelude using (_≃_ ; ≃-refl ; happly ; _∙_ ; isEquiv ; qinv→isEquiv)
open import Cayley.Foundations.Equivalences using (Π-fib)
open import Cayley.Correctness.Evaluation.Correspondences
open import Cayley.Correctness.Translation.CellShapes using (Tw ; twHom ; twId ; twConv)
open import Cayley.Correctness.Syntax.Conversions using (reflˢ)
import Cayley.Recursion.Step as RCo

-- An outer equality of types, as an equivalence.
coeᶠ-isEquiv : {X Y : Set} (P : X ≡ᶠ Y) → isEquiv (coeᶠ P)
coeᶠ-isEquiv reflᶠ = qinv→isEquiv (λ y → y) (λ _ → refl) (λ _ → refl)

≡ᶠ→≃ : {X Y : Set} → X ≡ᶠ Y → X ≃ Y
≡ᶠ→≃ P = coeᶠ P , coeᶠ-isEquiv P

coe-sym-coe : {X Y : Set} (P : X ≡ᶠ Y) (y : Y) → coeᶠ P (coeᶠ (symᶠ P) y) ≡ᶠ y
coe-sym-coe reflᶠ y = reflᶠ

-- Transfer of a correspondence along fibrewise equivalences of the
-- translated side and of the evaluation relation.
CorrTrT : {I A₁ A₂ : Set} {R : A₁ → A₂ → Set} {W : I → A₂ → Set} {T T' : I → A₁ → Set}
          {Q : (i : I) (a₁ : A₁) (a₂ : A₂) → R a₁ a₂ → W i a₂ → T i a₁ → Set}
          {Q' : (i : I) (a₁ : A₁) (a₂ : A₂) → R a₁ a₂ → W i a₂ → T' i a₁ → Set}
        → Corr R W T Q → (fT : (i : I) (a₁ : A₁) → T i a₁ ≃ T' i a₁)
        → ((i : I) (a₁ : A₁) (a₂ : A₂) (aᵣ : R a₁ a₂) (ǎ : W i a₂) (â : T i a₁) → Q i a₁ a₂ aᵣ ǎ â ≃ Q' i a₁ a₂ aᵣ ǎ (fst (fT i a₁) â))
        → Corr R W T' Q'
CorrTrT corr fT fQ a₁ a₂ ǎ = OTO-tr (corr a₁ a₂ ǎ) (Π-fib (λ i → fT i a₁)) (λ aᵣ â → Π-fib (λ i → fQ i a₁ _ aᵣ (ǎ i) (â i)))

-- The same, of the Ω side.
CorrTrW : {I A₁ A₂ : Set} {R : A₁ → A₂ → Set} {W W' : I → A₂ → Set} {T : I → A₁ → Set}
          {Q : (i : I) (a₁ : A₁) (a₂ : A₂) → R a₁ a₂ → W i a₂ → T i a₁ → Set}
          {Q' : (i : I) (a₁ : A₁) (a₂ : A₂) → R a₁ a₂ → W' i a₂ → T i a₁ → Set}
        → Corr R W T Q → (fW : (i : I) (a₂ : A₂) → W' i a₂ ≃ W i a₂)
        → ((i : I) (a₁ : A₁) (a₂ : A₂) (aᵣ : R a₁ a₂) (ǎ : W' i a₂) (â : T i a₁) → Q i a₁ a₂ aᵣ (fst (fW i a₂) ǎ) â ≃ Q' i a₁ a₂ aᵣ ǎ â)
        → Corr R W' T Q'
CorrTrW corr fW fQ a₁ a₂ ǎ =
  OTO-tr (corr a₁ a₂ (λ i → fst (fW i a₂) (ǎ i))) ≃-refl (λ aᵣ â → Π-fib (λ i → fQ i a₁ a₂ aᵣ (ǎ i) (â i)))

-- A correspondence along outer equations of all its parts.
CorrCong : {I A₁ A₁' A₂ A₂' : Set} (P₁ : A₁ ≡ᶠ A₁') (P₂ : A₂ ≡ᶠ A₂')
           {R : A₁ → A₂ → Set} {R' : A₁' → A₂' → Set} {W : I → A₂ → Set} {W' : I → A₂' → Set}
           {T : I → A₁ → Set} {T' : I → A₁' → Set}
           {Q : (i : I) (a₁ : A₁) (a₂ : A₂) → R a₁ a₂ → W i a₂ → T i a₁ → Set}
           {Q' : (i : I) (a₁ : A₁') (a₂ : A₂') → R' a₁ a₂ → W' i a₂ → T' i a₁ → Set}
           (eR : (a₁ : A₁) (a₂ : A₂) → R a₁ a₂ ≡ᶠ R' (coeᶠ P₁ a₁) (coeᶠ P₂ a₂))
           (eW : (i : I) (a₂ : A₂) → W i a₂ ≡ᶠ W' i (coeᶠ P₂ a₂))
           (eT : (i : I) (a₁ : A₁) → T i a₁ ≡ᶠ T' i (coeᶠ P₁ a₁))
           (eQ : (i : I) (a₁ : A₁) (a₂ : A₂) (aᵣ : R a₁ a₂) (ǎ : W i a₂) (â : T i a₁)
               → Q i a₁ a₂ aᵣ ǎ â ≡ᶠ Q' i (coeᶠ P₁ a₁) (coeᶠ P₂ a₂) (coeᶠ (eR a₁ a₂) aᵣ) (coeᶠ (eW i a₂) ǎ) (coeᶠ (eT i a₁) â))
         → Corr R W T Q → Corr R' W' T' Q'
CorrCong {I} reflᶠ reflᶠ {R} {R'} {W} {W'} {T} {T'} {Q} {Q'} eR eW eT eQ corr a₁ a₂ ǎ' =
  OTO-trA (OTO-tr (corr a₁ a₂ ǎ) (Π-fib (λ i → ≡ᶠ→≃ (eT i a₁))) (λ aᵣ â → Π-fib (λ i → fQ i aᵣ (â i))))
          (≡ᶠ→≃ (eR a₁ a₂)) (λ aᵣ â' → ≃-refl)
  where
    ǎ : (i : I) → W i a₂
    ǎ i = coeᶠ (symᶠ (eW i a₂)) (ǎ' i)
    fQ : (i : I) (aᵣ : R a₁ a₂) (â : T i a₁)
       → Q i a₁ a₂ aᵣ (ǎ i) â ≃ Q' i a₁ a₂ (coeᶠ (eR a₁ a₂) aᵣ) (ǎ' i) (coeᶠ (eT i a₁) â)
    fQ i aᵣ â = ≡ᶠ→≃ (trᶠ (eQ i a₁ a₂ aᵣ (ǎ i) â)
                         (apᶠ (λ z → Q' i a₁ a₂ (coeᶠ (eR a₁ a₂) aᵣ) z (coeᶠ (eT i a₁) â)) (coe-sym-coe (eW i a₂) (ǎ' i))))

------------------------------------------------------------------------

module _ {Ob : Set} (H : Ob → Ob → Set) (m : (a b c : Ob) → H b c → H a b → H a c)
         (φ : (a b c : Ob) (g : H b c) (f : H a b)
            → RCo.L Ob m a c (m a b c g f)
              ≡ RCo.famcomp Ob (RCo.YonP Ob H) a b c (RCo.L Ob m b c g) (RCo.L Ob m a b f)) where

  open RelModel {Ob} H (RCo.Yon Ob H) m (RCo.famcomp Ob (RCo.YonP Ob H)) (RCo.L Ob m) φ

  ----------------------------------------------------------------------
  -- Values read along an outer equation E of the source point, defined
  -- on reflᶠ (so that, at E = reflᶠ, they are the uncoerced ones).

  module _ {Γ : Con} (y : Ob) where

    EA : (A : Ty Γ) {δ : I₁.⟦ 𝒞C Γ ⟧C} {x : I₁.⟦ Γ ⟧C} (E : I₁.⟦ 𝒞p Γ ⟧S δ ≡ᶠ x) → I₁.⟦ A ⟧T x ≡ᶠ I₁.⟦ A ⟧T (I₁.⟦ 𝒞p Γ ⟧S δ)
    EA A E = apᶠ I₁.⟦ A ⟧T (symᶠ E)

    -- The evaluation relation at a fixed relational point over x.
    Qx : (A : Ty Γ) {δ : I₁.⟦ 𝒞C Γ ⟧C} {x : I₁.⟦ Γ ⟧C} (E : I₁.⟦ 𝒞p Γ ⟧S δ ≡ᶠ x) {γ₂ : I₂.⟦ Γ ⟧C}
         {γᵣ : ⟦ Γ ⟧Cᴿ x γ₂} {ω : Omega.ΩC H y Γ γ₂} (e : EvC H m φ y Γ δ γ₂ (coeCᴿ H m φ y (symᶠ E) γᵣ) ω)
         (a₁ : I₁.⟦ A ⟧T x) (a₂ : I₂.⟦ A ⟧T γ₂) → ⟦ A ⟧Tᴿ γᵣ a₁ a₂ → Omega.ΩT H y A ω a₂
       → I₁.⟦ 𝒞T A ⟧T (δ , coeᶠ (EA A E) a₁) → Set
    Qx A E e a₁ a₂ aᵣ ǎ â = EvT H m φ y A e (trRel H m φ y A (symᶠ E) (EA A E) aᵣ) ǎ â

    ŝx : {A : Ty Γ} (s : Tm Γ A) (δ : I₁.⟦ 𝒞C Γ ⟧C) {x : I₁.⟦ Γ ⟧C} (E : I₁.⟦ 𝒞p Γ ⟧S δ ≡ᶠ x)
       → I₁.⟦ 𝒞T A ⟧T (δ , coeᶠ (EA A E) (I₁.⟦ s ⟧t x))
    ŝx s δ reflᶠ = I₁.⟦ 𝒞t s ⟧t δ

    sᴱx : {A : Ty Γ} (s : Tm Γ A) (δ : I₁.⟦ 𝒞C Γ ⟧C) {x : I₁.⟦ Γ ⟧C} (E : I₁.⟦ 𝒞p Γ ⟧S δ ≡ᶠ x) {γ₂ : I₂.⟦ Γ ⟧C}
          {γᵣ : ⟦ Γ ⟧Cᴿ x γ₂} {ω : Omega.ΩC H y Γ γ₂} (e : EvC H m φ y Γ δ γ₂ (coeCᴿ H m φ y (symᶠ E) γᵣ) ω)
        → Qx A E e (I₁.⟦ s ⟧t x) (I₂.⟦ s ⟧t γ₂) (⟦ s ⟧tᴿ γᵣ) (Omega.Ωt H y s ω) (ŝx s δ E)
    sᴱx s δ reflᶠ e = FL H m φ y s e

    -- The identity level's translated type and relation, from the
    -- generic paths-over form.
    fTx : {A : Ty Γ} (s t : Tm Γ A) (δ : I₁.⟦ 𝒞C Γ ⟧C) {x : I₁.⟦ Γ ⟧C} (E : I₁.⟦ 𝒞p Γ ⟧S δ ≡ᶠ x)
          (p₁ : I₁.⟦ s ⟧t x ≡ I₁.⟦ t ⟧t x)
        → (ŝx s δ E ≡ trJ (λ z → I₁.⟦ 𝒞T A ⟧T (δ , coeᶠ (EA A E) z)) (symJ p₁) (ŝx t δ E))
          ≃ I₁.⟦ 𝒞T (Id A s t) ⟧T (δ , coeᶠ (EA (Id A s t) E) p₁)
    fTx {A} s t δ reflᶠ p₁ = ≡ᶠ→≃ (symᶠ (Ev.IdT-β H m (𝒞T A) (s [ 𝒞p Γ ]t) (t [ 𝒞p Γ ]t) (𝒞t s) (𝒞t t) δ p₁))

    fQx : {A : Ty Γ} (s t : Tm Γ A) (δ : I₁.⟦ 𝒞C Γ ⟧C) {x : I₁.⟦ Γ ⟧C} (E : I₁.⟦ 𝒞p Γ ⟧S δ ≡ᶠ x) {γ₂ : I₂.⟦ Γ ⟧C}
          {γᵣ : ⟦ Γ ⟧Cᴿ x γ₂} {ω : Omega.ΩC H y Γ γ₂} (e : EvC H m φ y Γ δ γ₂ (coeCᴿ H m φ y (symᶠ E) γᵣ) ω)
          (p₁ : I₁.⟦ s ⟧t x ≡ I₁.⟦ t ⟧t x) (p₂ : I₂.⟦ s ⟧t γ₂ ≡ I₂.⟦ t ⟧t γ₂)
          (pᵣ : PathOver2 (⟦ A ⟧Tᴿ γᵣ) p₁ p₂ (⟦ s ⟧tᴿ γᵣ) (⟦ t ⟧tᴿ γᵣ))
          (p̌ : PO (Omega.ΩT H y A ω) p₂ (Omega.Ωt H y s ω) (Omega.Ωt H y t ω))
          (p̂ : ŝx s δ E ≡ trJ (λ z → I₁.⟦ 𝒞T A ⟧T (δ , coeᶠ (EA A E) z)) (symJ p₁) (ŝx t δ E))
        → POE (⟦ A ⟧Tᴿ γᵣ) (Omega.ΩT H y A ω) (λ z → I₁.⟦ 𝒞T A ⟧T (δ , coeᶠ (EA A E) z)) (Qx A E e)
              p₁ p₂ pᵣ p̌ p̂ (sᴱx s δ E e) (sᴱx t δ E e)
          ≃ Qx (Id A s t) E e p₁ p₂ pᵣ p̌ (fst (fTx s t δ E p₁) p̂)
    fQx {A} s t δ reflᶠ {γᵣ = γᵣ} {ω} e p₁ p₂ pᵣ p̌ p̂ =
      ≡ᶠ→≃ (apᶠ (λ z → POE (⟦ A ⟧Tᴿ γᵣ) (Omega.ΩT H y A ω) (λ z → I₁.⟦ 𝒞T A ⟧T (δ , z)) (λ a₁ a₂ aᵣ ǎ â → EvT H m φ y A e aᵣ ǎ â)
                         p₁ p₂ pᵣ p̌ z (FL H m φ y s e) (FL H m φ y t e))
                (symᶠ (coe-sym-coe (Ev.IdT-β H m (𝒞T A) (s [ 𝒞p Γ ]t) (t [ 𝒞p Γ ]t) (𝒞t s) (𝒞t t) δ p₁) p̂)))

    -- Along a conversion of the type.
    eTx : {A A' : Ty Γ} (eq : A ≈ A') (δ : I₁.⟦ 𝒞C Γ ⟧C) {x : I₁.⟦ Γ ⟧C} (E : I₁.⟦ 𝒞p Γ ⟧S δ ≡ᶠ x) (a₁ : I₁.⟦ A ⟧T x)
        → I₁.⟦ 𝒞T A ⟧T (δ , coeᶠ (EA A E) a₁) ≡ᶠ I₁.⟦ 𝒞T A' ⟧T (δ , coeᶠ (EA A' E) (coeᶠ (hap I₁.⟦ eq ⟧≈ x) a₁))
    eTx {A} {A'} eq δ reflᶠ a₁ =
      trᶠ (hap I₁.⟦ 𝒞≈ eq ⟧≈ (δ , a₁))
          (apᶠ (λ z → I₁.⟦ 𝒞T A' ⟧T (δ , z)) (coeIrr H m φ y _ (hap I₁.⟦ eq ⟧≈ (I₁.⟦ 𝒞p Γ ⟧S δ)) a₁))

    eQx : {A A' : Ty Γ} (eq : A ≈ A') (δ : I₁.⟦ 𝒞C Γ ⟧C) {x : I₁.⟦ Γ ⟧C} (E : I₁.⟦ 𝒞p Γ ⟧S δ ≡ᶠ x) {γ₂ : I₂.⟦ Γ ⟧C}
          {γᵣ : ⟦ Γ ⟧Cᴿ x γ₂} {ω : Omega.ΩC H y Γ γ₂} (e : EvC H m φ y Γ δ γ₂ (coeCᴿ H m φ y (symᶠ E) γᵣ) ω)
          (a₁ : I₁.⟦ A ⟧T x) (a₂ : I₂.⟦ A ⟧T γ₂) (aᵣ : ⟦ A ⟧Tᴿ γᵣ a₁ a₂) (ǎ : Omega.ΩT H y A ω a₂)
          (â : I₁.⟦ 𝒞T A ⟧T (δ , coeᶠ (EA A E) a₁))
        → Qx A E e a₁ a₂ aᵣ ǎ â
          ≡ᶠ Qx A' E e (coeᶠ (hap I₁.⟦ eq ⟧≈ x) a₁) (coeᶠ (hap I₂.⟦ eq ⟧≈ γ₂) a₂)
                (coeᶠ (hap5 ⟦ eq ⟧≈ᴿ x γ₂ γᵣ a₁ a₂) aᵣ) (coeᶠ (hapΩ (Omega.Ω≈ H y eq) γ₂ ω a₂) ǎ)
                (coeᶠ (eTx eq δ E a₁) â)
    eQx eq δ reflᶠ {γ₂} {γᵣ} {ω} e a₁ a₂ aᵣ ǎ â =
      Ev≈ H m φ y eq e (≅ᶠ-sym (coe≅ᶠ _ a₁)) (≅ᶠ-sym (coe≅ᶠ _ a₂)) (≅ᶠ-sym (coe≅ᶠ _ aᵣ)) (≅ᶠ-sym (coe≅ᶠ _ ǎ)) (≅ᶠ-sym (coe≅ᶠ _ â))

  ----------------------------------------------------------------------
  -- The base, with the relational object paths free.

  HT : {a₁ b₁ a₂ b₂ : Ob} → a₁ ≡ a₂ → b₁ ≡ b₂ → (y : Ob) → H y a₂ → H y b₂ → H a₁ b₁ → Set
  HT refl refl y w wb u₁ = m y _ _ u₁ w ≡ wb

  HQ : {a₁ b₁ a₂ b₂ : Ob} (pa : a₁ ≡ a₂) (pb : b₁ ≡ b₂) (y : Ob) (w : H y a₂) (wb : H y b₂)
       (u₁ : H a₁ b₁) (u₂ : RCo.Yon Ob H a₂ b₂) → homR pa pb u₁ u₂ → u₂ y w ≡ wb → HT pa pb y w wb u₁ → Set
  HQ refl refl y w wb u₁ u₂ uᵣ ǔ û = happly (happly uᵣ y) w ∙ ǔ ≡ û

  corrP : {a₁ b₁ a₂ b₂ : Ob} (pa : a₁ ≡ a₂) (pb : b₁ ≡ b₂) (wb : (i : Σ Ob (λ y → H y a₂)) → H (fst i) b₂)
        → Corr (homR pa pb) (λ i u₂ → u₂ (fst i) (snd i) ≡ wb i) (λ i → HT pa pb (fst i) (snd i) (wb i))
               (λ i → HQ pa pb (fst i) (snd i) (wb i))
  corrP {a₁} {b₁} refl refl wb = HomBase.homCorr H m a₁ b₁ wb

  -- EvHomΩ, with all its paths free, is the path-general base.  The
  -- coercion of the translated hom may depend on the source value; its
  -- loops are reflᶠ (outer K).
  HomPt : (y : Ob) {a₁ b₁ a' b' a₂ b₂ y₁ : Ob} (eA : a₁ ≡ᶠ a') (eB : b₁ ≡ᶠ b') (E : H a₁ b₁ → H a₁ b₁ ≡ᶠ H a' b')
          (ŵa : H y₁ a') (ŵb : H y₁ b') (pa : a₁ ≡ a₂) (pb : b₁ ≡ b₂) (py : y₁ ≡ y) (w₂ : H y a₂) (ŵb₂ : H y b₂)
          (qa : WO3 {H = H} eA py pa ŵa w₂) (qb : WO3 {H = H} eB py pb ŵb ŵb₂)
        → Σ ((u₁ : H a₁ b₁) → HT pa pb y w₂ ŵb₂ u₁ ≃ (m y₁ a' b' (coeᶠ (E u₁) u₁) ŵa ≡ ŵb))
            (λ fT → (u₁ : H a₁ b₁) (u₂ : RCo.Yon Ob H a₂ b₂) (uᵣ : homR pa pb u₁ u₂) (ǔ : u₂ y w₂ ≡ ŵb₂)
                    (û : HT pa pb y w₂ ŵb₂ u₁)
                  → HQ pa pb y w₂ ŵb₂ u₁ u₂ uᵣ ǔ û ≃ EvHomΩ H m φ y eA eB (E u₁) ŵa ŵb (fst (fT u₁) û) pa pb uᵣ py w₂ ŵb₂ qa qb ǔ)
  HomPt y {a₁} {b₁} reflᶠ reflᶠ E ŵa ŵb refl refl refl w₂ ŵb₂ refl refl =
    (λ u₁ → loopT u₁ (E u₁)) , (λ u₁ u₂ uᵣ ǔ û → loopQ u₁ u₂ uᵣ ǔ û (E u₁))
    where
      loopT : (u₁ : H a₁ b₁) (P : H a₁ b₁ ≡ᶠ H a₁ b₁) → (m y a₁ b₁ u₁ w₂ ≡ ŵb₂) ≃ (m y a₁ b₁ (coeᶠ P u₁) w₂ ≡ ŵb₂)
      loopT u₁ reflᶠ = ≃-refl
      loopQ : (u₁ : H a₁ b₁) (u₂ : RCo.Yon Ob H a₁ b₁) (uᵣ : homR refl refl u₁ u₂) (ǔ : u₂ y w₂ ≡ ŵb₂)
              (û : m y a₁ b₁ u₁ w₂ ≡ ŵb₂) (P : H a₁ b₁ ≡ᶠ H a₁ b₁)
            → HQ refl refl y w₂ ŵb₂ u₁ u₂ uᵣ ǔ û
              ≃ EvHomΩ H m φ y reflᶠ reflᶠ P w₂ ŵb₂ (fst (loopT u₁ P) û) refl refl uᵣ refl w₂ ŵb₂ refl refl ǔ
      loopQ u₁ u₂ uᵣ ǔ û reflᶠ = ≃-refl

  -- At a type hom r d over Γ, along E and the root's Ω world.
  module _ {Γ : Con} (y : Ob) (r d : Obj Γ) where

    HomX : (δ : I₁.⟦ 𝒞C Γ ⟧C) {x : I₁.⟦ Γ ⟧C} (E : I₁.⟦ 𝒞p Γ ⟧S δ ≡ᶠ x) {γ₂ : I₂.⟦ Γ ⟧C} {γᵣ : ⟦ Γ ⟧Cᴿ x γ₂}
           {ω : Omega.ΩC H y Γ γ₂} (e : EvC H m φ y Γ δ γ₂ (coeCᴿ H m φ y (symᶠ E) γᵣ) ω)
           {w : H y (I₂.⟦ r ⟧o γ₂)} (ωr : Omega.Ωo H y r ω ≡ᶠ w)
         → Σ ((u₁ : I₁.⟦ hom r d ⟧T x) → HT (⟦ r ⟧oᴿ γᵣ) (⟦ d ⟧oᴿ γᵣ) y w (Omega.Ωo H y d ω) u₁
                                          ≃ I₁.⟦ 𝒞T (hom r d) ⟧T (δ , coeᶠ (EA y (hom r d) E) u₁))
             (λ fT → (u₁ : I₁.⟦ hom r d ⟧T x) (u₂ : I₂.⟦ hom r d ⟧T γ₂) (uᵣ : ⟦ hom r d ⟧Tᴿ γᵣ u₁ u₂)
                     (ǎ : Omega.ΩT H y (hom r d) ω u₂) (û : HT (⟦ r ⟧oᴿ γᵣ) (⟦ d ⟧oᴿ γᵣ) y w (Omega.Ωo H y d ω) u₁)
                   → HQ (⟦ r ⟧oᴿ γᵣ) (⟦ d ⟧oᴿ γᵣ) y w (Omega.Ωo H y d ω) u₁ u₂ uᵣ
                        (coeᶠ (apᶠ (λ v → u₂ y v ≡ Omega.Ωo H y d ω) ωr) ǎ) û
                     ≃ Qx y (hom r d) E e u₁ u₂ uᵣ ǎ (fst (fT u₁) û))
    HomX δ reflᶠ {γᵣ = γᵣ} {ω} e reflᶠ =
      HomPt y _ _ _ _ _ (⟦ r ⟧oᴿ γᵣ) (⟦ d ⟧oᴿ γᵣ) (EvW H m φ y e) (Omega.Ωo H y r ω) (Omega.Ωo H y d ω)
            (EvO H m φ y r e) (EvO H m φ y d e)

  ----------------------------------------------------------------------
  -- A family of evidence over the worlds of the root.

  module Fam {Γ : Con} (r : Obj Γ) (x : I₁.⟦ Γ ⟧C) (γ₂ : I₂.⟦ Γ ⟧C) (γᵣ : ⟦ Γ ⟧Cᴿ x γ₂)
             (δ : Σ Ob (λ y → H y (I₂.⟦ r ⟧o γ₂)) → I₁.⟦ 𝒞C Γ ⟧C)
             (E : (i : Σ Ob (λ y → H y (I₂.⟦ r ⟧o γ₂))) → I₁.⟦ 𝒞p Γ ⟧S (δ i) ≡ᶠ x)
             (ω : (i : Σ Ob (λ y → H y (I₂.⟦ r ⟧o γ₂))) → Omega.ΩC H (fst i) Γ γ₂)
             (e : (i : Σ Ob (λ y → H y (I₂.⟦ r ⟧o γ₂))) → EvC H m φ (fst i) Γ (δ i) γ₂ (coeCᴿ H m φ (fst i) (symᶠ (E i)) γᵣ) (ω i))
             (ωr : (i : Σ Ob (λ y → H y (I₂.⟦ r ⟧o γ₂))) → Omega.Ωo H (fst i) r (ω i) ≡ᶠ snd i)
             where

    CorrA : Ty Γ → Set
    CorrA A = Corr (⟦ A ⟧Tᴿ γᵣ) (λ i → Omega.ΩT H (fst i) A (ω i))
                   (λ i a₁ → I₁.⟦ 𝒞T A ⟧T (δ i , coeᶠ (EA (fst i) A (E i)) a₁))
                   (λ i → Qx (fst i) A (E i) (e i))

    -- The identity step.
    CorrId : {A : Ty Γ} → CorrA A → (s t : Tm Γ A) → CorrA (Id A s t)
    CorrId {A} cA s t =
      CorrTrT (IdCorr' (⟦ A ⟧Tᴿ γᵣ) (λ i → Omega.ΩT H (fst i) A (ω i))
                       (λ i a₁ → I₁.⟦ 𝒞T A ⟧T (δ i , coeᶠ (EA (fst i) A (E i)) a₁))
                       (λ i → Qx (fst i) A (E i) (e i)) cA
                       (⟦ s ⟧tᴿ γᵣ) (⟦ t ⟧tᴿ γᵣ) (λ i → Omega.Ωt H (fst i) s (ω i)) (λ i → Omega.Ωt H (fst i) t (ω i))
                       (λ i → ŝx (fst i) s (δ i) (E i)) (λ i → ŝx (fst i) t (δ i) (E i))
                       (λ i → sᴱx (fst i) s (δ i) (E i) (e i)) (λ i → sᴱx (fst i) t (δ i) (E i) (e i)))
              (λ i p₁ → fTx (fst i) s t (δ i) (E i) p₁)
              (λ i p₁ p₂ pᵣ p̌ p̂ → fQx (fst i) s t (δ i) (E i) (e i) p₁ p₂ pᵣ p̌ p̂)

    -- The base.
    CorrHom : (d : Obj Γ) → CorrA (hom r d)
    CorrHom d =
      CorrTrT (CorrTrW (corrP (⟦ r ⟧oᴿ γᵣ) (⟦ d ⟧oᴿ γᵣ) (λ i → Omega.Ωo H (fst i) d (ω i)))
                       (λ i u₂ → ≡ᶠ→≃ (apᶠ (λ v → u₂ (fst i) v ≡ Omega.Ωo H (fst i) d (ω i)) (ωr i)))
                       (λ i u₁ u₂ uᵣ ǎ â → ≃-refl))
              (λ i u₁ → fst (HomX (fst i) r d (δ i) (E i) (e i) (ωr i)) u₁)
              (λ i u₁ u₂ uᵣ ǎ â → snd (HomX (fst i) r d (δ i) (E i) (e i) (ωr i)) u₁ u₂ uᵣ ǎ â)

    -- Along a conversion.
    CorrConv : {A A' : Ty Γ} (eq : A ≈ A') → CorrA A → CorrA A'
    CorrConv eq =
      CorrCong (hap I₁.⟦ eq ⟧≈ x) (hap I₂.⟦ eq ⟧≈ γ₂) (λ a₁ a₂ → hap5 ⟦ eq ⟧≈ᴿ x γ₂ γᵣ a₁ a₂)
               (λ i a₂ → hapΩ (Omega.Ω≈ H (fst i) eq) γ₂ (ω i) a₂) (λ i a₁ → eTx (fst i) eq (δ i) (E i) a₁)
               (λ i a₁ a₂ aᵣ ǎ â → eQx (fst i) eq (δ i) (E i) (e i) a₁ a₂ aᵣ ǎ â)

    -- Every identity tower over hom out of r.
    CorrTw : {A : Ty Γ} → Tw r A → CorrA A
    CorrTw (twHom _ d reflˢ) = CorrHom d
    CorrTw (twId tA s t) = CorrId (CorrTw tA) s t
    CorrTw (twConv eq tA) = CorrConv eq (CorrTw tA)
