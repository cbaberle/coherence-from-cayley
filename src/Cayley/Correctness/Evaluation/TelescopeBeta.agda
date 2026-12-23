{-# OPTIONS --two-level --without-K --lossy-unification --termination-depth=2 #-}

------------------------------------------------------------------------
-- A translated cell applied to a word agrees with the function on the
-- pulled-back telescope that it comes from, for words of every length.
--
-- This is the semantic form of the conversion TPB of
-- Translation.PulledBackTelescope.
--
--   * baseC, AppF, EvT: a translated cell v : 𝒞T (ΠW n X) at (δ , F),
--     evaluated through 𝒞T's Π-clauses at a translated word δ̂ over δ
--     (definitional on the clauses; AppF is the underlying cell F
--     applied to the word ⟦ 𝒞p ⟧ δ̂);
--   * stepO, stepL: the lemmas LO and LL of Evaluation.CellExtension (one
--     object and one letter layer of TPB) with their boxes removed;
--   * PtO, PtL: the components of a point equal to a pulled-back point;
--   * tpb n b B f Rest R Q δ̂ eδ eF v G vG: if a translated cell v and a
--     telescope function G : ΠPBW n b Rest are heterogeneously equal,
--     where R : 𝒞T B [ ρ (PBW n b) , appPB n b B f ] ≈ Rest, and δ̂ is the
--     image of the telescope point Q (eδ), then
--         AppF n δ̂ F ≅ᶠ ⟦ appPB n b B f ⟧ Q   and
--         EvT n δ̂ F v ≅ᶠ AppTel n b Q G,
--     by induction on n (the base: three object layers and two letter
--     layers; the step: one of each, after the induction hypothesis at
--     the rest R⁺ of the step).  Taking G := v coerced along ⟦ TPB ⟧ and
--     R := refl≈, this is the semantic TPB-β; TPB's derivation itself is
--     never inspected.
--
-- Function extensionality for outer equality enters through LO and LL.
------------------------------------------------------------------------

module Cayley.Correctness.Evaluation.TelescopeBeta where

open import Agda.Primitive
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
open import Cayley.Correctness.Syntax.Base
open Syntax
open import Cayley.Correctness.Syntax.Conversions
open import Cayley.Correctness.Translation.Translation
open import Cayley.Correctness.Translation.Words
open import Cayley.Correctness.Translation.PulledBackTelescope
open import Cayley.Correctness.Evaluation.Generic using (_≅ᶠ_ ; hᶠ ; coe≅ᶠ ; ≡→≅ᶠ ; ≅→≡ᶠ ; ≅ᶠ-sym ; ≅ᶠ-tr)
open import Cayley.Correctness.Evaluation.CellExtension using (module LO ; module LL ; imgβ ; box ; box≅ ; unboxbox)
open import Cayley.Correctness.Evaluation.JBeta using (baseT ; AppTel)

-- An outer conjunction.
record _∧_ (A B : SSet₁) : SSet₁ where
  constructor _,∧_
  field
    π₁ : A
    π₂ : B
open _∧_ public

module _ {Ob : Set} (H : Ob → Ob → Set) (m : (a b c : Ob) → H b c → H a b → H a c) where

  open Interp H m

  fstΣ : {A : Set} {B : A → Set} {x y : Σ A B} → x ≡ᶠ y → fst x ≡ᶠ fst y
  fstΣ reflᶠ = reflᶠ

  sndΣ : {A : Set} {B : A → Set} {x y : Σ A B} → x ≡ᶠ y → snd x ≅ᶠ snd y
  sndΣ reflᶠ = hᶠ reflᶠ reflᶠ

  ----------------------------------------------------------------------
  -- Evaluation of a translated cell at a translated word.

  baseC : {Γ : Con} (n : ℕᵉ) → ⟦ 𝒞C (Γ ▷W n) ⟧C → ⟦ 𝒞C Γ ⟧C
  baseC zero ((((((((((δ , a) , â) , b) , b̂) , c) , ĉ) , g) , ĝ) , f) , f̂) = δ
  baseC (suc n) ((((δ̂ , x) , x̂) , h) , ĥ) = baseC n δ̂

  AppF : {Γ : Con} (n : ℕᵉ) {X : Ty (Γ ▷W n)} (δ̂ : ⟦ 𝒞C (Γ ▷W n) ⟧C)
       → ⟦ ΠW n X ⟧T (⟦ 𝒞p Γ ⟧S (baseC n δ̂)) → ⟦ X ⟧T (⟦ 𝒞p (Γ ▷W n) ⟧S δ̂)
  AppF zero ((((((((((δ , a) , â) , b) , b̂) , c) , ĉ) , g) , ĝ) , f) , f̂) F = F a b c g f
  AppF (suc n) ((((δ̂ , x) , x̂) , h) , ĥ) F = AppF n δ̂ F x h

  EvT : {Γ : Con} (n : ℕᵉ) {X : Ty (Γ ▷W n)} (δ̂ : ⟦ 𝒞C (Γ ▷W n) ⟧C) (F : ⟦ ΠW n X ⟧T (⟦ 𝒞p Γ ⟧S (baseC n δ̂)))
      → ⟦ 𝒞T (ΠW n X) ⟧T (baseC n δ̂ , F) → ⟦ 𝒞T X ⟧T (δ̂ , AppF n δ̂ F)
  EvT zero ((((((((((δ , a) , â) , b) , b̂) , c) , ĉ) , g) , ĝ) , f) , f̂) F v = v a â b b̂ c ĉ g ĝ f f̂
  EvT (suc n) ((((δ̂ , x) , x̂) , h) , ĥ) F v = EvT n δ̂ F v x x̂ h ĥ

  ----------------------------------------------------------------------
  -- One layer of a telescope function against a translated function
  -- (Evaluation.CellExtension's LO and LL, with the boxes removed).

  stepO : {Γ : Con} (b : PB Γ) (B' : Ty (Γ ▷o)) (f : Tm (Y b) (Πo B' [ 𝒞p Γ ]T [ ρ b ]T))
          (Rest : Ty (Y (PBo b))) (R : 𝒞T B' [ LayerO.S₁ b B' , LayerO.f₂ b B' f ]T ≈ Rest)
          (P : ⟦ Y b ⟧C) {pt : ⟦ 𝒞C Γ ⟧C} (ept : pt ≡ᶠ ⟦ ρ b ⟧S P)
          {F : ⟦ Πo B' [ 𝒞p Γ ]T ⟧T pt} (eF : F ≅ᶠ ⟦ f ⟧t P)
          (v : ⟦ 𝒞T (Πo B') ⟧T (pt , F)) (G : ⟦ ΠPBo b Rest ⟧T P) (vG : v ≅ᶠ G)
          (x o : Ob) (eo : x ≡ᶠ o) (x̂ : H (⟦ 𝒞y Γ ⟧o pt) x) (w : H (⟦ y' b ⟧o P) o) (ex : x̂ ≅ᶠ w)
        → (F x ≅ᶠ ⟦ LayerO.f₂ b B' f ⟧t ((P , o) , w)) ∧ (v x x̂ ≅ᶠ G o w)
  stepO b B' f Rest R P {pt} ept {F} eF v G vG x o eo x̂ w ex =
    L.eF' x o eo x̂ w
    ,∧ ≅ᶠ-tr (≡→≅ᶠ (apᶠ (λ φ → φ x x̂) (symᶠ (unboxbox H m (𝒞T (Πo B')) (pt , F) v))))
             (≅ᶠ-tr (L.app₀ x o eo x̂ w ex) (≡→≅ᶠ (apᶠ (λ φ → φ o w) (unboxbox H m (ΠPBo b Rest) P G))))
    where
      module L = LO H m b B' f Rest R P (trᶠ ept (symᶠ (imgβ H m b P))) eF
                    (box H m (𝒞T (Πo B')) (pt , F) v) (ΠPBo b Rest) reflˢ (box H m (ΠPBo b Rest) P G)
                    (≅ᶠ-tr (box≅ H m _ _ v) (≅ᶠ-tr vG (≅ᶠ-sym (box≅ H m _ _ G))))

  stepL : {Γ : Con} (b : PB Γ) (A : Ty Γ) (B' : Ty (Γ ▷ A)) (f : Tm (Y b) (Π A B' [ 𝒞p Γ ]T [ ρ b ]T))
          (Rest : Ty (Y (PBl A b))) (R : 𝒞T B' [ LayerL.S₁ b A B' , LayerL.f₂ b A B' f ]T ≈ Rest)
          (P : ⟦ Y b ⟧C) {pt : ⟦ 𝒞C Γ ⟧C} (ept : pt ≡ᶠ ⟦ ρ b ⟧S P)
          {F : ⟦ Π A B' [ 𝒞p Γ ]T ⟧T pt} (eF : F ≅ᶠ ⟦ f ⟧t P)
          (v : ⟦ 𝒞T (Π A B') ⟧T (pt , F)) (G : ⟦ ΠPBl A b Rest ⟧T P) (vG : v ≅ᶠ G)
          (a₂ : ⟦ A ⟧T (⟦ 𝒞p Γ ⟧S pt)) (a₁ : ⟦ A [ σ b ]T [ p' b ]T ⟧T P) (ea : a₂ ≅ᶠ a₁)
          (p₂ : ⟦ 𝒞T A ⟧T (pt , a₂)) (p₁ : ⟦ 𝒞T A [ ρ b ↑ ∘ cc (Nb b A) ]T ⟧T (P , a₁)) (ep : p₂ ≅ᶠ p₁)
        → (F a₂ ≅ᶠ ⟦ LayerL.f₂ b A B' f ⟧t ((P , a₁) , p₁)) ∧ (v a₂ p₂ ≅ᶠ G a₁ p₁)
  stepL b A B' f Rest R P {pt} ept {F} eF v G vG a₂ a₁ ea p₂ p₁ ep =
    L.eF' a₂ a₁ ea p₂ p₁
    ,∧ ≅ᶠ-tr (≡→≅ᶠ (apᶠ (λ φ → φ a₂ p₂) (symᶠ (unboxbox H m (𝒞T (Π A B')) (pt , F) v))))
             (≅ᶠ-tr (L.app₀ a₂ a₁ ea p₂ p₁ ep) (≡→≅ᶠ (apᶠ (λ φ → φ a₁ p₁) (unboxbox H m (ΠPBl A b Rest) P G))))
    where
      module L = LL H m b A B' f Rest R P (trᶠ ept (symᶠ (imgβ H m b P))) eF
                    (box H m (𝒞T (Π A B')) (pt , F) v) (ΠPBl A b Rest) reflˢ (box H m (ΠPBl A b Rest) P G)
                    (≅ᶠ-tr (box≅ H m _ _ v) (≅ᶠ-tr vG (≅ᶠ-sym (box≅ H m _ _ G))))

  -- The components of a pulled-back point.
  module PtO {Γ : Con} (b : PB Γ) {P : ⟦ Y b ⟧C} {o : Ob} {w : H (⟦ y' b ⟧o P) o}
             {pt : ⟦ 𝒞C Γ ⟧C} {x : Ob} {x̂ : H (⟦ 𝒞y Γ ⟧o pt) x}
             (e : _≡ᶠ_ {A = ⟦ 𝒞C (Γ ▷o) ⟧C} ((pt , x) , x̂) (⟦ ρ (PBo b) ⟧S ((P , o) , w))) where
    ept : pt ≡ᶠ ⟦ ρ b ⟧S P
    ept = fstΣ (fstΣ e)
    eo : x ≡ᶠ o
    eo = ≅→≡ᶠ (sndΣ (fstΣ e))
    ex : x̂ ≅ᶠ w
    ex = ≅ᶠ-tr (sndΣ e) (coe≅ᶠ _ _)

  module PtL {Γ : Con} (b : PB Γ) (A : Ty Γ) {P : ⟦ Y b ⟧C} {a₁ : ⟦ A [ σ b ]T [ p' b ]T ⟧T P}
             {p₁ : ⟦ 𝒞T A [ ρ b ↑ ∘ cc (Nb b A) ]T ⟧T (P , a₁)}
             {pt : ⟦ 𝒞C Γ ⟧C} {a₂ : ⟦ A ⟧T (⟦ 𝒞p Γ ⟧S pt)} {p₂ : ⟦ 𝒞T A ⟧T (pt , a₂)}
             (e : _≡ᶠ_ {A = ⟦ 𝒞C (Γ ▷ A) ⟧C} ((pt , a₂) , p₂) (⟦ ρ (PBl A b) ⟧S ((P , a₁) , p₁))) where
    ept : pt ≡ᶠ ⟦ ρ b ⟧S P
    ept = fstΣ (fstΣ e)
    ea : a₂ ≅ᶠ a₁
    ea = ≅ᶠ-tr (sndΣ (fstΣ e)) (≅ᶠ-tr (coe≅ᶠ _ _) (coe≅ᶠ _ _))
    ep : p₂ ≅ᶠ p₁
    ep = ≅ᶠ-tr (sndΣ e) (coe≅ᶠ _ _)

  ----------------------------------------------------------------------
  -- (TPB-β) A translated cell and a telescope function that are
  -- heterogeneously equal agree at corresponding points, for any rest R
  -- of the telescope's codomain; the first component is the function's
  -- value (appPB).  By induction on the word.

  tpb : {Γ : Con} (n : ℕᵉ) (b : PB Γ) (B : Ty (Γ ▷W n)) (f : Tm (Y b) (ΠW n B [ 𝒞p Γ ]T [ ρ b ]T))
        (Rest : Ty (Y (PBW n b))) (R : 𝒞T B [ ρ (PBW n b) , appPB n b B f ]T ≈ Rest)
        (Q : ⟦ Y (PBW n b) ⟧C) (δ̂ : ⟦ 𝒞C (Γ ▷W n) ⟧C) (eδ : δ̂ ≡ᶠ ⟦ ρ (PBW n b) ⟧S Q)
        {F : ⟦ ΠW n B [ 𝒞p Γ ]T ⟧T (baseC n δ̂)} (eF : F ≅ᶠ ⟦ f ⟧t (baseT H m n b Q))
        (v : ⟦ 𝒞T (ΠW n B) ⟧T (baseC n δ̂ , F)) (G : ⟦ ΠPBW n b Rest ⟧T (baseT H m n b Q)) (vG : v ≅ᶠ G)
      → (AppF n δ̂ F ≅ᶠ ⟦ appPB n b B f ⟧t Q) ∧ (EvT n δ̂ F v ≅ᶠ AppTel H m n b Q G)
  tpb {Γ} zero b B f Rest R ((((((((((Q₀ , a₁) , â₁) , b₁) , b̂₁) , c₁) , ĉ₁) , g₁) , ĝ₁) , f₁) , f̂₁)
      ((((((((((δ , a) , â) , b') , b̂) , c) , ĉ) , g) , ĝ) , f') , f̂) eδ {F} eF v G vG =
    π₁ r₅ ,∧ π₂ r₅
    where
      h₁ : Ty (Γ ▷o ▷o ▷o)
      h₁ = hom (oso oz) oz
      h₂ : Ty (Γ ▷o ▷o ▷o ▷ h₁)
      h₂ = hom (os (oso (oso oz))) (os (oso oz))
      d₁ = PBo b
      d₂ = PBo d₁
      d₃ = PBo d₂
      d₄ = PBl h₁ d₃
      B₄ = Π h₂ B
      B₃ = Π h₁ B₄
      B₂ = Πo B₃
      B₁ = Πo B₂
      k₁ = LayerO.f₂ b B₁ f
      k₂ = LayerO.f₂ d₁ B₂ k₁
      k₃ = LayerO.f₂ d₂ B₃ k₂
      k₄ = LayerL.f₂ d₃ h₁ B₄ k₃
      Rest₄ = ΠPBl h₂ d₄ Rest
      Rest₃ = ΠPBl h₁ d₃ Rest₄
      Rest₂ = ΠPBo d₂ Rest₃
      Rest₁ = ΠPBo d₁ Rest₂
      R₄ : 𝒞T B₄ [ LayerL.S₁ d₃ h₁ B₄ , k₄ ]T ≈ Rest₄
      R₄ = tr≈ (LayerL.step d₄ h₂ B k₄) (ΠC₂ (ΠC₂ R))
      R₃ : 𝒞T B₃ [ LayerO.S₁ d₂ B₃ , k₃ ]T ≈ Rest₃
      R₃ = tr≈ (LayerL.step d₃ h₁ B₄ k₃) (ΠC₂ (ΠC₂ R₄))
      R₂ : 𝒞T B₂ [ LayerO.S₁ d₁ B₂ , k₂ ]T ≈ Rest₂
      R₂ = tr≈ (LayerO.step d₂ B₃ k₂) (ΠoC (ΠC₂ R₃))
      R₁ : 𝒞T B₁ [ LayerO.S₁ b B₁ , k₁ ]T ≈ Rest₁
      R₁ = tr≈ (LayerO.step d₁ B₂ k₁) (ΠoC (ΠC₂ R₂))
      e₅ = eδ
      module P₅ = PtL d₄ h₂ e₅
      module P₄ = PtL d₃ h₁ P₅.ept
      module P₃ = PtO d₂ P₄.ept
      module P₂ = PtO d₁ P₃.ept
      module P₁ = PtO b P₂.ept
      r₁ = stepO b B₁ f Rest₁ R₁ Q₀ P₁.ept eF v G vG a a₁ P₁.eo â â₁ P₁.ex
      r₂ = stepO d₁ B₂ k₁ Rest₂ R₂ ((Q₀ , a₁) , â₁) P₂.ept (π₁ r₁) (v a â) (G a₁ â₁) (π₂ r₁) b' b₁ P₂.eo b̂ b̂₁ P₂.ex
      r₃ = stepO d₂ B₃ k₂ Rest₃ R₃ ((((Q₀ , a₁) , â₁) , b₁) , b̂₁) P₃.ept (π₁ r₂) (v a â b' b̂) (G a₁ â₁ b₁ b̂₁) (π₂ r₂)
                 c c₁ P₃.eo ĉ ĉ₁ P₃.ex
      r₄ = stepL d₃ h₁ B₄ k₃ Rest₄ R₄ ((((((Q₀ , a₁) , â₁) , b₁) , b̂₁) , c₁) , ĉ₁) P₄.ept (π₁ r₃)
                 (v a â b' b̂ c ĉ) (G a₁ â₁ b₁ b̂₁ c₁ ĉ₁) (π₂ r₃) g g₁ P₄.ea ĝ ĝ₁ P₄.ep
      r₅ = stepL d₄ h₂ B k₄ Rest R ((((((((Q₀ , a₁) , â₁) , b₁) , b̂₁) , c₁) , ĉ₁) , g₁) , ĝ₁) P₅.ept (π₁ r₄)
                 (v a â b' b̂ c ĉ g ĝ) (G a₁ â₁ b₁ b̂₁ c₁ ĉ₁ g₁ ĝ₁) (π₂ r₄) f' f₁ P₅.ea f̂ f̂₁ P₅.ep
  tpb {Γ} (suc n) b B f Rest R ((((Q , o) , w) , h₁) , ĥ₁) ((((δ̂ , x) , x̂) , h) , ĥ) eδ {F} eF v G vG =
    π₁ r₂ ,∧ π₂ r₂
    where
      A = hom oz (oso (fstW n))
      d₀ = PBW n b
      d₁ = PBo d₀
      B₁ = Π A B
      B₀ = Πo B₁
      k₀ = appPB n b B₀ f
      k₁ = LayerO.f₂ d₀ B₁ k₀
      Rest₁ = ΠPBl A d₁ Rest
      Rest₀ = ΠPBo d₀ Rest₁
      R₁ : 𝒞T B₁ [ LayerO.S₁ d₀ B₁ , k₁ ]T ≈ Rest₁
      R₁ = tr≈ (LayerL.step d₁ A B k₁) (ΠC₂ (ΠC₂ R))
      R₀ : 𝒞T B₀ [ ρ d₀ , k₀ ]T ≈ Rest₀
      R₀ = tr≈ (LayerO.step d₀ B₁ k₀) (ΠoC (ΠC₂ R₁))
      module P₂ = PtL d₁ A eδ
      module P₁ = PtO d₀ P₂.ept
      IH = tpb n b B₀ f Rest₀ R₀ Q δ̂ P₁.ept eF v G vG
      r₁ = stepO d₀ B₁ k₀ Rest₁ R₁ Q P₁.ept (π₁ IH) (EvT n δ̂ F v) (AppTel H m n b Q G) (π₂ IH) x o P₁.eo x̂ w P₁.ex
      r₂ = stepL d₁ A B k₁ Rest R ((Q , o) , w) P₂.ept (π₁ r₁) (EvT n δ̂ F v x x̂) (AppTel H m n b Q G o w) (π₂ r₁)
                 h h₁ P₂.ea ĥ ĥ₁ P₂.ep
