{-# OPTIONS --two-level --without-K #-}

------------------------------------------------------------------------
-- Applying a translated cell to the variables of a word gives the translated
-- cell at the components of the translated word.
--
-- It is computed for a cell variable and a word of length one, one binder at
-- a time.
--
-- The application (appL in Translation.Application) works one binder at a
-- time, through
--   lo L t   = unlamo (coe Πo[] t)                 (an object binder)
--   ll L e t = coe [∘] (unlam (coe Π[] t) [ cc e ]t)   (a letter binder)
-- under a lifted substitution L.  Here:
--
--   * loP₁, llP₁: one layer of each.  Given an outer equation between a
--     point and value ((δ , F) , G) and the translation's own (Pt L t γ in
--     Evaluation.GenericApplication), and the new arguments' relations to
--     the point's new components, they give the equation one layer up, with
--     G applied through appoᴳ / appᴳ;
--   * AppV1.appV-β: the seven layers of appVL 1, the cell variable of a
--     word of length one applied to the word, at a variable point γ₇ of
--     the translated word: the translated cell (the last component of
--     the point's prefix) applied to the point's fourteen components
--     (AppV1.cell).  At the weakening the new arguments are the point's
--     components on the nose, so every relation is reflexivity;
--   * appVᵏ: the same under a substitution and a coercion, as in the cell
--     u of Translation.Tower, keyed and at a point variable, so that an
--     instance only applies it.  𝒞subᴾ is 𝒞subᵏ' of
--     Evaluation.GenericApplication at a point variable P equal to the
--     substituted point: this module's copy of Interp and that module's
--     then meet only at variables.
------------------------------------------------------------------------

module Cayley.Correctness.K5.Step01 where

open import Agda.Primitive
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
open import Agda.Builtin.Unit
open import Cayley.Correctness.Syntax.Base
open Syntax
open import Cayley.Correctness.Syntax.Conversions
open import Cayley.Correctness.Translation.Generic
open import Cayley.Correctness.Translation.Translation
open import Cayley.Correctness.Translation.Words
open import Cayley.Correctness.Translation.Application using (lo ; ll ; appL ; appVL)
open import Cayley.Correctness.Evaluation.Generic
open import Cayley.Correctness.Evaluation.GenericConstructors
open import Cayley.Correctness.Evaluation.Chaining
open import Cayley.Correctness.Evaluation.GenericApplication

module AppL {Ob : Set} (H : Ob → Ob → Set) (m : (a b c : Ob) → H b c → H a b → H a c) where

  open Interp H m
  open EvG H m
  open Chain H m
  open App H m

  ----------------------------------------------------------------------
  -- Through an object binder.

  opaque
    unfolding Pt
    loP₁ : {X Z : Con} {C : Ty (X ▷o)} (L : Sub Z X) (t : Tm Z (Πo C [ L ]T)) (γ : ⟦ 𝒞C Z ⟧C)
           {δ : ⟦ 𝒞C X ⟧C} {F : ⟦ Πo C [ 𝒞p X ]T ⟧T δ} {G : ⟦ 𝒞T (Πo C) ⟧T (δ , F)}
         → _≡ᶠ_ {A = ⟦ 𝒞C (X ▷ Πo C) ⟧C} ((δ , F) , G) (Pt L t γ)
         → (o : Ob) (ô : H (⟦ 𝒞y Z ⟧o γ) o) (ô₁ : H (⟦ 𝒞y X ⟧o δ) o) → ô₁ ≅ᶠ ô
         → _≡ᶠ_ {A = ⟦ 𝒞C ((X ▷o) ▷ C) ⟧C}
                ((((δ , o) , ô₁) , F o) , appoᴳ {B = C} {δ = δ} {F = F} G o ô₁)
                (Pt (L ↑o) (lo L t) ((γ , o) , ô))
    loP₁ {X} {Z} {C} L t γ reflᶠ o ô ô₁ eô =
      pair≡ᶠ (pair≡ᶠ (symᶠ (SLiftoG≡ (𝒞y X) (𝒞S L) (yL L) γ o o reflᶠ ô ô₁ (≅ᶠ-sym eô)))
                     (≅ᶠ-tr (uappo {B = C} (symᶠ (ρeq {σ = L} γ))
                                   (coeTm≅ ([]≈ {σ = wk} (N₀ L {A = Πo C})) vz (⟦ ⟨ t [ 𝒞p Z ]t ⟩ ⟧S γ)) reflᶠ)
                            (≅ᶠ-sym (coeTm≅ ([]≈ {σ = wk} (N₀ (L ↑o) {A = C})) vz
                                            (⟦ ⟨ lo L t [ 𝒞p (Z ▷o) ]t ⟩ ⟧S ((γ , o) , ô))))))
             (≅ᶠ-sym chain)
      where
        chain : ⟦ 𝒞t (lo L t) ⟧t ((γ , o) , ô) ≅ᶠ ⟦ 𝒞t t ⟧t γ o ô₁
        chain = unlamoGᵏ (𝒞t (lo L t)) reflᵗ ((γ , o) , ô) λ { _ reflˢ → ΠosubApp γ t (≅ᶠ-sym eô) }

  ----------------------------------------------------------------------
  -- Through a letter binder, with the letter's type converted.

  opaque
    unfolding Pt
    llP₁ : {X Z : Con} {A : Ty X} {C : Ty (X ▷ A)} (L : Sub Z X) {A₀ : Ty Z} (e : A₀ ≈ A [ L ]T)
           (t : Tm Z (Π A C [ L ]T)) (γ : ⟦ 𝒞C Z ⟧C)
           {δ : ⟦ 𝒞C X ⟧C} {F : ⟦ Π A C [ 𝒞p X ]T ⟧T δ} {G : ⟦ 𝒞T (Π A C) ⟧T (δ , F)}
         → _≡ᶠ_ {A = ⟦ 𝒞C (X ▷ Π A C) ⟧C} ((δ , F) , G) (Pt L t γ)
         → (a₀ : ⟦ A₀ ⟧T (⟦ 𝒞p Z ⟧S γ)) (â₀ : ⟦ 𝒞T A₀ ⟧T (γ , a₀))
         → (a₁ : ⟦ A ⟧T (⟦ 𝒞p X ⟧S δ)) → a₁ ≅ᶠ a₀ → (â₁ : ⟦ 𝒞T A ⟧T (δ , a₁)) → â₁ ≅ᶠ â₀
         → _≡ᶠ_ {A = ⟦ 𝒞C ((X ▷ A) ▷ C) ⟧C}
                ((((δ , a₁) , â₁) , F a₁) , appᴳ {B = C} {δ = δ} {F = F} G a₁ â₁)
                (Pt (L ↑ ∘ cc e) (ll L e t) ((γ , a₀) , â₀))
    llP₁ {X} {Z} {A} {C} L {A₀} e t γ reflᶠ a₀ â₀ a₁ ea â₁ eâ =
      pair≡ᶠ (pair≡ᶠ (pair≡ᶠ (pair≡ᶠ reflᶠ
                                     (≅ᶠ-tr ea (≅ᶠ-sym (≅ᶠ-tr (coeTm≅ ([]≈ {σ = wk} (N₀ L {A = A})) vz (fst S))
                                                              (≅ᶠ-tr (SPairG-β₁ (𝒞T (A [ L ]T)) (𝒞S (wk {A = A₀})) (N₀ (wk {A = A₀}) {A = A [ L ]T})
                                                                                (coe ([]≈ {σ = wk {A = A₀}} e) (vz {Z} {A₀}) [ 𝒞p (Z ▷ A₀) ]t)
                                                                                (𝒞t (coe ([]≈ {σ = wk {A = A₀}} e) (vz {Z} {A₀}))) P)
                                                                     (coeTm≅ ([]≈ {σ = wk {A = A₀}} e) (vz {Z} {A₀}) (⟦ 𝒞p (Z ▷ A₀) ⟧S P)))))))
                             (≅ᶠ-tr eâ (≅ᶠ-sym (≅ᶠ-tr (SPairG-β₂ (𝒞T (A [ L ]T)) (𝒞S (wk {A = A₀})) (N₀ (wk {A = A₀}) {A = A [ L ]T})
                                                                 (coe ([]≈ {σ = wk {A = A₀}} e) (vz {Z} {A₀}) [ 𝒞p (Z ▷ A₀) ]t)
                                                                 (𝒞t (coe ([]≈ {σ = wk {A = A₀}} e) (vz {Z} {A₀}))) P)
                                                      hat))))
                     (≅ᶠ-tr (uapp {A = A} {C} (symᶠ (ρeq {σ = L} γ))
                                  (coeTm≅ ([]≈ {σ = wk} (N₀ L {A = Π A C})) vz (⟦ ⟨ t [ 𝒞p Z ]t ⟩ ⟧S γ)) ea')
                            (≅ᶠ-sym (coeTm≅ ([]≈ {σ = wk} (N₀ (L ↑ ∘ cc e) {A = C})) vz
                                            (⟦ ⟨ ll L e t [ 𝒞p (Z ▷ A₀) ]t ⟩ ⟧S P)))))
             (≅ᶠ-sym chain)
      where
        P : ⟦ 𝒞C (Z ▷ A₀) ⟧C
        P = ((γ , a₀) , â₀)

        -- The translated conversion of the letter, at the point.
        S : ⟦ 𝒞C (Z ▷ A [ L ]T) ⟧C
        S = ⟦ 𝒞S (cc {Z} {A₀} {A [ L ]T} e) ⟧S P

        -- The letter, converted.
        a' : ⟦ A ⟧T (⟦ L ⟧S (⟦ 𝒞p Z ⟧S γ))
        a' = coeᶠ (hap ⟦ []≈ {σ = wk {A = A₀}} e ⟧≈ (⟦ 𝒞p Z ⟧S γ , a₀)) a₀

        ea' : a₁ ≅ᶠ a'
        ea' = ≅ᶠ-tr ea (≅ᶠ-sym (coe≅ᶠ (hap ⟦ []≈ {σ = wk {A = A₀}} e ⟧≈ (⟦ 𝒞p Z ⟧S γ , a₀)) a₀))

        -- Its translation, converted.
        hat : ⟦ 𝒞t (coe ([]≈ {σ = wk {A = A₀}} e) (vz {Z} {A₀})) ⟧t P ≅ᶠ â₀
        hat = 𝒞coeᵏ' (coe ([]≈ {σ = wk {A = A₀}} e) (vz {Z} {A₀})) reflˢ P
                     (λ t' et' → ≅ᶠ-tr (stop𝒞 t' et' P) (𝒞vz≅ {Z} {A₀} P))

        chain : ⟦ 𝒞t (ll L e t) ⟧t P ≅ᶠ ⟦ 𝒞t t ⟧t γ a₁ â₁
        chain =
          coeGᵏ (𝒞t (ll L e t)) reflᵗ P λ x₁ e₁ → subGᵛ x₁ (≡→≅ᵗ e₁) P λ x' e' ρ' eρ →
            pairᵛ ρ' eρ P (λ Q → ⟦ x' ⟧t Q ≅ᶠ ⟦ 𝒞t t ⟧t γ a₁ â₁)
              λ { _ reflˢ _ reflˢ _ reflˢ a ha â hâ →
                    unlamGᵏ x' (≡→≅ᵗ e') ((γ , a) , â)
                      λ { _ reflˢ →
                            ΠsubApp γ t (≅ᶠ-tr ha (≅ᶠ-tr (coeTm≅ ([]≈ {σ = wk {A = A₀}} e) (vz {Z} {A₀}) (⟦ 𝒞p (Z ▷ A₀) ⟧S P))
                                                         (≅ᶠ-sym ea)))
                                        (≅ᶠ-tr hâ (≅ᶠ-tr hat (≅ᶠ-sym eâ))) } }

  ----------------------------------------------------------------------
  -- The cell variable applied to a word of length one, at a variable
  -- point of the translated word: seven layers (three objects, two
  -- letters; an object, a letter), from the point's prefix γ₀, whose
  -- components are the cell's point and value.

  module AppV1 {Γ : Con} {B : Ty (Γ ▷W suc zero)} (γ₇ : ⟦ 𝒞C ((Γ ▷ ΠW (suc zero) B) ▷W suc zero) ⟧C) where

    γ₆ = fst (fst γ₇)
    γ₅ = fst (fst γ₆)
    γ₄ = fst (fst γ₅)
    γ₃ = fst (fst γ₄)
    γ₂ = fst (fst γ₃)
    γ₁ = fst (fst γ₂)
    γ₀ = fst (fst γ₁)

    inv0 : _≡ᶠ_ _ (Pt (wk {A = ΠW (suc zero) B}) (vz {Γ} {ΠW (suc zero) B}) γ₀)
    inv0 = baseP' (vz {Γ} {ΠW (suc zero) B}) reflˢ γ₀ (fst (fst γ₀)) (snd (fst γ₀)) (snd γ₀) reflᶠ
                  (λ { _ reflˢ → hᶠ reflᶠ reflᶠ }) (λ { _ reflˢ → ≅ᶠ-sym (𝒞vz≅ {Γ} {ΠW (suc zero) B} γ₀) })

    -- The layers: the object binders a, b, c; the letters g, f (whose
    -- types are converted by hom[]); the object x and the letter h of the
    -- word's second part (appL (suc zero) …).  The arguments are the
    -- point's components.
    inv1 : _
    inv1 = loP₁ (wk {A = ΠW (suc zero) B}) (vz {Γ} {ΠW (suc zero) B}) γ₀ inv0
                (snd (fst γ₁)) (snd γ₁) (snd γ₁) (hᶠ reflᶠ reflᶠ)

    inv2 : _
    inv2 = loP₁ ((wk {A = ΠW (suc zero) B}) ↑o) (lo (wk {A = ΠW (suc zero) B}) (vz {Γ} {ΠW (suc zero) B})) γ₁ inv1
                (snd (fst γ₂)) (snd γ₂) (snd γ₂) (hᶠ reflᶠ reflᶠ)

    inv3 : _
    inv3 = loP₁ ((wk {A = ΠW (suc zero) B}) ↑o ↑o)
                (lo ((wk {A = ΠW (suc zero) B}) ↑o) (lo (wk {A = ΠW (suc zero) B}) (vz {Γ} {ΠW (suc zero) B}))) γ₂ inv2
                (snd (fst γ₃)) (snd γ₃) (snd γ₃) (hᶠ reflᶠ reflᶠ)

    inv4 : _
    inv4 = llP₁ ((wk {A = ΠW (suc zero) B}) ↑o ↑o ↑o) (sym≈ hom[])
                (lo ((wk {A = ΠW (suc zero) B}) ↑o ↑o) (lo ((wk {A = ΠW (suc zero) B}) ↑o) (lo (wk {A = ΠW (suc zero) B}) (vz {Γ} {ΠW (suc zero) B})))) γ₃ inv3
                (snd (fst γ₄)) (snd γ₄) (snd (fst γ₄)) (hᶠ reflᶠ reflᶠ) (snd γ₄) (hᶠ reflᶠ reflᶠ)

    inv5 : _
    inv5 = llP₁ (((wk {A = ΠW (suc zero) B}) ↑o ↑o ↑o) ↑ ∘ cc (sym≈ hom[])) (sym≈ hom[])
                (ll ((wk {A = ΠW (suc zero) B}) ↑o ↑o ↑o) (sym≈ hom[])
                    (lo ((wk {A = ΠW (suc zero) B}) ↑o ↑o) (lo ((wk {A = ΠW (suc zero) B}) ↑o) (lo (wk {A = ΠW (suc zero) B}) (vz {Γ} {ΠW (suc zero) B}))))) γ₄ inv4
                (snd (fst γ₅)) (snd γ₅) (snd (fst γ₅)) (hᶠ reflᶠ reflᶠ) (snd γ₅) (hᶠ reflᶠ reflᶠ)

    inv6 : _
    inv6 = loP₁ (liftW zero (wk {A = ΠW (suc zero) B})) (appL zero (wk {A = ΠW (suc zero) B}) (vz {Γ} {ΠW (suc zero) B})) γ₅ inv5
                (snd (fst γ₆)) (snd γ₆) (snd γ₆) (hᶠ reflᶠ reflᶠ)

    inv7 : _
    inv7 = llP₁ (liftW zero (wk {A = ΠW (suc zero) B}) ↑o) (eW zero (wk {A = ΠW (suc zero) B}))
                (lo (liftW zero (wk {A = ΠW (suc zero) B})) (appL zero (wk {A = ΠW (suc zero) B}) (vz {Γ} {ΠW (suc zero) B}))) γ₆ inv6
                (snd (fst γ₇)) (snd γ₇) (snd (fst γ₇)) (hᶠ reflᶠ reflᶠ) (snd γ₇) (hᶠ reflᶠ reflᶠ)

    -- The translated cell applied to the word's fourteen components.
    cell = snd γ₀ (snd (fst γ₁)) (snd γ₁) (snd (fst γ₂)) (snd γ₂) (snd (fst γ₃)) (snd γ₃) (snd (fst γ₄)) (snd γ₄)
                  (snd (fst γ₅)) (snd γ₅) (snd (fst γ₆)) (snd γ₆) (snd (fst γ₇)) (snd γ₇)

    -- The translated application is the translated cell applied.
    appV-β : ⟦ 𝒞t (appVL {Γ} (suc zero) {B}) ⟧t γ₇ ≅ᶠ cell
    appV-β = ≅ᶠ-sym (sndPt {Γ ▷W suc zero} {(Γ ▷ ΠW (suc zero) B) ▷W suc zero} {B} {liftW (suc zero) (wk {A = ΠW (suc zero) B})}
                           {appVL {Γ} (suc zero) {B}} {γ₇}
                           (baseP (appVL {Γ} (suc zero) {B}) reflˢ γ₇ inv7))

  -- The substitution clause at a point P equal to the substituted one: a
  -- statement here (this module's copy of Interp) and
  -- Evaluation.GenericApplication's lemma then meet only at the variable P
  -- and at a variable term, where comparing the copies is cheap; at ⟦ 𝒞S σ ⟧S
  -- γ and appVL the checker evaluates the translated application.
  𝒞subᴾ : {Γ Δ : Con} {A : Ty Γ} {t : Tm Γ A} {σ : Sub Δ Γ} (s : Tm Δ (A [ σ ]T)) → s ≡ˢ t [ σ ]t
        → (γ : ⟦ 𝒞C Δ ⟧C) (P : ⟦ 𝒞C Γ ⟧C) → ⟦ 𝒞S σ ⟧S γ ≡ᶠ P → ⟦ 𝒞t s ⟧t γ ≅ᶠ ⟦ 𝒞t t ⟧t P
  𝒞subᴾ s es γ P reflᶠ = 𝒞subᵏ' s es γ

  -- The cell variable under a substitution and a coercion, as in
  -- Translation.Tower.Next.u (keyed), at a point P equal to the substituted one.
  appVᵏ : {Γ Δ : Con} {B : Ty (Γ ▷W suc zero)} {σ : Sub Δ ((Γ ▷ ΠW (suc zero) B) ▷W suc zero)} {T : Ty Δ}
          {e : B [ liftW (suc zero) (wk {A = ΠW (suc zero) B}) ]T [ σ ]T ≈ T}
          (s : Tm Δ T) → s ≡ˢ coe e (appVL {Γ} (suc zero) {B} [ σ ]t) → (δ : ⟦ 𝒞C Δ ⟧C)
          (P : ⟦ 𝒞C ((Γ ▷ ΠW (suc zero) B) ▷W suc zero) ⟧C) → ⟦ 𝒞S σ ⟧S δ ≡ᶠ P
        → ⟦ 𝒞t s ⟧t δ ≅ᶠ AppV1.cell {Γ} {B} P
  appVᵏ {Γ} {Δ} {B} {σ} s es δ P eP =
    𝒞coeᵏ' s es δ λ t' et' → ≅ᶠ-tr (𝒞subᴾ {t = appVL {Γ} (suc zero) {B}} {σ = σ} t' et' δ P eP) (AppV1.appV-β {Γ} {B} P)
