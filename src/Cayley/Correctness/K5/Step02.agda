{-# OPTIONS --two-level --without-K #-}

------------------------------------------------------------------------
-- The translation of an associator α(g,f,h) is the translated associator
-- applied to the translations of g, f, and h.
--
--   assoc-β : ⟦ 𝒞t (assocApp α a b c x g f h) ⟧t γ
--             ≅ᶠ G A â B b̂ C ĉ g₁ ĝ₁ f₁ f̂₁ X x̂₁ h₁ ĥ₁
--
-- for any associator α, objects, letters, and point, where G is the
-- translated associator at a point equal to the translation's own, and the
-- arguments are equal to the translations of the syntactic ones (applied
-- through appᴳ and appoᴳ of Evaluation.GenericApplication).  The proof is a
-- chain of seven layers (appP and appoP, there), one per binder of Assocᴸ,
-- over the layers of assocRaw (K1 … K7), and then the outer coercion of
-- assocApp (sndCoe, there).
--
-- Closed instances must not chain at closed syntax: the conversion
-- checker then compares named contexts and types with their unfoldings,
-- and nested applications' inferred types with clean ones, by reducing
-- the translated types on both sides.
------------------------------------------------------------------------

module Cayley.Correctness.K5.Step02 where

open import Agda.Primitive
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
open import Agda.Builtin.Unit
open import Cayley.Correctness.Syntax.Base
open Syntax
open Check using (Assocᴸ ; Γ₃ ; Γ₄ ; Γ₅ ; AssocG ; AssocF ; AssocH)
open import Cayley.Correctness.Syntax.Conversions
open import Cayley.Correctness.Translation.Translation
open import Cayley.Correctness.Evaluation.Generic
open import Cayley.Correctness.Evaluation.GenericConstructors
open import Cayley.Correctness.Evaluation.GenericJ
open import Cayley.Correctness.Evaluation.Chaining
open import Cayley.Correctness.Evaluation.GenericApplication

module _ {Ob : Set} (H : Ob → Ob → Set) (m : (a b c : Ob) → H b c → H a b → H a c) where

  open Interp H m
  open EvG H m
  open Chain H m
  open App H m

  -- The data: the associator α and its arguments (syntax, generic); a
  -- point γ; the translated associator G at a point (δ , F) equal to the
  -- translation's own (eδ, eF, eG); and the arguments, each with its
  -- relation to the translation of the syntactic one.
  module AssocG {Δ : Con} (α : Tm Δ (Assocᴸ [ ε ]T)) (a b c x : Obj Δ)
                (g : Tm Δ (hom b c)) (f : Tm Δ (hom a b)) (h : Tm Δ (hom x a)) (γ : ⟦ 𝒞C Δ ⟧C)
                (δ : ⟦ 𝒞C ε ⟧C) (F : ⟦ Assocᴸ [ 𝒞p ε ]T ⟧T δ) (G : ⟦ 𝒞T Assocᴸ ⟧T (δ , F))
                (eδ : δ ≡ᶠ ⟦ 𝒞S (ε {Δ}) ⟧S γ)
                (eF : (t' : Tm Δ (Assocᴸ [ ε ]T)) → t' ≡ˢ α → F ≅ᶠ ⟦ t' ⟧t (⟦ 𝒞p Δ ⟧S γ))
                (eG : (t' : Tm Δ (Assocᴸ [ ε ]T)) → t' ≡ˢ α → G ≅ᶠ ⟦ 𝒞t t' ⟧t γ)
                (â₁ : H (⟦ 𝒞y ε ⟧o δ) (⟦ a [ 𝒞p Δ ]o ⟧o γ)) (eâ : â₁ ≅ᶠ ⟦ 𝒞w a ⟧t γ)
                (b̂₁ : H (⟦ 𝒞y (ε ▷o) ⟧o ((δ , ⟦ a [ 𝒞p Δ ]o ⟧o γ) , â₁)) (⟦ b [ 𝒞p Δ ]o ⟧o γ)) (eb̂ : b̂₁ ≅ᶠ ⟦ 𝒞w b ⟧t γ)
                (ĉ₁ : H (⟦ 𝒞y (ε ▷o ▷o) ⟧o ((((δ , ⟦ a [ 𝒞p Δ ]o ⟧o γ) , â₁) , ⟦ b [ 𝒞p Δ ]o ⟧o γ) , b̂₁))
                        (⟦ c [ 𝒞p Δ ]o ⟧o γ))
                (eĉ : ĉ₁ ≅ᶠ ⟦ 𝒞w c ⟧t γ) where

    δ₃ : ⟦ 𝒞C Γ₃ ⟧C
    δ₃ = ((((((δ , ⟦ a [ 𝒞p Δ ]o ⟧o γ) , â₁) , ⟦ b [ 𝒞p Δ ]o ⟧o γ) , b̂₁) , ⟦ c [ 𝒞p Δ ]o ⟧o γ) , ĉ₁)

    module _ (g₁ : ⟦ AssocG ⟧T (⟦ 𝒞p Γ₃ ⟧S δ₃)) (eg : g₁ ≅ᶠ ⟦ g ⟧t (⟦ 𝒞p Δ ⟧S γ))
             (ĝ₁ : ⟦ 𝒞T AssocG ⟧T (δ₃ , g₁)) (eĝ : ĝ₁ ≅ᶠ ⟦ 𝒞t g ⟧t γ)
             (f₁ : ⟦ AssocF ⟧T (⟦ 𝒞p Γ₄ ⟧S ((δ₃ , g₁) , ĝ₁))) (ef : f₁ ≅ᶠ ⟦ f ⟧t (⟦ 𝒞p Δ ⟧S γ))
             (f̂₁ : ⟦ 𝒞T AssocF ⟧T (((δ₃ , g₁) , ĝ₁) , f₁)) (ef̂ : f̂₁ ≅ᶠ ⟦ 𝒞t f ⟧t γ)
             (x̂₁ : H (⟦ 𝒞y Γ₅ ⟧o ((((δ₃ , g₁) , ĝ₁) , f₁) , f̂₁)) (⟦ x [ 𝒞p Δ ]o ⟧o γ)) (ex̂ : x̂₁ ≅ᶠ ⟦ 𝒞w x ⟧t γ)
             (h₁ : ⟦ AssocH ⟧T (⟦ 𝒞p (Γ₅ ▷o) ⟧S ((((((δ₃ , g₁) , ĝ₁) , f₁) , f̂₁) , ⟦ x [ 𝒞p Δ ]o ⟧o γ) , x̂₁)))
             (eh : h₁ ≅ᶠ ⟦ h ⟧t (⟦ 𝒞p Δ ⟧S γ))
             (ĥ₁ : ⟦ 𝒞T AssocH ⟧T (((((((δ₃ , g₁) , ĝ₁) , f₁) , f̂₁) , ⟦ x [ 𝒞p Δ ]o ⟧o γ) , x̂₁) , h₁))
             (eĥ : ĥ₁ ≅ᶠ ⟦ 𝒞t h ⟧t γ) where

      private
        lett : {B' : Ty Δ} {X : Set} {v : X} {t : Tm Δ B'} → v ≅ᶠ ⟦ t ⟧t (⟦ 𝒞p Δ ⟧S γ)
             → {A₀ : Ty Δ} {e : B' ≈ A₀} (u' : Tm Δ A₀) → u' ≡ˢ coe e t → v ≅ᶠ ⟦ u' ⟧t (⟦ 𝒞p Δ ⟧S γ)
        lett ev u' eu' = ≅ᶠ-tr ev (≅ᶠ-sym (peelT H m u' _ _ eu' (⟦ 𝒞p Δ ⟧S γ)))

        lett̂ : {B' : Ty Δ} {X : Set} {v : X} {t : Tm Δ B'} → v ≅ᶠ ⟦ 𝒞t t ⟧t γ
             → {A₀ : Ty Δ} {e : B' ≈ A₀} (u' : Tm Δ A₀) → u' ≡ˢ coe e t → v ≅ᶠ ⟦ 𝒞t u' ⟧t γ
        lett̂ ev u' eu' = ≅ᶠ-tr ev (≅ᶠ-sym (𝒞coeᵏ' u' eu' γ λ t' et' → stop𝒞 t' et' γ))

      K1 : Tm Δ _
      K1 = appoS α a
      inv1 : _≡ᶠ_ _ (Pt (ε ,o a) K1 γ)
      inv1 = appoP K1 reflˢ γ (λ r₀ er₀ → baseP' r₀ er₀ γ δ F G eδ eF eG) â₁ eâ
      K2 : Tm Δ _
      K2 = appoS K1 b
      inv2 : _≡ᶠ_ _ (Pt ((ε ,o a) ,o b) K2 γ)
      inv2 = appoP K2 reflˢ γ (λ r er → baseP r er γ inv1) b̂₁ eb̂
      K3 : Tm Δ _
      K3 = appoS K2 c
      inv3 : _≡ᶠ_ _ (Pt (((ε ,o a) ,o b) ,o c) K3 γ)
      inv3 = appoP K3 reflˢ γ (λ r er → baseP r er γ inv2) ĉ₁ eĉ
      K4 : Tm Δ _
      K4 = appS K3 (coe (sym≈ hom[]) g)
      inv4 : _≡ᶠ_ _ (Pt ((((ε ,o a) ,o b) ,o c) , coe (sym≈ hom[]) g) K4 γ)
      inv4 = appP K4 reflˢ γ (λ r er → baseP r er γ inv3) g₁ (λ u' eu' → lett eg u' eu') ĝ₁ (λ u' eu' → lett̂ eĝ u' eu')
      K5 : Tm Δ _
      K5 = appS K4 (coe (sym≈ hom[]) f)
      inv5 : _≡ᶠ_ _ (Pt (((((ε ,o a) ,o b) ,o c) , coe (sym≈ hom[]) g) , coe (sym≈ hom[]) f) K5 γ)
      inv5 = appP K5 reflˢ γ (λ r er → baseP r er γ inv4) f₁ (λ u' eu' → lett ef u' eu') f̂₁ (λ u' eu' → lett̂ ef̂ u' eu')
      K6 : Tm Δ _
      K6 = appoS K5 x
      inv6 : _≡ᶠ_ _ (Pt ((((((ε ,o a) ,o b) ,o c) , coe (sym≈ hom[]) g) , coe (sym≈ hom[]) f) ,o x) K6 γ)
      inv6 = appoP K6 reflˢ γ (λ r er → baseP r er γ inv5) x̂₁ ex̂
      K7 : Tm Δ _
      K7 = appS K6 (coe (sym≈ hom[]) h)
      inv7 : _≡ᶠ_ _ (Pt (((((((ε ,o a) ,o b) ,o c) , coe (sym≈ hom[]) g) , coe (sym≈ hom[]) f) ,o x) , coe (sym≈ hom[]) h) K7 γ)
      inv7 = appP K7 reflˢ γ (λ r er → baseP r er γ inv6) h₁ (λ u' eu' → lett eh u' eu') ĥ₁ (λ u' eu' → lett̂ eĥ u' eu')

      -- The translated associator applied, as the chain produces it: the
      -- point, the function and its translation at the last layer, equal
      -- to the translation's own.  No intermediate type is declared, so
      -- none is compared with its inferred form.
      assocInv : _≡ᶠ_ _ (Pt (assocσ a b c x g f h) (assocRaw α a b c x g f h) γ)
      assocInv = baseP (assocRaw α a b c x g f h) reflˢ γ inv7

      -- The translated application of the associator is the translated
      -- associator G applied, one layer at a time, to the arguments:
      -- appᴳ (appoᴳ (appᴳ (appᴳ (appoᴳ (appoᴳ (appoᴳ G A â) B b̂) C ĉ) g₁ ĝ₁)
      -- f₁ f̂₁) X x̂₁) h₁ ĥ₁, with A = ⟦ a [ 𝒞p Δ ]o ⟧o γ, ….  The type is
      -- left to inference.
      assoc-β : _
      assoc-β = ≅ᶠ-sym (sndCoe assocInv (assocApp α a b c x g f h) (assocApp-def α a b c x g f h))
