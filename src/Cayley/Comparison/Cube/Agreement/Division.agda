{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- A naturality relation can be divided by another along an embedding of
-- graphs with decidable image, even if letters lead out of the image.
--
-- Squares.Division needs that they do not, and decides by the object where a
-- word starts.  Here a word is divided only if all of its objects are in the
-- image; at the other words the value is given in advance.
--
-- Squares.Division.Div decides by the root of the word and carries the
-- root's membership outward with `clo` (letters out of the image land in the
-- image).  This fails for c ↪ T, the small cone in the model at θ, since the
-- letter top → sec leaves c's image.  DivC drops `clo` and decides instead
-- by whether *every object of the word* is in the image (AllIm, decidable
-- from dec): there the completion to a 1-word is contractible from emb, F21h
-- and TlC alone (cplA).  So the 2→3 leaf is split three ways:
--
--   root outside the image          `top`  (Div.AtCell's given part);
--   root in, some object outside    `top2` (for T_c the words that start at
--                                   the top and go through sec; neither T_c
--                                   nor T_U constrains them, and in the
--                                   tower they come from Tower's reading at
--                                   the top);
--   every object in the image       the quotient at the body (DB) at the
--                                   unique completion, as in Div.
--
-- The cell triangle quantifies over 1-words only, whose 2-words lie
-- wholly in the image, so it never meets `top` or `top2`.
--
--   AtCell.F₂₃       the 2→3 leaves (Agreement.Agreement's Fc, as a function
--                    of top);
--   AtCell.F₂₃-top   = top at roots outside the image  (Fc-top);
--   AtCell.cᵀ        the cell triangle over V₂₃.lamN F₂₃  (Fc-tri).
--
-- The part of Div that does not use clo (word triangles, lamT, completions
-- of objects and letters, Cpl, re0, reS) is restated here, since Div's names
-- cannot be referenced without a `clo` argument.  Also JIm: the image of (a,
-- w) ↦ (jF a, eW a w) (Squares.ConeRestriction.ResJ's ι, the small cone c ↪
-- T) is an embedding with decidable image.
------------------------------------------------------------------------

module Cayley.Comparison.Cube.Agreement.Division where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences using (Σ-fib ; Σ-base ; Π-contr)
open import Cayley.Instances.SimplexStructure using (Dec ; yes ; no ; Fin-isSet)
open import Cayley.Instances.SemiSimplicialTypes using (Fin ; fzero ; fsuc)
open import Cayley.Correctness.Syntax.Base using (module Syntax ; module Interp)
open Syntax
open import Cayley.Correctness.Translation.Words using (ℕᵉ ; zero ; suc ; _▷W_ ; fstW ; ΠW)
open import Cayley.Comparison.Naturality.Triangles.Generic using (Tri)
open import Cayley.Comparison.Naturality.Triangles.Main using (module NatTri)
open import Cayley.Comparison.Naturality.Squares.IdentityTowers using (contr-≃ ; C13 ; D23)
open import Cayley.Comparison.Naturality.Squares.Composites using (Σ-isContr ; singl-contr')
open import Cayley.Comparison.Naturality.Squares.ConeRestriction using (jF)
open import Cayley.Comparison.Naturality.Squares.Division using (module Words ; module WordsN)

------------------------------------------------------------------------
-- Small lemmas.

¬-isProp : {A : Set} → isProp (A → ⊥)
¬-isProp f g = funext (λ x → ⊥-elim (f x))

dec× : {A B : Set} → Dec A → Dec B → Dec (A × B)
dec× (yes a) (yes b) = yes (a , b)
dec× (yes a) (no nb) = no (λ z → nb (snd z))
dec× (no na) _       = no (λ z → na (fst z))

prop-≃ : {A B : Set} → A ≃ B → isProp B → isProp A
prop-≃ e pB x y = sym (inv-η e x) ∙ ap (inv e) (pB (fst e x) (fst e y)) ∙ inv-η e y

dec-≃ : {A B : Set} → A ≃ B → Dec B → Dec A
dec-≃ e (yes b) = yes (inv e b)
dec-≃ e (no nb) = no (λ a → nb (fst e a))

-- The fibres of an equivalence are contractible (F21h for a graph).
equiv-fib : {A B : Set} (e : A ≃ B) (b : B) → isContr (Σ A (λ a → fst e a ≡ b))
equiv-fib e b = contr-≃ (Σ-base e (λ b' → b' ≡ b)) (singl-contr' b)

------------------------------------------------------------------------
-- The division without closure.

-- "Every object of the word is in the image", over the 2-words only.

module AllW {Ob₁ Ob₂ : Set} (ι₁ : Ob₁ → Ob₂) (H₂ : Ob₂ → Ob₂ → Set) (m₂ : (a b c : Ob₂) → H₂ b c → H₂ a b → H₂ a c) where

  Im : Ob₂ → Set
  Im x₂ = Σ Ob₁ (λ x₁ → ι₁ x₁ ≡ x₂)

  AllIm : (j : ℕᵉ) {Γ : Con} (γ₂ : Interp.⟦_⟧C H₂ m₂ Γ) → Words.Wd H₂ m₂ j γ₂ → Set
  AllIm zero    γ₂ (a , b , c , g , f) = Im a × (Im b × Im c)
  AllIm (suc j) γ₂ (w , x , h)         = AllIm j γ₂ w × Im x

  decAll : (dec : (x₂ : Ob₂) → Dec (Im x₂)) (j : ℕᵉ) {Γ : Con} (γ₂ : Interp.⟦_⟧C H₂ m₂ Γ) (w : Words.Wd H₂ m₂ j γ₂)
         → Dec (AllIm j γ₂ w)
  decAll dec zero    γ₂ (a , b , c , g , f) = dec× (dec a) (dec× (dec b) (dec c))
  decAll dec (suc j) γ₂ (w , x , h)         = dec× (decAll dec j γ₂ w) (dec x)

-- Along an inclusion of images.

module DivC {Ob₁ Ob₂ Ob₃ : Set} (ι₁ : Ob₁ → Ob₂) (ι₂ : Ob₂ → Ob₃)
       (H₁ : Ob₁ → Ob₁ → Set) (H₂ : Ob₂ → Ob₂ → Set) (H₃ : Ob₃ → Ob₃ → Set)
       (m₁ : (a b c : Ob₁) → H₁ b c → H₁ a b → H₁ a c) (m₂ : (a b c : Ob₂) → H₂ b c → H₂ a b → H₂ a c)
       (m₃ : (a b c : Ob₃) → H₃ b c → H₃ a b → H₃ a c)
       (S₁ : (a b : Ob₁) → H₁ a b → H₂ (ι₁ a) (ι₁ b) → Set)
       (Sm₁ : (a b c : Ob₁) {g' : H₁ b c} {g : H₂ (ι₁ b) (ι₁ c)} {f' : H₁ a b} {f : H₂ (ι₁ a) (ι₁ b)}
            → S₁ b c g' g → S₁ a b f' f → S₁ a c (m₁ a b c g' f') (m₂ (ι₁ a) (ι₁ b) (ι₁ c) g f))
       (S₂ : (a b : Ob₂) → H₂ a b → H₃ (ι₂ a) (ι₂ b) → Set)
       (Sm₂ : (a b c : Ob₂) {g' : H₂ b c} {g : H₃ (ι₂ b) (ι₂ c)} {f' : H₂ a b} {f : H₃ (ι₂ a) (ι₂ b)}
            → S₂ b c g' g → S₂ a b f' f → S₂ a c (m₂ a b c g' f') (m₃ (ι₂ a) (ι₂ b) (ι₂ c) g f))
       (S₁₃ : (a b : Ob₁) → H₁ a b → H₃ (ι₂ (ι₁ a)) (ι₂ (ι₁ b)) → Set)
       (Sm₁₃ : (a b c : Ob₁) {g' : H₁ b c} {g : H₃ (ι₂ (ι₁ b)) (ι₂ (ι₁ c))} {f' : H₁ a b} {f : H₃ (ι₂ (ι₁ a)) (ι₂ (ι₁ b))}
             → S₁₃ b c g' g → S₁₃ a b f' f → S₁₃ a c (m₁ a b c g' f') (m₃ (ι₂ (ι₁ a)) (ι₂ (ι₁ b)) (ι₂ (ι₁ c)) g f))
       (Tl : (a b : Ob₁) → Tri (S₁ a b) (S₂ (ι₁ a) (ι₁ b)) (S₁₃ a b))
       (Tlm : (a b c : Ob₁) {g₁ : H₁ b c} {g₂ : H₂ (ι₁ b) (ι₁ c)} {g₃ : H₃ (ι₂ (ι₁ b)) (ι₂ (ι₁ c))}
              {f₁ : H₁ a b} {f₂ : H₂ (ι₁ a) (ι₁ b)} {f₃ : H₃ (ι₂ (ι₁ a)) (ι₂ (ι₁ b))}
              {g₁₂ : S₁ b c g₁ g₂} {g₂₃ : S₂ (ι₁ b) (ι₁ c) g₂ g₃} {g₁₃ : S₁₃ b c g₁ g₃}
              {f₁₂ : S₁ a b f₁ f₂} {f₂₃ : S₂ (ι₁ a) (ι₁ b) f₂ f₃} {f₁₃ : S₁₃ a b f₁ f₃}
            → Tl b c g₁ g₂ g₃ g₁₂ g₂₃ g₁₃ → Tl a b f₁ f₂ f₃ f₁₂ f₂₃ f₁₃
            → Tl a c (m₁ a b c g₁ f₁) (m₂ (ι₁ a) (ι₁ b) (ι₁ c) g₂ f₂) (m₃ (ι₂ (ι₁ a)) (ι₂ (ι₁ b)) (ι₂ (ι₁ c)) g₃ f₃)
                    (Sm₁ a b c g₁₂ f₁₂) (Sm₂ (ι₁ a) (ι₁ b) (ι₁ c) g₂₃ f₂₃) (Sm₁₃ a b c g₁₃ f₁₃))
       -- composites of letter relations
       (TlC : (a b : Ob₁) → C13 (Tl a b))
       -- the 1→2 letter relation is a bijection
       (F21h : (a b : Ob₁) (u₂ : H₂ (ι₁ a) (ι₁ b)) → isContr (Σ (H₁ a b) (λ u₁ → S₁ a b u₁ u₂)))
       -- the image of ι₁: an embedding, decidable (no closure)
       (emb : (x₂ : Ob₂) → isProp (Σ Ob₁ (λ x₁ → ι₁ x₁ ≡ x₂)))
       (dec : (x₂ : Ob₂) → Dec (Σ Ob₁ (λ x₁ → ι₁ x₁ ≡ x₂))) where
  open NatTri ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm public
  module W₁ = Words H₁ m₁
  module W₂ = Words H₂ m₂
  module W₃ = Words H₃ m₃
  module V₁₂ = WordsN ι₁ H₁ H₂ m₁ m₂ S₁ Sm₁
  module V₂₃ = WordsN ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂
  module V₁₃ = WordsN (λ a → ι₂ (ι₁ a)) H₁ H₃ m₁ m₃ S₁₃ Sm₁₃

  Im : Ob₂ → Set
  Im x₂ = Σ Ob₁ (λ x₁ → ι₁ x₁ ≡ x₂)

  ----------------------------------------------------------------------
  -- Word triangles.

  mutual
    WdT : (j : ℕᵉ) {Γ : Con} {γ₁ : I₁.⟦ Γ ⟧C} {γ₂ : I₂.⟦ Γ ⟧C} {γ₃ : I₃.⟦ Γ ⟧C}
          {γ₁₂ : N₁₂.⟦ Γ ⟧Cᴺ γ₁ γ₂} {γ₂₃ : N₂₃.⟦ Γ ⟧Cᴺ γ₂ γ₃} {γ₁₃ : N₁₃.⟦ Γ ⟧Cᴺ γ₁ γ₃}
        → ⟦ Γ ⟧Cᵀ γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃
        → (w₁ : W₁.Wd j γ₁) (w₂ : W₂.Wd j γ₂) (w₃ : W₃.Wd j γ₃)
        → V₁₂.WdN j γ₁₂ w₁ w₂ → V₂₃.WdN j γ₂₃ w₂ w₃ → V₁₃.WdN j γ₁₃ w₁ w₃ → Set
    WdT zero γᵀ (a₁ , b₁ , c₁ , g₁ , f₁) (a₂ , b₂ , c₂ , g₂ , f₂) (a₃ , b₃ , c₃ , g₃ , f₃)
         (pa₁₂ , pb₁₂ , pc₁₂ , g₁₂ , f₁₂) (pa₂₃ , pb₂₃ , pc₂₃ , g₂₃ , f₂₃) (pa₁₃ , pb₁₃ , pc₁₃ , g₁₃ , f₁₃) =
      Σ (TriO pa₁₂ pa₂₃ pa₁₃) (λ paᵀ → Σ (TriO pb₁₂ pb₂₃ pb₁₃) (λ pbᵀ → Σ (TriO pc₁₂ pc₂₃ pc₁₃) (λ pcᵀ →
        Σ (homT pb₁₂ pb₂₃ pb₁₃ pbᵀ pc₁₂ pc₂₃ pc₁₃ pcᵀ g₁ g₂ g₃ g₁₂ g₂₃ g₁₃) (λ _ →
           homT pa₁₂ pa₂₃ pa₁₃ paᵀ pb₁₂ pb₂₃ pb₁₃ pbᵀ f₁ f₂ f₃ f₁₂ f₂₃ f₁₃))))
    WdT (suc j) {γ₁₂ = γ₁₂} {γ₂₃} {γ₁₃} γᵀ (w₁ , x₁ , h₁) (w₂ , x₂ , h₂) (w₃ , x₃ , h₃) (w₁₂ , p₁₂ , h₁₂) (w₂₃ , p₂₃ , h₂₃) (w₁₃ , p₁₃ , h₁₃) =
      Σ (WdT j γᵀ w₁ w₂ w₃ w₁₂ w₂₃ w₁₃) (λ wᵀ → Σ (TriO p₁₂ p₂₃ p₁₃) (λ pᵀ →
        homT p₁₂ p₂₃ p₁₃ pᵀ (N₁₂.⟦ fstW j ⟧oᴺ (V₁₂.extN j γ₁₂ w₁₂)) (N₂₃.⟦ fstW j ⟧oᴺ (V₂₃.extN j γ₂₃ w₂₃))
             (N₁₃.⟦ fstW j ⟧oᴺ (V₁₃.extN j γ₁₃ w₁₃)) (⟦ fstW j ⟧oᵀ (extT j γᵀ wᵀ)) h₁ h₂ h₃ h₁₂ h₂₃ h₁₃))

    extT : (j : ℕᵉ) {Γ : Con} {γ₁ : I₁.⟦ Γ ⟧C} {γ₂ : I₂.⟦ Γ ⟧C} {γ₃ : I₃.⟦ Γ ⟧C}
           {γ₁₂ : N₁₂.⟦ Γ ⟧Cᴺ γ₁ γ₂} {γ₂₃ : N₂₃.⟦ Γ ⟧Cᴺ γ₂ γ₃} {γ₁₃ : N₁₃.⟦ Γ ⟧Cᴺ γ₁ γ₃}
           (γᵀ : ⟦ Γ ⟧Cᵀ γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃)
           {w₁ : W₁.Wd j γ₁} {w₂ : W₂.Wd j γ₂} {w₃ : W₃.Wd j γ₃}
           {w₁₂ : V₁₂.WdN j γ₁₂ w₁ w₂} {w₂₃ : V₂₃.WdN j γ₂₃ w₂ w₃} {w₁₃ : V₁₃.WdN j γ₁₃ w₁ w₃}
         → WdT j γᵀ w₁ w₂ w₃ w₁₂ w₂₃ w₁₃
         → ⟦ Γ ▷W j ⟧Cᵀ (W₁.ext j γ₁ w₁) (W₂.ext j γ₂ w₂) (W₃.ext j γ₃ w₃)
                       (V₁₂.extN j γ₁₂ w₁₂) (V₂₃.extN j γ₂₃ w₂₃) (V₁₃.extN j γ₁₃ w₁₃)
    extT zero    γᵀ (paᵀ , pbᵀ , pcᵀ , gᵀ , fᵀ) = ((((γᵀ , paᵀ) , pbᵀ) , pcᵀ) , gᵀ) , fᵀ
    extT (suc j) γᵀ {w₁ , x₁ , h₁} {w₂ , x₂ , h₂} {w₃ , x₃ , h₃} {w₁₂ , p₁₂ , h₁₂} {w₂₃ , p₂₃ , h₂₃} {w₁₃ , p₁₃ , h₁₃}
         (wᵀ , pᵀ , hᵀ) = (extT j γᵀ wᵀ , pᵀ) , hᵀ

  -- A cell triangle, built from its readings at word triangles, with its
  -- 2→3 side built by V₂₃.lamN from its readings F₂₃ (in lockstep, so
  -- that the side is read back on the nose at every level).
  lamT : (j : ℕᵉ) {Γ : Con} (B : Ty (Γ ▷W j)) {γ₁ : I₁.⟦ Γ ⟧C} {γ₂ : I₂.⟦ Γ ⟧C} {γ₃ : I₃.⟦ Γ ⟧C}
         {γ₁₂ : N₁₂.⟦ Γ ⟧Cᴺ γ₁ γ₂} {γ₂₃ : N₂₃.⟦ Γ ⟧Cᴺ γ₂ γ₃} {γ₁₃ : N₁₃.⟦ Γ ⟧Cᴺ γ₁ γ₃}
         (γᵀ : ⟦ Γ ⟧Cᵀ γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃)
         (c₁ : I₁.⟦ ΠW j B ⟧T γ₁) (c₂ : I₂.⟦ ΠW j B ⟧T γ₂) (c₃ : I₃.⟦ ΠW j B ⟧T γ₃)
         (c₁₂ : N₁₂.⟦ ΠW j B ⟧Tᴺ γ₁₂ c₁ c₂) (c₁₃ : N₁₃.⟦ ΠW j B ⟧Tᴺ γ₁₃ c₁ c₃)
         (F₂₃ : (w₂ : W₂.Wd j γ₂) (w₃ : W₃.Wd j γ₃) (w₂₃ : V₂₃.WdN j γ₂₃ w₂ w₃)
              → N₂₃.⟦ B ⟧Tᴺ (V₂₃.extN j γ₂₃ w₂₃) (W₂.ev j B γ₂ c₂ w₂) (W₃.ev j B γ₃ c₃ w₃))
       → ((w₁ : W₁.Wd j γ₁) (w₂ : W₂.Wd j γ₂) (w₃ : W₃.Wd j γ₃)
          (w₁₂ : V₁₂.WdN j γ₁₂ w₁ w₂) (w₂₃ : V₂₃.WdN j γ₂₃ w₂ w₃) (w₁₃ : V₁₃.WdN j γ₁₃ w₁ w₃)
          (wᵀ : WdT j γᵀ w₁ w₂ w₃ w₁₂ w₂₃ w₁₃)
          → ⟦ B ⟧Tᵀ (extT j γᵀ wᵀ) (W₁.ev j B γ₁ c₁ w₁) (W₂.ev j B γ₂ c₂ w₂) (W₃.ev j B γ₃ c₃ w₃)
                    (V₁₂.evN j B γ₁₂ c₁₂ w₁ w₂ w₁₂) (F₂₃ w₂ w₃ w₂₃) (V₁₃.evN j B γ₁₃ c₁₃ w₁ w₃ w₁₃))
       → ⟦ ΠW j B ⟧Tᵀ γᵀ c₁ c₂ c₃ c₁₂ (V₂₃.lamN j B γ₂₃ c₂ c₃ F₂₃) c₁₃
  lamT zero B γᵀ c₁ c₂ c₃ c₁₂ c₁₃ F₂₃ G
       a₁ a₂ a₃ pa₁₂ pa₂₃ pa₁₃ paᵀ b₁ b₂ b₃ pb₁₂ pb₂₃ pb₁₃ pbᵀ d₁ d₂ d₃ pc₁₂ pc₂₃ pc₁₃ pcᵀ
       g₁ g₂ g₃ g₁₂ g₂₃ g₁₃ gᵀ f₁ f₂ f₃ f₁₂ f₂₃ f₁₃ fᵀ =
    G (a₁ , b₁ , d₁ , g₁ , f₁) (a₂ , b₂ , d₂ , g₂ , f₂) (a₃ , b₃ , d₃ , g₃ , f₃)
      (pa₁₂ , pb₁₂ , pc₁₂ , g₁₂ , f₁₂) (pa₂₃ , pb₂₃ , pc₂₃ , g₂₃ , f₂₃) (pa₁₃ , pb₁₃ , pc₁₃ , g₁₃ , f₁₃)
      (paᵀ , pbᵀ , pcᵀ , gᵀ , fᵀ)
  lamT (suc j) B γᵀ c₁ c₂ c₃ c₁₂ c₁₃ F₂₃ G =
    lamT j (Πo (Π (hom oz (oso (fstW j))) B)) γᵀ c₁ c₂ c₃ c₁₂ c₁₃
         (λ w₂ w₃ w₂₃ x₂ x₃ p h₂ h₃ hᴺ → F₂₃ (w₂ , x₂ , h₂) (w₃ , x₃ , h₃) (w₂₃ , p , hᴺ))
         (λ w₁ w₂ w₃ w₁₂ w₂₃ w₁₃ wᵀ x₁ x₂ x₃ p₁₂ p₂₃ p₁₃ pᵀ h₁ h₂ h₃ h₁₂ h₂₃ h₁₃ hᵀ →
            G (w₁ , x₁ , h₁) (w₂ , x₂ , h₂) (w₃ , x₃ , h₃) (w₁₂ , p₁₂ , h₁₂) (w₂₃ , p₂₃ , h₂₃) (w₁₃ , p₁₃ , h₁₃) (wᵀ , pᵀ , hᵀ))

  ----------------------------------------------------------------------
  -- Completions of 2-objects and 2-letters in the image.

  -- An object with its completion: a preimage, the 1→3 path, the triangle.
  ObjCp : {x₂ : Ob₂} {x₃ : Ob₃} → ι₂ x₂ ≡ x₃ → Set
  ObjCp {x₂} {x₃} p₂₃ = Σ (Im x₂) (λ q → Σ (ι₂ (ι₁ (fst q)) ≡ x₃) (λ p₁₃ → TriO (snd q) p₂₃ p₁₃))

  triC : {x₁ : Ob₁} {x₃ : Ob₃} (p₂₃ : ι₂ (ι₁ x₁) ≡ x₃) → isContr (Σ (ι₂ (ι₁ x₁) ≡ x₃) (λ p₁₃ → TriO refl p₂₃ p₁₃))
  triC refl = singl-contr refl

  objC : {x₂ : Ob₂} {x₃ : Ob₃} (p₂₃ : ι₂ x₂ ≡ x₃) → Im x₂ → isContr (ObjCp p₂₃)
  objC {x₂} p₂₃ q = Σ-isContr (q , emb x₂ q) (λ { (x₁ , refl) → triC p₂₃ })

  -- A letter with its completion, over completed objects.
  LetCp : {x₁ y₁ : Ob₁} {x₂ y₂ : Ob₂} {x₃ y₃ : Ob₃}
          (px₁₂ : ι₁ x₁ ≡ x₂) (px₂₃ : ι₂ x₂ ≡ x₃) (px₁₃ : ι₂ (ι₁ x₁) ≡ x₃) → TriO px₁₂ px₂₃ px₁₃
        → (py₁₂ : ι₁ y₁ ≡ y₂) (py₂₃ : ι₂ y₂ ≡ y₃) (py₁₃ : ι₂ (ι₁ y₁) ≡ y₃) → TriO py₁₂ py₂₃ py₁₃
        → (u₂ : H₂ x₂ y₂) (u₃ : H₃ x₃ y₃) → N₂₃.homN px₂₃ py₂₃ u₂ u₃ → Set
  LetCp {x₁} {y₁} px₁₂ px₂₃ px₁₃ pxᵀ py₁₂ py₂₃ py₁₃ pyᵀ u₂ u₃ u₂₃ =
    Σ (H₁ x₁ y₁) (λ u₁ → Σ (N₁₂.homN px₁₂ py₁₂ u₁ u₂) (λ u₁₂ → Σ (N₁₃.homN px₁₃ py₁₃ u₁ u₃) (λ u₁₃ →
      homT px₁₂ px₂₃ px₁₃ pxᵀ py₁₂ py₂₃ py₁₃ pyᵀ u₁ u₂ u₃ u₁₂ u₂₃ u₁₃)))

  letC : {x₁ y₁ : Ob₁} {x₂ y₂ : Ob₂} {x₃ y₃ : Ob₃}
         (px₁₂ : ι₁ x₁ ≡ x₂) (px₂₃ : ι₂ x₂ ≡ x₃) (px₁₃ : ι₂ (ι₁ x₁) ≡ x₃) (pxᵀ : TriO px₁₂ px₂₃ px₁₃)
         (py₁₂ : ι₁ y₁ ≡ y₂) (py₂₃ : ι₂ y₂ ≡ y₃) (py₁₃ : ι₂ (ι₁ y₁) ≡ y₃) (pyᵀ : TriO py₁₂ py₂₃ py₁₃)
         (u₂ : H₂ x₂ y₂) (u₃ : H₃ x₃ y₃) (u₂₃ : N₂₃.homN px₂₃ py₂₃ u₂ u₃)
       → isContr (LetCp px₁₂ px₂₃ px₁₃ pxᵀ py₁₂ py₂₃ py₁₃ pyᵀ u₂ u₃ u₂₃)
  letC {x₁} {y₁} refl refl _ refl refl refl _ refl u₂ u₃ u₂₃ =
    contr-≃ re (Σ-isContr (F21h x₁ y₁ u₂) (λ s → TlC x₁ y₁ (fst s) u₂ u₃ (snd s) u₂₃))
    where
      re : Σ (H₁ x₁ y₁) (λ u₁ → Σ (S₁ x₁ y₁ u₁ u₂) (λ u₁₂ → Σ (S₁₃ x₁ y₁ u₁ u₃) (λ u₁₃ → Tl x₁ y₁ u₁ u₂ u₃ u₁₂ u₂₃ u₁₃)))
         ≃ Σ (Σ (H₁ x₁ y₁) (λ u₁ → S₁ x₁ y₁ u₁ u₂)) (λ s → Σ (S₁₃ x₁ y₁ (fst s) u₃) (Tl x₁ y₁ (fst s) u₂ u₃ (snd s) u₂₃))
      re = (λ { (u₁ , u₁₂ , r) → (u₁ , u₁₂) , r }) , qinv→isEquiv (λ { ((u₁ , u₁₂) , r) → u₁ , u₁₂ , r }) (λ _ → refl) (λ _ → refl)

  ----------------------------------------------------------------------
  -- A 2-word related to a 1-word lies wholly in the image.

  allOf : (j : ℕᵉ) {Γ : Con} {γ₁ : I₁.⟦ Γ ⟧C} {γ₂ : I₂.⟦ Γ ⟧C} (γ₁₂ : N₁₂.⟦ Γ ⟧Cᴺ γ₁ γ₂)
          (w₁ : W₁.Wd j γ₁) (w₂ : W₂.Wd j γ₂) → V₁₂.WdN j γ₁₂ w₁ w₂ → AllW.AllIm ι₁ H₂ m₂ j γ₂ w₂
  allOf zero    γ₁₂ (a₁ , b₁ , c₁ , g₁ , f₁) (a₂ , b₂ , c₂ , g₂ , f₂) (pa , pb , pc , _ , _) = (a₁ , pa) , (b₁ , pb) , (c₁ , pc)
  allOf (suc j) γ₁₂ (w₁ , x₁ , h₁) (w₂ , x₂ , h₂) (w₁₂ , p , _) = allOf j γ₁₂ w₁ w₂ w₁₂ , (x₁ , p)

  ----------------------------------------------------------------------
  -- Completions of whole words: contractible when every object is in
  -- the image.

  module _ {Γ : Con} {γ₁ : I₁.⟦ Γ ⟧C} {γ₂ : I₂.⟦ Γ ⟧C} {γ₃ : I₃.⟦ Γ ⟧C}
           {γ₁₂ : N₁₂.⟦ Γ ⟧Cᴺ γ₁ γ₂} {γ₂₃ : N₂₃.⟦ Γ ⟧Cᴺ γ₂ γ₃} {γ₁₃ : N₁₃.⟦ Γ ⟧Cᴺ γ₁ γ₃}
           (γᵀ : ⟦ Γ ⟧Cᵀ γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃) where

    Cpl : (j : ℕᵉ) (w₂ : W₂.Wd j γ₂) (w₃ : W₃.Wd j γ₃) → V₂₃.WdN j γ₂₃ w₂ w₃ → Set
    Cpl j w₂ w₃ w₂₃ =
      Σ (W₁.Wd j γ₁) (λ w₁ → Σ (V₁₂.WdN j γ₁₂ w₁ w₂) (λ w₁₂ → Σ (V₁₃.WdN j γ₁₃ w₁ w₃) (λ w₁₃ →
        WdT j γᵀ w₁ w₂ w₃ w₁₂ w₂₃ w₁₃)))

    -- At length zero: three objects, then two letters.
    re0 : (a₂ b₂ c₂ : Ob₂) (g₂ : H₂ b₂ c₂) (f₂ : H₂ a₂ b₂) (a₃ b₃ c₃ : Ob₃) (g₃ : H₃ b₃ c₃) (f₃ : H₃ a₃ b₃)
          (pa₂₃ : ι₂ a₂ ≡ a₃) (pb₂₃ : ι₂ b₂ ≡ b₃) (pc₂₃ : ι₂ c₂ ≡ c₃)
          (g₂₃ : N₂₃.homN pb₂₃ pc₂₃ g₂ g₃) (f₂₃ : N₂₃.homN pa₂₃ pb₂₃ f₂ f₃)
        → Cpl zero (a₂ , b₂ , c₂ , g₂ , f₂) (a₃ , b₃ , c₃ , g₃ , f₃) (pa₂₃ , pb₂₃ , pc₂₃ , g₂₃ , f₂₃)
        ≃ Σ (ObjCp pa₂₃) (λ A → Σ (ObjCp pb₂₃) (λ B' → Σ (ObjCp pc₂₃) (λ C →
            Σ (LetCp (snd (fst B')) pb₂₃ (fst (snd B')) (snd (snd B')) (snd (fst C)) pc₂₃ (fst (snd C)) (snd (snd C)) g₂ g₃ g₂₃) (λ _ →
               LetCp (snd (fst A)) pa₂₃ (fst (snd A)) (snd (snd A)) (snd (fst B')) pb₂₃ (fst (snd B')) (snd (snd B')) f₂ f₃ f₂₃))))
    re0 a₂ b₂ c₂ g₂ f₂ a₃ b₃ c₃ g₃ f₃ pa₂₃ pb₂₃ pc₂₃ g₂₃ f₂₃ =
        (λ { ((a₁ , b₁ , c₁ , g₁ , f₁) , (pa₁₂ , pb₁₂ , pc₁₂ , g₁₂ , f₁₂) , (pa₁₃ , pb₁₃ , pc₁₃ , g₁₃ , f₁₃) , (paᵀ , pbᵀ , pcᵀ , gᵀ , fᵀ)) →
               ((a₁ , pa₁₂) , pa₁₃ , paᵀ) , ((b₁ , pb₁₂) , pb₁₃ , pbᵀ) , ((c₁ , pc₁₂) , pc₁₃ , pcᵀ)
             , (g₁ , g₁₂ , g₁₃ , gᵀ) , (f₁ , f₁₂ , f₁₃ , fᵀ) })
      , qinv→isEquiv
          (λ { (((a₁ , pa₁₂) , pa₁₃ , paᵀ) , ((b₁ , pb₁₂) , pb₁₃ , pbᵀ) , ((c₁ , pc₁₂) , pc₁₃ , pcᵀ)
               , (g₁ , g₁₂ , g₁₃ , gᵀ) , (f₁ , f₁₂ , f₁₃ , fᵀ)) →
               (a₁ , b₁ , c₁ , g₁ , f₁) , (pa₁₂ , pb₁₂ , pc₁₂ , g₁₂ , f₁₂) , (pa₁₃ , pb₁₃ , pc₁₃ , g₁₃ , f₁₃) , (paᵀ , pbᵀ , pcᵀ , gᵀ , fᵀ) })
          (λ _ → refl) (λ _ → refl)

    -- One letter more.
    reS : (j : ℕᵉ) (w₂ : W₂.Wd j γ₂) (x₂ : Ob₂) (h₂ : H₂ x₂ (W₂.root j γ₂ w₂))
          (w₃ : W₃.Wd j γ₃) (x₃ : Ob₃) (h₃ : H₃ x₃ (W₃.root j γ₃ w₃))
          (w₂₃ : V₂₃.WdN j γ₂₃ w₂ w₃) (p₂₃ : ι₂ x₂ ≡ x₃) (h₂₃ : N₂₃.homN p₂₃ (N₂₃.⟦ fstW j ⟧oᴺ (V₂₃.extN j γ₂₃ w₂₃)) h₂ h₃)
        → Cpl (suc j) (w₂ , x₂ , h₂) (w₃ , x₃ , h₃) (w₂₃ , p₂₃ , h₂₃)
        ≃ Σ (Cpl j w₂ w₃ w₂₃) (λ cp → Σ (ObjCp p₂₃) (λ X →
            LetCp (snd (fst X)) p₂₃ (fst (snd X)) (snd (snd X))
                  (N₁₂.⟦ fstW j ⟧oᴺ (V₁₂.extN j γ₁₂ (fst (snd cp)))) (N₂₃.⟦ fstW j ⟧oᴺ (V₂₃.extN j γ₂₃ w₂₃))
                  (N₁₃.⟦ fstW j ⟧oᴺ (V₁₃.extN j γ₁₃ (fst (snd (snd cp))))) (⟦ fstW j ⟧oᵀ (extT j γᵀ (snd (snd (snd cp)))))
                  h₂ h₃ h₂₃))
    reS j w₂ x₂ h₂ w₃ x₃ h₃ w₂₃ p₂₃ h₂₃ =
        (λ { ((w₁ , x₁ , h₁) , (w₁₂ , p₁₂ , h₁₂) , (w₁₃ , p₁₃ , h₁₃) , (wᵀ , pᵀ , hᵀ)) →
               (w₁ , w₁₂ , w₁₃ , wᵀ) , ((x₁ , p₁₂) , p₁₃ , pᵀ) , (h₁ , h₁₂ , h₁₃ , hᵀ) })
      , qinv→isEquiv
          (λ { ((w₁ , w₁₂ , w₁₃ , wᵀ) , ((x₁ , p₁₂) , p₁₃ , pᵀ) , (h₁ , h₁₂ , h₁₃ , hᵀ)) →
               (w₁ , x₁ , h₁) , (w₁₂ , p₁₂ , h₁₂) , (w₁₃ , p₁₃ , h₁₃) , (wᵀ , pᵀ , hᵀ) })
          (λ _ → refl) (λ _ → refl)

    cplA : (j : ℕᵉ) (w₂ : W₂.Wd j γ₂) (w₃ : W₃.Wd j γ₃) (w₂₃ : V₂₃.WdN j γ₂₃ w₂ w₃)
         → AllW.AllIm ι₁ H₂ m₂ j γ₂ w₂ → isContr (Cpl j w₂ w₃ w₂₃)
    cplA zero (a₂ , b₂ , c₂ , g₂ , f₂) (a₃ , b₃ , c₃ , g₃ , f₃) (pa₂₃ , pb₂₃ , pc₂₃ , g₂₃ , f₂₃) (qa , qb , qc) =
      contr-≃ (re0 a₂ b₂ c₂ g₂ f₂ a₃ b₃ c₃ g₃ f₃ pa₂₃ pb₂₃ pc₂₃ g₂₃ f₂₃)
        (Σ-isContr (objC pa₂₃ qa) λ A →
         Σ-isContr (objC pb₂₃ qb) λ B' →
         Σ-isContr (objC pc₂₃ qc) λ C →
         Σ-isContr (letC (snd (fst B')) pb₂₃ (fst (snd B')) (snd (snd B')) (snd (fst C)) pc₂₃ (fst (snd C)) (snd (snd C)) g₂ g₃ g₂₃) λ _ →
           letC (snd (fst A)) pa₂₃ (fst (snd A)) (snd (snd A)) (snd (fst B')) pb₂₃ (fst (snd B')) (snd (snd B')) f₂ f₃ f₂₃)
    cplA (suc j) (w₂ , x₂ , h₂) (w₃ , x₃ , h₃) (w₂₃ , p₂₃ , h₂₃) (al , qx) =
      contr-≃ (reS j w₂ x₂ h₂ w₃ x₃ h₃ w₂₃ p₂₃ h₂₃)
        (Σ-isContr (cplA j w₂ w₃ w₂₃ al) λ cp →
         Σ-isContr (objC p₂₃ qx) λ X →
           letC (snd (fst X)) p₂₃ (fst (snd X)) (snd (snd X))
                (N₁₂.⟦ fstW j ⟧oᴺ (V₁₂.extN j γ₁₂ (fst (snd cp)))) (N₂₃.⟦ fstW j ⟧oᴺ (V₂₃.extN j γ₂₃ w₂₃))
                (N₁₃.⟦ fstW j ⟧oᴺ (V₁₃.extN j γ₁₃ (fst (snd (snd cp))))) (⟦ fstW j ⟧oᵀ (extT j γᵀ (snd (snd (snd cp)))))
                h₂ h₃ h₂₃)

    --------------------------------------------------------------------
    -- The division at a cell, split three ways.

    module AtCell (j : ℕᵉ) (B : Ty (Γ ▷W j))
                  -- quotients at the body, over every triangle of points
                  (DB : {δ₁ : I₁.⟦ Γ ▷W j ⟧C} {δ₂ : I₂.⟦ Γ ▷W j ⟧C} {δ₃ : I₃.⟦ Γ ▷W j ⟧C}
                        {δ₁₂ : N₁₂.⟦ Γ ▷W j ⟧Cᴺ δ₁ δ₂} {δ₂₃ : N₂₃.⟦ Γ ▷W j ⟧Cᴺ δ₂ δ₃} {δ₁₃ : N₁₃.⟦ Γ ▷W j ⟧Cᴺ δ₁ δ₃}
                        (δᵀ : ⟦ Γ ▷W j ⟧Cᵀ δ₁ δ₂ δ₃ δ₁₂ δ₂₃ δ₁₃) → D23 (⟦ B ⟧Tᵀ δᵀ))
                  (c₁ : I₁.⟦ ΠW j B ⟧T γ₁) (c₂ : I₂.⟦ ΠW j B ⟧T γ₂) (c₃ : I₃.⟦ ΠW j B ⟧T γ₃)
                  (c₁₂ : N₁₂.⟦ ΠW j B ⟧Tᴺ γ₁₂ c₁ c₂) (c₁₃ : N₁₃.⟦ ΠW j B ⟧Tᴺ γ₁₃ c₁ c₃)
                  -- the Top2 words: root in the image, some object outside it
                  (top2 : (w₂ : W₂.Wd j γ₂) (w₃ : W₃.Wd j γ₃) (w₂₃ : V₂₃.WdN j γ₂₃ w₂ w₃)
                        → Im (W₂.root j γ₂ w₂) → (AllW.AllIm ι₁ H₂ m₂ j γ₂ w₂ → ⊥)
                        → N₂₃.⟦ B ⟧Tᴺ (V₂₃.extN j γ₂₃ w₂₃) (W₂.ev j B γ₂ c₂ w₂) (W₃.ev j B γ₃ c₃ w₃))
                  -- the words whose root is not in the image (Div.AtCell's top)
                  (top : (w₂ : W₂.Wd j γ₂) (w₃ : W₃.Wd j γ₃) (w₂₃ : V₂₃.WdN j γ₂₃ w₂ w₃)
                       → (Im (W₂.root j γ₂ w₂) → ⊥)
                       → N₂₃.⟦ B ⟧Tᴺ (V₂₃.extN j γ₂₃ w₂₃) (W₂.ev j B γ₂ c₂ w₂) (W₃.ev j B γ₃ c₃ w₃)) where

      Leaf : (w₂ : W₂.Wd j γ₂) (w₃ : W₃.Wd j γ₃) → V₂₃.WdN j γ₂₃ w₂ w₃ → Set
      Leaf w₂ w₃ w₂₃ = N₂₃.⟦ B ⟧Tᴺ (V₂₃.extN j γ₂₃ w₂₃) (W₂.ev j B γ₂ c₂ w₂) (W₃.ev j B γ₃ c₃ w₃)

      AllI : W₂.Wd j γ₂ → Set
      AllI = AllW.AllIm ι₁ H₂ m₂ j γ₂

      decA : (w₂ : W₂.Wd j γ₂) → Dec (AllI w₂)
      decA = AllW.decAll ι₁ H₂ m₂ dec j γ₂

      -- The leaf triangle at a completion, for a candidate 2→3 leaf.
      Q : (w₂ : W₂.Wd j γ₂) (w₃ : W₃.Wd j γ₃) (w₂₃ : V₂₃.WdN j γ₂₃ w₂ w₃) → Leaf w₂ w₃ w₂₃ → Cpl j w₂ w₃ w₂₃ → Set
      Q w₂ w₃ w₂₃ r (w₁ , w₁₂ , w₁₃ , wᵀ) =
        ⟦ B ⟧Tᵀ (extT j γᵀ wᵀ) (W₁.ev j B γ₁ c₁ w₁) (W₂.ev j B γ₂ c₂ w₂) (W₃.ev j B γ₃ c₃ w₃)
                (V₁₂.evN j B γ₁₂ c₁₂ w₁ w₂ w₁₂) r (V₁₃.evN j B γ₁₃ c₁₃ w₁ w₃ w₁₃)

      -- At a word wholly in the image: the quotient, with its triangle at
      -- every completion.
      pt : (w₂ : W₂.Wd j γ₂) (w₃ : W₃.Wd j γ₃) (w₂₃ : V₂₃.WdN j γ₂₃ w₂ w₃) → AllI w₂
         → isContr (Σ (Leaf w₂ w₃ w₂₃) (λ r → (cp : Cpl j w₂ w₃ w₂₃) → Q w₂ w₃ w₂₃ r cp))
      pt w₂ w₃ w₂₃ al =
        contr-≃ (Σ-fib (λ r → Π-contr {D = Q w₂ w₃ w₂₃ r} (cplA j w₂ w₃ w₂₃ al)))
          (DB (extT j γᵀ wᵀ) (W₁.ev j B γ₁ c₁ w₁) (W₂.ev j B γ₂ c₂ w₂) (W₃.ev j B γ₃ c₃ w₃)
              (V₁₂.evN j B γ₁₂ c₁₂ w₁ w₂ w₁₂) (V₁₃.evN j B γ₁₃ c₁₃ w₁ w₃ w₁₃))
        where
          w₁  = fst (fst (cplA j w₂ w₃ w₂₃ al))
          w₁₂ = fst (snd (fst (cplA j w₂ w₃ w₂₃ al)))
          w₁₃ = fst (snd (snd (fst (cplA j w₂ w₃ w₂₃ al))))
          wᵀ  = snd (snd (snd (fst (cplA j w₂ w₃ w₂₃ al))))

      -- The 2→3 leaf: by the root, then by the whole word.
      pickA : (w₂ : W₂.Wd j γ₂) (w₃ : W₃.Wd j γ₃) (w₂₃ : V₂₃.WdN j γ₂₃ w₂ w₃) → Im (W₂.root j γ₂ w₂)
            → Dec (AllI w₂) → Leaf w₂ w₃ w₂₃
      pickA w₂ w₃ w₂₃ q (yes al) = fst (fst (pt w₂ w₃ w₂₃ al))
      pickA w₂ w₃ w₂₃ q (no na)  = top2 w₂ w₃ w₂₃ q na

      pick : (w₂ : W₂.Wd j γ₂) (w₃ : W₃.Wd j γ₃) (w₂₃ : V₂₃.WdN j γ₂₃ w₂ w₃) → Dec (Im (W₂.root j γ₂ w₂))
           → Leaf w₂ w₃ w₂₃
      pick w₂ w₃ w₂₃ (yes q) = pickA w₂ w₃ w₂₃ q (decA w₂)
      pick w₂ w₃ w₂₃ (no nq) = top w₂ w₃ w₂₃ nq

      F₂₃ : (w₂ : W₂.Wd j γ₂) (w₃ : W₃.Wd j γ₃) (w₂₃ : V₂₃.WdN j γ₂₃ w₂ w₃) → Leaf w₂ w₃ w₂₃
      F₂₃ w₂ w₃ w₂₃ = pick w₂ w₃ w₂₃ (dec (W₂.root j γ₂ w₂))

      c₂₃ : N₂₃.⟦ ΠW j B ⟧Tᴺ γ₂₃ c₂ c₃
      c₂₃ = V₂₃.lamN j B γ₂₃ c₂ c₃ F₂₃

      -- The given parts are read back.
      pickNo : (w₂ : W₂.Wd j γ₂) (w₃ : W₃.Wd j γ₃) (w₂₃ : V₂₃.WdN j γ₂₃ w₂ w₃) (nq : Im (W₂.root j γ₂ w₂) → ⊥)
               (d : Dec (Im (W₂.root j γ₂ w₂))) → pick w₂ w₃ w₂₃ d ≡ top w₂ w₃ w₂₃ nq
      pickNo w₂ w₃ w₂₃ nq (yes q)  = ⊥-elim (nq q)
      pickNo w₂ w₃ w₂₃ nq (no nq') = ap (top w₂ w₃ w₂₃) (¬-isProp nq' nq)

      F₂₃-top : (w₂ : W₂.Wd j γ₂) (w₃ : W₃.Wd j γ₃) (w₂₃ : V₂₃.WdN j γ₂₃ w₂ w₃) (nq : Im (W₂.root j γ₂ w₂) → ⊥)
              → F₂₃ w₂ w₃ w₂₃ ≡ top w₂ w₃ w₂₃ nq
      F₂₃-top w₂ w₃ w₂₃ nq = pickNo w₂ w₃ w₂₃ nq (dec (W₂.root j γ₂ w₂))

      -- The triangle at a 1-word: its 2-word lies wholly in the image.
      triPickA : (w₁ : W₁.Wd j γ₁) (w₂ : W₂.Wd j γ₂) (w₃ : W₃.Wd j γ₃)
                 (w₁₂ : V₁₂.WdN j γ₁₂ w₁ w₂) (w₂₃ : V₂₃.WdN j γ₂₃ w₂ w₃) (w₁₃ : V₁₃.WdN j γ₁₃ w₁ w₃)
                 (wᵀ : WdT j γᵀ w₁ w₂ w₃ w₁₂ w₂₃ w₁₃) (q : Im (W₂.root j γ₂ w₂)) (d : Dec (AllI w₂))
               → Q w₂ w₃ w₂₃ (pickA w₂ w₃ w₂₃ q d) (w₁ , w₁₂ , w₁₃ , wᵀ)
      triPickA w₁ w₂ w₃ w₁₂ w₂₃ w₁₃ wᵀ q (yes al) = snd (fst (pt w₂ w₃ w₂₃ al)) (w₁ , w₁₂ , w₁₃ , wᵀ)
      triPickA w₁ w₂ w₃ w₁₂ w₂₃ w₁₃ wᵀ q (no na)  = ⊥-elim (na (allOf j γ₁₂ w₁ w₂ w₁₂))

      triPick : (w₁ : W₁.Wd j γ₁) (w₂ : W₂.Wd j γ₂) (w₃ : W₃.Wd j γ₃)
                (w₁₂ : V₁₂.WdN j γ₁₂ w₁ w₂) (w₂₃ : V₂₃.WdN j γ₂₃ w₂ w₃) (w₁₃ : V₁₃.WdN j γ₁₃ w₁ w₃)
                (wᵀ : WdT j γᵀ w₁ w₂ w₃ w₁₂ w₂₃ w₁₃) (d : Dec (Im (W₂.root j γ₂ w₂)))
              → Q w₂ w₃ w₂₃ (pick w₂ w₃ w₂₃ d) (w₁ , w₁₂ , w₁₃ , wᵀ)
      triPick w₁ w₂ w₃ w₁₂ w₂₃ w₁₃ wᵀ (yes q) = triPickA w₁ w₂ w₃ w₁₂ w₂₃ w₁₃ wᵀ q (decA w₂)
      triPick w₁ w₂ w₃ w₁₂ w₂₃ w₁₃ wᵀ (no nq) =
        ⊥-elim (nq (W₁.root j γ₁ w₁ , N₁₂.⟦ fstW j ⟧oᴺ (V₁₂.extN j γ₁₂ w₁₂)))

      cᵀ : ⟦ ΠW j B ⟧Tᵀ γᵀ c₁ c₂ c₃ c₁₂ c₂₃ c₁₃
      cᵀ = lamT j B γᵀ c₁ c₂ c₃ c₁₂ c₁₃ F₂₃
             (λ w₁ w₂ w₃ w₁₂ w₂₃ w₁₃ wᵀ → triPick w₁ w₂ w₃ w₁₂ w₂₃ w₁₃ wᵀ (dec (W₂.root j γ₂ w₂)))

------------------------------------------------------------------------
-- The image of (a , w) ↦ (jF a , eW a w) (Squares.ConeRestriction.ResJ's ι;
-- the small cone c ↪ ⊤⊤_θ): an embedding, decidable.  DivC's emb and dec
-- there. (Not closed under letters: top → sec leaves it.)

module JIm {n : ℕ} (W : Fin (suc (suc n)) → Set) (W' : Fin (suc n) → Set) (eW : (a : Fin (suc n)) → W' a ≃ W (jF a)) where

  Ob Ob' ObJ : Set
  Ob  = Σ (Fin (suc (suc n))) W
  Ob' = Σ (Fin (suc n)) W'
  ObJ = Σ (Fin (suc n)) (λ a → W (jF a))

  ι : Ob' → Ob
  ι o = jF (fst o) , fst (eW (fst o)) (snd o)

  ιj : ObJ → Ob
  ιj o = jF (fst o) , snd o

  private
    predJ : Fin (suc n) → Fin (suc (suc n)) → Fin (suc n)
    predJ d fzero           = fzero
    predJ d (fsuc fzero)    = d
    predJ d (fsuc (fsuc i)) = fsuc i

    predJ-jF : (d a : Fin (suc n)) → predJ d (jF a) ≡ a
    predJ-jF d fzero    = refl
    predJ-jF d (fsuc i) = refl

    jF-inj : {a b : Fin (suc n)} → jF a ≡ jF b → a ≡ b
    jF-inj {a} {b} q = sym (predJ-jF a a) ∙ ap (predJ a) q ∙ predJ-jF a b

    Pre : Fin (suc (suc n)) → Set
    Pre x = Σ (Fin (suc n)) (λ b → jF b ≡ x)

    pre-isProp : (x : Fin (suc (suc n))) → isProp (Pre x)
    pre-isProp x (b , e) (b' , e') = Σ-path (jF-inj (e ∙ sym e')) (Fin-isSet _ _ _ _)

    tr-sym : {x y : Fin (suc (suc n))} (e : x ≡ y) (w : W y) → tr W e (tr W (sym e) w) ≡ w
    tr-sym refl w = refl

    toP : (y : Ob) → Σ ObJ (λ o → ιj o ≡ y) → Pre (fst y)
    toP y (o , q) = fst o , ap fst q

    fromP : (y : Ob) → Pre (fst y) → Σ ObJ (λ o → ιj o ≡ y)
    fromP (x , w) (b , e) = (b , tr W (sym e) w) , Σ-path e (tr-sym e w)

    ft : (y : Ob) (u : Σ ObJ (λ o → ιj o ≡ y)) → fromP y (toP y u) ≡ u
    ft .(jF b , w) ((b , w) , refl) = refl

    embj : (y : Ob) → isProp (Σ ObJ (λ o → ιj o ≡ y))
    embj y u v = sym (ft y u) ∙ ap (fromP y) (pre-isProp (fst y) (toP y u) (toP y v)) ∙ ft y v

    decj : (y : Ob) → Dec (Σ ObJ (λ o → ιj o ≡ y))
    decj (fzero , w)         = yes ((fzero , w) , refl)
    decj (fsuc fzero , w)    = no (λ { ((fzero , v) , ()) ; ((fsuc b , v) , ()) })
    decj (fsuc (fsuc i) , w) = yes ((fsuc i , w) , refl)

    -- The fibres of ι are j's, along eW.
    fibE : (y : Ob) → Σ Ob' (λ o → ι o ≡ y) ≃ Σ ObJ (λ o → ιj o ≡ y)
    fibE y = Σ-base (Σ-fib eW) (λ o → ιj o ≡ y)

  embJ : (y : Ob) → isProp (Σ Ob' (λ o → ι o ≡ y))
  embJ y = prop-≃ (fibE y) (embj y)

  decJ : (y : Ob) → Dec (Σ Ob' (λ o → ι o ≡ y))
  decJ y = dec-≃ (fibE y) (decj y)
