{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- The agreement of two relations at a word rooted in L comes with an
-- agreement of their triangles, as one path in a contractible type.
--
-- Agreement.WordTriangles keeps only the first component of this path;
-- Step03 needs both.  Generic, over Agreement.WordTriangles.Leg.
--
--   LegΣ.agreeΣ     the whole path in the contractible Σ of values with
--                   their triangles (Leg.ptG), whose first component is
--                   Leg.agreeL;
--   LegΣ.agreeL-q   it does not depend on the witness of the root;
--   LegΣ.extT       cell triangles with equal readings at every word
--                   triangle are equal (funext through ΠW j B).
------------------------------------------------------------------------

module Cayley.Comparison.Cube.SharedFace.Step02 where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Propositions using (isProp→isSet)
open import Cayley.Instances.SimplexStructure using (Dec)
open import Cayley.Correctness.Syntax.Base using (module Syntax ; module Interp)
open Syntax
open import Cayley.Correctness.Translation.Words using (ℕᵉ ; zero ; suc ; _▷W_ ; fstW ; ΠW)
open import Cayley.Comparison.Naturality.Relation using (module NatI)
open import Cayley.Comparison.Naturality.Triangles.Generic using (Tri)
open import Cayley.Comparison.Naturality.Triangles.Main using (module NatTri)
open import Cayley.Comparison.Naturality.Squares.IdentityTowers using (C13 ; D23)
open import Cayley.Comparison.Naturality.Squares.Division using (module Words ; module WordsN ; module Div)
open import Cayley.Comparison.Cube.Agreement.WordTriangles using (module Leg)

------------------------------------------------------------------------
-- One leg: the agreement's whole path, and extensionality.

module LegΣ {Ob₁ Ob₂ Ob₃ : Set} (ι₁ : Ob₁ → Ob₂) (ι₂ : Ob₂ → Ob₃)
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
       (TlC : (a b : Ob₁) → C13 (Tl a b))
       (F21h : (a b : Ob₁) (u₂ : H₂ (ι₁ a) (ι₁ b)) → isContr (Σ (H₁ a b) (λ u₁ → S₁ a b u₁ u₂)))
       (emb : (x₂ : Ob₂) → isProp (Σ Ob₁ (λ x₁ → ι₁ x₁ ≡ x₂)))
       (clo : (x₂ y₂ : Ob₂) → H₂ x₂ y₂ → Σ Ob₁ (λ x₁ → ι₁ x₁ ≡ x₂) → Σ Ob₁ (λ y₁ → ι₁ y₁ ≡ y₂))
       (dec : (x₂ : Ob₂) → Dec (Σ Ob₁ (λ x₁ → ι₁ x₁ ≡ x₂))) where

  -- Cell triangles are determined by their readings at word triangles.
  extT : (j : ℕᵉ) {Γ : Con} (B : Ty (Γ ▷W j)) → ∀ {γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃}
         (γᵀ : NatTri.⟦_⟧Cᵀ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃)
       → ∀ {c₁ c₂ c₃ c₁₂ c₂₃ c₁₃} (t t' : NatTri.⟦_⟧Tᵀ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm (ΠW j B) γᵀ c₁ c₂ c₃ c₁₂ c₂₃ c₁₃)
       → (∀ w₁ w₂ w₃ w₁₂ w₂₃ w₁₃ (wᵀ : Div.WdT ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm TlC F21h emb clo dec j γᵀ w₁ w₂ w₃ w₁₂ w₂₃ w₁₃)
          → Leg.evT ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm TlC F21h emb clo dec j B γᵀ t w₁ w₂ w₃ w₁₂ w₂₃ w₁₃ wᵀ ≡ Leg.evT ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm TlC F21h emb clo dec j B γᵀ t' w₁ w₂ w₃ w₁₂ w₂₃ w₁₃ wᵀ)
       → t ≡ t'
  extT zero B γᵀ t t' h =
    funext λ a₁ → funext λ a₂ → funext λ a₃ → funext λ pa₁₂ → funext λ pa₂₃ → funext λ pa₁₃ → funext λ paᵀ →
    funext λ b₁ → funext λ b₂ → funext λ b₃ → funext λ pb₁₂ → funext λ pb₂₃ → funext λ pb₁₃ → funext λ pbᵀ →
    funext λ d₁ → funext λ d₂ → funext λ d₃ → funext λ pc₁₂ → funext λ pc₂₃ → funext λ pc₁₃ → funext λ pcᵀ →
    funext λ g₁ → funext λ g₂ → funext λ g₃ → funext λ g₁₂ → funext λ g₂₃ → funext λ g₁₃ → funext λ gᵀ →
    funext λ f₁ → funext λ f₂ → funext λ f₃ → funext λ f₁₂ → funext λ f₂₃ → funext λ f₁₃ → funext λ fᵀ →
      h (a₁ , b₁ , d₁ , g₁ , f₁) (a₂ , b₂ , d₂ , g₂ , f₂) (a₃ , b₃ , d₃ , g₃ , f₃)
        (pa₁₂ , pb₁₂ , pc₁₂ , g₁₂ , f₁₂) (pa₂₃ , pb₂₃ , pc₂₃ , g₂₃ , f₂₃) (pa₁₃ , pb₁₃ , pc₁₃ , g₁₃ , f₁₃)
        (paᵀ , pbᵀ , pcᵀ , gᵀ , fᵀ)
  extT (suc j) B γᵀ t t' h =
    extT j (Πo (Π (hom oz (oso (fstW j))) B)) γᵀ t t' λ w₁ w₂ w₃ w₁₂ w₂₃ w₁₃ wᵀ →
      funext λ x₁ → funext λ x₂ → funext λ x₃ → funext λ p₁₂ → funext λ p₂₃ → funext λ p₁₃ → funext λ pᵀ →
      funext λ h₁ → funext λ h₂ → funext λ h₃ → funext λ h₁₂ → funext λ h₂₃ → funext λ h₁₃ → funext λ hᵀ →
        h (w₁ , x₁ , h₁) (w₂ , x₂ , h₂) (w₃ , x₃ , h₃) (w₁₂ , p₁₂ , h₁₂) (w₂₃ , p₂₃ , h₂₃) (w₁₃ , p₁₃ , h₁₃) (wᵀ , pᵀ , hᵀ)

  module _ (j : ℕᵉ) {Γ : Con} (B : Ty (Γ ▷W j)) {γ₁ : Interp.⟦_⟧C H₁ m₁ Γ} {γ₂ : Interp.⟦_⟧C H₂ m₂ Γ}
           {γ₃ : Interp.⟦_⟧C H₃ m₃ Γ} {γ₁₂ : NatI.⟦_⟧Cᴺ ι₁ H₁ H₂ m₁ m₂ S₁ Sm₁ Γ γ₁ γ₂}
           {γ₂₃ : NatI.⟦_⟧Cᴺ ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ Γ γ₂ γ₃}
           {γ₁₃ : NatI.⟦_⟧Cᴺ (λ a → ι₂ (ι₁ a)) H₁ H₃ m₁ m₃ S₁₃ Sm₁₃ Γ γ₁ γ₃}
           (γᵀ : NatTri.⟦_⟧Cᵀ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃)
           -- quotients at the body, over every triangle of points (Div's DB)
           (DB : {δ₁ : Interp.⟦_⟧C H₁ m₁ (Γ ▷W j)} {δ₂ : Interp.⟦_⟧C H₂ m₂ (Γ ▷W j)} {δ₃ : Interp.⟦_⟧C H₃ m₃ (Γ ▷W j)}
                 {δ₁₂ : NatI.⟦_⟧Cᴺ ι₁ H₁ H₂ m₁ m₂ S₁ Sm₁ (Γ ▷W j) δ₁ δ₂}
                 {δ₂₃ : NatI.⟦_⟧Cᴺ ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ (Γ ▷W j) δ₂ δ₃}
                 {δ₁₃ : NatI.⟦_⟧Cᴺ (λ a → ι₂ (ι₁ a)) H₁ H₃ m₁ m₃ S₁₃ Sm₁₃ (Γ ▷W j) δ₁ δ₃}
                 (δᵀ : NatTri.⟦_⟧Cᵀ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm (Γ ▷W j) δ₁ δ₂ δ₃ δ₁₂ δ₂₃ δ₁₃)
               → D23 (NatTri.⟦_⟧Tᵀ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm B δᵀ))
           (c₁ : Interp.⟦_⟧T H₁ m₁ (ΠW j B) γ₁) (c₂ : Interp.⟦_⟧T H₂ m₂ (ΠW j B) γ₂) (c₃ : Interp.⟦_⟧T H₃ m₃ (ΠW j B) γ₃)
           (c₁₂ : NatI.⟦_⟧Tᴺ ι₁ H₁ H₂ m₁ m₂ S₁ Sm₁ (ΠW j B) γ₁₂ c₁ c₂)
           (c₁₃ : NatI.⟦_⟧Tᴺ (λ a → ι₂ (ι₁ a)) H₁ H₃ m₁ m₃ S₁₃ Sm₁₃ (ΠW j B) γ₁₃ c₁ c₃) where

    -- The leaves with their triangles at every completion.
    QΠ : (w₂ : Words.Wd H₂ m₂ j γ₂) (w₃ : Words.Wd H₃ m₃ j γ₃) (w₂₃ : WordsN.WdN ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ j γ₂₃ w₂ w₃) → Leg.N23 ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm TlC F21h emb clo dec j B γᵀ DB c₁ c₂ c₃ c₁₂ c₁₃ w₂ w₃ w₂₃ → Set
    QΠ w₂ w₃ w₂₃ r = (cp : Div.Cpl ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm TlC F21h emb clo dec γᵀ j w₂ w₃ w₂₃) → Leg.QG ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm TlC F21h emb clo dec j B γᵀ DB c₁ c₂ c₃ c₁₂ c₁₃ w₂ w₃ w₂₃ r cp

    -- The agreement's whole path.
    agreeΣ : (n n' : NatI.⟦_⟧Tᴺ ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ (ΠW j B) γ₂₃ c₂ c₃) (t : NatTri.⟦_⟧Tᵀ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm (ΠW j B) γᵀ c₁ c₂ c₃ c₁₂ n c₁₃) (t' : NatTri.⟦_⟧Tᵀ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm (ΠW j B) γᵀ c₁ c₂ c₃ c₁₂ n' c₁₃)
             (w₂ : Words.Wd H₂ m₂ j γ₂) (w₃ : Words.Wd H₃ m₃ j γ₃) (w₂₃ : WordsN.WdN ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ j γ₂₃ w₂ w₃) (q : Σ Ob₁ (λ x₁ → ι₁ x₁ ≡ Words.root H₂ m₂ j γ₂ w₂))
           → _≡_ {A = Σ (Leg.N23 ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm TlC F21h emb clo dec j B γᵀ DB c₁ c₂ c₃ c₁₂ c₁₃ w₂ w₃ w₂₃) (QΠ w₂ w₃ w₂₃)}
                 (WordsN.evN ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ j B γ₂₃ n w₂ w₃ w₂₃ , Leg.atCpl ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm TlC F21h emb clo dec j B γᵀ DB c₁ c₂ c₃ c₁₂ c₁₃ n t w₂ w₃ w₂₃)
                 (WordsN.evN ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ j B γ₂₃ n' w₂ w₃ w₂₃ , Leg.atCpl ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm TlC F21h emb clo dec j B γᵀ DB c₁ c₂ c₃ c₁₂ c₁₃ n' t' w₂ w₃ w₂₃)
    agreeΣ n n' t t' w₂ w₃ w₂₃ q = isContr→isProp (Leg.ptG ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm TlC F21h emb clo dec j B γᵀ DB c₁ c₂ c₃ c₁₂ c₁₃ w₂ w₃ w₂₃ q) _ _

    agreeL-q : (n n' : NatI.⟦_⟧Tᴺ ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ (ΠW j B) γ₂₃ c₂ c₃) (t : NatTri.⟦_⟧Tᵀ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm (ΠW j B) γᵀ c₁ c₂ c₃ c₁₂ n c₁₃) (t' : NatTri.⟦_⟧Tᵀ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm (ΠW j B) γᵀ c₁ c₂ c₃ c₁₂ n' c₁₃)
               (w₂ : Words.Wd H₂ m₂ j γ₂) (w₃ : Words.Wd H₃ m₃ j γ₃) (w₂₃ : WordsN.WdN ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ j γ₂₃ w₂ w₃) (q q' : Σ Ob₁ (λ x₁ → ι₁ x₁ ≡ Words.root H₂ m₂ j γ₂ w₂))
             → Leg.agreeL ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm TlC F21h emb clo dec j B γᵀ DB c₁ c₂ c₃ c₁₂ c₁₃ n n' t t' w₂ w₃ w₂₃ q ≡ Leg.agreeL ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm TlC F21h emb clo dec j B γᵀ DB c₁ c₂ c₃ c₁₂ c₁₃ n n' t t' w₂ w₃ w₂₃ q'
    agreeL-q n n' t t' w₂ w₃ w₂₃ q q' =
      ap (ap fst) (isProp→isSet (isContr→isProp (Leg.ptG ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm TlC F21h emb clo dec j B γᵀ DB c₁ c₂ c₃ c₁₂ c₁₃ w₂ w₃ w₂₃ q))
                    (agreeΣ n n' t t' w₂ w₃ w₂₃ q) (agreeΣ n n' t t' w₂ w₃ w₂₃ q'))
