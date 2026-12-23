{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- Two naturality relations that complete the same two sides of a triangle of
-- cells agree at every word that starts in the image of the first map.
--
-- Generic, over the data of Squares.Division.
--
--   LamN.evN-lamN  WordsN's lamN read back by evN: F on the nose at
--                  every word (by induction on the length);
--   Leg.evT        a cell triangle ⟦ ΠW j B ⟧Tᵀ read at a word triangle
--                  (the converse of Div's lamT);
--   Leg.QG, ptG    Div's leaf triangle and quotient at a word that starts in
--                  the image, without AtCell's `top` (which pt never reads);
--   Leg.agreeL     two cell triangles over the same 1→2 and 1→3 sides
--                  have 2→3 sides that agree at every word whose root is
--                  in the image (they are both quotients there).
------------------------------------------------------------------------

module Cayley.Comparison.Cube.Agreement.WordTriangles where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences using (Σ-fib ; Π-contr)
open import Cayley.Instances.SimplexStructure using (Dec)
open import Cayley.Correctness.Syntax.Base using (module Syntax ; module Interp)
open Syntax
open import Cayley.Correctness.Translation.Words using (ℕᵉ ; zero ; suc ; _▷W_ ; fstW ; ΠW)
open import Cayley.Comparison.Naturality.Relation using (module NatI)
open import Cayley.Comparison.Naturality.Triangles.Generic using (Tri)
open import Cayley.Comparison.Naturality.Triangles.Main using (module NatTri)
open import Cayley.Comparison.Naturality.Squares.IdentityTowers using (contr-≃ ; C13 ; D23)
open import Cayley.Comparison.Naturality.Squares.Division using (module Words ; module WordsN ; module Div)

-- Equal functions are equal at every argument.
appEq : {A : Set} {B : A → Set} {f g : (a : A) → B a} → f ≡ g → (a : A) → f a ≡ g a
appEq refl a = refl

------------------------------------------------------------------------
-- lamN read back.

module LamN {Ob' Ob : Set} (ι : Ob' → Ob) (H' : Ob' → Ob' → Set) (H : Ob → Ob → Set)
            (m' : (a b c : Ob') → H' b c → H' a b → H' a c) (m : (a b c : Ob) → H b c → H a b → H a c)
            (S : (a b : Ob') → H' a b → H (ι a) (ι b) → Set)
            (Sm : (a b c : Ob') {g' : H' b c} {g : H (ι b) (ι c)} {f' : H' a b} {f : H (ι a) (ι b)}
                → S b c g' g → S a b f' f → S a c (m' a b c g' f') (m (ι a) (ι b) (ι c) g f)) where

  evN-lamN : (j : ℕᵉ) {Γ : Con} (B : Ty (Γ ▷W j)) {γ₁ : Interp.⟦_⟧C H' m' Γ} {γ₂ : Interp.⟦_⟧C H m Γ}
             (γᴺ : NatI.⟦_⟧Cᴺ ι H' H m' m S Sm Γ γ₁ γ₂)
             (c₁ : Interp.⟦_⟧T H' m' (ΠW j B) γ₁) (c₂ : Interp.⟦_⟧T H m (ΠW j B) γ₂)
             (F : (w₁ : Words.Wd H' m' j γ₁) (w₂ : Words.Wd H m j γ₂) (wᴺ : WordsN.WdN ι H' H m' m S Sm j γᴺ w₁ w₂)
                → NatI.⟦_⟧Tᴺ ι H' H m' m S Sm B (WordsN.extN ι H' H m' m S Sm j γᴺ wᴺ)
                             (Words.ev H' m' j B γ₁ c₁ w₁) (Words.ev H m j B γ₂ c₂ w₂))
             (w₁ : Words.Wd H' m' j γ₁) (w₂ : Words.Wd H m j γ₂) (wᴺ : WordsN.WdN ι H' H m' m S Sm j γᴺ w₁ w₂)
           → WordsN.evN ι H' H m' m S Sm j B γᴺ (WordsN.lamN ι H' H m' m S Sm j B γᴺ c₁ c₂ F) w₁ w₂ wᴺ ≡ F w₁ w₂ wᴺ
  evN-lamN zero    B γᴺ c₁ c₂ F (a₁ , b₁ , d₁ , g₁ , f₁) (a₂ , b₂ , d₂ , g₂ , f₂) (pa , pb , pc , gᴺ , fᴺ) = refl
  evN-lamN (suc j) B γᴺ c₁ c₂ F (w₁ , x₁ , h₁) (w₂ , x₂ , h₂) (wᴺ , p , hᴺ) =
    appEq (appEq (appEq (appEq (appEq (appEq
      (evN-lamN j (Πo (Π (hom oz (oso (fstW j))) B)) γᴺ c₁ c₂
                (λ w₁ w₂ wᴺ x₁ x₂ p h₁ h₂ hᴺ → F (w₁ , x₁ , h₁) (w₂ , x₂ , h₂) (wᴺ , p , hᴺ)) w₁ w₂ wᴺ)
      x₁) x₂) p) h₁) h₂) hᴺ

------------------------------------------------------------------------
-- One leg of the cube: a NatTri over ι₁ and ι₂ with Div's hypotheses.

module Leg {Ob₁ Ob₂ Ob₃ : Set} (ι₁ : Ob₁ → Ob₂) (ι₂ : Ob₂ → Ob₃)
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

  -- A cell triangle read at a word triangle.
  evT : (j : ℕᵉ) {Γ : Con} (B : Ty (Γ ▷W j)) → ∀ {γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃}
        (γᵀ : NatTri.⟦_⟧Cᵀ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃)
      → ∀ {c₁ c₂ c₃ c₁₂ c₂₃ c₁₃}
      → NatTri.⟦_⟧Tᵀ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm (ΠW j B) γᵀ c₁ c₂ c₃ c₁₂ c₂₃ c₁₃
      → ∀ w₁ w₂ w₃ w₁₂ w₂₃ w₁₃
        (wᵀ : Div.WdT ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm TlC F21h emb clo dec j γᵀ w₁ w₂ w₃ w₁₂ w₂₃ w₁₃)
      → NatTri.⟦_⟧Tᵀ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm B
          (Div.extT ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm TlC F21h emb clo dec j γᵀ wᵀ)
          (Words.ev H₁ m₁ j B γ₁ c₁ w₁) (Words.ev H₂ m₂ j B γ₂ c₂ w₂) (Words.ev H₃ m₃ j B γ₃ c₃ w₃)
          (WordsN.evN ι₁ H₁ H₂ m₁ m₂ S₁ Sm₁ j B γ₁₂ c₁₂ w₁ w₂ w₁₂)
          (WordsN.evN ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ j B γ₂₃ c₂₃ w₂ w₃ w₂₃)
          (WordsN.evN (λ a → ι₂ (ι₁ a)) H₁ H₃ m₁ m₃ S₁₃ Sm₁₃ j B γ₁₃ c₁₃ w₁ w₃ w₁₃)
  evT zero B γᵀ cᵀ (a₁ , b₁ , d₁ , g₁ , f₁) (a₂ , b₂ , d₂ , g₂ , f₂) (a₃ , b₃ , d₃ , g₃ , f₃)
      (pa₁₂ , pb₁₂ , pc₁₂ , g₁₂ , f₁₂) (pa₂₃ , pb₂₃ , pc₂₃ , g₂₃ , f₂₃) (pa₁₃ , pb₁₃ , pc₁₃ , g₁₃ , f₁₃)
      (paᵀ , pbᵀ , pcᵀ , gᵀ , fᵀ) =
    cᵀ a₁ a₂ a₃ pa₁₂ pa₂₃ pa₁₃ paᵀ b₁ b₂ b₃ pb₁₂ pb₂₃ pb₁₃ pbᵀ d₁ d₂ d₃ pc₁₂ pc₂₃ pc₁₃ pcᵀ
       g₁ g₂ g₃ g₁₂ g₂₃ g₁₃ gᵀ f₁ f₂ f₃ f₁₂ f₂₃ f₁₃ fᵀ
  evT (suc j) B γᵀ cᵀ (w₁ , x₁ , h₁) (w₂ , x₂ , h₂) (w₃ , x₃ , h₃) (w₁₂ , p₁₂ , h₁₂) (w₂₃ , p₂₃ , h₂₃) (w₁₃ , p₁₃ , h₁₃)
      (wᵀ , pᵀ , hᵀ) =
    evT j (Πo (Π (hom oz (oso (fstW j))) B)) γᵀ cᵀ w₁ w₂ w₃ w₁₂ w₂₃ w₁₃ wᵀ
        x₁ x₂ x₃ p₁₂ p₂₃ p₁₃ pᵀ h₁ h₂ h₃ h₁₂ h₂₃ h₁₃ hᵀ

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

    -- The 2→3 leaves at a word.
    N23 : (w₂ : Words.Wd H₂ m₂ j γ₂) (w₃ : Words.Wd H₃ m₃ j γ₃) (w₂₃ : WordsN.WdN ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ j γ₂₃ w₂ w₃) → Set
    N23 w₂ w₃ w₂₃ = NatI.⟦_⟧Tᴺ ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ B (WordsN.extN ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ j γ₂₃ w₂₃)
                      (Words.ev H₂ m₂ j B γ₂ c₂ w₂) (Words.ev H₃ m₃ j B γ₃ c₃ w₃)

    -- The leaf triangle at a completion (Div.AtCell.Q).
    QG : (w₂ : Words.Wd H₂ m₂ j γ₂) (w₃ : Words.Wd H₃ m₃ j γ₃) (w₂₃ : WordsN.WdN ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ j γ₂₃ w₂ w₃)
       → N23 w₂ w₃ w₂₃ → Div.Cpl ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm TlC F21h emb clo dec γᵀ j w₂ w₃ w₂₃ → Set
    QG w₂ w₃ w₂₃ r (w₁ , w₁₂ , w₁₃ , wᵀ) =
      NatTri.⟦_⟧Tᵀ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm B
        (Div.extT ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm TlC F21h emb clo dec j γᵀ wᵀ)
        (Words.ev H₁ m₁ j B γ₁ c₁ w₁) (Words.ev H₂ m₂ j B γ₂ c₂ w₂) (Words.ev H₃ m₃ j B γ₃ c₃ w₃)
        (WordsN.evN ι₁ H₁ H₂ m₁ m₂ S₁ Sm₁ j B γ₁₂ c₁₂ w₁ w₂ w₁₂) r
        (WordsN.evN (λ a → ι₂ (ι₁ a)) H₁ H₃ m₁ m₃ S₁₃ Sm₁₃ j B γ₁₃ c₁₃ w₁ w₃ w₁₃)

    -- The quotient at an image-rooted word (Div.AtCell.pt).
    ptG : (w₂ : Words.Wd H₂ m₂ j γ₂) (w₃ : Words.Wd H₃ m₃ j γ₃) (w₂₃ : WordsN.WdN ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ j γ₂₃ w₂ w₃)
        → Σ Ob₁ (λ x₁ → ι₁ x₁ ≡ Words.root H₂ m₂ j γ₂ w₂)
        → isContr (Σ (N23 w₂ w₃ w₂₃) (λ r →
            (cp : Div.Cpl ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm TlC F21h emb clo dec γᵀ j w₂ w₃ w₂₃)
            → QG w₂ w₃ w₂₃ r cp))
    ptG w₂ w₃ w₂₃ q =
      contr-≃ (Σ-fib (λ r → Π-contr {D = QG w₂ w₃ w₂₃ r} cC))
        (DB (Div.extT ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm TlC F21h emb clo dec j γᵀ wᵀ)
            (Words.ev H₁ m₁ j B γ₁ c₁ w₁) (Words.ev H₂ m₂ j B γ₂ c₂ w₂) (Words.ev H₃ m₃ j B γ₃ c₃ w₃)
            (WordsN.evN ι₁ H₁ H₂ m₁ m₂ S₁ Sm₁ j B γ₁₂ c₁₂ w₁ w₂ w₁₂)
            (WordsN.evN (λ a → ι₂ (ι₁ a)) H₁ H₃ m₁ m₃ S₁₃ Sm₁₃ j B γ₁₃ c₁₃ w₁ w₃ w₁₃))
      where
        cC = Div.cplC ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm TlC F21h emb clo dec γᵀ j w₂ w₃ w₂₃ q
        w₁  = fst (fst cC)
        w₁₂ = fst (snd (fst cC))
        w₁₃ = fst (snd (snd (fst cC)))
        wᵀ  = snd (snd (snd (fst cC)))

    -- A cell triangle's 2→3 side, read at an image-rooted word, is the
    -- quotient there: with its readings at every completion.
    atCpl : (c₂₃ : NatI.⟦_⟧Tᴺ ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ (ΠW j B) γ₂₃ c₂ c₃)
          → NatTri.⟦_⟧Tᵀ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm (ΠW j B) γᵀ c₁ c₂ c₃ c₁₂ c₂₃ c₁₃
          → (w₂ : Words.Wd H₂ m₂ j γ₂) (w₃ : Words.Wd H₃ m₃ j γ₃) (w₂₃ : WordsN.WdN ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ j γ₂₃ w₂ w₃)
          → (cp : Div.Cpl ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm TlC F21h emb clo dec γᵀ j w₂ w₃ w₂₃)
          → QG w₂ w₃ w₂₃ (WordsN.evN ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ j B γ₂₃ c₂₃ w₂ w₃ w₂₃) cp
    atCpl c₂₃ cᵀ w₂ w₃ w₂₃ (w₁ , w₁₂ , w₁₃ , wᵀ) = evT j B γᵀ cᵀ w₁ w₂ w₃ w₁₂ w₂₃ w₁₃ wᵀ

    -- Two cell triangles over the same sides 1→2 and 1→3 agree at every
    -- image-rooted word.
    agreeL : (n n' : NatI.⟦_⟧Tᴺ ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ (ΠW j B) γ₂₃ c₂ c₃)
           → NatTri.⟦_⟧Tᵀ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm (ΠW j B) γᵀ c₁ c₂ c₃ c₁₂ n c₁₃
           → NatTri.⟦_⟧Tᵀ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm (ΠW j B) γᵀ c₁ c₂ c₃ c₁₂ n' c₁₃
           → (w₂ : Words.Wd H₂ m₂ j γ₂) (w₃ : Words.Wd H₃ m₃ j γ₃) (w₂₃ : WordsN.WdN ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ j γ₂₃ w₂ w₃)
           → Σ Ob₁ (λ x₁ → ι₁ x₁ ≡ Words.root H₂ m₂ j γ₂ w₂)
           → WordsN.evN ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ j B γ₂₃ n w₂ w₃ w₂₃ ≡ WordsN.evN ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ j B γ₂₃ n' w₂ w₃ w₂₃
    agreeL n n' t t' w₂ w₃ w₂₃ q =
      ap fst (isContr→isProp (ptG w₂ w₃ w₂₃ q) (_ , atCpl n t w₂ w₃ w₂₃) (_ , atCpl n' t' w₂ w₃ w₂₃))
