{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- Two transfers into the triangle (L, T, T′) agree at the relation that the
-- agreement at a cell builds, whatever the transfers are.
--
-- This is the abstract argument of Step01 for the actual triangles of
-- Agreement.Agreement.  Generic, over Squares.Division and the agreement.
--
--   LamT.evT-lamT   Div's lamT read back by Leg's evT: at every word
--                   triangle, G's value as a path over LamN's evN-lamN (by
--                   induction on j; trΠ moves a transport into the binders
--                   of ΠW one level down; the base case is refl);
--   AgreeA.AtCellA  at the cells, over Agree's data and the object facts Lc,
--                   LU (L's image inside c's and U's):
--     GUyes         Agree's GU at a word rooted in c's image;
--     readθ, read*  T_U(nθ)'s and T_U(n*)'s leaves at a completion: GU
--                   and Div's triPick, moved back along evN-lamN;
--     hypL          Step01's hypothesis HypL for Agree's triUθ: at a word
--                   rooted in L its values are triU*'s moved back along the
--                   agreement's path (readθ, GUyes with the agreement's
--                   root-witness independence, the groupoid cancellation
--                   tr-cancel, read*);
--     cohA          P2 nθ triUθ ≡ P1 nθ triCθ, for any P1 and P2
--                   (Shared.coh).
------------------------------------------------------------------------

module Cayley.Comparison.Cube.SharedFace.Step03 where

open import Cayley.Foundations.Prelude
open import Cayley.Instances.SimplexStructure using (Dec ; yes ; no)
open import Cayley.Correctness.Syntax.Base using (module Syntax ; module Interp)
open Syntax
open import Cayley.Correctness.Translation.Words using (ℕᵉ ; zero ; suc ; _▷W_ ; fstW ; ΠW)
open import Cayley.Comparison.Naturality.Relation using (module NatI)
open import Cayley.Comparison.Naturality.Triangles.Generic using (Tri)
open import Cayley.Comparison.Naturality.Triangles.Main using (module NatTri)
open import Cayley.Comparison.Naturality.Squares.IdentityTowers using (C13 ; D23)
open import Cayley.Comparison.Naturality.Squares.Division using (module Words ; module WordsN ; module Div)
open import Cayley.Comparison.Cube.Agreement.WordTriangles using (appEq ; module LamN ; module Leg)
open import Cayley.Comparison.Cube.Agreement.Agreement using (module Agree)
open import Cayley.Comparison.Cube.SharedFace.Step01 using (module Shared)
open import Cayley.Comparison.Cube.SharedFace.Step02 using (module LegΣ)

------------------------------------------------------------------------
-- Generic path lemmas.

-- A path over e, read backwards.
tr-out : {A : Set} (Q : A → Set) {x y : A} (e : x ≡ y) {u : Q x} {v : Q y} → tr Q e u ≡ v → u ≡ tr Q (sym e) v
tr-out Q refl h = h

-- Transport into a Π-family, at one argument.
tr-Π : {A C : Set} (P : A → C → Set) {x y : A} (e : x ≡ y) (f : (c : C) → P x c) (c : C)
     → tr (λ r → (c' : C) → P r c') e f c ≡ tr (λ r → P r c) e (f c)
tr-Π P refl f c = refl

-- The groupoid cancellation behind the agreement's eqL spelling.
tr-cancel : {A : Set} (Q : A → Set) {x y z u : A} (e : x ≡ y) (a : x ≡ z) (e' : z ≡ u) (t : Q u)
          → tr Q (sym e) (tr Q (sym (sym e ∙ a ∙ e')) t) ≡ tr Q (sym a) (tr Q (sym e') t)
tr-cancel Q refl refl refl t = refl

------------------------------------------------------------------------
-- Div's lamT read back.

module LamT {Ob₁ Ob₂ Ob₃ : Set} (ι₁ : Ob₁ → Ob₂) (ι₂ : Ob₂ → Ob₃)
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

  -- The type of a cell triangle's reading at a word triangle, over a
  -- 2→3 leaf r.
  QT : (j : ℕᵉ) {Γ : Con} (B : Ty (Γ ▷W j))
      {γ₁ : Interp.⟦_⟧C H₁ m₁ Γ} {γ₂ : Interp.⟦_⟧C H₂ m₂ Γ} {γ₃ : Interp.⟦_⟧C H₃ m₃ Γ}
      {γ₁₂ : NatI.⟦_⟧Cᴺ ι₁ H₁ H₂ m₁ m₂ S₁ Sm₁ Γ γ₁ γ₂} {γ₂₃ : NatI.⟦_⟧Cᴺ ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ Γ γ₂ γ₃}
      {γ₁₃ : NatI.⟦_⟧Cᴺ (λ a → ι₂ (ι₁ a)) H₁ H₃ m₁ m₃ S₁₃ Sm₁₃ Γ γ₁ γ₃}
      (γᵀ : NatTri.⟦_⟧Cᵀ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃)
      (c₁ : Interp.⟦_⟧T H₁ m₁ (ΠW j B) γ₁) (c₂ : Interp.⟦_⟧T H₂ m₂ (ΠW j B) γ₂) (c₃ : Interp.⟦_⟧T H₃ m₃ (ΠW j B) γ₃)
      (c₁₂ : NatI.⟦_⟧Tᴺ ι₁ H₁ H₂ m₁ m₂ S₁ Sm₁ (ΠW j B) γ₁₂ c₁ c₂) (c₁₃ : NatI.⟦_⟧Tᴺ (λ a → ι₂ (ι₁ a)) H₁ H₃ m₁ m₃ S₁₃ Sm₁₃ (ΠW j B) γ₁₃ c₁ c₃)
      (w₁ : Words.Wd H₁ m₁ j γ₁) (w₂ : Words.Wd H₂ m₂ j γ₂) (w₃ : Words.Wd H₃ m₃ j γ₃)
      (w₁₂ : WordsN.WdN ι₁ H₁ H₂ m₁ m₂ S₁ Sm₁ j γ₁₂ w₁ w₂) (w₂₃ : WordsN.WdN ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ j γ₂₃ w₂ w₃)
      (w₁₃ : WordsN.WdN (λ a → ι₂ (ι₁ a)) H₁ H₃ m₁ m₃ S₁₃ Sm₁₃ j γ₁₃ w₁ w₃) (wᵀ : Div.WdT ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm TlC F21h emb clo dec j γᵀ w₁ w₂ w₃ w₁₂ w₂₃ w₁₃)
     → NatI.⟦_⟧Tᴺ ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ B (WordsN.extN ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ j γ₂₃ w₂₃) (Words.ev H₂ m₂ j B γ₂ c₂ w₂) (Words.ev H₃ m₃ j B γ₃ c₃ w₃) → Set
  QT j {Γ} B {γ₁} {γ₂} {γ₃} {γ₁₂} {γ₂₃} {γ₁₃} γᵀ c₁ c₂ c₃ c₁₂ c₁₃ w₁ w₂ w₃ w₁₂ w₂₃ w₁₃ wᵀ r =
    NatTri.⟦_⟧Tᵀ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm B (Div.extT ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm TlC F21h emb clo dec j γᵀ wᵀ)
      (Words.ev H₁ m₁ j B γ₁ c₁ w₁) (Words.ev H₂ m₂ j B γ₂ c₂ w₂) (Words.ev H₃ m₃ j B γ₃ c₃ w₃)
      (WordsN.evN ι₁ H₁ H₂ m₁ m₂ S₁ Sm₁ j B γ₁₂ c₁₂ w₁ w₂ w₁₂) r (WordsN.evN (λ a → ι₂ (ι₁ a)) H₁ H₃ m₁ m₃ S₁₃ Sm₁₃ j B γ₁₃ c₁₃ w₁ w₃ w₁₃)

  -- A transport over the leaves one level down, moved into the binders.
  trΠ : (j : ℕᵉ) {Γ : Con} (B : Ty (Γ ▷W suc j))
      {γ₁ : Interp.⟦_⟧C H₁ m₁ Γ} {γ₂ : Interp.⟦_⟧C H₂ m₂ Γ} {γ₃ : Interp.⟦_⟧C H₃ m₃ Γ}
      {γ₁₂ : NatI.⟦_⟧Cᴺ ι₁ H₁ H₂ m₁ m₂ S₁ Sm₁ Γ γ₁ γ₂} {γ₂₃ : NatI.⟦_⟧Cᴺ ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ Γ γ₂ γ₃}
      {γ₁₃ : NatI.⟦_⟧Cᴺ (λ a → ι₂ (ι₁ a)) H₁ H₃ m₁ m₃ S₁₃ Sm₁₃ Γ γ₁ γ₃}
      (γᵀ : NatTri.⟦_⟧Cᵀ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃)
      (c₁ : Interp.⟦_⟧T H₁ m₁ (ΠW (suc j) B) γ₁) (c₂ : Interp.⟦_⟧T H₂ m₂ (ΠW (suc j) B) γ₂) (c₃ : Interp.⟦_⟧T H₃ m₃ (ΠW (suc j) B) γ₃)
      (c₁₂ : NatI.⟦_⟧Tᴺ ι₁ H₁ H₂ m₁ m₂ S₁ Sm₁ (ΠW (suc j) B) γ₁₂ c₁ c₂) (c₁₃ : NatI.⟦_⟧Tᴺ (λ a → ι₂ (ι₁ a)) H₁ H₃ m₁ m₃ S₁₃ Sm₁₃ (ΠW (suc j) B) γ₁₃ c₁ c₃)
      (w₁ : Words.Wd H₁ m₁ (suc j) γ₁) (w₂ : Words.Wd H₂ m₂ (suc j) γ₂) (w₃ : Words.Wd H₃ m₃ (suc j) γ₃)
      (w₁₂ : WordsN.WdN ι₁ H₁ H₂ m₁ m₂ S₁ Sm₁ (suc j) γ₁₂ w₁ w₂) (w₂₃ : WordsN.WdN ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ (suc j) γ₂₃ w₂ w₃)
      (w₁₃ : WordsN.WdN (λ a → ι₂ (ι₁ a)) H₁ H₃ m₁ m₃ S₁₃ Sm₁₃ (suc j) γ₁₃ w₁ w₃) (wᵀ : Div.WdT ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm TlC F21h emb clo dec (suc j) γᵀ w₁ w₂ w₃ w₁₂ w₂₃ w₁₃)
      {r r' : NatI.⟦_⟧Tᴺ ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ (Πo (Π (hom oz (oso (fstW j))) B)) (WordsN.extN ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ j γ₂₃ (fst w₂₃)) (Words.ev H₂ m₂ j (Πo (Π (hom oz (oso (fstW j))) B)) γ₂ c₂ (fst w₂)) (Words.ev H₃ m₃ j (Πo (Π (hom oz (oso (fstW j))) B)) γ₃ c₃ (fst w₃))} (e : r ≡ r')
      (t : QT j (Πo (Π (hom oz (oso (fstW j))) B)) γᵀ c₁ c₂ c₃ c₁₂ c₁₃ (fst w₁) (fst w₂) (fst w₃) (fst w₁₂) (fst w₂₃) (fst w₁₃) (fst wᵀ) r)
    → tr (QT j (Πo (Π (hom oz (oso (fstW j))) B)) γᵀ c₁ c₂ c₃ c₁₂ c₁₃ (fst w₁) (fst w₂) (fst w₃) (fst w₁₂) (fst w₂₃) (fst w₁₃) (fst wᵀ)) e t
         (fst (snd w₁)) (fst (snd w₂)) (fst (snd w₃)) (fst (snd w₁₂)) (fst (snd w₂₃)) (fst (snd w₁₃)) (fst (snd wᵀ))
         (snd (snd w₁)) (snd (snd w₂)) (snd (snd w₃)) (snd (snd w₁₂)) (snd (snd w₂₃)) (snd (snd w₁₃)) (snd (snd wᵀ))
    ≡ tr (QT (suc j) B γᵀ c₁ c₂ c₃ c₁₂ c₁₃ w₁ w₂ w₃ w₁₂ w₂₃ w₁₃ wᵀ)
         (appEq (appEq (appEq (appEq (appEq (appEq e (fst (snd w₂))) (fst (snd w₃))) (fst (snd w₂₃)))
                (snd (snd w₂))) (snd (snd w₃))) (snd (snd w₂₃)))
         (t (fst (snd w₁)) (fst (snd w₂)) (fst (snd w₃)) (fst (snd w₁₂)) (fst (snd w₂₃)) (fst (snd w₁₃)) (fst (snd wᵀ))
            (snd (snd w₁)) (snd (snd w₂)) (snd (snd w₃)) (snd (snd w₁₂)) (snd (snd w₂₃)) (snd (snd w₁₃)) (snd (snd wᵀ)))
  trΠ j {Γ} B {γ₁} {γ₂} {γ₃} {γ₁₂} {γ₂₃} {γ₁₃} γᵀ c₁ c₂ c₃ c₁₂ c₁₃ w₁ w₂ w₃ w₁₂ w₂₃ w₁₃ wᵀ refl t = refl

  -- lamT read back by evT: G, over evN-lamN.
  evT-lamT : (j : ℕᵉ) {Γ : Con} (B : Ty (Γ ▷W j))
      {γ₁ : Interp.⟦_⟧C H₁ m₁ Γ} {γ₂ : Interp.⟦_⟧C H₂ m₂ Γ} {γ₃ : Interp.⟦_⟧C H₃ m₃ Γ}
      {γ₁₂ : NatI.⟦_⟧Cᴺ ι₁ H₁ H₂ m₁ m₂ S₁ Sm₁ Γ γ₁ γ₂} {γ₂₃ : NatI.⟦_⟧Cᴺ ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ Γ γ₂ γ₃}
      {γ₁₃ : NatI.⟦_⟧Cᴺ (λ a → ι₂ (ι₁ a)) H₁ H₃ m₁ m₃ S₁₃ Sm₁₃ Γ γ₁ γ₃}
      (γᵀ : NatTri.⟦_⟧Cᵀ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃)
      (c₁ : Interp.⟦_⟧T H₁ m₁ (ΠW j B) γ₁) (c₂ : Interp.⟦_⟧T H₂ m₂ (ΠW j B) γ₂) (c₃ : Interp.⟦_⟧T H₃ m₃ (ΠW j B) γ₃)
      (c₁₂ : NatI.⟦_⟧Tᴺ ι₁ H₁ H₂ m₁ m₂ S₁ Sm₁ (ΠW j B) γ₁₂ c₁ c₂) (c₁₃ : NatI.⟦_⟧Tᴺ (λ a → ι₂ (ι₁ a)) H₁ H₃ m₁ m₃ S₁₃ Sm₁₃ (ΠW j B) γ₁₃ c₁ c₃)
      (F : (w₂ : Words.Wd H₂ m₂ j γ₂) (w₃ : Words.Wd H₃ m₃ j γ₃) (w₂₃ : WordsN.WdN ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ j γ₂₃ w₂ w₃) → NatI.⟦_⟧Tᴺ ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ B (WordsN.extN ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ j γ₂₃ w₂₃) (Words.ev H₂ m₂ j B γ₂ c₂ w₂) (Words.ev H₃ m₃ j B γ₃ c₃ w₃))
      (G : (w₁ : Words.Wd H₁ m₁ j γ₁) (w₂ : Words.Wd H₂ m₂ j γ₂) (w₃ : Words.Wd H₃ m₃ j γ₃)
           (w₁₂ : WordsN.WdN ι₁ H₁ H₂ m₁ m₂ S₁ Sm₁ j γ₁₂ w₁ w₂) (w₂₃ : WordsN.WdN ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ j γ₂₃ w₂ w₃) (w₁₃ : WordsN.WdN (λ a → ι₂ (ι₁ a)) H₁ H₃ m₁ m₃ S₁₃ Sm₁₃ j γ₁₃ w₁ w₃)
           (wᵀ : Div.WdT ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm TlC F21h emb clo dec j γᵀ w₁ w₂ w₃ w₁₂ w₂₃ w₁₃)
         → QT j B γᵀ c₁ c₂ c₃ c₁₂ c₁₃ w₁ w₂ w₃ w₁₂ w₂₃ w₁₃ wᵀ (F w₂ w₃ w₂₃))
      (w₁ : Words.Wd H₁ m₁ j γ₁) (w₂ : Words.Wd H₂ m₂ j γ₂) (w₃ : Words.Wd H₃ m₃ j γ₃)
      (w₁₂ : WordsN.WdN ι₁ H₁ H₂ m₁ m₂ S₁ Sm₁ j γ₁₂ w₁ w₂) (w₂₃ : WordsN.WdN ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ j γ₂₃ w₂ w₃)
      (w₁₃ : WordsN.WdN (λ a → ι₂ (ι₁ a)) H₁ H₃ m₁ m₃ S₁₃ Sm₁₃ j γ₁₃ w₁ w₃) (wᵀ : Div.WdT ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm TlC F21h emb clo dec j γᵀ w₁ w₂ w₃ w₁₂ w₂₃ w₁₃)
    → tr (QT j B γᵀ c₁ c₂ c₃ c₁₂ c₁₃ w₁ w₂ w₃ w₁₂ w₂₃ w₁₃ wᵀ) (LamN.evN-lamN ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ j B γ₂₃ c₂ c₃ F w₂ w₃ w₂₃)
         (Leg.evT ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm TlC F21h emb clo dec j B γᵀ (Div.lamT ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm TlC F21h emb clo dec j B γᵀ c₁ c₂ c₃ c₁₂ c₁₃ F G) w₁ w₂ w₃ w₁₂ w₂₃ w₁₃ wᵀ)
    ≡ G w₁ w₂ w₃ w₁₂ w₂₃ w₁₃ wᵀ
  evT-lamT zero {Γ} B {γ₁} {γ₂} {γ₃} {γ₁₂} {γ₂₃} {γ₁₃} γᵀ c₁ c₂ c₃ c₁₂ c₁₃ F G
      (a₁ , b₁ , d₁ , g₁ , f₁) (a₂ , b₂ , d₂ , g₂ , f₂) (a₃ , b₃ , d₃ , g₃ , f₃)
      (pa₁₂ , pb₁₂ , pc₁₂ , g₁₂ , f₁₂) (pa₂₃ , pb₂₃ , pc₂₃ , g₂₃ , f₂₃) (pa₁₃ , pb₁₃ , pc₁₃ , g₁₃ , f₁₃)
      (paᵀ , pbᵀ , pcᵀ , gᵀ , fᵀ) = refl
  evT-lamT (suc j) {Γ} B {γ₁} {γ₂} {γ₃} {γ₁₂} {γ₂₃} {γ₁₃} γᵀ c₁ c₂ c₃ c₁₂ c₁₃ F G
      (w₁ , x₁ , h₁) (w₂ , x₂ , h₂) (w₃ , x₃ , h₃) (w₁₂ , p₁₂ , h₁₂) (w₂₃ , p₂₃ , h₂₃) (w₁₃ , p₁₃ , h₁₃) (wᵀ , pᵀ , hᵀ) =
      sym (trΠ j B γᵀ c₁ c₂ c₃ c₁₂ c₁₃
             (w₁ , x₁ , h₁) (w₂ , x₂ , h₂) (w₃ , x₃ , h₃) (w₁₂ , p₁₂ , h₁₂) (w₂₃ , p₂₃ , h₂₃) (w₁₃ , p₁₃ , h₁₃) (wᵀ , pᵀ , hᵀ)
             (LamN.evN-lamN ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ j (Πo (Π (hom oz (oso (fstW j))) B)) γ₂₃ c₂ c₃ F' w₂ w₃ w₂₃)
             (Leg.evT ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm TlC F21h emb clo dec j (Πo (Π (hom oz (oso (fstW j))) B)) γᵀ (Div.lamT ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm TlC F21h emb clo dec j (Πo (Π (hom oz (oso (fstW j))) B)) γᵀ c₁ c₂ c₃ c₁₂ c₁₃ F' G') w₁ w₂ w₃ w₁₂ w₂₃ w₁₃ wᵀ))
    ∙ appEq (appEq (appEq (appEq (appEq (appEq (appEq (appEq (appEq (appEq (appEq (appEq (appEq (appEq
        (evT-lamT j (Πo (Π (hom oz (oso (fstW j))) B)) γᵀ c₁ c₂ c₃ c₁₂ c₁₃ F' G' w₁ w₂ w₃ w₁₂ w₂₃ w₁₃ wᵀ)
        x₁) x₂) x₃) p₁₂) p₂₃) p₁₃) pᵀ) h₁) h₂) h₃) h₁₂) h₂₃) h₁₃) hᵀ
    where
      F' = λ w₂ w₃ w₂₃ x₂ x₃ p h₂ h₃ hᴺ → F (w₂ , x₂ , h₂) (w₃ , x₃ , h₃) (w₂₃ , p , hᴺ)
      G' = λ w₁ w₂ w₃ w₁₂ w₂₃ w₁₃ wᵀ x₁ x₂ x₃ p₁₂ p₂₃ p₁₃ pᵀ h₁ h₂ h₃ h₁₂ h₂₃ h₁₃ hᵀ →
             G (w₁ , x₁ , h₁) (w₂ , x₂ , h₂) (w₃ , x₃ , h₃) (w₁₂ , p₁₂ , h₁₂) (w₂₃ , p₂₃ , h₂₃) (w₁₃ , p₁₃ , h₁₃) (wᵀ , pᵀ , hᵀ)

------------------------------------------------------------------------
-- At the cells: the stated T_U(nθ) satisfies Shared's HypL.

module AgreeA
  -- the shared edge (T, T′) along θ
  {Ob₂ Ob₃ : Set} (ι₂ : Ob₂ → Ob₃) (H₂ : Ob₂ → Ob₂ → Set) (H₃ : Ob₃ → Ob₃ → Set)
  (m₂ : (a b c : Ob₂) → H₂ b c → H₂ a b → H₂ a c) (m₃ : (a b c : Ob₃) → H₃ b c → H₃ a b → H₃ a c)
  (S₂ : (a b : Ob₂) → H₂ a b → H₃ (ι₂ a) (ι₂ b) → Set)
  (Sm₂ : (a b c : Ob₂) {g' : H₂ b c} {g : H₃ (ι₂ b) (ι₂ c)} {f' : H₂ a b} {f : H₃ (ι₂ a) (ι₂ b)}
       → S₂ b c g' g → S₂ a b f' f → S₂ a c (m₂ a b c g' f') (m₃ (ι₂ a) (ι₂ b) (ι₂ c) g f))
  -- leg c
  {Obc : Set} (ιc : Obc → Ob₂) (Hc : Obc → Obc → Set) (mc : (a b c : Obc) → Hc b c → Hc a b → Hc a c)
  (Sc : (a b : Obc) → Hc a b → H₂ (ιc a) (ιc b) → Set)
  (Smc : (a b c : Obc) {g' : Hc b c} {g : H₂ (ιc b) (ιc c)} {f' : Hc a b} {f : H₂ (ιc a) (ιc b)}
       → Sc b c g' g → Sc a b f' f → Sc a c (mc a b c g' f') (m₂ (ιc a) (ιc b) (ιc c) g f))
  (Sc3 : (a b : Obc) → Hc a b → H₃ (ι₂ (ιc a)) (ι₂ (ιc b)) → Set)
  (Smc3 : (a b c : Obc) {g' : Hc b c} {g : H₃ (ι₂ (ιc b)) (ι₂ (ιc c))} {f' : Hc a b} {f : H₃ (ι₂ (ιc a)) (ι₂ (ιc b))}
        → Sc3 b c g' g → Sc3 a b f' f → Sc3 a c (mc a b c g' f') (m₃ (ι₂ (ιc a)) (ι₂ (ιc b)) (ι₂ (ιc c)) g f))
  (Tlc : (a b : Obc) → Tri (Sc a b) (S₂ (ιc a) (ιc b)) (Sc3 a b))
  (Tlmc : (a b c : Obc) {g₁ : Hc b c} {g₂ : H₂ (ιc b) (ιc c)} {g₃ : H₃ (ι₂ (ιc b)) (ι₂ (ιc c))}
         {f₁ : Hc a b} {f₂ : H₂ (ιc a) (ιc b)} {f₃ : H₃ (ι₂ (ιc a)) (ι₂ (ιc b))}
         {g₁₂ : Sc b c g₁ g₂} {g₂₃ : S₂ (ιc b) (ιc c) g₂ g₃} {g₁₃ : Sc3 b c g₁ g₃}
         {f₁₂ : Sc a b f₁ f₂} {f₂₃ : S₂ (ιc a) (ιc b) f₂ f₃} {f₁₃ : Sc3 a b f₁ f₃}
       → Tlc b c g₁ g₂ g₃ g₁₂ g₂₃ g₁₃ → Tlc a b f₁ f₂ f₃ f₁₂ f₂₃ f₁₃
       → Tlc a c (mc a b c g₁ f₁) (m₂ (ιc a) (ιc b) (ιc c) g₂ f₂) (m₃ (ι₂ (ιc a)) (ι₂ (ιc b)) (ι₂ (ιc c)) g₃ f₃)
               (Smc a b c g₁₂ f₁₂) (Sm₂ (ιc a) (ιc b) (ιc c) g₂₃ f₂₃) (Smc3 a b c g₁₃ f₁₃))
  -- leg U
  {ObU : Set} (ιU : ObU → Ob₂) (HU : ObU → ObU → Set) (mU : (a b c : ObU) → HU b c → HU a b → HU a c)
  (SU : (a b : ObU) → HU a b → H₂ (ιU a) (ιU b) → Set)
  (SmU : (a b c : ObU) {g' : HU b c} {g : H₂ (ιU b) (ιU c)} {f' : HU a b} {f : H₂ (ιU a) (ιU b)}
       → SU b c g' g → SU a b f' f → SU a c (mU a b c g' f') (m₂ (ιU a) (ιU b) (ιU c) g f))
  (SU3 : (a b : ObU) → HU a b → H₃ (ι₂ (ιU a)) (ι₂ (ιU b)) → Set)
  (SmU3 : (a b c : ObU) {g' : HU b c} {g : H₃ (ι₂ (ιU b)) (ι₂ (ιU c))} {f' : HU a b} {f : H₃ (ι₂ (ιU a)) (ι₂ (ιU b))}
        → SU3 b c g' g → SU3 a b f' f → SU3 a c (mU a b c g' f') (m₃ (ι₂ (ιU a)) (ι₂ (ιU b)) (ι₂ (ιU c)) g f))
  (TlU : (a b : ObU) → Tri (SU a b) (S₂ (ιU a) (ιU b)) (SU3 a b))
  (TlmU : (a b c : ObU) {g₁ : HU b c} {g₂ : H₂ (ιU b) (ιU c)} {g₃ : H₃ (ι₂ (ιU b)) (ι₂ (ιU c))}
         {f₁ : HU a b} {f₂ : H₂ (ιU a) (ιU b)} {f₃ : H₃ (ι₂ (ιU a)) (ι₂ (ιU b))}
         {g₁₂ : SU b c g₁ g₂} {g₂₃ : S₂ (ιU b) (ιU c) g₂ g₃} {g₁₃ : SU3 b c g₁ g₃}
         {f₁₂ : SU a b f₁ f₂} {f₂₃ : S₂ (ιU a) (ιU b) f₂ f₃} {f₁₃ : SU3 a b f₁ f₃}
       → TlU b c g₁ g₂ g₃ g₁₂ g₂₃ g₁₃ → TlU a b f₁ f₂ f₃ f₁₂ f₂₃ f₁₃
       → TlU a c (mU a b c g₁ f₁) (m₂ (ιU a) (ιU b) (ιU c) g₂ f₂) (m₃ (ι₂ (ιU a)) (ι₂ (ιU b)) (ι₂ (ιU c)) g₃ f₃)
               (SmU a b c g₁₂ f₁₂) (Sm₂ (ιU a) (ιU b) (ιU c) g₂₃ f₂₃) (SmU3 a b c g₁₃ f₁₃))
  (TlCU : (a b : ObU) → C13 (TlU a b))
  (F21U : (a b : ObU) (u₂ : H₂ (ιU a) (ιU b)) → isContr (Σ (HU a b) (λ u₁ → SU a b u₁ u₂)))
  (embU : (x₂ : Ob₂) → isProp (Σ ObU (λ x₁ → ιU x₁ ≡ x₂)))
  (cloU : (x₂ y₂ : Ob₂) → H₂ x₂ y₂ → Σ ObU (λ x₁ → ιU x₁ ≡ x₂) → Σ ObU (λ y₁ → ιU y₁ ≡ y₂))
  (decU : (x₂ : Ob₂) → Dec (Σ ObU (λ x₁ → ιU x₁ ≡ x₂)))
  -- leg L
  {ObL : Set} (ιL : ObL → Ob₂) (HL : ObL → ObL → Set) (mL : (a b c : ObL) → HL b c → HL a b → HL a c)
  (SL : (a b : ObL) → HL a b → H₂ (ιL a) (ιL b) → Set)
  (SmL : (a b c : ObL) {g' : HL b c} {g : H₂ (ιL b) (ιL c)} {f' : HL a b} {f : H₂ (ιL a) (ιL b)}
       → SL b c g' g → SL a b f' f → SL a c (mL a b c g' f') (m₂ (ιL a) (ιL b) (ιL c) g f))
  (SL3 : (a b : ObL) → HL a b → H₃ (ι₂ (ιL a)) (ι₂ (ιL b)) → Set)
  (SmL3 : (a b c : ObL) {g' : HL b c} {g : H₃ (ι₂ (ιL b)) (ι₂ (ιL c))} {f' : HL a b} {f : H₃ (ι₂ (ιL a)) (ι₂ (ιL b))}
        → SL3 b c g' g → SL3 a b f' f → SL3 a c (mL a b c g' f') (m₃ (ι₂ (ιL a)) (ι₂ (ιL b)) (ι₂ (ιL c)) g f))
  (TlL : (a b : ObL) → Tri (SL a b) (S₂ (ιL a) (ιL b)) (SL3 a b))
  (TlmL : (a b c : ObL) {g₁ : HL b c} {g₂ : H₂ (ιL b) (ιL c)} {g₃ : H₃ (ι₂ (ιL b)) (ι₂ (ιL c))}
         {f₁ : HL a b} {f₂ : H₂ (ιL a) (ιL b)} {f₃ : H₃ (ι₂ (ιL a)) (ι₂ (ιL b))}
         {g₁₂ : SL b c g₁ g₂} {g₂₃ : S₂ (ιL b) (ιL c) g₂ g₃} {g₁₃ : SL3 b c g₁ g₃}
         {f₁₂ : SL a b f₁ f₂} {f₂₃ : S₂ (ιL a) (ιL b) f₂ f₃} {f₁₃ : SL3 a b f₁ f₃}
       → TlL b c g₁ g₂ g₃ g₁₂ g₂₃ g₁₃ → TlL a b f₁ f₂ f₃ f₁₂ f₂₃ f₁₃
       → TlL a c (mL a b c g₁ f₁) (m₂ (ιL a) (ιL b) (ιL c) g₂ f₂) (m₃ (ι₂ (ιL a)) (ι₂ (ιL b)) (ι₂ (ιL c)) g₃ f₃)
               (SmL a b c g₁₂ f₁₂) (Sm₂ (ιL a) (ιL b) (ιL c) g₂₃ f₂₃) (SmL3 a b c g₁₃ f₁₃))
  (TlCL : (a b : ObL) → C13 (TlL a b))
  (F21L : (a b : ObL) (u₂ : H₂ (ιL a) (ιL b)) → isContr (Σ (HL a b) (λ u₁ → SL a b u₁ u₂)))
  (embL : (x₂ : Ob₂) → isProp (Σ ObL (λ x₁ → ιL x₁ ≡ x₂)))
  (cloL : (x₂ y₂ : Ob₂) → H₂ x₂ y₂ → Σ ObL (λ x₁ → ιL x₁ ≡ x₂) → Σ ObL (λ y₁ → ιL y₁ ≡ y₂))
  (decL : (x₂ : Ob₂) → Dec (Σ ObL (λ x₁ → ιL x₁ ≡ x₂)))
  -- objects: c's image decidable, its complement in U's, the meet in L's
  (decc : (x : Ob₂) → Dec (Σ Obc (λ y → ιc y ≡ x)))
  (cov : (x : Ob₂) → (Σ Obc (λ y → ιc y ≡ x) → ⊥) → Σ ObU (λ y → ιU y ≡ x))
  (meet : (x : Ob₂) → Σ Obc (λ y → ιc y ≡ x) → Σ ObU (λ y → ιU y ≡ x) → Σ ObL (λ y → ιL y ≡ x))
  -- objects: L's inside c's and U's images
  (Lc : (x : Ob₂) → Σ ObL (λ y → ιL y ≡ x) → Σ Obc (λ y → ιc y ≡ x))
  (LU : (x : Ob₂) → Σ ObL (λ y → ιL y ≡ x) → Σ ObU (λ y → ιU y ≡ x)) where

  module AtCellA (j : ℕᵉ) {Γ : Con} (B : Ty (Γ ▷W j)) {γ₂ : Interp.⟦_⟧C H₂ m₂ Γ} {γ₃ : Interp.⟦_⟧C H₃ m₃ Γ}
                (γ₂₃ : NatI.⟦_⟧Cᴺ ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ Γ γ₂ γ₃)
                (cT : Interp.⟦_⟧T H₂ m₂ (ΠW j B) γ₂) (cT' : Interp.⟦_⟧T H₃ m₃ (ΠW j B) γ₃) where

    -- Agree.AtCell's names, as aliases (the Cells telescope uses them).
    W₂ W₃ : Set
    W₂ = Agree.AtCell.W₂ ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ ιc Hc mc Sc Smc Sc3 Smc3 Tlc Tlmc ιU HU mU SU SmU SU3 SmU3 TlU TlmU TlCU F21U embU cloU decU ιL HL mL SL SmL SL3 SmL3 TlL TlmL TlCL F21L embL cloL decL decc cov meet j B γ₂₃ cT cT'
    W₃ = Agree.AtCell.W₃ ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ ιc Hc mc Sc Smc Sc3 Smc3 Tlc Tlmc ιU HU mU SU SmU SU3 SmU3 TlU TlmU TlCU F21U embU cloU decU ιL HL mL SL SmL SL3 SmL3 TlL TlmL TlCL F21L embL cloL decL decc cov meet j B γ₂₃ cT cT'

    W₂₃ : W₂ → W₃ → Set
    W₂₃ = Agree.AtCell.W₂₃ ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ ιc Hc mc Sc Smc Sc3 Smc3 Tlc Tlmc ιU HU mU SU SmU SU3 SmU3 TlU TlmU TlCU F21U embU cloU decU ιL HL mL SL SmL SL3 SmL3 TlL TlmL TlCL F21L embL cloL decL decc cov meet j B γ₂₃ cT cT'

    root : W₂ → Ob₂
    root = Agree.AtCell.root ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ ιc Hc mc Sc Smc Sc3 Smc3 Tlc Tlmc ιU HU mU SU SmU SU3 SmU3 TlU TlmU TlCU F21U embU cloU decU ιL HL mL SL SmL SL3 SmL3 TlL TlmL TlCL F21L embL cloL decL decc cov meet j B γ₂₃ cT cT'

    N23 : (w₂ : W₂) (w₃ : W₃) → W₂₃ w₂ w₃ → Set
    N23 = Agree.AtCell.N23 ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ ιc Hc mc Sc Smc Sc3 Smc3 Tlc Tlmc ιU HU mU SU SmU SU3 SmU3 TlU TlmU TlCU F21U embU cloU decU ιL HL mL SL SmL SL3 SmL3 TlL TlmL TlCL F21L embL cloL decL decc cov meet j B γ₂₃ cT cT'

    CR : Set
    CR = Agree.AtCell.CR ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ ιc Hc mc Sc Smc Sc3 Smc3 Tlc Tlmc ιU HU mU SU SmU SU3 SmU3 TlU TlmU TlCU F21U embU cloU decU ιL HL mL SL SmL SL3 SmL3 TlL TlmL TlCL F21L embL cloL decL decc cov meet j B γ₂₃ cT cT'

    lamθ : ((w₂ : W₂) (w₃ : W₃) (w₂₃ : W₂₃ w₂ w₃) → N23 w₂ w₃ w₂₃) → CR
    lamθ = Agree.AtCell.lamθ ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ ιc Hc mc Sc Smc Sc3 Smc3 Tlc Tlmc ιU HU mU SU SmU SU3 SmU3 TlU TlmU TlCU F21U embU cloU decU ιL HL mL SL SmL SL3 SmL3 TlL TlmL TlCL F21L embL cloL decL decc cov meet j B γ₂₃ cT cT'

    TopC : Set
    TopC = Agree.AtCell.TopC ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ ιc Hc mc Sc Smc Sc3 Smc3 Tlc Tlmc ιU HU mU SU SmU SU3 SmU3 TlU TlmU TlCU F21U embU cloU decU ιL HL mL SL SmL SL3 SmL3 TlL TlmL TlCL F21L embL cloL decL decc cov meet j B γ₂₃ cT cT'

    module CellsA
      {γc : Interp.⟦_⟧C Hc mc Γ} {γc2 : NatI.⟦_⟧Cᴺ ιc Hc H₂ mc m₂ Sc Smc Γ γc γ₂}
      {γc3 : NatI.⟦_⟧Cᴺ (λ a → ι₂ (ιc a)) Hc H₃ mc m₃ Sc3 Smc3 Γ γc γ₃}
      (γᵀc : NatTri.⟦_⟧Cᵀ ιc ι₂ Hc H₂ H₃ mc m₂ m₃ Sc Smc S₂ Sm₂ Sc3 Smc3 Tlc Tlmc Γ γc γ₂ γ₃ γc2 γ₂₃ γc3)
      (cc : Interp.⟦_⟧T Hc mc (ΠW j B) γc)
      (cc2 : NatI.⟦_⟧Tᴺ ιc Hc H₂ mc m₂ Sc Smc (ΠW j B) γc2 cc cT)
      (cc3 : NatI.⟦_⟧Tᴺ (λ a → ι₂ (ιc a)) Hc H₃ mc m₃ Sc3 Smc3 (ΠW j B) γc3 cc cT')
      {γU : Interp.⟦_⟧C HU mU Γ} {γU2 : NatI.⟦_⟧Cᴺ ιU HU H₂ mU m₂ SU SmU Γ γU γ₂}
      {γU3 : NatI.⟦_⟧Cᴺ (λ a → ι₂ (ιU a)) HU H₃ mU m₃ SU3 SmU3 Γ γU γ₃}
      (γᵀU : NatTri.⟦_⟧Cᵀ ιU ι₂ HU H₂ H₃ mU m₂ m₃ SU SmU S₂ Sm₂ SU3 SmU3 TlU TlmU Γ γU γ₂ γ₃ γU2 γ₂₃ γU3)
      (cU : Interp.⟦_⟧T HU mU (ΠW j B) γU)
      (cU2 : NatI.⟦_⟧Tᴺ ιU HU H₂ mU m₂ SU SmU (ΠW j B) γU2 cU cT)
      (cU3 : NatI.⟦_⟧Tᴺ (λ a → ι₂ (ιU a)) HU H₃ mU m₃ SU3 SmU3 (ΠW j B) γU3 cU cT')
      {γL : Interp.⟦_⟧C HL mL Γ} {γL2 : NatI.⟦_⟧Cᴺ ιL HL H₂ mL m₂ SL SmL Γ γL γ₂}
      {γL3 : NatI.⟦_⟧Cᴺ (λ a → ι₂ (ιL a)) HL H₃ mL m₃ SL3 SmL3 Γ γL γ₃}
      (γᵀL : NatTri.⟦_⟧Cᵀ ιL ι₂ HL H₂ H₃ mL m₂ m₃ SL SmL S₂ Sm₂ SL3 SmL3 TlL TlmL Γ γL γ₂ γ₃ γL2 γ₂₃ γL3)
      (cL : Interp.⟦_⟧T HL mL (ΠW j B) γL)
      (cL2 : NatI.⟦_⟧Tᴺ ιL HL H₂ mL m₂ SL SmL (ΠW j B) γL2 cL cT)
      (cL3 : NatI.⟦_⟧Tᴺ (λ a → ι₂ (ιL a)) HL H₃ mL m₃ SL3 SmL3 (ΠW j B) γL3 cL cT')
      (DBU : {δ₁ : Interp.⟦_⟧C HU mU (Γ ▷W j)} {δ₂ : Interp.⟦_⟧C H₂ m₂ (Γ ▷W j)} {δ₃ : Interp.⟦_⟧C H₃ m₃ (Γ ▷W j)}
             {δ₁₂ : NatI.⟦_⟧Cᴺ ιU HU H₂ mU m₂ SU SmU (Γ ▷W j) δ₁ δ₂}
             {δ₂₃ : NatI.⟦_⟧Cᴺ ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ (Γ ▷W j) δ₂ δ₃}
             {δ₁₃ : NatI.⟦_⟧Cᴺ (λ a → ι₂ (ιU a)) HU H₃ mU m₃ SU3 SmU3 (Γ ▷W j) δ₁ δ₃}
             (δᵀ : NatTri.⟦_⟧Cᵀ ιU ι₂ HU H₂ H₃ mU m₂ m₃ SU SmU S₂ Sm₂ SU3 SmU3 TlU TlmU (Γ ▷W j) δ₁ δ₂ δ₃ δ₁₂ δ₂₃ δ₁₃)
           → D23 (NatTri.⟦_⟧Tᵀ ιU ι₂ HU H₂ H₃ mU m₂ m₃ SU SmU S₂ Sm₂ SU3 SmU3 TlU TlmU B δᵀ))
      (DBL : {δ₁ : Interp.⟦_⟧C HL mL (Γ ▷W j)} {δ₂ : Interp.⟦_⟧C H₂ m₂ (Γ ▷W j)} {δ₃ : Interp.⟦_⟧C H₃ m₃ (Γ ▷W j)}
             {δ₁₂ : NatI.⟦_⟧Cᴺ ιL HL H₂ mL m₂ SL SmL (Γ ▷W j) δ₁ δ₂}
             {δ₂₃ : NatI.⟦_⟧Cᴺ ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ (Γ ▷W j) δ₂ δ₃}
             {δ₁₃ : NatI.⟦_⟧Cᴺ (λ a → ι₂ (ιL a)) HL H₃ mL m₃ SL3 SmL3 (Γ ▷W j) δ₁ δ₃}
             (δᵀ : NatTri.⟦_⟧Cᵀ ιL ι₂ HL H₂ H₃ mL m₂ m₃ SL SmL S₂ Sm₂ SL3 SmL3 TlL TlmL (Γ ▷W j) δ₁ δ₂ δ₃ δ₁₂ δ₂₃ δ₁₃)
           → D23 (NatTri.⟦_⟧Tᵀ ιL ι₂ HL H₂ H₃ mL m₂ m₃ SL SmL S₂ Sm₂ SL3 SmL3 TlL TlmL B δᵀ))
      -- T_c's division (an input; Div's shape)
      (Fc : TopC → (w₂ : W₂) (w₃ : W₃) (w₂₃ : W₂₃ w₂ w₃) → N23 w₂ w₃ w₂₃)
      (Fc-top : (top : TopC) (w₂ : W₂) (w₃ : W₃) (w₂₃ : W₂₃ w₂ w₃) (nq : Σ Obc (λ y → ιc y ≡ root w₂) → ⊥)
              → Fc top w₂ w₃ w₂₃ ≡ top w₂ w₃ w₂₃ nq)
      (Fc-tri : (top : TopC) → NatTri.⟦_⟧Tᵀ ιc ι₂ Hc H₂ H₃ mc m₂ m₃ Sc Smc S₂ Sm₂ Sc3 Smc3 Tlc Tlmc (ΠW j B) γᵀc cc cT cT' cc2 (lamθ (Fc top)) cc3)
      -- the simplicial model: the faces (L, T, T′) of the tetrahedra, by face
      -- transfer
      (P1 : (n : CR) → NatTri.⟦_⟧Tᵀ ιc ι₂ Hc H₂ H₃ mc m₂ m₃ Sc Smc S₂ Sm₂ Sc3 Smc3 Tlc Tlmc (ΠW j B) γᵀc cc cT cT' cc2 n cc3 → NatTri.⟦_⟧Tᵀ ιL ι₂ HL H₂ H₃ mL m₂ m₃ SL SmL S₂ Sm₂ SL3 SmL3 TlL TlmL (ΠW j B) γᵀL cL cT cT' cL2 n cL3)
      (P2 : (n : CR) → NatTri.⟦_⟧Tᵀ ιU ι₂ HU H₂ H₃ mU m₂ m₃ SU SmU S₂ Sm₂ SU3 SmU3 TlU TlmU (ΠW j B) γᵀU cU cT cT' cU2 n cU3 → NatTri.⟦_⟧Tᵀ ιL ι₂ HL H₂ H₃ mL m₂ m₃ SL SmL S₂ Sm₂ SL3 SmL3 TlL TlmL (ΠW j B) γᵀL cL cT cT' cL2 n cL3) where

      -- The words of the shared edge as one type, and the edge readings
      -- (SharedFace.Step02.AgreeΣ.AtCellΣ.CellsΣ's spelling).
      W : Set
      W = Σ (Agree.AtCell.W₂ ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ ιc Hc mc Sc Smc Sc3 Smc3 Tlc Tlmc ιU HU mU SU SmU SU3 SmU3 TlU TlmU TlCU F21U embU cloU decU ιL HL mL SL SmL SL3 SmL3 TlL TlmL TlCL F21L embL cloL decL decc cov meet j B γ₂₃ cT cT') (λ w₂ → Σ (Agree.AtCell.W₃ ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ ιc Hc mc Sc Smc Sc3 Smc3 Tlc Tlmc ιU HU mU SU SmU SU3 SmU3 TlU TlmU TlCU F21U embU cloU decU ιL HL mL SL SmL SL3 SmL3 TlL TlmL TlCL F21L embL cloL decL decc cov meet j B γ₂₃ cT cT') (λ w₃ → Agree.AtCell.W₂₃ ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ ιc Hc mc Sc Smc Sc3 Smc3 Tlc Tlmc ιU HU mU SU SmU SU3 SmU3 TlU TlmU TlCU F21U embU cloU decU ιL HL mL SL SmL SL3 SmL3 TlL TlmL TlCL F21L embL cloL decL decc cov meet j B γ₂₃ cT cT' w₂ w₃))

      Nw : W → Set
      Nw w = Agree.AtCell.N23 ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ ιc Hc mc Sc Smc Sc3 Smc3 Tlc Tlmc ιU HU mU SU SmU SU3 SmU3 TlU TlmU TlCU F21U embU cloU decU ιL HL mL SL SmL SL3 SmL3 TlL TlmL TlCL F21L embL cloL decL decc cov meet j B γ₂₃ cT cT' (fst w) (fst (snd w)) (snd (snd w))

      ev : Agree.AtCell.CR ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ ιc Hc mc Sc Smc Sc3 Smc3 Tlc Tlmc ιU HU mU SU SmU SU3 SmU3 TlU TlmU TlCU F21U embU cloU decU ιL HL mL SL SmL SL3 SmL3 TlL TlmL TlCL F21L embL cloL decL decc cov meet j B γ₂₃ cT cT' → (w : W) → Nw w
      ev n w = WordsN.evN ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ j B γ₂₃ n (fst w) (fst (snd w)) (snd (snd w))

      lamW : ((w : W) → Nw w) → Agree.AtCell.CR ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ ιc Hc mc Sc Smc Sc3 Smc3 Tlc Tlmc ιU HU mU SU SmU SU3 SmU3 TlU TlmU TlCU F21U embU cloU decU ιL HL mL SL SmL SL3 SmL3 TlL TlmL TlCL F21L embL cloL decL decc cov meet j B γ₂₃ cT cT'
      lamW F = Agree.AtCell.lamθ ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ ιc Hc mc Sc Smc Sc3 Smc3 Tlc Tlmc ιU HU mU SU SmU SU3 SmU3 TlU TlmU TlCU F21U embU cloU decU ιL HL mL SL SmL SL3 SmL3 TlL TlmL TlCL F21L embL cloL decL decc cov meet j B γ₂₃ cT cT' (λ w₂ w₃ w₂₃ → F (w₂ , w₃ , w₂₃))

      εW : (F : (w : W) → Nw w) (w : W) → ev (lamW F) w ≡ F w
      εW F w = LamN.evN-lamN ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ j B γ₂₃ cT cT' (λ w₂ w₃ w₂₃ → F (w₂ , w₃ , w₂₃)) (fst w) (fst (snd w)) (snd (snd w))

      root₂ : W → Ob₂
      root₂ w = Words.root H₂ m₂ j γ₂ (fst w)

      isL isU : W → Set
      isL w = Σ ObL (λ y → ιL y ≡ root₂ w)
      isU w = Σ ObU (λ y → ιU y ≡ root₂ w)

      LUw : (w : W) → isL w → isU w
      LUw w l = LU (root₂ w) l

      decUw : (w : W) → Dec (isU w)
      decUw w = decU (root₂ w)

      -- T_L's and T_U's leaves, quotients at the rooted words.
      QL QU : (w : W) → Nw w → Set
      QL w r = (cp : Div.Cpl ιL ι₂ HL H₂ H₃ mL m₂ m₃ SL SmL S₂ Sm₂ SL3 SmL3 TlL TlmL TlCL F21L embL cloL decL γᵀL j (fst w) (fst (snd w)) (snd (snd w))) → Leg.QG ιL ι₂ HL H₂ H₃ mL m₂ m₃ SL SmL S₂ Sm₂ SL3 SmL3 TlL TlmL TlCL F21L embL cloL decL j B γᵀL DBL cL cT cT' cL2 cL3 (fst w) (fst (snd w)) (snd (snd w)) r cp
      QU w r = (cp : Div.Cpl ιU ι₂ HU H₂ H₃ mU m₂ m₃ SU SmU S₂ Sm₂ SU3 SmU3 TlU TlmU TlCU F21U embU cloU decU γᵀU j (fst w) (fst (snd w)) (snd (snd w))) → Leg.QG ιU ι₂ HU H₂ H₃ mU m₂ m₃ SU SmU S₂ Sm₂ SU3 SmU3 TlU TlmU TlCU F21U embU cloU decU j B γᵀU DBU cU cT cT' cU2 cU3 (fst w) (fst (snd w)) (snd (snd w)) r cp

      ptL : (w : W) → isL w → isContr (Σ (Nw w) (QL w))
      ptL w l = Leg.ptG ιL ι₂ HL H₂ H₃ mL m₂ m₃ SL SmL S₂ Sm₂ SL3 SmL3 TlL TlmL TlCL F21L embL cloL decL j B γᵀL DBL cL cT cT' cL2 cL3 (fst w) (fst (snd w)) (snd (snd w)) l

      ptU : (w : W) → isU w → isContr (Σ (Nw w) (QU w))
      ptU w u = Leg.ptG ιU ι₂ HU H₂ H₃ mU m₂ m₃ SU SmU S₂ Sm₂ SU3 SmU3 TlU TlmU TlCU F21U embU cloU decU j B γᵀU DBU cU cT cT' cU2 cU3 (fst w) (fst (snd w)) (snd (snd w)) u

      TL Tc TU : Agree.AtCell.CR ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ ιc Hc mc Sc Smc Sc3 Smc3 Tlc Tlmc ιU HU mU SU SmU SU3 SmU3 TlU TlmU TlCU F21U embU cloU decU ιL HL mL SL SmL SL3 SmL3 TlL TlmL TlCL F21L embL cloL decL decc cov meet j B γ₂₃ cT cT' → Set
      TL n = NatTri.⟦_⟧Tᵀ ιL ι₂ HL H₂ H₃ mL m₂ m₃ SL SmL S₂ Sm₂ SL3 SmL3 TlL TlmL (ΠW j B) γᵀL cL cT cT' cL2 n cL3
      Tc n = NatTri.⟦_⟧Tᵀ ιc ι₂ Hc H₂ H₃ mc m₂ m₃ Sc Smc S₂ Sm₂ Sc3 Smc3 Tlc Tlmc (ΠW j B) γᵀc cc cT cT' cc2 n cc3
      TU n = NatTri.⟦_⟧Tᵀ ιU ι₂ HU H₂ H₃ mU m₂ m₃ SU SmU S₂ Sm₂ SU3 SmU3 TlU TlmU (ΠW j B) γᵀU cU cT cT' cU2 n cU3

      evL : (n : Agree.AtCell.CR ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ ιc Hc mc Sc Smc Sc3 Smc3 Tlc Tlmc ιU HU mU SU SmU SU3 SmU3 TlU TlmU TlCU F21U embU cloU decU ιL HL mL SL SmL SL3 SmL3 TlL TlmL TlCL F21L embL cloL decL decc cov meet j B γ₂₃ cT cT') → TL n → (w : W) → QL w (ev n w)
      evL n t w = Leg.atCpl ιL ι₂ HL H₂ H₃ mL m₂ m₃ SL SmL S₂ Sm₂ SL3 SmL3 TlL TlmL TlCL F21L embL cloL decL j B γᵀL DBL cL cT cT' cL2 cL3 n t (fst w) (fst (snd w)) (snd (snd w))

      evU : (n : Agree.AtCell.CR ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ ιc Hc mc Sc Smc Sc3 Smc3 Tlc Tlmc ιU HU mU SU SmU SU3 SmU3 TlU TlmU TlCU F21U embU cloU decU ιL HL mL SL SmL SL3 SmL3 TlL TlmL TlCL F21L embL cloL decL decc cov meet j B γ₂₃ cT cT') → TU n → (w : W) → QU w (ev n w)
      evU n t w = Leg.atCpl ιU ι₂ HU H₂ H₃ mU m₂ m₃ SU SmU S₂ Sm₂ SU3 SmU3 TlU TlmU TlCU F21U embU cloU decU j B γᵀU DBU cU cT cT' cU2 cU3 n t (fst w) (fst (snd w)) (snd (snd w))

      extL : (n : Agree.AtCell.CR ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ ιc Hc mc Sc Smc Sc3 Smc3 Tlc Tlmc ιU HU mU SU SmU SU3 SmU3 TlU TlmU TlCU F21U embU cloU decU ιL HL mL SL SmL SL3 SmL3 TlL TlmL TlCL F21L embL cloL decL decc cov meet j B γ₂₃ cT cT') (t t' : TL n) → ((w : W) → isL w → evL n t w ≡ evL n t' w) → t ≡ t'
      extL n t t' h = LegΣ.extT ιL ι₂ HL H₂ H₃ mL m₂ m₃ SL SmL S₂ Sm₂ SL3 SmL3 TlL TlmL TlCL F21L embL cloL decL j B γᵀL t t' λ w₁ w₂ w₃ w₁₂ w₂₃ w₁₃ wᵀ →
        happly (h (w₂ , w₃ , w₂₃) (Words.root HL mL j γL w₁ , NatI.⟦_⟧oᴺ ιL HL H₂ mL m₂ SL SmL (fstW j)
                                     (WordsN.extN ιL HL H₂ mL m₂ SL SmL j γL2 w₁₂)))
               (w₁ , w₁₂ , w₁₃ , wᵀ)

      extU : (n : Agree.AtCell.CR ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ ιc Hc mc Sc Smc Sc3 Smc3 Tlc Tlmc ιU HU mU SU SmU SU3 SmU3 TlU TlmU TlCU F21U embU cloU decU ιL HL mL SL SmL SL3 SmL3 TlL TlmL TlCL F21L embL cloL decL decc cov meet j B γ₂₃ cT cT') (t t' : TU n) → ((w : W) → isU w → evU n t w ≡ evU n t' w) → t ≡ t'
      extU n t t' h = LegΣ.extT ιU ι₂ HU H₂ H₃ mU m₂ m₃ SU SmU S₂ Sm₂ SU3 SmU3 TlU TlmU TlCU F21U embU cloU decU j B γᵀU t t' λ w₁ w₂ w₃ w₁₂ w₂₃ w₁₃ wᵀ →
        happly (h (w₂ , w₃ , w₂₃) (Words.root HU mU j γU w₁ , NatI.⟦_⟧oᴺ ιU HU H₂ mU m₂ SU SmU (fstW j)
                                     (WordsN.extN ιU HU H₂ mU m₂ SU SmU j γU2 w₁₂)))
               (w₁ , w₁₂ , w₁₃ , wᵀ)

      -- The stated readings; equal off U's image (Div's given part).
      Fθ F* : (w : W) → Nw w
      Fθ w = Agree.AtCell.Cells.Fθ ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ ιc Hc mc Sc Smc Sc3 Smc3 Tlc Tlmc ιU HU mU SU SmU SU3 SmU3 TlU TlmU TlCU F21U embU cloU decU ιL HL mL SL SmL SL3 SmL3 TlL TlmL TlCL F21L embL cloL decL decc cov meet j B γ₂₃ cT cT' γᵀc cc cc2 cc3 γᵀU cU cU2 cU3 γᵀL cL cL2 cL3 DBU DBL Fc Fc-top Fc-tri P1 P2 (fst w) (fst (snd w)) (snd (snd w))
      F* w = Agree.AtCell.Cells.F* ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ ιc Hc mc Sc Smc Sc3 Smc3 Tlc Tlmc ιU HU mU SU SmU SU3 SmU3 TlU TlmU TlCU F21U embU cloU decU ιL HL mL SL SmL SL3 SmL3 TlL TlmL TlCL F21L embL cloL decL decc cov meet j B γ₂₃ cT cT' γᵀc cc cc2 cc3 γᵀU cU cU2 cU3 γᵀL cL cL2 cL3 DBU DBL Fc Fc-top Fc-tri P1 P2 (fst w) (fst (snd w)) (snd (snd w))

      pickNo : (w : W) (d : Dec (isU w)) → (isU w → ⊥)
             → Div.AtCell.pick ιU ι₂ HU H₂ H₃ mU m₂ m₃ SU SmU S₂ Sm₂ SU3 SmU3 TlU TlmU TlCU F21U embU cloU decU γᵀU j B DBU cU cT cT' cU2 cU3 (Agree.AtCell.Cells.topU ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ ιc Hc mc Sc Smc Sc3 Smc3 Tlc Tlmc ιU HU mU SU SmU SU3 SmU3 TlU TlmU TlCU F21U embU cloU decU ιL HL mL SL SmL SL3 SmL3 TlL TlmL TlCL F21L embL cloL decL decc cov meet j B γ₂₃ cT cT' γᵀc cc cc2 cc3 γᵀU cU cU2 cU3 γᵀL cL cL2 cL3 DBU DBL Fc Fc-top Fc-tri P1 P2) (fst w) (fst (snd w)) (snd (snd w)) d ≡ Fθ w
      pickNo w (yes q) nU = ⊥-elim (nU q)
      pickNo w (no nq) nU = refl

      offU : (w : W) → (isU w → ⊥) → Fθ w ≡ F* w
      offU w nu = sym (pickNo w (decU (root₂ w)) nu)

      -- The agreement's path at an L-rooted word (Leg's agreeL).
      aL : (w : W) → isL w → ev (Agree.AtCell.Cells.nθ ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ ιc Hc mc Sc Smc Sc3 Smc3 Tlc Tlmc ιU HU mU SU SmU SU3 SmU3 TlU TlmU TlCU F21U embU cloU decU ιL HL mL SL SmL SL3 SmL3 TlL TlmL TlCL F21L embL cloL decL decc cov meet j B γ₂₃ cT cT' γᵀc cc cc2 cc3 γᵀU cU cU2 cU3 γᵀL cL cL2 cL3 DBU DBL Fc Fc-top Fc-tri P1 P2) w ≡ ev (Agree.AtCell.Cells.n* ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ ιc Hc mc Sc Smc Sc3 Smc3 Tlc Tlmc ιU HU mU SU SmU SU3 SmU3 TlU TlmU TlCU F21U embU cloU decU ιL HL mL SL SmL SL3 SmL3 TlL TlmL TlCL F21L embL cloL decL decc cov meet j B γ₂₃ cT cT' γᵀc cc cc2 cc3 γᵀU cU cU2 cU3 γᵀL cL cL2 cL3 DBU DBL Fc Fc-top Fc-tri P1 P2) w
      aL w l = Leg.agreeL ιL ι₂ HL H₂ H₃ mL m₂ m₃ SL SmL S₂ Sm₂ SL3 SmL3 TlL TlmL TlCL F21L embL cloL decL j B γᵀL DBL cL cT cT' cL2 cL3 (Agree.AtCell.Cells.nθ ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ ιc Hc mc Sc Smc Sc3 Smc3 Tlc Tlmc ιU HU mU SU SmU SU3 SmU3 TlU TlmU TlCU F21U embU cloU decU ιL HL mL SL SmL SL3 SmL3 TlL TlmL TlCL F21L embL cloL decL decc cov meet j B γ₂₃ cT cT' γᵀc cc cc2 cc3 γᵀU cU cU2 cU3 γᵀL cL cL2 cL3 DBU DBL Fc Fc-top Fc-tri P1 P2) (Agree.AtCell.Cells.n* ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ ιc Hc mc Sc Smc Sc3 Smc3 Tlc Tlmc ιU HU mU SU SmU SU3 SmU3 TlU TlmU TlCU F21U embU cloU decU ιL HL mL SL SmL SL3 SmL3 TlL TlmL TlCL F21L embL cloL decL decc cov meet j B γ₂₃ cT cT' γᵀc cc cc2 cc3 γᵀU cU cU2 cU3 γᵀL cL cL2 cL3 DBU DBL Fc Fc-top Fc-tri P1 P2) (P1 (Agree.AtCell.Cells.nθ ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ ιc Hc mc Sc Smc Sc3 Smc3 Tlc Tlmc ιU HU mU SU SmU SU3 SmU3 TlU TlmU TlCU F21U embU cloU decU ιL HL mL SL SmL SL3 SmL3 TlL TlmL TlCL F21L embL cloL decL decc cov meet j B γ₂₃ cT cT' γᵀc cc cc2 cc3 γᵀU cU cU2 cU3 γᵀL cL cL2 cL3 DBU DBL Fc Fc-top Fc-tri P1 P2) (Agree.AtCell.Cells.triCθ ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ ιc Hc mc Sc Smc Sc3 Smc3 Tlc Tlmc ιU HU mU SU SmU SU3 SmU3 TlU TlmU TlCU F21U embU cloU decU ιL HL mL SL SmL SL3 SmL3 TlL TlmL TlCL F21L embL cloL decL decc cov meet j B γ₂₃ cT cT' γᵀc cc cc2 cc3 γᵀU cU cU2 cU3 γᵀL cL cL2 cL3 DBU DBL Fc Fc-top Fc-tri P1 P2)) (P2 (Agree.AtCell.Cells.n* ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ ιc Hc mc Sc Smc Sc3 Smc3 Tlc Tlmc ιU HU mU SU SmU SU3 SmU3 TlU TlmU TlCU F21U embU cloU decU ιL HL mL SL SmL SL3 SmL3 TlL TlmL TlCL F21L embL cloL decL decc cov meet j B γ₂₃ cT cT' γᵀc cc cc2 cc3 γᵀU cU cU2 cU3 γᵀL cL cL2 cL3 DBU DBL Fc Fc-top Fc-tri P1 P2) (Agree.AtCell.Cells.triU* ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ ιc Hc mc Sc Smc Sc3 Smc3 Tlc Tlmc ιU HU mU SU SmU SU3 SmU3 TlU TlmU TlCU F21U embU cloU decU ιL HL mL SL SmL SL3 SmL3 TlL TlmL TlCL F21L embL cloL decL decc cov meet j B γ₂₃ cT cT' γᵀc cc cc2 cc3 γᵀU cU cU2 cU3 γᵀL cL cL2 cL3 DBU DBL Fc Fc-top Fc-tri P1 P2)) (fst w) (fst (snd w)) (snd (snd w)) l

      -- U's 1-word's root, in U's image.
      qU : (w : W) (cp : Div.Cpl ιU ι₂ HU H₂ H₃ mU m₂ m₃ SU SmU S₂ Sm₂ SU3 SmU3 TlU TlmU TlCU F21U embU cloU decU γᵀU j (fst w) (fst (snd w)) (snd (snd w))) → isU w
      qU w cp = Words.root HU mU j γU (fst cp) , NatI.⟦_⟧oᴺ ιU HU H₂ mU m₂ SU SmU (fstW j) (WordsN.extN ιU HU H₂ mU m₂ SU SmU j γU2 (fst (snd cp)))

      -- U's triangle at its own division, at a completion.
      TP : (w : W) (cp : Div.Cpl ιU ι₂ HU H₂ H₃ mU m₂ m₃ SU SmU S₂ Sm₂ SU3 SmU3 TlU TlmU TlCU F21U embU cloU decU γᵀU j (fst w) (fst (snd w)) (snd (snd w))) → Leg.QG ιU ι₂ HU H₂ H₃ mU m₂ m₃ SU SmU S₂ Sm₂ SU3 SmU3 TlU TlmU TlCU F21U embU cloU decU j B γᵀU DBU cU cT cT' cU2 cU3 (fst w) (fst (snd w)) (snd (snd w)) (F* w) cp
      TP w cp = Div.AtCell.triPick ιU ι₂ HU H₂ H₃ mU m₂ m₃ SU SmU S₂ Sm₂ SU3 SmU3 TlU TlmU TlCU F21U embU cloU decU γᵀU j B DBU cU cT cT' cU2 cU3 (Agree.AtCell.Cells.topU ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ ιc Hc mc Sc Smc Sc3 Smc3 Tlc Tlmc ιU HU mU SU SmU SU3 SmU3 TlU TlmU TlCU F21U embU cloU decU ιL HL mL SL SmL SL3 SmL3 TlL TlmL TlCL F21L embL cloL decL decc cov meet j B γ₂₃ cT cT' γᵀc cc cc2 cc3 γᵀU cU cU2 cU3 γᵀL cL cL2 cL3 DBU DBL Fc Fc-top Fc-tri P1 P2) (fst cp) (fst w) (fst (snd w)) (fst (snd cp)) (snd (snd w)) (fst (snd (snd cp))) (snd (snd (snd cp))) (decU (root₂ w))

      -- GU at a word rooted in c's image (by with on decc, through GU's
      -- where-bound branch).
      GUyes : (w : W) (cp : Div.Cpl ιU ι₂ HU H₂ H₃ mU m₂ m₃ SU SmU S₂ Sm₂ SU3 SmU3 TlU TlmU TlCU F21U embU cloU decU γᵀU j (fst w) (fst (snd w)) (snd (snd w))) (X : Leg.QG ιU ι₂ HU H₂ H₃ mU m₂ m₃ SU SmU S₂ Sm₂ SU3 SmU3 TlU TlmU TlCU F21U embU cloU decU j B γᵀU DBU cU cT cT' cU2 cU3 (fst w) (fst (snd w)) (snd (snd w)) (Fθ w) cp)
            → ((qc : Σ Obc (λ y → ιc y ≡ root₂ w))
               → tr (λ r → Leg.QG ιU ι₂ HU H₂ H₃ mU m₂ m₃ SU SmU S₂ Sm₂ SU3 SmU3 TlU TlmU TlCU F21U embU cloU decU j B γᵀU DBU cU cT cT' cU2 cU3 (fst w) (fst (snd w)) (snd (snd w)) r cp) (sym (Agree.AtCell.Cells.eqL ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ ιc Hc mc Sc Smc Sc3 Smc3 Tlc Tlmc ιU HU mU SU SmU SU3 SmU3 TlU TlmU TlCU F21U embU cloU decU ιL HL mL SL SmL SL3 SmL3 TlL TlmL TlCL F21L embL cloL decL decc cov meet j B γ₂₃ cT cT' γᵀc cc cc2 cc3 γᵀU cU cU2 cU3 γᵀL cL cL2 cL3 DBU DBL Fc Fc-top Fc-tri P1 P2 (fst w) (fst (snd w)) (snd (snd w)) (meet (root₂ w) qc (qU w cp)))) (TP w cp) ≡ X)
            → ((Σ Obc (λ y → ιc y ≡ root₂ w) → ⊥) → ⊥)
            → Agree.AtCell.Cells.GU ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ ιc Hc mc Sc Smc Sc3 Smc3 Tlc Tlmc ιU HU mU SU SmU SU3 SmU3 TlU TlmU TlCU F21U embU cloU decU ιL HL mL SL SmL SL3 SmL3 TlL TlmL TlCL F21L embL cloL decL decc cov meet j B γ₂₃ cT cT' γᵀc cc cc2 cc3 γᵀU cU cU2 cU3 γᵀL cL cL2 cL3 DBU DBL Fc Fc-top Fc-tri P1 P2 (fst cp) (fst w) (fst (snd w)) (fst (snd cp)) (snd (snd w)) (fst (snd (snd cp))) (snd (snd (snd cp))) ≡ X
      GUyes w cp X hy hc with decc (root₂ w)
      ... | yes qc = hy qc
      ... | no nc = ⊥-elim (hc nc)

      -- At an L-rooted word, at a completion: T_U(nθ)'s leaf is T_U(n*)'s
      -- moved back along the agreement's path (evT-lamT at Fθ, GU's
      -- branch at c's image, a cancellation, evT-lamT at F*).
      readθ : (w : W) (cp : Div.Cpl ιU ι₂ HU H₂ H₃ mU m₂ m₃ SU SmU S₂ Sm₂ SU3 SmU3 TlU TlmU TlCU F21U embU cloU decU γᵀU j (fst w) (fst (snd w)) (snd (snd w)))
            → evU (Agree.AtCell.Cells.nθ ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ ιc Hc mc Sc Smc Sc3 Smc3 Tlc Tlmc ιU HU mU SU SmU SU3 SmU3 TlU TlmU TlCU F21U embU cloU decU ιL HL mL SL SmL SL3 SmL3 TlL TlmL TlCL F21L embL cloL decL decc cov meet j B γ₂₃ cT cT' γᵀc cc cc2 cc3 γᵀU cU cU2 cU3 γᵀL cL cL2 cL3 DBU DBL Fc Fc-top Fc-tri P1 P2) (Agree.AtCell.Cells.triUθ ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ ιc Hc mc Sc Smc Sc3 Smc3 Tlc Tlmc ιU HU mU SU SmU SU3 SmU3 TlU TlmU TlCU F21U embU cloU decU ιL HL mL SL SmL SL3 SmL3 TlL TlmL TlCL F21L embL cloL decL decc cov meet j B γ₂₃ cT cT' γᵀc cc cc2 cc3 γᵀU cU cU2 cU3 γᵀL cL cL2 cL3 DBU DBL Fc Fc-top Fc-tri P1 P2) w cp ≡ tr (λ r → Leg.QG ιU ι₂ HU H₂ H₃ mU m₂ m₃ SU SmU S₂ Sm₂ SU3 SmU3 TlU TlmU TlCU F21U embU cloU decU j B γᵀU DBU cU cT cT' cU2 cU3 (fst w) (fst (snd w)) (snd (snd w)) r cp) (sym (LamN.evN-lamN ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ j B γ₂₃ cT cT' (Agree.AtCell.Cells.Fθ ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ ιc Hc mc Sc Smc Sc3 Smc3 Tlc Tlmc ιU HU mU SU SmU SU3 SmU3 TlU TlmU TlCU F21U embU cloU decU ιL HL mL SL SmL SL3 SmL3 TlL TlmL TlCL F21L embL cloL decL decc cov meet j B γ₂₃ cT cT' γᵀc cc cc2 cc3 γᵀU cU cU2 cU3 γᵀL cL cL2 cL3 DBU DBL Fc Fc-top Fc-tri P1 P2) (fst w) (fst (snd w)) (snd (snd w)))) (Agree.AtCell.Cells.GU ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ ιc Hc mc Sc Smc Sc3 Smc3 Tlc Tlmc ιU HU mU SU SmU SU3 SmU3 TlU TlmU TlCU F21U embU cloU decU ιL HL mL SL SmL SL3 SmL3 TlL TlmL TlCL F21L embL cloL decL decc cov meet j B γ₂₃ cT cT' γᵀc cc cc2 cc3 γᵀU cU cU2 cU3 γᵀL cL cL2 cL3 DBU DBL Fc Fc-top Fc-tri P1 P2 (fst cp) (fst w) (fst (snd w)) (fst (snd cp)) (snd (snd w)) (fst (snd (snd cp))) (snd (snd (snd cp))))
      readθ w cp =
        tr-out (λ r → Leg.QG ιU ι₂ HU H₂ H₃ mU m₂ m₃ SU SmU S₂ Sm₂ SU3 SmU3 TlU TlmU TlCU F21U embU cloU decU j B γᵀU DBU cU cT cT' cU2 cU3 (fst w) (fst (snd w)) (snd (snd w)) r cp) (LamN.evN-lamN ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ j B γ₂₃ cT cT' (Agree.AtCell.Cells.Fθ ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ ιc Hc mc Sc Smc Sc3 Smc3 Tlc Tlmc ιU HU mU SU SmU SU3 SmU3 TlU TlmU TlCU F21U embU cloU decU ιL HL mL SL SmL SL3 SmL3 TlL TlmL TlCL F21L embL cloL decL decc cov meet j B γ₂₃ cT cT' γᵀc cc cc2 cc3 γᵀU cU cU2 cU3 γᵀL cL cL2 cL3 DBU DBL Fc Fc-top Fc-tri P1 P2) (fst w) (fst (snd w)) (snd (snd w)))
          (LamT.evT-lamT ιU ι₂ HU H₂ H₃ mU m₂ m₃ SU SmU S₂ Sm₂ SU3 SmU3 TlU TlmU TlCU F21U embU cloU decU j B γᵀU cU cT cT' cU2 cU3 (Agree.AtCell.Cells.Fθ ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ ιc Hc mc Sc Smc Sc3 Smc3 Tlc Tlmc ιU HU mU SU SmU SU3 SmU3 TlU TlmU TlCU F21U embU cloU decU ιL HL mL SL SmL SL3 SmL3 TlL TlmL TlCL F21L embL cloL decL decc cov meet j B γ₂₃ cT cT' γᵀc cc cc2 cc3 γᵀU cU cU2 cU3 γᵀL cL cL2 cL3 DBU DBL Fc Fc-top Fc-tri P1 P2) (Agree.AtCell.Cells.GU ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ ιc Hc mc Sc Smc Sc3 Smc3 Tlc Tlmc ιU HU mU SU SmU SU3 SmU3 TlU TlmU TlCU F21U embU cloU decU ιL HL mL SL SmL SL3 SmL3 TlL TlmL TlCL F21L embL cloL decL decc cov meet j B γ₂₃ cT cT' γᵀc cc cc2 cc3 γᵀU cU cU2 cU3 γᵀL cL cL2 cL3 DBU DBL Fc Fc-top Fc-tri P1 P2) (fst cp) (fst w) (fst (snd w)) (fst (snd cp)) (snd (snd w)) (fst (snd (snd cp))) (snd (snd (snd cp))))

      read* : (w : W) (cp : Div.Cpl ιU ι₂ HU H₂ H₃ mU m₂ m₃ SU SmU S₂ Sm₂ SU3 SmU3 TlU TlmU TlCU F21U embU cloU decU γᵀU j (fst w) (fst (snd w)) (snd (snd w)))
            → evU (Agree.AtCell.Cells.n* ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ ιc Hc mc Sc Smc Sc3 Smc3 Tlc Tlmc ιU HU mU SU SmU SU3 SmU3 TlU TlmU TlCU F21U embU cloU decU ιL HL mL SL SmL SL3 SmL3 TlL TlmL TlCL F21L embL cloL decL decc cov meet j B γ₂₃ cT cT' γᵀc cc cc2 cc3 γᵀU cU cU2 cU3 γᵀL cL cL2 cL3 DBU DBL Fc Fc-top Fc-tri P1 P2) (Agree.AtCell.Cells.triU* ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ ιc Hc mc Sc Smc Sc3 Smc3 Tlc Tlmc ιU HU mU SU SmU SU3 SmU3 TlU TlmU TlCU F21U embU cloU decU ιL HL mL SL SmL SL3 SmL3 TlL TlmL TlCL F21L embL cloL decL decc cov meet j B γ₂₃ cT cT' γᵀc cc cc2 cc3 γᵀU cU cU2 cU3 γᵀL cL cL2 cL3 DBU DBL Fc Fc-top Fc-tri P1 P2) w cp ≡ tr (λ r → Leg.QG ιU ι₂ HU H₂ H₃ mU m₂ m₃ SU SmU S₂ Sm₂ SU3 SmU3 TlU TlmU TlCU F21U embU cloU decU j B γᵀU DBU cU cT cT' cU2 cU3 (fst w) (fst (snd w)) (snd (snd w)) r cp) (sym (LamN.evN-lamN ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ j B γ₂₃ cT cT' (Agree.AtCell.Cells.F* ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ ιc Hc mc Sc Smc Sc3 Smc3 Tlc Tlmc ιU HU mU SU SmU SU3 SmU3 TlU TlmU TlCU F21U embU cloU decU ιL HL mL SL SmL SL3 SmL3 TlL TlmL TlCL F21L embL cloL decL decc cov meet j B γ₂₃ cT cT' γᵀc cc cc2 cc3 γᵀU cU cU2 cU3 γᵀL cL cL2 cL3 DBU DBL Fc Fc-top Fc-tri P1 P2) (fst w) (fst (snd w)) (snd (snd w)))) (TP w cp)
      read* w cp =
        tr-out (λ r → Leg.QG ιU ι₂ HU H₂ H₃ mU m₂ m₃ SU SmU S₂ Sm₂ SU3 SmU3 TlU TlmU TlCU F21U embU cloU decU j B γᵀU DBU cU cT cT' cU2 cU3 (fst w) (fst (snd w)) (snd (snd w)) r cp) (LamN.evN-lamN ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ j B γ₂₃ cT cT' (Agree.AtCell.Cells.F* ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ ιc Hc mc Sc Smc Sc3 Smc3 Tlc Tlmc ιU HU mU SU SmU SU3 SmU3 TlU TlmU TlCU F21U embU cloU decU ιL HL mL SL SmL SL3 SmL3 TlL TlmL TlCL F21L embL cloL decL decc cov meet j B γ₂₃ cT cT' γᵀc cc cc2 cc3 γᵀU cU cU2 cU3 γᵀL cL cL2 cL3 DBU DBL Fc Fc-top Fc-tri P1 P2) (fst w) (fst (snd w)) (snd (snd w)))
          (LamT.evT-lamT ιU ι₂ HU H₂ H₃ mU m₂ m₃ SU SmU S₂ Sm₂ SU3 SmU3 TlU TlmU TlCU F21U embU cloU decU j B γᵀU cU cT cT' cU2 cU3 (Agree.AtCell.Cells.F* ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ ιc Hc mc Sc Smc Sc3 Smc3 Tlc Tlmc ιU HU mU SU SmU SU3 SmU3 TlU TlmU TlCU F21U embU cloU decU ιL HL mL SL SmL SL3 SmL3 TlL TlmL TlCL F21L embL cloL decL decc cov meet j B γ₂₃ cT cT' γᵀc cc cc2 cc3 γᵀU cU cU2 cU3 γᵀL cL cL2 cL3 DBU DBL Fc Fc-top Fc-tri P1 P2)
             (λ w₁ w₂ w₃ w₁₂ w₂₃ w₁₃ wᵀ → Div.AtCell.triPick ιU ι₂ HU H₂ H₃ mU m₂ m₃ SU SmU S₂ Sm₂ SU3 SmU3 TlU TlmU TlCU F21U embU cloU decU γᵀU j B DBU cU cT cT' cU2 cU3 (Agree.AtCell.Cells.topU ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ ιc Hc mc Sc Smc Sc3 Smc3 Tlc Tlmc ιU HU mU SU SmU SU3 SmU3 TlU TlmU TlCU F21U embU cloU decU ιL HL mL SL SmL SL3 SmL3 TlL TlmL TlCL F21L embL cloL decL decc cov meet j B γ₂₃ cT cT' γᵀc cc cc2 cc3 γᵀU cU cU2 cU3 γᵀL cL cL2 cL3 DBU DBL Fc Fc-top Fc-tri P1 P2) w₁ w₂ w₃ w₁₂ w₂₃ w₁₃ wᵀ (decU (Words.root H₂ m₂ j γ₂ w₂)))
             (fst cp) (fst w) (fst (snd w)) (fst (snd cp)) (snd (snd w)) (fst (snd (snd cp))) (snd (snd (snd cp))))

      -- The agreement's path does not depend on the root witness.  (Its
      -- type, aL w l' ≡ aL w l, is left to inference: stating it makes
      -- the checker compare two spellings of Leg.agreeL, 20 s.)
      aLq : (w : W) (l l' : isL w) → _
      aLq w l l' = LegΣ.agreeL-q ιL ι₂ HL H₂ H₃ mL m₂ m₃ SL SmL S₂ Sm₂ SL3 SmL3 TlL TlmL TlCL F21L embL cloL decL j B γᵀL DBL cL cT cT' cL2 cL3 (Agree.AtCell.Cells.nθ ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ ιc Hc mc Sc Smc Sc3 Smc3 Tlc Tlmc ιU HU mU SU SmU SU3 SmU3 TlU TlmU TlCU F21U embU cloU decU ιL HL mL SL SmL SL3 SmL3 TlL TlmL TlCL F21L embL cloL decL decc cov meet j B γ₂₃ cT cT' γᵀc cc cc2 cc3 γᵀU cU cU2 cU3 γᵀL cL cL2 cL3 DBU DBL Fc Fc-top Fc-tri P1 P2) (Agree.AtCell.Cells.n* ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ ιc Hc mc Sc Smc Sc3 Smc3 Tlc Tlmc ιU HU mU SU SmU SU3 SmU3 TlU TlmU TlCU F21U embU cloU decU ιL HL mL SL SmL SL3 SmL3 TlL TlmL TlCL F21L embL cloL decL decc cov meet j B γ₂₃ cT cT' γᵀc cc cc2 cc3 γᵀU cU cU2 cU3 γᵀL cL cL2 cL3 DBU DBL Fc Fc-top Fc-tri P1 P2) (P1 (Agree.AtCell.Cells.nθ ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ ιc Hc mc Sc Smc Sc3 Smc3 Tlc Tlmc ιU HU mU SU SmU SU3 SmU3 TlU TlmU TlCU F21U embU cloU decU ιL HL mL SL SmL SL3 SmL3 TlL TlmL TlCL F21L embL cloL decL decc cov meet j B γ₂₃ cT cT' γᵀc cc cc2 cc3 γᵀU cU cU2 cU3 γᵀL cL cL2 cL3 DBU DBL Fc Fc-top Fc-tri P1 P2) (Agree.AtCell.Cells.triCθ ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ ιc Hc mc Sc Smc Sc3 Smc3 Tlc Tlmc ιU HU mU SU SmU SU3 SmU3 TlU TlmU TlCU F21U embU cloU decU ιL HL mL SL SmL SL3 SmL3 TlL TlmL TlCL F21L embL cloL decL decc cov meet j B γ₂₃ cT cT' γᵀc cc cc2 cc3 γᵀU cU cU2 cU3 γᵀL cL cL2 cL3 DBU DBL Fc Fc-top Fc-tri P1 P2)) (P2 (Agree.AtCell.Cells.n* ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ ιc Hc mc Sc Smc Sc3 Smc3 Tlc Tlmc ιU HU mU SU SmU SU3 SmU3 TlU TlmU TlCU F21U embU cloU decU ιL HL mL SL SmL SL3 SmL3 TlL TlmL TlCL F21L embL cloL decL decc cov meet j B γ₂₃ cT cT' γᵀc cc cc2 cc3 γᵀU cU cU2 cU3 γᵀL cL cL2 cL3 DBU DBL Fc Fc-top Fc-tri P1 P2) (Agree.AtCell.Cells.triU* ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ ιc Hc mc Sc Smc Sc3 Smc3 Tlc Tlmc ιU HU mU SU SmU SU3 SmU3 TlU TlmU TlCU F21U embU cloU decU ιL HL mL SL SmL SL3 SmL3 TlL TlmL TlCL F21L embL cloL decL decc cov meet j B γ₂₃ cT cT' γᵀc cc cc2 cc3 γᵀU cU cU2 cU3 γᵀL cL cL2 cL3 DBU DBL Fc Fc-top Fc-tri P1 P2)) (fst w) (fst (snd w)) (snd (snd w)) l' l

      -- Agree's eqL at the meet is the agreement's path at the given root.
      eqLq : (w : W) (l : isL w) (cp : Div.Cpl ιU ι₂ HU H₂ H₃ mU m₂ m₃ SU SmU S₂ Sm₂ SU3 SmU3 TlU TlmU TlCU F21U embU cloU decU γᵀU j (fst w) (fst (snd w)) (snd (snd w))) (qc : Σ Obc (λ y → ιc y ≡ root₂ w))
           → Agree.AtCell.Cells.eqL ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ ιc Hc mc Sc Smc Sc3 Smc3 Tlc Tlmc ιU HU mU SU SmU SU3 SmU3 TlU TlmU TlCU F21U embU cloU decU ιL HL mL SL SmL SL3 SmL3 TlL TlmL TlCL F21L embL cloL decL decc cov meet j B γ₂₃ cT cT' γᵀc cc cc2 cc3 γᵀU cU cU2 cU3 γᵀL cL cL2 cL3 DBU DBL Fc Fc-top Fc-tri P1 P2 (fst w) (fst (snd w)) (snd (snd w)) (meet (root₂ w) qc (qU w cp)) ≡ sym (LamN.evN-lamN ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ j B γ₂₃ cT cT' (Agree.AtCell.Cells.Fθ ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ ιc Hc mc Sc Smc Sc3 Smc3 Tlc Tlmc ιU HU mU SU SmU SU3 SmU3 TlU TlmU TlCU F21U embU cloU decU ιL HL mL SL SmL SL3 SmL3 TlL TlmL TlCL F21L embL cloL decL decc cov meet j B γ₂₃ cT cT' γᵀc cc cc2 cc3 γᵀU cU cU2 cU3 γᵀL cL cL2 cL3 DBU DBL Fc Fc-top Fc-tri P1 P2) (fst w) (fst (snd w)) (snd (snd w))) ∙ aL w l ∙ (LamN.evN-lamN ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ j B γ₂₃ cT cT' (Agree.AtCell.Cells.F* ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ ιc Hc mc Sc Smc Sc3 Smc3 Tlc Tlmc ιU HU mU SU SmU SU3 SmU3 TlU TlmU TlCU F21U embU cloU decU ιL HL mL SL SmL SL3 SmL3 TlL TlmL TlCL F21L embL cloL decL decc cov meet j B γ₂₃ cT cT' γᵀc cc cc2 cc3 γᵀU cU cU2 cU3 γᵀL cL cL2 cL3 DBU DBL Fc Fc-top Fc-tri P1 P2) (fst w) (fst (snd w)) (snd (snd w)))
      eqLq w l cp qc = ap (λ a → sym (LamN.evN-lamN ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ j B γ₂₃ cT cT' (Agree.AtCell.Cells.Fθ ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ ιc Hc mc Sc Smc Sc3 Smc3 Tlc Tlmc ιU HU mU SU SmU SU3 SmU3 TlU TlmU TlCU F21U embU cloU decU ιL HL mL SL SmL SL3 SmL3 TlL TlmL TlCL F21L embL cloL decL decc cov meet j B γ₂₃ cT cT' γᵀc cc cc2 cc3 γᵀU cU cU2 cU3 γᵀL cL cL2 cL3 DBU DBL Fc Fc-top Fc-tri P1 P2) (fst w) (fst (snd w)) (snd (snd w))) ∙ a ∙ (LamN.evN-lamN ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ j B γ₂₃ cT cT' (Agree.AtCell.Cells.F* ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ ιc Hc mc Sc Smc Sc3 Smc3 Tlc Tlmc ιU HU mU SU SmU SU3 SmU3 TlU TlmU TlCU F21U embU cloU decU ιL HL mL SL SmL SL3 SmL3 TlL TlmL TlCL F21L embL cloL decL decc cov meet j B γ₂₃ cT cT' γᵀc cc cc2 cc3 γᵀU cU cU2 cU3 γᵀL cL cL2 cL3 DBU DBL Fc Fc-top Fc-tri P1 P2) (fst w) (fst (snd w)) (snd (snd w)))) (aLq w l (meet (root₂ w) qc (qU w cp)))

      GUL : (w : W) (l : isL w) (cp : Div.Cpl ιU ι₂ HU H₂ H₃ mU m₂ m₃ SU SmU S₂ Sm₂ SU3 SmU3 TlU TlmU TlCU F21U embU cloU decU γᵀU j (fst w) (fst (snd w)) (snd (snd w)))
          → Agree.AtCell.Cells.GU ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ ιc Hc mc Sc Smc Sc3 Smc3 Tlc Tlmc ιU HU mU SU SmU SU3 SmU3 TlU TlmU TlCU F21U embU cloU decU ιL HL mL SL SmL SL3 SmL3 TlL TlmL TlCL F21L embL cloL decL decc cov meet j B γ₂₃ cT cT' γᵀc cc cc2 cc3 γᵀU cU cU2 cU3 γᵀL cL cL2 cL3 DBU DBL Fc Fc-top Fc-tri P1 P2 (fst cp) (fst w) (fst (snd w)) (fst (snd cp)) (snd (snd w)) (fst (snd (snd cp))) (snd (snd (snd cp))) ≡ tr (λ r → Leg.QG ιU ι₂ HU H₂ H₃ mU m₂ m₃ SU SmU S₂ Sm₂ SU3 SmU3 TlU TlmU TlCU F21U embU cloU decU j B γᵀU DBU cU cT cT' cU2 cU3 (fst w) (fst (snd w)) (snd (snd w)) r cp) (sym (sym (LamN.evN-lamN ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ j B γ₂₃ cT cT' (Agree.AtCell.Cells.Fθ ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ ιc Hc mc Sc Smc Sc3 Smc3 Tlc Tlmc ιU HU mU SU SmU SU3 SmU3 TlU TlmU TlCU F21U embU cloU decU ιL HL mL SL SmL SL3 SmL3 TlL TlmL TlCL F21L embL cloL decL decc cov meet j B γ₂₃ cT cT' γᵀc cc cc2 cc3 γᵀU cU cU2 cU3 γᵀL cL cL2 cL3 DBU DBL Fc Fc-top Fc-tri P1 P2) (fst w) (fst (snd w)) (snd (snd w))) ∙ aL w l ∙ (LamN.evN-lamN ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ j B γ₂₃ cT cT' (Agree.AtCell.Cells.F* ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ ιc Hc mc Sc Smc Sc3 Smc3 Tlc Tlmc ιU HU mU SU SmU SU3 SmU3 TlU TlmU TlCU F21U embU cloU decU ιL HL mL SL SmL SL3 SmL3 TlL TlmL TlCL F21L embL cloL decL decc cov meet j B γ₂₃ cT cT' γᵀc cc cc2 cc3 γᵀU cU cU2 cU3 γᵀL cL cL2 cL3 DBU DBL Fc Fc-top Fc-tri P1 P2) (fst w) (fst (snd w)) (snd (snd w))))) (TP w cp)
      GUL w l cp =
        GUyes w cp (tr (λ r → Leg.QG ιU ι₂ HU H₂ H₃ mU m₂ m₃ SU SmU S₂ Sm₂ SU3 SmU3 TlU TlmU TlCU F21U embU cloU decU j B γᵀU DBU cU cT cT' cU2 cU3 (fst w) (fst (snd w)) (snd (snd w)) r cp) (sym (sym (LamN.evN-lamN ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ j B γ₂₃ cT cT' (Agree.AtCell.Cells.Fθ ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ ιc Hc mc Sc Smc Sc3 Smc3 Tlc Tlmc ιU HU mU SU SmU SU3 SmU3 TlU TlmU TlCU F21U embU cloU decU ιL HL mL SL SmL SL3 SmL3 TlL TlmL TlCL F21L embL cloL decL decc cov meet j B γ₂₃ cT cT' γᵀc cc cc2 cc3 γᵀU cU cU2 cU3 γᵀL cL cL2 cL3 DBU DBL Fc Fc-top Fc-tri P1 P2) (fst w) (fst (snd w)) (snd (snd w))) ∙ aL w l ∙ (LamN.evN-lamN ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ j B γ₂₃ cT cT' (Agree.AtCell.Cells.F* ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ ιc Hc mc Sc Smc Sc3 Smc3 Tlc Tlmc ιU HU mU SU SmU SU3 SmU3 TlU TlmU TlCU F21U embU cloU decU ιL HL mL SL SmL SL3 SmL3 TlL TlmL TlCL F21L embL cloL decL decc cov meet j B γ₂₃ cT cT' γᵀc cc cc2 cc3 γᵀU cU cU2 cU3 γᵀL cL cL2 cL3 DBU DBL Fc Fc-top Fc-tri P1 P2) (fst w) (fst (snd w)) (snd (snd w))))) (TP w cp))
          (λ qc → ap (λ e → tr (λ r → Leg.QG ιU ι₂ HU H₂ H₃ mU m₂ m₃ SU SmU S₂ Sm₂ SU3 SmU3 TlU TlmU TlCU F21U embU cloU decU j B γᵀU DBU cU cT cT' cU2 cU3 (fst w) (fst (snd w)) (snd (snd w)) r cp) (sym e) (TP w cp)) (eqLq w l cp qc))
          (λ nc → nc (Lc (root₂ w) l))

      hypAt : (w : W) (l : isL w) (cp : Div.Cpl ιU ι₂ HU H₂ H₃ mU m₂ m₃ SU SmU S₂ Sm₂ SU3 SmU3 TlU TlmU TlCU F21U embU cloU decU γᵀU j (fst w) (fst (snd w)) (snd (snd w)))
            → evU (Agree.AtCell.Cells.nθ ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ ιc Hc mc Sc Smc Sc3 Smc3 Tlc Tlmc ιU HU mU SU SmU SU3 SmU3 TlU TlmU TlCU F21U embU cloU decU ιL HL mL SL SmL SL3 SmL3 TlL TlmL TlCL F21L embL cloL decL decc cov meet j B γ₂₃ cT cT' γᵀc cc cc2 cc3 γᵀU cU cU2 cU3 γᵀL cL cL2 cL3 DBU DBL Fc Fc-top Fc-tri P1 P2) (Agree.AtCell.Cells.triUθ ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ ιc Hc mc Sc Smc Sc3 Smc3 Tlc Tlmc ιU HU mU SU SmU SU3 SmU3 TlU TlmU TlCU F21U embU cloU decU ιL HL mL SL SmL SL3 SmL3 TlL TlmL TlCL F21L embL cloL decL decc cov meet j B γ₂₃ cT cT' γᵀc cc cc2 cc3 γᵀU cU cU2 cU3 γᵀL cL cL2 cL3 DBU DBL Fc Fc-top Fc-tri P1 P2) w cp ≡ tr (λ r → Leg.QG ιU ι₂ HU H₂ H₃ mU m₂ m₃ SU SmU S₂ Sm₂ SU3 SmU3 TlU TlmU TlCU F21U embU cloU decU j B γᵀU DBU cU cT cT' cU2 cU3 (fst w) (fst (snd w)) (snd (snd w)) r cp) (sym (aL w l)) (evU (Agree.AtCell.Cells.n* ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ ιc Hc mc Sc Smc Sc3 Smc3 Tlc Tlmc ιU HU mU SU SmU SU3 SmU3 TlU TlmU TlCU F21U embU cloU decU ιL HL mL SL SmL SL3 SmL3 TlL TlmL TlCL F21L embL cloL decL decc cov meet j B γ₂₃ cT cT' γᵀc cc cc2 cc3 γᵀU cU cU2 cU3 γᵀL cL cL2 cL3 DBU DBL Fc Fc-top Fc-tri P1 P2) (Agree.AtCell.Cells.triU* ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ ιc Hc mc Sc Smc Sc3 Smc3 Tlc Tlmc ιU HU mU SU SmU SU3 SmU3 TlU TlmU TlCU F21U embU cloU decU ιL HL mL SL SmL SL3 SmL3 TlL TlmL TlCL F21L embL cloL decL decc cov meet j B γ₂₃ cT cT' γᵀc cc cc2 cc3 γᵀU cU cU2 cU3 γᵀL cL cL2 cL3 DBU DBL Fc Fc-top Fc-tri P1 P2) w cp)
      hypAt w l cp =
          readθ w cp
        ∙ ap (tr (λ r → Leg.QG ιU ι₂ HU H₂ H₃ mU m₂ m₃ SU SmU S₂ Sm₂ SU3 SmU3 TlU TlmU TlCU F21U embU cloU decU j B γᵀU DBU cU cT cT' cU2 cU3 (fst w) (fst (snd w)) (snd (snd w)) r cp) (sym (LamN.evN-lamN ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ j B γ₂₃ cT cT' (Agree.AtCell.Cells.Fθ ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ ιc Hc mc Sc Smc Sc3 Smc3 Tlc Tlmc ιU HU mU SU SmU SU3 SmU3 TlU TlmU TlCU F21U embU cloU decU ιL HL mL SL SmL SL3 SmL3 TlL TlmL TlCL F21L embL cloL decL decc cov meet j B γ₂₃ cT cT' γᵀc cc cc2 cc3 γᵀU cU cU2 cU3 γᵀL cL cL2 cL3 DBU DBL Fc Fc-top Fc-tri P1 P2) (fst w) (fst (snd w)) (snd (snd w))))) (GUL w l cp)
        ∙ tr-cancel (λ r → Leg.QG ιU ι₂ HU H₂ H₃ mU m₂ m₃ SU SmU S₂ Sm₂ SU3 SmU3 TlU TlmU TlCU F21U embU cloU decU j B γᵀU DBU cU cT cT' cU2 cU3 (fst w) (fst (snd w)) (snd (snd w)) r cp) (LamN.evN-lamN ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ j B γ₂₃ cT cT' (Agree.AtCell.Cells.Fθ ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ ιc Hc mc Sc Smc Sc3 Smc3 Tlc Tlmc ιU HU mU SU SmU SU3 SmU3 TlU TlmU TlCU F21U embU cloU decU ιL HL mL SL SmL SL3 SmL3 TlL TlmL TlCL F21L embL cloL decL decc cov meet j B γ₂₃ cT cT' γᵀc cc cc2 cc3 γᵀU cU cU2 cU3 γᵀL cL cL2 cL3 DBU DBL Fc Fc-top Fc-tri P1 P2) (fst w) (fst (snd w)) (snd (snd w))) (aL w l) (LamN.evN-lamN ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ j B γ₂₃ cT cT' (Agree.AtCell.Cells.F* ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ ιc Hc mc Sc Smc Sc3 Smc3 Tlc Tlmc ιU HU mU SU SmU SU3 SmU3 TlU TlmU TlCU F21U embU cloU decU ιL HL mL SL SmL SL3 SmL3 TlL TlmL TlCL F21L embL cloL decL decc cov meet j B γ₂₃ cT cT' γᵀc cc cc2 cc3 γᵀU cU cU2 cU3 γᵀL cL cL2 cL3 DBU DBL Fc Fc-top Fc-tri P1 P2) (fst w) (fst (snd w)) (snd (snd w))) (TP w cp)
        ∙ ap (tr (λ r → Leg.QG ιU ι₂ HU H₂ H₃ mU m₂ m₃ SU SmU S₂ Sm₂ SU3 SmU3 TlU TlmU TlCU F21U embU cloU decU j B γᵀU DBU cU cT cT' cU2 cU3 (fst w) (fst (snd w)) (snd (snd w)) r cp) (sym (aL w l))) (sym (read* w cp))

      -- SharedFace.Step01.Shared's HypL for the stated T_U(nθ).
      hypL : Shared.HypL W Nw CR ev lamW εW isU isL LUw decUw QU QL ptU ptL TU TL evU evL extU extL Fθ F* offU Tc P1 P2 (Agree.AtCell.Cells.triCθ ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ ιc Hc mc Sc Smc Sc3 Smc3 Tlc Tlmc ιU HU mU SU SmU SU3 SmU3 TlU TlmU TlCU F21U embU cloU decU ιL HL mL SL SmL SL3 SmL3 TlL TlmL TlCL F21L embL cloL decL decc cov meet j B γ₂₃ cT cT' γᵀc cc cc2 cc3 γᵀU cU cU2 cU3 γᵀL cL cL2 cL3 DBU DBL Fc Fc-top Fc-tri P1 P2) (Agree.AtCell.Cells.triU* ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ ιc Hc mc Sc Smc Sc3 Smc3 Tlc Tlmc ιU HU mU SU SmU SU3 SmU3 TlU TlmU TlCU F21U embU cloU decU ιL HL mL SL SmL SL3 SmL3 TlL TlmL TlCL F21L embL cloL decL decc cov meet j B γ₂₃ cT cT' γᵀc cc cc2 cc3 γᵀU cU cU2 cU3 γᵀL cL cL2 cL3 DBU DBL Fc Fc-top Fc-tri P1 P2) (Agree.AtCell.Cells.triUθ ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ ιc Hc mc Sc Smc Sc3 Smc3 Tlc Tlmc ιU HU mU SU SmU SU3 SmU3 TlU TlmU TlCU F21U embU cloU decU ιL HL mL SL SmL SL3 SmL3 TlL TlmL TlCL F21L embL cloL decL decc cov meet j B γ₂₃ cT cT' γᵀc cc cc2 cc3 γᵀU cU cU2 cU3 γᵀL cL cL2 cL3 DBU DBL Fc Fc-top Fc-tri P1 P2)
      hypL w l = funext λ cp →
          hypAt w l cp
        ∙ sym (tr-Π (λ r cp' → Leg.QG ιU ι₂ HU H₂ H₃ mU m₂ m₃ SU SmU S₂ Sm₂ SU3 SmU3 TlU TlmU TlCU F21U embU cloU decU j B γᵀU DBU cU cT cT' cU2 cU3 (fst w) (fst (snd w)) (snd (snd w)) r cp') (sym (aL w l)) (evU (Agree.AtCell.Cells.n* ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ ιc Hc mc Sc Smc Sc3 Smc3 Tlc Tlmc ιU HU mU SU SmU SU3 SmU3 TlU TlmU TlCU F21U embU cloU decU ιL HL mL SL SmL SL3 SmL3 TlL TlmL TlCL F21L embL cloL decL decc cov meet j B γ₂₃ cT cT' γᵀc cc cc2 cc3 γᵀU cU cU2 cU3 γᵀL cL cL2 cL3 DBU DBL Fc Fc-top Fc-tri P1 P2) (Agree.AtCell.Cells.triU* ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ ιc Hc mc Sc Smc Sc3 Smc3 Tlc Tlmc ιU HU mU SU SmU SU3 SmU3 TlU TlmU TlCU F21U embU cloU decU ιL HL mL SL SmL SL3 SmL3 TlL TlmL TlCL F21L embL cloL decL decc cov meet j B γ₂₃ cT cT' γᵀc cc cc2 cc3 γᵀU cU cU2 cU3 γᵀL cL cL2 cL3 DBU DBL Fc Fc-top Fc-tri P1 P2) w) cp)

      -- The shared-face coherence for the stated agreement, for any
      -- face transfers P1, P2.
      cohA : P2 (Agree.AtCell.Cells.nθ ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ ιc Hc mc Sc Smc Sc3 Smc3 Tlc Tlmc ιU HU mU SU SmU SU3 SmU3 TlU TlmU TlCU F21U embU cloU decU ιL HL mL SL SmL SL3 SmL3 TlL TlmL TlCL F21L embL cloL decL decc cov meet j B γ₂₃ cT cT' γᵀc cc cc2 cc3 γᵀU cU cU2 cU3 γᵀL cL cL2 cL3 DBU DBL Fc Fc-top Fc-tri P1 P2) (Agree.AtCell.Cells.triUθ ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ ιc Hc mc Sc Smc Sc3 Smc3 Tlc Tlmc ιU HU mU SU SmU SU3 SmU3 TlU TlmU TlCU F21U embU cloU decU ιL HL mL SL SmL SL3 SmL3 TlL TlmL TlCL F21L embL cloL decL decc cov meet j B γ₂₃ cT cT' γᵀc cc cc2 cc3 γᵀU cU cU2 cU3 γᵀL cL cL2 cL3 DBU DBL Fc Fc-top Fc-tri P1 P2) ≡ P1 (Agree.AtCell.Cells.nθ ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ ιc Hc mc Sc Smc Sc3 Smc3 Tlc Tlmc ιU HU mU SU SmU SU3 SmU3 TlU TlmU TlCU F21U embU cloU decU ιL HL mL SL SmL SL3 SmL3 TlL TlmL TlCL F21L embL cloL decL decc cov meet j B γ₂₃ cT cT' γᵀc cc cc2 cc3 γᵀU cU cU2 cU3 γᵀL cL cL2 cL3 DBU DBL Fc Fc-top Fc-tri P1 P2) (Agree.AtCell.Cells.triCθ ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ ιc Hc mc Sc Smc Sc3 Smc3 Tlc Tlmc ιU HU mU SU SmU SU3 SmU3 TlU TlmU TlCU F21U embU cloU decU ιL HL mL SL SmL SL3 SmL3 TlL TlmL TlCL F21L embL cloL decL decc cov meet j B γ₂₃ cT cT' γᵀc cc cc2 cc3 γᵀU cU cU2 cU3 γᵀL cL cL2 cL3 DBU DBL Fc Fc-top Fc-tri P1 P2)
      cohA = Shared.coh W Nw CR ev lamW εW isU isL LUw decUw QU QL ptU ptL TU TL evU evL extU extL Fθ F* offU Tc P1 P2 (Agree.AtCell.Cells.triCθ ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ ιc Hc mc Sc Smc Sc3 Smc3 Tlc Tlmc ιU HU mU SU SmU SU3 SmU3 TlU TlmU TlCU F21U embU cloU decU ιL HL mL SL SmL SL3 SmL3 TlL TlmL TlCL F21L embL cloL decL decc cov meet j B γ₂₃ cT cT' γᵀc cc cc2 cc3 γᵀU cU cU2 cU3 γᵀL cL cL2 cL3 DBU DBL Fc Fc-top Fc-tri P1 P2) (Agree.AtCell.Cells.triU* ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ ιc Hc mc Sc Smc Sc3 Smc3 Tlc Tlmc ιU HU mU SU SmU SU3 SmU3 TlU TlmU TlCU F21U embU cloU decU ιL HL mL SL SmL SL3 SmL3 TlL TlmL TlCL F21L embL cloL decL decc cov meet j B γ₂₃ cT cT' γᵀc cc cc2 cc3 γᵀU cU cU2 cU3 γᵀL cL cL2 cL3 DBU DBL Fc Fc-top Fc-tri P1 P2) (Agree.AtCell.Cells.triUθ ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ ιc Hc mc Sc Smc Sc3 Smc3 Tlc Tlmc ιU HU mU SU SmU SU3 SmU3 TlU TlmU TlCU F21U embU cloU decU ιL HL mL SL SmL SL3 SmL3 TlL TlmL TlCL F21L embL cloL decL decc cov meet j B γ₂₃ cT cT' γᵀc cc cc2 cc3 γᵀU cU cU2 cU3 γᵀL cL cL2 cL3 DBU DBL Fc Fc-top Fc-tri P1 P2) hypL
