{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- The map ι_θ from the model at a face to the big cone is an equivalence on
-- the letters that do not end in the second object.
--
-- This is enough to relate the bodies of the cells considered here, since a
-- body involves the letters of only one hom-type.
--
-- Naturality.IdentityTowers.NatTw needs the letter relation to be the graph
-- of an equivalence at every hom-type.  ι_θ is not one at (top, sec): T has
-- one letter there, T′ one for every face θ′ with label x_θ.  But a tower t
-- : Tw r A has exactly one hom-type, at its base (twHom c d, c the root),
-- with Id-types and conversions above it, so NTw only ever uses the letter
-- equivalence at the base hom's two objects:
--
--   NatTwP.BaseP t γ₁   P at the base hom's objects of t at γ₁;
--   NatTwP.NTwP t γᴺ b  NatTw's NTw from b : BaseP t γ₁ (the same
--                       induction; the hypothesis passes through Id and
--                       conversions unchanged).
--
-- At ι_θ (Sp.AtD.AtL, Setup.FaceEvaluation's parameters):
--
--   NotSec b       the target is not sec;
--   eHθE a b nb    eHθ is an equivalence when the target is not sec: into
--                  the top both sides are empty (RestParts.FaceInstance's
--                  noInθ, nIT); top → lower is SecondPeel.BigConeGlue's
--                  topE; sec → lower and lower → lower are the identity on
--                  the nose;
--   cHθ            Sθ is eHθ's graph by definition (≃-refl);
--   NTwθ           NatTwP.NTwP at these.
--
-- At the words of the cube tower's Top2 leaves (root top, second object
-- sec) the base hom is (top, end) with the end lower, so BaseP holds.
------------------------------------------------------------------------

module Cayley.Comparison.Cube.Tower.Step04 where

open import Cayley.Foundations.Prelude
open import Cayley.Correctness.Syntax.Base using (module Syntax ; module Interp)
open Syntax
open import Cayley.Correctness.Translation.CellShapes using (Tw ; twHom ; twId ; twConv)
open import Cayley.Comparison.Naturality.Relation using (module NatI)
open import Cayley.Comparison.Naturality.IdentityTowers using (module IdTw2 ; convE2)
open import Cayley.Instances.SemiSimplicialTypes using (_<_ ; fzero ; fsuc ; Δ₊)
open import Cayley.Comparison.CayleySide.TruncatedData using (Ob)
open import Cayley.Correctness.Translation.Words using (ℕᵉ)
import Cayley.Comparison.CayleySide.TruncatedTypes as SL
import Cayley.Recursion.Step as RCo
import Cayley.Comparison.Assembly.ConePeeling as ConePeeling
import Cayley.Comparison.Assembly.ConeGraphs as ConeGraphs
import Cayley.Comparison.Naturality.RestParts.FaceInstance as HTI
import Cayley.Comparison.Naturality.SecondPeel.BigConeGlue as SqH
import Cayley.Comparison.Cube.Setup.FaceEvaluation as CQTh

------------------------------------------------------------------------
-- Generic: NatTw with the letter equivalence at the base hom only.

module NatTwP {Ob' Ob : Set} (ι : Ob' → Ob) (H' : Ob' → Ob' → Set) (H : Ob → Ob → Set)
              (m' : (a b c : Ob') → H' b c → H' a b → H' a c) (m : (a b c : Ob) → H b c → H a b → H a c)
              (S : (a b : Ob') → H' a b → H (ι a) (ι b) → Set)
              (Sm : (a b c : Ob') {g' : H' b c} {g : H (ι b) (ι c)} {f' : H' a b} {f : H (ι a) (ι b)}
                  → S b c g' g → S a b f' f → S a c (m' a b c g' f') (m (ι a) (ι b) (ι c) g f))
              (P : Ob' → Ob' → Set)
              (eH : (a b : Ob') → P a b → H' a b ≃ H (ι a) (ι b))
              (cH : (a b : Ob') (pb : P a b) (u' : H' a b) (u : H (ι a) (ι b)) → S a b u' u ≃ (fst (eH a b pb) u' ≡ u)) where

  open NatI ι H' H m' m S Sm

  homE' : {x₁ y₁ : Ob'} {x₂ y₂ : Ob} (px : ι x₁ ≡ x₂) (py : ι y₁ ≡ y₂) → P x₁ y₁ → H' x₁ y₁ ≃ H x₂ y₂
  homE' refl refl pb = eH _ _ pb

  homC' : {x₁ y₁ : Ob'} {x₂ y₂ : Ob} (px : ι x₁ ≡ x₂) (py : ι y₁ ≡ y₂) (pb : P x₁ y₁) (u' : H' x₁ y₁) (u : H x₂ y₂)
        → homN px py u' u ≃ (fst (homE' px py pb) u' ≡ u)
  homC' refl refl pb = cH _ _ pb

  -- P at the base hom of a tower.
  BaseP : {Γ : Con} {r : Obj Γ} {A : Ty Γ} → Tw r A → I₁.⟦ Γ ⟧C → Set
  BaseP (twHom c d _) γ₁ = P (I₁.⟦ c ⟧o γ₁) (I₁.⟦ d ⟧o γ₁)
  BaseP (twId t s u)  γ₁ = BaseP t γ₁
  BaseP (twConv e t)  γ₁ = BaseP t γ₁

  NTwP : {Γ : Con} {r : Obj Γ} {A : Ty Γ} (t : Tw r A) {γ₁ : I₁.⟦ Γ ⟧C} {γ₂ : I₂.⟦ Γ ⟧C} (γᴺ : ⟦ Γ ⟧Cᴺ γ₁ γ₂)
       → BaseP t γ₁
       → Σ (I₁.⟦ A ⟧T γ₁ ≃ I₂.⟦ A ⟧T γ₂)
           (λ e → (a₁ : I₁.⟦ A ⟧T γ₁) (a₂ : I₂.⟦ A ⟧T γ₂) → ⟦ A ⟧Tᴺ γᴺ a₁ a₂ ≃ (fst e a₁ ≡ a₂))
  NTwP (twHom c d _) γᴺ pb = homE' (⟦ c ⟧oᴺ γᴺ) (⟦ d ⟧oᴺ γᴺ) pb , homC' (⟦ c ⟧oᴺ γᴺ) (⟦ d ⟧oᴺ γᴺ) pb
  NTwP (twId {A} t s u) γᴺ pb =
      IdTw2.IdE2 (⟦ A ⟧Tᴺ γᴺ) (fst (NTwP t γᴺ pb)) (snd (NTwP t γᴺ pb)) (⟦ s ⟧tᴺ γᴺ) (⟦ u ⟧tᴺ γᴺ)
    , IdTw2.IdC2 (⟦ A ⟧Tᴺ γᴺ) (fst (NTwP t γᴺ pb)) (snd (NTwP t γᴺ pb)) (⟦ s ⟧tᴺ γᴺ) (⟦ u ⟧tᴺ γᴺ)
  NTwP {Γ} (twConv {A} {A'} e t) {γ₁} {γ₂} γᴺ pb =
    convE2 {Xᵣ = ⟦ Γ ⟧Cᴺ} I₁.⟦ e ⟧≈ I₂.⟦ e ⟧≈ {RA = λ x₁ x₂ xᵣ → ⟦ A ⟧Tᴺ {γ₁ = x₁} {x₂} xᵣ}
           {RB = λ x₁ x₂ xᵣ → ⟦ A' ⟧Tᴺ {γ₁ = x₁} {x₂} xᵣ} ⟦ e ⟧≈ᴺ γ₁ γ₂ γᴺ (fst (NTwP t γᴺ pb)) (snd (NTwP t γᴺ pb))

------------------------------------------------------------------------
-- At ι_θ.

module Sp (k : ℕᵉ) where

  open ConePeeling k using (M)

  module AtD (n : ℕ) (hn' : suc M < n) (X' : Ob (suc M) → Set)
    (F' : (a b : Ob (suc M)) → SL.Δ≤ (suc M) a b → RCo.Fam (Ob (suc M)) (λ a _ → X' a) a b)
    (φ' : (a b c : Ob (suc M)) (g : SL.Δ≤ (suc M) b c) (f : SL.Δ≤ (suc M) a b)
        → F' a c (SL.Δ≤-comp (suc M) a b c g f)
        ≡ RCo.famcomp (Ob (suc M)) (λ a _ → X' a) a b c (F' b c g) (F' a b f))
    (hM : M < suc M) where

    module AtL (t : ConePeeling.AtData.Sm.Ftop k n hn' X' F' φ' hM)
               (p : ConePeeling.AtData.Sm.φtop k n hn' X' F' φ' hM t)
               (w : (θ : Δ₊ (suc M) n) → Σ (X' fzero) (ConePeeling.AtData.Qθ k n hn' X' F' φ' hM θ t))
               (θ : Δ₊ (suc M) n)
               (nIc : (a : Ob (suc M)) → ConeGraphs.Gr M n a fzero → ⊥)
               (nIU : (a : Ob (suc M)) → ConeGraphs.Gr M (suc M) a fzero → ⊥)
               (nIT : (a : Ob (suc (suc M))) → ConeGraphs.Gr (suc M) n a fzero → ⊥) where

      -- Setup.FaceEvaluation's names (references).
      ObT : Set
      ObT = CQTh.Sp.AtD.AtL.ObT k n hn' X' F' φ' hM t p w θ nIc nIU nIT

      ObT' : Set
      ObT' = CQTh.Sp.AtD.AtL.ObT' k n hn' X' F' φ' hM t p w θ nIc nIU nIT

      HT : ObT → ObT → Set
      HT = CQTh.Sp.AtD.AtL.HT k n hn' X' F' φ' hM t p w θ nIc nIU nIT

      HT' : ObT' → ObT' → Set
      HT' = CQTh.Sp.AtD.AtL.HT' k n hn' X' F' φ' hM t p w θ nIc nIU nIT

      mT : (a b c : ObT) → HT b c → HT a b → HT a c
      mT = CQTh.Sp.AtD.AtL.mT k n hn' X' F' φ' hM t p w θ nIc nIU nIT

      mT' : (a b c : ObT') → HT' b c → HT' a b → HT' a c
      mT' = CQTh.Sp.AtD.AtL.mT' k n hn' X' F' φ' hM t p w θ nIc nIU nIT

      ιθ : ObT → ObT'
      ιθ = CQTh.Sp.AtD.AtL.ιθ k n hn' X' F' φ' hM t p w θ nIc nIU nIT

      eHθ : (x y : ObT) → HT x y → HT' (ιθ x) (ιθ y)
      eHθ = CQTh.Sp.AtD.AtL.eHθ k n hn' X' F' φ' hM t p w θ nIc nIU nIT

      Sθ : (a b : ObT) → HT a b → HT' (ιθ a) (ιθ b) → Set
      Sθ = CQTh.Sp.AtD.AtL.Sθ k n hn' X' F' φ' hM t p w θ nIc nIU nIT

      Smθ : (a b c : ObT) {g' : HT b c} {g : HT' (ιθ b) (ιθ c)} {f' : HT a b} {f : HT' (ιθ a) (ιθ b)}
          → Sθ b c g' g → Sθ a b f' f → Sθ a c (mT a b c g' f') (mT' (ιθ a) (ιθ b) (ιθ c) g f)
      Smθ = CQTh.Sp.AtD.AtL.Smθ k n hn' X' F' φ' hM t p w θ nIc nIU nIT

      ----------------------------------------------------------------
      -- eHθ is an equivalence away from the targets over sec.

      NotSec : ObT → Set
      NotSec (fzero , u)         = ⊤
      NotSec (fsuc fzero , u)    = ⊥
      NotSec (fsuc (fsuc b) , v) = ⊤

      Pθ : ObT → ObT → Set
      Pθ a b = NotSec b

      private
        idEq : {A : Set} → isEquiv (λ (a : A) → a)
        idEq = qinv→isEquiv (λ a → a) (λ _ → refl) (λ _ → refl)

      isEqθ : (a b : ObT) → Pθ a b → isEquiv (eHθ a b)
      isEqθ a (fzero , u') nb =
        qinv→isEquiv (λ h' → ⊥-elim (nIT (fst (ιθ a)) (fst h')))
                     (λ h → ⊥-elim (HTI.Sp.AtD.AtTh.noInθ k n hn' X' F' φ' hM t p θ
                                      (CQTh.Sp.AtD.AtL.tz k n hn' X' F' φ' hM t p w θ nIc nIU nIT)
                                      (CQTh.Sp.AtD.AtL.pz k n hn' X' F' φ' hM t p w θ nIc nIU nIT)
                                      (snd (w θ)) (fst a) (fst h)))
                     (λ h' → ⊥-elim (nIT (fst (ιθ a)) (fst h')))
      isEqθ a (fsuc fzero , u') ()
      isEqθ (fzero , u)         (fsuc (fsuc b) , v) nb = snd (SqH.Sp.AtD.AtL.topE k n hn' X' F' φ' hM t p w nIc nIT b u v)
      isEqθ (fsuc fzero , u)    (fsuc (fsuc b) , v) nb = idEq
      isEqθ (fsuc (fsuc a) , u) (fsuc (fsuc b) , v) nb = idEq

      eHθE : (a b : ObT) → Pθ a b → HT a b ≃ HT' (ιθ a) (ιθ b)
      eHθE a b nb = eHθ a b , isEqθ a b nb

      cHθ : (a b : ObT) (nb : Pθ a b) (u' : HT a b) (u : HT' (ιθ a) (ιθ b)) → Sθ a b u' u ≃ (fst (eHθE a b nb) u' ≡ u)
      cHθ a b nb u' u = ≃-refl

      ----------------------------------------------------------------
      -- NatTw along ι_θ, at towers whose base hom does not end at sec.

      BasePθ : {Γ : Con} {r : Obj Γ} {A : Ty Γ} → Tw r A → Interp.⟦_⟧C HT mT Γ → Set
      BasePθ = NatTwP.BaseP ιθ HT HT' mT mT' Sθ Smθ Pθ eHθE cHθ

      NTwθ : {Γ : Con} {r : Obj Γ} {A : Ty Γ} (t' : Tw r A) {γ₁ : Interp.⟦_⟧C HT mT Γ} {γ₂ : Interp.⟦_⟧C HT' mT' Γ}
             (γᴺ : NatI.⟦_⟧Cᴺ ιθ HT HT' mT mT' Sθ Smθ Γ γ₁ γ₂)
           → BasePθ t' γ₁
           → Σ (Interp.⟦_⟧T HT mT A γ₁ ≃ Interp.⟦_⟧T HT' mT' A γ₂)
               (λ e → (a₁ : Interp.⟦_⟧T HT mT A γ₁) (a₂ : Interp.⟦_⟧T HT' mT' A γ₂)
                    → NatI.⟦_⟧Tᴺ ιθ HT HT' mT mT' Sθ Smθ A γᴺ a₁ a₂ ≃ (fst e a₁ ≡ a₂))
      NTwθ = NatTwP.NTwP ιθ HT HT' mT mT' Sθ Smθ Pθ eHθE cHθ
