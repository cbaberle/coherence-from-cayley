{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- The agreement at one cell, with the division of the triangle (c, T, T′)
-- carried out instead of assumed.
--
--   Fc, Fc-top, Fc-tri   Division.DivC.AtCell's F₂₃, F₂₃-top, cᵀ, given to
--                        Agreement.Agree.AtCell.Cells as they stand;
--   agree3C              Cells.agree3: N_θ with T_c, T_U and T_L.
--
-- The data are those of Agreement.Agree and, for the leg c, what
-- Division.DivC needs besides (TlCc, F21c, embc; Agree's decc is DivC's
-- dec), and at the cell the quotients DBc at the body and the leaves top2 at
-- the words that leave c.
------------------------------------------------------------------------

module Cayley.Comparison.Cube.Agreement.AgreementDivided where

open import Cayley.Foundations.Prelude
open import Cayley.Instances.SimplexStructure using (Dec)
open import Cayley.Correctness.Syntax.Base using (module Syntax ; module Interp)
open Syntax
open import Cayley.Correctness.Translation.Words using (ℕᵉ ; _▷W_ ; ΠW)
open import Cayley.Comparison.Naturality.Relation using (module NatI)
open import Cayley.Comparison.Naturality.Triangles.Generic using (Tri)
open import Cayley.Comparison.Naturality.Triangles.Main using (module NatTri)
open import Cayley.Comparison.Naturality.Squares.IdentityTowers using (C13 ; D23)
open import Cayley.Comparison.Naturality.Squares.Division using (module Words ; module WordsN)
open import Cayley.Comparison.Cube.Agreement.Agreement using (module Agree)
open import Cayley.Comparison.Cube.Agreement.Division using (module AllW ; module DivC)

module AgreeC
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
  -- leg c: DivC's data besides Agree's
  (TlCc : (a b : Obc) → C13 (Tlc a b))
  (F21c : (a b : Obc) (u₂ : H₂ (ιc a) (ιc b)) → isContr (Σ (Hc a b) (λ u₁ → Sc a b u₁ u₂)))
  (embc : (x₂ : Ob₂) → isProp (Σ Obc (λ x₁ → ιc x₁ ≡ x₂))) where

  module AtCell (j : ℕᵉ) {Γ : Con} (B : Ty (Γ ▷W j)) {γ₂ : Interp.⟦_⟧C H₂ m₂ Γ} {γ₃ : Interp.⟦_⟧C H₃ m₃ Γ}
                (γ₂₃ : NatI.⟦_⟧Cᴺ ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ Γ γ₂ γ₃)
                (cT : Interp.⟦_⟧T H₂ m₂ (ΠW j B) γ₂) (cT' : Interp.⟦_⟧T H₃ m₃ (ΠW j B) γ₃) where

    CR : Set
    CR = NatI.⟦_⟧Tᴺ ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ (ΠW j B) γ₂₃ cT cT'

    N23 : (w₂ : Words.Wd H₂ m₂ j γ₂) (w₃ : Words.Wd H₃ m₃ j γ₃) → WordsN.WdN ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ j γ₂₃ w₂ w₃ → Set
    N23 w₂ w₃ w₂₃ = NatI.⟦_⟧Tᴺ ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ B (WordsN.extN ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ j γ₂₃ w₂₃)
                      (Words.ev H₂ m₂ j B γ₂ cT w₂) (Words.ev H₃ m₃ j B γ₃ cT' w₃)

    -- The Top2 leaves: root in c's image, some object outside it.
    Top2 : Set
    Top2 = (w₂ : Words.Wd H₂ m₂ j γ₂) (w₃ : Words.Wd H₃ m₃ j γ₃) (w₂₃ : WordsN.WdN ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ j γ₂₃ w₂ w₃)
         → Σ Obc (λ y → ιc y ≡ Words.root H₂ m₂ j γ₂ w₂) → (AllW.AllIm ιc H₂ m₂ j γ₂ w₂ → ⊥) → N23 w₂ w₃ w₂₃

    module Cells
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
      (DBc : {δ₁ : Interp.⟦_⟧C Hc mc (Γ ▷W j)} {δ₂ : Interp.⟦_⟧C H₂ m₂ (Γ ▷W j)} {δ₃ : Interp.⟦_⟧C H₃ m₃ (Γ ▷W j)}
             {δ₁₂ : NatI.⟦_⟧Cᴺ ιc Hc H₂ mc m₂ Sc Smc (Γ ▷W j) δ₁ δ₂}
             {δ₂₃ : NatI.⟦_⟧Cᴺ ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ (Γ ▷W j) δ₂ δ₃}
             {δ₁₃ : NatI.⟦_⟧Cᴺ (λ a → ι₂ (ιc a)) Hc H₃ mc m₃ Sc3 Smc3 (Γ ▷W j) δ₁ δ₃}
             (δᵀ : NatTri.⟦_⟧Cᵀ ιc ι₂ Hc H₂ H₃ mc m₂ m₃ Sc Smc S₂ Sm₂ Sc3 Smc3 Tlc Tlmc (Γ ▷W j) δ₁ δ₂ δ₃ δ₁₂ δ₂₃ δ₁₃)
           → D23 (NatTri.⟦_⟧Tᵀ ιc ι₂ Hc H₂ H₃ mc m₂ m₃ Sc Smc S₂ Sm₂ Sc3 Smc3 Tlc Tlmc B δᵀ))
      -- the Top2 words: root in c's image, some object outside it
      (top2 : Top2)
      -- the simplicial model: the faces (L, T, T′) of the tetrahedra, by face
      -- transfer
      (P1 : (n : CR) → NatTri.⟦_⟧Tᵀ ιc ι₂ Hc H₂ H₃ mc m₂ m₃ Sc Smc S₂ Sm₂ Sc3 Smc3 Tlc Tlmc (ΠW j B) γᵀc cc cT cT' cc2 n cc3 → NatTri.⟦_⟧Tᵀ ιL ι₂ HL H₂ H₃ mL m₂ m₃ SL SmL S₂ Sm₂ SL3 SmL3 TlL TlmL (ΠW j B) γᵀL cL cT cT' cL2 n cL3)
      (P2 : (n : CR) → NatTri.⟦_⟧Tᵀ ιU ι₂ HU H₂ H₃ mU m₂ m₃ SU SmU S₂ Sm₂ SU3 SmU3 TlU TlmU (ΠW j B) γᵀU cU cT cT' cU2 n cU3 → NatTri.⟦_⟧Tᵀ ιL ι₂ HL H₂ H₃ mL m₂ m₃ SL SmL S₂ Sm₂ SL3 SmL3 TlL TlmL (ΠW j B) γᵀL cL cT cT' cL2 n cL3) where

      Fc = DivC.AtCell.F₂₃ ιc ι₂ Hc H₂ H₃ mc m₂ m₃ Sc Smc S₂ Sm₂ Sc3 Smc3 Tlc Tlmc TlCc F21c embc decc γᵀc j B DBc cc cT cT' cc2 cc3 top2

      Fc-top = DivC.AtCell.F₂₃-top ιc ι₂ Hc H₂ H₃ mc m₂ m₃ Sc Smc S₂ Sm₂ Sc3 Smc3 Tlc Tlmc TlCc F21c embc decc γᵀc j B DBc cc cT cT' cc2 cc3 top2

      Fc-tri = DivC.AtCell.cᵀ ιc ι₂ Hc H₂ H₃ mc m₂ m₃ Sc Smc S₂ Sm₂ Sc3 Smc3 Tlc Tlmc TlCc F21c embc decc γᵀc j B DBc cc cT cT' cc2 cc3 top2

      agree3C = Agree.AtCell.Cells.agree3 ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ ιc Hc mc Sc Smc Sc3 Smc3 Tlc Tlmc ιU HU mU SU SmU SU3 SmU3 TlU TlmU TlCU F21U embU cloU decU ιL HL mL SL SmL SL3 SmL3 TlL TlmL TlCL F21L embL cloL decL decc cov meet j B γ₂₃ cT cT' γᵀc cc cc2 cc3 γᵀU cU cU2 cU3 γᵀL cL cL2 cL3 DBU DBL Fc Fc-top Fc-tri P1 P2
