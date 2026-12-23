{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- At one cell there is a naturality relation along T → T′ that fits the
-- triangles from c and from U at once, given two transfers of triangles.
--
-- Dividing the triangle T_c = (c, T, T′) determines the relation at the
-- words that start in c, and dividing T_U = (U, T, T′) determines it at
-- those that start in U.  Both have a say where a word starts in L.  There
-- the two agree, since quotients in the triangle T_L = (L, T, T′) are
-- unique.  The transfers P1 and P2, from T_c and T_U to T_L, are hypotheses
-- here; they come from uniqueness of completion on chains 1 and 2.
--
-- The cell has type ΠW j B, and the relation is N_θ along ι_θ : T → T′.  The
-- statement is generic over the three legs into T:
--
--   c   the data of NatTri only: Squares.Division's condition clo fails for
--       c ↪ T (the letter top → sec leaves the image), so T_c's division is
--       an input, of Div's shape (Fc: the quotients wherever T_c has them,
--       the given part `top` at the words whose root is outside c's image;
--       Fc-top; Fc-tri, the triangle);
--   U   Div's data (clo holds: nothing leaves sec or the lower objects);
--   L   Div's data (the lower objects only).
--
-- The hypotheses P1 and P2 are the third faces (L, T, T′) of the tetrahedra
-- (L, c, T, T′) and (L, U, T, T′):
--
--   P1 : T_c(n) → T_L(n),   P2 : T_U(n) → T_L(n)
--
-- over the given 1→2, 1→3 sides, for every 2→3 side n.  On objects: c's
-- image is decidable, every object outside it is in U's (cov), and an
-- object in both is in L's (meet).
--
-- The argument:
--
--   nθ     T_c's division, with the given part U's quotients (ptG):
--          T_c(nθ) is Fc-tri;
--   n*     U's division (Div.AtCell) with the given part nθ's readings;
--   eqL    nθ and n* agree at the L-rooted words: T_L(nθ) by P1, T_L(n*)
--          by P2, and the quotient in (L, T, T′) is unique (agreeL);
--   triUθ  T_U(nθ) by Div's lamT: at a U-word whose root is in c's image
--          the root is in L's and nθ = n* there (eqL); elsewhere nθ is
--          U's quotient (Fc-top);
--   agree3 Σ nθ. T_c(nθ) × T_U(nθ) × T_L(nθ), with T_L(nθ) = P1 nθ T_c(nθ):
--          the three context triangles that the next level extends.
------------------------------------------------------------------------

module Cayley.Comparison.Cube.Agreement.Agreement where

open import Cayley.Foundations.Prelude
open import Cayley.Instances.SimplexStructure using (Dec ; yes ; no)
open import Cayley.Correctness.Syntax.Base using (module Syntax ; module Interp)
open Syntax
open import Cayley.Correctness.Translation.Words using (ℕᵉ ; _▷W_ ; fstW ; ΠW)
open import Cayley.Comparison.Naturality.Relation using (module NatI)
open import Cayley.Comparison.Naturality.Triangles.Generic using (Tri)
open import Cayley.Comparison.Naturality.Triangles.Main using (module NatTri)
open import Cayley.Comparison.Naturality.Squares.IdentityTowers using (C13 ; D23)
open import Cayley.Comparison.Naturality.Squares.Division using (module Words ; module WordsN ; module Div)
open import Cayley.Comparison.Cube.Agreement.WordTriangles using (module LamN ; module Leg)

module Agree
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
  (meet : (x : Ob₂) → Σ Obc (λ y → ιc y ≡ x) → Σ ObU (λ y → ιU y ≡ x) → Σ ObL (λ y → ιL y ≡ x)) where

  module AtCell (j : ℕᵉ) {Γ : Con} (B : Ty (Γ ▷W j)) {γ₂ : Interp.⟦_⟧C H₂ m₂ Γ} {γ₃ : Interp.⟦_⟧C H₃ m₃ Γ}
                (γ₂₃ : NatI.⟦_⟧Cᴺ ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ Γ γ₂ γ₃)
                (cT : Interp.⟦_⟧T H₂ m₂ (ΠW j B) γ₂) (cT' : Interp.⟦_⟧T H₃ m₃ (ΠW j B) γ₃) where

    -- Words of T, T′ and their relations, and the 2→3 leaves.
    W₂ : Set
    W₂ = Words.Wd H₂ m₂ j γ₂

    W₃ : Set
    W₃ = Words.Wd H₃ m₃ j γ₃

    W₂₃ : W₂ → W₃ → Set
    W₂₃ = WordsN.WdN ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ j γ₂₃

    root : W₂ → Ob₂
    root = Words.root H₂ m₂ j γ₂

    N23 : (w₂ : W₂) (w₃ : W₃) → W₂₃ w₂ w₃ → Set
    N23 w₂ w₃ w₂₃ = NatI.⟦_⟧Tᴺ ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ B (WordsN.extN ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ j γ₂₃ w₂₃)
                      (Words.ev H₂ m₂ j B γ₂ cT w₂) (Words.ev H₃ m₃ j B γ₃ cT' w₃)

    -- Cell relations along θ, built from their readings.
    CR : Set
    CR = NatI.⟦_⟧Tᴺ ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ (ΠW j B) γ₂₃ cT cT'

    lamθ : ((w₂ : W₂) (w₃ : W₃) (w₂₃ : W₂₃ w₂ w₃) → N23 w₂ w₃ w₂₃) → CR
    lamθ = WordsN.lamN ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ j B γ₂₃ cT cT'

    -- The given part of T_c's division: at the words rooted outside c's image.
    TopC : Set
    TopC = (w₂ : W₂) (w₃ : W₃) (w₂₃ : W₂₃ w₂ w₃) → (Σ Obc (λ y → ιc y ≡ root w₂) → ⊥) → N23 w₂ w₃ w₂₃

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
      -- T_c's division (an input; Div's shape)
      (Fc : TopC → (w₂ : W₂) (w₃ : W₃) (w₂₃ : W₂₃ w₂ w₃) → N23 w₂ w₃ w₂₃)
      (Fc-top : (top : TopC) (w₂ : W₂) (w₃ : W₃) (w₂₃ : W₂₃ w₂ w₃) (nq : Σ Obc (λ y → ιc y ≡ root w₂) → ⊥)
              → Fc top w₂ w₃ w₂₃ ≡ top w₂ w₃ w₂₃ nq)
      (Fc-tri : (top : TopC) → NatTri.⟦_⟧Tᵀ ιc ι₂ Hc H₂ H₃ mc m₂ m₃ Sc Smc S₂ Sm₂ Sc3 Smc3 Tlc Tlmc (ΠW j B) γᵀc cc cT cT' cc2 (lamθ (Fc top)) cc3)
      -- the simplicial model: the faces (L, T, T′) of the tetrahedra, by face
      -- transfer
      (P1 : (n : CR) → NatTri.⟦_⟧Tᵀ ιc ι₂ Hc H₂ H₃ mc m₂ m₃ Sc Smc S₂ Sm₂ Sc3 Smc3 Tlc Tlmc (ΠW j B) γᵀc cc cT cT' cc2 n cc3 → NatTri.⟦_⟧Tᵀ ιL ι₂ HL H₂ H₃ mL m₂ m₃ SL SmL S₂ Sm₂ SL3 SmL3 TlL TlmL (ΠW j B) γᵀL cL cT cT' cL2 n cL3)
      (P2 : (n : CR) → NatTri.⟦_⟧Tᵀ ιU ι₂ HU H₂ H₃ mU m₂ m₃ SU SmU S₂ Sm₂ SU3 SmU3 TlU TlmU (ΠW j B) γᵀU cU cT cT' cU2 n cU3 → NatTri.⟦_⟧Tᵀ ιL ι₂ HL H₂ H₃ mL m₂ m₃ SL SmL S₂ Sm₂ SL3 SmL3 TlL TlmL (ΠW j B) γᵀL cL cT cT' cL2 n cL3) where

      -- U's quotient at a U-rooted word.
      ptU : (w₂ : W₂) (w₃ : W₃) (w₂₃ : W₂₃ w₂ w₃) → Σ ObU (λ y → ιU y ≡ root w₂) → _
      ptU = Leg.ptG ιU ι₂ HU H₂ H₃ mU m₂ m₃ SU SmU S₂ Sm₂ SU3 SmU3 TlU TlmU TlCU F21U embU cloU decU j B γᵀU DBU cU cT cT' cU2 cU3

      -- N_θ: T_c's division with U's quotients as the given part.
      topθ : TopC
      topθ w₂ w₃ w₂₃ nq = fst (fst (ptU w₂ w₃ w₂₃ (cov (root w₂) nq)))

      Fθ : (w₂ : W₂) (w₃ : W₃) (w₂₃ : W₂₃ w₂ w₃) → N23 w₂ w₃ w₂₃
      Fθ = Fc topθ

      nθ : CR
      nθ = lamθ Fθ

      triCθ : NatTri.⟦_⟧Tᵀ ιc ι₂ Hc H₂ H₃ mc m₂ m₃ Sc Smc S₂ Sm₂ Sc3 Smc3 Tlc Tlmc (ΠW j B) γᵀc cc cT cT' cc2 nθ cc3
      triCθ = Fc-tri topθ

      -- n*: U's division, with nθ's readings as the given part.
      topU : (w₂ : W₂) (w₃ : W₃) (w₂₃ : W₂₃ w₂ w₃) → (Σ ObU (λ y → ιU y ≡ root w₂) → ⊥) → N23 w₂ w₃ w₂₃
      topU w₂ w₃ w₂₃ _ = Fθ w₂ w₃ w₂₃

      F* : (w₂ : W₂) (w₃ : W₃) (w₂₃ : W₂₃ w₂ w₃) → N23 w₂ w₃ w₂₃
      F* = Div.AtCell.F₂₃ ιU ι₂ HU H₂ H₃ mU m₂ m₃ SU SmU S₂ Sm₂ SU3 SmU3 TlU TlmU TlCU F21U embU cloU decU γᵀU j B DBU cU cT cT' cU2 cU3 topU

      n* : CR
      n* = lamθ F*

      triU* : NatTri.⟦_⟧Tᵀ ιU ι₂ HU H₂ H₃ mU m₂ m₃ SU SmU S₂ Sm₂ SU3 SmU3 TlU TlmU (ΠW j B) γᵀU cU cT cT' cU2 n* cU3
      triU* = Div.AtCell.cᵀ ιU ι₂ HU H₂ H₃ mU m₂ m₃ SU SmU S₂ Sm₂ SU3 SmU3 TlU TlmU TlCU F21U embU cloU decU γᵀU j B DBU cU cT cT' cU2 cU3 topU

      -- nθ and n* agree at the L-rooted words: both are quotients of
      -- (L, T, T′) there.
      eqL : (w₂ : W₂) (w₃ : W₃) (w₂₃ : W₂₃ w₂ w₃) → Σ ObL (λ y → ιL y ≡ root w₂) → Fθ w₂ w₃ w₂₃ ≡ F* w₂ w₃ w₂₃
      eqL w₂ w₃ w₂₃ q =
          sym (LamN.evN-lamN ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ j B γ₂₃ cT cT' Fθ w₂ w₃ w₂₃)
        ∙ Leg.agreeL ιL ι₂ HL H₂ H₃ mL m₂ m₃ SL SmL S₂ Sm₂ SL3 SmL3 TlL TlmL TlCL F21L embL cloL decL j B γᵀL DBL cL cT cT' cL2 cL3 nθ n* (P1 nθ triCθ) (P2 n* triU*) w₂ w₃ w₂₃ q
        ∙ LamN.evN-lamN ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ j B γ₂₃ cT cT' F* w₂ w₃ w₂₃

      -- T_U at nθ, word by word.
      QU : (w₂ : W₂) (w₃ : W₃) (w₂₃ : W₂₃ w₂ w₃) → N23 w₂ w₃ w₂₃
         → Div.Cpl ιU ι₂ HU H₂ H₃ mU m₂ m₃ SU SmU S₂ Sm₂ SU3 SmU3 TlU TlmU TlCU F21U embU cloU decU γᵀU j w₂ w₃ w₂₃ → Set
      QU = Leg.QG ιU ι₂ HU H₂ H₃ mU m₂ m₃ SU SmU S₂ Sm₂ SU3 SmU3 TlU TlmU TlCU F21U embU cloU decU j B γᵀU DBU cU cT cT' cU2 cU3

      GU : (w₁ : Words.Wd HU mU j γU) (w₂ : W₂) (w₃ : W₃) (w₁₂ : WordsN.WdN ιU HU H₂ mU m₂ SU SmU j γU2 w₁ w₂)
           (w₂₃ : W₂₃ w₂ w₃) (w₁₃ : WordsN.WdN (λ a → ι₂ (ιU a)) HU H₃ mU m₃ SU3 SmU3 j γU3 w₁ w₃)
           (wᵀ : Div.WdT ιU ι₂ HU H₂ H₃ mU m₂ m₃ SU SmU S₂ Sm₂ SU3 SmU3 TlU TlmU TlCU F21U embU cloU decU j γᵀU w₁ w₂ w₃ w₁₂ w₂₃ w₁₃)
         → QU w₂ w₃ w₂₃ (Fθ w₂ w₃ w₂₃) (w₁ , w₁₂ , w₁₃ , wᵀ)
      GU w₁ w₂ w₃ w₁₂ w₂₃ w₁₃ wᵀ = g (decc (root w₂))
        where
          cp : Div.Cpl ιU ι₂ HU H₂ H₃ mU m₂ m₃ SU SmU S₂ Sm₂ SU3 SmU3 TlU TlmU TlCU F21U embU cloU decU γᵀU j w₂ w₃ w₂₃
          cp = w₁ , w₁₂ , w₁₃ , wᵀ

          qU : Σ ObU (λ y → ιU y ≡ root w₂)
          qU = Words.root HU mU j γU w₁ , NatI.⟦_⟧oᴺ ιU HU H₂ mU m₂ SU SmU (fstW j) (WordsN.extN ιU HU H₂ mU m₂ SU SmU j γU2 w₁₂)

          g : Dec (Σ Obc (λ y → ιc y ≡ root w₂)) → QU w₂ w₃ w₂₃ (Fθ w₂ w₃ w₂₃) cp
          g (yes qc) =
            tr (λ r → QU w₂ w₃ w₂₃ r cp) (sym (eqL w₂ w₃ w₂₃ (meet (root w₂) qc qU)))
               (Div.AtCell.triPick ιU ι₂ HU H₂ H₃ mU m₂ m₃ SU SmU S₂ Sm₂ SU3 SmU3 TlU TlmU TlCU F21U embU cloU decU γᵀU j B DBU cU cT cT' cU2 cU3 topU w₁ w₂ w₃ w₁₂ w₂₃ w₁₃ wᵀ (decU (root w₂)))
          g (no nq) =
            tr (λ r → QU w₂ w₃ w₂₃ r cp) (sym (Fc-top topθ w₂ w₃ w₂₃ nq))
               (snd (fst (ptU w₂ w₃ w₂₃ (cov (root w₂) nq))) cp)

      triUθ : NatTri.⟦_⟧Tᵀ ιU ι₂ HU H₂ H₃ mU m₂ m₃ SU SmU S₂ Sm₂ SU3 SmU3 TlU TlmU (ΠW j B) γᵀU cU cT cT' cU2 nθ cU3
      triUθ = Div.lamT ιU ι₂ HU H₂ H₃ mU m₂ m₃ SU SmU S₂ Sm₂ SU3 SmU3 TlU TlmU TlCU F21U embU cloU decU j B γᵀU cU cT cT' cU2 cU3 Fθ GU

      -- With (L, T, T′) too: the three context triangles the next level
      -- extends (T_L by the face transfer P1).
      agree3 : Σ CR (λ n → NatTri.⟦_⟧Tᵀ ιc ι₂ Hc H₂ H₃ mc m₂ m₃ Sc Smc S₂ Sm₂ Sc3 Smc3 Tlc Tlmc (ΠW j B) γᵀc cc cT cT' cc2 n cc3
                         × (NatTri.⟦_⟧Tᵀ ιU ι₂ HU H₂ H₃ mU m₂ m₃ SU SmU S₂ Sm₂ SU3 SmU3 TlU TlmU (ΠW j B) γᵀU cU cT cT' cU2 n cU3
                         × NatTri.⟦_⟧Tᵀ ιL ι₂ HL H₂ H₃ mL m₂ m₃ SL SmL S₂ Sm₂ SL3 SmL3 TlL TlmL (ΠW j B) γᵀL cL cT cT' cL2 n cL3))
      agree3 = nθ , triCθ , triUθ , P1 nθ triCθ
