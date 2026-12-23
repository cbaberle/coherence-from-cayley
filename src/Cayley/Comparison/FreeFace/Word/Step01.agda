{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- Points of a context in all four readings of the language at once, and how
-- data are carried from one point to another.
--
-- At a model (H, m, Q, F, φ):
--
--   Pt Γ, ⟦ σ ⟧P   a point of Γ in the four readings (I₁, I₂, the
--                  relational one, Ω), and a substitution read at it;
--   ≈sP            a conversion of substitutions, read at a point: an
--                  outer equality of the four readings at once;
--   packP          an outer equality of points from its components;
--   WP, ,oP        the canonical word (Generic.Step01) over a point, and a
--                  point with a root;
--   liftP, swP     Generic.Step03's readings of liftW and sw, packed;
--   GL.out         the transport of Support.FreeFaceProperty's Lift from a
--                  point δc to a point δa, with the free face's point moved
--                  along an outer equality of pointwise cells and read back
--                  through CmpTw (generic in the type: done here so that no
--                  transport over an instance's Lift is checked).
------------------------------------------------------------------------

module Cayley.Comparison.FreeFace.Word.Step01 where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences using (trE)
open import Cayley.Correctness.Syntax.Base using (module Syntax ; _≡ᶠ_ ; reflᶠ ; coeᶠ ; apᶠ ; trᶠ)
open Syntax
open import Cayley.Correctness.Translation.Words using (ℕᵉ ; suc ; _▷W_ ; fstW ; ΠW ; liftW)
open import Cayley.Correctness.Translation.CellShapes using (Tw)
open import Cayley.Correctness.Translation.Translation using (𝒞C ; 𝒞T ; 𝒞p)
open import Cayley.Correctness.Syntax.RelationalModel using (module RelModel ; coeS)
open import Cayley.Correctness.Evaluation.StrictLifts using (coeSΩ)
open import Cayley.Correctness.Evaluation.Generic using (_≅ᶠ_ ; hᶠ)
import Cayley.Recursion.Step as RCo
open import Cayley.Comparison.CayleySide.PointwiseGeneric using (module Pointwise)
open import Cayley.Comparison.Support.FreeFaceProperty using (module FF)
open import Cayley.Comparison.FreeFace.Generic.Step01 using (module Wd)
open import Cayley.Comparison.FreeFace.Generic.Step03 using (module Rd)
open import Cayley.Comparison.Support.CanonicalSubstitution using (sw)
import Cayley.Comparison.FreeFace.Generic.Step02 as SourceWords
open import Cayley.Correctness.Translation.Tower using (Lvl ; module Lvl ; module Next)

module KPt {Ob : Set} (H : Ob → Ob → Set) (m : (a b c : Ob) → H b c → H a b → H a c)
           (Q : Ob → ⊤ → Set)
           (F : (a b : Ob) → H a b → RCo.Fam Ob Q a b)
           (φ : (a b c : Ob) (g : H b c) (f : H a b)
              → F a c (m a b c g f) ≡ RCo.famcomp Ob Q a b c (F b c g) (F a b f)) where

  open RelModel H (RCo.Fam Ob Q) m (RCo.famcomp Ob Q) F φ
  open Pointwise H m Q F φ using (module Ω ; PtTw ; CmpTw ; Cmp)
  open Ω using (ΩC ; ΩT ; ΩS ; Ωt ; Ω≈s)
  open FF H m Q F φ using (Lift)
  module FG = SourceWords.FF H m Q F φ
  open Wd H m Q F φ using (Wrd)
  module WA = Wd.At H m Q F φ

  ----------------------------------------------------------------------
  -- Points in the four readings.

  record Pt (Γ : Con) : Set where
    constructor mkP
    field
      p₁ : I₁.⟦ Γ ⟧C
      p₂ : I₂.⟦ Γ ⟧C
      pᵣ : ⟦ Γ ⟧Cᴿ p₁ p₂
      pω : ΩC Γ p₂
  open Pt public

  ⟦_⟧P : {Δ Γ : Con} → Sub Δ Γ → Pt Δ → Pt Γ
  ⟦ σ ⟧P p = mkP (I₁.⟦ σ ⟧S (p₁ p)) (I₂.⟦ σ ⟧S (p₂ p)) (⟦ σ ⟧Sᴿ (pᵣ p)) (ΩS σ (pω p))

  -- A conversion, read at a point.
  ≈sP : {Δ Γ : Con} {σ τ : Sub Δ Γ} → σ ≈s τ → (p : Pt Δ) → ⟦ σ ⟧P p ≡ᶠ ⟦ τ ⟧P p
  ≈sP {Δ} {Γ} {σ} {τ} e p = gen I₁.⟦ e ⟧≈s I₂.⟦ e ⟧≈s ⟦ e ⟧≈sᴿ (Ω≈s e)
    where
      gen : {f₁ g₁ : I₁.⟦ Δ ⟧C → I₁.⟦ Γ ⟧C} {f₂ g₂ : I₂.⟦ Δ ⟧C → I₂.⟦ Γ ⟧C}
            (P₁ : f₁ ≡ᶠ g₁) (P₂ : f₂ ≡ᶠ g₂)
            {σᴿ : (x₁ : I₁.⟦ Δ ⟧C) (x₂ : I₂.⟦ Δ ⟧C) → ⟦ Δ ⟧Cᴿ x₁ x₂ → ⟦ Γ ⟧Cᴿ (f₁ x₁) (f₂ x₂)}
            {τᴿ : (x₁ : I₁.⟦ Δ ⟧C) (x₂ : I₂.⟦ Δ ⟧C) → ⟦ Δ ⟧Cᴿ x₁ x₂ → ⟦ Γ ⟧Cᴿ (g₁ x₁) (g₂ x₂)}
          → coeS {Xᵣ = ⟦ Δ ⟧Cᴿ} {Yᵣ = ⟦ Γ ⟧Cᴿ} P₁ P₂ σᴿ ≡ᶠ τᴿ
          → {σΩ : (x : I₂.⟦ Δ ⟧C) → ΩC Δ x → ΩC Γ (f₂ x)} {τΩ : (x : I₂.⟦ Δ ⟧C) → ΩC Δ x → ΩC Γ (g₂ x)}
          → coeSΩ {Xω = ΩC Δ} {Yω = ΩC Γ} P₂ σΩ ≡ᶠ τΩ
          → _≡ᶠ_ {A = Pt Γ} (mkP (f₁ (p₁ p)) (f₂ (p₂ p)) (σᴿ (p₁ p) (p₂ p) (pᵣ p)) (σΩ (p₂ p) (pω p)))
                            (mkP (g₁ (p₁ p)) (g₂ (p₂ p)) (τᴿ (p₁ p) (p₂ p) (pᵣ p)) (τΩ (p₂ p) (pω p)))
      gen reflᶠ reflᶠ reflᶠ reflᶠ = reflᶠ

  -- A factorisation κ ≈s σ ∘ τ, read at a point whose τ-image is known
  -- (generic, so that no two spellings meet).
  factP : {Θ Δ Γ : Con} (σ : Sub Δ Γ) (τ : Sub Θ Δ) (κ : Sub Θ Γ) → κ ≈s Syntax._∘_ σ τ
        → (p : Pt Θ) (q : Pt Δ) → ⟦ τ ⟧P p ≡ᶠ q → ⟦ κ ⟧P p ≡ᶠ ⟦ σ ⟧P q
  factP σ τ κ e p q P = trᶠ (≈sP e p) (apᶠ ⟦ σ ⟧P P)

  -- An outer equality of points from its components.
  packP : {Γ : Con} {a b : Pt Γ} → p₁ a ≡ᶠ p₁ b → p₂ a ≡ᶠ p₂ b → pᵣ a ≅ᶠ pᵣ b → pω a ≅ᶠ pω b → a ≡ᶠ b
  packP {a = mkP a₁ a₂ aᵣ aω} {mkP b₁ b₂ bᵣ bω} reflᶠ reflᶠ (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) = reflᶠ

  -- A point of a context extension.
  extP : {Γ : Con} {A : Ty Γ} {a b : Pt Γ} → a ≡ᶠ b
       → {x₁ : I₁.⟦ A ⟧T (p₁ a)} {y₁ : I₁.⟦ A ⟧T (p₁ b)} → x₁ ≅ᶠ y₁
       → {x₂ : I₂.⟦ A ⟧T (p₂ a)} {y₂ : I₂.⟦ A ⟧T (p₂ b)} → x₂ ≅ᶠ y₂
       → {xᵣ : ⟦ A ⟧Tᴿ {p₁ a} {p₂ a} (pᵣ a) x₁ x₂} {yᵣ : ⟦ A ⟧Tᴿ {p₁ b} {p₂ b} (pᵣ b) y₁ y₂} → xᵣ ≅ᶠ yᵣ
       → {xω : ΩT A {p₂ a} (pω a) x₂} {yω : ΩT A {p₂ b} (pω b) y₂} → xω ≅ᶠ yω
       → _≡ᶠ_ {A = Pt (Γ ▷ A)} (mkP (p₁ a , x₁) (p₂ a , x₂) (pᵣ a , xᵣ) (pω a , xω)) (mkP (p₁ b , y₁) (p₂ b , y₂) (pᵣ b , yᵣ) (pω b , yω))
  extP reflᶠ (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) = reflᶠ

  -- A dependent map, at outer-equal points.
  apd≅ : {A : Set} {B : A → Set} (f : (x : A) → B x) {x y : A} → x ≡ᶠ y → f x ≅ᶠ f y
  apd≅ f reflᶠ = hᶠ reflᶠ reflᶠ

  -- Moving the base point of the canonical words' applications (to
  -- bridge two spellings of one point).
  br₂ : {Γ : Con} {δ δ' : Pt Γ} → δ ≡ᶠ δ' → (j : ℕᵉ) (B : Ty (Γ ▷W j))
        (c : I₂.⟦ ΠW j B ⟧T (p₂ δ)) (c' : I₂.⟦ ΠW j B ⟧T (p₂ δ')) → c ≅ᶠ c' → (wd : Wrd j)
      → WA.ap₂ {Γ} {p₁ δ} {p₂ δ} (pᵣ δ) (pω δ) j B c wd ≅ᶠ WA.ap₂ {Γ} {p₁ δ'} {p₂ δ'} (pᵣ δ') (pω δ') j B c' wd
  br₂ reflᶠ j B c .c (hᶠ reflᶠ reflᶠ) wd = hᶠ reflᶠ reflᶠ

  brᴿ : {Γ : Con} {δ δ' : Pt Γ} → δ ≡ᶠ δ' → (j : ℕᵉ) (B : Ty (Γ ▷W j))
        {c₁ : I₁.⟦ ΠW j B ⟧T (p₁ δ)} {c₂ : I₂.⟦ ΠW j B ⟧T (p₂ δ)} {c₁' : I₁.⟦ ΠW j B ⟧T (p₁ δ')} {c₂' : I₂.⟦ ΠW j B ⟧T (p₂ δ')}
        (cᵣ : ⟦ ΠW j B ⟧Tᴿ {p₁ δ} {p₂ δ} (pᵣ δ) c₁ c₂) (cᵣ' : ⟦ ΠW j B ⟧Tᴿ {p₁ δ'} {p₂ δ'} (pᵣ δ') c₁' c₂')
      → c₁ ≅ᶠ c₁' → c₂ ≅ᶠ c₂' → cᵣ ≅ᶠ cᵣ' → (wd : Wrd j)
      → FG.AtF.apᴿ {Γ} {p₁ δ} {p₂ δ} (pᵣ δ) (pω δ) j B cᵣ wd ≅ᶠ FG.AtF.apᴿ {Γ} {p₁ δ'} {p₂ δ'} (pᵣ δ') (pω δ') j B cᵣ' wd
  brᴿ reflᶠ j B cᵣ .cᵣ (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) wd = hᶠ reflᶠ reflᶠ

  brω : {Γ : Con} {δ δ' : Pt Γ} → δ ≡ᶠ δ' → (j : ℕᵉ) (B : Ty (Γ ▷W j))
        {c₂ : I₂.⟦ ΠW j B ⟧T (p₂ δ)} {c₂' : I₂.⟦ ΠW j B ⟧T (p₂ δ')}
        (č : ΩT (ΠW j B) {p₂ δ} (pω δ) c₂) (č' : ΩT (ΠW j B) {p₂ δ'} (pω δ') c₂') → c₂ ≅ᶠ c₂' → č ≅ᶠ č' → (wd : Wrd j)
        (ŵ : Q (I₂.⟦ fstW j ⟧o (WA.W₂ {Γ} {p₁ δ} {p₂ δ} (pᵣ δ) (pω δ) j wd)) tt)
        (ŵ' : Q (I₂.⟦ fstW j ⟧o (WA.W₂ {Γ} {p₁ δ'} {p₂ δ'} (pᵣ δ') (pω δ') j wd)) tt) → ŵ ≅ᶠ ŵ'
      → FG.AtF.ď {Γ} {p₁ δ} {p₂ δ} (pᵣ δ) (pω δ) j B (λ _ → č) wd (WA.l⁰ {Γ} {p₁ δ} {p₂ δ} (pᵣ δ) (pω δ) j wd ŵ)
      ≅ᶠ FG.AtF.ď {Γ} {p₁ δ'} {p₂ δ'} (pᵣ δ') (pω δ') j B (λ _ → č') wd (WA.l⁰ {Γ} {p₁ δ'} {p₂ δ'} (pᵣ δ') (pω δ') j wd ŵ')
  brω reflᶠ j B č .č (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) wd ŵ .ŵ (hᶠ reflᶠ reflᶠ) = hᶠ reflᶠ reflᶠ

  -- FF.Level.cellL, generic in the level (at a closed level its Lift
  -- would be compared with another spelling of the level).
  cellG : (L₁ : Lvl) {r : Obj (Next.Ξ L₁ ▷W suc (Lvl.m L₁))} (t' : Tw r (Next.B' L₁))
          {w₁ : I₁.⟦ Next.Ξ L₁ ▷W suc (Lvl.m L₁) ⟧C} {w₂ : I₂.⟦ Next.Ξ L₁ ▷W suc (Lvl.m L₁) ⟧C}
          (wᵣ : ⟦ Next.Ξ L₁ ▷W suc (Lvl.m L₁) ⟧Cᴿ w₁ w₂) (ω : ΩC (Next.Ξ L₁ ▷W suc (Lvl.m L₁)) w₂)
          (π : I₁.⟦ Next.B' L₁ ⟧T w₁)
        → PtTw t' wᵣ ω π
        ≃ Lift (Lvl.B L₁) (⟦ Next.κ L₁ ⟧Sᴿ wᵣ) (ΩS (Next.κ L₁) ω) (I₁.⟦ Next.u L₁ ⟧t w₁) π
               (I₂.⟦ Next.u L₁ ⟧t w₂ , ⟦ Next.u L₁ ⟧tᴿ wᵣ , Ωt (Next.u L₁) ω)
  cellG L₁ t' wᵣ ω π = ≃-sym (CmpTw t' wᵣ ω π)

  -- A point with a root.
  _,oP_ : {Γ : Con} (p : Pt Γ) → Σ Ob (λ x → Q x tt) → Pt (Γ ▷o)
  p ,oP (x , ŵx) = mkP (p₁ p , x) (p₂ p , x) (pᵣ p , refl) (pω p , ŵx)

  -- The canonical word over a point, with root label ŵ.
  WP : {Γ : Con} (γ : Pt Γ) (j : ℕᵉ) (wd : Wrd j)
     → Q (I₂.⟦ fstW j ⟧o (WA.W₂ {Γ} {p₁ γ} {p₂ γ} (pᵣ γ) (pω γ) j wd)) tt → Pt (Γ ▷W j)
  WP {Γ} γ j wd ŵ =
    mkP (WA.W₁ {Γ} {p₁ γ} {p₂ γ} (pᵣ γ) (pω γ) j wd)
        (WA.W₂ {Γ} {p₁ γ} {p₂ γ} (pᵣ γ) (pω γ) j wd)
        (WA.Wᵣ {Γ} {p₁ γ} {p₂ γ} (pᵣ γ) (pω γ) j wd)
        (WA.Wω {Γ} {p₁ γ} {p₂ γ} (pᵣ γ) (pω γ) j wd ŵ)

  -- liftW at the canonical word.
  liftP : {Γ Δ : Con} (σ : Sub Δ Γ) (δ : Pt Δ) (j : ℕᵉ) (wd : Wrd j)
          (ŵ : Q (I₂.⟦ fstW j ⟧o (WA.W₂ {Δ} {p₁ δ} {p₂ δ} (pᵣ δ) (pω δ) j wd)) tt)
          (ŵ' : Q (I₂.⟦ fstW j ⟧o (WA.W₂ {Γ} {I₁.⟦ σ ⟧S (p₁ δ)} {I₂.⟦ σ ⟧S (p₂ δ)} (⟦ σ ⟧Sᴿ (pᵣ δ)) (ΩS σ (pω δ)) j wd)) tt)
        → ŵ ≅ᶠ ŵ' → ⟦ liftW j σ ⟧P (WP δ j wd ŵ) ≡ᶠ WP (⟦ σ ⟧P δ) j wd ŵ'
  liftP σ δ j wd ŵ ŵ' e = packP (L.L₁ j wd) (L.L₂ j wd) (L.Lᵣ j wd) (L.Lω j wd ŵ ŵ' e)
    where module L = Rd.Lift H m Q F φ σ (pᵣ δ) (pω δ)

  -- sw at the canonical word with a root.
  swP : {Ξ : Con} (ξ : Pt Ξ) (x : Ob) (ŵx : Q x tt) (j : ℕᵉ) (wd : Wrd j)
        (ŵ : Q (I₂.⟦ fstW j ⟧o (WA.W₂ {Ξ} {p₁ ξ} {p₂ ξ} (pᵣ ξ) (pω ξ) j wd)) tt)
        (ŵ' : Q (I₂.⟦ fstW j ⟧o (WA.W₂ {Ξ ▷o} {p₁ ξ , x} {p₂ ξ , x} (pᵣ ξ , refl) (pω ξ , ŵx) j wd)) tt)
      → ŵ ≅ᶠ ŵ' → ⟦ sw j ⟧P (WP ξ j wd ŵ ,oP (x , ŵx)) ≡ᶠ WP (ξ ,oP (x , ŵx)) j wd ŵ'
  swP ξ x ŵx j wd ŵ ŵ' e = packP (S.S₁ j wd) (S.S₂ j wd) (S.Sᵣ j wd) (S.Sω j wd ŵ ŵ' e)
    where module S = Rd.Sw H m Q F φ (pᵣ ξ) (pω ξ) x ŵx

  ----------------------------------------------------------------------
  -- The transport of Lift, generic in the type.

  module GL {X : Con} {r : Obj X} (A : Ty X) (t : Tw r A) where

    -- The pointwise cells, as a family over points with a source value.
    PtQ : Σ (Pt X) (λ q → I₁.⟦ A ⟧T (p₁ q)) → Set
    PtQ qπ = PtTw t (pᵣ (fst qπ)) (pω (fst qπ)) (snd qπ)

    out : (δc δa : Pt (𝒞C X)) → δc ≡ᶠ δa
        → (z₁ : I₁.⟦ A [ 𝒞p X ]T ⟧T (p₁ δc)) (u₁ : I₁.⟦ A [ 𝒞p X ]T ⟧T (p₁ δa)) → z₁ ≅ᶠ u₁
        → (l₁ : I₁.⟦ 𝒞T A ⟧T (p₁ δc , z₁)) (π̂ : I₁.⟦ 𝒞T A ⟧T (p₁ δa , u₁)) → l₁ ≅ᶠ π̂
        → (q : Pt X) (πq : I₁.⟦ A ⟧T (p₁ q))
        → (Qe : _≡ᶠ_ {A = Σ (Pt X) (λ q → I₁.⟦ A ⟧T (p₁ q))} (q , πq) (⟦ 𝒞p X ⟧P δa , u₁))
        → (x : Cmp A (pᵣ q) (pω q) πq)
        → (z₂ : I₂.⟦ A [ 𝒞p X ]T ⟧T (p₂ δc)) (zᵣ : ⟦ A [ 𝒞p X ]T ⟧Tᴿ (pᵣ δc) z₁ z₂)
          (ž : ΩT (A [ 𝒞p X ]T) (pω δc) z₂)
        → z₂ ≅ᶠ fst x → zᵣ ≅ᶠ fst (snd x) → ž ≅ᶠ snd (snd x)
        → Lift A (pᵣ δc) (pω δc) z₁ l₁ (z₂ , zᵣ , ž)
        ≃ Lift A (pᵣ δa) (pω δa) u₁ π̂
               (inv (CmpTw t (⟦ 𝒞p X ⟧Sᴿ (pᵣ δa)) (ΩS (𝒞p X) (pω δa)) u₁)
                    (coeᶠ (apᶠ PtQ Qe) (fst (CmpTw t (pᵣ q) (pω q) πq) x)))
    out δc .δc reflᶠ z₁ .z₁ (hᶠ reflᶠ reflᶠ) l₁ .l₁ (hᶠ reflᶠ reflᶠ) .(⟦ 𝒞p X ⟧P δc) .z₁ reflᶠ x
        .(fst x) .(fst (snd x)) .(snd (snd x)) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) =
      ≃-sym (trE (Lift A (pᵣ δc) (pω δc) z₁ l₁)
                 (inv-η (CmpTw t (⟦ 𝒞p X ⟧Sᴿ (pᵣ δc)) (ΩS (𝒞p X) (pω δc)) z₁) x))
