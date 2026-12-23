{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- At the point of V from LevelZero.Step09, the type of the free face is the
-- associator's pointwise type at a prefix of the word, for every restricted
-- value.
--
--   mvR≅, ΩS≅      generic: a moved relational point is heterogeneously
--                  its source; a conversion's Ω reading at a point;
--   CmpQ, moveQ,   Cmp over a point with a source value; along an outer
--   convQ          path of points, and along a conversion of types;
--   idCmp          IdPt of AtG.rdG is Cmp of the identity type (generic,
--                  reflᶠ: the spellings meet only at variables);
--   PhM.At (at any model, the chain's I₁, I₂ and Ω data, as aG's):
--     vP, q₁, yP   the V-point and I₁ path of aG at r, and the Ŷ₀-point
--                  (Wᵣε , r) over rst's one-model readings;
--     c1, c2, c3,  the readings of LevelZero.Step05.e (outside any lazyᶠ
--     c4, vPth     block: under lazyᶠ, c1 alone passes 60 s and 21 GB),
--                  mvR≅ for vrG, and vP r ≡ᶠ ⟦ Ψ ⟧ (yP r) by packP;
--     Φ₀c          CmpQ KV (vP r , q₁) ≡ᶠ CmpQ bodyα (⟦ σΨ ⟧ (yP r) , xσ r),
--                  through LevelZero.Step04.eΨ;
--     Φ₀b, Dr, Φσ  IdPt (aG … r) as idCmp's instance (stated through
--                  AtG.rdG, bridged to aG by Dr = reflᶠ at the IdArg
--                  level: the IdPt-level reflᶠ costs 50 s and 15.8 GB),
--                  and Φσ r : CmpQ bodyα (⟦ σΨ ⟧ (yP r) , xσ r) ≡ᶠ
--                  IdPt (aG … r), for every r.
--
-- ⟦ σΨ ⟧ (yP r) reads the prefix of the word, not r (once yP is unfolded).
-- LevelZero.Step12 compares it, and xσ r, with SL0's pointwise type at sec.
------------------------------------------------------------------------

module Cayley.Comparison.FreeFace.LevelZero.Step11 where

open import Cayley.Foundations.Prelude hiding (⟨_⟩ ; id ; _∘_)
open import Cayley.Correctness.Syntax.Base
open Syntax
open import Cayley.Correctness.Translation.Words using (zero ; suc ; _▷W_ ; fstW ; ΠW ; bodyα)
open import Cayley.Correctness.Syntax.RelationalModel using (module RelModel ; RelF ; rx)
open import Cayley.Correctness.Evaluation.StrictLifts using (PredF ; px ; SubΩ ; coeSΩ)
open import Cayley.Correctness.Translation.Tower using (tower ; module Next ; Lvl)
open import Cayley.Correctness.Evaluation.Generic using (_≅ᶠ_ ; hᶠ)
import Cayley.Recursion.Step as RCo
open import Cayley.Comparison.CayleySide.PointwiseGeneric using (Cmp' ; module Pointwise)
open import Cayley.Comparison.FreeFace.Generic.Step01 using (module Wd)
open import Cayley.Comparison.FreeFace.Word.Step02 using (module W0)
open import Cayley.Comparison.FreeFace.Word.Step01 using (module KPt)
open import Cayley.Comparison.FreeFace.LevelZero.Step02 using (Ŷ₀ ; Ξ ; rst ; R₀ ; module RootR)
open import Cayley.Comparison.FreeFace.LevelZero.Step03 using (Ψ)
open import Cayley.Comparison.FreeFace.LevelZero.Step04 using (σΨ ; eΨ)
open import Cayley.Comparison.Support.LevelZero.Body using (V ; dX ; yV ; xV ; cV ; wxV ; wcV)
open import Cayley.Comparison.Support.LevelZero.Transport using (sV ; tV ; ŝV ; t̂V ; eK)
import Cayley.Comparison.Support.LevelZero.Transport as LevelZeroTransport
open import Cayley.Comparison.Support.LevelZero.TransportGeneric using (module GenB)
open import Cayley.Comparison.Support.LevelZero.Statement using (IdPt)
open import Cayley.Correctness.Translation.Translation using (𝒞C ; 𝒞p)
open import Cayley.Correctness.Translation.Kernel using (homT)
open import Cayley.Correctness.Translation.Generic using (module IdTr)
open import Cayley.Correctness.Syntax.Conversions using (⟨_⟩)
open import Cayley.Comparison.Support.LevelZero.Transport using (e')
open import Cayley.Comparison.FreeFace.LevelZero.Step09 using (mvR ; pth ; eO ; module VrM)
open import Cayley.Comparison.FreeFace.LevelZero.Step08 using (module WΩ)

------------------------------------------------------------------------
-- Generic.

mvR≅ : {A₁ A₂ : Set} (R : A₁ → A₂ → Set) {a₁ b₁ : A₁} {a₂ b₂ : A₂} (P₁ : a₁ ≡ᶠ b₁) (P₂ : a₂ ≡ᶠ b₂) (u : R a₁ a₂)
     → mvR R P₁ P₂ u ≅ᶠ u
mvR≅ R reflᶠ reflᶠ u = hᶠ reflᶠ reflᶠ

ΩS≅ : {X Y : Set} {Xω : X → Set} {Yω : Y → Set} {f g : X → Y} (P : f ≡ᶠ g)
      {σΩ : SubΩ Xω Yω f} {τΩ : SubΩ Xω Yω g} → coeSΩ {Xω = Xω} {Yω = Yω} P σΩ ≡ᶠ τΩ
    → (x : X) (ω : Xω x) → σΩ x ω ≅ᶠ τΩ x ω
ΩS≅ reflᶠ reflᶠ x ω = hᶠ reflᶠ reflᶠ

gconv : {X₁ X₂ : Set} {Xᵣ : X₁ → X₂ → Set} {Xω : X₂ → Set} {F₁ G₁ : X₁ → Set} {F₂ G₂ : X₂ → Set}
        (P₁ : F₁ ≡ᶠ G₁) (P₂ : F₂ ≡ᶠ G₂)
        {RA : RelF Xᵣ F₁ F₂} {RB : RelF Xᵣ G₁ G₂} (Pᵣ : RA ≡ᶠ rx P₁ P₂ RB)
        {PA : PredF Xω F₂} {PB : PredF Xω G₂} (PΩ : PA ≡ᶠ px P₂ PB)
        (x₁ : X₁) (x₂ : X₂) (xᵣ : Xᵣ x₁ x₂) (xω : Xω x₂) (a₁ : F₁ x₁)
      → Cmp' (RA x₁ x₂ xᵣ) (PA x₂ xω) a₁ ≡ᶠ Cmp' (RB x₁ x₂ xᵣ) (PB x₂ xω) (coeᶠ (hap P₁ x₁) a₁)
gconv reflᶠ reflᶠ reflᶠ reflᶠ x₁ x₂ xᵣ xω a₁ = reflᶠ

module PhM {Ob : Set} (H : Ob → Ob → Set) (m : (a b c : Ob) → H b c → H a b → H a c)
           (Q : Ob → ⊤ → Set)
           (F : (a b : Ob) → H a b → RCo.Fam Ob Q a b)
           (φ : (a b c : Ob) (g : H b c) (f : H a b)
              → F a c (m a b c g f) ≡ RCo.famcomp Ob Q a b c (F b c g) (F a b f)) where

  open RelModel H (RCo.Fam Ob Q) m (RCo.famcomp Ob Q) F φ
  open Pointwise H m Q F φ using (Cmp ; module Ω)
  open Ω using (ΩC ; ΩT ; ΩS ; Ω≈ ; Ω≈s)
  open KPt H m Q F φ using (Pt ; mkP ; p₁ ; p₂ ; pᵣ ; pω ; ⟦_⟧P ; packP)
  open Wd H m Q F φ using (Wrd ; fstWrd)
  open RootR H m Q F φ using (W₁ε ; W₂ε ; Wᵣε)
  open VrM H m Q F φ using (vrG ; aG ; rst₁ ; rst₂)
  open GenB H m Q F φ using (GrG ; module AtG)
  open LevelZeroTransport.Tr H m Q F φ using (grV)

  -- Cmp over a point with a source value.
  CmpQ : {X : Con} (K : Ty X) → Σ (Pt X) (λ q → I₁.⟦ K ⟧T (p₁ q)) → Set
  CmpQ K qa = Cmp K (pᵣ (fst qa)) (pω (fst qa)) (snd qa)

  moveQ : {X : Con} (K : Ty X) {a b : Pt X} (P : a ≡ᶠ b) (x : I₁.⟦ K ⟧T (p₁ a))
        → CmpQ K (a , x) ≡ᶠ CmpQ K (b , coeᶠ (apᶠ (λ q → I₁.⟦ K ⟧T (p₁ q)) P) x)
  moveQ K reflᶠ x = reflᶠ

  convQ : {X : Con} {K K' : Ty X} (e : K ≈ K') (q : Pt X) (x : I₁.⟦ K ⟧T (p₁ q))
        → CmpQ K (q , x) ≡ᶠ CmpQ K' (q , coeᶠ (hap I₁.⟦ e ⟧≈ (p₁ q)) x)
  convQ {X} {K} {K'} e q x =
    gconv {Xᵣ = ⟦ X ⟧Cᴿ} {Xω = ΩC X} I₁.⟦ e ⟧≈ I₂.⟦ e ⟧≈
          {RA = λ γ₁ γ₂ γᵣ → ⟦ K ⟧Tᴿ γᵣ} {RB = λ γ₁ γ₂ γᵣ → ⟦ K' ⟧Tᴿ γᵣ} ⟦ e ⟧≈ᴿ
          {PA = λ γ ω' → ΩT K ω'} {PB = λ γ ω' → ΩT K' ω'} (Ω≈ e) (p₁ q) (p₂ q) (pᵣ q) (pω q) x

  -- IdPt of the identity step's datum is Cmp of the identity type
  -- (generic, so that the two spellings meet only at variables).
  idCmp : {X : Con} {A : Ty X} (T : Ty (X ▷ A)) (s t : Tm X A)
          (ŝ : Tm X (T [ ⟨ s ⟩ ]T)) (t̂ : Tm X (T [ ⟨ t ⟩ ]T)) (gA : GrG T)
          {γ₁ : I₁.⟦ X ⟧C} {γ₂ : I₂.⟦ X ⟧C} (γᵣ : ⟦ X ⟧Cᴿ γ₁ γ₂) (γω : ΩC X γ₂)
          (q₁ : I₁.⟦ s ⟧t γ₁ ≡ I₁.⟦ t ⟧t γ₁) (l₁ : I₁.⟦ IdTr.IdT T s t ŝ t̂ ⟧T (γ₁ , q₁))
        → IdPt (AtG.rdG T s t ŝ t̂ gA {γ₁} {γ₂} γᵣ γω q₁ l₁) ≡ᶠ Cmp (Id A s t) γᵣ γω q₁
  idCmp T s t ŝ t̂ gA γᵣ γω q₁ l₁ = reflᶠ

  module At (γ₁ : I₁.⟦ Ξ ⟧C) (γ₂ : I₂.⟦ Ξ ⟧C) (ω : ΩC Ξ γ₂)
            (w : Wrd zero) (x : Ob) (h : H x (fstWrd zero w)) (z : Ob) (k : H z x)
            (ŵ : Q (I₂.⟦ fstW (suc (suc zero)) ⟧o (W0.G₂.W⁰ H m Q F φ {Ξ} γ₂ (suc (suc zero)) ((w , x , h) , z , k))) tt)
            (c₁ : I₁.⟦ ΠW (suc (suc zero)) (Lvl.B (tower (suc zero))) ⟧T γ₁) where

    KV : Ty V
    KV = Id (hom xV cV [ id ]T) sV tV

    -- The V-point of aG at r.
    vP : ⟦ R₀ ⟧Tᴿ (Wᵣε ((w , x , h) , z , k)) (λ a b e g f → snd γ₁ a b e g f z) (λ a b e g f → snd γ₂ a b e g f z) → Pt V
    vP r = mkP (I₁.⟦ dX ⟧S (I₁.⟦ Next.κ (tower zero) ⟧S (W0.G₁.W⁰ H m Q F φ {Ξ} γ₁ (suc (suc zero)) ((w , x , h) , z , k))))
               (I₂.⟦ dX ⟧S (I₂.⟦ Next.κ (tower zero) ⟧S (W0.G₂.W⁰ H m Q F φ {Ξ} γ₂ (suc (suc zero)) ((w , x , h) , z , k))))
               (vrG γ₁ γ₂ w x h z k (Wᵣε ((w , x , h) , z , k) , r))
               (ΩS dX (ΩS (Next.κ (tower zero)) (WΩ.At.Wω* H m Q F φ (suc (suc zero)) (W0.G₂.W⁰ H m Q F φ {Ξ} γ₂ (suc (suc zero)) ((w , x , h) , z , k)) ω ŵ)))

    -- aG's I₁ path.
    q₁ : I₁.⟦ KV ⟧T (I₁.⟦ dX ⟧S (I₁.⟦ Next.κ (tower zero) ⟧S (W0.G₁.W⁰ H m Q F φ {Ξ} γ₁ (suc (suc zero)) ((w , x , h) , z , k))))
    q₁ = coeᶠ (hap (apᶠ (λ K (γ : Σ (I₁.⟦ 𝒞C (ε ▷W suc zero) ⟧C) I₁.⟦ bodyα [ 𝒞p (ε ▷W suc zero) ]T ⟧T) → K (fst γ)) I₁.⟦ eK ⟧≈)
                   (I₁.⟦ Next.κ (tower zero) ⟧S (W0.G₁.W⁰ H m Q F φ {Ξ} γ₁ (suc (suc zero)) ((w , x , h) , z , k))
                   , I₁.⟦ Next.u (tower zero) ⟧t (W0.G₁.W⁰ H m Q F φ {Ξ} γ₁ (suc (suc zero)) ((w , x , h) , z , k))))
              (I₁.⟦ Next.u (tower zero) ⟧t (W0.G₁.W⁰ H m Q F φ {Ξ} γ₁ (suc (suc zero)) ((w , x , h) , z , k)))

    -- The readings of the factorisation at the chain's one-model points.

    c1 : I₁.⟦ dX ⟧S (I₁.⟦ Next.κ (tower zero) ⟧S (W0.G₁.W⁰ H m Q F φ {Ξ} γ₁ (suc (suc zero)) ((w , x , h) , z , k))) ≡ᶠ I₁.⟦ Ψ ⟧S (W₁ε ((w , x , h) , z , k) , (λ a b e g f → snd γ₁ a b e g f z))
    c1 = symᶠ (pth I₁.⟦ Ψ ⟧S I₁.⟦ rst ⟧S I₁.⟦ eO ⟧≈s (W0.G₁.W⁰ H m Q F φ {Ξ} γ₁ (suc (suc zero)) ((w , x , h) , z , k)) (rst₁ γ₁ w x h z k))

    c2 : I₂.⟦ dX ⟧S (I₂.⟦ Next.κ (tower zero) ⟧S (W0.G₂.W⁰ H m Q F φ {Ξ} γ₂ (suc (suc zero)) ((w , x , h) , z , k))) ≡ᶠ I₂.⟦ Ψ ⟧S (W₂ε ((w , x , h) , z , k) , (λ a b e g f → snd γ₂ a b e g f z))
    c2 = symᶠ (pth I₂.⟦ Ψ ⟧S I₂.⟦ rst ⟧S I₂.⟦ eO ⟧≈s (W0.G₂.W⁰ H m Q F φ {Ξ} γ₂ (suc (suc zero)) ((w , x , h) , z , k)) (rst₂ γ₂ w x h z k))

    c4 : ΩS dX (ΩS (Next.κ (tower zero)) (WΩ.At.Wω* H m Q F φ (suc (suc zero)) (W0.G₂.W⁰ H m Q F φ {Ξ} γ₂ (suc (suc zero)) ((w , x , h) , z , k)) ω ŵ)) ≅ᶠ ΩS Ψ (ΩS rst (WΩ.At.Wω* H m Q F φ (suc (suc zero)) (W0.G₂.W⁰ H m Q F φ {Ξ} γ₂ (suc (suc zero)) ((w , x , h) , z , k)) ω ŵ))
    c4 = ΩS≅ I₂.⟦ eO ⟧≈s (Ω≈s eO) (W0.G₂.W⁰ H m Q F φ {Ξ} γ₂ (suc (suc zero)) ((w , x , h) , z , k)) (WΩ.At.Wω* H m Q F φ (suc (suc zero)) (W0.G₂.W⁰ H m Q F φ {Ξ} γ₂ (suc (suc zero)) ((w , x , h) , z , k)) ω ŵ)

    opaque
      unfolding vrG

      c3 : (r : ⟦ R₀ ⟧Tᴿ (Wᵣε ((w , x , h) , z , k)) (λ a b e g f → snd γ₁ a b e g f z) (λ a b e g f → snd γ₂ a b e g f z)) → vrG γ₁ γ₂ w x h z k (Wᵣε ((w , x , h) , z , k) , r) ≅ᶠ ⟦ Ψ ⟧Sᴿ (Wᵣε ((w , x , h) , z , k) , r)
      c3 r = mvR≅ ⟦ V ⟧Cᴿ (pth I₁.⟦ Ψ ⟧S I₁.⟦ rst ⟧S I₁.⟦ eO ⟧≈s (W0.G₁.W⁰ H m Q F φ {Ξ} γ₁ (suc (suc zero)) ((w , x , h) , z , k)) (rst₁ γ₁ w x h z k)) (pth I₂.⟦ Ψ ⟧S I₂.⟦ rst ⟧S I₂.⟦ eO ⟧≈s (W0.G₂.W⁰ H m Q F φ {Ξ} γ₂ (suc (suc zero)) ((w , x , h) , z , k)) (rst₂ γ₂ w x h z k)) (⟦ Ψ ⟧Sᴿ (Wᵣε ((w , x , h) , z , k) , r))

    opaque
      unfolding lazyᶠ

      -- The Ŷ₀-point (Wᵣε , r) over rst's readings at the one-model points.
      yP : ⟦ R₀ ⟧Tᴿ (Wᵣε ((w , x , h) , z , k)) (λ a b e g f → snd γ₁ a b e g f z) (λ a b e g f → snd γ₂ a b e g f z) → Pt Ŷ₀
      yP r = mkP (W₁ε ((w , x , h) , z , k) , (λ a b e g f → snd γ₁ a b e g f z))
                 (W₂ε ((w , x , h) , z , k) , (λ a b e g f → snd γ₂ a b e g f z))
                 (Wᵣε ((w , x , h) , z , k) , r)
                 (ΩS rst (WΩ.At.Wω* H m Q F φ (suc (suc zero)) (W0.G₂.W⁰ H m Q F φ {Ξ} γ₂ (suc (suc zero)) ((w , x , h) , z , k)) ω ŵ))

    opaque
      unfolding lazyᶠ yP

      vPth : (r : ⟦ R₀ ⟧Tᴿ (Wᵣε ((w , x , h) , z , k)) (λ a b e g f → snd γ₁ a b e g f z) (λ a b e g f → snd γ₂ a b e g f z)) → vP r ≡ᶠ ⟦ Ψ ⟧P (yP r)
      vPth r = packP c1 c2 (c3 r) c4

    -- The I₁ value at the prefix.
    xσ : (r : ⟦ R₀ ⟧Tᴿ (Wᵣε ((w , x , h) , z , k)) (λ a b e g f → snd γ₁ a b e g f z) (λ a b e g f → snd γ₂ a b e g f z))
       → I₁.⟦ bodyα ⟧T (p₁ (⟦ σΨ ⟧P (yP r)))
    xσ r = coeᶠ (hap I₁.⟦ sym≈ eΨ ⟧≈ (p₁ (yP r))) (coeᶠ (apᶠ (λ q → I₁.⟦ KV ⟧T (p₁ q)) (vPth r)) q₁)

    Φ₀c : (r : ⟦ R₀ ⟧Tᴿ (Wᵣε ((w , x , h) , z , k)) (λ a b e g f → snd γ₁ a b e g f z) (λ a b e g f → snd γ₂ a b e g f z))
        → CmpQ KV (vP r , q₁) ≡ᶠ CmpQ bodyα (⟦ σΨ ⟧P (yP r) , xσ r)
    Φ₀c r = trᶠ (moveQ KV (vPth r) q₁) (convQ (sym≈ eΨ) (yP r) (coeᶠ (apᶠ (λ q → I₁.⟦ KV ⟧T (p₁ q)) (vPth r)) q₁))

    -- aG at r, through the generic idCmp and Φ₀c.
    Φ₀b : (r : ⟦ R₀ ⟧Tᴿ (Wᵣε ((w , x , h) , z , k)) (λ a b e g f → snd γ₁ a b e g f z) (λ a b e g f → snd γ₂ a b e g f z)) → IdPt (AtG.rdG (homT {a = xV} {b = cV} id yV wxV wcV) sV tV ŝV t̂V grV {I₁.⟦ dX ⟧S (I₁.⟦ Next.κ (tower zero) ⟧S (W0.G₁.W⁰ H m Q F φ {Ξ} γ₁ (suc (suc zero)) ((w , x , h) , z , k)))} {I₂.⟦ dX ⟧S (I₂.⟦ Next.κ (tower zero) ⟧S (W0.G₂.W⁰ H m Q F φ {Ξ} γ₂ (suc (suc zero)) ((w , x , h) , z , k)))} (vrG γ₁ γ₂ w x h z k (Wᵣε ((w , x , h) , z , k) , r)) (ΩS dX (ΩS (Next.κ (tower zero)) (WΩ.At.Wω* H m Q F φ (suc (suc zero)) (W0.G₂.W⁰ H m Q F φ {Ξ} γ₂ (suc (suc zero)) ((w , x , h) , z , k)) ω ŵ))) q₁ (coeᶠ (hap I₁.⟦ e' ⟧≈ (I₁.⟦ Next.κ (tower zero) ⟧S (W0.G₁.W⁰ H m Q F φ {Ξ} γ₁ (suc (suc zero)) ((w , x , h) , z , k)) , I₁.⟦ Next.u (tower zero) ⟧t (W0.G₁.W⁰ H m Q F φ {Ξ} γ₁ (suc (suc zero)) ((w , x , h) , z , k)))) (W0.G₁.ap⁰ H m Q F φ γ₁ (suc (suc zero)) (Lvl.B (tower (suc zero))) c₁ ((w , x , h) , z , k)))) ≡ᶠ CmpQ KV (vP r , q₁)
    Φ₀b r = idCmp (homT {a = xV} {b = cV} id yV wxV wcV) sV tV ŝV t̂V grV (vrG γ₁ γ₂ w x h z k (Wᵣε ((w , x , h) , z , k) , r)) (ΩS dX (ΩS (Next.κ (tower zero)) (WΩ.At.Wω* H m Q F φ (suc (suc zero)) (W0.G₂.W⁰ H m Q F φ {Ξ} γ₂ (suc (suc zero)) ((w , x , h) , z , k)) ω ŵ))) q₁ (coeᶠ (hap I₁.⟦ e' ⟧≈ (I₁.⟦ Next.κ (tower zero) ⟧S (W0.G₁.W⁰ H m Q F φ {Ξ} γ₁ (suc (suc zero)) ((w , x , h) , z , k)) , I₁.⟦ Next.u (tower zero) ⟧t (W0.G₁.W⁰ H m Q F φ {Ξ} γ₁ (suc (suc zero)) ((w , x , h) , z , k)))) (W0.G₁.ap⁰ H m Q F φ γ₁ (suc (suc zero)) (Lvl.B (tower (suc zero))) c₁ ((w , x , h) , z , k)))

    Dr : (r : ⟦ R₀ ⟧Tᴿ (Wᵣε ((w , x , h) , z , k)) (λ a b e g f → snd γ₁ a b e g f z) (λ a b e g f → snd γ₂ a b e g f z)) → AtG.rdG (homT {a = xV} {b = cV} id yV wxV wcV) sV tV ŝV t̂V grV {I₁.⟦ dX ⟧S (I₁.⟦ Next.κ (tower zero) ⟧S (W0.G₁.W⁰ H m Q F φ {Ξ} γ₁ (suc (suc zero)) ((w , x , h) , z , k)))} {I₂.⟦ dX ⟧S (I₂.⟦ Next.κ (tower zero) ⟧S (W0.G₂.W⁰ H m Q F φ {Ξ} γ₂ (suc (suc zero)) ((w , x , h) , z , k)))} (vrG γ₁ γ₂ w x h z k (Wᵣε ((w , x , h) , z , k) , r)) (ΩS dX (ΩS (Next.κ (tower zero)) (WΩ.At.Wω* H m Q F φ (suc (suc zero)) (W0.G₂.W⁰ H m Q F φ {Ξ} γ₂ (suc (suc zero)) ((w , x , h) , z , k)) ω ŵ))) q₁ (coeᶠ (hap I₁.⟦ e' ⟧≈ (I₁.⟦ Next.κ (tower zero) ⟧S (W0.G₁.W⁰ H m Q F φ {Ξ} γ₁ (suc (suc zero)) ((w , x , h) , z , k)) , I₁.⟦ Next.u (tower zero) ⟧t (W0.G₁.W⁰ H m Q F φ {Ξ} γ₁ (suc (suc zero)) ((w , x , h) , z , k)))) (W0.G₁.ap⁰ H m Q F φ γ₁ (suc (suc zero)) (Lvl.B (tower (suc zero))) c₁ ((w , x , h) , z , k))) ≡ᶠ aG γ₁ γ₂ ω w x h z k ŵ c₁ (Wᵣε ((w , x , h) , z , k) , r)
    Dr r = reflᶠ

    Φσ : (r : ⟦ R₀ ⟧Tᴿ (Wᵣε ((w , x , h) , z , k)) (λ a b e g f → snd γ₁ a b e g f z) (λ a b e g f → snd γ₂ a b e g f z)) → CmpQ bodyα (⟦ σΨ ⟧P (yP r) , xσ r) ≡ᶠ IdPt (aG γ₁ γ₂ ω w x h z k ŵ c₁ (Wᵣε ((w , x , h) , z , k) , r))
    Φσ r = trᶠ (symᶠ (trᶠ (Φ₀b r) (Φ₀c r))) (apᶠ IdPt (Dr r))
