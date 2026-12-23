{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- At every level-0 cell, the free face's point is the cell's value at a
-- prefix of the word: the equation that LevelZero.Step14 asks for.
--
-- The prefix is the word (w, x, h) that starts at the face.
--
--   T≅, Good    triples equal componentwise (heterogeneously), and paths
--               of triple types whose coercion is componentwise the
--               identity; goodTr, goodLazy, gconv-good; T≅→≡ (by K);
--   CellM (generic in the model): goodMove, goodConv, goodCQ, goodId,
--               goodAp; ptA-T′ (PtG's GT.ptA is componentwise the
--               identity); ptI-T′, finG′, iiG′ (the point equation in ptG's
--               form, with every IdPt-typed junction at variables);
--   CellM.At (PtG.AtP's arguments):
--     P'        ⟦ σΨ ⟧ (⟦ rst ⟧ Wpt) ≡ᶠ PvF w x h ŵk, by reflᶠ;
--     D₁        GT.CA ≡ᶠ the chain datum in idCmp's spelling (opaque reflᶠ);
--     val, g234 the value and Good of moveQ (eO) · convQ (eΨ) · CmpQ≅;
--     xc        the cell's reading at the prefix (Ap.AL's right sides);
--     zWx       T≅ zW xc (UL.u₂L/uᵣL/uωL at tower zero, Ap.AL₂/ALᵣ/ALω;
--               the label agrees by hᶠ reflᶠ reflᶠ);
--     iiC′      the point equation at the chain, through iiG′;
--     ptC       PtG.AtP.ptG … aR D T xc Φ zW _ D₁ _ iiC′ r′ q: the goal at
--               the cell's reading xc, for any aR, D, Φ, r′, q.
------------------------------------------------------------------------

module Cayley.Comparison.FreeFace.LevelZero.Step15 where

open import Agda.Primitive using (lsuc ; lzero)
open import Cayley.Foundations.Prelude hiding (⟨_⟩ ; id ; _∘_)
open import Cayley.Correctness.Syntax.Base
open Syntax
open import Cayley.Correctness.Translation.Words using (zero ; suc ; _▷W_ ; fstW ; ΠW ; bodyα)
open import Cayley.Correctness.Syntax.RelationalModel using (module RelModel ; RelF ; rx)
open import Cayley.Correctness.Evaluation.StrictLifts using (PredF ; px)
open import Cayley.Correctness.Translation.Tower using (tower ; module Next ; Lvl)
open import Cayley.Correctness.Evaluation.Generic using (_≅ᶠ_ ; hᶠ ; ≅→≡ᶠ ; coe≅ᶠ)
open import Cayley.Comparison.FreeFace.Generic.Step03 using (_≅∙_)
import Cayley.Recursion.Step as RCo
open import Cayley.Comparison.CayleySide.PointwiseGeneric using (module Pointwise)
open import Cayley.Comparison.FreeFace.Generic.Step01 using (module Wd)
open import Cayley.Comparison.FreeFace.Word.Step01 using (module KPt)
open import Cayley.Comparison.FreeFace.LevelZero.Step02 using (Ξ ; rst ; R₀ ; module RootR)
open import Cayley.Comparison.FreeFace.LevelZero.Step03 using (Ψ)
open import Cayley.Comparison.FreeFace.LevelZero.Step04 using (σΨ ; eΨ)
open import Cayley.Comparison.Support.LevelZero.Body using (V ; dX ; yV ; xV ; cV ; wxV ; wcV)
open import Cayley.Comparison.Support.LevelZero.Transport using (sV ; tV ; ŝV ; t̂V ; eK ; e')
import Cayley.Comparison.Support.LevelZero.Transport as LevelZeroTransport
open import Cayley.Comparison.Support.LevelZero.TransportGeneric using (module GenB)
open import Cayley.Comparison.Support.LevelZero.Statement using (IdArg ; IdPt)
open import Cayley.Correctness.Translation.Translation using (𝒞T ; 𝒞C ; 𝒞p)
open import Cayley.Correctness.Translation.Generic using (module IdTr)
open import Cayley.Correctness.Syntax.Conversions using (⟨_⟩ ; cc)
open import Cayley.Correctness.Translation.Kernel using (homT)
open import Cayley.Comparison.FreeFace.LevelZero.Step09 using (eO)
open import Cayley.Comparison.FreeFace.LevelZero.Step11 using (module PhM ; gconv)
open import Cayley.Comparison.FreeFace.LevelZero.Step12 using (module PhC ; module CQ)
open import Cayley.Comparison.FreeFace.Word.Step03 using (module KPsi)
open import Cayley.Comparison.FreeFace.Generic.Step04 using (module Ap)
open import Cayley.Comparison.FreeFace.LevelZero.Step14 using (module PtG)

------------------------------------------------------------------------
-- Generic: Cmp-points (triples) equal componentwise, heterogeneously.

record T≅ {A A' : Set} {R P : A → Set} {R' P' : A' → Set}
          (t : Σ A (λ a → R a × P a)) (t' : Σ A' (λ a → R' a × P' a)) : SSet (lsuc lzero) where
  constructor t≅
  field
    e₂ : fst t ≅ᶠ fst t'
    eᵣ : fst (snd t) ≅ᶠ fst (snd t')
    eω : snd (snd t) ≅ᶠ snd (snd t')

T≅-refl : {A : Set} {R P : A → Set} (t : Σ A (λ a → R a × P a)) → T≅ t t
T≅-refl t = t≅ (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ)

T≅-tr : {A A' A'' : Set} {R P : A → Set} {R' P' : A' → Set} {R'' P'' : A'' → Set}
        {t : Σ A (λ a → R a × P a)} {t' : Σ A' (λ a → R' a × P' a)} {t'' : Σ A'' (λ a → R'' a × P'' a)}
      → T≅ t t' → T≅ t' t'' → T≅ t t''
T≅-tr (t≅ a b c) (t≅ a' b' c') = t≅ (a ≅∙ a') (b ≅∙ b') (c ≅∙ c')

≡ᶠ→T≅ : {A : Set} {R P : A → Set} {t t' : Σ A (λ a → R a × P a)} → t ≡ᶠ t' → T≅ t t'
≡ᶠ→T≅ {t = t} reflᶠ = T≅-refl t

private
  tri≡' : {A : Set} {R P : A → Set} (a : A) {r r' : R a} {p p' : P a}
        → r ≡ᶠ r' → p ≡ᶠ p' → _≡_ {A = Σ A (λ a → R a × P a)} (a , r , p) (a , r' , p')
  tri≡' a reflᶠ reflᶠ = refl

  tri≡ : {A : Set} {R P : A → Set} {a a' : A} → a ≡ᶠ a' → {r : R a} {r' : R a'} {p : P a} {p' : P a'}
       → r ≅ᶠ r' → p ≅ᶠ p' → _≡_ {A = Σ A (λ a → R a × P a)} (a , r , p) (a' , r' , p')
  tri≡ {a = a} reflᶠ er ep = tri≡' a (≅→≡ᶠ er) (≅→≡ᶠ ep)

-- By K: componentwise equal triples of one type are equal.
T≅→≡ : {A : Set} {R P : A → Set} {t t' : Σ A (λ a → R a × P a)} → T≅ t t' → t ≡ t'
T≅→≡ (t≅ a b c) = tri≡ (≅→≡ᶠ a) b c

-- A path of triple types whose coercion is componentwise the identity.
Good : {A A' : Set} {R P : A → Set} {R' P' : A' → Set}
     → Σ A (λ a → R a × P a) ≡ᶠ Σ A' (λ a → R' a × P' a) → SSet (lsuc lzero)
Good Pp = (y : _) → T≅ (coeᶠ Pp y) y

goodTr : {A A' A'' : Set} {R P : A → Set} {R' P' : A' → Set} {R'' P'' : A'' → Set}
         (Pp : Σ A (λ a → R a × P a) ≡ᶠ Σ A' (λ a → R' a × P' a)) (Pp' : Σ A' (λ a → R' a × P' a) ≡ᶠ Σ A'' (λ a → R'' a × P'' a))
       → Good Pp → Good Pp' → Good (trᶠ Pp Pp')
goodTr Pp Pp' g g' y = T≅-tr (≡ᶠ→T≅ (symᶠ (coe-trᶠ Pp Pp' y))) (T≅-tr (g' (coeᶠ Pp y)) (g y))

-- Good is kept by lazyᶠ (which stops evaluation of a composite path
-- when two spellings of a coercion along it are compared).
opaque
  unfolding lazyᶠ

  goodLazy : {A A' : Set} {R P : A → Set} {R' P' : A' → Set}
             (Pp : Σ A (λ a → R a × P a) ≡ᶠ Σ A' (λ a → R' a × P' a)) → Good Pp → Good (lazyᶠ Pp)
  goodLazy Pp g = g

gconv-good : {X₁ X₂ : Set} {Xᵣ : X₁ → X₂ → Set} {Xω : X₂ → Set} {F₁ G₁ : X₁ → Set} {F₂ G₂ : X₂ → Set}
             (P₁ : F₁ ≡ᶠ G₁) (P₂ : F₂ ≡ᶠ G₂)
             {RA : RelF Xᵣ F₁ F₂} {RB : RelF Xᵣ G₁ G₂} (Pᵣ : RA ≡ᶠ rx P₁ P₂ RB)
             {PA : PredF Xω F₂} {PB : PredF Xω G₂} (PΩ : PA ≡ᶠ px P₂ PB)
             (x₁ : X₁) (x₂ : X₂) (xᵣ : Xᵣ x₁ x₂) (xω : Xω x₂) (a₁ : F₁ x₁)
           → Good (gconv P₁ P₂ Pᵣ PΩ x₁ x₂ xᵣ xω a₁)
gconv-good reflᶠ reflᶠ reflᶠ reflᶠ x₁ x₂ xᵣ xω a₁ y = T≅-refl y

-- The point equation, from the coercion's value.
ii-gen : {U T : Set} (Pp : U ≡ᶠ T) (y : U) (xc : T) → coeᶠ Pp y ≡ xc → y ≡ coeᶠ (symᶠ Pp) xc
ii-gen reflᶠ y xc e = e

module CellM {Ob : Set} (H : Ob → Ob → Set) (m : (a b c : Ob) → H b c → H a b → H a c)
             (Q : Ob → ⊤ → Set)
             (F : (a b : Ob) → H a b → RCo.Fam Ob Q a b)
             (φ : (a b c : Ob) (g : H b c) (f : H a b)
                → F a c (m a b c g f) ≡ RCo.famcomp Ob Q a b c (F b c g) (F a b f)) where

  open RelModel H (RCo.Fam Ob Q) m (RCo.famcomp Ob Q) F φ
  open Pointwise H m Q F φ using (Cmp ; module Ω)
  open Ω using (ΩC ; ΩS ; Ωt ; Ω≈)
  open KPt H m Q F φ using (Pt ; mkP ; p₁ ; p₂ ; pᵣ ; pω ; ⟦_⟧P ; ≈sP)
  open Wd H m Q F φ using (Wrd ; fstWrd)
  open RootR H m Q F φ using (Wᵣε)
  open PhM H m Q F φ using (CmpQ ; moveQ ; convQ)
  open PhC H m Q F φ using (TvF ; PvF ; module WA)
  open CQ H m Q F φ using (CmpQ≅)
  open LevelZeroTransport.Tr H m Q F φ using (grV)
  open GenB H m Q F φ using (GrG ; module AtG ; module TrG)
  open PtG H m Q F φ using (module GT ; module AtP)

  goodMove : {X : Con} (K : Ty X) {a b : Pt X} (P : a ≡ᶠ b) (x : I₁.⟦ K ⟧T (p₁ a)) → Good (moveQ K P x)
  goodMove K reflᶠ x y = T≅-refl y

  goodConv : {X : Con} {K K' : Ty X} (e : K ≈ K') (q : Pt X) (x : I₁.⟦ K ⟧T (p₁ q)) → Good (convQ e q x)
  goodConv {X} {K} {K'} e q x =
    gconv-good {Xᵣ = ⟦ X ⟧Cᴿ} {Xω = ΩC X} I₁.⟦ e ⟧≈ I₂.⟦ e ⟧≈
               {RA = λ γ₁ γ₂ γᵣ → ⟦ K ⟧Tᴿ γᵣ} {RB = λ γ₁ γ₂ γᵣ → ⟦ K' ⟧Tᴿ γᵣ} ⟦ e ⟧≈ᴿ
               {PA = λ γ ω' → Ω.ΩT K ω'} {PB = λ γ ω' → Ω.ΩT K' ω'} (Ω≈ e) (p₁ q) (p₂ q) (pᵣ q) (pω q) x

  private
    goodApQ : {X : Con} (K : Ty X) (b : Pt X) {u v : I₁.⟦ K ⟧T (p₁ b)} (E : u ≡ᶠ v) → Good (apᶠ (λ v → CmpQ K (b , v)) E)
    goodApQ K b reflᶠ y = T≅-refl y

  goodCQ : {X : Con} (K : Ty X) {a b : Pt X} (P : a ≡ᶠ b) {u : I₁.⟦ K ⟧T (p₁ a)} {v : I₁.⟦ K ⟧T (p₁ b)} (e : u ≅ᶠ v)
         → Good (CmpQ≅ K P e)
  goodCQ K {b = b} reflᶠ e = goodApQ K b (≅→≡ᶠ e)

  goodId : {X : Con} {A : Ty X} (T : Ty (X ▷ A)) (s t : Tm X A)
           (ŝ : Tm X (T [ ⟨ s ⟩ ]T)) (t̂ : Tm X (T [ ⟨ t ⟩ ]T)) (gA : GrG T)
           {γ₁ : I₁.⟦ X ⟧C} {γ₂ : I₂.⟦ X ⟧C} (γᵣ : ⟦ X ⟧Cᴿ γ₁ γ₂) (γω : ΩC X γ₂)
           (q₁ : I₁.⟦ s ⟧t γ₁ ≡ I₁.⟦ t ⟧t γ₁) (l₁ : I₁.⟦ IdTr.IdT T s t ŝ t̂ ⟧T (γ₁ , q₁))
         → Good (PhM.idCmp H m Q F φ T s t ŝ t̂ gA γᵣ γω q₁ l₁)
  goodId T s t ŝ t̂ gA γᵣ γω q₁ l₁ y = T≅-refl y

  goodAp : {a b : IdArg} (D : a ≡ᶠ b) → Good (apᶠ IdPt D)
  goodAp reflᶠ y = T≅-refl y

  -- The same, with PtG's own GT.ptA and GT.CA (not CellM's copies, which
  -- differ at the head from PtG.AtP.ptG's spelling and so defeat the
  -- first-order comparison of arguments).
  -- ptA is componentwise the identity (generic in TrC's telescope).
  ptA-T′ : {X Y : Con} (ρ : Sub X Y) {K' : Ty X} (C' : Ty (X ▷ K'))
          {A : Ty Y} (T : Ty (Y ▷ A)) (s t : Tm Y A)
          (ŝ : Tm Y (T [ ⟨ s ⟩ ]T)) (t̂ : Tm Y (T [ ⟨ t ⟩ ]T)) (gA : GrG T)
          (eK : K' ≈ Id A s t [ ρ ]T) (e' : C' ≈ IdTr.IdT T s t ŝ t̂ [ ρ ↑ ∘ cc eK ]T)
          {δ₁ : I₁.⟦ X ⟧C} {δ₂ : I₂.⟦ X ⟧C} (δᵣ : ⟦ X ⟧Cᴿ δ₁ δ₂) (δω : ΩC X δ₂)
          (z₁ : I₁.⟦ K' ⟧T δ₁) (l₁ : I₁.⟦ C' ⟧T (δ₁ , z₁))
          (zz : TrG.CmpPt ρ C' T s t ŝ t̂ gA eK e' δᵣ δω z₁ l₁)
        → T≅ (PtG.GT.ptA H m Q F φ ρ C' T s t ŝ t̂ gA eK e' δᵣ δω z₁ l₁ zz) zz
  ptA-T′ ρ C' T s t ŝ t̂ gA eK e' δᵣ δω z₁ l₁ zz = t≅ (coe≅ᶠ _ _) (coe≅ᶠ _ _) (coe≅ᶠ _ _)

  -- The chain datum's point through D and idCmp, componentwise (generic,
  -- so that IdPt meets IdPt only at variables).
  ptI-T′ : {X Y : Con} (ρ : Sub X Y) {K' : Ty X} (C' : Ty (X ▷ K'))
          {A : Ty Y} (T : Ty (Y ▷ A)) (s t : Tm Y A)
          (ŝ : Tm Y (T [ ⟨ s ⟩ ]T)) (t̂ : Tm Y (T [ ⟨ t ⟩ ]T)) (gA : GrG T)
          (eK : K' ≈ Id A s t [ ρ ]T) (e' : C' ≈ IdTr.IdT T s t ŝ t̂ [ ρ ↑ ∘ cc eK ]T)
          {δ₁ : I₁.⟦ X ⟧C} {δ₂ : I₂.⟦ X ⟧C} (δᵣ : ⟦ X ⟧Cᴿ δ₁ δ₂) (δω : ΩC X δ₂)
          (z₁ : I₁.⟦ K' ⟧T δ₁) (l₁ : I₁.⟦ C' ⟧T (δ₁ , z₁))
          (D : PtG.GT.CA H m Q F φ ρ C' T s t ŝ t̂ gA eK e' δᵣ δω z₁ l₁
               ≡ᶠ AtG.rdG T s t ŝ t̂ gA {I₁.⟦ ρ ⟧S δ₁} {I₂.⟦ ρ ⟧S δ₂} (⟦ ρ ⟧Sᴿ δᵣ) (ΩS ρ δω)
                          (TrG.ẑ₁ ρ C' T s t ŝ t̂ gA eK e' δᵣ δω z₁ l₁) (TrG.l̂₁ ρ C' T s t ŝ t̂ gA eK e' δᵣ δω z₁ l₁))
          (zz : TrG.CmpPt ρ C' T s t ŝ t̂ gA eK e' δᵣ δω z₁ l₁)
        → T≅ (coeᶠ (PhM.idCmp H m Q F φ T s t ŝ t̂ gA (⟦ ρ ⟧Sᴿ δᵣ) (ΩS ρ δω) (TrG.ẑ₁ ρ C' T s t ŝ t̂ gA eK e' δᵣ δω z₁ l₁) (TrG.l̂₁ ρ C' T s t ŝ t̂ gA eK e' δᵣ δω z₁ l₁))
                   (coeᶠ (apᶠ IdPt D) (PtG.GT.ptA H m Q F φ ρ C' T s t ŝ t̂ gA eK e' δᵣ δω z₁ l₁ zz))) zz
  ptI-T′ ρ C' T s t ŝ t̂ gA eK e' δᵣ δω z₁ l₁ D zz =
    T≅-tr (goodId T s t ŝ t̂ gA (⟦ ρ ⟧Sᴿ δᵣ) (ΩS ρ δω) (TrG.ẑ₁ ρ C' T s t ŝ t̂ gA eK e' δᵣ δω z₁ l₁) (TrG.l̂₁ ρ C' T s t ŝ t̂ gA eK e' δᵣ δω z₁ l₁) _)
      (T≅-tr (goodAp D _) (ptA-T′ ρ C' T s t ŝ t̂ gA eK e' δᵣ δω z₁ l₁ zz))

  -- The coercion along idCmp and a Good path R of the chain datum's
  -- point, componentwise (generic: the composite is spelled once, here).
  finG′ : {X Y : Con} (ρ : Sub X Y) {K' : Ty X} (C' : Ty (X ▷ K'))
         {A : Ty Y} (T : Ty (Y ▷ A)) (s t : Tm Y A)
         (ŝ : Tm Y (T [ ⟨ s ⟩ ]T)) (t̂ : Tm Y (T [ ⟨ t ⟩ ]T)) (gA : GrG T)
         (eK : K' ≈ Id A s t [ ρ ]T) (e' : C' ≈ IdTr.IdT T s t ŝ t̂ [ ρ ↑ ∘ cc eK ]T)
         {δ₁ : I₁.⟦ X ⟧C} {δ₂ : I₂.⟦ X ⟧C} (δᵣ : ⟦ X ⟧Cᴿ δ₁ δ₂) (δω : ΩC X δ₂)
         (z₁ : I₁.⟦ K' ⟧T δ₁) (l₁ : I₁.⟦ C' ⟧T (δ₁ , z₁))
         (D : PtG.GT.CA H m Q F φ ρ C' T s t ŝ t̂ gA eK e' δᵣ δω z₁ l₁
              ≡ᶠ AtG.rdG T s t ŝ t̂ gA {I₁.⟦ ρ ⟧S δ₁} {I₂.⟦ ρ ⟧S δ₂} (⟦ ρ ⟧Sᴿ δᵣ) (ΩS ρ δω)
                         (TrG.ẑ₁ ρ C' T s t ŝ t̂ gA eK e' δᵣ δω z₁ l₁) (TrG.l̂₁ ρ C' T s t ŝ t̂ gA eK e' δᵣ δω z₁ l₁))
         {U₂ : Set} {Uᵣ Uω : U₂ → Set}
         (R : Cmp (Id A s t) (⟦ ρ ⟧Sᴿ δᵣ) (ΩS ρ δω) (TrG.ẑ₁ ρ C' T s t ŝ t̂ gA eK e' δᵣ δω z₁ l₁) ≡ᶠ Σ U₂ (λ a → Uᵣ a × Uω a))
         (gR : Good R)
         (zz : TrG.CmpPt ρ C' T s t ŝ t̂ gA eK e' δᵣ δω z₁ l₁)
       → T≅ (coeᶠ (lazyᶠ (trᶠ (PhM.idCmp H m Q F φ T s t ŝ t̂ gA (⟦ ρ ⟧Sᴿ δᵣ) (ΩS ρ δω) (TrG.ẑ₁ ρ C' T s t ŝ t̂ gA eK e' δᵣ δω z₁ l₁) (TrG.l̂₁ ρ C' T s t ŝ t̂ gA eK e' δᵣ δω z₁ l₁)) R))
                  (coeᶠ (apᶠ IdPt D) (PtG.GT.ptA H m Q F φ ρ C' T s t ŝ t̂ gA eK e' δᵣ δω z₁ l₁ zz))) zz
  finG′ ρ C' T s t ŝ t̂ gA eK e' δᵣ δω z₁ l₁ D R gR zz =
    T≅-tr (goodLazy (trᶠ (PhM.idCmp H m Q F φ T s t ŝ t̂ gA (⟦ ρ ⟧Sᴿ δᵣ) (ΩS ρ δω) (TrG.ẑ₁ ρ C' T s t ŝ t̂ gA eK e' δᵣ δω z₁ l₁) (TrG.l̂₁ ρ C' T s t ŝ t̂ gA eK e' δᵣ δω z₁ l₁)) R) (goodTr (PhM.idCmp H m Q F φ T s t ŝ t̂ gA (⟦ ρ ⟧Sᴿ δᵣ) (ΩS ρ δω) (TrG.ẑ₁ ρ C' T s t ŝ t̂ gA eK e' δᵣ δω z₁ l₁) (TrG.l̂₁ ρ C' T s t ŝ t̂ gA eK e' δᵣ δω z₁ l₁)) R (goodId T s t ŝ t̂ gA (⟦ ρ ⟧Sᴿ δᵣ) (ΩS ρ δω) (TrG.ẑ₁ ρ C' T s t ŝ t̂ gA eK e' δᵣ δω z₁ l₁) (TrG.l̂₁ ρ C' T s t ŝ t̂ gA eK e' δᵣ δω z₁ l₁)) gR) _)
      (ptI-T′ ρ C' T s t ŝ t̂ gA eK e' δᵣ δω z₁ l₁ D zz)

  -- The point equation at the chain datum, in PtG.ptG's form (generic: at
  -- an instance, IdPt meets the Σ form of a stored family only here).
  iiG′ : {X Y : Con} (ρ : Sub X Y) {K' : Ty X} (C' : Ty (X ▷ K'))
        {A : Ty Y} (T : Ty (Y ▷ A)) (s t : Tm Y A)
        (ŝ : Tm Y (T [ ⟨ s ⟩ ]T)) (t̂ : Tm Y (T [ ⟨ t ⟩ ]T)) (gA : GrG T)
        (eK : K' ≈ Id A s t [ ρ ]T) (e' : C' ≈ IdTr.IdT T s t ŝ t̂ [ ρ ↑ ∘ cc eK ]T)
        {δ₁ : I₁.⟦ X ⟧C} {δ₂ : I₂.⟦ X ⟧C} (δᵣ : ⟦ X ⟧Cᴿ δ₁ δ₂) (δω : ΩC X δ₂)
        (z₁ : I₁.⟦ K' ⟧T δ₁) (l₁ : I₁.⟦ C' ⟧T (δ₁ , z₁))
        (D : PtG.GT.CA H m Q F φ ρ C' T s t ŝ t̂ gA eK e' δᵣ δω z₁ l₁
             ≡ᶠ AtG.rdG T s t ŝ t̂ gA {I₁.⟦ ρ ⟧S δ₁} {I₂.⟦ ρ ⟧S δ₂} (⟦ ρ ⟧Sᴿ δᵣ) (ΩS ρ δω)
                        (TrG.ẑ₁ ρ C' T s t ŝ t̂ gA eK e' δᵣ δω z₁ l₁) (TrG.l̂₁ ρ C' T s t ŝ t̂ gA eK e' δᵣ δω z₁ l₁))
        {U₂ : Set} {Uᵣ Uω : U₂ → Set}
        (R : Cmp (Id A s t) (⟦ ρ ⟧Sᴿ δᵣ) (ΩS ρ δω) (TrG.ẑ₁ ρ C' T s t ŝ t̂ gA eK e' δᵣ δω z₁ l₁) ≡ᶠ Σ U₂ (λ a → Uᵣ a × Uω a))
        (gR : Good R)
        (zz : TrG.CmpPt ρ C' T s t ŝ t̂ gA eK e' δᵣ δω z₁ l₁) (xx : Σ U₂ (λ a → Uᵣ a × Uω a)) (zx : T≅ zz xx)
      → coeᶠ (apᶠ IdPt D) (PtG.GT.ptA H m Q F φ ρ C' T s t ŝ t̂ gA eK e' δᵣ δω z₁ l₁ zz) ≡ coeᶠ (symᶠ (lazyᶠ (trᶠ (PhM.idCmp H m Q F φ T s t ŝ t̂ gA (⟦ ρ ⟧Sᴿ δᵣ) (ΩS ρ δω) (TrG.ẑ₁ ρ C' T s t ŝ t̂ gA eK e' δᵣ δω z₁ l₁) (TrG.l̂₁ ρ C' T s t ŝ t̂ gA eK e' δᵣ δω z₁ l₁)) R))) xx
  iiG′ ρ C' T s t ŝ t̂ gA eK e' δᵣ δω z₁ l₁ D R gR zz xx zx =
    ii-gen (lazyᶠ (trᶠ (PhM.idCmp H m Q F φ T s t ŝ t̂ gA (⟦ ρ ⟧Sᴿ δᵣ) (ΩS ρ δω) (TrG.ẑ₁ ρ C' T s t ŝ t̂ gA eK e' δᵣ δω z₁ l₁) (TrG.l̂₁ ρ C' T s t ŝ t̂ gA eK e' δᵣ δω z₁ l₁)) R)) (coeᶠ (apᶠ IdPt D) (PtG.GT.ptA H m Q F φ ρ C' T s t ŝ t̂ gA eK e' δᵣ δω z₁ l₁ zz)) xx
           (T≅→≡ (T≅-tr (finG′ ρ C' T s t ŝ t̂ gA eK e' δᵣ δω z₁ l₁ D R gR zz) zx))

  module At {γ₁ : I₁.⟦ Ξ ⟧C} {γ₂ : I₂.⟦ Ξ ⟧C} (γᵣ : ⟦ Ξ ⟧Cᴿ γ₁ γ₂) (ω : ΩC Ξ γ₂)
            (w : Wrd zero) (x : Ob) (h : H x (fstWrd zero w)) (z : Ob) (k : H z x)
            (ŵ : Q (I₂.⟦ fstW (suc (suc zero)) ⟧o (Wd.At.W₂ H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) ((w , x , h) , z , k))) tt)
            (c₁ : I₁.⟦ ΠW (suc (suc zero)) (Lvl.B (tower (suc zero))) ⟧T γ₁) where

    ŵk : Q x tt
    ŵk = F z x k tt ŵ

    -- The chain's point over the word.
    Wpt : Pt (Ξ ▷W suc (suc zero))
    Wpt = mkP (Wd.At.W₁ H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) ((w , x , h) , z , k)) (Wd.At.W₂ H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) ((w , x , h) , z , k))
              (Wd.At.Wᵣ H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) ((w , x , h) , z , k)) (Wd.At.Wω H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) ((w , x , h) , z , k) ŵ)

    P' : ⟦ σΨ ⟧P (⟦ rst ⟧P Wpt) ≡ᶠ PvF w x h ŵk
    P' = reflᶠ

    module UL0 = KPsi.UL H m Q F φ z x ŵ k ŵk reflᶠ (tower zero)
    module APs = Ap.AL H m Q F φ (wk {A = ΠW (suc zero) (Lvl.B (tower zero))}) γᵣ ω

    -- The chain datum in idCmp's spelling (inline: IdPt at a name of it is
    -- compared with IdPt at its body by unfolding both).
    opaque
      D₁ : GT.CA {𝒞C (ε ▷W suc zero)} {V} dX {bodyα [ 𝒞p (ε ▷W suc zero) ]T} (𝒞T bodyα) {hom xV cV [ id ]T} (homT {a = xV} {b = cV} id yV wxV wcV) sV tV ŝV t̂V grV eK e' {(I₁.⟦ Next.κ (tower zero) ⟧S (Wd.At.W₁ H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) ((w , x , h) , z , k)))} {(I₂.⟦ Next.κ (tower zero) ⟧S (Wd.At.W₂ H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) ((w , x , h) , z , k)))} (⟦ Next.κ (tower zero) ⟧Sᴿ (Wd.At.Wᵣ H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) ((w , x , h) , z , k))) (ΩS (Next.κ (tower zero)) (Wd.At.Wω H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) ((w , x , h) , z , k) ŵ)) (I₁.⟦ Next.u (tower zero) ⟧t (Wd.At.W₁ H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) ((w , x , h) , z , k))) (Wd.At.ap₁ H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) (Lvl.B (tower (suc zero))) c₁ ((w , x , h) , z , k)) ≡ᶠ (AtG.rdG (homT {a = xV} {b = cV} id yV wxV wcV) sV tV ŝV t̂V grV {I₁.⟦ dX ⟧S (I₁.⟦ Next.κ (tower zero) ⟧S (Wd.At.W₁ H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) ((w , x , h) , z , k)))} {I₂.⟦ dX ⟧S (I₂.⟦ Next.κ (tower zero) ⟧S (Wd.At.W₂ H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) ((w , x , h) , z , k)))} (⟦ dX ⟧Sᴿ (⟦ Next.κ (tower zero) ⟧Sᴿ (Wd.At.Wᵣ H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) ((w , x , h) , z , k)))) (ΩS dX (ΩS (Next.κ (tower zero)) (Wd.At.Wω H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) ((w , x , h) , z , k) ŵ))) (TrG.ẑ₁ {𝒞C (ε ▷W suc zero)} {V} dX {bodyα [ 𝒞p (ε ▷W suc zero) ]T} (𝒞T bodyα) {hom xV cV [ id ]T} (homT {a = xV} {b = cV} id yV wxV wcV) sV tV ŝV t̂V grV eK e' {(I₁.⟦ Next.κ (tower zero) ⟧S (Wd.At.W₁ H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) ((w , x , h) , z , k)))} {(I₂.⟦ Next.κ (tower zero) ⟧S (Wd.At.W₂ H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) ((w , x , h) , z , k)))} (⟦ Next.κ (tower zero) ⟧Sᴿ (Wd.At.Wᵣ H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) ((w , x , h) , z , k))) (ΩS (Next.κ (tower zero)) (Wd.At.Wω H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) ((w , x , h) , z , k) ŵ)) (I₁.⟦ Next.u (tower zero) ⟧t (Wd.At.W₁ H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) ((w , x , h) , z , k))) (Wd.At.ap₁ H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) (Lvl.B (tower (suc zero))) c₁ ((w , x , h) , z , k))) (TrG.l̂₁ {𝒞C (ε ▷W suc zero)} {V} dX {bodyα [ 𝒞p (ε ▷W suc zero) ]T} (𝒞T bodyα) {hom xV cV [ id ]T} (homT {a = xV} {b = cV} id yV wxV wcV) sV tV ŝV t̂V grV eK e' {(I₁.⟦ Next.κ (tower zero) ⟧S (Wd.At.W₁ H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) ((w , x , h) , z , k)))} {(I₂.⟦ Next.κ (tower zero) ⟧S (Wd.At.W₂ H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) ((w , x , h) , z , k)))} (⟦ Next.κ (tower zero) ⟧Sᴿ (Wd.At.Wᵣ H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) ((w , x , h) , z , k))) (ΩS (Next.κ (tower zero)) (Wd.At.Wω H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) ((w , x , h) , z , k) ŵ)) (I₁.⟦ Next.u (tower zero) ⟧t (Wd.At.W₁ H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) ((w , x , h) , z , k))) (Wd.At.ap₁ H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) (Lvl.B (tower (suc zero))) c₁ ((w , x , h) , z , k))))
      D₁ = reflᶠ

    -- The pieces of the path IdPt (chain datum) ≡ᶠ T.
    x' : I₁.⟦ (Id (hom xV cV [ id ]T) sV tV) ⟧T (p₁ (⟦ Ψ ∘ rst ⟧P Wpt))
    x' = coeᶠ (apᶠ (λ q → I₁.⟦ (Id (hom xV cV [ id ]T) sV tV) ⟧T (p₁ q)) (≈sP eO Wpt)) (TrG.ẑ₁ {𝒞C (ε ▷W suc zero)} {V} dX {bodyα [ 𝒞p (ε ▷W suc zero) ]T} (𝒞T bodyα) {hom xV cV [ id ]T} (homT {a = xV} {b = cV} id yV wxV wcV) sV tV ŝV t̂V grV eK e' {(I₁.⟦ Next.κ (tower zero) ⟧S (Wd.At.W₁ H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) ((w , x , h) , z , k)))} {(I₂.⟦ Next.κ (tower zero) ⟧S (Wd.At.W₂ H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) ((w , x , h) , z , k)))} (⟦ Next.κ (tower zero) ⟧Sᴿ (Wd.At.Wᵣ H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) ((w , x , h) , z , k))) (ΩS (Next.κ (tower zero)) (Wd.At.Wω H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) ((w , x , h) , z , k) ŵ)) (I₁.⟦ Next.u (tower zero) ⟧t (Wd.At.W₁ H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) ((w , x , h) , z , k))) (Wd.At.ap₁ H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) (Lvl.B (tower (suc zero))) c₁ ((w , x , h) , z , k)))

    val : coeᶠ (hap I₁.⟦ sym≈ eΨ ⟧≈ (p₁ (⟦ rst ⟧P Wpt))) x' ≅ᶠ WA.ap₁ (suc zero) (Lvl.B (tower zero)) (snd γ₁) (w , x , h)
    val = coe≅ᶠ _ _ ≅∙ (coe≅ᶠ _ _ ≅∙ (coe≅ᶠ _ _ ≅∙ (UL0.u₁L (Wd.At.W₁ H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) ((w , x , h) , z , k))
          ≅∙ APs.AL₁ (suc zero) (Lvl.B (tower zero)) vz (w , x , h))))

    -- The path IdPt (chain datum) ≡ᶠ T: idCmp, the factorisation eO at the chain
    -- point, the conversion eΨ, and the prefix (never named as a whole:
    -- a coercion along a name is compared with its body by evaluating it).

    private
      g34 : Good (trᶠ (convQ (sym≈ eΨ) (⟦ rst ⟧P Wpt) x') (CmpQ≅ bodyα P' val))
      g34 = goodTr (convQ (sym≈ eΨ) (⟦ rst ⟧P Wpt) x') (CmpQ≅ bodyα P' val) (goodConv (sym≈ eΨ) (⟦ rst ⟧P Wpt) x') (goodCQ bodyα P' val)

      g234 : Good (trᶠ (moveQ (Id (hom xV cV [ id ]T) sV tV) (≈sP eO Wpt) (TrG.ẑ₁ {𝒞C (ε ▷W suc zero)} {V} dX {bodyα [ 𝒞p (ε ▷W suc zero) ]T} (𝒞T bodyα) {hom xV cV [ id ]T} (homT {a = xV} {b = cV} id yV wxV wcV) sV tV ŝV t̂V grV eK e' {(I₁.⟦ Next.κ (tower zero) ⟧S (Wd.At.W₁ H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) ((w , x , h) , z , k)))} {(I₂.⟦ Next.κ (tower zero) ⟧S (Wd.At.W₂ H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) ((w , x , h) , z , k)))} (⟦ Next.κ (tower zero) ⟧Sᴿ (Wd.At.Wᵣ H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) ((w , x , h) , z , k))) (ΩS (Next.κ (tower zero)) (Wd.At.Wω H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) ((w , x , h) , z , k) ŵ)) (I₁.⟦ Next.u (tower zero) ⟧t (Wd.At.W₁ H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) ((w , x , h) , z , k))) (Wd.At.ap₁ H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) (Lvl.B (tower (suc zero))) c₁ ((w , x , h) , z , k)))) (trᶠ (convQ (sym≈ eΨ) (⟦ rst ⟧P Wpt) x') (CmpQ≅ bodyα P' val)))
      g234 = goodTr (moveQ (Id (hom xV cV [ id ]T) sV tV) (≈sP eO Wpt) (TrG.ẑ₁ {𝒞C (ε ▷W suc zero)} {V} dX {bodyα [ 𝒞p (ε ▷W suc zero) ]T} (𝒞T bodyα) {hom xV cV [ id ]T} (homT {a = xV} {b = cV} id yV wxV wcV) sV tV ŝV t̂V grV eK e' {(I₁.⟦ Next.κ (tower zero) ⟧S (Wd.At.W₁ H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) ((w , x , h) , z , k)))} {(I₂.⟦ Next.κ (tower zero) ⟧S (Wd.At.W₂ H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) ((w , x , h) , z , k)))} (⟦ Next.κ (tower zero) ⟧Sᴿ (Wd.At.Wᵣ H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) ((w , x , h) , z , k))) (ΩS (Next.κ (tower zero)) (Wd.At.Wω H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) ((w , x , h) , z , k) ŵ)) (I₁.⟦ Next.u (tower zero) ⟧t (Wd.At.W₁ H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) ((w , x , h) , z , k))) (Wd.At.ap₁ H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) (Lvl.B (tower (suc zero))) c₁ ((w , x , h) , z , k)))) (trᶠ (convQ (sym≈ eΨ) (⟦ rst ⟧P Wpt) x') (CmpQ≅ bodyα P' val)) (goodMove (Id (hom xV cV [ id ]T) sV tV) (≈sP eO Wpt) (TrG.ẑ₁ {𝒞C (ε ▷W suc zero)} {V} dX {bodyα [ 𝒞p (ε ▷W suc zero) ]T} (𝒞T bodyα) {hom xV cV [ id ]T} (homT {a = xV} {b = cV} id yV wxV wcV) sV tV ŝV t̂V grV eK e' {(I₁.⟦ Next.κ (tower zero) ⟧S (Wd.At.W₁ H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) ((w , x , h) , z , k)))} {(I₂.⟦ Next.κ (tower zero) ⟧S (Wd.At.W₂ H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) ((w , x , h) , z , k)))} (⟦ Next.κ (tower zero) ⟧Sᴿ (Wd.At.Wᵣ H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) ((w , x , h) , z , k))) (ΩS (Next.κ (tower zero)) (Wd.At.Wω H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) ((w , x , h) , z , k) ŵ)) (I₁.⟦ Next.u (tower zero) ⟧t (Wd.At.W₁ H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) ((w , x , h) , z , k))) (Wd.At.ap₁ H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) (Lvl.B (tower (suc zero))) c₁ ((w , x , h) , z , k)))) g34

    -- The cell's reading at the prefix (the relational cell's, at sw).
    xc : (TvF (snd γ₁) w x h ŵk)
    xc = APs.B.ap₂ (suc zero) (Lvl.B (tower zero)) (I₂.⟦ vz ⟧t γ₂) (w , x , h)
       , APs.FB.apᴿ (suc zero) (Lvl.B (tower zero)) (⟦ vz ⟧tᴿ γᵣ) (w , x , h)
       , APs.FB.ď (suc zero) (Lvl.B (tower zero)) (λ _ → Ωt vz ω) (w , x , h) (APs.B.l⁰ (suc zero) (w , x , h) ŵk)

    -- The free face's components are the cell's reading.
    zWx : T≅ (AtP.zW γᵣ ω w x h z k ŵ c₁) xc
    zWx = t≅ (UL0.u₂L (Wd.At.W₂ H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) ((w , x , h) , z , k)) ≅∙ APs.AL₂ (suc zero) (Lvl.B (tower zero)) vz (w , x , h))
             (UL0.uᵣL (Wd.At.Wᵣ H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) ((w , x , h) , z , k)) ≅∙ APs.ALᵣ (suc zero) (Lvl.B (tower zero)) vz (w , x , h))
             (UL0.uωL (Wd.At.Wω H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) ((w , x , h) , z , k) ŵ) ≅∙ APs.ALω (suc zero) (Lvl.B (tower zero)) vz (w , x , h) _ ŵk (hᶠ reflᶠ reflᶠ))

    -- iiC with PtG's own GT.ptA (iiG′).
    iiC′ : _
    iiC′ = iiG′ {𝒞C (ε ▷W suc zero)} {V} dX {bodyα [ 𝒞p (ε ▷W suc zero) ]T} (𝒞T bodyα) {hom xV cV [ id ]T} (homT {a = xV} {b = cV} id yV wxV wcV) sV tV ŝV t̂V grV eK e' {(I₁.⟦ Next.κ (tower zero) ⟧S (Wd.At.W₁ H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) ((w , x , h) , z , k)))} {(I₂.⟦ Next.κ (tower zero) ⟧S (Wd.At.W₂ H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) ((w , x , h) , z , k)))} (⟦ Next.κ (tower zero) ⟧Sᴿ (Wd.At.Wᵣ H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) ((w , x , h) , z , k))) (ΩS (Next.κ (tower zero)) (Wd.At.Wω H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) ((w , x , h) , z , k) ŵ)) (I₁.⟦ Next.u (tower zero) ⟧t (Wd.At.W₁ H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) ((w , x , h) , z , k))) (Wd.At.ap₁ H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) (Lvl.B (tower (suc zero))) c₁ ((w , x , h) , z , k)) D₁ (trᶠ (moveQ (Id (hom xV cV [ id ]T) sV tV) (≈sP eO Wpt) (TrG.ẑ₁ {𝒞C (ε ▷W suc zero)} {V} dX {bodyα [ 𝒞p (ε ▷W suc zero) ]T} (𝒞T bodyα) {hom xV cV [ id ]T} (homT {a = xV} {b = cV} id yV wxV wcV) sV tV ŝV t̂V grV eK e' {(I₁.⟦ Next.κ (tower zero) ⟧S (Wd.At.W₁ H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) ((w , x , h) , z , k)))} {(I₂.⟦ Next.κ (tower zero) ⟧S (Wd.At.W₂ H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) ((w , x , h) , z , k)))} (⟦ Next.κ (tower zero) ⟧Sᴿ (Wd.At.Wᵣ H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) ((w , x , h) , z , k))) (ΩS (Next.κ (tower zero)) (Wd.At.Wω H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) ((w , x , h) , z , k) ŵ)) (I₁.⟦ Next.u (tower zero) ⟧t (Wd.At.W₁ H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) ((w , x , h) , z , k))) (Wd.At.ap₁ H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) (Lvl.B (tower (suc zero))) c₁ ((w , x , h) , z , k)))) (trᶠ (convQ (sym≈ eΨ) (⟦ rst ⟧P Wpt) x') (CmpQ≅ bodyα P' val))) g234 (AtP.zW γᵣ ω w x h z k ŵ c₁) xc zWx

    -- TrC.liftV's pair at the chain, at vrG r′ and pvG r′ q (PtG.ptG).
    ptC : (aR : ⟦ R₀ ⟧Tᴿ (Wᵣε ((w , x , h) , z , k)) (λ a b e g f → snd γ₁ a b e g f z) (λ a b e g f → snd γ₂ a b e g f z) → IdArg) (D : (r : ⟦ R₀ ⟧Tᴿ (Wᵣε ((w , x , h) , z , k)) (λ a b e g f → snd γ₁ a b e g f z) (λ a b e g f → snd γ₂ a b e g f z)) → _) (Φ : (r : ⟦ R₀ ⟧Tᴿ (Wᵣε ((w , x , h) , z , k)) (λ a b e g f → snd γ₁ a b e g f z) (λ a b e g f → snd γ₂ a b e g f z)) → (TvF (snd γ₁) w x h ŵk) ≡ᶠ IdPt (aR r)) (r' : ⟦ R₀ ⟧Tᴿ (Wᵣε ((w , x , h) , z , k)) (λ a b e g f → snd γ₁ a b e g f z) (λ a b e g f → snd γ₂ a b e g f z)) (q : _)
        → AtP.GoalAt γᵣ ω w x h z k ŵ c₁ aR (TvF (snd γ₁) w x h ŵk) xc Φ (AtP.zW γᵣ ω w x h z k ŵ c₁) r' q
    ptC aR D Φ r' q = AtP.ptG γᵣ ω w x h z k ŵ c₁ aR D (TvF (snd γ₁) w x h ŵk) xc Φ (AtP.zW γᵣ ω w x h z k ŵ c₁) _ D₁ _ iiC′ r' q
