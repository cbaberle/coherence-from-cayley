{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- The path between the free face's points at the cell and at the fixed datum
-- follows from one equation at the cell's own datum, for generic data.
--
--   coe-tr, pairMv, unD   generic outer-K moves: coercions compose; a
--                         pair (a , u) moves along an outer path of data
--                         a ≡ᶠ b; a point equation through an outer path
--                         of data is one at the source;
--   GT (generic in ρ, TrC's telescope without vᵣ and pv):
--     𝔽g, τg, Bg          the point type over a V-point (a named family),
--                         the transport along an inner path of V-points
--                         (rdG-path's forward map), and the datum;
--     CA, ptA             the chain datum and ptE's forward map, read off
--                         TrG.ptE's type (so every use has one spelling);
--     Goal, pairT         TrC.liftV's (datum , point) pair at f r′ along
--                         p ∙ ap f q is (aR r′ , coeᶠ (Φ r′) x), from
--                         outer paths D : Bg (f r) ≡ᶠ aR r, D₁ : CA ≡ᶠ aC,
--                         Φ r : T ≡ᶠ IdPt (aR r), Φc : T ≡ᶠ IdPt aC, the
--                         point equation ii (ptA z through D₁ is coeᶠ Φc x),
--                         and the transport fact h0 along p ∙ refl;
--   PtG.AtP (the chain, at any relational point γᵣ and word):
--     hLg                 LevelZero.Step10.L1τ at the chain point, over 𝔽g;
--     GoalAt, zW          Goal at vrG and pvG (LevelZero.Step09), and the
--                         free-face point, named for the instance;
--     ptG                 GoalAt by pairT, with p := LevelZero.Step13's p₀,
--                         h0 := hLg, and e := LevelZero.Step13's pvGβ.
--
-- At the instance (LevelZero.Step21), GoalAt at the chain of a cell, in this
-- module's spelling, is accepted where LevelZero.Step19.kcore0V expects the
-- pair path in LevelZero.Step07's spelling, in seconds.
--
-- Every point type here is IdPt of a variable datum (aR r, aC) or one
-- read off a stored type (CA, 𝔽g): a fresh spelling such as
-- IdPt (TrG.rd̂ …), compared with ptE's codomain, costs past 60 s and
-- 20 GB, though the data agree by reflᶠ in milliseconds.  Cross
-- spellings are bridged by the IdArg-level paths D and D₁ (reflᶠ at the
-- instance).
------------------------------------------------------------------------

module Cayley.Comparison.FreeFace.LevelZero.Step14 where

open import Cayley.Foundations.Prelude hiding (⟨_⟩ ; id ; _∘_)
open import Cayley.Correctness.Syntax.Base
open Syntax
open import Cayley.Correctness.Translation.Words using (zero ; suc ; _▷W_ ; fstW ; ΠW)
open import Cayley.Correctness.Syntax.RelationalModel using (module RelModel)
open import Cayley.Correctness.Evaluation.StrictLifts using (module OmegaF)
open import Cayley.Correctness.Translation.Tower using (tower ; module Next)
import Cayley.Recursion.Step as RCo
open import Cayley.Comparison.FreeFace.Generic.Step01 using (module Wd)
open import Cayley.Comparison.FreeFace.LevelZero.Step02 using (Ŷ₀ ; Ξ ; rst ; R₀ ; module RootR)
open import Cayley.Comparison.FreeFace.LevelZero.Step03 using (Ψ)
open import Cayley.Comparison.Support.LevelZero.Body using (V ; dX ; yV ; xV ; cV ; wxV ; wcV)
open import Cayley.Comparison.Support.LevelZero.Transport using (sV ; tV ; ŝV ; t̂V ; eK ; e')
import Cayley.Comparison.Support.LevelZero.Transport as LevelZeroTransport
open import Cayley.Comparison.Support.LevelZero.TransportGeneric using (module GenB)
open import Cayley.Comparison.Support.LevelZero.Statement using (IdArg ; IdPt)
open import Cayley.Correctness.Translation.Translation using (𝒞T)
open import Cayley.Correctness.Translation.Kernel using (homT)
open import Cayley.Correctness.Translation.Words using (bodyα)
open import Cayley.Correctness.Translation.Tower using (Lvl)
open import Cayley.Comparison.FreeFace.LevelZero.Step09 using (eO ; module VrM)
open import Cayley.Comparison.FreeFace.LevelZero.Step10 using (coe-uip ; ≡ᶠ→≡ ; L1τ)
open import Cayley.Correctness.Syntax.Conversions using (⟨_⟩ ; cc)
open import Cayley.Correctness.Translation.Generic using (module IdTr)
open import Cayley.Comparison.FreeFace.LevelZero.Step13 using (module PtM)
open import Cayley.Comparison.FreeFace.LevelZero.Step07 using (codPair)

------------------------------------------------------------------------
-- Generic moves.

coe-tr : {A B C : Set} (P : A ≡ᶠ B) (P' : B ≡ᶠ C) (x : A) → coeᶠ P' (coeᶠ P x) ≡ coeᶠ (trᶠ P P') x
coe-tr reflᶠ reflᶠ x = refl

pairMv : {a b : IdArg} (D : a ≡ᶠ b) {T : Set} (Φ : T ≡ᶠ IdPt b) (x : T) {u : IdPt a}
       → u ≡ coeᶠ (trᶠ Φ (apᶠ IdPt (symᶠ D))) x → _≡_ {A = Σ IdArg IdPt} (a , u) (b , coeᶠ Φ x)
pairMv {a} reflᶠ Φ x h = ap (λ v → (a , v)) (h ∙ ≡ᶠ→≡ (coe-uip (trᶠ Φ reflᶠ) Φ x))

-- The codomain of an equivalence into a point type, and its datum.
CodA : {A : Set} {a : IdArg} → A ≃ IdPt a → IdArg
CodA {a = a} _ = a

unD : {a b : IdArg} (D : a ≡ᶠ b) {T : Set} (Φc : T ≡ᶠ IdPt b) (x : T) (u : IdPt a)
    → coeᶠ (apᶠ IdPt D) u ≡ coeᶠ Φc x → u ≡ coeᶠ (trᶠ Φc (apᶠ IdPt (symᶠ D))) x
unD reflᶠ Φc x u h = h ∙ ≡ᶠ→≡ (coe-uip Φc (trᶠ Φc reflᶠ) x)

module PtG {Ob : Set} (H : Ob → Ob → Set) (m : (a b c : Ob) → H b c → H a b → H a c)
           (Q : Ob → ⊤ → Set)
           (F : (a b : Ob) → H a b → RCo.Fam Ob Q a b)
           (φ : (a b c : Ob) (g : H b c) (f : H a b)
              → F a c (m a b c g f) ≡ RCo.famcomp Ob Q a b c (F b c g) (F a b f)) where

  open RelModel H (RCo.Fam Ob Q) m (RCo.famcomp Ob Q) F φ
  open OmegaF Q tt using (ΩC ; ΩS ; Ωt)
  open GenB H m Q F φ using (GrG ; module AtG ; module TrG ; module TrC ; rdG-path)
  open LevelZeroTransport.Tr H m Q F φ using (grV)
  open Wd H m Q F φ using (Wrd ; fstWrd)
  open RootR H m Q F φ using (Wᵣε)
  open VrM H m Q F φ using (vrG ; pvG ; rst₁ ; rst₂ ; rstᵣ)

  open PtM H m Q F φ using (module At)

  -- Generic in ρ (TrC's telescope without vᵣ and pv): the point type
  -- over a V-point, as a named family, its transport, and the move.
  module GT {X Y : Con} (ρ : Sub X Y) {K' : Ty X} (C' : Ty (X ▷ K'))
            {A : Ty Y} (T : Ty (Y ▷ A)) (s t : Tm Y A)
            (ŝ : Tm Y (T [ ⟨ s ⟩ ]T)) (t̂ : Tm Y (T [ ⟨ t ⟩ ]T)) (gA : GrG T)
            (eK : K' ≈ Id A s t [ ρ ]T) (e' : C' ≈ IdTr.IdT T s t ŝ t̂ [ ρ ↑ ∘ cc eK ]T)
            {δ₁ : I₁.⟦ X ⟧C} {δ₂ : I₂.⟦ X ⟧C} (δᵣ : ⟦ X ⟧Cᴿ δ₁ δ₂) (δω : ΩC X δ₂)
            (z₁ : I₁.⟦ K' ⟧T δ₁) (l₁ : I₁.⟦ C' ⟧T (δ₁ , z₁)) where

    𝔽g : ⟦ Y ⟧Cᴿ (I₁.⟦ ρ ⟧S δ₁) (I₂.⟦ ρ ⟧S δ₂) → Set
    𝔽g v = IdPt (AtG.rdG T s t ŝ t̂ gA {I₁.⟦ ρ ⟧S δ₁} {I₂.⟦ ρ ⟧S δ₂} v (ΩS ρ δω) (TrG.ẑ₁ ρ C' T s t ŝ t̂ gA eK e' δᵣ δω z₁ l₁) (TrG.l̂₁ ρ C' T s t ŝ t̂ gA eK e' δᵣ δω z₁ l₁))

    τg : {v v' : ⟦ Y ⟧Cᴿ (I₁.⟦ ρ ⟧S δ₁) (I₂.⟦ ρ ⟧S δ₂)} → v ≡ v' → 𝔽g v → 𝔽g v'
    τg pv = fst (fst (rdG-path T s t ŝ t̂ gA {I₁.⟦ ρ ⟧S δ₁} {I₂.⟦ ρ ⟧S δ₂} pv (ΩS ρ δω) (TrG.ẑ₁ ρ C' T s t ŝ t̂ gA eK e' δᵣ δω z₁ l₁) (TrG.l̂₁ ρ C' T s t ŝ t̂ gA eK e' δᵣ δω z₁ l₁)))

    Bg : ⟦ Y ⟧Cᴿ (I₁.⟦ ρ ⟧S δ₁) (I₂.⟦ ρ ⟧S δ₂) → IdArg
    Bg v = AtG.rdG T s t ŝ t̂ gA {I₁.⟦ ρ ⟧S δ₁} {I₂.⟦ ρ ⟧S δ₂} v (ΩS ρ δω) (TrG.ẑ₁ ρ C' T s t ŝ t̂ gA eK e' δᵣ δω z₁ l₁) (TrG.l̂₁ ρ C' T s t ŝ t̂ gA eK e' δᵣ δω z₁ l₁)

    G₁ : IdPt (TrG.rd̂ ρ C' T s t ŝ t̂ gA eK e' δᵣ δω z₁ l₁) ≡ᶠ 𝔽g (⟦ ρ ⟧Sᴿ δᵣ)
    G₁ = reflᶠ

    G₂ : (v : ⟦ Y ⟧Cᴿ (I₁.⟦ ρ ⟧S δ₁) (I₂.⟦ ρ ⟧S δ₂)) → IdPt (Bg v) ≡ᶠ 𝔽g v
    G₂ v = reflᶠ

    -- The chain datum and point, read off ptE (so that every use has
    -- one spelling), and the goal.
    CA : IdArg
    CA = CodA (TrG.ptE ρ C' T s t ŝ t̂ gA eK e' δᵣ δω z₁ l₁)

    ptA : TrG.CmpPt ρ C' T s t ŝ t̂ gA eK e' δᵣ δω z₁ l₁ → IdPt CA
    ptA z = fst (TrG.ptE ρ C' T s t ŝ t̂ gA eK e' δᵣ δω z₁ l₁) z

    Goal : {Rv : Set} (f : Rv → ⟦ Y ⟧Cᴿ (I₁.⟦ ρ ⟧S δ₁) (I₂.⟦ ρ ⟧S δ₂)) (aR : Rv → IdArg) {Tt : Set} (Φ : (r : Rv) → Tt ≡ᶠ IdPt (aR r)) (x : Tt)
           (r' : Rv) (pv : ⟦ ρ ⟧Sᴿ δᵣ ≡ f r') (z : TrG.CmpPt ρ C' T s t ŝ t̂ gA eK e' δᵣ δω z₁ l₁) → Set₁
    Goal f aR Φ x r' pv z = codPair (TrC.liftV ρ C' T s t ŝ t̂ gA eK e' δᵣ δω z₁ l₁ (f r') pv z) ≡ (aR r' , coeᶠ (Φ r') x)

    -- TrC.liftV's pair at f r′ along p ∙ ap f q, from the point
    -- equation ii at ⟦ ρ ⟧ δ (through any datum aC) and the transport
    -- fact h0 along p ∙ refl (for any outer paths at its ends).
    pairT : {Rv : Set} (f : Rv → ⟦ Y ⟧Cᴿ (I₁.⟦ ρ ⟧S δ₁) (I₂.⟦ ρ ⟧S δ₂)) (aR : Rv → IdArg) (D : (r : Rv) → Bg (f r) ≡ᶠ aR r)
            {Tt : Set} (Φ : (r : Rv) → Tt ≡ᶠ IdPt (aR r)) (x : Tt)
            {r₀ : Rv} (p : ⟦ ρ ⟧Sᴿ δᵣ ≡ f r₀) (z : TrG.CmpPt ρ C' T s t ŝ t̂ gA eK e' δᵣ δω z₁ l₁)
            (aC : IdArg) (D₁ : CA ≡ᶠ aC) (Φc : Tt ≡ᶠ IdPt aC)
            (ii : coeᶠ (apᶠ IdPt D₁) (ptA z) ≡ coeᶠ Φc x)
            (h0 : (Φc' : Tt ≡ᶠ 𝔽g (⟦ ρ ⟧Sᴿ δᵣ)) (Φt : Tt ≡ᶠ 𝔽g (f r₀)) → τg (p ∙ refl) (coeᶠ Φc' x) ≡ coeᶠ Φt x)
            {r' : Rv} (q : r₀ ≡ r') {pv : ⟦ ρ ⟧Sᴿ δᵣ ≡ f r'} (e : pv ≡ p ∙ ap f q)
          → Goal f aR Φ x r' pv z
    pairT f aR D Φ x {r₀} p z aC D₁ Φc ii h0 refl refl =
      pairMv (D r₀) (Φ r₀) x
        (ap (λ u → τg (p ∙ refl) (coeᶠ G₁ u)) (unD D₁ Φc x _ ii)
         ∙ ap (τg (p ∙ refl)) (coe-tr (trᶠ Φc (apᶠ IdPt (symᶠ D₁))) G₁ x)
         ∙ h0 (trᶠ (trᶠ Φc (apᶠ IdPt (symᶠ D₁))) G₁) (trᶠ (trᶠ (Φ r₀) (apᶠ IdPt (symᶠ (D r₀)))) (G₂ (f r₀)))
         ∙ ≡ᶠ→≡ (coe-uip (trᶠ (trᶠ (Φ r₀) (apᶠ IdPt (symᶠ (D r₀)))) (G₂ (f r₀))) (trᶠ (Φ r₀) (apᶠ IdPt (symᶠ (D r₀)))) x))

  module AtP {γ₁ : I₁.⟦ Ξ ⟧C} {γ₂ : I₂.⟦ Ξ ⟧C} (γᵣ : ⟦ Ξ ⟧Cᴿ γ₁ γ₂) (ω : ΩC Ξ γ₂)
            (w : Wrd zero) (x : Ob) (h : H x (fstWrd zero w)) (z : Ob) (k : H z x)
            (ŵ : Q (I₂.⟦ fstW (suc (suc zero)) ⟧o (Wd.At.W₂ H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) ((w , x , h) , z , k))) tt)
            (c₁ : I₁.⟦ ΠW (suc (suc zero)) (Lvl.B (tower (suc zero))) ⟧T γ₁) where

    open At {γ₁} {γ₂} γᵣ ω w x h z k ŵ c₁ using (p₀ ; pvGβ)

    opaque
      unfolding vrG p₀

      hLg : (T : Set) (xT : T) (Φc : T ≡ᶠ GT.𝔽g dX (𝒞T bodyα) (homT {a = xV} {b = cV} id yV wxV wcV) sV tV ŝV t̂V grV eK e' {I₁.⟦ Next.κ (tower zero) ⟧S (Wd.At.W₁ H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) ((w , x , h) , z , k))} {I₂.⟦ Next.κ (tower zero) ⟧S (Wd.At.W₂ H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) ((w , x , h) , z , k))} (⟦ Next.κ (tower zero) ⟧Sᴿ (Wd.At.Wᵣ H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) ((w , x , h) , z , k))) (ΩS (Next.κ (tower zero)) (Wd.At.Wω H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) ((w , x , h) , z , k) ŵ)) (I₁.⟦ Next.u (tower zero) ⟧t (Wd.At.W₁ H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) ((w , x , h) , z , k))) (Wd.At.ap₁ H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) (Lvl.B (tower (suc zero))) c₁ ((w , x , h) , z , k)) (⟦ dX ⟧Sᴿ (⟦ Next.κ (tower zero) ⟧Sᴿ (Wd.At.Wᵣ H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) ((w , x , h) , z , k))))) (Φt : T ≡ᶠ GT.𝔽g dX (𝒞T bodyα) (homT {a = xV} {b = cV} id yV wxV wcV) sV tV ŝV t̂V grV eK e' {I₁.⟦ Next.κ (tower zero) ⟧S (Wd.At.W₁ H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) ((w , x , h) , z , k))} {I₂.⟦ Next.κ (tower zero) ⟧S (Wd.At.W₂ H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) ((w , x , h) , z , k))} (⟦ Next.κ (tower zero) ⟧Sᴿ (Wd.At.Wᵣ H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) ((w , x , h) , z , k))) (ΩS (Next.κ (tower zero)) (Wd.At.Wω H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) ((w , x , h) , z , k) ŵ)) (I₁.⟦ Next.u (tower zero) ⟧t (Wd.At.W₁ H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) ((w , x , h) , z , k))) (Wd.At.ap₁ H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) (Lvl.B (tower (suc zero))) c₁ ((w , x , h) , z , k)) (vrG γ₁ γ₂ w x h z k (Wᵣε ((w , x , h) , z , k) , (λ a₁ a₂ aᵣ b₁ b₂ bᵣ e₁ e₂ eᵣ g₁ g₂ gᵣ f₁ f₂ fᵣ → snd γᵣ a₁ a₂ aᵣ b₁ b₂ bᵣ e₁ e₂ eᵣ g₁ g₂ gᵣ f₁ f₂ fᵣ z z refl))))
          → GT.τg dX (𝒞T bodyα) (homT {a = xV} {b = cV} id yV wxV wcV) sV tV ŝV t̂V grV eK e' {I₁.⟦ Next.κ (tower zero) ⟧S (Wd.At.W₁ H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) ((w , x , h) , z , k))} {I₂.⟦ Next.κ (tower zero) ⟧S (Wd.At.W₂ H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) ((w , x , h) , z , k))} (⟦ Next.κ (tower zero) ⟧Sᴿ (Wd.At.Wᵣ H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) ((w , x , h) , z , k))) (ΩS (Next.κ (tower zero)) (Wd.At.Wω H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) ((w , x , h) , z , k) ŵ)) (I₁.⟦ Next.u (tower zero) ⟧t (Wd.At.W₁ H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) ((w , x , h) , z , k))) (Wd.At.ap₁ H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) (Lvl.B (tower (suc zero))) c₁ ((w , x , h) , z , k)) (p₀ ∙ refl) (coeᶠ Φc xT) ≡ coeᶠ Φt xT
      hLg T xT Φc Φt = L1τ ⟦ Ξ ▷W suc (suc zero) ⟧Cᴿ ⟦ Ŷ₀ ⟧Cᴿ ⟦ V ⟧Cᴿ (λ x₁ x₂ xᵣ → ⟦ dX ∘ Next.κ (tower zero) ⟧Sᴿ {x₁} {x₂} xᵣ) I₁.⟦ Ψ ⟧S I₂.⟦ Ψ ⟧S (λ y₁ y₂ yᵣ → ⟦ Ψ ⟧Sᴿ {y₁} {y₂} yᵣ) I₁.⟦ rst ⟧S I₂.⟦ rst ⟧S (λ x₁ x₂ xᵣ → ⟦ rst ⟧Sᴿ {x₁} {x₂} xᵣ) I₁.⟦ eO ⟧≈s I₂.⟦ eO ⟧≈s ⟦ eO ⟧≈sᴿ (Wd.At.Wᵣ H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) ((w , x , h) , z , k)) (rst₁ γ₁ w x h z k) (rst₂ γ₂ w x h z k) (rstᵣ γᵣ ω w x h z k) (GT.𝔽g dX (𝒞T bodyα) (homT {a = xV} {b = cV} id yV wxV wcV) sV tV ŝV t̂V grV eK e' {I₁.⟦ Next.κ (tower zero) ⟧S (Wd.At.W₁ H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) ((w , x , h) , z , k))} {I₂.⟦ Next.κ (tower zero) ⟧S (Wd.At.W₂ H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) ((w , x , h) , z , k))} (⟦ Next.κ (tower zero) ⟧Sᴿ (Wd.At.Wᵣ H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) ((w , x , h) , z , k))) (ΩS (Next.κ (tower zero)) (Wd.At.Wω H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) ((w , x , h) , z , k) ŵ)) (I₁.⟦ Next.u (tower zero) ⟧t (Wd.At.W₁ H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) ((w , x , h) , z , k))) (Wd.At.ap₁ H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) (Lvl.B (tower (suc zero))) c₁ ((w , x , h) , z , k))) (GT.τg dX (𝒞T bodyα) (homT {a = xV} {b = cV} id yV wxV wcV) sV tV ŝV t̂V grV eK e' {I₁.⟦ Next.κ (tower zero) ⟧S (Wd.At.W₁ H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) ((w , x , h) , z , k))} {I₂.⟦ Next.κ (tower zero) ⟧S (Wd.At.W₂ H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) ((w , x , h) , z , k))} (⟦ Next.κ (tower zero) ⟧Sᴿ (Wd.At.Wᵣ H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) ((w , x , h) , z , k))) (ΩS (Next.κ (tower zero)) (Wd.At.Wω H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) ((w , x , h) , z , k) ŵ)) (I₁.⟦ Next.u (tower zero) ⟧t (Wd.At.W₁ H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) ((w , x , h) , z , k))) (Wd.At.ap₁ H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) (Lvl.B (tower (suc zero))) c₁ ((w , x , h) , z , k))) (λ u → refl) Φc Φt xT

    -- The goal at the chain (what ptG proves), named for the instance.
    GoalAt : (aR : ⟦ R₀ ⟧Tᴿ (Wᵣε ((w , x , h) , z , k)) (λ a b e g f → snd γ₁ a b e g f z) (λ a b e g f → snd γ₂ a b e g f z) → IdArg) (T : Set) (xT : T) (Φ : (r : ⟦ R₀ ⟧Tᴿ (Wᵣε ((w , x , h) , z , k)) (λ a b e g f → snd γ₁ a b e g f z) (λ a b e g f → snd γ₂ a b e g f z)) → T ≡ᶠ IdPt (aR r))
             (zz : TrG.CmpPt dX (𝒞T bodyα) (homT {a = xV} {b = cV} id yV wxV wcV) sV tV ŝV t̂V grV eK e' {I₁.⟦ Next.κ (tower zero) ⟧S (Wd.At.W₁ H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) ((w , x , h) , z , k))} {I₂.⟦ Next.κ (tower zero) ⟧S (Wd.At.W₂ H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) ((w , x , h) , z , k))} (⟦ Next.κ (tower zero) ⟧Sᴿ (Wd.At.Wᵣ H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) ((w , x , h) , z , k))) (ΩS (Next.κ (tower zero)) (Wd.At.Wω H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) ((w , x , h) , z , k) ŵ)) (I₁.⟦ Next.u (tower zero) ⟧t (Wd.At.W₁ H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) ((w , x , h) , z , k))) (Wd.At.ap₁ H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) (Lvl.B (tower (suc zero))) c₁ ((w , x , h) , z , k))) (r' : ⟦ R₀ ⟧Tᴿ (Wᵣε ((w , x , h) , z , k)) (λ a b e g f → snd γ₁ a b e g f z) (λ a b e g f → snd γ₂ a b e g f z)) (q : (λ a₁ a₂ aᵣ b₁ b₂ bᵣ e₁ e₂ eᵣ g₁ g₂ gᵣ f₁ f₂ fᵣ → snd γᵣ a₁ a₂ aᵣ b₁ b₂ bᵣ e₁ e₂ eᵣ g₁ g₂ gᵣ f₁ f₂ fᵣ z z refl) ≡ r') → Set₁
    GoalAt aR T xT Φ zz r' q = GT.Goal dX (𝒞T bodyα) (homT {a = xV} {b = cV} id yV wxV wcV) sV tV ŝV t̂V grV eK e' {I₁.⟦ Next.κ (tower zero) ⟧S (Wd.At.W₁ H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) ((w , x , h) , z , k))} {I₂.⟦ Next.κ (tower zero) ⟧S (Wd.At.W₂ H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) ((w , x , h) , z , k))} (⟦ Next.κ (tower zero) ⟧Sᴿ (Wd.At.Wᵣ H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) ((w , x , h) , z , k))) (ΩS (Next.κ (tower zero)) (Wd.At.Wω H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) ((w , x , h) , z , k) ŵ)) (I₁.⟦ Next.u (tower zero) ⟧t (Wd.At.W₁ H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) ((w , x , h) , z , k))) (Wd.At.ap₁ H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) (Lvl.B (tower (suc zero))) c₁ ((w , x , h) , z , k)) (λ r → vrG γ₁ γ₂ w x h z k (Wᵣε ((w , x , h) , z , k) , r)) aR Φ xT r' (pvG γᵣ ω w x h z k r' q) zz

    -- The free-face point at the chain.
    zW : TrG.CmpPt dX (𝒞T bodyα) (homT {a = xV} {b = cV} id yV wxV wcV) sV tV ŝV t̂V grV eK e' {I₁.⟦ Next.κ (tower zero) ⟧S (Wd.At.W₁ H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) ((w , x , h) , z , k))} {I₂.⟦ Next.κ (tower zero) ⟧S (Wd.At.W₂ H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) ((w , x , h) , z , k))} (⟦ Next.κ (tower zero) ⟧Sᴿ (Wd.At.Wᵣ H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) ((w , x , h) , z , k))) (ΩS (Next.κ (tower zero)) (Wd.At.Wω H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) ((w , x , h) , z , k) ŵ)) (I₁.⟦ Next.u (tower zero) ⟧t (Wd.At.W₁ H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) ((w , x , h) , z , k))) (Wd.At.ap₁ H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) (Lvl.B (tower (suc zero))) c₁ ((w , x , h) , z , k))
    zW = I₂.⟦ Next.u (tower zero) ⟧t (Wd.At.W₂ H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) ((w , x , h) , z , k)) , ⟦ Next.u (tower zero) ⟧tᴿ (Wd.At.Wᵣ H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) ((w , x , h) , z , k)) , Ωt (Next.u (tower zero)) (Wd.At.Wω H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) ((w , x , h) , z , k) ŵ)

    -- TrC.liftV's pair at the chain, at vrG r′ and pvG r′ q.
    ptG : (aR : ⟦ R₀ ⟧Tᴿ (Wᵣε ((w , x , h) , z , k)) (λ a b e g f → snd γ₁ a b e g f z) (λ a b e g f → snd γ₂ a b e g f z) → IdArg) (D : (r : ⟦ R₀ ⟧Tᴿ (Wᵣε ((w , x , h) , z , k)) (λ a b e g f → snd γ₁ a b e g f z) (λ a b e g f → snd γ₂ a b e g f z)) → GT.Bg dX (𝒞T bodyα) (homT {a = xV} {b = cV} id yV wxV wcV) sV tV ŝV t̂V grV eK e' {I₁.⟦ Next.κ (tower zero) ⟧S (Wd.At.W₁ H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) ((w , x , h) , z , k))} {I₂.⟦ Next.κ (tower zero) ⟧S (Wd.At.W₂ H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) ((w , x , h) , z , k))} (⟦ Next.κ (tower zero) ⟧Sᴿ (Wd.At.Wᵣ H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) ((w , x , h) , z , k))) (ΩS (Next.κ (tower zero)) (Wd.At.Wω H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) ((w , x , h) , z , k) ŵ)) (I₁.⟦ Next.u (tower zero) ⟧t (Wd.At.W₁ H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) ((w , x , h) , z , k))) (Wd.At.ap₁ H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) (Lvl.B (tower (suc zero))) c₁ ((w , x , h) , z , k)) (vrG γ₁ γ₂ w x h z k (Wᵣε ((w , x , h) , z , k) , r)) ≡ᶠ aR r)
          (T : Set) (xT : T) (Φ : (r : ⟦ R₀ ⟧Tᴿ (Wᵣε ((w , x , h) , z , k)) (λ a b e g f → snd γ₁ a b e g f z) (λ a b e g f → snd γ₂ a b e g f z)) → T ≡ᶠ IdPt (aR r))
          (zz : TrG.CmpPt dX (𝒞T bodyα) (homT {a = xV} {b = cV} id yV wxV wcV) sV tV ŝV t̂V grV eK e' {I₁.⟦ Next.κ (tower zero) ⟧S (Wd.At.W₁ H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) ((w , x , h) , z , k))} {I₂.⟦ Next.κ (tower zero) ⟧S (Wd.At.W₂ H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) ((w , x , h) , z , k))} (⟦ Next.κ (tower zero) ⟧Sᴿ (Wd.At.Wᵣ H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) ((w , x , h) , z , k))) (ΩS (Next.κ (tower zero)) (Wd.At.Wω H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) ((w , x , h) , z , k) ŵ)) (I₁.⟦ Next.u (tower zero) ⟧t (Wd.At.W₁ H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) ((w , x , h) , z , k))) (Wd.At.ap₁ H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) (Lvl.B (tower (suc zero))) c₁ ((w , x , h) , z , k))) (aC : IdArg) (D₁ : GT.CA dX (𝒞T bodyα) (homT {a = xV} {b = cV} id yV wxV wcV) sV tV ŝV t̂V grV eK e' {I₁.⟦ Next.κ (tower zero) ⟧S (Wd.At.W₁ H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) ((w , x , h) , z , k))} {I₂.⟦ Next.κ (tower zero) ⟧S (Wd.At.W₂ H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) ((w , x , h) , z , k))} (⟦ Next.κ (tower zero) ⟧Sᴿ (Wd.At.Wᵣ H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) ((w , x , h) , z , k))) (ΩS (Next.κ (tower zero)) (Wd.At.Wω H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) ((w , x , h) , z , k) ŵ)) (I₁.⟦ Next.u (tower zero) ⟧t (Wd.At.W₁ H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) ((w , x , h) , z , k))) (Wd.At.ap₁ H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) (Lvl.B (tower (suc zero))) c₁ ((w , x , h) , z , k)) ≡ᶠ aC) (Φc : T ≡ᶠ IdPt aC)
          (ii : coeᶠ (apᶠ IdPt D₁) (GT.ptA dX (𝒞T bodyα) (homT {a = xV} {b = cV} id yV wxV wcV) sV tV ŝV t̂V grV eK e' {I₁.⟦ Next.κ (tower zero) ⟧S (Wd.At.W₁ H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) ((w , x , h) , z , k))} {I₂.⟦ Next.κ (tower zero) ⟧S (Wd.At.W₂ H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) ((w , x , h) , z , k))} (⟦ Next.κ (tower zero) ⟧Sᴿ (Wd.At.Wᵣ H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) ((w , x , h) , z , k))) (ΩS (Next.κ (tower zero)) (Wd.At.Wω H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) ((w , x , h) , z , k) ŵ)) (I₁.⟦ Next.u (tower zero) ⟧t (Wd.At.W₁ H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) ((w , x , h) , z , k))) (Wd.At.ap₁ H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) (Lvl.B (tower (suc zero))) c₁ ((w , x , h) , z , k)) zz) ≡ coeᶠ Φc xT)
          (r' : ⟦ R₀ ⟧Tᴿ (Wᵣε ((w , x , h) , z , k)) (λ a b e g f → snd γ₁ a b e g f z) (λ a b e g f → snd γ₂ a b e g f z)) (q : (λ a₁ a₂ aᵣ b₁ b₂ bᵣ e₁ e₂ eᵣ g₁ g₂ gᵣ f₁ f₂ fᵣ → snd γᵣ a₁ a₂ aᵣ b₁ b₂ bᵣ e₁ e₂ eᵣ g₁ g₂ gᵣ f₁ f₂ fᵣ z z refl) ≡ r')
        → GoalAt aR T xT Φ zz r' q
    ptG aR D T xT Φ zz aC D₁ Φc ii r' q =
      GT.pairT dX (𝒞T bodyα) (homT {a = xV} {b = cV} id yV wxV wcV) sV tV ŝV t̂V grV eK e' {I₁.⟦ Next.κ (tower zero) ⟧S (Wd.At.W₁ H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) ((w , x , h) , z , k))} {I₂.⟦ Next.κ (tower zero) ⟧S (Wd.At.W₂ H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) ((w , x , h) , z , k))} (⟦ Next.κ (tower zero) ⟧Sᴿ (Wd.At.Wᵣ H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) ((w , x , h) , z , k))) (ΩS (Next.κ (tower zero)) (Wd.At.Wω H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) ((w , x , h) , z , k) ŵ)) (I₁.⟦ Next.u (tower zero) ⟧t (Wd.At.W₁ H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) ((w , x , h) , z , k))) (Wd.At.ap₁ H m Q F φ {Ξ} {γ₁} {γ₂} γᵣ ω (suc (suc zero)) (Lvl.B (tower (suc zero))) c₁ ((w , x , h) , z , k)) (λ r → vrG γ₁ γ₂ w x h z k (Wᵣε ((w , x , h) , z , k) , r)) aR D Φ xT p₀ zz aC D₁ Φc ii
               (hLg T xT) q (pvGβ r' q)
