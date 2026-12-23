{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- The simplicial model respects J along a morphism of based path spaces, in
-- the form of the conversion rule JN of the outer language.
--
-- With Conversions.Interface and Conversions.Step34, this gives every
-- conversion rule of the language except those of composition, which depend
-- on the graph.
--
--   secRel         base cases moved along e₀, e₀′ and related along σ by
--                  eD, ed are related label by label (coeTc, Hat);
--   ModelConvJN    extends Conversions.Interface.ModelConv with
--                    JNᴹ : coe eC (Jc C′ e₀′ d′) ≈t (Jc C e₀ d) [JN₂ᴹ X Y],
--                  by Conversions.Step36.JNt at the interpreted data.
------------------------------------------------------------------------

module Cayley.Comparison.Model.Conversions.Main where

open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; reflᶠ)
open import Cayley.Comparison.Model.OuterSigma using (ttᵉ ; _,ᵉ_ ; fstᵉ ; sndᵉ)
open import Cayley.Comparison.Model.Contexts
open import Cayley.Comparison.Model.Terms using (ε ; ext ; DSec)
open import Cayley.Comparison.Model.Reindexing using (c-∘ ; c-inv ; CMap ; cmS ; LvlM ; rx)
open import Cayley.Comparison.Model.SectionMaps using (prod)
open import Cayley.Comparison.Model.Substitution using (tx)
open import Cayley.Comparison.Model.Reflexivity using (reflV)
open import Cayley.Comparison.Model.Conversions.Base using (Cv ; coeT)
open import Cayley.Comparison.Model.Conversions.Relations using (Teq)
open import Cayley.Comparison.Model.Conversions.Step04 using (coeTc)
open import Cayley.Comparison.Model.Conversions.Interface using (module ModelConv)
open import Cayley.Comparison.Model.Conversions.Step12 using (Hat)
open import Cayley.Comparison.Model.Conversions.Step13 using (SecRel)
open import Cayley.Comparison.Model.Conversions.Step36 using (JNt)

------------------------------------------------------------------------
-- Base cases related along σ.

secRel : (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw k d} (f : CMap k Δ Γ) (D : DTw k Γ) (D' : DTw k Δ) (t : DSec k Γ D) (t' : DSec k Δ D')
         (eD : Cv k Δ D' (rx k f D)) (ed : Teq k {Γ = Δ} {rx k f D} (coeT k {Γ = Δ} {D'} {rx k f D} eD t') (tx k f D t))
         (B : DTw k Γ) (B' : DTw k Δ) (e₀ : Cv k Γ D B) (e₀' : Cv k Δ D' B')
       → SecRel k f B B' (coeT k {Γ = Γ} {D} {B} e₀ t) (coeT k {Γ = Δ} {D'} {B'} e₀' t')
secRel zero    f D D' t t' eD ed B B' e₀ e₀' = ttᵉ
secRel (suc k) {Δ = Δ} {Γ} f D D' t t' eD ed B B' e₀ e₀' =
  secRel k (fstᵉ f) (fstᵉ D) (fstᵉ D') (fstᵉ t) (fstᵉ t') (fstᵉ eD) (fstᵉ ed) (fstᵉ B) (fstᵉ B') (fstᵉ e₀) (fstᵉ e₀')
  ,ᵉ (λ σ s x → c-∘ (coeTc k {Γ = Γ} {D} {B} e₀ t σ (cmS k (fstᵉ f) σ s) (LvlM.mL (sndᵉ f) σ s x))
                    (c-∘ (Hat k f D t D' t' eD ed σ s x reflᶠ reflᶠ) (c-inv (coeTc k {Γ = Δ} {D'} {B'} e₀' t' σ s x))))

------------------------------------------------------------------------
-- JN in the model.

module ModelConvJN {K d : ℕᵉ} (O : DTw K (ε K {d})) (H : DTw K (prod K (ext K (ε K) O) (ext K (ε K) O))) where

  open ModelConv O H public

  JNᴹ : {Γ Δ : Conᴹ} {A : Tyᴹ Γ} {a : Tmᴹ Γ A} {C : Tyᴹ ((Γ ▷ᴹ A) ▷ᴹ IdVᴹ A a)}
         {D : Tyᴹ Γ} {e₀ : _≈ᴹ_ {Γ} D (C [ reflVᴹ {Γ} {A} a ]Tᴹ)} {d : Tmᴹ Γ D}
         {A' : Tyᴹ Δ} {a' : Tmᴹ Δ A'} {C' : Tyᴹ ((Δ ▷ᴹ A') ▷ᴹ IdVᴹ A' a')}
         {D' : Tyᴹ Δ} {e₀' : _≈ᴹ_ {Δ} D' (C' [ reflVᴹ {Δ} {A'} a' ]Tᴹ)} {d' : Tmᴹ Δ D'}
         {σ : Subᴹ Δ Γ} (eA : _≈ᴹ_ {Δ} A' (A [ σ ]Tᴹ))
         (ea : _≈tᴹ_ {Δ} {A [ σ ]Tᴹ} (coeᴹ {Δ} {A'} {A [ σ ]Tᴹ} eA a') (_[_]tᴹ {A = A} a σ))
         (X : _≈ᴹ_ {(Δ ▷ᴹ A') ▷ᴹ IdVᴹ A' a'} ((A' [ wkᴹ {Δ} {A'} ]Tᴹ) [ wkᴹ {Δ ▷ᴹ A'} {IdVᴹ A' a'} ]Tᴹ)
                   (A [ σ ∘ᴹ wk2ᴹ a' ]Tᴹ))
         (Y : _≈ᴹ_ {(Δ ▷ᴹ A') ▷ᴹ IdVᴹ A' a'} (IdVᴹ A' a' [ wkᴹ {Δ ▷ᴹ A'} {IdVᴹ A' a'} ]Tᴹ)
                   (IdVᴹ A a [ JN₁ᴹ {A = A} a' σ X ]Tᴹ))
         (eC : _≈ᴹ_ {(Δ ▷ᴹ A') ▷ᴹ IdVᴹ A' a'} C' (C [ JN₂ᴹ a a' σ X Y ]Tᴹ))
         (eD : _≈ᴹ_ {Δ} D' (D [ σ ]Tᴹ))
         (ed : _≈tᴹ_ {Δ} {D [ σ ]Tᴹ} (coeᴹ {Δ} {D'} {D [ σ ]Tᴹ} eD d') (_[_]tᴹ {A = D} d σ))
       → _≈tᴹ_ {(Δ ▷ᴹ A') ▷ᴹ IdVᴹ A' a'} {C [ JN₂ᴹ a a' σ X Y ]Tᴹ}
               (coeᴹ {_} {C'} {C [ JN₂ᴹ a a' σ X Y ]Tᴹ} eC (Jcᴹ′ {Δ} {A'} {a'} C' {D'} e₀' d'))
               (_[_]tᴹ {A = C} (Jcᴹ′ {Γ} {A} {a} C {D} e₀ d) (JN₂ᴹ a a' σ X Y))
  JNᴹ {Γ} {Δ} {A} {a} {C} {D} {e₀} {t} {A'} {a'} {C'} {D'} {e₀'} {t'} {σ} eA ea X Y eC eD ed =
    JNt K σ A a A' a' eA ea X Y C C' eC
        (coeT K {Γ = Γ} {D} {rx K (reflV K Γ A a) C} e₀ t) (coeT K {Γ = Δ} {D'} {rx K (reflV K Δ A' a') C'} e₀' t')
        (secRel K σ D D' t t' eD ed (rx K (reflV K Γ A a) C) (rx K (reflV K Δ A' a') C') e₀ e₀')
