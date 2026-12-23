{-# OPTIONS --two-level --without-K #-}

------------------------------------------------------------------------
-- The substitution that puts the canonical worlds and lifts into a
-- translated word: each world is a composite of letters, and each lift is a
-- reflexivity.
--
-- K_{n+4} is the translation of the body of K_{n+3}, over its word W n,
-- at the canonical lifts: each object's world is the composite of the
-- letters below it and a new world k at the word's first object, and
-- each lift is refl.  Canon.κ n is that substitution, from the word
-- extended by the new object z and the world k (Ξ ▷W suc n) into the
-- translated word (𝒞C (Γ ▷W n)), over a substitution θ₀ for the
-- translated prefix with its object y sent to z.
--
-- κ is by recursion on the word: κ (suc n) is κ n composed with τ n,
-- which sends the shorter word's new object to z and its world to the
-- composite h · k, extended by the new object x (world k) and the new
-- letter h (lift refl).  Three facts about κ n are used, each by
-- computation on the two cases of n (ylκ, fκ, wκ).
------------------------------------------------------------------------

module Cayley.Correctness.Translation.CanonicalSubstitution where

open import Agda.Primitive
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
open import Cayley.Correctness.Syntax.Base
open Syntax
open Check using (vh ; wkh)
open import Cayley.Correctness.Syntax.Conversions
open import Cayley.Correctness.Translation.ConversionLemmas
open import Cayley.Correctness.Translation.Kernel
open import Cayley.Correctness.Translation.Translation
open import Cayley.Correctness.Translation.Words

------------------------------------------------------------------------
-- Weakenings and letters of a word.

-- The projection of a word.
wkW : {Ξ : Con} (n : ℕᵉ) → Sub (Ξ ▷W n) Ξ
wkW zero    = wko ∘ (wko ∘ (wko ∘ (wk ∘ wk)))
wkW (suc n) = wkW n ∘ (wko ∘ wk)

-- In Ξ ▷W suc (suc n) = Ξ ▷W n ▷o x ▷ h ▷o z ▷ k: the projection to
-- Ξ ▷W n, and the letters h : hom x (fst n) and k : hom z x.
wW : {Ξ : Con} (n : ℕᵉ) → Sub (Ξ ▷W suc (suc n)) (Ξ ▷W n)
wW n = wko ∘ (wk ∘ (wko ∘ wk))

hvar : {Ξ : Con} (n : ℕᵉ) → Tm (Ξ ▷W suc (suc n)) (hom (os (oso (os oz))) (os (oso (os (oso (fstW n))))))
hvar n = wkh (vh {a = oz} {oso (fstW n)}) (wko ∘ wk)

kvar : {Ξ : Con} (n : ℕᵉ) → Tm (Ξ ▷W suc (suc n)) (hom (os oz) (os (oso (os oz))))
kvar n = vh {a = oz} {oso (os oz)}

-- τ n: the shorter word's new object to z, its world to h · k.
τ : {Ξ : Con} (n : ℕᵉ) → Sub (Ξ ▷W suc (suc n)) (Ξ ▷W suc n)
τ n = (wW n ,o os oz) , coe (sym≈ hom[]) (hvar n · kvar n)

------------------------------------------------------------------------
-- The canonical substitution: the base case (the word of composition)
-- and the step (one more letter), outside the mutual block, which only
-- applies them.

module Prefix {Γ Ξ : Con} (θ₀ : Sub (Ξ ▷o) (𝒞C Γ)) (yl : 𝒞y Γ [ θ₀ ]o ≡ˢ oz) where

  -- The translated prefix over a word, its y the word's new object.
  θW : (n : ℕᵉ) → Sub (Ξ ▷W suc n) (𝒞C Γ)
  θW n = θ₀ ∘ (wkW (suc n) ,o fstW (suc n))

  ylW : (n : ℕᵉ) → 𝒞y Γ [ θW n ]o ≡ˢ fstW (suc n)
  ylW n = apˢ (_[ wkW (suc n) ,o fstW (suc n) ]o) yl

module Base {Γ Ξ : Con} (θ₀ : Sub (Ξ ▷o) (𝒞C Γ)) (yl : 𝒞y Γ [ θ₀ ]o ≡ˢ oz) where

  open Prefix θ₀ yl

  a b c x : Obj (Ξ ▷W suc zero)
  a = os (oso (os (os (oso (oso oz)))))
  b = os (oso (os (os (oso oz))))
  c = os (oso (os (os oz)))
  x = os oz

  g : Tm (Ξ ▷W suc zero) (hom b c)
  g = wkh (vh {a = oso oz} {oz}) (wk ∘ wko ∘ wk)
  f : Tm (Ξ ▷W suc zero) (hom a b)
  f = wkh (vh {a = os (oso (oso oz))} {os (oso oz)}) (wko ∘ wk)
  h : Tm (Ξ ▷W suc zero) (hom x a)
  h = vh

  σa : Sub (Ξ ▷W suc zero) (𝒞C (Γ ▷o))
  σa = SPairoG (𝒞y Γ) (θW zero) a (ylW zero) h
  σb : Sub (Ξ ▷W suc zero) (𝒞C (Γ ▷o ▷o))
  σb = SPairoG (𝒞y (Γ ▷o)) σa b (ylW zero) (f · h)
  σc : Sub (Ξ ▷W suc zero) (𝒞C (Γ ▷o ▷o ▷o))
  σc = SPairoG (𝒞y (Γ ▷o ▷o)) σb c (ylW zero) (g · (f · h))

  g' : Tm (Ξ ▷W suc zero) (hom (oso oz) oz [ 𝒞p (Γ ▷o ▷o ▷o) ]T [ σc ]T)
  g' = coe (sym≈ (tr≈ ([]≈ hom[]) hom[])) g

  ĝ : Tm (Ξ ▷W suc zero) (𝒞T (hom (oso oz) oz) [ σc , g' ]T)
  ĝ = coe (sym≈ (tr≈ (liftT σc g') (IdC (homˢ (ylW zero) reflˢ) (≅→≈t (≅coe ≅∙ pS)) (≅→≈t (≅coe ≅∙ pT)))))
          (rfl (g · (f · h)))
    where
      pS = ≅·ˢ (ylW zero) reflˢ reflˢ (≅coe ≅∙ ≅coe)
               (≅coe ≅∙ ≅[] ≅wkh ≅∙ ≅wko2 ≅∙ ≅vh ≅∙ ≅coe ≅∙ ≅substh (symˢ (ylW zero)) reflˢ)
      pT = ≅coe ≅∙ ≅vh ≅∙ ≅coe ≅∙ ≅substh (symˢ (ylW zero)) reflˢ

  σg : Sub (Ξ ▷W suc zero) (𝒞C (Γ ▷o ▷o ▷o ▷ hom (oso oz) oz))
  σg = (σc , g') , ĝ

  f' : Tm (Ξ ▷W suc zero) (hom (os (oso (oso oz))) (os (oso oz)) [ 𝒞p (Γ ▷o ▷o ▷o ▷ hom (oso oz) oz) ]T [ σg ]T)
  f' = coe (sym≈ (tr≈ ([]≈ hom[]) hom[])) f

  f̂ : Tm (Ξ ▷W suc zero) (𝒞T (hom (os (oso (oso oz))) (os (oso oz))) [ σg , f' ]T)
  f̂ = coe (sym≈ (tr≈ (liftT σg f') (IdC (homˢ (ylW zero) reflˢ) (≅→≈t (≅coe ≅∙ pS)) (≅→≈t (≅coe ≅∙ pT)))))
          (rfl (f · h))
    where
      pS = ≅·ˢ (ylW zero) reflˢ reflˢ (≅coe ≅∙ ≅coe)
               (≅coe ≅∙ ≅[] ≅wkh ≅∙ ≅wk2 ≅∙ ≅[] ≅wkh ≅∙ ≅wko2 ≅∙ ≅[] ≅wkh ≅∙ ≅wko2 ≅∙ ≅vh ≅∙ ≅coe
                ≅∙ ≅substh (symˢ (ylW zero)) reflˢ)
      pT = ≅coe ≅∙ ≅[] ≅wkh ≅∙ ≅wk2 ≅∙ ≅[] ≅wkh ≅∙ ≅wko2 ≅∙ ≅vh ≅∙ ≅coe ≅∙ ≅substh (symˢ (ylW zero)) reflˢ

  κ₀ : Sub (Ξ ▷W suc zero) (𝒞C (Γ ▷W zero))
  κ₀ = (σg , f') , f̂

  -- The world of the word's first object is the new world.
  wκ₀ : 𝒞w (fstW zero) [ κ₀ ]t ≅ vz {Γ = Ξ ▷W zero ▷o} {A = hom oz (oso (fstW zero))}
  wκ₀ = ≅[] ≅wkh ≅∙ ≅wk2 ≅∙ ≅[] ≅wkh ≅∙ ≅wk2 ≅∙ ≅[] ≅wkh ≅∙ ≅wko2 ≅∙ ≅[] ≅wkh ≅∙ ≅wko2
        ≅∙ ≅vh ≅∙ ≅coe ≅∙ ≅substh (symˢ (ylW zero)) reflˢ ≅∙ ≅coe

-- The step: the new object x, with world k, and the new letter h, with
-- lift refl at the composite h · k; from κ at the shorter word and the
-- three facts about it.
module StepG {Γ Ξ : Con} (n : ℕᵉ) (κn : Sub (Ξ ▷W suc n) (𝒞C (Γ ▷W n)))
             (ylκn : 𝒞y (Γ ▷W n) [ κn ]o ≡ˢ fstW (suc n))
             (fκn : fstW n [ 𝒞p (Γ ▷W n) ]o [ κn ]o ≡ˢ os (oso (fstW n)))
             (wκn : 𝒞w (fstW n) [ κn ]t ≅ vz {Γ = Ξ ▷W n ▷o} {A = hom oz (oso (fstW n))}) where

  xo : Obj (Ξ ▷W suc (suc n))
  xo = os (oso (os oz))

  ylS : 𝒞y (Γ ▷W n) [ κn ∘ τ n ]o ≡ˢ os oz
  ylS = apˢ (_[ τ n ]o) ylκn

  fS : fstW n [ 𝒞p (Γ ▷W n) ]o [ κn ∘ τ n ]o ≡ˢ os (oso (os (oso (fstW n))))
  fS = apˢ (_[ τ n ]o) fκn

  σ' : Sub (Ξ ▷W suc (suc n)) (𝒞C (Γ ▷W n ▷o))
  σ' = SPairoG (𝒞y (Γ ▷W n)) (κn ∘ τ n) xo ylS (kvar n)

  h' : Tm (Ξ ▷W suc (suc n)) (hom oz (oso (fstW n)) [ 𝒞p (Γ ▷W n ▷o) ]T [ σ' ]T)
  h' = coe (sym≈ (tr≈ ([]≈ hom[]) hom[])) (substh reflˢ (symˢ fS) (hvar n))

  ĥ : Tm (Ξ ▷W suc (suc n)) (𝒞T (hom oz (oso (fstW n))) [ σ' , h' ]T)
  ĥ = coe (sym≈ (tr≈ (liftT σ' h') (IdC (homˢ ylS fS) (≅→≈t (≅coe ≅∙ pS)) (≅→≈t (≅coe ≅∙ pT)))))
          (rfl (hvar n · kvar n))
    where
      pS = ≅·ˢ ylS reflˢ fS (≅coe ≅∙ ≅coe ≅∙ ≅substh reflˢ (symˢ fS))
               (≅coe ≅∙ ≅vh ≅∙ ≅coe ≅∙ ≅substh (symˢ ylS) reflˢ)
      pT = ≅coe ≅∙ ≅[] ≅wkh ≅∙ ≅wko2 ≅∙ ≅sym ≅[∘] ≅∙ ≅[] wκn ≅∙ ≅vz ≅∙ ≅coe

  κS : Sub (Ξ ▷W suc (suc n)) (𝒞C (Γ ▷W suc n))
  κS = (σ' , h') , ĥ

  wS : 𝒞w (fstW (suc n)) [ κS ]t ≅ vz {Γ = Ξ ▷W suc n ▷o} {A = hom oz (oso (fstW (suc n)))}
  wS = ≅[] ≅wkh ≅∙ ≅wk2 ≅∙ ≅vh ≅∙ ≅coe ≅∙ ≅substh (symˢ ylS) reflˢ ≅∙ ≅coe

------------------------------------------------------------------------
-- The canonical substitution (thin mutual block).

module Canon {Γ Ξ : Con} (θ₀ : Sub (Ξ ▷o) (𝒞C Γ)) (yl : 𝒞y Γ [ θ₀ ]o ≡ˢ oz) where

  κ : (n : ℕᵉ) → Sub (Ξ ▷W suc n) (𝒞C (Γ ▷W n))
  ylκ : (n : ℕᵉ) → 𝒞y (Γ ▷W n) [ κ n ]o ≡ˢ fstW (suc n)
  fκ : (n : ℕᵉ) → fstW n [ 𝒞p (Γ ▷W n) ]o [ κ n ]o ≡ˢ os (oso (fstW n))
  wκ : (n : ℕᵉ) → 𝒞w (fstW n) [ κ n ]t ≅ vz {Γ = Ξ ▷W n ▷o} {A = hom oz (oso (fstW n))}

  κ zero    = Base.κ₀ θ₀ yl
  κ (suc n) = StepG.κS n (κ n) (ylκ n) (fκ n) (wκ n)

  ylκ zero    = Prefix.ylW θ₀ yl zero
  ylκ (suc n) = StepG.ylS n (κ n) (ylκ n) (fκ n) (wκ n)

  fκ zero    = reflˢ
  fκ (suc n) = reflˢ

  wκ zero    = Base.wκ₀ θ₀ yl
  wκ (suc n) = StepG.wS n (κ n) (ylκ n) (fκ n) (wκ n)

------------------------------------------------------------------------
-- The projection of κ is the lift of the prefix's projection along the
-- word (natκ), componentwise.

-- Substitutions into an object extension, componentwise.
≈soV : {Θ Ξ : Con} {σ₁ σ₂ : Sub Θ (Ξ ▷o)} → wko ∘ σ₁ ≈s wko ∘ σ₂ → oz [ σ₁ ]o ≡ˢ oz [ σ₂ ]o → σ₁ ≈s σ₂
≈soV e p = sym≈s id∘ ∙s ∘C ηo refl≈s ∙s ,o∘ ∙s ,oC e ∙s ,oˢ p ∙s sym≈s ,o∘ ∙s ∘C (sym≈s ηo) refl≈s ∙s id∘

-- The projection through a translated letter: its weakening and its variable.
pwk2 : {Γ Δ Θ : Con} {A : Ty Γ} {P : Sub Δ Γ} {S : Sub Θ Δ} {u : Tm Θ (A [ P ]T [ S ]T)}
       {B : Ty (Δ ▷ A [ P ]T)} {v : Tm Θ (B [ S , u ]T)}
     → wk ∘ ((P ↑ ∘ wk {A = B}) ∘ ((S , u) , v)) ≈s P ∘ S
pwk2 = ∘C refl≈s (∘∘ ∙s ∘C refl≈s wk∘,) ∙s sym≈s ∘∘ ∙s ∘C wk∘↑ refl≈s ∙s ∘∘ ∙s ∘C refl≈s wk∘,

pvz2 : {Γ Δ Θ : Con} {A : Ty Γ} {P : Sub Δ Γ} {S : Sub Θ Δ} {u : Tm Θ (A [ P ]T [ S ]T)}
       {B : Ty (Δ ▷ A [ P ]T)} {v : Tm Θ (B [ S , u ]T)}
     → vz [ (P ↑ ∘ wk {A = B}) ∘ ((S , u) , v) ]t ≅ u
pvz2 = ≅sym ≅[∘] ≅∙ ≅[] (≅sym ≅[∘] ≅∙ ≅[] ≅vz↑) ≅∙ ≅[∘] ≅∙ ≅[≈s] wk∘, ≅∙ ≅vz

-- The projection through a translated object.
po2 : {Γ Δ Θ : Con} {P : Sub Δ Γ} {S : Sub Θ Δ} {o : Obj Θ} {B : Ty (Δ ▷o)} {w : Tm Θ (B [ S ,o o ]T)}
    → (P ↑o ∘ wk {A = B}) ∘ ((S ,o o) , w) ≈s (P ∘ S) ,o o
po2 = ∘∘ ∙s ∘C refl≈s wk∘, ∙s ↑o∘,o

-- The lift through a converted letter: its weakening and its variable.
lwk : {Γ Δ Θ : Con} {A : Ty Γ} {L : Sub Δ Γ} {A' : Ty Δ} {e : A' ≈ A [ L ]T} {ρ : Sub Θ (Δ ▷ A')}
    → wk ∘ ((L ↑ ∘ cc e) ∘ ρ) ≈s L ∘ (wk ∘ ρ)
lwk = ∘C refl≈s ∘∘ ∙s sym≈s ∘∘ ∙s ∘C wk∘↑ refl≈s ∙s ∘∘ ∙s ∘C refl≈s wkcc

lvz : {Γ Δ Θ : Con} {A : Ty Γ} {L : Sub Δ Γ} {A' : Ty Δ} {e : A' ≈ A [ L ]T} {ρ : Sub Θ (Δ ▷ A')}
    → vz [ (L ↑ ∘ cc e) ∘ ρ ]t ≅ vz [ ρ ]t
lvz = ≅sym ≅[∘] ≅∙ ≅[] (≅sym ≅[∘] ≅∙ ≅[] ≅vz↑ ≅∙ ≅vzcc)

-- The lift through an object.
lo : {Γ Δ Θ : Con} {L : Sub Δ Γ} {ρ : Sub Θ (Δ ▷o)} → (L ↑o) ∘ ρ ≈s (L ∘ (wko ∘ ρ)) ,o (oz [ ρ ]o)
lo = ∘C ↑o-def refl≈s ∙s ,o∘ ∙s ,oC ∘∘

module NatK {Γ Ξ : Con} (θ₀ : Sub (Ξ ▷o) (𝒞C Γ)) (yl : 𝒞y Γ [ θ₀ ]o ≡ˢ oz)
            (π : Sub Ξ Γ) (nθ : 𝒞p Γ ∘ θ₀ ≈s π ∘ wko) where

  open Canon θ₀ yl
  open Base θ₀ yl using (σa ; σb ; σc ; σg)
  open Prefix θ₀ yl

  natκ : (n : ℕᵉ) → 𝒞p (Γ ▷W n) ∘ κ n ≈s liftW n π ∘ (wko ∘ wk)
  natκ zero = N5
    where
      ρ₅ = wko ∘ wk {A = hom oz (oso (fstW {Ξ} zero))}
      ρ₄ = wk ∘ ρ₅
      ρ₃ = wk ∘ ρ₄
      ρ₂ = wko ∘ ρ₃
      ρ₁ = wko ∘ ρ₂
      ρ₀ = wko ∘ ρ₁
      N0 : 𝒞p Γ ∘ θW zero ≈s π ∘ ρ₀
      N0 = sym≈s ∘∘ ∙s ∘C nθ refl≈s ∙s ∘∘ ∙s ∘C refl≈s wko∘,o
           ∙s ∘C refl≈s (∘∘ ∙s ∘C refl≈s (∘∘ ∙s ∘C refl≈s (∘∘ ∙s ∘C refl≈s ∘∘)))
      N1 : 𝒞p (Γ ▷o) ∘ σa ≈s (π ↑o) ∘ ρ₁
      N1 = ≈soV (∘C refl≈s po2 ∙s wko∘,o ∙s N0 ∙s sym≈s (∘C refl≈s lo ∙s wko∘,o)) reflˢ
      N2 : 𝒞p (Γ ▷o ▷o) ∘ σb ≈s (π ↑o ↑o) ∘ ρ₂
      N2 = ≈soV (∘C refl≈s po2 ∙s wko∘,o ∙s N1 ∙s sym≈s (∘C refl≈s lo ∙s wko∘,o)) reflˢ
      N3 : 𝒞p (Γ ▷o ▷o ▷o) ∘ σc ≈s (π ↑o ↑o ↑o) ∘ ρ₃
      N3 = ≈soV (∘C refl≈s po2 ∙s wko∘,o ∙s N2 ∙s sym≈s (∘C refl≈s lo ∙s wko∘,o)) reflˢ
      N4 : 𝒞p (Γ ▷o ▷o ▷o ▷ hom (oso oz) oz) ∘ σg ≈s ((π ↑o ↑o ↑o) ↑ ∘ cc (sym≈ hom[])) ∘ ρ₄
      N4 = ≈sV (pwk2 ∙s N3 ∙s sym≈s lwk) (pvz2 ≅∙ ≅coe ≅∙ ≅coe ≅∙ ≅[] ≅coe ≅∙ ≅[≈s] ∘∘ ≅∙ ≅sym lvz)
      N5 : 𝒞p (Γ ▷W zero) ∘ κ zero ≈s liftW zero π ∘ ρ₅
      N5 = ≈sV (pwk2 ∙s N4 ∙s sym≈s lwk) (pvz2 ≅∙ ≅coe ≅∙ ≅coe ≅∙ ≅[] ≅coe ≅∙ ≅sym lvz)
  natκ (suc n) =
    ≈sV (pwk2 ∙s ≈soV (∘C refl≈s po2 ∙s wko∘,o ∙s sym≈s ∘∘ ∙s ∘C (natκ n) refl≈s ∙s ∘∘
                       ∙s ∘C refl≈s (∘∘ ∙s ∘C refl≈s wk∘, ∙s wko∘,o)
                       ∙s sym≈s (∘C refl≈s lo ∙s wko∘,o))
                      reflˢ
                ∙s sym≈s lwk)
        (pvz2 ≅∙ ≅coe ≅∙ ≅substh reflˢ (symˢ (StepG.fS n (κ n) (ylκ n) (fκ n) (wκ n)))
         ≅∙ ≅coe ≅∙ ≅[] ≅coe ≅∙ ≅sym lvz)
