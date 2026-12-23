{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- The Cayley translation 𝒞 of the outer language, which sends each cell to
-- the next: an arrow goes to its lift, a path to its normal form, and an
-- identity type to a type of squares.
--
-- It is unary parametricity: every context, type, substitution, term, and
-- conversion has a translation over its projection, and the conversions of
-- the language are preserved.  All clauses are in one mutual block, and each
-- is one application of a definition outside it (Translation.Kernel,
-- Translation.TypeNaturality, Translation.Lambda, Translation.Composition,
-- Translation.JBeta, and Translation.JNaturality).
--
-- Every recursive call is on a pattern variable, and the premises it is made
-- on have small indices: for JN this is why J's base case is at a type of
-- its own (Jc in Syntax.Base).
------------------------------------------------------------------------

module Cayley.Correctness.Translation.Translation where

open import Agda.Primitive
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
open import Agda.Builtin.Unit
open import Cayley.Correctness.Syntax.Base
open Syntax
open Check using (Assocᴸ ; vh ; wkh)
open import Cayley.Correctness.Syntax.Conversions
open import Cayley.Correctness.Translation.Generic
open import Cayley.Correctness.Translation.ConversionLemmas
open import Cayley.Correctness.Translation.Kernel
open import Cayley.Correctness.Translation.TypeNaturality
open import Cayley.Correctness.Translation.Lambda
open import Cayley.Correctness.Translation.Composition
open import Cayley.Correctness.Translation.JBeta
open import Cayley.Correctness.Translation.JNaturality

------------------------------------------------------------------------
-- The translation.

𝒞C : Con → Con
𝒞y : (Γ : Con) → Obj (𝒞C Γ)
𝒞p : (Γ : Con) → Sub (𝒞C Γ) Γ
𝒞b : (Γ : Con) → Sub (𝒞C Γ) ℬ
𝒞w : {Γ : Con} (x : Obj Γ) → Tm (𝒞C Γ) (hom (𝒞y Γ) (x [ 𝒞p Γ ]o))
𝒞T : {Γ : Con} (A : Ty Γ) → Ty (𝒞C Γ ▷ A [ 𝒞p Γ ]T)
𝒞S : {Δ Γ : Con} (σ : Sub Δ Γ) → Sub (𝒞C Δ) (𝒞C Γ)
nat : {Δ Γ : Con} (σ : Sub Δ Γ) → 𝒞p Γ ∘ 𝒞S σ ≈s σ ∘ 𝒞p Δ
yL : {Δ Γ : Con} (σ : Sub Δ Γ) → 𝒞y Γ [ 𝒞S σ ]o ≡ˢ 𝒞y Δ
𝒞t : {Γ : Con} {A : Ty Γ} (t : Tm Γ A) → Tm (𝒞C Γ) (𝒞T A [ ⟨ t [ 𝒞p Γ ]t ⟩ ]T)

-- The path component of the translation of reflV.
rV : {Γ : Con} {A : Ty Γ} (a : Tm Γ A)
   → Tm (𝒞C Γ) (IdV A a [ 𝒞p Γ ↑ ∘ wk ]T [ ⟨ a [ 𝒞p Γ ]t ⟩ , 𝒞t a ]T)
-- The first two components agree with the projection.
K₁ : {Γ : Con} {A : Ty Γ} (a : Tm Γ A) → (𝒞p Γ ↑ ∘ wk) ∘ (⟨ a [ 𝒞p Γ ]t ⟩ , 𝒞t a) ≈s (𝒞p Γ , a [ 𝒞p Γ ]t)

-- The conversion relating a substituted type, translated, to the
-- translated type, substituted.
N₀ : {Δ Γ : Con} (σ : Sub Δ Γ) {A : Ty Γ} → A [ σ ]T [ 𝒞p Δ ]T ≈ A [ 𝒞p Γ ]T [ 𝒞S σ ]T

-- The translation of conversions: of types, along the context
-- conversion of the translated variable; of substitutions; and of terms,
-- up to coercion.
𝒞≈ : {Γ : Con} {A B : Ty Γ} (e : A ≈ B) → 𝒞T A ≈ 𝒞T B [ cc ([]≈ e) ]T
𝒞≈s : {Δ Γ : Con} {σ τ : Sub Δ Γ} (e : σ ≈s τ) → 𝒞S σ ≈s 𝒞S τ
𝒞≈t : {Γ : Con} {A : Ty Γ} {s t : Tm Γ A} (e : s ≈t t) → 𝒞t s ≅ 𝒞t t

-- The translated substitutions preserve the base.
bL : {Δ Γ : Con} (σ : Sub Δ Γ) → 𝒞b Γ ∘ 𝒞S σ ≈s 𝒞b Δ

-- The translated objects are natural.
wL : {Δ Γ : Con} (σ : Sub Δ Γ) (x : Obj Γ) → 𝒞w x [ 𝒞S σ ]t ≅ 𝒞w (x [ σ ]o)

𝒞C ε        = ℬ
𝒞C (Γ ▷ A)  = 𝒞C Γ ▷ A [ 𝒞p Γ ]T ▷ 𝒞T A
𝒞C (Γ ▷o)   = 𝒞C Γ ▷o ▷ hom (oso (𝒞y Γ)) oz

𝒞y ε        = oz
𝒞y (Γ ▷ A)  = os (os (𝒞y Γ))
𝒞y (Γ ▷o)   = os (oso (𝒞y Γ))

𝒞p ε        = ε
𝒞p (Γ ▷ A)  = 𝒞p Γ ↑ ∘ wk
𝒞p (Γ ▷o)   = 𝒞p Γ ↑o ∘ wk

𝒞b ε        = id
𝒞b (Γ ▷ A)  = 𝒞b Γ ∘ wk ∘ wk
𝒞b (Γ ▷o)   = 𝒞b Γ ∘ wko ∘ wk

𝒞w {Γ ▷o} oz      = vh
𝒞w {Γ ▷o} (oso x) = wkh (𝒞w x) (wko ∘ wk)
𝒞w {Γ ▷ A} (os x) = wkh (𝒞w x) (wk ∘ wk)

N₀ σ = []sq (sym≈s (nat σ))

𝒞T {Γ} (hom a b) = homT (𝒞p Γ) (𝒞y Γ) (𝒞w a) (𝒞w b)
𝒞T {Γ} (Id A s t) = IdTr.IdT (𝒞T A) (s [ 𝒞p Γ ]t) (t [ 𝒞p Γ ]t) (𝒞t s) (𝒞t t) [ cc Id[] ]T
𝒞T (IdV {Γ} A a) = IdVTr.IdVT (𝒞T A) (a [ 𝒞p Γ ]t) (𝒞t a) [ cc (EV a (𝒞p Γ) (𝒞T A)) ]T
𝒞T {Γ} (Π A B) = ΠTr.TΠ (A [ 𝒞p Γ ]T) (B [ 𝒞p Γ ↑ ]T) (𝒞T A) (sym≈ [∘]) (𝒞T B) [ cc Π[] ]T
𝒞T {Γ} (Πo B) = ΠoTr.TΠo (𝒞y Γ) (B [ 𝒞p Γ ↑o ]T) (sym≈ [∘]) (𝒞T B) [ cc Πo[] ]T
𝒞T {Δ} (_[_]T {Γ} A σ) = 𝒞T A [ 𝒞S σ ↑ ∘ (wk , coe ([]≈ (N₀ σ)) vz) ]T

K₁ {Γ} a = K₁G (𝒞p Γ) a (𝒞t a)
rV {Γ} {A} a = rVG (𝒞p Γ) a (𝒞t a)
𝒞S id         = id
𝒞S {Δ} ε      = 𝒞b Δ
𝒞S (σ ∘ τ)    = 𝒞S σ ∘ 𝒞S τ
𝒞S wk         = wk ∘ wk
𝒞S wko        = wko ∘ wk
𝒞S {Δ} (_,_ {A = A} σ t) = SPairG (𝒞T A) (𝒞S σ) (N₀ σ) (t [ 𝒞p Δ ]t) (𝒞t t)
𝒞S {Δ} (σ ,o a) = SPairoG _ (𝒞S σ) (a [ 𝒞p Δ ]o) (yL σ) (𝒞w a)
𝒞S (σ ↑)      = (𝒞S σ ↑ ∘ (wk , coe ([]≈ (N₀ σ)) vz)) ↑
𝒞S (σ ↑o)     = SLiftoG _ (𝒞S σ) (yL σ)
𝒞S {Γ} (reflV {A = A} a) = SReflG a (𝒞p Γ) (𝒞T A) (𝒞t a)
nat id = ∘id ∙s sym≈s id∘
nat ε = εη ∙s sym≈s εη
nat (σ ∘ τ) = sym≈s ∘∘ ∙s ∘C (nat σ) refl≈s ∙s ∘∘ ∙s ∘C refl≈s (nat τ) ∙s sym≈s ∘∘
nat wk = sym≈s ∘∘ ∙s ∘C (sym≈s wk∘↑) refl≈s ∙s ∘∘
nat wko = sym≈s ∘∘ ∙s ∘C (sym≈s wko∘↑o) refl≈s ∙s ∘∘
nat {Δ} (_,_ {Γ} {A = A} σ t) = natPairG (𝒞p Γ) (𝒞p Δ) σ t (𝒞T A) (𝒞S σ) (N₀ σ) (𝒞t t) (nat σ)
nat (σ ,o a) = ∘∘ ∙s ∘C refl≈s wk∘, ∙s ↑o∘,o ∙s ,oC (nat σ) ∙s sym≈s ,o∘
nat (_↑ {Γ} {Δ} {A} σ) = natLiftG (𝒞p Γ) (𝒞p Δ) σ (𝒞T A) (𝒞S σ) (N₀ σ) (nat σ)
nat (_↑o {Γ} {Δ} σ) = natLiftoG (𝒞p Γ) (𝒞p Δ) σ (𝒞y Γ) (𝒞S σ) (yL σ) (nat σ)
nat {Γ} (reflV {A = A} a) = natReflG a (𝒞p Γ) (𝒞T A) (𝒞t a)
yLb : (Δ : Con) → oz [ 𝒞b Δ ]o ≡ˢ 𝒞y Δ
yLb ε = reflˢ
yLb (Δ ▷ A) = apˢ (λ z → os (os z)) (yLb Δ)
yLb (Δ ▷o) = apˢ (λ z → os (oso z)) (yLb Δ)

yL id = reflˢ
yL {Δ} ε = yLb Δ
yL (σ ∘ τ) = apˢ (_[ 𝒞S τ ]o) (yL σ) ∙ˢ yL τ
yL wk = reflˢ
yL wko = reflˢ
yL (σ , t) = yL σ
yL (σ ,o a) = yL σ
yL (σ ↑) = apˢ (λ z → os (os z)) (yL σ)
yL (σ ↑o) = apˢ (λ z → os (oso z)) (yL σ)
yL (reflV a) = reflˢ

𝒞t (vz {Γ} {A}) = vzG A (𝒞p Γ) (𝒞T A) (N₀ (wk {A = A}))
𝒞t {Δ} (_[_]t {Γ} {A = A} t σ) = subG t σ (𝒞p Γ) (𝒞p Δ) (𝒞T A) (𝒞S σ) (N₀ σ) (nat σ) (𝒞t t)
𝒞t {Γ} (lam {A = A} {B} t) = lamG t (𝒞p Γ) (𝒞T A) (𝒞T B) (𝒞t t)
𝒞t (unlam {Γ} {A} {B} t) = unlamG t (𝒞p Γ) (𝒞T A) (𝒞T B) (𝒞t t)
𝒞t {Γ} (lamo {B = B} t) = lamoG t (𝒞p Γ) (𝒞y Γ) (𝒞T B) (𝒞t t)
𝒞t (unlamo {Γ} {B} t) = unlamoG t (𝒞p Γ) (𝒞y Γ) (𝒞T B) (𝒞t t)
𝒞t {Γ} (rfl {A = A} a) = rflG a (𝒞p Γ) (𝒞T A) (𝒞t a)
𝒞t (Jc {Γ} {A} {a} C {D} eD d) = JG C eD d (𝒞p Γ) (𝒞T A) (𝒞t a) (𝒞T C) (nat (reflV a)) (N₀ (reflV a)) (𝒞T D) (𝒞≈ eD) (𝒞t d)
𝒞t {Γ} (coe {A = A} {B} e t) = coeG e t (𝒞p Γ) (𝒞T A) (𝒞T B) (𝒞≈ e) (𝒞t t)
𝒞t {Γ} (_·_ {a = a} {b} {c} s t) = compT s t (𝒞p Γ) (𝒞y Γ) (𝒞b Γ) (𝒞w a) (𝒞w b) (𝒞w c) (𝒞t s) (𝒞t t)
bL id = ∘id
bL ε = id∘
bL (σ ∘ τ) = sym≈s ∘∘ ∙s ∘C (bL σ) refl≈s ∙s bL τ
bL wk = sym≈s ∘∘
bL wko = sym≈s ∘∘
bL (σ , t) = ∘∘ ∙s ∘C refl≈s wk∘, ∙s ∘∘ ∙s ∘C refl≈s wk∘, ∙s bL σ
bL (σ ,o a) = ∘∘ ∙s ∘C refl≈s wk∘, ∙s ∘∘ ∙s ∘C refl≈s wko∘,o ∙s bL σ
bL (σ ↑) = ∘∘ ∙s ∘C refl≈s wk∘↑ ∙s sym≈s ∘∘
           ∙s ∘C (∘∘ ∙s ∘C refl≈s wkL ∙s sym≈s ∘∘ ∙s ∘C (bL σ) refl≈s) refl≈s
bL (σ ↑o) = ∘∘ ∙s ∘C refl≈s wk∘, ∙s ∘∘ ∙s ∘C refl≈s wko∘,o ∙s sym≈s ∘∘
            ∙s ∘C (sym≈s ∘∘ ∙s ∘C (bL σ) refl≈s) refl≈s
bL (reflV a) = ∘∘ ∙s ∘C refl≈s wk∘, ∙s ∘∘ ∙s ∘C refl≈s wk∘, ∙s ∘∘ ∙s ∘C refl≈s wk∘,
               ∙s ∘∘ ∙s ∘C refl≈s wk∘, ∙s ∘id

wL id x = ≅[id]
wL ε ()
wL (σ ∘ τ) x = ≅sym ≅[∘] ≅∙ ≅[] (wL σ x) ≅∙ wL τ (x [ σ ]o)
wL wk x = ≅sym ≅coe
wL wko x = ≅sym ≅coe
wL (σ , t) (os x) = ≅[] ≅coe ≅∙ ≅[∘] ≅∙ ≅[≈s] (∘∘ ∙s ∘C refl≈s wk∘, ∙s wk∘,) ≅∙ wL σ x
wL (σ ,o a) oz = ≅vh ≅∙ ≅coe ≅∙ ≅substh (symˢ (yL σ)) reflˢ
wL (σ ,o a) (oso x) = ≅[] ≅coe ≅∙ ≅[∘] ≅∙ ≅[≈s] (∘∘ ∙s ∘C refl≈s wk∘, ∙s wko∘,o) ≅∙ wL σ x
wL (σ ↑) (os x) =
  ≅[] ≅coe ≅∙ ≅[∘] ≅∙ ≅[≈s] (∘∘ ∙s ∘C refl≈s wk∘↑ ∙s sym≈s ∘∘ ∙s ∘C wkL refl≈s ∙s ∘∘)
  ≅∙ ≅sym ≅[∘] ≅∙ ≅[] (wL σ x) ≅∙ ≅sym ≅coe
wL (σ ↑o) oz = ≅vh ≅∙ ≅coe ≅∙ ≅substh (apˢ (λ z → os (oso z)) (symˢ (yL σ))) reflˢ
wL (σ ↑o) (oso x) =
  ≅[] ≅coe ≅∙ ≅[∘] ≅∙ ≅[≈s] (∘∘ ∙s ∘C refl≈s wk∘, ∙s wko∘,o ∙s ∘∘)
  ≅∙ ≅sym ≅[∘] ≅∙ ≅[] (wL σ x) ≅∙ ≅sym ≅coe
wL (reflV a) (os (os x)) =
  ≅[] ≅coe ≅∙ ≅[∘] ≅∙ ≅[] ≅coe ≅∙ ≅[∘]
  ≅∙ ≅[≈s] (∘C refl≈s (∘∘ ∙s ∘C refl≈s wk∘, ∙s wk∘,) ∙s ∘∘ ∙s ∘C refl≈s wk∘, ∙s wk∘,) ≅∙ ≅[id]

𝒞≈ refl≈ = reflC
𝒞≈ (sym≈ e) = symC (𝒞≈ e)
𝒞≈ (tr≈ e e') = trC (𝒞≈ e) (𝒞≈ e')
𝒞≈ ([]≈ {Γ} {Δ} {A} {B} {σ} e) = SubConvG (𝒞p Γ) (𝒞p Δ) σ (𝒞S σ) (𝒞T A) (𝒞T B) e (N₀ σ) (N₀ σ) (𝒞≈ e)
𝒞≈ ([≈s] e) =
  tr≈ ([≈s] (≈sV (wkL ∙s ∘C (𝒞≈s e) refl≈s ∙s sym≈s (sym≈s ∘∘ ∙s ∘C wkL refl≈s ∙s ∘∘ ∙s ∘C refl≈s wk∘,))
                 (vzL ≅∙ ≅coe ≅∙ ≅sym (≅sym ≅[∘] ≅∙ ≅[] (vzL ≅∙ ≅coe) ≅∙ ≅vzcc))))
      (sym≈ [∘])
𝒞≈ [id] = [≈s] (≈sV (wkL ∙s id∘ ∙s sym≈s wk∘,) (vzL ≅∙ ≅coe ≅∙ ≅sym (≅vz ≅∙ ≅coe)))
𝒞≈ ([∘] {Γ} {Δ} {Θ} {A} {σ} {τ}) = CompConvG σ τ (𝒞p Γ) (𝒞p Δ) (𝒞p Θ) (𝒞T A) (𝒞S σ) (𝒞S τ) (N₀ σ) (N₀ τ) (N₀ (σ ∘ τ))
𝒞≈ (Id[] {Γ} {Δ} {A} {s} {t} {σ}) =
  IdSubtr (𝒞S σ) {A [ 𝒞p Γ ]T} (𝒞T A) {A [ σ ]T [ 𝒞p Δ ]T} (N₀ σ)
          {s [ 𝒞p Γ ]t} {t [ 𝒞p Γ ]t} {s [ σ ]t [ 𝒞p Δ ]t} {t [ σ ]t [ 𝒞p Δ ]t}
          {𝒞t s} {𝒞t t} {𝒞t (s [ σ ]t)} {𝒞t (t [ σ ]t)}
          {Id A s t [ 𝒞p Γ ]T} {Id A s t [ σ ]T [ 𝒞p Δ ]T} {Id (A [ σ ]T) (s [ σ ]t) (t [ σ ]t) [ 𝒞p Δ ]T}
          (Id[] {σ = 𝒞p Γ}) (N₀ σ) (Id[] {σ = 𝒞p Δ}) ([]≈ Id[])
          (≅→≈t (≅coe ≅∙ ≅[∘] ≅∙ ≅[≈s] (sym≈s (nat σ)) ≅∙ ≅sym ≅[∘]))
          (≅→≈t (≅coe ≅∙ ≅[∘] ≅∙ ≅[≈s] (sym≈s (nat σ)) ≅∙ ≅sym ≅[∘]))
          ≅coe ≅coe
𝒞≈ (IdC {Γ} {A} {B} {s} {t} {s'} {t'} e es et) =
  IdCtr {𝒞C Γ} {A [ 𝒞p Γ ]T} {B [ 𝒞p Γ ]T} (𝒞T A) (𝒞T B)
        {s [ 𝒞p Γ ]t} {t [ 𝒞p Γ ]t} {s' [ 𝒞p Γ ]t} {t' [ 𝒞p Γ ]t} {𝒞t s} {𝒞t t} {𝒞t s'} {𝒞t t'}
        {Id A s t [ 𝒞p Γ ]T} {Id B s' t' [ 𝒞p Γ ]T}
        (Id[] {σ = 𝒞p Γ}) (Id[] {σ = 𝒞p Γ}) ([]≈ (IdC e es et)) ([]≈ e)
        (≅→≈t (≅coe ≅∙ ≅[] (≅sym ≅coe ≅∙ ≈t→≅ es))) (≅→≈t (≅coe ≅∙ ≅[] (≅sym ≅coe ≅∙ ≈t→≅ et)))
        {[]≈ e} (𝒞≈ e) (≅sym ≅coe ≅∙ 𝒞≈t es) (≅sym ≅coe ≅∙ 𝒞≈t et)
𝒞≈ (hom[] {Γ} {Δ} {a} {b} {σ}) =
  homSubtr (𝒞p Γ) (𝒞p Δ) (𝒞S σ) (𝒞y Γ) (𝒞y Δ) (yL σ) (oConv (nat σ) a) (oConv (nat σ) b)
           (𝒞w a) (𝒞w b) (𝒞w (a [ σ ]o)) (𝒞w (b [ σ ]o)) (wL σ a) (wL σ b) (N₀ σ) ([]≈ hom[])
𝒞≈ (IdV↑ {Γ} {Δ} {A} {a} {σ}) =
  IdVLift.tr (𝒞T A) (a [ 𝒞p Γ ]t) (𝒞t a) (𝒞S σ) (N₀ σ) (a [ σ ]t [ 𝒞p Δ ]t) (𝒞t (a [ σ ]t))
             (≅[∘] ≅∙ ≅[≈s] (sym≈s (nat σ)) ≅∙ ≅sym ≅[∘]) ≅coe
             (EV a (𝒞p Γ) (𝒞T A)) (N₀ (σ ↑)) (EV (a [ σ ]t) (𝒞p Δ) (𝒞T (A [ σ ]T))) ([]≈ IdV↑)
𝒞≈ (IdV[] {Γ} {Δ} {A} {a} {σ}) =
  IdVSub.tr (𝒞T A) (a [ 𝒞p Γ ]t) (𝒞t a) (𝒞S σ) (N₀ (wk ∘ σ))
            (a [ wk ∘ σ ]t [ 𝒞p Δ ]t) (coe [∘] (vz [ σ ]t) [ 𝒞p Δ ]t)
            (subG a (wk ∘ σ) (𝒞p Γ) (𝒞p Δ) (𝒞T A) ((wk ∘ wk) ∘ 𝒞S σ) (N₀ (wk ∘ σ)) (nat (wk ∘ σ)) (𝒞t a))
            (coeG [∘] (vz [ σ ]t) (𝒞p Δ) ((𝒞T A [ (wk ∘ wk) ↑ ∘ (wk , coe ([]≈ (N₀ (wk {A = A}))) vz) ]T) [ 𝒞S σ ↑ ∘ (wk , coe ([]≈ (N₀ σ)) vz) ]T) (𝒞T A [ ((wk ∘ wk) ∘ 𝒞S σ) ↑ ∘ (wk , coe ([]≈ (N₀ (wk ∘ σ))) vz) ]T) (CompConvG wk σ (𝒞p Γ) (𝒞p (Γ ▷ A)) (𝒞p Δ) (𝒞T A) (wk ∘ wk) (𝒞S σ) (N₀ (wk {A = A})) (N₀ σ) (N₀ (wk ∘ σ)))
                  (subG (vz {Γ} {A}) σ (𝒞p (Γ ▷ A)) (𝒞p Δ) (𝒞T A [ (wk ∘ wk) ↑ ∘ (wk , coe ([]≈ (N₀ (wk {A = A}))) vz) ]T) (𝒞S σ) (N₀ σ) (nat σ) (𝒞t (vz {Γ} {A}))))
            (≅[∘] ≅∙ ≅[≈s] (sym≈s (nat (wk ∘ σ))) ≅∙ ≅sym ≅[∘])
            (≅[] ≅coe ≅∙ ≅[∘] ≅∙ ≅[≈s] (sym≈s (nat σ)) ≅∙ ≅sym ≅[∘] ≅∙ ≅[] (≅sym ≅[∘] ≅∙ ≅[] ≅vz↑) ≅∙ ≅[∘])
            ≅coe (≅coe ≅∙ ≅coe ≅∙ ≅[] ≅coe)
            (EV a (𝒞p Γ) (𝒞T A)) (N₀ σ) (Id[] {σ = 𝒞p Δ}) ([]≈ IdV[])
𝒞≈ (Π[] {Γ} {Δ} {A} {B} {σ}) =
  ΠSubtr (𝒞p Γ) (𝒞p Δ) σ (𝒞S σ) (𝒞T A) (𝒞T B) (N₀ σ) (nat σ) (N₀ (σ ↑)) (N₀ σ) ([]≈ Π[])
𝒞≈ (Πo[] {Γ} {Δ} {B} {σ}) =
  ΠoSubtr (𝒞p Γ) (𝒞p Δ) σ (𝒞S σ) (𝒞y Γ) (yL σ) (𝒞T B) (nat σ) (N₀ (σ ↑o)) (N₀ σ) ([]≈ Πo[])
𝒞≈ (ΠC {Γ} {A} {A'} {B} {B'} d e) =
  ΠCtr (𝒞p Γ) (𝒞T A) (𝒞T A') (𝒞T B) (𝒞T B') d e (𝒞≈ d)
       (SPairG (𝒞T A') (wk ∘ wk) (N₀ (wk {A = A})) (coe ([]≈ d) (vz {Γ} {A}) [ 𝒞p (Γ ▷ A) ]t)
               (coeG ([]≈ d) (vz {Γ} {A}) (𝒞p (Γ ▷ A)) (𝒞T A [ (wk ∘ wk) ↑ ∘ (wk , coe ([]≈ (N₀ (wk {A = A}))) vz) ]T) (𝒞T A' [ (wk ∘ wk) ↑ ∘ (wk , coe ([]≈ (N₀ (wk {A = A}))) vz) ]T)
                (SubConvG (𝒞p Γ) (𝒞p (Γ ▷ A)) wk (wk ∘ wk) (𝒞T A) (𝒞T A') d (N₀ (wk {A = A})) (N₀ (wk {A = A})) (𝒞≈ d))
                (𝒞t (vz {Γ} {A}))))
       (wk∘, ∙s sym≈s (,∘ ∙s ,C≅ refl≈s (≅coe ≅∙ ≅[] ≅coe
                                        ≅∙ ≅sym (≅coe ≅∙ ≅[] ≅coe ≅∙ ≅sym ≅[∘] ≅∙ ≅[] ≅vz↑))))
       (≅vz ≅∙ ≅coe ≅∙ ≅coe ≅∙ ≅coe)
       ([]sq (sym≈s (natPairG (𝒞p Γ) (𝒞p (Γ ▷ A)) wk (coe ([]≈ d) (vz {Γ} {A})) (𝒞T A') (wk ∘ wk) (N₀ (wk {A = A}))
                              (coeG ([]≈ d) (vz {Γ} {A}) (𝒞p (Γ ▷ A)) (𝒞T A [ (wk ∘ wk) ↑ ∘ (wk , coe ([]≈ (N₀ (wk {A = A}))) vz) ]T) (𝒞T A' [ (wk ∘ wk) ↑ ∘ (wk , coe ([]≈ (N₀ (wk {A = A}))) vz) ]T)
                (SubConvG (𝒞p Γ) (𝒞p (Γ ▷ A)) wk (wk ∘ wk) (𝒞T A) (𝒞T A') d (N₀ (wk {A = A})) (N₀ (wk {A = A})) (𝒞≈ d))
                (𝒞t (vz {Γ} {A})))
                              (nat (wk {A = A})))))
       (𝒞≈ e) Π[] Π[] ([]≈ (ΠC d e))
𝒞≈ (ΠoC {Γ} {B} {B'} e) = ΠoCtr (𝒞p Γ) (𝒞y Γ) (𝒞T B) (𝒞T B') e (𝒞≈ e) Πo[] Πo[] ([]≈ (ΠoC e))

𝒞≈s refl≈s = refl≈s
𝒞≈s (sym≈s e) = sym≈s (𝒞≈s e)
𝒞≈s (tr≈s e e') = 𝒞≈s e ∙s 𝒞≈s e'
𝒞≈s (∘C e e') = ∘C (𝒞≈s e) (𝒞≈s e')
𝒞≈s id∘ = id∘
𝒞≈s ∘id = ∘id
𝒞≈s ∘∘ = ∘∘
𝒞≈s wk∘, = ∘∘ ∙s ∘C refl≈s wk∘, ∙s wk∘,
𝒞≈s wko∘,o = ∘∘ ∙s ∘C refl≈s wk∘, ∙s wko∘,o
𝒞≈s (,∘ {τ = τ}) =
  ,∘ ∙s ,C≅ (,∘ ∙s ,C≅ refl≈s (≅coe ≅∙ ≅[] ≅coe ≅∙ ≅[∘] ≅∙ ≅[≈s] (nat τ) ≅∙ ≅sym ≅[∘] ≅∙ ≅sym (≅coe ≅∙ ≅[] ≅coe)))
            (≅coe ≅∙ ≅[] ≅coe ≅∙ ≅sym (≅coe ≅∙ ≅coe ≅∙ ≅coe))
𝒞≈s η = η ∙s ,C≅ (spair ∙s ,C≅ refl≈s (≅coe ≅∙ ≅sym (≅coe ≅∙ ≅sym ≅[∘] ≅∙ ≅[] ≅vz↑))) (≅sym (≅coe ≅∙ ≅coe))
𝒞≈s (εη {σ = σ}) = sym≈s id∘ ∙s bL σ
𝒞≈s (,C e p) =
  ,C≅ (,C≅ (𝒞≈s e) (≅coe ≅∙ ≅[] (≅sym ≅coe ≅∙ ≈t→≅ p) ≅∙ ≅sym ≅coe))
      (≅coe ≅∙ ≅sym ≅coe ≅∙ 𝒞≈t p ≅∙ ≅sym ≅coe)
𝒞≈s (reflV≈ E) =
  ,C≅ (,C≅ (,C≅ (,C≅ refl≈s (≅coe ≅∙ ≅sym (≅coe ≅∙ ≅[] ≅coe)))
                (≅sym (≅coe ≅∙ ≅coe)))
           (≅coe ≅∙ ≅sym (≅coe ≅∙ ≅[] ≅coe ≅∙ ≈t→≅ rfl[] ≅∙ ≅coe)))
      (≅coe ≅∙ ≅sym (≅coe ≅∙ ≅coe ≅∙ ≅coe))
𝒞≈s ηo = η ∙s ,C≅ (sym≈s id∘ ∙s ∘C ηo refl≈s ∙s ,o∘) (≅sym (≅coe ≅∙ ≅coe))
𝒞≈s ↑-def =
  ≈sV (wk∘↑ ∙s ≈sV (sym≈s ∘∘ ∙s ∘C wkL refl≈s ∙s ∘∘ ∙s sym≈s wk∘,)
                   (≅sym ≅[∘] ≅∙ ≅[] (vzL ≅∙ ≅coe) ≅∙ ≅sym (≅vz ≅∙ ≅coe ≅∙ ≅[] ≅coe ≅∙ ≅sym ≅[∘] ≅∙ ≅[] ≅vz↑))
       ∙s sym≈s wk∘,)
      (≅vz↑ ≅∙ ≅sym (≅vz ≅∙ ≅coe ≅∙ ≅coe ≅∙ ≅coe))
𝒞≈s (,o∘ {σ = σ} {a} {τ}) =
  ≈sV (sym≈s ∘∘ ∙s ∘C wk∘, refl≈s ∙s ,o∘ ∙s ,oˢ (oConv (nat τ) a) ∙s sym≈s wk∘,)
      (≅sym ≅[∘] ≅∙ ≅[] (≅vz ≅∙ ≅coe ≅∙ ≅substh (symˢ (yL σ)) reflˢ) ≅∙ wL τ a
       ≅∙ ≅sym (≅vz ≅∙ ≅coe ≅∙ ≅substh (symˢ (yL (σ ∘ τ))) reflˢ))
𝒞≈s (,oC {σ = σ} {σ'} e) =
  ,C≅ (,oC (𝒞≈s e)) (≅coe ≅∙ ≅substh (symˢ (yL σ)) reflˢ ≅∙ ≅sym (≅coe ≅∙ ≅substh (symˢ (yL σ')) reflˢ))
𝒞≈s (↑o-def {σ = σ}) =
  ,C≅ (,oC ∘∘) (≅coe ≅∙ ≅substh (apˢ (λ z → os (oso z)) (symˢ (yL σ))) reflˢ
                ≅∙ ≅sym (≅coe ≅∙ ≅substh (symˢ (yL (σ ∘ wko))) reflˢ))

𝒞≈t refl≈t = ≅refl
𝒞≈t (sym≈t e) = ≅sym (𝒞≈t e)
𝒞≈t (tr≈t e e') = 𝒞≈t e ≅∙ 𝒞≈t e'
𝒞≈t (coe-irr e e') = ≅coe ≅∙ ≅sym ≅coe
𝒞≈t coe-refl = ≅coe
𝒞≈t coe-coe = ≅coe ≅∙ ≅coe ≅∙ ≅sym ≅coe
𝒞≈t (coeC e) = ≅coe ≅∙ 𝒞≈t e ≅∙ ≅sym ≅coe
𝒞≈t ([]tC e) = ≅coe ≅∙ ≅[] (𝒞≈t e) ≅∙ ≅sym ≅coe
𝒞≈t ([≈s]t e) = ≅coe ≅∙ ≅[≈s] (𝒞≈s e) ≅∙ ≅sym (≅coe ≅∙ ≅coe)
𝒞≈t [id]t = ≅coe ≅∙ ≅[id] ≅∙ ≅sym ≅coe
𝒞≈t [∘]t = ≅coe ≅∙ ≅[] ≅coe ≅∙ ≅[∘] ≅∙ ≅sym (≅coe ≅∙ ≅coe)
𝒞≈t vz[,] = ≅coe ≅∙ ≅[] ≅coe ≅∙ ≅vz ≅∙ ≅coe ≅∙ ≅sym ≅coe
𝒞≈t coe[] = ≅coe ≅∙ ≅[] ≅coe ≅∙ ≅sym (≅coe ≅∙ ≅coe)
𝒞≈t rfl[] = ≅coe ≅∙ ≅[] ≅coe ≅∙ ≈t→≅ rfl[] ≅∙ ≅coe ≅∙ ≅sym (≅coe ≅∙ ≅coe ≅∙ ≅rfl ≅coe)
𝒞≈t (rflC e p) = ≅coe ≅∙ ≅coe ≅∙ ≅rfl (≅sym ≅coe ≅∙ 𝒞≈t p) ≅∙ ≅sym ≅coe
𝒞≈t (lamC {Γ} {A} {B} {t} {t'} e) = lamCG t t' (𝒞p Γ) (𝒞T A) (𝒞T B) (𝒞t t) (𝒞t t') (𝒞≈t e)
𝒞≈t (unlamC {Γ} {A} {B} {t} {t'} e) = unlamCG t t' e (𝒞p Γ) (𝒞T A) (𝒞T B) (𝒞t t) (𝒞t t') (𝒞≈t e)
𝒞≈t (lamoC {Γ} {B} {t} {t'} e) = lamoCG t t' (𝒞p Γ) (𝒞y Γ) (𝒞T B) (𝒞t t) (𝒞t t') (𝒞≈t e)
𝒞≈t (unlamoC {Γ} {B} {t} {t'} e) = unlamoCG t t' e (𝒞p Γ) (𝒞y Γ) (𝒞T B) (𝒞t t) (𝒞t t') (𝒞≈t e)
𝒞≈t (unlam-lam {Γ} {A} {B} {t}) = unlamLamG t (𝒞p Γ) (𝒞T A) (𝒞T B) (𝒞t t)
𝒞≈t (lam-unlam {Γ} {A} {B} {t}) = lamUnlamG t (𝒞p Γ) (𝒞T A) (𝒞T B) (𝒞t t)
𝒞≈t (unlamo-lamo {Γ} {B} {t}) = unlamoLamoG t (𝒞p Γ) (𝒞y Γ) (𝒞T B) (𝒞t t)
𝒞≈t (lamo-unlamo {Γ} {B} {t}) = lamoUnlamoG t (𝒞p Γ) (𝒞y Γ) (𝒞T B) (𝒞t t)
𝒞≈t (lam[] {Γ} {Δ} {A} {B} {t} {σ}) =
  lamSubG (𝒞S σ) _ (𝒞t t) _ _ (N₀ σ) _ (≅coe ≅∙ ≅coe) ≅∙ ≅sym (≅coe ≅∙ ≅coe)
𝒞≈t (lamo[] {Γ} {Δ} {B} {t} {σ}) =
  lamoSubG (𝒞S σ) (𝒞y Γ) (yL σ) _ (𝒞t t) _ _ _ (≅coe ≅∙ ≅coe) ≅∙ ≅sym (≅coe ≅∙ ≅coe)
𝒞≈t (unlam[] {Γ} {Δ} {A} {B} {t} {σ}) =
  unlamSubG t σ (𝒞p Γ) (𝒞p Δ) (𝒞T A) (𝒞T B) (𝒞S σ) (N₀ σ)
            (natLiftG (𝒞p Γ) (𝒞p Δ) σ (𝒞T A) (𝒞S σ) (N₀ σ) (nat σ)) _ _ _ _ _ _
            (≅coe ≅∙ ≅coe ≅∙ ≅coe ≅∙ ≅[] (≅sym ≅coe))
𝒞≈t (unlamo[] {Γ} {Δ} {B} {t} {σ}) =
  unlamoSubG t σ (𝒞p Γ) (𝒞p Δ) (𝒞y Γ) (𝒞S σ) (yL σ) (𝒞T B)
             (natLiftoG (𝒞p Γ) (𝒞p Δ) σ (𝒞y Γ) (𝒞S σ) (yL σ) (nat σ)) _ _ _ _ _ _
             (≅coe ≅∙ ≅coe ≅∙ ≅coe ≅∙ ≅[] (≅sym ≅coe))
𝒞≈t (unlam-ΠC {Γ} {A} {A'} {B} {B'} d e e' {s}) =
  unlamΠCG d e e' s (𝒞p Γ) (𝒞T A) (𝒞T A') (𝒞T B) (𝒞T B') (𝒞≈ d) _
           (wk∘, ∙s sym≈s (,∘ ∙s ,C≅ refl≈s (≅coe ≅∙ ≅[] ≅coe ≅∙ ≅sym (≅coe ≅∙ ≅[] ≅coe ≅∙ ≅sym ≅[∘] ≅∙ ≅[] ≅vz↑))))
           (≅vz ≅∙ ≅coe ≅∙ ≅coe ≅∙ ≅coe)
           _ (𝒞≈ e') _ _ _ _ _ _ (≅coe ≅∙ ≅coe ≅∙ ≅sym ≅coe)
𝒞≈t (unlamo-ΠoC {Γ} {B} {B'} e {s}) =
  unlamoΠoCG e s (𝒞p Γ) (𝒞y Γ) (𝒞T B) (𝒞T B') (𝒞≈ e) _ _ _ _ _ (≅coe ≅∙ ≅coe ≅∙ ≅sym ≅coe)
𝒞≈t (Jcβ {Γ} {A} {a} {C} {D} {eD} {d}) = JβG C eD d (𝒞p Γ) (𝒞T A) (𝒞t a) (𝒞T C) _ _ (𝒞T D) (𝒞≈ eD) (𝒞t d) _
𝒞≈t (JN {Γ} {Δ} {A} {a} {C} {D} {eJ} {d} {A'} {a'} {C'} {D'} {eJ'} {d'} {σ} eA ea Xc Yc eC eD ed) =
  JNC.JNG C eJ d C' eJ' d' eA ea Xc Yc eC eD ed (𝒞p Γ) (𝒞p Δ) (𝒞S σ) (nat σ) (N₀ σ) (𝒞T A) (𝒞T A') (𝒞≈ eA)
          (𝒞t a) (𝒞t a') (𝒞≈t ea)
          (𝒞T C) (𝒞T C') (nat (reflV a)) (N₀ (reflV a)) (nat (reflV a')) (N₀ (reflV a'))
          (𝒞T D) (𝒞T D') (𝒞≈ eJ) (𝒞≈ eJ') (𝒞t d) (𝒞t d') _ _
          (𝒞≈ eC) (𝒞≈ eD) (𝒞≈t ed)
          wk∘, (hvP hY) wk∘, (hvP hP2) wk∘, (hvP hX) wk∘, (hvP hP1)
𝒞≈t (·C {Γ} {a} {b} {c} {s} {s'} {t} {t'} es et) =
  compCG s s' t t' es et (𝒞p Γ) (𝒞y Γ) (𝒞b Γ) (𝒞w a) (𝒞w b) (𝒞w c) (𝒞t s) (𝒞t s') (𝒞t t) (𝒞t t') (𝒞≈t es) (𝒞≈t et)
𝒞≈t (·[] {Γ} {Δ} {a} {b} {c} {s} {t} {σ}) =
  compSubG s t σ (𝒞p Γ) (𝒞p Δ) (𝒞S σ) (nat σ) (𝒞y Γ) (𝒞y Δ) (yL σ) (𝒞b Γ) (𝒞b Δ) (bL σ)
           (𝒞w a) (𝒞w b) (𝒞w c) (𝒞w (a [ σ ]o)) (𝒞w (b [ σ ]o)) (𝒞w (c [ σ ]o)) (wL σ a) (wL σ b) (wL σ c)
           (𝒞t s) (𝒞t t) _ _ (≅coe ≅∙ ≅coe) (≅coe ≅∙ ≅coe) _ _

------------------------------------------------------------------------
-- The type of lifts, substituted.

liftT : {Γ Δ : Con} {a b : Obj Γ} (σ : Sub Δ (𝒞C Γ)) (x : Tm Δ (hom a b [ 𝒞p Γ ]T [ σ ]T))
      → 𝒞T (hom a b) [ σ , x ]T
        ≈ Id (hom (𝒞y Γ [ σ ]o) (b [ 𝒞p Γ ]o [ σ ]o))
             (coe (tr≈ ([]≈ hom[]) hom[]) x · coe hom[] (𝒞w a [ σ ]t))
             (coe hom[] (𝒞w b [ σ ]t))
liftT σ x = tr≈ Id[] (IdC hom[] (≅→≈t (≅coe ≅∙ ≅·[] ≅∙ ≅· pv pa)) (≅→≈t (≅coe ≅∙ pb)))
  where
    pv = ≅coe ≅∙ ≅[] ≅coe ≅∙ ≅vz ≅∙ ≅sym ≅coe
    pa = ≅coe ≅∙ ≅[] ≅wkh ≅∙ ≅[∘] ≅∙ ≅[≈s] wk∘, ≅∙ ≅sym ≅coe
    pb = ≅[] ≅wkh ≅∙ ≅[∘] ≅∙ ≅[≈s] wk∘, ≅∙ ≅sym ≅coe

------------------------------------------------------------------------
-- Test: Assoc is the translation of the body of composition,
-- restricted to canonical lifts.

module TestK₃ where

  open Check using (Γ₃ ; a₃ ; b₃ ; c₃ ; Γ₅)

  -- The source: the word a b c g f, and the body hom a c.
  B₂ : Ty Γ₅
  B₂ = hom (os (os a₃)) (os (os c₃))

  -- The target word a b c g f x h, over the signature α : Assocᴸ.
  Σ₃ : Con
  Σ₃ = ε ▷ Assocᴸ

  P₃ : Con
  P₃ = Σ₃ ▷o ▷o ▷o

  P₅ : Con
  P₅ = P₃ ▷ hom (oso oz) oz ▷ hom (os (oso (oso oz))) (os (oso oz))

  P₇ : Con
  P₇ = P₅ ▷o ▷ hom oz (oso (os (os (oso (oso oz)))))

  x₇ a₇ b₇ c₇ : Obj P₇
  x₇ = os oz
  a₇ = os (oso (os (os (oso (oso oz)))))
  b₇ = os (oso (os (os (oso oz))))
  c₇ = os (oso (os (os oz)))

  g₇ : Tm P₇ (hom b₇ c₇)
  g₇ = wkh (vh {a = oso oz} {oz}) (wk ∘ wko ∘ wk)
  f₇ : Tm P₇ (hom a₇ b₇)
  f₇ = wkh (vh {a = os (oso (oso oz))} {os (oso oz)}) (wko ∘ wk)
  h₇ : Tm P₇ (hom x₇ a₇)
  h₇ = vh

  α₇ : Tm P₇ (Assocᴸ [ ε ]T)
  α₇ = coe (tr≈ [∘] ([≈s] εη)) (vz [ wko ∘ (wko ∘ (wko ∘ (wk ∘ (wk ∘ (wko ∘ wk))))) ]t)

  -- The canonical substitution: worlds are composites, lifts are refl.
  σ₃ : Sub P₇ (𝒞C (ε ▷o))
  σ₃ = (((ε , α₇) ,o x₇) ,o a₇) , coe (sym≈ hom[]) h₇
  σ₄ : Sub P₇ (𝒞C (ε ▷o ▷o))
  σ₄ = (σ₃ ,o b₇) , coe (sym≈ hom[]) (f₇ · h₇)
  σ₆ : Sub P₇ (𝒞C Γ₃)
  σ₆ = (σ₄ ,o c₇) , coe (sym≈ hom[]) (g₇ · (f₇ · h₇))

  g' : Tm P₇ (hom b₃ c₃ [ 𝒞p Γ₃ ]T [ σ₆ ]T)
  g' = coe (sym≈ (tr≈ ([]≈ hom[]) hom[])) g₇

  ĝ : Tm P₇ (𝒞T (hom b₃ c₃) [ σ₆ , g' ]T)
  ĝ = coe (sym≈ (tr≈ (liftT σ₆ g') (IdC refl≈ (≅→≈t (≅coe ≅∙ pS)) (≅→≈t (≅coe ≅∙ pT)))))
          (rfl (g₇ · (f₇ · h₇)))
    where
      pS = ≅· (≅coe ≅∙ ≅coe) (≅coe ≅∙ ≅[] ≅wkh ≅∙ ≅wko2 ≅∙ ≅vh ≅∙ ≅coe)
      pT = ≅coe ≅∙ ≅vh ≅∙ ≅coe

  σ₈ : Sub P₇ (𝒞C (Γ₃ ▷ hom b₃ c₃))
  σ₈ = (σ₆ , g') , ĝ

  f' : Tm P₇ (hom (os a₃) (os b₃) [ 𝒞p (Γ₃ ▷ hom b₃ c₃) ]T [ σ₈ ]T)
  f' = coe (sym≈ (tr≈ ([]≈ hom[]) hom[])) f₇

  f̂ : Tm P₇ (𝒞T (hom (os a₃) (os b₃)) [ σ₈ , f' ]T)
  f̂ = coe (sym≈ (tr≈ (liftT σ₈ f') (IdC refl≈ (≅→≈t (≅coe ≅∙ pS)) (≅→≈t (≅coe ≅∙ pT)))))
          (rfl (f₇ · h₇))
    where
      pS = ≅· (≅coe ≅∙ ≅coe)
              (≅coe ≅∙ ≅[] ≅wkh ≅∙ ≅wk2 ≅∙ ≅[] ≅wkh ≅∙ ≅wko2 ≅∙ ≅[] ≅wkh ≅∙ ≅wko2 ≅∙ ≅vh ≅∙ ≅coe)
      pT = ≅coe ≅∙ ≅[] ≅wkh ≅∙ ≅wk2 ≅∙ ≅[] ≅wkh ≅∙ ≅wko2 ≅∙ ≅vh ≅∙ ≅coe

  κ₂ : Sub P₇ (𝒞C Γ₅ ▷ B₂ [ 𝒞p Γ₅ ]T)
  κ₂ = ((σ₈ , f') , f̂) , coe (sym≈ (tr≈ ([]≈ hom[]) hom[])) (g₇ · f₇)

  K₃ : Ty Σ₃
  K₃ = Πo (Πo (Πo (Π (hom (oso oz) oz) (Π (hom (os (oso (oso oz))) (os (oso oz)))
         (Πo (Π (hom oz (oso (os (os (oso (oso oz)))))) (𝒞T B₂ [ κ₂ ]T)))))))

module TestK₃I {Ob : Set} (H : Ob → Ob → Set) (m : (a b c : Ob) → H b c → H a b → H a c) where

  open Interp H m
  open TestK₃

  Assoc : Set
  Assoc = (a b c : Ob) (g : H b c) (f : H a b) (x : Ob) (h : H x a)
        → m x a c (m a b c g f) h ≡ m x b c g (m x a b f h)

  opaque
    unfolding lazyᶠ
    K₃-β : (α : ⟦ Assocᴸ ⟧T tt) → ⟦ K₃ ⟧T (tt , α) ≡ Assoc
    K₃-β α = refl
