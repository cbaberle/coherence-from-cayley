{-# OPTIONS --two-level --without-K #-}

------------------------------------------------------------------------
-- Applying a translated function to translated arguments computes as
-- expected, one binder at a time, at generic terms.
--
-- The translated Π-type at f : Tm Δ (Π A B [ σ ]T) and at coe Π[] f are
-- the same Π-type only up to coercions along the interpreted naturality
-- of σ (N₀ σ), which lazyᶠ keeps folded, so a translated function is
-- not applied across Π[] by reflexivity.  Here:
--
--   * ΠKv: two heterogeneously equal functions between Π-types whose
--     components agree up to outer equations agree at equal arguments
--     (K and funextᶠ); ΠsubApp, ΠosubApp: its instances along Π[] and
--     Πo[], with the coercions named by the syntax they come from
--     (coeTm≅ ([]≈ (N₀ σ)) vz), since Agda does not infer them;
--   * Pt σ s γ: the point and value at which ⟦ 𝒞t s ⟧t γ lives, opaque,
--     so that instances differing only in the spelling of a type are
--     compared by their arguments;
--   * appP, appoP: one layer of application (appS, appoS).  Given an
--     outer equation between a point and value ((δ , F) , G) and the
--     translation's own (Pt σ f γ), and the arguments' relations to the
--     translated syntactic arguments, they give the equation one layer
--     up, with G applied through appᴳ / appoᴳ, whose clean types are
--     declared.  Chains of layers pass these
--     equations through continuations; baseP' starts a chain from the
--     components, baseP moves an equation along a syntactic one, and
--     sndCoe reads off the value at the top, through an outer coercion;
--   * the translated letters: a coercion (𝒞coeᵏ'), a weakened letter
--     (wkh𝒞), the last letter (vh𝒞), a variable under a substitution
--     (subvz𝒞), each keyed on the untranslated syntax.
--
-- Everything here is generic; closed instances only instantiate these
-- lemmas.
------------------------------------------------------------------------

module Cayley.Correctness.Evaluation.GenericApplication where

open import Agda.Primitive
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
open import Agda.Builtin.Unit
open import Cayley.Correctness.Syntax.Base
open Syntax
open Check using (wkh)
open import Cayley.Correctness.Syntax.Conversions
open import Cayley.Correctness.Translation.Generic
open import Cayley.Correctness.Translation.Kernel
open import Cayley.Correctness.Translation.Translation
open import Cayley.Correctness.Evaluation.Generic
open import Cayley.Correctness.Evaluation.GenericConstructors
open import Cayley.Correctness.Evaluation.OuterFunext
open import Cayley.Correctness.Evaluation.GenericJ
open import Cayley.Correctness.Evaluation.Chaining

------------------------------------------------------------------------
-- Outer equations of pairs, and application across Π-types that differ
-- by K-trivial coercions.

pair≡ᶠ : {A : Set} {B : A → Set} {x x' : A} {y : B x} {y' : B x'}
       → x ≡ᶠ x' → y ≅ᶠ y' → _≡ᶠ_ {A = Σ A B} (x , y) (x' , y')
pair≡ᶠ reflᶠ (hᶠ reflᶠ reflᶠ) = reflᶠ

snd≅ : {A : Set} {B : A → Set} {x x' : A} {y : B x} {y' : B x'}
     → _≡ᶠ_ {A = Σ A B} (x , y) (x' , y') → y ≅ᶠ y'
snd≅ reflᶠ = hᶠ reflᶠ reflᶠ

ap₂H : {A : Set} {X : A → A → Set} {a a' b b' : A} → a ≡ᶠ a' → b ≡ᶠ b' → X a b ≡ᶠ X a' b'
ap₂H reflᶠ reflᶠ = reflᶠ

private
  ΠKv₂ : {A : Set} {P : A → Set} {C₁ C₂ : (a : A) → P a → Set}
         (v : (a : A) (p : P a) → C₂ a p) (G : (a : A) (p : P a) → C₁ a p) → v ≅ᶠ G → C₂ ≡ᶠ C₁
       → {a₂ a₁ : A} {p₂ : P a₂} {p₁ : P a₁} → a₂ ≅ᶠ a₁ → p₂ ≅ᶠ p₁ → v a₂ p₂ ≅ᶠ G a₁ p₁
  ΠKv₂ v G (hᶠ reflᶠ reflᶠ) reflᶠ (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) = hᶠ reflᶠ reflᶠ

  ΠKv₁ : {A : Set} {P₁ P₂ : A → Set} {C₁ : (a : A) → P₁ a → Set} {C₂ : (a : A) → P₂ a → Set}
         (v : (a : A) (p : P₂ a) → C₂ a p) (G : (a : A) (p : P₁ a) → C₁ a p) → v ≅ᶠ G → P₂ ≡ᶠ P₁
       → ((a₂ a₁ : A) → a₂ ≅ᶠ a₁ → (p₂ : P₂ a₂) (p₁ : P₁ a₁) → p₂ ≅ᶠ p₁ → C₂ a₂ p₂ ≡ᶠ C₁ a₁ p₁)
       → {a₂ a₁ : A} {p₂ : P₂ a₂} {p₁ : P₁ a₁} → a₂ ≅ᶠ a₁ → p₂ ≅ᶠ p₁ → v a₂ p₂ ≅ᶠ G a₁ p₁
  ΠKv₁ v G vG reflᶠ eC = ΠKv₂ v G vG (funextᶠ λ a → funextᶠ λ p → eC a a (hᶠ reflᶠ reflᶠ) p p (hᶠ reflᶠ reflᶠ))

-- Two functions between Π-types whose components agree up to outer
-- equations, heterogeneously equal, agree at equal arguments (K and
-- funextᶠ).  The functions come first, so that their types fix the
-- components before the component equations are checked.
ΠKv : {A₁ A₂ : Set} {P₁ : A₁ → Set} {P₂ : A₂ → Set} {C₁ : (a : A₁) → P₁ a → Set} {C₂ : (a : A₂) → P₂ a → Set}
      (v : (a : A₂) (p : P₂ a) → C₂ a p) (G : (a : A₁) (p : P₁ a) → C₁ a p) → v ≅ᶠ G
    → A₂ ≡ᶠ A₁
    → ((a₂ : A₂) (a₁ : A₁) → a₂ ≅ᶠ a₁ → P₂ a₂ ≡ᶠ P₁ a₁)
    → ((a₂ : A₂) (a₁ : A₁) → a₂ ≅ᶠ a₁ → (p₂ : P₂ a₂) (p₁ : P₁ a₁) → p₂ ≅ᶠ p₁ → C₂ a₂ p₂ ≡ᶠ C₁ a₁ p₁)
    → {a₂ : A₂} {a₁ : A₁} {p₂ : P₂ a₂} {p₁ : P₁ a₁}
    → a₂ ≅ᶠ a₁ → p₂ ≅ᶠ p₁ → v a₂ p₂ ≅ᶠ G a₁ p₁
ΠKv v G vG reflᶠ eP eC = ΠKv₁ v G vG (funextᶠ λ a → eP a a (hᶠ reflᶠ reflᶠ)) eC

module App {Ob : Set} (H : Ob → Ob → Set) (m : (a b c : Ob) → H b c → H a b → H a c) where

  open Interp H m
  open EvG H m
  open Chain H m

  -- A view of a translated object pair.
  pairoᵛ : {Y X : Con} {y : Obj X} {ρ : Sub Y X} {o : Obj Y} {y' : Obj Y} {yl : y [ ρ ]o ≡ˢ y'} {w : Tm Y (hom y' o)}
           (σ : Sub Y (X ▷o ▷ hom (oso y) oz)) → σ ≡ˢ SPairoG y ρ o yl w → (γ : ⟦ Y ⟧C)
           (R : ⟦ X ▷o ▷ hom (oso y) oz ⟧C → SSet₁)
         → ((ρ₁ : Sub Y X) → ρ₁ ≡ˢ ρ → (ô : H (⟦ y ⟧o (⟦ ρ₁ ⟧S γ)) (⟦ o ⟧o γ)) → ô ≅ᶠ ⟦ w ⟧t γ
            → R ((⟦ ρ₁ ⟧S γ , ⟦ o ⟧o γ) , ô))
         → R (⟦ σ ⟧S γ)
  pairoᵛ {y = y} {ρ} {o} {yl = reflˢ} {w} .(SPairoG y ρ o reflˢ w) reflˢ γ R k =
    k ρ reflˢ _ (coe≅ᶠ (hap ⟦ sym≈ (hom[] {a = oso y} {b = oz} {σ = ρ ,o o}) ⟧≈ γ) (⟦ w ⟧t γ))

  unlamoGᵏ : {Γ X : Con} {B : Ty (Γ ▷o)} {t : Tm Γ (Πo B)} {p : Sub X Γ} {y : Obj X}
             {TB : Ty (X ▷o ▷ hom (oso y) oz ▷ B [ p ↑o ∘ wk ]T)}
             {t̂ : Tm X (ΠoTr.TΠo y (B [ p ↑o ]T) (sym≈ [∘]) TB [ cc Πo[] ]T [ ⟨ t [ p ]t ⟩ ]T)}
             {U : Ty (X ▷o ▷ hom (oso y) oz)} (u : Tm (X ▷o ▷ hom (oso y) oz) U) → u ≅ᵗ unlamoG t p y TB t̂
           → (P : ⟦ X ▷o ▷ hom (oso y) oz ⟧C) {Z : Set} {z : Z}
           → ((x : Tm X (ΠoTr.TΠo y (B [ p ↑o ]T) (sym≈ [∘]) TB [ cc Πo[] ]T [ ⟨ t [ p ]t ⟩ ]T)) → x ≡ˢ t̂
              → ⟦ x ⟧t (fst (fst P)) (snd (fst P)) (snd P) ≅ᶠ z)
           → ⟦ u ⟧t P ≅ᶠ z
  unlamoGᵏ {t = t} {p} {y} {TB} {t̂} .(unlamoG t p y TB t̂) reflᵗ ((γ , o) , ô) k =
    ≅ᶠ-tr (unlamoG-β t p y TB t̂ γ o ô) (k t̂ reflˢ)

  unlamGᵏ : {Γ X : Con} {A : Ty Γ} {B : Ty (Γ ▷ A)} {t : Tm Γ (Π A B)} {p : Sub X Γ}
            {TA : Ty (X ▷ A [ p ]T)} {TB : Ty (X ▷ A [ p ]T ▷ TA ▷ B [ p ↑ ∘ wk ]T)}
            {t̂ : Tm X (ΠTr.TΠ (A [ p ]T) (B [ p ↑ ]T) TA (sym≈ [∘]) TB [ cc Π[] ]T [ ⟨ t [ p ]t ⟩ ]T)}
            {U : Ty (X ▷ A [ p ]T ▷ TA)} (u : Tm (X ▷ A [ p ]T ▷ TA) U) → u ≅ᵗ unlamG t p TA TB t̂
          → (P : ⟦ X ▷ A [ p ]T ▷ TA ⟧C) {Z : Set} {z : Z}
          → ((x : Tm X (ΠTr.TΠ (A [ p ]T) (B [ p ↑ ]T) TA (sym≈ [∘]) TB [ cc Π[] ]T [ ⟨ t [ p ]t ⟩ ]T)) → x ≡ˢ t̂
             → ⟦ x ⟧t (fst (fst P)) (snd (fst P)) (snd P) ≅ᶠ z)
          → ⟦ u ⟧t P ≅ᶠ z
  unlamGᵏ {t = t} {p} {TA} {TB} {t̂} .(unlamG t p TA TB t̂) reflᵗ ((γ , a) , â) k =
    ≅ᶠ-tr (unlamG-β t p TA TB t̂ γ a â) (k t̂ reflˢ)

  -- Application of the interpretation of a Π-type, at equal points.
  uapp : {Γ : Con} {A : Ty Γ} {B : Ty (Γ ▷ A)} {ρ ρ' : ⟦ Γ ⟧C} → ρ ≡ᶠ ρ'
       → {F : ⟦ Π A B ⟧T ρ} {F' : ⟦ Π A B ⟧T ρ'} → F ≅ᶠ F' → {a : ⟦ A ⟧T ρ} {a' : ⟦ A ⟧T ρ'} → a ≅ᶠ a' → F a ≅ᶠ F' a'
  uapp reflᶠ (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) = hᶠ reflᶠ reflᶠ

  uappo : {Γ : Con} {B : Ty (Γ ▷o)} {ρ ρ' : ⟦ Γ ⟧C} → ρ ≡ᶠ ρ'
        → {F : ⟦ Πo B ⟧T ρ} {F' : ⟦ Πo B ⟧T ρ'} → F ≅ᶠ F' → {o o' : Ob} → o ≡ᶠ o' → F o ≅ᶠ F' o'
  uappo reflᶠ (hᶠ reflᶠ reflᶠ) reflᶠ = hᶠ reflᶠ reflᶠ

  substh≅ᶠ : {X : Con} {a a' b b' : Obj X} (e₁ : a ≡ˢ a') (e₂ : b ≡ˢ b') (t : Tm X (hom a b)) (ρ : ⟦ X ⟧C)
           → ⟦ substh e₁ e₂ t ⟧t ρ ≅ᶠ ⟦ t ⟧t ρ
  substh≅ᶠ reflˢ reflˢ t ρ = hᶠ reflᶠ reflᶠ

  obj≡ᶠ : {X : Con} {x y : Obj X} → x ≡ˢ y → (ρ : ⟦ X ⟧C) → ⟦ x ⟧o ρ ≡ᶠ ⟦ y ⟧o ρ
  obj≡ᶠ reflˢ ρ = reflᶠ

  coeTm≅ : {X : Con} {A B : Ty X} (e : A ≈ B) (t : Tm X A) (ρ : ⟦ X ⟧C) → ⟦ coe e t ⟧t ρ ≅ᶠ ⟦ t ⟧t ρ
  coeTm≅ e t ρ = coe≅ᶠ (hap ⟦ e ⟧≈ ρ) (⟦ t ⟧t ρ)

  -- The translated lift over an object, at a point.
  SLiftoG≡ : {Y X : Con} (y : Obj X) (ρ : Sub Y X) {y' : Obj Y} (yl : y [ ρ ]o ≡ˢ y') (γ : ⟦ Y ⟧C)
             (o o' : Ob) → o ≡ᶠ o' → (ô : H (⟦ y' ⟧o γ) o) (ô' : H (⟦ y ⟧o (⟦ ρ ⟧S γ)) o') → ô ≅ᶠ ô'
           → ⟦ SLiftoG y ρ yl ⟧S ((γ , o) , ô) ≡ᶠ ((⟦ ρ ⟧S γ , o') , ô')
  SLiftoG≡ y ρ reflˢ γ o .o reflᶠ ô ô' e = pair≡ᶠ reflᶠ (≅ᶠ-tr (coe≅ᶠ _ ô) e)

  -- The translated function along Π[] and Πo[].
  module _ {Γ' Δ : Con} {σ : Sub Δ Γ'} (γ : ⟦ 𝒞C Δ ⟧C) where

    ρeq : ⟦ σ ⟧S (⟦ 𝒞p Δ ⟧S γ) ≡ᶠ ⟦ 𝒞p Γ' ⟧S (⟦ 𝒞S σ ⟧S γ)
    ρeq = apᶠ (λ h → h γ) (symᶠ ⟦ nat σ ⟧≈s)

    ΠsubApp : {A' : Ty Γ'} {B : Ty (Γ' ▷ A')} (f : Tm Δ (Π A' B [ σ ]T))
         {a₂ : ⟦ A' ⟧T (⟦ σ ⟧S (⟦ 𝒞p Δ ⟧S γ))} {â₂ : ⟦ 𝒞T (A' [ σ ]T) ⟧T (γ , a₂)}
         {a₁ : ⟦ A' ⟧T (⟦ 𝒞p Γ' ⟧S (⟦ 𝒞S σ ⟧S γ))} {â₁ : ⟦ 𝒞T A' ⟧T (⟦ 𝒞S σ ⟧S γ , a₁)}
       → a₂ ≅ᶠ a₁ → â₂ ≅ᶠ â₁ → ⟦ 𝒞t (coe Π[] f) ⟧t γ a₂ â₂ ≅ᶠ ⟦ 𝒞t f ⟧t γ a₁ â₁
    ΠsubApp {A'} {B} f ea eâ =
      ΠKv (⟦ 𝒞t (coe Π[] f) ⟧t γ) (⟦ 𝒞t f ⟧t γ)
          (coeG-β Π[] f (𝒞p Δ) (𝒞T (Π A' B [ σ ]T)) (𝒞T (Π (A' [ σ ]T) (B [ σ ↑ ]T))) (𝒞≈ Π[]) (𝒞t f) γ)
          (apᶠ ⟦ A' ⟧T ρeq)
          (λ a₂ a₁ e → apᶠ (λ z → ⟦ 𝒞T A' ⟧T (⟦ 𝒞S σ ⟧S γ , z)) (≅→≡ᶠ (≅ᶠ-tr (coeTm≅ ([]≈ {σ = wk} (N₀ σ {A = A'})) vz (γ , a₂)) e)))
          (λ a₂ a₁ e p₂ p₁ ep →
             apᶠ ⟦ 𝒞T B ⟧T
               (pair≡ᶠ (pair≡ᶠ (pair≡ᶠ reflᶠ (≅ᶠ-tr (coeTm≅ ([]≈ {σ = wk} (N₀ σ {A = A'})) vz (γ , a₂)) e)) ep)
                       (≅ᶠ-tr (coeTm≅ ([]≈ {σ = wk} (N₀ (σ ↑) {A = B})) vz (((γ , a₂) , p₂) , ⟦ coe Π[] f [ 𝒞p Δ ]t ⟧t γ a₂))
                              (uapp {A = A'} {B} ρeq (≅ᶠ-sym (coeTm≅ ([]≈ {σ = wk} (N₀ σ {A = Π A' B})) vz (⟦ ⟨ f [ 𝒞p Δ ]t ⟩ ⟧S γ))) e))))
          ea eâ

    yeq : ⟦ 𝒞y Δ ⟧o γ ≡ᶠ ⟦ 𝒞y Γ' ⟧o (⟦ 𝒞S σ ⟧S γ)
    yeq = symᶠ (trᶠ (apᶠ (λ h → h γ) (oL (𝒞y Γ') (𝒞S σ))) (obj≡ᶠ (yL σ) γ))

    ΠosubApp : {B : Ty (Γ' ▷o)} (f : Tm Δ (Πo B [ σ ]T)) {o : Ob}
          {ô₂ : H (⟦ 𝒞y Δ ⟧o γ) o} {ô₁ : H (⟦ 𝒞y Γ' ⟧o (⟦ 𝒞S σ ⟧S γ)) o}
        → ô₂ ≅ᶠ ô₁ → ⟦ 𝒞t (coe Πo[] f) ⟧t γ o ô₂ ≅ᶠ ⟦ 𝒞t f ⟧t γ o ô₁
    ΠosubApp {B} f {o} eô =
      ΠKv (⟦ 𝒞t (coe Πo[] f) ⟧t γ) (⟦ 𝒞t f ⟧t γ)
          (coeG-β Πo[] f (𝒞p Δ) (𝒞T (Πo B [ σ ]T)) (𝒞T (Πo (B [ σ ↑o ]T))) (𝒞≈ Πo[]) (𝒞t f) γ)
          reflᶠ
          (λ o₂ o₁ e → ap₂H {X = H} yeq (≅→≡ᶠ e))
          (λ o₂ o₁ e p₂ p₁ ep →
             apᶠ ⟦ 𝒞T B ⟧T
               (pair≡ᶠ (SLiftoG≡ (𝒞y Γ') (𝒞S σ) (yL σ) γ o₂ o₁ (≅→≡ᶠ e) p₂ p₁ ep)
                       (≅ᶠ-tr (coeTm≅ ([]≈ {σ = wk} (N₀ (σ ↑o) {A = B})) vz (((γ , o₂) , p₂) , ⟦ coe Πo[] f [ 𝒞p Δ ]t ⟧t γ o₂))
                              (uappo {B = B} ρeq (≅ᶠ-sym (coeTm≅ ([]≈ {σ = wk} (N₀ σ {A = Πo B})) vz (⟦ ⟨ f [ 𝒞p Δ ]t ⟩ ⟧S γ))) (≅→≡ᶠ e)))))
          {a₂ = o} {a₁ = o} (hᶠ reflᶠ reflᶠ) eô

  -- The point and value at which the translation of a term over a
  -- substitution lives: ⟦ 𝒞t s ⟧t γ : ⟦ 𝒞T T ⟧T (fst (Pt σ s γ)).
  -- Opaque, so that two instances of Pt that differ only in the spelling
  -- of the type (a named binder against its unfolding) are compared by
  -- their arguments, never by reducing the translated term inside.
  opaque
    Pt : {Γ' Δ : Con} {T : Ty Γ'} (σ : Sub Δ Γ') (s : Tm Δ (T [ σ ]T)) (γ : ⟦ 𝒞C Δ ⟧C) → ⟦ 𝒞C (Γ' ▷ T) ⟧C
    Pt {Δ = Δ} {T} σ s γ = ⟦ 𝒞S σ ↑ ∘ (wk , coe ([]≈ {σ = wk} (N₀ σ {A = T})) vz) ⟧S (⟦ ⟨ s [ 𝒞p Δ ]t ⟩ ⟧S γ) , ⟦ 𝒞t s ⟧t γ

  opaque
    unfolding Pt
    -- The translation's own value, from an equation with its point.
    sndPt : {Γ' Δ : Con} {T : Ty Γ'} {σ : Sub Δ Γ'} {s : Tm Δ (T [ σ ]T)} {γ : ⟦ 𝒞C Δ ⟧C} {P : ⟦ 𝒞C (Γ' ▷ T) ⟧C}
          → P ≡ᶠ Pt σ s γ → snd P ≅ᶠ ⟦ 𝒞t s ⟧t γ
    sndPt reflᶠ = hᶠ reflᶠ reflᶠ

  -- Application of a translated function at its point, with the clean
  -- type declared: the inferred type of a nested application is the
  -- nested form, whose comparison with the clean one unfolds the
  -- translated types.
  appᴳ : {Γ' : Con} {A' : Ty Γ'} {B : Ty (Γ' ▷ A')} {δ : ⟦ 𝒞C Γ' ⟧C} {F : ⟦ Π A' B [ 𝒞p Γ' ]T ⟧T δ}
         (G : ⟦ 𝒞T (Π A' B) ⟧T (δ , F)) (a : ⟦ A' ⟧T (⟦ 𝒞p Γ' ⟧S δ)) (â : ⟦ 𝒞T A' ⟧T (δ , a))
       → ⟦ 𝒞T B ⟧T (((δ , a) , â) , F a)
  appᴳ G a â = G a â

  appoᴳ : {Γ' : Con} {B : Ty (Γ' ▷o)} {δ : ⟦ 𝒞C Γ' ⟧C} {F : ⟦ Πo B [ 𝒞p Γ' ]T ⟧T δ}
          (G : ⟦ 𝒞T (Πo B) ⟧T (δ , F)) (o : Ob) (ô : H (⟦ 𝒞y Γ' ⟧o δ) o)
        → ⟦ 𝒞T B ⟧T (((δ , o) , ô) , F o)
  appoᴳ G o ô = G o ô

  appS≅ : {Γ' Δ : Con} {A' : Ty Γ'} {B : Ty (Γ' ▷ A')} {σ : Sub Δ Γ'} (f : Tm Δ (Π A' B [ σ ]T)) (u : Tm Δ (A' [ σ ]T))
          (ρ : ⟦ Δ ⟧C) → ⟦ appS f u ⟧t ρ ≅ᶠ ⟦ f ⟧t ρ (⟦ u ⟧t ρ)
  appS≅ f u ρ = peelT H m (appS f u) _ _ reflˢ ρ

  appoS≅ : {Γ' Δ : Con} {B : Ty (Γ' ▷o)} {σ : Sub Δ Γ'} (f : Tm Δ (Πo B [ σ ]T)) (o : Obj Δ)
           (ρ : ⟦ Δ ⟧C) → ⟦ appoS f o ⟧t ρ ≅ᶠ ⟦ f ⟧t ρ (⟦ o ⟧o ρ)
  appoS≅ f o ρ = peelT H m (appoS f o) _ _ reflˢ ρ

  ----------------------------------------------------------------------
  -- Application to a term.

  opaque
    unfolding Pt
    appP₁ : {Γ' Δ : Con} {A' : Ty Γ'} {B : Ty (Γ' ▷ A')} {σ : Sub Δ Γ'} (f : Tm Δ (Π A' B [ σ ]T)) (u : Tm Δ (A' [ σ ]T))
            (γ : ⟦ 𝒞C Δ ⟧C) {δ : ⟦ 𝒞C Γ' ⟧C} {F : ⟦ Π A' B [ 𝒞p Γ' ]T ⟧T δ} {G : ⟦ 𝒞T (Π A' B) ⟧T (δ , F)}
          → _≡ᶠ_ {A = ⟦ 𝒞C (Γ' ▷ Π A' B) ⟧C} ((δ , F) , G) (Pt σ f γ)
          → (a₁ : ⟦ A' ⟧T (⟦ 𝒞p Γ' ⟧S δ)) → a₁ ≅ᶠ ⟦ u [ 𝒞p Δ ]t ⟧t γ
          → (â₁ : ⟦ 𝒞T A' ⟧T (δ , a₁)) → â₁ ≅ᶠ ⟦ 𝒞t u ⟧t γ
          → _≡ᶠ_ {A = ⟦ 𝒞C ((Γ' ▷ A') ▷ B) ⟧C} ((((δ , a₁) , â₁) , F a₁) , appᴳ {B = B} {δ = δ} {F = F} G a₁ â₁) (Pt (σ , u) (appS f u) γ)
    appP₁ {Δ = Δ} {A'} {B} {σ} f u γ reflᶠ a₁ ea â₁ eâ =
      pair≡ᶠ (pair≡ᶠ (pair≡ᶠ (pair≡ᶠ reflᶠ (≅ᶠ-tr ea (≅ᶠ-sym (SPairG-β₁ (𝒞T A') (𝒞S σ) (N₀ σ) (u [ 𝒞p Δ ]t) (𝒞t u) γ)))) (≅ᶠ-tr eâ (≅ᶠ-sym (SPairG-β₂ (𝒞T A') (𝒞S σ) (N₀ σ) (u [ 𝒞p Δ ]t) (𝒞t u) γ)))) (≅ᶠ-tr (uapp {A = A'} {B} (symᶠ (ρeq {σ = σ} γ)) (coeTm≅ ([]≈ {σ = wk} (N₀ σ {A = Π A' B})) vz (⟦ ⟨ f [ 𝒞p Δ ]t ⟩ ⟧S γ)) ea) (≅ᶠ-sym (≅ᶠ-tr (coeTm≅ ([]≈ {σ = wk} (N₀ (σ , u) {A = B})) vz (⟦ ⟨ appS f u [ 𝒞p Δ ]t ⟩ ⟧S γ)) (appS≅ f u (⟦ 𝒞p Δ ⟧S γ)))))) (≅ᶠ-sym chain)
      where
        fin : (y : Tm (𝒞C Δ) (ΠTr.TΠ (A' [ σ ]T [ 𝒞p Δ ]T) (B [ σ ↑ ]T [ 𝒞p Δ ↑ ]T) (𝒞T (A' [ σ ]T)) (sym≈ [∘])
                                       (𝒞T (B [ σ ↑ ]T)) [ cc Π[] ]T [ ⟨ coe Π[] f [ 𝒞p Δ ]t ⟩ ]T))
            → y ≡ˢ 𝒞t (coe Π[] f)
            → (a : ⟦ A' [ σ ]T ⟧T (⟦ 𝒞p Δ ⟧S γ)) → a ≅ᶠ ⟦ u ⟧t (⟦ 𝒞p Δ ⟧S γ)
            → (â : ⟦ 𝒞T (A' [ σ ]T) ⟧T (γ , a)) → â ≅ᶠ ⟦ 𝒞t (coe (sym≈ [id]) u) ⟧t γ
            → ⟦ y ⟧t γ a â ≅ᶠ ⟦ 𝒞t f ⟧t γ a₁ â₁
        fin .(𝒞t (coe Π[] f)) reflˢ a ha â hâ =
          ΠsubApp γ f (≅ᶠ-tr ha (≅ᶠ-sym ea))
                 (≅ᶠ-tr hâ (≅ᶠ-tr (coeG-β (sym≈ [id]) u (𝒞p Δ) (𝒞T (A' [ σ ]T)) (𝒞T (A' [ σ ]T [ id ]T)) (𝒞≈ (sym≈ [id])) (𝒞t u) γ)
                                  (≅ᶠ-sym eâ)))

        chain : ⟦ 𝒞t (appS f u) ⟧t γ ≅ᶠ ⟦ 𝒞t f ⟧t γ a₁ â₁
        chain =
          coeGᵏ (𝒞t (appS f u)) reflᵗ γ λ x₁ e₁ → subGᵛ x₁ (≡→≅ᵗ e₁) γ λ x' e' ρ' eρ →
            pairᵛ ρ' eρ γ (λ P → ⟦ x' ⟧t P ≅ᶠ ⟦ 𝒞t f ⟧t γ a₁ â₁)
              λ { _ reflˢ _ reflˢ _ reflˢ a ha â hâ →
                    unlamGᵏ x' (≡→≅ᵗ e') ((γ , a) , â) λ y ey → fin y ey a ha â hâ }

  appP : {Γ' Δ : Con} {A' : Ty Γ'} {B : Ty (Γ' ▷ A')} {σ : Sub Δ Γ'} {f : Tm Δ (Π A' B [ σ ]T)} {u : Tm Δ (A' [ σ ]T)}
         (s : Tm Δ (B [ σ , u ]T)) → s ≡ˢ appS f u → (γ : ⟦ 𝒞C Δ ⟧C)
       → {δ : ⟦ 𝒞C Γ' ⟧C} {F : ⟦ Π A' B [ 𝒞p Γ' ]T ⟧T δ} {G : ⟦ 𝒞T (Π A' B) ⟧T (δ , F)}
       → ((f' : Tm Δ (Π A' B [ σ ]T)) → f' ≡ˢ f → _≡ᶠ_ {A = ⟦ 𝒞C (Γ' ▷ Π A' B) ⟧C} ((δ , F) , G) (Pt σ f' γ))
       → (a₁ : ⟦ A' ⟧T (⟦ 𝒞p Γ' ⟧S δ)) → ((u' : Tm Δ (A' [ σ ]T)) → u' ≡ˢ u → a₁ ≅ᶠ ⟦ u' ⟧t (⟦ 𝒞p Δ ⟧S γ))
       → (â₁ : ⟦ 𝒞T A' ⟧T (δ , a₁)) → ((u' : Tm Δ (A' [ σ ]T)) → u' ≡ˢ u → â₁ ≅ᶠ ⟦ 𝒞t u' ⟧t γ)
       → _≡ᶠ_ {A = ⟦ 𝒞C ((Γ' ▷ A') ▷ B) ⟧C} ((((δ , a₁) , â₁) , F a₁) , appᴳ {B = B} {δ = δ} {F = F} G a₁ â₁) (Pt (σ , u) s γ)
  appP {f = f} {u} .(appS f u) reflˢ γ k a₁ ea â₁ eâ = appP₁ f u γ (k f reflˢ) a₁ (ea u reflˢ) â₁ (eâ u reflˢ)

  ----------------------------------------------------------------------
  -- Application to an object.

  opaque
    unfolding Pt
    appoP₁ : {Γ' Δ : Con} {B : Ty (Γ' ▷o)} {σ : Sub Δ Γ'} (f : Tm Δ (Πo B [ σ ]T)) (o : Obj Δ)
             (γ : ⟦ 𝒞C Δ ⟧C) {δ : ⟦ 𝒞C Γ' ⟧C} {F : ⟦ Πo B [ 𝒞p Γ' ]T ⟧T δ} {G : ⟦ 𝒞T (Πo B) ⟧T (δ , F)}
           → _≡ᶠ_ {A = ⟦ 𝒞C (Γ' ▷ Πo B) ⟧C} ((δ , F) , G) (Pt σ f γ)
           → (ô₁ : H (⟦ 𝒞y Γ' ⟧o δ) (⟦ o [ 𝒞p Δ ]o ⟧o γ)) → ô₁ ≅ᶠ ⟦ 𝒞w o ⟧t γ
           → _≡ᶠ_ {A = ⟦ 𝒞C ((Γ' ▷o) ▷ B) ⟧C}
                  ((((δ , ⟦ o [ 𝒞p Δ ]o ⟧o γ) , ô₁) , F (⟦ o [ 𝒞p Δ ]o ⟧o γ)) , appoᴳ {B = B} {δ = δ} {F = F} G (⟦ o [ 𝒞p Δ ]o ⟧o γ) ô₁)
                  (Pt (σ ,o o) (appoS f o) γ)
    appoP₁ {Δ = Δ} {B} {σ} f o γ reflᶠ ô₁ eô =
      pair≡ᶠ (pair≡ᶠ (pair≡ᶠ reflᶠ (≅ᶠ-tr eô (≅ᶠ-sym (≅ᶠ-tr (coe≅ᶠ _ (⟦ substh (symˢ (yL σ)) reflˢ (𝒞w o) ⟧t γ)) (substh≅ᶠ (symˢ (yL σ)) reflˢ (𝒞w o) γ))))) (≅ᶠ-tr (uappo {B = B} (symᶠ (ρeq {σ = σ} γ)) (coeTm≅ ([]≈ {σ = wk} (N₀ σ {A = Πo B})) vz (⟦ ⟨ f [ 𝒞p Δ ]t ⟩ ⟧S γ)) (symᶠ (apᶠ (λ h → h γ) (oL o (𝒞p Δ))))) (≅ᶠ-sym (≅ᶠ-tr (coeTm≅ ([]≈ {σ = wk} (N₀ (σ ,o o) {A = B})) vz (⟦ ⟨ appoS f o [ 𝒞p Δ ]t ⟩ ⟧S γ)) (appoS≅ f o (⟦ 𝒞p Δ ⟧S γ)))))) (≅ᶠ-sym chain)
      where
        fin : (y : Tm (𝒞C Δ) (ΠoTr.TΠo (𝒞y Δ) (B [ σ ↑o ]T [ 𝒞p Δ ↑o ]T) (sym≈ [∘]) (𝒞T (B [ σ ↑o ]T)) [ cc Πo[] ]T
                                  [ ⟨ coe Πo[] f [ 𝒞p Δ ]t ⟩ ]T))
            → y ≡ˢ 𝒞t (coe Πo[] f)
            → (ô : H (⟦ 𝒞y Δ ⟧o γ) (⟦ o [ 𝒞p Δ ]o ⟧o γ)) → ô ≅ᶠ ⟦ 𝒞w o ⟧t γ
            → ⟦ y ⟧t γ (⟦ o [ 𝒞p Δ ]o ⟧o γ) ô ≅ᶠ ⟦ 𝒞t f ⟧t γ (⟦ o [ 𝒞p Δ ]o ⟧o γ) ô₁
        fin .(𝒞t (coe Πo[] f)) reflˢ ô hô = ΠosubApp γ f (≅ᶠ-tr hô (≅ᶠ-sym eô))

        chain : ⟦ 𝒞t (appoS f o) ⟧t γ ≅ᶠ ⟦ 𝒞t f ⟧t γ (⟦ o [ 𝒞p Δ ]o ⟧o γ) ô₁
        chain =
          coeGᵏ (𝒞t (appoS f o)) reflᵗ γ λ x₁ e₁ → subGᵛ x₁ (≡→≅ᵗ e₁) γ λ x' e' ρ' eρ →
            pairoᵛ {yl = reflˢ} {w = 𝒞w o} ρ' eρ γ
              (λ P → ⟦ x' ⟧t P ≅ᶠ ⟦ 𝒞t f ⟧t γ (⟦ o [ 𝒞p Δ ]o ⟧o γ) ô₁)
              λ { _ reflˢ ô hô → unlamoGᵏ x' (≡→≅ᵗ e') ((γ , ⟦ o [ 𝒞p Δ ]o ⟧o γ) , ô) λ y ey → fin y ey ô hô }

  appoP : {Γ' Δ : Con} {B : Ty (Γ' ▷o)} {σ : Sub Δ Γ'} {f : Tm Δ (Πo B [ σ ]T)} {o : Obj Δ}
          (s : Tm Δ (B [ σ ,o o ]T)) → s ≡ˢ appoS f o → (γ : ⟦ 𝒞C Δ ⟧C)
        → {δ : ⟦ 𝒞C Γ' ⟧C} {F : ⟦ Πo B [ 𝒞p Γ' ]T ⟧T δ} {G : ⟦ 𝒞T (Πo B) ⟧T (δ , F)}
        → ((f' : Tm Δ (Πo B [ σ ]T)) → f' ≡ˢ f → _≡ᶠ_ {A = ⟦ 𝒞C (Γ' ▷ Πo B) ⟧C} ((δ , F) , G) (Pt σ f' γ))
        → (ô₁ : H (⟦ 𝒞y Γ' ⟧o δ) (⟦ o [ 𝒞p Δ ]o ⟧o γ)) → ô₁ ≅ᶠ ⟦ 𝒞w o ⟧t γ
        → _≡ᶠ_ {A = ⟦ 𝒞C ((Γ' ▷o) ▷ B) ⟧C}
               ((((δ , ⟦ o [ 𝒞p Δ ]o ⟧o γ) , ô₁) , F (⟦ o [ 𝒞p Δ ]o ⟧o γ)) , appoᴳ {B = B} {δ = δ} {F = F} G (⟦ o [ 𝒞p Δ ]o ⟧o γ) ô₁)
               (Pt (σ ,o o) s γ)
  appoP {f = f} {o} .(appoS f o) reflˢ γ k ô₁ eô = appoP₁ f o γ (k f reflˢ) ô₁ eô

  -- The base of a chain, and its end.
  baseP : {Γ' Δ : Con} {T : Ty Γ'} {σ : Sub Δ Γ'} {t : Tm Δ (T [ σ ]T)} (s : Tm Δ (T [ σ ]T)) → s ≡ˢ t
        → (γ : ⟦ 𝒞C Δ ⟧C) {P : ⟦ 𝒞C (Γ' ▷ T) ⟧C} → P ≡ᶠ Pt σ t γ → P ≡ᶠ Pt σ s γ
  baseP s reflˢ γ e = e

  ----------------------------------------------------------------------
  -- Translated letters, keyed on the untranslated syntax.

  𝒞coeᵏ' : {Γ : Con} {A B : Ty Γ} {e : A ≈ B} {t : Tm Γ A} (s : Tm Γ B) → s ≡ˢ coe e t → (γ : ⟦ 𝒞C Γ ⟧C)
         → {Z : Set} {z : Z} → ((t' : Tm Γ A) → t' ≡ˢ t → ⟦ 𝒞t t' ⟧t γ ≅ᶠ z) → ⟦ 𝒞t s ⟧t γ ≅ᶠ z
  𝒞coeᵏ' {Γ} {A} {B} {e} {t} .(coe e t) reflˢ γ k = ≅ᶠ-tr (coeG-β e t (𝒞p Γ) (𝒞T A) (𝒞T B) (𝒞≈ e) (𝒞t t) γ) (k t reflˢ)

  -- A weakened letter.
  wkh𝒞 : {Γ : Con} {A : Ty Γ} {a b : Obj Γ} {t : Tm Γ (hom a b)} (s : Tm (Γ ▷ A) (hom (a [ wk ]o) (b [ wk ]o)))
       → s ≡ˢ wkh t (wk {A = A}) → (γ : ⟦ 𝒞C (Γ ▷ A) ⟧C)
       → {Z : Set} {z : Z} → ((t' : Tm Γ (hom a b)) → t' ≡ˢ t → ⟦ 𝒞t t' ⟧t (fst (fst γ)) ≅ᶠ z) → ⟦ 𝒞t s ⟧t γ ≅ᶠ z
  wkh𝒞 {Γ} {A} {a} {b} {t} .(wkh t wk) reflˢ γ k =
    ≅ᶠ-tr (coeG-β hom[] (t [ wk ]t) (𝒞p (Γ ▷ A)) (𝒞T (hom a b [ wk ]T)) (𝒞T (hom (a [ wk ]o) (b [ wk ]o))) (𝒞≈ hom[])
                  (𝒞t (t [ wk ]t)) γ)
          (≅ᶠ-tr (subG-β t wk (𝒞p Γ) (𝒞p (Γ ▷ A)) (𝒞T (hom a b)) (𝒞S (wk {A = A})) (N₀ wk) (nat wk) (𝒞t t) γ)
                 (k t reflˢ))

  -- The last letter.
  vh𝒞 : {Γ : Con} {a b : Obj Γ} (s : Tm (Γ ▷ hom a b) (hom (a [ wk ]o) (b [ wk ]o)))
      → s ≡ˢ coe (hom[] {a = a} {b} {σ = wk}) vz → (γ : ⟦ 𝒞C (Γ ▷ hom a b) ⟧C) → ⟦ 𝒞t s ⟧t γ ≅ᶠ snd γ
  vh𝒞 {Γ} {a} {b} .(coe hom[] vz) reflˢ ((γ , u) , û) =
    ≅ᶠ-tr (coeG-β hom[] vz (𝒞p (Γ ▷ hom a b)) (𝒞T (hom a b [ wk ]T)) (𝒞T (hom (a [ wk ]o) (b [ wk ]o))) (𝒞≈ hom[])
                  (𝒞t vz) ((γ , u) , û))
          (vzG-β (hom a b) (𝒞p Γ) (𝒞T (hom a b)) (N₀ wk) γ u û)

  -- A variable under a substitution, and a variable.
  𝒞subᵏ' : {Γ Δ : Con} {A : Ty Γ} {t : Tm Γ A} {σ : Sub Δ Γ} (s : Tm Δ (A [ σ ]T)) → s ≡ˢ t [ σ ]t
         → (γ : ⟦ 𝒞C Δ ⟧C) → ⟦ 𝒞t s ⟧t γ ≅ᶠ ⟦ 𝒞t t ⟧t (⟦ 𝒞S σ ⟧S γ)
  𝒞subᵏ' {Γ} {Δ} {A} {t} {σ} .(t [ σ ]t) reflˢ γ = subG-β t σ (𝒞p Γ) (𝒞p Δ) (𝒞T A) (𝒞S σ) (N₀ σ) (nat σ) (𝒞t t) γ

  𝒞vz≅ : {Γ : Con} {A : Ty Γ} (P : ⟦ 𝒞C (Γ ▷ A) ⟧C) → ⟦ 𝒞t (vz {Γ} {A}) ⟧t P ≅ᶠ snd P
  𝒞vz≅ {Γ} {A} ((γ , a) , â) = vzG-β A (𝒞p Γ) (𝒞T A) (N₀ wk) γ a â

  -- A variable under a substitution.
  subvz𝒞 : {Γ Δ : Con} {A : Ty Γ} {σ : Sub Δ (Γ ▷ A)} (s : Tm Δ (A [ wk ]T [ σ ]T)) → s ≡ˢ vz [ σ ]t
         → (γ : ⟦ 𝒞C Δ ⟧C) → ⟦ 𝒞t s ⟧t γ ≅ᶠ snd (⟦ 𝒞S σ ⟧S γ)
  subvz𝒞 {Γ} {A = A} {σ = σ} .(vz [ σ ]t) reflˢ γ = ≅ᶠ-tr (𝒞subᵏ' (vz {Γ} {A} [ σ ]t) reflˢ γ) (𝒞vz≅ {Γ} {A} (⟦ 𝒞S σ ⟧S γ))

  -- The base of a chain, from its components (keyed, so that the caller
  -- never spells the types).
  opaque
    unfolding Pt
    baseP' : {Γ' Δ : Con} {T : Ty Γ'} {σ : Sub Δ Γ'} {t : Tm Δ (T [ σ ]T)} (s : Tm Δ (T [ σ ]T)) → s ≡ˢ t
           → (γ : ⟦ 𝒞C Δ ⟧C) (δ : ⟦ 𝒞C Γ' ⟧C) (F : ⟦ T [ 𝒞p Γ' ]T ⟧T δ) (G : ⟦ 𝒞T T ⟧T (δ , F))
           → δ ≡ᶠ ⟦ 𝒞S σ ⟧S γ
           → ((t' : Tm Δ (T [ σ ]T)) → t' ≡ˢ t → F ≅ᶠ ⟦ t' ⟧t (⟦ 𝒞p Δ ⟧S γ))
           → ((t' : Tm Δ (T [ σ ]T)) → t' ≡ˢ t → G ≅ᶠ ⟦ 𝒞t t' ⟧t γ)
           → _≡ᶠ_ {A = ⟦ 𝒞C (Γ' ▷ T) ⟧C} ((δ , F) , G) (Pt σ s γ)
    baseP' {Δ = Δ} {T} {σ} {t} .t reflˢ γ δ F G eδ eF eG =
      pair≡ᶠ (pair≡ᶠ eδ (≅ᶠ-tr (eF t reflˢ) (≅ᶠ-sym (coeTm≅ ([]≈ {σ = wk} (N₀ σ {A = T})) vz (⟦ ⟨ t [ 𝒞p Δ ]t ⟩ ⟧S γ)))))
             (eG t reflˢ)

  stop𝒞 : {Γ : Con} {A : Ty Γ} {t : Tm Γ A} (t' : Tm Γ A) → t' ≡ˢ t → (γ : ⟦ 𝒞C Γ ⟧C) → ⟦ 𝒞t t' ⟧t γ ≅ᶠ ⟦ 𝒞t t ⟧t γ
  stop𝒞 t' reflˢ γ = hᶠ reflᶠ reflᶠ

  -- The value at the top of a chain is the translation of a coercion of
  -- the chain's term (the middle term is compared only here, generically).
  sndCoe : {Γ' Δ : Con} {T : Ty Γ'} {σ : Sub Δ Γ'} {t : Tm Δ (T [ σ ]T)} {B : Ty Δ} {e : T [ σ ]T ≈ B}
           {γ : ⟦ 𝒞C Δ ⟧C} {P : ⟦ 𝒞C (Γ' ▷ T) ⟧C}
         → P ≡ᶠ Pt σ t γ → (s : Tm Δ B) → s ≡ˢ coe e t → snd P ≅ᶠ ⟦ 𝒞t s ⟧t γ
  sndCoe {Δ = Δ} {T} {σ} {t} {B} {e} {γ} eq .(coe e t) reflˢ =
    ≅ᶠ-tr (sndPt {σ = σ} {s = t} {γ = γ} eq) (≅ᶠ-sym (coeG-β e t (𝒞p Δ) (𝒞T (T [ σ ]T)) (𝒞T B) (𝒞≈ e) (𝒞t t) γ))
