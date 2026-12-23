{-# OPTIONS --two-level --without-K #-}

------------------------------------------------------------------------
-- The translation of a coerced, substituted term is computed at the
-- translated substitution, which reduces the translated composite to its
-- template.
--
--   compT-def  the body of compT, which is opaque: a coercion of the
--              template substituted by an instance;
--   𝒞coeSub    the translation of a coerced substituted term, by coeG-β
--              and then subG-β.
------------------------------------------------------------------------

module Cayley.Correctness.K5.Step09 where

open import Agda.Primitive
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
open import Agda.Builtin.Unit
open import Cayley.Correctness.Syntax.Base
open Syntax
open import Cayley.Correctness.Syntax.Conversions
open import Cayley.Correctness.Translation.Generic
open import Cayley.Correctness.Translation.Kernel
open import Cayley.Correctness.Translation.Translation
open import Cayley.Correctness.Translation.Composition
open import Cayley.Correctness.Evaluation.Generic
open import Cayley.Correctness.Evaluation.GenericConstructors
open import Cayley.Correctness.Evaluation.Chaining
open import Cayley.Correctness.Evaluation.GenericApplication

-- The value of a heterogeneous equation's right-hand side (so that a
-- lemma whose clause matches can state its result as another's).
≅R : {A B : Set} {x : A} {y : B} → x ≅ᶠ y → B
≅R {y = y} _ = y

-- compT's body (Translation.Composition.compT is opaque), for the keyed lemma
-- below.
opaque
  unfolding compT
  compT-def : {Γ X : Con} {a b c : Obj Γ} (s : Tm Γ (hom b c)) (t : Tm Γ (hom a b)) (p : Sub X Γ) (y : Obj X) (bs : Sub X ℬ)
              (wa : Tm X (hom y (a [ p ]o))) (wb : Tm X (hom y (b [ p ]o))) (wc : Tm X (hom y (c [ p ]o)))
              (ŝ : Tm X (homT p y wb wc [ ⟨ s [ p ]t ⟩ ]T)) (t̂ : Tm X (homT p y wa wb [ ⟨ t [ p ]t ⟩ ]T))
            → compT s t p y bs wa wb wc ŝ t̂
              ≡ˢ coe (tr≈ (Inst.VI bs y (a [ p ]o) (b [ p ]o) (c [ p ]o) wa wb wc (coe hom[] (s [ p ]t)) (coe hom[] (t [ p ]t))
                                    (coe (homAtG p y wb wc (s [ p ]t)) ŝ) (coe (homAtG p y wa wb (t [ p ]t)) t̂))
                           (tr≈ (IdC refl≈ (≅→≈t (≅coe ≅∙ ≅· (≅sym (≅coe ≅∙ ≅·[])) ≅refl)) coe-refl)
                                (sym≈ (homAtG p y wa wc (s · t [ p ]t)))))
                     (Tmpl [ Inst.ιC bs y (a [ p ]o) (b [ p ]o) (c [ p ]o) wa wb wc (coe hom[] (s [ p ]t)) (coe hom[] (t [ p ]t))
                                     (coe (homAtG p y wb wc (s [ p ]t)) ŝ) (coe (homAtG p y wa wb (t [ p ]t)) t̂) ]t)
  compT-def {a = a} {b} {c} s t p y bs wa wb wc ŝ t̂ = reflˢ

module _ {Ob : Set} (H : Ob → Ob → Set) (m : (a b c : Ob) → H b c → H a b → H a c) where

  open Interp H m
  open EvG H m
  open Chain H m
  open App H m

  -- A coercion of a substituted term, translated.
  𝒞coeSub : {Γ Δ : Con} {A : Ty Γ} {B : Ty Δ} {u : Tm Γ A} {σ : Sub Δ Γ} {e : A [ σ ]T ≈ B}
            (s : Tm Δ B) → s ≡ˢ coe e (u [ σ ]t) → (γ : ⟦ 𝒞C Δ ⟧C) → ⟦ 𝒞t s ⟧t γ ≅ᶠ ⟦ 𝒞t u ⟧t (⟦ 𝒞S σ ⟧S γ)
  𝒞coeSub {Γ} {Δ} {A} {B} {u} {σ} {e} .(coe e (u [ σ ]t)) reflˢ γ =
    ≅ᶠ-tr (coeG-β e (u [ σ ]t) (𝒞p Δ) (𝒞T (A [ σ ]T)) (𝒞T B) (𝒞≈ e) (𝒞t (u [ σ ]t)) γ)
          (subG-β u σ (𝒞p Γ) (𝒞p Δ) (𝒞T A) (𝒞S σ) (N₀ σ) (nat σ) (𝒞t u) γ)
