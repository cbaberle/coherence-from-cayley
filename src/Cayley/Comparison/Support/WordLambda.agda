{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- λ-abstraction over a whole word, and the β-law for applying the result to
-- that word.
--
--   lamW m u     the λ-closure of u : Tm (Y ▷W m) X, in ΠW m X;
--   loβ, llβ     one binder of appL against one λ, with the codomain
--                (and, at letters, the domain) converted;
--   appLβ        appL m P t ≅ u whenever t ≅ lamW m u (and the codomains
--                agree up to conversion).
------------------------------------------------------------------------

module Cayley.Comparison.Support.WordLambda where

open import Agda.Primitive
open import Agda.Builtin.Equality
open import Cayley.Correctness.Syntax.Base
open Syntax
open import Cayley.Correctness.Syntax.Conversions
open import Cayley.Correctness.Translation.Words
open import Cayley.Correctness.Translation.Application using (lo ; ll ; appL ; unlamo≅ ; unlam≅)

lamW : (m : ℕᵉ) {Y : Con} {X : Ty (Y ▷W m)} → Tm (Y ▷W m) X → Tm Y (ΠW m X)
lamW zero u    = lamo (lamo (lamo (lam (lam u))))
lamW (suc m) u = lamW m (lamo (lam u))

loβ : {X Z : Con} {C : Ty (X ▷o)} (L : Sub Z X) {C' : Ty (Z ▷o)} (t : Tm Z (Πo C [ L ]T)) (u : Tm (Z ▷o) C')
    → C [ L ↑o ]T ≈ C' → t ≅ lamo u → lo L t ≅ u
loβ L t u E p = unlamo≅ E (≅coe ≅∙ p) ≅∙ ≈t→≅ unlamo-lamo

llβ : {X Z : Con} {A : Ty X} {C : Ty (X ▷ A)} (L : Sub Z X) {A₀ : Ty Z} (e : A₀ ≈ A [ L ]T)
      {C' : Ty (Z ▷ A₀)} (t : Tm Z (Π A C [ L ]T)) (u : Tm (Z ▷ A₀) C')
    → C [ L ↑ ∘ cc e ]T ≈ C' → t ≅ lam u → ll L e t ≅ u
llβ {C = C} L e t u EC p =
  ≅coe ≅∙ ≅[≈s] cc≈ ≅∙ unlam≅ (sym≈ e) E (≅coe ≅∙ p) ≅∙ ≈t→≅ unlam-lam
  where
    E : C [ L ↑ ]T ≈ _ [ wk , coe ([]≈ (sym≈ e)) vz ]T
    E = tr≈ (sym≈ [id]) (tr≈ ([≈s] (sym≈s cc-inv)) (tr≈ (sym≈ [∘]) ([]≈ (tr≈ [∘] EC))))

appLβ : (m : ℕᵉ) {Γ Y₀ : Con} (P : Sub Y₀ Γ) {X : Ty (Γ ▷W m)} {X' : Ty (Y₀ ▷W m)}
        (t : Tm Y₀ (ΠW m X [ P ]T)) (u : Tm (Y₀ ▷W m) X')
      → X [ liftW m P ]T ≈ X' → t ≅ lamW m u → appL m P t ≅ u
appLβ zero P t u EX p =
  llβ ((P ↑o ↑o ↑o) ↑ ∘ cc (sym≈ hom[])) (sym≈ hom[]) _ u EX
  (llβ (P ↑o ↑o ↑o) (sym≈ hom[]) _ (lam u) (ΠS' EX)
  (loβ (P ↑o ↑o) _ (lam (lam u)) (tr≈ (ΠS (sym≈ hom[])) (ΠC₂ (ΠS' EX)))
  (loβ (P ↑o) _ (lamo (lam (lam u))) (tr≈ Πo[] (ΠoC (tr≈ (ΠS (sym≈ hom[])) (ΠC₂ (ΠS' EX)))))
  (loβ P t (lamo (lamo (lam (lam u)))) (tr≈ Πo[] (ΠoC (tr≈ Πo[] (ΠoC (tr≈ (ΠS (sym≈ hom[])) (ΠC₂ (ΠS' EX)))))))
       p))))
  where
    ΠS' : {Γ' Δ : Con} {A : Ty Γ'} {B : Ty (Γ' ▷ A)} {σ : Sub Δ Γ'} {A' : Ty Δ} {e : A' ≈ A [ σ ]T}
          {B' : Ty (Δ ▷ A')} → B [ σ ↑ ∘ cc e ]T ≈ B' → Π A B [ σ ]T ≈ Π A' B'
    ΠS' {e = e} E = tr≈ (ΠS e) (ΠC₂ E)
appLβ (suc m) P t u EX p =
  llβ (liftW m P ↑o) (eW m P) _ u EX
  (loβ (liftW m P) _ (lam u) (tr≈ (ΠS (eW m P)) (ΠC₂ EX))
  (appLβ m P t (lamo (lam u)) (tr≈ Πo[] (ΠoC (tr≈ (ΠS (eW m P)) (ΠC₂ EX)))) p))
