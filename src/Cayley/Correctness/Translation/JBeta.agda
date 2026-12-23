{-# OPTIONS --two-level --without-K #-}

------------------------------------------------------------------------
-- The translated eliminator J satisfies its computation rule.
--
-- The translated eliminator JT (in JTr) is J on the based path space at a₀,
-- after the exchange (y , ŷ , q , q̂) ↦ (y , q , ŷ , q̂), applied twice.  At
-- the refl point ρr it returns its base case (JTβ), by the second inverse
-- law of the exchange (exC), the application lemma app2, and the inverse of
-- λ under a substitution (unlam²Sub in Translation.Lambda).  JβG is the
-- clause of 𝒞≈t at Jcβ, the β-law of J with its base case converted (Jc in
-- Syntax.Base).
------------------------------------------------------------------------

module Cayley.Correctness.Translation.JBeta where

open import Agda.Primitive
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
open import Agda.Builtin.Unit
open import Cayley.Correctness.Syntax.Base
open Syntax
open import Cayley.Correctness.Syntax.Conversions
open import Cayley.Correctness.Translation.Generic
open import Cayley.Correctness.Translation.ConversionLemmas
open import Cayley.Correctness.Translation.Kernel
open import Cayley.Correctness.Translation.Lambda

------------------------------------------------------------------------
-- Application of a substituted function.

↑⟨⟩ : {Γ Δ : Con} {A : Ty Γ} {σ : Sub Δ Γ} {u : Tm Δ (A [ σ ]T)} → _↑ {A = A} σ ∘ ⟨ u ⟩ ≈s (σ , u)
↑⟨⟩ {u = u} = ↑∘, {u' = coe ([≈s] (sym≈s ∘id)) u} (≅coe ≅∙ ≅sym ≅coe) ∙s ,C≅ ∘id ≅coe

app1 : {Γ Δ : Con} {A : Ty Γ} {B : Ty (Γ ▷ A)} (f : Tm Γ (Π A B)) (σ : Sub Δ Γ) (u : Tm Δ (A [ σ ]T))
     → appS (f [ σ ]t) u ≅ unlam f [ σ , u ]t
app1 f σ u = ≅coe ≅∙ ≅[] (≈t→≅ (sym≈t unlam[])) ≅∙ ≅[∘] ≅∙ ≅[≈s] ↑⟨⟩

app2 : {Γ Δ : Con} {A₁ : Ty Γ} {A₂ : Ty (Γ ▷ A₁)} {B : Ty (Γ ▷ A₁ ▷ A₂)} (f : Tm Γ (Π A₁ (Π A₂ B)))
       (σ : Sub Δ Γ) (u₁ : Tm Δ (A₁ [ σ ]T)) (u₂ : Tm Δ (A₂ [ σ , u₁ ]T))
     → appS (appS (f [ σ ]t) u₁) u₂ ≅ unlam (unlam f) [ (σ , u₁) , u₂ ]t
app2 f σ u₁ u₂ =
  ≅coe ≅∙ ≅[] (≈t→≅ (tr≈t (unlamC (coeC (≅→≈t (app1 f σ u₁)))) (sym≈t unlam[]))) ≅∙ ≅[∘] ≅∙ ≅[≈s] ↑⟨⟩

------------------------------------------------------------------------
-- The β-law.

module JTβ {X : Con} {A₀ : Ty X} (T₀ : Ty (X ▷ A₀)) (a₀ : Tm X A₀) (â : Tm X (T₀ [ ⟨ a₀ ⟩ ]T))
           {Q : Ty (X ▷ A₀ ▷ T₀)} (E : Q ≈ IdV A₀ a₀ [ wk ]T)
           (rq : Tm X (Q [ ⟨ a₀ ⟩ , â ]T)) (prq : rq ≅ rfl a₀) where

  open IdVTr T₀ a₀ â
  open JTr T₀ a₀ â E rq prq

  ex⁺ : Sub Z (V ▷ T₀ [ wk ]T ▷ Q̂ [ ex₄ ]T)
  ex⁺ = (ex⁻ , ŷz) , q̂z

  PE : π₃ ∘ ex₄ ≈s wk
  PE = ≈sV (sym≈s ∘∘ ∙s ∘C wk∘, refl≈s ∙s ∘∘ ∙s ∘C refl≈s wk∘, ∙s wk∘↑)
           (≅sym ≅[∘] ≅∙ ≅[] (≅vz ≅∙ ≅coe) ≅∙ ≅vz ≅∙ ≅coe)

  A2 : (ex⁻ , ŷz) ∘ ex ≈s wk
  A2 = ≈sV (sym≈s ∘∘ ∙s ∘C wk∘, refl≈s ∙s ∘∘ ∙s ∘C refl≈s wk∘↑ ∙s sym≈s ∘∘ ∙s ∘C PE refl≈s)
           (≅sym ≅[∘] ≅∙ ≅[] ≅vz ≅∙ ≅[] ≅coe ≅∙ ≅[∘] ≅∙ ≅[≈s] wk∘↑ ≅∙ ≅sym ≅[∘]
            ≅∙ ≅[] (≅[∘] ≅∙ ≅[≈s] wk∘, ≅∙ ≅vz↑))

  -- The second inverse law of the exchange.
  exC : ex⁺ ∘ ex ≈s id
  exC = ≈sV (sym≈s ∘∘ ∙s ∘C wk∘, refl≈s ∙s A2 ∙s sym≈s ∘id)
            (≅sym ≅[∘] ≅∙ ≅[] (≅vz ≅∙ ≅coe) ≅∙ ≅vz↑ ≅∙ ≅sym ≅[id])

  eC₁ : IdV T̂ â ≈ Q̂ [ ex₄ ]T [ reflV a₀ ↑ ∘ cc E₁ ]T
  eC₁ = tr≈ E₂ [∘]

  S₁ : Sub (X ▷ T̂ ▷ IdV T̂ â) (V ▷ T₀ [ wk ]T ▷ Q̂ [ ex₄ ]T)
  S₁ = (reflV a₀ ↑ ∘ cc E₁) ↑ ∘ cc eC₁

  Q₁ : ρ₁ ↑ ∘ (cc E₁ ↑ ∘ cc E₂) ≈s S₁
  Q₁ = ≈sV (sym≈s ∘∘ ∙s ∘C wk∘↑ refl≈s ∙s ∘∘ ∙s ∘C refl≈s wkL ∙s sym≈s ∘∘ ∙s sym≈s wkL)
           (≅sym ≅[∘] ≅∙ ≅[] ≅vz↑ ≅∙ vzL ≅∙ ≅coe ≅∙ ≅sym (vzL ≅∙ ≅coe))

  Kμ : ex⁺ ∘ ρr ≈s S₁ ∘ r₃
  Kμ = ∘C refl≈s (sym≈s Z5) ∙s sym≈s ∘∘ ∙s ∘C exC refl≈s ∙s id∘
       ∙s ∘C refl≈s (sym≈s ∘∘) ∙s sym≈s ∘∘ ∙s ∘C Q₁ refl≈s

  module _ (D : Ty Z) where

    eD₁ : G₂ D ≈ D [ ex ]T [ S₁ ]T
    eD₁ = tr≈ ([]≈ [∘]) (tr≈ [∘] ([≈s] (∘∘ ∙s Q₁)))

    -- Generically in the base case W and its packaging B'.
    JTβ' : (W : Tm (X ▷ T̂ ▷ IdV T̂ â) (G₂ D)) (B' : Tm X (C₁ D [ reflV a₀ ]T)) (pB : B' ≅ lam (lam W))
           (d : Tm X (D [ ρr ]T)) (pW : W [ r₃ ]t ≅ d)
           {K : Ty Z} (Q' : K ≈ D)
           (u : Tm Z K) (pu : u ≅ appS (appS (J (C₁ D) B' [ ex⁻ ]t) ŷz) q̂z)
         → coe Q' u [ ρr ]t ≅ d
    JTβ' W B' pB d pW Q' u pu =
      ≅[] (≅coe ≅∙ pu ≅∙ app2 (J (C₁ D) B') ex⁻ ŷz q̂z) ≅∙ ≅[∘] ≅∙ ≅[≈s] Kμ ≅∙ ≅sym ≅[∘]
      ≅∙ ≅[] (≅sym P1) ≅∙ pW
      where
        P1 : W ≅ unlam (unlam (J (C₁ D) B')) [ S₁ ]t
        P1 = ≅sym (≈t→≅ (tr≈t (unlamC unlam-lam) unlam-lam))
             ≅∙ unlam²Sub (reflV a₀) (J (C₁ D) B') E₁ eC₁ eD₁ (lam (lam W)) (≅sym pB ≅∙ ≅sym (≈t→≅ Jβ))

    JTβ : (d : Tm X (D [ ρr ]T)) → JT D d [ ρr ]t ≅ d
    JTβ d = JTβ' _ _ ≅coe d (≈t→≅ Jβ ≅∙ ≅coe) _ _ ≅refl

------------------------------------------------------------------------
-- The clause for Jβ.

JβG : {Γ X : Con} {A : Ty Γ} {a : Tm Γ A} (C : Ty (Γ ▷ A ▷ IdV A a)) {D : Ty Γ}
      (eD : D ≈ C [ reflV a ]T) (d : Tm Γ D)
      (p : Sub X Γ) (T : Ty (X ▷ A [ p ]T)) (â : Tm X (T [ ⟨ a [ p ]t ⟩ ]T))
      (C' : Ty (X ▷ A [ p ]T ▷ T ▷ IdV A a [ p ↑ ∘ wk ]T ▷ IdVTr.IdVT T (a [ p ]t) â [ cc (EV a p T) ]T
                ▷ C [ _↑ {A = IdV A a} (p ↑ ∘ wk) ∘ wk ]T))
      (natR : (_↑ {A = IdV A a} (p ↑ ∘ wk) ∘ wk) ∘ SReflG a p T â ≈s reflV a ∘ p)
      (eN : C [ reflV a ]T [ p ]T ≈ C [ _↑ {A = IdV A a} (p ↑ ∘ wk) ∘ wk ]T [ SReflG a p T â ]T)
      (TD : Ty (X ▷ D [ p ]T)) (ÊD : TD ≈ C' [ SReflG a p T â ↑ ∘ (wk , coe ([]≈ eN) vz) ]T [ cc ([]≈ eD) ]T)
      (d̂ : Tm X (TD [ ⟨ d [ p ]t ⟩ ]T))
      {K : Ty X} (Es : C' [ ⟨ Jc C eD d [ _↑ {A = IdV A a} (p ↑ ∘ wk) ∘ wk ]t ⟩ ]T [ SReflG a p T â ]T ≈ K)
    → coe Es (JG C eD d p T â C' natR eN TD ÊD d̂ [ SReflG a p T â ]t)
      ≅ coeG eD d p TD (C' [ SReflG a p T â ↑ ∘ (wk , coe ([]≈ eN) vz) ]T) ÊD d̂
JβG {a = a} C eD d p T â C' natR eN TD ÊD d̂ Es =
  ≅coe ≅∙ JTβ.JTβ T (a [ p ]t) â (EV a p T) (rVG p a â) ≅coe _ _ ≅∙ ≅coe
