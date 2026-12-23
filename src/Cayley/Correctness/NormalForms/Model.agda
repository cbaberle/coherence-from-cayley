{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- At each point of the proposition, every term of the language preserves the
-- triangles that say that a value at the collage is in normal form.
--
-- Over the six interpretations and relational models of NormalForms.Collage
-- (the collage Ip, the source I₁, the target I₂, and R⊤, Rr, R⊥ between
-- them), by one mutual outer induction on the syntax:
--
--   NC Γ            evidence that a collage point, a source point and a
--                   target point with their three relational points form
--                   a triangle (objects: q⊥ ≡ q⊤ ∙ qᵣ);
--   NT A            the predicate "the three relational values form a
--                   triangle", a family over the context's evidence:
--     hom    the collage's fibre path at π is the source relation, over
--            the two projections (NormalForms.Collage.homN);
--     Id     paths over the three paths and three relational paths, in
--            the evidence of A, between the fundamental lemma at the two
--            ends (NormalForms.Types.IdN);
--     IdV    likewise, from the fundamental lemma at the base point to
--            the variable's evidence;
--     Π, Πo  arguments with evidence to results with evidence;
--   NO x, NS σ      objects and substitutions preserve it;
--   NFl t           the fundamental lemma: every term's three relational
--                   values form a triangle at a triangle point;
--   N≈, N≈s, N≈t    conversions respect it, as outer equalities of whole
--                   families over the six underlying models'.
--
-- The model is that of Syntax.IdentityExtension, over a triangle of
-- relational models instead of the diagonal of one; the conversion clauses
-- are the generic lemmas of NormalForms.Types, NormalForms.Terms,
-- NormalForms.Lambda and NormalForms.J, matched on reflᶠ.  J (Jc) is
-- eliminated at π on the three paths, the three relational paths and the
-- evidence path (NormalForms.Types.Jᴺ), so Jcβ holds on the nose.  Function
-- extensionality for outer equality is not used.
--
-- In NormalForms.Main, the full normal-form evidence is the codomain
-- relation (R⊥) with, for every π, the R⊤ relation and this triangle.
------------------------------------------------------------------------

module Cayley.Correctness.NormalForms.Model where

open import Agda.Primitive
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
open import Agda.Builtin.Unit
open import Cayley.Foundations.Prelude using (hProp ; ⟨_⟩)
open import Cayley.Correctness.Syntax.Base
open import Cayley.Correctness.Syntax.RelationalModel
open import Cayley.Correctness.NormalForms.Types
open import Cayley.Correctness.NormalForms.Terms
open import Cayley.Correctness.NormalForms.Lambda
open import Cayley.Correctness.NormalForms.J
import Cayley.Recursion.Step as RC
import Cayley.LowLevels.Level1 as L1
import Cayley.Correctness.NormalForms.Collage as NH

module Model {Ob : Set} {H K : Ob → Ob → Set} (F : (a b : Ob) → H a b → K a b)
             (m : RC.Comp Ob H) (m' : RC.Comp Ob K) (φ : L1.isFunctor Ob F m m') (p : hProp) (π : ⟨ p ⟩) where

  open Syntax
  open NH.Base F m m' φ p public
  open At π public

  ----------------------------------------------------------------------
  -- The evidence.

  NC  : (Γ : Con) → TB R⊤.⟦ Γ ⟧Cᴿ Rr.⟦ Γ ⟧Cᴿ R⊥.⟦ Γ ⟧Cᴿ
  NO  : {Γ : Con} (x : Obj Γ)
      → ObN {X⊤ = R⊤.⟦ Γ ⟧Cᴿ} {Xᵣ = Rr.⟦ Γ ⟧Cᴿ} {X⊥ = R⊥.⟦ Γ ⟧Cᴿ} {Xₙ = NC Γ}
            (λ γₚ γ₁ γ⊤ → R⊤.⟦ x ⟧oᴿ γ⊤) (λ γ₁ γ₂ γᵣ → Rr.⟦ x ⟧oᴿ γᵣ) (λ γₚ γ₂ γ⊥ → R⊥.⟦ x ⟧oᴿ γ⊥)
  NT  : {Γ : Con} (A : Ty Γ)
      → NFF R⊤.⟦ Γ ⟧Cᴿ Rr.⟦ Γ ⟧Cᴿ R⊥.⟦ Γ ⟧Cᴿ (NC Γ) {Ip.⟦ A ⟧T} {I₁.⟦ A ⟧T} {I₂.⟦ A ⟧T}
            (λ γₚ γ₁ γ⊤ → R⊤.⟦ A ⟧Tᴿ γ⊤) (λ γ₁ γ₂ γᵣ → Rr.⟦ A ⟧Tᴿ γᵣ) (λ γₚ γ₂ γ⊥ → R⊥.⟦ A ⟧Tᴿ γ⊥)
  NS  : {Δ Γ : Con} (σ : Sub Δ Γ)
      → SubN R⊤.⟦ Δ ⟧Cᴿ Rr.⟦ Δ ⟧Cᴿ R⊥.⟦ Δ ⟧Cᴿ R⊤.⟦ Γ ⟧Cᴿ Rr.⟦ Γ ⟧Cᴿ R⊥.⟦ Γ ⟧Cᴿ (NC Δ) (NC Γ)
             Ip.⟦ σ ⟧S I₁.⟦ σ ⟧S I₂.⟦ σ ⟧S
             (λ δₚ δ₁ δ⊤ → R⊤.⟦ σ ⟧Sᴿ δ⊤) (λ δ₁ δ₂ δᵣ → Rr.⟦ σ ⟧Sᴿ δᵣ) (λ δₚ δ₂ δ⊥ → R⊥.⟦ σ ⟧Sᴿ δ⊥)
  NFl : {Γ : Con} {A : Ty Γ} (t : Tm Γ A)
      → TmN (NT A) Ip.⟦ t ⟧t I₁.⟦ t ⟧t I₂.⟦ t ⟧t
            (λ γₚ γ₁ γ⊤ → R⊤.⟦ t ⟧tᴿ γ⊤) (λ γ₁ γ₂ γᵣ → Rr.⟦ t ⟧tᴿ γᵣ) (λ γₚ γ₂ γ⊥ → R⊥.⟦ t ⟧tᴿ γ⊥)
  oLN : {Γ Δ : Con} (x : Obj Γ) (σ : Sub Δ Γ)
      → coeON {X⊤ = R⊤.⟦ Δ ⟧Cᴿ} {Xᵣ = Rr.⟦ Δ ⟧Cᴿ} {X⊥ = R⊥.⟦ Δ ⟧Cᴿ} {Xₙ = NC Δ}
              {u⊤ = λ δₚ δ₁ δ⊤ → R⊤.⟦ x ⟧oᴿ (R⊤.⟦ σ ⟧Sᴿ δ⊤)} {uᵣ = λ δ₁ δ₂ δᵣ → Rr.⟦ x ⟧oᴿ (Rr.⟦ σ ⟧Sᴿ δᵣ)}
              {u⊥ = λ δₚ δ₂ δ⊥ → R⊥.⟦ x ⟧oᴿ (R⊥.⟦ σ ⟧Sᴿ δ⊥)}
              {v⊤ = λ δₚ δ₁ δ⊤ → R⊤.⟦ x [ σ ]o ⟧oᴿ δ⊤} {vᵣ = λ δ₁ δ₂ δᵣ → Rr.⟦ x [ σ ]o ⟧oᴿ δᵣ}
              {v⊥ = λ δₚ δ₂ δ⊥ → R⊥.⟦ x [ σ ]o ⟧oᴿ δ⊥}
              (Ip.oL x σ) (I₁.oL x σ) (I₂.oL x σ) (R⊤.oLᴿ x σ) (Rr.oLᴿ x σ) (R⊥.oLᴿ x σ)
              (λ δₚ δ₁ δ₂ δ⊤ δᵣ δ⊥ δₙ → NO x (Ip.⟦ σ ⟧S δₚ) (I₁.⟦ σ ⟧S δ₁) (I₂.⟦ σ ⟧S δ₂)
                                             (R⊤.⟦ σ ⟧Sᴿ δ⊤) (Rr.⟦ σ ⟧Sᴿ δᵣ) (R⊥.⟦ σ ⟧Sᴿ δ⊥)
                                             (NS σ δₚ δ₁ δ₂ δ⊤ δᵣ δ⊥ δₙ))
        ≡ᶠ NO (x [ σ ]o)
  N≈  : {Γ : Con} {A B : Ty Γ} (e : A ≈ B)
      → NT A ≡ᶠ exN {RA⊤ = λ γₚ γ₁ γ⊤ → R⊤.⟦ A ⟧Tᴿ γ⊤} {RAᵣ = λ γ₁ γ₂ γᵣ → Rr.⟦ A ⟧Tᴿ γᵣ}
                    {RA⊥ = λ γₚ γ₂ γ⊥ → R⊥.⟦ A ⟧Tᴿ γ⊥}
                    {RB⊤ = λ γₚ γ₁ γ⊤ → R⊤.⟦ B ⟧Tᴿ γ⊤} {RBᵣ = λ γ₁ γ₂ γᵣ → Rr.⟦ B ⟧Tᴿ γᵣ}
                    {RB⊥ = λ γₚ γ₂ γ⊥ → R⊥.⟦ B ⟧Tᴿ γ⊥}
                    Ip.⟦ e ⟧≈ I₁.⟦ e ⟧≈ I₂.⟦ e ⟧≈ R⊤.⟦ e ⟧≈ᴿ Rr.⟦ e ⟧≈ᴿ R⊥.⟦ e ⟧≈ᴿ (NT B)

  N≈s : {Δ Γ : Con} {σ τ : Sub Δ Γ} (e : σ ≈s τ)
      → coeSN {X⊤ = R⊤.⟦ Δ ⟧Cᴿ} {Xᵣ = Rr.⟦ Δ ⟧Cᴿ} {X⊥ = R⊥.⟦ Δ ⟧Cᴿ} {Y⊤ = R⊤.⟦ Γ ⟧Cᴿ} {Yᵣ = Rr.⟦ Γ ⟧Cᴿ} {Y⊥ = R⊥.⟦ Γ ⟧Cᴿ}
              {Xₙ = NC Δ} {Yₙ = NC Γ}
              {f⊤ = λ δₚ δ₁ δ⊤ → R⊤.⟦ σ ⟧Sᴿ δ⊤} {fᵣ = λ δ₁ δ₂ δᵣ → Rr.⟦ σ ⟧Sᴿ δᵣ} {f⊥ = λ δₚ δ₂ δ⊥ → R⊥.⟦ σ ⟧Sᴿ δ⊥}
              {g⊤ = λ δₚ δ₁ δ⊤ → R⊤.⟦ τ ⟧Sᴿ δ⊤} {gᵣ = λ δ₁ δ₂ δᵣ → Rr.⟦ τ ⟧Sᴿ δᵣ} {g⊥ = λ δₚ δ₂ δ⊥ → R⊥.⟦ τ ⟧Sᴿ δ⊥}
              Ip.⟦ e ⟧≈s I₁.⟦ e ⟧≈s I₂.⟦ e ⟧≈s R⊤.⟦ e ⟧≈sᴿ Rr.⟦ e ⟧≈sᴿ R⊥.⟦ e ⟧≈sᴿ (NS σ)
        ≡ᶠ NS τ
  N≈t : {Γ : Con} {A : Ty Γ} {s t : Tm Γ A} (e : s ≈t t)
      → coeTN {N = NT A}
              {s⊤ = λ γₚ γ₁ γ⊤ → R⊤.⟦ s ⟧tᴿ γ⊤} {sᵣ = λ γ₁ γ₂ γᵣ → Rr.⟦ s ⟧tᴿ γᵣ} {s⊥ = λ γₚ γ₂ γ⊥ → R⊥.⟦ s ⟧tᴿ γ⊥}
              {t⊤ = λ γₚ γ₁ γ⊤ → R⊤.⟦ t ⟧tᴿ γ⊤} {tᵣ = λ γ₁ γ₂ γᵣ → Rr.⟦ t ⟧tᴿ γᵣ} {t⊥ = λ γₚ γ₂ γ⊥ → R⊥.⟦ t ⟧tᴿ γ⊥}
              Ip.⟦ e ⟧≈t I₁.⟦ e ⟧≈t I₂.⟦ e ⟧≈t R⊤.⟦ e ⟧≈tᴿ Rr.⟦ e ⟧≈tᴿ R⊥.⟦ e ⟧≈tᴿ (NFl s)
        ≡ᶠ NFl t

  NC ε             = λ _ _ _ _ _ _ → ⊤
  NC (Γ ▷ A)       = ΣN (NC Γ) (NT A)
  NC (Γ ▷o)        = ΣNo (NC Γ)

  NO oz γₚ γ₁ γ₂ γ⊤ γᵣ γ⊥ γₙ      = snd γₙ
  NO (os x) γₚ γ₁ γ₂ γ⊤ γᵣ γ⊥ γₙ  = NO x (fst γₚ) (fst γ₁) (fst γ₂) (fst γ⊤) (fst γᵣ) (fst γ⊥) (fst γₙ)
  NO (oso x) γₚ γ₁ γ₂ γ⊤ γᵣ γ⊥ γₙ = NO x (fst γₚ) (fst γ₁) (fst γ₂) (fst γ⊤) (fst γᵣ) (fst γ⊥) (fst γₙ)

  NT (hom a b)   = homN (NO a) (NO b)
  NT (Id A s t)  = IdN (NT A) (NFl s) (NFl t)
  NT {Γ ▷ A} (IdV A a) = IdVN (NC Γ) (NT A) (NFl a)
  NT (Π A B)     = ΠN (NT A) (NT B)
  NT (Πo B)      = ΠoN (NT B)
  NT (A [ σ ]T)  = subN (NT A) Ip.⟦ σ ⟧S I₁.⟦ σ ⟧S I₂.⟦ σ ⟧S
                        (λ δₚ δ₁ δ⊤ → R⊤.⟦ σ ⟧Sᴿ δ⊤) (λ δ₁ δ₂ δᵣ → Rr.⟦ σ ⟧Sᴿ δᵣ) (λ δₚ δ₂ δ⊥ → R⊥.⟦ σ ⟧Sᴿ δ⊥) (NS σ)

  NS id δₚ δ₁ δ₂ δ⊤ δᵣ δ⊥ δₙ        = δₙ
  NS ε δₚ δ₁ δ₂ δ⊤ δᵣ δ⊥ δₙ         = tt
  NS (σ ∘ τ) δₚ δ₁ δ₂ δ⊤ δᵣ δ⊥ δₙ   =
    NS σ (Ip.⟦ τ ⟧S δₚ) (I₁.⟦ τ ⟧S δ₁) (I₂.⟦ τ ⟧S δ₂) (R⊤.⟦ τ ⟧Sᴿ δ⊤) (Rr.⟦ τ ⟧Sᴿ δᵣ) (R⊥.⟦ τ ⟧Sᴿ δ⊥)
         (NS τ δₚ δ₁ δ₂ δ⊤ δᵣ δ⊥ δₙ)
  NS wk δₚ δ₁ δ₂ δ⊤ δᵣ δ⊥ δₙ        = fst δₙ
  NS wko δₚ δ₁ δ₂ δ⊤ δᵣ δ⊥ δₙ       = fst δₙ
  NS (σ , t) δₚ δ₁ δ₂ δ⊤ δᵣ δ⊥ δₙ   = NS σ δₚ δ₁ δ₂ δ⊤ δᵣ δ⊥ δₙ , NFl t δₚ δ₁ δ₂ δ⊤ δᵣ δ⊥ δₙ
  NS (σ ,o a) δₚ δ₁ δ₂ δ⊤ δᵣ δ⊥ δₙ  = NS σ δₚ δ₁ δ₂ δ⊤ δᵣ δ⊥ δₙ , NO a δₚ δ₁ δ₂ δ⊤ δᵣ δ⊥ δₙ
  NS (σ ↑) δₚ δ₁ δ₂ δ⊤ δᵣ δ⊥ δₙ     =
    NS σ (fst δₚ) (fst δ₁) (fst δ₂) (fst δ⊤) (fst δᵣ) (fst δ⊥) (fst δₙ) , snd δₙ
  NS (σ ↑o) δₚ δ₁ δ₂ δ⊤ δᵣ δ⊥ δₙ    =
    NS σ (fst δₚ) (fst δ₁) (fst δ₂) (fst δ⊤) (fst δᵣ) (fst δ⊥) (fst δₙ) , snd δₙ
  NS (reflV a) δₚ δ₁ δ₂ δ⊤ δᵣ δ⊥ δₙ = (δₙ , NFl a δₚ δ₁ δ₂ δ⊤ δᵣ δ⊥ δₙ) , refl

  NFl vz γₚ γ₁ γ₂ γ⊤ γᵣ γ⊥ γₙ          = snd γₙ
  NFl (t [ σ ]t) γₚ γ₁ γ₂ γ⊤ γᵣ γ⊥ γₙ  =
    NFl t (Ip.⟦ σ ⟧S γₚ) (I₁.⟦ σ ⟧S γ₁) (I₂.⟦ σ ⟧S γ₂) (R⊤.⟦ σ ⟧Sᴿ γ⊤) (Rr.⟦ σ ⟧Sᴿ γᵣ) (R⊥.⟦ σ ⟧Sᴿ γ⊥)
          (NS σ γₚ γ₁ γ₂ γ⊤ γᵣ γ⊥ γₙ)
  NFl (lam t) γₚ γ₁ γ₂ γ⊤ γᵣ γ⊥ γₙ     =
    λ aₚ a₁ a₂ a⊤ aᵣ a⊥ aₙ → NFl t (γₚ , aₚ) (γ₁ , a₁) (γ₂ , a₂) (γ⊤ , a⊤) (γᵣ , aᵣ) (γ⊥ , a⊥) (γₙ , aₙ)
  NFl (unlam t) γₚ γ₁ γ₂ γ⊤ γᵣ γ⊥ γₙ   =
    NFl t (fst γₚ) (fst γ₁) (fst γ₂) (fst γ⊤) (fst γᵣ) (fst γ⊥) (fst γₙ)
          (snd γₚ) (snd γ₁) (snd γ₂) (snd γ⊤) (snd γᵣ) (snd γ⊥) (snd γₙ)
  NFl (lamo t) γₚ γ₁ γ₂ γ⊤ γᵣ γ⊥ γₙ    =
    λ oₚ o₁ o₂ q⊤ qᵣ q⊥ qₙ → NFl t (γₚ , oₚ) (γ₁ , o₁) (γ₂ , o₂) (γ⊤ , q⊤) (γᵣ , qᵣ) (γ⊥ , q⊥) (γₙ , qₙ)
  NFl (unlamo t) γₚ γ₁ γ₂ γ⊤ γᵣ γ⊥ γₙ  =
    NFl t (fst γₚ) (fst γ₁) (fst γ₂) (fst γ⊤) (fst γᵣ) (fst γ⊥) (fst γₙ)
          (snd γₚ) (snd γ₁) (snd γ₂) (snd γ⊤) (snd γᵣ) (snd γ⊥) (snd γₙ)
  NFl (rfl a) γₚ γ₁ γ₂ γ⊤ γᵣ γ⊥ γₙ     = refl
  NFl (Jc {Γ} {A} {a} C {D} eD d) γₚ γ₁ γ₂ γ⊤ γᵣ γ⊥ γₙ =
    Jᴺ (R⊤.⟦ A ⟧Tᴿ (fst (fst γ⊤))) (Rr.⟦ A ⟧Tᴿ (fst (fst γᵣ))) (R⊥.⟦ A ⟧Tᴿ (fst (fst γ⊥)))
       (apn (NT A) (fst (fst γₚ)) (fst (fst γ₁)) (fst (fst γ₂)) (fst (fst γ⊤)) (fst (fst γᵣ)) (fst (fst γ⊥)) (fst (fst γₙ)))
       (NFl a (fst (fst γₚ)) (fst (fst γ₁)) (fst (fst γ₂)) (fst (fst γ⊤)) (fst (fst γᵣ)) (fst (fst γ⊥)) (fst (fst γₙ)))
       (λ z r → Ip.⟦ C ⟧T ((fst (fst γₚ) , z) , r)) (λ z r → I₁.⟦ C ⟧T ((fst (fst γ₁) , z) , r))
       (λ z r → I₂.⟦ C ⟧T ((fst (fst γ₂) , z) , r))
       (λ zₚ z₁ z⊤ qₚ q₁ q⊤ cₚ c₁ → R⊤.⟦ C ⟧Tᴿ {(fst (fst γₚ) , zₚ) , qₚ} {(fst (fst γ₁) , z₁) , q₁} ((fst (fst γ⊤) , z⊤) , q⊤) cₚ c₁)
       (λ z₁ z₂ zᵣ q₁ q₂ qᵣ c₁ c₂ → Rr.⟦ C ⟧Tᴿ {(fst (fst γ₁) , z₁) , q₁} {(fst (fst γ₂) , z₂) , q₂} ((fst (fst γᵣ) , zᵣ) , qᵣ) c₁ c₂)
       (λ zₚ z₂ z⊥ qₚ q₂ q⊥ cₚ c₂ → R⊥.⟦ C ⟧Tᴿ {(fst (fst γₚ) , zₚ) , qₚ} {(fst (fst γ₂) , z₂) , q₂} ((fst (fst γ⊥) , z⊥) , q⊥) cₚ c₂)
       (λ zₚ z₁ z₂ z⊤ zᵣ z⊥ zₙ qₚ q₁ q₂ q⊤ qᵣ q⊥ qₙ cₚ c₁ c₂ c⊤ cᵣ c⊥ →
          apn (NT C) ((fst (fst γₚ) , zₚ) , qₚ) ((fst (fst γ₁) , z₁) , q₁) ((fst (fst γ₂) , z₂) , q₂)
                     ((fst (fst γ⊤) , z⊤) , q⊤) ((fst (fst γᵣ) , zᵣ) , qᵣ) ((fst (fst γ⊥) , z⊥) , q⊥) ((fst (fst γₙ) , zₙ) , qₙ)
                     cₚ c₁ c₂ c⊤ cᵣ c⊥)
       -- the base case at C's own evidence at reflV a, written reduced,
       -- so that the call is on C (as Syntax.RelationalModel's Jc clause does)
       (coeᶠ (hapN {X⊤ = R⊤.⟦ Γ ⟧Cᴿ} {Xᵣ = Rr.⟦ Γ ⟧Cᴿ} {X⊥ = R⊥.⟦ Γ ⟧Cᴿ} {Xₙ = NC Γ}
                   {R⊤ = λ δₚ δ₁ δ⊤ → R⊤.⟦ D ⟧Tᴿ δ⊤} {Rᵣ = λ δ₁ δ₂ δᵣ → Rr.⟦ D ⟧Tᴿ δᵣ} {R⊥ = λ δₚ δ₂ δ⊥ → R⊥.⟦ D ⟧Tᴿ δ⊥}
                   {N = NT D}
                   {N' = exN {RA⊤ = λ δₚ δ₁ δ⊤ → R⊤.⟦ D ⟧Tᴿ δ⊤} {RAᵣ = λ δ₁ δ₂ δᵣ → Rr.⟦ D ⟧Tᴿ δᵣ}
                             {RA⊥ = λ δₚ δ₂ δ⊥ → R⊥.⟦ D ⟧Tᴿ δ⊥}
                             {RB⊤ = λ δₚ δ₁ δ⊤ → R⊤.⟦ C ⟧Tᴿ {(δₚ , Ip.⟦ a ⟧t δₚ) , refl} {(δ₁ , I₁.⟦ a ⟧t δ₁) , refl}
                                                            ((δ⊤ , R⊤.⟦ a ⟧tᴿ δ⊤) , refl)}
                             {RBᵣ = λ δ₁ δ₂ δᵣ → Rr.⟦ C ⟧Tᴿ {(δ₁ , I₁.⟦ a ⟧t δ₁) , refl} {(δ₂ , I₂.⟦ a ⟧t δ₂) , refl}
                                                            ((δᵣ , Rr.⟦ a ⟧tᴿ δᵣ) , refl)}
                             {RB⊥ = λ δₚ δ₂ δ⊥ → R⊥.⟦ C ⟧Tᴿ {(δₚ , Ip.⟦ a ⟧t δₚ) , refl} {(δ₂ , I₂.⟦ a ⟧t δ₂) , refl}
                                                            ((δ⊥ , R⊥.⟦ a ⟧tᴿ δ⊥) , refl)}
                             Ip.⟦ eD ⟧≈ I₁.⟦ eD ⟧≈ I₂.⟦ eD ⟧≈ R⊤.⟦ eD ⟧≈ᴿ Rr.⟦ eD ⟧≈ᴿ R⊥.⟦ eD ⟧≈ᴿ
                             (subN (NT C) (λ δ → (δ , Ip.⟦ a ⟧t δ) , refl) (λ δ → (δ , I₁.⟦ a ⟧t δ) , refl)
                                   (λ δ → (δ , I₂.⟦ a ⟧t δ) , refl)
                                   (λ δₚ δ₁ δ⊤ → (δ⊤ , R⊤.⟦ a ⟧tᴿ δ⊤) , refl) (λ δ₁ δ₂ δᵣ → (δᵣ , Rr.⟦ a ⟧tᴿ δᵣ) , refl)
                                   (λ δₚ δ₂ δ⊥ → (δ⊥ , R⊥.⟦ a ⟧tᴿ δ⊥) , refl)
                                   (λ δₚ δ₁ δ₂ δ⊤ δᵣ δ⊥ δₙ → (δₙ , NFl a δₚ δ₁ δ₂ δ⊤ δᵣ δ⊥ δₙ) , refl))}
                   (N≈ eD) (fst (fst γₚ)) (fst (fst γ₁)) (fst (fst γ₂)) (fst (fst γ⊤)) (fst (fst γᵣ)) (fst (fst γ⊥)) (fst (fst γₙ))
                   (Ip.⟦ d ⟧t (fst (fst γₚ))) (I₁.⟦ d ⟧t (fst (fst γ₁))) (I₂.⟦ d ⟧t (fst (fst γ₂)))
                   (R⊤.⟦ d ⟧tᴿ (fst (fst γ⊤))) (Rr.⟦ d ⟧tᴿ (fst (fst γᵣ))) (R⊥.⟦ d ⟧tᴿ (fst (fst γ⊥))))
             (NFl d (fst (fst γₚ)) (fst (fst γ₁)) (fst (fst γ₂)) (fst (fst γ⊤)) (fst (fst γᵣ)) (fst (fst γ⊥)) (fst (fst γₙ))))
       (snd (fst γₙ)) (snd γₚ) (snd γ₁) (snd γ₂) (snd γ⊤) (snd γᵣ) (snd γ⊥) (snd γₙ)
  NFl (coe {Γ} {A} e t) γₚ γ₁ γ₂ γ⊤ γᵣ γ⊥ γₙ =
    coeᶠ (hapN {X⊤ = R⊤.⟦ Γ ⟧Cᴿ} {Xᵣ = Rr.⟦ Γ ⟧Cᴿ} {X⊥ = R⊥.⟦ Γ ⟧Cᴿ} {Xₙ = NC Γ}
               {R⊤ = λ δₚ δ₁ δ⊤ → R⊤.⟦ A ⟧Tᴿ δ⊤} {Rᵣ = λ δ₁ δ₂ δᵣ → Rr.⟦ A ⟧Tᴿ δᵣ} {R⊥ = λ δₚ δ₂ δ⊥ → R⊥.⟦ A ⟧Tᴿ δ⊥}
               (N≈ e) γₚ γ₁ γ₂ γ⊤ γᵣ γ⊥ γₙ (Ip.⟦ t ⟧t γₚ) (I₁.⟦ t ⟧t γ₁) (I₂.⟦ t ⟧t γ₂)
               (R⊤.⟦ t ⟧tᴿ γ⊤) (Rr.⟦ t ⟧tᴿ γᵣ) (R⊥.⟦ t ⟧tᴿ γ⊥))
         (NFl t γₚ γ₁ γ₂ γ⊤ γᵣ γ⊥ γₙ)
  NFl (_·_ {a = a} {b} {c} s t) γₚ γ₁ γ₂ γ⊤ γᵣ γ⊥ γₙ =
    compN {pa⊤ = R⊤.⟦ a ⟧oᴿ γ⊤} {paᵣ = Rr.⟦ a ⟧oᴿ γᵣ} {pa⊥ = R⊥.⟦ a ⟧oᴿ γ⊥}
          {pb⊤ = R⊤.⟦ b ⟧oᴿ γ⊤} {pbᵣ = Rr.⟦ b ⟧oᴿ γᵣ} {pb⊥ = R⊥.⟦ b ⟧oᴿ γ⊥}
          {pc⊤ = R⊤.⟦ c ⟧oᴿ γ⊤} {pcᵣ = Rr.⟦ c ⟧oᴿ γᵣ} {pc⊥ = R⊥.⟦ c ⟧oᴿ γ⊥}
          (NO a γₚ γ₁ γ₂ γ⊤ γᵣ γ⊥ γₙ) (NO b γₚ γ₁ γ₂ γ⊤ γᵣ γ⊥ γₙ) (NO c γₚ γ₁ γ₂ γ⊤ γᵣ γ⊥ γₙ)
          {s⊤ = R⊤.⟦ s ⟧tᴿ γ⊤} {sᵣ = Rr.⟦ s ⟧tᴿ γᵣ} {s⊥ = R⊥.⟦ s ⟧tᴿ γ⊥}
          {t⊤ = R⊤.⟦ t ⟧tᴿ γ⊤} {tᵣ = Rr.⟦ t ⟧tᴿ γᵣ} {t⊥ = R⊥.⟦ t ⟧tᴿ γ⊥}
          (NFl s γₚ γ₁ γ₂ γ⊤ γᵣ γ⊥ γₙ) (NFl t γₚ γ₁ γ₂ γ⊤ γᵣ γ⊥ γₙ)

  oLN x id                  = reflᶠ
  oLN x (_∘_ {Δ = Δ} {Θ} σ τ) =
    oTrN {Y⊤ = R⊤.⟦ Θ ⟧Cᴿ} {Yᵣ = Rr.⟦ Θ ⟧Cᴿ} {Y⊥ = R⊥.⟦ Θ ⟧Cᴿ} {X⊤ = R⊤.⟦ Δ ⟧Cᴿ} {Xᵣ = Rr.⟦ Δ ⟧Cᴿ} {X⊥ = R⊥.⟦ Δ ⟧Cᴿ}
         {Yₙ = NC Θ} {Xₙ = NC Δ}
         Ip.⟦ τ ⟧S I₁.⟦ τ ⟧S I₂.⟦ τ ⟧S (λ δₚ δ₁ δ⊤ → R⊤.⟦ τ ⟧Sᴿ δ⊤) (λ δ₁ δ₂ δᵣ → Rr.⟦ τ ⟧Sᴿ δᵣ) (λ δₚ δ₂ δ⊥ → R⊥.⟦ τ ⟧Sᴿ δ⊥)
         (NS τ) (Ip.oL x σ) (I₁.oL x σ) (I₂.oL x σ) (Ip.oL (x [ σ ]o) τ) (I₁.oL (x [ σ ]o) τ) (I₂.oL (x [ σ ]o) τ)
         (R⊤.oLᴿ x σ) (Rr.oLᴿ x σ) (R⊥.oLᴿ x σ) (R⊤.oLᴿ (x [ σ ]o) τ) (Rr.oLᴿ (x [ σ ]o) τ) (R⊥.oLᴿ (x [ σ ]o) τ)
         (oLN x σ) (oLN (x [ σ ]o) τ)
  oLN x wk                  = reflᶠ
  oLN x wko                 = reflᶠ
  oLN (os x) (σ , t)        = oLN x σ
  oLN oz (σ ,o a)           = reflᶠ
  oLN (oso x) (σ ,o a)      = oLN x σ
  oLN (os x) (_↑ {Δ = Δ} {A = A} σ) =
    oApN {Y⊤ = R⊤.⟦ Δ ▷ A [ σ ]T ⟧Cᴿ} {Yᵣ = Rr.⟦ Δ ▷ A [ σ ]T ⟧Cᴿ} {Y⊥ = R⊥.⟦ Δ ▷ A [ σ ]T ⟧Cᴿ}
         {X⊤ = R⊤.⟦ Δ ⟧Cᴿ} {Xᵣ = Rr.⟦ Δ ⟧Cᴿ} {X⊥ = R⊥.⟦ Δ ⟧Cᴿ} {Yₙ = NC (Δ ▷ A [ σ ]T)} {Xₙ = NC Δ}
         fst fst fst (λ _ _ y → fst y) (λ _ _ y → fst y) (λ _ _ y → fst y) (λ _ _ _ _ _ _ yₙ → fst yₙ)
         (Ip.oL x σ) (I₁.oL x σ) (I₂.oL x σ) (R⊤.oLᴿ x σ) (Rr.oLᴿ x σ) (R⊥.oLᴿ x σ) (oLN x σ)
  oLN oz (σ ↑o)             = reflᶠ
  oLN (oso x) (_↑o {Δ = Δ} σ) =
    oApN {Y⊤ = R⊤.⟦ Δ ▷o ⟧Cᴿ} {Yᵣ = Rr.⟦ Δ ▷o ⟧Cᴿ} {Y⊥ = R⊥.⟦ Δ ▷o ⟧Cᴿ}
         {X⊤ = R⊤.⟦ Δ ⟧Cᴿ} {Xᵣ = Rr.⟦ Δ ⟧Cᴿ} {X⊥ = R⊥.⟦ Δ ⟧Cᴿ} {Yₙ = NC (Δ ▷o)} {Xₙ = NC Δ}
         fst fst fst (λ _ _ y → fst y) (λ _ _ y → fst y) (λ _ _ y → fst y) (λ _ _ _ _ _ _ yₙ → fst yₙ)
         (Ip.oL x σ) (I₁.oL x σ) (I₂.oL x σ) (R⊤.oLᴿ x σ) (Rr.oLᴿ x σ) (R⊥.oLᴿ x σ) (oLN x σ)
  oLN (os (os x)) (reflV a) = reflᶠ

  N≈ refl≈                       = reflᶠ
  N≈ (sym≈ {Γ} {A} {B} e)        =
    symN {X⊤ = R⊤.⟦ Γ ⟧Cᴿ} {Xᵣ = Rr.⟦ Γ ⟧Cᴿ} {X⊥ = R⊥.⟦ Γ ⟧Cᴿ} {Xₙ = NC Γ}
         {RA⊤ = λ γₚ γ₁ γ⊤ → R⊤.⟦ A ⟧Tᴿ γ⊤} {RAᵣ = λ γ₁ γ₂ γᵣ → Rr.⟦ A ⟧Tᴿ γᵣ} {RA⊥ = λ γₚ γ₂ γ⊥ → R⊥.⟦ A ⟧Tᴿ γ⊥}
         {RB⊤ = λ γₚ γ₁ γ⊤ → R⊤.⟦ B ⟧Tᴿ γ⊤} {RBᵣ = λ γ₁ γ₂ γᵣ → Rr.⟦ B ⟧Tᴿ γᵣ} {RB⊥ = λ γₚ γ₂ γ⊥ → R⊥.⟦ B ⟧Tᴿ γ⊥}
         Ip.⟦ e ⟧≈ I₁.⟦ e ⟧≈ I₂.⟦ e ⟧≈ R⊤.⟦ e ⟧≈ᴿ Rr.⟦ e ⟧≈ᴿ R⊥.⟦ e ⟧≈ᴿ {NA = NT A} {NB = NT B} (N≈ e)
  N≈ ([]≈ {Γ} {Δ} {A} {B} {σ} e) =
    subNE {Y⊤ = R⊤.⟦ Δ ⟧Cᴿ} {Yᵣ = Rr.⟦ Δ ⟧Cᴿ} {Y⊥ = R⊥.⟦ Δ ⟧Cᴿ} {X⊤ = R⊤.⟦ Γ ⟧Cᴿ} {Xᵣ = Rr.⟦ Γ ⟧Cᴿ} {X⊥ = R⊥.⟦ Γ ⟧Cᴿ}
          {Yₙ = NC Δ} {Xₙ = NC Γ}
          Ip.⟦ σ ⟧S I₁.⟦ σ ⟧S I₂.⟦ σ ⟧S (λ δₚ δ₁ δ⊤ → R⊤.⟦ σ ⟧Sᴿ δ⊤) (λ δ₁ δ₂ δᵣ → Rr.⟦ σ ⟧Sᴿ δᵣ) (λ δₚ δ₂ δ⊥ → R⊥.⟦ σ ⟧Sᴿ δ⊥)
          (NS σ)
          {RA⊤ = λ γₚ γ₁ γ⊤ → R⊤.⟦ A ⟧Tᴿ γ⊤} {RAᵣ = λ γ₁ γ₂ γᵣ → Rr.⟦ A ⟧Tᴿ γᵣ} {RA⊥ = λ γₚ γ₂ γ⊥ → R⊥.⟦ A ⟧Tᴿ γ⊥}
          {RB⊤ = λ γₚ γ₁ γ⊤ → R⊤.⟦ B ⟧Tᴿ γ⊤} {RBᵣ = λ γ₁ γ₂ γᵣ → Rr.⟦ B ⟧Tᴿ γᵣ} {RB⊥ = λ γₚ γ₂ γ⊥ → R⊥.⟦ B ⟧Tᴿ γ⊥}
          Ip.⟦ e ⟧≈ I₁.⟦ e ⟧≈ I₂.⟦ e ⟧≈ R⊤.⟦ e ⟧≈ᴿ Rr.⟦ e ⟧≈ᴿ R⊥.⟦ e ⟧≈ᴿ {NA = NT A} {NB = NT B} (N≈ e)
  N≈ [id]                        = reflᶠ
  N≈ [∘]                         = reflᶠ
  N≈ (hom[] {Γ} {Δ} {a} {b} {σ}) =
    hsN {X⊤ = R⊤.⟦ Δ ⟧Cᴿ} {Xᵣ = Rr.⟦ Δ ⟧Cᴿ} {X⊥ = R⊥.⟦ Δ ⟧Cᴿ} {Xₙ = NC Δ}
        (Ip.oL a σ) (I₁.oL a σ) (I₂.oL a σ) (Ip.oL b σ) (I₁.oL b σ) (I₂.oL b σ)
        (R⊤.oLᴿ a σ) (Rr.oLᴿ a σ) (R⊥.oLᴿ a σ) (R⊤.oLᴿ b σ) (Rr.oLᴿ b σ) (R⊥.oLᴿ b σ)
        (oLN a σ) (oLN b σ)
        (Ip.⟦ hom[] {a = a} {b} {σ} ⟧≈) (I₁.⟦ hom[] {a = a} {b} {σ} ⟧≈) (I₂.⟦ hom[] {a = a} {b} {σ} ⟧≈)
        (R⊤.⟦ hom[] {a = a} {b} {σ} ⟧≈ᴿ) (Rr.⟦ hom[] {a = a} {b} {σ} ⟧≈ᴿ) (R⊥.⟦ hom[] {a = a} {b} {σ} ⟧≈ᴿ)
  N≈ Id[]                        = reflᶠ
  N≈ IdV[]                       = reflᶠ
  N≈ Π[]                         = reflᶠ
  N≈ Πo[]                        = reflᶠ
  N≈ IdV↑                        = reflᶠ
  N≈ (ΠC {Γ} {A} {A'} {B} {B'} d e) =
    ΠCN {X⊤ = R⊤.⟦ Γ ⟧Cᴿ} {Xᵣ = Rr.⟦ Γ ⟧Cᴿ} {X⊥ = R⊥.⟦ Γ ⟧Cᴿ} {Xₙ = NC Γ}
        {RA⊤ = λ γₚ γ₁ γ⊤ → R⊤.⟦ A ⟧Tᴿ γ⊤} {RAᵣ = λ γ₁ γ₂ γᵣ → Rr.⟦ A ⟧Tᴿ γᵣ} {RA⊥ = λ γₚ γ₂ γ⊥ → R⊥.⟦ A ⟧Tᴿ γ⊥}
        {RA⊤' = λ γₚ γ₁ γ⊤ → R⊤.⟦ A' ⟧Tᴿ γ⊤} {RAᵣ' = λ γ₁ γ₂ γᵣ → Rr.⟦ A' ⟧Tᴿ γᵣ} {RA⊥' = λ γₚ γ₂ γ⊥ → R⊥.⟦ A' ⟧Tᴿ γ⊥}
        Ip.⟦ d ⟧≈ I₁.⟦ d ⟧≈ I₂.⟦ d ⟧≈ R⊤.⟦ d ⟧≈ᴿ Rr.⟦ d ⟧≈ᴿ R⊥.⟦ d ⟧≈ᴿ {NA = NT A} {NA' = NT A'} (N≈ d)
        (subR Ip.⟦ wk {A = A} ⟧S I₁.⟦ wk {A = A} ⟧S (λ δ₁ δ₂ δᵣ → R⊤.⟦ wk {A = A} ⟧Sᴿ δᵣ) Ip.⟦ d ⟧≈ I₁.⟦ d ⟧≈
              {RA = λ γ₁ γ₂ γᵣ → R⊤.⟦ A ⟧Tᴿ γᵣ} {RB = λ γ₁ γ₂ γᵣ → R⊤.⟦ A' ⟧Tᴿ γᵣ} R⊤.⟦ d ⟧≈ᴿ)
        (subR I₁.⟦ wk {A = A} ⟧S I₂.⟦ wk {A = A} ⟧S (λ δ₁ δ₂ δᵣ → Rr.⟦ wk {A = A} ⟧Sᴿ δᵣ) I₁.⟦ d ⟧≈ I₂.⟦ d ⟧≈
              {RA = λ γ₁ γ₂ γᵣ → Rr.⟦ A ⟧Tᴿ γᵣ} {RB = λ γ₁ γ₂ γᵣ → Rr.⟦ A' ⟧Tᴿ γᵣ} Rr.⟦ d ⟧≈ᴿ)
        (subR Ip.⟦ wk {A = A} ⟧S I₂.⟦ wk {A = A} ⟧S (λ δ₁ δ₂ δᵣ → R⊥.⟦ wk {A = A} ⟧Sᴿ δᵣ) Ip.⟦ d ⟧≈ I₂.⟦ d ⟧≈
              {RA = λ γ₁ γ₂ γᵣ → R⊥.⟦ A ⟧Tᴿ γᵣ} {RB = λ γ₁ γ₂ γᵣ → R⊥.⟦ A' ⟧Tᴿ γᵣ} R⊥.⟦ d ⟧≈ᴿ)
        (subNE {Y⊤ = R⊤.⟦ Γ ▷ A ⟧Cᴿ} {Yᵣ = Rr.⟦ Γ ▷ A ⟧Cᴿ} {Y⊥ = R⊥.⟦ Γ ▷ A ⟧Cᴿ}
               {X⊤ = R⊤.⟦ Γ ⟧Cᴿ} {Xᵣ = Rr.⟦ Γ ⟧Cᴿ} {X⊥ = R⊥.⟦ Γ ⟧Cᴿ} {Yₙ = NC (Γ ▷ A)} {Xₙ = NC Γ}
               Ip.⟦ wk {A = A} ⟧S I₁.⟦ wk {A = A} ⟧S I₂.⟦ wk {A = A} ⟧S
               (λ δₚ δ₁ δ⊤ → R⊤.⟦ wk {A = A} ⟧Sᴿ δ⊤) (λ δ₁ δ₂ δᵣ → Rr.⟦ wk {A = A} ⟧Sᴿ δᵣ) (λ δₚ δ₂ δ⊥ → R⊥.⟦ wk {A = A} ⟧Sᴿ δ⊥)
               (NS (wk {A = A}))
               {RA⊤ = λ γₚ γ₁ γ⊤ → R⊤.⟦ A ⟧Tᴿ γ⊤} {RAᵣ = λ γ₁ γ₂ γᵣ → Rr.⟦ A ⟧Tᴿ γᵣ} {RA⊥ = λ γₚ γ₂ γ⊥ → R⊥.⟦ A ⟧Tᴿ γ⊥}
               {RB⊤ = λ γₚ γ₁ γ⊤ → R⊤.⟦ A' ⟧Tᴿ γ⊤} {RBᵣ = λ γ₁ γ₂ γᵣ → Rr.⟦ A' ⟧Tᴿ γᵣ} {RB⊥ = λ γₚ γ₂ γ⊥ → R⊥.⟦ A' ⟧Tᴿ γ⊥}
               Ip.⟦ d ⟧≈ I₁.⟦ d ⟧≈ I₂.⟦ d ⟧≈ R⊤.⟦ d ⟧≈ᴿ Rr.⟦ d ⟧≈ᴿ R⊥.⟦ d ⟧≈ᴿ {NA = NT A} {NB = NT A'} (N≈ d))
        Ip.⟦ e ⟧≈ I₁.⟦ e ⟧≈ I₂.⟦ e ⟧≈
        {RB⊤ = λ xa₁ xa₂ xaᵣ → R⊤.⟦ B ⟧Tᴿ xaᵣ} {RBᵣ = λ xa₁ xa₂ xaᵣ → Rr.⟦ B ⟧Tᴿ xaᵣ} {RB⊥ = λ xa₁ xa₂ xaᵣ → R⊥.⟦ B ⟧Tᴿ xaᵣ}
        {RB⊤' = λ xa₁ xa₂ xaᵣ → R⊤.⟦ B' ⟧Tᴿ xaᵣ} {RBᵣ' = λ xa₁ xa₂ xaᵣ → Rr.⟦ B' ⟧Tᴿ xaᵣ} {RB⊥' = λ xa₁ xa₂ xaᵣ → R⊥.⟦ B' ⟧Tᴿ xaᵣ}
        R⊤.⟦ e ⟧≈ᴿ Rr.⟦ e ⟧≈ᴿ R⊥.⟦ e ⟧≈ᴿ {NB = NT B} {NB' = NT B'} (N≈ e)
        Ip.⟦ ΠC d e ⟧≈ I₁.⟦ ΠC d e ⟧≈ I₂.⟦ ΠC d e ⟧≈ R⊤.⟦ ΠC d e ⟧≈ᴿ Rr.⟦ ΠC d e ⟧≈ᴿ R⊥.⟦ ΠC d e ⟧≈ᴿ
  N≈ (tr≈ {Γ} {A} {B} {C} e e')  =
    trN {Xₙ = NC Γ} {RA⊤ = λ γₚ γ₁ γ⊤ → R⊤.⟦ A ⟧Tᴿ γ⊤} {RAᵣ = λ γ₁ γ₂ γᵣ → Rr.⟦ A ⟧Tᴿ γᵣ} {RA⊥ = λ γₚ γ₂ γ⊥ → R⊥.⟦ A ⟧Tᴿ γ⊥} {RB⊤ = λ γₚ γ₁ γ⊤ → R⊤.⟦ B ⟧Tᴿ γ⊤} {RBᵣ = λ γ₁ γ₂ γᵣ → Rr.⟦ B ⟧Tᴿ γᵣ} {RB⊥ = λ γₚ γ₂ γ⊥ → R⊥.⟦ B ⟧Tᴿ γ⊥} {RC⊤ = λ γₚ γ₁ γ⊤ → R⊤.⟦ C ⟧Tᴿ γ⊤} {RCᵣ = λ γ₁ γ₂ γᵣ → Rr.⟦ C ⟧Tᴿ γᵣ} {RC⊥ = λ γₚ γ₂ γ⊥ → R⊥.⟦ C ⟧Tᴿ γ⊥}
        Ip.⟦ e ⟧≈ I₁.⟦ e ⟧≈ I₂.⟦ e ⟧≈ R⊤.⟦ e ⟧≈ᴿ Rr.⟦ e ⟧≈ᴿ R⊥.⟦ e ⟧≈ᴿ Ip.⟦ e' ⟧≈ I₁.⟦ e' ⟧≈ I₂.⟦ e' ⟧≈ R⊤.⟦ e' ⟧≈ᴿ Rr.⟦ e' ⟧≈ᴿ R⊥.⟦ e' ⟧≈ᴿ {NA = NT A} {NB = NT B} {NC = NT C} (N≈ e) (N≈ e')
  N≈ ([≈s] {Γ} {Δ} {A} e)        =
    sN {Y⊤ = R⊤.⟦ Δ ⟧Cᴿ} {Yᵣ = Rr.⟦ Δ ⟧Cᴿ} {Y⊥ = R⊥.⟦ Δ ⟧Cᴿ} {X⊤ = R⊤.⟦ Γ ⟧Cᴿ} {Xᵣ = Rr.⟦ Γ ⟧Cᴿ} {X⊥ = R⊥.⟦ Γ ⟧Cᴿ} {Yₙ = NC Δ} {Xₙ = NC Γ} Ip.⟦ A ⟧T I₁.⟦ A ⟧T I₂.⟦ A ⟧T (λ γₚ γ₁ γ⊤ → R⊤.⟦ A ⟧Tᴿ γ⊤) (λ γ₁ γ₂ γᵣ → Rr.⟦ A ⟧Tᴿ γᵣ) (λ γₚ γ₂ γ⊥ → R⊥.⟦ A ⟧Tᴿ γ⊥) (NT A) Ip.⟦ e ⟧≈s I₁.⟦ e ⟧≈s I₂.⟦ e ⟧≈s R⊤.⟦ e ⟧≈sᴿ Rr.⟦ e ⟧≈sᴿ R⊥.⟦ e ⟧≈sᴿ (N≈s e)
  N≈ (IdC {Γ} {A} {B} e es et)   =
    lazyᶠ (IdCN {Xₙ = NC Γ} {RA⊤ = λ γₚ γ₁ γ⊤ → R⊤.⟦ A ⟧Tᴿ γ⊤} {RAᵣ = λ γ₁ γ₂ γᵣ → Rr.⟦ A ⟧Tᴿ γᵣ} {RA⊥ = λ γₚ γ₂ γ⊥ → R⊥.⟦ A ⟧Tᴿ γ⊥} {RB⊤ = λ γₚ γ₁ γ⊤ → R⊤.⟦ B ⟧Tᴿ γ⊤} {RBᵣ = λ γ₁ γ₂ γᵣ → Rr.⟦ B ⟧Tᴿ γᵣ} {RB⊥ = λ γₚ γ₂ γ⊥ → R⊥.⟦ B ⟧Tᴿ γ⊥} Ip.⟦ e ⟧≈ I₁.⟦ e ⟧≈ I₂.⟦ e ⟧≈ R⊤.⟦ e ⟧≈ᴿ Rr.⟦ e ⟧≈ᴿ R⊥.⟦ e ⟧≈ᴿ {NA = NT A} {NB = NT B} (N≈ e)
                Ip.⟦ es ⟧≈t I₁.⟦ es ⟧≈t I₂.⟦ es ⟧≈t R⊤.⟦ es ⟧≈tᴿ Rr.⟦ es ⟧≈tᴿ R⊥.⟦ es ⟧≈tᴿ (N≈t es) Ip.⟦ et ⟧≈t I₁.⟦ et ⟧≈t I₂.⟦ et ⟧≈t R⊤.⟦ et ⟧≈tᴿ Rr.⟦ et ⟧≈tᴿ R⊥.⟦ et ⟧≈tᴿ (N≈t et)
                Ip.⟦ IdC e es et ⟧≈ I₁.⟦ IdC e es et ⟧≈ I₂.⟦ IdC e es et ⟧≈ R⊤.⟦ IdC e es et ⟧≈ᴿ Rr.⟦ IdC e es et ⟧≈ᴿ R⊥.⟦ IdC e es et ⟧≈ᴿ)
  N≈ (ΠoC {Γ} {B} {B'} e)        =
    ΠoCN {Xₙ = NC Γ} Ip.⟦ e ⟧≈ I₁.⟦ e ⟧≈ I₂.⟦ e ⟧≈ {RB⊤ = λ xa₁ xa₂ xaᵣ → R⊤.⟦ B ⟧Tᴿ xaᵣ} {RBᵣ = λ xa₁ xa₂ xaᵣ → Rr.⟦ B ⟧Tᴿ xaᵣ} {RB⊥ = λ xa₁ xa₂ xaᵣ → R⊥.⟦ B ⟧Tᴿ xaᵣ} {RB⊤' = λ xa₁ xa₂ xaᵣ → R⊤.⟦ B' ⟧Tᴿ xaᵣ} {RBᵣ' = λ xa₁ xa₂ xaᵣ → Rr.⟦ B' ⟧Tᴿ xaᵣ} {RB⊥' = λ xa₁ xa₂ xaᵣ → R⊥.⟦ B' ⟧Tᴿ xaᵣ} R⊤.⟦ e ⟧≈ᴿ Rr.⟦ e ⟧≈ᴿ R⊥.⟦ e ⟧≈ᴿ {NB = NT B} {NB' = NT B'} (N≈ e)
  N≈s refl≈s                     = reflᶠ
  N≈s (sym≈s {Δ} {Γ} e)          =
    symSN {X⊤ = R⊤.⟦ Δ ⟧Cᴿ} {Xᵣ = Rr.⟦ Δ ⟧Cᴿ} {X⊥ = R⊥.⟦ Δ ⟧Cᴿ} {Y⊤ = R⊤.⟦ Γ ⟧Cᴿ} {Yᵣ = Rr.⟦ Γ ⟧Cᴿ} {Y⊥ = R⊥.⟦ Γ ⟧Cᴿ} {Xₙ = NC Δ} {Yₙ = NC Γ} Ip.⟦ e ⟧≈s I₁.⟦ e ⟧≈s I₂.⟦ e ⟧≈s R⊤.⟦ e ⟧≈sᴿ Rr.⟦ e ⟧≈sᴿ R⊥.⟦ e ⟧≈sᴿ (N≈s e)
  N≈s (tr≈s {Δ} {Γ} e e')        =
    trSN {X⊤ = R⊤.⟦ Δ ⟧Cᴿ} {Xᵣ = Rr.⟦ Δ ⟧Cᴿ} {X⊥ = R⊥.⟦ Δ ⟧Cᴿ} {Y⊤ = R⊤.⟦ Γ ⟧Cᴿ} {Yᵣ = Rr.⟦ Γ ⟧Cᴿ} {Y⊥ = R⊥.⟦ Γ ⟧Cᴿ} {Xₙ = NC Δ} {Yₙ = NC Γ} Ip.⟦ e ⟧≈s I₁.⟦ e ⟧≈s I₂.⟦ e ⟧≈s Ip.⟦ e' ⟧≈s I₁.⟦ e' ⟧≈s I₂.⟦ e' ⟧≈s
         R⊤.⟦ e ⟧≈sᴿ Rr.⟦ e ⟧≈sᴿ R⊥.⟦ e ⟧≈sᴿ R⊤.⟦ e' ⟧≈sᴿ Rr.⟦ e' ⟧≈sᴿ R⊥.⟦ e' ⟧≈sᴿ (N≈s e) (N≈s e')
  N≈s (∘C {Γ} {Δ} {Θ} e e')      =
    ∘CN {X⊤ = R⊤.⟦ Θ ⟧Cᴿ} {Xᵣ = Rr.⟦ Θ ⟧Cᴿ} {X⊥ = R⊥.⟦ Θ ⟧Cᴿ} {Y⊤ = R⊤.⟦ Δ ⟧Cᴿ} {Yᵣ = Rr.⟦ Δ ⟧Cᴿ} {Y⊥ = R⊥.⟦ Δ ⟧Cᴿ} {Z⊤ = R⊤.⟦ Γ ⟧Cᴿ} {Zᵣ = Rr.⟦ Γ ⟧Cᴿ} {Z⊥ = R⊥.⟦ Γ ⟧Cᴿ} {Xₙ = NC Θ} {Yₙ = NC Δ} {Zₙ = NC Γ}
        Ip.⟦ e ⟧≈s I₁.⟦ e ⟧≈s I₂.⟦ e ⟧≈s R⊤.⟦ e ⟧≈sᴿ Rr.⟦ e ⟧≈sᴿ R⊥.⟦ e ⟧≈sᴿ (N≈s e) Ip.⟦ e' ⟧≈s I₁.⟦ e' ⟧≈s I₂.⟦ e' ⟧≈s R⊤.⟦ e' ⟧≈sᴿ Rr.⟦ e' ⟧≈sᴿ R⊥.⟦ e' ⟧≈sᴿ (N≈s e')
        Ip.⟦ ∘C e e' ⟧≈s I₁.⟦ ∘C e e' ⟧≈s I₂.⟦ ∘C e e' ⟧≈s R⊤.⟦ ∘C e e' ⟧≈sᴿ Rr.⟦ ∘C e e' ⟧≈sᴿ R⊥.⟦ ∘C e e' ⟧≈sᴿ
  N≈s id∘                        = reflᶠ
  N≈s ∘id                        = reflᶠ
  N≈s ∘∘                         = reflᶠ
  N≈s wk∘,                       = reflᶠ
  N≈s wko∘,o                     = reflᶠ
  N≈s ,∘                         = reflᶠ
  N≈s (,o∘ {Γ} {Δ} {Θ} {σ = σ} {a} {τ}) =
    ,o∘N {X⊤ = R⊤.⟦ Θ ⟧Cᴿ} {Xᵣ = Rr.⟦ Θ ⟧Cᴿ} {X⊥ = R⊥.⟦ Θ ⟧Cᴿ} {Y⊤ = R⊤.⟦ Γ ⟧Cᴿ} {Yᵣ = Rr.⟦ Γ ⟧Cᴿ} {Y⊥ = R⊥.⟦ Γ ⟧Cᴿ} {Xₙ = NC Θ} {Yₙ = NC Γ}
         (λ γ → Ip.⟦ σ ⟧S (Ip.⟦ τ ⟧S γ)) (λ γ → I₁.⟦ σ ⟧S (I₁.⟦ τ ⟧S γ)) (λ γ → I₂.⟦ σ ⟧S (I₂.⟦ τ ⟧S γ))
         (λ θₚ θ₁ θ⊤ → R⊤.⟦ σ ⟧Sᴿ (R⊤.⟦ τ ⟧Sᴿ θ⊤)) (λ θ₁ θ₂ θᵣ → Rr.⟦ σ ⟧Sᴿ (Rr.⟦ τ ⟧Sᴿ θᵣ)) (λ θₚ θ₂ θ⊥ → R⊥.⟦ σ ⟧Sᴿ (R⊥.⟦ τ ⟧Sᴿ θ⊥))
         (λ θₚ θ₁ θ₂ θ⊤ θᵣ θ⊥ θₙ → NS σ (Ip.⟦ τ ⟧S θₚ) (I₁.⟦ τ ⟧S θ₁) (I₂.⟦ τ ⟧S θ₂) (R⊤.⟦ τ ⟧Sᴿ θ⊤) (Rr.⟦ τ ⟧Sᴿ θᵣ) (R⊥.⟦ τ ⟧Sᴿ θ⊥)
                                       (NS τ θₚ θ₁ θ₂ θ⊤ θᵣ θ⊥ θₙ))
         (Ip.oL a τ) (I₁.oL a τ) (I₂.oL a τ) (R⊤.oLᴿ a τ) (Rr.oLᴿ a τ) (R⊥.oLᴿ a τ) (oLN a τ) R⊤.⟦ ,o∘ {σ = σ} {a} {τ} ⟧≈sᴿ Rr.⟦ ,o∘ {σ = σ} {a} {τ} ⟧≈sᴿ R⊥.⟦ ,o∘ {σ = σ} {a} {τ} ⟧≈sᴿ
  N≈s η                          = reflᶠ
  N≈s ηo                         = reflᶠ
  N≈s εη                         = reflᶠ
  N≈s (,C {Γ} {Δ} {A = A} e et)  =
    lazyᶠ (,CN {X⊤ = R⊤.⟦ Δ ⟧Cᴿ} {Xᵣ = Rr.⟦ Δ ⟧Cᴿ} {X⊥ = R⊥.⟦ Δ ⟧Cᴿ} {Y⊤ = R⊤.⟦ Γ ⟧Cᴿ} {Yᵣ = Rr.⟦ Γ ⟧Cᴿ} {Y⊥ = R⊥.⟦ Γ ⟧Cᴿ} {Xₙ = NC Δ} {Yₙ = NC Γ} Ip.⟦ A ⟧T I₁.⟦ A ⟧T I₂.⟦ A ⟧T (λ γₚ γ₁ γ⊤ → R⊤.⟦ A ⟧Tᴿ γ⊤) (λ γ₁ γ₂ γᵣ → Rr.⟦ A ⟧Tᴿ γᵣ) (λ γₚ γ₂ γ⊥ → R⊥.⟦ A ⟧Tᴿ γ⊥) (NT A)
               Ip.⟦ e ⟧≈s I₁.⟦ e ⟧≈s I₂.⟦ e ⟧≈s R⊤.⟦ e ⟧≈sᴿ Rr.⟦ e ⟧≈sᴿ R⊥.⟦ e ⟧≈sᴿ (N≈s e) Ip.⟦ et ⟧≈t I₁.⟦ et ⟧≈t I₂.⟦ et ⟧≈t R⊤.⟦ et ⟧≈tᴿ Rr.⟦ et ⟧≈tᴿ R⊥.⟦ et ⟧≈tᴿ (N≈t et)
               Ip.⟦ ,C {A = A} e et ⟧≈s I₁.⟦ ,C {A = A} e et ⟧≈s I₂.⟦ ,C {A = A} e et ⟧≈s R⊤.⟦ ,C {A = A} e et ⟧≈sᴿ Rr.⟦ ,C {A = A} e et ⟧≈sᴿ R⊥.⟦ ,C {A = A} e et ⟧≈sᴿ)
  N≈s (,oC {Γ} {Δ} {a = a} e)    =
    ,oCN {X⊤ = R⊤.⟦ Δ ⟧Cᴿ} {Xᵣ = Rr.⟦ Δ ⟧Cᴿ} {X⊥ = R⊥.⟦ Δ ⟧Cᴿ} {Y⊤ = R⊤.⟦ Γ ⟧Cᴿ} {Yᵣ = Rr.⟦ Γ ⟧Cᴿ} {Y⊥ = R⊥.⟦ Γ ⟧Cᴿ} {Xₙ = NC Δ} {Yₙ = NC Γ} Ip.⟦ e ⟧≈s I₁.⟦ e ⟧≈s I₂.⟦ e ⟧≈s R⊤.⟦ e ⟧≈sᴿ Rr.⟦ e ⟧≈sᴿ R⊥.⟦ e ⟧≈sᴿ (N≈s e)
         (λ δₚ δ₁ δ⊤ → R⊤.⟦ a ⟧oᴿ δ⊤) (λ δ₁ δ₂ δᵣ → Rr.⟦ a ⟧oᴿ δᵣ) (λ δₚ δ₂ δ⊥ → R⊥.⟦ a ⟧oᴿ δ⊥) (NO a)
         R⊤.⟦ ,oC {a = a} e ⟧≈sᴿ Rr.⟦ ,oC {a = a} e ⟧≈sᴿ R⊥.⟦ ,oC {a = a} e ⟧≈sᴿ
  N≈s ↑-def                      = reflᶠ
  N≈s ↑o-def                     = reflᶠ
  N≈s (reflV≈ {Γ} {A} {a} E)     =
    reflVN {Xₙ = NC Γ} {NA = NT A} Ip.⟦ a ⟧t I₁.⟦ a ⟧t I₂.⟦ a ⟧t (λ γₚ γ₁ γ⊤ → R⊤.⟦ a ⟧tᴿ γ⊤) (λ γ₁ γ₂ γᵣ → Rr.⟦ a ⟧tᴿ γᵣ) (λ γₚ γ₂ γ⊥ → R⊥.⟦ a ⟧tᴿ γ⊥) (NFl a) Ip.⟦ E ⟧≈ I₁.⟦ E ⟧≈ I₂.⟦ E ⟧≈ R⊤.⟦ E ⟧≈ᴿ Rr.⟦ E ⟧≈ᴿ R⊥.⟦ E ⟧≈ᴿ (N≈ E)
           Ip.⟦ reflV≈ {a = a} E ⟧≈s I₁.⟦ reflV≈ {a = a} E ⟧≈s I₂.⟦ reflV≈ {a = a} E ⟧≈s R⊤.⟦ reflV≈ {a = a} E ⟧≈sᴿ Rr.⟦ reflV≈ {a = a} E ⟧≈sᴿ R⊥.⟦ reflV≈ {a = a} E ⟧≈sᴿ
  N≈t refl≈t                     = reflᶠ
  N≈t (sym≈t {Γ} {A} e)          = symTN {Xₙ = NC Γ} {N = NT A} Ip.⟦ e ⟧≈t I₁.⟦ e ⟧≈t I₂.⟦ e ⟧≈t R⊤.⟦ e ⟧≈tᴿ Rr.⟦ e ⟧≈tᴿ R⊥.⟦ e ⟧≈tᴿ (N≈t e)
  N≈t (tr≈t {Γ} {A} e e')        =
    trTN {Xₙ = NC Γ} {N = NT A} Ip.⟦ e ⟧≈t I₁.⟦ e ⟧≈t I₂.⟦ e ⟧≈t Ip.⟦ e' ⟧≈t I₁.⟦ e' ⟧≈t I₂.⟦ e' ⟧≈t R⊤.⟦ e ⟧≈tᴿ Rr.⟦ e ⟧≈tᴿ R⊥.⟦ e ⟧≈tᴿ R⊤.⟦ e' ⟧≈tᴿ Rr.⟦ e' ⟧≈tᴿ R⊥.⟦ e' ⟧≈tᴿ (N≈t e) (N≈t e')
  N≈t (coe-irr {Γ} {A} {B} e e' {t}) =
    coeIrrN {Xₙ = NC Γ} Ip.⟦ e ⟧≈ Ip.⟦ e' ⟧≈ I₁.⟦ e ⟧≈ I₁.⟦ e' ⟧≈ I₂.⟦ e ⟧≈ I₂.⟦ e' ⟧≈
            {RB⊤ = λ γₚ γ₁ γ⊤ → R⊤.⟦ B ⟧Tᴿ γ⊤} {RBᵣ = λ γ₁ γ₂ γᵣ → Rr.⟦ B ⟧Tᴿ γᵣ} {RB⊥ = λ γₚ γ₂ γ⊥ → R⊥.⟦ B ⟧Tᴿ γ⊥} {RA⊤ = λ γₚ γ₁ γ⊤ → R⊤.⟦ A ⟧Tᴿ γ⊤} {RAᵣ = λ γ₁ γ₂ γᵣ → Rr.⟦ A ⟧Tᴿ γᵣ} {RA⊥ = λ γₚ γ₂ γ⊥ → R⊥.⟦ A ⟧Tᴿ γ⊥}
            R⊤.⟦ e ⟧≈ᴿ R⊤.⟦ e' ⟧≈ᴿ Rr.⟦ e ⟧≈ᴿ Rr.⟦ e' ⟧≈ᴿ R⊥.⟦ e ⟧≈ᴿ R⊥.⟦ e' ⟧≈ᴿ {NB = NT B} {NA = NT A} (N≈ e) (N≈ e')
            {tₚ = Ip.⟦ t ⟧t} {t₁ = I₁.⟦ t ⟧t} {t₂ = I₂.⟦ t ⟧t} {t⊤ = λ γₚ γ₁ γ⊤ → R⊤.⟦ t ⟧tᴿ γ⊤} {tᵣ = λ γ₁ γ₂ γᵣ → Rr.⟦ t ⟧tᴿ γᵣ} {t⊥ = λ γₚ γ₂ γ⊥ → R⊥.⟦ t ⟧tᴿ γ⊥} (NFl t) Ip.⟦ coe-irr e e' {t} ⟧≈t I₁.⟦ coe-irr e e' {t} ⟧≈t I₂.⟦ coe-irr e e' {t} ⟧≈t R⊤.⟦ coe-irr e e' {t} ⟧≈tᴿ Rr.⟦ coe-irr e e' {t} ⟧≈tᴿ R⊥.⟦ coe-irr e e' {t} ⟧≈tᴿ
  N≈t coe-refl                   = reflᶠ
  N≈t (coe-coe {Γ} {A} {B} {C} {e} {e'} {t}) =
    coeCoeN {Xₙ = NC Γ} Ip.⟦ e ⟧≈ I₁.⟦ e ⟧≈ I₂.⟦ e ⟧≈ Ip.⟦ e' ⟧≈ I₁.⟦ e' ⟧≈ I₂.⟦ e' ⟧≈ {RC⊤ = λ γₚ γ₁ γ⊤ → R⊤.⟦ C ⟧Tᴿ γ⊤} {RCᵣ = λ γ₁ γ₂ γᵣ → Rr.⟦ C ⟧Tᴿ γᵣ} {RC⊥ = λ γₚ γ₂ γ⊥ → R⊥.⟦ C ⟧Tᴿ γ⊥} {RB⊤ = λ γₚ γ₁ γ⊤ → R⊤.⟦ B ⟧Tᴿ γ⊤} {RBᵣ = λ γ₁ γ₂ γᵣ → Rr.⟦ B ⟧Tᴿ γᵣ} {RB⊥ = λ γₚ γ₂ γ⊥ → R⊥.⟦ B ⟧Tᴿ γ⊥} {RA⊤ = λ γₚ γ₁ γ⊤ → R⊤.⟦ A ⟧Tᴿ γ⊤} {RAᵣ = λ γ₁ γ₂ γᵣ → Rr.⟦ A ⟧Tᴿ γᵣ} {RA⊥ = λ γₚ γ₂ γ⊥ → R⊥.⟦ A ⟧Tᴿ γ⊥}
            R⊤.⟦ e ⟧≈ᴿ Rr.⟦ e ⟧≈ᴿ R⊥.⟦ e ⟧≈ᴿ R⊤.⟦ e' ⟧≈ᴿ Rr.⟦ e' ⟧≈ᴿ R⊥.⟦ e' ⟧≈ᴿ {NC = NT C} {NB = NT B} {NA = NT A} (N≈ e) (N≈ e')
            {tₚ = Ip.⟦ t ⟧t} {t₁ = I₁.⟦ t ⟧t} {t₂ = I₂.⟦ t ⟧t} {t⊤ = λ γₚ γ₁ γ⊤ → R⊤.⟦ t ⟧tᴿ γ⊤} {tᵣ = λ γ₁ γ₂ γᵣ → Rr.⟦ t ⟧tᴿ γᵣ} {t⊥ = λ γₚ γ₂ γ⊥ → R⊥.⟦ t ⟧tᴿ γ⊥} (NFl t) Ip.⟦ coe-coe {e = e} {e'} {t} ⟧≈t I₁.⟦ coe-coe {e = e} {e'} {t} ⟧≈t I₂.⟦ coe-coe {e = e} {e'} {t} ⟧≈t R⊤.⟦ coe-coe {e = e} {e'} {t} ⟧≈tᴿ Rr.⟦ coe-coe {e = e} {e'} {t} ⟧≈tᴿ R⊥.⟦ coe-coe {e = e} {e'} {t} ⟧≈tᴿ
  N≈t (coeC {Γ} {A} {B} {e} e')  =
    coeCN {Xₙ = NC Γ} Ip.⟦ e ⟧≈ I₁.⟦ e ⟧≈ I₂.⟦ e ⟧≈ {RA⊤ = λ γₚ γ₁ γ⊤ → R⊤.⟦ A ⟧Tᴿ γ⊤} {RAᵣ = λ γ₁ γ₂ γᵣ → Rr.⟦ A ⟧Tᴿ γᵣ} {RA⊥ = λ γₚ γ₂ γ⊥ → R⊥.⟦ A ⟧Tᴿ γ⊥} {RB⊤ = λ γₚ γ₁ γ⊤ → R⊤.⟦ B ⟧Tᴿ γ⊤} {RBᵣ = λ γ₁ γ₂ γᵣ → Rr.⟦ B ⟧Tᴿ γᵣ} {RB⊥ = λ γₚ γ₂ γ⊥ → R⊥.⟦ B ⟧Tᴿ γ⊥} R⊤.⟦ e ⟧≈ᴿ Rr.⟦ e ⟧≈ᴿ R⊥.⟦ e ⟧≈ᴿ {NA = NT A} {NB = NT B} (N≈ e)
          Ip.⟦ e' ⟧≈t I₁.⟦ e' ⟧≈t I₂.⟦ e' ⟧≈t R⊤.⟦ e' ⟧≈tᴿ Rr.⟦ e' ⟧≈tᴿ R⊥.⟦ e' ⟧≈tᴿ (N≈t e') R⊤.⟦ coeC {e = e} e' ⟧≈tᴿ Rr.⟦ coeC {e = e} e' ⟧≈tᴿ R⊥.⟦ coeC {e = e} e' ⟧≈tᴿ
  N≈t ([]tC {Γ} {Δ} {A} {σ = σ} e) =
    []tCN {X⊤ = R⊤.⟦ Δ ⟧Cᴿ} {Xᵣ = Rr.⟦ Δ ⟧Cᴿ} {X⊥ = R⊥.⟦ Δ ⟧Cᴿ} {Y⊤ = R⊤.⟦ Γ ⟧Cᴿ} {Yᵣ = Rr.⟦ Γ ⟧Cᴿ} {Y⊥ = R⊥.⟦ Γ ⟧Cᴿ} {Xₙ = NC Δ} {Yₙ = NC Γ} Ip.⟦ σ ⟧S I₁.⟦ σ ⟧S I₂.⟦ σ ⟧S (λ δₚ δ₁ δ⊤ → R⊤.⟦ σ ⟧Sᴿ δ⊤) (λ δ₁ δ₂ δᵣ → Rr.⟦ σ ⟧Sᴿ δᵣ) (λ δₚ δ₂ δ⊥ → R⊥.⟦ σ ⟧Sᴿ δ⊥) (NS σ) {N = NT A}
          Ip.⟦ e ⟧≈t I₁.⟦ e ⟧≈t I₂.⟦ e ⟧≈t R⊤.⟦ e ⟧≈tᴿ Rr.⟦ e ⟧≈tᴿ R⊥.⟦ e ⟧≈tᴿ (N≈t e) R⊤.⟦ []tC {σ = σ} e ⟧≈tᴿ Rr.⟦ []tC {σ = σ} e ⟧≈tᴿ R⊥.⟦ []tC {σ = σ} e ⟧≈tᴿ
  N≈t ([≈s]t {Γ} {Δ} {A} {t} e)  =
    subtN {X⊤ = R⊤.⟦ Δ ⟧Cᴿ} {Xᵣ = Rr.⟦ Δ ⟧Cᴿ} {X⊥ = R⊥.⟦ Δ ⟧Cᴿ} {Y⊤ = R⊤.⟦ Γ ⟧Cᴿ} {Yᵣ = Rr.⟦ Γ ⟧Cᴿ} {Y⊥ = R⊥.⟦ Γ ⟧Cᴿ} {Xₙ = NC Δ} {Yₙ = NC Γ} Ip.⟦ A ⟧T I₁.⟦ A ⟧T I₂.⟦ A ⟧T (λ γₚ γ₁ γ⊤ → R⊤.⟦ A ⟧Tᴿ γ⊤) (λ γ₁ γ₂ γᵣ → Rr.⟦ A ⟧Tᴿ γᵣ) (λ γₚ γ₂ γ⊥ → R⊥.⟦ A ⟧Tᴿ γ⊥) (NT A) Ip.⟦ t ⟧t I₁.⟦ t ⟧t I₂.⟦ t ⟧t (λ γₚ γ₁ γ⊤ → R⊤.⟦ t ⟧tᴿ γ⊤) (λ γ₁ γ₂ γᵣ → Rr.⟦ t ⟧tᴿ γᵣ) (λ γₚ γ₂ γ⊥ → R⊥.⟦ t ⟧tᴿ γ⊥) (NFl t)
          Ip.⟦ e ⟧≈s I₁.⟦ e ⟧≈s I₂.⟦ e ⟧≈s R⊤.⟦ e ⟧≈sᴿ Rr.⟦ e ⟧≈sᴿ R⊥.⟦ e ⟧≈sᴿ (N≈s e) Ip.⟦ [≈s]t {A = A} {t} e ⟧≈t I₁.⟦ [≈s]t {A = A} {t} e ⟧≈t I₂.⟦ [≈s]t {A = A} {t} e ⟧≈t R⊤.⟦ [≈s]t {A = A} {t} e ⟧≈tᴿ Rr.⟦ [≈s]t {A = A} {t} e ⟧≈tᴿ R⊥.⟦ [≈s]t {A = A} {t} e ⟧≈tᴿ
  N≈t [id]t                      = reflᶠ
  N≈t [∘]t                       = reflᶠ
  N≈t vz[,]                      = reflᶠ
  N≈t (coe[] {Γ} {Δ} {A} {B} {e} {t} {σ}) =
    coe[]N {X⊤ = R⊤.⟦ Δ ⟧Cᴿ} {Xᵣ = Rr.⟦ Δ ⟧Cᴿ} {X⊥ = R⊥.⟦ Δ ⟧Cᴿ} {Y⊤ = R⊤.⟦ Γ ⟧Cᴿ} {Yᵣ = Rr.⟦ Γ ⟧Cᴿ} {Y⊥ = R⊥.⟦ Γ ⟧Cᴿ} {Xₙ = NC Δ} {Yₙ = NC Γ} Ip.⟦ σ ⟧S I₁.⟦ σ ⟧S I₂.⟦ σ ⟧S (λ δₚ δ₁ δ⊤ → R⊤.⟦ σ ⟧Sᴿ δ⊤) (λ δ₁ δ₂ δᵣ → Rr.⟦ σ ⟧Sᴿ δᵣ) (λ δₚ δ₂ δ⊥ → R⊥.⟦ σ ⟧Sᴿ δ⊥) (NS σ)
           Ip.⟦ e ⟧≈ I₁.⟦ e ⟧≈ I₂.⟦ e ⟧≈ {RB⊤ = λ γₚ γ₁ γ⊤ → R⊤.⟦ B ⟧Tᴿ γ⊤} {RBᵣ = λ γ₁ γ₂ γᵣ → Rr.⟦ B ⟧Tᴿ γᵣ} {RB⊥ = λ γₚ γ₂ γ⊥ → R⊥.⟦ B ⟧Tᴿ γ⊥} {RA⊤ = λ γₚ γ₁ γ⊤ → R⊤.⟦ A ⟧Tᴿ γ⊤} {RAᵣ = λ γ₁ γ₂ γᵣ → Rr.⟦ A ⟧Tᴿ γᵣ} {RA⊥ = λ γₚ γ₂ γ⊥ → R⊥.⟦ A ⟧Tᴿ γ⊥} R⊤.⟦ e ⟧≈ᴿ Rr.⟦ e ⟧≈ᴿ R⊥.⟦ e ⟧≈ᴿ {NB = NT B} {NA = NT A} (N≈ e)
           {tₚ = Ip.⟦ t ⟧t} {t₁ = I₁.⟦ t ⟧t} {t₂ = I₂.⟦ t ⟧t} {t⊤ = λ γₚ γ₁ γ⊤ → R⊤.⟦ t ⟧tᴿ γ⊤} {tᵣ = λ γ₁ γ₂ γᵣ → Rr.⟦ t ⟧tᴿ γᵣ} {t⊥ = λ γₚ γ₂ γ⊥ → R⊥.⟦ t ⟧tᴿ γ⊥} (NFl t) Ip.⟦ coe[] {e = e} {t} {σ} ⟧≈t I₁.⟦ coe[] {e = e} {t} {σ} ⟧≈t I₂.⟦ coe[] {e = e} {t} {σ} ⟧≈t R⊤.⟦ coe[] {e = e} {t} {σ} ⟧≈tᴿ Rr.⟦ coe[] {e = e} {t} {σ} ⟧≈tᴿ R⊥.⟦ coe[] {e = e} {t} {σ} ⟧≈tᴿ
  N≈t (·[] {Γ} {Δ} {a} {b} {c} {s} {t} {σ}) =
    ·[]N {X⊤ = R⊤.⟦ Δ ⟧Cᴿ} {Xᵣ = Rr.⟦ Δ ⟧Cᴿ} {X⊥ = R⊥.⟦ Δ ⟧Cᴿ} {Xₙ = NC Δ} (Ip.oL a σ) (I₁.oL a σ) (I₂.oL a σ) (Ip.oL b σ) (I₁.oL b σ) (I₂.oL b σ) (Ip.oL c σ) (I₁.oL c σ) (I₂.oL c σ)
         (R⊤.oLᴿ a σ) (Rr.oLᴿ a σ) (R⊥.oLᴿ a σ) (R⊤.oLᴿ b σ) (Rr.oLᴿ b σ) (R⊥.oLᴿ b σ) (R⊤.oLᴿ c σ) (Rr.oLᴿ c σ) (R⊥.oLᴿ c σ) (oLN a σ) (oLN b σ) (oLN c σ)
         Ip.⟦ hom[] {a = a} {b} {σ} ⟧≈ I₁.⟦ hom[] {a = a} {b} {σ} ⟧≈ I₂.⟦ hom[] {a = a} {b} {σ} ⟧≈ Ip.⟦ hom[] {a = b} {c} {σ} ⟧≈ I₁.⟦ hom[] {a = b} {c} {σ} ⟧≈ I₂.⟦ hom[] {a = b} {c} {σ} ⟧≈ Ip.⟦ hom[] {a = a} {c} {σ} ⟧≈ I₁.⟦ hom[] {a = a} {c} {σ} ⟧≈ I₂.⟦ hom[] {a = a} {c} {σ} ⟧≈
         {sₚ = λ δ → Ip.⟦ s ⟧t (Ip.⟦ σ ⟧S δ)} {s₁ = λ δ → I₁.⟦ s ⟧t (I₁.⟦ σ ⟧S δ)} {s₂ = λ δ → I₂.⟦ s ⟧t (I₂.⟦ σ ⟧S δ)}
         {s⊤ = λ δₚ δ₁ δ⊤ → R⊤.⟦ s ⟧tᴿ (R⊤.⟦ σ ⟧Sᴿ δ⊤)} {sᵣ = λ δ₁ δ₂ δᵣ → Rr.⟦ s ⟧tᴿ (Rr.⟦ σ ⟧Sᴿ δᵣ)}
         {s⊥ = λ δₚ δ₂ δ⊥ → R⊥.⟦ s ⟧tᴿ (R⊥.⟦ σ ⟧Sᴿ δ⊥)}
         (λ δₚ δ₁ δ₂ δ⊤ δᵣ δ⊥ δₙ → NFl s (Ip.⟦ σ ⟧S δₚ) (I₁.⟦ σ ⟧S δ₁) (I₂.⟦ σ ⟧S δ₂) (R⊤.⟦ σ ⟧Sᴿ δ⊤) (Rr.⟦ σ ⟧Sᴿ δᵣ) (R⊥.⟦ σ ⟧Sᴿ δ⊥)
                                        (NS σ δₚ δ₁ δ₂ δ⊤ δᵣ δ⊥ δₙ))
         {tₚ = λ δ → Ip.⟦ t ⟧t (Ip.⟦ σ ⟧S δ)} {t₁ = λ δ → I₁.⟦ t ⟧t (I₁.⟦ σ ⟧S δ)} {t₂ = λ δ → I₂.⟦ t ⟧t (I₂.⟦ σ ⟧S δ)}
         {t⊤ = λ δₚ δ₁ δ⊤ → R⊤.⟦ t ⟧tᴿ (R⊤.⟦ σ ⟧Sᴿ δ⊤)} {tᵣ = λ δ₁ δ₂ δᵣ → Rr.⟦ t ⟧tᴿ (Rr.⟦ σ ⟧Sᴿ δᵣ)}
         {t⊥ = λ δₚ δ₂ δ⊥ → R⊥.⟦ t ⟧tᴿ (R⊥.⟦ σ ⟧Sᴿ δ⊥)}
         (λ δₚ δ₁ δ₂ δ⊤ δᵣ δ⊥ δₙ → NFl t (Ip.⟦ σ ⟧S δₚ) (I₁.⟦ σ ⟧S δ₁) (I₂.⟦ σ ⟧S δ₂) (R⊤.⟦ σ ⟧Sᴿ δ⊤) (Rr.⟦ σ ⟧Sᴿ δᵣ) (R⊥.⟦ σ ⟧Sᴿ δ⊥)
                                        (NS σ δₚ δ₁ δ₂ δ⊤ δᵣ δ⊥ δₙ))
         Ip.⟦ ·[] {a = a} {b} {c} {s} {t} {σ} ⟧≈t I₁.⟦ ·[] {a = a} {b} {c} {s} {t} {σ} ⟧≈t I₂.⟦ ·[] {a = a} {b} {c} {s} {t} {σ} ⟧≈t R⊤.⟦ ·[] {a = a} {b} {c} {s} {t} {σ} ⟧≈tᴿ Rr.⟦ ·[] {a = a} {b} {c} {s} {t} {σ} ⟧≈tᴿ R⊥.⟦ ·[] {a = a} {b} {c} {s} {t} {σ} ⟧≈tᴿ
  N≈t (·C {Γ} {a} {b} {c} e e')  =
    ·CN {X⊤ = R⊤.⟦ Γ ⟧Cᴿ} {Xᵣ = Rr.⟦ Γ ⟧Cᴿ} {X⊥ = R⊥.⟦ Γ ⟧Cᴿ} {Xₙ = NC Γ}
        (λ γₚ γ₁ γ⊤ → R⊤.⟦ a ⟧oᴿ γ⊤) (λ γ₁ γ₂ γᵣ → Rr.⟦ a ⟧oᴿ γᵣ) (λ γₚ γ₂ γ⊥ → R⊥.⟦ a ⟧oᴿ γ⊥)
        (λ γₚ γ₁ γ⊤ → R⊤.⟦ b ⟧oᴿ γ⊤) (λ γ₁ γ₂ γᵣ → Rr.⟦ b ⟧oᴿ γᵣ) (λ γₚ γ₂ γ⊥ → R⊥.⟦ b ⟧oᴿ γ⊥)
        (λ γₚ γ₁ γ⊤ → R⊤.⟦ c ⟧oᴿ γ⊤) (λ γ₁ γ₂ γᵣ → Rr.⟦ c ⟧oᴿ γᵣ) (λ γₚ γ₂ γ⊥ → R⊥.⟦ c ⟧oᴿ γ⊥)
        (NO a) (NO b) (NO c) Ip.⟦ e ⟧≈t I₁.⟦ e ⟧≈t I₂.⟦ e ⟧≈t R⊤.⟦ e ⟧≈tᴿ Rr.⟦ e ⟧≈tᴿ R⊥.⟦ e ⟧≈tᴿ (N≈t e) Ip.⟦ e' ⟧≈t I₁.⟦ e' ⟧≈t I₂.⟦ e' ⟧≈t R⊤.⟦ e' ⟧≈tᴿ Rr.⟦ e' ⟧≈tᴿ R⊥.⟦ e' ⟧≈tᴿ (N≈t e')
        Ip.⟦ ·C e e' ⟧≈t I₁.⟦ ·C e e' ⟧≈t I₂.⟦ ·C e e' ⟧≈t R⊤.⟦ ·C e e' ⟧≈tᴿ Rr.⟦ ·C e e' ⟧≈tᴿ R⊥.⟦ ·C e e' ⟧≈tᴿ
  N≈t rfl[]                      = reflᶠ
  N≈t Jcβ                        = reflᶠ
  N≈t (rflC {Γ} {A} {B} e p)     =
    rflCN {Xₙ = NC Γ} Ip.⟦ e ⟧≈ I₁.⟦ e ⟧≈ I₂.⟦ e ⟧≈ {RA⊤ = λ γₚ γ₁ γ⊤ → R⊤.⟦ A ⟧Tᴿ γ⊤} {RAᵣ = λ γ₁ γ₂ γᵣ → Rr.⟦ A ⟧Tᴿ γᵣ} {RA⊥ = λ γₚ γ₂ γ⊥ → R⊥.⟦ A ⟧Tᴿ γ⊥} {RB⊤ = λ γₚ γ₁ γ⊤ → R⊤.⟦ B ⟧Tᴿ γ⊤} {RBᵣ = λ γ₁ γ₂ γᵣ → Rr.⟦ B ⟧Tᴿ γᵣ} {RB⊥ = λ γₚ γ₂ γ⊥ → R⊥.⟦ B ⟧Tᴿ γ⊥} R⊤.⟦ e ⟧≈ᴿ Rr.⟦ e ⟧≈ᴿ R⊥.⟦ e ⟧≈ᴿ {NA = NT A} {NB = NT B} (N≈ e)
          Ip.⟦ p ⟧≈t I₁.⟦ p ⟧≈t I₂.⟦ p ⟧≈t R⊤.⟦ p ⟧≈tᴿ Rr.⟦ p ⟧≈tᴿ R⊥.⟦ p ⟧≈tᴿ (N≈t p) Ip.⟦ IdC e p p ⟧≈ I₁.⟦ IdC e p p ⟧≈ I₂.⟦ IdC e p p ⟧≈ R⊤.⟦ IdC e p p ⟧≈ᴿ Rr.⟦ IdC e p p ⟧≈ᴿ R⊥.⟦ IdC e p p ⟧≈ᴿ Ip.⟦ rflC e p ⟧≈t I₁.⟦ rflC e p ⟧≈t I₂.⟦ rflC e p ⟧≈t R⊤.⟦ rflC e p ⟧≈tᴿ Rr.⟦ rflC e p ⟧≈tᴿ R⊥.⟦ rflC e p ⟧≈tᴿ
  N≈t unlam-lam                  = reflᶠ
  N≈t lam-unlam                  = reflᶠ
  N≈t unlamo-lamo                = reflᶠ
  N≈t lamo-unlamo                = reflᶠ
  N≈t lam[]                      = reflᶠ
  N≈t lamo[]                     = reflᶠ
  N≈t unlam[]                    = reflᶠ
  N≈t unlamo[]                   = reflᶠ
  N≈t (unlamo-ΠoC {Γ} {B} {B'} e {s}) =
    unlamoΠoCN {Xₙ = NC Γ} Ip.⟦ e ⟧≈ I₁.⟦ e ⟧≈ I₂.⟦ e ⟧≈ {RB⊤' = λ xa₁ xa₂ xaᵣ → R⊤.⟦ B' ⟧Tᴿ xaᵣ} {RBᵣ' = λ xa₁ xa₂ xaᵣ → Rr.⟦ B' ⟧Tᴿ xaᵣ} {RB⊥' = λ xa₁ xa₂ xaᵣ → R⊥.⟦ B' ⟧Tᴿ xaᵣ} {RB⊤ = λ xa₁ xa₂ xaᵣ → R⊤.⟦ B ⟧Tᴿ xaᵣ} {RBᵣ = λ xa₁ xa₂ xaᵣ → Rr.⟦ B ⟧Tᴿ xaᵣ} {RB⊥ = λ xa₁ xa₂ xaᵣ → R⊥.⟦ B ⟧Tᴿ xaᵣ} R⊤.⟦ e ⟧≈ᴿ Rr.⟦ e ⟧≈ᴿ R⊥.⟦ e ⟧≈ᴿ
               {NB' = NT B'} {NB = NT B} (N≈ e) {sₚ = Ip.⟦ s ⟧t} {s₁ = I₁.⟦ s ⟧t} {s₂ = I₂.⟦ s ⟧t} {s⊤ = λ γₚ γ₁ γ⊤ → R⊤.⟦ s ⟧tᴿ γ⊤} {sᵣ = λ γ₁ γ₂ γᵣ → Rr.⟦ s ⟧tᴿ γᵣ} {s⊥ = λ γₚ γ₂ γ⊥ → R⊥.⟦ s ⟧tᴿ γ⊥} (NFl s) Ip.⟦ unlamo-ΠoC e {s} ⟧≈t I₁.⟦ unlamo-ΠoC e {s} ⟧≈t I₂.⟦ unlamo-ΠoC e {s} ⟧≈t R⊤.⟦ unlamo-ΠoC e {s} ⟧≈tᴿ Rr.⟦ unlamo-ΠoC e {s} ⟧≈tᴿ R⊥.⟦ unlamo-ΠoC e {s} ⟧≈tᴿ
  N≈t (lamC {Γ} {A} {B} e)       =
    lamCN {Xₙ = NC Γ} {RA⊤ = λ γₚ γ₁ γ⊤ → R⊤.⟦ A ⟧Tᴿ γ⊤} {RAᵣ = λ γ₁ γ₂ γᵣ → Rr.⟦ A ⟧Tᴿ γᵣ} {RA⊥ = λ γₚ γ₂ γ⊥ → R⊥.⟦ A ⟧Tᴿ γ⊥} {NA = NT A} {RB⊤ = λ xa₁ xa₂ xaᵣ → R⊤.⟦ B ⟧Tᴿ xaᵣ} {RBᵣ = λ xa₁ xa₂ xaᵣ → Rr.⟦ B ⟧Tᴿ xaᵣ} {RB⊥ = λ xa₁ xa₂ xaᵣ → R⊥.⟦ B ⟧Tᴿ xaᵣ} {NB = NT B} Ip.⟦ e ⟧≈t I₁.⟦ e ⟧≈t I₂.⟦ e ⟧≈t R⊤.⟦ e ⟧≈tᴿ Rr.⟦ e ⟧≈tᴿ R⊥.⟦ e ⟧≈tᴿ (N≈t e)
          R⊤.⟦ lamC e ⟧≈tᴿ Rr.⟦ lamC e ⟧≈tᴿ R⊥.⟦ lamC e ⟧≈tᴿ
  N≈t (unlamC {Γ} {A} {B} e)     =
    unlamCN {Xₙ = NC Γ} {RA⊤ = λ γₚ γ₁ γ⊤ → R⊤.⟦ A ⟧Tᴿ γ⊤} {RAᵣ = λ γ₁ γ₂ γᵣ → Rr.⟦ A ⟧Tᴿ γᵣ} {RA⊥ = λ γₚ γ₂ γ⊥ → R⊥.⟦ A ⟧Tᴿ γ⊥} {NA = NT A} {RB⊤ = λ xa₁ xa₂ xaᵣ → R⊤.⟦ B ⟧Tᴿ xaᵣ} {RBᵣ = λ xa₁ xa₂ xaᵣ → Rr.⟦ B ⟧Tᴿ xaᵣ} {RB⊥ = λ xa₁ xa₂ xaᵣ → R⊥.⟦ B ⟧Tᴿ xaᵣ} {NB = NT B} Ip.⟦ e ⟧≈t I₁.⟦ e ⟧≈t I₂.⟦ e ⟧≈t R⊤.⟦ e ⟧≈tᴿ Rr.⟦ e ⟧≈tᴿ R⊥.⟦ e ⟧≈tᴿ (N≈t e)
            R⊤.⟦ unlamC e ⟧≈tᴿ Rr.⟦ unlamC e ⟧≈tᴿ R⊥.⟦ unlamC e ⟧≈tᴿ
  N≈t (lamoC {Γ} {B} e)          =
    lamoCN {Xₙ = NC Γ} {RB⊤ = λ xa₁ xa₂ xaᵣ → R⊤.⟦ B ⟧Tᴿ xaᵣ} {RBᵣ = λ xa₁ xa₂ xaᵣ → Rr.⟦ B ⟧Tᴿ xaᵣ} {RB⊥ = λ xa₁ xa₂ xaᵣ → R⊥.⟦ B ⟧Tᴿ xaᵣ} {NB = NT B} Ip.⟦ e ⟧≈t I₁.⟦ e ⟧≈t I₂.⟦ e ⟧≈t R⊤.⟦ e ⟧≈tᴿ Rr.⟦ e ⟧≈tᴿ R⊥.⟦ e ⟧≈tᴿ (N≈t e) R⊤.⟦ lamoC e ⟧≈tᴿ Rr.⟦ lamoC e ⟧≈tᴿ R⊥.⟦ lamoC e ⟧≈tᴿ
  N≈t (unlamoC {Γ} {B} e)        =
    unlamoCN {Xₙ = NC Γ} {RB⊤ = λ xa₁ xa₂ xaᵣ → R⊤.⟦ B ⟧Tᴿ xaᵣ} {RBᵣ = λ xa₁ xa₂ xaᵣ → Rr.⟦ B ⟧Tᴿ xaᵣ} {RB⊥ = λ xa₁ xa₂ xaᵣ → R⊥.⟦ B ⟧Tᴿ xaᵣ} {NB = NT B} Ip.⟦ e ⟧≈t I₁.⟦ e ⟧≈t I₂.⟦ e ⟧≈t R⊤.⟦ e ⟧≈tᴿ Rr.⟦ e ⟧≈tᴿ R⊥.⟦ e ⟧≈tᴿ (N≈t e) R⊤.⟦ unlamoC e ⟧≈tᴿ Rr.⟦ unlamoC e ⟧≈tᴿ R⊥.⟦ unlamoC e ⟧≈tᴿ
  N≈t (unlam-ΠC {Γ} {A} {A'} {B} {B'} d e e' {s}) =
    unlamΠCN {Xₙ = NC Γ} {RA⊤ = λ γₚ γ₁ γ⊤ → R⊤.⟦ A ⟧Tᴿ γ⊤} {RAᵣ = λ γ₁ γ₂ γᵣ → Rr.⟦ A ⟧Tᴿ γᵣ} {RA⊥ = λ γₚ γ₂ γ⊥ → R⊥.⟦ A ⟧Tᴿ γ⊥} {RA⊤' = λ γₚ γ₁ γ⊤ → R⊤.⟦ A' ⟧Tᴿ γ⊤} {RAᵣ' = λ γ₁ γ₂ γᵣ → Rr.⟦ A' ⟧Tᴿ γᵣ} {RA⊥' = λ γₚ γ₂ γ⊥ → R⊥.⟦ A' ⟧Tᴿ γ⊥} Ip.⟦ d ⟧≈ I₁.⟦ d ⟧≈ I₂.⟦ d ⟧≈ R⊤.⟦ d ⟧≈ᴿ Rr.⟦ d ⟧≈ᴿ R⊥.⟦ d ⟧≈ᴿ {NA = NT A} {NA' = NT A'} (N≈ d)
             (subR Ip.⟦ wk {A = A'} ⟧S I₁.⟦ wk {A = A'} ⟧S (λ δ₁ δ₂ δᵣ → R⊤.⟦ wk {A = A'} ⟧Sᴿ δᵣ) Ip.⟦ sym≈ d ⟧≈ I₁.⟦ sym≈ d ⟧≈
                   {RA = λ γ₁ γ₂ γᵣ → R⊤.⟦ A' ⟧Tᴿ γᵣ} {RB = λ γ₁ γ₂ γᵣ → R⊤.⟦ A ⟧Tᴿ γᵣ} (symR Ip.⟦ d ⟧≈ I₁.⟦ d ⟧≈ R⊤.⟦ d ⟧≈ᴿ))
             (subR I₁.⟦ wk {A = A'} ⟧S I₂.⟦ wk {A = A'} ⟧S (λ δ₁ δ₂ δᵣ → Rr.⟦ wk {A = A'} ⟧Sᴿ δᵣ) I₁.⟦ sym≈ d ⟧≈ I₂.⟦ sym≈ d ⟧≈
                   {RA = λ γ₁ γ₂ γᵣ → Rr.⟦ A' ⟧Tᴿ γᵣ} {RB = λ γ₁ γ₂ γᵣ → Rr.⟦ A ⟧Tᴿ γᵣ} (symR I₁.⟦ d ⟧≈ I₂.⟦ d ⟧≈ Rr.⟦ d ⟧≈ᴿ))
             (subR Ip.⟦ wk {A = A'} ⟧S I₂.⟦ wk {A = A'} ⟧S (λ δ₁ δ₂ δᵣ → R⊥.⟦ wk {A = A'} ⟧Sᴿ δᵣ) Ip.⟦ sym≈ d ⟧≈ I₂.⟦ sym≈ d ⟧≈
                   {RA = λ γ₁ γ₂ γᵣ → R⊥.⟦ A' ⟧Tᴿ γᵣ} {RB = λ γ₁ γ₂ γᵣ → R⊥.⟦ A ⟧Tᴿ γᵣ} (symR Ip.⟦ d ⟧≈ I₂.⟦ d ⟧≈ R⊥.⟦ d ⟧≈ᴿ))
             (subNE {Y⊤ = R⊤.⟦ Γ ▷ A' ⟧Cᴿ} {Yᵣ = Rr.⟦ Γ ▷ A' ⟧Cᴿ} {Y⊥ = R⊥.⟦ Γ ▷ A' ⟧Cᴿ} {X⊤ = R⊤.⟦ Γ ⟧Cᴿ} {Xᵣ = Rr.⟦ Γ ⟧Cᴿ} {X⊥ = R⊥.⟦ Γ ⟧Cᴿ} {Yₙ = NC (Γ ▷ A')} {Xₙ = NC Γ}
                    Ip.⟦ wk {A = A'} ⟧S I₁.⟦ wk {A = A'} ⟧S I₂.⟦ wk {A = A'} ⟧S (λ δₚ δ₁ δ⊤ → R⊤.⟦ wk {A = A'} ⟧Sᴿ δ⊤) (λ δ₁ δ₂ δᵣ → Rr.⟦ wk {A = A'} ⟧Sᴿ δᵣ) (λ δₚ δ₂ δ⊥ → R⊥.⟦ wk {A = A'} ⟧Sᴿ δ⊥) (NS (wk {A = A'}))
                    {RA⊤ = λ γₚ γ₁ γ⊤ → R⊤.⟦ A' ⟧Tᴿ γ⊤} {RAᵣ = λ γ₁ γ₂ γᵣ → Rr.⟦ A' ⟧Tᴿ γᵣ} {RA⊥ = λ γₚ γ₂ γ⊥ → R⊥.⟦ A' ⟧Tᴿ γ⊥} {RB⊤ = λ γₚ γ₁ γ⊤ → R⊤.⟦ A ⟧Tᴿ γ⊤} {RBᵣ = λ γ₁ γ₂ γᵣ → Rr.⟦ A ⟧Tᴿ γᵣ} {RB⊥ = λ γₚ γ₂ γ⊥ → R⊥.⟦ A ⟧Tᴿ γ⊥}
                    Ip.⟦ sym≈ d ⟧≈ I₁.⟦ sym≈ d ⟧≈ I₂.⟦ sym≈ d ⟧≈ (symR Ip.⟦ d ⟧≈ I₁.⟦ d ⟧≈ R⊤.⟦ d ⟧≈ᴿ) (symR I₁.⟦ d ⟧≈ I₂.⟦ d ⟧≈ Rr.⟦ d ⟧≈ᴿ)
                    (symR Ip.⟦ d ⟧≈ I₂.⟦ d ⟧≈ R⊥.⟦ d ⟧≈ᴿ) {NA = NT A'} {NB = NT A}
                    (symN {Xₙ = NC Γ} {RA⊤ = λ γₚ γ₁ γ⊤ → R⊤.⟦ A ⟧Tᴿ γ⊤} {RAᵣ = λ γ₁ γ₂ γᵣ → Rr.⟦ A ⟧Tᴿ γᵣ} {RA⊥ = λ γₚ γ₂ γ⊥ → R⊥.⟦ A ⟧Tᴿ γ⊥} {RB⊤ = λ γₚ γ₁ γ⊤ → R⊤.⟦ A' ⟧Tᴿ γ⊤} {RBᵣ = λ γ₁ γ₂ γᵣ → Rr.⟦ A' ⟧Tᴿ γᵣ} {RB⊥ = λ γₚ γ₂ γ⊥ → R⊥.⟦ A' ⟧Tᴿ γ⊥} Ip.⟦ d ⟧≈ I₁.⟦ d ⟧≈ I₂.⟦ d ⟧≈ R⊤.⟦ d ⟧≈ᴿ Rr.⟦ d ⟧≈ᴿ R⊥.⟦ d ⟧≈ᴿ {NA = NT A} {NB = NT A'} (N≈ d)))
             {RB⊤' = λ xa₁ xa₂ xaᵣ → R⊤.⟦ B' ⟧Tᴿ xaᵣ} {RBᵣ' = λ xa₁ xa₂ xaᵣ → Rr.⟦ B' ⟧Tᴿ xaᵣ} {RB⊥' = λ xa₁ xa₂ xaᵣ → R⊥.⟦ B' ⟧Tᴿ xaᵣ} {RB⊤ = λ xa₁ xa₂ xaᵣ → R⊤.⟦ B ⟧Tᴿ xaᵣ} {RBᵣ = λ xa₁ xa₂ xaᵣ → Rr.⟦ B ⟧Tᴿ xaᵣ} {RB⊥ = λ xa₁ xa₂ xaᵣ → R⊥.⟦ B ⟧Tᴿ xaᵣ} {NB = NT B} {NB' = NT B'}
             Ip.⟦ e' ⟧≈ I₁.⟦ e' ⟧≈ I₂.⟦ e' ⟧≈ R⊤.⟦ e' ⟧≈ᴿ Rr.⟦ e' ⟧≈ᴿ R⊥.⟦ e' ⟧≈ᴿ (N≈ e')
             Ip.⟦ ΠC d e ⟧≈ I₁.⟦ ΠC d e ⟧≈ I₂.⟦ ΠC d e ⟧≈ R⊤.⟦ ΠC d e ⟧≈ᴿ Rr.⟦ ΠC d e ⟧≈ᴿ R⊥.⟦ ΠC d e ⟧≈ᴿ (N≈ (ΠC d e))
             {sₚ = Ip.⟦ s ⟧t} {s₁ = I₁.⟦ s ⟧t} {s₂ = I₂.⟦ s ⟧t} {s⊤ = λ γₚ γ₁ γ⊤ → R⊤.⟦ s ⟧tᴿ γ⊤} {sᵣ = λ γ₁ γ₂ γᵣ → Rr.⟦ s ⟧tᴿ γᵣ} {s⊥ = λ γₚ γ₂ γ⊥ → R⊥.⟦ s ⟧tᴿ γ⊥} (NFl s) Ip.⟦ unlam-ΠC d e e' {s} ⟧≈t I₁.⟦ unlam-ΠC d e e' {s} ⟧≈t I₂.⟦ unlam-ΠC d e e' {s} ⟧≈t R⊤.⟦ unlam-ΠC d e e' {s} ⟧≈tᴿ Rr.⟦ unlam-ΠC d e e' {s} ⟧≈tᴿ R⊥.⟦ unlam-ΠC d e e' {s} ⟧≈tᴿ
  N≈t (JN {Γ} {Δ} {A} {a} {C} {D} {e₀} {d} {A'} {a'} {C'} {D'} {e₀'} {d'} {σ} eA ea X Y eC eD ed) =
    JNN {Δ⊤ = R⊤.⟦ Δ ⟧Cᴿ} {Δᵣ = Rr.⟦ Δ ⟧Cᴿ} {Δ⊥ = R⊥.⟦ Δ ⟧Cᴿ} {Γ⊤ = R⊤.⟦ Γ ⟧Cᴿ} {Γᵣ = Rr.⟦ Γ ⟧Cᴿ} {Γ⊥ = R⊥.⟦ Γ ⟧Cᴿ} {Δₙ = NC Δ} {Γₙ = NC Γ}
        Ip.⟦ σ ⟧S I₁.⟦ σ ⟧S I₂.⟦ σ ⟧S (λ δₚ δ₁ δ⊤ → R⊤.⟦ σ ⟧Sᴿ δ⊤) (λ δ₁ δ₂ δᵣ → Rr.⟦ σ ⟧Sᴿ δᵣ) (λ δₚ δ₂ δ⊥ → R⊥.⟦ σ ⟧Sᴿ δ⊥) (NS σ)
        {FAₚ = Ip.⟦ A ⟧T} {FA₁ = I₁.⟦ A ⟧T} {FA₂ = I₂.⟦ A ⟧T} {RA⊤ = λ γₚ γ₁ γ⊤ → R⊤.⟦ A ⟧Tᴿ γ⊤} {RAᵣ = λ γ₁ γ₂ γᵣ → Rr.⟦ A ⟧Tᴿ γᵣ} {RA⊥ = λ γₚ γ₂ γ⊥ → R⊥.⟦ A ⟧Tᴿ γ⊥} {NA = NT A} {aₚ = Ip.⟦ a ⟧t} {a₁ = I₁.⟦ a ⟧t} {a₂ = I₂.⟦ a ⟧t} (λ γₚ γ₁ γ⊤ → R⊤.⟦ a ⟧tᴿ γ⊤) (λ γ₁ γ₂ γᵣ → Rr.⟦ a ⟧tᴿ γᵣ) (λ γₚ γ₂ γ⊥ → R⊥.⟦ a ⟧tᴿ γ⊥) (NFl a)
        {FCₚ = Ip.⟦ C ⟧T} {FC₁ = I₁.⟦ C ⟧T} {FC₂ = I₂.⟦ C ⟧T} {RC⊤ = λ ρₚ ρ₁ ρ⊤ → R⊤.⟦ C ⟧Tᴿ ρ⊤} {RCᵣ = λ ρ₁ ρ₂ ρᵣ → Rr.⟦ C ⟧Tᴿ ρᵣ} {RC⊥ = λ ρₚ ρ₂ ρ⊥ → R⊥.⟦ C ⟧Tᴿ ρ⊥} {NC = NT C}
        {FDₚ = Ip.⟦ D ⟧T} {FD₁ = I₁.⟦ D ⟧T} {FD₂ = I₂.⟦ D ⟧T} {RD⊤ = λ γₚ γ₁ γ⊤ → R⊤.⟦ D ⟧Tᴿ γ⊤} {RDᵣ = λ γ₁ γ₂ γᵣ → Rr.⟦ D ⟧Tᴿ γᵣ} {RD⊥ = λ γₚ γ₂ γ⊥ → R⊥.⟦ D ⟧Tᴿ γ⊥} {ND = NT D}
        Ip.⟦ e₀ ⟧≈ I₁.⟦ e₀ ⟧≈ I₂.⟦ e₀ ⟧≈ R⊤.⟦ e₀ ⟧≈ᴿ Rr.⟦ e₀ ⟧≈ᴿ R⊥.⟦ e₀ ⟧≈ᴿ (N≈ e₀)
        {dₚ = Ip.⟦ d ⟧t} {d₁ = I₁.⟦ d ⟧t} {d₂ = I₂.⟦ d ⟧t} (λ γₚ γ₁ γ⊤ → R⊤.⟦ d ⟧tᴿ γ⊤) (λ γ₁ γ₂ γᵣ → Rr.⟦ d ⟧tᴿ γᵣ) (λ γₚ γ₂ γ⊥ → R⊥.⟦ d ⟧tᴿ γ⊥) (NFl d)
        {FAₚ' = Ip.⟦ A' ⟧T} {FA₁' = I₁.⟦ A' ⟧T} {FA₂' = I₂.⟦ A' ⟧T} {RA⊤' = λ γₚ γ₁ γ⊤ → R⊤.⟦ A' ⟧Tᴿ γ⊤} {RAᵣ' = λ γ₁ γ₂ γᵣ → Rr.⟦ A' ⟧Tᴿ γᵣ} {RA⊥' = λ γₚ γ₂ γ⊥ → R⊥.⟦ A' ⟧Tᴿ γ⊥} {NA' = NT A'}
        {aₚ' = Ip.⟦ a' ⟧t} {a₁' = I₁.⟦ a' ⟧t} {a₂' = I₂.⟦ a' ⟧t} {a⊤' = λ γₚ γ₁ γ⊤ → R⊤.⟦ a' ⟧tᴿ γ⊤} {aᵣ' = λ γ₁ γ₂ γᵣ → Rr.⟦ a' ⟧tᴿ γᵣ} {a⊥' = λ γₚ γ₂ γ⊥ → R⊥.⟦ a' ⟧tᴿ γ⊥} {aₙ' = NFl a'}
        {FCₚ' = Ip.⟦ C' ⟧T} {FC₁' = I₁.⟦ C' ⟧T} {FC₂' = I₂.⟦ C' ⟧T} {RC⊤' = λ ρₚ ρ₁ ρ⊤ → R⊤.⟦ C' ⟧Tᴿ ρ⊤} {RCᵣ' = λ ρ₁ ρ₂ ρᵣ → Rr.⟦ C' ⟧Tᴿ ρᵣ} {RC⊥' = λ ρₚ ρ₂ ρ⊥ → R⊥.⟦ C' ⟧Tᴿ ρ⊥} {NC' = NT C'}
        {FDₚ' = Ip.⟦ D' ⟧T} {FD₁' = I₁.⟦ D' ⟧T} {FD₂' = I₂.⟦ D' ⟧T} {RD⊤' = λ γₚ γ₁ γ⊤ → R⊤.⟦ D' ⟧Tᴿ γ⊤} {RDᵣ' = λ γ₁ γ₂ γᵣ → Rr.⟦ D' ⟧Tᴿ γᵣ} {RD⊥' = λ γₚ γ₂ γ⊥ → R⊥.⟦ D' ⟧Tᴿ γ⊥} {ND' = NT D'}
        Ip.⟦ e₀' ⟧≈ I₁.⟦ e₀' ⟧≈ I₂.⟦ e₀' ⟧≈ R⊤.⟦ e₀' ⟧≈ᴿ Rr.⟦ e₀' ⟧≈ᴿ R⊥.⟦ e₀' ⟧≈ᴿ (N≈ e₀')
        {dₚ' = Ip.⟦ d' ⟧t} {d₁' = I₁.⟦ d' ⟧t} {d₂' = I₂.⟦ d' ⟧t} {d⊤' = λ γₚ γ₁ γ⊤ → R⊤.⟦ d' ⟧tᴿ γ⊤} {dᵣ' = λ γ₁ γ₂ γᵣ → Rr.⟦ d' ⟧tᴿ γᵣ} {d⊥' = λ γₚ γ₂ γ⊥ → R⊥.⟦ d' ⟧tᴿ γ⊥} {dₙ' = NFl d'}
        Ip.⟦ eA ⟧≈ I₁.⟦ eA ⟧≈ I₂.⟦ eA ⟧≈ R⊤.⟦ eA ⟧≈ᴿ Rr.⟦ eA ⟧≈ᴿ R⊥.⟦ eA ⟧≈ᴿ (N≈ eA) Ip.⟦ ea ⟧≈t I₁.⟦ ea ⟧≈t I₂.⟦ ea ⟧≈t R⊤.⟦ ea ⟧≈tᴿ Rr.⟦ ea ⟧≈tᴿ R⊥.⟦ ea ⟧≈tᴿ (N≈t ea)
        Ip.⟦ X ⟧≈ I₁.⟦ X ⟧≈ I₂.⟦ X ⟧≈ R⊤.⟦ X ⟧≈ᴿ Rr.⟦ X ⟧≈ᴿ R⊥.⟦ X ⟧≈ᴿ (N≈ X)
        {ι'ₚ = Ip.⟦ σ ∘ (wk ∘ wk) , coe X (vz [ wk ]t) ⟧S} {ι'₁ = I₁.⟦ σ ∘ (wk ∘ wk) , coe X (vz [ wk ]t) ⟧S} {ι'₂ = I₂.⟦ σ ∘ (wk ∘ wk) , coe X (vz [ wk ]t) ⟧S}
        {ι'⊤ = λ ρₚ ρ₁ ρ⊤ → R⊤.⟦ σ ∘ (wk ∘ wk) , coe X (vz [ wk ]t) ⟧Sᴿ ρ⊤} {ι'ᵣ = λ ρ₁ ρ₂ ρᵣ → Rr.⟦ σ ∘ (wk ∘ wk) , coe X (vz [ wk ]t) ⟧Sᴿ ρᵣ}
        {ι'⊥ = λ ρₚ ρ₂ ρ⊥ → R⊥.⟦ σ ∘ (wk ∘ wk) , coe X (vz [ wk ]t) ⟧Sᴿ ρ⊥} {ι'ₙ = NS (σ ∘ (wk ∘ wk) , coe X (vz [ wk ]t))}
        reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ
        Ip.⟦ Y ⟧≈ I₁.⟦ Y ⟧≈ I₂.⟦ Y ⟧≈ R⊤.⟦ Y ⟧≈ᴿ Rr.⟦ Y ⟧≈ᴿ R⊥.⟦ Y ⟧≈ᴿ (N≈ Y)
        {ιₚ = Ip.⟦ (σ ∘ (wk ∘ wk) , coe X (vz [ wk ]t)) , coe Y vz ⟧S} {ι₁ = I₁.⟦ (σ ∘ (wk ∘ wk) , coe X (vz [ wk ]t)) , coe Y vz ⟧S} {ι₂ = I₂.⟦ (σ ∘ (wk ∘ wk) , coe X (vz [ wk ]t)) , coe Y vz ⟧S}
        {ι⊤ = λ ρₚ ρ₁ ρ⊤ → R⊤.⟦ (σ ∘ (wk ∘ wk) , coe X (vz [ wk ]t)) , coe Y vz ⟧Sᴿ ρ⊤} {ιᵣ = λ ρ₁ ρ₂ ρᵣ → Rr.⟦ (σ ∘ (wk ∘ wk) , coe X (vz [ wk ]t)) , coe Y vz ⟧Sᴿ ρᵣ}
        {ι⊥ = λ ρₚ ρ₂ ρ⊥ → R⊥.⟦ (σ ∘ (wk ∘ wk) , coe X (vz [ wk ]t)) , coe Y vz ⟧Sᴿ ρ⊥} {ιₙ = NS ((σ ∘ (wk ∘ wk) , coe X (vz [ wk ]t)) , coe Y vz)}
        reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ
        Ip.⟦ eC ⟧≈ I₁.⟦ eC ⟧≈ I₂.⟦ eC ⟧≈ R⊤.⟦ eC ⟧≈ᴿ Rr.⟦ eC ⟧≈ᴿ R⊥.⟦ eC ⟧≈ᴿ (N≈ eC) Ip.⟦ eD ⟧≈ I₁.⟦ eD ⟧≈ I₂.⟦ eD ⟧≈ R⊤.⟦ eD ⟧≈ᴿ Rr.⟦ eD ⟧≈ᴿ R⊥.⟦ eD ⟧≈ᴿ (N≈ eD) Ip.⟦ ed ⟧≈t I₁.⟦ ed ⟧≈t I₂.⟦ ed ⟧≈t R⊤.⟦ ed ⟧≈tᴿ Rr.⟦ ed ⟧≈tᴿ R⊥.⟦ ed ⟧≈tᴿ (N≈t ed)
        Ip.⟦ JN {e₀ = e₀} {d = d} {e₀' = e₀'} {d' = d'} {σ = σ} eA ea X Y eC eD ed ⟧≈t I₁.⟦ JN {e₀ = e₀} {d = d} {e₀' = e₀'} {d' = d'} {σ = σ} eA ea X Y eC eD ed ⟧≈t I₂.⟦ JN {e₀ = e₀} {d = d} {e₀' = e₀'} {d' = d'} {σ = σ} eA ea X Y eC eD ed ⟧≈t R⊤.⟦ JN {e₀ = e₀} {d = d} {e₀' = e₀'} {d' = d'} {σ = σ} eA ea X Y eC eD ed ⟧≈tᴿ Rr.⟦ JN {e₀ = e₀} {d = d} {e₀' = e₀'} {d' = d'} {σ = σ} eA ea X Y eC eD ed ⟧≈tᴿ R⊥.⟦ JN {e₀ = e₀} {d = d} {e₀' = e₀'} {d' = d'} {σ = σ} eA ea X Y eC eD ed ⟧≈tᴿ
