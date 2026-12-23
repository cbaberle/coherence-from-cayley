{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- The conversion rules for identity types, collected in the form that the
-- outer language gives them.
--
-- ModelConvI O H opens Conversions.Interface.ModelConv O H and gives the
-- model's Id[], IdV[], IdV↑, IdC and reflV≈ at Syntax.Base's shapes:
--
--   Id[]ᴹ′     Conversions.Step21.IdSub,
--   IdV[]ᴹ′    Conversions.Step21.IdVSub,
--   IdV↑ᴹ′     Conversions.Step20.IdV↑,
--   IdCᴹ′      Conversions.Step23.IdCv,
--   reflV≈ᴹ′   Conversions.Step21.reflVEq (at any E);
--
-- RulesI is ModelConv's Rules at these.  Its remaining parameters are the
-- composition with its congruence and naturality, and JN
-- (Conversions.Main).
------------------------------------------------------------------------

module Cayley.Comparison.Model.Conversions.Step34 where

open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ)
open import Cayley.Comparison.Model.Contexts
open import Cayley.Comparison.Model.Terms using (ε ; ext)
open import Cayley.Comparison.Model.SectionMaps using (prod)
open import Cayley.Comparison.Model.Conversions.Relations using (TeqH)
open import Cayley.Comparison.Model.Conversions.Interface using (module ModelConv)
open import Cayley.Comparison.Model.Conversions.Step20 using (IdV↑)
open import Cayley.Comparison.Model.Conversions.Step21 using (IdSub ; IdVSub ; reflVEq)
open import Cayley.Comparison.Model.Conversions.Step23 using (IdCv)

module ModelConvI {K d : ℕᵉ} (O : DTw K (ε K {d})) (H : DTw K (prod K (ext K (ε K) O) (ext K (ε K) O))) where

  open ModelConv O H public

  Id[]ᴹ′ : {Γ Δ : Conᴹ} {A : Tyᴹ Γ} {s t : Tmᴹ Γ A} {σ : Subᴹ Δ Γ}
         → _≈ᴹ_ {Δ} (Idᴹ A s t [ σ ]Tᴹ) (Idᴹ (A [ σ ]Tᴹ) (_[_]tᴹ {A = A} s σ) (_[_]tᴹ {A = A} t σ))
  Id[]ᴹ′ {A = A} {s} {t} {σ} = IdSub K σ A s t

  IdV[]ᴹ′ : {Γ Δ : Conᴹ} {A : Tyᴹ Γ} {a : Tmᴹ Γ A} {σ : Subᴹ Δ (Γ ▷ᴹ A)}
          → _≈ᴹ_ {Δ} (IdVᴹ A a [ σ ]Tᴹ)
                 (Idᴹ (A [ wkᴹ {Γ} {A} ∘ᴹ σ ]Tᴹ) (_[_]tᴹ {A = A} a (wkᴹ {Γ} {A} ∘ᴹ σ))
                      (coeᴹ {Δ} {(A [ wkᴹ {Γ} {A} ]Tᴹ) [ σ ]Tᴹ} {A [ wkᴹ {Γ} {A} ∘ᴹ σ ]Tᴹ}
                            ([∘]ᴹ {A = A} {wkᴹ {Γ} {A}} {σ}) (_[_]tᴹ {A = A [ wkᴹ {Γ} {A} ]Tᴹ} (vzᴹ {Γ} {A}) σ)))
  IdV[]ᴹ′ {A = A} {a} {σ} = IdVSub K A a σ

  IdV↑ᴹ′ : {Γ Δ : Conᴹ} {A : Tyᴹ Γ} {a : Tmᴹ Γ A} {σ : Subᴹ Δ Γ}
         → _≈ᴹ_ {Δ ▷ᴹ (A [ σ ]Tᴹ)} (IdVᴹ A a [ _↑ᴹ {A = A} σ ]Tᴹ) (IdVᴹ (A [ σ ]Tᴹ) (_[_]tᴹ {A = A} a σ))
  IdV↑ᴹ′ {A = A} {a} {σ} = IdV↑ K σ A a

  IdCᴹ′ : {Γ : Conᴹ} {A B : Tyᴹ Γ} {s t : Tmᴹ Γ A} {s' t' : Tmᴹ Γ B} (e : _≈ᴹ_ {Γ} A B)
        → _≈tᴹ_ {Γ} {B} (coeᴹ {Γ} {A} {B} e s) s' → _≈tᴹ_ {Γ} {B} (coeᴹ {Γ} {A} {B} e t) t'
        → _≈ᴹ_ {Γ} (Idᴹ A s t) (Idᴹ B s' t')
  IdCᴹ′ {Γ} {A} {B} e hs ht = IdCv K {Γ = Γ} {A} {B} e hs ht

  reflV≈ᴹ′ : {Γ : Conᴹ} {A : Tyᴹ Γ} {a : Tmᴹ Γ A}
             (E : _≈ᴹ_ {Γ} (Idᴹ A a a)
                           (IdVᴹ A a [ _,ᴹ_ {A = A} (idᴹ {Γ}) (coeᴹ {Γ} {A} {A [ idᴹ {Γ} ]Tᴹ} (sym≈ᴹ ([id]ᴹ {Γ} {A})) a) ]Tᴹ))
           → _≈sᴹ_ (reflVᴹ {Γ} {A} a)
                   (_,ᴹ_ {A = IdVᴹ A a} (_,ᴹ_ {A = A} (idᴹ {Γ}) (coeᴹ {Γ} {A} {A [ idᴹ {Γ} ]Tᴹ} (sym≈ᴹ ([id]ᴹ {Γ} {A})) a))
                         (coeᴹ {Γ} {Idᴹ A a a} {_} E (rflᴹ {Γ} {A} a)))
  reflV≈ᴹ′ {Γ} {A} {a} E = reflVEq K Γ A a E

  -- ModelConv's Rules with the Id group discharged; JN stays a parameter.
  module RulesI
    (comp : {Γ : Conᴹ} (a b c : ObjM Γ) → Tmᴹ Γ (homM b c) → Tmᴹ Γ (homM a b) → Tmᴹ Γ (homM a c))
    (compC : {Γ : Conᴹ} (a b c : ObjM Γ) {s s' : Tmᴹ Γ (homM b c)} {t t' : Tmᴹ Γ (homM a b)}
           → _≈tᴹ_ {Γ} {homM b c} s s' → _≈tᴹ_ {Γ} {homM a b} t t'
           → _≈tᴹ_ {Γ} {homM a c} (comp a b c s t) (comp a b c s' t'))
    (compN : {Δ Γ : Conᴹ} (σ : Subᴹ Δ Γ) (a b c : ObjM Γ) {a' b' c' : ObjM Δ}
             (ha : _≈sᴹ_ {Δ} {𝕆ᴹ} (a [ σ ]oM) a') (hb : _≈sᴹ_ {Δ} {𝕆ᴹ} (b [ σ ]oM) b')
             (hc : _≈sᴹ_ {Δ} {𝕆ᴹ} (c [ σ ]oM) c') (s : Tmᴹ Γ (homM b c)) (t : Tmᴹ Γ (homM a b))
           → TeqH K {Γ = Δ} {homM a c [ σ ]Tᴹ} {homM a' c'} (hom[]ᴹ {a = a} {c} {σ} ha hc)
                  (_[_]tᴹ {A = homM a c} (comp a b c s t) σ)
                  (comp a' b' c'
                        (coeᴹ {Δ} {homM b c [ σ ]Tᴹ} {homM b' c'} (hom[]ᴹ {a = b} {c} {σ} hb hc) (_[_]tᴹ {A = homM b c} s σ))
                        (coeᴹ {Δ} {homM a b [ σ ]Tᴹ} {homM a' b'} (hom[]ᴹ {a = a} {b} {σ} ha hb) (_[_]tᴹ {A = homM a b} t σ))))
    = Rules comp compC compN Id[]ᴹ′ IdV[]ᴹ′ IdV↑ᴹ′ IdCᴹ′ reflV≈ᴹ′
