{-# OPTIONS --two-level --without-K #-}

------------------------------------------------------------------------
-- A translated identity type, translated once more, is an identity type
-- between a value and a transport, over the given path and the path over it.
--
-- This is the shape of the body of each cell in terms of the cell two levels
-- below.
--
--   IdB.𝒞IdT-β : ⟦ 𝒞T (IdTr.IdT T s t ŝ t̂) ⟧T (((δ , q₀) , q̂') , e)
--     ≡ᶠ (ŝ̂ ≡ trJ (P̂ δ s₀ ŝ₀) (symJ e')
--                 (trᵒ … p̂ s₀ (symJ q₀) ŝ₀ (symᵒ … q₀ t̂₀ q̂₀)))
--
-- IdTr.IdT is an identity type whose right side is a transport back along
-- the path variable (IdTr.tπ), which is a J at the inverse of the path
-- variable (IdTr.symπ), itself a J.  So the proof is two more translated
-- J's, as for the composite in K5.Step03: the inverse of a path over a path
-- (symᵒ) and the transport over a path over a path (trᵒ), each a double J
-- (DJ in Evaluation.OuterFunext), opaque, with its congruence.  SymB.𝒞symπ-β
-- and TrB.𝒞tπ-β follow CompB: the translated J at any point (its motive
-- pointwise, by reflexivity: MotEq), then at the point of the substitution
-- (τ, τ') through pairᵛ of Evaluation.Chaining.  IdB assembles them: IdT's
-- body as a syntactic equation in this module's spelling (IdT≡), the
-- translated identity type of any identity type computed (IdG, at
-- variables), and the translated family at the point of s against the clean
-- one (ptEq, by ptSub for the points of translated substituted types).  ŝ
-- and t̂ are given as values ŝ̂, p̂ of the clean family, with their
-- relations to ⟦ 𝒞t ŝ ⟧ and ⟦ 𝒞t t̂ ⟧.
--
-- Spelling: statements name the context as IdTr does
-- (IdTr.Y), and the keys on symπ and tπ take the caller's spelling of
-- the term's type, checked against IdTr's by a second, syntactic key.
------------------------------------------------------------------------

module Cayley.Correctness.K5.Step04 where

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
open import Cayley.Correctness.Evaluation.K4Template using (symJ ; trJ)
open import Cayley.Correctness.Evaluation.Generic
open import Cayley.Correctness.Evaluation.GenericConstructors
open import Cayley.Correctness.Evaluation.OuterFunext
open import Cayley.Correctness.Evaluation.GenericJ
open import Cayley.Correctness.Evaluation.Chaining
open import Cayley.Correctness.K5.Step03

-- The inverse of a path over a path, by double J.
opaque
  symᵒ : {A : Set} (T : A → Set) {s : A} {ŝ : T s} (t : A) (q : s ≡ t) (t̂ : T t) (q̂ : ŝ ≡ trJ T (symJ q) t̂)
       → t̂ ≡ trJ T (symJ (symJ q)) ŝ
  symᵒ T {s} {ŝ} = DJ T ŝ (λ z q t q̂ → t ≡ trJ T (symJ (symJ q)) ŝ) refl

opaque
  unfolding symᵒ
  symᵒ-def : {A : Set} (T : A → Set) {s : A} {ŝ : T s} (t : A) (q : s ≡ t) (t̂ : T t) (q̂ : ŝ ≡ trJ T (symJ q) t̂)
           → DJ T ŝ (λ z q t q̂ → t ≡ trJ T (symJ (symJ q)) ŝ) refl t q t̂ q̂ ≡ᶠ symᵒ T t q t̂ q̂
  symᵒ-def T t q t̂ q̂ = reflᶠ

symᵒ≅ : {A : Set} (T : A → Set) {s : A} {ŝ : T s} {t t' : A} {q : s ≡ t} {q' : s ≡ t'} {t̂ : T t} {t̂' : T t'}
        {q̂ : ŝ ≡ trJ T (symJ q) t̂} {q̂' : ŝ ≡ trJ T (symJ q') t̂'}
      → t ≡ᶠ t' → q ≅ᶠ q' → t̂ ≅ᶠ t̂' → q̂ ≅ᶠ q̂' → symᵒ T t q t̂ q̂ ≅ᶠ symᵒ T t' q' t̂' q̂'
symᵒ≅ T reflᶠ (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) = hᶠ reflᶠ reflᶠ

-- Transport over a path over a path, by double J.
opaque
  trᵒ : {A : Set} (T : A → Set) (P : A → Set) (P̂ : (z : A) → T z → P z → Set) {a : A} {â : T a} {p : P a} (p̂ : P̂ a â p)
        (z : A) (q : a ≡ z) (ẑ : T z) (q̂ : â ≡ trJ T (symJ q) ẑ) → P̂ z ẑ (trJ P q p)
  trᵒ T P P̂ {a} {â} {p} p̂ = DJ T â (λ z q ẑ q̂ → P̂ z ẑ (trJ P q p)) p̂

opaque
  unfolding trᵒ
  trᵒ-def : {A : Set} (T : A → Set) (P : A → Set) (P̂ : (z : A) → T z → P z → Set) {a : A} {â : T a} {p : P a} (p̂ : P̂ a â p)
            (z : A) (q : a ≡ z) (ẑ : T z) (q̂ : â ≡ trJ T (symJ q) ẑ)
          → DJ T â (λ z q ẑ q̂ → P̂ z ẑ (trJ P q p)) p̂ z q ẑ q̂ ≡ᶠ trᵒ T P P̂ p̂ z q ẑ q̂
  trᵒ-def T P P̂ p̂ z q ẑ q̂ = reflᶠ

trᵒ≅ : {A : Set} (T : A → Set) (P : A → Set) (P̂ : (z : A) → T z → P z → Set) {a : A} {â : T a} {p : P a}
       {p̂ p̂' : P̂ a â p} {z z' : A} {q : a ≡ z} {q' : a ≡ z'} {ẑ : T z} {ẑ' : T z'}
       {q̂ : â ≡ trJ T (symJ q) ẑ} {q̂' : â ≡ trJ T (symJ q') ẑ'}
     → p̂ ≡ᶠ p̂' → z ≡ᶠ z' → q ≅ᶠ q' → ẑ ≅ᶠ ẑ' → q̂ ≅ᶠ q̂' → trᵒ T P P̂ p̂ z q ẑ q̂ ≅ᶠ trᵒ T P P̂ p̂' z' q' ẑ' q̂'
trᵒ≅ T P P̂ reflᶠ reflᶠ (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) = hᶠ reflᶠ reflᶠ

-- Congruences with all endpoints free.
ap3≅ : {A : Set} {B C : A → Set} (F : (a : A) → B a → C a → Set) {a a' : A} {b : B a} {b' : B a'} {c : C a} {c' : C a'}
     → a ≡ᶠ a' → b ≅ᶠ b' → c ≅ᶠ c' → F a b c ≡ᶠ F a' b' c'
ap3≅ F reflᶠ (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) = reflᶠ

symJ≅ : {A : Set} {a a' b b' : A} {p : a ≡ b} {p' : a' ≡ b'} → a ≡ᶠ a' → b ≡ᶠ b' → p ≅ᶠ p' → symJ p ≅ᶠ symJ p'
symJ≅ reflᶠ reflᶠ (hᶠ reflᶠ reflᶠ) = hᶠ reflᶠ reflᶠ

trJ≅' : {A : Set} {T T' : A → Set} → T ≡ᶠ T' → {a a' b b' : A} → a ≡ᶠ a' → b ≡ᶠ b' → {p : a ≡ b} {p' : a' ≡ b'} → p ≅ᶠ p'
      → {x : T a} {x' : T' a'} → x ≅ᶠ x' → trJ T p x ≅ᶠ trJ T' p' x'
trJ≅' reflᶠ reflᶠ reflᶠ (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) = hᶠ reflᶠ reflᶠ

module _ {Ob : Set} (H : Ob → Ob → Set) (m : (a b c : Ob) → H b c → H a b → H a c) where

  open Interp H m
  open EvG H m
  open Ev H m using (IdT-β)
  open Chain H m

  -- Evaluation.Chaining.Chain.coeGᵏ, restated here, so that its continuation
  -- states the interpretation in this module's copy of Interp.
  coeGᵏ' : {Γ X : Con} {A B : Ty Γ} {e : A ≈ B} {t : Tm Γ A} {p : Sub X Γ}
           {TA : Ty (X ▷ A [ p ]T)} {TB : Ty (X ▷ B [ p ]T)} {Ê : TA ≈ TB [ cc ([]≈ e) ]T}
           {t̂ : Tm X (TA [ ⟨ t [ p ]t ⟩ ]T)} {U : Ty X} (u : Tm X U)
         → u ≅ᵗ coeG e t p TA TB Ê t̂ → (γ : ⟦ X ⟧C) {Z : Set} {z : Z}
         → ((x : Tm X (TA [ ⟨ t [ p ]t ⟩ ]T)) → x ≡ˢ t̂ → ⟦ x ⟧t γ ≅ᶠ z) → ⟦ u ⟧t γ ≅ᶠ z
  coeGᵏ' {e = e} {t} {p} {TA} {TB} {Ê} {t̂} .(coeG e t p TA TB Ê t̂) reflᵗ γ k = ≅ᶠ-tr (coeG-β e t p TA TB Ê t̂ γ) (k t̂ reflˢ)

  -- A coerced variable, substituted.
  subCoeVz : {Γ Δ : Con} {A : Ty Γ} {B : Ty (Γ ▷ A)} {E : A [ wk ]T ≈ B} {σ : Sub Δ (Γ ▷ A)} {C : Ty Δ}
             (u : Tm Δ C) → u ≅ᵗ (coe E vz [ σ ]t) → (P : ⟦ Δ ⟧C) → ⟦ u ⟧t P ≅ᶠ snd (⟦ σ ⟧S P)
  subCoeVz {E = E} {σ} .(coe E vz [ σ ]t) reflᵗ P = coe≅ᶠ (hap ⟦ E ⟧≈ (⟦ σ ⟧S P)) (snd (⟦ σ ⟧S P))

  snd↑ : {Γ Δ : Con} {A : Ty Γ} (σ : Sub Δ Γ) (P : ⟦ Δ ▷ A [ σ ]T ⟧C) → snd (⟦ _↑ {A = A} σ ⟧S P) ≅ᶠ snd P
  snd↑ σ P = coe≅ᶠ _ (snd P)

  -- The translated inverse of the path variable (IdTr.symπ).
  module SymB {X : Con} {A' : Ty X} (T : Ty (X ▷ A')) (s t : Tm X A')
              (ŝ : Tm X (T [ ⟨ s ⟩ ]T)) (t̂ : Tm X (T [ ⟨ t ⟩ ]T)) where

    Â : (δ : ⟦ 𝒞C X ⟧C) → ⟦ A' ⟧T (⟦ 𝒞p X ⟧S δ) → Set
    Â δ z = ⟦ 𝒞T A' ⟧T (δ , z)

    module M (δ : ⟦ 𝒞C X ⟧C) = JGB H m (PathTo s s) refl≈ (coe (tr≈ (IdC (sym≈ [id]) refl≈t (≅→≈t (≅coe ≅∙ ≅sym ≅[id]))) (sym≈ (PathTo-at wk∘reflV))) (rfl s)) (𝒞p X) (𝒞T A') (𝒞t s) (𝒞T (PathTo s s)) (nat (reflV s)) (N₀ (reflV s)) (𝒞T (PathTo s s [ reflV s ]T)) (𝒞≈ refl≈) (𝒞t (coe (tr≈ (IdC (sym≈ [id]) refl≈t (≅→≈t (≅coe ≅∙ ≅sym ≅[id]))) (sym≈ (PathTo-at wk∘reflV))) (rfl s))) δ

    NM : (δ : ⟦ 𝒞C X ⟧C) (z : ⟦ A' ⟧T (⟦ 𝒞p X ⟧S δ)) (r : ⟦ s ⟧t (⟦ 𝒞p X ⟧S δ) ≡ z) (ẑ : Â δ z)
       → ⟦ 𝒞t s ⟧t δ ≡ trJ (Â δ) (symJ r) ẑ → Set
    NM δ z r ẑ r̂ = ẑ ≡ trJ (Â δ) (symJ (symJ r)) (⟦ 𝒞t s ⟧t δ)

    opaque
      unfolding JGB.Mot JGB.pt

      MotEq : (δ : ⟦ 𝒞C X ⟧C) (z : ⟦ A' ⟧T (⟦ 𝒞p X ⟧S δ)) (r : ⟦ s ⟧t (⟦ 𝒞p X ⟧S δ) ≡ z) (ẑ : Â δ z)
              (r̂ : ⟦ 𝒞t s ⟧t δ ≡ trJ (Â δ) (symJ r) ẑ)
            → M.Mot δ z r ẑ r̂ ≡ᶠ NM δ z r ẑ r̂
      MotEq δ z r ẑ r̂ =
        Id≅ᶠ reflᶠ
             (coeGᵏ (𝒞t {(X ▷ A' ▷ IdV A' s)} (coe [∘] (vz [ wk ]t))) reflᵗ (M.pt δ z r ẑ r̂) λ x e →
                subGᵏ x (≡→≅ᵗ e) (M.pt δ z r ẑ r̂) λ x' e' → vzGᵏ x' (≡→≅ᵗ e') _)
             (trJ≅ (funextᶠ λ x → reflᶠ) reflᶠ
                   (subGᵏ (𝒞t {(X ▷ A' ▷ IdV A' s)} (s [ wk ∘ wk ]t)) reflᵗ (M.pt δ z r ẑ r̂) λ x e → stop x e _))

    base≅ : (δ : ⟦ 𝒞C X ⟧C) → JGK.base₀ (PathTo s s) refl≈ (coe (tr≈ (IdC (sym≈ [id]) refl≈t (≅→≈t (≅coe ≅∙ ≅sym ≅[id]))) (sym≈ (PathTo-at wk∘reflV))) (rfl s)) (𝒞p X) (𝒞T A') (𝒞t s) (𝒞T (PathTo s s)) (nat (reflV s)) (N₀ (reflV s)) (𝒞T (PathTo s s [ reflV s ]T)) (𝒞≈ refl≈) (𝒞t (coe (tr≈ (IdC (sym≈ [id]) refl≈t (≅→≈t (≅coe ≅∙ ≅sym ≅[id]))) (sym≈ (PathTo-at wk∘reflV))) (rfl s))) δ ≅ᶠ refl {x = ⟦ 𝒞t s ⟧t δ}
    base≅ δ = ≅ᶠ-tr (JGK.base₀≅ (PathTo s s) refl≈ (coe (tr≈ (IdC (sym≈ [id]) refl≈t (≅→≈t (≅coe ≅∙ ≅sym ≅[id]))) (sym≈ (PathTo-at wk∘reflV))) (rfl s)) (𝒞p X) (𝒞T A') (𝒞t s) (𝒞T (PathTo s s)) (nat (reflV s)) (N₀ (reflV s)) (𝒞T (PathTo s s [ reflV s ]T)) (𝒞≈ refl≈) (𝒞t (coe (tr≈ (IdC (sym≈ [id]) refl≈t (≅→≈t (≅coe ≅∙ ≅sym ≅[id]))) (sym≈ (PathTo-at wk∘reflV))) (rfl s))) δ)
                    (coeGᵏ (𝒞t (coe (tr≈ (IdC (sym≈ [id]) refl≈t (≅→≈t (≅coe ≅∙ ≅sym ≅[id]))) (sym≈ (PathTo-at wk∘reflV))) (rfl s))) reflᵗ δ λ x₁ e₁ → rflGᵏ x₁ (≡→≅ᵗ e₁) δ λ y e → refl≅ (stop y e δ))

    -- The translated J, at any point.
    JsymA : (x : Tm (𝒞C (X ▷ A' ▷ IdV A' s)) (𝒞T (PathTo s s) [ ⟨ (J (PathTo s s) (coe (tr≈ (IdC (sym≈ [id]) refl≈t (≅→≈t (≅coe ≅∙ ≅sym ≅[id]))) (sym≈ (PathTo-at wk∘reflV))) (rfl s))) [ 𝒞p (X ▷ A' ▷ IdV A' s) ]t ⟩ ]T)) → x ≡ˢ 𝒞t (J (PathTo s s) (coe (tr≈ (IdC (sym≈ [id]) refl≈t (≅→≈t (≅coe ≅∙ ≅sym ≅[id]))) (sym≈ (PathTo-at wk∘reflV))) (rfl s))) → (P : ⟦ 𝒞C (X ▷ A' ▷ IdV A' s) ⟧C)
          → ⟦ x ⟧t P ≅ᶠ symᵒ (Â (fst (fst (fst (fst P))))) (snd (fst (fst (fst P)))) (snd (fst P)) (snd (fst (fst P))) (coeᶠ (IdVT-β (𝒞T A') (s [ 𝒞p X ]t) (𝒞t s) (fst (fst (fst (fst P)))) (snd (fst (fst (fst P)))) (snd (fst (fst P))) (snd (fst P))) (snd P))
    JsymA x e P =
      ≅ᶠ-tr (JGᵏ {C = PathTo s s} {eD = refl≈} {d = (coe (tr≈ (IdC (sym≈ [id]) refl≈t (≅→≈t (≅coe ≅∙ ≅sym ≅[id]))) (sym≈ (PathTo-at wk∘reflV))) (rfl s))} {p = 𝒞p X} {T = 𝒞T A'} {â = 𝒞t s} {C' = 𝒞T (PathTo s s)} {natR = nat (reflV s)} {eN = N₀ (reflV s)} {TD = 𝒞T (PathTo s s [ reflV s ]T)} {ÊD = 𝒞≈ refl≈} {d̂ = 𝒞t (coe (tr≈ (IdC (sym≈ [id]) refl≈t (≅→≈t (≅coe ≅∙ ≅sym ≅[id]))) (sym≈ (PathTo-at wk∘reflV))) (rfl s))} x (≡→≅ᵗ e) P)
            (≅ᶠ-tr (DJ≅ (funextᶠ λ z → funextᶠ λ r → funextᶠ λ t → funextᶠ λ r̂ → MotEq (fst (fst (fst (fst P)))) z r t r̂)
                        (base≅ (fst (fst (fst (fst P))))) reflᶠ (≡→≅ᶠ reflᶠ) (≡→≅ᶠ reflᶠ) (≡→≅ᶠ reflᶠ))
                   (≡→≅ᶠ (symᵒ-def _ _ _ _ _)))

    -- The same, with the point's components related to given values.
    JsymB : (x : Tm (𝒞C (X ▷ A' ▷ IdV A' s)) (𝒞T (PathTo s s) [ ⟨ (J (PathTo s s) (coe (tr≈ (IdC (sym≈ [id]) refl≈t (≅→≈t (≅coe ≅∙ ≅sym ≅[id]))) (sym≈ (PathTo-at wk∘reflV))) (rfl s))) [ 𝒞p (X ▷ A' ▷ IdV A' s) ]t ⟩ ]T)) → x ≡ˢ 𝒞t (J (PathTo s s) (coe (tr≈ (IdC (sym≈ [id]) refl≈t (≅→≈t (≅coe ≅∙ ≅sym ≅[id]))) (sym≈ (PathTo-at wk∘reflV))) (rfl s))) → (P : ⟦ 𝒞C (X ▷ A' ▷ IdV A' s) ⟧C)
          → {z' : ⟦ A' ⟧T (⟦ 𝒞p X ⟧S (fst (fst (fst (fst P)))))} {r' : ⟦ s ⟧t (⟦ 𝒞p X ⟧S (fst (fst (fst (fst P))))) ≡ z'} {t' : Â (fst (fst (fst (fst P)))) z'}
            {r̂' : ⟦ 𝒞t s ⟧t (fst (fst (fst (fst P)))) ≡ trJ (Â (fst (fst (fst (fst P))))) (symJ r') t'}
          → (snd (fst (fst (fst P)))) ≡ᶠ z' → (snd (fst P)) ≅ᶠ r' → (snd (fst (fst P))) ≅ᶠ t' → snd P ≅ᶠ r̂'
          → ⟦ x ⟧t P ≅ᶠ symᵒ (Â (fst (fst (fst (fst P))))) z' r' t' r̂'
    JsymB x e P zh rh th r̂h =
      ≅ᶠ-tr (JsymA x e P) (symᵒ≅ _ zh rh th (≅ᶠ-tr (coe≅ᶠ (IdVT-β (𝒞T A') (s [ 𝒞p X ]t) (𝒞t s) (fst (fst (fst (fst P)))) (snd (fst (fst (fst P)))) (snd (fst (fst P))) (snd (fst P))) (snd P)) r̂h))

    -- At the inverse's point: the path variable, as a substitution.
    Goal : (δ : ⟦ 𝒞C X ⟧C) (q₀ : ⟦ s ⟧t (⟦ 𝒞p X ⟧S δ) ≡ ⟦ t ⟧t (⟦ 𝒞p X ⟧S δ)) (q̂' : ⟦ 𝒞T (Id A' s t) ⟧T (δ , q₀)) → Tm (𝒞C (X ▷ A' ▷ IdV A' s)) (𝒞T (PathTo s s) [ ⟨ (J (PathTo s s) (coe (tr≈ (IdC (sym≈ [id]) refl≈t (≅→≈t (≅coe ≅∙ ≅sym ≅[id]))) (sym≈ (PathTo-at wk∘reflV))) (rfl s))) [ 𝒞p (X ▷ A' ▷ IdV A' s) ]t ⟩ ]T) → ⟦ 𝒞C (X ▷ A' ▷ IdV A' s) ⟧C → SSet₁
    Goal δ q₀ q̂' x P = ⟦ x ⟧t P ≅ᶠ symᵒ (Â δ) (⟦ t ⟧t (⟦ 𝒞p X ⟧S δ)) q₀ (⟦ 𝒞t t ⟧t δ) (coeᶠ (IdT-β (𝒞T A') (s [ 𝒞p X ]t) (t [ 𝒞p X ]t) (𝒞t s) (𝒞t t) δ q₀) q̂')

    inner : (δ : ⟦ 𝒞C X ⟧C) (q₀ : ⟦ s ⟧t (⟦ 𝒞p X ⟧S δ) ≡ ⟦ t ⟧t (⟦ 𝒞p X ⟧S δ)) (q̂' : ⟦ 𝒞T (Id A' s t) ⟧T (δ , q₀)) (x : Tm (𝒞C (X ▷ A' ▷ IdV A' s)) (𝒞T (PathTo s s) [ ⟨ (J (PathTo s s) (coe (tr≈ (IdC (sym≈ [id]) refl≈t (≅→≈t (≅coe ≅∙ ≅sym ≅[id]))) (sym≈ (PathTo-at wk∘reflV))) (rfl s))) [ 𝒞p (X ▷ A' ▷ IdV A' s) ]t ⟩ ]T)) → x ≡ˢ 𝒞t (J (PathTo s s) (coe (tr≈ (IdC (sym≈ [id]) refl≈t (≅→≈t (≅coe ≅∙ ≅sym ≅[id]))) (sym≈ (PathTo-at wk∘reflV))) (rfl s)))
          → (ρ₁ : Sub (𝒞C (IdTr.Y T s t ŝ t̂)) (𝒞C (X ▷ A'))) → ρ₁ ≡ˢ 𝒞S {(IdTr.Y T s t ŝ t̂)} {X ▷ A'} (wk , t [ wk {A = Id A' s t} ]t)
          → (a : ⟦ IdV A' s [ 𝒞p (X ▷ A') ]T ⟧T (⟦ ρ₁ ⟧S ((δ , q₀) , q̂'))) → a ≅ᶠ q₀
          → (â : ⟦ 𝒞T (IdV A' s) ⟧T (⟦ ρ₁ ⟧S ((δ , q₀) , q̂') , a)) → â ≅ᶠ q̂'
          → Goal δ q₀ q̂' x ((⟦ ρ₁ ⟧S ((δ , q₀) , q̂') , a) , â)
    inner δ q₀ q̂' x e .(𝒞S {(IdTr.Y T s t ŝ t̂)} {X ▷ A'} (wk , t [ wk {A = Id A' s t} ]t)) reflˢ a ha â hâ =
      JsymB x e ((⟦ 𝒞S {(IdTr.Y T s t ŝ t̂)} {X ▷ A'} (wk , t [ wk {A = Id A' s t} ]t) ⟧S ((δ , q₀) , q̂') , a) , â)
            (≅→≡ᶠ (SPairG-β₁ (𝒞T A') (𝒞S {IdTr.Y T s t ŝ t̂} {X} wk) (N₀ {IdTr.Y T s t ŝ t̂} {X} wk) (t [ wk {A = Id A' s t} ]t [ 𝒞p (IdTr.Y T s t ŝ t̂) ]t) (𝒞t {IdTr.Y T s t ŝ t̂} (t [ wk ]t)) ((δ , q₀) , q̂')))
            ha
            (≅ᶠ-tr (SPairG-β₂ (𝒞T A') (𝒞S {IdTr.Y T s t ŝ t̂} {X} wk) (N₀ {IdTr.Y T s t ŝ t̂} {X} wk) (t [ wk {A = Id A' s t} ]t [ 𝒞p (IdTr.Y T s t ŝ t̂) ]t) (𝒞t {IdTr.Y T s t ŝ t̂} (t [ wk ]t)) ((δ , q₀) , q̂'))
                   (subGᵏ (𝒞t {IdTr.Y T s t ŝ t̂} (t [ wk ]t)) reflᵗ ((δ , q₀) , q̂') λ y e₁ → stop y e₁ _))
            (≅ᶠ-tr hâ (≅ᶠ-sym (coe≅ᶠ (IdT-β (𝒞T A') (s [ 𝒞p X ]t) (t [ 𝒞p X ]t) (𝒞t s) (𝒞t t) δ q₀) q̂')))

    fin : (δ : ⟦ 𝒞C X ⟧C) (q₀ : ⟦ s ⟧t (⟦ 𝒞p X ⟧S δ) ≡ ⟦ t ⟧t (⟦ 𝒞p X ⟧S δ)) (q̂' : ⟦ 𝒞T (Id A' s t) ⟧T (δ , q₀)) (x : Tm (𝒞C (X ▷ A' ▷ IdV A' s)) (𝒞T (PathTo s s) [ ⟨ (J (PathTo s s) (coe (tr≈ (IdC (sym≈ [id]) refl≈t (≅→≈t (≅coe ≅∙ ≅sym ≅[id]))) (sym≈ (PathTo-at wk∘reflV))) (rfl s))) [ 𝒞p (X ▷ A' ▷ IdV A' s) ]t ⟩ ]T)) → x ≡ˢ 𝒞t (J (PathTo s s) (coe (tr≈ (IdC (sym≈ [id]) refl≈t (≅→≈t (≅coe ≅∙ ≅sym ≅[id]))) (sym≈ (PathTo-at wk∘reflV))) (rfl s)))
        → (ρ' : Sub (𝒞C (IdTr.Y T s t ŝ t̂)) (𝒞C (X ▷ A' ▷ IdV A' s))) → ρ' ≡ˢ 𝒞S (IdTr.τ T s t ŝ t̂) → Goal δ q₀ q̂' x (⟦ ρ' ⟧S ((δ , q₀) , q̂'))
    fin δ q₀ q̂' x e ρ' eρ =
      pairᵛ ρ' eρ ((δ , q₀) , q̂') (Goal δ q₀ q̂' x) λ ρ₁ eρ₁ u₁ eu₁ û₁ eû₁ a ha â hâ →
        inner δ q₀ q̂' x e ρ₁ eρ₁ a (≅ᶠ-tr ha (≅ᶠ-tr (subCoeVz u₁ (≡→≅ᵗ eu₁) ((δ , q₀) , q̂')) (snd↑ {A = Id A' s t} (𝒞p X) (δ , q₀))))
              â (≅ᶠ-tr hâ (coeGᵏ û₁ (≡→≅ᵗ eû₁) ((δ , q₀) , q̂') λ w e₁ → vzGᵏ w (≡→≅ᵗ e₁) ((δ , q₀) , q̂')))

    -- The translated inverse: the inverse of the translated path.
    𝒞symπ-β : {A₀ : Ty (IdTr.Y T s t ŝ t̂)} {sym' : Tm (IdTr.Y T s t ŝ t̂) A₀}
              {U : Ty (𝒞C (IdTr.Y T s t ŝ t̂))} (x : Tm (𝒞C (IdTr.Y T s t ŝ t̂)) U) → x ≅ᵗ 𝒞t sym' → sym' ≅ᵗ IdTr.symπ T s t ŝ t̂ → (δ : ⟦ 𝒞C X ⟧C) (q₀ : ⟦ s ⟧t (⟦ 𝒞p X ⟧S δ) ≡ ⟦ t ⟧t (⟦ 𝒞p X ⟧S δ)) (q̂' : ⟦ 𝒞T (Id A' s t) ⟧T (δ , q₀))
            → ⟦ x ⟧t ((δ , q₀) , q̂') ≅ᶠ symᵒ (Â δ) (⟦ t ⟧t (⟦ 𝒞p X ⟧S δ)) q₀ (⟦ 𝒞t t ⟧t δ) (coeᶠ (IdT-β (𝒞T A') (s [ 𝒞p X ]t) (t [ 𝒞p X ]t) (𝒞t s) (𝒞t t) δ q₀) q̂')
    𝒞symπ-β x e reflᵗ δ q₀ q̂' =
      coeGᵏ x e ((δ , q₀) , q̂') λ x₁ e₁ → subGᵛ x₁ (≡→≅ᵗ e₁) ((δ , q₀) , q̂') λ x' e' ρ' eρ → fin δ q₀ q̂' x' e' ρ' eρ

  -- The interpretation of the inverse (untranslated): symJ.
  opaque
    unfolding lazyᶠ
    symπ-val : {X : Con} {A' : Ty X} (T : Ty (X ▷ A')) (s t : Tm X A') (ŝ : Tm X (T [ ⟨ s ⟩ ]T)) (t̂ : Tm X (T [ ⟨ t ⟩ ]T))
               (P : ⟦ X ▷ Id A' s t ⟧C) → ⟦ IdTr.symπ T s t ŝ t̂ ⟧t P ≅ᶠ symJ (snd P)
    symπ-val T s t ŝ t̂ P = hᶠ reflᶠ reflᶠ

  -- A coercion of a substituted term, peeled.
  subCoe : {Γ Δ : Con} {A B : Ty Γ} {E : A ≈ B} {x : Tm Γ A} {σ : Sub Δ Γ} {C : Ty Δ}
           (u : Tm Δ C) → u ≅ᵗ (coe E x [ σ ]t) → (P : ⟦ Δ ⟧C) → ⟦ u ⟧t P ≅ᶠ ⟦ x ⟧t (⟦ σ ⟧S P)
  subCoe {E = E} {x} {σ} .(coe E x [ σ ]t) reflᵗ P = coe≅ᶠ (hap ⟦ E ⟧≈ (⟦ σ ⟧S P)) (⟦ x ⟧t (⟦ σ ⟧S P))

  -- The translated transport back along the path variable (IdTr.tπ).
  module TrB {X : Con} {A' : Ty X} (T : Ty (X ▷ A')) (s t : Tm X A')
             (ŝ : Tm X (T [ ⟨ s ⟩ ]T)) (t̂ : Tm X (T [ ⟨ t ⟩ ]T)) where

    Â : (δ : ⟦ 𝒞C X ⟧C) → ⟦ A' ⟧T (⟦ 𝒞p X ⟧S δ) → Set
    Â δ z = ⟦ 𝒞T A' ⟧T (δ , z)

    Pδ : (δ : ⟦ 𝒞C X ⟧C) → ⟦ A' ⟧T (⟦ 𝒞p X ⟧S δ) → Set
    Pδ δ w = ⟦ T ⟧T (⟦ 𝒞p X ⟧S δ , w)

    P̂ : (δ : ⟦ 𝒞C X ⟧C) (z : ⟦ A' ⟧T (⟦ 𝒞p X ⟧S δ)) → Â δ z → Pδ δ z → Set
    P̂ δ z ẑ y = ⟦ 𝒞T T ⟧T (((δ , z) , ẑ) , y)

    module M (δ : ⟦ 𝒞C X ⟧C) = JGB H m {Γ = X} {X = 𝒞C X} {A = A'} {a = t} (T [ wk ]T) refl≈ (coe (sym≈ (tr≈ [∘] ([≈s] wk∘reflV))) t̂) (𝒞p X) (𝒞T A') (𝒞t t) (𝒞T (T [ wk ]T)) (nat (reflV t)) (N₀ (reflV t)) (𝒞T (T [ wk ]T [ reflV t ]T)) (𝒞≈ refl≈) (𝒞t (coe (sym≈ (tr≈ [∘] ([≈s] wk∘reflV))) t̂)) δ

    NM : (δ : ⟦ 𝒞C X ⟧C) (z : ⟦ A' ⟧T (⟦ 𝒞p X ⟧S δ)) (r : ⟦ t ⟧t (⟦ 𝒞p X ⟧S δ) ≡ z) (ẑ : Â δ z)
       → ⟦ 𝒞t t ⟧t δ ≡ trJ (Â δ) (symJ r) ẑ → Set
    NM δ z r ẑ r̂ = P̂ δ z ẑ (trJ (Pδ δ) r (⟦ t̂ ⟧t (⟦ 𝒞p X ⟧S δ)))

    opaque
      unfolding JGB.Mot JGB.pt

      MotEq : (δ : ⟦ 𝒞C X ⟧C) (z : ⟦ A' ⟧T (⟦ 𝒞p X ⟧S δ)) (r : ⟦ t ⟧t (⟦ 𝒞p X ⟧S δ) ≡ z) (ẑ : Â δ z)
              (r̂ : ⟦ 𝒞t t ⟧t δ ≡ trJ (Â δ) (symJ r) ẑ)
            → M.Mot δ z r ẑ r̂ ≡ᶠ NM δ z r ẑ r̂
      MotEq δ z r ẑ r̂ = reflᶠ

    base≅ : (δ : ⟦ 𝒞C X ⟧C) → JGK.base₀ {Γ = X} {X = 𝒞C X} {A = A'} {a = t} (T [ wk ]T) refl≈ (coe (sym≈ (tr≈ [∘] ([≈s] wk∘reflV))) t̂) (𝒞p X) (𝒞T A') (𝒞t t) (𝒞T (T [ wk ]T)) (nat (reflV t)) (N₀ (reflV t)) (𝒞T (T [ wk ]T [ reflV t ]T)) (𝒞≈ refl≈) (𝒞t (coe (sym≈ (tr≈ [∘] ([≈s] wk∘reflV))) t̂)) δ ≅ᶠ ⟦ 𝒞t t̂ ⟧t δ
    base≅ δ = ≅ᶠ-tr (JGK.base₀≅ {Γ = X} {X = 𝒞C X} {A = A'} {a = t} (T [ wk ]T) refl≈ (coe (sym≈ (tr≈ [∘] ([≈s] wk∘reflV))) t̂) (𝒞p X) (𝒞T A') (𝒞t t) (𝒞T (T [ wk ]T)) (nat (reflV t)) (N₀ (reflV t)) (𝒞T (T [ wk ]T [ reflV t ]T)) (𝒞≈ refl≈) (𝒞t (coe (sym≈ (tr≈ [∘] ([≈s] wk∘reflV))) t̂)) δ) (coeGᵏ (𝒞t (coe (sym≈ (tr≈ [∘] ([≈s] wk∘reflV))) t̂)) reflᵗ δ λ x₁ e₁ → stop x₁ e₁ δ)

    -- The translated J, at any point, with its base given as a value of
    -- the clean family.
    JtrA : (x : Tm (𝒞C (X ▷ A' ▷ IdV A' t)) (𝒞T (T [ wk ]T) [ ⟨ (J (T [ wk ]T) (coe (sym≈ (tr≈ [∘] ([≈s] wk∘reflV))) t̂)) [ 𝒞p (X ▷ A' ▷ IdV A' t) ]t ⟩ ]T)) → x ≡ˢ 𝒞t (J (T [ wk ]T) (coe (sym≈ (tr≈ [∘] ([≈s] wk∘reflV))) t̂)) → (P : ⟦ 𝒞C (X ▷ A' ▷ IdV A' t) ⟧C)
           {p̂ : P̂ (fst (fst (fst (fst P)))) (⟦ t ⟧t (⟦ 𝒞p X ⟧S (fst (fst (fst (fst P)))))) (⟦ 𝒞t t ⟧t (fst (fst (fst (fst P))))) (⟦ t̂ ⟧t (⟦ 𝒞p X ⟧S (fst (fst (fst (fst P))))))} → p̂ ≅ᶠ ⟦ 𝒞t t̂ ⟧t (fst (fst (fst (fst P))))
         → ⟦ x ⟧t P ≅ᶠ trᵒ (Â (fst (fst (fst (fst P))))) (Pδ (fst (fst (fst (fst P))))) (P̂ (fst (fst (fst (fst P))))) p̂ (snd (fst (fst (fst P)))) (snd (fst P)) (snd (fst (fst P))) (coeᶠ (IdVT-β (𝒞T A') (t [ 𝒞p X ]t) (𝒞t t) (fst (fst (fst (fst P)))) (snd (fst (fst (fst P)))) (snd (fst (fst P))) (snd (fst P))) (snd P))
    JtrA x e P hp =
      ≅ᶠ-tr (JGᵏ {C = T [ wk ]T} {eD = refl≈} {d = (coe (sym≈ (tr≈ [∘] ([≈s] wk∘reflV))) t̂)} {p = 𝒞p X} {T = 𝒞T A'} {â = 𝒞t t} {C' = 𝒞T (T [ wk ]T)} {natR = nat (reflV t)} {eN = N₀ (reflV t)} {TD = 𝒞T (T [ wk ]T [ reflV t ]T)} {ÊD = 𝒞≈ refl≈} {d̂ = 𝒞t (coe (sym≈ (tr≈ [∘] ([≈s] wk∘reflV))) t̂)} x (≡→≅ᵗ e) P)
            (≅ᶠ-tr (DJ≅ (funextᶠ λ z → funextᶠ λ r → funextᶠ λ ẑ → funextᶠ λ r̂ → MotEq (fst (fst (fst (fst P)))) z r ẑ r̂)
                        (≅ᶠ-tr (base≅ (fst (fst (fst (fst P))))) (≅ᶠ-sym hp)) reflᶠ (≡→≅ᶠ reflᶠ) (≡→≅ᶠ reflᶠ) (≡→≅ᶠ reflᶠ))
                   (≡→≅ᶠ (trᵒ-def _ _ _ _ _ _ _ _)))

    -- The same, with the point's components related to given values.
    JtrB : (x : Tm (𝒞C (X ▷ A' ▷ IdV A' t)) (𝒞T (T [ wk ]T) [ ⟨ (J (T [ wk ]T) (coe (sym≈ (tr≈ [∘] ([≈s] wk∘reflV))) t̂)) [ 𝒞p (X ▷ A' ▷ IdV A' t) ]t ⟩ ]T)) → x ≡ˢ 𝒞t (J (T [ wk ]T) (coe (sym≈ (tr≈ [∘] ([≈s] wk∘reflV))) t̂)) → (P : ⟦ 𝒞C (X ▷ A' ▷ IdV A' t) ⟧C)
           {p̂ : P̂ (fst (fst (fst (fst P)))) (⟦ t ⟧t (⟦ 𝒞p X ⟧S (fst (fst (fst (fst P)))))) (⟦ 𝒞t t ⟧t (fst (fst (fst (fst P))))) (⟦ t̂ ⟧t (⟦ 𝒞p X ⟧S (fst (fst (fst (fst P))))))} → p̂ ≅ᶠ ⟦ 𝒞t t̂ ⟧t (fst (fst (fst (fst P))))
         → {z' : ⟦ A' ⟧T (⟦ 𝒞p X ⟧S (fst (fst (fst (fst P)))))} {r' : ⟦ t ⟧t (⟦ 𝒞p X ⟧S (fst (fst (fst (fst P))))) ≡ z'} {t' : Â (fst (fst (fst (fst P)))) z'}
           {r̂' : ⟦ 𝒞t t ⟧t (fst (fst (fst (fst P)))) ≡ trJ (Â (fst (fst (fst (fst P))))) (symJ r') t'}
         → (snd (fst (fst (fst P)))) ≡ᶠ z' → (snd (fst P)) ≅ᶠ r' → (snd (fst (fst P))) ≅ᶠ t' → snd P ≅ᶠ r̂'
         → ⟦ x ⟧t P ≅ᶠ trᵒ (Â (fst (fst (fst (fst P))))) (Pδ (fst (fst (fst (fst P))))) (P̂ (fst (fst (fst (fst P))))) p̂ z' r' t' r̂'
    JtrB x e P hp zh rh th r̂h =
      ≅ᶠ-tr (JtrA x e P hp) (trᵒ≅ _ _ _ reflᶠ zh rh th (≅ᶠ-tr (coe≅ᶠ (IdVT-β (𝒞T A') (t [ 𝒞p X ]t) (𝒞t t) (fst (fst (fst (fst P)))) (snd (fst (fst (fst P)))) (snd (fst (fst P))) (snd (fst P))) (snd P)) r̂h))

    Goal : (δ : ⟦ 𝒞C X ⟧C) (q₀ : ⟦ s ⟧t (⟦ 𝒞p X ⟧S δ) ≡ ⟦ t ⟧t (⟦ 𝒞p X ⟧S δ)) (q̂' : ⟦ 𝒞T (Id A' s t) ⟧T (δ , q₀)) {p̂ : P̂ δ (⟦ t ⟧t (⟦ 𝒞p X ⟧S δ)) (⟦ 𝒞t t ⟧t δ) (⟦ t̂ ⟧t (⟦ 𝒞p X ⟧S δ))}
         → Tm (𝒞C (X ▷ A' ▷ IdV A' t)) (𝒞T (T [ wk ]T) [ ⟨ (J (T [ wk ]T) (coe (sym≈ (tr≈ [∘] ([≈s] wk∘reflV))) t̂)) [ 𝒞p (X ▷ A' ▷ IdV A' t) ]t ⟩ ]T) → ⟦ 𝒞C (X ▷ A' ▷ IdV A' t) ⟧C → SSet₁
    Goal δ q₀ q̂' {p̂} x P = ⟦ x ⟧t P ≅ᶠ trᵒ (Â δ) (Pδ δ) (P̂ δ) p̂ (⟦ s ⟧t (⟦ 𝒞p X ⟧S δ)) (symJ q₀) (⟦ 𝒞t s ⟧t δ) (symᵒ (Â δ) (⟦ t ⟧t (⟦ 𝒞p X ⟧S δ)) q₀ (⟦ 𝒞t t ⟧t δ) (coeᶠ (IdT-β (𝒞T A') (s [ 𝒞p X ]t) (t [ 𝒞p X ]t) (𝒞t s) (𝒞t t) δ q₀) q̂'))

    inner : (δ : ⟦ 𝒞C X ⟧C) (q₀ : ⟦ s ⟧t (⟦ 𝒞p X ⟧S δ) ≡ ⟦ t ⟧t (⟦ 𝒞p X ⟧S δ)) (q̂' : ⟦ 𝒞T (Id A' s t) ⟧T (δ , q₀)) → {p̂ : P̂ δ (⟦ t ⟧t (⟦ 𝒞p X ⟧S δ)) (⟦ 𝒞t t ⟧t δ) (⟦ t̂ ⟧t (⟦ 𝒞p X ⟧S δ))} → p̂ ≅ᶠ ⟦ 𝒞t t̂ ⟧t δ → (x : Tm (𝒞C (X ▷ A' ▷ IdV A' t)) (𝒞T (T [ wk ]T) [ ⟨ (J (T [ wk ]T) (coe (sym≈ (tr≈ [∘] ([≈s] wk∘reflV))) t̂)) [ 𝒞p (X ▷ A' ▷ IdV A' t) ]t ⟩ ]T)) → x ≡ˢ 𝒞t (J (T [ wk ]T) (coe (sym≈ (tr≈ [∘] ([≈s] wk∘reflV))) t̂))
          → (ρ₁ : Sub (𝒞C (IdTr.Y T s t ŝ t̂)) (𝒞C (X ▷ A'))) → ρ₁ ≡ˢ 𝒞S {(IdTr.Y T s t ŝ t̂)} {X ▷ A'} (wk , s [ wk {A = Id A' s t} ]t)
          → (a : ⟦ IdV A' t [ 𝒞p (X ▷ A') ]T ⟧T (⟦ ρ₁ ⟧S ((δ , q₀) , q̂'))) → a ≅ᶠ symJ q₀
          → (â : ⟦ 𝒞T (IdV A' t) ⟧T (⟦ ρ₁ ⟧S ((δ , q₀) , q̂') , a)) → â ≅ᶠ (symᵒ (Â δ) (⟦ t ⟧t (⟦ 𝒞p X ⟧S δ)) q₀ (⟦ 𝒞t t ⟧t δ) (coeᶠ (IdT-β (𝒞T A') (s [ 𝒞p X ]t) (t [ 𝒞p X ]t) (𝒞t s) (𝒞t t) δ q₀) q̂'))
          → Goal δ q₀ q̂' {p̂} x ((⟦ ρ₁ ⟧S ((δ , q₀) , q̂') , a) , â)
    inner δ q₀ q̂' {p̂} hp x e .(𝒞S {(IdTr.Y T s t ŝ t̂)} {X ▷ A'} (wk , s [ wk {A = Id A' s t} ]t)) reflˢ a ha â hâ =
      JtrB x e ((⟦ 𝒞S {(IdTr.Y T s t ŝ t̂)} {X ▷ A'} (wk , s [ wk {A = Id A' s t} ]t) ⟧S ((δ , q₀) , q̂') , a) , â) hp
           (≅→≡ᶠ (SPairG-β₁ (𝒞T A') (𝒞S {IdTr.Y T s t ŝ t̂} {X} wk) (N₀ {IdTr.Y T s t ŝ t̂} {X} wk) (s [ wk {A = Id A' s t} ]t [ 𝒞p (IdTr.Y T s t ŝ t̂) ]t) (𝒞t {IdTr.Y T s t ŝ t̂} (s [ wk ]t)) ((δ , q₀) , q̂')))
           ha
           (≅ᶠ-tr (SPairG-β₂ (𝒞T A') (𝒞S {IdTr.Y T s t ŝ t̂} {X} wk) (N₀ {IdTr.Y T s t ŝ t̂} {X} wk) (s [ wk {A = Id A' s t} ]t [ 𝒞p (IdTr.Y T s t ŝ t̂) ]t) (𝒞t {IdTr.Y T s t ŝ t̂} (s [ wk ]t)) ((δ , q₀) , q̂'))
                  (subGᵏ (𝒞t {IdTr.Y T s t ŝ t̂} (s [ wk ]t)) reflᵗ ((δ , q₀) , q̂') λ y e₁ → stop y e₁ _))
           hâ

    fin : (δ : ⟦ 𝒞C X ⟧C) (q₀ : ⟦ s ⟧t (⟦ 𝒞p X ⟧S δ) ≡ ⟦ t ⟧t (⟦ 𝒞p X ⟧S δ)) (q̂' : ⟦ 𝒞T (Id A' s t) ⟧T (δ , q₀)) → {p̂ : P̂ δ (⟦ t ⟧t (⟦ 𝒞p X ⟧S δ)) (⟦ 𝒞t t ⟧t δ) (⟦ t̂ ⟧t (⟦ 𝒞p X ⟧S δ))} → p̂ ≅ᶠ ⟦ 𝒞t t̂ ⟧t δ → (x : Tm (𝒞C (X ▷ A' ▷ IdV A' t)) (𝒞T (T [ wk ]T) [ ⟨ (J (T [ wk ]T) (coe (sym≈ (tr≈ [∘] ([≈s] wk∘reflV))) t̂)) [ 𝒞p (X ▷ A' ▷ IdV A' t) ]t ⟩ ]T)) → x ≡ˢ 𝒞t (J (T [ wk ]T) (coe (sym≈ (tr≈ [∘] ([≈s] wk∘reflV))) t̂))
        → (ρ' : Sub (𝒞C (IdTr.Y T s t ŝ t̂)) (𝒞C (X ▷ A' ▷ IdV A' t))) → ρ' ≡ˢ 𝒞S (IdTr.τ' T s t ŝ t̂) → Goal δ q₀ q̂' {p̂} x (⟦ ρ' ⟧S ((δ , q₀) , q̂'))
    fin δ q₀ q̂' {p̂} hp x e ρ' eρ =
      pairᵛ ρ' eρ ((δ , q₀) , q̂') (Goal δ q₀ q̂' {p̂} x) λ ρ₁ eρ₁ u₁ eu₁ û₁ eû₁ a ha â hâ →
        inner δ q₀ q̂' hp x e ρ₁ eρ₁
              a (≅ᶠ-tr ha (≅ᶠ-tr (subCoe u₁ (≡→≅ᵗ eu₁) ((δ , q₀) , q̂'))
                                 (≅ᶠ-tr (symπ-val T s t ŝ t̂ (⟦ 𝒞p (IdTr.Y T s t ŝ t̂) ⟧S ((δ , q₀) , q̂')))
                                        (≡→≅ᶠ (apᶠ symJ (≅→≡ᶠ (snd↑ {A = Id A' s t} (𝒞p X) (δ , q₀))))))))
              â (≅ᶠ-tr hâ (coeGᵏ' û₁ (≡→≅ᵗ eû₁) ((δ , q₀) , q̂') λ w e₁ → SymB.𝒞symπ-β T s t ŝ t̂ w (≡→≅ᵗ e₁) reflᵗ δ q₀ q̂'))

    -- The translated transport: the transport over the translated
    -- inverse.
    𝒞tπ-β : {A₀ : Ty (IdTr.Y T s t ŝ t̂)} {tπ' : Tm (IdTr.Y T s t ŝ t̂) A₀}
            {U : Ty (𝒞C (IdTr.Y T s t ŝ t̂))} (x : Tm (𝒞C (IdTr.Y T s t ŝ t̂)) U) → x ≅ᵗ 𝒞t tπ' → tπ' ≅ᵗ IdTr.tπ T s t ŝ t̂ → (δ : ⟦ 𝒞C X ⟧C) (q₀ : ⟦ s ⟧t (⟦ 𝒞p X ⟧S δ) ≡ ⟦ t ⟧t (⟦ 𝒞p X ⟧S δ)) (q̂' : ⟦ 𝒞T (Id A' s t) ⟧T (δ , q₀)) → {p̂ : P̂ δ (⟦ t ⟧t (⟦ 𝒞p X ⟧S δ)) (⟦ 𝒞t t ⟧t δ) (⟦ t̂ ⟧t (⟦ 𝒞p X ⟧S δ))} → p̂ ≅ᶠ ⟦ 𝒞t t̂ ⟧t δ
          → ⟦ x ⟧t ((δ , q₀) , q̂') ≅ᶠ trᵒ (Â δ) (Pδ δ) (P̂ δ) p̂ (⟦ s ⟧t (⟦ 𝒞p X ⟧S δ)) (symJ q₀) (⟦ 𝒞t s ⟧t δ) (symᵒ (Â δ) (⟦ t ⟧t (⟦ 𝒞p X ⟧S δ)) q₀ (⟦ 𝒞t t ⟧t δ) (coeᶠ (IdT-β (𝒞T A') (s [ 𝒞p X ]t) (t [ 𝒞p X ]t) (𝒞t s) (𝒞t t) δ q₀) q̂'))
    𝒞tπ-β x e reflᵗ δ q₀ q̂' hp =
      coeGᵏ x e ((δ , q₀) , q̂') λ x₁ e₁ → subGᵛ x₁ (≡→≅ᵗ e₁) ((δ , q₀) , q̂') λ x' e' ρ' eρ → fin δ q₀ q̂' hp x' e' ρ' eρ

  -- The untranslated transport (as symπ-val).
  opaque
    unfolding lazyᶠ
    tπ-val : {X : Con} {A' : Ty X} (T : Ty (X ▷ A')) (s t : Tm X A') (ŝ : Tm X (T [ ⟨ s ⟩ ]T)) (t̂ : Tm X (T [ ⟨ t ⟩ ]T))
             (P : ⟦ X ▷ Id A' s t ⟧C) → ⟦ IdTr.tπ T s t ŝ t̂ ⟧t P ≡ᶠ trJ (λ z → ⟦ T ⟧T (fst P , z)) (symJ (snd P)) (⟦ t̂ ⟧t (fst P))
    tπ-val T s t ŝ t̂ P = reflᶠ

  -- The last component of the point at which a translated substituted
  -- type is read (Translation.Translation's 𝒞T clause for _[_]T).
  ptSub : {Γ Δ : Con} {A : Ty Γ} (σ : Sub Δ Γ) (P : ⟦ 𝒞C Δ ⟧C) (z : ⟦ A [ σ ]T [ 𝒞p Δ ]T ⟧T P)
        → snd (⟦ _↑ {A = A [ 𝒞p Γ ]T} (𝒞S σ) ∘ (wk {A = A [ σ ]T [ 𝒞p Δ ]T} , coe ([]≈ (N₀ σ {A = A})) vz) ⟧S (P , z)) ≅ᶠ z
  ptSub {Γ} {Δ} {A} σ P z =
    ≅ᶠ-tr (snd↑ {A = A [ 𝒞p Γ ]T} (𝒞S σ) (P , ⟦ coe ([]≈ {σ = wk {A = A [ σ ]T [ 𝒞p Δ ]T}} (N₀ σ {A = A})) vz ⟧t (P , z)))
          (coe≅ᶠ (hap ⟦ []≈ {σ = wk {A = A [ σ ]T [ 𝒞p Δ ]T}} (N₀ σ {A = A}) ⟧≈ (P , z)) z)

  -- The translated identity type of any identity type, computed
  -- (generic: IdTr.IdT and lazyᶠ unfolded, at variables).
  opaque
    unfolding IdTr.IdT lazyᶠ
    IdG : {Y : Con} {C : Ty Y} {u v : Tm Y C} (P : ⟦ 𝒞C Y ⟧C) (e : ⟦ Id C u v [ 𝒞p Y ]T ⟧T P)
        → ⟦ 𝒞T (Id C u v) ⟧T (P , e) ≡ᶠ (⟦ 𝒞t u ⟧t P ≡ trJ (λ z → ⟦ 𝒞T C ⟧T (P , z)) (symJ e) (⟦ 𝒞t v ⟧t P))
    IdG P e = reflᶠ

  -- Along a syntactic equation of types.
  castˢ : {Y : Con} {A B : Ty Y} → A ≡ˢ B → (P : ⟦ 𝒞C Y ⟧C) → ⟦ A [ 𝒞p Y ]T ⟧T P → ⟦ B [ 𝒞p Y ]T ⟧T P
  castˢ reflˢ P e = e

  cast≅ : {Y : Con} {A B : Ty Y} (eq : A ≡ˢ B) (P : ⟦ 𝒞C Y ⟧C) (e : ⟦ A [ 𝒞p Y ]T ⟧T P) → castˢ eq P e ≅ᶠ e
  cast≅ reflˢ P e = hᶠ reflᶠ reflᶠ

  TyCast : {Y : Con} {A B : Ty Y} (eq : A ≡ˢ B) (P : ⟦ 𝒞C Y ⟧C) (e : ⟦ A [ 𝒞p Y ]T ⟧T P)
         → ⟦ 𝒞T A ⟧T (P , e) ≡ᶠ ⟦ 𝒞T B ⟧T (P , castˢ eq P e)
  TyCast reflˢ P e = reflᶠ

  -- The translated identity type, translated.
  module IdB {X : Con} {A' : Ty X} (T : Ty (X ▷ A')) (s t : Tm X A')
             (ŝ : Tm X (T [ ⟨ s ⟩ ]T)) (t̂ : Tm X (T [ ⟨ t ⟩ ]T)) where

    -- IdT's body, in the spelling of the statements below.
    opaque
      unfolding IdTr.IdT
      IdT≡ : IdTr.IdT T s t ŝ t̂ ≡ˢ Id {(IdTr.Y T s t ŝ t̂)} (T [ ⟨ s ⟩ ]T [ wk ]T) (ŝ [ wk ]t) (IdTr.tπ T s t ŝ t̂)
      IdT≡ = reflˢ

    -- The translated family at the point of s, against the clean one.
    ptEq : (δ : ⟦ 𝒞C X ⟧C) (q₀ : ⟦ s ⟧t (⟦ 𝒞p X ⟧S δ) ≡ ⟦ t ⟧t (⟦ 𝒞p X ⟧S δ)) (q̂' : ⟦ 𝒞T (Id A' s t) ⟧T (δ , q₀)) (z : ⟦_⟧T {IdTr.Y T s t ŝ t̂} (T [ ⟨ s ⟩ ]T [ wk ]T) (⟦ 𝒞p (IdTr.Y T s t ŝ t̂) ⟧S ((δ , q₀) , q̂')))
         → ⟦ 𝒞T {IdTr.Y T s t ŝ t̂} (T [ ⟨ s ⟩ ]T [ wk ]T) ⟧T (((δ , q₀) , q̂') , z) ≡ᶠ TrB.P̂ T s t ŝ t̂ δ (⟦ s ⟧t (⟦ 𝒞p X ⟧S δ)) (⟦ 𝒞t s ⟧t δ) z
    ptEq δ q₀ q̂' z =
      ap3≅ (λ a b c → ⟦ 𝒞T T ⟧T (((δ , a) , b) , c))
           (≅→≡ᶠ (≅ᶠ-tr (SPairG-β₁ (𝒞T A') (𝒞S id) (N₀ id) (coe (sym≈ [id]) s [ 𝒞p X ]t) (𝒞t (coe (sym≈ [id]) s)) δ)
                        (subCoe (coe (sym≈ [id]) s [ 𝒞p X ]t) reflᵗ δ)))
           (≅ᶠ-tr (SPairG-β₂ (𝒞T A') (𝒞S id) (N₀ id) (coe (sym≈ [id]) s [ 𝒞p X ]t) (𝒞t (coe (sym≈ [id]) s)) δ)
                  (coeGᵏ (𝒞t (coe (sym≈ [id]) s)) reflᵗ δ λ x e → stop x e δ))
           (≅ᶠ-tr (ptSub {A = T} ⟨ s ⟩ δ _) (ptSub {X} {IdTr.Y T s t ŝ t̂} {T [ ⟨ s ⟩ ]T} wk ((δ , q₀) , q̂') z))

    -- The translated identity type of IdTr, at a point: the translated
    -- ŝ against the transport over the translated inverse of the
    -- translated t̂, with ŝ and t̂ given as values of the clean family.
    𝒞IdT-β : (δ : ⟦ 𝒞C X ⟧C) (q₀ : ⟦ s ⟧t (⟦ 𝒞p X ⟧S δ) ≡ ⟦ t ⟧t (⟦ 𝒞p X ⟧S δ)) (q̂' : ⟦ 𝒞T (Id A' s t) ⟧T (δ , q₀)) (e : ⟦ IdTr.IdT T s t ŝ t̂ ⟧T (⟦ 𝒞p (IdTr.Y T s t ŝ t̂) ⟧S ((δ , q₀) , q̂')))
             {ŝ̂ : TrB.P̂ T s t ŝ t̂ δ (⟦ s ⟧t (⟦ 𝒞p X ⟧S δ)) (⟦ 𝒞t s ⟧t δ) (⟦ ŝ ⟧t (⟦ 𝒞p X ⟧S δ))} → ŝ̂ ≅ᶠ ⟦ 𝒞t ŝ ⟧t δ →
             {p̂ : TrB.P̂ T s t ŝ t̂ δ (⟦ t ⟧t (⟦ 𝒞p X ⟧S δ)) (⟦ 𝒞t t ⟧t δ) (⟦ t̂ ⟧t (⟦ 𝒞p X ⟧S δ))} → p̂ ≅ᶠ ⟦ 𝒞t t̂ ⟧t δ
           → ⟦ 𝒞T (IdTr.IdT T s t ŝ t̂) ⟧T (((δ , q₀) , q̂') , e)
             ≡ᶠ (ŝ̂ ≡ trJ (TrB.P̂ T s t ŝ t̂ δ (⟦ s ⟧t (⟦ 𝒞p X ⟧S δ)) (⟦ 𝒞t s ⟧t δ)) (symJ (coeᶠ (IdT-β T s t ŝ t̂ (⟦ 𝒞p X ⟧S δ) q₀) e)) (trᵒ (TrB.Â T s t ŝ t̂ δ) (TrB.Pδ T s t ŝ t̂ δ) (TrB.P̂ T s t ŝ t̂ δ) p̂ (⟦ s ⟧t (⟦ 𝒞p X ⟧S δ)) (symJ q₀) (⟦ 𝒞t s ⟧t δ) (symᵒ (TrB.Â T s t ŝ t̂ δ) (⟦ t ⟧t (⟦ 𝒞p X ⟧S δ)) q₀ (⟦ 𝒞t t ⟧t δ) (coeᶠ (IdT-β (𝒞T A') (s [ 𝒞p X ]t) (t [ 𝒞p X ]t) (𝒞t s) (𝒞t t) δ q₀) q̂'))))
    𝒞IdT-β δ q₀ q̂' e hŝ hp =
      trᶠ (TyCast IdT≡ ((δ , q₀) , q̂') e)
          (trᶠ (IdG ((δ , q₀) , q̂') (castˢ IdT≡ ((δ , q₀) , q̂') e))
               (Id≅ᶠ (ptEq δ q₀ q̂' _)
                     (≅ᶠ-tr (subGᵏ (𝒞t {(IdTr.Y T s t ŝ t̂)} (ŝ [ wk ]t)) reflᵗ ((δ , q₀) , q̂') λ y e₁ → stop y e₁ _) (≅ᶠ-sym hŝ))
                     (trJ≅' (funextᶠ λ z → ptEq δ q₀ q̂' z) (tπ-val T s t ŝ t̂ (⟦ 𝒞p (IdTr.Y T s t ŝ t̂) ⟧S ((δ , q₀) , q̂'))) reflᶠ
                            (symJ≅ reflᶠ (tπ-val T s t ŝ t̂ (⟦ 𝒞p (IdTr.Y T s t ŝ t̂) ⟧S ((δ , q₀) , q̂')))
                                   (≅ᶠ-tr (cast≅ IdT≡ ((δ , q₀) , q̂') e)
                                          (≅ᶠ-sym (coe≅ᶠ (IdT-β T s t ŝ t̂ (⟦ 𝒞p X ⟧S δ) q₀) e))))
                            (TrB.𝒞tπ-β T s t ŝ t̂ (𝒞t (IdTr.tπ T s t ŝ t̂)) reflᵗ reflᵗ δ q₀ q̂' hp))))
