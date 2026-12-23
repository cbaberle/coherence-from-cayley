{-# OPTIONS --two-level --without-K #-}

------------------------------------------------------------------------
-- The body of K₅ at a point with named components is the twice-translated
-- identity type at explicit data, given the values of the two
-- twice-translated composites.
--
-- The body of K₅ is the translated body of K₄ at the point that the clauses
-- produce (K5.Step07), and as a function of its data it is BodyF of
-- K5.Step05.  Each datum has a clean form, and BodyF-cong moves from the raw
-- data to the clean ones, one equation per datum: the inner data (IB, by
-- interpreted naturality); the outer data (eÂ₃, eŝ₀₃, et̂₀₃, from ωEq of
-- K5.Step06); the family P̂ (P̂₃: at a variable point it is judgmentally PF
-- at the point's components, so P̂Eq is a congruence from facts about those
-- components by position); the path q₀ (eV, through the translated V); and
-- q̂₀ (cellEq: the translated cell applied to the translated word, by
-- K5.Step01).
--
-- The assembly is Asm, generic in the level: given the facts, the body is
-- BodyF at the clean data (bodyC in K5.Step07), with the values of the
-- composites as hypotheses.  Body₃ is its instance at K₅.  The point is
-- named by δ₂ and Q* of K5.Step06, and the clean composites by the facts'
-- own names: the closed facts meet a statement only in their own spelling.
------------------------------------------------------------------------

module Cayley.Correctness.K5.Step08 where

open import Agda.Primitive
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
open import Agda.Builtin.Unit
open import Cayley.Correctness.Syntax.Base
open Syntax
open import Cayley.Correctness.Translation.Translation
open import Cayley.Correctness.Translation.Words
open AssocWord
open import Cayley.Correctness.Translation.Tower using (module Next ; L₃)
import Cayley.Correctness.Translation.CanonicalSubstitution as SC
open SC using (τ)
open import Cayley.Correctness.Syntax.Conversions
open import Cayley.Correctness.Evaluation.K4Template using (_∙J_ ; apJ ; symJ ; trJ)
open import Cayley.Correctness.Evaluation.Generic
open import Cayley.Correctness.K5.Step04 using (module TrB)
open import Cayley.Correctness.Translation.Generic using (module IdTr)
open import Cayley.Correctness.Translation.Composition using (compT ; Tmpl)
open import Cayley.Correctness.Evaluation.GenericConstructors using (module EvG)
open import Cayley.Correctness.Translation.Kernel using (subG)
import Cayley.Correctness.K5.K4 as K4E
import Cayley.Correctness.K5.Step06 as Canon
open Canon using (π₁ ; π₁o)
open import Cayley.Correctness.Evaluation.OuterFunext using (funextᶠ)
open import Cayley.Correctness.K5.Step01 using (module AppL)
open import Cayley.Correctness.Translation.Application using (appVL)
import Cayley.Correctness.K5.Step07 as L5
open import Cayley.Correctness.K5.Step05

-- Dependent application and a family over an equal index, outer.
ap≅ : {X : Set} {B : X → Set} (f : (x : X) → B x) {x y : X} → x ≡ᶠ y → f x ≅ᶠ f y
ap≅ f reflᶠ = hᶠ reflᶠ reflᶠ

famEq : {X : Set} {B : X → Set} (F : (x : X) → B x → Set) {x y : X} → x ≡ᶠ y
      → (G : B y → Set) → ((w : B y) → F y w ≡ᶠ G w) → F x ≅ᶠ' G
famEq F reflᶠ G e with funextᶠ e
... | reflᶠ = reflᶠ'

happlyᶠ : {A B : Set} {f g : A → B} → f ≡ᶠ g → (x : A) → f x ≡ᶠ g x
happlyᶠ reflᶠ x = reflᶠ

fstᶠ : {A : Set} {B : A → Set} {x y : Σ A B} → x ≡ᶠ y → fst x ≡ᶠ fst y
fstᶠ reflᶠ = reflᶠ

module _ {Ob : Set} (H : Ob → Ob → Set) (m : (a b c : Ob) → H b c → H a b → H a c) where

  open Interp H m
  open Ev H m

  -- Naturality of the translation, interpreted: the inner projection of a
  -- translated point is the substitution at the projected point.
  natI : {Δ Γ : Con} (σ : Sub Δ Γ) (P : ⟦ 𝒞C Δ ⟧C) → ⟦ 𝒞p Γ ⟧S (⟦ 𝒞S σ ⟧S P) ≡ᶠ ⟦ σ ⟧S (⟦ 𝒞p Δ ⟧S P)
  natI σ P = happlyᶠ ⟦ nat σ ⟧≈s P

  -- Congruence of a term's interpretation in the point (no implicit
  -- family: ap≅ ⟦ t ⟧t finds its family by higher-order unification, which
  -- evaluates the translated composite).
  tm≅ : {Γ : Con} {A : Ty Γ} (t : Tm Γ A) {γ γ' : ⟦ Γ ⟧C} → γ ≡ᶠ γ' → ⟦ t ⟧t γ ≅ᶠ ⟦ t ⟧t γ'
  tm≅ t reflᶠ = hᶠ reflᶠ reflᶠ

  -- A translated substituted term at a point whose image under the
  -- substitution is a given point, generic in all the syntax: the two
  -- spellings of the image (the statement's and subG-β's) then meet only as
  -- points, where comparing them is cheap; under ⟦ 𝒞t u ⟧t the checker
  -- unfolds the translated composite first (35 s).
  subPt : {Γ Δ X Y : Con} {A : Ty Γ} (t : Tm Γ A) (σ : Sub Δ Γ) (p : Sub X Γ) (p' : Sub Y Δ) (T : Ty (X ▷ A [ p ]T))
          (ρ : Sub Y X) (e : A [ σ ]T [ p' ]T ≈ A [ p ]T [ ρ ]T) (nσ : p ∘ ρ ≈s σ ∘ p')
          (t̂ : Tm X (T [ ⟨ t [ p ]t ⟩ ]T)) (γ : ⟦ Y ⟧C) {P : ⟦ X ⟧C} → ⟦ ρ ⟧S γ ≡ᶠ P
        → {Z : Set} {z : Z} → ⟦ t̂ ⟧t P ≅ᶠ z → ⟦ subG t σ p p' T ρ e nσ t̂ ⟧t γ ≅ᶠ z
  subPt t σ p p' T ρ e nσ t̂ γ eρ c = ≅ᶠ-tr (EvG.subG-β H m t σ p p' T ρ e nσ t̂ γ) (≅ᶠ-tr (tm≅ t̂ eρ) c)

  ----------------------------------------------------------------------
  -- The outer data at a point D of the twice-translated level-4 context
  -- whose outer projection is a clean level-4 point (K5.Step06.ωEq): the
  -- translated composites at D by the substitution clause (subPt) and
  -- level 4's computation at the clean point (K5.K4.Pt.Cgf-h, Cg-fh); the
  -- translated hom at D, as a family, by famEq.

  module _ (α₀ : ⟦ Check.Assocᴸ ⟧T tt) (y₀ a : Ob) (â : H y₀ a) (b : Ob) (b̂ : H y₀ b) (c : Ob) (ĉ : H y₀ c)
           (g : H b c) (ĝ : g ⊙ b̂ ≡ ĉ) (f : H a b) (f̂ : f ⊙ â ≡ b̂) (x : Ob) (x̂ : H y₀ x) (h : H x a) (ĥ : h ⊙ x̂ ≡ â) where

    -- The clean translated composites, named, with their types as
    -- inferred: a statement that meets these facts must use the names,
    -- since the inferred implicit arguments (interpreted types and
    -- endpoints) differ from those of the same term checked against a
    -- type in H and ⊙, and comparing the two exhausts memory at the
    -- level-5 point.
    ŝc : _
    ŝc = (α₀ x a c (g ⊙ f) h y₀ x̂ ∙J apJ ((g ⊙ f) ⊙_) ĥ) ∙J ((α₀ a b c g f y₀ â ∙J apJ (g ⊙_) f̂) ∙J ĝ)
    t̂c : _
    t̂c = (α₀ x b c g (f ⊙ h) y₀ x̂ ∙J apJ (g ⊙_) ((α₀ x a b f h y₀ x̂ ∙J apJ (f ⊙_) ĥ) ∙J f̂)) ∙J ĝ

    eŝ₀ : (D : ⟦ 𝒞C (𝒞C (ε ▷W suc zero)) ⟧C) → ⟦ 𝒞S (𝒞p (ε ▷W suc zero)) ⟧S D ≡ᶠ K4E.Pt.δ H m α₀ y₀ a â b b̂ c ĉ g ĝ f f̂ x x̂ h ĥ
        → ⟦ 𝒞t (((g₇ · f₇) · h₇) [ 𝒞p (ε ▷W suc zero) ]t) ⟧t D
          ≅ᶠ ŝc
    eŝ₀ D hω = subPt ((g₇ · f₇) · h₇) (𝒞p (ε ▷W suc zero)) (𝒞p (ε ▷W suc zero)) (𝒞p (𝒞C (ε ▷W suc zero))) (𝒞T (hom x₇ c₇)) (𝒞S (𝒞p (ε ▷W suc zero))) (N₀ (𝒞p (ε ▷W suc zero))) (nat (𝒞p (ε ▷W suc zero))) (𝒞t ((g₇ · f₇) · h₇)) D hω (K4E.Pt.Cgf-h H m α₀ y₀ a â b b̂ c ĉ g ĝ f f̂ x x̂ h ĥ)

    et̂₀ : (D : ⟦ 𝒞C (𝒞C (ε ▷W suc zero)) ⟧C) → ⟦ 𝒞S (𝒞p (ε ▷W suc zero)) ⟧S D ≡ᶠ K4E.Pt.δ H m α₀ y₀ a â b b̂ c ĉ g ĝ f f̂ x x̂ h ĥ
        → ⟦ 𝒞t ((g₇ · (f₇ · h₇)) [ 𝒞p (ε ▷W suc zero) ]t) ⟧t D
          ≅ᶠ t̂c
    et̂₀ D hω = subPt (g₇ · (f₇ · h₇)) (𝒞p (ε ▷W suc zero)) (𝒞p (ε ▷W suc zero)) (𝒞p (𝒞C (ε ▷W suc zero))) (𝒞T (hom x₇ c₇)) (𝒞S (𝒞p (ε ▷W suc zero))) (N₀ (𝒞p (ε ▷W suc zero))) (nat (𝒞p (ε ▷W suc zero))) (𝒞t (g₇ · (f₇ · h₇))) D hω (K4E.Pt.Cg-fh H m α₀ y₀ a â b b̂ c ĉ g ĝ f f̂ x x̂ h ĥ)

    opaque
      unfolding lazyᶠ
      eÂ : (D : ⟦ 𝒞C (𝒞C (ε ▷W suc zero)) ⟧C) → ⟦ 𝒞S (𝒞p (ε ▷W suc zero)) ⟧S D ≡ᶠ K4E.Pt.δ H m α₀ y₀ a â b b̂ c ĉ g ĝ f f̂ x x̂ h ĥ
         → (λ (w : ⟦ hom x₇ c₇ [ 𝒞p (ε ▷W suc zero) ]T ⟧T (⟦ 𝒞p (𝒞C (ε ▷W suc zero)) ⟧S D)) → ⟦ 𝒞T (hom x₇ c₇ [ 𝒞p (ε ▷W suc zero) ]T) ⟧T (D , w))
           ≅ᶠ' (λ (w : H x c) → w ⊙ x̂ ≡ ĉ)
      eÂ D hω = famEq (λ ω' w → ⟦ 𝒞T (hom x₇ c₇) ⟧T (ω' , w)) hω (λ w → w ⊙ x̂ ≡ ĉ) (λ w → reflᶠ)

  ----------------------------------------------------------------------
  -- The family P̂ (the twice-translated hom) at a point D of the
  -- twice-translated level-4 context: at a variable point it is
  -- judgmentally PF at D's components (the translated composite of its
  -- argument w with the world of x, against the translated world of c
  -- transported back along y), so it is PF at clean components by a
  -- congruence, from facts about D's components by position (fst counted
  -- from the end; E = fst⁸ D is the base word's part), as K5.Step06.ωEq.

  PF : (α₀ : ⟦ Check.Assocᴸ ⟧T tt) (y₀ z x c : Ob) (ẑ : H y₀ z) (x̂ : H y₀ x) (ĉ : H y₀ c)
       (k : H z x) (k̂ : k ⊙ ẑ ≡ x̂) (W : H z c) (Ŵ : W ⊙ ẑ ≡ ĉ)
     → (w : H x c) → w ⊙ x̂ ≡ ĉ → w ⊙ k ≡ W → Set
  PF α₀ y₀ z x c ẑ x̂ ĉ k k̂ W Ŵ w ŵ y = ((α₀ z x c w k y₀ ẑ ∙J apJ (w ⊙_) k̂) ∙J ŵ) ≡ trJ (λ v → v ⊙ ẑ ≡ ĉ) (symJ y) Ŵ

  PF-cong : {α₀ α₀' : ⟦ Check.Assocᴸ ⟧T tt} → α₀ ≡ᶠ α₀' → {y₀ y₀' z z' x x' c c' : Ob} → y₀ ≡ᶠ y₀' → z ≡ᶠ z' → x ≡ᶠ x' → c ≡ᶠ c'
          → {ẑ : H y₀ z} {ẑ' : H y₀' z'} → ẑ ≅ᶠ ẑ' → {x̂ : H y₀ x} {x̂' : H y₀' x'} → x̂ ≅ᶠ x̂' → {ĉ : H y₀ c} {ĉ' : H y₀' c'} → ĉ ≅ᶠ ĉ'
          → {k : H z x} {k' : H z' x'} → k ≅ᶠ k' → {k̂ : k ⊙ ẑ ≡ x̂} {k̂' : k' ⊙ ẑ' ≡ x̂'} → k̂ ≅ᶠ k̂'
          → {W : H z c} {W' : H z' c'} → W ≅ᶠ W' → {Ŵ : W ⊙ ẑ ≡ ĉ} {Ŵ' : W' ⊙ ẑ' ≡ ĉ'} → Ŵ ≅ᶠ Ŵ'
          → PF α₀ y₀ z x c ẑ x̂ ĉ k k̂ W Ŵ ≅ᶠ'' PF α₀' y₀' z' x' c' ẑ' x̂' ĉ' k' k̂' W' Ŵ'
  PF-cong reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ)
          (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) = reflᶠ''

  opaque
    unfolding lazyᶠ IdTr.IdT compT Tmpl assocApp
    P̂Eq : (α₀ : ⟦ Check.Assocᴸ ⟧T tt) (y₀ z x c : Ob) (ẑ : H y₀ z) (x̂ : H y₀ x) (ĉ : H y₀ c)
          (k : H z x) (k̂ : k ⊙ ẑ ≡ x̂) (W : H z c) (Ŵ : W ⊙ ẑ ≡ ĉ)
          (D : ⟦ 𝒞C (𝒞C (ε ▷W suc zero)) ⟧C) (E : ⟦ 𝒞C (𝒞C (ε ▷W zero)) ⟧C) (e8 : (fst (fst (fst (fst (fst (fst (fst (fst D)))))))) ≡ᶠ E)
          (hb : (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst E)))))))))))))))))))))))) ≡ᶠ ((tt , α₀) , y₀)) (hz : snd (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst E))))))))))))))))))))) ≡ᶠ z) (hẑ : snd (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst E)))))))))))))))))))) ≅ᶠ ẑ)
          (hc : snd (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst E))))))))))) ≡ᶠ c) (hĉ : snd (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst E)))))))))) ≅ᶠ ĉ) (hW : snd (fst (fst (fst (fst (fst (fst (fst (fst (fst E))))))))) ≅ᶠ W) (hŴ : snd (fst (fst (fst (fst (fst (fst (fst (fst E)))))))) ≅ᶠ Ŵ)
          (hx : snd (fst (fst (fst (fst (fst (fst (fst D))))))) ≡ᶠ x) (hx̂ : snd (fst (fst (fst (fst (fst (fst D)))))) ≅ᶠ x̂) (hk : snd (fst (fst (fst (fst (fst D))))) ≅ᶠ k) (hk̂ : snd (fst (fst (fst (fst D)))) ≅ᶠ k̂)
        → TrB.P̂ H m (𝒞T (hom x₇ c₇)) (((g₇ · f₇) · h₇) [ 𝒞p (ε ▷W suc zero) ]t) ((g₇ · (f₇ · h₇)) [ 𝒞p (ε ▷W suc zero) ]t)
                    (𝒞t ((g₇ · f₇) · h₇)) (𝒞t (g₇ · (f₇ · h₇))) D
          ≅ᶠ'' PF α₀ y₀ z x c ẑ x̂ ĉ k k̂ W Ŵ
    P̂Eq α₀ y₀ z x c ẑ x̂ ĉ k k̂ W Ŵ D E e8 hb hz hẑ hc hĉ hW hŴ hx hx̂ hk hk̂ =
      PF-cong (trᶠ (≅→≡ᶠ (ap≅ snd (fstᶠ (fstᶠ (fstᶠ (fstᶠ (fstᶠ (fstᶠ (fstᶠ (fstᶠ (fstᶠ (fstᶠ (fstᶠ (fstᶠ (fstᶠ (fstᶠ (fstᶠ (fstᶠ (fstᶠ (fstᶠ (fstᶠ (fstᶠ (fstᶠ (fstᶠ (fstᶠ (fstᶠ (fstᶠ e8))))))))))))))))))))))))))) (≅→≡ᶠ (ap≅ snd (fstᶠ hb))))
              (trᶠ (≅→≡ᶠ (ap≅ snd (fstᶠ (fstᶠ (fstᶠ (fstᶠ (fstᶠ (fstᶠ (fstᶠ (fstᶠ (fstᶠ (fstᶠ (fstᶠ (fstᶠ (fstᶠ (fstᶠ (fstᶠ (fstᶠ (fstᶠ (fstᶠ (fstᶠ (fstᶠ (fstᶠ (fstᶠ (fstᶠ (fstᶠ e8)))))))))))))))))))))))))) (≅→≡ᶠ (ap≅ snd hb)))
              (trᶠ (≅→≡ᶠ (ap≅ snd (fstᶠ (fstᶠ (fstᶠ (fstᶠ (fstᶠ (fstᶠ (fstᶠ (fstᶠ (fstᶠ (fstᶠ (fstᶠ (fstᶠ (fstᶠ (fstᶠ (fstᶠ (fstᶠ (fstᶠ (fstᶠ (fstᶠ (fstᶠ (fstᶠ e8))))))))))))))))))))))) hz) hx (trᶠ (≅→≡ᶠ (ap≅ snd (fstᶠ (fstᶠ (fstᶠ (fstᶠ (fstᶠ (fstᶠ (fstᶠ (fstᶠ (fstᶠ (fstᶠ (fstᶠ e8))))))))))))) hc)
              (≅ᶠ-tr (ap≅ snd (fstᶠ (fstᶠ (fstᶠ (fstᶠ (fstᶠ (fstᶠ (fstᶠ (fstᶠ (fstᶠ (fstᶠ (fstᶠ (fstᶠ (fstᶠ (fstᶠ (fstᶠ (fstᶠ (fstᶠ (fstᶠ (fstᶠ (fstᶠ e8))))))))))))))))))))) hẑ) hx̂ (≅ᶠ-tr (ap≅ snd (fstᶠ (fstᶠ (fstᶠ (fstᶠ (fstᶠ (fstᶠ (fstᶠ (fstᶠ (fstᶠ (fstᶠ e8))))))))))) hĉ) hk hk̂
              (≅ᶠ-tr (ap≅ snd (fstᶠ (fstᶠ (fstᶠ (fstᶠ (fstᶠ (fstᶠ (fstᶠ (fstᶠ (fstᶠ e8)))))))))) hW) (≅ᶠ-tr (ap≅ snd (fstᶠ (fstᶠ (fstᶠ (fstᶠ (fstᶠ (fstᶠ (fstᶠ (fstᶠ e8))))))))) hŴ)

  ----------------------------------------------------------------------
  -- The assembly: a next level's body at a point of its word and a value
  -- p of the body, for a level whose body is an identity type Id C u v
  -- and any pair (T , V) as Translation.Tower.Next's (κ , u), is BodyF at
  -- clean data (K5.Step07.ChP.bodyC).  Generic in the level, as K5.Step07 is;
  -- the facts at the point variables D̄ (the translated point) and ῑ (its
  -- inner projection), spelled as the instance's facts are, are passed to
  -- bodyC unchanged, so that this module's copy of Interp meets K5.Step07's
  -- only at variables.  The clean e′ is p and the clean q̂₀ the translated
  -- cell at the substituted point (K5.Step01.appVᵏ), each coerced to its
  -- clean type; the hats are hypotheses.

  module Asm {Γ : Con} {B C : Ty (Γ ▷W suc zero)} {u v : Tm (Γ ▷W suc zero) C} (eqB : B ≡ˢ Id C u v)
             (T : Sub ((Γ ▷ ΠW (suc zero) B) ▷W suc (suc zero)) (𝒞C (Γ ▷W suc zero)))
             {e : B [ liftW (suc zero) (wk {A = ΠW (suc zero) B}) ]T [ wko ∘ wk ]T ≈ B [ 𝒞p (Γ ▷W suc zero) ]T [ T ]T}
             (V : Tm ((Γ ▷ ΠW (suc zero) B) ▷W suc (suc zero)) (B [ 𝒞p (Γ ▷W suc zero) ]T [ T ]T))
             (hV : V ≡ˢ coe e (appVL {Γ} (suc zero) {B} [ wko ∘ wk ]t))
             (D : ⟦ 𝒞C ((Γ ▷ ΠW (suc zero) B) ▷W suc (suc zero)) ⟧C)
             (p : ⟦ 𝒞T B [ _,_ {Δ = (Γ ▷ ΠW (suc zero) B) ▷W suc (suc zero)} {A = B [ 𝒞p (Γ ▷W suc zero) ]T} T V ]T
                    [ 𝒞p ((Γ ▷ ΠW (suc zero) B) ▷W suc (suc zero)) ]T ⟧T D)
             (D̄ : ⟦ 𝒞C (𝒞C (Γ ▷W suc zero)) ⟧C) (hD̄ : ⟦ 𝒞S T ⟧S D ≡ᶠ D̄)
             (ῑ : ⟦ 𝒞C (Γ ▷W suc zero) ⟧C) (hῑ : ⟦ 𝒞p (𝒞C (Γ ▷W suc zero)) ⟧S D̄ ≡ᶠ ῑ)
             {A₀' : Set} {Â' Pδ' : A₀' → Set} {P̂' : (z : A₀') → Â' z → Pδ' z → Set}
             {s₀' t₀' : A₀'} {ŝ₀' : Â' s₀'} {t̂₀' : Â' t₀'} {ps' : Pδ' s₀'} {pt' : Pδ' t₀'} {q₀' : s₀' ≡ t₀'}
             (hA : ⟦ C [ 𝒞p (Γ ▷W suc zero) ]T ⟧T ῑ ≡ᶠ A₀')
             (hÂ : (λ (w : ⟦ C [ 𝒞p (Γ ▷W suc zero) ]T ⟧T (⟦ 𝒞p (𝒞C (Γ ▷W suc zero)) ⟧S D̄))
                      → ⟦ 𝒞T (C [ 𝒞p (Γ ▷W suc zero) ]T) ⟧T (D̄ , w)) ≅ᶠ' Â')
             (hPδ : (λ (w : ⟦ C [ 𝒞p (Γ ▷W suc zero) ]T ⟧T ῑ) → ⟦ 𝒞T C ⟧T (ῑ , w)) ≅ᶠ' Pδ')
             (hP̂ : TrB.P̂ H m (𝒞T C) (u [ 𝒞p (Γ ▷W suc zero) ]t) (v [ 𝒞p (Γ ▷W suc zero) ]t) (𝒞t u) (𝒞t v) D̄ ≅ᶠ'' P̂')
             (hs : ⟦ u [ 𝒞p (Γ ▷W suc zero) ]t ⟧t ῑ ≅ᶠ s₀') (ht : ⟦ v [ 𝒞p (Γ ▷W suc zero) ]t ⟧t ῑ ≅ᶠ t₀')
             (hŝ₀ : ⟦ 𝒞t (u [ 𝒞p (Γ ▷W suc zero) ]t) ⟧t D̄ ≅ᶠ ŝ₀') (ht̂₀ : ⟦ 𝒞t (v [ 𝒞p (Γ ▷W suc zero) ]t) ⟧t D̄ ≅ᶠ t̂₀')
             (hps : ⟦ 𝒞t u ⟧t ῑ ≅ᶠ ps') (hpt : ⟦ 𝒞t v ⟧t ῑ ≅ᶠ pt')
             (hq₀ : ⟦ V ⟧t (⟦ 𝒞p ((Γ ▷ ΠW (suc zero) B) ▷W suc (suc zero)) ⟧S D) ≅ᶠ q₀')
             (ŝ̂' : P̂' s₀' ŝ₀' ps') (hŝ' : ŝ̂' ≅ᶠ ⟦ 𝒞t (𝒞t u) ⟧t D̄)
             (p̂' : P̂' t₀' t̂₀' pt') (hp' : p̂' ≅ᶠ ⟦ 𝒞t (𝒞t v) ⟧t D̄) where

    module CP = L5.ChP H m {Γ ▷W suc zero} {C} {u} {v} {B} eqB {(Γ ▷ ΠW (suc zero) B) ▷W suc (suc zero)} T V

    -- The body, in clean form.
    body : _
    body = CP.bodyC D p D̄ hD̄ ῑ hῑ hA hÂ hPδ hP̂ hs ht hŝ₀ ht̂₀ hps hpt hq₀ ŝ̂' hŝ' p̂' hp'
             (AppL.appVᵏ H m {Γ} {(Γ ▷ ΠW (suc zero) B) ▷W suc (suc zero)} {B} {wko ∘ wk} V hV D
                         (⟦ 𝒞S {(Γ ▷ ΠW (suc zero) B) ▷W suc (suc zero)} {(Γ ▷ ΠW (suc zero) B) ▷W suc zero} (wko ∘ wk) ⟧S D)
                         reflᶠ)

  module Pt5 (ξ : ⟦ 𝒞C (ε ▷ ΠW (suc zero) bodyα) ⟧C)
             (a : Ob) (â : H (snd (fst (fst ξ))) a) (b : Ob) (b̂ : H (snd (fst (fst ξ))) b) (c : Ob) (ĉ : H (snd (fst (fst ξ))) c)
             (g : H b c) (ĝ : g ⊙ b̂ ≡ ĉ) (f : H a b) (f̂ : f ⊙ â ≡ b̂)
             (x : Ob) (x̂ : H (snd (fst (fst ξ))) x) (h : H x a) (ĥ : h ⊙ x̂ ≡ â)
             (z : Ob) (ẑ : H (snd (fst (fst ξ))) z) (k : H z x) (k̂ : k ⊙ ẑ ≡ x̂) where

    α : ⟦ Check.Assocᴸ ⟧T tt
    α = snd (fst ξ)

    -- The level-4 canonical point (K5.K4.At.κu-β), at δ₂'s projection.
    δ4 : ⟦ 𝒞C (ε ▷W suc zero) ▷ bodyα [ 𝒞p (ε ▷W suc zero) ]T ⟧C
    δ4 = ((((((((((((((((tt , α) , z) , a) , h ⊙ k) , b) , f ⊙ (h ⊙ k)) , c) , g ⊙ (f ⊙ (h ⊙ k))) , g) , refl) , f) , refl) , x) , k) , h) , refl) ,
         α a b c g f x h

    opaque
      unfolding lazyᶠ
      κu5 : ⟦ Next.κ L₃ , Next.u L₃ ⟧S (⟦ 𝒞p ((ε ▷ ΠW (suc zero) bodyα) ▷W suc (suc zero)) ⟧S (Canon.Pt5.δ₂ H m ξ a â b b̂ c ĉ g ĝ f f̂ x x̂ h ĥ z ẑ k k̂)) ≡ᶠ δ4
      κu5 = reflᶠ

    -- The inner data at the level-4 canonical point ι* (K5.K4.Pt at the
    -- canonical lifts): the composites, and their translations, where the
    -- J's at refl compute.
    ι* : ⟦ 𝒞C (ε ▷W suc zero) ⟧C
    ι* = fst δ4

    opaque
      unfolding lazyᶠ
      A₀* : ⟦ hom x₇ c₇ [ 𝒞p (ε ▷W suc zero) ]T ⟧T ι* ≡ᶠ H x c
      A₀* = reflᶠ
      Pδ* : (w : H x c) → ⟦ 𝒞T (hom x₇ c₇) ⟧T (ι* , w) ≡ᶠ (w ⊙ k ≡ g ⊙ (f ⊙ (h ⊙ k)))
      Pδ* w = reflᶠ
      s₀* : ⟦ ((g₇ · f₇) · h₇) [ 𝒞p (ε ▷W suc zero) ]t ⟧t ι* ≡ᶠ ((g ⊙ f) ⊙ h)
      s₀* = reflᶠ
      t₀* : ⟦ (g₇ · (f₇ · h₇)) [ 𝒞p (ε ▷W suc zero) ]t ⟧t ι* ≡ᶠ (g ⊙ (f ⊙ h))
      t₀* = reflᶠ
      Cgf* : ⟦ 𝒞t (g₇ · f₇) ⟧t ι* ≅ᶠ ((α a b c g f z (h ⊙ k) ∙J apJ (g ⊙_) refl) ∙J refl)
      Cgf* = ≅ᶠ-tr (compT-β g₇ f₇ (𝒞p (ε ▷W suc zero)) (𝒞y (ε ▷W suc zero)) (𝒞b (ε ▷W suc zero)) (𝒞w a₇) (𝒞w b₇) (𝒞w c₇) (𝒞t g₇) (𝒞t f₇) ι*)
                   (tmpl≅ α z a b c (h ⊙ k) (f ⊙ (h ⊙ k)) (g ⊙ (f ⊙ (h ⊙ k))) reflᶠ reflᶠ {T̂' = refl} {Ŝ' = refl} (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ))
      Cfh* : ⟦ 𝒞t (f₇ · h₇) ⟧t ι* ≅ᶠ ((α x a b f h z k ∙J apJ (f ⊙_) refl) ∙J refl)
      Cfh* = ≅ᶠ-tr (compT-β f₇ h₇ (𝒞p (ε ▷W suc zero)) (𝒞y (ε ▷W suc zero)) (𝒞b (ε ▷W suc zero)) (𝒞w x₇) (𝒞w a₇) (𝒞w b₇) (𝒞t f₇) (𝒞t h₇) ι*)
                   (tmpl≅ α z x a b k (h ⊙ k) (f ⊙ (h ⊙ k)) reflᶠ reflᶠ {T̂' = refl} {Ŝ' = refl} (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ))
      ps* : ⟦ 𝒞t ((g₇ · f₇) · h₇) ⟧t ι* ≅ᶠ (α x a c (g ⊙ f) h z k ∙J α a b c g f z (h ⊙ k))
      ps* = ≅ᶠ-tr (compT-β (g₇ · f₇) h₇ (𝒞p (ε ▷W suc zero)) (𝒞y (ε ▷W suc zero)) (𝒞b (ε ▷W suc zero)) (𝒞w x₇) (𝒞w a₇) (𝒞w c₇) (𝒞t (g₇ · f₇)) (𝒞t h₇) ι*)
                  (tmpl≅ α z x a c k (h ⊙ k) (g ⊙ (f ⊙ (h ⊙ k))) reflᶠ reflᶠ {T̂' = refl} (hᶠ reflᶠ reflᶠ) Cgf*)
      pt* : ⟦ 𝒞t (g₇ · (f₇ · h₇)) ⟧t ι* ≅ᶠ (α x b c g (f ⊙ h) z k ∙J apJ (g ⊙_) (α x a b f h z k))
      pt* = ≅ᶠ-tr (compT-β g₇ (f₇ · h₇) (𝒞p (ε ▷W suc zero)) (𝒞y (ε ▷W suc zero)) (𝒞b (ε ▷W suc zero)) (𝒞w x₇) (𝒞w b₇) (𝒞w c₇) (𝒞t g₇) (𝒞t (f₇ · h₇)) ι*)
                  (tmpl≅ α z x b c k (f ⊙ (h ⊙ k)) (g ⊙ (f ⊙ (h ⊙ k))) reflᶠ reflᶠ {Ŝ' = refl} Cfh* (hᶠ reflᶠ reflᶠ))

    -- The clean translated composites of the inner data, named (as ŝc,
    -- t̂c above).
    pS : _
    pS = α x a c (g ⊙ f) h z k ∙J α a b c g f z (h ⊙ k)
    pT : _
    pT = α x b c g (f ⊙ h) z k ∙J apJ (g ⊙_) (α x a b f h z k)

    ----------------------------------------------------------------------
    -- The inner data at the translated canonical point, for any
    -- substitution T and term V with level 4's canonical point at δ₂'s
    -- projection: ι, the inner projection of ⟦ 𝒞S T ⟧ (Canon.Pt5.δ₂ H m ξ a â
    -- b b̂ c ĉ g ĝ f f̂ x x̂ h ĥ z ẑ k k̂), is ι* by naturality (natI), and
    -- the inner data follow.

    module IB (T : Sub ((ε ▷ ΠW (suc zero) bodyα) ▷W suc (suc zero)) (𝒞C (ε ▷W suc zero)))
              (V : Tm ((ε ▷ ΠW (suc zero) bodyα) ▷W suc (suc zero)) (bodyα [ 𝒞p (ε ▷W suc zero) ]T [ T ]T))
              (hκu : ⟦ _,_ {A = bodyα [ 𝒞p (ε ▷W suc zero) ]T} T V ⟧S (⟦ 𝒞p ((ε ▷ ΠW (suc zero) bodyα) ▷W suc (suc zero)) ⟧S (Canon.Pt5.δ₂ H m ξ a â b b̂ c ĉ g ĝ f f̂ x x̂ h ĥ z ẑ k k̂)) ≡ᶠ δ4) where

      ι : ⟦ 𝒞C (ε ▷W suc zero) ⟧C
      ι = ⟦ 𝒞p (𝒞C (ε ▷W suc zero)) ⟧S (⟦ 𝒞S T ⟧S (Canon.Pt5.δ₂ H m ξ a â b b̂ c ĉ g ĝ f f̂ x x̂ h ĥ z ẑ k k̂))

      ιEq : ι ≡ᶠ ι*
      ιEq = trᶠ (apᶠ fst (natI (_,_ {A = bodyα [ 𝒞p (ε ▷W suc zero) ]T} T V) (Canon.Pt5.δ₂ H m ξ a â b b̂ c ĉ g ĝ f f̂ x x̂ h ĥ z ẑ k k̂))) (apᶠ fst hκu)

      eA₀ : ⟦ hom x₇ c₇ [ 𝒞p (ε ▷W suc zero) ]T ⟧T (⟦ 𝒞p (𝒞C (ε ▷W suc zero)) ⟧S (⟦ 𝒞S T ⟧S (Canon.Pt5.δ₂ H m ξ a â b b̂ c ĉ g ĝ f f̂ x x̂ h ĥ z ẑ k k̂))) ≡ᶠ H x c
      eA₀ = trᶠ (apᶠ ⟦ hom x₇ c₇ [ 𝒞p (ε ▷W suc zero) ]T ⟧T ιEq) A₀*

      ePδ : (λ (w : ⟦ hom x₇ c₇ [ 𝒞p (ε ▷W suc zero) ]T ⟧T (⟦ 𝒞p (𝒞C (ε ▷W suc zero)) ⟧S (⟦ 𝒞S T ⟧S (Canon.Pt5.δ₂ H m ξ a â b b̂ c ĉ g ĝ f f̂ x x̂ h ĥ z ẑ k k̂)))) → ⟦ 𝒞T (hom x₇ c₇) ⟧T ((⟦ 𝒞p (𝒞C (ε ▷W suc zero)) ⟧S (⟦ 𝒞S T ⟧S (Canon.Pt5.δ₂ H m ξ a â b b̂ c ĉ g ĝ f f̂ x x̂ h ĥ z ẑ k k̂))) , w))
            ≅ᶠ' (λ (w : H x c) → w ⊙ k ≡ g ⊙ (f ⊙ (h ⊙ k)))
      ePδ = famEq (λ ι' w → ⟦ 𝒞T (hom x₇ c₇) ⟧T (ι' , w)) ιEq (λ w → w ⊙ k ≡ g ⊙ (f ⊙ (h ⊙ k))) Pδ*

      es₀ : ⟦ ((g₇ · f₇) · h₇) [ 𝒞p (ε ▷W suc zero) ]t ⟧t (⟦ 𝒞p (𝒞C (ε ▷W suc zero)) ⟧S (⟦ 𝒞S T ⟧S (Canon.Pt5.δ₂ H m ξ a â b b̂ c ĉ g ĝ f f̂ x x̂ h ĥ z ẑ k k̂))) ≅ᶠ ((g ⊙ f) ⊙ h)
      es₀ = ≅ᶠ-tr (ap≅ ⟦ ((g₇ · f₇) · h₇) [ 𝒞p (ε ▷W suc zero) ]t ⟧t ιEq) (hᶠ reflᶠ s₀*)

      et₀ : ⟦ (g₇ · (f₇ · h₇)) [ 𝒞p (ε ▷W suc zero) ]t ⟧t (⟦ 𝒞p (𝒞C (ε ▷W suc zero)) ⟧S (⟦ 𝒞S T ⟧S (Canon.Pt5.δ₂ H m ξ a â b b̂ c ĉ g ĝ f f̂ x x̂ h ĥ z ẑ k k̂))) ≅ᶠ (g ⊙ (f ⊙ h))
      et₀ = ≅ᶠ-tr (ap≅ ⟦ (g₇ · (f₇ · h₇)) [ 𝒞p (ε ▷W suc zero) ]t ⟧t ιEq) (hᶠ reflᶠ t₀*)

      eps : ⟦ 𝒞t ((g₇ · f₇) · h₇) ⟧t (⟦ 𝒞p (𝒞C (ε ▷W suc zero)) ⟧S (⟦ 𝒞S T ⟧S (Canon.Pt5.δ₂ H m ξ a â b b̂ c ĉ g ĝ f f̂ x x̂ h ĥ z ẑ k k̂))) ≅ᶠ pS
      eps = ≅ᶠ-tr (ap≅ ⟦ 𝒞t ((g₇ · f₇) · h₇) ⟧t ιEq) ps*

      ept : ⟦ 𝒞t (g₇ · (f₇ · h₇)) ⟧t (⟦ 𝒞p (𝒞C (ε ▷W suc zero)) ⟧S (⟦ 𝒞S T ⟧S (Canon.Pt5.δ₂ H m ξ a â b b̂ c ĉ g ĝ f f̂ x x̂ h ĥ z ẑ k k̂))) ≅ᶠ pT
      ept = ≅ᶠ-tr (ap≅ ⟦ 𝒞t (g₇ · (f₇ · h₇)) ⟧t ιEq) pt*

      -- V at δ₂'s projection.
      eV : ⟦ V ⟧t (⟦ 𝒞p ((ε ▷ ΠW (suc zero) bodyα) ▷W suc (suc zero)) ⟧S (Canon.Pt5.δ₂ H m ξ a â b b̂ c ĉ g ĝ f f̂ x x̂ h ĥ z ẑ k k̂)) ≅ᶠ α a b c g f x h
      eV = ap≅ snd hκu

    -- The cell at the substituted point, in clean form: α̃ = snd ξ applied
    -- to δ₂'s translated word.
    cellEq : AppL.AppV1.cell H m {ε} {bodyα} (⟦ 𝒞S {(ε ▷ ΠW (suc zero) bodyα) ▷W suc (suc zero)} {(ε ▷ ΠW (suc zero) bodyα) ▷W suc zero} (wko ∘ wk) ⟧S (Canon.Pt5.δ₂ H m ξ a â b b̂ c ĉ g ĝ f f̂ x x̂ h ĥ z ẑ k k̂)) ≅ᶠ snd ξ a â b b̂ c ĉ g ĝ f f̂ x x̂ h ĥ
    cellEq = hᶠ reflᶠ reflᶠ

    ----------------------------------------------------------------------
    -- The outer data come from K5.Step06's components of the translated
    -- point (its outer translations ĝ, f̂, ĥ, x̂, ĉ, …): the translated
    -- naturality of κ₃ (𝒞≈s natκ) identifies the outer projection with the
    -- translated lifted weakening at (Canon.Pt5.δ₂ H m ξ a â b b̂ c ĉ g ĝ f
    -- f̂ x x̂ h ĥ z ẑ k k̂), but that point keeps coercions along N₀ of the
    -- lifts which do not compute (hω by reflᶠ fails).

    α₀ : ⟦ Check.Assocᴸ ⟧T tt
    α₀ = snd (fst (fst (fst ξ)))
    y₀ : Ob
    y₀ = snd (fst (fst ξ))

    ----------------------------------------------------------------------
    -- The outer projection of the translated canonical point, from the
    -- components K5.Step06 gives (each fact applied directly; the point is
    -- named by K5.Step06's own δ₂ and Q*, and κ₃'s contexts are spelled as
    -- the facts spell them, or comparing the two spellings evaluates the
    -- translated substitution), and the outer data.

    ωEq₃ : ⟦ 𝒞S (𝒞p (ε ▷W suc zero)) ⟧S (⟦ 𝒞S {(ε ▷ ΠW (suc zero) bodyα) ▷W suc (suc zero)} {𝒞C (ε ▷W suc zero)} (Next.κ L₃) ⟧S (Canon.Pt5.δ₂ H m ξ a â b b̂ c ĉ g ĝ f f̂ x x̂ h ĥ z ẑ k k̂)) ≡ᶠ K4E.Pt.δ H m α₀ y₀ a â b b̂ c ĉ g ĝ f f̂ x x̂ h ĥ
    ωEq₃ = Canon.ωEq H m α₀ y₀ a â b b̂ c ĉ g ĝ f f̂ x x̂ h ĥ (⟦ 𝒞S {(ε ▷ ΠW (suc zero) bodyα) ▷W suc (suc zero)} {𝒞C (ε ▷W suc zero)} (Next.κ L₃) ⟧S (Canon.Pt5.δ₂ H m ξ a â b b̂ c ĉ g ĝ f f̂ x x̂ h ĥ z ẑ k k̂)) (⟦ 𝒞S (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero) ⟧S (Canon.Pt5.Q* H m ξ a â b b̂ c ĉ g ĝ f f̂ x x̂ h ĥ z ẑ k k̂))
             (Canon.Pt5.K3.Kpre H m ξ a â b b̂ c ĉ g ĝ f f̂ x x̂ h ĥ z ẑ k k̂ (Next.κ L₃) reflˢ reflˢ reflᵗ (π₁ (Next.κ L₃)) reflˢ reflˢ reflˢ reflᵗ (π₁ (π₁ (Next.κ L₃))) reflˢ reflˢ reflˢ reflᵗ (π₁ (π₁ (π₁ (Next.κ L₃)))) reflˢ reflˢ reflˢ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero) (τ {ε ▷ ΠW (suc zero) bodyα} zero) reflˢ reflˢ reflˢ reflᵗ (π₁ (τ {ε ▷ ΠW (suc zero) bodyα} zero)) reflˢ reflˢ reflˢ reflˢ) (Canon.Pt5.B3.Bb H m ξ a â b b̂ c ĉ g ĝ f f̂ x x̂ h ĥ z ẑ k k̂ (Canon.Pt5.Q* H m ξ a â b b̂ c ĉ g ĝ f f̂ x x̂ h ĥ z ẑ k k̂) (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero) reflˢ reflˢ reflᵗ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero)) reflˢ reflˢ reflˢ reflᵗ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero))) reflˢ reflˢ reflˢ reflᵗ (π₁ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero)))) reflˢ reflˢ reflˢ reflᵗ (π₁ (π₁ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero))))) reflˢ reflˢ reflˢ reflᵗ (π₁ (π₁ (π₁ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero)))))) reflˢ reflˢ reflˢ (π₁o (π₁ (π₁ (π₁ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero))))))) reflˢ reflˢ reflˢ reflᵗ (π₁ (π₁o (π₁ (π₁ (π₁ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero)))))))) reflˢ reflˢ reflˢ (π₁o (π₁ (π₁o (π₁ (π₁ (π₁ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero))))))))) reflˢ reflˢ reflˢ reflᵗ (π₁ (π₁o (π₁ (π₁o (π₁ (π₁ (π₁ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero)))))))))) reflˢ reflˢ reflˢ (π₁o (π₁ (π₁o (π₁ (π₁o (π₁ (π₁ (π₁ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero))))))))))) reflˢ reflˢ)
             (trᶠ (Canon.Pt5.B3.Bp19 H m ξ a â b b̂ c ĉ g ĝ f f̂ x x̂ h ĥ z ẑ k k̂ (Canon.Pt5.Q* H m ξ a â b b̂ c ĉ g ĝ f f̂ x x̂ h ĥ z ẑ k k̂) (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero) reflˢ reflˢ reflᵗ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero)) reflˢ reflˢ reflˢ reflᵗ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero))) reflˢ reflˢ reflˢ reflᵗ (π₁ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero)))) reflˢ reflˢ reflˢ reflᵗ (π₁ (π₁ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero))))) reflˢ reflˢ reflˢ reflᵗ (π₁ (π₁ (π₁ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero)))))) reflˢ reflˢ reflˢ (π₁o (π₁ (π₁ (π₁ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero))))))) reflˢ reflˢ reflˢ reflᵗ (π₁ (π₁o (π₁ (π₁ (π₁ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero)))))))) reflˢ reflˢ reflˢ (π₁o (π₁ (π₁o (π₁ (π₁ (π₁ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero))))))))) reflˢ reflˢ reflˢ reflᵗ (π₁ (π₁o (π₁ (π₁o (π₁ (π₁ (π₁ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero)))))))))) reflˢ reflˢ reflˢ (π₁o (π₁ (π₁o (π₁ (π₁o (π₁ (π₁ (π₁ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero))))))))))) reflˢ reflˢ) (Canon.Pt5.laQ H m ξ a â b b̂ c ĉ g ĝ f f̂ x x̂ h ĥ z ẑ k k̂)) (≅ᶠ-tr (Canon.Pt5.B3.Bp18 H m ξ a â b b̂ c ĉ g ĝ f f̂ x x̂ h ĥ z ẑ k k̂ (Canon.Pt5.Q* H m ξ a â b b̂ c ĉ g ĝ f f̂ x x̂ h ĥ z ẑ k k̂) (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero) reflˢ reflˢ reflᵗ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero)) reflˢ reflˢ reflˢ reflᵗ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero))) reflˢ reflˢ reflˢ reflᵗ (π₁ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero)))) reflˢ reflˢ reflˢ reflᵗ (π₁ (π₁ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero))))) reflˢ reflˢ reflˢ reflᵗ (π₁ (π₁ (π₁ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero)))))) reflˢ reflˢ reflˢ (π₁o (π₁ (π₁ (π₁ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero))))))) reflˢ reflˢ reflˢ reflᵗ (π₁ (π₁o (π₁ (π₁ (π₁ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero)))))))) reflˢ reflˢ reflˢ (π₁o (π₁ (π₁o (π₁ (π₁ (π₁ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero))))))))) reflˢ reflˢ reflˢ reflᵗ (π₁ (π₁o (π₁ (π₁o (π₁ (π₁ (π₁ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero)))))))))) reflˢ reflˢ reflˢ (π₁o (π₁ (π₁o (π₁ (π₁o (π₁ (π₁ (π₁ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero))))))))))) reflˢ reflˢ) (Canon.Pt5.LaQ H m ξ a â b b̂ c ĉ g ĝ f f̂ x x̂ h ĥ z ẑ k k̂))
             (trᶠ (Canon.Pt5.B3.Bp15 H m ξ a â b b̂ c ĉ g ĝ f f̂ x x̂ h ĥ z ẑ k k̂ (Canon.Pt5.Q* H m ξ a â b b̂ c ĉ g ĝ f f̂ x x̂ h ĥ z ẑ k k̂) (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero) reflˢ reflˢ reflᵗ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero)) reflˢ reflˢ reflˢ reflᵗ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero))) reflˢ reflˢ reflˢ reflᵗ (π₁ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero)))) reflˢ reflˢ reflˢ reflᵗ (π₁ (π₁ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero))))) reflˢ reflˢ reflˢ reflᵗ (π₁ (π₁ (π₁ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero)))))) reflˢ reflˢ reflˢ (π₁o (π₁ (π₁ (π₁ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero))))))) reflˢ reflˢ reflˢ reflᵗ (π₁ (π₁o (π₁ (π₁ (π₁ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero)))))))) reflˢ reflˢ reflˢ (π₁o (π₁ (π₁o (π₁ (π₁ (π₁ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero))))))))) reflˢ reflˢ reflˢ reflᵗ (π₁ (π₁o (π₁ (π₁o (π₁ (π₁ (π₁ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero)))))))))) reflˢ reflˢ reflˢ (π₁o (π₁ (π₁o (π₁ (π₁o (π₁ (π₁ (π₁ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero))))))))))) reflˢ reflˢ) (Canon.Pt5.lbQ H m ξ a â b b̂ c ĉ g ĝ f f̂ x x̂ h ĥ z ẑ k k̂)) (≅ᶠ-tr (Canon.Pt5.B3.Bp14 H m ξ a â b b̂ c ĉ g ĝ f f̂ x x̂ h ĥ z ẑ k k̂ (Canon.Pt5.Q* H m ξ a â b b̂ c ĉ g ĝ f f̂ x x̂ h ĥ z ẑ k k̂) (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero) reflˢ reflˢ reflᵗ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero)) reflˢ reflˢ reflˢ reflᵗ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero))) reflˢ reflˢ reflˢ reflᵗ (π₁ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero)))) reflˢ reflˢ reflˢ reflᵗ (π₁ (π₁ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero))))) reflˢ reflˢ reflˢ reflᵗ (π₁ (π₁ (π₁ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero)))))) reflˢ reflˢ reflˢ (π₁o (π₁ (π₁ (π₁ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero))))))) reflˢ reflˢ reflˢ reflᵗ (π₁ (π₁o (π₁ (π₁ (π₁ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero)))))))) reflˢ reflˢ reflˢ (π₁o (π₁ (π₁o (π₁ (π₁ (π₁ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero))))))))) reflˢ reflˢ reflˢ reflᵗ (π₁ (π₁o (π₁ (π₁o (π₁ (π₁ (π₁ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero)))))))))) reflˢ reflˢ reflˢ (π₁o (π₁ (π₁o (π₁ (π₁o (π₁ (π₁ (π₁ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero))))))))))) reflˢ reflˢ) (Canon.Pt5.LbQ H m ξ a â b b̂ c ĉ g ĝ f f̂ x x̂ h ĥ z ẑ k k̂))
             (trᶠ (Canon.Pt5.B3.Bp11 H m ξ a â b b̂ c ĉ g ĝ f f̂ x x̂ h ĥ z ẑ k k̂ (Canon.Pt5.Q* H m ξ a â b b̂ c ĉ g ĝ f f̂ x x̂ h ĥ z ẑ k k̂) (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero) reflˢ reflˢ reflᵗ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero)) reflˢ reflˢ reflˢ reflᵗ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero))) reflˢ reflˢ reflˢ reflᵗ (π₁ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero)))) reflˢ reflˢ reflˢ reflᵗ (π₁ (π₁ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero))))) reflˢ reflˢ reflˢ reflᵗ (π₁ (π₁ (π₁ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero)))))) reflˢ reflˢ reflˢ (π₁o (π₁ (π₁ (π₁ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero))))))) reflˢ reflˢ reflˢ reflᵗ (π₁ (π₁o (π₁ (π₁ (π₁ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero)))))))) reflˢ reflˢ reflˢ (π₁o (π₁ (π₁o (π₁ (π₁ (π₁ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero))))))))) reflˢ reflˢ reflˢ reflᵗ (π₁ (π₁o (π₁ (π₁o (π₁ (π₁ (π₁ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero)))))))))) reflˢ reflˢ reflˢ (π₁o (π₁ (π₁o (π₁ (π₁o (π₁ (π₁ (π₁ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero))))))))))) reflˢ reflˢ) (Canon.Pt5.lcQ H m ξ a â b b̂ c ĉ g ĝ f f̂ x x̂ h ĥ z ẑ k k̂)) (≅ᶠ-tr (Canon.Pt5.B3.Bp10 H m ξ a â b b̂ c ĉ g ĝ f f̂ x x̂ h ĥ z ẑ k k̂ (Canon.Pt5.Q* H m ξ a â b b̂ c ĉ g ĝ f f̂ x x̂ h ĥ z ẑ k k̂) (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero) reflˢ reflˢ reflᵗ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero)) reflˢ reflˢ reflˢ reflᵗ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero))) reflˢ reflˢ reflˢ reflᵗ (π₁ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero)))) reflˢ reflˢ reflˢ reflᵗ (π₁ (π₁ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero))))) reflˢ reflˢ reflˢ reflᵗ (π₁ (π₁ (π₁ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero)))))) reflˢ reflˢ reflˢ (π₁o (π₁ (π₁ (π₁ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero))))))) reflˢ reflˢ reflˢ reflᵗ (π₁ (π₁o (π₁ (π₁ (π₁ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero)))))))) reflˢ reflˢ reflˢ (π₁o (π₁ (π₁o (π₁ (π₁ (π₁ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero))))))))) reflˢ reflˢ reflˢ reflᵗ (π₁ (π₁o (π₁ (π₁o (π₁ (π₁ (π₁ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero)))))))))) reflˢ reflˢ reflˢ (π₁o (π₁ (π₁o (π₁ (π₁o (π₁ (π₁ (π₁ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero))))))))))) reflˢ reflˢ) (Canon.Pt5.LcQ H m ξ a â b b̂ c ĉ g ĝ f f̂ x x̂ h ĥ z ẑ k k̂))
             (≅ᶠ-tr (Canon.Pt5.B3.Bp7 H m ξ a â b b̂ c ĉ g ĝ f f̂ x x̂ h ĥ z ẑ k k̂ (Canon.Pt5.Q* H m ξ a â b b̂ c ĉ g ĝ f f̂ x x̂ h ĥ z ẑ k k̂) (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero) reflˢ reflˢ reflᵗ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero)) reflˢ reflˢ reflˢ reflᵗ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero))) reflˢ reflˢ reflˢ reflᵗ (π₁ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero)))) reflˢ reflˢ reflˢ reflᵗ (π₁ (π₁ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero))))) reflˢ reflˢ reflˢ reflᵗ (π₁ (π₁ (π₁ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero)))))) reflˢ reflˢ reflˢ (π₁o (π₁ (π₁ (π₁ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero))))))) reflˢ reflˢ reflˢ reflᵗ (π₁ (π₁o (π₁ (π₁ (π₁ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero)))))))) reflˢ reflˢ reflˢ (π₁o (π₁ (π₁o (π₁ (π₁ (π₁ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero))))))))) reflˢ reflˢ reflˢ reflᵗ (π₁ (π₁o (π₁ (π₁o (π₁ (π₁ (π₁ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero)))))))))) reflˢ reflˢ reflˢ (π₁o (π₁ (π₁o (π₁ (π₁o (π₁ (π₁ (π₁ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero))))))))))) reflˢ reflˢ) (Canon.Pt5.lgQ H m ξ a â b b̂ c ĉ g ĝ f f̂ x x̂ h ĥ z ẑ k k̂)) (≅ᶠ-tr (Canon.Pt5.B3.Bp6 H m ξ a â b b̂ c ĉ g ĝ f f̂ x x̂ h ĥ z ẑ k k̂ (Canon.Pt5.Q* H m ξ a â b b̂ c ĉ g ĝ f f̂ x x̂ h ĥ z ẑ k k̂) (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero) reflˢ reflˢ reflᵗ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero)) reflˢ reflˢ reflˢ reflᵗ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero))) reflˢ reflˢ reflˢ reflᵗ (π₁ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero)))) reflˢ reflˢ reflˢ reflᵗ (π₁ (π₁ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero))))) reflˢ reflˢ reflˢ reflᵗ (π₁ (π₁ (π₁ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero)))))) reflˢ reflˢ reflˢ (π₁o (π₁ (π₁ (π₁ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero))))))) reflˢ reflˢ reflˢ reflᵗ (π₁ (π₁o (π₁ (π₁ (π₁ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero)))))))) reflˢ reflˢ reflˢ (π₁o (π₁ (π₁o (π₁ (π₁ (π₁ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero))))))))) reflˢ reflˢ reflˢ reflᵗ (π₁ (π₁o (π₁ (π₁o (π₁ (π₁ (π₁ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero)))))))))) reflˢ reflˢ reflˢ (π₁o (π₁ (π₁o (π₁ (π₁o (π₁ (π₁ (π₁ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero))))))))))) reflˢ reflˢ) (Canon.Pt5.LgQ H m ξ a â b b̂ c ĉ g ĝ f f̂ x x̂ h ĥ z ẑ k k̂))
             (≅ᶠ-tr (Canon.Pt5.B3.Bp3 H m ξ a â b b̂ c ĉ g ĝ f f̂ x x̂ h ĥ z ẑ k k̂ (Canon.Pt5.Q* H m ξ a â b b̂ c ĉ g ĝ f f̂ x x̂ h ĥ z ẑ k k̂) (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero) reflˢ reflˢ reflᵗ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero)) reflˢ reflˢ reflˢ reflᵗ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero))) reflˢ reflˢ reflˢ reflᵗ (π₁ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero)))) reflˢ reflˢ reflˢ reflᵗ (π₁ (π₁ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero))))) reflˢ reflˢ reflˢ reflᵗ (π₁ (π₁ (π₁ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero)))))) reflˢ reflˢ reflˢ (π₁o (π₁ (π₁ (π₁ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero))))))) reflˢ reflˢ reflˢ reflᵗ (π₁ (π₁o (π₁ (π₁ (π₁ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero)))))))) reflˢ reflˢ reflˢ (π₁o (π₁ (π₁o (π₁ (π₁ (π₁ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero))))))))) reflˢ reflˢ reflˢ reflᵗ (π₁ (π₁o (π₁ (π₁o (π₁ (π₁ (π₁ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero)))))))))) reflˢ reflˢ reflˢ (π₁o (π₁ (π₁o (π₁ (π₁o (π₁ (π₁ (π₁ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero))))))))))) reflˢ reflˢ) (Canon.Pt5.lfQ H m ξ a â b b̂ c ĉ g ĝ f f̂ x x̂ h ĥ z ẑ k k̂)) (≅ᶠ-tr (Canon.Pt5.B3.Bp2 H m ξ a â b b̂ c ĉ g ĝ f f̂ x x̂ h ĥ z ẑ k k̂ (Canon.Pt5.Q* H m ξ a â b b̂ c ĉ g ĝ f f̂ x x̂ h ĥ z ẑ k k̂) (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero) reflˢ reflˢ reflᵗ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero)) reflˢ reflˢ reflˢ reflᵗ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero))) reflˢ reflˢ reflˢ reflᵗ (π₁ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero)))) reflˢ reflˢ reflˢ reflᵗ (π₁ (π₁ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero))))) reflˢ reflˢ reflˢ reflᵗ (π₁ (π₁ (π₁ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero)))))) reflˢ reflˢ reflˢ (π₁o (π₁ (π₁ (π₁ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero))))))) reflˢ reflˢ reflˢ reflᵗ (π₁ (π₁o (π₁ (π₁ (π₁ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero)))))))) reflˢ reflˢ reflˢ (π₁o (π₁ (π₁o (π₁ (π₁ (π₁ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero))))))))) reflˢ reflˢ reflˢ reflᵗ (π₁ (π₁o (π₁ (π₁o (π₁ (π₁ (π₁ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero)))))))))) reflˢ reflˢ reflˢ (π₁o (π₁ (π₁o (π₁ (π₁o (π₁ (π₁ (π₁ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero))))))))))) reflˢ reflˢ) (Canon.Pt5.LfQ H m ξ a â b b̂ c ĉ g ĝ f f̂ x x̂ h ĥ z ẑ k k̂))
             (Canon.Pt5.K3.Kp7 H m ξ a â b b̂ c ĉ g ĝ f f̂ x x̂ h ĥ z ẑ k k̂ (Next.κ L₃) reflˢ reflˢ reflᵗ (π₁ (Next.κ L₃)) reflˢ reflˢ reflˢ reflᵗ (π₁ (π₁ (Next.κ L₃))) reflˢ reflˢ reflˢ reflᵗ (π₁ (π₁ (π₁ (Next.κ L₃)))) reflˢ reflˢ reflˢ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero) (τ {ε ▷ ΠW (suc zero) bodyα} zero) reflˢ reflˢ reflˢ reflᵗ (π₁ (τ {ε ▷ ΠW (suc zero) bodyα} zero)) reflˢ reflˢ reflˢ reflˢ) (Canon.Pt5.K3.Kp6 H m ξ a â b b̂ c ĉ g ĝ f f̂ x x̂ h ĥ z ẑ k k̂ (Next.κ L₃) reflˢ reflˢ reflᵗ (π₁ (Next.κ L₃)) reflˢ reflˢ reflˢ reflᵗ (π₁ (π₁ (Next.κ L₃))) reflˢ reflˢ reflˢ reflᵗ (π₁ (π₁ (π₁ (Next.κ L₃)))) reflˢ reflˢ reflˢ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero) (τ {ε ▷ ΠW (suc zero) bodyα} zero) reflˢ reflˢ reflˢ reflᵗ (π₁ (τ {ε ▷ ΠW (suc zero) bodyα} zero)) reflˢ reflˢ reflˢ reflˢ) (Canon.Pt5.K3.Kp3 H m ξ a â b b̂ c ĉ g ĝ f f̂ x x̂ h ĥ z ẑ k k̂ (Next.κ L₃) reflˢ reflˢ reflᵗ (π₁ (Next.κ L₃)) reflˢ reflˢ reflˢ reflᵗ (π₁ (π₁ (Next.κ L₃))) reflˢ reflˢ reflˢ reflᵗ (π₁ (π₁ (π₁ (Next.κ L₃)))) reflˢ reflˢ reflˢ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero) (τ {ε ▷ ΠW (suc zero) bodyα} zero) reflˢ reflˢ reflˢ reflᵗ (π₁ (τ {ε ▷ ΠW (suc zero) bodyα} zero)) reflˢ reflˢ reflˢ reflˢ) (Canon.Pt5.K3.Kp2 H m ξ a â b b̂ c ĉ g ĝ f f̂ x x̂ h ĥ z ẑ k k̂ (Next.κ L₃) reflˢ reflˢ reflᵗ (π₁ (Next.κ L₃)) reflˢ reflˢ reflˢ reflᵗ (π₁ (π₁ (Next.κ L₃))) reflˢ reflˢ reflˢ reflᵗ (π₁ (π₁ (π₁ (Next.κ L₃)))) reflˢ reflˢ reflˢ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero) (τ {ε ▷ ΠW (suc zero) bodyα} zero) reflˢ reflˢ reflˢ reflᵗ (π₁ (τ {ε ▷ ΠW (suc zero) bodyα} zero)) reflˢ reflˢ reflˢ reflˢ)

    eŝ₀₃ : _
    eŝ₀₃ = eŝ₀ α₀ y₀ a â b b̂ c ĉ g ĝ f f̂ x x̂ h ĥ (⟦ 𝒞S {(ε ▷ ΠW (suc zero) bodyα) ▷W suc (suc zero)} {𝒞C (ε ▷W suc zero)} (Next.κ L₃) ⟧S (Canon.Pt5.δ₂ H m ξ a â b b̂ c ĉ g ĝ f f̂ x x̂ h ĥ z ẑ k k̂)) ωEq₃
    et̂₀₃ : _
    et̂₀₃ = et̂₀ α₀ y₀ a â b b̂ c ĉ g ĝ f f̂ x x̂ h ĥ (⟦ 𝒞S {(ε ▷ ΠW (suc zero) bodyα) ▷W suc (suc zero)} {𝒞C (ε ▷W suc zero)} (Next.κ L₃) ⟧S (Canon.Pt5.δ₂ H m ξ a â b b̂ c ĉ g ĝ f f̂ x x̂ h ĥ z ẑ k k̂)) ωEq₃
    eÂ₃ : _
    eÂ₃ = eÂ α₀ y₀ a â b b̂ c ĉ g ĝ f f̂ x x̂ h ĥ (⟦ 𝒞S {(ε ▷ ΠW (suc zero) bodyα) ▷W suc (suc zero)} {𝒞C (ε ▷W suc zero)} (Next.κ L₃) ⟧S (Canon.Pt5.δ₂ H m ξ a â b b̂ c ĉ g ĝ f f̂ x x̂ h ĥ z ẑ k k̂)) ωEq₃

    -- The family P̂ at the translated canonical point (P̂Eq at its
    -- components, each fact applied directly).
    P̂₃ : _
    P̂₃ = P̂Eq α₀ y₀ z x c ẑ x̂ ĉ k k̂ (g ⊙ (f ⊙ (h ⊙ k))) (Canon.Pt5.Tmgfh H m ξ a â b b̂ c ĉ g ĝ f f̂ x x̂ h ĥ z ẑ k k̂) (⟦ 𝒞S {(ε ▷ ΠW (suc zero) bodyα) ▷W suc (suc zero)} {𝒞C (ε ▷W suc zero)} (Next.κ L₃) ⟧S (Canon.Pt5.δ₂ H m ξ a â b b̂ c ĉ g ĝ f f̂ x x̂ h ĥ z ẑ k k̂)) (⟦ 𝒞S (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero) ⟧S (Canon.Pt5.Q* H m ξ a â b b̂ c ĉ g ĝ f f̂ x x̂ h ĥ z ẑ k k̂))
           (Canon.Pt5.K3.Kpre H m ξ a â b b̂ c ĉ g ĝ f f̂ x x̂ h ĥ z ẑ k k̂ (Next.κ L₃) reflˢ reflˢ reflᵗ (π₁ (Next.κ L₃)) reflˢ reflˢ reflˢ reflᵗ (π₁ (π₁ (Next.κ L₃))) reflˢ reflˢ reflˢ reflᵗ (π₁ (π₁ (π₁ (Next.κ L₃)))) reflˢ reflˢ reflˢ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero) (τ {ε ▷ ΠW (suc zero) bodyα} zero) reflˢ reflˢ reflˢ reflᵗ (π₁ (τ {ε ▷ ΠW (suc zero) bodyα} zero)) reflˢ reflˢ reflˢ reflˢ)
           (Canon.Pt5.B3.Bb H m ξ a â b b̂ c ĉ g ĝ f f̂ x x̂ h ĥ z ẑ k k̂ (Canon.Pt5.Q* H m ξ a â b b̂ c ĉ g ĝ f f̂ x x̂ h ĥ z ẑ k k̂) (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero) reflˢ reflˢ reflᵗ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero)) reflˢ reflˢ reflˢ reflᵗ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero))) reflˢ reflˢ reflˢ reflᵗ (π₁ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero)))) reflˢ reflˢ reflˢ reflᵗ (π₁ (π₁ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero))))) reflˢ reflˢ reflˢ reflᵗ (π₁ (π₁ (π₁ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero)))))) reflˢ reflˢ reflˢ (π₁o (π₁ (π₁ (π₁ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero))))))) reflˢ reflˢ reflˢ reflᵗ (π₁ (π₁o (π₁ (π₁ (π₁ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero)))))))) reflˢ reflˢ reflˢ (π₁o (π₁ (π₁o (π₁ (π₁ (π₁ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero))))))))) reflˢ reflˢ reflˢ reflᵗ (π₁ (π₁o (π₁ (π₁o (π₁ (π₁ (π₁ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero)))))))))) reflˢ reflˢ reflˢ (π₁o (π₁ (π₁o (π₁ (π₁o (π₁ (π₁ (π₁ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero))))))))))) reflˢ reflˢ)
           (trᶠ (Canon.Pt5.B3.Bp21 H m ξ a â b b̂ c ĉ g ĝ f f̂ x x̂ h ĥ z ẑ k k̂ (Canon.Pt5.Q* H m ξ a â b b̂ c ĉ g ĝ f f̂ x x̂ h ĥ z ẑ k k̂) (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero) reflˢ reflˢ reflᵗ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero)) reflˢ reflˢ reflˢ reflᵗ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero))) reflˢ reflˢ reflˢ reflᵗ (π₁ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero)))) reflˢ reflˢ reflˢ reflᵗ (π₁ (π₁ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero))))) reflˢ reflˢ reflˢ reflᵗ (π₁ (π₁ (π₁ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero)))))) reflˢ reflˢ reflˢ (π₁o (π₁ (π₁ (π₁ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero))))))) reflˢ reflˢ reflˢ reflᵗ (π₁ (π₁o (π₁ (π₁ (π₁ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero)))))))) reflˢ reflˢ reflˢ (π₁o (π₁ (π₁o (π₁ (π₁ (π₁ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero))))))))) reflˢ reflˢ reflˢ reflᵗ (π₁ (π₁o (π₁ (π₁o (π₁ (π₁ (π₁ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero)))))))))) reflˢ reflˢ reflˢ (π₁o (π₁ (π₁o (π₁ (π₁o (π₁ (π₁ (π₁ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero))))))))))) reflˢ reflˢ) (Canon.Pt5.lzQ H m ξ a â b b̂ c ĉ g ĝ f f̂ x x̂ h ĥ z ẑ k k̂))
           (≅ᶠ-tr (Canon.Pt5.B3.Bp20 H m ξ a â b b̂ c ĉ g ĝ f f̂ x x̂ h ĥ z ẑ k k̂ (Canon.Pt5.Q* H m ξ a â b b̂ c ĉ g ĝ f f̂ x x̂ h ĥ z ẑ k k̂) (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero) reflˢ reflˢ reflᵗ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero)) reflˢ reflˢ reflˢ reflᵗ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero))) reflˢ reflˢ reflˢ reflᵗ (π₁ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero)))) reflˢ reflˢ reflˢ reflᵗ (π₁ (π₁ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero))))) reflˢ reflˢ reflˢ reflᵗ (π₁ (π₁ (π₁ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero)))))) reflˢ reflˢ reflˢ (π₁o (π₁ (π₁ (π₁ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero))))))) reflˢ reflˢ reflˢ reflᵗ (π₁ (π₁o (π₁ (π₁ (π₁ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero)))))))) reflˢ reflˢ reflˢ (π₁o (π₁ (π₁o (π₁ (π₁ (π₁ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero))))))))) reflˢ reflˢ reflˢ reflᵗ (π₁ (π₁o (π₁ (π₁o (π₁ (π₁ (π₁ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero)))))))))) reflˢ reflˢ reflˢ (π₁o (π₁ (π₁o (π₁ (π₁o (π₁ (π₁ (π₁ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero))))))))))) reflˢ reflˢ) (Canon.Pt5.LzQ H m ξ a â b b̂ c ĉ g ĝ f f̂ x x̂ h ĥ z ẑ k k̂))
           (trᶠ (Canon.Pt5.B3.Bp11 H m ξ a â b b̂ c ĉ g ĝ f f̂ x x̂ h ĥ z ẑ k k̂ (Canon.Pt5.Q* H m ξ a â b b̂ c ĉ g ĝ f f̂ x x̂ h ĥ z ẑ k k̂) (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero) reflˢ reflˢ reflᵗ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero)) reflˢ reflˢ reflˢ reflᵗ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero))) reflˢ reflˢ reflˢ reflᵗ (π₁ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero)))) reflˢ reflˢ reflˢ reflᵗ (π₁ (π₁ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero))))) reflˢ reflˢ reflˢ reflᵗ (π₁ (π₁ (π₁ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero)))))) reflˢ reflˢ reflˢ (π₁o (π₁ (π₁ (π₁ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero))))))) reflˢ reflˢ reflˢ reflᵗ (π₁ (π₁o (π₁ (π₁ (π₁ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero)))))))) reflˢ reflˢ reflˢ (π₁o (π₁ (π₁o (π₁ (π₁ (π₁ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero))))))))) reflˢ reflˢ reflˢ reflᵗ (π₁ (π₁o (π₁ (π₁o (π₁ (π₁ (π₁ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero)))))))))) reflˢ reflˢ reflˢ (π₁o (π₁ (π₁o (π₁ (π₁o (π₁ (π₁ (π₁ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero))))))))))) reflˢ reflˢ) (Canon.Pt5.lcQ H m ξ a â b b̂ c ĉ g ĝ f f̂ x x̂ h ĥ z ẑ k k̂))
           (≅ᶠ-tr (Canon.Pt5.B3.Bp10 H m ξ a â b b̂ c ĉ g ĝ f f̂ x x̂ h ĥ z ẑ k k̂ (Canon.Pt5.Q* H m ξ a â b b̂ c ĉ g ĝ f f̂ x x̂ h ĥ z ẑ k k̂) (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero) reflˢ reflˢ reflᵗ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero)) reflˢ reflˢ reflˢ reflᵗ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero))) reflˢ reflˢ reflˢ reflᵗ (π₁ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero)))) reflˢ reflˢ reflˢ reflᵗ (π₁ (π₁ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero))))) reflˢ reflˢ reflˢ reflᵗ (π₁ (π₁ (π₁ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero)))))) reflˢ reflˢ reflˢ (π₁o (π₁ (π₁ (π₁ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero))))))) reflˢ reflˢ reflˢ reflᵗ (π₁ (π₁o (π₁ (π₁ (π₁ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero)))))))) reflˢ reflˢ reflˢ (π₁o (π₁ (π₁o (π₁ (π₁ (π₁ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero))))))))) reflˢ reflˢ reflˢ reflᵗ (π₁ (π₁o (π₁ (π₁o (π₁ (π₁ (π₁ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero)))))))))) reflˢ reflˢ reflˢ (π₁o (π₁ (π₁o (π₁ (π₁o (π₁ (π₁ (π₁ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero))))))))))) reflˢ reflˢ) (Canon.Pt5.LcQ H m ξ a â b b̂ c ĉ g ĝ f f̂ x x̂ h ĥ z ẑ k k̂))
           (≅ᶠ-tr (Canon.Pt5.B3.Bp9 H m ξ a â b b̂ c ĉ g ĝ f f̂ x x̂ h ĥ z ẑ k k̂ (Canon.Pt5.Q* H m ξ a â b b̂ c ĉ g ĝ f f̂ x x̂ h ĥ z ẑ k k̂) (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero) reflˢ reflˢ reflᵗ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero)) reflˢ reflˢ reflˢ reflᵗ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero))) reflˢ reflˢ reflˢ reflᵗ (π₁ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero)))) reflˢ reflˢ reflˢ reflᵗ (π₁ (π₁ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero))))) reflˢ reflˢ reflˢ reflᵗ (π₁ (π₁ (π₁ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero)))))) reflˢ reflˢ reflˢ (π₁o (π₁ (π₁ (π₁ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero))))))) reflˢ reflˢ reflˢ reflᵗ (π₁ (π₁o (π₁ (π₁ (π₁ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero)))))))) reflˢ reflˢ reflˢ (π₁o (π₁ (π₁o (π₁ (π₁ (π₁ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero))))))))) reflˢ reflˢ reflˢ reflᵗ (π₁ (π₁o (π₁ (π₁o (π₁ (π₁ (π₁ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero)))))))))) reflˢ reflˢ reflˢ (π₁o (π₁ (π₁o (π₁ (π₁o (π₁ (π₁ (π₁ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero))))))))))) reflˢ reflˢ) (Canon.Pt5.IgfhQ H m ξ a â b b̂ c ĉ g ĝ f f̂ x x̂ h ĥ z ẑ k k̂))
           (≅ᶠ-tr (Canon.Pt5.B3.Bp8 H m ξ a â b b̂ c ĉ g ĝ f f̂ x x̂ h ĥ z ẑ k k̂ (Canon.Pt5.Q* H m ξ a â b b̂ c ĉ g ĝ f f̂ x x̂ h ĥ z ẑ k k̂) (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero) reflˢ reflˢ reflᵗ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero)) reflˢ reflˢ reflˢ reflᵗ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero))) reflˢ reflˢ reflˢ reflᵗ (π₁ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero)))) reflˢ reflˢ reflˢ reflᵗ (π₁ (π₁ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero))))) reflˢ reflˢ reflˢ reflᵗ (π₁ (π₁ (π₁ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero)))))) reflˢ reflˢ reflˢ (π₁o (π₁ (π₁ (π₁ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero))))))) reflˢ reflˢ reflˢ reflᵗ (π₁ (π₁o (π₁ (π₁ (π₁ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero)))))))) reflˢ reflˢ reflˢ (π₁o (π₁ (π₁o (π₁ (π₁ (π₁ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero))))))))) reflˢ reflˢ reflˢ reflᵗ (π₁ (π₁o (π₁ (π₁o (π₁ (π₁ (π₁ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero)))))))))) reflˢ reflˢ reflˢ (π₁o (π₁ (π₁o (π₁ (π₁o (π₁ (π₁ (π₁ (π₁ (π₁ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero))))))))))) reflˢ reflˢ) (Canon.Pt5.CgfhQ H m ξ a â b b̂ c ĉ g ĝ f f̂ x x̂ h ĥ z ẑ k k̂))
           (Canon.Pt5.K3.Kp7 H m ξ a â b b̂ c ĉ g ĝ f f̂ x x̂ h ĥ z ẑ k k̂ (Next.κ L₃) reflˢ reflˢ reflᵗ (π₁ (Next.κ L₃)) reflˢ reflˢ reflˢ reflᵗ (π₁ (π₁ (Next.κ L₃))) reflˢ reflˢ reflˢ reflᵗ (π₁ (π₁ (π₁ (Next.κ L₃)))) reflˢ reflˢ reflˢ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero) (τ {ε ▷ ΠW (suc zero) bodyα} zero) reflˢ reflˢ reflˢ reflᵗ (π₁ (τ {ε ▷ ΠW (suc zero) bodyα} zero)) reflˢ reflˢ reflˢ reflˢ) (Canon.Pt5.K3.Kp6 H m ξ a â b b̂ c ĉ g ĝ f f̂ x x̂ h ĥ z ẑ k k̂ (Next.κ L₃) reflˢ reflˢ reflᵗ (π₁ (Next.κ L₃)) reflˢ reflˢ reflˢ reflᵗ (π₁ (π₁ (Next.κ L₃))) reflˢ reflˢ reflˢ reflᵗ (π₁ (π₁ (π₁ (Next.κ L₃)))) reflˢ reflˢ reflˢ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero) (τ {ε ▷ ΠW (suc zero) bodyα} zero) reflˢ reflˢ reflˢ reflᵗ (π₁ (τ {ε ▷ ΠW (suc zero) bodyα} zero)) reflˢ reflˢ reflˢ reflˢ) (Canon.Pt5.K3.Kp5 H m ξ a â b b̂ c ĉ g ĝ f f̂ x x̂ h ĥ z ẑ k k̂ (Next.κ L₃) reflˢ reflˢ reflᵗ (π₁ (Next.κ L₃)) reflˢ reflˢ reflˢ reflᵗ (π₁ (π₁ (Next.κ L₃))) reflˢ reflˢ reflˢ reflᵗ (π₁ (π₁ (π₁ (Next.κ L₃)))) reflˢ reflˢ reflˢ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero) (τ {ε ▷ ΠW (suc zero) bodyα} zero) reflˢ reflˢ reflˢ reflᵗ (π₁ (τ {ε ▷ ΠW (suc zero) bodyα} zero)) reflˢ reflˢ reflˢ reflˢ) (Canon.Pt5.K3.Kp4 H m ξ a â b b̂ c ĉ g ĝ f f̂ x x̂ h ĥ z ẑ k k̂ (Next.κ L₃) reflˢ reflˢ reflᵗ (π₁ (Next.κ L₃)) reflˢ reflˢ reflˢ reflᵗ (π₁ (π₁ (Next.κ L₃))) reflˢ reflˢ reflˢ reflᵗ (π₁ (π₁ (π₁ (Next.κ L₃)))) reflˢ reflˢ reflˢ (SC.Canon.κ {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ zero) (τ {ε ▷ ΠW (suc zero) bodyα} zero) reflˢ reflˢ reflˢ reflᵗ (π₁ (τ {ε ▷ ΠW (suc zero) bodyα} zero)) reflˢ reflˢ reflˢ reflˢ)

    ----------------------------------------------------------------------
    -- The level-5 body at κ₃ in clean form: Asm at the facts above, with
    -- the hats as parameters.  The clean q̂₀ is the cell at the
    -- substituted point (cellEq: α̃ applied to δ₂'s translated word) and
    -- the clean e′ is p, each coerced to its clean type.  The hats'
    -- facts are body₃'s arguments, typed by Asm: stated here, the
    -- implicit types of their ≅ᶠ come out reduced (the hat's type as
    -- PF's unfolding, the translated term's through IdTr.Y), and the
    -- comparison with Asm's exhausts memory.  The clean composites in
    -- the hats' types are the facts' own names (ŝc, t̂c, pS, pT), for
    -- the same reason.

    module Body₃ (p : ⟦ 𝒞T bodyα [ _,_ {Δ = (ε ▷ ΠW (suc zero) bodyα) ▷W suc (suc zero)} {A = bodyα [ 𝒞p (ε ▷W suc zero) ]T} (Next.κ L₃) (Next.u L₃) ]T
                       [ 𝒞p ((ε ▷ ΠW (suc zero) bodyα) ▷W suc (suc zero)) ]T ⟧T (Canon.Pt5.δ₂ H m ξ a â b b̂ c ĉ g ĝ f f̂ x x̂ h ĥ z ẑ k k̂))
                 (ŝ̂' : PF α₀ y₀ z x c ẑ x̂ ĉ k k̂ (g ⊙ (f ⊙ (h ⊙ k))) (Canon.Pt5.Tmgfh H m ξ a â b b̂ c ĉ g ĝ f f̂ x x̂ h ĥ z ẑ k k̂) ((g ⊙ f) ⊙ h) (ŝc α₀ y₀ a â b b̂ c ĉ g ĝ f f̂ x x̂ h ĥ) pS)
                 (p̂' : PF α₀ y₀ z x c ẑ x̂ ĉ k k̂ (g ⊙ (f ⊙ (h ⊙ k))) (Canon.Pt5.Tmgfh H m ξ a â b b̂ c ĉ g ĝ f f̂ x x̂ h ĥ z ẑ k k̂) (g ⊙ (f ⊙ h)) (t̂c α₀ y₀ a â b b̂ c ĉ g ĝ f f̂ x x̂ h ĥ) pT) where

      body₃ : _
      body₃ = λ hŝ hp → Asm.body {ε} {bodyα} {hom x₇ c₇} {(g₇ · f₇) · h₇} {g₇ · (f₇ · h₇)} reflˢ (Next.κ L₃) (Next.u L₃) reflˢ
                       (Canon.Pt5.δ₂ H m ξ a â b b̂ c ĉ g ĝ f f̂ x x̂ h ĥ z ẑ k k̂) p (⟦ 𝒞S {(ε ▷ ΠW (suc zero) bodyα) ▷W suc (suc zero)} {𝒞C (ε ▷W suc zero)} (Next.κ L₃) ⟧S (Canon.Pt5.δ₂ H m ξ a â b b̂ c ĉ g ĝ f f̂ x x̂ h ĥ z ẑ k k̂)) reflᶠ (⟦ 𝒞p (𝒞C (ε ▷W suc zero)) ⟧S (⟦ 𝒞S {(ε ▷ ΠW (suc zero) bodyα) ▷W suc (suc zero)} {𝒞C (ε ▷W suc zero)} (Next.κ L₃) ⟧S (Canon.Pt5.δ₂ H m ξ a â b b̂ c ĉ g ĝ f f̂ x x̂ h ĥ z ẑ k k̂))) reflᶠ
                       (IB.eA₀ (Next.κ L₃) (Next.u L₃) κu5) eÂ₃ (IB.ePδ (Next.κ L₃) (Next.u L₃) κu5) P̂₃
                       (IB.es₀ (Next.κ L₃) (Next.u L₃) κu5) (IB.et₀ (Next.κ L₃) (Next.u L₃) κu5) eŝ₀₃ et̂₀₃
                       (IB.eps (Next.κ L₃) (Next.u L₃) κu5) (IB.ept (Next.κ L₃) (Next.u L₃) κu5) (IB.eV (Next.κ L₃) (Next.u L₃) κu5)
                       ŝ̂' hŝ p̂' hp

  ----------------------------------------------------------------------
  -- Step 6 in Cells.K4K5K6's own terms (K5.Step17.K5Al.toK5B): at a point whose
  -- base associator is the associator itself, as the canonical point's
  -- is, the level-5 body is K5B.Body's shape with Cells.K4K5K6's lifts V,
  -- paths L₄ and R₄, and T₃; the hats, the translated associator square
  -- and the pentagon cell remain abstract (K5Al.toK5B-β: Cells.K4K5K6's own
  -- ones give K5B.Body on the nose).

  module Pt5ᶜ (α : ⟦ Check.Assocᴸ ⟧T tt) (y₀ : Ob) (α̃ : ⟦ 𝒞T (ΠW (suc zero) bodyα) ⟧T (((tt , α) , y₀) , α))
              (a : Ob) (â : H y₀ a) (b : Ob) (b̂ : H y₀ b) (c : Ob) (ĉ : H y₀ c)
              (g : H b c) (ĝ : g ⊙ b̂ ≡ ĉ) (f : H a b) (f̂ : f ⊙ â ≡ b̂)
              (x : Ob) (x̂ : H y₀ x) (h : H x a) (ĥ : h ⊙ x̂ ≡ â)
              (z : Ob) (ẑ : H y₀ z) (k : H z x) (k̂ : k ⊙ ẑ ≡ x̂) where

    module P = Pt5 ((((tt , α) , y₀) , α) , α̃) a â b b̂ c ĉ g ĝ f f̂ x x̂ h ĥ z ẑ k k̂
