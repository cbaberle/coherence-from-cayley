{-# OPTIONS --two-level --without-K #-}

------------------------------------------------------------------------
-- The body of a cell, translated twice, at a substituted point is the
-- twice-translated identity type at the components of that point.
--
--   G.PtId     the point of the translated identity type that the clauses
--              of 𝒞T produce from a point Q and a value w;
--   GP.P2–P4   the components of PtId Q w are those of Q and w;
--   Ch         the same for a type that is syntactically equal to an
--              identity type, at a variable substitution;
--   ChP.bodyC  at a pair (T , V), the twice-translated body is BodyF of
--              K5.Step05 at clean data, from facts at point variables D̄
--              (the translated point) and ῑ (its inner projection) and a
--              fact about the translated V.
--
-- Everything is stated at generic syntax and with explicit endpoints, and
-- composed by trᶠ with syntactically equal middle terms: an argument left to
-- unification makes the checker reduce both sides, and at a closed instance
-- that evaluates the translated canonical substitution and the coercions
-- along its naturality.
--
-- PtId Q w, the point the clauses of 𝒞T produce from (Q , w), has the
-- components of Q and w up to the coercions of the translated conversion
-- substitution cc Id[] (P2 judgmentally; P3 by SPairG-snd, coeG-β and vzG-β;
-- P4 by ptSub of K5.Step04).  These are proved without lazyᶠ unfolded:
-- unfolded, its congruences compute and the comparison of the coercions'
-- paths does not finish.
------------------------------------------------------------------------

module Cayley.Correctness.K5.Step07 where

open import Agda.Primitive
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
open import Agda.Builtin.Unit
open import Cayley.Correctness.Syntax.Base
open Syntax
open import Cayley.Correctness.Syntax.Conversions
open import Cayley.Correctness.Translation.Translation
open import Cayley.Correctness.Translation.Kernel using (SPairG)
open import Cayley.Correctness.Translation.Generic using (module IdTr)
open import Cayley.Correctness.Translation.Words
open AssocWord
open import Cayley.Correctness.Evaluation.Generic
open import Cayley.Correctness.Evaluation.GenericConstructors
open import Cayley.Correctness.K5.Step04
open import Cayley.Correctness.K5.Step05

-- A coercion behind an opaque name: the clean e′ and q̂₀ of a body are
-- retype of a type path built from its facts, so that a statement that
-- meets them unifies with the name, never with the facts' proofs.
opaque
  retype : {A B : Set} → A ≡ᶠ B → A → B
  retype P x = coeᶠ P x

opaque
  unfolding retype
  retype≅ : {A B : Set} (P : A ≡ᶠ B) (x : A) → retype P x ≅ᶠ x
  retype≅ reflᶠ x = hᶠ reflᶠ reflᶠ

module _ {Ob : Set} (H : Ob → Ob → Set) (m : (a b c : Ob) → H b c → H a b → H a c) where

  open Interp H m
  open Ev H m

  ----------------------------------------------------------------------
  -- Generic helpers.

  -- The second component of a translated pair (Translation.Kernel.SPairG).
  SPairG-snd : {Y X : Con} {A₀ : Ty X} (T : Ty (X ▷ A₀)) (ρ : Sub Y X) {B : Ty Y} (e : B ≈ A₀ [ ρ ]T) (u : Tm Y B)
               (û : Tm Y (T [ ρ ↑ ∘ (wk , coe ([]≈ e) vz) ]T [ ⟨ u ⟩ ]T)) (P : ⟦ Y ⟧C)
             → snd (⟦ SPairG T ρ e u û ⟧S P) ≅ᶠ ⟦ û ⟧t P
  SPairG-snd T ρ e u û P =
    coe≅ᶠ (hap ⟦ tr≈ [∘] ([≈s] {A = T} (lift⟨⟩ e {u = u} {u' = coe e u} (≅sym (≅coe {e = e} {t = u})))) ⟧≈ P) (⟦ û ⟧t P)

  -- The second component of a translated conversion substitution.
  ccSnd : {Γ : Con} {A B : Ty Γ} (d : A ≈ B) (X : ⟦ 𝒞C (Γ ▷ A) ⟧C)
        → snd (⟦ 𝒞S (cc d) ⟧S X) ≅ᶠ ⟦ 𝒞t (coe ([]≈ d) vz) ⟧t X
  ccSnd {Γ} {A} {B} d X =
    SPairG-snd (𝒞T B) (𝒞S (wk {A = A})) (N₀ (wk {A = A}) {A = B}) (coe ([]≈ d) vz [ 𝒞p (Γ ▷ A) ]t) (𝒞t (coe ([]≈ d) vz)) X

  castQ : {Y : Con} {A B : Ty Y} → A ≡ˢ B → ⟦ 𝒞C (𝒞C Y ▷ A [ 𝒞p Y ]T) ⟧C → ⟦ 𝒞C (𝒞C Y ▷ B [ 𝒞p Y ]T) ⟧C
  castQ reflˢ Q = Q

  castW : {Y : Con} {A B : Ty Y} (eq : A ≡ˢ B) (Q : ⟦ 𝒞C (𝒞C Y ▷ A [ 𝒞p Y ]T) ⟧C)
        → ⟦ 𝒞T A [ 𝒞p (𝒞C Y ▷ A [ 𝒞p Y ]T) ]T ⟧T Q → ⟦ 𝒞T B [ 𝒞p (𝒞C Y ▷ B [ 𝒞p Y ]T) ]T ⟧T (castQ eq Q)
  castW reflˢ Q w = w

  TyCast2 : {Y : Con} {A B : Ty Y} (eq : A ≡ˢ B) (Q : ⟦ 𝒞C (𝒞C Y ▷ A [ 𝒞p Y ]T) ⟧C)
            (w : ⟦ 𝒞T A [ 𝒞p (𝒞C Y ▷ A [ 𝒞p Y ]T) ]T ⟧T Q)
          → ⟦ 𝒞T (𝒞T A) ⟧T (Q , w) ≡ᶠ ⟦ 𝒞T (𝒞T B) ⟧T (castQ eq Q , castW eq Q w)
  TyCast2 reflˢ Q w = reflᶠ

  castQSnd : {Y : Con} {A B : Ty Y} (eq : A ≡ˢ B) (Q : ⟦ 𝒞C (𝒞C Y ▷ A [ 𝒞p Y ]T) ⟧C) → snd (castQ eq Q) ≅ᶠ snd Q
  castQSnd reflˢ Q = hᶠ reflᶠ reflᶠ

  castW≅ : {Y : Con} {A B : Ty Y} (eq : A ≡ˢ B) (Q : ⟦ 𝒞C (𝒞C Y ▷ A [ 𝒞p Y ]T) ⟧C)
           (w : ⟦ 𝒞T A [ 𝒞p (𝒞C Y ▷ A [ 𝒞p Y ]T) ]T ⟧T Q) → castW eq Q w ≅ᶠ w
  castW≅ reflˢ Q w = hᶠ reflᶠ reflᶠ

  castQFst : {Y : Con} {A B : Ty Y} (eq : A ≡ˢ B) (Q : ⟦ 𝒞C (𝒞C Y ▷ A [ 𝒞p Y ]T) ⟧C) → fst (fst (castQ eq Q)) ≡ᶠ fst (fst Q)
  castQFst reflˢ Q = reflᶠ

  castQFstSnd : {Y : Con} {A B : Ty Y} (eq : A ≡ˢ B) (Q : ⟦ 𝒞C (𝒞C Y ▷ A [ 𝒞p Y ]T) ⟧C) → snd (fst (castQ eq Q)) ≅ᶠ snd (fst Q)
  castQFstSnd reflˢ Q = hᶠ reflᶠ reflᶠ

  ----------------------------------------------------------------------
  -- The twice-translated identity type at a point (Q , w).

  module G {Y : Con} {C : Ty Y} {u v : Tm Y C} where

    -- The clause of 𝒞T for identity types.
    J0 : (Q : ⟦ 𝒞C (𝒞C Y ▷ Id C u v [ 𝒞p Y ]T) ⟧C) (w : ⟦ 𝒞T (Id C u v) [ 𝒞p (𝒞C Y ▷ Id C u v [ 𝒞p Y ]T) ]T ⟧T Q)
       → ⟦ 𝒞T (𝒞T (Id C u v)) ⟧T (Q , w)
         ≡ᶠ ⟦ 𝒞T (IdTr.IdT (𝒞T C) (u [ 𝒞p Y ]t) (v [ 𝒞p Y ]t) (𝒞t u) (𝒞t v) [ cc Id[] ]T) ⟧T (Q , w)
    J0 Q w = reflᶠ

    -- The point of the translated identity type, after the clauses.
    PtId : (Q : ⟦ 𝒞C (𝒞C Y ▷ Id C u v [ 𝒞p Y ]T) ⟧C) (w : ⟦ 𝒞T (Id C u v) [ 𝒞p (𝒞C Y ▷ Id C u v [ 𝒞p Y ]T) ]T ⟧T Q)
         → ⟦ 𝒞C (IdTr.Y (𝒞T C) (u [ 𝒞p Y ]t) (v [ 𝒞p Y ]t) (𝒞t u) (𝒞t v))
             ▷ IdTr.IdT (𝒞T C) (u [ 𝒞p Y ]t) (v [ 𝒞p Y ]t) (𝒞t u) (𝒞t v) [ 𝒞p (IdTr.Y (𝒞T C) (u [ 𝒞p Y ]t) (v [ 𝒞p Y ]t) (𝒞t u) (𝒞t v)) ]T ⟧C
    PtId Q w = ⟦ 𝒞S (cc Id[]) ↑ ∘ (wk , coe ([]≈ (N₀ (cc Id[]) {A = IdTr.IdT (𝒞T C) (u [ 𝒞p Y ]t) (v [ 𝒞p Y ]t) (𝒞t u) (𝒞t v)})) vz) ⟧S (Q , w)

    -- The substitution clause, at cc Id[].
    J1 : (Q : ⟦ 𝒞C (𝒞C Y ▷ Id C u v [ 𝒞p Y ]T) ⟧C) (w : ⟦ 𝒞T (Id C u v) [ 𝒞p (𝒞C Y ▷ Id C u v [ 𝒞p Y ]T) ]T ⟧T Q)
       → ⟦ 𝒞T (IdTr.IdT (𝒞T C) (u [ 𝒞p Y ]t) (v [ 𝒞p Y ]t) (𝒞t u) (𝒞t v) [ cc Id[] ]T) ⟧T (Q , w)
         ≡ᶠ ⟦ 𝒞T (IdTr.IdT (𝒞T C) (u [ 𝒞p Y ]t) (v [ 𝒞p Y ]t) (𝒞t u) (𝒞t v)) ⟧T (PtId Q w)
    J1 Q w = reflᶠ

  -- The components of PtId Q w.
  module GP {Y : Con} {C : Ty Y} {u v : Tm Y C} (Q : ⟦ 𝒞C (𝒞C Y ▷ Id C u v [ 𝒞p Y ]T) ⟧C)
            (w : ⟦ 𝒞T (Id C u v) [ 𝒞p (𝒞C Y ▷ Id C u v [ 𝒞p Y ]T) ]T ⟧T Q) where

    module GC = G {Y} {C} {u} {v}

    P2 : snd (fst (fst (GC.PtId Q w))) ≅ᶠ snd (fst Q)
    P2 = hᶠ reflᶠ reflᶠ

    P3 : snd (fst (GC.PtId Q w)) ≅ᶠ snd Q
    P3 = ≅ᶠ-tr (ccSnd (Id[] {A = C} {s = u} {t = v} {σ = 𝒞p Y}) X)
               (≅ᶠ-tr (EvG.coeG-β H m E (vz {𝒞C Y} {A₁}) (𝒞p (𝒞C Y ▷ A₁)) (𝒞T (A₁ [ wk ]T)) (𝒞T (B₁ [ wk ]T)) (𝒞≈ E) (𝒞t (vz {𝒞C Y} {A₁})) X)
                      (EvG.vzG-β H m A₁ (𝒞p (𝒞C Y)) (𝒞T A₁) (N₀ (wk {A = A₁})) (fst (fst X)) (snd (fst X)) (snd X)))
      where
        A₁ = Id C u v [ 𝒞p Y ]T
        B₁ = Id (C [ 𝒞p Y ]T) (u [ 𝒞p Y ]t) (v [ 𝒞p Y ]t)
        E : A₁ [ wk {A = A₁} ]T ≈ B₁ [ wk {A = A₁} ]T
        E = []≈ (Id[] {A = C} {s = u} {t = v} {σ = 𝒞p Y})
        X = fst (⟦ wk , coe ([]≈ (N₀ (cc Id[]) {A = IdTr.IdT (𝒞T C) (u [ 𝒞p Y ]t) (v [ 𝒞p Y ]t) (𝒞t u) (𝒞t v)})) vz ⟧S (Q , w))

    P4 : snd (GC.PtId Q w) ≅ᶠ w
    P4 = ptSub H m {A = IdTr.IdT (𝒞T C) (u [ 𝒞p Y ]t) (v [ 𝒞p Y ]t) (𝒞t u) (𝒞t v)} (cc Id[]) Q w

    -- The path and the datum of IdB.𝒞IdT-β's right side at PtId Q w (its
    -- q̂₀ and e′), with their IdT-β coercions removed.
    Q̂ : coeᶠ (IdT-β (𝒞T (C [ 𝒞p Y ]T)) (u [ 𝒞p Y ]t [ 𝒞p (𝒞C Y) ]t) (v [ 𝒞p Y ]t [ 𝒞p (𝒞C Y) ]t)
                    (𝒞t (u [ 𝒞p Y ]t)) (𝒞t (v [ 𝒞p Y ]t))
                    (fst (fst (fst (GC.PtId Q w)))) (snd (fst (fst (GC.PtId Q w)))))
              (snd (fst (GC.PtId Q w)))
        ≅ᶠ snd Q
    Q̂ = ≅ᶠ-tr (coe≅ᶠ (IdT-β (𝒞T (C [ 𝒞p Y ]T)) (u [ 𝒞p Y ]t [ 𝒞p (𝒞C Y) ]t) (v [ 𝒞p Y ]t [ 𝒞p (𝒞C Y) ]t)
                             (𝒞t (u [ 𝒞p Y ]t)) (𝒞t (v [ 𝒞p Y ]t))
                             (fst (fst (fst (GC.PtId Q w)))) (snd (fst (fst (GC.PtId Q w)))))
                      (snd (fst (GC.PtId Q w))))
              P3

    E′ : coeᶠ (IdT-β (𝒞T C) (u [ 𝒞p Y ]t) (v [ 𝒞p Y ]t) (𝒞t u) (𝒞t v)
                     (⟦ 𝒞p (𝒞C Y) ⟧S (fst (fst (fst (GC.PtId Q w))))) (snd (fst (fst (GC.PtId Q w)))))
               (snd (GC.PtId Q w))
         ≅ᶠ w
    E′ = ≅ᶠ-tr (coe≅ᶠ (IdT-β (𝒞T C) (u [ 𝒞p Y ]t) (v [ 𝒞p Y ]t) (𝒞t u) (𝒞t v)
                              (⟦ 𝒞p (𝒞C Y) ⟧S (fst (fst (fst (GC.PtId Q w))))) (snd (fst (fst (GC.PtId Q w)))))
                       (snd (GC.PtId Q w)))
               P4

  ----------------------------------------------------------------------
  -- At a variable substitution σ into a context whose last type is
  -- (syntactically equal to) an identity type.

  module Ch {Y : Con} {C : Ty Y} {u v : Tm Y C} {A : Ty Y} (eqA : A ≡ˢ Id C u v)
            {Δ : Con} (σ : Sub Δ (𝒞C Y ▷ A [ 𝒞p Y ]T)) where

    module GC = G {Y} {C} {u} {v}

    Qσ : ⟦ 𝒞C Δ ⟧C → ⟦ 𝒞C (𝒞C Y ▷ A [ 𝒞p Y ]T) ⟧C
    Qσ P = ⟦ 𝒞S σ ⟧S P

    wσ : (P : ⟦ 𝒞C Δ ⟧C) (z : ⟦ 𝒞T A [ σ ]T [ 𝒞p Δ ]T ⟧T P) → ⟦ 𝒞T A [ 𝒞p (𝒞C Y ▷ A [ 𝒞p Y ]T) ]T ⟧T (Qσ P)
    wσ P z = snd (⟦ 𝒞S σ ↑ ∘ (wk , coe ([]≈ (N₀ σ {A = 𝒞T A})) vz) ⟧S (P , z))

    S0' : (P : ⟦ 𝒞C Δ ⟧C) (z : ⟦ 𝒞T A [ σ ]T [ 𝒞p Δ ]T ⟧T P)
        → ⟦ 𝒞T (𝒞T A [ σ ]T) ⟧T (P , z) ≡ᶠ ⟦ 𝒞T (𝒞T A) ⟧T (Qσ P , wσ P z)
    S0' P z = reflᶠ

    -- The point of the identity type, cast.
    Qc : ⟦ 𝒞C Δ ⟧C → ⟦ 𝒞C (𝒞C Y ▷ Id C u v [ 𝒞p Y ]T) ⟧C
    Qc P = castQ eqA (Qσ P)

    wc : (P : ⟦ 𝒞C Δ ⟧C) (z : ⟦ 𝒞T A [ σ ]T [ 𝒞p Δ ]T ⟧T P) → ⟦ 𝒞T (Id C u v) [ 𝒞p (𝒞C Y ▷ Id C u v [ 𝒞p Y ]T) ]T ⟧T (Qc P)
    wc P z = castW eqA (Qσ P) (wσ P z)

    -- The body's value, through the cast and the translated substitution
    -- (σ a variable, so that the coercion along its naturality stays
    -- folded).
    wcEq : (P : ⟦ 𝒞C Δ ⟧C) (z : ⟦ 𝒞T A [ σ ]T [ 𝒞p Δ ]T ⟧T P) → wc P z ≅ᶠ z
    wcEq P z = ≅ᶠ-tr (castW≅ eqA (Qσ P) (wσ P z)) (ptSub H m {A = 𝒞T A} σ P z)

  -- At a pair (T , V): the translated part of the pair through the cast is
  -- V's translation (T and V variables, as σ in Ch).
  module ChP {Y : Con} {C : Ty Y} {u v : Tm Y C} {A : Ty Y} (eqA : A ≡ˢ Id C u v)
             {Δ : Con} (T : Sub Δ (𝒞C Y)) (V : Tm Δ (A [ 𝒞p Y ]T [ T ]T)) where

    module CC = Ch eqA (_,_ {A = A [ 𝒞p Y ]T} T V)

    qEq : (P : ⟦ 𝒞C Δ ⟧C) → snd (CC.Qc P) ≅ᶠ ⟦ 𝒞t V ⟧t P
    qEq P = ≅ᶠ-tr (castQSnd eqA (CC.Qσ P))
                  (SPairG-snd (𝒞T (A [ 𝒞p Y ]T)) (𝒞S T) (N₀ T {A = A [ 𝒞p Y ]T}) (V [ 𝒞p Δ ]t) (𝒞t V) P)

    -- The same for a point Q given as GP's, so that GP.Q̂ meets it at a
    -- term whose type is computed the same way (from Q's declared type):
    -- the type of snd (CC.Qc P) as qEq states it is reduced differently,
    -- and comparing the two at a concrete context unfolds the coercions
    -- along 𝒞p's naturality.
    qEq' : (P : ⟦ 𝒞C Δ ⟧C) (Q : ⟦ 𝒞C (𝒞C Y ▷ Id C u v [ 𝒞p Y ]T) ⟧C) → CC.Qc P ≡ᶠ Q → snd Q ≅ᶠ ⟦ 𝒞t V ⟧t P
    qEq' P .(CC.Qc P) reflᶠ = qEq P

    -- The point of the pair's translation, and the pair's inner part (V at
    -- the inner point), for a point Q given as GP's.
    δEq : (P : ⟦ 𝒞C Δ ⟧C) → fst (fst (CC.Qc P)) ≡ᶠ ⟦ 𝒞S T ⟧S P
    δEq P = castQFst eqA (CC.Qσ P)

    q₀Eq' : (P : ⟦ 𝒞C Δ ⟧C) (Q : ⟦ 𝒞C (𝒞C Y ▷ Id C u v [ 𝒞p Y ]T) ⟧C) → CC.Qc P ≡ᶠ Q → snd (fst Q) ≅ᶠ ⟦ V ⟧t (⟦ 𝒞p Δ ⟧S P)
    q₀Eq' P .(CC.Qc P) reflᶠ =
      ≅ᶠ-tr (castQFstSnd eqA (CC.Qσ P)) (coe≅ᶠ (hap ⟦ N₀ T {A = A [ 𝒞p Y ]T} ⟧≈ P) (⟦ V [ 𝒞p Δ ]t ⟧t P))

    -- The body in clean form (K5.Step05.BodyF), from facts at point
    -- variables D̄ (the translated point ⟦ 𝒞S T ⟧S P) and ῑ (its inner
    -- projection), and the value of V at the inner point: bodyσ's chain,
    -- ending in K5.Step05.IdBc instead of 𝒞IdT-β, with the facts moved
    -- to the point PtId produces (δEq) here.  The facts cross from the
    -- caller's module only at variables: a copy-specific subterm inside
    -- them (⟦ 𝒞S T ⟧S P as another module writes it) makes the checker
    -- reduce everything above it, down to the coercions along
    -- N₀ (𝒞p Y).  Generic in the level's context Y.
    bodyC : (P : ⟦ 𝒞C Δ ⟧C) (z : ⟦ 𝒞T A [ _,_ {A = A [ 𝒞p Y ]T} T V ]T [ 𝒞p Δ ]T ⟧T P)
            (D̄ : ⟦ 𝒞C (𝒞C Y) ⟧C) (hD̄ : ⟦ 𝒞S T ⟧S P ≡ᶠ D̄) (ῑ : ⟦ 𝒞C Y ⟧C) (hῑ : ⟦ 𝒞p (𝒞C Y) ⟧S D̄ ≡ᶠ ῑ)
            {A₀' : Set} {Â' Pδ' : A₀' → Set} {P̂' : (z : A₀') → Â' z → Pδ' z → Set}
            {s₀' t₀' : A₀'} {ŝ₀' : Â' s₀'} {t̂₀' : Â' t₀'} {ps' : Pδ' s₀'} {pt' : Pδ' t₀'} {q₀' : s₀' ≡ t₀'}
            (hA : ⟦ C [ 𝒞p Y ]T ⟧T ῑ ≡ᶠ A₀')
            (hÂ : (λ (w : ⟦ C [ 𝒞p Y ]T ⟧T (⟦ 𝒞p (𝒞C Y) ⟧S D̄)) → ⟦ 𝒞T (C [ 𝒞p Y ]T) ⟧T (D̄ , w)) ≅ᶠ' Â')
            (hPδ : (λ (w : ⟦ C [ 𝒞p Y ]T ⟧T ῑ) → ⟦ 𝒞T C ⟧T (ῑ , w)) ≅ᶠ' Pδ')
            (hP̂ : TrB.P̂ H m (𝒞T C) (u [ 𝒞p Y ]t) (v [ 𝒞p Y ]t) (𝒞t u) (𝒞t v) D̄ ≅ᶠ'' P̂')
            (hs : ⟦ u [ 𝒞p Y ]t ⟧t ῑ ≅ᶠ s₀') (ht : ⟦ v [ 𝒞p Y ]t ⟧t ῑ ≅ᶠ t₀')
            (hŝ₀ : ⟦ 𝒞t (u [ 𝒞p Y ]t) ⟧t D̄ ≅ᶠ ŝ₀') (ht̂₀ : ⟦ 𝒞t (v [ 𝒞p Y ]t) ⟧t D̄ ≅ᶠ t̂₀')
            (hps : ⟦ 𝒞t u ⟧t ῑ ≅ᶠ ps') (hpt : ⟦ 𝒞t v ⟧t ῑ ≅ᶠ pt')
            (hq₀ : ⟦ V ⟧t (⟦ 𝒞p Δ ⟧S P) ≅ᶠ q₀')
            (ŝ̂' : P̂' s₀' ŝ₀' ps') (hŝ' : ŝ̂' ≅ᶠ ⟦ 𝒞t (𝒞t u) ⟧t D̄)
            (p̂' : P̂' t₀' t̂₀' pt') (hp' : p̂' ≅ᶠ ⟦ 𝒞t (𝒞t v) ⟧t D̄)
            {Xv : Set} {xv : Xv} (hqV : ⟦ 𝒞t V ⟧t P ≅ᶠ xv)
          → ⟦ 𝒞T (𝒞T A [ _,_ {A = A [ 𝒞p Y ]T} T V ]T) ⟧T (P , z) ≡ᶠ _
    bodyC P z D̄ hD̄ ῑ hῑ hA hÂ hPδ hP̂ hs ht hŝ₀ ht̂₀ hps hpt hq₀ ŝ̂' hŝ' p̂' hp' {xv = xv} hqV =
      trᶠ (CC.S0' P z)
          (trᶠ (TyCast2 eqA (CC.Qσ P) (CC.wσ P z))
               (trᶠ (CC.GC.J0 (CC.Qc P) (CC.wc P z))
                    (trᶠ (CC.GC.J1 (CC.Qc P) (CC.wc P z))
                         (IdBc H m (𝒞T C) (u [ 𝒞p Y ]t) (v [ 𝒞p Y ]t) (𝒞t u) (𝒞t v)
                               (fst (fst (fst P4))) (snd (fst (fst P4))) (snd (fst P4)) (snd P4)
                               fA fÂ fPδ
                               (atP̂ H m (𝒞T C) (u [ 𝒞p Y ]t) (v [ 𝒞p Y ]t) (𝒞t u) (𝒞t v) hδ hP̂)
                               fs ft fŝ₀ ft̂₀ fps fpt hq₀r
                               he hq̂
                               ŝ̂' (atTm' H m (𝒞t (𝒞t u)) hδ hŝ') p̂' (atTm' H m (𝒞t (𝒞t v)) hδ hp')))))
      where
        P4 = CC.GC.PtId (CC.Qc P) (CC.wc P z)
        module G4 = GP {Y} {C} {u} {v} (CC.Qc P) (CC.wc P z)
        hδ : fst (fst (fst P4)) ≡ᶠ D̄
        hδ = trᶠ (δEq P) hD̄
        hι : ⟦ 𝒞p (𝒞C Y) ⟧S (fst (fst (fst P4))) ≡ᶠ ῑ
        hι = atPt H m {𝒞C Y} hδ hῑ
        hq₀r : snd (fst (fst P4)) ≅ᶠ _
        hq₀r = ≅ᶠ-tr G4.P2 (≅ᶠ-tr (q₀Eq' P (CC.Qc P) reflᶠ) hq₀)
        -- The facts at the raw point.
        fA = atA H m {𝒞C Y} {C [ 𝒞p Y ]T} hι hA
        fÂ = atÂλ H m (𝒞T C) (u [ 𝒞p Y ]t) (v [ 𝒞p Y ]t) (𝒞t u) (𝒞t v) hδ hÂ
        fPδ = atFamT H m {𝒞C Y} {C [ 𝒞p Y ]T} {𝒞T C} hι hPδ
        fs = atTm H m (u [ 𝒞p Y ]t) hι hs
        ft = atTm H m (v [ 𝒞p Y ]t) hι ht
        fŝ₀ = atTm H m (𝒞t (u [ 𝒞p Y ]t)) hδ hŝ₀
        ft̂₀ = atTm H m (𝒞t (v [ 𝒞p Y ]t)) hδ ht̂₀
        fps = atTm H m (𝒞t u) hι hps
        fpt = atTm H m (𝒞t v) hι hpt
        -- e′: the body's value, retyped.
        eZ = ≅ᶠ-tr G4.E′ (CC.wcEq P z)
        Ee = trᶠ (symᶠ (tyeqᶠ eZ)) (IdOver-cong fA fPδ fs ft fps fpt hq₀r)
        he = ≅ᶠ-tr eZ (≅ᶠ-sym (retype≅ Ee z))
        -- q̂₀: the given value of V's translation, retyped.
        qX = ≅ᶠ-tr G4.Q̂ (≅ᶠ-tr (qEq' P (CC.Qc P) reflᶠ) hqV)
        Eq = trᶠ (symᶠ (tyeqᶠ qX)) (IdOver-cong fA fÂ fs ft fŝ₀ ft̂₀ hq₀r)
        hq̂ = ≅ᶠ-tr qX (≅ᶠ-sym (retype≅ Eq xv))
