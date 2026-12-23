{-# OPTIONS --two-level --without-K #-}

------------------------------------------------------------------------
-- Words of composable letters, and Π-types over a word: the form of every
-- cell type.
--
-- The cell type K_{n+3} is a Π-type over a word of n + 3 letters.  Words
-- nest: W 0 is the word a b c g f of composition (g : hom b c, f : hom a b),
-- and W (n + 1) extends W n by a new object x and a letter h : hom x a into
-- its first object a.  So the binders of K₃ = Π (W 1). body are those of
-- Assoc in LowLevels.Level1, a b c g f x h, and K₃ is Assocᴸ of Syntax.Base
-- on the nose (K₃-syn).
--
--   * Γ ▷W n, its first object fstW n;
--   * ΠW n B, the Π-closure of B over the word;
--   * appW n t, a closed term of ΠW n B applied to the word's variables;
--   * liftW n σ, a substitution lifted along the word, and ΠW[], the
--     substitution of a Π-closure.
------------------------------------------------------------------------

module Cayley.Correctness.Translation.Words where

open import Agda.Primitive
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
open import Cayley.Correctness.Syntax.Base
open Syntax
open Check using (Assocᴸ ; vh ; wkh)
open import Cayley.Correctness.Syntax.Conversions

-- Outer naturals (a local copy: the tower is independent of the SST
-- comparison, which has its own in DependentSide.Tower).
data ℕᵉ : SSet where
  zero : ℕᵉ
  suc  : ℕᵉ → ℕᵉ

------------------------------------------------------------------------
-- Words.

infixl 5 _▷W_

_▷W_ : Con → ℕᵉ → Con
fstW : {Γ : Con} (n : ℕᵉ) → Obj (Γ ▷W n)

Γ ▷W zero  = Γ ▷o ▷o ▷o ▷ hom (oso oz) oz ▷ hom (os (oso (oso oz))) (os (oso oz))
Γ ▷W suc n = Γ ▷W n ▷o ▷ hom oz (oso (fstW n))

fstW zero    = os (os (oso (oso oz)))
fstW (suc n) = os oz

-- The Π-closure over a word.
ΠW : {Γ : Con} (n : ℕᵉ) → Ty (Γ ▷W n) → Ty Γ
ΠW zero B    = Πo (Πo (Πo (Π (hom (oso oz) oz) (Π (hom (os (oso (oso oz))) (os (oso oz))) B))))
ΠW (suc n) B = ΠW n (Πo (Π (hom oz (oso (fstW n))) B))

-- Application to the word's variables.
appW : {Γ : Con} (n : ℕᵉ) {B : Ty (Γ ▷W n)} → Tm Γ (ΠW n B) → Tm (Γ ▷W n) B
appW zero t    = unlam (unlam (unlamo (unlamo (unlamo t))))
appW (suc n) t = unlam (unlamo (appW n t))

------------------------------------------------------------------------
-- Substitution along a word.

-- A substitution lifted along the word.  The conversion of each new
-- letter's type is split by cases, so that the first object of the word
-- computes under the lift (fstW n [ liftW n σ ]o is fstW n by
-- computation, one level down).
liftW : {Γ Δ : Con} (n : ℕᵉ) → Sub Δ Γ → Sub (Δ ▷W n) (Γ ▷W n)
eW : {Γ Δ : Con} (n : ℕᵉ) (σ : Sub Δ Γ)
   → hom oz (oso (fstW n)) ≈ hom oz (oso (fstW n)) [ liftW n σ ↑o ]T

liftW zero σ    = (((σ ↑o ↑o ↑o) ↑ ∘ cc (sym≈ hom[])) ↑) ∘ cc (sym≈ hom[])
liftW (suc n) σ = ((liftW n σ ↑o) ↑) ∘ cc (eW n σ)

eW zero σ    = sym≈ hom[]
eW (suc n) σ = sym≈ hom[]

-- Substitution under a binder, with a conversion of its domain.
ΠS : {Γ Δ : Con} {A : Ty Γ} {B : Ty (Γ ▷ A)} {σ : Sub Δ Γ} {A' : Ty Δ} (e : A' ≈ A [ σ ]T)
   → Π A B [ σ ]T ≈ Π A' (B [ σ ↑ ∘ cc e ]T)
ΠS e = tr≈ Π[] (ΠC (sym≈ e) (sym≈ (tr≈ [∘] ([≈s] (∘∘ ∙s ∘C refl≈s cc-inv ∙s ∘id)))))

-- Congruence of the Π-closure.
ΠWC : {Γ : Con} (n : ℕᵉ) {B B' : Ty (Γ ▷W n)} → B ≈ B' → ΠW n B ≈ ΠW n B'
ΠWC zero e    = ΠoC (ΠoC (ΠoC (ΠC₂ (ΠC₂ e))))
ΠWC (suc n) e = ΠWC n (ΠoC (ΠC₂ e))

-- Substitution of the Π-closure.
ΠW[] : {Γ Δ : Con} (n : ℕᵉ) {B : Ty (Γ ▷W n)} {σ : Sub Δ Γ} → ΠW n B [ σ ]T ≈ ΠW n (B [ liftW n σ ]T)
ΠW[] zero    = tr≈ Πo[] (ΠoC (tr≈ Πo[] (ΠoC (tr≈ Πo[] (ΠoC (tr≈ (ΠS (sym≈ hom[])) (ΠC₂ (ΠS (sym≈ hom[])))))))))
ΠW[] (suc n) {σ = σ} = tr≈ (ΠW[] n) (ΠWC n (tr≈ Πo[] (ΠoC (ΠS (eW n σ)))))

-- A cell, as a variable, applied to its word.
appV : {Γ : Con} (n : ℕᵉ) {B : Ty (Γ ▷W n)}
     → Tm (Γ ▷ ΠW n B ▷W n) (B [ liftW n wk ]T)
appV n = appW n (coe (ΠW[] n) vz)

------------------------------------------------------------------------
-- K₃ is the associator, on the nose.

-- The associator's word, ε ▷W 1 = a b c g f x h, and its letters.  Public,
-- so that lemmas about bodyα can name its terms as bodyα does, and over
-- the context as bodyα spells it (ε ▷W suc zero, not a name for it): a
-- statement whose terms or implicit contexts are spelled otherwise fails
-- the checker's syntactic shortcut, and the interpretations are then
-- evaluated before they are compared.
module AssocWord where

  a₇ b₇ c₇ x₇ : Obj (ε ▷W suc zero)
  a₇ = os (oso (os (os (oso (oso oz)))))
  b₇ = os (oso (os (os (oso oz))))
  c₇ = os (oso (os (os oz)))
  x₇ = os oz

  g₇ : Tm (ε ▷W suc zero) (hom b₇ c₇)
  g₇ = wkh (vh {a = oso oz} {oz}) (wk ∘ wko ∘ wk)
  f₇ : Tm (ε ▷W suc zero) (hom a₇ b₇)
  f₇ = wkh (vh {a = os (oso (oso oz))} {os (oso oz)}) (wko ∘ wk)
  h₇ : Tm (ε ▷W suc zero) (hom x₇ a₇)
  h₇ = vh

open AssocWord

-- The body of the associator, over its word.
bodyα : Ty (ε ▷W suc zero)
bodyα = Id (hom x₇ c₇) ((g₇ · f₇) · h₇) (g₇ · (f₇ · h₇))

K₃-syn : ΠW (suc zero) bodyα ≡ˢ Assocᴸ
K₃-syn = reflˢ
