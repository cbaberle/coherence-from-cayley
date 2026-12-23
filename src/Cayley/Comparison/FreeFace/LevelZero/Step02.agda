{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- The associator restricted to the words that start at a given object, as an
-- operation of the language, and the base point of its readings.
--
-- At level 0 the free face's datum reads the relational associator only
-- at words rooted at the chain's top object (LevelZero.Step17).  Here the
-- restriction is a syntactic operation, so that a factorisation of
-- dX ∘ κ₀ through it can be read relationally:
--
--   RT Δ z     the associator's values at the length-1 words rooted at
--              z : Obj Δ, over any context Δ (ΠW 0 over the length-0
--              word, then Π over h : hom z a, at bodyα);
--   restC c z  the restriction of a cell c : Assoc [ ε ] to them (appW 0,
--              then the root binder applied at z; no conversion beyond
--              ΠW[] and Πo[]);
--   R₀, Ŷ₀     RT at the length-2 word's root (κ₀'s new object), and the
--              cell-free context Ŷ₀ = (ε ▷W 2) ▷ R₀;
--   rst        Sub (Ξ ▷W 2) Ŷ₀, Ξ = ε ▷ Assoc: the word without the cell
--              (liftW 2 wk), and the cell's restriction at the root, moved
--              along RT's naturality (ER, from
--              Translation.ApplicationNaturality.liftWF);
--   RootR      at any model: W₁ε, W₂ε, Wᵣε, the readings of a word of
--              length 2 over the empty context, which mention no cell.
--
-- Generic in the model.
------------------------------------------------------------------------

module Cayley.Comparison.FreeFace.LevelZero.Step02 where

open import Cayley.Foundations.Prelude hiding (⟨_⟩ ; id ; _∘_)
open import Cayley.Correctness.Syntax.Base
open Syntax
open import Cayley.Correctness.Syntax.Conversions using (↑o∘,o ; _∙s_)
open import Cayley.Correctness.Translation.Words
open import Cayley.Correctness.Translation.CanonicalSubstitution using (wkW)
open import Cayley.Correctness.Syntax.RelationalModel using (module RelModel)
open import Cayley.Correctness.Translation.ApplicationNaturality using (liftWF)
open import Cayley.Comparison.Support.WordLambda using (lamW)
import Cayley.Recursion.Step as RCo
open import Cayley.Comparison.FreeFace.Generic.Step01 using (module Wd)

------------------------------------------------------------------------
-- Syntax.

-- The associator's type, and its body after the length-0 word.
Asc : Ty ε
Asc = ΠW (suc zero) bodyα

Bx : Ty ((ε ▷W zero) ▷o)
Bx = Π (hom oz (oso (fstW zero))) bodyα

-- The values at the words rooted at z.
RT : (Δ : Con) → Obj Δ → Ty Δ
RT Δ z = ΠW zero (Bx [ liftW zero (ε {Δ}) ↑o ]T [ id ,o (z [ wkW zero ]o) ]T)

-- A cell's restriction to them.
restC : {Δ : Con} (c : Tm Δ (Asc [ ε ]T)) (z : Obj Δ) → Tm Δ (RT Δ z)
restC c z = lamW zero ((unlamo (coe Πo[] (appW zero (coe (ΠW[] zero) c)))) [ id ,o (z [ wkW zero ]o) ]t)

-- The length-2 word, its root, and R₀ there.
E2 : Con
E2 = ε ▷W suc (suc zero)

R₀ : Ty E2
R₀ = RT E2 (fstW (suc (suc zero)))

Ŷ₀ : Con
Ŷ₀ = E2 ▷ R₀

-- The signature of level 1 (Translation.Tower.Next.Ξ L₃), the cell, and rst.
Ξ : Con
Ξ = ε ▷ Asc

cellΞ : Tm (Ξ ▷W suc (suc zero)) (Asc [ ε ]T)
cellΞ = coe (tr≈ [∘] ([≈s] εη)) (vz [ wkW (suc (suc zero)) ]t)

r̂₀ : Tm (Ξ ▷W suc (suc zero)) (RT (Ξ ▷W suc (suc zero)) (fstW (suc (suc zero))))
r̂₀ = restC cellΞ (fstW (suc (suc zero)))

ℓW : Sub (Ξ ▷W suc (suc zero)) E2
ℓW = liftW (suc (suc zero)) wk

-- RT's naturality along ℓW.
eR : (liftW zero ε ↑o ∘ (id ,o (fstW (suc (suc zero)) [ wkW zero ]o))) ∘ liftW zero ℓW
     ≈s liftW zero ε ↑o ∘ (id ,o (fstW (suc (suc zero)) [ wkW zero ]o))
eR = ∘∘ ∙s ∘C refl≈s (,o∘ ∙s ,oC id∘) ∙s ↑o∘,o ∙s ,oC (liftWF zero ε ℓW ε εη) ∙s sym≈s (↑o∘,o ∙s ,oC ∘id)

ER : RT (Ξ ▷W suc (suc zero)) (fstW (suc (suc zero))) ≈ R₀ [ ℓW ]T
ER = sym≈ (tr≈ (ΠW[] zero) (ΠWC zero (tr≈ ([]≈ [∘]) (tr≈ [∘] (tr≈ ([≈s] eR) (sym≈ [∘]))))))

rst : Sub (Ξ ▷W suc (suc zero)) Ŷ₀
rst = ℓW , coe ER r̂₀

------------------------------------------------------------------------
-- Readings, at any model.

module RootR {Ob : Set} (H : Ob → Ob → Set) (m : (a b c : Ob) → H b c → H a b → H a c)
             (Q : Ob → ⊤ → Set)
             (F : (a b : Ob) → H a b → RCo.Fam Ob Q a b)
             (φ : (a b c : Ob) (g : H b c) (f : H a b)
                → F a c (m a b c g f) ≡ RCo.famcomp Ob Q a b c (F b c g) (F a b f)) where

  open RelModel H (RCo.Fam Ob Q) m (RCo.famcomp Ob Q) F φ
  open Wd H m Q F φ using (Wrd)

  -- The cell-free word point (over ε).
  W₁ε : Wrd (suc (suc zero)) → I₁.⟦ E2 ⟧C
  W₁ε = Wd.At.W₁ H m Q F φ {ε} {tt} {tt} tt tt (suc (suc zero))
  W₂ε : Wrd (suc (suc zero)) → I₂.⟦ E2 ⟧C
  W₂ε = Wd.At.W₂ H m Q F φ {ε} {tt} {tt} tt tt (suc (suc zero))
  Wᵣε : (wd : Wrd (suc (suc zero))) → ⟦ E2 ⟧Cᴿ (W₁ε wd) (W₂ε wd)
  Wᵣε = Wd.At.Wᵣ H m Q F φ {ε} {tt} {tt} tt tt (suc (suc zero))

  -- rst's readings at a word of length 2 over any relational point of Ξ:
  -- the cell-free word point, and the cells restricted to the word's
  -- root z (the relational one is LevelZero.Step17's Root.ρ z).
