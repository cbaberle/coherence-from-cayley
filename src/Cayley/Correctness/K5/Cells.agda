{-# OPTIONS --two-level --without-K #-}

------------------------------------------------------------------------
-- The cells K₄ and K₅ of the tower, and the contexts of the cells before
-- them.
--
-- K₃ is associativity.  K_{n+4} is the Π-closure, over the word W (n + 1),
-- of the translation of K_{n+3}'s body at the canonical substitution and at
-- c_{n+3} applied to its word; the translated prefix θ sends the associator
-- to c₃, the base object to the new object, and each translated cell ĉ_j to
-- the J-extension of c_{j+1} (Translation.Tower).  K₄ needs no J-extension;
-- K₅ is the first cell whose θ contains one (ĉ₃, the J-extension of c₄).
-- The signature contexts are the expected ones, by ΣS in Translation.Tower.
------------------------------------------------------------------------

module Cayley.Correctness.K5.Cells where

open import Agda.Primitive
open import Cayley.Correctness.Syntax.Base
open Syntax
open Check using (Assocᴸ)
open import Cayley.Correctness.Syntax.Conversions
open import Cayley.Correctness.Translation.Words
open import Cayley.Correctness.Translation.Tower

Σ₃ : Con
Σ₃ = ε ▷ Assocᴸ

Σ-3 : Σ zero ≡ˢ Σ₃
Σ-3 = reflˢ

K₄ : Ty Σ₃
K₄ = K zero

-- The next signatures are the tower's (Translation.Tower.ΣS).
Σ₄ : Con
Σ₄ = Σ (suc zero)

Σ-4 : Σ₄ ≡ˢ Σ₃ ▷ K₄
Σ-4 = ΣS zero

K₅ : Ty Σ₄
K₅ = K (suc zero)

Σ₅ : Con
Σ₅ = Σ (suc (suc zero))

Σ-5 : Σ₅ ≡ˢ Σ₄ ▷ K₅
Σ-5 = ΣS (suc zero)
