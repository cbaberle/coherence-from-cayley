{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- At level 0, the data of the lift family factor through a context without
-- the associator, which holds only its values at four words.
--
-- The data are those of the identity step of the free-face property
-- (LevelZero.Statement.IdArg), read from the translated point δ, for bodyα =
-- Id (hom x c) ((g · f) · h) (g · (f · h)).  They factor through
-- LevelZero.Body's dX : 𝒞C (ε ▷W 1) → V, where V holds the word's translated
-- data and the associator's values at the four words, all of which start at
-- the base object.
--
--   homF         the hom type:
--                  hom x c [ 𝒞p ]T ≈ hom xV cV [ dX ]T
--   homTF        its translation:
--                  𝒞T (hom x c) ≈ homT id yV wxV wcV [ dX ↑ ∘ cc homF ]T
--   sF, tF       the ends' sources:
--                  ((g · f) · h) [ 𝒞p ]t ≅ ((gV · fV) · hV) [ dX ]t,
--                  and the same for g · (f · h)
--
-- With LevelZero.Body's endL and endR for the translated ends, every reading
-- of these data (I₁, I₂, Syntax.RelationalModel, Evaluation.StrictLifts) at
-- δ is the reading of the V-data at ⟦ dX ⟧ δ, as outer equalities (the
-- interpretations of these conversions).
--
-- At the canonical substitution κ₀, the base object goes to the new root.
-- So the data at κ₀ read the associator only at the four words of the
-- pentagon rooted at the new root, (g, f, h · k), (g · f, h, k), (f, h, k),
-- and (g, f · h, k), and not at the free face (g, f, h), which starts at x.
------------------------------------------------------------------------

module Cayley.Comparison.Support.LevelZero.Ends where

open import Agda.Primitive
open import Agda.Builtin.Equality
open import Cayley.Correctness.Syntax.Base
open Syntax
open import Cayley.Correctness.Syntax.Conversions
open import Cayley.Correctness.Translation.Kernel using (homT)
open import Cayley.Correctness.Translation.Translation
open import Cayley.Correctness.Translation.Words
open AssocWord
open import Cayley.Correctness.Translation.TypeNaturality using (homSubtr)
open import Cayley.Comparison.Support.LevelZero.Body

------------------------------------------------------------------------
-- The hom type and its translation.

homF : hom x₇ c₇ [ 𝒞p (ε ▷W suc zero) ]T ≈ hom xV cV [ dX ]T
homF = tr≈ hom[] (sym≈ hom[])

homTF : 𝒞T (hom x₇ c₇) ≈ homT {a = xV} {b = cV} id yV wxV wcV [ dX ↑ ∘ cc (tr≈ homF (sym≈ ([]≈ [id]))) ]T
homTF = sym≈ (tr≈ (homSubtr {a = xV} {b = cV} {a' = x₇} {b' = c₇} id (𝒞p (ε ▷W suc zero)) dX yV (𝒞y (ε ▷W suc zero))
                            reflˢ reflˢ reflˢ wxV wcV (𝒞w x₇) (𝒞w c₇) Lwx Lwc
                            (tr≈ homF (sym≈ ([]≈ [id]))) refl≈)
                  (tr≈ ([≈s] cc-id) [id]))

------------------------------------------------------------------------
-- The ends' sources.

sF : ((g₇ · f₇) · h₇) [ 𝒞p (ε ▷W suc zero) ]t ≅ ((gV · fV) · hV) [ dX ]t
sF = ≅·[] ≅∙ ≅· (≅coe ≅∙ ≅·[]) ≅refl
     ≅∙ ≅sym (·S dX reflˢ reflˢ reflˢ (·S dX reflˢ reflˢ reflˢ Lg Lf) Lh)

tF : (g₇ · (f₇ · h₇)) [ 𝒞p (ε ▷W suc zero) ]t ≅ (gV · (fV · hV)) [ dX ]t
tF = ≅·[] ≅∙ ≅· ≅refl (≅coe ≅∙ ≅·[])
     ≅∙ ≅sym (·S dX reflˢ reflˢ reflˢ Lg (·S dX reflˢ reflˢ reflˢ Lf Lh))
