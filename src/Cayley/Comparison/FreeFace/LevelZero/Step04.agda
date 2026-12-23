{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- Along Ψ, the type of the free face is the associator's type at a prefix of
-- the word, so it does not read the restricted associator.
--
--   σΨ        Ŷ₀ → ε ▷W 1: below R₀, the prefix (w , x , h) of E2's
--             word (wko ∘ wk, then wk);
--   Lσ, LV    a letter of the prefix along σΨ, and a letter of L along
--             πL then Ψ (through LevelZero.Step03's lookups);
--   eΨ        bodyα [ σΨ ] ≈ Id (hom xV cV [ id ]) sV tV [ Ψ ], as
--             LevelZero.Transport.eK is along dX.
--
-- So the type whose points are IdPt of the identity step's datum, read
-- at Ψ's image of any point of Ŷ₀, is bodyα read at the prefix of the
-- word: it does not read R₀'s variable.
------------------------------------------------------------------------

module Cayley.Comparison.FreeFace.LevelZero.Step04 where

open import Cayley.Correctness.Syntax.Base
open Syntax
open Check using (wkh)
open import Cayley.Correctness.Syntax.Conversions
open import Cayley.Correctness.Translation.Words using (zero ; suc ; _▷W_ ; bodyα ; module AssocWord)
open AssocWord using (g₇ ; f₇ ; h₇ ; x₇ ; c₇)
open import Cayley.Comparison.FreeFace.LevelZero.Step02 using (Ŷ₀)
open import Cayley.Comparison.FreeFace.LevelZero.Step03 using (Ψ ; ΨL ; wΨ₆ ; gY ; fY ; hY ; LgΨ ; LfΨ ; LhΨ)
open import Cayley.Comparison.Support.LevelZero.Body using (L ; xV ; cV ; πL ; gL ; fL ; hL ; ·S)
open import Cayley.Comparison.Support.LevelZero.Transport using (sV ; tV)

-- Below R₀, the prefix of the word.
σΨ : Sub Ŷ₀ (ε ▷W suc zero)
σΨ = (wko ∘ wk) ∘ wk

Lσ : {a b : Obj (ε ▷W suc zero)} (t : Tm (ε ▷W suc zero) (hom a b)) → t [ σΨ ]t ≅ wkh (wkh t (wko ∘ wk)) wk
Lσ t = ≅sym ≅[∘] ≅∙ ≅[] (≅sym ≅wkh) ≅∙ ≅sym ≅wkh

πΨ : πL ∘ Ψ ≈s ΨL
πΨ = ∘∘ ∙s ∘C refl≈s wk∘, ∙s wΨ₆

LV : {a b : Obj L} (t : Tm L (hom a b)) → wkh t πL [ Ψ ]t ≅ t [ ΨL ]t
LV t = ≅[] ≅wkh ≅∙ ≅[∘] ≅∙ ≅[≈s] πΨ

eAΨ : hom x₇ c₇ [ σΨ ]T ≈ hom xV cV [ id ]T [ Ψ ]T
eAΨ = tr≈ hom[] (sym≈ (tr≈ ([]≈ [id]) hom[]))

S1 : ((g₇ · f₇) · h₇) [ σΨ ]t ≅ (gY · fY) · hY
S1 = ·S σΨ reflˢ reflˢ reflˢ (·S σΨ reflˢ reflˢ reflˢ (Lσ g₇) (Lσ f₇)) (Lσ h₇)

S2 : sV [ Ψ ]t ≅ (gY · fY) · hY
S2 = ≅[] ≅coe ≅∙ ·S Ψ reflˢ reflˢ reflˢ (·S Ψ reflˢ reflˢ reflˢ (LV gL ≅∙ LgΨ) (LV fL ≅∙ LfΨ)) (LV hL ≅∙ LhΨ)

T1 : (g₇ · (f₇ · h₇)) [ σΨ ]t ≅ gY · (fY · hY)
T1 = ·S σΨ reflˢ reflˢ reflˢ (Lσ g₇) (·S σΨ reflˢ reflˢ reflˢ (Lσ f₇) (Lσ h₇))

T2 : tV [ Ψ ]t ≅ gY · (fY · hY)
T2 = ≅[] ≅coe ≅∙ ·S Ψ reflˢ reflˢ reflˢ (LV gL ≅∙ LgΨ) (·S Ψ reflˢ reflˢ reflˢ (LV fL ≅∙ LfΨ) (LV hL ≅∙ LhΨ))

eΨ : bodyα [ σΨ ]T ≈ Id (hom xV cV [ id ]T) sV tV [ Ψ ]T
eΨ = tr≈ Id[] (tr≈ (IdC eAΨ (≅→≈t (≅coe ≅∙ S1 ≅∙ ≅sym S2)) (≅→≈t (≅coe ≅∙ T1 ≅∙ ≅sym T2))) (sym≈ Id[]))
