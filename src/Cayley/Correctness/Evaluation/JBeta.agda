{-# OPTIONS --two-level --without-K --lossy-unification --termination-depth=2 #-}

------------------------------------------------------------------------
-- The interpreted J-extension of a cell, read at the canonical points, is
-- the cell applied to its word.
--
-- Jβsyn in Translation.CanonicalPoint is the J-extension's β-law at every
-- word length, as a syntactic convertibility over the chain's base Ψ₀: the
-- J-extension ĉ of the next cell, read back along the pulled-back telescope
-- at the canonical point ψ, is the next cell applied to its word.
-- Interpreted at any point p of Ψ₀:
--
--   JβSem p : AppTel m b (⟦ ψ ⟧ p)
--               (coe ⟦ TPB m b B f ⟧ (⟦ ĉ ⟧ (baseT (⟦ ψ ⟧ p))))
--             ≅ᶠ ⟦ appL (suc m) Pk tk ⟧ (⟦ ι' ⟧ p),
--
-- where AppTel is application of a function over the telescope to the
-- components of a telescope point (semantically, by recursion on the
-- word), and ⟦ unlamPB m b t ⟧ = AppTel m b _ (⟦ t ⟧ _) (unlamPB-AppTel).
--
-- Evaluation.JBetaRestricted turns this into the form that the evaluation
-- lemma needs, by the semantic form of the conversion TPB
-- (Evaluation.TelescopeBeta).
------------------------------------------------------------------------

module Cayley.Correctness.Evaluation.JBeta where

open import Agda.Primitive
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
open import Cayley.Correctness.Syntax.Base
open Syntax
open import Cayley.Correctness.Translation.Words
open import Cayley.Correctness.Translation.PulledBackTelescope
open import Cayley.Correctness.Translation.Tower using (Lvl ; module Lvl ; module Next)
open import Cayley.Correctness.Translation.Application using (appL)
open import Cayley.Correctness.Translation.CanonicalPoint using (unlamPB ; module AtLevel)
open import Cayley.Correctness.Evaluation.Generic using (_≅ᶠ_ ; ≡→≅ᶠ ; ≅ᶠ-tr)
open import Cayley.Correctness.Evaluation.Restriction using (module Sem)

module _ {Ob : Set} (H : Ob → Ob → Set) (m : (a b c : Ob) → H b c → H a b → H a c) where

  open Interp H m
  open Sem H m using (≅sem)

  -- The base point of a telescope point.
  baseT : {Γ : Con} (n : ℕᵉ) (b : PB Γ) → ⟦ Y (PBW n b) ⟧C → ⟦ Y b ⟧C
  baseT zero b Q    = fst (fst (fst (fst (fst (fst (fst (fst (fst (fst Q)))))))))
  baseT (suc n) b Q = baseT n b (fst (fst (fst (fst Q))))

  -- A function over the telescope, applied to a point's components.
  AppTel : {Γ : Con} (n : ℕᵉ) (b : PB Γ) {X : Ty (Y (PBW n b))} (Q : ⟦ Y (PBW n b) ⟧C)
         → ⟦ ΠPBW n b X ⟧T (baseT n b Q) → ⟦ X ⟧T Q
  AppTel zero b ((((((((((Q₀ , a) , â) , b₁) , b̂) , c) , ĉ) , g) , ĝ) , f) , f̂) G = G a â b₁ b̂ c ĉ g ĝ f f̂
  AppTel (suc n) b ((((Q , o) , w) , h) , ĥ) G = AppTel n b Q G o w h ĥ

  unlamPB-AppTel : {Γ : Con} (n : ℕᵉ) (b : PB Γ) {X : Ty (Y (PBW n b))} (t : Tm (Y b) (ΠPBW n b X))
                   (Q : ⟦ Y (PBW n b) ⟧C) → ⟦ unlamPB n b t ⟧t Q ≡ᶠ AppTel n b Q (⟦ t ⟧t (baseT n b Q))
  unlamPB-AppTel zero b t Q = reflᶠ
  unlamPB-AppTel (suc n) b t ((((Q , o) , w) , h) , ĥ) =
    apᶠ (λ F → F o w h ĥ) (unlamPB-AppTel n b t Q)

  module _ (L : Lvl) where

    open Lvl L using () renaming (m to mL ; B to BL)
    open Next L using (b ; f ; ĉ ; Pk ; tk ; ι')
    open AtLevel L using (ψ ; Jβsyn ; module J)

    -- (Jβ) at the canonical points.
    JβSem : (p : ⟦ J.Ψ₀ ⟧C)
          → AppTel mL b (⟦ ψ ⟧S p)
                   (coeᶠ (hap ⟦ TPB mL b BL f ⟧≈ (baseT mL b (⟦ ψ ⟧S p))) (⟦ ĉ ⟧t (baseT mL b (⟦ ψ ⟧S p))))
            ≅ᶠ ⟦ appL (suc mL) Pk tk ⟧t (⟦ ι' ⟧S p)
    JβSem p = ≅ᶠ-tr (≡→≅ᶠ (symᶠ (unlamPB-AppTel mL b (coe (TPB mL b BL f) ĉ) (⟦ ψ ⟧S p)))) (≅sem Jβsyn p)
