{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- The base 3-cell of β's level step with its eight paths as free variables,
-- and the values of these paths that Chain3.Step12 needs.
--
-- Chain3.Step12.Gen.CellT π states the base 3-cell at the specific
-- paths of the peel (ηᵒ e₁ π, ε′ᵒ e₁ (fst e₁ π), εη e₁ π, m, coh,
-- ηᵒ e₀, ηᵒ-coh, εη e₀).  Here the same text has those paths FREE:
--
--   ψF          Gen.ψS under one name;
--   F1          the level-(suc i) part, over e₁ alone (re-exported by F);
--   TQ1 … TH0   the binder types, as Set-valued definitions;
--   CellTF      CellT's body over the free paths (its implicit middle
--               points are those of the binder types);
--   iq₁ … iH₀   the specific paths, typed through the binder families;
--   cellF π     Gen.Cell π, at CellTF of the specific paths (checked
--               here, with e₁ and e₀ abstract, where nothing unfolds);
--   q0z, e0c,   the arguments of Chain3.Step03.jpart that the
--   cec, H0z    Gen-shaped data determine (the level-0 path, the CohR
--               composite and its target, and R).
--
-- So an instance at the tower passes the specific paths through these
-- names, and the J part's binders (typed by the same families at the
-- same instance of Gen) meet them by substitution.
------------------------------------------------------------------------

module Cayley.Comparison.Cube.Chain3.Step13 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.Naturality.TopParts.CounitCoherence using (ε'ᵒ)
open import Cayley.Comparison.Cube.Tower.Step23 using (ηᵒ ; module EtaCoh)
import Cayley.Comparison.Cube.Chain3.Step12 as Y0
open Y0 using (_∙ʳ_ ; cr ; εη)

-- The single-level part: the level-(suc i) paths, over e₁ alone, so that a
-- junction at a VARIABLE level can use the same heads as F's instance.
module F1 {S₁ : Set} {T₁ : S₁ → Set} {P₁ : Set} (e₁ : P₁ ≃ Σ S₁ T₁) where

  TQ1 : P₁ → P₁ → Set
  TQ1 π₁ π = π₁ ≡ π

  TE1 : P₁ → P₁ → Set
  TE1 π₁ π = fst e₁ π₁ ≡ fst e₁ π

  TH1 : {π₁ π : P₁} → TQ1 π₁ π → TE1 π₁ π → Set
  TH1 q₁ E₁' = ap fst E₁' ≡ ap (λ v → fst (fst e₁ v)) q₁

  πs : P₁ → P₁
  πs π = inv e₁ (fst e₁ π)

  iq₁ : (π : P₁) → TQ1 (πs π) π
  iq₁ π = ηᵒ e₁ π

  iE₁ : (π : P₁) → TE1 (πs π) π
  iE₁ π = ε'ᵒ e₁ (fst e₁ π)

  iH₁ : (π : P₁) → TH1 (iq₁ π) (iE₁ π)
  iH₁ π = εη e₁ π

module F {S₀ : Set} {T₀ : S₀ → Set} {P₀ : Set} {S₁ : Set} {T₁ : S₁ → Set} {P₁ : Set}
         (e₁ : P₁ ≃ Σ S₁ T₁) (e₀ : P₀ ≃ Σ S₀ T₀)
         (pA : P₁ → P₀) (pB : Σ S₁ T₁ → Σ S₀ T₀)
         (nat : (π : P₁) → pB (fst e₁ π) ≡ fst e₀ (pA π))
         (m : (μ : Σ S₁ T₁) → pA (inv e₁ μ) ≡ inv e₀ (pB μ))
         (coh : (μ : Σ S₁ T₁) → ap pB (ε'ᵒ e₁ μ) ≡ nat (inv e₁ μ) ∙ ap (fst e₀) (m μ) ∙ ε'ᵒ e₀ (pB μ))
         (pS : S₁ → S₀) (sB : (μ : Σ S₁ T₁) → pS (fst μ) ≡ fst (pB μ))
         (apS : {u v : Σ S₁ T₁} (P : u ≡ v) → ap pS (ap fst P) ≡ sB u ∙ (ap fst (ap pB P) ∙ʳ sym (sB v)))
         (apS-refl : (u : Σ S₁ T₁) → apS (refl {x = u}) ≡ cr (sB u)) where

  open Y0.Gen e₁ e₀ pA pB nat m coh pS sB apS apS-refl using (σ ; ψS ; R ; Cell)
  open EtaCoh e₁ e₀ pA pB nat m coh using (ηᵒ-coh)
  open F1 e₁ public

  -- ψS under one name (the J part's ψ is this name).
  ψF : {x y : P₁} (p : x ≡ y)
     → ap pS (ap (λ v → fst (fst e₁ v)) p) ≡ σ x ∙ (ap (λ v → fst (fst e₀ v)) (ap pA p) ∙ʳ sym (σ y))
  ψF = ψS

  -- The binder types.
  TM : P₁ → P₁ → Set
  TM π₁ π = pA π₁ ≡ inv e₀ (pB (fst e₁ π))

  TK : (π₁ π : P₁) → TE1 π₁ π → TM π₁ π → Set
  TK π₁ π E₁' M = ap pB E₁' ≡ nat π₁ ∙ ap (fst e₀) M ∙ ε'ᵒ e₀ (pB (fst e₁ π))

  TQ0 : P₁ → Set
  TQ0 π = inv e₀ (fst e₀ (pA π)) ≡ pA π

  TCQ : (π₁ π : P₁) → TQ1 π₁ π → TM π₁ π → TQ0 π → Set
  TCQ π₁ π q₁ M q₀ = ap pA q₁ ≡ M ∙ ap (inv e₀) (nat π) ∙ q₀

  TH0 : (π : P₁) → TQ0 π → Set
  TH0 π q₀ = ap fst (ε'ᵒ e₀ (fst e₀ (pA π))) ≡ ap (λ v → fst (fst e₀ v)) q₀

  -- CellT's body, its specific paths free.
  CellTF : (π₁ π : P₁) (q₁ : TQ1 π₁ π) (E₁' : TE1 π₁ π) (H₁ : TH1 q₁ E₁') (M : TM π₁ π) (K : TK π₁ π E₁' M)
           (q₀ : TQ0 π) (cq : TCQ π₁ π q₁ M q₀) (H₀ : TH0 π q₀) → Set
  CellTF π₁ π q₁ E₁' H₁ M K q₀ cq H₀ =
      ap (ap pS) H₁ ∙ ψF q₁
    ∙ ap (λ r → σ π₁ ∙ (ap (λ v → fst (fst e₀ v)) r ∙ʳ sym (σ π))) cq
    ≡ (apS E₁' ∙ ap (λ r → sB (fst e₁ π₁) ∙ (ap fst r ∙ʳ sym (sB (fst e₁ π)))) K)
    ∙ R (sB (fst e₁ π₁)) (sB (fst e₁ π)) (nat π₁) (nat π) M H₀

  -- The specific paths, typed through the families.
  iM : (π : P₁) → TM (πs π) π
  iM π = m (fst e₁ π)

  iK : (π : P₁) → TK (πs π) π (iE₁ π) (iM π)
  iK π = coh (fst e₁ π)

  iq₀ : (π : P₁) → TQ0 π
  iq₀ π = ηᵒ e₀ (pA π)

  icq : (π : P₁) → TCQ (πs π) π (iq₁ π) (iM π) (iq₀ π)
  icq π = ηᵒ-coh π

  iH₀ : (π : P₁) → TH0 π (iq₀ π)
  iH₀ π = εη e₀ (pA π)

  -- Gen.Cell, at the free-path form of the specific paths.
  cellF : (π : P₁) → CellTF (πs π) π (iq₁ π) (iE₁ π) (iH₁ π) (iM π) (iK π) (iq₀ π) (icq π) (iH₀ π)
  cellF π = Cell π

  -- The data Chain3.Step03.jpart reads, as Gen's shapes determine them.
  q0z : (π₁ π : P₁) → TM π₁ π → TQ0 π → pA π₁ ≡ pA π
  q0z π₁ π M q₀ = M ∙ ap (inv e₀) (nat π) ∙ q₀

  e0c : (π₁ π : P₁) → TM π₁ π → pS (fst (fst e₁ π₁)) ≡ pS (fst (fst e₁ π))
  e0c π₁ π M = sB (fst e₁ π₁) ∙ (ap fst (nat π₁ ∙ ap (fst e₀) M ∙ ε'ᵒ e₀ (pB (fst e₁ π))) ∙ʳ sym (sB (fst e₁ π)))

  cec : (π₁ π : P₁) (E₁' : TE1 π₁ π) (M : TM π₁ π) → TK π₁ π E₁' M → ap pS (ap fst E₁') ≡ e0c π₁ π M
  cec π₁ π E₁' M K = apS E₁' ∙ ap (λ r → sB (fst e₁ π₁) ∙ (ap fst r ∙ʳ sym (sB (fst e₁ π)))) K

  H0z : (π₁ π : P₁) (M : TM π₁ π) (q₀ : TQ0 π) → TH0 π q₀
      → e0c π₁ π M ≡ σ π₁ ∙ (ap (λ v → fst (fst e₀ v)) (q0z π₁ π M q₀) ∙ʳ sym (σ π))
  H0z π₁ π M q₀ H₀ = R (sB (fst e₁ π₁)) (sB (fst e₁ π)) (nat π₁) (nat π) M H₀
