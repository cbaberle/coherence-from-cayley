{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- For the equivalences that peel the cells level by level, the counit at
-- level i + 1 projects to the counit at level i.
--
--   Coh   ap pB (ε'ᵒ (E (suc i) gb gs hr) μ)
--           ≡ natP (inv (E (suc i) gb gs hr) μ)
--             ∙ ap (fst (E i …)) (mP μ) ∙ ε'ᵒ (E i …) (pB μ),
--         pB μ = (fst (fst (sts i gs) (fst μ)) , fst (snd μ)); natP and mP
--         reduce to refl when stb and sts are ≃-refl
--         (Assembly.PeelingInstance's Tele).
--
-- TopParts.CounitCoherence.Comp at Peel's factors.  Comp's composite is
-- spelled as Peel.E (suc i) spells it, so the two agree by one unfolding on
-- each side (Eeq, instant); the statement uses the opaque ε'ᵒ, so that it
-- compares with Peel's spelling by its arguments (with ε', the same
-- comparison reduces ε' of the composite, past 10 GB or 2 minutes). Peel's
-- names are exported: users must state everything with this module's copy of
-- Peel (two module applications of Peel give names whose η and ε' compare
-- only by unfolding them).
------------------------------------------------------------------------

module Cayley.Comparison.Naturality.TopParts.PeelingCoherence where

open import Cayley.Foundations.Prelude
open import Cayley.Correctness.Translation.Words using (ℕᵉ ; zero ; suc)
open import Cayley.Comparison.Assembly.Peeling using (module Peel)
open import Cayley.Comparison.Naturality.TopParts.CounitCoherence using (module Comp ; ε'ᵒ)

------------------------------------------------------------------------
-- At Peel.

module CohPeel
  (Gb : ℕᵉ → Set) (prb : (i : ℕᵉ) → Gb (suc i) → Gb i)
  (Gs : ℕᵉ → Set) (prs : (i : ℕᵉ) → Gs (suc i) → Gs i)
  (Pb : (i : ℕᵉ) → Gb i → Set) (Ab : (i : ℕᵉ) (g : Gb (suc i)) → Pb i (prb i g) → Set)
  (stb : (i : ℕᵉ) (g : Gb (suc i)) → Pb (suc i) g ≃ Σ (Pb i (prb i g)) (Ab i g))
  (zb : (g : Gb zero) → Pb zero g ≃ ⊤)
  (Ps : (i : ℕᵉ) → Gs i → Set) (As : (i : ℕᵉ) (g : Gs (suc i)) → Ps i (prs i g) → Set)
  (sts : (i : ℕᵉ) (g : Gs (suc i)) → Ps (suc i) g ≃ Σ (Ps i (prs i g)) (As i g))
  (zs : (g : Gs zero) → Ps zero g ≃ ⊤)
  (Top Rest : (i : ℕᵉ) (g : Gb (suc i)) → Pb i (prb i g) → Set)
  (spl : (i : ℕᵉ) (g : Gb (suc i)) (π : Pb i (prb i g)) → Ab i g π ≃ (Top i g π × Rest i g π))
  where

  -- Peel's names, exported: a user must state everything with this
  -- module's copy of Peel (two module applications of Peel give names
  -- whose ε' and η compare only by unfolding them, past 6 GB).
  open Peel Gb prb Gs prs Pb Ab stb zb Ps As sts zs Top Rest spl public

  module Cm (i : ℕᵉ) (gb : Gb (suc i)) (gs : Gs (suc i)) (h : R1 i (prb i gb) (prs i gs))
            (r : (π : Pb i (prb i gb)) → Rest i gb π ≃ As i gs (fst (fst (E i (prb i gb) (prs i gs) h) π))) =
    Comp {P₁ = Pb (suc i) gb} {P₀ = Pb i (prb i gb)} {S₀ = Ps i (prs i gs)} {S₁ = Ps (suc i) gs}
         {Ab = Ab i gb} {T₀ = Tops i (prb i gb) (prs i gs) h} {As₀ = As i gs}
         (stb i gb) (E i (prb i gb) (prs i gs) h) (Top i gb) (Rest i gb) (spl i gb) r (sts i gs)

  -- At a level-(suc i) witness hr (not a pair (h , r)), so that the
  -- statements mention E (suc i) gb gs hr as its users spell it.
  module _ (i : ℕᵉ) (gb : Gb (suc i)) (gs : Gs (suc i)) (hr : R1 (suc i) gb gs) where

    -- The two homotopies (refl when stb and sts are ≃-refl).
    natP : (π : Pb (suc i) gb)
         → Cm.pB i gb gs (fst hr) (snd hr) (fst (E (suc i) gb gs hr) π)
           ≡ fst (E i (prb i gb) (prs i gs) (fst hr)) (Cm.pA i gb gs (fst hr) (snd hr) π)
    natP = Cm.nat i gb gs (fst hr) (snd hr)

    mP : (μ : Σ (Ps (suc i) gs) (Tops (suc i) gb gs hr))
       → Cm.pA i gb gs (fst hr) (snd hr) (inv (E (suc i) gb gs hr) μ)
         ≡ inv (E i (prb i gb) (prs i gs) (fst hr)) (Cm.pB i gb gs (fst hr) (snd hr) μ)
    mP = Cm.m i gb gs (fst hr) (snd hr)

    -- ε' of E (suc i) projects to ε' of E i (with the opaque ε'ᵒ, so
    -- that Comp's spelling of the composite and of its codomain compare
    -- with Peel's by their arguments).
    Coh : (μ : Σ (Ps (suc i) gs) (Tops (suc i) gb gs hr))
        → ap (Cm.pB i gb gs (fst hr) (snd hr)) (ε'ᵒ (E (suc i) gb gs hr) μ)
          ≡ natP (inv (E (suc i) gb gs hr) μ) ∙ ap (fst (E i (prb i gb) (prs i gs) (fst hr))) (mP μ)
            ∙ ε'ᵒ (E i (prb i gb) (prs i gs) (fst hr)) (Cm.pB i gb gs (fst hr) (snd hr) μ)
    Coh = Cm.cohᵒ i gb gs (fst hr) (snd hr)
