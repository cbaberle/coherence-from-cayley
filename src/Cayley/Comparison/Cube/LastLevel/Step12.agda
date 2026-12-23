{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- The inverse of the last peel returns the top part it was given.
--
-- It complements Step08.TailLast.lastTop, which is about the rest part.
--
--   TailTop.lastTopT   the last peel's inverse read back at the top: the top
--            part of the big cell of inv (Assembly.PeelingTails.Tail.E1 …)
--            (μ, w) is w's top component snd w (as
--            TopParts.TowerRelocation.topInv is for the peel at level
--            i + 1).
------------------------------------------------------------------------

module Cayley.Comparison.Cube.LastLevel.Step12 where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences using (ε' ; trE)
open import Cayley.Correctness.Translation.Words using (ℕᵉ ; zero ; suc)
open import Cayley.Comparison.Naturality.TopParts.TowerRelocation using (topν)
import Cayley.Comparison.Assembly.PeelingTails as PeelingTails

module TailTop
  (Gb : ℕᵉ → Set) (prb : (i : ℕᵉ) → Gb (suc i) → Gb i)
  (Gs : ℕᵉ → Set) (prs : (i : ℕᵉ) → Gs (suc i) → Gs i)
  (Pb : (i : ℕᵉ) → Gb i → Set) (Ab : (i : ℕᵉ) (g : Gb i) → Pb i g → Set)
  (stb : (i : ℕᵉ) (g : Gb (suc i)) → Pb (suc i) g ≃ Σ (Pb i (prb i g)) (Ab i (prb i g)))
  (zb : (g : Gb zero) → Pb zero g ≃ ⊤)
  (Ps : (i : ℕᵉ) → Gs i → Set) (As : (i : ℕᵉ) (g : Gs i) → Ps i g → Set)
  (sts : (i : ℕᵉ) (g : Gs (suc i)) → Ps (suc i) g ≃ Σ (Ps i (prs i g)) (As i (prs i g)))
  (zs : (g : Gs zero) → Ps zero g ≃ ⊤)
  (Top Rest : (i : ℕᵉ) (g : Gb i) → Pb i g → Set)
  (spl : (i : ℕᵉ) (g : Gb i) (π : Pb i g) → Ab i g π ≃ (Top i g π × Rest i g π))
  where

  open PeelingTails.Tail Gb prb Gs prs Pb Ab stb zb Ps As sts zs Top Rest spl

  lastTopT : (k : ℕᵉ) (gb : Gb k) (gs : Gs k) (h : R1 k gb gs) (r : RL k gb gs h)
             (μ : Σ (Ps k gs) (As k gs)) (w : Last k gb gs h μ)
           → fst (fst (spl k gb (fst (inv (E1 k gb gs h r) (μ , w)))) (snd (inv (E1 k gb gs h r) (μ , w))))
           ≡ snd w
  lastTopT k gb gs h r μ w =
      ap fst (inv-ε (spl k gb π) (inv (trE (Top k gb) (sym (inv-η E₀ π))) (fst c) , inv (r π) (snd c)))
    ∙ ap (inv (trE (Top k gb) (sym (inv-η E₀ π))))
         (tr-fst {B = λ b' → Top k gb (inv E₀ b')} {C = λ b' _ → As k gs (fst b')} (sym (ε' E₀ b)) (snd w , snd μ))
    ∙ topν E₀ (Top k gb) b (snd w)
    where
      E₀ = E k gb gs h
      b  = (fst μ , fst w)
      π  = inv E₀ b
      c  = tr (λ μ' → Top k gb (inv E₀ μ') × As k gs (fst μ')) (sym (ε' E₀ b)) (snd w , snd μ)
