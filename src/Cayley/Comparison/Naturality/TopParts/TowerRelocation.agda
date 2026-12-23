{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- The inverse of a peel returns the top part it was given: the top part of
-- the cell it builds is the given one.
--
-- This module also re-exports TopParts.Relocation.TowerRel, at the same
-- parameters.
--
--   topν        generic: the loop ap inv (sym ε') ∙ η that the inverse of
--               a Σ-base step carries is refl (the second triangle
--               identity, TopParts.Counit.ν);
--   TowerRelT   TowerRel, re-exported, with
--     topInv    the top part of the level-i cell of inv (Peel.E (suc i)) μ
--               is the top component snd (snd μ).
--
-- Proved here at a variable model: at the concrete ⊤ model (top face
-- maps by cases on the objects) the same proof costs about 25 s and
-- 8 GB, at the big model a few seconds.  Users apply TowerRelT once per
-- tower and state everything about that tower with its names.
------------------------------------------------------------------------

module Cayley.Comparison.Naturality.TopParts.TowerRelocation where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences using (ε' ; trE)
open import Cayley.Instances.SemiSimplicialTypes using (Fin ; fzero)
open import Cayley.Correctness.Translation.Words using (ℕᵉ ; suc)
import Cayley.Recursion.Step as RCo
open import Cayley.Comparison.CayleySide.RestrictionLemmas using (isSet)
open import Cayley.Comparison.Naturality.TopParts.Counit using (ν)
open import Cayley.Comparison.Naturality.TopParts.Relocation using (module TowerRel)

topν : {A B : Set} (e : A ≃ B) (Top : A → Set) (b : B) (t : Top (inv e b))
     → inv (trE Top (sym (inv-η e (inv e b)))) (tr (λ b' → Top (inv e b')) (sym (ε' e b)) t) ≡ t
topν {A} {B} e Top b t =
  tr (λ q → inv (trE Top (sym q)) (tr (λ b' → Top (inv e b')) (sym (ε' e b)) t) ≡ t) (ν e b) (lem (ε' e b) t)
  where
    lem : {b₁ b₂ : B} (p : b₁ ≡ b₂) (t' : Top (inv e b₂))
        → inv (trE Top (sym (ap (inv e) p))) (tr (λ b' → Top (inv e b')) (sym p) t') ≡ t'
    lem refl t' = refl

module TowerRelT {n : ℕ} (H : Fin (suc (suc n)) → Fin (suc (suc n)) → Set)
                 (m : (a b c : Fin (suc (suc n))) → H b c → H a b → H a c)
                 (hH : (a b : Fin (suc (suc n))) → isSet (H a b))
                 (Q : Fin (suc (suc n)) → ⊤ → Set)
                 (F : (a b : Fin (suc (suc n))) → H a b → RCo.Fam (Fin (suc (suc n))) Q a b)
                 (φ : (a b c : Fin (suc (suc n))) (g : H b c) (f : H a b)
                    → F a c (m a b c g f) ≡ RCo.famcomp (Fin (suc (suc n))) Q a b c (F b c g) (F a b f))
                 (noIn : (a : Fin (suc (suc n))) → H a fzero → ⊥) where

  open TowerRel H m hH Q F φ noIn public

  topInv : (i : ℕᵉ) (gb : T.Bb.G (suc i)) (gs : T.Bs.G (suc i))
           (μ : Σ (T.Ts.Pc (suc i) gs) (CP.Tops (suc i) gb gs (T.r1 (suc i) gb gs)))
         → fst (fst (T.Tb.spl i gb (inv (CP.E i (T.Bb.pr i gb) (T.Bs.pr i gs) (T.r1 i (T.Bb.pr i gb) (T.Bs.pr i gs)))
                                         (fst (fst μ) , fst (snd μ))))
                (snd (inv (CP.E (suc i) gb gs (T.r1 (suc i) gb gs)) μ)))
           ≡ snd (snd μ)
  topInv i gb gs μ =
      ap fst (inv-ε (T.Tb.spl i gb (inv E₀ b)) _)
    ∙ ap (inv (trE (T.Tb.Top i gb) (sym (inv-η E₀ (inv E₀ b)))))
         (tr-fst {B = λ b' → T.Tb.Top i gb (inv E₀ b')} {C = λ b' _ → T.Ts.Ac i gs (fst b')}
                 (sym (ε' E₀ b)) (snd (snd μ) , snd (fst μ)))
    ∙ topν E₀ (T.Tb.Top i gb) b (snd (snd μ))
    where
      E₀ = CP.E i (T.Bb.pr i gb) (T.Bs.pr i gs) (T.r1 i (T.Bb.pr i gb) (T.Bs.pr i gs))
      b  = (fst (fst μ) , fst (snd μ))
