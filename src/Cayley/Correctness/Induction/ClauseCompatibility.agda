{-# OPTIONS --two-level --without-K --lossy-unification --termination-depth=2 #-}

------------------------------------------------------------------------
-- The hom data that a structure provides for its Cayley map and the data
-- that the evaluation lemma produces for it agree, at every level.
--
-- This is Level3.ClauseCompatibility at every level, and the last field of
-- the interface (lf in Induction.Interface).
--
-- For a level-(k+1) structure (s₀ , t₀) and a top cell t₁ over it, the
-- next-level data of the evaluation lemma (next in Evaluation.NextLevel, at
-- the data for (s₀ , t₀), the strict cell and its lifts, and the next source
-- cell T' t₁) have as their relational point the reading of t₁ at level
-- k + 1:
--
--   bridge' : (φℓ , (γᵣ , inv C4 (T' t₁)))
--             ≡ reading (suc k) … (s₀ , t₀) t₁
--
--   B1  the reading restricts t₁'s hom along e (k+1) and decomposes it by
--       Hom-Σ, while T' decomposes first (Top-Σ) and transfers
--       (HomD-fibR): they agree (LgenR in Induction.DependentHoms);
--   B2  so the inverse of Θnext at the restriction is, on components,
--       the inverse of Θ at k₀ and the core lemma backwards at the moved
--       cell (Σ-base's ε', as T' moves it);
--   B3  the reading's transports along e-m, canonS and cell-canon act on
--       the pair as on its components (TrPair);
--   B4  along the bridge at level k (BrPair);
--   B5  inv C4 of T' t₁ is the cell before C4 (inv-η).
--
-- The field lf' is then lfo with E and e of next.
--
-- Conversion checking: the type of B1 is left to inference, and the module
-- uses lossy unification (as does Evaluation.NextLevel).  The junctions meet
-- the same head at two spellings of its argument (inv C4 at a₁' of next and
-- at C4 (pre t₁); the reading at e (k+1) and at its unfolding), which
-- without it are reduced to weak-head normal form on both sides, into the
-- core lemma's inverse and the evaluation lemma.  For the same reason the
-- proofs of equivalence in Induction.CoreLemma are opaque (nfE-eq, core-eq).
------------------------------------------------------------------------

open import Cayley.Correctness.Translation.Words using (ℕᵉ)
import Cayley.Correctness.Induction.Interface as SP
import Cayley.Correctness.NormalForms.Main as NC

module Cayley.Correctness.Induction.ClauseCompatibility (Ob : Set) (k : ℕᵉ) (pss : (X : Set) → SP.P X NC.nfi k) where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences
open import Cayley.Collage.Base
open import Cayley.Recursion.Structures Ob
import Cayley.Collage.HomSigma as HS
open import Cayley.Correctness.Translation.Words using (suc)
import Cayley.Correctness.Translation.Tower as SL
open import Cayley.Correctness.Evaluation.NextLevel using (LFam ; module AtLevel ; bodyTw ; jβAt)
open import Cayley.Correctness.Evaluation.ExplicitTower Ob
open import Cayley.Correctness.Induction.Interface Ob NC.nfi using (LFamOver ; lfo ; toLFam ; reading)
import Cayley.Correctness.Induction.Assembly NC.nfi as PS
open import Cayley.Correctness.Induction.DependentHoms Ob using (LgenR)
open import Cayley.Correctness.Induction.NextLevel Ob k pss

open SP.P ps using (e ; e-m ; T ; Θ ; strictΓ ; canonS ; strictCell ; strictč)

module BridgeAt {G : Graph} (s₀ : S ⌈ k ⌉ G) (t₀ : Top (Stage∞ ⌈ k ⌉) s₀) (t₁ : Top (Stage∞ ⌈ suc k ⌉) {G} (s₀ , t₀)) where

  open At s₀ t₀

  -- The evaluation lemma's next-level data, at the next source cell.
  nx : LFam G (mOf k (fst e s₀)) (LFamOver.φℓ lf₀) (SL.tower (suc k))
  nx = AtLevel.next G (mOf k (fst e s₀)) (LFamOver.φℓ lf₀) (SL.tower k) (bodyTw k) (toLFam k lf₀)
                    (strictCell Ob (YonP G)) (strictč Ob (YonP G))
                    (jβAt G (mOf k (fst e s₀)) (LFamOver.φℓ lf₀) k) (fst (T' (s₀ , t₀)) t₁)

  B1 : _
  B1 = LgenR (λ {G'} → fst (e {G'})) TopF (CellF k) eT (L (mul (Stage∞ ⌈ k ⌉) s₀))
             {s = s₀} {t = t₀} {s' = can (Stage∞ ⌈ k ⌉) Ob (YonP G)} {t' = ext ⌈ k ⌉ (canon ⌈ k ⌉) Ob (YonP G)}
             (fst t₁) {k = fst t₀}
             (fst (pre∙ (sym (HS.restrict-fst Ob TopF (L (mul (Stage∞ ⌈ k ⌉) s₀))
                                {s = s₀} {t = t₀} {s' = can (Stage∞ ⌈ k ⌉) Ob (YonP G)}
                                {t' = ext ⌈ k ⌉ (canon ⌈ k ⌉) Ob (YonP G)} (fst t₁))))
                  (snd t₁))

  B2 : inv (Θ' (L (mul (Stage∞ ⌈ k ⌉) s₀)) (fst e s₀ , lift (fst (T s₀) t₀))
               (fst e (can (Stage∞ ⌈ k ⌉) Ob (YonP G))
               , lift (fst (T (can (Stage∞ ⌈ k ⌉) Ob (YonP G))) (ext ⌈ k ⌉ (canon ⌈ k ⌉) Ob (YonP G)))))
           (restrict (λ {G'} → fst (eNext k e T {G'})) (fst t₁))
     ≡ (fst ρ₀ , (snd ρ₀ , fst Cr (fst Tε (fst SfR (fst Sa t₁)))))
  B2 = ap (λ x → inv (RHomS k (L (mul (Stage∞ ⌈ k ⌉) s₀)) (fst e s₀) (fst e (can (Stage∞ ⌈ k ⌉) Ob (YonP G)))
                            (lift (fst (T s₀) t₀))
                            (lift (fst (T (can (Stage∞ ⌈ k ⌉) Ob (YonP G))) (ext ⌈ k ⌉ (canon ⌈ k ⌉) Ob (YonP G)))))
                    (inv (Σ-fib (λ ρ → coreK (L (mul (Stage∞ ⌈ k ⌉) s₀)) (fst e s₀) (fst e (can (Stage∞ ⌈ k ⌉) Ob (YonP G))) ρ
                                             (lift (fst (T s₀) t₀))
                                             (lift (fst (T (can (Stage∞ ⌈ k ⌉) Ob (YonP G))) (ext ⌈ k ⌉ (canon ⌈ k ⌉) Ob (YonP G))))))
                         (inv (Σ-base (Θ (L (mul (Stage∞ ⌈ k ⌉) s₀)) (fst e s₀) (fst e (can (Stage∞ ⌈ k ⌉) Ob (YonP G))))
                                      (λ h → HS.HomD Ob (CellF k) (L (mul (Stage∞ ⌈ k ⌉) s₀)) h
                                                     (lift (fst (T s₀) t₀))
                                                     (lift (fst (T (can (Stage∞ ⌈ k ⌉) Ob (YonP G))) (ext ⌈ k ⌉ (canon ⌈ k ⌉) Ob (YonP G))))))
                              x)))
          B1

  B3 : _
  B3 = TrPair (e-m s₀) (prj k (fst e s₀)) (fst (T s₀) t₀) (canonS Ob (YonP G)) (PS.cell-canon k pss Ob Ob (YonP G))
              ρ₀ (fst Cr (fst Tε (fst SfR (fst Sa t₁))))

  B4 : _
  B4 = BrPair (prj k (fst e s₀)) (fst (T s₀) t₀) (famcomp (YonP G) , strictΓ Ob (YonP G)) (strictCell Ob (YonP G))
              (LFamOver.bridge lf₀) (fst RTr (fst Cr (fst Tε (fst SfR (fst Sa t₁)))))

  B5 : _
  B5 = inv-η C4k (fst pre t₁)

  bridge' : _≡_ {A = RelPair (suc k) (L (mOf k (fst e s₀))) (prj (suc k) (fst (eNext k e T) (s₀ , t₀)))
                              (famcomp (YonP G) , strictΓ' Ob (YonP G))}
                (LFamOver.φℓ lf₀ , LFam.γᵣ nx)
                (reading (suc k) (eNext k e T) e-m' Θ' strictΓ' canonS' (s₀ , t₀) t₁)
  bridge' =
      ap (λ z → LFamOver.φℓ lf₀ , (LFamOver.γᵣ lf₀ , z)) B5
    ∙ sym B4
    ∙ sym B3
    ∙ ap (λ X → tr (λ x → RelPair (suc k) (L (mOf k (fst e s₀))) (prj (suc k) (fst (eNext k e T) (s₀ , t₀))) x)
                   (canonS' Ob (YonP G))
                   (tr (λ m → RelPair (suc k) (L m) (prj (suc k) (fst (eNext k e T) (s₀ , t₀)))
                                      (prj (suc k) (fst (eNext k e T) (can (Stage∞ ⌈ suc k ⌉) Ob (YonP G)))))
                       (sym (e-m' (s₀ , t₀))) X))
         (sym B2)

-- The bridge at level k + 1.
lf' : {G : Graph} (s : S ⌈ suc k ⌉ G) (t : Top (Stage∞ ⌈ suc k ⌉) s)
    → LFamOver (suc k) (mOf (suc k) (fst (eNext k e T) s)) (γOf (suc k) (fst (eNext k e T) s)) (fst (T' s) t)
               (strictΓ' Ob (YonP G)) (strictω' Ob (YonP G)) (reading (suc k) (eNext k e T) e-m' Θ' strictΓ' canonS' s t)
lf' s t = lfo (LFamOver.φℓ (At.lf₀ (fst s) (snd s))) (LFam.γᵣ (BridgeAt.nx (fst s) (snd s) t))
              (BridgeAt.bridge' (fst s) (snd s) t)
              (LFam.E (BridgeAt.nx (fst s) (snd s) t)) (LFam.e (BridgeAt.nx (fst s) (snd s) t))
