{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- The relation between the big model and its restriction, with canonical
-- points at both ends, at a given point of the big model.
--
-- SecondPeel.BigTower does this at the points that the inverse of a peel
-- builds.  In the square of the big cone, the points of the big model are
-- the cone's lower cells, which are given.  Then both ends move along refl.
--
--   ptS          the small point of a big point, through the tower's
--                forward map (P.E): exact, as invN's partner is;
--   smallP, bigPπ the tower's two partners moved to the canonical ones,
--                along refl;
--   relNBπ       the tower's relation, canonical at both ends;
--   relNBπ-step  its first component one level up is the relation one
--                level down (forward maps project on the nose, so the
--                base paths are refl at both levels).
--
-- SecondPeel.BigTower's names are re-exported: use this module's copy only.
------------------------------------------------------------------------

module Cayley.Comparison.Naturality.SecondPeel.CanonicalEnds where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences using (ap-∘)
open import Cayley.Instances.SemiSimplicialTypes using (Fin ; fzero)
open import Cayley.Correctness.Syntax.Base using (module Syntax)
open Syntax
open import Cayley.Correctness.Translation.Words using (ℕᵉ ; suc)
open import Cayley.Correctness.Translation.Levels using (Γₖ ; Aₖ)
import Cayley.Recursion.Step as RCo
open import Cayley.Comparison.CayleySide.RestrictionLemmas using (isSet)
open import Cayley.Comparison.Naturality.SecondPeel.BigTower using (module TowerX)

module TowerXP {n : ℕ} (H : Fin (suc (suc n)) → Fin (suc (suc n)) → Set)
               (m : (a b c : Fin (suc (suc n))) → H b c → H a b → H a c)
               (hH : (a b : Fin (suc (suc n))) → isSet (H a b))
               (Q : Fin (suc (suc n)) → ⊤ → Set)
               (F : (a b : Fin (suc (suc n))) → H a b → RCo.Fam (Fin (suc (suc n))) Q a b)
               (φ : (a b c : Fin (suc (suc n))) (g : H b c) (f : H a b)
                  → F a c (m a b c g f) ≡ RCo.famcomp (Fin (suc (suc n))) Q a b c (F b c g) (F a b f))
               (noIn : (a : Fin (suc (suc n)) ) → H a fzero → ⊥) where

  open TowerX H m hH Q F φ noIn public

  -- The small point of a big point (P.E's forward map, as invN reads it).
  ptS : (i : ℕᵉ) (gb : T.Bb.G i) (gs : T.Bs.G i) → T.Tb.Pc i gb → T.Ts.Pc i gs
  ptS i gb gs π = fst (fst (T.P.E i gb gs (T.r1 i gb gs)) π)

  smallP : (i : ℕᵉ) (gb : T.Bb.G i) (gs : T.Bs.G i) (π : T.Tb.Pc i gb)
         → _≡_ {A = TR.SC i gs} (ptS i gb gs π , fst (snd (T.invN i gb gs π))) (ptS i gb gs π , TR.can i gs (ptS i gb gs π))
  smallP i gb gs π = TR.reloc i gs refl (fst (snd (T.invN i gb gs π)))

  bigPπ : (i : ℕᵉ) (gb : T.Bb.G i) (gs : T.Bs.G i) (π : T.Tb.Pc i gb)
        → _≡_ {A = SCB i gb} (π , fst (T.invN i gb gs π)) (π , canB i gb π)
  bigPπ i gb gs π = LB.liftP i gb refl (fst (T.invN i gb gs π)) (canB i gb π)

  bigPπ-step : (i : ℕᵉ) (gb : T.Bb.G (suc i)) (gs : T.Bs.G (suc i)) (π : T.Tb.Pc (suc i) gb)
             → ap (projB i gb) (bigPπ (suc i) gb gs π) ≡ bigPπ i (T.Bb.pr i gb) (T.Bs.pr i gs) (fst π)
  bigPπ-step i gb gs π =
    LB.unique i (T.Bb.pr i gb) (ap (projB i gb) (bigPπ (suc i) gb gs π)) (bigPπ i (T.Bb.pr i gb) (T.Bs.pr i gs) (fst π))
      ( sym (ap-∘ (projB i gb) fst (bigPπ (suc i) gb gs π))
      ∙ ap-∘ fst fst (bigPπ (suc i) gb gs π)
      ∙ ap (ap fst) (LB.liftP-fst (suc i) gb refl (fst (T.invN (suc i) gb gs π)) (canB (suc i) gb π))
      ∙ sym (LB.liftP-fst i (T.Bb.pr i gb) refl (fst (T.invN i (T.Bb.pr i gb) (T.Bs.pr i gs) (fst π)))
                          (canB i (T.Bb.pr i gb) (fst π))))

  -- The small end moved first, then the big end.
  relNS : (i : ℕᵉ) (gb : T.Bb.G i) (gs : T.Bs.G i) (π : T.Tb.Pc i gb)
        → T.R.N.⟦ Γₖ i ⟧Cᴺ (fst (TR.can i gs (ptS i gb gs π))) (fst (fst (T.invN i gb gs π)))
  relNS i gb gs π =
    TR.relR i gs (λ γ → T.R.N.⟦ Γₖ i ⟧Cᴺ γ (fst (fst (T.invN i gb gs π)))) (smallP i gb gs π) (snd (snd (T.invN i gb gs π)))

  relNBπ : (i : ℕᵉ) (gb : T.Bb.G i) (gs : T.Bs.G i) (π : T.Tb.Pc i gb)
         → T.R.N.⟦ Γₖ i ⟧Cᴺ (fst (TR.can i gs (ptS i gb gs π))) (fst (canB i gb π))
  relNBπ i gb gs π =
    relRB i gb (λ γ → T.R.N.⟦ Γₖ i ⟧Cᴺ (fst (TR.can i gs (ptS i gb gs π))) γ) (bigPπ i gb gs π) (relNS i gb gs π)

  relNS-step : (i : ℕᵉ) (gb : T.Bb.G (suc i)) (gs : T.Bs.G (suc i)) (π : T.Tb.Pc (suc i) gb)
             → fst (relNS (suc i) gb gs π) ≡ relNS i (T.Bb.pr i gb) (T.Bs.pr i gs) (fst π)
  relNS-step i gb gs π =
      TR.relR-step i gs
        (λ γ → T.R.N.⟦ Γₖ i ⟧Cᴺ γ (fst (fst (fst (T.invN (suc i) gb gs π)))))
        (λ γ a r → T.R.N.⟦ Aₖ i ⟧Tᴺ r a (snd (fst (fst (T.invN (suc i) gb gs π)))))
        (smallP (suc i) gb gs π) (snd (snd (T.invN (suc i) gb gs π)))
    ∙ ap (λ w → TR.relR i (T.Bs.pr i gs)
                  (λ γ → T.R.N.⟦ Γₖ i ⟧Cᴺ γ (fst (fst (fst (T.invN (suc i) gb gs π)))))
                  w (fst (snd (snd (T.invN (suc i) gb gs π)))))
         (TR.relocStep i gs refl (fst (snd (T.invN (suc i) gb gs π))) refl refl)

  relNBπ-step : (i : ℕᵉ) (gb : T.Bb.G (suc i)) (gs : T.Bs.G (suc i)) (π : T.Tb.Pc (suc i) gb)
              → fst (relNBπ (suc i) gb gs π) ≡ relNBπ i (T.Bb.pr i gb) (T.Bs.pr i gs) (fst π)
  relNBπ-step i gb gs π =
      relRB-step i gb R₀
        (λ γ a r → T.R.N.⟦ Aₖ i ⟧Tᴺ r (snd (fst (TR.can (suc i) gs (ptS (suc i) gb gs π)))) a)
        (bigPπ (suc i) gb gs π) (relNS (suc i) gb gs π)
    ∙ ap (λ w → relRB i (T.Bb.pr i gb) R₀ w (fst (relNS (suc i) gb gs π))) (bigPπ-step i gb gs π)
    ∙ ap (relRB i (T.Bb.pr i gb) R₀ (bigPπ i (T.Bb.pr i gb) (T.Bs.pr i gs) (fst π))) (relNS-step i gb gs π)
    where
      R₀ : T.Mb.I∫.⟦ Γₖ i ⟧C → Set
      R₀ γ = T.R.N.⟦ Γₖ i ⟧Cᴺ (fst (TR.can i (T.Bs.pr i gs) (ptS i (T.Bb.pr i gb) (T.Bs.pr i gs) (fst π)))) γ
