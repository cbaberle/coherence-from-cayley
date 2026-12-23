{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- The relation between a cone and its smaller cone, moved so that it relates
-- the canonical points at both ends.
--
-- The (R1) towers of RestParts.Tower relate points that depend on how the
-- tower was built.  Relations can be composed around a square only when
-- their ends agree, so both ends are moved to the canonical points
-- (Elements.Main).  The towers in question are those of the label cone and
-- of the small cone.  The ∫-partner of a cell is the related cell over the
-- category of elements:
--
--   PartB, canB, bigP, bigP-step
--          the big model's ∫-partners, and the path from the tower's
--          big partner at a point (exact, no ε') to the canonical one,
--          coherent with the level projections;
--   relNB, relNB-step
--          TowerRel's relNT (small end at the canonical partner) with
--          its big end moved to the canonical partner too, and its
--          first component one level up: the label cone's relation
--          L → U at the canonical partners on both sides, so that it
--          composes with the first peel's (SecondPeel.Relocation.relNT,
--          whose small end is the canonical U-partner);
--   topInv the top part of the new cell of a point through
--          E (suc i)'s inverse is the given top part
--          (SecondPeel.PathLemmas).
--
-- State everything about the tower with this module's TR's names: see
-- TopParts.Relocation.
------------------------------------------------------------------------

module Cayley.Comparison.Naturality.SecondPeel.BigTower where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences using (ap-∘ ; ε' ; trE)
open import Cayley.Instances.SemiSimplicialTypes using (Fin ; fzero)
open import Cayley.Correctness.Syntax.Base using (module Syntax)
open Syntax
open import Cayley.Correctness.Translation.Words using (ℕᵉ ; suc)
open import Cayley.Correctness.Translation.Levels using (Γₖ ; Aₖ)
import Cayley.Recursion.Step as RCo
open import Cayley.Comparison.CayleySide.RestrictionLemmas using (isSet)
open import Cayley.Comparison.Naturality.Elements.Main using (module BridgeFun)
open import Cayley.Comparison.Naturality.TopParts.Relocation using (module Lift ; module TowerRel)
open import Cayley.Comparison.Naturality.SecondPeel.PathLemmas using (inv-trE ; fst-tr× ; topTr)

module TowerX {n : ℕ} (H : Fin (suc (suc n)) → Fin (suc (suc n)) → Set)
              (m : (a b c : Fin (suc (suc n))) → H b c → H a b → H a c)
              (hH : (a b : Fin (suc (suc n))) → isSet (H a b))
              (Q : Fin (suc (suc n)) → ⊤ → Set)
              (F : (a b : Fin (suc (suc n))) → H a b → RCo.Fam (Fin (suc (suc n))) Q a b)
              (φ : (a b c : Fin (suc (suc n))) (g : H b c) (f : H a b)
                 → F a c (m a b c g f) ≡ RCo.famcomp (Fin (suc (suc n))) Q a b c (F b c g) (F a b f))
              (noIn : (a : Fin (suc (suc n))) → H a fzero → ⊥) where

  module TR = TowerRel H m hH Q F φ noIn
  open TR using (module T ; module CP) public
  module BFb = BridgeFun H m Q F φ

  ----------------------------------------------------------------------
  -- The big model's partners.

  PartB : (i : ℕᵉ) (gb : T.Bb.G i) → T.Tb.Pc i gb → Set
  PartB i gb π = Σ (T.Mb.I∫.⟦ Γₖ i ⟧C) (λ γ∫ → T.Mb.𝔅C (Γₖ i) γ∫ (fst gb) (fst (snd gb)) (T.cpeB i gb π) (snd (snd gb)))

  SCB : (i : ℕᵉ) → T.Bb.G i → Set
  SCB i gb = Σ (T.Tb.Pc i gb) (PartB i gb)

  partCB : (i : ℕᵉ) (gb : T.Bb.G i) (π : T.Tb.Pc i gb) → isContr (PartB i gb π)
  partCB i gb π = BFb.ctx-contr i (fst gb) (fst (snd gb)) (T.cpeB i gb π) (snd (snd gb))

  canB : (i : ℕᵉ) (gb : T.Bb.G i) (π : T.Tb.Pc i gb) → PartB i gb π
  canB i gb π = fst (partCB i gb π)

  module LB (i : ℕᵉ) (gb : T.Bb.G i) = Lift (PartB i gb) (partCB i gb)

  projB : (i : ℕᵉ) (gb : T.Bb.G (suc i)) → SCB (suc i) gb → SCB i (T.Bb.pr i gb)
  projB i gb z = fst (fst z) , fst (fst (snd z)) , fst (snd (snd z))

  relRB : (i : ℕᵉ) (gb : T.Bb.G i) (R : T.Mb.I∫.⟦ Γₖ i ⟧C → Set) {u v : SCB i gb} → u ≡ v → R (fst (snd u)) → R (fst (snd v))
  relRB i gb R w = tr (λ z → R (fst (snd z))) w

  relRB-step : (i : ℕᵉ) (gb : T.Bb.G (suc i)) (R₀ : T.Mb.I∫.⟦ Γₖ i ⟧C → Set)
               (S : (γ : T.Mb.I∫.⟦ Γₖ i ⟧C) → T.Mb.I∫.⟦ Aₖ i ⟧T γ → R₀ γ → Set)
               {u v : SCB (suc i) gb} (w : u ≡ v)
               (x : Σ (R₀ (fst (fst (snd u)))) (S (fst (fst (snd u))) (snd (fst (snd u)))))
             → fst (relRB (suc i) gb (λ γ → Σ (R₀ (fst γ)) (S (fst γ) (snd γ))) w x)
               ≡ relRB i (T.Bb.pr i gb) R₀ (ap (projB i gb) w) (fst x)
  relRB-step i gb R₀ S refl x = refl

  ----------------------------------------------------------------------
  -- The tower's big partner at the point inv E μ, moved to the
  -- canonical one (along refl: the point is exact).

  ptB : (i : ℕᵉ) (gb : T.Bb.G i) (gs : T.Bs.G i) (μ' : Σ (T.Ts.Pc i gs) (CP.Tops i gb gs (T.r1 i gb gs))) → T.Tb.Pc i gb
  ptB i gb gs μ' = inv (CP.E i gb gs (T.r1 i gb gs)) μ'

  bigP : (i : ℕᵉ) (gb : T.Bb.G i) (gs : T.Bs.G i) (μ' : Σ (T.Ts.Pc i gs) (CP.Tops i gb gs (T.r1 i gb gs)))
       → _≡_ {A = SCB i gb} (ptB i gb gs μ' , fst (T.invN i gb gs (ptB i gb gs μ'))) (ptB i gb gs μ' , canB i gb (ptB i gb gs μ'))
  bigP i gb gs μ' = LB.liftP i gb refl (fst (T.invN i gb gs (ptB i gb gs μ'))) (canB i gb (ptB i gb gs μ'))

  bigP-step : (i : ℕᵉ) (gb : T.Bb.G (suc i)) (gs : T.Bs.G (suc i))
              (μ' : Σ (T.Ts.Pc (suc i) gs) (CP.Tops (suc i) gb gs (T.r1 (suc i) gb gs)))
            → ap (projB i gb) (bigP (suc i) gb gs μ') ≡ bigP i (T.Bb.pr i gb) (T.Bs.pr i gs) (fst (fst μ') , fst (snd μ'))
  bigP-step i gb gs μ' =
    LB.unique i (T.Bb.pr i gb) (ap (projB i gb) (bigP (suc i) gb gs μ')) (bigP i (T.Bb.pr i gb) (T.Bs.pr i gs) (fst (fst μ') , fst (snd μ')))
      ( sym (ap-∘ (projB i gb) fst (bigP (suc i) gb gs μ'))
      ∙ ap-∘ fst fst (bigP (suc i) gb gs μ')
      ∙ ap (ap fst) (LB.liftP-fst (suc i) gb refl (fst (T.invN (suc i) gb gs (ptB (suc i) gb gs μ')))
                                  (canB (suc i) gb (ptB (suc i) gb gs μ')))
      ∙ sym (LB.liftP-fst i (T.Bb.pr i gb) refl
                          (fst (T.invN i (T.Bb.pr i gb) (T.Bs.pr i gs) (ptB i (T.Bb.pr i gb) (T.Bs.pr i gs) (fst (fst μ') , fst (snd μ')))))
                          (canB i (T.Bb.pr i gb) (ptB i (T.Bb.pr i gb) (T.Bs.pr i gs) (fst (fst μ') , fst (snd μ'))))))

  ----------------------------------------------------------------------
  -- The tower's relation, canonical at both ends.

  relNB : (i : ℕᵉ) (gb : T.Bb.G i) (gs : T.Bs.G i) (μ' : Σ (T.Ts.Pc i gs) (CP.Tops i gb gs (T.r1 i gb gs)))
        → T.R.N.⟦ Γₖ i ⟧Cᴺ (fst (TR.can i gs (fst μ'))) (fst (canB i gb (ptB i gb gs μ')))
  relNB i gb gs μ' = relRB i gb (λ γ → T.R.N.⟦ Γₖ i ⟧Cᴺ (fst (TR.can i gs (fst μ'))) γ) (bigP i gb gs μ') (TR.relNT i gb gs μ')

  relNB-step : (i : ℕᵉ) (gb : T.Bb.G (suc i)) (gs : T.Bs.G (suc i))
               (μ' : Σ (T.Ts.Pc (suc i) gs) (CP.Tops (suc i) gb gs (T.r1 (suc i) gb gs)))
             → fst (relNB (suc i) gb gs μ') ≡ relNB i (T.Bb.pr i gb) (T.Bs.pr i gs) (fst (fst μ') , fst (snd μ'))
  relNB-step i gb gs μ' =
      relRB-step i gb R₀
        (λ γ a r → T.R.N.⟦ Aₖ i ⟧Tᴺ r (snd (fst (TR.can (suc i) gs (fst μ')))) a)
        (bigP (suc i) gb gs μ') (TR.relNT (suc i) gb gs μ')
    ∙ ap (λ w → relRB i (T.Bb.pr i gb) R₀ w (fst (TR.relNT (suc i) gb gs μ'))) (bigP-step i gb gs μ')
    ∙ ap (relRB i (T.Bb.pr i gb) R₀ (bigP i (T.Bb.pr i gb) (T.Bs.pr i gs) (fst (fst μ') , fst (snd μ'))))
         (TR.relNT-step i gb gs μ')
    where
      R₀ : T.Mb.I∫.⟦ Γₖ i ⟧C → Set
      R₀ γ = T.R.N.⟦ Γₖ i ⟧Cᴺ (fst (TR.can i (T.Bs.pr i gs) (fst (fst μ')))) γ

  ----------------------------------------------------------------------
  -- The top part of the new cell of a point through E (suc i)'s inverse.

  topInv : (i : ℕᵉ) (gb : T.Bb.G (suc i)) (gs : T.Bs.G (suc i)) (λ'' : T.Ts.Pc (suc i) gs)
           (τ' : CP.Tops i (T.Bb.pr i gb) (T.Bs.pr i gs) (T.r1 i (T.Bb.pr i gb) (T.Bs.pr i gs)) (fst λ''))
           (x : T.Tb.Top i gb (inv (CP.E i (T.Bb.pr i gb) (T.Bs.pr i gs) (T.r1 i (T.Bb.pr i gb) (T.Bs.pr i gs))) (fst λ'' , τ')))
         → fst (fst (T.Tb.spl i gb (inv (CP.E i (T.Bb.pr i gb) (T.Bs.pr i gs) (T.r1 i (T.Bb.pr i gb) (T.Bs.pr i gs))) (fst λ'' , τ')))
                    (snd (inv (CP.E (suc i) gb gs (T.r1 (suc i) gb gs)) (λ'' , τ' , x))))
           ≡ x
  topInv i gb gs λ'' τ' x =
      ap fst (inv-ε (T.Tb.spl i gb π) (inv (trE (T.Tb.Top i gb) (sym (inv-η E₀ π))) (fst c) , inv (r π) (snd c)))
    ∙ inv-trE (T.Tb.Top i gb) (sym (inv-η E₀ π)) (fst c)
    ∙ ap (tr (T.Tb.Top i gb) (sym (sym (inv-η E₀ π))))
         (fst-tr× (λ μ' → T.Tb.Top i gb (inv E₀ μ')) (λ μ' → T.Ts.Ac i gs (fst μ')) (sym (ε' E₀ (fst λ'' , τ'))) x (snd λ''))
    ∙ topTr E₀ (T.Tb.Top i gb) (fst λ'' , τ') x
    where
      E₀ = CP.E i (T.Bb.pr i gb) (T.Bs.pr i gs) (T.r1 i (T.Bb.pr i gb) (T.Bs.pr i gs))
      r  = snd (T.r1 (suc i) gb gs)
      π  = inv E₀ (fst λ'' , τ')
      c  = tr (λ μ' → T.Tb.Top i gb (inv E₀ μ') × T.Ts.Ac i gs (fst μ')) (sym (ε' E₀ (fst λ'' , τ'))) (x , snd λ'')
