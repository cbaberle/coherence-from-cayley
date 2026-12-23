{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- The relation between the model at a face and the cone of the face's label,
-- moved to the canonical point at its small end.
--
-- This is TopParts.Relocation for the towers of RestParts.FaceTower, whose
-- small model is only embedded in the big model's restriction (TowerG), not
-- equal to it.  The ∫-partner of a cell is the related cell over the
-- category of elements (Elements.Main).
--
-- TowerRelG.AtE at a TowerG and its embedding (eW, eH, μ): TowerRel's
-- text with Tower's names replaced by TowerG's (T.r1, T.invN, T.R by
-- TE.r1, TE.invN, TE.R; T.cpeS by TE.cpeS):
--
--   Part, SC, can, reloc, unique, proj, relocStep, relR, relR-step
--          the small model's ∫-partners and their relocation;
--   εT, ptT, relocT, CohR, relocT-step
--          the tower's small partner relocated to the canonical one, and
--          its level step (TopParts.PeelingCoherence's Coh);
--   relNT, relNT-step
--          the tower's NatI relation moved to the canonical small
--          partner, and its first component one level up;
--   topInv the top part of the new cell of a point built through
--          E (suc i)'s inverse is the given top part
--          (SecondPeel.PathLemmas).
--
-- State everything about the tower with this module's names (T, TE,
-- CP): see TopParts.Relocation.
------------------------------------------------------------------------

module Cayley.Comparison.Naturality.SecondPeel.Relocation where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences using (ap-∘ ; ε' ; trE)
open import Cayley.Instances.SemiSimplicialTypes using (Fin ; fzero ; fsuc)
open import Cayley.Correctness.Syntax.Base using (module Syntax)
open Syntax
open import Cayley.Correctness.Translation.Words using (ℕᵉ ; suc)
open import Cayley.Correctness.Translation.Levels using (Γₖ ; Aₖ)
import Cayley.Recursion.Step as RCo
open import Cayley.Comparison.CayleySide.RestrictionLemmas using (isSet)
open import Cayley.Comparison.Naturality.Elements.Main using (module BridgeFun)
open import Cayley.Comparison.Naturality.RestParts.FaceTower using (module TowerG)
open import Cayley.Comparison.Naturality.TopParts.CounitCoherence using (ε'ᵒ)
open import Cayley.Comparison.Naturality.TopParts.PeelingCoherence using (module CohPeel)
open import Cayley.Comparison.Naturality.TopParts.Relocation using (module Lift)
open import Cayley.Comparison.Naturality.SecondPeel.PathLemmas using (inv-trE ; fst-tr× ; topTr)

module TowerRelG {n : ℕ} (H : Fin (suc (suc n)) → Fin (suc (suc n)) → Set) (m : (a b c : Fin (suc (suc n))) → H b c → H a b → H a c)
                 (hH : (a b : Fin (suc (suc n))) → isSet (H a b))
                 (Q : Fin (suc (suc n)) → ⊤ → Set)
                 (F : (a b : Fin (suc (suc n))) → H a b → RCo.Fam (Fin (suc (suc n))) Q a b)
                 (φ : (a b c : Fin (suc (suc n))) (g : H b c) (f : H a b)
                    → F a c (m a b c g f) ≡ RCo.famcomp (Fin (suc (suc n))) Q a b c (F b c g) (F a b f))
                 (noIn : (a : Fin (suc (suc n))) → H a fzero → ⊥)
                 (Hs : Fin (suc n) → Fin (suc n) → Set) (ms : (a b c : Fin (suc n)) → Hs b c → Hs a b → Hs a c)
                 (hHs : (a b : Fin (suc n)) → isSet (Hs a b))
                 (Qs : Fin (suc n) → ⊤ → Set)
                 (Fs : (a b : Fin (suc n)) → Hs a b → RCo.Fam (Fin (suc n)) Qs a b)
                 (φs : (a b c : Fin (suc n)) (g : Hs b c) (f : Hs a b)
                     → Fs a c (ms a b c g f) ≡ RCo.famcomp (Fin (suc n)) Qs a b c (Fs b c g) (Fs a b f)) where

  module T = TowerG H m hH Q F φ noIn Hs ms hHs Qs Fs φs

  module AtE (eW : (a : Fin (suc n)) → Qs a tt ≃ Q (fsuc a) tt)
             (eH : (x y : T.Ms.∫Ob)
                 → T.Ms.∫H x y ≃ T.Mb.∫H (fsuc (fst x) , fst (eW (fst x)) (snd x)) (fsuc (fst y) , fst (eW (fst y)) (snd y)))
             (μ : (x y z : T.Ms.∫Ob) (g : T.Ms.∫H y z) (f : T.Ms.∫H x y)
                → fst (eH x z) (T.Ms.∫m x y z g f)
                  ≡ T.Mb.∫m (fsuc (fst x) , fst (eW (fst x)) (snd x)) (fsuc (fst y) , fst (eW (fst y)) (snd y))
                            (fsuc (fst z) , fst (eW (fst z)) (snd z)) (fst (eH y z) g) (fst (eH x y) f)) where

    module TE = T.Emb eW eH μ
    module CP = CohPeel T.Bb.G T.Bb.pr T.Bs.G T.Bs.pr T.Tb.Pc T.Tb.Ac T.Tb.stc T.Tb.zc
                        T.Ts.Pc T.Ts.Ac T.Ts.stc T.Ts.zc T.Tb.Top T.Tb.Rest T.Tb.spl
    module BF = BridgeFun Hs ms Qs Fs φs

    --------------------------------------------------------------------
    -- The small contexts.

    Part : (i : ℕᵉ) (gs : T.Bs.G i) → T.Ts.Pc i gs → Set
    Part i gs λ' = Σ (T.Ms.I∫.⟦ Γₖ i ⟧C) (λ γ∫' → T.Ms.𝔅C (Γₖ i) γ∫' (fst gs) (fst (snd gs)) (TE.cpeS i gs λ') (snd (snd gs)))

    SC : (i : ℕᵉ) → T.Bs.G i → Set
    SC i gs = Σ (T.Ts.Pc i gs) (Part i gs)

    partC : (i : ℕᵉ) (gs : T.Bs.G i) (λ' : T.Ts.Pc i gs) → isContr (Part i gs λ')
    partC i gs λ' = BF.ctx-contr i (fst gs) (fst (snd gs)) (TE.cpeS i gs λ') (snd (snd gs))

    can : (i : ℕᵉ) (gs : T.Bs.G i) (λ' : T.Ts.Pc i gs) → Part i gs λ'
    can i gs λ' = fst (partC i gs λ')

    module L (i : ℕᵉ) (gs : T.Bs.G i) = Lift (Part i gs) (partC i gs)

    reloc : (i : ℕᵉ) (gs : T.Bs.G i) {λ₁ λ₂ : T.Ts.Pc i gs} (p : λ₁ ≡ λ₂) (x : Part i gs λ₁)
          → _≡_ {A = SC i gs} (λ₁ , x) (λ₂ , can i gs λ₂)
    reloc i gs p x = L.liftP i gs p x (can i gs _)

    reloc-fst : (i : ℕᵉ) (gs : T.Bs.G i) {λ₁ λ₂ : T.Ts.Pc i gs} (p : λ₁ ≡ λ₂) (x : Part i gs λ₁)
              → ap fst (reloc i gs p x) ≡ p
    reloc-fst i gs p x = L.liftP-fst i gs p x (can i gs _)

    unique : (i : ℕᵉ) (gs : T.Bs.G i) {u v : SC i gs} (p q : u ≡ v) → ap fst p ≡ ap fst q → p ≡ q
    unique i gs = L.unique i gs

    proj : (i : ℕᵉ) (gs : T.Bs.G (suc i)) → SC (suc i) gs → SC i (T.Bs.pr i gs)
    proj i gs z = fst (fst z) , fst (fst (snd z)) , fst (snd (snd z))

    relocStep : (i : ℕᵉ) (gs : T.Bs.G (suc i)) {λ₁ λ₂ : T.Ts.Pc (suc i) gs} (p₁ : λ₁ ≡ λ₂) (x : Part (suc i) gs λ₁)
                (p₀ : fst λ₁ ≡ fst λ₂) → ap fst p₁ ≡ p₀
              → ap (proj i gs) (reloc (suc i) gs p₁ x) ≡ reloc i (T.Bs.pr i gs) p₀ (fst (fst x) , fst (snd x))
    relocStep i gs p₁ x p₀ e =
      unique i (T.Bs.pr i gs) (ap (proj i gs) (reloc (suc i) gs p₁ x)) (reloc i (T.Bs.pr i gs) p₀ (fst (fst x) , fst (snd x)))
        ( sym (ap-∘ (proj i gs) fst (reloc (suc i) gs p₁ x))
        ∙ ap-∘ fst fst (reloc (suc i) gs p₁ x)
        ∙ ap (ap fst) (reloc-fst (suc i) gs p₁ x)
        ∙ e
        ∙ sym (reloc-fst i (T.Bs.pr i gs) p₀ (fst (fst x) , fst (snd x))))

    relR : (i : ℕᵉ) (gs : T.Bs.G i) (R : T.Ms.I∫.⟦ Γₖ i ⟧C → Set) {u v : SC i gs} → u ≡ v → R (fst (snd u)) → R (fst (snd v))
    relR i gs R w = tr (λ z → R (fst (snd z))) w

    relR-step : (i : ℕᵉ) (gs : T.Bs.G (suc i)) (R₀ : T.Ms.I∫.⟦ Γₖ i ⟧C → Set)
                (S : (γ : T.Ms.I∫.⟦ Γₖ i ⟧C) → T.Ms.I∫.⟦ Aₖ i ⟧T γ → R₀ γ → Set)
                {u v : SC (suc i) gs} (w : u ≡ v)
                (x : Σ (R₀ (fst (fst (snd u)))) (S (fst (fst (snd u))) (snd (fst (snd u)))))
              → fst (relR (suc i) gs (λ γ → Σ (R₀ (fst γ)) (S (fst γ) (snd γ))) w x)
                ≡ relR i (T.Bs.pr i gs) R₀ (ap (proj i gs) w) (fst x)
    relR-step i gs R₀ S refl x = refl

    --------------------------------------------------------------------
    -- The tower's relocation.

    εT : (i : ℕᵉ) (gb : T.Bb.G i) (gs : T.Bs.G i) (μ' : Σ (T.Ts.Pc i gs) (CP.Tops i gb gs (TE.r1 i gb gs)))
       → fst (CP.E i gb gs (TE.r1 i gb gs)) (inv (CP.E i gb gs (TE.r1 i gb gs)) μ') ≡ μ'
    εT i gb gs μ' = ε'ᵒ (CP.E i gb gs (TE.r1 i gb gs)) μ'

    ptT : (i : ℕᵉ) (gb : T.Bb.G i) (gs : T.Bs.G i) → Σ (T.Ts.Pc i gs) (CP.Tops i gb gs (TE.r1 i gb gs)) → SC i gs
    ptT i gb gs μ' = fst (fst (CP.E i gb gs (TE.r1 i gb gs)) (inv (CP.E i gb gs (TE.r1 i gb gs)) μ'))
                   , fst (snd (TE.invN i gb gs (inv (CP.E i gb gs (TE.r1 i gb gs)) μ')))

    relocT : (i : ℕᵉ) (gb : T.Bb.G i) (gs : T.Bs.G i) (μ' : Σ (T.Ts.Pc i gs) (CP.Tops i gb gs (TE.r1 i gb gs)))
           → ptT i gb gs μ' ≡ (fst μ' , can i gs (fst μ'))
    relocT i gb gs μ' = reloc i gs (ap fst (εT i gb gs μ')) (fst (snd (TE.invN i gb gs (inv (CP.E i gb gs (TE.r1 i gb gs)) μ'))))

    apfst-pB : (i : ℕᵉ) (gb : T.Bb.G (suc i)) (gs : T.Bs.G (suc i)) (hr : CP.R1 (suc i) gb gs)
               {u v : Σ (T.Ts.Pc (suc i) gs) (CP.Tops (suc i) gb gs hr)} (P : u ≡ v)
             → ap fst (ap fst P) ≡ ap fst (ap (CP.Cm.pB i gb gs (fst hr) (snd hr)) P)
    apfst-pB i gb gs hr refl = refl

    CohR : (i : ℕᵉ) (gb : T.Bb.G (suc i)) (gs : T.Bs.G (suc i))
           (μ' : Σ (T.Ts.Pc (suc i) gs) (CP.Tops (suc i) gb gs (TE.r1 (suc i) gb gs)))
         → ap fst (ap fst (εT (suc i) gb gs μ'))
           ≡ ap fst (εT i (T.Bb.pr i gb) (T.Bs.pr i gs) (fst (fst μ') , fst (snd μ')))
    CohR i gb gs μ' =
        apfst-pB i gb gs (TE.r1 (suc i) gb gs) (εT (suc i) gb gs μ')
      ∙ ap (ap fst) (CP.Coh i gb gs (TE.r1 (suc i) gb gs) μ')

    relocT-step : (i : ℕᵉ) (gb : T.Bb.G (suc i)) (gs : T.Bs.G (suc i))
                  (μ' : Σ (T.Ts.Pc (suc i) gs) (CP.Tops (suc i) gb gs (TE.r1 (suc i) gb gs)))
                → ap (proj i gs) (relocT (suc i) gb gs μ')
                  ≡ relocT i (T.Bb.pr i gb) (T.Bs.pr i gs) (fst (fst μ') , fst (snd μ'))
    relocT-step i gb gs μ' =
      relocStep i gs (ap fst (εT (suc i) gb gs μ'))
                (fst (snd (TE.invN (suc i) gb gs (inv (CP.E (suc i) gb gs (TE.r1 (suc i) gb gs)) μ'))))
                (ap fst (εT i (T.Bb.pr i gb) (T.Bs.pr i gs) (fst (fst μ') , fst (snd μ'))))
                (CohR i gb gs μ')

    relNT : (i : ℕᵉ) (gb : T.Bb.G i) (gs : T.Bs.G i) (μ' : Σ (T.Ts.Pc i gs) (CP.Tops i gb gs (TE.r1 i gb gs)))
          → TE.R.N.⟦ Γₖ i ⟧Cᴺ (fst (can i gs (fst μ'))) (fst (fst (TE.invN i gb gs (inv (CP.E i gb gs (TE.r1 i gb gs)) μ'))))
    relNT i gb gs μ' =
      relR i gs (λ γ → TE.R.N.⟦ Γₖ i ⟧Cᴺ γ (fst (fst (TE.invN i gb gs (inv (CP.E i gb gs (TE.r1 i gb gs)) μ')))))
              (relocT i gb gs μ') (snd (snd (TE.invN i gb gs (inv (CP.E i gb gs (TE.r1 i gb gs)) μ'))))

    relNT-step : (i : ℕᵉ) (gb : T.Bb.G (suc i)) (gs : T.Bs.G (suc i))
                 (μ' : Σ (T.Ts.Pc (suc i) gs) (CP.Tops (suc i) gb gs (TE.r1 (suc i) gb gs)))
               → fst (relNT (suc i) gb gs μ') ≡ relNT i (T.Bb.pr i gb) (T.Bs.pr i gs) (fst (fst μ') , fst (snd μ'))
    relNT-step i gb gs μ' =
        relR-step i gs
          (λ γ → TE.R.N.⟦ Γₖ i ⟧Cᴺ γ (fst (fst (fst (TE.invN (suc i) gb gs (inv (CP.E (suc i) gb gs (TE.r1 (suc i) gb gs)) μ'))))))
          (λ γ a r → TE.R.N.⟦ Aₖ i ⟧Tᴺ r a (snd (fst (fst (TE.invN (suc i) gb gs (inv (CP.E (suc i) gb gs (TE.r1 (suc i) gb gs)) μ'))))))
          (relocT (suc i) gb gs μ')
          (snd (snd (TE.invN (suc i) gb gs (inv (CP.E (suc i) gb gs (TE.r1 (suc i) gb gs)) μ'))))
      ∙ ap (λ w → relR i (T.Bs.pr i gs)
                    (λ γ → TE.R.N.⟦ Γₖ i ⟧Cᴺ γ (fst (fst (fst (TE.invN (suc i) gb gs (inv (CP.E (suc i) gb gs (TE.r1 (suc i) gb gs)) μ'))))))
                    w (fst (snd (snd (TE.invN (suc i) gb gs (inv (CP.E (suc i) gb gs (TE.r1 (suc i) gb gs)) μ'))))))
           (relocT-step i gb gs μ')

    --------------------------------------------------------------------
    -- The top part of the new cell of a point through E (suc i)'s inverse.

    topInv : (i : ℕᵉ) (gb : T.Bb.G (suc i)) (gs : T.Bs.G (suc i)) (λ'' : T.Ts.Pc (suc i) gs)
             (τ' : CP.Tops i (T.Bb.pr i gb) (T.Bs.pr i gs) (TE.r1 i (T.Bb.pr i gb) (T.Bs.pr i gs)) (fst λ''))
             (x : T.Tb.Top i gb (inv (CP.E i (T.Bb.pr i gb) (T.Bs.pr i gs) (TE.r1 i (T.Bb.pr i gb) (T.Bs.pr i gs))) (fst λ'' , τ')))
           → fst (fst (T.Tb.spl i gb (inv (CP.E i (T.Bb.pr i gb) (T.Bs.pr i gs) (TE.r1 i (T.Bb.pr i gb) (T.Bs.pr i gs))) (fst λ'' , τ')))
                      (snd (inv (CP.E (suc i) gb gs (TE.r1 (suc i) gb gs)) (λ'' , τ' , x))))
             ≡ x
    topInv i gb gs λ'' τ' x =
        ap fst (inv-ε (T.Tb.spl i gb π) (inv (trE (T.Tb.Top i gb) (sym (inv-η E₀ π))) (fst c) , inv (r π) (snd c)))
      ∙ inv-trE (T.Tb.Top i gb) (sym (inv-η E₀ π)) (fst c)
      ∙ ap (tr (T.Tb.Top i gb) (sym (sym (inv-η E₀ π))))
           (fst-tr× (λ μ' → T.Tb.Top i gb (inv E₀ μ')) (λ μ' → T.Ts.Ac i gs (fst μ')) (sym (ε' E₀ (fst λ'' , τ'))) x (snd λ''))
      ∙ topTr E₀ (T.Tb.Top i gb) (fst λ'' , τ') x
      where
        E₀ = CP.E i (T.Bb.pr i gb) (T.Bs.pr i gs) (TE.r1 i (T.Bb.pr i gb) (T.Bs.pr i gs))
        r  = snd (TE.r1 (suc i) gb gs)
        π  = inv E₀ (fst λ'' , τ')
        c  = tr (λ μ' → T.Tb.Top i gb (inv E₀ μ') × T.Ts.Ac i gs (fst μ')) (sym (ε' E₀ (fst λ'' , τ'))) (x , snd λ'')
