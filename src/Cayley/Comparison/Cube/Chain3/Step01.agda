{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- The naturality relation along L → U′ that Naturality/TopParts provides and
-- the one that comes from the big cone agree: the bridge β.
--
-- Two of chain 3's given triangles, D = (L, U, U′) and A′ = (L, U′, T′),
-- share the edge (L, U′).  D has it from the tower that proves (R2), the
-- hypothesis that the top part of a cone is a product over the top
-- simplices; A′ has it from the second peel of the big cone.  Chain3.Step02
-- to Chain3.Step21 show that β is compatible with the step between levels.
--
-- D's (L, U) edge, relocated, is SecondPeel.LabelConeGlue's R-LU
-- on the nose; its (L, U′) edge, relocated to the cube's U′-point λU
-- (Tower.Step24.relUη), has the type of SecondPeel.BigConeGlue's R-LU′ (=
-- XB.relNBπ λU) but is not it on the nose: the (R2) big tower's relNT
-- sits at inv E (E λU), with its small end moved along ε′ (εT) and its
-- big end along bigP and then η (ηX); relNBπ λU moves both ends along
-- refl at λU.  Here:
--
--   BridgeA        generically (partners with contractible fibres, a
--                  relation between their ∫-points, one tower datum per
--                  big point): moving the datum at π₁ along a small path
--                  e and the big path q : π₁ ≡ π is moving the datum at
--                  π along refl, as soon as e ≡ ap ptS q (J on q, then
--                  Lift.unique for the two big-end lifts over refl);
--   εη             at XB's peel E: ap fst (ε′ᵒ E (E λU)) ≡ ap ptS (ηᵒ E λU)
--                  (ε′ᵒ-β, ηᵒ-β and the half-adjoint τ);
--   shLU′          the cube's (L, U′) edge of D is R-LU′ (a path, by
--                  BridgeA at XB's data).
------------------------------------------------------------------------

module Cayley.Comparison.Cube.Chain3.Step01 where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences using (ap-∘ ; ap-∙ ; τ)
open import Cayley.Instances.SemiSimplicialTypes using (_<_ ; fzero ; Δ₊)
open import Cayley.Comparison.CayleySide.TruncatedData using (Ob)
open import Cayley.Correctness.Translation.Words using (ℕᵉ ; suc)
open import Cayley.Correctness.Translation.Levels using (Γₖ)
import Cayley.Comparison.CayleySide.TruncatedTypes as SL
import Cayley.Recursion.Step as RCo
import Cayley.Comparison.Assembly.ConePeeling as ConePeeling
import Cayley.Comparison.Assembly.ConeGraphs as ConeGraphs
import Cayley.Comparison.Cube.Setup.Vertices as BrC
import Cayley.Comparison.Naturality.SecondPeel.BigConeGlue as GlH
import Cayley.Comparison.Naturality.TopParts.Invariant as R2WI
import Cayley.Comparison.Cube.Tower.Step24 as V
open import Cayley.Comparison.Naturality.TopParts.Relocation using (module Lift)
open import Cayley.Comparison.Naturality.TopParts.CounitCoherence using (ε'ᵒ ; ε'ᵒ-β)
open import Cayley.Comparison.Cube.Tower.Step23 using (ηᵒ ; ηᵒ-β)

------------------------------------------------------------------------
-- Generic.

tr-∙ : {A : Set} (F : A → Set) {x y z : A} (p : x ≡ y) (q : y ≡ z) (u : F x)
     → tr F q (tr F p u) ≡ tr F (p ∙ q) u
tr-∙ F refl q u = refl

module BridgeA {P S G G' : Set}
  (PS : S → Set) (cS : (s : S) → isContr (PS s))
  (PB : P → Set) (cB : (π : P) → isContr (PB π))
  (ιS : {s : S} → PS s → G) (ιB : {π : P} → PB π → G')
  (Rel : G → G' → Set)
  (ptS : P → S)
  (xs : (π : P) → PS (ptS π)) (xb : (π : P) → PB π)
  (r : (π : P) → Rel (ιS (xs π)) (ιB (xb π))) where

  module LS = Lift PS cS
  module LB = Lift PB cB

  canS : (s : S) → PS s
  canS s = fst (cS s)

  canB : (π : P) → PB π
  canB π = fst (cB π)

  -- the datum at π, its small end moved along p to the canonical partner
  relocS : {π : P} {s : S} (p : ptS π ≡ s) → Rel (ιS (canS s)) (ιB (xb π))
  relocS {π} {s} p = tr (λ z → Rel (ιS (snd z)) (ιB (xb π))) (LS.liftP p (xs π) (canS s)) (r π)

  -- a relation with canonical small end, its big end moved along q
  relocB : {π₁ π₂ : P} {s : S} (q : π₁ ≡ π₂) (x : PB π₁) → Rel (ιS (canS s)) (ιB x) → Rel (ιS (canS s)) (ιB (canB π₂))
  relocB {π₁} {π₂} {s} q x = tr (λ z → Rel (ιS (canS s)) (ιB (snd z))) (LB.liftP q x (canB π₂))

  private
    core : (π : P) (s : S) (X : Rel (ιS (canS s)) (ιB (xb π)))
         → relocB {π} {π} {s} refl (canB π) (relocB {π} {π} {s} refl (xb π) X) ≡ relocB {π} {π} {s} refl (xb π) X
    core π s X =
        tr-∙ (λ z → Rel (ιS (canS s)) (ιB (snd z))) w₁ w₂ X
      ∙ ap (λ w → tr (λ z → Rel (ιS (canS s)) (ιB (snd z))) w X)
           (LB.unique (w₁ ∙ w₂) w₁
              ( ap-∙ fst w₁ w₂
              ∙ ap (λ v → v ∙ ap fst w₂) (LB.liftP-fst refl (xb π) (canB π))
              ∙ LB.liftP-fst refl (canB π) (canB π)
              ∙ sym (LB.liftP-fst refl (xb π) (canB π))))
      where
        w₁ = LB.liftP refl (xb π) (canB π)
        w₂ = LB.liftP refl (canB π) (canB π)

  bridge : {π₁ π : P} (q : π₁ ≡ π) (e : ptS π₁ ≡ ptS π) → e ≡ ap ptS q
         → relocB {π₁} {π} {ptS π} q (canB π₁) (relocB {π₁} {π₁} {ptS π} refl (xb π₁) (relocS {π₁} {ptS π} e))
           ≡ relocB {π} {π} {ptS π} refl (xb π) (relocS {π} {ptS π} refl)
  bridge {π₁} refl .refl refl = core π₁ (ptS π₁) (relocS {π₁} {ptS π₁} refl)

------------------------------------------------------------------------
-- At the cube.

module Sp (k : ℕᵉ) where

  open ConePeeling k using (M)

  module AtD (n : ℕ) (hn' : suc M < n) (X' : Ob (suc M) → Set)
    (F' : (a b : Ob (suc M)) → SL.Δ≤ (suc M) a b → RCo.Fam (Ob (suc M)) (λ a _ → X' a) a b)
    (φ' : (a b c : Ob (suc M)) (g : SL.Δ≤ (suc M) b c) (f : SL.Δ≤ (suc M) a b)
        → F' a c (SL.Δ≤-comp (suc M) a b c g f)
        ≡ RCo.famcomp (Ob (suc M)) (λ a _ → X' a) a b c (F' b c g) (F' a b f)) where

    module AtL (t : ConePeeling.AtData.Sm.Ftop k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ'))
               (p : ConePeeling.AtData.Sm.φtop k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t)
               (w : (θ : Δ₊ (suc M) n) → Σ (X' fzero) (ConePeeling.AtData.Qθ k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') θ t))
               (θ : Δ₊ (suc M) n)
               (nIc : (a : Ob (suc M)) → ConeGraphs.Gr M n a fzero → ⊥)
               (nIU : (a : Ob (suc M)) → ConeGraphs.Gr M (suc M) a fzero → ⊥)
               (nIT : (a : Ob (suc (suc M))) → ConeGraphs.Gr (suc M) n a fzero → ⊥) where

      -- ε′ against η at XB's peel.
      εη : (i : ℕᵉ) (gU : (GlH.Sp.AtD.AtL.XB.T.Bb.G k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) i) (gL : (GlH.Sp.AtD.AtL.XB.T.Bs.G k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) i) (λU : (GlH.Sp.AtD.AtL.XB.T.Tb.Pc k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) i gU)
         → ap fst (ε'ᵒ ((GlH.Sp.AtD.AtL.XB.CP.E k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) i gU gL ((GlH.Sp.AtD.AtL.XB.T.r1 k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) i gU gL)) (fst ((GlH.Sp.AtD.AtL.XB.CP.E k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) i gU gL ((GlH.Sp.AtD.AtL.XB.T.r1 k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) i gU gL)) λU))
           ≡ ap ((GlH.Sp.AtD.AtL.XB.ptS k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) i gU gL) (ηᵒ ((GlH.Sp.AtD.AtL.XB.CP.E k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) i gU gL ((GlH.Sp.AtD.AtL.XB.T.r1 k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) i gU gL)) λU)
      εη i gU gL λU =
          ap (ap fst) (ε'ᵒ-β ((GlH.Sp.AtD.AtL.XB.CP.E k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) i gU gL ((GlH.Sp.AtD.AtL.XB.T.r1 k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) i gU gL)) (fst ((GlH.Sp.AtD.AtL.XB.CP.E k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) i gU gL ((GlH.Sp.AtD.AtL.XB.T.r1 k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) i gU gL)) λU))
        ∙ ap (ap fst) (sym (τ ((GlH.Sp.AtD.AtL.XB.CP.E k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) i gU gL ((GlH.Sp.AtD.AtL.XB.T.r1 k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) i gU gL)) λU))
        ∙ sym (ap-∘ (fst ((GlH.Sp.AtD.AtL.XB.CP.E k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) i gU gL ((GlH.Sp.AtD.AtL.XB.T.r1 k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) i gU gL))) fst (inv-η ((GlH.Sp.AtD.AtL.XB.CP.E k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) i gU gL ((GlH.Sp.AtD.AtL.XB.T.r1 k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) i gU gL)) λU))
        ∙ ap (ap ((GlH.Sp.AtD.AtL.XB.ptS k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) i gU gL)) (sym (ηᵒ-β ((GlH.Sp.AtD.AtL.XB.CP.E k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) i gU gL ((GlH.Sp.AtD.AtL.XB.T.r1 k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) i gU gL)) λU))

      -- The cube's (L, U′) edge of D is the HX square's R-LU′.
      shLU' : (i : ℕᵉ) (gU : (GlH.Sp.AtD.AtL.XB.T.Bb.G k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) i) (gL : (GlH.Sp.AtD.AtL.XB.T.Bs.G k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) i) (λU : (GlH.Sp.AtD.AtL.XB.T.Tb.Pc k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) i gU)
            → (V.Sp.AtD.AtL.relUη k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL λU (λ γ → (GlH.Sp.AtD.AtL.XB.T.R.N.⟦_⟧Cᴺ k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (Γₖ i) (fst ((GlH.Sp.AtD.AtL.XB.TR.can k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) i gL ((GlH.Sp.AtD.AtL.Lpt k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) i gU gL λU))) γ)
                ((R2WI.AtX.RX.relNT k X' F' φ' (λ _ → nIU)) i gU gL ((GlH.Sp.AtD.AtL.Lpt k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) i gU gL λU , snd (fst ((GlH.Sp.AtD.AtL.XB.CP.E k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) i gU gL ((GlH.Sp.AtD.AtL.XB.T.r1 k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) i gU gL)) λU)))
              ≡ (GlH.Sp.AtD.AtL.R-LU k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) i gU gL λU
      shLU' i gU gL λU =
        BridgeA.bridge {(GlH.Sp.AtD.AtL.XB.T.Tb.Pc k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) i gU} {(GlH.Sp.AtD.AtL.XB.T.Ts.Pc k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) i gL} {(GlH.Sp.AtD.AtL.XB.T.Ms.I∫.⟦_⟧C k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (Γₖ i)} {(GlH.Sp.AtD.AtL.XB.T.Mb.I∫.⟦_⟧C k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (Γₖ i)}
          ((GlH.Sp.AtD.AtL.XB.TR.Part k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) i gL) ((GlH.Sp.AtD.AtL.XB.TR.partC k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) i gL) ((GlH.Sp.AtD.AtL.XB.PartB k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) i gU) ((GlH.Sp.AtD.AtL.XB.partCB k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) i gU)
          (λ x → fst x) (λ x → fst x) (λ γs γb → (GlH.Sp.AtD.AtL.XB.T.R.N.⟦_⟧Cᴺ k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (Γₖ i) γs γb)
          ((GlH.Sp.AtD.AtL.XB.ptS k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) i gU gL)
          (λ π → fst (snd ((GlH.Sp.AtD.AtL.XB.T.invN k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) i gU gL π))) (λ π → fst ((GlH.Sp.AtD.AtL.XB.T.invN k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) i gU gL π))
          (λ π → snd (snd ((GlH.Sp.AtD.AtL.XB.T.invN k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) i gU gL π)))
          {inv ((GlH.Sp.AtD.AtL.XB.CP.E k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) i gU gL ((GlH.Sp.AtD.AtL.XB.T.r1 k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) i gU gL)) (fst ((GlH.Sp.AtD.AtL.XB.CP.E k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) i gU gL ((GlH.Sp.AtD.AtL.XB.T.r1 k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) i gU gL)) λU)} {λU}
          ((V.Sp.AtD.AtL.ηX k n hn' X' F' φ' t p w θ nIc nIU nIT) i gU gL λU)
          (ap fst (ε'ᵒ ((GlH.Sp.AtD.AtL.XB.CP.E k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) i gU gL ((GlH.Sp.AtD.AtL.XB.T.r1 k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) i gU gL)) (fst ((GlH.Sp.AtD.AtL.XB.CP.E k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) i gU gL ((GlH.Sp.AtD.AtL.XB.T.r1 k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) i gU gL)) λU)))
          (εη i gU gL λU)
