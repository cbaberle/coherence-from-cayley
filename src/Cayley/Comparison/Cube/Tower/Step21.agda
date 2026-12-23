{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- The naturality relation along U → T′ is the composite of those along
-- U → U′ and U′ → T′, and its step is the composite of their steps.
--
--   Tl, Tlm, TlC, TlD, F1S   the triangle (U, U′, T′) at the letters:
--            Nx's relation is a path from eHx's image, XT's a path, and
--            D's composite package (Setup.Vertices.SD) is Nx's retyped; the
--            ternary relation is r₁₃ ≡ r₁₂ ∙ r₂₃ (as TopParts.Triangle's);
--   ctxD     the composite at every cell context with its triangle
--            (Squares.Composites.ctxC, referenced with its parameters);
--   eU3      the composite moved to the cube's package along hU
--            (Setup.Vertices.cellsU): Tower.State's EU3 on the nose;
--   eU3-step, eU3-stepP   its first component one level up is the edge
--            at the first components (the composite's centre restricts
--            on the nose; cellsU through Tower.Step20.bridgeC-fst), and
--            the same along paths from given relations (the state's
--            pU3 form).
--
-- The inputs are relations at given ∫-points: Nx at the canonical U- and
-- U′-partners (the (R2) tower's, relocated) and XT's relNT at the canonical
-- U′-partner.
------------------------------------------------------------------------

module Cayley.Comparison.Cube.Tower.Step21 where

open import Cayley.Foundations.Prelude
open import Cayley.Instances.SemiSimplicialTypes using (_<_ ; fzero ; Δ₊)
open import Cayley.Comparison.CayleySide.TruncatedData using (Ob)
open import Cayley.Correctness.Syntax.Base using (module Interp)
open import Cayley.Correctness.Translation.Words using (ℕᵉ ; suc)
open import Cayley.Correctness.Translation.Levels using (Γₖ ; Aₖ)
import Cayley.Comparison.CayleySide.TruncatedTypes as SL
import Cayley.Recursion.Step as RCo
import Cayley.Comparison.Assembly.ConePeeling as ConePeeling
import Cayley.Comparison.Assembly.ConeGraphs as ConeGraphs
open import Cayley.Comparison.Naturality.Relation using (module NatI)
open import Cayley.Comparison.Naturality.Triangles.Generic using (Tri)
open import Cayley.Comparison.Naturality.Squares.Composites using (module SqPi)
import Cayley.Comparison.Naturality.TopParts.Inclusion as R2X
import Cayley.Comparison.Naturality.TopParts.Triangle as R2T
import Cayley.Comparison.Cube.Setup.Vertices as BrC
import Cayley.Comparison.Cube.Tower.State as S
open import Cayley.Comparison.Cube.Tower.Step20 using (bridgeC-fst)
open import Cayley.Comparison.Naturality.SecondPeel.LabelConeGlue using (ap₂)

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

      ----------------------------------------------------------------
      -- The triangle (U, U′, T′) at the letters.

      Tl : (a b : (BrC.Sp.AtD.AtL.ObU k n hn' X' F' φ' t p w θ nIc nIU nIT)) → Tri ((R2X.AtX.AtTop.Sx k X' F' φ' (λ _ → nIU) (fst (w θ))) a b) ((BrC.Sp.AtD.AtL.SXT k n hn' X' F' φ' t p w θ nIc nIU nIT) ((BrC.Sp.AtD.AtL.ιx k n hn' X' F' φ' t p w θ nIc nIU nIT) a) ((BrC.Sp.AtD.AtL.ιx k n hn' X' F' φ' t p w θ nIc nIU nIT) b)) ((BrC.Sp.AtD.AtL.SD k n hn' X' F' φ' t p w θ nIc nIU nIT) a b)
      Tl a b u₁ u₂ u₃ r₁₂ r₂₃ r₁₃ = r₁₃ ≡ r₁₂ ∙ r₂₃

      Tlm : (a b c : (BrC.Sp.AtD.AtL.ObU k n hn' X' F' φ' t p w θ nIc nIU nIT)) {g₁ : (BrC.Sp.AtD.AtL.HU k n hn' X' F' φ' t p w θ nIc nIU nIT) b c} {g₂ : (BrC.Sp.AtD.AtL.HU' k n hn' X' F' φ' t p w θ nIc nIU nIT) ((BrC.Sp.AtD.AtL.ιx k n hn' X' F' φ' t p w θ nIc nIU nIT) b) ((BrC.Sp.AtD.AtL.ιx k n hn' X' F' φ' t p w θ nIc nIU nIT) c)} {g₃ : (BrC.Sp.AtD.AtL.HT' k n hn' X' F' φ' t p w θ nIc nIU nIT) ((BrC.Sp.AtD.AtL.ιU'T' k n hn' X' F' φ' t p w θ nIc nIU nIT) ((BrC.Sp.AtD.AtL.ιx k n hn' X' F' φ' t p w θ nIc nIU nIT) b)) ((BrC.Sp.AtD.AtL.ιU'T' k n hn' X' F' φ' t p w θ nIc nIU nIT) ((BrC.Sp.AtD.AtL.ιx k n hn' X' F' φ' t p w θ nIc nIU nIT) c))}
            {f₁ : (BrC.Sp.AtD.AtL.HU k n hn' X' F' φ' t p w θ nIc nIU nIT) a b} {f₂ : (BrC.Sp.AtD.AtL.HU' k n hn' X' F' φ' t p w θ nIc nIU nIT) ((BrC.Sp.AtD.AtL.ιx k n hn' X' F' φ' t p w θ nIc nIU nIT) a) ((BrC.Sp.AtD.AtL.ιx k n hn' X' F' φ' t p w θ nIc nIU nIT) b)} {f₃ : (BrC.Sp.AtD.AtL.HT' k n hn' X' F' φ' t p w θ nIc nIU nIT) ((BrC.Sp.AtD.AtL.ιU'T' k n hn' X' F' φ' t p w θ nIc nIU nIT) ((BrC.Sp.AtD.AtL.ιx k n hn' X' F' φ' t p w θ nIc nIU nIT) a)) ((BrC.Sp.AtD.AtL.ιU'T' k n hn' X' F' φ' t p w θ nIc nIU nIT) ((BrC.Sp.AtD.AtL.ιx k n hn' X' F' φ' t p w θ nIc nIU nIT) b))}
            {g₁₂ : (R2X.AtX.AtTop.Sx k X' F' φ' (λ _ → nIU) (fst (w θ))) b c g₁ g₂} {g₂₃ : (BrC.Sp.AtD.AtL.SXT k n hn' X' F' φ' t p w θ nIc nIU nIT) ((BrC.Sp.AtD.AtL.ιx k n hn' X' F' φ' t p w θ nIc nIU nIT) b) ((BrC.Sp.AtD.AtL.ιx k n hn' X' F' φ' t p w θ nIc nIU nIT) c) g₂ g₃} {g₁₃ : (BrC.Sp.AtD.AtL.SD k n hn' X' F' φ' t p w θ nIc nIU nIT) b c g₁ g₃}
            {f₁₂ : (R2X.AtX.AtTop.Sx k X' F' φ' (λ _ → nIU) (fst (w θ))) a b f₁ f₂} {f₂₃ : (BrC.Sp.AtD.AtL.SXT k n hn' X' F' φ' t p w θ nIc nIU nIT) ((BrC.Sp.AtD.AtL.ιx k n hn' X' F' φ' t p w θ nIc nIU nIT) a) ((BrC.Sp.AtD.AtL.ιx k n hn' X' F' φ' t p w θ nIc nIU nIT) b) f₂ f₃} {f₁₃ : (BrC.Sp.AtD.AtL.SD k n hn' X' F' φ' t p w θ nIc nIU nIT) a b f₁ f₃}
          → Tl b c g₁ g₂ g₃ g₁₂ g₂₃ g₁₃ → Tl a b f₁ f₂ f₃ f₁₂ f₂₃ f₁₃
          → Tl a c ((BrC.Sp.AtD.AtL.mU k n hn' X' F' φ' t p w θ nIc nIU nIT) a b c g₁ f₁) ((BrC.Sp.AtD.AtL.mU' k n hn' X' F' φ' t p w θ nIc nIU nIT) ((BrC.Sp.AtD.AtL.ιx k n hn' X' F' φ' t p w θ nIc nIU nIT) a) ((BrC.Sp.AtD.AtL.ιx k n hn' X' F' φ' t p w θ nIc nIU nIT) b) ((BrC.Sp.AtD.AtL.ιx k n hn' X' F' φ' t p w θ nIc nIU nIT) c) g₂ f₂)
                   ((BrC.Sp.AtD.AtL.mT' k n hn' X' F' φ' t p w θ nIc nIU nIT) ((BrC.Sp.AtD.AtL.ιU'T' k n hn' X' F' φ' t p w θ nIc nIU nIT) ((BrC.Sp.AtD.AtL.ιx k n hn' X' F' φ' t p w θ nIc nIU nIT) a)) ((BrC.Sp.AtD.AtL.ιU'T' k n hn' X' F' φ' t p w θ nIc nIU nIT) ((BrC.Sp.AtD.AtL.ιx k n hn' X' F' φ' t p w θ nIc nIU nIT) b)) ((BrC.Sp.AtD.AtL.ιU'T' k n hn' X' F' φ' t p w θ nIc nIU nIT) ((BrC.Sp.AtD.AtL.ιx k n hn' X' F' φ' t p w θ nIc nIU nIT) c)) g₃ f₃)
                   ((R2X.AtX.AtTop.Smx k X' F' φ' (λ _ → nIU) (fst (w θ))) a b c g₁₂ f₁₂) ((BrC.Sp.AtD.AtL.SmXT k n hn' X' F' φ' t p w θ nIc nIU nIT) ((BrC.Sp.AtD.AtL.ιx k n hn' X' F' φ' t p w θ nIc nIU nIT) a) ((BrC.Sp.AtD.AtL.ιx k n hn' X' F' φ' t p w θ nIc nIU nIT) b) ((BrC.Sp.AtD.AtL.ιx k n hn' X' F' φ' t p w θ nIc nIU nIT) c) g₂₃ f₂₃) ((BrC.Sp.AtD.AtL.SmD k n hn' X' F' φ' t p w θ nIc nIU nIT) a b c g₁₃ f₁₃)
      Tlm a b c {g₁₂ = refl} {g₂₃ = refl} {f₁₂ = refl} {f₂₃ = refl} refl refl = sym (∙-unitʳ _)

      TlC : (a b : (BrC.Sp.AtD.AtL.ObU k n hn' X' F' φ' t p w θ nIc nIU nIT)) (u₁ : (BrC.Sp.AtD.AtL.HU k n hn' X' F' φ' t p w θ nIc nIU nIT) a b) (u₂ : (BrC.Sp.AtD.AtL.HU' k n hn' X' F' φ' t p w θ nIc nIU nIT) ((BrC.Sp.AtD.AtL.ιx k n hn' X' F' φ' t p w θ nIc nIU nIT) a) ((BrC.Sp.AtD.AtL.ιx k n hn' X' F' φ' t p w θ nIc nIU nIT) b)) (u₃ : (BrC.Sp.AtD.AtL.HT' k n hn' X' F' φ' t p w θ nIc nIU nIT) ((BrC.Sp.AtD.AtL.ιU'T' k n hn' X' F' φ' t p w θ nIc nIU nIT) ((BrC.Sp.AtD.AtL.ιx k n hn' X' F' φ' t p w θ nIc nIU nIT) a)) ((BrC.Sp.AtD.AtL.ιU'T' k n hn' X' F' φ' t p w θ nIc nIU nIT) ((BrC.Sp.AtD.AtL.ιx k n hn' X' F' φ' t p w θ nIc nIU nIT) b)))
            (r₁₂ : (R2X.AtX.AtTop.Sx k X' F' φ' (λ _ → nIU) (fst (w θ))) a b u₁ u₂) (r₂₃ : (BrC.Sp.AtD.AtL.SXT k n hn' X' F' φ' t p w θ nIc nIU nIT) ((BrC.Sp.AtD.AtL.ιx k n hn' X' F' φ' t p w θ nIc nIU nIT) a) ((BrC.Sp.AtD.AtL.ιx k n hn' X' F' φ' t p w θ nIc nIU nIT) b) u₂ u₃)
          → isContr (Σ ((BrC.Sp.AtD.AtL.SD k n hn' X' F' φ' t p w θ nIc nIU nIT) a b u₁ u₃) (Tl a b u₁ u₂ u₃ r₁₂ r₂₃))
      TlC a b u₁ u₂ u₃ r₁₂ r₂₃ = R2T.compC k r₁₂ r₂₃

      TlD : (a b : (BrC.Sp.AtD.AtL.ObU k n hn' X' F' φ' t p w θ nIc nIU nIT)) (u₁ : (BrC.Sp.AtD.AtL.HU k n hn' X' F' φ' t p w θ nIc nIU nIT) a b) (u₂ : (BrC.Sp.AtD.AtL.HU' k n hn' X' F' φ' t p w θ nIc nIU nIT) ((BrC.Sp.AtD.AtL.ιx k n hn' X' F' φ' t p w θ nIc nIU nIT) a) ((BrC.Sp.AtD.AtL.ιx k n hn' X' F' φ' t p w θ nIc nIU nIT) b)) (u₃ : (BrC.Sp.AtD.AtL.HT' k n hn' X' F' φ' t p w θ nIc nIU nIT) ((BrC.Sp.AtD.AtL.ιU'T' k n hn' X' F' φ' t p w θ nIc nIU nIT) ((BrC.Sp.AtD.AtL.ιx k n hn' X' F' φ' t p w θ nIc nIU nIT) a)) ((BrC.Sp.AtD.AtL.ιU'T' k n hn' X' F' φ' t p w θ nIc nIU nIT) ((BrC.Sp.AtD.AtL.ιx k n hn' X' F' φ' t p w θ nIc nIU nIT) b)))
            (r₁₂ : (R2X.AtX.AtTop.Sx k X' F' φ' (λ _ → nIU) (fst (w θ))) a b u₁ u₂) (r₁₃ : (BrC.Sp.AtD.AtL.SD k n hn' X' F' φ' t p w θ nIc nIU nIT) a b u₁ u₃)
          → isContr (Σ ((BrC.Sp.AtD.AtL.SXT k n hn' X' F' φ' t p w θ nIc nIU nIT) ((BrC.Sp.AtD.AtL.ιx k n hn' X' F' φ' t p w θ nIc nIU nIT) a) ((BrC.Sp.AtD.AtL.ιx k n hn' X' F' φ' t p w θ nIc nIU nIT) b) u₂ u₃) (λ r₂₃ → Tl a b u₁ u₂ u₃ r₁₂ r₂₃ r₁₃))
      TlD a b u₁ u₂ u₃ r₁₂ r₁₃ = R2T.quotC k r₁₂ r₁₃

      F1S : (a b : (BrC.Sp.AtD.AtL.ObU k n hn' X' F' φ' t p w θ nIc nIU nIT)) (u₁ : (BrC.Sp.AtD.AtL.HU k n hn' X' F' φ' t p w θ nIc nIU nIT) a b) → isContr (Σ ((BrC.Sp.AtD.AtL.HU' k n hn' X' F' φ' t p w θ nIc nIU nIT) ((BrC.Sp.AtD.AtL.ιx k n hn' X' F' φ' t p w θ nIc nIU nIT) a) ((BrC.Sp.AtD.AtL.ιx k n hn' X' F' φ' t p w θ nIc nIU nIT) b)) ((R2X.AtX.AtTop.Sx k X' F' φ' (λ _ → nIU) (fst (w θ))) a b u₁))
      F1S a b u₁ = R2T.singlC k _

      ----------------------------------------------------------------
      -- The composite at every cell context.

      ctxD : (i : ℕᵉ) {γ₁ : Interp.⟦_⟧C (BrC.Sp.AtD.AtL.HU k n hn' X' F' φ' t p w θ nIc nIU nIT) (BrC.Sp.AtD.AtL.mU k n hn' X' F' φ' t p w θ nIc nIU nIT) (Γₖ i)} {γ₂ : Interp.⟦_⟧C (BrC.Sp.AtD.AtL.HU' k n hn' X' F' φ' t p w θ nIc nIU nIT) (BrC.Sp.AtD.AtL.mU' k n hn' X' F' φ' t p w θ nIc nIU nIT) (Γₖ i)} {γ₃ : Interp.⟦_⟧C (BrC.Sp.AtD.AtL.HT' k n hn' X' F' φ' t p w θ nIc nIU nIT) (BrC.Sp.AtD.AtL.mT' k n hn' X' F' φ' t p w θ nIc nIU nIT) (Γₖ i)}
             (γ₁₂ : NatI.⟦_⟧Cᴺ (BrC.Sp.AtD.AtL.ιx k n hn' X' F' φ' t p w θ nIc nIU nIT) (BrC.Sp.AtD.AtL.HU k n hn' X' F' φ' t p w θ nIc nIU nIT) (BrC.Sp.AtD.AtL.HU' k n hn' X' F' φ' t p w θ nIc nIU nIT) (BrC.Sp.AtD.AtL.mU k n hn' X' F' φ' t p w θ nIc nIU nIT) (BrC.Sp.AtD.AtL.mU' k n hn' X' F' φ' t p w θ nIc nIU nIT) (R2X.AtX.AtTop.Sx k X' F' φ' (λ _ → nIU) (fst (w θ))) (R2X.AtX.AtTop.Smx k X' F' φ' (λ _ → nIU) (fst (w θ))) (Γₖ i) γ₁ γ₂) (γ₂₃ : NatI.⟦_⟧Cᴺ (BrC.Sp.AtD.AtL.ιU'T' k n hn' X' F' φ' t p w θ nIc nIU nIT) (BrC.Sp.AtD.AtL.HU' k n hn' X' F' φ' t p w θ nIc nIU nIT) (BrC.Sp.AtD.AtL.HT' k n hn' X' F' φ' t p w θ nIc nIU nIT) (BrC.Sp.AtD.AtL.mU' k n hn' X' F' φ' t p w θ nIc nIU nIT) (BrC.Sp.AtD.AtL.mT' k n hn' X' F' φ' t p w θ nIc nIU nIT) (BrC.Sp.AtD.AtL.SXT k n hn' X' F' φ' t p w θ nIc nIU nIT) (BrC.Sp.AtD.AtL.SmXT k n hn' X' F' φ' t p w θ nIc nIU nIT) (Γₖ i) γ₂ γ₃)
           → isContr (Σ (NatI.⟦_⟧Cᴺ (λ o → (BrC.Sp.AtD.AtL.ιU'T' k n hn' X' F' φ' t p w θ nIc nIU nIT) ((BrC.Sp.AtD.AtL.ιx k n hn' X' F' φ' t p w θ nIc nIU nIT) o)) (BrC.Sp.AtD.AtL.HU k n hn' X' F' φ' t p w θ nIc nIU nIT) (BrC.Sp.AtD.AtL.HT' k n hn' X' F' φ' t p w θ nIc nIU nIT) (BrC.Sp.AtD.AtL.mU k n hn' X' F' φ' t p w θ nIc nIU nIT) (BrC.Sp.AtD.AtL.mT' k n hn' X' F' φ' t p w θ nIc nIU nIT) (BrC.Sp.AtD.AtL.SD k n hn' X' F' φ' t p w θ nIc nIU nIT) (BrC.Sp.AtD.AtL.SmD k n hn' X' F' φ' t p w θ nIc nIU nIT) (Γₖ i) γ₁ γ₃) (SqPi.⟦_⟧Cᵀ (BrC.Sp.AtD.AtL.ιx k n hn' X' F' φ' t p w θ nIc nIU nIT) (BrC.Sp.AtD.AtL.ιU'T' k n hn' X' F' φ' t p w θ nIc nIU nIT) (BrC.Sp.AtD.AtL.HU k n hn' X' F' φ' t p w θ nIc nIU nIT) (BrC.Sp.AtD.AtL.HU' k n hn' X' F' φ' t p w θ nIc nIU nIT) (BrC.Sp.AtD.AtL.HT' k n hn' X' F' φ' t p w θ nIc nIU nIT) (BrC.Sp.AtD.AtL.mU k n hn' X' F' φ' t p w θ nIc nIU nIT) (BrC.Sp.AtD.AtL.mU' k n hn' X' F' φ' t p w θ nIc nIU nIT) (BrC.Sp.AtD.AtL.mT' k n hn' X' F' φ' t p w θ nIc nIU nIT) (R2X.AtX.AtTop.Sx k X' F' φ' (λ _ → nIU) (fst (w θ))) (R2X.AtX.AtTop.Smx k X' F' φ' (λ _ → nIU) (fst (w θ))) (BrC.Sp.AtD.AtL.SXT k n hn' X' F' φ' t p w θ nIc nIU nIT) (BrC.Sp.AtD.AtL.SmXT k n hn' X' F' φ' t p w θ nIc nIU nIT) (BrC.Sp.AtD.AtL.SD k n hn' X' F' φ' t p w θ nIc nIU nIT) (BrC.Sp.AtD.AtL.SmD k n hn' X' F' φ' t p w θ nIc nIU nIT) Tl Tlm TlC TlD F1S (Γₖ i) γ₁ γ₂ γ₃ γ₁₂ γ₂₃))
      ctxD i γ₁₂ γ₂₃ = SqPi.ctxC (BrC.Sp.AtD.AtL.ιx k n hn' X' F' φ' t p w θ nIc nIU nIT) (BrC.Sp.AtD.AtL.ιU'T' k n hn' X' F' φ' t p w θ nIc nIU nIT) (BrC.Sp.AtD.AtL.HU k n hn' X' F' φ' t p w θ nIc nIU nIT) (BrC.Sp.AtD.AtL.HU' k n hn' X' F' φ' t p w θ nIc nIU nIT) (BrC.Sp.AtD.AtL.HT' k n hn' X' F' φ' t p w θ nIc nIU nIT) (BrC.Sp.AtD.AtL.mU k n hn' X' F' φ' t p w θ nIc nIU nIT) (BrC.Sp.AtD.AtL.mU' k n hn' X' F' φ' t p w θ nIc nIU nIT) (BrC.Sp.AtD.AtL.mT' k n hn' X' F' φ' t p w θ nIc nIU nIT) (R2X.AtX.AtTop.Sx k X' F' φ' (λ _ → nIU) (fst (w θ))) (R2X.AtX.AtTop.Smx k X' F' φ' (λ _ → nIU) (fst (w θ))) (BrC.Sp.AtD.AtL.SXT k n hn' X' F' φ' t p w θ nIc nIU nIT) (BrC.Sp.AtD.AtL.SmXT k n hn' X' F' φ' t p w θ nIc nIU nIT) (BrC.Sp.AtD.AtL.SD k n hn' X' F' φ' t p w θ nIc nIU nIT) (BrC.Sp.AtD.AtL.SmD k n hn' X' F' φ' t p w θ nIc nIU nIT) Tl Tlm TlC TlD F1S i γ₁₂ γ₂₃

      -- The edge U → T′ at the cube's package.
      eU3 : (i : ℕᵉ) {γ₁ : Interp.⟦_⟧C (BrC.Sp.AtD.AtL.HU k n hn' X' F' φ' t p w θ nIc nIU nIT) (BrC.Sp.AtD.AtL.mU k n hn' X' F' φ' t p w θ nIc nIU nIT) (Γₖ i)} {γ₂ : Interp.⟦_⟧C (BrC.Sp.AtD.AtL.HU' k n hn' X' F' φ' t p w θ nIc nIU nIT) (BrC.Sp.AtD.AtL.mU' k n hn' X' F' φ' t p w θ nIc nIU nIT) (Γₖ i)} {γ₃ : Interp.⟦_⟧C (BrC.Sp.AtD.AtL.HT' k n hn' X' F' φ' t p w θ nIc nIU nIT) (BrC.Sp.AtD.AtL.mT' k n hn' X' F' φ' t p w θ nIc nIU nIT) (Γₖ i)}
            (γ₁₂ : NatI.⟦_⟧Cᴺ (BrC.Sp.AtD.AtL.ιx k n hn' X' F' φ' t p w θ nIc nIU nIT) (BrC.Sp.AtD.AtL.HU k n hn' X' F' φ' t p w θ nIc nIU nIT) (BrC.Sp.AtD.AtL.HU' k n hn' X' F' φ' t p w θ nIc nIU nIT) (BrC.Sp.AtD.AtL.mU k n hn' X' F' φ' t p w θ nIc nIU nIT) (BrC.Sp.AtD.AtL.mU' k n hn' X' F' φ' t p w θ nIc nIU nIT) (R2X.AtX.AtTop.Sx k X' F' φ' (λ _ → nIU) (fst (w θ))) (R2X.AtX.AtTop.Smx k X' F' φ' (λ _ → nIU) (fst (w θ))) (Γₖ i) γ₁ γ₂) (γ₂₃ : NatI.⟦_⟧Cᴺ (BrC.Sp.AtD.AtL.ιU'T' k n hn' X' F' φ' t p w θ nIc nIU nIT) (BrC.Sp.AtD.AtL.HU' k n hn' X' F' φ' t p w θ nIc nIU nIT) (BrC.Sp.AtD.AtL.HT' k n hn' X' F' φ' t p w θ nIc nIU nIT) (BrC.Sp.AtD.AtL.mU' k n hn' X' F' φ' t p w θ nIc nIU nIT) (BrC.Sp.AtD.AtL.mT' k n hn' X' F' φ' t p w θ nIc nIU nIT) (BrC.Sp.AtD.AtL.SXT k n hn' X' F' φ' t p w θ nIc nIU nIT) (BrC.Sp.AtD.AtL.SmXT k n hn' X' F' φ' t p w θ nIc nIU nIT) (Γₖ i) γ₂ γ₃)
          → (S.Sp.AtD.AtL.EU3 k n hn' X' F' φ' t p w θ nIc nIU nIT) (Γₖ i) γ₁ γ₃
      eU3 i γ₁₂ γ₂₃ = (BrC.Sp.AtD.AtL.cellsU k n hn' X' F' φ' t p w θ nIc nIU nIT) (Γₖ i) (fst (fst (ctxD i γ₁₂ γ₂₃)))

      eU3-step : (i : ℕᵉ) {γ₁ : Interp.⟦_⟧C (BrC.Sp.AtD.AtL.HU k n hn' X' F' φ' t p w θ nIc nIU nIT) (BrC.Sp.AtD.AtL.mU k n hn' X' F' φ' t p w θ nIc nIU nIT) (Γₖ (suc i))} {γ₂ : Interp.⟦_⟧C (BrC.Sp.AtD.AtL.HU' k n hn' X' F' φ' t p w θ nIc nIU nIT) (BrC.Sp.AtD.AtL.mU' k n hn' X' F' φ' t p w θ nIc nIU nIT) (Γₖ (suc i))} {γ₃ : Interp.⟦_⟧C (BrC.Sp.AtD.AtL.HT' k n hn' X' F' φ' t p w θ nIc nIU nIT) (BrC.Sp.AtD.AtL.mT' k n hn' X' F' φ' t p w θ nIc nIU nIT) (Γₖ (suc i))}
                 (δ₁₂ : NatI.⟦_⟧Cᴺ (BrC.Sp.AtD.AtL.ιx k n hn' X' F' φ' t p w θ nIc nIU nIT) (BrC.Sp.AtD.AtL.HU k n hn' X' F' φ' t p w θ nIc nIU nIT) (BrC.Sp.AtD.AtL.HU' k n hn' X' F' φ' t p w θ nIc nIU nIT) (BrC.Sp.AtD.AtL.mU k n hn' X' F' φ' t p w θ nIc nIU nIT) (BrC.Sp.AtD.AtL.mU' k n hn' X' F' φ' t p w θ nIc nIU nIT) (R2X.AtX.AtTop.Sx k X' F' φ' (λ _ → nIU) (fst (w θ))) (R2X.AtX.AtTop.Smx k X' F' φ' (λ _ → nIU) (fst (w θ))) (Γₖ (suc i)) γ₁ γ₂) (δ₂₃ : NatI.⟦_⟧Cᴺ (BrC.Sp.AtD.AtL.ιU'T' k n hn' X' F' φ' t p w θ nIc nIU nIT) (BrC.Sp.AtD.AtL.HU' k n hn' X' F' φ' t p w θ nIc nIU nIT) (BrC.Sp.AtD.AtL.HT' k n hn' X' F' φ' t p w θ nIc nIU nIT) (BrC.Sp.AtD.AtL.mU' k n hn' X' F' φ' t p w θ nIc nIU nIT) (BrC.Sp.AtD.AtL.mT' k n hn' X' F' φ' t p w θ nIc nIU nIT) (BrC.Sp.AtD.AtL.SXT k n hn' X' F' φ' t p w θ nIc nIU nIT) (BrC.Sp.AtD.AtL.SmXT k n hn' X' F' φ' t p w θ nIc nIU nIT) (Γₖ (suc i)) γ₂ γ₃)
               → fst (eU3 (suc i) δ₁₂ δ₂₃) ≡ eU3 i (fst δ₁₂) (fst δ₂₃)
      eU3-step i δ₁₂ δ₂₃ =
        bridgeC-fst (BrC.Sp.AtD.AtL.HU k n hn' X' F' φ' t p w θ nIc nIU nIT) (BrC.Sp.AtD.AtL.HT' k n hn' X' F' φ' t p w θ nIc nIU nIT) (BrC.Sp.AtD.AtL.mU k n hn' X' F' φ' t p w θ nIc nIU nIT) (BrC.Sp.AtD.AtL.mT' k n hn' X' F' φ' t p w θ nIc nIU nIT) (BrC.Sp.AtD.AtL.SD k n hn' X' F' φ' t p w θ nIc nIU nIT) (BrC.Sp.AtD.AtL.SmD k n hn' X' F' φ' t p w θ nIc nIU nIT) (BrC.Sp.AtD.AtL.ιUT' k n hn' X' F' φ' t p w θ nIc nIU nIT) (BrC.Sp.AtD.AtL.hU k n hn' X' F' φ' t p w θ nIc nIU nIT) (Γₖ i) (Aₖ i) (fst (fst (ctxD (suc i) δ₁₂ δ₂₃)))

      eU3-stepP : (i : ℕᵉ) {γ₁ : Interp.⟦_⟧C (BrC.Sp.AtD.AtL.HU k n hn' X' F' φ' t p w θ nIc nIU nIT) (BrC.Sp.AtD.AtL.mU k n hn' X' F' φ' t p w θ nIc nIU nIT) (Γₖ (suc i))} {γ₂ : Interp.⟦_⟧C (BrC.Sp.AtD.AtL.HU' k n hn' X' F' φ' t p w θ nIc nIU nIT) (BrC.Sp.AtD.AtL.mU' k n hn' X' F' φ' t p w θ nIc nIU nIT) (Γₖ (suc i))} {γ₃ : Interp.⟦_⟧C (BrC.Sp.AtD.AtL.HT' k n hn' X' F' φ' t p w θ nIc nIU nIT) (BrC.Sp.AtD.AtL.mT' k n hn' X' F' φ' t p w θ nIc nIU nIT) (Γₖ (suc i))}
                  (δ₁₂ : NatI.⟦_⟧Cᴺ (BrC.Sp.AtD.AtL.ιx k n hn' X' F' φ' t p w θ nIc nIU nIT) (BrC.Sp.AtD.AtL.HU k n hn' X' F' φ' t p w θ nIc nIU nIT) (BrC.Sp.AtD.AtL.HU' k n hn' X' F' φ' t p w θ nIc nIU nIT) (BrC.Sp.AtD.AtL.mU k n hn' X' F' φ' t p w θ nIc nIU nIT) (BrC.Sp.AtD.AtL.mU' k n hn' X' F' φ' t p w θ nIc nIU nIT) (R2X.AtX.AtTop.Sx k X' F' φ' (λ _ → nIU) (fst (w θ))) (R2X.AtX.AtTop.Smx k X' F' φ' (λ _ → nIU) (fst (w θ))) (Γₖ (suc i)) γ₁ γ₂) (δ₂₃ : NatI.⟦_⟧Cᴺ (BrC.Sp.AtD.AtL.ιU'T' k n hn' X' F' φ' t p w θ nIc nIU nIT) (BrC.Sp.AtD.AtL.HU' k n hn' X' F' φ' t p w θ nIc nIU nIT) (BrC.Sp.AtD.AtL.HT' k n hn' X' F' φ' t p w θ nIc nIU nIT) (BrC.Sp.AtD.AtL.mU' k n hn' X' F' φ' t p w θ nIc nIU nIT) (BrC.Sp.AtD.AtL.mT' k n hn' X' F' φ' t p w θ nIc nIU nIT) (BrC.Sp.AtD.AtL.SXT k n hn' X' F' φ' t p w θ nIc nIU nIT) (BrC.Sp.AtD.AtL.SmXT k n hn' X' F' φ' t p w θ nIc nIU nIT) (Γₖ (suc i)) γ₂ γ₃)
                  (γ₁₂ : NatI.⟦_⟧Cᴺ (BrC.Sp.AtD.AtL.ιx k n hn' X' F' φ' t p w θ nIc nIU nIT) (BrC.Sp.AtD.AtL.HU k n hn' X' F' φ' t p w θ nIc nIU nIT) (BrC.Sp.AtD.AtL.HU' k n hn' X' F' φ' t p w θ nIc nIU nIT) (BrC.Sp.AtD.AtL.mU k n hn' X' F' φ' t p w θ nIc nIU nIT) (BrC.Sp.AtD.AtL.mU' k n hn' X' F' φ' t p w θ nIc nIU nIT) (R2X.AtX.AtTop.Sx k X' F' φ' (λ _ → nIU) (fst (w θ))) (R2X.AtX.AtTop.Smx k X' F' φ' (λ _ → nIU) (fst (w θ))) (Γₖ i) (fst γ₁) (fst γ₂)) (γ₂₃ : NatI.⟦_⟧Cᴺ (BrC.Sp.AtD.AtL.ιU'T' k n hn' X' F' φ' t p w θ nIc nIU nIT) (BrC.Sp.AtD.AtL.HU' k n hn' X' F' φ' t p w θ nIc nIU nIT) (BrC.Sp.AtD.AtL.HT' k n hn' X' F' φ' t p w θ nIc nIU nIT) (BrC.Sp.AtD.AtL.mU' k n hn' X' F' φ' t p w θ nIc nIU nIT) (BrC.Sp.AtD.AtL.mT' k n hn' X' F' φ' t p w θ nIc nIU nIT) (BrC.Sp.AtD.AtL.SXT k n hn' X' F' φ' t p w θ nIc nIU nIT) (BrC.Sp.AtD.AtL.SmXT k n hn' X' F' φ' t p w θ nIc nIU nIT) (Γₖ i) (fst γ₂) (fst γ₃))
                → γ₁₂ ≡ fst δ₁₂ → γ₂₃ ≡ fst δ₂₃
                → eU3 i γ₁₂ γ₂₃ ≡ fst (eU3 (suc i) δ₁₂ δ₂₃)
      eU3-stepP i δ₁₂ δ₂₃ γ₁₂ γ₂₃ p₁₂ p₂₃ = ap₂ (eU3 i) p₁₂ p₂₃ ∙ sym (eU3-step i δ₁₂ δ₂₃)
