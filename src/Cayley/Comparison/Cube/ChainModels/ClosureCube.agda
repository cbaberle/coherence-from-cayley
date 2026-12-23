{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- Over each of the cube's three chains, the boundary of a composite of two
-- arrows over the tetrahedron is the composite of their boundaries.
--
-- The composition of arrows in the model over a chain of three maps needs
-- this condition (Letters.Transfer.Step06.W4, whose input cl it is).  At the
-- cube's chains the vertices and the six edges agree on the nose, and only
-- the four triangles remain; these hold by computation.
--
-- Over the chain data of Letters.Transfer.Step06.W4 (X, c, Hv, mv, lc, lm):
--
--   ClGoal    the condition: Letters.Transfer.Step01.Cl3AtTy at the identity
--             face, against bGCR;
--   Lψ, RB    its two sides: the boundary of the composite, and the
--             composite of the two boundaries;
--
-- and at each chain k = 1, 2, 3 (L, c, T, T′), (L, U, T, T′), (L, U, U′,
-- T′), at Setup.Chains's object and letter equations cmpₖ, lcmpₖ (reflᶠ by
-- cases on the triangles):
--
--   TriCond1, TriCond2, TriCond3
--             the triangle part of the condition (Letters.Transfer.Step07's
--             Tri3v), over the vertex and edge paths reflᶠ: at each of the
--             four triangles, the label of the composite's boundary (the
--             canonical triangle label moved along TP2) against lcomp2
--             coerced along DB₂;
--   tri1-012, …, tri1, and the same for chains 2 and 3
--             the four triangles, each by reflᶠ (Tri3At: Tri3v at one
--             triangle), and the whole triangle part by cases;
--   cl1, cl2, cl3
--             the condition at each chain, with no hypotheses.
--
-- With other proofs of the object equations the triangles would be stuck on
-- function extensionality; at the equations by cases every label type and
-- both labels reduce.
--
-- The condition is checked face by face, through Letters.Transfer.Step07's
-- Σ3v; as one reflᶠ for the whole of it, the check would be very slow.
------------------------------------------------------------------------

module Cayley.Comparison.Cube.ChainModels.ClosureCube where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.Model.Letters.Graphs.Step03 using (module GCY0)
import Cayley.Comparison.Model.Nerve.Chains as Ch
open import Cayley.Comparison.Model.Nerve.Base using (module Mv)
open import Cayley.Instances.SemiSimplicialTypes using (_<_ ; fzero ; Δ₊)
open import Cayley.Comparison.CayleySide.TruncatedData using (Ob)
open import Cayley.Correctness.Translation.Words using () renaming (ℕᵉ to ℕʷ)
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; Thᵉ ; done ; keep ; skip ; _⊙ᵉ_ ; _≡ᶠ_ ; reflᶠ ; apᶠ ; coeᶠ ; ΠTh ; ix)
import Cayley.Comparison.CayleySide.TruncatedTypes as SL
import Cayley.Recursion.Step as RCo
import Cayley.Comparison.Assembly.ConePeeling as ConePeeling
import Cayley.Comparison.Assembly.ConeGraphs as ConeGraphs
open import Cayley.Comparison.Assembly.PeelingInstance using (module Models)
open import Cayley.Comparison.Model.Uniqueness.Statement using (ν₀)
open import Cayley.Comparison.Model.Nerve.Base using (module Nerve)
open import Cayley.Comparison.Model.Letters.Base using (ₑ1 ; ₑ3)
open import Cayley.Comparison.Model.Nerve.Chains using (Chain)
open import Cayley.Comparison.Model.Letters.Strict.Main using (LChain ; module LCh)
open import Cayley.Comparison.Model.Letters.Graphs.Chains using (LMu)
open import Cayley.Comparison.Model.Letters.Graphs.Main using (module GCR)
open import Cayley.Comparison.Model.Letters.Transfer.Step01 using (module Hi3)
open import Cayley.Comparison.Model.Letters.Transfer.Step02 using (idF)
open import Cayley.Comparison.Model.Letters.Transfer.Step06 using (bGCR)
open import Cayley.Comparison.Model.Letters.Transfer.Step07
import Cayley.Comparison.Cube.Setup.Chains as CH

------------------------------------------------------------------------
-- Letters.Transfer.Step07.Tri3v at one triangle τ (Tri3v x y hv he is
-- (τ : _) → Tri3At x y hv he τ on the nose;).

Fc3 : SSet
Fc3 = Thᵉ ₑ3 (suc ₑ3)

module _ {V : Thᵉ (suc zero) (suc (suc (suc (suc zero)))) → Set}
         {E : Σ ⊤ (λ _ → ΠTh (suc zero) (suc (suc (suc (suc zero)))) V) → Thᵉ (suc (suc zero)) (suc (suc (suc (suc zero)))) → Set}
         {T : Σ (Σ ⊤ (λ _ → ΠTh (suc zero) (suc (suc (suc (suc zero)))) V)) (λ z → ΠTh (suc (suc zero)) (suc (suc (suc (suc zero)))) (E z))
            → Thᵉ (suc (suc (suc zero))) (suc (suc (suc (suc zero)))) → Set} where

  Tri3At : (x y : Tot3 {V} {E} {T})
           (hv : (τ : Thᵉ (suc zero) (suc (suc (suc (suc zero))))) → ix {P = V} (snd (fst (fst x))) τ ≡ᶠ ix {P = V} (snd (fst (fst y))) τ)
           (he : (τ : Thᵉ (suc (suc zero)) (suc (suc (suc (suc zero)))))
               → coeᶠ (apᶠ (λ z → E z τ) (ΣTabG {B = ⊤} reflᶠ hv)) (ix {P = E (fst (fst x))} (snd (fst x)) τ) ≡ᶠ ix {P = E (fst (fst y))} (snd (fst y)) τ)
           (τ : Fc3)
         → SSet
  Tri3At x y hv he τ = coeᶠ (apᶠ (λ z → T z τ) (ΣTabG (ΣTabG {B = ⊤} reflᶠ hv) he)) (ix {P = T (fst x)} (snd x) τ) ≡ᶠ ix {P = T (fst y)} (snd y) τ

------------------------------------------------------------------------
-- The closure goal, over GCR's chain data at d = 3 (with its object and
-- letter equations cmp, lcmp).

module G5 (X : Thᵉ ₑ1 (suc ₑ3) → Set) (c : Chain ₑ3 X)
          (Hv : (v : Thᵉ ₑ1 (suc ₑ3)) → X v → X v → Set)
          (mv : (v : Thᵉ ₑ1 (suc ₑ3)) (a b c : X v) → Hv v b c → Hv v a b → Hv v a c)
          (lc : LChain ₑ3 X Hv c) (lm : LMu ₑ3 X Hv mv c lc)
          (cmp : Mv.CmpTy X (Ch.g ₑ3 X c)) (lcmp : GCY0.LcTy ₑ3 X c Hv mv lc lm cmp) where

  ClGoal : SSet
  ClGoal = Hi3.Cl3AtTy X (GCR.C.g ₑ3 X c Hv mv lc lm cmp lcmp) (GCR.C.gc ₑ3 X c Hv mv lc lm cmp lcmp) Hv mv (GCR.C.S ₑ3 X c Hv mv lc lm cmp lcmp) (GCR.C.Sm ₑ3 X c Hv mv lc lm cmp lcmp) (GCR.C.cmp ₑ3 X c Hv mv lc lm cmp lcmp) (GCR.C.Tl ₑ3 X c Hv mv lc lm cmp lcmp) (GCR.R.Tlm ₑ3 X c Hv mv lc lm cmp lcmp) (LCh.G ₑ3 X Hv c lc) (LCh.gc'Ch ₑ3 X Hv c lc) (GCR.R.T.ψ₃ ₑ3 X c Hv mv lc lm cmp lcmp) (GCR.R.T.nat₃ ₑ3 X c Hv mv lc lm cmp lcmp) idF (bGCR X c Hv mv lc lm cmp lcmp)

  open Nerve X (GCR.C.g ₑ3 X c Hv mv lc lm cmp lcmp) (GCR.C.gc ₑ3 X c Hv mv lc lm cmp lcmp) (GCR.C.cmp ₑ3 X c Hv mv lc lm cmp lcmp) using (φ)

  Lψ : (x y z : X (idF ⊙ᵉ ν₀ ₑ3)) (u₂ : Hv (idF ⊙ᵉ ν₀ ₑ3) y z) (u₁ : Hv (idF ⊙ᵉ ν₀ ₑ3) x y) → _
  Lψ x y z u₂ u₁ = GCR.R.T.ψ₃ ₑ3 X c Hv mv lc lm cmp lcmp idF (x , (z , mv (idF ⊙ᵉ ν₀ ₑ3) x y z u₂ u₁))

  RB : (x y z : X (idF ⊙ᵉ ν₀ ₑ3)) (u₂ : Hv (idF ⊙ᵉ ν₀ ₑ3) y z) (u₁ : Hv (idF ⊙ᵉ ν₀ ₑ3) x y) → _
  RB x y z u₂ u₁ = bGCR X c Hv mv lc lm cmp lcmp (φ ₑ3 idF tt x) (φ ₑ3 idF tt y) (φ ₑ3 idF tt z)
                        (GCR.R.T.ψ₃ ₑ3 X c Hv mv lc lm cmp lcmp idF (y , (z , u₂))) (GCR.R.T.ψ₃ ₑ3 X c Hv mv lc lm cmp lcmp idF (x , (y , u₁)))

module Sp (k : ℕʷ) where
  open ConePeeling k using (M)
  module AtD (n : ℕ) (hn' : suc M < n) (X' : Ob (suc M) → Set)
    (F' : (a b : Ob (suc M)) → SL.Δ≤ (suc M) a b → RCo.Fam (Ob (suc M)) (λ a _ → X' a) a b)
    (φ' : (a b c : Ob (suc M)) (g : SL.Δ≤ (suc M) b c) (f : SL.Δ≤ (suc M) a b)
        → F' a c (SL.Δ≤-comp (suc M) a b c g f)
        ≡ RCo.famcomp (Ob (suc M)) (λ a _ → X' a) a b c (F' b c g) (F' a b f)) where
    hM : M < suc M
    hM = Models.<-suc M M
    module AtL (t : ConePeeling.AtData.Sm.Ftop k n hn' X' F' φ' hM)
               (p : ConePeeling.AtData.Sm.φtop k n hn' X' F' φ' hM t)
               (w : (θ : Δ₊ (suc M) n) → Σ (X' fzero) (ConePeeling.AtData.Qθ k n hn' X' F' φ' hM θ t))
               (θ : Δ₊ (suc M) n)
               (nIc : (a : Ob (suc M)) → ConeGraphs.Gr M n a fzero → ⊥)
               (nIU : (a : Ob (suc M)) → ConeGraphs.Gr M (suc M) a fzero → ⊥)
               (nIT : (a : Ob (suc (suc M))) → ConeGraphs.Gr (suc M) n a fzero → ⊥) where

      ------------------------------------------------------------------
      -- Chain 1.

      X1  = CH.Sp.AtD.AtL.X₁ k n hn' X' F' φ' t p w θ nIc nIU nIT
      c1  = CH.Sp.AtD.AtL.c₁ k n hn' X' F' φ' t p w θ nIc nIU nIT
      Hv1 = CH.Sp.AtD.AtL.Hv₁ k n hn' X' F' φ' t p w θ nIc nIU nIT
      mv1 = CH.Sp.AtD.AtL.mv₁ k n hn' X' F' φ' t p w θ nIc nIU nIT
      lc1 = CH.Sp.AtD.AtL.lc₁ k n hn' X' F' φ' t p w θ nIc nIU nIT
      lm1 = CH.Sp.AtD.AtL.lm₁ k n hn' X' F' φ' t p w θ nIc nIU nIT
      cmp1 = CH.Sp.AtD.AtL.cmp₁ k n hn' X' F' φ' t p w θ nIc nIU nIT
      lcmp1 = CH.Sp.AtD.AtL.lcmp₁ k n hn' X' F' φ' t p w θ nIc nIU nIT

      TriCond1 : (x y z : X1 (idF ⊙ᵉ ν₀ ₑ3)) (u₂ : Hv1 (idF ⊙ᵉ ν₀ ₑ3) y z) (u₁ : Hv1 (idF ⊙ᵉ ν₀ ₑ3) x y) → SSet
      TriCond1 x y z u₂ u₁ =
        Tri3v (G5.Lψ X1 c1 Hv1 mv1 lc1 lm1 cmp1 lcmp1 x y z u₂ u₁) (G5.RB X1 c1 Hv1 mv1 lc1 lm1 cmp1 lcmp1 x y z u₂ u₁)
              (cases14 reflᶠ reflᶠ reflᶠ reflᶠ) (cases24 reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ)

      TriAt1 : (x y z : X1 (idF ⊙ᵉ ν₀ ₑ3)) (u₂ : Hv1 (idF ⊙ᵉ ν₀ ₑ3) y z) (u₁ : Hv1 (idF ⊙ᵉ ν₀ ₑ3) x y) (τ : Fc3) → SSet
      TriAt1 x y z u₂ u₁ =
        Tri3At (G5.Lψ X1 c1 Hv1 mv1 lc1 lm1 cmp1 lcmp1 x y z u₂ u₁) (G5.RB X1 c1 Hv1 mv1 lc1 lm1 cmp1 lcmp1 x y z u₂ u₁)
               (cases14 reflᶠ reflᶠ reflᶠ reflᶠ) (cases24 reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ)

      -- The four triangles, by reflᶠ, one at a time.
      tri1-012 : (x y z : X1 (idF ⊙ᵉ ν₀ ₑ3)) (u₂ : Hv1 (idF ⊙ᵉ ν₀ ₑ3) y z) (u₁ : Hv1 (idF ⊙ᵉ ν₀ ₑ3) x y) → TriAt1 x y z u₂ u₁ (keep (keep (keep (skip done))))
      tri1-012 x y z u₂ u₁ = reflᶠ

      tri1-013 : (x y z : X1 (idF ⊙ᵉ ν₀ ₑ3)) (u₂ : Hv1 (idF ⊙ᵉ ν₀ ₑ3) y z) (u₁ : Hv1 (idF ⊙ᵉ ν₀ ₑ3) x y) → TriAt1 x y z u₂ u₁ (keep (keep (skip (keep done))))
      tri1-013 x y z u₂ u₁ = reflᶠ

      tri1-023 : (x y z : X1 (idF ⊙ᵉ ν₀ ₑ3)) (u₂ : Hv1 (idF ⊙ᵉ ν₀ ₑ3) y z) (u₁ : Hv1 (idF ⊙ᵉ ν₀ ₑ3) x y) → TriAt1 x y z u₂ u₁ (keep (skip (keep (keep done))))
      tri1-023 x y z u₂ u₁ = reflᶠ

      tri1-123 : (x y z : X1 (idF ⊙ᵉ ν₀ ₑ3)) (u₂ : Hv1 (idF ⊙ᵉ ν₀ ₑ3) y z) (u₁ : Hv1 (idF ⊙ᵉ ν₀ ₑ3) x y) → TriAt1 x y z u₂ u₁ (skip (keep (keep (keep done))))
      tri1-123 x y z u₂ u₁ = reflᶠ

      tri1 : (x y z : X1 (idF ⊙ᵉ ν₀ ₑ3)) (u₂ : Hv1 (idF ⊙ᵉ ν₀ ₑ3) y z) (u₁ : Hv1 (idF ⊙ᵉ ν₀ ₑ3) x y) → TriCond1 x y z u₂ u₁
      tri1 x y z u₂ u₁ (keep (keep (keep (skip done)))) = tri1-012 x y z u₂ u₁
      tri1 x y z u₂ u₁ (keep (keep (skip (keep done)))) = tri1-013 x y z u₂ u₁
      tri1 x y z u₂ u₁ (keep (skip (keep (keep done)))) = tri1-023 x y z u₂ u₁
      tri1 x y z u₂ u₁ (skip (keep (keep (keep done)))) = tri1-123 x y z u₂ u₁
      tri1 x y z u₂ u₁ (keep (keep (skip (skip ()))))
      tri1 x y z u₂ u₁ (keep (skip (keep (skip ()))))
      tri1 x y z u₂ u₁ (keep (skip (skip (keep ()))))
      tri1 x y z u₂ u₁ (keep (skip (skip (skip ()))))
      tri1 x y z u₂ u₁ (skip (keep (keep (skip ()))))
      tri1 x y z u₂ u₁ (skip (keep (skip (keep ()))))
      tri1 x y z u₂ u₁ (skip (keep (skip (skip ()))))
      tri1 x y z u₂ u₁ (skip (skip (keep (keep ()))))
      tri1 x y z u₂ u₁ (skip (skip (keep (skip ()))))
      tri1 x y z u₂ u₁ (skip (skip (skip (keep ()))))
      tri1 x y z u₂ u₁ (skip (skip (skip (skip ()))))

      -- W4's input cl at the chain.
      cl1 : G5.ClGoal X1 c1 Hv1 mv1 lc1 lm1 cmp1 lcmp1
      cl1 x y z u₂ u₁ =
        Σ3v (G5.Lψ X1 c1 Hv1 mv1 lc1 lm1 cmp1 lcmp1 x y z u₂ u₁) (G5.RB X1 c1 Hv1 mv1 lc1 lm1 cmp1 lcmp1 x y z u₂ u₁)
            (cases14 reflᶠ reflᶠ reflᶠ reflᶠ) (cases24 reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ) (tri1 x y z u₂ u₁)

      ------------------------------------------------------------------
      -- Chain 2.

      X2  = CH.Sp.AtD.AtL.X₂ k n hn' X' F' φ' t p w θ nIc nIU nIT
      c2  = CH.Sp.AtD.AtL.c₂ k n hn' X' F' φ' t p w θ nIc nIU nIT
      Hv2 = CH.Sp.AtD.AtL.Hv₂ k n hn' X' F' φ' t p w θ nIc nIU nIT
      mv2 = CH.Sp.AtD.AtL.mv₂ k n hn' X' F' φ' t p w θ nIc nIU nIT
      lc2 = CH.Sp.AtD.AtL.lc₂ k n hn' X' F' φ' t p w θ nIc nIU nIT
      lm2 = CH.Sp.AtD.AtL.lm₂ k n hn' X' F' φ' t p w θ nIc nIU nIT
      cmp2 = CH.Sp.AtD.AtL.cmp₂ k n hn' X' F' φ' t p w θ nIc nIU nIT
      lcmp2 = CH.Sp.AtD.AtL.lcmp₂ k n hn' X' F' φ' t p w θ nIc nIU nIT

      TriCond2 : (x y z : X2 (idF ⊙ᵉ ν₀ ₑ3)) (u₂ : Hv2 (idF ⊙ᵉ ν₀ ₑ3) y z) (u₁ : Hv2 (idF ⊙ᵉ ν₀ ₑ3) x y) → SSet
      TriCond2 x y z u₂ u₁ =
        Tri3v (G5.Lψ X2 c2 Hv2 mv2 lc2 lm2 cmp2 lcmp2 x y z u₂ u₁) (G5.RB X2 c2 Hv2 mv2 lc2 lm2 cmp2 lcmp2 x y z u₂ u₁)
              (cases14 reflᶠ reflᶠ reflᶠ reflᶠ) (cases24 reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ)

      TriAt2 : (x y z : X2 (idF ⊙ᵉ ν₀ ₑ3)) (u₂ : Hv2 (idF ⊙ᵉ ν₀ ₑ3) y z) (u₁ : Hv2 (idF ⊙ᵉ ν₀ ₑ3) x y) (τ : Fc3) → SSet
      TriAt2 x y z u₂ u₁ =
        Tri3At (G5.Lψ X2 c2 Hv2 mv2 lc2 lm2 cmp2 lcmp2 x y z u₂ u₁) (G5.RB X2 c2 Hv2 mv2 lc2 lm2 cmp2 lcmp2 x y z u₂ u₁)
               (cases14 reflᶠ reflᶠ reflᶠ reflᶠ) (cases24 reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ)

      -- The four triangles, by reflᶠ, one at a time.
      tri2-012 : (x y z : X2 (idF ⊙ᵉ ν₀ ₑ3)) (u₂ : Hv2 (idF ⊙ᵉ ν₀ ₑ3) y z) (u₁ : Hv2 (idF ⊙ᵉ ν₀ ₑ3) x y) → TriAt2 x y z u₂ u₁ (keep (keep (keep (skip done))))
      tri2-012 x y z u₂ u₁ = reflᶠ

      tri2-013 : (x y z : X2 (idF ⊙ᵉ ν₀ ₑ3)) (u₂ : Hv2 (idF ⊙ᵉ ν₀ ₑ3) y z) (u₁ : Hv2 (idF ⊙ᵉ ν₀ ₑ3) x y) → TriAt2 x y z u₂ u₁ (keep (keep (skip (keep done))))
      tri2-013 x y z u₂ u₁ = reflᶠ

      tri2-023 : (x y z : X2 (idF ⊙ᵉ ν₀ ₑ3)) (u₂ : Hv2 (idF ⊙ᵉ ν₀ ₑ3) y z) (u₁ : Hv2 (idF ⊙ᵉ ν₀ ₑ3) x y) → TriAt2 x y z u₂ u₁ (keep (skip (keep (keep done))))
      tri2-023 x y z u₂ u₁ = reflᶠ

      tri2-123 : (x y z : X2 (idF ⊙ᵉ ν₀ ₑ3)) (u₂ : Hv2 (idF ⊙ᵉ ν₀ ₑ3) y z) (u₁ : Hv2 (idF ⊙ᵉ ν₀ ₑ3) x y) → TriAt2 x y z u₂ u₁ (skip (keep (keep (keep done))))
      tri2-123 x y z u₂ u₁ = reflᶠ

      tri2 : (x y z : X2 (idF ⊙ᵉ ν₀ ₑ3)) (u₂ : Hv2 (idF ⊙ᵉ ν₀ ₑ3) y z) (u₁ : Hv2 (idF ⊙ᵉ ν₀ ₑ3) x y) → TriCond2 x y z u₂ u₁
      tri2 x y z u₂ u₁ (keep (keep (keep (skip done)))) = tri2-012 x y z u₂ u₁
      tri2 x y z u₂ u₁ (keep (keep (skip (keep done)))) = tri2-013 x y z u₂ u₁
      tri2 x y z u₂ u₁ (keep (skip (keep (keep done)))) = tri2-023 x y z u₂ u₁
      tri2 x y z u₂ u₁ (skip (keep (keep (keep done)))) = tri2-123 x y z u₂ u₁
      tri2 x y z u₂ u₁ (keep (keep (skip (skip ()))))
      tri2 x y z u₂ u₁ (keep (skip (keep (skip ()))))
      tri2 x y z u₂ u₁ (keep (skip (skip (keep ()))))
      tri2 x y z u₂ u₁ (keep (skip (skip (skip ()))))
      tri2 x y z u₂ u₁ (skip (keep (keep (skip ()))))
      tri2 x y z u₂ u₁ (skip (keep (skip (keep ()))))
      tri2 x y z u₂ u₁ (skip (keep (skip (skip ()))))
      tri2 x y z u₂ u₁ (skip (skip (keep (keep ()))))
      tri2 x y z u₂ u₁ (skip (skip (keep (skip ()))))
      tri2 x y z u₂ u₁ (skip (skip (skip (keep ()))))
      tri2 x y z u₂ u₁ (skip (skip (skip (skip ()))))

      -- W4's input cl at the chain.
      cl2 : G5.ClGoal X2 c2 Hv2 mv2 lc2 lm2 cmp2 lcmp2
      cl2 x y z u₂ u₁ =
        Σ3v (G5.Lψ X2 c2 Hv2 mv2 lc2 lm2 cmp2 lcmp2 x y z u₂ u₁) (G5.RB X2 c2 Hv2 mv2 lc2 lm2 cmp2 lcmp2 x y z u₂ u₁)
            (cases14 reflᶠ reflᶠ reflᶠ reflᶠ) (cases24 reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ) (tri2 x y z u₂ u₁)

      ------------------------------------------------------------------
      -- Chain 3.

      X3  = CH.Sp.AtD.AtL.X₃ k n hn' X' F' φ' t p w θ nIc nIU nIT
      c3  = CH.Sp.AtD.AtL.c₃ k n hn' X' F' φ' t p w θ nIc nIU nIT
      Hv3 = CH.Sp.AtD.AtL.Hv₃ k n hn' X' F' φ' t p w θ nIc nIU nIT
      mv3 = CH.Sp.AtD.AtL.mv₃ k n hn' X' F' φ' t p w θ nIc nIU nIT
      lc3 = CH.Sp.AtD.AtL.lc₃ k n hn' X' F' φ' t p w θ nIc nIU nIT
      lm3 = CH.Sp.AtD.AtL.lm₃ k n hn' X' F' φ' t p w θ nIc nIU nIT
      cmp3 = CH.Sp.AtD.AtL.cmp₃ k n hn' X' F' φ' t p w θ nIc nIU nIT
      lcmp3 = CH.Sp.AtD.AtL.lcmp₃ k n hn' X' F' φ' t p w θ nIc nIU nIT

      TriCond3 : (x y z : X3 (idF ⊙ᵉ ν₀ ₑ3)) (u₂ : Hv3 (idF ⊙ᵉ ν₀ ₑ3) y z) (u₁ : Hv3 (idF ⊙ᵉ ν₀ ₑ3) x y) → SSet
      TriCond3 x y z u₂ u₁ =
        Tri3v (G5.Lψ X3 c3 Hv3 mv3 lc3 lm3 cmp3 lcmp3 x y z u₂ u₁) (G5.RB X3 c3 Hv3 mv3 lc3 lm3 cmp3 lcmp3 x y z u₂ u₁)
              (cases14 reflᶠ reflᶠ reflᶠ reflᶠ) (cases24 reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ)

      TriAt3 : (x y z : X3 (idF ⊙ᵉ ν₀ ₑ3)) (u₂ : Hv3 (idF ⊙ᵉ ν₀ ₑ3) y z) (u₁ : Hv3 (idF ⊙ᵉ ν₀ ₑ3) x y) (τ : Fc3) → SSet
      TriAt3 x y z u₂ u₁ =
        Tri3At (G5.Lψ X3 c3 Hv3 mv3 lc3 lm3 cmp3 lcmp3 x y z u₂ u₁) (G5.RB X3 c3 Hv3 mv3 lc3 lm3 cmp3 lcmp3 x y z u₂ u₁)
               (cases14 reflᶠ reflᶠ reflᶠ reflᶠ) (cases24 reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ)

      -- The four triangles, by reflᶠ, one at a time.
      tri3-012 : (x y z : X3 (idF ⊙ᵉ ν₀ ₑ3)) (u₂ : Hv3 (idF ⊙ᵉ ν₀ ₑ3) y z) (u₁ : Hv3 (idF ⊙ᵉ ν₀ ₑ3) x y) → TriAt3 x y z u₂ u₁ (keep (keep (keep (skip done))))
      tri3-012 x y z u₂ u₁ = reflᶠ

      tri3-013 : (x y z : X3 (idF ⊙ᵉ ν₀ ₑ3)) (u₂ : Hv3 (idF ⊙ᵉ ν₀ ₑ3) y z) (u₁ : Hv3 (idF ⊙ᵉ ν₀ ₑ3) x y) → TriAt3 x y z u₂ u₁ (keep (keep (skip (keep done))))
      tri3-013 x y z u₂ u₁ = reflᶠ

      tri3-023 : (x y z : X3 (idF ⊙ᵉ ν₀ ₑ3)) (u₂ : Hv3 (idF ⊙ᵉ ν₀ ₑ3) y z) (u₁ : Hv3 (idF ⊙ᵉ ν₀ ₑ3) x y) → TriAt3 x y z u₂ u₁ (keep (skip (keep (keep done))))
      tri3-023 x y z u₂ u₁ = reflᶠ

      tri3-123 : (x y z : X3 (idF ⊙ᵉ ν₀ ₑ3)) (u₂ : Hv3 (idF ⊙ᵉ ν₀ ₑ3) y z) (u₁ : Hv3 (idF ⊙ᵉ ν₀ ₑ3) x y) → TriAt3 x y z u₂ u₁ (skip (keep (keep (keep done))))
      tri3-123 x y z u₂ u₁ = reflᶠ

      tri3 : (x y z : X3 (idF ⊙ᵉ ν₀ ₑ3)) (u₂ : Hv3 (idF ⊙ᵉ ν₀ ₑ3) y z) (u₁ : Hv3 (idF ⊙ᵉ ν₀ ₑ3) x y) → TriCond3 x y z u₂ u₁
      tri3 x y z u₂ u₁ (keep (keep (keep (skip done)))) = tri3-012 x y z u₂ u₁
      tri3 x y z u₂ u₁ (keep (keep (skip (keep done)))) = tri3-013 x y z u₂ u₁
      tri3 x y z u₂ u₁ (keep (skip (keep (keep done)))) = tri3-023 x y z u₂ u₁
      tri3 x y z u₂ u₁ (skip (keep (keep (keep done)))) = tri3-123 x y z u₂ u₁
      tri3 x y z u₂ u₁ (keep (keep (skip (skip ()))))
      tri3 x y z u₂ u₁ (keep (skip (keep (skip ()))))
      tri3 x y z u₂ u₁ (keep (skip (skip (keep ()))))
      tri3 x y z u₂ u₁ (keep (skip (skip (skip ()))))
      tri3 x y z u₂ u₁ (skip (keep (keep (skip ()))))
      tri3 x y z u₂ u₁ (skip (keep (skip (keep ()))))
      tri3 x y z u₂ u₁ (skip (keep (skip (skip ()))))
      tri3 x y z u₂ u₁ (skip (skip (keep (keep ()))))
      tri3 x y z u₂ u₁ (skip (skip (keep (skip ()))))
      tri3 x y z u₂ u₁ (skip (skip (skip (keep ()))))
      tri3 x y z u₂ u₁ (skip (skip (skip (skip ()))))

      -- W4's input cl at the chain.
      cl3 : G5.ClGoal X3 c3 Hv3 mv3 lc3 lm3 cmp3 lcmp3
      cl3 x y z u₂ u₁ =
        Σ3v (G5.Lψ X3 c3 Hv3 mv3 lc3 lm3 cmp3 lcmp3 x y z u₂ u₁) (G5.RB X3 c3 Hv3 mv3 lc3 lm3 cmp3 lcmp3 x y z u₂ u₁)
            (cases14 reflᶠ reflᶠ reflᶠ reflᶠ) (cases24 reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ) (tri3 x y z u₂ u₁)
