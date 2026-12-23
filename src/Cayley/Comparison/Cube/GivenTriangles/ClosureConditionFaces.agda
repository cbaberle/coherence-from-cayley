{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- At ten of the twelve triangles of the cube's chains, the given relation on
-- triangles of arrows satisfies the closure condition, so it agrees with the
-- canonical one.
--
-- The ten are the nine triangles through L and (U, U′, T′) in chain 3.
-- Step03 treats the other two, (c, T, T′) and (U, T, T′).  Names carry the
-- chain and the triangle: 3·012 is the triangle {0,1,2} of chain 3.
--
--   ι₁i·ϕ, …     for chain i and each of its four triangles ϕ, the data of
--                ClosureCondition there: the two edges' maps, letter maps,
--                and witness families, with their standard forms;
--   at D = (U, U′, T′)
--                the given relation TD (Setup.Triangles) as a side D′ over
--                the chain's unmoved packages, with TDm′ its closure over
--                the chain's closures, the canonical witnesses d₀D, natM-lin
--                (natM is refl along the identity letter map U′ → T′), HD
--                (the condition at reflᶠ loops: ψflatI and natM-lin), and
--                ccD (the condition at cmp and lcmp);
--   at the nine triangles through L
--                the plain relation p₁₂ ∙ p₂₃ ≡ p₁₃ with closure refl over
--                the chain's closures (every letter map is the identity at
--                L's images, every witness refl), dq, H = refl, and cc i·ϕ;
--                at (L, T, T′) also toC and fromC, which carry triangles of
--                cells to the canonical side and back.
--
-- The chain's closures are not the given ones (Setup.Vertices's Smθ, SmUx,
-- …), not even at the consecutive edges: they are separate definitions by
-- pattern matching, equal only at refl witnesses.  So the sides here are the
-- given relations with their closures restated over the chain's packages,
-- and Steps 03 to 09 carry the given triangles there.
------------------------------------------------------------------------

module Cayley.Comparison.Cube.GivenTriangles.ClosureConditionFaces where

open import Cayley.Foundations.Prelude
open import Cayley.Instances.SemiSimplicialTypes using (_<_ ; fzero ; Δ₊)
open import Cayley.Comparison.CayleySide.TruncatedData using (Ob)
open import Cayley.Correctness.Translation.Words using () renaming (ℕᵉ to ℕʷ)
open import Cayley.Comparison.DependentSide.Tower using (suc ; Thᵉ ; done ; keep ; skip ; _⊙ᵉ_ ; reflᶠ)
import Cayley.Comparison.CayleySide.TruncatedTypes as SL
import Cayley.Recursion.Step as RCo
import Cayley.Comparison.Assembly.ConePeeling as ConePeeling
import Cayley.Comparison.Assembly.ConeGraphs as ConeGraphs
open import Cayley.Comparison.Assembly.PeelingInstance using (module Models)
open import Cayley.Comparison.Model.Nerve.Base using (ν₁')
open import Cayley.Comparison.Model.Uniqueness.Statement using (ν₀)
open import Cayley.Comparison.Model.Letters.Base using (ₑ1 ; ₑ3 ; e01 ; e12 ; e02)
open import Cayley.Comparison.Model.Letters.Graphs.Step02 using (module Face)
open import Cayley.Comparison.Model.Letters.Graphs.Step03 using (module GCY)
import Cayley.Comparison.Cube.Setup.Chains as CH
import Cayley.Comparison.Cube.Setup.Triangles as TR
open import Cayley.Comparison.Naturality.Squares.IdentityTowers using (D23)
open import Cayley.Comparison.Cube.GivenTriangles.CanonicalPointsReductions using (ap-id ; ψflatI)
open import Cayley.Comparison.Cube.GivenTriangles.ClosureCondition using (module CCF)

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

      -- The 2-faces of the 3-simplex.
      s012 : Thᵉ ₑ3 (suc ₑ3)
      s012 = keep (keep (keep (skip done)))
      s013 : Thᵉ ₑ3 (suc ₑ3)
      s013 = keep (keep (skip (keep done)))
      s023 : Thᵉ ₑ3 (suc ₑ3)
      s023 = keep (skip (keep (keep done)))
      s123 : Thᵉ ₑ3 (suc ₑ3)
      s123 = skip (keep (keep (keep done)))

      ----------------------------------------------------------------
      -- Chain 1.

      X1 = CH.Sp.AtD.AtL.X₁ k n hn' X' F' φ' t p w θ nIc nIU nIT
      c1 = CH.Sp.AtD.AtL.c₁ k n hn' X' F' φ' t p w θ nIc nIU nIT
      Hv1 = CH.Sp.AtD.AtL.Hv₁ k n hn' X' F' φ' t p w θ nIc nIU nIT
      mv1 = CH.Sp.AtD.AtL.mv₁ k n hn' X' F' φ' t p w θ nIc nIU nIT
      lc1 = CH.Sp.AtD.AtL.lc₁ k n hn' X' F' φ' t p w θ nIc nIU nIT
      lm1 = CH.Sp.AtD.AtL.lm₁ k n hn' X' F' φ' t p w θ nIc nIU nIT
      cmp1 = CH.Sp.AtD.AtL.cmp₁ k n hn' X' F' φ' t p w θ nIc nIU nIT
      lcmp1 = CH.Sp.AtD.AtL.lcmp₁ k n hn' X' F' φ' t p w θ nIc nIU nIT
      mY1 = GCY.mvY ₑ3 X1 c1 Hv1 mv1 lc1 lm1 cmp1 lcmp1

      ι₁1·012 = GCY.C.g ₑ3 X1 c1 Hv1 mv1 lc1 lm1 cmp1 lcmp1 (s012 ⊙ᵉ e01) ν₁'
      G₁1·012 = GCY.G ₑ3 X1 c1 Hv1 mv1 lc1 lm1 cmp1 lcmp1 (s012 ⊙ᵉ e01) ν₁'
      GY₁1·012 = GCY.GY ₑ3 X1 c1 Hv1 mv1 lc1 lm1 cmp1 lcmp1 (s012 ⊙ᵉ e01) ν₁'
      M₁1·012 = GCY.Mρ ₑ3 X1 c1 Hv1 mv1 lc1 lm1 cmp1 lcmp1 (s012 ⊙ᵉ e01)
      Y₁1·012 = GCY.Yρ ₑ3 X1 c1 Hv1 mv1 lc1 lm1 cmp1 lcmp1 (s012 ⊙ᵉ e01)
      ι₂1·012 = GCY.C.g ₑ3 X1 c1 Hv1 mv1 lc1 lm1 cmp1 lcmp1 (s012 ⊙ᵉ e12) ν₁'
      G₂1·012 = GCY.G ₑ3 X1 c1 Hv1 mv1 lc1 lm1 cmp1 lcmp1 (s012 ⊙ᵉ e12) ν₁'
      GY₂1·012 = GCY.GY ₑ3 X1 c1 Hv1 mv1 lc1 lm1 cmp1 lcmp1 (s012 ⊙ᵉ e12) ν₁'
      M₂1·012 = GCY.Mρ ₑ3 X1 c1 Hv1 mv1 lc1 lm1 cmp1 lcmp1 (s012 ⊙ᵉ e12)
      Y₂1·012 = GCY.Yρ ₑ3 X1 c1 Hv1 mv1 lc1 lm1 cmp1 lcmp1 (s012 ⊙ᵉ e12)
      GY₃1·012 = GCY.GY ₑ3 X1 c1 Hv1 mv1 lc1 lm1 cmp1 lcmp1 (s012 ⊙ᵉ e02) ν₁'
      Y₃1·012 = GCY.Yρ ₑ3 X1 c1 Hv1 mv1 lc1 lm1 cmp1 lcmp1 (s012 ⊙ᵉ e02)
      E1·012 = GCY.C.cmp ₑ3 X1 c1 Hv1 mv1 lc1 lm1 cmp1 lcmp1 s012
      L1·012 = lcmp1 s012
      Q1·012 = GCY.C.S₀.∫cmp ₑ3 X1 c1 Hv1 mv1 lc1 lm1 cmp1 lcmp1 s012
      R1·012 = GCY.SY.∫cmp ₑ3 X1 c1 Hv1 mv1 lc1 lm1 cmp1 lcmp1 s012

      ι₁1·013 = GCY.C.g ₑ3 X1 c1 Hv1 mv1 lc1 lm1 cmp1 lcmp1 (s013 ⊙ᵉ e01) ν₁'
      G₁1·013 = GCY.G ₑ3 X1 c1 Hv1 mv1 lc1 lm1 cmp1 lcmp1 (s013 ⊙ᵉ e01) ν₁'
      GY₁1·013 = GCY.GY ₑ3 X1 c1 Hv1 mv1 lc1 lm1 cmp1 lcmp1 (s013 ⊙ᵉ e01) ν₁'
      M₁1·013 = GCY.Mρ ₑ3 X1 c1 Hv1 mv1 lc1 lm1 cmp1 lcmp1 (s013 ⊙ᵉ e01)
      Y₁1·013 = GCY.Yρ ₑ3 X1 c1 Hv1 mv1 lc1 lm1 cmp1 lcmp1 (s013 ⊙ᵉ e01)
      ι₂1·013 = GCY.C.g ₑ3 X1 c1 Hv1 mv1 lc1 lm1 cmp1 lcmp1 (s013 ⊙ᵉ e12) ν₁'
      G₂1·013 = GCY.G ₑ3 X1 c1 Hv1 mv1 lc1 lm1 cmp1 lcmp1 (s013 ⊙ᵉ e12) ν₁'
      GY₂1·013 = GCY.GY ₑ3 X1 c1 Hv1 mv1 lc1 lm1 cmp1 lcmp1 (s013 ⊙ᵉ e12) ν₁'
      M₂1·013 = GCY.Mρ ₑ3 X1 c1 Hv1 mv1 lc1 lm1 cmp1 lcmp1 (s013 ⊙ᵉ e12)
      Y₂1·013 = GCY.Yρ ₑ3 X1 c1 Hv1 mv1 lc1 lm1 cmp1 lcmp1 (s013 ⊙ᵉ e12)
      GY₃1·013 = GCY.GY ₑ3 X1 c1 Hv1 mv1 lc1 lm1 cmp1 lcmp1 (s013 ⊙ᵉ e02) ν₁'
      Y₃1·013 = GCY.Yρ ₑ3 X1 c1 Hv1 mv1 lc1 lm1 cmp1 lcmp1 (s013 ⊙ᵉ e02)
      E1·013 = GCY.C.cmp ₑ3 X1 c1 Hv1 mv1 lc1 lm1 cmp1 lcmp1 s013
      L1·013 = lcmp1 s013
      Q1·013 = GCY.C.S₀.∫cmp ₑ3 X1 c1 Hv1 mv1 lc1 lm1 cmp1 lcmp1 s013
      R1·013 = GCY.SY.∫cmp ₑ3 X1 c1 Hv1 mv1 lc1 lm1 cmp1 lcmp1 s013

      ι₁1·023 = GCY.C.g ₑ3 X1 c1 Hv1 mv1 lc1 lm1 cmp1 lcmp1 (s023 ⊙ᵉ e01) ν₁'
      G₁1·023 = GCY.G ₑ3 X1 c1 Hv1 mv1 lc1 lm1 cmp1 lcmp1 (s023 ⊙ᵉ e01) ν₁'
      GY₁1·023 = GCY.GY ₑ3 X1 c1 Hv1 mv1 lc1 lm1 cmp1 lcmp1 (s023 ⊙ᵉ e01) ν₁'
      M₁1·023 = GCY.Mρ ₑ3 X1 c1 Hv1 mv1 lc1 lm1 cmp1 lcmp1 (s023 ⊙ᵉ e01)
      Y₁1·023 = GCY.Yρ ₑ3 X1 c1 Hv1 mv1 lc1 lm1 cmp1 lcmp1 (s023 ⊙ᵉ e01)
      ι₂1·023 = GCY.C.g ₑ3 X1 c1 Hv1 mv1 lc1 lm1 cmp1 lcmp1 (s023 ⊙ᵉ e12) ν₁'
      G₂1·023 = GCY.G ₑ3 X1 c1 Hv1 mv1 lc1 lm1 cmp1 lcmp1 (s023 ⊙ᵉ e12) ν₁'
      GY₂1·023 = GCY.GY ₑ3 X1 c1 Hv1 mv1 lc1 lm1 cmp1 lcmp1 (s023 ⊙ᵉ e12) ν₁'
      M₂1·023 = GCY.Mρ ₑ3 X1 c1 Hv1 mv1 lc1 lm1 cmp1 lcmp1 (s023 ⊙ᵉ e12)
      Y₂1·023 = GCY.Yρ ₑ3 X1 c1 Hv1 mv1 lc1 lm1 cmp1 lcmp1 (s023 ⊙ᵉ e12)
      GY₃1·023 = GCY.GY ₑ3 X1 c1 Hv1 mv1 lc1 lm1 cmp1 lcmp1 (s023 ⊙ᵉ e02) ν₁'
      Y₃1·023 = GCY.Yρ ₑ3 X1 c1 Hv1 mv1 lc1 lm1 cmp1 lcmp1 (s023 ⊙ᵉ e02)
      E1·023 = GCY.C.cmp ₑ3 X1 c1 Hv1 mv1 lc1 lm1 cmp1 lcmp1 s023
      L1·023 = lcmp1 s023
      Q1·023 = GCY.C.S₀.∫cmp ₑ3 X1 c1 Hv1 mv1 lc1 lm1 cmp1 lcmp1 s023
      R1·023 = GCY.SY.∫cmp ₑ3 X1 c1 Hv1 mv1 lc1 lm1 cmp1 lcmp1 s023

      ----------------------------------------------------------------
      -- Chain 2.

      X2 = CH.Sp.AtD.AtL.X₂ k n hn' X' F' φ' t p w θ nIc nIU nIT
      c2 = CH.Sp.AtD.AtL.c₂ k n hn' X' F' φ' t p w θ nIc nIU nIT
      Hv2 = CH.Sp.AtD.AtL.Hv₂ k n hn' X' F' φ' t p w θ nIc nIU nIT
      mv2 = CH.Sp.AtD.AtL.mv₂ k n hn' X' F' φ' t p w θ nIc nIU nIT
      lc2 = CH.Sp.AtD.AtL.lc₂ k n hn' X' F' φ' t p w θ nIc nIU nIT
      lm2 = CH.Sp.AtD.AtL.lm₂ k n hn' X' F' φ' t p w θ nIc nIU nIT
      cmp2 = CH.Sp.AtD.AtL.cmp₂ k n hn' X' F' φ' t p w θ nIc nIU nIT
      lcmp2 = CH.Sp.AtD.AtL.lcmp₂ k n hn' X' F' φ' t p w θ nIc nIU nIT
      mY2 = GCY.mvY ₑ3 X2 c2 Hv2 mv2 lc2 lm2 cmp2 lcmp2

      ι₁2·012 = GCY.C.g ₑ3 X2 c2 Hv2 mv2 lc2 lm2 cmp2 lcmp2 (s012 ⊙ᵉ e01) ν₁'
      G₁2·012 = GCY.G ₑ3 X2 c2 Hv2 mv2 lc2 lm2 cmp2 lcmp2 (s012 ⊙ᵉ e01) ν₁'
      GY₁2·012 = GCY.GY ₑ3 X2 c2 Hv2 mv2 lc2 lm2 cmp2 lcmp2 (s012 ⊙ᵉ e01) ν₁'
      M₁2·012 = GCY.Mρ ₑ3 X2 c2 Hv2 mv2 lc2 lm2 cmp2 lcmp2 (s012 ⊙ᵉ e01)
      Y₁2·012 = GCY.Yρ ₑ3 X2 c2 Hv2 mv2 lc2 lm2 cmp2 lcmp2 (s012 ⊙ᵉ e01)
      ι₂2·012 = GCY.C.g ₑ3 X2 c2 Hv2 mv2 lc2 lm2 cmp2 lcmp2 (s012 ⊙ᵉ e12) ν₁'
      G₂2·012 = GCY.G ₑ3 X2 c2 Hv2 mv2 lc2 lm2 cmp2 lcmp2 (s012 ⊙ᵉ e12) ν₁'
      GY₂2·012 = GCY.GY ₑ3 X2 c2 Hv2 mv2 lc2 lm2 cmp2 lcmp2 (s012 ⊙ᵉ e12) ν₁'
      M₂2·012 = GCY.Mρ ₑ3 X2 c2 Hv2 mv2 lc2 lm2 cmp2 lcmp2 (s012 ⊙ᵉ e12)
      Y₂2·012 = GCY.Yρ ₑ3 X2 c2 Hv2 mv2 lc2 lm2 cmp2 lcmp2 (s012 ⊙ᵉ e12)
      GY₃2·012 = GCY.GY ₑ3 X2 c2 Hv2 mv2 lc2 lm2 cmp2 lcmp2 (s012 ⊙ᵉ e02) ν₁'
      Y₃2·012 = GCY.Yρ ₑ3 X2 c2 Hv2 mv2 lc2 lm2 cmp2 lcmp2 (s012 ⊙ᵉ e02)
      E2·012 = GCY.C.cmp ₑ3 X2 c2 Hv2 mv2 lc2 lm2 cmp2 lcmp2 s012
      L2·012 = lcmp2 s012
      Q2·012 = GCY.C.S₀.∫cmp ₑ3 X2 c2 Hv2 mv2 lc2 lm2 cmp2 lcmp2 s012
      R2·012 = GCY.SY.∫cmp ₑ3 X2 c2 Hv2 mv2 lc2 lm2 cmp2 lcmp2 s012

      ι₁2·013 = GCY.C.g ₑ3 X2 c2 Hv2 mv2 lc2 lm2 cmp2 lcmp2 (s013 ⊙ᵉ e01) ν₁'
      G₁2·013 = GCY.G ₑ3 X2 c2 Hv2 mv2 lc2 lm2 cmp2 lcmp2 (s013 ⊙ᵉ e01) ν₁'
      GY₁2·013 = GCY.GY ₑ3 X2 c2 Hv2 mv2 lc2 lm2 cmp2 lcmp2 (s013 ⊙ᵉ e01) ν₁'
      M₁2·013 = GCY.Mρ ₑ3 X2 c2 Hv2 mv2 lc2 lm2 cmp2 lcmp2 (s013 ⊙ᵉ e01)
      Y₁2·013 = GCY.Yρ ₑ3 X2 c2 Hv2 mv2 lc2 lm2 cmp2 lcmp2 (s013 ⊙ᵉ e01)
      ι₂2·013 = GCY.C.g ₑ3 X2 c2 Hv2 mv2 lc2 lm2 cmp2 lcmp2 (s013 ⊙ᵉ e12) ν₁'
      G₂2·013 = GCY.G ₑ3 X2 c2 Hv2 mv2 lc2 lm2 cmp2 lcmp2 (s013 ⊙ᵉ e12) ν₁'
      GY₂2·013 = GCY.GY ₑ3 X2 c2 Hv2 mv2 lc2 lm2 cmp2 lcmp2 (s013 ⊙ᵉ e12) ν₁'
      M₂2·013 = GCY.Mρ ₑ3 X2 c2 Hv2 mv2 lc2 lm2 cmp2 lcmp2 (s013 ⊙ᵉ e12)
      Y₂2·013 = GCY.Yρ ₑ3 X2 c2 Hv2 mv2 lc2 lm2 cmp2 lcmp2 (s013 ⊙ᵉ e12)
      GY₃2·013 = GCY.GY ₑ3 X2 c2 Hv2 mv2 lc2 lm2 cmp2 lcmp2 (s013 ⊙ᵉ e02) ν₁'
      Y₃2·013 = GCY.Yρ ₑ3 X2 c2 Hv2 mv2 lc2 lm2 cmp2 lcmp2 (s013 ⊙ᵉ e02)
      E2·013 = GCY.C.cmp ₑ3 X2 c2 Hv2 mv2 lc2 lm2 cmp2 lcmp2 s013
      L2·013 = lcmp2 s013
      Q2·013 = GCY.C.S₀.∫cmp ₑ3 X2 c2 Hv2 mv2 lc2 lm2 cmp2 lcmp2 s013
      R2·013 = GCY.SY.∫cmp ₑ3 X2 c2 Hv2 mv2 lc2 lm2 cmp2 lcmp2 s013

      ι₁2·023 = GCY.C.g ₑ3 X2 c2 Hv2 mv2 lc2 lm2 cmp2 lcmp2 (s023 ⊙ᵉ e01) ν₁'
      G₁2·023 = GCY.G ₑ3 X2 c2 Hv2 mv2 lc2 lm2 cmp2 lcmp2 (s023 ⊙ᵉ e01) ν₁'
      GY₁2·023 = GCY.GY ₑ3 X2 c2 Hv2 mv2 lc2 lm2 cmp2 lcmp2 (s023 ⊙ᵉ e01) ν₁'
      M₁2·023 = GCY.Mρ ₑ3 X2 c2 Hv2 mv2 lc2 lm2 cmp2 lcmp2 (s023 ⊙ᵉ e01)
      Y₁2·023 = GCY.Yρ ₑ3 X2 c2 Hv2 mv2 lc2 lm2 cmp2 lcmp2 (s023 ⊙ᵉ e01)
      ι₂2·023 = GCY.C.g ₑ3 X2 c2 Hv2 mv2 lc2 lm2 cmp2 lcmp2 (s023 ⊙ᵉ e12) ν₁'
      G₂2·023 = GCY.G ₑ3 X2 c2 Hv2 mv2 lc2 lm2 cmp2 lcmp2 (s023 ⊙ᵉ e12) ν₁'
      GY₂2·023 = GCY.GY ₑ3 X2 c2 Hv2 mv2 lc2 lm2 cmp2 lcmp2 (s023 ⊙ᵉ e12) ν₁'
      M₂2·023 = GCY.Mρ ₑ3 X2 c2 Hv2 mv2 lc2 lm2 cmp2 lcmp2 (s023 ⊙ᵉ e12)
      Y₂2·023 = GCY.Yρ ₑ3 X2 c2 Hv2 mv2 lc2 lm2 cmp2 lcmp2 (s023 ⊙ᵉ e12)
      GY₃2·023 = GCY.GY ₑ3 X2 c2 Hv2 mv2 lc2 lm2 cmp2 lcmp2 (s023 ⊙ᵉ e02) ν₁'
      Y₃2·023 = GCY.Yρ ₑ3 X2 c2 Hv2 mv2 lc2 lm2 cmp2 lcmp2 (s023 ⊙ᵉ e02)
      E2·023 = GCY.C.cmp ₑ3 X2 c2 Hv2 mv2 lc2 lm2 cmp2 lcmp2 s023
      L2·023 = lcmp2 s023
      Q2·023 = GCY.C.S₀.∫cmp ₑ3 X2 c2 Hv2 mv2 lc2 lm2 cmp2 lcmp2 s023
      R2·023 = GCY.SY.∫cmp ₑ3 X2 c2 Hv2 mv2 lc2 lm2 cmp2 lcmp2 s023

      ----------------------------------------------------------------
      -- Chain 3.

      X3 = CH.Sp.AtD.AtL.X₃ k n hn' X' F' φ' t p w θ nIc nIU nIT
      c3 = CH.Sp.AtD.AtL.c₃ k n hn' X' F' φ' t p w θ nIc nIU nIT
      Hv3 = CH.Sp.AtD.AtL.Hv₃ k n hn' X' F' φ' t p w θ nIc nIU nIT
      mv3 = CH.Sp.AtD.AtL.mv₃ k n hn' X' F' φ' t p w θ nIc nIU nIT
      lc3 = CH.Sp.AtD.AtL.lc₃ k n hn' X' F' φ' t p w θ nIc nIU nIT
      lm3 = CH.Sp.AtD.AtL.lm₃ k n hn' X' F' φ' t p w θ nIc nIU nIT
      cmp3 = CH.Sp.AtD.AtL.cmp₃ k n hn' X' F' φ' t p w θ nIc nIU nIT
      lcmp3 = CH.Sp.AtD.AtL.lcmp₃ k n hn' X' F' φ' t p w θ nIc nIU nIT
      mY3 = GCY.mvY ₑ3 X3 c3 Hv3 mv3 lc3 lm3 cmp3 lcmp3

      ι₁3·012 = GCY.C.g ₑ3 X3 c3 Hv3 mv3 lc3 lm3 cmp3 lcmp3 (s012 ⊙ᵉ e01) ν₁'
      G₁3·012 = GCY.G ₑ3 X3 c3 Hv3 mv3 lc3 lm3 cmp3 lcmp3 (s012 ⊙ᵉ e01) ν₁'
      GY₁3·012 = GCY.GY ₑ3 X3 c3 Hv3 mv3 lc3 lm3 cmp3 lcmp3 (s012 ⊙ᵉ e01) ν₁'
      M₁3·012 = GCY.Mρ ₑ3 X3 c3 Hv3 mv3 lc3 lm3 cmp3 lcmp3 (s012 ⊙ᵉ e01)
      Y₁3·012 = GCY.Yρ ₑ3 X3 c3 Hv3 mv3 lc3 lm3 cmp3 lcmp3 (s012 ⊙ᵉ e01)
      ι₂3·012 = GCY.C.g ₑ3 X3 c3 Hv3 mv3 lc3 lm3 cmp3 lcmp3 (s012 ⊙ᵉ e12) ν₁'
      G₂3·012 = GCY.G ₑ3 X3 c3 Hv3 mv3 lc3 lm3 cmp3 lcmp3 (s012 ⊙ᵉ e12) ν₁'
      GY₂3·012 = GCY.GY ₑ3 X3 c3 Hv3 mv3 lc3 lm3 cmp3 lcmp3 (s012 ⊙ᵉ e12) ν₁'
      M₂3·012 = GCY.Mρ ₑ3 X3 c3 Hv3 mv3 lc3 lm3 cmp3 lcmp3 (s012 ⊙ᵉ e12)
      Y₂3·012 = GCY.Yρ ₑ3 X3 c3 Hv3 mv3 lc3 lm3 cmp3 lcmp3 (s012 ⊙ᵉ e12)
      GY₃3·012 = GCY.GY ₑ3 X3 c3 Hv3 mv3 lc3 lm3 cmp3 lcmp3 (s012 ⊙ᵉ e02) ν₁'
      Y₃3·012 = GCY.Yρ ₑ3 X3 c3 Hv3 mv3 lc3 lm3 cmp3 lcmp3 (s012 ⊙ᵉ e02)
      E3·012 = GCY.C.cmp ₑ3 X3 c3 Hv3 mv3 lc3 lm3 cmp3 lcmp3 s012
      L3·012 = lcmp3 s012
      Q3·012 = GCY.C.S₀.∫cmp ₑ3 X3 c3 Hv3 mv3 lc3 lm3 cmp3 lcmp3 s012
      R3·012 = GCY.SY.∫cmp ₑ3 X3 c3 Hv3 mv3 lc3 lm3 cmp3 lcmp3 s012

      ι₁3·013 = GCY.C.g ₑ3 X3 c3 Hv3 mv3 lc3 lm3 cmp3 lcmp3 (s013 ⊙ᵉ e01) ν₁'
      G₁3·013 = GCY.G ₑ3 X3 c3 Hv3 mv3 lc3 lm3 cmp3 lcmp3 (s013 ⊙ᵉ e01) ν₁'
      GY₁3·013 = GCY.GY ₑ3 X3 c3 Hv3 mv3 lc3 lm3 cmp3 lcmp3 (s013 ⊙ᵉ e01) ν₁'
      M₁3·013 = GCY.Mρ ₑ3 X3 c3 Hv3 mv3 lc3 lm3 cmp3 lcmp3 (s013 ⊙ᵉ e01)
      Y₁3·013 = GCY.Yρ ₑ3 X3 c3 Hv3 mv3 lc3 lm3 cmp3 lcmp3 (s013 ⊙ᵉ e01)
      ι₂3·013 = GCY.C.g ₑ3 X3 c3 Hv3 mv3 lc3 lm3 cmp3 lcmp3 (s013 ⊙ᵉ e12) ν₁'
      G₂3·013 = GCY.G ₑ3 X3 c3 Hv3 mv3 lc3 lm3 cmp3 lcmp3 (s013 ⊙ᵉ e12) ν₁'
      GY₂3·013 = GCY.GY ₑ3 X3 c3 Hv3 mv3 lc3 lm3 cmp3 lcmp3 (s013 ⊙ᵉ e12) ν₁'
      M₂3·013 = GCY.Mρ ₑ3 X3 c3 Hv3 mv3 lc3 lm3 cmp3 lcmp3 (s013 ⊙ᵉ e12)
      Y₂3·013 = GCY.Yρ ₑ3 X3 c3 Hv3 mv3 lc3 lm3 cmp3 lcmp3 (s013 ⊙ᵉ e12)
      GY₃3·013 = GCY.GY ₑ3 X3 c3 Hv3 mv3 lc3 lm3 cmp3 lcmp3 (s013 ⊙ᵉ e02) ν₁'
      Y₃3·013 = GCY.Yρ ₑ3 X3 c3 Hv3 mv3 lc3 lm3 cmp3 lcmp3 (s013 ⊙ᵉ e02)
      E3·013 = GCY.C.cmp ₑ3 X3 c3 Hv3 mv3 lc3 lm3 cmp3 lcmp3 s013
      L3·013 = lcmp3 s013
      Q3·013 = GCY.C.S₀.∫cmp ₑ3 X3 c3 Hv3 mv3 lc3 lm3 cmp3 lcmp3 s013
      R3·013 = GCY.SY.∫cmp ₑ3 X3 c3 Hv3 mv3 lc3 lm3 cmp3 lcmp3 s013

      ι₁3·023 = GCY.C.g ₑ3 X3 c3 Hv3 mv3 lc3 lm3 cmp3 lcmp3 (s023 ⊙ᵉ e01) ν₁'
      G₁3·023 = GCY.G ₑ3 X3 c3 Hv3 mv3 lc3 lm3 cmp3 lcmp3 (s023 ⊙ᵉ e01) ν₁'
      GY₁3·023 = GCY.GY ₑ3 X3 c3 Hv3 mv3 lc3 lm3 cmp3 lcmp3 (s023 ⊙ᵉ e01) ν₁'
      M₁3·023 = GCY.Mρ ₑ3 X3 c3 Hv3 mv3 lc3 lm3 cmp3 lcmp3 (s023 ⊙ᵉ e01)
      Y₁3·023 = GCY.Yρ ₑ3 X3 c3 Hv3 mv3 lc3 lm3 cmp3 lcmp3 (s023 ⊙ᵉ e01)
      ι₂3·023 = GCY.C.g ₑ3 X3 c3 Hv3 mv3 lc3 lm3 cmp3 lcmp3 (s023 ⊙ᵉ e12) ν₁'
      G₂3·023 = GCY.G ₑ3 X3 c3 Hv3 mv3 lc3 lm3 cmp3 lcmp3 (s023 ⊙ᵉ e12) ν₁'
      GY₂3·023 = GCY.GY ₑ3 X3 c3 Hv3 mv3 lc3 lm3 cmp3 lcmp3 (s023 ⊙ᵉ e12) ν₁'
      M₂3·023 = GCY.Mρ ₑ3 X3 c3 Hv3 mv3 lc3 lm3 cmp3 lcmp3 (s023 ⊙ᵉ e12)
      Y₂3·023 = GCY.Yρ ₑ3 X3 c3 Hv3 mv3 lc3 lm3 cmp3 lcmp3 (s023 ⊙ᵉ e12)
      GY₃3·023 = GCY.GY ₑ3 X3 c3 Hv3 mv3 lc3 lm3 cmp3 lcmp3 (s023 ⊙ᵉ e02) ν₁'
      Y₃3·023 = GCY.Yρ ₑ3 X3 c3 Hv3 mv3 lc3 lm3 cmp3 lcmp3 (s023 ⊙ᵉ e02)
      E3·023 = GCY.C.cmp ₑ3 X3 c3 Hv3 mv3 lc3 lm3 cmp3 lcmp3 s023
      L3·023 = lcmp3 s023
      Q3·023 = GCY.C.S₀.∫cmp ₑ3 X3 c3 Hv3 mv3 lc3 lm3 cmp3 lcmp3 s023
      R3·023 = GCY.SY.∫cmp ₑ3 X3 c3 Hv3 mv3 lc3 lm3 cmp3 lcmp3 s023

      ι₁3·123 = GCY.C.g ₑ3 X3 c3 Hv3 mv3 lc3 lm3 cmp3 lcmp3 (s123 ⊙ᵉ e01) ν₁'
      G₁3·123 = GCY.G ₑ3 X3 c3 Hv3 mv3 lc3 lm3 cmp3 lcmp3 (s123 ⊙ᵉ e01) ν₁'
      GY₁3·123 = GCY.GY ₑ3 X3 c3 Hv3 mv3 lc3 lm3 cmp3 lcmp3 (s123 ⊙ᵉ e01) ν₁'
      M₁3·123 = GCY.Mρ ₑ3 X3 c3 Hv3 mv3 lc3 lm3 cmp3 lcmp3 (s123 ⊙ᵉ e01)
      Y₁3·123 = GCY.Yρ ₑ3 X3 c3 Hv3 mv3 lc3 lm3 cmp3 lcmp3 (s123 ⊙ᵉ e01)
      ι₂3·123 = GCY.C.g ₑ3 X3 c3 Hv3 mv3 lc3 lm3 cmp3 lcmp3 (s123 ⊙ᵉ e12) ν₁'
      G₂3·123 = GCY.G ₑ3 X3 c3 Hv3 mv3 lc3 lm3 cmp3 lcmp3 (s123 ⊙ᵉ e12) ν₁'
      GY₂3·123 = GCY.GY ₑ3 X3 c3 Hv3 mv3 lc3 lm3 cmp3 lcmp3 (s123 ⊙ᵉ e12) ν₁'
      M₂3·123 = GCY.Mρ ₑ3 X3 c3 Hv3 mv3 lc3 lm3 cmp3 lcmp3 (s123 ⊙ᵉ e12)
      Y₂3·123 = GCY.Yρ ₑ3 X3 c3 Hv3 mv3 lc3 lm3 cmp3 lcmp3 (s123 ⊙ᵉ e12)
      GY₃3·123 = GCY.GY ₑ3 X3 c3 Hv3 mv3 lc3 lm3 cmp3 lcmp3 (s123 ⊙ᵉ e02) ν₁'
      Y₃3·123 = GCY.Yρ ₑ3 X3 c3 Hv3 mv3 lc3 lm3 cmp3 lcmp3 (s123 ⊙ᵉ e02)
      E3·123 = GCY.C.cmp ₑ3 X3 c3 Hv3 mv3 lc3 lm3 cmp3 lcmp3 s123
      L3·123 = lcmp3 s123
      Q3·123 = GCY.C.S₀.∫cmp ₑ3 X3 c3 Hv3 mv3 lc3 lm3 cmp3 lcmp3 s123
      R3·123 = GCY.SY.∫cmp ₑ3 X3 c3 Hv3 mv3 lc3 lm3 cmp3 lcmp3 s123

      ----------------------------------------------------------------
      -- D = (U, U′, T′): chain 3, face 123.

      i0 = (s123 ⊙ᵉ e01) ⊙ᵉ ν₀ ₑ1
      i1 = (s123 ⊙ᵉ e12) ⊙ᵉ ν₀ ₑ1

      μ1 : (a b c : X3 i0) (g : Hv3 i0 b c) (f : Hv3 i0 a b) → _
      μ1 = Face.μ X3 Hv3 mv3 mY3 M₁3·123

      TD = TR.Sp.AtD.AtL.TD k n hn' X' F' φ' t p w θ nIc nIU nIT
      TDD = TR.Sp.AtD.AtL.TDD k n hn' X' F' φ' t p w θ nIc nIU nIT

      -- TD's closure over GCR's closures (μx at U → U′, refl at U′ → T′).
      TDm′ : CCF.T0.TlmT X3 Hv3 mv3 mY3 ι₁3·123 G₁3·123 GY₁3·123 M₁3·123 Y₁3·123 ι₂3·123 G₂3·123 GY₂3·123 M₂3·123 Y₂3·123 TD
      TDm′ a b c {g₁ = g₁} {f₁ = f₁} {g₁₂ = refl} {refl} {g₁₃} {refl} {refl} {f₁₃} refl refl =
        ap (λ q → q ∙ refl) (sym (ap-id (μ1 a b c g₁ f₁)))

      D′ : CCF.T0.Side X3 Hv3 mv3 mY3 ι₁3·123 G₁3·123 GY₁3·123 M₁3·123 Y₁3·123 ι₂3·123 G₂3·123 GY₂3·123 M₂3·123 Y₂3·123
      D′ = TD , TDm′

      d₀D : (a b : X3 i0) (u : Hv3 i0 a b)
          → CCF.T0.uncZ X3 Hv3 mv3 mY3 ι₁3·123 G₁3·123 GY₁3·123 M₁3·123 Y₁3·123 ι₂3·123 G₂3·123 GY₂3·123 M₂3·123 Y₂3·123 TD a b u
              (CCF.cptq X3 Hv3 mv3 mY3 ι₁3·123 G₁3·123 GY₁3·123 M₁3·123 Y₁3·123 ι₂3·123 G₂3·123 GY₂3·123 M₂3·123 Y₂3·123 reflᶠ a b u reflᶠ)
      d₀D a b u = refl

      -- natM along the identity letter map U′ → T′ is refl.
      natM-lin : {b₀ c₀ a₀ : X3 i1} (g : Hv3 i1 b₀ c₀) (f : Hv3 i1 a₀ b₀) (h : Hv3 i1 a₀ c₀)
                 (q : h ≡ mv3 i1 a₀ b₀ c₀ g f)
               → Face.natM X3 Hv3 mv3 mY3 ι₂3·123 G₂3·123 M₂3·123 b₀ g f h q ≡ refl
      natM-lin g f .(mv3 i1 _ _ _ g f) refl = refl

      HD : CCF.At.Gv.HTy X3 Hv3 mv3 mY3 ι₁3·123 G₁3·123 GY₁3·123 M₁3·123 Y₁3·123 ι₂3·123 G₂3·123 GY₂3·123 M₂3·123 Y₂3·123
             GY₃3·123 Y₃3·123 D′ d₀D
      HD a b c g f =
          ψflatI (μ1 a b c g f) refl _ nat
        ∙ ap (λ x → ap (λ q → q ∙ refl) (sym (ap-id (μ1 a b c g f))) ∙ sym x)
             (natM-lin (G₁3·123 g) (G₁3·123 f) (G₁3·123 (mv3 i0 a b c g f)) (μ1 a b c g f))
        ∙ ∙-unitʳ _
        where
          nat = Face.natM X3 Hv3 mv3 mY3 ι₂3·123 G₂3·123 M₂3·123 (ι₁3·123 b) (G₁3·123 g) (G₁3·123 f)
                          (G₁3·123 (mv3 i0 a b c g f)) (μ1 a b c g f)

      -- The closure condition at cmp, lcmp and the stuck ∫cmp's.
      ccD : CCF.At.Gv.CCT X3 Hv3 mv3 mY3 ι₁3·123 G₁3·123 GY₁3·123 M₁3·123 Y₁3·123 ι₂3·123 G₂3·123 GY₂3·123 M₂3·123 Y₂3·123
              GY₃3·123 Y₃3·123 D′ d₀D E3·123 L3·123 Q3·123 R3·123
      ccD = CCF.At.Gv.Pf.ccGen X3 Hv3 mv3 mY3 ι₁3·123 G₁3·123 GY₁3·123 M₁3·123 Y₁3·123 ι₂3·123 G₂3·123 GY₂3·123 M₂3·123 Y₂3·123
              GY₃3·123 Y₃3·123 D′ d₀D HD E3·123 L3·123 Q3·123 R3·123

      ----------------------------------------------------------------
      -- The faces through L: every letter map is the identity at L's
      -- images and every witness refl, so the plain relation
      -- p₁₂ ∙ p₂₃ ≡ p₁₃ closes by refl over GCR's closures and the
      -- closure condition at reflᶠ loops is refl.

      -- (L, c, T): chain 1, face 012.
      Tl1·012 : CCF.T0.TlT X1 Hv1 mv1 mY1 ι₁1·012 G₁1·012 GY₁1·012 M₁1·012 Y₁1·012 ι₂1·012 G₂1·012 GY₂1·012 M₂1·012 Y₂1·012
      Tl1·012 a b u₁ u₂ u₃ p₁₂ p₂₃ p₁₃ = p₁₂ ∙ p₂₃ ≡ p₁₃

      Tlm1·012 : CCF.T0.TlmT X1 Hv1 mv1 mY1 ι₁1·012 G₁1·012 GY₁1·012 M₁1·012 Y₁1·012 ι₂1·012 G₂1·012 GY₂1·012 M₂1·012 Y₂1·012 Tl1·012
      Tlm1·012 a b c {g₁₂ = refl} {refl} {g₁₃} {refl} {refl} {f₁₃} refl refl = refl

      d₀1·012 : (a b : _) (u : _) → CCF.T0.uncZ X1 Hv1 mv1 mY1 ι₁1·012 G₁1·012 GY₁1·012 M₁1·012 Y₁1·012 ι₂1·012 G₂1·012 GY₂1·012 M₂1·012 Y₂1·012 Tl1·012 a b u (CCF.cptq X1 Hv1 mv1 mY1 ι₁1·012 G₁1·012 GY₁1·012 M₁1·012 Y₁1·012 ι₂1·012 G₂1·012 GY₂1·012 M₂1·012 Y₂1·012 reflᶠ a b u reflᶠ)
      d₀1·012 a b u = refl

      dq1·012 : (a b : _) → D23 (Tl1·012 a b)
      dq1·012 a b u₁ u₂ u₃ refl p₁₃ = (p₁₃ , refl) , λ { (r , refl) → refl }

      H1·012 : CCF.At.Gv.HTy X1 Hv1 mv1 mY1 ι₁1·012 G₁1·012 GY₁1·012 M₁1·012 Y₁1·012 ι₂1·012 G₂1·012 GY₂1·012 M₂1·012 Y₂1·012 GY₃1·012 Y₃1·012 (Tl1·012 , Tlm1·012) d₀1·012
      H1·012 a b c g f = refl

      cc1·012 : CCF.At.Gv.CCT X1 Hv1 mv1 mY1 ι₁1·012 G₁1·012 GY₁1·012 M₁1·012 Y₁1·012 ι₂1·012 G₂1·012 GY₂1·012 M₂1·012 Y₂1·012 GY₃1·012 Y₃1·012 (Tl1·012 , Tlm1·012) d₀1·012 E1·012 L1·012 Q1·012 R1·012
      cc1·012 = CCF.At.Gv.Pf.ccGen X1 Hv1 mv1 mY1 ι₁1·012 G₁1·012 GY₁1·012 M₁1·012 Y₁1·012 ι₂1·012 G₂1·012 GY₂1·012 M₂1·012 Y₂1·012 GY₃1·012 Y₃1·012 (Tl1·012 , Tlm1·012) d₀1·012 H1·012 E1·012 L1·012 Q1·012 R1·012

      -- (L, c, T′): chain 1, face 013.
      Tl1·013 : CCF.T0.TlT X1 Hv1 mv1 mY1 ι₁1·013 G₁1·013 GY₁1·013 M₁1·013 Y₁1·013 ι₂1·013 G₂1·013 GY₂1·013 M₂1·013 Y₂1·013
      Tl1·013 a b u₁ u₂ u₃ p₁₂ p₂₃ p₁₃ = p₁₂ ∙ p₂₃ ≡ p₁₃

      Tlm1·013 : CCF.T0.TlmT X1 Hv1 mv1 mY1 ι₁1·013 G₁1·013 GY₁1·013 M₁1·013 Y₁1·013 ι₂1·013 G₂1·013 GY₂1·013 M₂1·013 Y₂1·013 Tl1·013
      Tlm1·013 a b c {g₁₂ = refl} {refl} {g₁₃} {refl} {refl} {f₁₃} refl refl = refl

      d₀1·013 : (a b : _) (u : _) → CCF.T0.uncZ X1 Hv1 mv1 mY1 ι₁1·013 G₁1·013 GY₁1·013 M₁1·013 Y₁1·013 ι₂1·013 G₂1·013 GY₂1·013 M₂1·013 Y₂1·013 Tl1·013 a b u (CCF.cptq X1 Hv1 mv1 mY1 ι₁1·013 G₁1·013 GY₁1·013 M₁1·013 Y₁1·013 ι₂1·013 G₂1·013 GY₂1·013 M₂1·013 Y₂1·013 reflᶠ a b u reflᶠ)
      d₀1·013 a b u = refl

      dq1·013 : (a b : _) → D23 (Tl1·013 a b)
      dq1·013 a b u₁ u₂ u₃ refl p₁₃ = (p₁₃ , refl) , λ { (r , refl) → refl }

      H1·013 : CCF.At.Gv.HTy X1 Hv1 mv1 mY1 ι₁1·013 G₁1·013 GY₁1·013 M₁1·013 Y₁1·013 ι₂1·013 G₂1·013 GY₂1·013 M₂1·013 Y₂1·013 GY₃1·013 Y₃1·013 (Tl1·013 , Tlm1·013) d₀1·013
      H1·013 a b c g f = refl

      cc1·013 : CCF.At.Gv.CCT X1 Hv1 mv1 mY1 ι₁1·013 G₁1·013 GY₁1·013 M₁1·013 Y₁1·013 ι₂1·013 G₂1·013 GY₂1·013 M₂1·013 Y₂1·013 GY₃1·013 Y₃1·013 (Tl1·013 , Tlm1·013) d₀1·013 E1·013 L1·013 Q1·013 R1·013
      cc1·013 = CCF.At.Gv.Pf.ccGen X1 Hv1 mv1 mY1 ι₁1·013 G₁1·013 GY₁1·013 M₁1·013 Y₁1·013 ι₂1·013 G₂1·013 GY₂1·013 M₂1·013 Y₂1·013 GY₃1·013 Y₃1·013 (Tl1·013 , Tlm1·013) d₀1·013 H1·013 E1·013 L1·013 Q1·013 R1·013

      -- (L, T, T′): chain 1, face 023.
      Tl1·023 : CCF.T0.TlT X1 Hv1 mv1 mY1 ι₁1·023 G₁1·023 GY₁1·023 M₁1·023 Y₁1·023 ι₂1·023 G₂1·023 GY₂1·023 M₂1·023 Y₂1·023
      Tl1·023 a b u₁ u₂ u₃ p₁₂ p₂₃ p₁₃ = p₁₂ ∙ p₂₃ ≡ p₁₃

      Tlm1·023 : CCF.T0.TlmT X1 Hv1 mv1 mY1 ι₁1·023 G₁1·023 GY₁1·023 M₁1·023 Y₁1·023 ι₂1·023 G₂1·023 GY₂1·023 M₂1·023 Y₂1·023 Tl1·023
      Tlm1·023 a b c {g₁₂ = refl} {refl} {g₁₃} {refl} {refl} {f₁₃} refl refl = refl

      d₀1·023 : (a b : _) (u : _) → CCF.T0.uncZ X1 Hv1 mv1 mY1 ι₁1·023 G₁1·023 GY₁1·023 M₁1·023 Y₁1·023 ι₂1·023 G₂1·023 GY₂1·023 M₂1·023 Y₂1·023 Tl1·023 a b u (CCF.cptq X1 Hv1 mv1 mY1 ι₁1·023 G₁1·023 GY₁1·023 M₁1·023 Y₁1·023 ι₂1·023 G₂1·023 GY₂1·023 M₂1·023 Y₂1·023 reflᶠ a b u reflᶠ)
      d₀1·023 a b u = refl

      dq1·023 : (a b : _) → D23 (Tl1·023 a b)
      dq1·023 a b u₁ u₂ u₃ refl p₁₃ = (p₁₃ , refl) , λ { (r , refl) → refl }

      H1·023 : CCF.At.Gv.HTy X1 Hv1 mv1 mY1 ι₁1·023 G₁1·023 GY₁1·023 M₁1·023 Y₁1·023 ι₂1·023 G₂1·023 GY₂1·023 M₂1·023 Y₂1·023 GY₃1·023 Y₃1·023 (Tl1·023 , Tlm1·023) d₀1·023
      H1·023 a b c g f = refl

      cc1·023 : CCF.At.Gv.CCT X1 Hv1 mv1 mY1 ι₁1·023 G₁1·023 GY₁1·023 M₁1·023 Y₁1·023 ι₂1·023 G₂1·023 GY₂1·023 M₂1·023 Y₂1·023 GY₃1·023 Y₃1·023 (Tl1·023 , Tlm1·023) d₀1·023 E1·023 L1·023 Q1·023 R1·023
      cc1·023 = CCF.At.Gv.Pf.ccGen X1 Hv1 mv1 mY1 ι₁1·023 G₁1·023 GY₁1·023 M₁1·023 Y₁1·023 ι₂1·023 G₂1·023 GY₂1·023 M₂1·023 Y₂1·023 GY₃1·023 Y₃1·023 (Tl1·023 , Tlm1·023) d₀1·023 H1·023 E1·023 L1·023 Q1·023 R1·023

      toC1·023 : _
      toC1·023 = CCF.At.Gv.Cmp.toC X1 Hv1 mv1 mY1 ι₁1·023 G₁1·023 GY₁1·023 M₁1·023 Y₁1·023 ι₂1·023 G₂1·023 GY₂1·023 M₂1·023 Y₂1·023 GY₃1·023 Y₃1·023 (Tl1·023 , Tlm1·023) d₀1·023 E1·023 L1·023 Q1·023 R1·023 dq1·023 cc1·023

      fromC1·023 : _
      fromC1·023 = CCF.At.Gv.Cmp.fromC X1 Hv1 mv1 mY1 ι₁1·023 G₁1·023 GY₁1·023 M₁1·023 Y₁1·023 ι₂1·023 G₂1·023 GY₂1·023 M₂1·023 Y₂1·023 GY₃1·023 Y₃1·023 (Tl1·023 , Tlm1·023) d₀1·023 E1·023 L1·023 Q1·023 R1·023 dq1·023 cc1·023

      -- (L, U, T): chain 2, face 012.
      Tl2·012 : CCF.T0.TlT X2 Hv2 mv2 mY2 ι₁2·012 G₁2·012 GY₁2·012 M₁2·012 Y₁2·012 ι₂2·012 G₂2·012 GY₂2·012 M₂2·012 Y₂2·012
      Tl2·012 a b u₁ u₂ u₃ p₁₂ p₂₃ p₁₃ = p₁₂ ∙ p₂₃ ≡ p₁₃

      Tlm2·012 : CCF.T0.TlmT X2 Hv2 mv2 mY2 ι₁2·012 G₁2·012 GY₁2·012 M₁2·012 Y₁2·012 ι₂2·012 G₂2·012 GY₂2·012 M₂2·012 Y₂2·012 Tl2·012
      Tlm2·012 a b c {g₁₂ = refl} {refl} {g₁₃} {refl} {refl} {f₁₃} refl refl = refl

      d₀2·012 : (a b : _) (u : _) → CCF.T0.uncZ X2 Hv2 mv2 mY2 ι₁2·012 G₁2·012 GY₁2·012 M₁2·012 Y₁2·012 ι₂2·012 G₂2·012 GY₂2·012 M₂2·012 Y₂2·012 Tl2·012 a b u (CCF.cptq X2 Hv2 mv2 mY2 ι₁2·012 G₁2·012 GY₁2·012 M₁2·012 Y₁2·012 ι₂2·012 G₂2·012 GY₂2·012 M₂2·012 Y₂2·012 reflᶠ a b u reflᶠ)
      d₀2·012 a b u = refl

      dq2·012 : (a b : _) → D23 (Tl2·012 a b)
      dq2·012 a b u₁ u₂ u₃ refl p₁₃ = (p₁₃ , refl) , λ { (r , refl) → refl }

      H2·012 : CCF.At.Gv.HTy X2 Hv2 mv2 mY2 ι₁2·012 G₁2·012 GY₁2·012 M₁2·012 Y₁2·012 ι₂2·012 G₂2·012 GY₂2·012 M₂2·012 Y₂2·012 GY₃2·012 Y₃2·012 (Tl2·012 , Tlm2·012) d₀2·012
      H2·012 a b c g f = refl

      cc2·012 : CCF.At.Gv.CCT X2 Hv2 mv2 mY2 ι₁2·012 G₁2·012 GY₁2·012 M₁2·012 Y₁2·012 ι₂2·012 G₂2·012 GY₂2·012 M₂2·012 Y₂2·012 GY₃2·012 Y₃2·012 (Tl2·012 , Tlm2·012) d₀2·012 E2·012 L2·012 Q2·012 R2·012
      cc2·012 = CCF.At.Gv.Pf.ccGen X2 Hv2 mv2 mY2 ι₁2·012 G₁2·012 GY₁2·012 M₁2·012 Y₁2·012 ι₂2·012 G₂2·012 GY₂2·012 M₂2·012 Y₂2·012 GY₃2·012 Y₃2·012 (Tl2·012 , Tlm2·012) d₀2·012 H2·012 E2·012 L2·012 Q2·012 R2·012

      -- (L, U, T′): chain 2, face 013.
      Tl2·013 : CCF.T0.TlT X2 Hv2 mv2 mY2 ι₁2·013 G₁2·013 GY₁2·013 M₁2·013 Y₁2·013 ι₂2·013 G₂2·013 GY₂2·013 M₂2·013 Y₂2·013
      Tl2·013 a b u₁ u₂ u₃ p₁₂ p₂₃ p₁₃ = p₁₂ ∙ p₂₃ ≡ p₁₃

      Tlm2·013 : CCF.T0.TlmT X2 Hv2 mv2 mY2 ι₁2·013 G₁2·013 GY₁2·013 M₁2·013 Y₁2·013 ι₂2·013 G₂2·013 GY₂2·013 M₂2·013 Y₂2·013 Tl2·013
      Tlm2·013 a b c {g₁₂ = refl} {refl} {g₁₃} {refl} {refl} {f₁₃} refl refl = refl

      d₀2·013 : (a b : _) (u : _) → CCF.T0.uncZ X2 Hv2 mv2 mY2 ι₁2·013 G₁2·013 GY₁2·013 M₁2·013 Y₁2·013 ι₂2·013 G₂2·013 GY₂2·013 M₂2·013 Y₂2·013 Tl2·013 a b u (CCF.cptq X2 Hv2 mv2 mY2 ι₁2·013 G₁2·013 GY₁2·013 M₁2·013 Y₁2·013 ι₂2·013 G₂2·013 GY₂2·013 M₂2·013 Y₂2·013 reflᶠ a b u reflᶠ)
      d₀2·013 a b u = refl

      dq2·013 : (a b : _) → D23 (Tl2·013 a b)
      dq2·013 a b u₁ u₂ u₃ refl p₁₃ = (p₁₃ , refl) , λ { (r , refl) → refl }

      H2·013 : CCF.At.Gv.HTy X2 Hv2 mv2 mY2 ι₁2·013 G₁2·013 GY₁2·013 M₁2·013 Y₁2·013 ι₂2·013 G₂2·013 GY₂2·013 M₂2·013 Y₂2·013 GY₃2·013 Y₃2·013 (Tl2·013 , Tlm2·013) d₀2·013
      H2·013 a b c g f = refl

      cc2·013 : CCF.At.Gv.CCT X2 Hv2 mv2 mY2 ι₁2·013 G₁2·013 GY₁2·013 M₁2·013 Y₁2·013 ι₂2·013 G₂2·013 GY₂2·013 M₂2·013 Y₂2·013 GY₃2·013 Y₃2·013 (Tl2·013 , Tlm2·013) d₀2·013 E2·013 L2·013 Q2·013 R2·013
      cc2·013 = CCF.At.Gv.Pf.ccGen X2 Hv2 mv2 mY2 ι₁2·013 G₁2·013 GY₁2·013 M₁2·013 Y₁2·013 ι₂2·013 G₂2·013 GY₂2·013 M₂2·013 Y₂2·013 GY₃2·013 Y₃2·013 (Tl2·013 , Tlm2·013) d₀2·013 H2·013 E2·013 L2·013 Q2·013 R2·013

      -- (L, T, T′): chain 2, face 023.
      Tl2·023 : CCF.T0.TlT X2 Hv2 mv2 mY2 ι₁2·023 G₁2·023 GY₁2·023 M₁2·023 Y₁2·023 ι₂2·023 G₂2·023 GY₂2·023 M₂2·023 Y₂2·023
      Tl2·023 a b u₁ u₂ u₃ p₁₂ p₂₃ p₁₃ = p₁₂ ∙ p₂₃ ≡ p₁₃

      Tlm2·023 : CCF.T0.TlmT X2 Hv2 mv2 mY2 ι₁2·023 G₁2·023 GY₁2·023 M₁2·023 Y₁2·023 ι₂2·023 G₂2·023 GY₂2·023 M₂2·023 Y₂2·023 Tl2·023
      Tlm2·023 a b c {g₁₂ = refl} {refl} {g₁₃} {refl} {refl} {f₁₃} refl refl = refl

      d₀2·023 : (a b : _) (u : _) → CCF.T0.uncZ X2 Hv2 mv2 mY2 ι₁2·023 G₁2·023 GY₁2·023 M₁2·023 Y₁2·023 ι₂2·023 G₂2·023 GY₂2·023 M₂2·023 Y₂2·023 Tl2·023 a b u (CCF.cptq X2 Hv2 mv2 mY2 ι₁2·023 G₁2·023 GY₁2·023 M₁2·023 Y₁2·023 ι₂2·023 G₂2·023 GY₂2·023 M₂2·023 Y₂2·023 reflᶠ a b u reflᶠ)
      d₀2·023 a b u = refl

      dq2·023 : (a b : _) → D23 (Tl2·023 a b)
      dq2·023 a b u₁ u₂ u₃ refl p₁₃ = (p₁₃ , refl) , λ { (r , refl) → refl }

      H2·023 : CCF.At.Gv.HTy X2 Hv2 mv2 mY2 ι₁2·023 G₁2·023 GY₁2·023 M₁2·023 Y₁2·023 ι₂2·023 G₂2·023 GY₂2·023 M₂2·023 Y₂2·023 GY₃2·023 Y₃2·023 (Tl2·023 , Tlm2·023) d₀2·023
      H2·023 a b c g f = refl

      cc2·023 : CCF.At.Gv.CCT X2 Hv2 mv2 mY2 ι₁2·023 G₁2·023 GY₁2·023 M₁2·023 Y₁2·023 ι₂2·023 G₂2·023 GY₂2·023 M₂2·023 Y₂2·023 GY₃2·023 Y₃2·023 (Tl2·023 , Tlm2·023) d₀2·023 E2·023 L2·023 Q2·023 R2·023
      cc2·023 = CCF.At.Gv.Pf.ccGen X2 Hv2 mv2 mY2 ι₁2·023 G₁2·023 GY₁2·023 M₁2·023 Y₁2·023 ι₂2·023 G₂2·023 GY₂2·023 M₂2·023 Y₂2·023 GY₃2·023 Y₃2·023 (Tl2·023 , Tlm2·023) d₀2·023 H2·023 E2·023 L2·023 Q2·023 R2·023

      toC2·023 : _
      toC2·023 = CCF.At.Gv.Cmp.toC X2 Hv2 mv2 mY2 ι₁2·023 G₁2·023 GY₁2·023 M₁2·023 Y₁2·023 ι₂2·023 G₂2·023 GY₂2·023 M₂2·023 Y₂2·023 GY₃2·023 Y₃2·023 (Tl2·023 , Tlm2·023) d₀2·023 E2·023 L2·023 Q2·023 R2·023 dq2·023 cc2·023

      fromC2·023 : _
      fromC2·023 = CCF.At.Gv.Cmp.fromC X2 Hv2 mv2 mY2 ι₁2·023 G₁2·023 GY₁2·023 M₁2·023 Y₁2·023 ι₂2·023 G₂2·023 GY₂2·023 M₂2·023 Y₂2·023 GY₃2·023 Y₃2·023 (Tl2·023 , Tlm2·023) d₀2·023 E2·023 L2·023 Q2·023 R2·023 dq2·023 cc2·023

      -- (L, U, U′): chain 3, face 012.
      Tl3·012 : CCF.T0.TlT X3 Hv3 mv3 mY3 ι₁3·012 G₁3·012 GY₁3·012 M₁3·012 Y₁3·012 ι₂3·012 G₂3·012 GY₂3·012 M₂3·012 Y₂3·012
      Tl3·012 a b u₁ u₂ u₃ p₁₂ p₂₃ p₁₃ = p₁₂ ∙ p₂₃ ≡ p₁₃

      Tlm3·012 : CCF.T0.TlmT X3 Hv3 mv3 mY3 ι₁3·012 G₁3·012 GY₁3·012 M₁3·012 Y₁3·012 ι₂3·012 G₂3·012 GY₂3·012 M₂3·012 Y₂3·012 Tl3·012
      Tlm3·012 a b c {g₁₂ = refl} {refl} {g₁₃} {refl} {refl} {f₁₃} refl refl = refl

      d₀3·012 : (a b : _) (u : _) → CCF.T0.uncZ X3 Hv3 mv3 mY3 ι₁3·012 G₁3·012 GY₁3·012 M₁3·012 Y₁3·012 ι₂3·012 G₂3·012 GY₂3·012 M₂3·012 Y₂3·012 Tl3·012 a b u (CCF.cptq X3 Hv3 mv3 mY3 ι₁3·012 G₁3·012 GY₁3·012 M₁3·012 Y₁3·012 ι₂3·012 G₂3·012 GY₂3·012 M₂3·012 Y₂3·012 reflᶠ a b u reflᶠ)
      d₀3·012 a b u = refl

      dq3·012 : (a b : _) → D23 (Tl3·012 a b)
      dq3·012 a b u₁ u₂ u₃ refl p₁₃ = (p₁₃ , refl) , λ { (r , refl) → refl }

      H3·012 : CCF.At.Gv.HTy X3 Hv3 mv3 mY3 ι₁3·012 G₁3·012 GY₁3·012 M₁3·012 Y₁3·012 ι₂3·012 G₂3·012 GY₂3·012 M₂3·012 Y₂3·012 GY₃3·012 Y₃3·012 (Tl3·012 , Tlm3·012) d₀3·012
      H3·012 a b c g f = refl

      cc3·012 : CCF.At.Gv.CCT X3 Hv3 mv3 mY3 ι₁3·012 G₁3·012 GY₁3·012 M₁3·012 Y₁3·012 ι₂3·012 G₂3·012 GY₂3·012 M₂3·012 Y₂3·012 GY₃3·012 Y₃3·012 (Tl3·012 , Tlm3·012) d₀3·012 E3·012 L3·012 Q3·012 R3·012
      cc3·012 = CCF.At.Gv.Pf.ccGen X3 Hv3 mv3 mY3 ι₁3·012 G₁3·012 GY₁3·012 M₁3·012 Y₁3·012 ι₂3·012 G₂3·012 GY₂3·012 M₂3·012 Y₂3·012 GY₃3·012 Y₃3·012 (Tl3·012 , Tlm3·012) d₀3·012 H3·012 E3·012 L3·012 Q3·012 R3·012

      -- (L, U, T′): chain 3, face 013.
      Tl3·013 : CCF.T0.TlT X3 Hv3 mv3 mY3 ι₁3·013 G₁3·013 GY₁3·013 M₁3·013 Y₁3·013 ι₂3·013 G₂3·013 GY₂3·013 M₂3·013 Y₂3·013
      Tl3·013 a b u₁ u₂ u₃ p₁₂ p₂₃ p₁₃ = p₁₂ ∙ p₂₃ ≡ p₁₃

      Tlm3·013 : CCF.T0.TlmT X3 Hv3 mv3 mY3 ι₁3·013 G₁3·013 GY₁3·013 M₁3·013 Y₁3·013 ι₂3·013 G₂3·013 GY₂3·013 M₂3·013 Y₂3·013 Tl3·013
      Tlm3·013 a b c {g₁₂ = refl} {refl} {g₁₃} {refl} {refl} {f₁₃} refl refl = refl

      d₀3·013 : (a b : _) (u : _) → CCF.T0.uncZ X3 Hv3 mv3 mY3 ι₁3·013 G₁3·013 GY₁3·013 M₁3·013 Y₁3·013 ι₂3·013 G₂3·013 GY₂3·013 M₂3·013 Y₂3·013 Tl3·013 a b u (CCF.cptq X3 Hv3 mv3 mY3 ι₁3·013 G₁3·013 GY₁3·013 M₁3·013 Y₁3·013 ι₂3·013 G₂3·013 GY₂3·013 M₂3·013 Y₂3·013 reflᶠ a b u reflᶠ)
      d₀3·013 a b u = refl

      dq3·013 : (a b : _) → D23 (Tl3·013 a b)
      dq3·013 a b u₁ u₂ u₃ refl p₁₃ = (p₁₃ , refl) , λ { (r , refl) → refl }

      H3·013 : CCF.At.Gv.HTy X3 Hv3 mv3 mY3 ι₁3·013 G₁3·013 GY₁3·013 M₁3·013 Y₁3·013 ι₂3·013 G₂3·013 GY₂3·013 M₂3·013 Y₂3·013 GY₃3·013 Y₃3·013 (Tl3·013 , Tlm3·013) d₀3·013
      H3·013 a b c g f = refl

      cc3·013 : CCF.At.Gv.CCT X3 Hv3 mv3 mY3 ι₁3·013 G₁3·013 GY₁3·013 M₁3·013 Y₁3·013 ι₂3·013 G₂3·013 GY₂3·013 M₂3·013 Y₂3·013 GY₃3·013 Y₃3·013 (Tl3·013 , Tlm3·013) d₀3·013 E3·013 L3·013 Q3·013 R3·013
      cc3·013 = CCF.At.Gv.Pf.ccGen X3 Hv3 mv3 mY3 ι₁3·013 G₁3·013 GY₁3·013 M₁3·013 Y₁3·013 ι₂3·013 G₂3·013 GY₂3·013 M₂3·013 Y₂3·013 GY₃3·013 Y₃3·013 (Tl3·013 , Tlm3·013) d₀3·013 H3·013 E3·013 L3·013 Q3·013 R3·013

      -- (L, U′, T′): chain 3, face 023.
      Tl3·023 : CCF.T0.TlT X3 Hv3 mv3 mY3 ι₁3·023 G₁3·023 GY₁3·023 M₁3·023 Y₁3·023 ι₂3·023 G₂3·023 GY₂3·023 M₂3·023 Y₂3·023
      Tl3·023 a b u₁ u₂ u₃ p₁₂ p₂₃ p₁₃ = p₁₂ ∙ p₂₃ ≡ p₁₃

      Tlm3·023 : CCF.T0.TlmT X3 Hv3 mv3 mY3 ι₁3·023 G₁3·023 GY₁3·023 M₁3·023 Y₁3·023 ι₂3·023 G₂3·023 GY₂3·023 M₂3·023 Y₂3·023 Tl3·023
      Tlm3·023 a b c {g₁₂ = refl} {refl} {g₁₃} {refl} {refl} {f₁₃} refl refl = refl

      d₀3·023 : (a b : _) (u : _) → CCF.T0.uncZ X3 Hv3 mv3 mY3 ι₁3·023 G₁3·023 GY₁3·023 M₁3·023 Y₁3·023 ι₂3·023 G₂3·023 GY₂3·023 M₂3·023 Y₂3·023 Tl3·023 a b u (CCF.cptq X3 Hv3 mv3 mY3 ι₁3·023 G₁3·023 GY₁3·023 M₁3·023 Y₁3·023 ι₂3·023 G₂3·023 GY₂3·023 M₂3·023 Y₂3·023 reflᶠ a b u reflᶠ)
      d₀3·023 a b u = refl

      dq3·023 : (a b : _) → D23 (Tl3·023 a b)
      dq3·023 a b u₁ u₂ u₃ refl p₁₃ = (p₁₃ , refl) , λ { (r , refl) → refl }

      H3·023 : CCF.At.Gv.HTy X3 Hv3 mv3 mY3 ι₁3·023 G₁3·023 GY₁3·023 M₁3·023 Y₁3·023 ι₂3·023 G₂3·023 GY₂3·023 M₂3·023 Y₂3·023 GY₃3·023 Y₃3·023 (Tl3·023 , Tlm3·023) d₀3·023
      H3·023 a b c g f = refl

      cc3·023 : CCF.At.Gv.CCT X3 Hv3 mv3 mY3 ι₁3·023 G₁3·023 GY₁3·023 M₁3·023 Y₁3·023 ι₂3·023 G₂3·023 GY₂3·023 M₂3·023 Y₂3·023 GY₃3·023 Y₃3·023 (Tl3·023 , Tlm3·023) d₀3·023 E3·023 L3·023 Q3·023 R3·023
      cc3·023 = CCF.At.Gv.Pf.ccGen X3 Hv3 mv3 mY3 ι₁3·023 G₁3·023 GY₁3·023 M₁3·023 Y₁3·023 ι₂3·023 G₂3·023 GY₂3·023 M₂3·023 Y₂3·023 GY₃3·023 Y₃3·023 (Tl3·023 , Tlm3·023) d₀3·023 H3·023 E3·023 L3·023 Q3·023 R3·023
