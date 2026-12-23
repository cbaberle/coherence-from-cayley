{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- At each edge of the three chains, the naturality data supplied by the
-- earlier folders agree pointwise with the graph data that the simplicial
-- model uses.
--
-- These edge data are defined once for each edge, and every triangle through
-- the edge uses the same ones: paths built from separately proved
-- comparisons would not be convertible.  The edges covered here are those at
-- which the model uses the graph of the chain's own map.
--
--   gS·e, gSm·e   the given package at an edge e (Setup.Vertices,
--                 Setup.Triangles);
--   ι·e, G·e      the chain's object and letter maps there;
--   pS·e, pSm·e   the chain's graph package there (Gr.GrR, Gr.GrClo at the
--                 chain's witnesses Face.μ (Mρ d));
--   R·e, C·e      the edge data: the relations agree on the nose (refl; by
--                 cases on objects at cT′ and UT′, whose moved packages
--                 differ for variable objects), the closures at refl
--                 witnesses (J on both witnesses, then refl, or μ-apid at
--                 UT′D, where the chain's composite closure is ap id
--                 μx ∙ refl);
--   e·e           GivenTriangles.Step01.Edge.ePath of (R·e, C·e).
--
-- The edges:
--
--   chain 1 (L, c, T, T′):   Lc, cT, TT′·1, LT·1, cT′;
--   chain 2 (L, U, T, T′):   LU·2, UT, TT′·2, LT·2, UT′;
--   chain 3 (L, U, U′, T′):  LU·3, UU′, U′T′, UT′D (D's composite U → T′),
--                            LU′ (given: SecondPeel.BigConeGlue's XB).
--
-- The edges (T, T′), (L, T), and (L, U) lie in two chains each.  There the
-- two chains' relations are convertible, but their closures are not, since
-- the witness families are transports along the vertices of different
-- chains.  So the data are given for each chain separately (·1, ·2, ·3).
--
-- The edges that are only ever a face's composite (the 03 edges, and the 02
-- edge of the 012 faces) carry per-face data, moved along that triangle's
-- cmp (Step04, Step06).
------------------------------------------------------------------------

module Cayley.Comparison.Cube.GivenTriangles.Step02 where

open import Cayley.Foundations.Prelude
open import Cayley.Instances.SemiSimplicialTypes using (_<_ ; fzero ; fsuc ; Δ₊)
open import Cayley.Comparison.CayleySide.TruncatedData using (Ob)
open import Cayley.Correctness.Translation.Words using () renaming (ℕᵉ to ℕʷ)
open import Cayley.Comparison.DependentSide.Tower using (suc)
import Cayley.Comparison.CayleySide.TruncatedTypes as SL
import Cayley.Recursion.Step as RCo
import Cayley.Comparison.Assembly.ConePeeling as ConePeeling
import Cayley.Comparison.Assembly.ConeGraphs as ConeGraphs
open import Cayley.Comparison.Assembly.PeelingInstance using (module Models)
open import Cayley.Comparison.Model.Nerve.Base using (ν₁')
open import Cayley.Comparison.Model.Letters.Base using (ₑ3)
open import Cayley.Comparison.Model.Letters.Graphs.Step02 using (module Face)
open import Cayley.Comparison.Model.Letters.Graphs.Step03 using (module GCY)
import Cayley.Comparison.Cube.Setup.Chains as CH
import Cayley.Comparison.Cube.Setup.Vertices as BC
import Cayley.Comparison.Cube.Setup.Triangles as TR
import Cayley.Comparison.Naturality.SecondPeel.BigConeGlue as SqH
open import Cayley.Comparison.Model.Letters.Graphs.Step01 using (module Gr)
open import Cayley.Comparison.Cube.Setup.GraphPackages using (module Pk)
open import Cayley.Comparison.Cube.GivenTriangles.Step01 using (module Edge)

-- D's composite closure at refl witnesses: μ against ap id μ ∙ refl.
μ-apid : {A : Set} {x y : A} (m : x ≡ y) → m ≡ ap (λ u → u) m ∙ refl
μ-apid refl = refl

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

      ----------------------------------------------------------------
      -- The vertices' letters and the maps (Setup.Triangles's names).

      HL = TR.Sp.AtD.AtL.HL k n hn' X' F' φ' t p w θ nIc nIU nIT
      mL = TR.Sp.AtD.AtL.mL k n hn' X' F' φ' t p w θ nIc nIU nIT
      Hc = TR.Sp.AtD.AtL.Hc k n hn' X' F' φ' t p w θ nIc nIU nIT
      mc = TR.Sp.AtD.AtL.mc k n hn' X' F' φ' t p w θ nIc nIU nIT
      HU = TR.Sp.AtD.AtL.HU k n hn' X' F' φ' t p w θ nIc nIU nIT
      mU = TR.Sp.AtD.AtL.mU k n hn' X' F' φ' t p w θ nIc nIU nIT
      HU' = TR.Sp.AtD.AtL.HU' k n hn' X' F' φ' t p w θ nIc nIU nIT
      mU' = TR.Sp.AtD.AtL.mU' k n hn' X' F' φ' t p w θ nIc nIU nIT
      HT = TR.Sp.AtD.AtL.HT k n hn' X' F' φ' t p w θ nIc nIU nIT
      mT = TR.Sp.AtD.AtL.mT k n hn' X' F' φ' t p w θ nIc nIU nIT
      HT' = TR.Sp.AtD.AtL.HT' k n hn' X' F' φ' t p w θ nIc nIU nIT
      mT' = TR.Sp.AtD.AtL.mT' k n hn' X' F' φ' t p w θ nIc nIU nIT
      ιLc = TR.Sp.AtD.AtL.ιLc k n hn' X' F' φ' t p w θ nIc nIU nIT
      ιLU = TR.Sp.AtD.AtL.ιLU k n hn' X' F' φ' t p w θ nIc nIU nIT
      ιcT = TR.Sp.AtD.AtL.ιcT k n hn' X' F' φ' t p w θ nIc nIU nIT
      ιUT = TR.Sp.AtD.AtL.ιUT k n hn' X' F' φ' t p w θ nIc nIU nIT
      ιx = TR.Sp.AtD.AtL.ιx k n hn' X' F' φ' t p w θ nIc nIU nIT
      ιU'T' = TR.Sp.AtD.AtL.ιU'T' k n hn' X' F' φ' t p w θ nIc nIU nIT
      ιθ = TR.Sp.AtD.AtL.ιθ k n hn' X' F' φ' t p w θ nIc nIU nIT
      ιcT' = TR.Sp.AtD.AtL.ιcT' k n hn' X' F' φ' t p w θ nIc nIU nIT
      ιUT' = TR.Sp.AtD.AtL.ιUT' k n hn' X' F' φ' t p w θ nIc nIU nIT
      ιLT = TR.Sp.AtD.AtL.ιLT k n hn' X' F' φ' t p w θ nIc nIU nIT

      ----------------------------------------------------------------
      -- The chains (Setup.Chains).

      X1 = CH.Sp.AtD.AtL.X₁ k n hn' X' F' φ' t p w θ nIc nIU nIT
      c1 = CH.Sp.AtD.AtL.c₁ k n hn' X' F' φ' t p w θ nIc nIU nIT
      Hv1 = CH.Sp.AtD.AtL.Hv₁ k n hn' X' F' φ' t p w θ nIc nIU nIT
      mv1 = CH.Sp.AtD.AtL.mv₁ k n hn' X' F' φ' t p w θ nIc nIU nIT
      lc1 = CH.Sp.AtD.AtL.lc₁ k n hn' X' F' φ' t p w θ nIc nIU nIT
      lm1 = CH.Sp.AtD.AtL.lm₁ k n hn' X' F' φ' t p w θ nIc nIU nIT
      cmp1 = CH.Sp.AtD.AtL.cmp₁ k n hn' X' F' φ' t p w θ nIc nIU nIT
      lcmp1 = CH.Sp.AtD.AtL.lcmp₁ k n hn' X' F' φ' t p w θ nIc nIU nIT
      mY1 = GCY.mvY ₑ3 X1 c1 Hv1 mv1 lc1 lm1 cmp1 lcmp1

      X2 = CH.Sp.AtD.AtL.X₂ k n hn' X' F' φ' t p w θ nIc nIU nIT
      c2 = CH.Sp.AtD.AtL.c₂ k n hn' X' F' φ' t p w θ nIc nIU nIT
      Hv2 = CH.Sp.AtD.AtL.Hv₂ k n hn' X' F' φ' t p w θ nIc nIU nIT
      mv2 = CH.Sp.AtD.AtL.mv₂ k n hn' X' F' φ' t p w θ nIc nIU nIT
      lc2 = CH.Sp.AtD.AtL.lc₂ k n hn' X' F' φ' t p w θ nIc nIU nIT
      lm2 = CH.Sp.AtD.AtL.lm₂ k n hn' X' F' φ' t p w θ nIc nIU nIT
      cmp2 = CH.Sp.AtD.AtL.cmp₂ k n hn' X' F' φ' t p w θ nIc nIU nIT
      lcmp2 = CH.Sp.AtD.AtL.lcmp₂ k n hn' X' F' φ' t p w θ nIc nIU nIT
      mY2 = GCY.mvY ₑ3 X2 c2 Hv2 mv2 lc2 lm2 cmp2 lcmp2

      X3 = CH.Sp.AtD.AtL.X₃ k n hn' X' F' φ' t p w θ nIc nIU nIT
      c3 = CH.Sp.AtD.AtL.c₃ k n hn' X' F' φ' t p w θ nIc nIU nIT
      Hv3 = CH.Sp.AtD.AtL.Hv₃ k n hn' X' F' φ' t p w θ nIc nIU nIT
      mv3 = CH.Sp.AtD.AtL.mv₃ k n hn' X' F' φ' t p w θ nIc nIU nIT
      lc3 = CH.Sp.AtD.AtL.lc₃ k n hn' X' F' φ' t p w θ nIc nIU nIT
      lm3 = CH.Sp.AtD.AtL.lm₃ k n hn' X' F' φ' t p w θ nIc nIU nIT
      cmp3 = CH.Sp.AtD.AtL.cmp₃ k n hn' X' F' φ' t p w θ nIc nIU nIT
      lcmp3 = CH.Sp.AtD.AtL.lcmp₃ k n hn' X' F' φ' t p w θ nIc nIU nIT
      mY3 = GCY.mvY ₑ3 X3 c3 Hv3 mv3 lc3 lm3 cmp3 lcmp3

      ----------------------------------------------------------------
      -- (L, c): chains 1, edge 01.

      gS·Lc = BC.Sp.AtD.AtL.SLc k n hn' X' F' φ' t p w θ nIc nIU nIT
      gSm·Lc = BC.Sp.AtD.AtL.SmLc k n hn' X' F' φ' t p w θ nIc nIU nIT
      ι·Lc = GCY.C.g ₑ3 X1 c1 Hv1 mv1 lc1 lm1 cmp1 lcmp1 CH.d01 ν₁'
      G·Lc = GCY.G ₑ3 X1 c1 Hv1 mv1 lc1 lm1 cmp1 lcmp1 CH.d01 ν₁'
      pS·Lc = Gr.GrR X1 Hv1 mv1 ι·Lc G·Lc
      pSm·Lc = Gr.GrClo X1 Hv1 mv1 ι·Lc G·Lc (Face.μ X1 Hv1 mv1 mY1 (GCY.Mρ ₑ3 X1 c1 Hv1 mv1 lc1 lm1 cmp1 lcmp1 CH.d01))

      R·Lc : Pk.RelEq HL Hc mL mc ιLc gS·Lc pS·Lc
      R·Lc a b u u' = refl

      C·Lc : Pk.CloEq HL Hc mL mc ιLc gS·Lc pS·Lc R·Lc gSm·Lc pSm·Lc
      C·Lc a b c refl refl = refl

      e·Lc : _≡_ {A = Pk.Pkg HL Hc mL mc ιLc} (gS·Lc , gSm·Lc) (pS·Lc , pSm·Lc)
      e·Lc = Edge.ePath HL Hc mL mc ιLc gS·Lc gSm·Lc pS·Lc pSm·Lc R·Lc C·Lc

      ----------------------------------------------------------------
      -- (c, T): chain 1, edge 12.

      gS·cT = TR.Sp.AtD.AtL.ScT k n hn' X' F' φ' t p w θ nIc nIU nIT
      gSm·cT = TR.Sp.AtD.AtL.SmcT k n hn' X' F' φ' t p w θ nIc nIU nIT
      ι·cT = GCY.C.g ₑ3 X1 c1 Hv1 mv1 lc1 lm1 cmp1 lcmp1 CH.d12 ν₁'
      G·cT = GCY.G ₑ3 X1 c1 Hv1 mv1 lc1 lm1 cmp1 lcmp1 CH.d12 ν₁'
      pS·cT = Gr.GrR X1 Hv1 mv1 ι·cT G·cT
      pSm·cT = Gr.GrClo X1 Hv1 mv1 ι·cT G·cT (Face.μ X1 Hv1 mv1 mY1 (GCY.Mρ ₑ3 X1 c1 Hv1 mv1 lc1 lm1 cmp1 lcmp1 CH.d12))

      R·cT : Pk.RelEq Hc HT mc mT ιcT gS·cT pS·cT
      R·cT a b u u' = refl

      C·cT : Pk.CloEq Hc HT mc mT ιcT gS·cT pS·cT R·cT gSm·cT pSm·cT
      C·cT a b c refl refl = refl

      e·cT : _≡_ {A = Pk.Pkg Hc HT mc mT ιcT} (gS·cT , gSm·cT) (pS·cT , pSm·cT)
      e·cT = Edge.ePath Hc HT mc mT ιcT gS·cT gSm·cT pS·cT pSm·cT R·cT C·cT

      ----------------------------------------------------------------
      -- (T, T′): chain 1, edge 23.

      gS·TT′·1 = TR.Sp.AtD.AtL.Sθ k n hn' X' F' φ' t p w θ nIc nIU nIT
      gSm·TT′·1 = TR.Sp.AtD.AtL.Smθ k n hn' X' F' φ' t p w θ nIc nIU nIT
      ι·TT′·1 = GCY.C.g ₑ3 X1 c1 Hv1 mv1 lc1 lm1 cmp1 lcmp1 CH.d23 ν₁'
      G·TT′·1 = GCY.G ₑ3 X1 c1 Hv1 mv1 lc1 lm1 cmp1 lcmp1 CH.d23 ν₁'
      pS·TT′·1 = Gr.GrR X1 Hv1 mv1 ι·TT′·1 G·TT′·1
      pSm·TT′·1 = Gr.GrClo X1 Hv1 mv1 ι·TT′·1 G·TT′·1 (Face.μ X1 Hv1 mv1 mY1 (GCY.Mρ ₑ3 X1 c1 Hv1 mv1 lc1 lm1 cmp1 lcmp1 CH.d23))

      R·TT′·1 : Pk.RelEq HT HT' mT mT' ιθ gS·TT′·1 pS·TT′·1
      R·TT′·1 a b u u' = refl

      C·TT′·1 : Pk.CloEq HT HT' mT mT' ιθ gS·TT′·1 pS·TT′·1 R·TT′·1 gSm·TT′·1 pSm·TT′·1
      C·TT′·1 a b c refl refl = refl

      e·TT′·1 : _≡_ {A = Pk.Pkg HT HT' mT mT' ιθ} (gS·TT′·1 , gSm·TT′·1) (pS·TT′·1 , pSm·TT′·1)
      e·TT′·1 = Edge.ePath HT HT' mT mT' ιθ gS·TT′·1 gSm·TT′·1 pS·TT′·1 pSm·TT′·1 R·TT′·1 C·TT′·1

      ----------------------------------------------------------------
      -- (L, T): chain 1, edge 02.

      gS·LT·1 = TR.Sp.AtD.AtL.SLT k n hn' X' F' φ' t p w θ nIc nIU nIT
      gSm·LT·1 = TR.Sp.AtD.AtL.SmLT k n hn' X' F' φ' t p w θ nIc nIU nIT
      ι·LT·1 = GCY.C.g ₑ3 X1 c1 Hv1 mv1 lc1 lm1 cmp1 lcmp1 CH.d02 ν₁'
      G·LT·1 = GCY.G ₑ3 X1 c1 Hv1 mv1 lc1 lm1 cmp1 lcmp1 CH.d02 ν₁'
      pS·LT·1 = Gr.GrR X1 Hv1 mv1 ι·LT·1 G·LT·1
      pSm·LT·1 = Gr.GrClo X1 Hv1 mv1 ι·LT·1 G·LT·1 (Face.μ X1 Hv1 mv1 mY1 (GCY.Mρ ₑ3 X1 c1 Hv1 mv1 lc1 lm1 cmp1 lcmp1 CH.d02))

      R·LT·1 : Pk.RelEq HL HT mL mT ιLT gS·LT·1 pS·LT·1
      R·LT·1 a b u u' = refl

      C·LT·1 : Pk.CloEq HL HT mL mT ιLT gS·LT·1 pS·LT·1 R·LT·1 gSm·LT·1 pSm·LT·1
      C·LT·1 a b c refl refl = refl

      e·LT·1 : _≡_ {A = Pk.Pkg HL HT mL mT ιLT} (gS·LT·1 , gSm·LT·1) (pS·LT·1 , pSm·LT·1)
      e·LT·1 = Edge.ePath HL HT mL mT ιLT gS·LT·1 gSm·LT·1 pS·LT·1 pSm·LT·1 R·LT·1 C·LT·1

      ----------------------------------------------------------------
      -- (c, T′): chain 1, edge 13.

      gS·cT′ = TR.Sp.AtD.AtL.Sc k n hn' X' F' φ' t p w θ nIc nIU nIT
      gSm·cT′ = TR.Sp.AtD.AtL.Smc k n hn' X' F' φ' t p w θ nIc nIU nIT
      ι·cT′ = GCY.C.g ₑ3 X1 c1 Hv1 mv1 lc1 lm1 cmp1 lcmp1 CH.d13 ν₁'
      G·cT′ = GCY.G ₑ3 X1 c1 Hv1 mv1 lc1 lm1 cmp1 lcmp1 CH.d13 ν₁'
      pS·cT′ = Gr.GrR X1 Hv1 mv1 ι·cT′ G·cT′
      pSm·cT′ = Gr.GrClo X1 Hv1 mv1 ι·cT′ G·cT′ (Face.μ X1 Hv1 mv1 mY1 (GCY.Mρ ₑ3 X1 c1 Hv1 mv1 lc1 lm1 cmp1 lcmp1 CH.d13))

      R·cT′ : Pk.RelEq Hc HT' mc mT' ιcT' gS·cT′ pS·cT′
      R·cT′ (fzero , w₁)  (fzero , w₂)  u u' = ⊥-elim (nIc fzero (fst u))
      R·cT′ (fzero , w₁)  (fsuc b , w₂) u u' = refl
      R·cT′ (fsuc a , w₁) (fzero , w₂)  u u' = ⊥-elim (nIc (fsuc a) (fst u))
      R·cT′ (fsuc a , w₁) (fsuc b , w₂) u u' = refl

      C·cT′ : Pk.CloEq Hc HT' mc mT' ιcT' gS·cT′ pS·cT′ R·cT′ gSm·cT′ pSm·cT′
      C·cT′ a b (fzero , w₃) {g'} s₁ s₂ = ⊥-elim (nIc (fst b) (fst g'))
      C·cT′ a (fzero , w₂) (fsuc c , w₃) {f' = f'} s₁ s₂ = ⊥-elim (nIc (fst a) (fst f'))
      C·cT′ (fzero , w₁)  (fsuc b , w₂) (fsuc c , w₃) refl refl = refl
      C·cT′ (fsuc a , w₁) (fsuc b , w₂) (fsuc c , w₃) refl refl = refl

      e·cT′ : _≡_ {A = Pk.Pkg Hc HT' mc mT' ιcT'} (gS·cT′ , gSm·cT′) (pS·cT′ , pSm·cT′)
      e·cT′ = Edge.ePath Hc HT' mc mT' ιcT' gS·cT′ gSm·cT′ pS·cT′ pSm·cT′ R·cT′ C·cT′

      ----------------------------------------------------------------
      -- (L, U): chain 2, edge 01.

      gS·LU·2 = TR.Sp.AtD.AtL.SLU k n hn' X' F' φ' t p w θ nIc nIU nIT
      gSm·LU·2 = TR.Sp.AtD.AtL.SmLU k n hn' X' F' φ' t p w θ nIc nIU nIT
      ι·LU·2 = GCY.C.g ₑ3 X2 c2 Hv2 mv2 lc2 lm2 cmp2 lcmp2 CH.d01 ν₁'
      G·LU·2 = GCY.G ₑ3 X2 c2 Hv2 mv2 lc2 lm2 cmp2 lcmp2 CH.d01 ν₁'
      pS·LU·2 = Gr.GrR X2 Hv2 mv2 ι·LU·2 G·LU·2
      pSm·LU·2 = Gr.GrClo X2 Hv2 mv2 ι·LU·2 G·LU·2 (Face.μ X2 Hv2 mv2 mY2 (GCY.Mρ ₑ3 X2 c2 Hv2 mv2 lc2 lm2 cmp2 lcmp2 CH.d01))

      R·LU·2 : Pk.RelEq HL HU mL mU ιLU gS·LU·2 pS·LU·2
      R·LU·2 a b u u' = refl

      C·LU·2 : Pk.CloEq HL HU mL mU ιLU gS·LU·2 pS·LU·2 R·LU·2 gSm·LU·2 pSm·LU·2
      C·LU·2 a b c refl refl = refl

      e·LU·2 : _≡_ {A = Pk.Pkg HL HU mL mU ιLU} (gS·LU·2 , gSm·LU·2) (pS·LU·2 , pSm·LU·2)
      e·LU·2 = Edge.ePath HL HU mL mU ιLU gS·LU·2 gSm·LU·2 pS·LU·2 pSm·LU·2 R·LU·2 C·LU·2

      ----------------------------------------------------------------
      -- (T, T′): chain 2, edge 23.

      gS·TT′·2 = TR.Sp.AtD.AtL.Sθ k n hn' X' F' φ' t p w θ nIc nIU nIT
      gSm·TT′·2 = TR.Sp.AtD.AtL.Smθ k n hn' X' F' φ' t p w θ nIc nIU nIT
      ι·TT′·2 = GCY.C.g ₑ3 X2 c2 Hv2 mv2 lc2 lm2 cmp2 lcmp2 CH.d23 ν₁'
      G·TT′·2 = GCY.G ₑ3 X2 c2 Hv2 mv2 lc2 lm2 cmp2 lcmp2 CH.d23 ν₁'
      pS·TT′·2 = Gr.GrR X2 Hv2 mv2 ι·TT′·2 G·TT′·2
      pSm·TT′·2 = Gr.GrClo X2 Hv2 mv2 ι·TT′·2 G·TT′·2 (Face.μ X2 Hv2 mv2 mY2 (GCY.Mρ ₑ3 X2 c2 Hv2 mv2 lc2 lm2 cmp2 lcmp2 CH.d23))

      R·TT′·2 : Pk.RelEq HT HT' mT mT' ιθ gS·TT′·2 pS·TT′·2
      R·TT′·2 a b u u' = refl

      C·TT′·2 : Pk.CloEq HT HT' mT mT' ιθ gS·TT′·2 pS·TT′·2 R·TT′·2 gSm·TT′·2 pSm·TT′·2
      C·TT′·2 a b c refl refl = refl

      e·TT′·2 : _≡_ {A = Pk.Pkg HT HT' mT mT' ιθ} (gS·TT′·2 , gSm·TT′·2) (pS·TT′·2 , pSm·TT′·2)
      e·TT′·2 = Edge.ePath HT HT' mT mT' ιθ gS·TT′·2 gSm·TT′·2 pS·TT′·2 pSm·TT′·2 R·TT′·2 C·TT′·2

      ----------------------------------------------------------------
      -- (L, T): chain 2, edge 02.

      gS·LT·2 = TR.Sp.AtD.AtL.SLT k n hn' X' F' φ' t p w θ nIc nIU nIT
      gSm·LT·2 = TR.Sp.AtD.AtL.SmLT k n hn' X' F' φ' t p w θ nIc nIU nIT
      ι·LT·2 = GCY.C.g ₑ3 X2 c2 Hv2 mv2 lc2 lm2 cmp2 lcmp2 CH.d02 ν₁'
      G·LT·2 = GCY.G ₑ3 X2 c2 Hv2 mv2 lc2 lm2 cmp2 lcmp2 CH.d02 ν₁'
      pS·LT·2 = Gr.GrR X2 Hv2 mv2 ι·LT·2 G·LT·2
      pSm·LT·2 = Gr.GrClo X2 Hv2 mv2 ι·LT·2 G·LT·2 (Face.μ X2 Hv2 mv2 mY2 (GCY.Mρ ₑ3 X2 c2 Hv2 mv2 lc2 lm2 cmp2 lcmp2 CH.d02))

      R·LT·2 : Pk.RelEq HL HT mL mT ιLT gS·LT·2 pS·LT·2
      R·LT·2 a b u u' = refl

      C·LT·2 : Pk.CloEq HL HT mL mT ιLT gS·LT·2 pS·LT·2 R·LT·2 gSm·LT·2 pSm·LT·2
      C·LT·2 a b c refl refl = refl

      e·LT·2 : _≡_ {A = Pk.Pkg HL HT mL mT ιLT} (gS·LT·2 , gSm·LT·2) (pS·LT·2 , pSm·LT·2)
      e·LT·2 = Edge.ePath HL HT mL mT ιLT gS·LT·2 gSm·LT·2 pS·LT·2 pSm·LT·2 R·LT·2 C·LT·2

      ----------------------------------------------------------------
      -- (U, T): chain 2, edge 12.

      gS·UT = TR.Sp.AtD.AtL.SUT k n hn' X' F' φ' t p w θ nIc nIU nIT
      gSm·UT = TR.Sp.AtD.AtL.SmUT k n hn' X' F' φ' t p w θ nIc nIU nIT
      ι·UT = GCY.C.g ₑ3 X2 c2 Hv2 mv2 lc2 lm2 cmp2 lcmp2 CH.d12 ν₁'
      G·UT = GCY.G ₑ3 X2 c2 Hv2 mv2 lc2 lm2 cmp2 lcmp2 CH.d12 ν₁'
      pS·UT = Gr.GrR X2 Hv2 mv2 ι·UT G·UT
      pSm·UT = Gr.GrClo X2 Hv2 mv2 ι·UT G·UT (Face.μ X2 Hv2 mv2 mY2 (GCY.Mρ ₑ3 X2 c2 Hv2 mv2 lc2 lm2 cmp2 lcmp2 CH.d12))

      R·UT : Pk.RelEq HU HT mU mT ιUT gS·UT pS·UT
      R·UT a b u u' = refl

      C·UT : Pk.CloEq HU HT mU mT ιUT gS·UT pS·UT R·UT gSm·UT pSm·UT
      C·UT a b c refl refl = refl

      e·UT : _≡_ {A = Pk.Pkg HU HT mU mT ιUT} (gS·UT , gSm·UT) (pS·UT , pSm·UT)
      e·UT = Edge.ePath HU HT mU mT ιUT gS·UT gSm·UT pS·UT pSm·UT R·UT C·UT

      ----------------------------------------------------------------
      -- (U, T′) along ι_θ ∘ ι_UT: chain 2, edge 13.

      gS·UT′ = TR.Sp.AtD.AtL.SU k n hn' X' F' φ' t p w θ nIc nIU nIT
      gSm·UT′ = TR.Sp.AtD.AtL.SmU k n hn' X' F' φ' t p w θ nIc nIU nIT
      ι·UT′ = GCY.C.g ₑ3 X2 c2 Hv2 mv2 lc2 lm2 cmp2 lcmp2 CH.d13 ν₁'
      G·UT′ = GCY.G ₑ3 X2 c2 Hv2 mv2 lc2 lm2 cmp2 lcmp2 CH.d13 ν₁'
      pS·UT′ = Gr.GrR X2 Hv2 mv2 ι·UT′ G·UT′
      pSm·UT′ = Gr.GrClo X2 Hv2 mv2 ι·UT′ G·UT′ (Face.μ X2 Hv2 mv2 mY2 (GCY.Mρ ₑ3 X2 c2 Hv2 mv2 lc2 lm2 cmp2 lcmp2 CH.d13))

      R·UT′ : Pk.RelEq HU HT' mU mT' ιUT' gS·UT′ pS·UT′
      R·UT′ (fzero , w₁)  (fzero , w₂)  u u' = ⊥-elim (nIU fzero (fst u))
      R·UT′ (fzero , w₁)  (fsuc b , w₂) u u' = refl
      R·UT′ (fsuc a , w₁) (fzero , w₂)  u u' = ⊥-elim (nIU (fsuc a) (fst u))
      R·UT′ (fsuc a , w₁) (fsuc b , w₂) u u' = refl

      C·UT′ : Pk.CloEq HU HT' mU mT' ιUT' gS·UT′ pS·UT′ R·UT′ gSm·UT′ pSm·UT′
      C·UT′ a b (fzero , w₃) {g'} s₁ s₂ = ⊥-elim (nIU (fst b) (fst g'))
      C·UT′ a (fzero , w₂) (fsuc c , w₃) {f' = f'} s₁ s₂ = ⊥-elim (nIU (fst a) (fst f'))
      C·UT′ (fzero , w₁)  (fsuc b , w₂) (fsuc c , w₃) refl refl = refl
      C·UT′ (fsuc a , w₁) (fsuc b , w₂) (fsuc c , w₃) refl refl = refl

      e·UT′ : _≡_ {A = Pk.Pkg HU HT' mU mT' ιUT'} (gS·UT′ , gSm·UT′) (pS·UT′ , pSm·UT′)
      e·UT′ = Edge.ePath HU HT' mU mT' ιUT' gS·UT′ gSm·UT′ pS·UT′ pSm·UT′ R·UT′ C·UT′

      ----------------------------------------------------------------
      -- (L, U): chain 3, edge 01.

      gS·LU·3 = TR.Sp.AtD.AtL.SLU k n hn' X' F' φ' t p w θ nIc nIU nIT
      gSm·LU·3 = TR.Sp.AtD.AtL.SmLU k n hn' X' F' φ' t p w θ nIc nIU nIT
      ι·LU·3 = GCY.C.g ₑ3 X3 c3 Hv3 mv3 lc3 lm3 cmp3 lcmp3 CH.d01 ν₁'
      G·LU·3 = GCY.G ₑ3 X3 c3 Hv3 mv3 lc3 lm3 cmp3 lcmp3 CH.d01 ν₁'
      pS·LU·3 = Gr.GrR X3 Hv3 mv3 ι·LU·3 G·LU·3
      pSm·LU·3 = Gr.GrClo X3 Hv3 mv3 ι·LU·3 G·LU·3 (Face.μ X3 Hv3 mv3 mY3 (GCY.Mρ ₑ3 X3 c3 Hv3 mv3 lc3 lm3 cmp3 lcmp3 CH.d01))

      R·LU·3 : Pk.RelEq HL HU mL mU ιLU gS·LU·3 pS·LU·3
      R·LU·3 a b u u' = refl

      C·LU·3 : Pk.CloEq HL HU mL mU ιLU gS·LU·3 pS·LU·3 R·LU·3 gSm·LU·3 pSm·LU·3
      C·LU·3 a b c refl refl = refl

      e·LU·3 : _≡_ {A = Pk.Pkg HL HU mL mU ιLU} (gS·LU·3 , gSm·LU·3) (pS·LU·3 , pSm·LU·3)
      e·LU·3 = Edge.ePath HL HU mL mU ιLU gS·LU·3 gSm·LU·3 pS·LU·3 pSm·LU·3 R·LU·3 C·LU·3

      ----------------------------------------------------------------
      -- (U, U′): chain 3, edge 12.

      gS·UU′ = TR.Sp.AtD.AtL.SUx k n hn' X' F' φ' t p w θ nIc nIU nIT
      gSm·UU′ = TR.Sp.AtD.AtL.SmUx k n hn' X' F' φ' t p w θ nIc nIU nIT
      ι·UU′ = GCY.C.g ₑ3 X3 c3 Hv3 mv3 lc3 lm3 cmp3 lcmp3 CH.d12 ν₁'
      G·UU′ = GCY.G ₑ3 X3 c3 Hv3 mv3 lc3 lm3 cmp3 lcmp3 CH.d12 ν₁'
      pS·UU′ = Gr.GrR X3 Hv3 mv3 ι·UU′ G·UU′
      pSm·UU′ = Gr.GrClo X3 Hv3 mv3 ι·UU′ G·UU′ (Face.μ X3 Hv3 mv3 mY3 (GCY.Mρ ₑ3 X3 c3 Hv3 mv3 lc3 lm3 cmp3 lcmp3 CH.d12))

      R·UU′ : Pk.RelEq HU HU' mU mU' ιx gS·UU′ pS·UU′
      R·UU′ a b u u' = refl

      C·UU′ : Pk.CloEq HU HU' mU mU' ιx gS·UU′ pS·UU′ R·UU′ gSm·UU′ pSm·UU′
      C·UU′ a b c refl refl = refl

      e·UU′ : _≡_ {A = Pk.Pkg HU HU' mU mU' ιx} (gS·UU′ , gSm·UU′) (pS·UU′ , pSm·UU′)
      e·UU′ = Edge.ePath HU HU' mU mU' ιx gS·UU′ gSm·UU′ pS·UU′ pSm·UU′ R·UU′ C·UU′

      ----------------------------------------------------------------
      -- (U′, T′): chain 3, edge 23.

      gS·U′T′ = TR.Sp.AtD.AtL.SXT k n hn' X' F' φ' t p w θ nIc nIU nIT
      gSm·U′T′ = TR.Sp.AtD.AtL.SmXT k n hn' X' F' φ' t p w θ nIc nIU nIT
      ι·U′T′ = GCY.C.g ₑ3 X3 c3 Hv3 mv3 lc3 lm3 cmp3 lcmp3 CH.d23 ν₁'
      G·U′T′ = GCY.G ₑ3 X3 c3 Hv3 mv3 lc3 lm3 cmp3 lcmp3 CH.d23 ν₁'
      pS·U′T′ = Gr.GrR X3 Hv3 mv3 ι·U′T′ G·U′T′
      pSm·U′T′ = Gr.GrClo X3 Hv3 mv3 ι·U′T′ G·U′T′ (Face.μ X3 Hv3 mv3 mY3 (GCY.Mρ ₑ3 X3 c3 Hv3 mv3 lc3 lm3 cmp3 lcmp3 CH.d23))

      R·U′T′ : Pk.RelEq HU' HT' mU' mT' ιU'T' gS·U′T′ pS·U′T′
      R·U′T′ a b u u' = refl

      C·U′T′ : Pk.CloEq HU' HT' mU' mT' ιU'T' gS·U′T′ pS·U′T′ R·U′T′ gSm·U′T′ pSm·U′T′
      C·U′T′ a b c refl refl = refl

      e·U′T′ : _≡_ {A = Pk.Pkg HU' HT' mU' mT' ιU'T'} (gS·U′T′ , gSm·U′T′) (pS·U′T′ , pSm·U′T′)
      e·U′T′ = Edge.ePath HU' HT' mU' mT' ιU'T' gS·U′T′ gSm·U′T′ pS·U′T′ pSm·U′T′ R·U′T′ C·U′T′

      ----------------------------------------------------------------
      -- (U, T′) through U′ (D's composite): chain 3, edge 13.

      gS·UT′D = TR.Sp.AtD.AtL.SD k n hn' X' F' φ' t p w θ nIc nIU nIT
      gSm·UT′D = TR.Sp.AtD.AtL.SmD k n hn' X' F' φ' t p w θ nIc nIU nIT
      ι·UT′D = GCY.C.g ₑ3 X3 c3 Hv3 mv3 lc3 lm3 cmp3 lcmp3 CH.d13 ν₁'
      G·UT′D = GCY.G ₑ3 X3 c3 Hv3 mv3 lc3 lm3 cmp3 lcmp3 CH.d13 ν₁'
      pS·UT′D = Gr.GrR X3 Hv3 mv3 ι·UT′D G·UT′D
      pSm·UT′D = Gr.GrClo X3 Hv3 mv3 ι·UT′D G·UT′D (Face.μ X3 Hv3 mv3 mY3 (GCY.Mρ ₑ3 X3 c3 Hv3 mv3 lc3 lm3 cmp3 lcmp3 CH.d13))

      R·UT′D : Pk.RelEq HU HT' mU mT' (λ o → ιU'T' (ιx o)) gS·UT′D pS·UT′D
      R·UT′D a b u u' = refl

      C·UT′D : Pk.CloEq HU HT' mU mT' (λ o → ιU'T' (ιx o)) gS·UT′D pS·UT′D R·UT′D gSm·UT′D pSm·UT′D
      C·UT′D a b c refl refl = μ-apid _

      e·UT′D : _≡_ {A = Pk.Pkg HU HT' mU mT' (λ o → ιU'T' (ιx o))} (gS·UT′D , gSm·UT′D) (pS·UT′D , pSm·UT′D)
      e·UT′D = Edge.ePath HU HT' mU mT' (λ o → ιU'T' (ιx o)) gS·UT′D gSm·UT′D pS·UT′D pSm·UT′D R·UT′D C·UT′D

      ----------------------------------------------------------------
      -- (L, U′): chain 3, edge 02 (the given package is SecondPeel.BigConeGlue's
      -- XB, as in Pr′ = (L, U′, T′)).

      gS·LU′ = SqH.Sp.AtD.AtL.XB.T.R.S k n hn' X' F' φ' hM t p w nIc nIT
      gSm·LU′ = SqH.Sp.AtD.AtL.XB.T.R.Sm k n hn' X' F' φ' hM t p w nIc nIT
      ι·LU′ = GCY.C.g ₑ3 X3 c3 Hv3 mv3 lc3 lm3 cmp3 lcmp3 CH.d02 ν₁'
      G·LU′ = GCY.G ₑ3 X3 c3 Hv3 mv3 lc3 lm3 cmp3 lcmp3 CH.d02 ν₁'
      pS·LU′ = Gr.GrR X3 Hv3 mv3 ι·LU′ G·LU′
      pSm·LU′ = Gr.GrClo X3 Hv3 mv3 ι·LU′ G·LU′ (Face.μ X3 Hv3 mv3 mY3 (GCY.Mρ ₑ3 X3 c3 Hv3 mv3 lc3 lm3 cmp3 lcmp3 CH.d02))

      R·LU′ : Pk.RelEq HL HU' mL mU' (λ a → ιx (ιLU a)) gS·LU′ pS·LU′
      R·LU′ a b u u' = refl

      C·LU′ : Pk.CloEq HL HU' mL mU' (λ a → ιx (ιLU a)) gS·LU′ pS·LU′ R·LU′ gSm·LU′ pSm·LU′
      C·LU′ a b c refl refl = refl

      e·LU′ : _≡_ {A = Pk.Pkg HL HU' mL mU' (λ a → ιx (ιLU a))} (gS·LU′ , gSm·LU′) (pS·LU′ , pSm·LU′)
      e·LU′ = Edge.ePath HL HU' mL mU' (λ a → ιx (ιLU a)) gS·LU′ gSm·LU′ pS·LU′ pSm·LU′ R·LU′ C·LU′
