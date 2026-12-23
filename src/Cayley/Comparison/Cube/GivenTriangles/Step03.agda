{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- The given triangles at (c, T, T′) and (U, T, T′) are carried to the
-- canonical ones of the model.
--
-- The first part proves the closure condition there; the second carries
-- triangles of cells between the given data and the chain's.  The faces are
-- 1·123 for T_c = (c, T, T′) and 2·123 for T_U = (U, T, T′):
--
--   Tc′, Tcm′   Setup.Triangles's T_c over the chain's unmoved packages (by
--               cases on objects, ap topE at (top, lower)); its closure over
--               the chain's closures is refl in every case;
--   d₀c, dqc    the canonical witnesses and the unique quotients;
--   natM-lin1   natM along the consecutive edge T → T′ is refl (M₂ is
--               linear: J on the witness);
--   Hc          the closure condition at reflᶠ loops: ψflatA with
--               F = topE at (top, lower, lower), ψflatI below, then
--               natM-lin1 (and ∙-unitʳ below);
--   ccc, toCc   the closure condition, and the triangles of cells over the
--               chain's packages carried to the canonical side;
--   TU′ … toCU  the same at T_U (ψflatI in both cases);
--
-- and, by Step01, at each of T_c and T_U:
--
--   g…          the given packages and side (Setup.Triangles,
--               Setup.Vertices);
--   p…          the chain's graph packages (the one at 1→3 is the composite
--               S₃, Sm₃, moved along E by trSc, trSmc);
--   R₁, C₁,     the edge data at the consecutive edges: the relations
--   R₂, C₂      agree on the nose (refl), the closures at refl witnesses
--               (J on both witnesses, then refl);
--   R₃ E, C₃ E  the same at the composite edge, by outer K on E and cases on
--               objects (refl where there is a letter, ⊥-elim elsewhere; at
--               refl witnesses the moved closure is the chain's composite
--               closure on the nose);
--   te, cp      the given side against the restated side mvSide E
--               (Tc′, Tcm′): the relations agree by cases (refl), the
--               closures at refl witnesses (refl);
--   e₁, e₂, e₃  the edge paths (Step01.Edge.ePath of the edge data alone);
--               at the consecutive edges they are Step02's, shared by every
--               triangle through the edge;
--   σ           the given side carried along them is the restated one;
--   toG         the triangles of cells over the given packages and side
--               carried to those over the chain's packages and the restated
--               side, over the cells carried along e₁, e₂, and e₃.  With toC
--               they reach the canonical side.
------------------------------------------------------------------------

module Cayley.Comparison.Cube.GivenTriangles.Step03 where

open import Cayley.Foundations.Prelude
open import Cayley.Instances.SemiSimplicialTypes using (_<_ ; fzero ; fsuc ; Δ₊)
open import Cayley.Comparison.CayleySide.TruncatedData using (Ob)
open import Cayley.Correctness.Translation.Words using () renaming (ℕᵉ to ℕʷ)
open import Cayley.Comparison.DependentSide.Tower using (suc ; Thᵉ ; done ; keep ; skip ; _⊙ᵉ_ ; _≡ᶠ_ ; reflᶠ)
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
open import Cayley.Comparison.Model.Nerve.Coercions using (module Pkg)
open import Cayley.Comparison.Cube.Setup.GraphPackages using (module Pk)
open import Cayley.Comparison.Cube.GivenTriangles.Step01 using (module Edge ; module FaceG)
open import Cayley.Comparison.Naturality.Squares.IdentityTowers using (D23)
open import Cayley.Comparison.Cube.GivenTriangles.CanonicalPointsReductions using (ap-id ; ψflatA ; ψflatI)
open import Cayley.Comparison.Cube.GivenTriangles.ClosureCondition using (module CCF)
import Cayley.Comparison.Cube.GivenTriangles.Step02 as EM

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

      s123 : Thᵉ ₑ3 (suc ₑ3)
      s123 = skip (keep (keep (keep done)))

      ----------------------------------------------------------------
      -- Chain 1, face 123: T_c = (c, T, T′).

      X1 = CH.Sp.AtD.AtL.X₁ k n hn' X' F' φ' t p w θ nIc nIU nIT
      c1 = CH.Sp.AtD.AtL.c₁ k n hn' X' F' φ' t p w θ nIc nIU nIT
      Hv1 = CH.Sp.AtD.AtL.Hv₁ k n hn' X' F' φ' t p w θ nIc nIU nIT
      mv1 = CH.Sp.AtD.AtL.mv₁ k n hn' X' F' φ' t p w θ nIc nIU nIT
      lc1 = CH.Sp.AtD.AtL.lc₁ k n hn' X' F' φ' t p w θ nIc nIU nIT
      lm1 = CH.Sp.AtD.AtL.lm₁ k n hn' X' F' φ' t p w θ nIc nIU nIT
      cmp1 = CH.Sp.AtD.AtL.cmp₁ k n hn' X' F' φ' t p w θ nIc nIU nIT
      lcmp1 = CH.Sp.AtD.AtL.lcmp₁ k n hn' X' F' φ' t p w θ nIc nIU nIT
      mY1 = GCY.mvY ₑ3 X1 c1 Hv1 mv1 lc1 lm1 cmp1 lcmp1
      ι₁1·123 = GCY.C.g ₑ3 X1 c1 Hv1 mv1 lc1 lm1 cmp1 lcmp1 (s123 ⊙ᵉ e01) ν₁'
      G₁1·123 = GCY.G ₑ3 X1 c1 Hv1 mv1 lc1 lm1 cmp1 lcmp1 (s123 ⊙ᵉ e01) ν₁'
      GY₁1·123 = GCY.GY ₑ3 X1 c1 Hv1 mv1 lc1 lm1 cmp1 lcmp1 (s123 ⊙ᵉ e01) ν₁'
      M₁1·123 = GCY.Mρ ₑ3 X1 c1 Hv1 mv1 lc1 lm1 cmp1 lcmp1 (s123 ⊙ᵉ e01)
      Y₁1·123 = GCY.Yρ ₑ3 X1 c1 Hv1 mv1 lc1 lm1 cmp1 lcmp1 (s123 ⊙ᵉ e01)
      ι₂1·123 = GCY.C.g ₑ3 X1 c1 Hv1 mv1 lc1 lm1 cmp1 lcmp1 (s123 ⊙ᵉ e12) ν₁'
      G₂1·123 = GCY.G ₑ3 X1 c1 Hv1 mv1 lc1 lm1 cmp1 lcmp1 (s123 ⊙ᵉ e12) ν₁'
      GY₂1·123 = GCY.GY ₑ3 X1 c1 Hv1 mv1 lc1 lm1 cmp1 lcmp1 (s123 ⊙ᵉ e12) ν₁'
      M₂1·123 = GCY.Mρ ₑ3 X1 c1 Hv1 mv1 lc1 lm1 cmp1 lcmp1 (s123 ⊙ᵉ e12)
      Y₂1·123 = GCY.Yρ ₑ3 X1 c1 Hv1 mv1 lc1 lm1 cmp1 lcmp1 (s123 ⊙ᵉ e12)
      GY₃1·123 = GCY.GY ₑ3 X1 c1 Hv1 mv1 lc1 lm1 cmp1 lcmp1 (s123 ⊙ᵉ e02) ν₁'
      Y₃1·123 = GCY.Yρ ₑ3 X1 c1 Hv1 mv1 lc1 lm1 cmp1 lcmp1 (s123 ⊙ᵉ e02)
      E1·123 = GCY.C.cmp ₑ3 X1 c1 Hv1 mv1 lc1 lm1 cmp1 lcmp1 s123
      L1·123 = lcmp1 s123
      Q1·123 = GCY.C.S₀.∫cmp ₑ3 X1 c1 Hv1 mv1 lc1 lm1 cmp1 lcmp1 s123
      R1·123 = GCY.SY.∫cmp ₑ3 X1 c1 Hv1 mv1 lc1 lm1 cmp1 lcmp1 s123

      ----------------------------------------------------------------
      -- Chain 2, face 123: T_U = (U, T, T′).

      X2 = CH.Sp.AtD.AtL.X₂ k n hn' X' F' φ' t p w θ nIc nIU nIT
      c2 = CH.Sp.AtD.AtL.c₂ k n hn' X' F' φ' t p w θ nIc nIU nIT
      Hv2 = CH.Sp.AtD.AtL.Hv₂ k n hn' X' F' φ' t p w θ nIc nIU nIT
      mv2 = CH.Sp.AtD.AtL.mv₂ k n hn' X' F' φ' t p w θ nIc nIU nIT
      lc2 = CH.Sp.AtD.AtL.lc₂ k n hn' X' F' φ' t p w θ nIc nIU nIT
      lm2 = CH.Sp.AtD.AtL.lm₂ k n hn' X' F' φ' t p w θ nIc nIU nIT
      cmp2 = CH.Sp.AtD.AtL.cmp₂ k n hn' X' F' φ' t p w θ nIc nIU nIT
      lcmp2 = CH.Sp.AtD.AtL.lcmp₂ k n hn' X' F' φ' t p w θ nIc nIU nIT
      mY2 = GCY.mvY ₑ3 X2 c2 Hv2 mv2 lc2 lm2 cmp2 lcmp2
      ι₁2·123 = GCY.C.g ₑ3 X2 c2 Hv2 mv2 lc2 lm2 cmp2 lcmp2 (s123 ⊙ᵉ e01) ν₁'
      G₁2·123 = GCY.G ₑ3 X2 c2 Hv2 mv2 lc2 lm2 cmp2 lcmp2 (s123 ⊙ᵉ e01) ν₁'
      GY₁2·123 = GCY.GY ₑ3 X2 c2 Hv2 mv2 lc2 lm2 cmp2 lcmp2 (s123 ⊙ᵉ e01) ν₁'
      M₁2·123 = GCY.Mρ ₑ3 X2 c2 Hv2 mv2 lc2 lm2 cmp2 lcmp2 (s123 ⊙ᵉ e01)
      Y₁2·123 = GCY.Yρ ₑ3 X2 c2 Hv2 mv2 lc2 lm2 cmp2 lcmp2 (s123 ⊙ᵉ e01)
      ι₂2·123 = GCY.C.g ₑ3 X2 c2 Hv2 mv2 lc2 lm2 cmp2 lcmp2 (s123 ⊙ᵉ e12) ν₁'
      G₂2·123 = GCY.G ₑ3 X2 c2 Hv2 mv2 lc2 lm2 cmp2 lcmp2 (s123 ⊙ᵉ e12) ν₁'
      GY₂2·123 = GCY.GY ₑ3 X2 c2 Hv2 mv2 lc2 lm2 cmp2 lcmp2 (s123 ⊙ᵉ e12) ν₁'
      M₂2·123 = GCY.Mρ ₑ3 X2 c2 Hv2 mv2 lc2 lm2 cmp2 lcmp2 (s123 ⊙ᵉ e12)
      Y₂2·123 = GCY.Yρ ₑ3 X2 c2 Hv2 mv2 lc2 lm2 cmp2 lcmp2 (s123 ⊙ᵉ e12)
      GY₃2·123 = GCY.GY ₑ3 X2 c2 Hv2 mv2 lc2 lm2 cmp2 lcmp2 (s123 ⊙ᵉ e02) ν₁'
      Y₃2·123 = GCY.Yρ ₑ3 X2 c2 Hv2 mv2 lc2 lm2 cmp2 lcmp2 (s123 ⊙ᵉ e02)
      E2·123 = GCY.C.cmp ₑ3 X2 c2 Hv2 mv2 lc2 lm2 cmp2 lcmp2 s123
      L2·123 = lcmp2 s123
      Q2·123 = GCY.C.S₀.∫cmp ₑ3 X2 c2 Hv2 mv2 lc2 lm2 cmp2 lcmp2 s123
      R2·123 = GCY.SY.∫cmp ₑ3 X2 c2 Hv2 mv2 lc2 lm2 cmp2 lcmp2 s123

      ----------------------------------------------------------------
      -- T_c over GCR's packages.

      i0c = (s123 ⊙ᵉ e01) ⊙ᵉ ν₀ ₑ1
      i1c = (s123 ⊙ᵉ e12) ⊙ᵉ ν₀ ₑ1

      topE = TR.Sp.AtD.AtL.topE k n hn' X' F' φ' t p w θ nIc nIU nIT

      Tc′ : CCF.T0.TlT X1 Hv1 mv1 mY1 ι₁1·123 G₁1·123 GY₁1·123 M₁1·123 Y₁1·123 ι₂1·123 G₂1·123 GY₂1·123 M₂1·123 Y₂1·123
      Tc′ (fzero , w₁)  (fzero , w₂)  u₁ u₂ u₃ p₁₂ p₂₃ p₁₃ = ⊥-elim (nIc fzero (fst u₁))
      Tc′ (fzero , w₁)  (fsuc b , w₂) u₁ u₂ u₃ p₁₂ p₂₃ p₁₃ = ap (topE b w₁ w₂) p₁₂ ∙ p₂₃ ≡ p₁₃
      Tc′ (fsuc a , w₁) (fzero , w₂)  u₁ u₂ u₃ p₁₂ p₂₃ p₁₃ = ⊥-elim (nIc (fsuc a) (fst u₁))
      Tc′ (fsuc a , w₁) (fsuc b , w₂) u₁ u₂ u₃ p₁₂ p₂₃ p₁₃ = p₁₂ ∙ p₂₃ ≡ p₁₃

      Tcm′ : CCF.T0.TlmT X1 Hv1 mv1 mY1 ι₁1·123 G₁1·123 GY₁1·123 M₁1·123 Y₁1·123 ι₂1·123 G₂1·123 GY₂1·123 M₂1·123 Y₂1·123 Tc′
      Tcm′ a b (fzero , w₃) {g₁ = g₁} tg tf = ⊥-elim (nIc (fst b) (fst g₁))
      Tcm′ a (fzero , w₂) (fsuc c , w₃) {f₁ = f₁} tg tf = ⊥-elim (nIc (fst a) (fst f₁))
      Tcm′ (fzero , w₁)  (fsuc b , w₂) (fsuc c , w₃) {g₁₂ = refl} {refl} {g₁₃} {refl} {refl} {f₁₃} refl refl = refl
      Tcm′ (fsuc a , w₁) (fsuc b , w₂) (fsuc c , w₃) {g₁₂ = refl} {refl} {g₁₃} {refl} {refl} {f₁₃} refl refl = refl

      d₀c : (a b : X1 i0c) (u : Hv1 i0c a b)
          → CCF.T0.uncZ X1 Hv1 mv1 mY1 ι₁1·123 G₁1·123 GY₁1·123 M₁1·123 Y₁1·123 ι₂1·123 G₂1·123 GY₂1·123 M₂1·123 Y₂1·123 Tc′ a b u (CCF.cptq X1 Hv1 mv1 mY1 ι₁1·123 G₁1·123 GY₁1·123 M₁1·123 Y₁1·123 ι₂1·123 G₂1·123 GY₂1·123 M₂1·123 Y₂1·123 reflᶠ a b u reflᶠ)
      d₀c (fzero , w₁)  (fzero , w₂)  u = ⊥-elim (nIc fzero (fst u))
      d₀c (fzero , w₁)  (fsuc b , w₂) u = refl
      d₀c (fsuc a , w₁) (fzero , w₂)  u = ⊥-elim (nIc (fsuc a) (fst u))
      d₀c (fsuc a , w₁) (fsuc b , w₂) u = refl

      dqc : (a b : X1 i0c) → D23 (Tc′ a b)
      dqc (fzero , w₁)  (fzero , w₂)  u₁ u₂ u₃ p₁₂ p₁₃    = ⊥-elim (nIc fzero (fst u₁))
      dqc (fzero , w₁)  (fsuc b , w₂) u₁ u₂ u₃ refl p₁₃ = (p₁₃ , refl) , λ { (r , refl) → refl }
      dqc (fsuc a , w₁) (fzero , w₂)  u₁ u₂ u₃ p₁₂ p₁₃    = ⊥-elim (nIc (fsuc a) (fst u₁))
      dqc (fsuc a , w₁) (fsuc b , w₂) u₁ u₂ u₃ refl p₁₃ = (p₁₃ , refl) , λ { (r , refl) → refl }

      μ1c : (a b c : X1 i0c) (g : Hv1 i0c b c) (f : Hv1 i0c a b) → _
      μ1c = Face.μ X1 Hv1 mv1 mY1 M₁1·123

      μ2c : (a b c : X1 i0c) (g : Hv1 i0c b c) (f : Hv1 i0c a b) → _
      μ2c a b c g f = Face.μ X1 Hv1 mv1 mY1 M₂1·123 (ι₁1·123 a) (ι₁1·123 b) (ι₁1·123 c) (G₁1·123 g) (G₁1·123 f)

      -- natM along the consecutive edge T → T′ is linear.
      natM-lin1 : {b₀ c₀ a₀ : X1 i1c} (g : Hv1 i1c b₀ c₀) (f : Hv1 i1c a₀ b₀) (h : Hv1 i1c a₀ c₀)
                  (q : h ≡ mv1 i1c a₀ b₀ c₀ g f)
                → Face.natM X1 Hv1 mv1 mY1 ι₂1·123 G₂1·123 M₂1·123 b₀ g f h q ≡ refl
      natM-lin1 g f .(mv1 i1c _ _ _ g f) refl = refl

      Hc : CCF.At.Gv.HTy X1 Hv1 mv1 mY1 ι₁1·123 G₁1·123 GY₁1·123 M₁1·123 Y₁1·123 ι₂1·123 G₂1·123 GY₂1·123 M₂1·123 Y₂1·123 GY₃1·123 Y₃1·123 (Tc′ , Tcm′) d₀c
      Hc a b (fzero , w₃) g f = ⊥-elim (nIc (fst b) (fst g))
      Hc a (fzero , w₂) (fsuc c , w₃) g f = ⊥-elim (nIc (fst a) (fst f))
      Hc a@(fzero , w₁) b@(fsuc b₀ , w₂) c@(fsuc c₀ , w₃) g f =
          ψflatA (topE c₀ w₁ w₃) (μ1c a b c g f) _ _ nat
        ∙ ap sym (natM-lin1 (G₁1·123 g) (G₁1·123 f) (G₁1·123 (mv1 i0c a b c g f)) (μ1c a b c g f))
        where
          nat = Face.natM X1 Hv1 mv1 mY1 ι₂1·123 G₂1·123 M₂1·123 (ι₁1·123 b) (G₁1·123 g) (G₁1·123 f)
                          (G₁1·123 (mv1 i0c a b c g f)) (μ1c a b c g f)
      Hc a@(fsuc a₀ , w₁) b@(fsuc b₀ , w₂) c@(fsuc c₀ , w₃) g f =
          ψflatI (μ1c a b c g f) (μ2c a b c g f) _ nat
        ∙ ap (λ x → ap (λ q → q ∙ μ2c a b c g f) (sym (ap-id (μ1c a b c g f))) ∙ sym x)
             (natM-lin1 (G₁1·123 g) (G₁1·123 f) (G₁1·123 (mv1 i0c a b c g f)) (μ1c a b c g f))
        ∙ ∙-unitʳ _
        where
          nat = Face.natM X1 Hv1 mv1 mY1 ι₂1·123 G₂1·123 M₂1·123 (ι₁1·123 b) (G₁1·123 g) (G₁1·123 f)
                          (G₁1·123 (mv1 i0c a b c g f)) (μ1c a b c g f)

      -- The closure condition at cmp, lcmp and the stuck ∫cmp's, and NatTri's
      -- context triangles over GCR's packages, both ways.
      ccc : CCF.At.Gv.CCT X1 Hv1 mv1 mY1 ι₁1·123 G₁1·123 GY₁1·123 M₁1·123 Y₁1·123 ι₂1·123 G₂1·123 GY₂1·123 M₂1·123 Y₂1·123 GY₃1·123 Y₃1·123 (Tc′ , Tcm′) d₀c E1·123 L1·123 Q1·123 R1·123
      ccc = CCF.At.Gv.Pf.ccGen X1 Hv1 mv1 mY1 ι₁1·123 G₁1·123 GY₁1·123 M₁1·123 Y₁1·123 ι₂1·123 G₂1·123 GY₂1·123 M₂1·123 Y₂1·123 GY₃1·123 Y₃1·123 (Tc′ , Tcm′) d₀c Hc E1·123 L1·123 Q1·123 R1·123

      toCc : _
      toCc = CCF.At.Gv.Cmp.toC X1 Hv1 mv1 mY1 ι₁1·123 G₁1·123 GY₁1·123 M₁1·123 Y₁1·123 ι₂1·123 G₂1·123 GY₂1·123 M₂1·123 Y₂1·123 GY₃1·123 Y₃1·123 (Tc′ , Tcm′) d₀c E1·123 L1·123 Q1·123 R1·123 dqc ccc

      ----------------------------------------------------------------
      -- T_U over GCR's packages.

      i0U = (s123 ⊙ᵉ e01) ⊙ᵉ ν₀ ₑ1
      i1U = (s123 ⊙ᵉ e12) ⊙ᵉ ν₀ ₑ1

      TU′ : CCF.T0.TlT X2 Hv2 mv2 mY2 ι₁2·123 G₁2·123 GY₁2·123 M₁2·123 Y₁2·123 ι₂2·123 G₂2·123 GY₂2·123 M₂2·123 Y₂2·123
      TU′ (fzero , u₁)  (fzero , u₂)  v₁ v₂ v₃ p₁₂ p₂₃ p₁₃ = ⊥-elim (nIU fzero (fst v₁))
      TU′ (fzero , u₁)  (fsuc b , u₂) v₁ v₂ v₃ p₁₂ p₂₃ p₁₃ = p₁₂ ∙ p₂₃ ≡ p₁₃
      TU′ (fsuc a , u₁) (fzero , u₂)  v₁ v₂ v₃ p₁₂ p₂₃ p₁₃ = ⊥-elim (nIU (fsuc a) (fst v₁))
      TU′ (fsuc a , u₁) (fsuc b , u₂) v₁ v₂ v₃ p₁₂ p₂₃ p₁₃ = p₁₂ ∙ p₂₃ ≡ p₁₃

      TUm′ : CCF.T0.TlmT X2 Hv2 mv2 mY2 ι₁2·123 G₁2·123 GY₁2·123 M₁2·123 Y₁2·123 ι₂2·123 G₂2·123 GY₂2·123 M₂2·123 Y₂2·123 TU′
      TUm′ a b (fzero , u₃) {g₁ = g₁} tg tf = ⊥-elim (nIU (fst b) (fst g₁))
      TUm′ a (fzero , u₂) (fsuc c , u₃) {f₁ = f₁} tg tf = ⊥-elim (nIU (fst a) (fst f₁))
      TUm′ (fzero , u₁)  (fsuc b , u₂) (fsuc c , u₃) {g₁₂ = refl} {refl} {g₁₃} {refl} {refl} {f₁₃} refl refl = refl
      TUm′ (fsuc a , u₁) (fsuc b , u₂) (fsuc c , u₃) {g₁₂ = refl} {refl} {g₁₃} {refl} {refl} {f₁₃} refl refl = refl

      d₀U : (a b : X2 i0U) (u : Hv2 i0U a b)
          → CCF.T0.uncZ X2 Hv2 mv2 mY2 ι₁2·123 G₁2·123 GY₁2·123 M₁2·123 Y₁2·123 ι₂2·123 G₂2·123 GY₂2·123 M₂2·123 Y₂2·123 TU′ a b u (CCF.cptq X2 Hv2 mv2 mY2 ι₁2·123 G₁2·123 GY₁2·123 M₁2·123 Y₁2·123 ι₂2·123 G₂2·123 GY₂2·123 M₂2·123 Y₂2·123 reflᶠ a b u reflᶠ)
      d₀U (fzero , u₁)  (fzero , u₂)  v = ⊥-elim (nIU fzero (fst v))
      d₀U (fzero , u₁)  (fsuc b , u₂) v = refl
      d₀U (fsuc a , u₁) (fzero , u₂)  v = ⊥-elim (nIU (fsuc a) (fst v))
      d₀U (fsuc a , u₁) (fsuc b , u₂) v = refl

      dqU : (a b : X2 i0U) → D23 (TU′ a b)
      dqU (fzero , u₁)  (fzero , u₂)  v₁ v₂ v₃ p₁₂ p₁₃  = ⊥-elim (nIU fzero (fst v₁))
      dqU (fzero , u₁)  (fsuc b , u₂) v₁ v₂ v₃ refl p₁₃ = (p₁₃ , refl) , λ { (r , refl) → refl }
      dqU (fsuc a , u₁) (fzero , u₂)  v₁ v₂ v₃ p₁₂ p₁₃  = ⊥-elim (nIU (fsuc a) (fst v₁))
      dqU (fsuc a , u₁) (fsuc b , u₂) v₁ v₂ v₃ refl p₁₃ = (p₁₃ , refl) , λ { (r , refl) → refl }

      μ1U : (a b c : X2 i0U) (g : Hv2 i0U b c) (f : Hv2 i0U a b) → _
      μ1U = Face.μ X2 Hv2 mv2 mY2 M₁2·123

      μ2U : (a b c : X2 i0U) (g : Hv2 i0U b c) (f : Hv2 i0U a b) → _
      μ2U a b c g f = Face.μ X2 Hv2 mv2 mY2 M₂2·123 (ι₁2·123 a) (ι₁2·123 b) (ι₁2·123 c) (G₁2·123 g) (G₁2·123 f)

      natM-lin2 : {b₀ c₀ a₀ : X2 i1U} (g : Hv2 i1U b₀ c₀) (f : Hv2 i1U a₀ b₀) (h : Hv2 i1U a₀ c₀)
                  (q : h ≡ mv2 i1U a₀ b₀ c₀ g f)
                → Face.natM X2 Hv2 mv2 mY2 ι₂2·123 G₂2·123 M₂2·123 b₀ g f h q ≡ refl
      natM-lin2 g f .(mv2 i1U _ _ _ g f) refl = refl

      HU : CCF.At.Gv.HTy X2 Hv2 mv2 mY2 ι₁2·123 G₁2·123 GY₁2·123 M₁2·123 Y₁2·123 ι₂2·123 G₂2·123 GY₂2·123 M₂2·123 Y₂2·123 GY₃2·123 Y₃2·123 (TU′ , TUm′) d₀U
      HU a b (fzero , u₃) g f = ⊥-elim (nIU (fst b) (fst g))
      HU a (fzero , u₂) (fsuc c , u₃) g f = ⊥-elim (nIU (fst a) (fst f))
      HU a@(fzero , u₁) b@(fsuc b₀ , u₂) c@(fsuc c₀ , u₃) g f =
          ψflatI (μ1U a b c g f) (μ2U a b c g f) _ nat
        ∙ ap (λ x → ap (λ q → q ∙ μ2U a b c g f) (sym (ap-id (μ1U a b c g f))) ∙ sym x)
             (natM-lin2 (G₁2·123 g) (G₁2·123 f) (G₁2·123 (mv2 i0U a b c g f)) (μ1U a b c g f))
        ∙ ∙-unitʳ _
        where
          nat = Face.natM X2 Hv2 mv2 mY2 ι₂2·123 G₂2·123 M₂2·123 (ι₁2·123 b) (G₁2·123 g) (G₁2·123 f)
                          (G₁2·123 (mv2 i0U a b c g f)) (μ1U a b c g f)
      HU a@(fsuc a₀ , u₁) b@(fsuc b₀ , u₂) c@(fsuc c₀ , u₃) g f =
          ψflatI (μ1U a b c g f) (μ2U a b c g f) _ nat
        ∙ ap (λ x → ap (λ q → q ∙ μ2U a b c g f) (sym (ap-id (μ1U a b c g f))) ∙ sym x)
             (natM-lin2 (G₁2·123 g) (G₁2·123 f) (G₁2·123 (mv2 i0U a b c g f)) (μ1U a b c g f))
        ∙ ∙-unitʳ _
        where
          nat = Face.natM X2 Hv2 mv2 mY2 ι₂2·123 G₂2·123 M₂2·123 (ι₁2·123 b) (G₁2·123 g) (G₁2·123 f)
                          (G₁2·123 (mv2 i0U a b c g f)) (μ1U a b c g f)

      ccU : CCF.At.Gv.CCT X2 Hv2 mv2 mY2 ι₁2·123 G₁2·123 GY₁2·123 M₁2·123 Y₁2·123 ι₂2·123 G₂2·123 GY₂2·123 M₂2·123 Y₂2·123 GY₃2·123 Y₃2·123 (TU′ , TUm′) d₀U E2·123 L2·123 Q2·123 R2·123
      ccU = CCF.At.Gv.Pf.ccGen X2 Hv2 mv2 mY2 ι₁2·123 G₁2·123 GY₁2·123 M₁2·123 Y₁2·123 ι₂2·123 G₂2·123 GY₂2·123 M₂2·123 Y₂2·123 GY₃2·123 Y₃2·123 (TU′ , TUm′) d₀U HU E2·123 L2·123 Q2·123 R2·123

      toCU : _
      toCU = CCF.At.Gv.Cmp.toC X2 Hv2 mv2 mY2 ι₁2·123 G₁2·123 GY₁2·123 M₁2·123 Y₁2·123 ι₂2·123 G₂2·123 GY₂2·123 M₂2·123 Y₂2·123 GY₃2·123 Y₃2·123 (TU′ , TUm′) d₀U E2·123 L2·123 Q2·123 R2·123 dqU ccU

      ----------------------------------------------------------------
      -- T_c: the given triangles onto GCR's packages.

      v0c = (s123 ⊙ᵉ e01) ⊙ᵉ ν₀ ₑ1
      v1c = (s123 ⊙ᵉ e01) ⊙ᵉ ν₁'
      v2c = (s123 ⊙ᵉ e12) ⊙ᵉ ν₁'

      gScT = TR.Sp.AtD.AtL.ScT k n hn' X' F' φ' t p w θ nIc nIU nIT
      gSmcT = TR.Sp.AtD.AtL.SmcT k n hn' X' F' φ' t p w θ nIc nIU nIT
      gSθ = TR.Sp.AtD.AtL.Sθ k n hn' X' F' φ' t p w θ nIc nIU nIT
      gSmθ = TR.Sp.AtD.AtL.Smθ k n hn' X' F' φ' t p w θ nIc nIU nIT
      gSc = TR.Sp.AtD.AtL.Sc k n hn' X' F' φ' t p w θ nIc nIU nIT
      gSmc = TR.Sp.AtD.AtL.Smc k n hn' X' F' φ' t p w θ nIc nIU nIT
      gTc = TR.Sp.AtD.AtL.Tc k n hn' X' F' φ' t p w θ nIc nIU nIT
      gTcm = TR.Sp.AtD.AtL.Tcm k n hn' X' F' φ' t p w θ nIc nIU nIT

      pS₁c = EM.Sp.AtD.AtL.pS·cT k n hn' X' F' φ' t p w θ nIc nIU nIT
      pSm₁c = EM.Sp.AtD.AtL.pSm·cT k n hn' X' F' φ' t p w θ nIc nIU nIT
      pS₂c = EM.Sp.AtD.AtL.pS·TT′·1 k n hn' X' F' φ' t p w θ nIc nIU nIT
      pSm₂c = EM.Sp.AtD.AtL.pSm·TT′·1 k n hn' X' F' φ' t p w θ nIc nIU nIT
      pS₃c = CCF.S₃ X1 Hv1 mv1 mY1 ι₁1·123 G₁1·123 GY₁1·123 M₁1·123 Y₁1·123 ι₂1·123 G₂1·123 GY₂1·123 M₂1·123 Y₂1·123
      pSm₃c = CCF.Sm₃ X1 Hv1 mv1 mY1 ι₁1·123 G₁1·123 GY₁1·123 M₁1·123 Y₁1·123 ι₂1·123 G₂1·123 GY₂1·123 M₂1·123 Y₂1·123

      R₁c = EM.Sp.AtD.AtL.R·cT k n hn' X' F' φ' t p w θ nIc nIU nIT

      C₁c = EM.Sp.AtD.AtL.C·cT k n hn' X' F' φ' t p w θ nIc nIU nIT

      R₂c = EM.Sp.AtD.AtL.R·TT′·1 k n hn' X' F' φ' t p w θ nIc nIU nIT

      C₂c = EM.Sp.AtD.AtL.C·TT′·1 k n hn' X' F' φ' t p w θ nIc nIU nIT

      -- The composite edge (c, T′): the moved package against GCR's,
      -- moved along the composite equation E (outer K: match reflᶠ).
      ETc : SSet
      ETc = _≡ᶠ_ {A = X1 v0c → X1 v2c} (λ a → ι₂1·123 (ι₁1·123 a)) (λ a → ι₂1·123 (ι₁1·123 a))

      R₃c : (E : ETc) → Pk.RelEq (Hv1 v0c) (Hv1 v2c) (mv1 v0c) (mv1 v2c) (λ a → ι₂1·123 (ι₁1·123 a)) gSc (Pkg.trSc X1 Hv1 mv1 E pS₃c)
      R₃c reflᶠ (fzero , w₁)  (fzero , w₂)  u u' = ⊥-elim (nIc fzero (fst u))
      R₃c reflᶠ (fzero , w₁)  (fsuc b , w₂) u u' = refl
      R₃c reflᶠ (fsuc a , w₁) (fzero , w₂)  u u' = ⊥-elim (nIc (fsuc a) (fst u))
      R₃c reflᶠ (fsuc a , w₁) (fsuc b , w₂) u u' = refl

      C₃c : (E : ETc) → Pk.CloEq (Hv1 v0c) (Hv1 v2c) (mv1 v0c) (mv1 v2c) (λ a → ι₂1·123 (ι₁1·123 a)) gSc (Pkg.trSc X1 Hv1 mv1 E pS₃c) (R₃c E) gSmc (Pkg.trSmc X1 Hv1 mv1 E pS₃c pSm₃c)
      C₃c reflᶠ a b (fzero , w₃) {g'} s₁ s₂ = ⊥-elim (nIc (fst b) (fst g'))
      C₃c reflᶠ a (fzero , w₂) (fsuc c , w₃) {f' = f'} s₁ s₂ = ⊥-elim (nIc (fst a) (fst f'))
      C₃c reflᶠ (fzero , w₁)  (fsuc b , w₂) (fsuc c , w₃) refl refl = refl
      C₃c reflᶠ (fsuc a , w₁) (fsuc b , w₂) (fsuc c , w₃) refl refl = refl

      -- The restated side, moved along E.
      D′c : (E : ETc) → _
      D′c E = CCF.At.Gv.mvSide X1 Hv1 mv1 mY1 ι₁1·123 G₁1·123 GY₁1·123 M₁1·123 Y₁1·123 ι₂1·123 G₂1·123 GY₂1·123 M₂1·123 Y₂1·123 GY₃1·123 Y₃1·123 (Tc′ , Tcm′) d₀c E

      teC : (E : ETc) → FaceG.Cmp.TE ι₁1·123 ι₂1·123 (Hv1 v0c) (Hv1 v1c) (Hv1 v2c) (mv1 v0c) (mv1 v1c) (mv1 v2c) gScT gSmcT gSθ gSmθ gSc gSmc (gTc , gTcm)
                          pS₁c pS₂c (Pkg.trSc X1 Hv1 mv1 E pS₃c) R₁c R₂c (R₃c E) (fst (D′c E))
      teC reflᶠ (fzero , w₁)  (fzero , w₂)  x₁ x₂ x₃ s₁₂ s₂₃ s₁₃ = ⊥-elim (nIc fzero (fst x₁))
      teC reflᶠ (fzero , w₁)  (fsuc b , w₂) x₁ x₂ x₃ s₁₂ s₂₃ s₁₃ = refl
      teC reflᶠ (fsuc a , w₁) (fzero , w₂)  x₁ x₂ x₃ s₁₂ s₂₃ s₁₃ = ⊥-elim (nIc (fsuc a) (fst x₁))
      teC reflᶠ (fsuc a , w₁) (fsuc b , w₂) x₁ x₂ x₃ s₁₂ s₂₃ s₁₃ = refl

      cpC : (E : ETc) → FaceG.Cmp.CP ι₁1·123 ι₂1·123 (Hv1 v0c) (Hv1 v1c) (Hv1 v2c) (mv1 v0c) (mv1 v1c) (mv1 v2c) gScT gSmcT gSθ gSmθ gSc gSmc (gTc , gTcm)
                          pS₁c pSm₁c pS₂c pSm₂c (Pkg.trSc X1 Hv1 mv1 E pS₃c) (Pkg.trSmc X1 Hv1 mv1 E pS₃c pSm₃c)
                          R₁c C₁c R₂c C₂c (R₃c E) (C₃c E) (D′c E) (teC E)
      cpC reflᶠ a b (fzero , w₃) {g₁ = g₁} hg hf = ⊥-elim (nIc (fst b) (fst g₁))
      cpC reflᶠ a (fzero , w₂) (fsuc c , w₃) {f₁ = f₁} hg hf = ⊥-elim (nIc (fst a) (fst f₁))
      cpC reflᶠ (fzero , w₁)  (fsuc b , w₂) (fsuc c , w₃) {g₁₂ = refl} {refl} {g₁₃} {refl} {refl} {f₁₃} refl refl = refl
      cpC reflᶠ (fsuc a , w₁) (fsuc b , w₂) (fsuc c , w₃) {g₁₂ = refl} {refl} {g₁₃} {refl} {refl} {f₁₃} refl refl = refl

      -- The edge paths (shared by every face through the edge) and the side.
      e₁c = EM.Sp.AtD.AtL.e·cT k n hn' X' F' φ' t p w θ nIc nIU nIT
      e₂c = EM.Sp.AtD.AtL.e·TT′·1 k n hn' X' F' φ' t p w θ nIc nIU nIT
      e₃c : (E : ETc) → _
      e₃c E = Edge.ePath (Hv1 v0c) (Hv1 v2c) (mv1 v0c) (mv1 v2c) (λ a → ι₂1·123 (ι₁1·123 a)) gSc gSmc (Pkg.trSc X1 Hv1 mv1 E pS₃c) (Pkg.trSmc X1 Hv1 mv1 E pS₃c pSm₃c) (R₃c E) (C₃c E)

      σc : (E : ETc) → _
      σc E = FaceG.Cmp.sideG ι₁1·123 ι₂1·123 (Hv1 v0c) (Hv1 v1c) (Hv1 v2c) (mv1 v0c) (mv1 v1c) (mv1 v2c) gScT gSmcT gSθ gSmθ gSc gSmc (gTc , gTcm)
               pS₁c pSm₁c R₁c C₁c pS₂c pSm₂c R₂c C₂c
               (Pkg.trSc X1 Hv1 mv1 E pS₃c) (Pkg.trSmc X1 Hv1 mv1 E pS₃c pSm₃c) (R₃c E) (C₃c E)
               (D′c E) (teC E) (cpC E)

      -- NatTri's context triangles: the given ones over Setup.Vertices's
      -- packages to those over GCR's at the restated side (the cells
      -- carried along e₁c, e₂c, e₃c), and back; then toCc / fromCc.
      toGc : _
      toGc = FaceG.toG ι₁1·123 ι₂1·123 (Hv1 v0c) (Hv1 v1c) (Hv1 v2c) (mv1 v0c) (mv1 v1c) (mv1 v2c) e₁c e₂c (e₃c E1·123) (σc E1·123)

      ----------------------------------------------------------------
      -- T_U: the given triangles onto GCR's packages.

      v0U = (s123 ⊙ᵉ e01) ⊙ᵉ ν₀ ₑ1
      v1U = (s123 ⊙ᵉ e01) ⊙ᵉ ν₁'
      v2U = (s123 ⊙ᵉ e12) ⊙ᵉ ν₁'

      gSUT = TR.Sp.AtD.AtL.SUT k n hn' X' F' φ' t p w θ nIc nIU nIT
      gSmUT = TR.Sp.AtD.AtL.SmUT k n hn' X' F' φ' t p w θ nIc nIU nIT
      gSθU = TR.Sp.AtD.AtL.Sθ k n hn' X' F' φ' t p w θ nIc nIU nIT
      gSmθU = TR.Sp.AtD.AtL.Smθ k n hn' X' F' φ' t p w θ nIc nIU nIT
      gSU = TR.Sp.AtD.AtL.SU k n hn' X' F' φ' t p w θ nIc nIU nIT
      gSmU = TR.Sp.AtD.AtL.SmU k n hn' X' F' φ' t p w θ nIc nIU nIT
      gTU = TR.Sp.AtD.AtL.TU k n hn' X' F' φ' t p w θ nIc nIU nIT
      gTUm = TR.Sp.AtD.AtL.TUm k n hn' X' F' φ' t p w θ nIc nIU nIT

      pS₁U = EM.Sp.AtD.AtL.pS·UT k n hn' X' F' φ' t p w θ nIc nIU nIT
      pSm₁U = EM.Sp.AtD.AtL.pSm·UT k n hn' X' F' φ' t p w θ nIc nIU nIT
      pS₂U = EM.Sp.AtD.AtL.pS·TT′·2 k n hn' X' F' φ' t p w θ nIc nIU nIT
      pSm₂U = EM.Sp.AtD.AtL.pSm·TT′·2 k n hn' X' F' φ' t p w θ nIc nIU nIT
      pS₃U = CCF.S₃ X2 Hv2 mv2 mY2 ι₁2·123 G₁2·123 GY₁2·123 M₁2·123 Y₁2·123 ι₂2·123 G₂2·123 GY₂2·123 M₂2·123 Y₂2·123
      pSm₃U = CCF.Sm₃ X2 Hv2 mv2 mY2 ι₁2·123 G₁2·123 GY₁2·123 M₁2·123 Y₁2·123 ι₂2·123 G₂2·123 GY₂2·123 M₂2·123 Y₂2·123

      R₁U = EM.Sp.AtD.AtL.R·UT k n hn' X' F' φ' t p w θ nIc nIU nIT

      C₁U = EM.Sp.AtD.AtL.C·UT k n hn' X' F' φ' t p w θ nIc nIU nIT

      R₂U = EM.Sp.AtD.AtL.R·TT′·2 k n hn' X' F' φ' t p w θ nIc nIU nIT

      C₂U = EM.Sp.AtD.AtL.C·TT′·2 k n hn' X' F' φ' t p w θ nIc nIU nIT

      -- The composite edge (c, T′): the moved package against GCR's,
      -- moved along the composite equation E (outer K: match reflᶠ).
      ETU : SSet
      ETU = _≡ᶠ_ {A = X2 v0U → X2 v2U} (λ a → ι₂2·123 (ι₁2·123 a)) (λ a → ι₂2·123 (ι₁2·123 a))

      R₃U : (E : ETU) → Pk.RelEq (Hv2 v0U) (Hv2 v2U) (mv2 v0U) (mv2 v2U) (λ a → ι₂2·123 (ι₁2·123 a)) gSU (Pkg.trSc X2 Hv2 mv2 E pS₃U)
      R₃U reflᶠ (fzero , u₁)  (fzero , u₂)  u u' = ⊥-elim (nIU fzero (fst u))
      R₃U reflᶠ (fzero , u₁)  (fsuc b , u₂) u u' = refl
      R₃U reflᶠ (fsuc a , u₁) (fzero , u₂)  u u' = ⊥-elim (nIU (fsuc a) (fst u))
      R₃U reflᶠ (fsuc a , u₁) (fsuc b , u₂) u u' = refl

      C₃U : (E : ETU) → Pk.CloEq (Hv2 v0U) (Hv2 v2U) (mv2 v0U) (mv2 v2U) (λ a → ι₂2·123 (ι₁2·123 a)) gSU (Pkg.trSc X2 Hv2 mv2 E pS₃U) (R₃U E) gSmU (Pkg.trSmc X2 Hv2 mv2 E pS₃U pSm₃U)
      C₃U reflᶠ a b (fzero , u₃) {g'} s₁ s₂ = ⊥-elim (nIU (fst b) (fst g'))
      C₃U reflᶠ a (fzero , u₂) (fsuc c , u₃) {f' = f'} s₁ s₂ = ⊥-elim (nIU (fst a) (fst f'))
      C₃U reflᶠ (fzero , u₁)  (fsuc b , u₂) (fsuc c , u₃) refl refl = refl
      C₃U reflᶠ (fsuc a , u₁) (fsuc b , u₂) (fsuc c , u₃) refl refl = refl

      -- The restated side, moved along E.
      D′U : (E : ETU) → _
      D′U E = CCF.At.Gv.mvSide X2 Hv2 mv2 mY2 ι₁2·123 G₁2·123 GY₁2·123 M₁2·123 Y₁2·123 ι₂2·123 G₂2·123 GY₂2·123 M₂2·123 Y₂2·123 GY₃2·123 Y₃2·123 (TU′ , TUm′) d₀U E

      teU : (E : ETU) → FaceG.Cmp.TE ι₁2·123 ι₂2·123 (Hv2 v0U) (Hv2 v1U) (Hv2 v2U) (mv2 v0U) (mv2 v1U) (mv2 v2U) gSUT gSmUT gSθU gSmθU gSU gSmU (gTU , gTUm)
                          pS₁U pS₂U (Pkg.trSc X2 Hv2 mv2 E pS₃U) R₁U R₂U (R₃U E) (fst (D′U E))
      teU reflᶠ (fzero , u₁)  (fzero , u₂)  x₁ x₂ x₃ s₁₂ s₂₃ s₁₃ = ⊥-elim (nIU fzero (fst x₁))
      teU reflᶠ (fzero , u₁)  (fsuc b , u₂) x₁ x₂ x₃ s₁₂ s₂₃ s₁₃ = refl
      teU reflᶠ (fsuc a , u₁) (fzero , u₂)  x₁ x₂ x₃ s₁₂ s₂₃ s₁₃ = ⊥-elim (nIU (fsuc a) (fst x₁))
      teU reflᶠ (fsuc a , u₁) (fsuc b , u₂) x₁ x₂ x₃ s₁₂ s₂₃ s₁₃ = refl

      cpU : (E : ETU) → FaceG.Cmp.CP ι₁2·123 ι₂2·123 (Hv2 v0U) (Hv2 v1U) (Hv2 v2U) (mv2 v0U) (mv2 v1U) (mv2 v2U) gSUT gSmUT gSθU gSmθU gSU gSmU (gTU , gTUm)
                          pS₁U pSm₁U pS₂U pSm₂U (Pkg.trSc X2 Hv2 mv2 E pS₃U) (Pkg.trSmc X2 Hv2 mv2 E pS₃U pSm₃U)
                          R₁U C₁U R₂U C₂U (R₃U E) (C₃U E) (D′U E) (teU E)
      cpU reflᶠ a b (fzero , u₃) {g₁ = g₁} hg hf = ⊥-elim (nIU (fst b) (fst g₁))
      cpU reflᶠ a (fzero , u₂) (fsuc c , u₃) {f₁ = f₁} hg hf = ⊥-elim (nIU (fst a) (fst f₁))
      cpU reflᶠ (fzero , u₁)  (fsuc b , u₂) (fsuc c , u₃) {g₁₂ = refl} {refl} {g₁₃} {refl} {refl} {f₁₃} refl refl = refl
      cpU reflᶠ (fsuc a , u₁) (fsuc b , u₂) (fsuc c , u₃) {g₁₂ = refl} {refl} {g₁₃} {refl} {refl} {f₁₃} refl refl = refl

      -- The edge paths (shared by every face through the edge) and the side.
      e₁U = EM.Sp.AtD.AtL.e·UT k n hn' X' F' φ' t p w θ nIc nIU nIT
      e₂U = EM.Sp.AtD.AtL.e·TT′·2 k n hn' X' F' φ' t p w θ nIc nIU nIT
      e₃U : (E : ETU) → _
      e₃U E = Edge.ePath (Hv2 v0U) (Hv2 v2U) (mv2 v0U) (mv2 v2U) (λ a → ι₂2·123 (ι₁2·123 a)) gSU gSmU (Pkg.trSc X2 Hv2 mv2 E pS₃U) (Pkg.trSmc X2 Hv2 mv2 E pS₃U pSm₃U) (R₃U E) (C₃U E)

      σU : (E : ETU) → _
      σU E = FaceG.Cmp.sideG ι₁2·123 ι₂2·123 (Hv2 v0U) (Hv2 v1U) (Hv2 v2U) (mv2 v0U) (mv2 v1U) (mv2 v2U) gSUT gSmUT gSθU gSmθU gSU gSmU (gTU , gTUm)
               pS₁U pSm₁U R₁U C₁U pS₂U pSm₂U R₂U C₂U
               (Pkg.trSc X2 Hv2 mv2 E pS₃U) (Pkg.trSmc X2 Hv2 mv2 E pS₃U pSm₃U) (R₃U E) (C₃U E)
               (D′U E) (teU E) (cpU E)

      -- NatTri's context triangles: the given ones over Setup.Vertices's
      -- packages to those over GCR's at the restated side (the cells
      -- carried along e₁U, e₂U, e₃U), and back; then toCc / fromCc.
      toGU : _
      toGU = FaceG.toG ι₁2·123 ι₂2·123 (Hv2 v0U) (Hv2 v1U) (Hv2 v2U) (mv2 v0U) (mv2 v1U) (mv2 v2U) e₁U e₂U (e₃U E2·123) (σU E2·123)
