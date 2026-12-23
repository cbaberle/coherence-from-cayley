{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- The given triangle relation at (U, U′, T′), a face of chain 3, agrees with
-- the model's, along paths between their data at the three edges.
--
-- The method is that of Step03, with one more path to compute: the closure
-- at the composite edge (U, T′).
--
--   e·UU′, e·U′T′   the consecutive edges' paths, SHARED
--                   (GivenTriangles.Step02);
--   R₃, C₃ E        the composite edge (U, T′) through U′: the given SD
--                   against the chain's composite package moved along E
--                   (outer K: match reflᶠ); the relations agree on the nose,
--                   the closures at refl witnesses by μ-apid (the chain's
--                   composite closure is ap id μx ∙ refl, the given one μx);
--   D′ E            GivenTriangles.ClosureConditionFaces's restated side
--                   (TD, TDm′) moved along E;
--   te, cp          the given side (TD, TDm) against it: the relations
--                   are the same (refl), the closures by cpμ, a J on μx
--                   (TDm is ∙-unitʳ μx, TDm′ is ap (_∙ refl) (sym (ap-id
--                   μx)), and C₃ is μ-apid μx);
--   e₃, σ           the composite edge's path and the side's.
------------------------------------------------------------------------

module Cayley.Comparison.Cube.GivenTriangles.Step04 where

open import Cayley.Foundations.Prelude
open import Cayley.Instances.SemiSimplicialTypes using (_<_ ; fzero ; Δ₊)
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
open import Cayley.Comparison.Model.Letters.Base using (ₑ1 ; ₑ3 ; e01 ; e12)
open import Cayley.Comparison.Model.Nerve.Coercions using (module Pkg)
open import Cayley.Comparison.Cube.Setup.GraphPackages using (module Pk)
open import Cayley.Comparison.Cube.GivenTriangles.Step01 using (module Edge ; module FaceG ; tr3)
open import Cayley.Comparison.Cube.GivenTriangles.ClosureCondition using (module CCF)
open import Cayley.Comparison.Cube.GivenTriangles.CanonicalPointsReductions using (ap-id)
open import Cayley.Comparison.Cube.GivenTriangles.Step02 using (μ-apid)
import Cayley.Comparison.Cube.GivenTriangles.Step02 as EM
import Cayley.Comparison.Cube.GivenTriangles.ClosureConditionFaces as CF
import Cayley.Comparison.Cube.Setup.Triangles as TR

-- D's closures: TDm carried along μ-apid is TDm′.
cpμ : {A : Set} {x y : A} (m : x ≡ y)
    → tr3 (λ (s₁ : x ≡ y) (s₂ : y ≡ y) (s₃ : x ≡ y) → s₁ ∙ s₂ ≡ s₃) refl refl (μ-apid m) (∙-unitʳ m)
      ≡ ap (λ q → q ∙ refl) (sym (ap-id m))
cpμ refl = refl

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

      s123 : Thᵉ ₑ3 (suc ₑ3)
      s123 = skip (keep (keep (keep done)))

      ----------------------------------------------------------------
      -- References: vertices, chains (GivenTriangles.Step02), faces
      -- (GivenTriangles.ClosureConditionFaces).

      HU = EM.Sp.AtD.AtL.HU k n hn' X' F' φ' t p w θ nIc nIU nIT
      mU = EM.Sp.AtD.AtL.mU k n hn' X' F' φ' t p w θ nIc nIU nIT
      HU' = EM.Sp.AtD.AtL.HU' k n hn' X' F' φ' t p w θ nIc nIU nIT
      mU' = EM.Sp.AtD.AtL.mU' k n hn' X' F' φ' t p w θ nIc nIU nIT
      HT' = EM.Sp.AtD.AtL.HT' k n hn' X' F' φ' t p w θ nIc nIU nIT
      mT' = EM.Sp.AtD.AtL.mT' k n hn' X' F' φ' t p w θ nIc nIU nIT
      ιx = EM.Sp.AtD.AtL.ιx k n hn' X' F' φ' t p w θ nIc nIU nIT
      ιU'T' = EM.Sp.AtD.AtL.ιU'T' k n hn' X' F' φ' t p w θ nIc nIU nIT
      X3 = EM.Sp.AtD.AtL.X3 k n hn' X' F' φ' t p w θ nIc nIU nIT
      Hv3 = EM.Sp.AtD.AtL.Hv3 k n hn' X' F' φ' t p w θ nIc nIU nIT
      mv3 = EM.Sp.AtD.AtL.mv3 k n hn' X' F' φ' t p w θ nIc nIU nIT
      mY3 = EM.Sp.AtD.AtL.mY3 k n hn' X' F' φ' t p w θ nIc nIU nIT

      gS·UU′ = EM.Sp.AtD.AtL.gS·UU′ k n hn' X' F' φ' t p w θ nIc nIU nIT
      gSm·UU′ = EM.Sp.AtD.AtL.gSm·UU′ k n hn' X' F' φ' t p w θ nIc nIU nIT
      pS·UU′ = EM.Sp.AtD.AtL.pS·UU′ k n hn' X' F' φ' t p w θ nIc nIU nIT
      pSm·UU′ = EM.Sp.AtD.AtL.pSm·UU′ k n hn' X' F' φ' t p w θ nIc nIU nIT
      R·UU′ = EM.Sp.AtD.AtL.R·UU′ k n hn' X' F' φ' t p w θ nIc nIU nIT
      C·UU′ = EM.Sp.AtD.AtL.C·UU′ k n hn' X' F' φ' t p w θ nIc nIU nIT
      e·UU′ = EM.Sp.AtD.AtL.e·UU′ k n hn' X' F' φ' t p w θ nIc nIU nIT
      gS·U′T′ = EM.Sp.AtD.AtL.gS·U′T′ k n hn' X' F' φ' t p w θ nIc nIU nIT
      gSm·U′T′ = EM.Sp.AtD.AtL.gSm·U′T′ k n hn' X' F' φ' t p w θ nIc nIU nIT
      pS·U′T′ = EM.Sp.AtD.AtL.pS·U′T′ k n hn' X' F' φ' t p w θ nIc nIU nIT
      pSm·U′T′ = EM.Sp.AtD.AtL.pSm·U′T′ k n hn' X' F' φ' t p w θ nIc nIU nIT
      R·U′T′ = EM.Sp.AtD.AtL.R·U′T′ k n hn' X' F' φ' t p w θ nIc nIU nIT
      C·U′T′ = EM.Sp.AtD.AtL.C·U′T′ k n hn' X' F' φ' t p w θ nIc nIU nIT
      e·U′T′ = EM.Sp.AtD.AtL.e·U′T′ k n hn' X' F' φ' t p w θ nIc nIU nIT
      gS·UT′D = EM.Sp.AtD.AtL.gS·UT′D k n hn' X' F' φ' t p w θ nIc nIU nIT
      gSm·UT′D = EM.Sp.AtD.AtL.gSm·UT′D k n hn' X' F' φ' t p w θ nIc nIU nIT

      ι₁3·123 = CF.Sp.AtD.AtL.ι₁3·123 k n hn' X' F' φ' t p w θ nIc nIU nIT
      G₁3·123 = CF.Sp.AtD.AtL.G₁3·123 k n hn' X' F' φ' t p w θ nIc nIU nIT
      GY₁3·123 = CF.Sp.AtD.AtL.GY₁3·123 k n hn' X' F' φ' t p w θ nIc nIU nIT
      M₁3·123 = CF.Sp.AtD.AtL.M₁3·123 k n hn' X' F' φ' t p w θ nIc nIU nIT
      Y₁3·123 = CF.Sp.AtD.AtL.Y₁3·123 k n hn' X' F' φ' t p w θ nIc nIU nIT
      ι₂3·123 = CF.Sp.AtD.AtL.ι₂3·123 k n hn' X' F' φ' t p w θ nIc nIU nIT
      G₂3·123 = CF.Sp.AtD.AtL.G₂3·123 k n hn' X' F' φ' t p w θ nIc nIU nIT
      GY₂3·123 = CF.Sp.AtD.AtL.GY₂3·123 k n hn' X' F' φ' t p w θ nIc nIU nIT
      M₂3·123 = CF.Sp.AtD.AtL.M₂3·123 k n hn' X' F' φ' t p w θ nIc nIU nIT
      Y₂3·123 = CF.Sp.AtD.AtL.Y₂3·123 k n hn' X' F' φ' t p w θ nIc nIU nIT
      GY₃3·123 = CF.Sp.AtD.AtL.GY₃3·123 k n hn' X' F' φ' t p w θ nIc nIU nIT
      Y₃3·123 = CF.Sp.AtD.AtL.Y₃3·123 k n hn' X' F' φ' t p w θ nIc nIU nIT
      E3·123 = CF.Sp.AtD.AtL.E3·123 k n hn' X' F' φ' t p w θ nIc nIU nIT
      D′D = CF.Sp.AtD.AtL.D′ k n hn' X' F' φ' t p w θ nIc nIU nIT
      d₀D = CF.Sp.AtD.AtL.d₀D k n hn' X' F' φ' t p w θ nIc nIU nIT

      ----------------------------------------------------------------
      -- D = (U, U′, T′): chain 3, face 123.

      gT3·123 = TR.Sp.AtD.AtL.TD k n hn' X' F' φ' t p w θ nIc nIU nIT
      gTm3·123 = TR.Sp.AtD.AtL.TDm k n hn' X' F' φ' t p w θ nIc nIU nIT

      ET3·123 : SSet
      ET3·123 = _≡ᶠ_ {A = X3 ((s123 ⊙ᵉ e01) ⊙ᵉ ν₀ ₑ1) → X3 ((s123 ⊙ᵉ e12) ⊙ᵉ ν₁')} (λ a → ι₂3·123 (ι₁3·123 a)) (λ a → ι₂3·123 (ι₁3·123 a))

      pS₃3·123 = CCF.S₃ X3 Hv3 mv3 mY3 ι₁3·123 G₁3·123 GY₁3·123 M₁3·123 Y₁3·123 ι₂3·123 G₂3·123 GY₂3·123 M₂3·123 Y₂3·123
      pSm₃3·123 = CCF.Sm₃ X3 Hv3 mv3 mY3 ι₁3·123 G₁3·123 GY₁3·123 M₁3·123 Y₁3·123 ι₂3·123 G₂3·123 GY₂3·123 M₂3·123 Y₂3·123

      R₃3·123 : (E : ET3·123) → Pk.RelEq HU HT' mU mT' (λ a → ιU'T' (ιx a)) gS·UT′D (Pkg.trSc X3 Hv3 mv3 E pS₃3·123)
      R₃3·123 reflᶠ a b u u' = refl

      C₃3·123 : (E : ET3·123) → Pk.CloEq HU HT' mU mT' (λ a → ιU'T' (ιx a)) gS·UT′D (Pkg.trSc X3 Hv3 mv3 E pS₃3·123) (R₃3·123 E) gSm·UT′D (Pkg.trSmc X3 Hv3 mv3 E pS₃3·123 pSm₃3·123)
      C₃3·123 reflᶠ a b c refl refl = μ-apid _

      D′3·123 : (E : ET3·123) → _
      D′3·123 E = CCF.At.Gv.mvSide X3 Hv3 mv3 mY3 ι₁3·123 G₁3·123 GY₁3·123 M₁3·123 Y₁3·123 ι₂3·123 G₂3·123 GY₂3·123 M₂3·123 Y₂3·123 GY₃3·123 Y₃3·123 D′D d₀D E

      te3·123 : (E : ET3·123) → FaceG.Cmp.TE ιx ιU'T' HU HU' HT' mU mU' mT' gS·UU′ gSm·UU′ gS·U′T′ gSm·U′T′ gS·UT′D gSm·UT′D (gT3·123 , gTm3·123)
                pS·UU′ pS·U′T′ (Pkg.trSc X3 Hv3 mv3 E pS₃3·123) R·UU′ R·U′T′ (R₃3·123 E) (fst (D′3·123 E))
      te3·123 reflᶠ a b x₁ x₂ x₃ s₁₂ s₂₃ s₁₃ = refl

      cp3·123 : (E : ET3·123) → FaceG.Cmp.CP ιx ιU'T' HU HU' HT' mU mU' mT' gS·UU′ gSm·UU′ gS·U′T′ gSm·U′T′ gS·UT′D gSm·UT′D (gT3·123 , gTm3·123)
                pS·UU′ pSm·UU′ pS·U′T′ pSm·U′T′ (Pkg.trSc X3 Hv3 mv3 E pS₃3·123) (Pkg.trSmc X3 Hv3 mv3 E pS₃3·123 pSm₃3·123)
                R·UU′ C·UU′ R·U′T′ C·U′T′ (R₃3·123 E) (C₃3·123 E) (D′3·123 E) (te3·123 E)
      cp3·123 reflᶠ a b c {g₁₂ = refl} {refl} {g₁₃} {refl} {refl} {f₁₃} refl refl = cpμ _

      e₃3·123 : (E : ET3·123) → _
      e₃3·123 E = Edge.ePath HU HT' mU mT' (λ a → ιU'T' (ιx a)) gS·UT′D gSm·UT′D (Pkg.trSc X3 Hv3 mv3 E pS₃3·123) (Pkg.trSmc X3 Hv3 mv3 E pS₃3·123 pSm₃3·123) (R₃3·123 E) (C₃3·123 E)

      σ3·123 : (E : ET3·123) → _
      σ3·123 E = FaceG.Cmp.sideG ιx ιU'T' HU HU' HT' mU mU' mT' gS·UU′ gSm·UU′ gS·U′T′ gSm·U′T′ gS·UT′D gSm·UT′D (gT3·123 , gTm3·123)
                 pS·UU′ pSm·UU′ R·UU′ C·UU′ pS·U′T′ pSm·U′T′ R·U′T′ C·U′T′
                 (Pkg.trSc X3 Hv3 mv3 E pS₃3·123) (Pkg.trSmc X3 Hv3 mv3 E pS₃3·123 pSm₃3·123) (R₃3·123 E) (C₃3·123 E) (D′3·123 E) (te3·123 E) (cp3·123 E)
