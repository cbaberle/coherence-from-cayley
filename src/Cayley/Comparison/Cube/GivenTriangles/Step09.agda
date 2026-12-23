{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- The triangle relation at (L, U, U′) that hypothesis (R2) supplies agrees
-- with the model's, along paths at the three edges.
--
-- TopParts constructs this triangle in the opposite orientation, which is
-- corrected first.
--
-- The given side is TopParts.Triangle's Tl, Tlm at x_θ (the ternary data of
-- ι_x ∘ ι⊤ = ι, whose triangles of cells the tower for (R2) carries), in the
-- reversed orientation r₁₃ ≡ r₁₂ ∙ r₂₃.  Its packages are the cube's by
-- conversion, so rTl, rTlm are the names of TopParts.Triangle retyped.
--
--   TXn, TXnm    the side in the cube's orientation p₁₂ ∙ p₂₃ ≡ p₁₃ (closure
--                refl: the composite closure out of L is refl at refl
--                witnesses, μx being refl at L's images);
--   rSide        (rTl, rTlm) ≡ (TXn, TXnm):
--                GivenTriangles.CanonicalPoints.TlSide.sidePath along sym,
--                fibrewise; Compat is refl after matching;
--   R₃, C₃ E     the composite edge L → U′ (the given package against the
--                chain's composite moved along E; outer K): refl, refl;
--   te, cp       TXn against GivenTriangles.ClosureConditionFaces's restated
--                side D′: refl, refl;
--   e₃, σ        the composite edge's path and the side's;
--   σR           the side of TopParts.Triangle, carried along the edge
--                paths, is D′ (ap trSide3 rSide ∙ σ).
------------------------------------------------------------------------

module Cayley.Comparison.Cube.GivenTriangles.Step09 where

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
open import Cayley.Comparison.Naturality.Triangles.Generic using (Tri)
open import Cayley.Comparison.Cube.Setup.TriangleHomotopy using (TlmTy)
open import Cayley.Comparison.Cube.Setup.GraphPackages using (module Pk)
open import Cayley.Comparison.Cube.GivenTriangles.CanonicalPoints using (FamEq ; module TlSide)
open import Cayley.Comparison.Cube.GivenTriangles.Step01 using (module Edge ; module FaceG)
open import Cayley.Comparison.Cube.GivenTriangles.ClosureCondition using (module CCF)
import Cayley.Comparison.Cube.GivenTriangles.Step02 as EM
import Cayley.Comparison.Cube.GivenTriangles.ClosureConditionFaces as CF
import Cayley.Comparison.Cube.Setup.Triangles as TR
import Cayley.Comparison.Naturality.TopParts.Triangle as R2T

-- Path inversion as an equivalence.
symE : {A : Set} {x y : A} → (x ≡ y) ≃ (y ≡ x)
symE = sym , qinv→isEquiv sym ss ss
  where
    ss : {A : Set} {x y : A} (q : x ≡ y) → sym (sym q) ≡ q
    ss refl = refl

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

      s012 : Thᵉ ₑ3 (suc ₑ3)
      s012 = keep (keep (keep (skip done)))

      ----------------------------------------------------------------
      -- References: vertices and chain 3's edges (GivenTriangles.Step02), the
      -- face (GivenTriangles.ClosureConditionFaces).

      ObL = TR.Sp.AtD.AtL.ObL k n hn' X' F' φ' t p w θ nIc nIU nIT
      HL = EM.Sp.AtD.AtL.HL k n hn' X' F' φ' t p w θ nIc nIU nIT
      mL = EM.Sp.AtD.AtL.mL k n hn' X' F' φ' t p w θ nIc nIU nIT
      HU = EM.Sp.AtD.AtL.HU k n hn' X' F' φ' t p w θ nIc nIU nIT
      mU = EM.Sp.AtD.AtL.mU k n hn' X' F' φ' t p w θ nIc nIU nIT
      HU' = EM.Sp.AtD.AtL.HU' k n hn' X' F' φ' t p w θ nIc nIU nIT
      mU' = EM.Sp.AtD.AtL.mU' k n hn' X' F' φ' t p w θ nIc nIU nIT
      ιLU = EM.Sp.AtD.AtL.ιLU k n hn' X' F' φ' t p w θ nIc nIU nIT
      ιx = EM.Sp.AtD.AtL.ιx k n hn' X' F' φ' t p w θ nIc nIU nIT
      X3 = EM.Sp.AtD.AtL.X3 k n hn' X' F' φ' t p w θ nIc nIU nIT
      Hv3 = EM.Sp.AtD.AtL.Hv3 k n hn' X' F' φ' t p w θ nIc nIU nIT
      mv3 = EM.Sp.AtD.AtL.mv3 k n hn' X' F' φ' t p w θ nIc nIU nIT
      mY3 = EM.Sp.AtD.AtL.mY3 k n hn' X' F' φ' t p w θ nIc nIU nIT

      gS·LU·3 = EM.Sp.AtD.AtL.gS·LU·3 k n hn' X' F' φ' t p w θ nIc nIU nIT
      gSm·LU·3 = EM.Sp.AtD.AtL.gSm·LU·3 k n hn' X' F' φ' t p w θ nIc nIU nIT
      pS·LU·3 = EM.Sp.AtD.AtL.pS·LU·3 k n hn' X' F' φ' t p w θ nIc nIU nIT
      pSm·LU·3 = EM.Sp.AtD.AtL.pSm·LU·3 k n hn' X' F' φ' t p w θ nIc nIU nIT
      R·LU·3 = EM.Sp.AtD.AtL.R·LU·3 k n hn' X' F' φ' t p w θ nIc nIU nIT
      C·LU·3 = EM.Sp.AtD.AtL.C·LU·3 k n hn' X' F' φ' t p w θ nIc nIU nIT
      e·LU·3 = EM.Sp.AtD.AtL.e·LU·3 k n hn' X' F' φ' t p w θ nIc nIU nIT
      gS·UU′ = EM.Sp.AtD.AtL.gS·UU′ k n hn' X' F' φ' t p w θ nIc nIU nIT
      gSm·UU′ = EM.Sp.AtD.AtL.gSm·UU′ k n hn' X' F' φ' t p w θ nIc nIU nIT
      pS·UU′ = EM.Sp.AtD.AtL.pS·UU′ k n hn' X' F' φ' t p w θ nIc nIU nIT
      pSm·UU′ = EM.Sp.AtD.AtL.pSm·UU′ k n hn' X' F' φ' t p w θ nIc nIU nIT
      R·UU′ = EM.Sp.AtD.AtL.R·UU′ k n hn' X' F' φ' t p w θ nIc nIU nIT
      C·UU′ = EM.Sp.AtD.AtL.C·UU′ k n hn' X' F' φ' t p w θ nIc nIU nIT
      e·UU′ = EM.Sp.AtD.AtL.e·UU′ k n hn' X' F' φ' t p w θ nIc nIU nIT
      gS·LU′ = EM.Sp.AtD.AtL.gS·LU′ k n hn' X' F' φ' t p w θ nIc nIU nIT
      gSm·LU′ = EM.Sp.AtD.AtL.gSm·LU′ k n hn' X' F' φ' t p w θ nIc nIU nIT

      ι₁3·012 = CF.Sp.AtD.AtL.ι₁3·012 k n hn' X' F' φ' t p w θ nIc nIU nIT
      G₁3·012 = CF.Sp.AtD.AtL.G₁3·012 k n hn' X' F' φ' t p w θ nIc nIU nIT
      GY₁3·012 = CF.Sp.AtD.AtL.GY₁3·012 k n hn' X' F' φ' t p w θ nIc nIU nIT
      M₁3·012 = CF.Sp.AtD.AtL.M₁3·012 k n hn' X' F' φ' t p w θ nIc nIU nIT
      Y₁3·012 = CF.Sp.AtD.AtL.Y₁3·012 k n hn' X' F' φ' t p w θ nIc nIU nIT
      ι₂3·012 = CF.Sp.AtD.AtL.ι₂3·012 k n hn' X' F' φ' t p w θ nIc nIU nIT
      G₂3·012 = CF.Sp.AtD.AtL.G₂3·012 k n hn' X' F' φ' t p w θ nIc nIU nIT
      GY₂3·012 = CF.Sp.AtD.AtL.GY₂3·012 k n hn' X' F' φ' t p w θ nIc nIU nIT
      M₂3·012 = CF.Sp.AtD.AtL.M₂3·012 k n hn' X' F' φ' t p w θ nIc nIU nIT
      Y₂3·012 = CF.Sp.AtD.AtL.Y₂3·012 k n hn' X' F' φ' t p w θ nIc nIU nIT
      GY₃3·012 = CF.Sp.AtD.AtL.GY₃3·012 k n hn' X' F' φ' t p w θ nIc nIU nIT
      Y₃3·012 = CF.Sp.AtD.AtL.Y₃3·012 k n hn' X' F' φ' t p w θ nIc nIU nIT
      E3·012 = CF.Sp.AtD.AtL.E3·012 k n hn' X' F' φ' t p w θ nIc nIU nIT
      Tl3·012 = CF.Sp.AtD.AtL.Tl3·012 k n hn' X' F' φ' t p w θ nIc nIU nIT
      Tlm3·012 = CF.Sp.AtD.AtL.Tlm3·012 k n hn' X' F' φ' t p w θ nIc nIU nIT
      d₀3·012 = CF.Sp.AtD.AtL.d₀3·012 k n hn' X' F' φ' t p w θ nIc nIU nIT

      xθ : X' fzero
      xθ = fst (w θ)

      ----------------------------------------------------------------
      -- The given side: TopParts.Triangle's, over the cube's packages.

      rTl : (a b : ObL) → Tri (gS·LU·3 a b) (gS·UU′ (ιLU a) (ιLU b)) (gS·LU′ a b)
      rTl = R2T.AtX.AtTop'.Tl k X' F' φ' (λ _ → nIU) xθ

      rTlm : TlmTy ιLU ιx HL HU HU' mL mU mU' gS·LU·3 gSm·LU·3 gS·UU′ gSm·UU′ gS·LU′ gSm·LU′ rTl
      rTlm = R2T.AtX.AtTop'.Tlm k X' F' φ' (λ _ → nIU) xθ

      ----------------------------------------------------------------
      -- In the cube's orientation.

      TXn : (a b : ObL) → Tri (gS·LU·3 a b) (gS·UU′ (ιLU a) (ιLU b)) (gS·LU′ a b)
      TXn a b u₁ u₂ u₃ p₁₂ p₂₃ p₁₃ = p₁₂ ∙ p₂₃ ≡ p₁₃

      TXnm : TlmTy ιLU ιx HL HU HU' mL mU mU' gS·LU·3 gSm·LU·3 gS·UU′ gSm·UU′ gS·LU′ gSm·LU′ TXn
      TXnm a b c {g₁₂ = refl} {refl} {g₁₃} {refl} {refl} {f₁₃} refl refl = refl

      -- The two orientations: a path of sides along sym, fibrewise.
      symFam : FamEq (TlSide.unc ιLU ιx HL HU HU' mL mU mU' gS·LU·3 gSm·LU·3 gS·UU′ gSm·UU′ gS·LU′ gSm·LU′ rTl)
                     (TlSide.unc ιLU ιx HL HU HU' mL mU mU' gS·LU·3 gSm·LU·3 gS·UU′ gSm·UU′ gS·LU′ gSm·LU′ TXn)
      symFam i = symE

      rCompat : TlSide.Compat ιLU ιx HL HU HU' mL mU mU' gS·LU·3 gSm·LU·3 gS·UU′ gSm·UU′ gS·LU′ gSm·LU′ rTl rTlm
                  (TlSide.unc ιLU ιx HL HU HU' mL mU mU' gS·LU·3 gSm·LU·3 gS·UU′ gSm·UU′ gS·LU′ gSm·LU′ TXn) symFam TXnm
      rCompat a b c ((g₂ , refl) , ((g₃ , g₁₃) , refl)) ((f₂ , refl) , ((f₃ , f₁₃) , refl)) refl refl = refl

      rSide : _≡_ {A = TlSide.Side ιLU ιx HL HU HU' mL mU mU' gS·LU·3 gSm·LU·3 gS·UU′ gSm·UU′ gS·LU′ gSm·LU′}
                  (rTl , rTlm) (TXn , TXnm)
      rSide = TlSide.sidePath ιLU ιx HL HU HU' mL mU mU' gS·LU·3 gSm·LU·3 gS·UU′ gSm·UU′ gS·LU′ gSm·LU′ rTl rTlm
                (TlSide.unc ιLU ιx HL HU HU' mL mU mU' gS·LU·3 gSm·LU·3 gS·UU′ gSm·UU′ gS·LU′ gSm·LU′ TXn) symFam TXnm rCompat

      ----------------------------------------------------------------
      -- Onto GCR's packages (the template of GivenTriangles.Step06).

      gT3·012 = TXn
      gTm3·012 = TXnm

      ET3·012 : SSet
      ET3·012 = _≡ᶠ_ {A = X3 ((s012 ⊙ᵉ e01) ⊙ᵉ ν₀ ₑ1) → X3 ((s012 ⊙ᵉ e12) ⊙ᵉ ν₁')} (λ a → ι₂3·012 (ι₁3·012 a)) (λ a → ι₂3·012 (ι₁3·012 a))

      pS₃3·012 = CCF.S₃ X3 Hv3 mv3 mY3 ι₁3·012 G₁3·012 GY₁3·012 M₁3·012 Y₁3·012 ι₂3·012 G₂3·012 GY₂3·012 M₂3·012 Y₂3·012
      pSm₃3·012 = CCF.Sm₃ X3 Hv3 mv3 mY3 ι₁3·012 G₁3·012 GY₁3·012 M₁3·012 Y₁3·012 ι₂3·012 G₂3·012 GY₂3·012 M₂3·012 Y₂3·012

      R₃3·012 : (E : ET3·012) → Pk.RelEq HL HU' mL mU' (λ a → ιx (ιLU a)) gS·LU′ (Pkg.trSc X3 Hv3 mv3 E pS₃3·012)
      R₃3·012 reflᶠ a b u u' = refl

      C₃3·012 : (E : ET3·012) → Pk.CloEq HL HU' mL mU' (λ a → ιx (ιLU a)) gS·LU′ (Pkg.trSc X3 Hv3 mv3 E pS₃3·012) (R₃3·012 E) gSm·LU′ (Pkg.trSmc X3 Hv3 mv3 E pS₃3·012 pSm₃3·012)
      C₃3·012 reflᶠ a b c refl refl = refl

      D′3·012 : (E : ET3·012) → _
      D′3·012 E = CCF.At.Gv.mvSide X3 Hv3 mv3 mY3 ι₁3·012 G₁3·012 GY₁3·012 M₁3·012 Y₁3·012 ι₂3·012 G₂3·012 GY₂3·012 M₂3·012 Y₂3·012 GY₃3·012 Y₃3·012 (Tl3·012 , Tlm3·012) d₀3·012 E

      te3·012 : (E : ET3·012) → FaceG.Cmp.TE ιLU ιx HL HU HU' mL mU mU' gS·LU·3 gSm·LU·3 gS·UU′ gSm·UU′ gS·LU′ gSm·LU′ (gT3·012 , gTm3·012)
                pS·LU·3 pS·UU′ (Pkg.trSc X3 Hv3 mv3 E pS₃3·012) R·LU·3 R·UU′ (R₃3·012 E) (fst (D′3·012 E))
      te3·012 reflᶠ a b x₁ x₂ x₃ s₁₂ s₂₃ s₁₃ = refl

      cp3·012 : (E : ET3·012) → FaceG.Cmp.CP ιLU ιx HL HU HU' mL mU mU' gS·LU·3 gSm·LU·3 gS·UU′ gSm·UU′ gS·LU′ gSm·LU′ (gT3·012 , gTm3·012)
                pS·LU·3 pSm·LU·3 pS·UU′ pSm·UU′ (Pkg.trSc X3 Hv3 mv3 E pS₃3·012) (Pkg.trSmc X3 Hv3 mv3 E pS₃3·012 pSm₃3·012)
                R·LU·3 C·LU·3 R·UU′ C·UU′ (R₃3·012 E) (C₃3·012 E) (D′3·012 E) (te3·012 E)
      cp3·012 reflᶠ a b c {g₁₂ = refl} {refl} {g₁₃} {refl} {refl} {f₁₃} refl refl = refl

      e₃3·012 : (E : ET3·012) → _
      e₃3·012 E = Edge.ePath HL HU' mL mU' (λ a → ιx (ιLU a)) gS·LU′ gSm·LU′ (Pkg.trSc X3 Hv3 mv3 E pS₃3·012) (Pkg.trSmc X3 Hv3 mv3 E pS₃3·012 pSm₃3·012) (R₃3·012 E) (C₃3·012 E)

      σ3·012 : (E : ET3·012) → _
      σ3·012 E = FaceG.Cmp.sideG ιLU ιx HL HU HU' mL mU mU' gS·LU·3 gSm·LU·3 gS·UU′ gSm·UU′ gS·LU′ gSm·LU′ (gT3·012 , gTm3·012)
                 pS·LU·3 pSm·LU·3 R·LU·3 C·LU·3 pS·UU′ pSm·UU′ R·UU′ C·UU′
                 (Pkg.trSc X3 Hv3 mv3 E pS₃3·012) (Pkg.trSmc X3 Hv3 mv3 E pS₃3·012 pSm₃3·012) (R₃3·012 E) (C₃3·012 E) (D′3·012 E) (te3·012 E) (cp3·012 E)

      ----------------------------------------------------------------
      -- From R2T's side in one step: the side path is rSide followed by σ.

      σR : (E : ET3·012) → _
      σR E = ap (FaceG.trSide3 ιLU ιx HL HU HU' mL mU mU' e·LU·3 e·UU′ (e₃3·012 E)) rSide ∙ σ3·012 E
