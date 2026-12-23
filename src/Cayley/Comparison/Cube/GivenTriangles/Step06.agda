{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- At the faces of the three chains through L, except (L, U, U′), the given
-- triangle relation agrees with the model's, along paths at the three edges.
--
-- Everything is refl here, since letters out of L are mapped by the
-- identity.  Step09 treats (L, U, U′).  At each face i·ϕ:
--
--   gT, gTm      the given side: (L, c, T) and (L, U, T) (Squares.Letters's
--                TlB, TlA), (L, c, T′) (Setup.Vertices), (L, T, T′) in
--                chains 1 and 2, (L, U, T′) over SU and over SD
--                (Setup.Triangles), and (L, U′, T′)
--                (SecondPeel.BigConeGlue's TlA);
--   e·…          the two consecutive edges' paths, SHARED
--                (GivenTriangles.Step02);
--   R₃, C₃ E     the composite edge out of L: the given package against the
--                chain's composite moved along E (outer K: match reflᶠ):
--                refl, refl (identity letter maps, refl witnesses);
--   D′ E         GivenTriangles.ClosureConditionFaces's restated side
--                (p₁₂ ∙ p₂₃ ≡ p₁₃, closure refl) moved along E;
--   te, cp       the given side against it: refl, refl;
--   e₃, σ        the composite edge's path and the side's.
--
-- At (L, T, T′) only, where chains 1 and 2 meet, also:
--
--   toG, fromG   the triangles of cells over the given packages and side
--                carried to those over the chain's packages and D′, over the
--                cells carried along the three edge paths, and back;
--   to, from     the same composed with toC and fromC of
--                ClosureConditionFaces;
--   tmT, tmT⁻    Step05's triangles of values along the same paths.
------------------------------------------------------------------------

module Cayley.Comparison.Cube.GivenTriangles.Step06 where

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
open import Cayley.Comparison.Cube.GivenTriangles.Step01 using (module Edge ; module FaceG)
open import Cayley.Comparison.Cube.GivenTriangles.ClosureCondition using (module CCF)
open import Cayley.Comparison.Cube.GivenTriangles.Step02 using ()
open import Cayley.Comparison.Cube.GivenTriangles.Step05 using (module FaceT)
import Cayley.Comparison.Cube.GivenTriangles.Step02 as EM
import Cayley.Comparison.Cube.GivenTriangles.ClosureConditionFaces as CF
import Cayley.Comparison.Cube.Setup.Vertices as BC
import Cayley.Comparison.Cube.Setup.Triangles as TR
import Cayley.Comparison.Naturality.Squares.Letters as SqL
import Cayley.Comparison.Naturality.SecondPeel.BigConeGlue as SqH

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

      ----------------------------------------------------------------
      -- References: vertices, chains (GivenTriangles.Step02), faces
      -- (GivenTriangles.ClosureConditionFaces).

      HL = EM.Sp.AtD.AtL.HL k n hn' X' F' φ' t p w θ nIc nIU nIT
      mL = EM.Sp.AtD.AtL.mL k n hn' X' F' φ' t p w θ nIc nIU nIT
      Hc = EM.Sp.AtD.AtL.Hc k n hn' X' F' φ' t p w θ nIc nIU nIT
      mc = EM.Sp.AtD.AtL.mc k n hn' X' F' φ' t p w θ nIc nIU nIT
      HU = EM.Sp.AtD.AtL.HU k n hn' X' F' φ' t p w θ nIc nIU nIT
      mU = EM.Sp.AtD.AtL.mU k n hn' X' F' φ' t p w θ nIc nIU nIT
      HU' = EM.Sp.AtD.AtL.HU' k n hn' X' F' φ' t p w θ nIc nIU nIT
      mU' = EM.Sp.AtD.AtL.mU' k n hn' X' F' φ' t p w θ nIc nIU nIT
      HT = EM.Sp.AtD.AtL.HT k n hn' X' F' φ' t p w θ nIc nIU nIT
      mT = EM.Sp.AtD.AtL.mT k n hn' X' F' φ' t p w θ nIc nIU nIT
      HT' = EM.Sp.AtD.AtL.HT' k n hn' X' F' φ' t p w θ nIc nIU nIT
      mT' = EM.Sp.AtD.AtL.mT' k n hn' X' F' φ' t p w θ nIc nIU nIT
      ιLc = EM.Sp.AtD.AtL.ιLc k n hn' X' F' φ' t p w θ nIc nIU nIT
      ιLU = EM.Sp.AtD.AtL.ιLU k n hn' X' F' φ' t p w θ nIc nIU nIT
      ιcT = EM.Sp.AtD.AtL.ιcT k n hn' X' F' φ' t p w θ nIc nIU nIT
      ιUT = EM.Sp.AtD.AtL.ιUT k n hn' X' F' φ' t p w θ nIc nIU nIT
      ιx = EM.Sp.AtD.AtL.ιx k n hn' X' F' φ' t p w θ nIc nIU nIT
      ιU'T' = EM.Sp.AtD.AtL.ιU'T' k n hn' X' F' φ' t p w θ nIc nIU nIT
      ιθ = EM.Sp.AtD.AtL.ιθ k n hn' X' F' φ' t p w θ nIc nIU nIT
      ιcT' = EM.Sp.AtD.AtL.ιcT' k n hn' X' F' φ' t p w θ nIc nIU nIT
      ιUT' = EM.Sp.AtD.AtL.ιUT' k n hn' X' F' φ' t p w θ nIc nIU nIT
      ιLT = EM.Sp.AtD.AtL.ιLT k n hn' X' F' φ' t p w θ nIc nIU nIT
      gSLT' = TR.Sp.AtD.AtL.SLT' k n hn' X' F' φ' t p w θ nIc nIU nIT
      gSmLT' = TR.Sp.AtD.AtL.SmLT' k n hn' X' F' φ' t p w θ nIc nIU nIT
      tz = BC.Sp.AtD.AtL.tz k n hn' X' F' φ' t p w θ nIc nIU nIT
      pz = BC.Sp.AtD.AtL.pz k n hn' X' F' φ' t p w θ nIc nIU nIT
      X1 = EM.Sp.AtD.AtL.X1 k n hn' X' F' φ' t p w θ nIc nIU nIT
      Hv1 = EM.Sp.AtD.AtL.Hv1 k n hn' X' F' φ' t p w θ nIc nIU nIT
      mv1 = EM.Sp.AtD.AtL.mv1 k n hn' X' F' φ' t p w θ nIc nIU nIT
      mY1 = EM.Sp.AtD.AtL.mY1 k n hn' X' F' φ' t p w θ nIc nIU nIT
      X2 = EM.Sp.AtD.AtL.X2 k n hn' X' F' φ' t p w θ nIc nIU nIT
      Hv2 = EM.Sp.AtD.AtL.Hv2 k n hn' X' F' φ' t p w θ nIc nIU nIT
      mv2 = EM.Sp.AtD.AtL.mv2 k n hn' X' F' φ' t p w θ nIc nIU nIT
      mY2 = EM.Sp.AtD.AtL.mY2 k n hn' X' F' φ' t p w θ nIc nIU nIT
      X3 = EM.Sp.AtD.AtL.X3 k n hn' X' F' φ' t p w θ nIc nIU nIT
      Hv3 = EM.Sp.AtD.AtL.Hv3 k n hn' X' F' φ' t p w θ nIc nIU nIT
      mv3 = EM.Sp.AtD.AtL.mv3 k n hn' X' F' φ' t p w θ nIc nIU nIT
      mY3 = EM.Sp.AtD.AtL.mY3 k n hn' X' F' φ' t p w θ nIc nIU nIT

      gS·Lc = EM.Sp.AtD.AtL.gS·Lc k n hn' X' F' φ' t p w θ nIc nIU nIT
      gSm·Lc = EM.Sp.AtD.AtL.gSm·Lc k n hn' X' F' φ' t p w θ nIc nIU nIT
      pS·Lc = EM.Sp.AtD.AtL.pS·Lc k n hn' X' F' φ' t p w θ nIc nIU nIT
      pSm·Lc = EM.Sp.AtD.AtL.pSm·Lc k n hn' X' F' φ' t p w θ nIc nIU nIT
      R·Lc = EM.Sp.AtD.AtL.R·Lc k n hn' X' F' φ' t p w θ nIc nIU nIT
      C·Lc = EM.Sp.AtD.AtL.C·Lc k n hn' X' F' φ' t p w θ nIc nIU nIT
      e·Lc = EM.Sp.AtD.AtL.e·Lc k n hn' X' F' φ' t p w θ nIc nIU nIT
      gS·cT = EM.Sp.AtD.AtL.gS·cT k n hn' X' F' φ' t p w θ nIc nIU nIT
      gSm·cT = EM.Sp.AtD.AtL.gSm·cT k n hn' X' F' φ' t p w θ nIc nIU nIT
      pS·cT = EM.Sp.AtD.AtL.pS·cT k n hn' X' F' φ' t p w θ nIc nIU nIT
      pSm·cT = EM.Sp.AtD.AtL.pSm·cT k n hn' X' F' φ' t p w θ nIc nIU nIT
      R·cT = EM.Sp.AtD.AtL.R·cT k n hn' X' F' φ' t p w θ nIc nIU nIT
      C·cT = EM.Sp.AtD.AtL.C·cT k n hn' X' F' φ' t p w θ nIc nIU nIT
      e·cT = EM.Sp.AtD.AtL.e·cT k n hn' X' F' φ' t p w θ nIc nIU nIT
      gS·LT·1 = EM.Sp.AtD.AtL.gS·LT·1 k n hn' X' F' φ' t p w θ nIc nIU nIT
      gSm·LT·1 = EM.Sp.AtD.AtL.gSm·LT·1 k n hn' X' F' φ' t p w θ nIc nIU nIT
      pS·LT·1 = EM.Sp.AtD.AtL.pS·LT·1 k n hn' X' F' φ' t p w θ nIc nIU nIT
      pSm·LT·1 = EM.Sp.AtD.AtL.pSm·LT·1 k n hn' X' F' φ' t p w θ nIc nIU nIT
      R·LT·1 = EM.Sp.AtD.AtL.R·LT·1 k n hn' X' F' φ' t p w θ nIc nIU nIT
      C·LT·1 = EM.Sp.AtD.AtL.C·LT·1 k n hn' X' F' φ' t p w θ nIc nIU nIT
      e·LT·1 = EM.Sp.AtD.AtL.e·LT·1 k n hn' X' F' φ' t p w θ nIc nIU nIT
      gS·cT′ = EM.Sp.AtD.AtL.gS·cT′ k n hn' X' F' φ' t p w θ nIc nIU nIT
      gSm·cT′ = EM.Sp.AtD.AtL.gSm·cT′ k n hn' X' F' φ' t p w θ nIc nIU nIT
      pS·cT′ = EM.Sp.AtD.AtL.pS·cT′ k n hn' X' F' φ' t p w θ nIc nIU nIT
      pSm·cT′ = EM.Sp.AtD.AtL.pSm·cT′ k n hn' X' F' φ' t p w θ nIc nIU nIT
      R·cT′ = EM.Sp.AtD.AtL.R·cT′ k n hn' X' F' φ' t p w θ nIc nIU nIT
      C·cT′ = EM.Sp.AtD.AtL.C·cT′ k n hn' X' F' φ' t p w θ nIc nIU nIT
      e·cT′ = EM.Sp.AtD.AtL.e·cT′ k n hn' X' F' φ' t p w θ nIc nIU nIT
      gS·TT′·1 = EM.Sp.AtD.AtL.gS·TT′·1 k n hn' X' F' φ' t p w θ nIc nIU nIT
      gSm·TT′·1 = EM.Sp.AtD.AtL.gSm·TT′·1 k n hn' X' F' φ' t p w θ nIc nIU nIT
      pS·TT′·1 = EM.Sp.AtD.AtL.pS·TT′·1 k n hn' X' F' φ' t p w θ nIc nIU nIT
      pSm·TT′·1 = EM.Sp.AtD.AtL.pSm·TT′·1 k n hn' X' F' φ' t p w θ nIc nIU nIT
      R·TT′·1 = EM.Sp.AtD.AtL.R·TT′·1 k n hn' X' F' φ' t p w θ nIc nIU nIT
      C·TT′·1 = EM.Sp.AtD.AtL.C·TT′·1 k n hn' X' F' φ' t p w θ nIc nIU nIT
      e·TT′·1 = EM.Sp.AtD.AtL.e·TT′·1 k n hn' X' F' φ' t p w θ nIc nIU nIT
      gS·LU·2 = EM.Sp.AtD.AtL.gS·LU·2 k n hn' X' F' φ' t p w θ nIc nIU nIT
      gSm·LU·2 = EM.Sp.AtD.AtL.gSm·LU·2 k n hn' X' F' φ' t p w θ nIc nIU nIT
      pS·LU·2 = EM.Sp.AtD.AtL.pS·LU·2 k n hn' X' F' φ' t p w θ nIc nIU nIT
      pSm·LU·2 = EM.Sp.AtD.AtL.pSm·LU·2 k n hn' X' F' φ' t p w θ nIc nIU nIT
      R·LU·2 = EM.Sp.AtD.AtL.R·LU·2 k n hn' X' F' φ' t p w θ nIc nIU nIT
      C·LU·2 = EM.Sp.AtD.AtL.C·LU·2 k n hn' X' F' φ' t p w θ nIc nIU nIT
      e·LU·2 = EM.Sp.AtD.AtL.e·LU·2 k n hn' X' F' φ' t p w θ nIc nIU nIT
      gS·UT = EM.Sp.AtD.AtL.gS·UT k n hn' X' F' φ' t p w θ nIc nIU nIT
      gSm·UT = EM.Sp.AtD.AtL.gSm·UT k n hn' X' F' φ' t p w θ nIc nIU nIT
      pS·UT = EM.Sp.AtD.AtL.pS·UT k n hn' X' F' φ' t p w θ nIc nIU nIT
      pSm·UT = EM.Sp.AtD.AtL.pSm·UT k n hn' X' F' φ' t p w θ nIc nIU nIT
      R·UT = EM.Sp.AtD.AtL.R·UT k n hn' X' F' φ' t p w θ nIc nIU nIT
      C·UT = EM.Sp.AtD.AtL.C·UT k n hn' X' F' φ' t p w θ nIc nIU nIT
      e·UT = EM.Sp.AtD.AtL.e·UT k n hn' X' F' φ' t p w θ nIc nIU nIT
      gS·LT·2 = EM.Sp.AtD.AtL.gS·LT·2 k n hn' X' F' φ' t p w θ nIc nIU nIT
      gSm·LT·2 = EM.Sp.AtD.AtL.gSm·LT·2 k n hn' X' F' φ' t p w θ nIc nIU nIT
      pS·LT·2 = EM.Sp.AtD.AtL.pS·LT·2 k n hn' X' F' φ' t p w θ nIc nIU nIT
      pSm·LT·2 = EM.Sp.AtD.AtL.pSm·LT·2 k n hn' X' F' φ' t p w θ nIc nIU nIT
      R·LT·2 = EM.Sp.AtD.AtL.R·LT·2 k n hn' X' F' φ' t p w θ nIc nIU nIT
      C·LT·2 = EM.Sp.AtD.AtL.C·LT·2 k n hn' X' F' φ' t p w θ nIc nIU nIT
      e·LT·2 = EM.Sp.AtD.AtL.e·LT·2 k n hn' X' F' φ' t p w θ nIc nIU nIT
      gS·UT′ = EM.Sp.AtD.AtL.gS·UT′ k n hn' X' F' φ' t p w θ nIc nIU nIT
      gSm·UT′ = EM.Sp.AtD.AtL.gSm·UT′ k n hn' X' F' φ' t p w θ nIc nIU nIT
      pS·UT′ = EM.Sp.AtD.AtL.pS·UT′ k n hn' X' F' φ' t p w θ nIc nIU nIT
      pSm·UT′ = EM.Sp.AtD.AtL.pSm·UT′ k n hn' X' F' φ' t p w θ nIc nIU nIT
      R·UT′ = EM.Sp.AtD.AtL.R·UT′ k n hn' X' F' φ' t p w θ nIc nIU nIT
      C·UT′ = EM.Sp.AtD.AtL.C·UT′ k n hn' X' F' φ' t p w θ nIc nIU nIT
      e·UT′ = EM.Sp.AtD.AtL.e·UT′ k n hn' X' F' φ' t p w θ nIc nIU nIT
      gS·TT′·2 = EM.Sp.AtD.AtL.gS·TT′·2 k n hn' X' F' φ' t p w θ nIc nIU nIT
      gSm·TT′·2 = EM.Sp.AtD.AtL.gSm·TT′·2 k n hn' X' F' φ' t p w θ nIc nIU nIT
      pS·TT′·2 = EM.Sp.AtD.AtL.pS·TT′·2 k n hn' X' F' φ' t p w θ nIc nIU nIT
      pSm·TT′·2 = EM.Sp.AtD.AtL.pSm·TT′·2 k n hn' X' F' φ' t p w θ nIc nIU nIT
      R·TT′·2 = EM.Sp.AtD.AtL.R·TT′·2 k n hn' X' F' φ' t p w θ nIc nIU nIT
      C·TT′·2 = EM.Sp.AtD.AtL.C·TT′·2 k n hn' X' F' φ' t p w θ nIc nIU nIT
      e·TT′·2 = EM.Sp.AtD.AtL.e·TT′·2 k n hn' X' F' φ' t p w θ nIc nIU nIT
      gS·LU·3 = EM.Sp.AtD.AtL.gS·LU·3 k n hn' X' F' φ' t p w θ nIc nIU nIT
      gSm·LU·3 = EM.Sp.AtD.AtL.gSm·LU·3 k n hn' X' F' φ' t p w θ nIc nIU nIT
      pS·LU·3 = EM.Sp.AtD.AtL.pS·LU·3 k n hn' X' F' φ' t p w θ nIc nIU nIT
      pSm·LU·3 = EM.Sp.AtD.AtL.pSm·LU·3 k n hn' X' F' φ' t p w θ nIc nIU nIT
      R·LU·3 = EM.Sp.AtD.AtL.R·LU·3 k n hn' X' F' φ' t p w θ nIc nIU nIT
      C·LU·3 = EM.Sp.AtD.AtL.C·LU·3 k n hn' X' F' φ' t p w θ nIc nIU nIT
      e·LU·3 = EM.Sp.AtD.AtL.e·LU·3 k n hn' X' F' φ' t p w θ nIc nIU nIT
      gS·UT′D = EM.Sp.AtD.AtL.gS·UT′D k n hn' X' F' φ' t p w θ nIc nIU nIT
      gSm·UT′D = EM.Sp.AtD.AtL.gSm·UT′D k n hn' X' F' φ' t p w θ nIc nIU nIT
      pS·UT′D = EM.Sp.AtD.AtL.pS·UT′D k n hn' X' F' φ' t p w θ nIc nIU nIT
      pSm·UT′D = EM.Sp.AtD.AtL.pSm·UT′D k n hn' X' F' φ' t p w θ nIc nIU nIT
      R·UT′D = EM.Sp.AtD.AtL.R·UT′D k n hn' X' F' φ' t p w θ nIc nIU nIT
      C·UT′D = EM.Sp.AtD.AtL.C·UT′D k n hn' X' F' φ' t p w θ nIc nIU nIT
      e·UT′D = EM.Sp.AtD.AtL.e·UT′D k n hn' X' F' φ' t p w θ nIc nIU nIT
      gS·LU′ = EM.Sp.AtD.AtL.gS·LU′ k n hn' X' F' φ' t p w θ nIc nIU nIT
      gSm·LU′ = EM.Sp.AtD.AtL.gSm·LU′ k n hn' X' F' φ' t p w θ nIc nIU nIT
      pS·LU′ = EM.Sp.AtD.AtL.pS·LU′ k n hn' X' F' φ' t p w θ nIc nIU nIT
      pSm·LU′ = EM.Sp.AtD.AtL.pSm·LU′ k n hn' X' F' φ' t p w θ nIc nIU nIT
      R·LU′ = EM.Sp.AtD.AtL.R·LU′ k n hn' X' F' φ' t p w θ nIc nIU nIT
      C·LU′ = EM.Sp.AtD.AtL.C·LU′ k n hn' X' F' φ' t p w θ nIc nIU nIT
      e·LU′ = EM.Sp.AtD.AtL.e·LU′ k n hn' X' F' φ' t p w θ nIc nIU nIT
      gS·U′T′ = EM.Sp.AtD.AtL.gS·U′T′ k n hn' X' F' φ' t p w θ nIc nIU nIT
      gSm·U′T′ = EM.Sp.AtD.AtL.gSm·U′T′ k n hn' X' F' φ' t p w θ nIc nIU nIT
      pS·U′T′ = EM.Sp.AtD.AtL.pS·U′T′ k n hn' X' F' φ' t p w θ nIc nIU nIT
      pSm·U′T′ = EM.Sp.AtD.AtL.pSm·U′T′ k n hn' X' F' φ' t p w θ nIc nIU nIT
      R·U′T′ = EM.Sp.AtD.AtL.R·U′T′ k n hn' X' F' φ' t p w θ nIc nIU nIT
      C·U′T′ = EM.Sp.AtD.AtL.C·U′T′ k n hn' X' F' φ' t p w θ nIc nIU nIT
      e·U′T′ = EM.Sp.AtD.AtL.e·U′T′ k n hn' X' F' φ' t p w θ nIc nIU nIT

      ι₁1·012 = CF.Sp.AtD.AtL.ι₁1·012 k n hn' X' F' φ' t p w θ nIc nIU nIT
      G₁1·012 = CF.Sp.AtD.AtL.G₁1·012 k n hn' X' F' φ' t p w θ nIc nIU nIT
      GY₁1·012 = CF.Sp.AtD.AtL.GY₁1·012 k n hn' X' F' φ' t p w θ nIc nIU nIT
      M₁1·012 = CF.Sp.AtD.AtL.M₁1·012 k n hn' X' F' φ' t p w θ nIc nIU nIT
      Y₁1·012 = CF.Sp.AtD.AtL.Y₁1·012 k n hn' X' F' φ' t p w θ nIc nIU nIT
      ι₂1·012 = CF.Sp.AtD.AtL.ι₂1·012 k n hn' X' F' φ' t p w θ nIc nIU nIT
      G₂1·012 = CF.Sp.AtD.AtL.G₂1·012 k n hn' X' F' φ' t p w θ nIc nIU nIT
      GY₂1·012 = CF.Sp.AtD.AtL.GY₂1·012 k n hn' X' F' φ' t p w θ nIc nIU nIT
      M₂1·012 = CF.Sp.AtD.AtL.M₂1·012 k n hn' X' F' φ' t p w θ nIc nIU nIT
      Y₂1·012 = CF.Sp.AtD.AtL.Y₂1·012 k n hn' X' F' φ' t p w θ nIc nIU nIT
      GY₃1·012 = CF.Sp.AtD.AtL.GY₃1·012 k n hn' X' F' φ' t p w θ nIc nIU nIT
      Y₃1·012 = CF.Sp.AtD.AtL.Y₃1·012 k n hn' X' F' φ' t p w θ nIc nIU nIT
      E1·012 = CF.Sp.AtD.AtL.E1·012 k n hn' X' F' φ' t p w θ nIc nIU nIT
      Tl1·012 = CF.Sp.AtD.AtL.Tl1·012 k n hn' X' F' φ' t p w θ nIc nIU nIT
      Tlm1·012 = CF.Sp.AtD.AtL.Tlm1·012 k n hn' X' F' φ' t p w θ nIc nIU nIT
      d₀1·012 = CF.Sp.AtD.AtL.d₀1·012 k n hn' X' F' φ' t p w θ nIc nIU nIT

      ι₁1·013 = CF.Sp.AtD.AtL.ι₁1·013 k n hn' X' F' φ' t p w θ nIc nIU nIT
      G₁1·013 = CF.Sp.AtD.AtL.G₁1·013 k n hn' X' F' φ' t p w θ nIc nIU nIT
      GY₁1·013 = CF.Sp.AtD.AtL.GY₁1·013 k n hn' X' F' φ' t p w θ nIc nIU nIT
      M₁1·013 = CF.Sp.AtD.AtL.M₁1·013 k n hn' X' F' φ' t p w θ nIc nIU nIT
      Y₁1·013 = CF.Sp.AtD.AtL.Y₁1·013 k n hn' X' F' φ' t p w θ nIc nIU nIT
      ι₂1·013 = CF.Sp.AtD.AtL.ι₂1·013 k n hn' X' F' φ' t p w θ nIc nIU nIT
      G₂1·013 = CF.Sp.AtD.AtL.G₂1·013 k n hn' X' F' φ' t p w θ nIc nIU nIT
      GY₂1·013 = CF.Sp.AtD.AtL.GY₂1·013 k n hn' X' F' φ' t p w θ nIc nIU nIT
      M₂1·013 = CF.Sp.AtD.AtL.M₂1·013 k n hn' X' F' φ' t p w θ nIc nIU nIT
      Y₂1·013 = CF.Sp.AtD.AtL.Y₂1·013 k n hn' X' F' φ' t p w θ nIc nIU nIT
      GY₃1·013 = CF.Sp.AtD.AtL.GY₃1·013 k n hn' X' F' φ' t p w θ nIc nIU nIT
      Y₃1·013 = CF.Sp.AtD.AtL.Y₃1·013 k n hn' X' F' φ' t p w θ nIc nIU nIT
      E1·013 = CF.Sp.AtD.AtL.E1·013 k n hn' X' F' φ' t p w θ nIc nIU nIT
      Tl1·013 = CF.Sp.AtD.AtL.Tl1·013 k n hn' X' F' φ' t p w θ nIc nIU nIT
      Tlm1·013 = CF.Sp.AtD.AtL.Tlm1·013 k n hn' X' F' φ' t p w θ nIc nIU nIT
      d₀1·013 = CF.Sp.AtD.AtL.d₀1·013 k n hn' X' F' φ' t p w θ nIc nIU nIT

      ι₁1·023 = CF.Sp.AtD.AtL.ι₁1·023 k n hn' X' F' φ' t p w θ nIc nIU nIT
      G₁1·023 = CF.Sp.AtD.AtL.G₁1·023 k n hn' X' F' φ' t p w θ nIc nIU nIT
      GY₁1·023 = CF.Sp.AtD.AtL.GY₁1·023 k n hn' X' F' φ' t p w θ nIc nIU nIT
      M₁1·023 = CF.Sp.AtD.AtL.M₁1·023 k n hn' X' F' φ' t p w θ nIc nIU nIT
      Y₁1·023 = CF.Sp.AtD.AtL.Y₁1·023 k n hn' X' F' φ' t p w θ nIc nIU nIT
      ι₂1·023 = CF.Sp.AtD.AtL.ι₂1·023 k n hn' X' F' φ' t p w θ nIc nIU nIT
      G₂1·023 = CF.Sp.AtD.AtL.G₂1·023 k n hn' X' F' φ' t p w θ nIc nIU nIT
      GY₂1·023 = CF.Sp.AtD.AtL.GY₂1·023 k n hn' X' F' φ' t p w θ nIc nIU nIT
      M₂1·023 = CF.Sp.AtD.AtL.M₂1·023 k n hn' X' F' φ' t p w θ nIc nIU nIT
      Y₂1·023 = CF.Sp.AtD.AtL.Y₂1·023 k n hn' X' F' φ' t p w θ nIc nIU nIT
      GY₃1·023 = CF.Sp.AtD.AtL.GY₃1·023 k n hn' X' F' φ' t p w θ nIc nIU nIT
      Y₃1·023 = CF.Sp.AtD.AtL.Y₃1·023 k n hn' X' F' φ' t p w θ nIc nIU nIT
      E1·023 = CF.Sp.AtD.AtL.E1·023 k n hn' X' F' φ' t p w θ nIc nIU nIT
      L1·023 = CF.Sp.AtD.AtL.L1·023 k n hn' X' F' φ' t p w θ nIc nIU nIT
      Tl1·023 = CF.Sp.AtD.AtL.Tl1·023 k n hn' X' F' φ' t p w θ nIc nIU nIT
      Tlm1·023 = CF.Sp.AtD.AtL.Tlm1·023 k n hn' X' F' φ' t p w θ nIc nIU nIT
      d₀1·023 = CF.Sp.AtD.AtL.d₀1·023 k n hn' X' F' φ' t p w θ nIc nIU nIT
      toC1·023 = CF.Sp.AtD.AtL.toC1·023 k n hn' X' F' φ' t p w θ nIc nIU nIT
      fromC1·023 = CF.Sp.AtD.AtL.fromC1·023 k n hn' X' F' φ' t p w θ nIc nIU nIT

      ι₁2·012 = CF.Sp.AtD.AtL.ι₁2·012 k n hn' X' F' φ' t p w θ nIc nIU nIT
      G₁2·012 = CF.Sp.AtD.AtL.G₁2·012 k n hn' X' F' φ' t p w θ nIc nIU nIT
      GY₁2·012 = CF.Sp.AtD.AtL.GY₁2·012 k n hn' X' F' φ' t p w θ nIc nIU nIT
      M₁2·012 = CF.Sp.AtD.AtL.M₁2·012 k n hn' X' F' φ' t p w θ nIc nIU nIT
      Y₁2·012 = CF.Sp.AtD.AtL.Y₁2·012 k n hn' X' F' φ' t p w θ nIc nIU nIT
      ι₂2·012 = CF.Sp.AtD.AtL.ι₂2·012 k n hn' X' F' φ' t p w θ nIc nIU nIT
      G₂2·012 = CF.Sp.AtD.AtL.G₂2·012 k n hn' X' F' φ' t p w θ nIc nIU nIT
      GY₂2·012 = CF.Sp.AtD.AtL.GY₂2·012 k n hn' X' F' φ' t p w θ nIc nIU nIT
      M₂2·012 = CF.Sp.AtD.AtL.M₂2·012 k n hn' X' F' φ' t p w θ nIc nIU nIT
      Y₂2·012 = CF.Sp.AtD.AtL.Y₂2·012 k n hn' X' F' φ' t p w θ nIc nIU nIT
      GY₃2·012 = CF.Sp.AtD.AtL.GY₃2·012 k n hn' X' F' φ' t p w θ nIc nIU nIT
      Y₃2·012 = CF.Sp.AtD.AtL.Y₃2·012 k n hn' X' F' φ' t p w θ nIc nIU nIT
      E2·012 = CF.Sp.AtD.AtL.E2·012 k n hn' X' F' φ' t p w θ nIc nIU nIT
      Tl2·012 = CF.Sp.AtD.AtL.Tl2·012 k n hn' X' F' φ' t p w θ nIc nIU nIT
      Tlm2·012 = CF.Sp.AtD.AtL.Tlm2·012 k n hn' X' F' φ' t p w θ nIc nIU nIT
      d₀2·012 = CF.Sp.AtD.AtL.d₀2·012 k n hn' X' F' φ' t p w θ nIc nIU nIT

      ι₁2·013 = CF.Sp.AtD.AtL.ι₁2·013 k n hn' X' F' φ' t p w θ nIc nIU nIT
      G₁2·013 = CF.Sp.AtD.AtL.G₁2·013 k n hn' X' F' φ' t p w θ nIc nIU nIT
      GY₁2·013 = CF.Sp.AtD.AtL.GY₁2·013 k n hn' X' F' φ' t p w θ nIc nIU nIT
      M₁2·013 = CF.Sp.AtD.AtL.M₁2·013 k n hn' X' F' φ' t p w θ nIc nIU nIT
      Y₁2·013 = CF.Sp.AtD.AtL.Y₁2·013 k n hn' X' F' φ' t p w θ nIc nIU nIT
      ι₂2·013 = CF.Sp.AtD.AtL.ι₂2·013 k n hn' X' F' φ' t p w θ nIc nIU nIT
      G₂2·013 = CF.Sp.AtD.AtL.G₂2·013 k n hn' X' F' φ' t p w θ nIc nIU nIT
      GY₂2·013 = CF.Sp.AtD.AtL.GY₂2·013 k n hn' X' F' φ' t p w θ nIc nIU nIT
      M₂2·013 = CF.Sp.AtD.AtL.M₂2·013 k n hn' X' F' φ' t p w θ nIc nIU nIT
      Y₂2·013 = CF.Sp.AtD.AtL.Y₂2·013 k n hn' X' F' φ' t p w θ nIc nIU nIT
      GY₃2·013 = CF.Sp.AtD.AtL.GY₃2·013 k n hn' X' F' φ' t p w θ nIc nIU nIT
      Y₃2·013 = CF.Sp.AtD.AtL.Y₃2·013 k n hn' X' F' φ' t p w θ nIc nIU nIT
      E2·013 = CF.Sp.AtD.AtL.E2·013 k n hn' X' F' φ' t p w θ nIc nIU nIT
      Tl2·013 = CF.Sp.AtD.AtL.Tl2·013 k n hn' X' F' φ' t p w θ nIc nIU nIT
      Tlm2·013 = CF.Sp.AtD.AtL.Tlm2·013 k n hn' X' F' φ' t p w θ nIc nIU nIT
      d₀2·013 = CF.Sp.AtD.AtL.d₀2·013 k n hn' X' F' φ' t p w θ nIc nIU nIT

      ι₁2·023 = CF.Sp.AtD.AtL.ι₁2·023 k n hn' X' F' φ' t p w θ nIc nIU nIT
      G₁2·023 = CF.Sp.AtD.AtL.G₁2·023 k n hn' X' F' φ' t p w θ nIc nIU nIT
      GY₁2·023 = CF.Sp.AtD.AtL.GY₁2·023 k n hn' X' F' φ' t p w θ nIc nIU nIT
      M₁2·023 = CF.Sp.AtD.AtL.M₁2·023 k n hn' X' F' φ' t p w θ nIc nIU nIT
      Y₁2·023 = CF.Sp.AtD.AtL.Y₁2·023 k n hn' X' F' φ' t p w θ nIc nIU nIT
      ι₂2·023 = CF.Sp.AtD.AtL.ι₂2·023 k n hn' X' F' φ' t p w θ nIc nIU nIT
      G₂2·023 = CF.Sp.AtD.AtL.G₂2·023 k n hn' X' F' φ' t p w θ nIc nIU nIT
      GY₂2·023 = CF.Sp.AtD.AtL.GY₂2·023 k n hn' X' F' φ' t p w θ nIc nIU nIT
      M₂2·023 = CF.Sp.AtD.AtL.M₂2·023 k n hn' X' F' φ' t p w θ nIc nIU nIT
      Y₂2·023 = CF.Sp.AtD.AtL.Y₂2·023 k n hn' X' F' φ' t p w θ nIc nIU nIT
      GY₃2·023 = CF.Sp.AtD.AtL.GY₃2·023 k n hn' X' F' φ' t p w θ nIc nIU nIT
      Y₃2·023 = CF.Sp.AtD.AtL.Y₃2·023 k n hn' X' F' φ' t p w θ nIc nIU nIT
      E2·023 = CF.Sp.AtD.AtL.E2·023 k n hn' X' F' φ' t p w θ nIc nIU nIT
      L2·023 = CF.Sp.AtD.AtL.L2·023 k n hn' X' F' φ' t p w θ nIc nIU nIT
      Tl2·023 = CF.Sp.AtD.AtL.Tl2·023 k n hn' X' F' φ' t p w θ nIc nIU nIT
      Tlm2·023 = CF.Sp.AtD.AtL.Tlm2·023 k n hn' X' F' φ' t p w θ nIc nIU nIT
      d₀2·023 = CF.Sp.AtD.AtL.d₀2·023 k n hn' X' F' φ' t p w θ nIc nIU nIT
      toC2·023 = CF.Sp.AtD.AtL.toC2·023 k n hn' X' F' φ' t p w θ nIc nIU nIT
      fromC2·023 = CF.Sp.AtD.AtL.fromC2·023 k n hn' X' F' φ' t p w θ nIc nIU nIT

      ι₁3·013 = CF.Sp.AtD.AtL.ι₁3·013 k n hn' X' F' φ' t p w θ nIc nIU nIT
      G₁3·013 = CF.Sp.AtD.AtL.G₁3·013 k n hn' X' F' φ' t p w θ nIc nIU nIT
      GY₁3·013 = CF.Sp.AtD.AtL.GY₁3·013 k n hn' X' F' φ' t p w θ nIc nIU nIT
      M₁3·013 = CF.Sp.AtD.AtL.M₁3·013 k n hn' X' F' φ' t p w θ nIc nIU nIT
      Y₁3·013 = CF.Sp.AtD.AtL.Y₁3·013 k n hn' X' F' φ' t p w θ nIc nIU nIT
      ι₂3·013 = CF.Sp.AtD.AtL.ι₂3·013 k n hn' X' F' φ' t p w θ nIc nIU nIT
      G₂3·013 = CF.Sp.AtD.AtL.G₂3·013 k n hn' X' F' φ' t p w θ nIc nIU nIT
      GY₂3·013 = CF.Sp.AtD.AtL.GY₂3·013 k n hn' X' F' φ' t p w θ nIc nIU nIT
      M₂3·013 = CF.Sp.AtD.AtL.M₂3·013 k n hn' X' F' φ' t p w θ nIc nIU nIT
      Y₂3·013 = CF.Sp.AtD.AtL.Y₂3·013 k n hn' X' F' φ' t p w θ nIc nIU nIT
      GY₃3·013 = CF.Sp.AtD.AtL.GY₃3·013 k n hn' X' F' φ' t p w θ nIc nIU nIT
      Y₃3·013 = CF.Sp.AtD.AtL.Y₃3·013 k n hn' X' F' φ' t p w θ nIc nIU nIT
      E3·013 = CF.Sp.AtD.AtL.E3·013 k n hn' X' F' φ' t p w θ nIc nIU nIT
      Tl3·013 = CF.Sp.AtD.AtL.Tl3·013 k n hn' X' F' φ' t p w θ nIc nIU nIT
      Tlm3·013 = CF.Sp.AtD.AtL.Tlm3·013 k n hn' X' F' φ' t p w θ nIc nIU nIT
      d₀3·013 = CF.Sp.AtD.AtL.d₀3·013 k n hn' X' F' φ' t p w θ nIc nIU nIT

      ι₁3·023 = CF.Sp.AtD.AtL.ι₁3·023 k n hn' X' F' φ' t p w θ nIc nIU nIT
      G₁3·023 = CF.Sp.AtD.AtL.G₁3·023 k n hn' X' F' φ' t p w θ nIc nIU nIT
      GY₁3·023 = CF.Sp.AtD.AtL.GY₁3·023 k n hn' X' F' φ' t p w θ nIc nIU nIT
      M₁3·023 = CF.Sp.AtD.AtL.M₁3·023 k n hn' X' F' φ' t p w θ nIc nIU nIT
      Y₁3·023 = CF.Sp.AtD.AtL.Y₁3·023 k n hn' X' F' φ' t p w θ nIc nIU nIT
      ι₂3·023 = CF.Sp.AtD.AtL.ι₂3·023 k n hn' X' F' φ' t p w θ nIc nIU nIT
      G₂3·023 = CF.Sp.AtD.AtL.G₂3·023 k n hn' X' F' φ' t p w θ nIc nIU nIT
      GY₂3·023 = CF.Sp.AtD.AtL.GY₂3·023 k n hn' X' F' φ' t p w θ nIc nIU nIT
      M₂3·023 = CF.Sp.AtD.AtL.M₂3·023 k n hn' X' F' φ' t p w θ nIc nIU nIT
      Y₂3·023 = CF.Sp.AtD.AtL.Y₂3·023 k n hn' X' F' φ' t p w θ nIc nIU nIT
      GY₃3·023 = CF.Sp.AtD.AtL.GY₃3·023 k n hn' X' F' φ' t p w θ nIc nIU nIT
      Y₃3·023 = CF.Sp.AtD.AtL.Y₃3·023 k n hn' X' F' φ' t p w θ nIc nIU nIT
      E3·023 = CF.Sp.AtD.AtL.E3·023 k n hn' X' F' φ' t p w θ nIc nIU nIT
      Tl3·023 = CF.Sp.AtD.AtL.Tl3·023 k n hn' X' F' φ' t p w θ nIc nIU nIT
      Tlm3·023 = CF.Sp.AtD.AtL.Tlm3·023 k n hn' X' F' φ' t p w θ nIc nIU nIT
      d₀3·023 = CF.Sp.AtD.AtL.d₀3·023 k n hn' X' F' φ' t p w θ nIc nIU nIT

      ----------------------------------------------------------------
      -- (L, c, T) = B: chain 1, face 012.

      gT1·012 = SqL.Sp.AtD.AtTh.TlB k n hn' X' F' φ' hM t p θ tz pz (snd (w θ)) nIc nIU
      gTm1·012 = SqL.Sp.AtD.AtTh.TlmB k n hn' X' F' φ' hM t p θ tz pz (snd (w θ)) nIc nIU

      ET1·012 : SSet
      ET1·012 = _≡ᶠ_ {A = X1 ((s012 ⊙ᵉ e01) ⊙ᵉ ν₀ ₑ1) → X1 ((s012 ⊙ᵉ e12) ⊙ᵉ ν₁')} (λ a → ι₂1·012 (ι₁1·012 a)) (λ a → ι₂1·012 (ι₁1·012 a))

      pS₃1·012 = CCF.S₃ X1 Hv1 mv1 mY1 ι₁1·012 G₁1·012 GY₁1·012 M₁1·012 Y₁1·012 ι₂1·012 G₂1·012 GY₂1·012 M₂1·012 Y₂1·012
      pSm₃1·012 = CCF.Sm₃ X1 Hv1 mv1 mY1 ι₁1·012 G₁1·012 GY₁1·012 M₁1·012 Y₁1·012 ι₂1·012 G₂1·012 GY₂1·012 M₂1·012 Y₂1·012

      R₃1·012 : (E : ET1·012) → Pk.RelEq HL HT mL mT (λ a → ιcT (ιLc a)) gS·LT·1 (Pkg.trSc X1 Hv1 mv1 E pS₃1·012)
      R₃1·012 reflᶠ a b u u' = refl

      C₃1·012 : (E : ET1·012) → Pk.CloEq HL HT mL mT (λ a → ιcT (ιLc a)) gS·LT·1 (Pkg.trSc X1 Hv1 mv1 E pS₃1·012) (R₃1·012 E) gSm·LT·1 (Pkg.trSmc X1 Hv1 mv1 E pS₃1·012 pSm₃1·012)
      C₃1·012 reflᶠ a b c refl refl = refl

      D′1·012 : (E : ET1·012) → _
      D′1·012 E = CCF.At.Gv.mvSide X1 Hv1 mv1 mY1 ι₁1·012 G₁1·012 GY₁1·012 M₁1·012 Y₁1·012 ι₂1·012 G₂1·012 GY₂1·012 M₂1·012 Y₂1·012 GY₃1·012 Y₃1·012 (Tl1·012 , Tlm1·012) d₀1·012 E

      te1·012 : (E : ET1·012) → FaceG.Cmp.TE ιLc ιcT HL Hc HT mL mc mT gS·Lc gSm·Lc gS·cT gSm·cT gS·LT·1 gSm·LT·1 (gT1·012 , gTm1·012)
                pS·Lc pS·cT (Pkg.trSc X1 Hv1 mv1 E pS₃1·012) R·Lc R·cT (R₃1·012 E) (fst (D′1·012 E))
      te1·012 reflᶠ a b x₁ x₂ x₃ s₁₂ s₂₃ s₁₃ = refl

      cp1·012 : (E : ET1·012) → FaceG.Cmp.CP ιLc ιcT HL Hc HT mL mc mT gS·Lc gSm·Lc gS·cT gSm·cT gS·LT·1 gSm·LT·1 (gT1·012 , gTm1·012)
                pS·Lc pSm·Lc pS·cT pSm·cT (Pkg.trSc X1 Hv1 mv1 E pS₃1·012) (Pkg.trSmc X1 Hv1 mv1 E pS₃1·012 pSm₃1·012)
                R·Lc C·Lc R·cT C·cT (R₃1·012 E) (C₃1·012 E) (D′1·012 E) (te1·012 E)
      cp1·012 reflᶠ a b c {g₁₂ = refl} {refl} {g₁₃} {refl} {refl} {f₁₃} refl refl = refl

      e₃1·012 : (E : ET1·012) → _
      e₃1·012 E = Edge.ePath HL HT mL mT (λ a → ιcT (ιLc a)) gS·LT·1 gSm·LT·1 (Pkg.trSc X1 Hv1 mv1 E pS₃1·012) (Pkg.trSmc X1 Hv1 mv1 E pS₃1·012 pSm₃1·012) (R₃1·012 E) (C₃1·012 E)

      σ1·012 : (E : ET1·012) → _
      σ1·012 E = FaceG.Cmp.sideG ιLc ιcT HL Hc HT mL mc mT gS·Lc gSm·Lc gS·cT gSm·cT gS·LT·1 gSm·LT·1 (gT1·012 , gTm1·012)
                 pS·Lc pSm·Lc R·Lc C·Lc pS·cT pSm·cT R·cT C·cT
                 (Pkg.trSc X1 Hv1 mv1 E pS₃1·012) (Pkg.trSmc X1 Hv1 mv1 E pS₃1·012 pSm₃1·012) (R₃1·012 E) (C₃1·012 E) (D′1·012 E) (te1·012 E) (cp1·012 E)

      ----------------------------------------------------------------
      -- (L, c, T′) = B′: chain 1, face 013.

      gT1·013 = BC.Sp.AtD.AtL.TlB' k n hn' X' F' φ' t p w θ nIc nIU nIT
      gTm1·013 = BC.Sp.AtD.AtL.TlmB' k n hn' X' F' φ' t p w θ nIc nIU nIT

      ET1·013 : SSet
      ET1·013 = _≡ᶠ_ {A = X1 ((s013 ⊙ᵉ e01) ⊙ᵉ ν₀ ₑ1) → X1 ((s013 ⊙ᵉ e12) ⊙ᵉ ν₁')} (λ a → ι₂1·013 (ι₁1·013 a)) (λ a → ι₂1·013 (ι₁1·013 a))

      pS₃1·013 = CCF.S₃ X1 Hv1 mv1 mY1 ι₁1·013 G₁1·013 GY₁1·013 M₁1·013 Y₁1·013 ι₂1·013 G₂1·013 GY₂1·013 M₂1·013 Y₂1·013
      pSm₃1·013 = CCF.Sm₃ X1 Hv1 mv1 mY1 ι₁1·013 G₁1·013 GY₁1·013 M₁1·013 Y₁1·013 ι₂1·013 G₂1·013 GY₂1·013 M₂1·013 Y₂1·013

      R₃1·013 : (E : ET1·013) → Pk.RelEq HL HT' mL mT' (λ a → ιcT' (ιLc a)) gSLT' (Pkg.trSc X1 Hv1 mv1 E pS₃1·013)
      R₃1·013 reflᶠ a b u u' = refl

      C₃1·013 : (E : ET1·013) → Pk.CloEq HL HT' mL mT' (λ a → ιcT' (ιLc a)) gSLT' (Pkg.trSc X1 Hv1 mv1 E pS₃1·013) (R₃1·013 E) gSmLT' (Pkg.trSmc X1 Hv1 mv1 E pS₃1·013 pSm₃1·013)
      C₃1·013 reflᶠ a b c refl refl = refl

      D′1·013 : (E : ET1·013) → _
      D′1·013 E = CCF.At.Gv.mvSide X1 Hv1 mv1 mY1 ι₁1·013 G₁1·013 GY₁1·013 M₁1·013 Y₁1·013 ι₂1·013 G₂1·013 GY₂1·013 M₂1·013 Y₂1·013 GY₃1·013 Y₃1·013 (Tl1·013 , Tlm1·013) d₀1·013 E

      te1·013 : (E : ET1·013) → FaceG.Cmp.TE ιLc ιcT' HL Hc HT' mL mc mT' gS·Lc gSm·Lc gS·cT′ gSm·cT′ gSLT' gSmLT' (gT1·013 , gTm1·013)
                pS·Lc pS·cT′ (Pkg.trSc X1 Hv1 mv1 E pS₃1·013) R·Lc R·cT′ (R₃1·013 E) (fst (D′1·013 E))
      te1·013 reflᶠ a b x₁ x₂ x₃ s₁₂ s₂₃ s₁₃ = refl

      cp1·013 : (E : ET1·013) → FaceG.Cmp.CP ιLc ιcT' HL Hc HT' mL mc mT' gS·Lc gSm·Lc gS·cT′ gSm·cT′ gSLT' gSmLT' (gT1·013 , gTm1·013)
                pS·Lc pSm·Lc pS·cT′ pSm·cT′ (Pkg.trSc X1 Hv1 mv1 E pS₃1·013) (Pkg.trSmc X1 Hv1 mv1 E pS₃1·013 pSm₃1·013)
                R·Lc C·Lc R·cT′ C·cT′ (R₃1·013 E) (C₃1·013 E) (D′1·013 E) (te1·013 E)
      cp1·013 reflᶠ a b c {g₁₂ = refl} {refl} {g₁₃} {refl} {refl} {f₁₃} refl refl = refl

      e₃1·013 : (E : ET1·013) → _
      e₃1·013 E = Edge.ePath HL HT' mL mT' (λ a → ιcT' (ιLc a)) gSLT' gSmLT' (Pkg.trSc X1 Hv1 mv1 E pS₃1·013) (Pkg.trSmc X1 Hv1 mv1 E pS₃1·013 pSm₃1·013) (R₃1·013 E) (C₃1·013 E)

      σ1·013 : (E : ET1·013) → _
      σ1·013 E = FaceG.Cmp.sideG ιLc ιcT' HL Hc HT' mL mc mT' gS·Lc gSm·Lc gS·cT′ gSm·cT′ gSLT' gSmLT' (gT1·013 , gTm1·013)
                 pS·Lc pSm·Lc R·Lc C·Lc pS·cT′ pSm·cT′ R·cT′ C·cT′
                 (Pkg.trSc X1 Hv1 mv1 E pS₃1·013) (Pkg.trSmc X1 Hv1 mv1 E pS₃1·013 pSm₃1·013) (R₃1·013 E) (C₃1·013 E) (D′1·013 E) (te1·013 E) (cp1·013 E)

      ----------------------------------------------------------------
      -- (L, T, T′): chain 1, face 023.

      gT1·023 = TR.Sp.AtD.AtL.TLT k n hn' X' F' φ' t p w θ nIc nIU nIT
      gTm1·023 = TR.Sp.AtD.AtL.TLTm k n hn' X' F' φ' t p w θ nIc nIU nIT

      ET1·023 : SSet
      ET1·023 = _≡ᶠ_ {A = X1 ((s023 ⊙ᵉ e01) ⊙ᵉ ν₀ ₑ1) → X1 ((s023 ⊙ᵉ e12) ⊙ᵉ ν₁')} (λ a → ι₂1·023 (ι₁1·023 a)) (λ a → ι₂1·023 (ι₁1·023 a))

      pS₃1·023 = CCF.S₃ X1 Hv1 mv1 mY1 ι₁1·023 G₁1·023 GY₁1·023 M₁1·023 Y₁1·023 ι₂1·023 G₂1·023 GY₂1·023 M₂1·023 Y₂1·023
      pSm₃1·023 = CCF.Sm₃ X1 Hv1 mv1 mY1 ι₁1·023 G₁1·023 GY₁1·023 M₁1·023 Y₁1·023 ι₂1·023 G₂1·023 GY₂1·023 M₂1·023 Y₂1·023

      R₃1·023 : (E : ET1·023) → Pk.RelEq HL HT' mL mT' (λ a → ιθ (ιLT a)) gSLT' (Pkg.trSc X1 Hv1 mv1 E pS₃1·023)
      R₃1·023 reflᶠ a b u u' = refl

      C₃1·023 : (E : ET1·023) → Pk.CloEq HL HT' mL mT' (λ a → ιθ (ιLT a)) gSLT' (Pkg.trSc X1 Hv1 mv1 E pS₃1·023) (R₃1·023 E) gSmLT' (Pkg.trSmc X1 Hv1 mv1 E pS₃1·023 pSm₃1·023)
      C₃1·023 reflᶠ a b c refl refl = refl

      D′1·023 : (E : ET1·023) → _
      D′1·023 E = CCF.At.Gv.mvSide X1 Hv1 mv1 mY1 ι₁1·023 G₁1·023 GY₁1·023 M₁1·023 Y₁1·023 ι₂1·023 G₂1·023 GY₂1·023 M₂1·023 Y₂1·023 GY₃1·023 Y₃1·023 (Tl1·023 , Tlm1·023) d₀1·023 E

      te1·023 : (E : ET1·023) → FaceG.Cmp.TE ιLT ιθ HL HT HT' mL mT mT' gS·LT·1 gSm·LT·1 gS·TT′·1 gSm·TT′·1 gSLT' gSmLT' (gT1·023 , gTm1·023)
                pS·LT·1 pS·TT′·1 (Pkg.trSc X1 Hv1 mv1 E pS₃1·023) R·LT·1 R·TT′·1 (R₃1·023 E) (fst (D′1·023 E))
      te1·023 reflᶠ a b x₁ x₂ x₃ s₁₂ s₂₃ s₁₃ = refl

      cp1·023 : (E : ET1·023) → FaceG.Cmp.CP ιLT ιθ HL HT HT' mL mT mT' gS·LT·1 gSm·LT·1 gS·TT′·1 gSm·TT′·1 gSLT' gSmLT' (gT1·023 , gTm1·023)
                pS·LT·1 pSm·LT·1 pS·TT′·1 pSm·TT′·1 (Pkg.trSc X1 Hv1 mv1 E pS₃1·023) (Pkg.trSmc X1 Hv1 mv1 E pS₃1·023 pSm₃1·023)
                R·LT·1 C·LT·1 R·TT′·1 C·TT′·1 (R₃1·023 E) (C₃1·023 E) (D′1·023 E) (te1·023 E)
      cp1·023 reflᶠ a b c {g₁₂ = refl} {refl} {g₁₃} {refl} {refl} {f₁₃} refl refl = refl

      e₃1·023 : (E : ET1·023) → _
      e₃1·023 E = Edge.ePath HL HT' mL mT' (λ a → ιθ (ιLT a)) gSLT' gSmLT' (Pkg.trSc X1 Hv1 mv1 E pS₃1·023) (Pkg.trSmc X1 Hv1 mv1 E pS₃1·023 pSm₃1·023) (R₃1·023 E) (C₃1·023 E)

      σ1·023 : (E : ET1·023) → _
      σ1·023 E = FaceG.Cmp.sideG ιLT ιθ HL HT HT' mL mT mT' gS·LT·1 gSm·LT·1 gS·TT′·1 gSm·TT′·1 gSLT' gSmLT' (gT1·023 , gTm1·023)
                 pS·LT·1 pSm·LT·1 R·LT·1 C·LT·1 pS·TT′·1 pSm·TT′·1 R·TT′·1 C·TT′·1
                 (Pkg.trSc X1 Hv1 mv1 E pS₃1·023) (Pkg.trSmc X1 Hv1 mv1 E pS₃1·023 pSm₃1·023) (R₃1·023 E) (C₃1·023 E) (D′1·023 E) (te1·023 E) (cp1·023 E)

      toG1·023 : _
      toG1·023 = FaceG.toG ιLT ιθ HL HT HT' mL mT mT' e·LT·1 e·TT′·1 (e₃1·023 E1·023) (σ1·023 E1·023)

      fromG1·023 : _
      fromG1·023 = FaceG.fromG ιLT ιθ HL HT HT' mL mT mT' e·LT·1 e·TT′·1 (e₃1·023 E1·023) (σ1·023 E1·023)

      to1·023 : _
      to1·023 = λ Γ {γ₁} {γ₂} {γ₃} {γ₁₂} {γ₂₃} {γ₁₃} t → toC1·023 Γ (toG1·023 Γ {γ₁} {γ₂} {γ₃} {γ₁₂} {γ₂₃} {γ₁₃} t)

      from1·023 : _
      from1·023 = λ Γ {γ₁} {γ₂} {γ₃} {γ₁₂} {γ₂₃} {γ₁₃} t → fromG1·023 Γ (fromC1·023 Γ {γ₁} {γ₂} {γ₃} {γ₁₂} {γ₂₃} {γ₁₃} t)

      -- Type triangles carried along the same paths, and the round trips.
      tmT1·023 : _
      tmT1·023 = FaceT.tmG ιLT ιθ HL HT HT' mL mT mT' e·LT·1 e·TT′·1 (e₃1·023 E1·023) (σ1·023 E1·023)

      tmT⁻1·023 : _
      tmT⁻1·023 = FaceT.tmG⁻ ιLT ιθ HL HT HT' mL mT mT' e·LT·1 e·TT′·1 (e₃1·023 E1·023) (σ1·023 E1·023)

      ----------------------------------------------------------------
      -- (L, U, T) = Pr: chain 2, face 012.

      gT2·012 = SqL.Sp.AtD.AtTh.TlA k n hn' X' F' φ' hM t p θ tz pz (snd (w θ)) nIc nIU
      gTm2·012 = SqL.Sp.AtD.AtTh.TlmA k n hn' X' F' φ' hM t p θ tz pz (snd (w θ)) nIc nIU

      ET2·012 : SSet
      ET2·012 = _≡ᶠ_ {A = X2 ((s012 ⊙ᵉ e01) ⊙ᵉ ν₀ ₑ1) → X2 ((s012 ⊙ᵉ e12) ⊙ᵉ ν₁')} (λ a → ι₂2·012 (ι₁2·012 a)) (λ a → ι₂2·012 (ι₁2·012 a))

      pS₃2·012 = CCF.S₃ X2 Hv2 mv2 mY2 ι₁2·012 G₁2·012 GY₁2·012 M₁2·012 Y₁2·012 ι₂2·012 G₂2·012 GY₂2·012 M₂2·012 Y₂2·012
      pSm₃2·012 = CCF.Sm₃ X2 Hv2 mv2 mY2 ι₁2·012 G₁2·012 GY₁2·012 M₁2·012 Y₁2·012 ι₂2·012 G₂2·012 GY₂2·012 M₂2·012 Y₂2·012

      R₃2·012 : (E : ET2·012) → Pk.RelEq HL HT mL mT (λ a → ιUT (ιLU a)) gS·LT·2 (Pkg.trSc X2 Hv2 mv2 E pS₃2·012)
      R₃2·012 reflᶠ a b u u' = refl

      C₃2·012 : (E : ET2·012) → Pk.CloEq HL HT mL mT (λ a → ιUT (ιLU a)) gS·LT·2 (Pkg.trSc X2 Hv2 mv2 E pS₃2·012) (R₃2·012 E) gSm·LT·2 (Pkg.trSmc X2 Hv2 mv2 E pS₃2·012 pSm₃2·012)
      C₃2·012 reflᶠ a b c refl refl = refl

      D′2·012 : (E : ET2·012) → _
      D′2·012 E = CCF.At.Gv.mvSide X2 Hv2 mv2 mY2 ι₁2·012 G₁2·012 GY₁2·012 M₁2·012 Y₁2·012 ι₂2·012 G₂2·012 GY₂2·012 M₂2·012 Y₂2·012 GY₃2·012 Y₃2·012 (Tl2·012 , Tlm2·012) d₀2·012 E

      te2·012 : (E : ET2·012) → FaceG.Cmp.TE ιLU ιUT HL HU HT mL mU mT gS·LU·2 gSm·LU·2 gS·UT gSm·UT gS·LT·2 gSm·LT·2 (gT2·012 , gTm2·012)
                pS·LU·2 pS·UT (Pkg.trSc X2 Hv2 mv2 E pS₃2·012) R·LU·2 R·UT (R₃2·012 E) (fst (D′2·012 E))
      te2·012 reflᶠ a b x₁ x₂ x₃ s₁₂ s₂₃ s₁₃ = refl

      cp2·012 : (E : ET2·012) → FaceG.Cmp.CP ιLU ιUT HL HU HT mL mU mT gS·LU·2 gSm·LU·2 gS·UT gSm·UT gS·LT·2 gSm·LT·2 (gT2·012 , gTm2·012)
                pS·LU·2 pSm·LU·2 pS·UT pSm·UT (Pkg.trSc X2 Hv2 mv2 E pS₃2·012) (Pkg.trSmc X2 Hv2 mv2 E pS₃2·012 pSm₃2·012)
                R·LU·2 C·LU·2 R·UT C·UT (R₃2·012 E) (C₃2·012 E) (D′2·012 E) (te2·012 E)
      cp2·012 reflᶠ a b c {g₁₂ = refl} {refl} {g₁₃} {refl} {refl} {f₁₃} refl refl = refl

      e₃2·012 : (E : ET2·012) → _
      e₃2·012 E = Edge.ePath HL HT mL mT (λ a → ιUT (ιLU a)) gS·LT·2 gSm·LT·2 (Pkg.trSc X2 Hv2 mv2 E pS₃2·012) (Pkg.trSmc X2 Hv2 mv2 E pS₃2·012 pSm₃2·012) (R₃2·012 E) (C₃2·012 E)

      σ2·012 : (E : ET2·012) → _
      σ2·012 E = FaceG.Cmp.sideG ιLU ιUT HL HU HT mL mU mT gS·LU·2 gSm·LU·2 gS·UT gSm·UT gS·LT·2 gSm·LT·2 (gT2·012 , gTm2·012)
                 pS·LU·2 pSm·LU·2 R·LU·2 C·LU·2 pS·UT pSm·UT R·UT C·UT
                 (Pkg.trSc X2 Hv2 mv2 E pS₃2·012) (Pkg.trSmc X2 Hv2 mv2 E pS₃2·012 pSm₃2·012) (R₃2·012 E) (C₃2·012 E) (D′2·012 E) (te2·012 E) (cp2·012 E)

      ----------------------------------------------------------------
      -- (L, U, T′): chain 2, face 013.

      gT2·013 = TR.Sp.AtD.AtL.TLU k n hn' X' F' φ' t p w θ nIc nIU nIT
      gTm2·013 = TR.Sp.AtD.AtL.TLUm k n hn' X' F' φ' t p w θ nIc nIU nIT

      ET2·013 : SSet
      ET2·013 = _≡ᶠ_ {A = X2 ((s013 ⊙ᵉ e01) ⊙ᵉ ν₀ ₑ1) → X2 ((s013 ⊙ᵉ e12) ⊙ᵉ ν₁')} (λ a → ι₂2·013 (ι₁2·013 a)) (λ a → ι₂2·013 (ι₁2·013 a))

      pS₃2·013 = CCF.S₃ X2 Hv2 mv2 mY2 ι₁2·013 G₁2·013 GY₁2·013 M₁2·013 Y₁2·013 ι₂2·013 G₂2·013 GY₂2·013 M₂2·013 Y₂2·013
      pSm₃2·013 = CCF.Sm₃ X2 Hv2 mv2 mY2 ι₁2·013 G₁2·013 GY₁2·013 M₁2·013 Y₁2·013 ι₂2·013 G₂2·013 GY₂2·013 M₂2·013 Y₂2·013

      R₃2·013 : (E : ET2·013) → Pk.RelEq HL HT' mL mT' (λ a → ιUT' (ιLU a)) gSLT' (Pkg.trSc X2 Hv2 mv2 E pS₃2·013)
      R₃2·013 reflᶠ a b u u' = refl

      C₃2·013 : (E : ET2·013) → Pk.CloEq HL HT' mL mT' (λ a → ιUT' (ιLU a)) gSLT' (Pkg.trSc X2 Hv2 mv2 E pS₃2·013) (R₃2·013 E) gSmLT' (Pkg.trSmc X2 Hv2 mv2 E pS₃2·013 pSm₃2·013)
      C₃2·013 reflᶠ a b c refl refl = refl

      D′2·013 : (E : ET2·013) → _
      D′2·013 E = CCF.At.Gv.mvSide X2 Hv2 mv2 mY2 ι₁2·013 G₁2·013 GY₁2·013 M₁2·013 Y₁2·013 ι₂2·013 G₂2·013 GY₂2·013 M₂2·013 Y₂2·013 GY₃2·013 Y₃2·013 (Tl2·013 , Tlm2·013) d₀2·013 E

      te2·013 : (E : ET2·013) → FaceG.Cmp.TE ιLU ιUT' HL HU HT' mL mU mT' gS·LU·2 gSm·LU·2 gS·UT′ gSm·UT′ gSLT' gSmLT' (gT2·013 , gTm2·013)
                pS·LU·2 pS·UT′ (Pkg.trSc X2 Hv2 mv2 E pS₃2·013) R·LU·2 R·UT′ (R₃2·013 E) (fst (D′2·013 E))
      te2·013 reflᶠ a b x₁ x₂ x₃ s₁₂ s₂₃ s₁₃ = refl

      cp2·013 : (E : ET2·013) → FaceG.Cmp.CP ιLU ιUT' HL HU HT' mL mU mT' gS·LU·2 gSm·LU·2 gS·UT′ gSm·UT′ gSLT' gSmLT' (gT2·013 , gTm2·013)
                pS·LU·2 pSm·LU·2 pS·UT′ pSm·UT′ (Pkg.trSc X2 Hv2 mv2 E pS₃2·013) (Pkg.trSmc X2 Hv2 mv2 E pS₃2·013 pSm₃2·013)
                R·LU·2 C·LU·2 R·UT′ C·UT′ (R₃2·013 E) (C₃2·013 E) (D′2·013 E) (te2·013 E)
      cp2·013 reflᶠ a b c {g₁₂ = refl} {refl} {g₁₃} {refl} {refl} {f₁₃} refl refl = refl

      e₃2·013 : (E : ET2·013) → _
      e₃2·013 E = Edge.ePath HL HT' mL mT' (λ a → ιUT' (ιLU a)) gSLT' gSmLT' (Pkg.trSc X2 Hv2 mv2 E pS₃2·013) (Pkg.trSmc X2 Hv2 mv2 E pS₃2·013 pSm₃2·013) (R₃2·013 E) (C₃2·013 E)

      σ2·013 : (E : ET2·013) → _
      σ2·013 E = FaceG.Cmp.sideG ιLU ιUT' HL HU HT' mL mU mT' gS·LU·2 gSm·LU·2 gS·UT′ gSm·UT′ gSLT' gSmLT' (gT2·013 , gTm2·013)
                 pS·LU·2 pSm·LU·2 R·LU·2 C·LU·2 pS·UT′ pSm·UT′ R·UT′ C·UT′
                 (Pkg.trSc X2 Hv2 mv2 E pS₃2·013) (Pkg.trSmc X2 Hv2 mv2 E pS₃2·013 pSm₃2·013) (R₃2·013 E) (C₃2·013 E) (D′2·013 E) (te2·013 E) (cp2·013 E)

      ----------------------------------------------------------------
      -- (L, T, T′): chain 2, face 023.

      gT2·023 = TR.Sp.AtD.AtL.TLT k n hn' X' F' φ' t p w θ nIc nIU nIT
      gTm2·023 = TR.Sp.AtD.AtL.TLTm k n hn' X' F' φ' t p w θ nIc nIU nIT

      ET2·023 : SSet
      ET2·023 = _≡ᶠ_ {A = X2 ((s023 ⊙ᵉ e01) ⊙ᵉ ν₀ ₑ1) → X2 ((s023 ⊙ᵉ e12) ⊙ᵉ ν₁')} (λ a → ι₂2·023 (ι₁2·023 a)) (λ a → ι₂2·023 (ι₁2·023 a))

      pS₃2·023 = CCF.S₃ X2 Hv2 mv2 mY2 ι₁2·023 G₁2·023 GY₁2·023 M₁2·023 Y₁2·023 ι₂2·023 G₂2·023 GY₂2·023 M₂2·023 Y₂2·023
      pSm₃2·023 = CCF.Sm₃ X2 Hv2 mv2 mY2 ι₁2·023 G₁2·023 GY₁2·023 M₁2·023 Y₁2·023 ι₂2·023 G₂2·023 GY₂2·023 M₂2·023 Y₂2·023

      R₃2·023 : (E : ET2·023) → Pk.RelEq HL HT' mL mT' (λ a → ιθ (ιLT a)) gSLT' (Pkg.trSc X2 Hv2 mv2 E pS₃2·023)
      R₃2·023 reflᶠ a b u u' = refl

      C₃2·023 : (E : ET2·023) → Pk.CloEq HL HT' mL mT' (λ a → ιθ (ιLT a)) gSLT' (Pkg.trSc X2 Hv2 mv2 E pS₃2·023) (R₃2·023 E) gSmLT' (Pkg.trSmc X2 Hv2 mv2 E pS₃2·023 pSm₃2·023)
      C₃2·023 reflᶠ a b c refl refl = refl

      D′2·023 : (E : ET2·023) → _
      D′2·023 E = CCF.At.Gv.mvSide X2 Hv2 mv2 mY2 ι₁2·023 G₁2·023 GY₁2·023 M₁2·023 Y₁2·023 ι₂2·023 G₂2·023 GY₂2·023 M₂2·023 Y₂2·023 GY₃2·023 Y₃2·023 (Tl2·023 , Tlm2·023) d₀2·023 E

      te2·023 : (E : ET2·023) → FaceG.Cmp.TE ιLT ιθ HL HT HT' mL mT mT' gS·LT·2 gSm·LT·2 gS·TT′·2 gSm·TT′·2 gSLT' gSmLT' (gT2·023 , gTm2·023)
                pS·LT·2 pS·TT′·2 (Pkg.trSc X2 Hv2 mv2 E pS₃2·023) R·LT·2 R·TT′·2 (R₃2·023 E) (fst (D′2·023 E))
      te2·023 reflᶠ a b x₁ x₂ x₃ s₁₂ s₂₃ s₁₃ = refl

      cp2·023 : (E : ET2·023) → FaceG.Cmp.CP ιLT ιθ HL HT HT' mL mT mT' gS·LT·2 gSm·LT·2 gS·TT′·2 gSm·TT′·2 gSLT' gSmLT' (gT2·023 , gTm2·023)
                pS·LT·2 pSm·LT·2 pS·TT′·2 pSm·TT′·2 (Pkg.trSc X2 Hv2 mv2 E pS₃2·023) (Pkg.trSmc X2 Hv2 mv2 E pS₃2·023 pSm₃2·023)
                R·LT·2 C·LT·2 R·TT′·2 C·TT′·2 (R₃2·023 E) (C₃2·023 E) (D′2·023 E) (te2·023 E)
      cp2·023 reflᶠ a b c {g₁₂ = refl} {refl} {g₁₃} {refl} {refl} {f₁₃} refl refl = refl

      e₃2·023 : (E : ET2·023) → _
      e₃2·023 E = Edge.ePath HL HT' mL mT' (λ a → ιθ (ιLT a)) gSLT' gSmLT' (Pkg.trSc X2 Hv2 mv2 E pS₃2·023) (Pkg.trSmc X2 Hv2 mv2 E pS₃2·023 pSm₃2·023) (R₃2·023 E) (C₃2·023 E)

      σ2·023 : (E : ET2·023) → _
      σ2·023 E = FaceG.Cmp.sideG ιLT ιθ HL HT HT' mL mT mT' gS·LT·2 gSm·LT·2 gS·TT′·2 gSm·TT′·2 gSLT' gSmLT' (gT2·023 , gTm2·023)
                 pS·LT·2 pSm·LT·2 R·LT·2 C·LT·2 pS·TT′·2 pSm·TT′·2 R·TT′·2 C·TT′·2
                 (Pkg.trSc X2 Hv2 mv2 E pS₃2·023) (Pkg.trSmc X2 Hv2 mv2 E pS₃2·023 pSm₃2·023) (R₃2·023 E) (C₃2·023 E) (D′2·023 E) (te2·023 E) (cp2·023 E)

      toG2·023 : _
      toG2·023 = FaceG.toG ιLT ιθ HL HT HT' mL mT mT' e·LT·2 e·TT′·2 (e₃2·023 E2·023) (σ2·023 E2·023)

      fromG2·023 : _
      fromG2·023 = FaceG.fromG ιLT ιθ HL HT HT' mL mT mT' e·LT·2 e·TT′·2 (e₃2·023 E2·023) (σ2·023 E2·023)

      to2·023 : _
      to2·023 = λ Γ {γ₁} {γ₂} {γ₃} {γ₁₂} {γ₂₃} {γ₁₃} t → toC2·023 Γ (toG2·023 Γ {γ₁} {γ₂} {γ₃} {γ₁₂} {γ₂₃} {γ₁₃} t)

      from2·023 : _
      from2·023 = λ Γ {γ₁} {γ₂} {γ₃} {γ₁₂} {γ₂₃} {γ₁₃} t → fromG2·023 Γ (fromC2·023 Γ {γ₁} {γ₂} {γ₃} {γ₁₂} {γ₂₃} {γ₁₃} t)

      -- Type triangles carried along the same paths, and the round trips.
      tmT2·023 : _
      tmT2·023 = FaceT.tmG ιLT ιθ HL HT HT' mL mT mT' e·LT·2 e·TT′·2 (e₃2·023 E2·023) (σ2·023 E2·023)

      tmT⁻2·023 : _
      tmT⁻2·023 = FaceT.tmG⁻ ιLT ιθ HL HT HT' mL mT mT' e·LT·2 e·TT′·2 (e₃2·023 E2·023) (σ2·023 E2·023)

      ----------------------------------------------------------------
      -- (L, U, T′) through U′: chain 3, face 013.

      gT3·013 = TR.Sp.AtD.AtL.TLU' k n hn' X' F' φ' t p w θ nIc nIU nIT
      gTm3·013 = TR.Sp.AtD.AtL.TLUm' k n hn' X' F' φ' t p w θ nIc nIU nIT

      ET3·013 : SSet
      ET3·013 = _≡ᶠ_ {A = X3 ((s013 ⊙ᵉ e01) ⊙ᵉ ν₀ ₑ1) → X3 ((s013 ⊙ᵉ e12) ⊙ᵉ ν₁')} (λ a → ι₂3·013 (ι₁3·013 a)) (λ a → ι₂3·013 (ι₁3·013 a))

      pS₃3·013 = CCF.S₃ X3 Hv3 mv3 mY3 ι₁3·013 G₁3·013 GY₁3·013 M₁3·013 Y₁3·013 ι₂3·013 G₂3·013 GY₂3·013 M₂3·013 Y₂3·013
      pSm₃3·013 = CCF.Sm₃ X3 Hv3 mv3 mY3 ι₁3·013 G₁3·013 GY₁3·013 M₁3·013 Y₁3·013 ι₂3·013 G₂3·013 GY₂3·013 M₂3·013 Y₂3·013

      R₃3·013 : (E : ET3·013) → Pk.RelEq HL HT' mL mT' (λ a → (λ o → ιU'T' (ιx o)) (ιLU a)) gSLT' (Pkg.trSc X3 Hv3 mv3 E pS₃3·013)
      R₃3·013 reflᶠ a b u u' = refl

      C₃3·013 : (E : ET3·013) → Pk.CloEq HL HT' mL mT' (λ a → (λ o → ιU'T' (ιx o)) (ιLU a)) gSLT' (Pkg.trSc X3 Hv3 mv3 E pS₃3·013) (R₃3·013 E) gSmLT' (Pkg.trSmc X3 Hv3 mv3 E pS₃3·013 pSm₃3·013)
      C₃3·013 reflᶠ a b c refl refl = refl

      D′3·013 : (E : ET3·013) → _
      D′3·013 E = CCF.At.Gv.mvSide X3 Hv3 mv3 mY3 ι₁3·013 G₁3·013 GY₁3·013 M₁3·013 Y₁3·013 ι₂3·013 G₂3·013 GY₂3·013 M₂3·013 Y₂3·013 GY₃3·013 Y₃3·013 (Tl3·013 , Tlm3·013) d₀3·013 E

      te3·013 : (E : ET3·013) → FaceG.Cmp.TE ιLU (λ o → ιU'T' (ιx o)) HL HU HT' mL mU mT' gS·LU·3 gSm·LU·3 gS·UT′D gSm·UT′D gSLT' gSmLT' (gT3·013 , gTm3·013)
                pS·LU·3 pS·UT′D (Pkg.trSc X3 Hv3 mv3 E pS₃3·013) R·LU·3 R·UT′D (R₃3·013 E) (fst (D′3·013 E))
      te3·013 reflᶠ a b x₁ x₂ x₃ s₁₂ s₂₃ s₁₃ = refl

      cp3·013 : (E : ET3·013) → FaceG.Cmp.CP ιLU (λ o → ιU'T' (ιx o)) HL HU HT' mL mU mT' gS·LU·3 gSm·LU·3 gS·UT′D gSm·UT′D gSLT' gSmLT' (gT3·013 , gTm3·013)
                pS·LU·3 pSm·LU·3 pS·UT′D pSm·UT′D (Pkg.trSc X3 Hv3 mv3 E pS₃3·013) (Pkg.trSmc X3 Hv3 mv3 E pS₃3·013 pSm₃3·013)
                R·LU·3 C·LU·3 R·UT′D C·UT′D (R₃3·013 E) (C₃3·013 E) (D′3·013 E) (te3·013 E)
      cp3·013 reflᶠ a b c {g₁₂ = refl} {refl} {g₁₃} {refl} {refl} {f₁₃} refl refl = refl

      e₃3·013 : (E : ET3·013) → _
      e₃3·013 E = Edge.ePath HL HT' mL mT' (λ a → (λ o → ιU'T' (ιx o)) (ιLU a)) gSLT' gSmLT' (Pkg.trSc X3 Hv3 mv3 E pS₃3·013) (Pkg.trSmc X3 Hv3 mv3 E pS₃3·013 pSm₃3·013) (R₃3·013 E) (C₃3·013 E)

      σ3·013 : (E : ET3·013) → _
      σ3·013 E = FaceG.Cmp.sideG ιLU (λ o → ιU'T' (ιx o)) HL HU HT' mL mU mT' gS·LU·3 gSm·LU·3 gS·UT′D gSm·UT′D gSLT' gSmLT' (gT3·013 , gTm3·013)
                 pS·LU·3 pSm·LU·3 R·LU·3 C·LU·3 pS·UT′D pSm·UT′D R·UT′D C·UT′D
                 (Pkg.trSc X3 Hv3 mv3 E pS₃3·013) (Pkg.trSmc X3 Hv3 mv3 E pS₃3·013 pSm₃3·013) (R₃3·013 E) (C₃3·013 E) (D′3·013 E) (te3·013 E) (cp3·013 E)

      ----------------------------------------------------------------
      -- (L, U′, T′) = Pr′: chain 3, face 023.

      gT3·023 = SqH.Sp.AtD.AtL.TlA k n hn' X' F' φ' hM t p w nIc nIT
      gTm3·023 = SqH.Sp.AtD.AtL.TlmA k n hn' X' F' φ' hM t p w nIc nIT

      ET3·023 : SSet
      ET3·023 = _≡ᶠ_ {A = X3 ((s023 ⊙ᵉ e01) ⊙ᵉ ν₀ ₑ1) → X3 ((s023 ⊙ᵉ e12) ⊙ᵉ ν₁')} (λ a → ι₂3·023 (ι₁3·023 a)) (λ a → ι₂3·023 (ι₁3·023 a))

      pS₃3·023 = CCF.S₃ X3 Hv3 mv3 mY3 ι₁3·023 G₁3·023 GY₁3·023 M₁3·023 Y₁3·023 ι₂3·023 G₂3·023 GY₂3·023 M₂3·023 Y₂3·023
      pSm₃3·023 = CCF.Sm₃ X3 Hv3 mv3 mY3 ι₁3·023 G₁3·023 GY₁3·023 M₁3·023 Y₁3·023 ι₂3·023 G₂3·023 GY₂3·023 M₂3·023 Y₂3·023

      R₃3·023 : (E : ET3·023) → Pk.RelEq HL HT' mL mT' (λ a → ιU'T' ((λ a → ιx (ιLU a)) a)) gSLT' (Pkg.trSc X3 Hv3 mv3 E pS₃3·023)
      R₃3·023 reflᶠ a b u u' = refl

      C₃3·023 : (E : ET3·023) → Pk.CloEq HL HT' mL mT' (λ a → ιU'T' ((λ a → ιx (ιLU a)) a)) gSLT' (Pkg.trSc X3 Hv3 mv3 E pS₃3·023) (R₃3·023 E) gSmLT' (Pkg.trSmc X3 Hv3 mv3 E pS₃3·023 pSm₃3·023)
      C₃3·023 reflᶠ a b c refl refl = refl

      D′3·023 : (E : ET3·023) → _
      D′3·023 E = CCF.At.Gv.mvSide X3 Hv3 mv3 mY3 ι₁3·023 G₁3·023 GY₁3·023 M₁3·023 Y₁3·023 ι₂3·023 G₂3·023 GY₂3·023 M₂3·023 Y₂3·023 GY₃3·023 Y₃3·023 (Tl3·023 , Tlm3·023) d₀3·023 E

      te3·023 : (E : ET3·023) → FaceG.Cmp.TE (λ a → ιx (ιLU a)) ιU'T' HL HU' HT' mL mU' mT' gS·LU′ gSm·LU′ gS·U′T′ gSm·U′T′ gSLT' gSmLT' (gT3·023 , gTm3·023)
                pS·LU′ pS·U′T′ (Pkg.trSc X3 Hv3 mv3 E pS₃3·023) R·LU′ R·U′T′ (R₃3·023 E) (fst (D′3·023 E))
      te3·023 reflᶠ a b x₁ x₂ x₃ s₁₂ s₂₃ s₁₃ = refl

      cp3·023 : (E : ET3·023) → FaceG.Cmp.CP (λ a → ιx (ιLU a)) ιU'T' HL HU' HT' mL mU' mT' gS·LU′ gSm·LU′ gS·U′T′ gSm·U′T′ gSLT' gSmLT' (gT3·023 , gTm3·023)
                pS·LU′ pSm·LU′ pS·U′T′ pSm·U′T′ (Pkg.trSc X3 Hv3 mv3 E pS₃3·023) (Pkg.trSmc X3 Hv3 mv3 E pS₃3·023 pSm₃3·023)
                R·LU′ C·LU′ R·U′T′ C·U′T′ (R₃3·023 E) (C₃3·023 E) (D′3·023 E) (te3·023 E)
      cp3·023 reflᶠ a b c {g₁₂ = refl} {refl} {g₁₃} {refl} {refl} {f₁₃} refl refl = refl

      e₃3·023 : (E : ET3·023) → _
      e₃3·023 E = Edge.ePath HL HT' mL mT' (λ a → ιU'T' ((λ a → ιx (ιLU a)) a)) gSLT' gSmLT' (Pkg.trSc X3 Hv3 mv3 E pS₃3·023) (Pkg.trSmc X3 Hv3 mv3 E pS₃3·023 pSm₃3·023) (R₃3·023 E) (C₃3·023 E)

      σ3·023 : (E : ET3·023) → _
      σ3·023 E = FaceG.Cmp.sideG (λ a → ιx (ιLU a)) ιU'T' HL HU' HT' mL mU' mT' gS·LU′ gSm·LU′ gS·U′T′ gSm·U′T′ gSLT' gSmLT' (gT3·023 , gTm3·023)
                 pS·LU′ pSm·LU′ R·LU′ C·LU′ pS·U′T′ pSm·U′T′ R·U′T′ C·U′T′
                 (Pkg.trSc X3 Hv3 mv3 E pS₃3·023) (Pkg.trSmc X3 Hv3 mv3 E pS₃3·023 pSm₃3·023) (R₃3·023 E) (C₃3·023 E) (D′3·023 E) (te3·023 E) (cp3·023 E)
