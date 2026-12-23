{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- The six graphs of the cube and the maps between them, with naturality data
-- for each map, arranged so that the maps compose on the nose.
--
-- Fix a big cone over the n-simplex, with labels in degree M + 1, and a face
-- θ of that degree, with label x_θ.  Each graph is a category of elements:
-- its objects are simplices, its letters are faces.  All contain the lower
-- data L, the simplices of degree at most M:
--
--   L    only these;
--   U    and the simplex x_θ (the label cone);
--   c    and the top object, of degree n (the small cone);
--   U′   and all the simplices of degree M + 1 (the big lower data);
--   T    and both x_θ and the top object (the model at the face θ);
--   T′   and all these simplices and the top object (the big cone).
--
-- The maps are the inclusions L → c → T, L → U → T, and L → U → U′ → T′, the
-- map ι_θ : T → T′ that evaluates at the label x_θ, and their composites.
--
-- In the code L and U are Squares.Letters's TU.Ms and TU.Mb, c is TC.Mb, U′
-- is Tb.Mb, and T and T′ are those of Setup.FaceEvaluation, at q = snd (w θ)
-- and hM = Models.<-suc M M.  The chains need the edges (c, T′) and (U, T′)
-- along the composites ι_θ ∘ j and ι_θ ∘ ι_UT.  The given maps j′ and
-- ι_U′T′ ∘ ι_x agree with these up to homotopies hc and hU, which are refl
-- in every case and refl on the nose at the images of L:
--
--   SD, SmD      D's composite package U → U′ → T′: TopParts.Inclusion's
--                (Sx, Smx) retyped (the U′ → T′ package is the graph of
--                ≃-refl);
--   Sc, Smc      SecondPeel.BigConeGlue's JE package moved along hc;
--   SU, SmU      D's package moved along hU;
--   cellsC, cellsU   NatI's context relations moved along hc and hU
--                (Setup.PackageHomotopy.bridgeC);
--   TlB', TlmB'  the triangle (L, c, T′) at the moved package: on the nose
--                the one of SecondPeel.BigConeTower;
--   cellsB'      the ternary context relation of that triangle over (γ₁₂,
--                cellsC γ₂₃, γ₁₃) (Setup.TriangleHomotopy.bridgeT, with its
--                1→3 side brought back by bridgeC-β).
--
-- The names are written out with all their parameters, not through copies of
-- the modules.
------------------------------------------------------------------------

module Cayley.Comparison.Cube.Setup.Vertices where

open import Cayley.Foundations.Prelude
open import Cayley.Instances.SemiSimplicialTypes using (_<_ ; fzero ; fsuc ; Δ₊)
open import Cayley.Comparison.CayleySide.TruncatedData using (Ob)
open import Cayley.Correctness.Translation.Words using (ℕᵉ ; suc)
open import Cayley.Correctness.Syntax.Base using (module Syntax)
import Cayley.Comparison.CayleySide.TruncatedTypes as SL
import Cayley.Recursion.Step as RCo
import Cayley.Comparison.Assembly.ConePeeling as ConePeeling
import Cayley.Comparison.Assembly.ConeGraphs as ConeGraphs
open import Cayley.Comparison.Assembly.PeelingInstance using (module Models)
open import Cayley.Comparison.Naturality.Relation using (module NatI)
open import Cayley.Comparison.Naturality.Triangles.Generic using (Tri)
open import Cayley.Comparison.Naturality.Triangles.Main using (module NatTri)
import Cayley.Comparison.Naturality.Squares.Letters as SqL
import Cayley.Comparison.Naturality.SecondPeel.BigConeGlue as SqH
import Cayley.Comparison.Naturality.TopParts.Inclusion as R2X
import Cayley.Comparison.Cube.Setup.FaceEvaluation as Th
open import Cayley.Comparison.Cube.Setup.PackageHomotopy using (module Bridge)
open import Cayley.Comparison.Cube.Setup.TriangleHomotopy using (TlmTy ; trTri23 ; module BridgeT)

module Sp (k : ℕᵉ) where

  open ConePeeling k using (M)

  module AtD (n : ℕ) (hn' : suc M < n) (X' : Ob (suc M) → Set)
    (F' : (a b : Ob (suc M)) → SL.Δ≤ (suc M) a b → RCo.Fam (Ob (suc M)) (λ a _ → X' a) a b)
    (φ' : (a b c : Ob (suc M)) (g : SL.Δ≤ (suc M) b c) (f : SL.Δ≤ (suc M) a b)
        → F' a c (SL.Δ≤-comp (suc M) a b c g f)
        ≡ RCo.famcomp (Ob (suc M)) (λ a _ → X' a) a b c (F' b c g) (F' a b f)) where

    -- The cube's proof of M < M + 1 (TopParts.Inclusion's cones are taken at it).
    hM : M < suc M
    hM = Models.<-suc M M

    module AtL (t : ConePeeling.AtData.Sm.Ftop k n hn' X' F' φ' hM)
               (p : ConePeeling.AtData.Sm.φtop k n hn' X' F' φ' hM t)
               (w : (θ : Δ₊ (suc M) n) → Σ (X' fzero) (ConePeeling.AtData.Qθ k n hn' X' F' φ' hM θ t))
               (θ : Δ₊ (suc M) n)
               (nIc : (a : Ob (suc M)) → ConeGraphs.Gr M n a fzero → ⊥)
               (nIU : (a : Ob (suc M)) → ConeGraphs.Gr M (suc M) a fzero → ⊥)
               (nIT : (a : Ob (suc (suc M))) → ConeGraphs.Gr (suc M) n a fzero → ⊥) where

      open Syntax using (Con)

      xθ : X' fzero
      xθ = fst (w θ)

      tz : ConePeeling.AtData.Tp.Ftop k n hn' X' F' φ' hM
      tz = Th.Sp.AtD.AtL.tz k n hn' X' F' φ' hM t p w θ nIc nIU nIT

      pz : ConePeeling.AtData.Tp.φtop k n hn' X' F' φ' hM tz
      pz = Th.Sp.AtD.AtL.pz k n hn' X' F' φ' hM t p w θ nIc nIU nIT

      ----------------------------------------------------------------
      -- The vertices' letters.

      ObL : Set
      ObL = SqL.Sp.AtD.AtTh.TU.Ms.∫Ob k n hn' X' F' φ' hM t p θ tz pz (snd (w θ)) nIc nIU
      HL : ObL → ObL → Set
      HL = SqL.Sp.AtD.AtTh.TU.Ms.∫H k n hn' X' F' φ' hM t p θ tz pz (snd (w θ)) nIc nIU
      mL : (a b c : ObL) → HL b c → HL a b → HL a c
      mL = SqL.Sp.AtD.AtTh.TU.Ms.∫m k n hn' X' F' φ' hM t p θ tz pz (snd (w θ)) nIc nIU

      Obc : Set
      Obc = SqL.Sp.AtD.AtTh.TC.Mb.∫Ob k n hn' X' F' φ' hM t p θ tz pz (snd (w θ)) nIc nIU
      Hc : Obc → Obc → Set
      Hc = SqL.Sp.AtD.AtTh.TC.Mb.∫H k n hn' X' F' φ' hM t p θ tz pz (snd (w θ)) nIc nIU
      mc : (a b c : Obc) → Hc b c → Hc a b → Hc a c
      mc = SqL.Sp.AtD.AtTh.TC.Mb.∫m k n hn' X' F' φ' hM t p θ tz pz (snd (w θ)) nIc nIU

      ObU : Set
      ObU = SqL.Sp.AtD.AtTh.TU.Mb.∫Ob k n hn' X' F' φ' hM t p θ tz pz (snd (w θ)) nIc nIU
      HU : ObU → ObU → Set
      HU = SqL.Sp.AtD.AtTh.TU.Mb.∫H k n hn' X' F' φ' hM t p θ tz pz (snd (w θ)) nIc nIU
      mU : (a b c : ObU) → HU b c → HU a b → HU a c
      mU = SqL.Sp.AtD.AtTh.TU.Mb.∫m k n hn' X' F' φ' hM t p θ tz pz (snd (w θ)) nIc nIU

      ObU' : Set
      ObU' = R2X.AtX.Tb.Mb.∫Ob k X' F' φ' (λ _ → nIU)
      HU' : ObU' → ObU' → Set
      HU' = R2X.AtX.Tb.Mb.∫H k X' F' φ' (λ _ → nIU)
      mU' : (a b c : ObU') → HU' b c → HU' a b → HU' a c
      mU' = R2X.AtX.Tb.Mb.∫m k X' F' φ' (λ _ → nIU)

      ObT : Set
      ObT = Th.Sp.AtD.AtL.ObT k n hn' X' F' φ' hM t p w θ nIc nIU nIT
      HT : ObT → ObT → Set
      HT = Th.Sp.AtD.AtL.HT k n hn' X' F' φ' hM t p w θ nIc nIU nIT
      mT : (a b c : ObT) → HT b c → HT a b → HT a c
      mT = Th.Sp.AtD.AtL.mT k n hn' X' F' φ' hM t p w θ nIc nIU nIT

      ObT' : Set
      ObT' = Th.Sp.AtD.AtL.ObT' k n hn' X' F' φ' hM t p w θ nIc nIU nIT
      HT' : ObT' → ObT' → Set
      HT' = Th.Sp.AtD.AtL.HT' k n hn' X' F' φ' hM t p w θ nIc nIU nIT
      mT' : (a b c : ObT') → HT' b c → HT' a b → HT' a c
      mT' = Th.Sp.AtD.AtL.mT' k n hn' X' F' φ' hM t p w θ nIc nIU nIT

      ----------------------------------------------------------------
      -- The maps.

      ιLc : ObL → Obc
      ιLc = SqL.Sp.AtD.AtTh.TC.R.ι k n hn' X' F' φ' hM t p θ tz pz (snd (w θ)) nIc nIU
      ιLU : ObL → ObU
      ιLU = SqL.Sp.AtD.AtTh.TU.R.ι k n hn' X' F' φ' hM t p θ tz pz (snd (w θ)) nIc nIU
      ιcT : Obc → ObT
      ιcT = SqL.Sp.AtD.AtTh.ιj k n hn' X' F' φ' hM t p θ tz pz (snd (w θ)) nIc nIU
      ιUT : ObU → ObT
      ιUT = SqL.Sp.AtD.AtTh.HI.TE.R.ι k n hn' X' F' φ' hM t p θ tz pz (snd (w θ)) nIc nIU
      j' : Obc → ObT'
      j' = SqH.Sp.AtD.AtL.ιj k n hn' X' F' φ' hM t p w nIc nIT
      ιx : ObU → ObU'
      ιx = R2X.AtX.AtTop.ιx k X' F' φ' (λ _ → nIU) xθ
      ιU'T' : ObU' → ObT'
      ιU'T' = SqH.Sp.AtD.AtL.XT.T.R.ι k n hn' X' F' φ' hM t p w nIc nIT
      ιθ : ObT → ObT'
      ιθ = Th.Sp.AtD.AtL.ιθ k n hn' X' F' φ' hM t p w θ nIc nIU nIT

      -- The chains' maps at the two edges, and the homotopies.
      ιcT' : Obc → ObT'
      ιcT' o = ιθ (ιcT o)

      ιUT' : ObU → ObT'
      ιUT' o = ιθ (ιUT o)

      hc : (o : Obc) → j' o ≡ ιcT' o
      hc (fzero , w₀) = refl
      hc (fsuc a , w₀) = refl

      hU : (o : ObU) → ιU'T' (ιx o) ≡ ιUT' o
      hU (fzero , u)  = refl
      hU (fsuc a , v) = refl

      ----------------------------------------------------------------
      -- The given packages along j′ (HXT) and through U′ (D).

      SJ : (a b : Obc) → Hc a b → HT' (j' a) (j' b) → Set
      SJ = SqH.Sp.AtD.AtL.JE.R.S k n hn' X' F' φ' hM t p w nIc nIT

      SJm : (a b c : Obc) {g' : Hc b c} {g : HT' (j' b) (j' c)} {f' : Hc a b} {f : HT' (j' a) (j' b)}
          → SJ b c g' g → SJ a b f' f → SJ a c (mc a b c g' f') (mT' (j' a) (j' b) (j' c) g f)
      SJm = SqH.Sp.AtD.AtL.JE.R.Sm k n hn' X' F' φ' hM t p w nIc nIT

      SD : (a b : ObU) → HU a b → HT' (ιU'T' (ιx a)) (ιU'T' (ιx b)) → Set
      SD = R2X.AtX.AtTop.Sx k X' F' φ' (λ _ → nIU) xθ

      SmD : (a b c : ObU) {g' : HU b c} {g : HT' (ιU'T' (ιx b)) (ιU'T' (ιx c))} {f' : HU a b}
            {f : HT' (ιU'T' (ιx a)) (ιU'T' (ιx b))}
          → SD b c g' g → SD a b f' f → SD a c (mU a b c g' f') (mT' (ιU'T' (ιx a)) (ιU'T' (ιx b)) (ιU'T' (ιx c)) g f)
      SmD = R2X.AtX.AtTop.Smx k X' F' φ' (λ _ → nIU) xθ

      ----------------------------------------------------------------
      -- The other edges' packages (references, for Setup.Triangles).

      ιLT : ObL → ObT
      ιLT = SqL.Sp.AtD.AtTh.ι₁₃ k n hn' X' F' φ' hM t p θ tz pz (snd (w θ)) nIc nIU

      SLU : (a b : ObL) → HL a b → HU (ιLU a) (ιLU b) → Set
      SLU = SqL.Sp.AtD.AtTh.TU.R.S k n hn' X' F' φ' hM t p θ tz pz (snd (w θ)) nIc nIU

      SmLU : (a b c : ObL) {g' : HL b c} {g : HU (ιLU b) (ιLU c)} {f' : HL a b} {f : HU (ιLU a) (ιLU b)}
           → SLU b c g' g → SLU a b f' f → SLU a c (mL a b c g' f') (mU (ιLU a) (ιLU b) (ιLU c) g f)
      SmLU = SqL.Sp.AtD.AtTh.TU.R.Sm k n hn' X' F' φ' hM t p θ tz pz (snd (w θ)) nIc nIU

      SLT : (a b : ObL) → HL a b → HT (ιLT a) (ιLT b) → Set
      SLT = SqL.Sp.AtD.AtTh.S₁₃ k n hn' X' F' φ' hM t p θ tz pz (snd (w θ)) nIc nIU

      SmLT : (a b c : ObL) {g' : HL b c} {g : HT (ιLT b) (ιLT c)} {f' : HL a b} {f : HT (ιLT a) (ιLT b)}
           → SLT b c g' g → SLT a b f' f → SLT a c (mL a b c g' f') (mT (ιLT a) (ιLT b) (ιLT c) g f)
      SmLT = SqL.Sp.AtD.AtTh.Sm₁₃ k n hn' X' F' φ' hM t p θ tz pz (snd (w θ)) nIc nIU

      ScT : (a b : Obc) → Hc a b → HT (ιcT a) (ιcT b) → Set
      ScT = SqL.Sp.AtD.AtTh.RJ.S k n hn' X' F' φ' hM t p θ tz pz (snd (w θ)) nIc nIU

      SmcT : (a b c : Obc) {g' : Hc b c} {g : HT (ιcT b) (ιcT c)} {f' : Hc a b} {f : HT (ιcT a) (ιcT b)}
           → ScT b c g' g → ScT a b f' f → ScT a c (mc a b c g' f') (mT (ιcT a) (ιcT b) (ιcT c) g f)
      SmcT = SqL.Sp.AtD.AtTh.RJ.Sm k n hn' X' F' φ' hM t p θ tz pz (snd (w θ)) nIc nIU

      SUT : (a b : ObU) → HU a b → HT (ιUT a) (ιUT b) → Set
      SUT = SqL.Sp.AtD.AtTh.HI.TE.R.S k n hn' X' F' φ' hM t p θ tz pz (snd (w θ)) nIc nIU

      SmUT : (a b c : ObU) {g' : HU b c} {g : HT (ιUT b) (ιUT c)} {f' : HU a b} {f : HT (ιUT a) (ιUT b)}
           → SUT b c g' g → SUT a b f' f → SUT a c (mU a b c g' f') (mT (ιUT a) (ιUT b) (ιUT c) g f)
      SmUT = SqL.Sp.AtD.AtTh.HI.TE.R.Sm k n hn' X' F' φ' hM t p θ tz pz (snd (w θ)) nIc nIU

      Sθ : (a b : ObT) → HT a b → HT' (ιθ a) (ιθ b) → Set
      Sθ = Th.Sp.AtD.AtL.Sθ k n hn' X' F' φ' hM t p w θ nIc nIU nIT

      Smθ : (a b c : ObT) {g' : HT b c} {g : HT' (ιθ b) (ιθ c)} {f' : HT a b} {f : HT' (ιθ a) (ιθ b)}
          → Sθ b c g' g → Sθ a b f' f → Sθ a c (mT a b c g' f') (mT' (ιθ a) (ιθ b) (ιθ c) g f)
      Smθ = Th.Sp.AtD.AtL.Smθ k n hn' X' F' φ' hM t p w θ nIc nIU nIT

      SUx : (a b : ObU) → HU a b → HU' (ιx a) (ιx b) → Set
      SUx = R2X.AtX.AtTop.Sx k X' F' φ' (λ _ → nIU) xθ

      SmUx : (a b c : ObU) {g' : HU b c} {g : HU' (ιx b) (ιx c)} {f' : HU a b} {f : HU' (ιx a) (ιx b)}
           → SUx b c g' g → SUx a b f' f → SUx a c (mU a b c g' f') (mU' (ιx a) (ιx b) (ιx c) g f)
      SmUx = R2X.AtX.AtTop.Smx k X' F' φ' (λ _ → nIU) xθ

      SXT : (a b : ObU') → HU' a b → HT' (ιU'T' a) (ιU'T' b) → Set
      SXT = SqH.Sp.AtD.AtL.XT.T.R.S k n hn' X' F' φ' hM t p w nIc nIT

      SmXT : (a b c : ObU') {g' : HU' b c} {g : HT' (ιU'T' b) (ιU'T' c)} {f' : HU' a b} {f : HT' (ιU'T' a) (ιU'T' b)}
           → SXT b c g' g → SXT a b f' f → SXT a c (mU' a b c g' f') (mT' (ιU'T' a) (ιU'T' b) (ιU'T' c) g f)
      SmXT = SqH.Sp.AtD.AtL.XT.T.R.Sm k n hn' X' F' φ' hM t p w nIc nIT

      ----------------------------------------------------------------
      -- The moved packages.

      Sc : (a b : Obc) → Hc a b → HT' (ιcT' a) (ιcT' b) → Set
      Sc = Bridge.Sh Hc HT' mc mT' {j'} SJ SJm {ιcT'} hc

      Smc : (a b c : Obc) {g' : Hc b c} {g : HT' (ιcT' b) (ιcT' c)} {f' : Hc a b} {f : HT' (ιcT' a) (ιcT' b)}
          → Sc b c g' g → Sc a b f' f → Sc a c (mc a b c g' f') (mT' (ιcT' a) (ιcT' b) (ιcT' c) g f)
      Smc = Bridge.Smh Hc HT' mc mT' {j'} SJ SJm {ιcT'} hc

      SU : (a b : ObU) → HU a b → HT' (ιUT' a) (ιUT' b) → Set
      SU = Bridge.Sh HU HT' mU mT' {λ o → ιU'T' (ιx o)} SD SmD {ιUT'} hU

      SmU : (a b c : ObU) {g' : HU b c} {g : HT' (ιUT' b) (ιUT' c)} {f' : HU a b} {f : HT' (ιUT' a) (ιUT' b)}
          → SU b c g' g → SU a b f' f → SU a c (mU a b c g' f') (mT' (ιUT' a) (ιUT' b) (ιUT' c) g f)
      SmU = Bridge.Smh HU HT' mU mT' {λ o → ιU'T' (ιx o)} SD SmD {ιUT'} hU

      ----------------------------------------------------------------
      -- The edges' NatI cells, moved.

      cellsC : (Γ : Con) {γ₁ : _} {γ₂ : _}
             → NatI.⟦_⟧Cᴺ j' Hc HT' mc mT' SJ SJm Γ γ₁ γ₂ → NatI.⟦_⟧Cᴺ ιcT' Hc HT' mc mT' Sc Smc Γ γ₁ γ₂
      cellsC = Bridge.bridgeC Hc HT' mc mT' {j'} SJ SJm ιcT' hc

      cellsU : (Γ : Con) {γ₁ : _} {γ₂ : _}
             → NatI.⟦_⟧Cᴺ (λ o → ιU'T' (ιx o)) HU HT' mU mT' SD SmD Γ γ₁ γ₂
             → NatI.⟦_⟧Cᴺ ιUT' HU HT' mU mT' SU SmU Γ γ₁ γ₂
      cellsU = Bridge.bridgeC HU HT' mU mT' {λ o → ιU'T' (ιx o)} SD SmD ιUT' hU

      ----------------------------------------------------------------
      -- Triangle B′ (L, c, T′) at the moved package.

      SLc : (a b : ObL) → HL a b → Hc (ιLc a) (ιLc b) → Set
      SLc = SqH.Sp.AtD.AtL.XC.T.R.S k n hn' X' F' φ' hM t p w nIc nIT

      SmLc : (a b c : ObL) {g' : HL b c} {g : Hc (ιLc b) (ιLc c)} {f' : HL a b} {f : Hc (ιLc a) (ιLc b)}
           → SLc b c g' g → SLc a b f' f → SLc a c (mL a b c g' f') (mc (ιLc a) (ιLc b) (ιLc c) g f)
      SmLc = SqH.Sp.AtD.AtL.XC.T.R.Sm k n hn' X' F' φ' hM t p w nIc nIT

      SLT' : (a b : ObL) → HL a b → HT' (ιcT' (ιLc a)) (ιcT' (ιLc b)) → Set
      SLT' = SqH.Sp.AtD.AtL.S₁₃ k n hn' X' F' φ' hM t p w nIc nIT

      SmLT' : (a b c : ObL) {g' : HL b c} {g : HT' (ιcT' (ιLc b)) (ιcT' (ιLc c))} {f' : HL a b}
              {f : HT' (ιcT' (ιLc a)) (ιcT' (ιLc b))}
            → SLT' b c g' g → SLT' a b f' f
            → SLT' a c (mL a b c g' f') (mT' (ιcT' (ιLc a)) (ιcT' (ιLc b)) (ιcT' (ιLc c)) g f)
      SmLT' = SqH.Sp.AtD.AtL.Sm₁₃ k n hn' X' F' φ' hM t p w nIc nIT

      TlB' : (a b : ObL) → Tri (SLc a b) (Sc (ιLc a) (ιLc b)) (SLT' a b)
      TlB' = SqH.Sp.AtD.AtL.TlB k n hn' X' F' φ' hM t p w nIc nIT

      TlmB' : TlmTy ιLc ιcT' HL Hc HT' mL mc mT' SLc SmLc Sc Smc SLT' SmLT' TlB'
      TlmB' = SqH.Sp.AtD.AtL.TlmB k n hn' X' F' φ' hM t p w nIc nIT

      -- Its context triangles, carried along hc.
      cellsB' : (Γ : Con) {γ₁ : _} {γ₂ : _} {γ₃ : _} {γ₁₂ : _} {γ₂₃ : _} {γ₁₃ : _}
              → NatTri.⟦_⟧Cᵀ ιLc j' HL Hc HT' mL mc mT' SLc SmLc SJ SJm SLT' SmLT' TlB' TlmB'
                             Γ γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃
              → NatTri.⟦_⟧Cᵀ ιLc ιcT' HL Hc HT' mL mc mT' SLc SmLc Sc Smc SLT' SmLT' TlB' TlmB'
                             Γ γ₁ γ₂ γ₃ γ₁₂ (cellsC Γ γ₂₃) γ₁₃
      cellsB' Γ {γ₁} {γ₂} {γ₃} {γ₁₂} {γ₂₃} {γ₁₃} c =
        trTri23 (NatTri.⟦_⟧Cᵀ ιLc ιcT' HL Hc HT' mL mc mT' SLc SmLc Sc Smc SLT' SmLT' TlB' TlmB' Γ) refl
                (Bridge.bridgeC-β HL HT' mL mT' {λ a → j' (ιLc a)} SLT' SmLT' Γ γ₁₃)
                (BridgeT.bridgeT ιLc HL Hc HT' mL mc mT' SLc SmLc j' SJ SJm SLT' SmLT' TlB' TlmB'
                                 Γ {γ₁} {γ₂} {γ₃} {γ₁₂} {γ₂₃} {γ₁₃} ιcT' hc c)
