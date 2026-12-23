{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- The maps between the six graphs form three chains from the lower data L to
-- the big cone T′, along which objects and letters compose on the nose.
--
-- These are the data over which ChainModels builds the simplicial model.
-- Two chains share the face (L, T, T′), and two share the edge from L to U.
-- Every map out of L is the identity on letters, hence an embedding, and
-- this is what uniqueness of completion needs at the faces through L.  The
-- vertices and maps are those of Setup.Vertices:
--
--   chain 1   (L, c, T, T′):   fsuc, j, ι_θ;
--   chain 2   (L, U, T, T′):   fsuc, U → T, ι_θ;
--   chain 3   (L, U, U′, T′):  fsuc, ι_x, U′ → T′.
--
-- For each chain i:
--
--   Xᵢ, Hvᵢ, mvᵢ   the objects, letters, and composition at each vertex (one
--                  spelling per vertex across the chains);
--   cᵢ, lcᵢ        the maps of the consecutive edges, on objects and on
--                  letters: the identity on letters out of L, and eHj,
--                  RestParts.FaceInstance's eH, eHx, and eHθ;
--   lmᵢ            the proofs that they preserve composition: refl, μj,
--                  RestParts.FaceInstance's μ, μx, and μθ;
--   cmpᵢ, lcmpᵢ    the object and letter equations at the four triangles:
--                  reflᶠ, by cases;
--   embKᵢ          every edge out of L is an embedding on letters.
--
-- At the non-consecutive edges the chains' maps are the composites, in
-- particular ι_θ ∘ j at (c, T′) and ι_θ ∘ ι_UT at (U, T′).  The maps that
-- arise directly, j′ and ι_U′T′ ∘ ι_x, are equal to these only up to a
-- homotopy; the naturality data along them are moved in Setup.Vertices.
--
-- The names are written out with all their parameters, since copies of the
-- modules are slow to check.
------------------------------------------------------------------------

module Cayley.Comparison.Cube.Setup.Chains where

open import Cayley.Foundations.Prelude
open import Cayley.Instances.SemiSimplicialTypes using (_<_ ; fzero ; Δ₊)
open import Cayley.Comparison.CayleySide.TruncatedData using (Ob)
open import Cayley.Correctness.Translation.Words using () renaming (ℕᵉ to ℕʷ)
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; Thᵉ ; done ; keep ; skip ; reflᶠ)
import Cayley.Comparison.CayleySide.TruncatedTypes as SL
import Cayley.Recursion.Step as RCo
import Cayley.Comparison.Assembly.ConePeeling as ConePeeling
import Cayley.Comparison.Assembly.ConeGraphs as ConeGraphs
open import Cayley.Comparison.Assembly.PeelingInstance using (module Models)
open import Cayley.Comparison.Model.OuterSigma using (_,ᵉ_)
open import Cayley.Comparison.Model.Uniqueness.Statement using (isEmb)
open import Cayley.Comparison.Model.Uniqueness.Step02 using (equiv→emb)
open import Cayley.Comparison.Model.Nerve.Base using (module Mv)
open import Cayley.Comparison.Model.Nerve.Chains using (Chain ; fn)
import Cayley.Comparison.Model.Nerve.Chains as Ch
open import Cayley.Comparison.Model.Letters.Base using (ₑ1 ; ₑ3)
open import Cayley.Comparison.Model.Letters.Strict.Main using (LChain ; fnL)
open import Cayley.Comparison.Model.Letters.Graphs.Chains using (LMu ; fnM)
open import Cayley.Comparison.Model.Letters.Graphs.Step03 using (module GCY0)
open import Cayley.Comparison.Model.Letters.Graphs.Main using (module GCR)
import Cayley.Comparison.Naturality.Squares.Letters as SqL
import Cayley.Comparison.Naturality.RestParts.FaceInstance as HTI
import Cayley.Comparison.Naturality.TopParts.Inclusion as R2X
import Cayley.Comparison.Cube.Setup.FaceEvaluation as Th
import Cayley.Comparison.Cube.Setup.Vertices as BC

-- The identity is an embedding.
idEmb : {A : Set} → isEmb (λ (u : A) → u)
idEmb = equiv→emb (λ u → u) (snd ≃-refl)

-- The edges of the 3-simplex.
d01 d12 d23 d02 d13 d03 : Thᵉ (suc (suc zero)) (suc ₑ3)
d01 = keep (keep (skip (skip done)))
d12 = skip (keep (keep (skip done)))
d23 = skip (skip (keep (keep done)))
d02 = keep (skip (keep (skip done)))
d13 = skip (keep (skip (keep done)))
d03 = keep (skip (skip (keep done)))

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
      -- Setup.Vertices's vertices and maps (references).

      xθ : X' fzero
      xθ = BC.Sp.AtD.AtL.xθ k n hn' X' F' φ' t p w θ nIc nIU nIT
      tz : ConePeeling.AtData.Tp.Ftop k n hn' X' F' φ' hM
      tz = BC.Sp.AtD.AtL.tz k n hn' X' F' φ' t p w θ nIc nIU nIT
      pz : ConePeeling.AtData.Tp.φtop k n hn' X' F' φ' hM tz
      pz = BC.Sp.AtD.AtL.pz k n hn' X' F' φ' t p w θ nIc nIU nIT

      ObL : Set
      ObL = BC.Sp.AtD.AtL.ObL k n hn' X' F' φ' t p w θ nIc nIU nIT
      HL : ObL → ObL → Set
      HL = BC.Sp.AtD.AtL.HL k n hn' X' F' φ' t p w θ nIc nIU nIT
      mL : (a b c : ObL) → HL b c → HL a b → HL a c
      mL = BC.Sp.AtD.AtL.mL k n hn' X' F' φ' t p w θ nIc nIU nIT

      Obc : Set
      Obc = BC.Sp.AtD.AtL.Obc k n hn' X' F' φ' t p w θ nIc nIU nIT
      Hc : Obc → Obc → Set
      Hc = BC.Sp.AtD.AtL.Hc k n hn' X' F' φ' t p w θ nIc nIU nIT
      mc : (a b c : Obc) → Hc b c → Hc a b → Hc a c
      mc = BC.Sp.AtD.AtL.mc k n hn' X' F' φ' t p w θ nIc nIU nIT

      ObU : Set
      ObU = BC.Sp.AtD.AtL.ObU k n hn' X' F' φ' t p w θ nIc nIU nIT
      HU : ObU → ObU → Set
      HU = BC.Sp.AtD.AtL.HU k n hn' X' F' φ' t p w θ nIc nIU nIT
      mU : (a b c : ObU) → HU b c → HU a b → HU a c
      mU = BC.Sp.AtD.AtL.mU k n hn' X' F' φ' t p w θ nIc nIU nIT

      ObU' : Set
      ObU' = BC.Sp.AtD.AtL.ObU' k n hn' X' F' φ' t p w θ nIc nIU nIT
      HU' : ObU' → ObU' → Set
      HU' = BC.Sp.AtD.AtL.HU' k n hn' X' F' φ' t p w θ nIc nIU nIT
      mU' : (a b c : ObU') → HU' b c → HU' a b → HU' a c
      mU' = BC.Sp.AtD.AtL.mU' k n hn' X' F' φ' t p w θ nIc nIU nIT

      ObT : Set
      ObT = BC.Sp.AtD.AtL.ObT k n hn' X' F' φ' t p w θ nIc nIU nIT
      HT : ObT → ObT → Set
      HT = BC.Sp.AtD.AtL.HT k n hn' X' F' φ' t p w θ nIc nIU nIT
      mT : (a b c : ObT) → HT b c → HT a b → HT a c
      mT = BC.Sp.AtD.AtL.mT k n hn' X' F' φ' t p w θ nIc nIU nIT

      ObT' : Set
      ObT' = BC.Sp.AtD.AtL.ObT' k n hn' X' F' φ' t p w θ nIc nIU nIT
      HT' : ObT' → ObT' → Set
      HT' = BC.Sp.AtD.AtL.HT' k n hn' X' F' φ' t p w θ nIc nIU nIT
      mT' : (a b c : ObT') → HT' b c → HT' a b → HT' a c
      mT' = BC.Sp.AtD.AtL.mT' k n hn' X' F' φ' t p w θ nIc nIU nIT

      ιLc : ObL → Obc
      ιLc = BC.Sp.AtD.AtL.ιLc k n hn' X' F' φ' t p w θ nIc nIU nIT
      ιLU : ObL → ObU
      ιLU = BC.Sp.AtD.AtL.ιLU k n hn' X' F' φ' t p w θ nIc nIU nIT
      ιcT : Obc → ObT
      ιcT = BC.Sp.AtD.AtL.ιcT k n hn' X' F' φ' t p w θ nIc nIU nIT
      ιUT : ObU → ObT
      ιUT = BC.Sp.AtD.AtL.ιUT k n hn' X' F' φ' t p w θ nIc nIU nIT
      ιx : ObU → ObU'
      ιx = BC.Sp.AtD.AtL.ιx k n hn' X' F' φ' t p w θ nIc nIU nIT
      ιU'T' : ObU' → ObT'
      ιU'T' = BC.Sp.AtD.AtL.ιU'T' k n hn' X' F' φ' t p w θ nIc nIU nIT
      ιθ : ObT → ObT'
      ιθ = BC.Sp.AtD.AtL.ιθ k n hn' X' F' φ' t p w θ nIc nIU nIT

      ----------------------------------------------------------------
      -- The consecutive letter maps and their composition proofs.

      eHj : (x y : Obc) → Hc x y ≃ HT (ιcT x) (ιcT y)
      eHj = SqL.Sp.AtD.AtTh.eHj k n hn' X' F' φ' hM t p θ tz pz (snd (w θ)) nIc nIU

      μj : (x y z : Obc) (g : Hc y z) (f : Hc x y)
         → fst (eHj x z) (mc x y z g f) ≡ mT (ιcT x) (ιcT y) (ιcT z) (fst (eHj y z) g) (fst (eHj x y) f)
      μj = SqL.Sp.AtD.AtTh.μj k n hn' X' F' φ' hM t p θ tz pz (snd (w θ)) nIc nIU

      eHU : (x y : ObU) → HU x y ≃ HT (ιUT x) (ιUT y)
      eHU = HTI.Sp.AtD.AtTh.eH k n hn' X' F' φ' hM t p θ tz pz (snd (w θ))

      μU : (x y z : ObU) (g : HU y z) (f : HU x y)
         → fst (eHU x z) (mU x y z g f) ≡ mT (ιUT x) (ιUT y) (ιUT z) (fst (eHU y z) g) (fst (eHU x y) f)
      μU = HTI.Sp.AtD.AtTh.μ k n hn' X' F' φ' hM t p θ tz pz (snd (w θ))

      eHx : (x y : ObU) → HU x y ≃ HU' (ιx x) (ιx y)
      eHx = R2X.AtX.AtTop.eHx k X' F' φ' (λ _ → nIU) xθ

      μx : (x y z : ObU) (g : HU y z) (f : HU x y)
         → fst (eHx x z) (mU x y z g f) ≡ mU' (ιx x) (ιx y) (ιx z) (fst (eHx y z) g) (fst (eHx x y) f)
      μx = R2X.AtX.AtTop.μx k X' F' φ' (λ _ → nIU) xθ

      eHθ : (x y : ObT) → HT x y → HT' (ιθ x) (ιθ y)
      eHθ = Th.Sp.AtD.AtL.eHθ k n hn' X' F' φ' hM t p w θ nIc nIU nIT

      μθ : (x y z : ObT) (g : HT y z) (f : HT x y)
         → eHθ x z (mT x y z g f) ≡ mT' (ιθ x) (ιθ y) (ιθ z) (eHθ y z g) (eHθ x y f)
      μθ = Th.Sp.AtD.AtL.μθ k n hn' X' F' φ' hM t p w θ nIc nIU nIT

      ----------------------------------------------------------------
      -- Chain 1: (L, c, T, T′).

      X₁ : Thᵉ ₑ1 (suc ₑ3) → Set
      X₁ (keep _)                      = ObL
      X₁ (skip (keep _))               = Obc
      X₁ (skip (skip (keep _)))        = ObT
      X₁ (skip (skip (skip (keep _)))) = ObT'
      X₁ (skip (skip (skip (skip ()))))

      Hv₁ : (v : Thᵉ ₑ1 (suc ₑ3)) → X₁ v → X₁ v → Set
      Hv₁ (keep _)                      = HL
      Hv₁ (skip (keep _))               = Hc
      Hv₁ (skip (skip (keep _)))        = HT
      Hv₁ (skip (skip (skip (keep _)))) = HT'
      Hv₁ (skip (skip (skip (skip ()))))

      mv₁ : (v : Thᵉ ₑ1 (suc ₑ3)) (a b c : X₁ v) → Hv₁ v b c → Hv₁ v a b → Hv₁ v a c
      mv₁ (keep _)                      = mL
      mv₁ (skip (keep _))               = mc
      mv₁ (skip (skip (keep _)))        = mT
      mv₁ (skip (skip (skip (keep _)))) = mT'
      mv₁ (skip (skip (skip (skip ()))))

      c₁ : Chain ₑ3 X₁
      c₁ = fn ιLc ,ᵉ (fn ιcT ,ᵉ (fn ιθ ,ᵉ _))

      lc₁ : LChain ₑ3 X₁ Hv₁ c₁
      lc₁ = fnL (λ u → u) ,ᵉ (fnL (λ {a} {b} u → fst (eHj a b) u) ,ᵉ (fnL (λ {a} {b} u → eHθ a b u) ,ᵉ _))

      lm₁ : LMu ₑ3 X₁ Hv₁ mv₁ c₁ lc₁
      lm₁ = fnM (λ a b c g h → refl) ,ᵉ (fnM μj ,ᵉ (fnM μθ ,ᵉ _))

      -- The object and letter equations, reflᶠ by cases on the 2-faces
      -- (the object maps and letter maps compose on the nose).
      cmp₁ : Mv.CmpTy X₁ (Ch.g ₑ3 X₁ c₁)
      cmp₁ (keep (keep (keep (skip done)))) = reflᶠ
      cmp₁ (keep (keep (skip (keep done)))) = reflᶠ
      cmp₁ (keep (skip (keep (keep done)))) = reflᶠ
      cmp₁ (skip (keep (keep (keep done)))) = reflᶠ
      cmp₁ (keep (keep (skip (skip ()))))
      cmp₁ (keep (skip (keep (skip ()))))
      cmp₁ (keep (skip (skip (keep ()))))
      cmp₁ (keep (skip (skip (skip ()))))
      cmp₁ (skip (keep (keep (skip ()))))
      cmp₁ (skip (keep (skip (keep ()))))
      cmp₁ (skip (keep (skip (skip ()))))
      cmp₁ (skip (skip (keep (keep ()))))
      cmp₁ (skip (skip (keep (skip ()))))
      cmp₁ (skip (skip (skip (keep ()))))
      cmp₁ (skip (skip (skip (skip ()))))

      lcmp₁ : GCY0.LcTy ₑ3 X₁ c₁ Hv₁ mv₁ lc₁ lm₁ cmp₁
      lcmp₁ (keep (keep (keep (skip done)))) = reflᶠ
      lcmp₁ (keep (keep (skip (keep done)))) = reflᶠ
      lcmp₁ (keep (skip (keep (keep done)))) = reflᶠ
      lcmp₁ (skip (keep (keep (keep done)))) = reflᶠ
      lcmp₁ (keep (keep (skip (skip ()))))
      lcmp₁ (keep (skip (keep (skip ()))))
      lcmp₁ (keep (skip (skip (keep ()))))
      lcmp₁ (keep (skip (skip (skip ()))))
      lcmp₁ (skip (keep (keep (skip ()))))
      lcmp₁ (skip (keep (skip (keep ()))))
      lcmp₁ (skip (keep (skip (skip ()))))
      lcmp₁ (skip (skip (keep (keep ()))))
      lcmp₁ (skip (skip (keep (skip ()))))
      lcmp₁ (skip (skip (skip (keep ()))))
      lcmp₁ (skip (skip (skip (skip ()))))

      embK₁ : (ρ : Thᵉ ₑ1 ₑ3) → GCR.EmbAtG ₑ3 X₁ c₁ Hv₁ mv₁ lc₁ lm₁ cmp₁ lcmp₁ (keep ρ)
      embK₁ (keep (skip (skip done))) a b = idEmb
      embK₁ (skip (keep (skip done))) a b = idEmb
      embK₁ (skip (skip (keep done))) a b = idEmb
      embK₁ (skip (skip (skip ())))

      ----------------------------------------------------------------
      -- Chain 2: (L, U, T, T′).

      X₂ : Thᵉ ₑ1 (suc ₑ3) → Set
      X₂ (keep _)                      = ObL
      X₂ (skip (keep _))               = ObU
      X₂ (skip (skip (keep _)))        = ObT
      X₂ (skip (skip (skip (keep _)))) = ObT'
      X₂ (skip (skip (skip (skip ()))))

      Hv₂ : (v : Thᵉ ₑ1 (suc ₑ3)) → X₂ v → X₂ v → Set
      Hv₂ (keep _)                      = HL
      Hv₂ (skip (keep _))               = HU
      Hv₂ (skip (skip (keep _)))        = HT
      Hv₂ (skip (skip (skip (keep _)))) = HT'
      Hv₂ (skip (skip (skip (skip ()))))

      mv₂ : (v : Thᵉ ₑ1 (suc ₑ3)) (a b c : X₂ v) → Hv₂ v b c → Hv₂ v a b → Hv₂ v a c
      mv₂ (keep _)                      = mL
      mv₂ (skip (keep _))               = mU
      mv₂ (skip (skip (keep _)))        = mT
      mv₂ (skip (skip (skip (keep _)))) = mT'
      mv₂ (skip (skip (skip (skip ()))))

      c₂ : Chain ₑ3 X₂
      c₂ = fn ιLU ,ᵉ (fn ιUT ,ᵉ (fn ιθ ,ᵉ _))

      lc₂ : LChain ₑ3 X₂ Hv₂ c₂
      lc₂ = fnL (λ u → u) ,ᵉ (fnL (λ {a} {b} u → fst (eHU a b) u) ,ᵉ (fnL (λ {a} {b} u → eHθ a b u) ,ᵉ _))

      lm₂ : LMu ₑ3 X₂ Hv₂ mv₂ c₂ lc₂
      lm₂ = fnM (λ a b c g h → refl) ,ᵉ (fnM μU ,ᵉ (fnM μθ ,ᵉ _))

      -- The object and letter equations, reflᶠ by cases on the 2-faces
      -- (the object maps and letter maps compose on the nose).
      cmp₂ : Mv.CmpTy X₂ (Ch.g ₑ3 X₂ c₂)
      cmp₂ (keep (keep (keep (skip done)))) = reflᶠ
      cmp₂ (keep (keep (skip (keep done)))) = reflᶠ
      cmp₂ (keep (skip (keep (keep done)))) = reflᶠ
      cmp₂ (skip (keep (keep (keep done)))) = reflᶠ
      cmp₂ (keep (keep (skip (skip ()))))
      cmp₂ (keep (skip (keep (skip ()))))
      cmp₂ (keep (skip (skip (keep ()))))
      cmp₂ (keep (skip (skip (skip ()))))
      cmp₂ (skip (keep (keep (skip ()))))
      cmp₂ (skip (keep (skip (keep ()))))
      cmp₂ (skip (keep (skip (skip ()))))
      cmp₂ (skip (skip (keep (keep ()))))
      cmp₂ (skip (skip (keep (skip ()))))
      cmp₂ (skip (skip (skip (keep ()))))
      cmp₂ (skip (skip (skip (skip ()))))

      lcmp₂ : GCY0.LcTy ₑ3 X₂ c₂ Hv₂ mv₂ lc₂ lm₂ cmp₂
      lcmp₂ (keep (keep (keep (skip done)))) = reflᶠ
      lcmp₂ (keep (keep (skip (keep done)))) = reflᶠ
      lcmp₂ (keep (skip (keep (keep done)))) = reflᶠ
      lcmp₂ (skip (keep (keep (keep done)))) = reflᶠ
      lcmp₂ (keep (keep (skip (skip ()))))
      lcmp₂ (keep (skip (keep (skip ()))))
      lcmp₂ (keep (skip (skip (keep ()))))
      lcmp₂ (keep (skip (skip (skip ()))))
      lcmp₂ (skip (keep (keep (skip ()))))
      lcmp₂ (skip (keep (skip (keep ()))))
      lcmp₂ (skip (keep (skip (skip ()))))
      lcmp₂ (skip (skip (keep (keep ()))))
      lcmp₂ (skip (skip (keep (skip ()))))
      lcmp₂ (skip (skip (skip (keep ()))))
      lcmp₂ (skip (skip (skip (skip ()))))

      embK₂ : (ρ : Thᵉ ₑ1 ₑ3) → GCR.EmbAtG ₑ3 X₂ c₂ Hv₂ mv₂ lc₂ lm₂ cmp₂ lcmp₂ (keep ρ)
      embK₂ (keep (skip (skip done))) a b = idEmb
      embK₂ (skip (keep (skip done))) a b = idEmb
      embK₂ (skip (skip (keep done))) a b = idEmb
      embK₂ (skip (skip (skip ())))

      ----------------------------------------------------------------
      -- Chain 3: (L, U, U′, T′).

      X₃ : Thᵉ ₑ1 (suc ₑ3) → Set
      X₃ (keep _)                      = ObL
      X₃ (skip (keep _))               = ObU
      X₃ (skip (skip (keep _)))        = ObU'
      X₃ (skip (skip (skip (keep _)))) = ObT'
      X₃ (skip (skip (skip (skip ()))))

      Hv₃ : (v : Thᵉ ₑ1 (suc ₑ3)) → X₃ v → X₃ v → Set
      Hv₃ (keep _)                      = HL
      Hv₃ (skip (keep _))               = HU
      Hv₃ (skip (skip (keep _)))        = HU'
      Hv₃ (skip (skip (skip (keep _)))) = HT'
      Hv₃ (skip (skip (skip (skip ()))))

      mv₃ : (v : Thᵉ ₑ1 (suc ₑ3)) (a b c : X₃ v) → Hv₃ v b c → Hv₃ v a b → Hv₃ v a c
      mv₃ (keep _)                      = mL
      mv₃ (skip (keep _))               = mU
      mv₃ (skip (skip (keep _)))        = mU'
      mv₃ (skip (skip (skip (keep _)))) = mT'
      mv₃ (skip (skip (skip (skip ()))))

      c₃ : Chain ₑ3 X₃
      c₃ = fn ιLU ,ᵉ (fn ιx ,ᵉ (fn ιU'T' ,ᵉ _))

      lc₃ : LChain ₑ3 X₃ Hv₃ c₃
      lc₃ = fnL (λ u → u) ,ᵉ (fnL (λ {a} {b} u → fst (eHx a b) u) ,ᵉ (fnL (λ u → u) ,ᵉ _))

      lm₃ : LMu ₑ3 X₃ Hv₃ mv₃ c₃ lc₃
      lm₃ = fnM (λ a b c g h → refl) ,ᵉ (fnM μx ,ᵉ (fnM (λ a b c g h → refl) ,ᵉ _))

      -- The object and letter equations, reflᶠ by cases on the 2-faces
      -- (the object maps and letter maps compose on the nose).
      cmp₃ : Mv.CmpTy X₃ (Ch.g ₑ3 X₃ c₃)
      cmp₃ (keep (keep (keep (skip done)))) = reflᶠ
      cmp₃ (keep (keep (skip (keep done)))) = reflᶠ
      cmp₃ (keep (skip (keep (keep done)))) = reflᶠ
      cmp₃ (skip (keep (keep (keep done)))) = reflᶠ
      cmp₃ (keep (keep (skip (skip ()))))
      cmp₃ (keep (skip (keep (skip ()))))
      cmp₃ (keep (skip (skip (keep ()))))
      cmp₃ (keep (skip (skip (skip ()))))
      cmp₃ (skip (keep (keep (skip ()))))
      cmp₃ (skip (keep (skip (keep ()))))
      cmp₃ (skip (keep (skip (skip ()))))
      cmp₃ (skip (skip (keep (keep ()))))
      cmp₃ (skip (skip (keep (skip ()))))
      cmp₃ (skip (skip (skip (keep ()))))
      cmp₃ (skip (skip (skip (skip ()))))

      lcmp₃ : GCY0.LcTy ₑ3 X₃ c₃ Hv₃ mv₃ lc₃ lm₃ cmp₃
      lcmp₃ (keep (keep (keep (skip done)))) = reflᶠ
      lcmp₃ (keep (keep (skip (keep done)))) = reflᶠ
      lcmp₃ (keep (skip (keep (keep done)))) = reflᶠ
      lcmp₃ (skip (keep (keep (keep done)))) = reflᶠ
      lcmp₃ (keep (keep (skip (skip ()))))
      lcmp₃ (keep (skip (keep (skip ()))))
      lcmp₃ (keep (skip (skip (keep ()))))
      lcmp₃ (keep (skip (skip (skip ()))))
      lcmp₃ (skip (keep (keep (skip ()))))
      lcmp₃ (skip (keep (skip (keep ()))))
      lcmp₃ (skip (keep (skip (skip ()))))
      lcmp₃ (skip (skip (keep (keep ()))))
      lcmp₃ (skip (skip (keep (skip ()))))
      lcmp₃ (skip (skip (skip (keep ()))))
      lcmp₃ (skip (skip (skip (skip ()))))

      embK₃ : (ρ : Thᵉ ₑ1 ₑ3) → GCR.EmbAtG ₑ3 X₃ c₃ Hv₃ mv₃ lc₃ lm₃ cmp₃ lcmp₃ (keep ρ)
      embK₃ (keep (skip (skip done))) a b = idEmb
      embK₃ (skip (keep (skip done))) a b = idEmb
      embK₃ (skip (skip (keep done))) a b = idEmb
      embK₃ (skip (skip (skip ())))
