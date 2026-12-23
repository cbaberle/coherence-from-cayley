{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- The composition of arrows over each of the cube's three chains, with its
-- laws: the parameters that the interpretation of the language in the chain
-- models needs.
--
-- At each face θ and every level K = 4 + j of the model of arrows:
--   castMᵢ     the passage from the spelling of the chain's data in
--              ChainModels.ClosureCube to that in ChainModels.Models, an
--              identity under an abstract family of towers;
--   mcᵢ        the composition section at the chain, from the condition of
--              ClosureCube and the transfer of TransferAtChains
--              (Letters.Transfer.Step06.W4, instantiated in Transfers);
--              opaque;
--   compᵢ, compCᵢ, compNᵢ, JNᴹᵢ
--              the composition, its laws, and the model's J, from mcᵢ
--              (Interpretation.Composition.CompM.FromSection, and the
--              generic proofs of Letters.Transfer.Step06).
--
-- There are no hypotheses.  Every level j is available; over a tetrahedron
-- the levels above 4 carry no labels.
------------------------------------------------------------------------

module Cayley.Comparison.Cube.ChainModels.Interpretations where

open import Cayley.Foundations.Prelude
open import Cayley.Instances.SemiSimplicialTypes using (_<_ ; fzero ; Δ₊)
open import Cayley.Comparison.CayleySide.TruncatedData using (Ob)
open import Cayley.Correctness.Translation.Words using (ℕᵉ ; suc)
import Cayley.Comparison.CayleySide.TruncatedTypes as SL
import Cayley.Recursion.Step as RCo
import Cayley.Comparison.Assembly.ConePeeling as ConePeeling
import Cayley.Comparison.Assembly.ConeGraphs as ConeGraphs
import Cayley.Comparison.Cube.Agreement.Main as Ag
import Cayley.Comparison.Naturality.SecondPeel.BigConeTower as HT
import Cayley.Comparison.Cube.ChainModels.Models as KF0
import Cayley.Comparison.DependentSide.Tower as D
open import Cayley.Comparison.Model.Letters.Base using (ₑ3)
open import Cayley.Comparison.Model.Interpretation.Base using (module IntM)
import Cayley.Comparison.Cube.ChainModels.ClosureCube as Q5
import Cayley.Comparison.Cube.ChainModels.Transfers as TR4
import Cayley.Comparison.Model.Nerve.Base as Nv0
import Cayley.Comparison.Model.Nerve.Chains as NvCh
import Cayley.Comparison.Model.Letters.Graphs.Main as GC2
import Cayley.Comparison.Model.Interpretation.Composition as Cmp
import Cayley.Comparison.Model.Terms as Sig
import Cayley.Comparison.Model.SectionMaps as Map
import Cayley.Comparison.Model.Contexts as Ctx
import Cayley.Comparison.Model.Letters.Transfer.Step06 as H4W

module Sp (k : ℕᵉ) where

  open ConePeeling k using (M)

  module AtD (n : ℕ) (hn' : suc M < n) (X' : Ob (suc M) → Set)
    (F' : (a b : Ob (suc M)) → SL.Δ≤ (suc M) a b → RCo.Fam (Ob (suc M)) (λ a _ → X' a) a b)
    (φ' : (a b c : Ob (suc M)) (g : SL.Δ≤ (suc M) b c) (f : SL.Δ≤ (suc M) a b)
        → F' a c (SL.Δ≤-comp (suc M) a b c g f)
        ≡ RCo.famcomp (Ob (suc M)) (λ a _ → X' a) a b c (F' b c g) (F' a b f)) where

    module AtW (t : (ConePeeling.AtData.Sm.Ftop k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ'))) (p : (ConePeeling.AtData.Sm.φtop k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) t)
               (w : (θ : Δ₊ (suc M) n) → Σ (X' fzero) ((ConePeeling.AtData.Qθ k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) θ t))
               (nIc : (a : Ob (suc M)) → ConeGraphs.Gr M n a fzero → ⊥)
               (nIT : (a : Ob (suc (suc M))) → ConeGraphs.Gr (suc M) n a fzero → ⊥)
               (cs : (π : (ConePeeling.AtData.Sm.AtTop.T⊤.Pc k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) t p k ((ConePeeling.AtData.Sm.B⊤.pr k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) k (ConePeeling.AtData.Sm.g⊤ k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')))) → isContr ((ConePeeling.AtData.Sm.AtTop.T⊤.Rest k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) t p k (ConePeeling.AtData.Sm.g⊤ k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) π))
               (cb : (π : (ConePeeling.AtData.Bg.AtTop.T⊤.Pc k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) (HT.Sp.AtD.AtL.t' k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (HT.Sp.AtD.AtL.p' k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc k) ((ConePeeling.AtData.Bg.B⊤.pr k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) (suc k) (ConePeeling.AtData.Bg.g⊤ k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ'))))
                     → isContr ((ConePeeling.AtData.Bg.AtTop.T⊤.Rest k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) (HT.Sp.AtD.AtL.t' k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (HT.Sp.AtD.AtL.p' k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc k) (ConePeeling.AtData.Bg.g⊤ k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) π))
               (λb : (ConePeeling.AtData.Bg.TS.Pc k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) (suc k) (ConePeeling.AtData.Bg.gs k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')))
               (nI : X' fzero → (a : Ob (suc M)) → ConeGraphs.Gr M (suc M) a fzero → ⊥)
               (ν : (a : Ob (suc M)) → ConeGraphs.Gr M (suc M) a fzero → ⊥)
               (cz : (θ : Δ₊ (suc M) n) → (π : (ConePeeling.AtData.Tp.AtTop.T⊤.Pc k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) ((ConePeeling.AtData.Ftx k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) (fst (w θ))) ((ConePeeling.AtData.φtx k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) (fst (w θ))) k ((ConePeeling.AtData.Tp.B⊤.pr k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) k (ConePeeling.AtData.Tp.g⊤ k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')))) → isContr ((ConePeeling.AtData.Tp.AtTop.T⊤.Rest k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) ((ConePeeling.AtData.Ftx k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) (fst (w θ))) ((ConePeeling.AtData.φtx k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) (fst (w θ))) k (ConePeeling.AtData.Tp.g⊤ k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) π))
               (j : D.ℕᵉ) where

      ----------------------------------------------------------------
      -- Chain 1.

      -- The passage from the transfer's spelling (ChainModels.ClosureCube's chain
      -- data) to KF0's (Setup.Chains's), under an abstract family of towers.
      castM₁ : (θ : Δ₊ (suc M) n) (P : (O' : Ctx.DTw (KF0.K4 j) (Sig.ε (KF0.K4 j) {ₑ3})) → Ctx.DTw (KF0.K4 j) (Map.prod (KF0.K4 j) (Sig.ext (KF0.K4 j) (Sig.ε (KF0.K4 j)) O') (Sig.ext (KF0.K4 j) (Sig.ε (KF0.K4 j)) O')) → SSet)
             → P (Nv0.Nerve.O (Q5.Sp.AtD.AtL.X1 k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (NvCh.g ₑ3 (Q5.Sp.AtD.AtL.X1 k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (Q5.Sp.AtD.AtL.c1 k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT)) (NvCh.gc ₑ3 (Q5.Sp.AtD.AtL.X1 k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (Q5.Sp.AtD.AtL.c1 k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT)) (Q5.Sp.AtD.AtL.cmp1 k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (D.suc (D.suc (D.suc (D.suc j))))) (GC2.GCR.HN ₑ3 (Q5.Sp.AtD.AtL.X1 k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (Q5.Sp.AtD.AtL.c1 k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (Q5.Sp.AtD.AtL.Hv1 k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (Q5.Sp.AtD.AtL.mv1 k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (Q5.Sp.AtD.AtL.lc1 k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (Q5.Sp.AtD.AtL.lm1 k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (Q5.Sp.AtD.AtL.cmp1 k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (Q5.Sp.AtD.AtL.lcmp1 k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (D.suc j))
             → P (KF0.Sp.AtD.AtL.O₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT j) (KF0.Sp.AtD.AtL.H₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT j)
      castM₁ θ P x = x

      -- The level-(4 + j) section at the chain
      -- (Letters.Transfer.Step02.Sec3.mcN, through ChainModels.Transfers's
      -- W4G), opaque.
      opaque
        mc₁ : (θ : Δ₊ (suc M) n) → IntM.Tmᴹ (KF0.Sp.AtD.AtL.O₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT j) (KF0.Sp.AtD.AtL.H₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT j) (Cmp.CompM.G (KF0.Sp.AtD.AtL.O₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT j) (KF0.Sp.AtD.AtL.H₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT j)) (Cmp.CompM.Hac (KF0.Sp.AtD.AtL.O₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT j) (KF0.Sp.AtD.AtL.H₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT j))
        mc₁ θ = castM₁ θ (λ O' H' → IntM.Tmᴹ O' H' (Cmp.CompM.G O' H') (Cmp.CompM.Hac O' H')) (TR4.CQ.AtD.AtL.W1.mcC k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT (D.suc j))

      comp₁ : (θ : Δ₊ (suc M) n) → IntM.CompTy (KF0.Sp.AtD.AtL.O₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT j) (KF0.Sp.AtD.AtL.H₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT j)
      comp₁ θ = Cmp.CompM.FromSection.comp (KF0.Sp.AtD.AtL.O₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT j) (KF0.Sp.AtD.AtL.H₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT j) (mc₁ θ)

      compC₁ : (θ : Δ₊ (suc M) n) → IntM.CompCTy (KF0.Sp.AtD.AtL.O₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT j) (KF0.Sp.AtD.AtL.H₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT j) (comp₁ θ)
      compC₁ θ = H4W.compCok (KF0.Sp.AtD.AtL.O₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT j) (KF0.Sp.AtD.AtL.H₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT j) (mc₁ θ)

      compN₁ : (θ : Δ₊ (suc M) n) → IntM.CompNTy (KF0.Sp.AtD.AtL.O₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT j) (KF0.Sp.AtD.AtL.H₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT j) (comp₁ θ)
      compN₁ θ = H4W.compNok (KF0.Sp.AtD.AtL.O₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT j) (KF0.Sp.AtD.AtL.H₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT j) (mc₁ θ)

      JNᴹ₁ : (θ : Δ₊ (suc M) n) → IntM.JNTy (KF0.Sp.AtD.AtL.O₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT j) (KF0.Sp.AtD.AtL.H₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT j)
      JNᴹ₁ θ = H4W.JNok (KF0.Sp.AtD.AtL.O₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT j) (KF0.Sp.AtD.AtL.H₁ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT j)

      ----------------------------------------------------------------
      -- Chain 2.

      -- The passage from the transfer's spelling (ChainModels.ClosureCube's chain
      -- data) to KF0's (Setup.Chains's), under an abstract family of towers.
      castM₂ : (θ : Δ₊ (suc M) n) (P : (O' : Ctx.DTw (KF0.K4 j) (Sig.ε (KF0.K4 j) {ₑ3})) → Ctx.DTw (KF0.K4 j) (Map.prod (KF0.K4 j) (Sig.ext (KF0.K4 j) (Sig.ε (KF0.K4 j)) O') (Sig.ext (KF0.K4 j) (Sig.ε (KF0.K4 j)) O')) → SSet)
             → P (Nv0.Nerve.O (Q5.Sp.AtD.AtL.X2 k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (NvCh.g ₑ3 (Q5.Sp.AtD.AtL.X2 k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (Q5.Sp.AtD.AtL.c2 k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT)) (NvCh.gc ₑ3 (Q5.Sp.AtD.AtL.X2 k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (Q5.Sp.AtD.AtL.c2 k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT)) (Q5.Sp.AtD.AtL.cmp2 k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (D.suc (D.suc (D.suc (D.suc j))))) (GC2.GCR.HN ₑ3 (Q5.Sp.AtD.AtL.X2 k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (Q5.Sp.AtD.AtL.c2 k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (Q5.Sp.AtD.AtL.Hv2 k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (Q5.Sp.AtD.AtL.mv2 k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (Q5.Sp.AtD.AtL.lc2 k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (Q5.Sp.AtD.AtL.lm2 k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (Q5.Sp.AtD.AtL.cmp2 k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (Q5.Sp.AtD.AtL.lcmp2 k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (D.suc j))
             → P (KF0.Sp.AtD.AtL.O₂ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT j) (KF0.Sp.AtD.AtL.H₂ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT j)
      castM₂ θ P x = x

      -- The level-(4 + j) section at the chain
      -- (Letters.Transfer.Step02.Sec3.mcN, through ChainModels.Transfers's
      -- W4G), opaque.
      opaque
        mc₂ : (θ : Δ₊ (suc M) n) → IntM.Tmᴹ (KF0.Sp.AtD.AtL.O₂ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT j) (KF0.Sp.AtD.AtL.H₂ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT j) (Cmp.CompM.G (KF0.Sp.AtD.AtL.O₂ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT j) (KF0.Sp.AtD.AtL.H₂ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT j)) (Cmp.CompM.Hac (KF0.Sp.AtD.AtL.O₂ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT j) (KF0.Sp.AtD.AtL.H₂ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT j))
        mc₂ θ = castM₂ θ (λ O' H' → IntM.Tmᴹ O' H' (Cmp.CompM.G O' H') (Cmp.CompM.Hac O' H')) (TR4.CQ.AtD.AtL.W2.mcC k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT (D.suc j))

      comp₂ : (θ : Δ₊ (suc M) n) → IntM.CompTy (KF0.Sp.AtD.AtL.O₂ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT j) (KF0.Sp.AtD.AtL.H₂ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT j)
      comp₂ θ = Cmp.CompM.FromSection.comp (KF0.Sp.AtD.AtL.O₂ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT j) (KF0.Sp.AtD.AtL.H₂ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT j) (mc₂ θ)

      compC₂ : (θ : Δ₊ (suc M) n) → IntM.CompCTy (KF0.Sp.AtD.AtL.O₂ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT j) (KF0.Sp.AtD.AtL.H₂ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT j) (comp₂ θ)
      compC₂ θ = H4W.compCok (KF0.Sp.AtD.AtL.O₂ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT j) (KF0.Sp.AtD.AtL.H₂ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT j) (mc₂ θ)

      compN₂ : (θ : Δ₊ (suc M) n) → IntM.CompNTy (KF0.Sp.AtD.AtL.O₂ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT j) (KF0.Sp.AtD.AtL.H₂ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT j) (comp₂ θ)
      compN₂ θ = H4W.compNok (KF0.Sp.AtD.AtL.O₂ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT j) (KF0.Sp.AtD.AtL.H₂ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT j) (mc₂ θ)

      JNᴹ₂ : (θ : Δ₊ (suc M) n) → IntM.JNTy (KF0.Sp.AtD.AtL.O₂ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT j) (KF0.Sp.AtD.AtL.H₂ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT j)
      JNᴹ₂ θ = H4W.JNok (KF0.Sp.AtD.AtL.O₂ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT j) (KF0.Sp.AtD.AtL.H₂ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT j)

      ----------------------------------------------------------------
      -- Chain 3.

      -- The passage from the transfer's spelling (ChainModels.ClosureCube's chain
      -- data) to KF0's (Setup.Chains's), under an abstract family of towers.
      castM₃ : (θ : Δ₊ (suc M) n) (P : (O' : Ctx.DTw (KF0.K4 j) (Sig.ε (KF0.K4 j) {ₑ3})) → Ctx.DTw (KF0.K4 j) (Map.prod (KF0.K4 j) (Sig.ext (KF0.K4 j) (Sig.ε (KF0.K4 j)) O') (Sig.ext (KF0.K4 j) (Sig.ε (KF0.K4 j)) O')) → SSet)
             → P (Nv0.Nerve.O (Q5.Sp.AtD.AtL.X3 k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (NvCh.g ₑ3 (Q5.Sp.AtD.AtL.X3 k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (Q5.Sp.AtD.AtL.c3 k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT)) (NvCh.gc ₑ3 (Q5.Sp.AtD.AtL.X3 k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (Q5.Sp.AtD.AtL.c3 k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT)) (Q5.Sp.AtD.AtL.cmp3 k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (D.suc (D.suc (D.suc (D.suc j))))) (GC2.GCR.HN ₑ3 (Q5.Sp.AtD.AtL.X3 k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (Q5.Sp.AtD.AtL.c3 k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (Q5.Sp.AtD.AtL.Hv3 k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (Q5.Sp.AtD.AtL.mv3 k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (Q5.Sp.AtD.AtL.lc3 k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (Q5.Sp.AtD.AtL.lm3 k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (Q5.Sp.AtD.AtL.cmp3 k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (Q5.Sp.AtD.AtL.lcmp3 k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (D.suc j))
             → P (KF0.Sp.AtD.AtL.O₃ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT j) (KF0.Sp.AtD.AtL.H₃ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT j)
      castM₃ θ P x = x

      -- The level-(4 + j) section at the chain
      -- (Letters.Transfer.Step02.Sec3.mcN, through ChainModels.Transfers's
      -- W4G), opaque.
      opaque
        mc₃ : (θ : Δ₊ (suc M) n) → IntM.Tmᴹ (KF0.Sp.AtD.AtL.O₃ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT j) (KF0.Sp.AtD.AtL.H₃ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT j) (Cmp.CompM.G (KF0.Sp.AtD.AtL.O₃ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT j) (KF0.Sp.AtD.AtL.H₃ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT j)) (Cmp.CompM.Hac (KF0.Sp.AtD.AtL.O₃ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT j) (KF0.Sp.AtD.AtL.H₃ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT j))
        mc₃ θ = castM₃ θ (λ O' H' → IntM.Tmᴹ O' H' (Cmp.CompM.G O' H') (Cmp.CompM.Hac O' H')) (TR4.CQ.AtD.AtL.W3.mcC k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT (D.suc j))

      comp₃ : (θ : Δ₊ (suc M) n) → IntM.CompTy (KF0.Sp.AtD.AtL.O₃ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT j) (KF0.Sp.AtD.AtL.H₃ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT j)
      comp₃ θ = Cmp.CompM.FromSection.comp (KF0.Sp.AtD.AtL.O₃ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT j) (KF0.Sp.AtD.AtL.H₃ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT j) (mc₃ θ)

      compC₃ : (θ : Δ₊ (suc M) n) → IntM.CompCTy (KF0.Sp.AtD.AtL.O₃ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT j) (KF0.Sp.AtD.AtL.H₃ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT j) (comp₃ θ)
      compC₃ θ = H4W.compCok (KF0.Sp.AtD.AtL.O₃ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT j) (KF0.Sp.AtD.AtL.H₃ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT j) (mc₃ θ)

      compN₃ : (θ : Δ₊ (suc M) n) → IntM.CompNTy (KF0.Sp.AtD.AtL.O₃ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT j) (KF0.Sp.AtD.AtL.H₃ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT j) (comp₃ θ)
      compN₃ θ = H4W.compNok (KF0.Sp.AtD.AtL.O₃ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT j) (KF0.Sp.AtD.AtL.H₃ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT j) (mc₃ θ)

      JNᴹ₃ : (θ : Δ₊ (suc M) n) → IntM.JNTy (KF0.Sp.AtD.AtL.O₃ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT j) (KF0.Sp.AtD.AtL.H₃ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT j)
      JNᴹ₃ θ = H4W.JNok (KF0.Sp.AtD.AtL.O₃ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT j) (KF0.Sp.AtD.AtL.H₃ k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT j)
