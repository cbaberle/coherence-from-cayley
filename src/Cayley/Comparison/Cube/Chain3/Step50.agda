{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- Chain 2's κ: the canonical third face of chain 2 has the given lower data,
-- at every state and face.
--
-- This is chain 2's κ over any face (L, U, T′) (Chain2.Step03, Step16), at
-- the face that chain 3 supplies.  Below, T_U is the state's triangle
-- (U, T, T′), N_θ its edge (T, T′), and T_L its triangle (L, T, T′).
--
--   f₂      the face (L, U, T′) at every state, from chain 3
--           (Chain3.ThirdFace.sup₂);
--   wvᴺ₂    chain 2's given wedge over it, through a named (L, U, T) face
--           (Chain2.Step16.wvN₂; the supply for
--           Chain2.Step03–Chain2.Step08);
--   κ₂      CoherenceState.Predicate2.KT₂: the canonical lower data are the
--           given ones, at every state and face: Chain2.Step03.κof₂ at
--           Chain2.Step16.ΞN₂.  The second of LastLevel.Main.Inst's six
--           inputs.
--
-- It takes no hypothesis, and it reads the state through T_U and the edge
-- N_θ only, not through T_L (the wedge by its type, the rest by reading
-- the definitions).
------------------------------------------------------------------------

module Cayley.Comparison.Cube.Chain3.Step50 where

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
import Cayley.Comparison.DependentSide.Tower as D
open import Cayley.Comparison.Model.Letters.Base using (ₑ3)
import Cayley.Comparison.Cube.CoherenceState.Predicate2 as TT3
import Cayley.Comparison.Cube.Chain2.WedgeAsParameter as Q2
import Cayley.Comparison.Cube.Chain2.Step03 as Q3
import Cayley.Comparison.Cube.Chain3.Step49 as Q9
import Cayley.Comparison.Cube.Chain3.ThirdFace as QA
import Cayley.Comparison.Cube.Chain2.Step16 as T4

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
               (σ : D.Thᵉ ₑ3 ₑ3) where

      f₂ : Q2.Sp.AtD.AtW.FaceT₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ
      f₂ = Q9.Sp.AtD.AtW.faceOf₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ (QA.Sp.AtD.AtW.sup₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ)

      wvᴺ₂ : Q2.Sp.AtD.AtW.WvT₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ
      wvᴺ₂ = T4.Sp.AtD.AtW.wvN₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ f₂ f₂

      κ₂ : TT3.Sp.AtD.AtW.KT₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ
      κ₂ = Q3.Sp.AtD.AtW.κof₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ wvᴺ₂ (T4.Sp.AtD.AtW.ΞN₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ f₂)
