{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- SST≤ N ≃ Dep≤ N for every N, over the two inputs of chain 2 that are still
-- open at this point, κ′ and N3.
--
-- LastLevel.Main gives the comparison over six inputs, three for each of the
-- chains 1 and 2: κ (the canonical third face has the given lower data), κ′
-- (the same one level up, for the cells), and N3 (both are compatible with
-- the step to the next level).  Four of them are filled in here: chain 1's
-- κ, κ′, and N3 (Chain1.LowerAgreement.κ₁, Chain1.Main.κ′₁ᵀ and N3₁ᵀ), and
-- chain 2's κ (Chain3.Step50.κ₂).
--
--   Inst₂      over
--     κ′²      the cell part of κ₂ in the transfers' frame
--              (CoherenceState.Step06.KT′T₂),
--     n3²      its level step (LastLevel.Main's N3T₂):
--     SST≃Dep  SST≤ ⌈ N ⌉ ≃ Dep≤ N for every outer N.
------------------------------------------------------------------------

module Cayley.Comparison.Cube.Assembly.OverChain2 where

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
import Cayley.Comparison.DependentSide.Tower as DepN
import Cayley.Comparison.Cube.CoherenceState.Step06 as OP1
import Cayley.Comparison.Cube.CoherenceState.Step17 as X1
import Cayley.Comparison.Cube.LastLevel.Main as KI1
import Cayley.Comparison.Cube.Chain1.LowerAgreement as GM9
import Cayley.Comparison.Cube.Chain1.Main as GX2
import Cayley.Comparison.Cube.Chain3.Step50 as GT5

module Inst₂ (σ : D.Thᵉ ₑ3 ₑ3)
  (κ′² : (k : ℕᵉ) (n : ℕ) (hn' : suc (ConePeeling.M k) < n) (X' : Ob (suc (ConePeeling.M k)) → Set) (F' : (a b : Ob (suc (ConePeeling.M k))) → SL.Δ≤ (suc (ConePeeling.M k)) a b → RCo.Fam (Ob (suc (ConePeeling.M k))) (λ a _ → X' a) a b) (φ' : (a b c : Ob (suc (ConePeeling.M k))) (g : SL.Δ≤ (suc (ConePeeling.M k)) b c) (f : SL.Δ≤ (suc (ConePeeling.M k)) a b) → F' a c (SL.Δ≤-comp (suc (ConePeeling.M k)) a b c g f) ≡ RCo.famcomp (Ob (suc (ConePeeling.M k))) (λ a _ → X' a) a b c (F' b c g) (F' a b f)) (t : (ConePeeling.AtData.Sm.Ftop k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ'))) (p : (ConePeeling.AtData.Sm.φtop k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) t) (w : (θ : Δ₊ (suc (ConePeeling.M k)) n) → Σ (X' fzero) ((ConePeeling.AtData.Qθ k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) θ t)) (nIc : (a : Ob (suc (ConePeeling.M k))) → ConeGraphs.Gr (ConePeeling.M k) n a fzero → ⊥) (nIT : (a : Ob (suc (suc (ConePeeling.M k)))) → ConeGraphs.Gr (suc (ConePeeling.M k)) n a fzero → ⊥) (cs : (π : (ConePeeling.AtData.Sm.AtTop.T⊤.Pc k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) t p k ((ConePeeling.AtData.Sm.B⊤.pr k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) k (ConePeeling.AtData.Sm.g⊤ k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')))) → isContr ((ConePeeling.AtData.Sm.AtTop.T⊤.Rest k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) t p k (ConePeeling.AtData.Sm.g⊤ k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) π)) (cb : (π : (ConePeeling.AtData.Bg.AtTop.T⊤.Pc k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) (HT.Sp.AtD.AtL.t' k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (HT.Sp.AtD.AtL.p' k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc k) ((ConePeeling.AtData.Bg.B⊤.pr k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) (suc k) (ConePeeling.AtData.Bg.g⊤ k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')))) → isContr ((ConePeeling.AtData.Bg.AtTop.T⊤.Rest k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) (HT.Sp.AtD.AtL.t' k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (HT.Sp.AtD.AtL.p' k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc k) (ConePeeling.AtData.Bg.g⊤ k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) π)) (λb : (ConePeeling.AtData.Bg.TS.Pc k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) (suc k) (ConePeeling.AtData.Bg.gs k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ'))) (nI : X' fzero → (a : Ob (suc (ConePeeling.M k))) → ConeGraphs.Gr (ConePeeling.M k) (suc (ConePeeling.M k)) a fzero → ⊥) (ν : (a : Ob (suc (ConePeeling.M k))) → ConeGraphs.Gr (ConePeeling.M k) (suc (ConePeeling.M k)) a fzero → ⊥) (cz : (θ : Δ₊ (suc (ConePeeling.M k)) n) → (π : (ConePeeling.AtData.Tp.AtTop.T⊤.Pc k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) ((ConePeeling.AtData.Ftx k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) (fst (w θ))) ((ConePeeling.AtData.φtx k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) (fst (w θ))) k ((ConePeeling.AtData.Tp.B⊤.pr k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) k (ConePeeling.AtData.Tp.g⊤ k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')))) → isContr ((ConePeeling.AtData.Tp.AtTop.T⊤.Rest k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) ((ConePeeling.AtData.Ftx k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) (fst (w θ))) ((ConePeeling.AtData.φtx k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) (fst (w θ))) k (ConePeeling.AtData.Tp.g⊤ k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) π)) → OP1.Sp.AtD.AtW.KT′T₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ (GT5.Sp.AtD.AtW.κ₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ) (X1.Sp.AtD.AtW.Pz₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ))
  (n3² : (k : ℕᵉ) (n : ℕ) (hn' : suc (ConePeeling.M k) < n) (X' : Ob (suc (ConePeeling.M k)) → Set) (F' : (a b : Ob (suc (ConePeeling.M k))) → SL.Δ≤ (suc (ConePeeling.M k)) a b → RCo.Fam (Ob (suc (ConePeeling.M k))) (λ a _ → X' a) a b) (φ' : (a b c : Ob (suc (ConePeeling.M k))) (g : SL.Δ≤ (suc (ConePeeling.M k)) b c) (f : SL.Δ≤ (suc (ConePeeling.M k)) a b) → F' a c (SL.Δ≤-comp (suc (ConePeeling.M k)) a b c g f) ≡ RCo.famcomp (Ob (suc (ConePeeling.M k))) (λ a _ → X' a) a b c (F' b c g) (F' a b f)) (t : (ConePeeling.AtData.Sm.Ftop k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ'))) (p : (ConePeeling.AtData.Sm.φtop k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) t) (w : (θ : Δ₊ (suc (ConePeeling.M k)) n) → Σ (X' fzero) ((ConePeeling.AtData.Qθ k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) θ t)) (nIc : (a : Ob (suc (ConePeeling.M k))) → ConeGraphs.Gr (ConePeeling.M k) n a fzero → ⊥) (nIT : (a : Ob (suc (suc (ConePeeling.M k)))) → ConeGraphs.Gr (suc (ConePeeling.M k)) n a fzero → ⊥) (cs : (π : (ConePeeling.AtData.Sm.AtTop.T⊤.Pc k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) t p k ((ConePeeling.AtData.Sm.B⊤.pr k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) k (ConePeeling.AtData.Sm.g⊤ k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')))) → isContr ((ConePeeling.AtData.Sm.AtTop.T⊤.Rest k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) t p k (ConePeeling.AtData.Sm.g⊤ k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) π)) (cb : (π : (ConePeeling.AtData.Bg.AtTop.T⊤.Pc k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) (HT.Sp.AtD.AtL.t' k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (HT.Sp.AtD.AtL.p' k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc k) ((ConePeeling.AtData.Bg.B⊤.pr k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) (suc k) (ConePeeling.AtData.Bg.g⊤ k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')))) → isContr ((ConePeeling.AtData.Bg.AtTop.T⊤.Rest k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) (HT.Sp.AtD.AtL.t' k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (HT.Sp.AtD.AtL.p' k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc k) (ConePeeling.AtData.Bg.g⊤ k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) π)) (λb : (ConePeeling.AtData.Bg.TS.Pc k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) (suc k) (ConePeeling.AtData.Bg.gs k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ'))) (nI : X' fzero → (a : Ob (suc (ConePeeling.M k))) → ConeGraphs.Gr (ConePeeling.M k) (suc (ConePeeling.M k)) a fzero → ⊥) (ν : (a : Ob (suc (ConePeeling.M k))) → ConeGraphs.Gr (ConePeeling.M k) (suc (ConePeeling.M k)) a fzero → ⊥) (cz : (θ : Δ₊ (suc (ConePeeling.M k)) n) → (π : (ConePeeling.AtData.Tp.AtTop.T⊤.Pc k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) ((ConePeeling.AtData.Ftx k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) (fst (w θ))) ((ConePeeling.AtData.φtx k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) (fst (w θ))) k ((ConePeeling.AtData.Tp.B⊤.pr k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) k (ConePeeling.AtData.Tp.g⊤ k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')))) → isContr ((ConePeeling.AtData.Tp.AtTop.T⊤.Rest k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) ((ConePeeling.AtData.Ftx k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) (fst (w θ))) ((ConePeeling.AtData.φtx k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) (fst (w θ))) k (ConePeeling.AtData.Tp.g⊤ k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) π)) → KI1.Sp.AtD.AtW.N3T₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ (GM9.Sp.AtD.AtW.κ₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ) (GT5.Sp.AtD.AtW.κ₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ) (GX2.Sp.AtD.AtW.κ′₁ᵀ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ) (κ′² k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz))
  where

  SST≃Dep : (N : DepN.ℕᵉ) → SL.SST≤ DepN.⌈ N ⌉ ≃ DepN.Dep≤ N
  SST≃Dep = KI1.Inst.SST≃Dep σ
    (λ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz → GM9.Sp.AtD.AtW.κ₁ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ)
    (λ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz → GT5.Sp.AtD.AtW.κ₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ)
    (λ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz → GX2.Sp.AtD.AtW.κ′₁ᵀ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ)
    κ′²
    (λ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz → GX2.Sp.AtD.AtW.N3₁ᵀ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ (GT5.Sp.AtD.AtW.κ₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ) (κ′² k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz))
    n3²
