{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- The lemma of Tower.Step14 at every level, in the form that Step14 takes as
-- an argument.
--
--   lem0     the graph lemma at level 0 in TowerState.Step15.LemT zero's
--            form (R2levθ zero): TowerState.Step10.top2Zero, its hypothesis
--            moved to E0G's form along Step15.eqZ;
--   lemAll   TowerState.Step15.LemT k at every level k, by cases: lem0, and
--            Tower.Step14.top2Suc at levels n + 1 (as TowerState.Step16).
--
-- The closed levels meet only the lemma's type.
------------------------------------------------------------------------

module Cayley.Comparison.Cube.LastLevel.Step16 where

open import Cayley.Foundations.Prelude
open import Cayley.Instances.SemiSimplicialTypes using (_<_ ; fzero ; Δ₊)
open import Cayley.Comparison.CayleySide.TruncatedData using (Ob)
open import Cayley.Correctness.Syntax.Base using (module Syntax)
open Syntax
open import Cayley.Correctness.Translation.Words using (ℕᵉ ; zero ; suc)
import Cayley.Comparison.CayleySide.TruncatedTypes as SL
import Cayley.Recursion.Step as RCo
import Cayley.Comparison.Assembly.ConePeeling as ConePeeling
import Cayley.Comparison.Assembly.ConeGraphs as ConeGraphs
import Cayley.Comparison.Cube.Agreement.Main as Ag
import Cayley.Comparison.Naturality.SecondPeel.BigConeTower as HT
open import Cayley.Correctness.Translation.Words using ()
import Cayley.Comparison.Cube.Tower.Step14 as CQBL
import Cayley.Comparison.Cube.TowerState.Step10 as CQKZ
import Cayley.Comparison.DependentSide.Tower as DepN
open DepN using (zero ; suc)
import Cayley.Correctness.Translation.Words as W
import Cayley.Comparison.Cube.TowerState.Step15 as KR9V
import Cayley.Comparison.Cube.LastLevel.Step15 as KT23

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
               (cz : (θ : Δ₊ (suc M) n) → (π : (ConePeeling.AtData.Tp.AtTop.T⊤.Pc k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) ((ConePeeling.AtData.Ftx k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) (fst (w θ))) ((ConePeeling.AtData.φtx k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) (fst (w θ))) k ((ConePeeling.AtData.Tp.B⊤.pr k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) k (ConePeeling.AtData.Tp.g⊤ k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')))) → isContr ((ConePeeling.AtData.Tp.AtTop.T⊤.Rest k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) ((ConePeeling.AtData.Ftx k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) (fst (w θ))) ((ConePeeling.AtData.φtx k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) (fst (w θ))) k (ConePeeling.AtData.Tp.g⊤ k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) π)) where

      -- Level 0: TowerState.Step10.top2Zero, its hypothesis moved from R2levθ
      -- zero's form to E0G's along LastLevel.Step15.eqZ.
      lem0 : (θ : Δ₊ (suc M) n) → KR9V.Sp.AtD.AtW.LemT k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz zero θ
      lem0 θ g₃ π₃ γ₃ r₃ hP₃ g₂ π₂ γ₂ r₂ hP₂ γᴺ c₃ c₂ h =
        (CQKZ.Sp.AtD.AtL.top2Zero k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w θ nIc (nI (fst (w θ))) nIT) g₃ π₃ γ₃ r₃ hP₃ g₂ π₂ γ₂ r₂ hP₂ γᴺ c₃ c₂
          (h ∙ ap (λ e → fst e ((CQBL.Sp.AtD.AtL.Top2c₃ k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w θ nIc (nI (fst (w θ))) nIT) zero g₃ π₃ c₃) θ) (KT23.Sp.AtD.AtW.eqZ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz (nI (fst (w θ))) g₃ π₃ γ₃ r₃ hP₃ g₂ π₂ γ₂ r₂ hP₂ γᴺ))

------------------------------------------------------------------------
-- The graph lemma at the level, by cases: level 0 from lem0, levels
-- n + 1 Tower.Step14.top2Suc (as TowerState.Step16.top2Hs).

lemAll : (k : ℕᵉ) (n : ℕ) (hn' : suc (ConePeeling.M k) < n) (X' : Ob (suc (ConePeeling.M k)) → Set) (F' : (a b : Ob (suc (ConePeeling.M k))) → SL.Δ≤ (suc (ConePeeling.M k)) a b → RCo.Fam (Ob (suc (ConePeeling.M k))) (λ a _ → X' a) a b) (φ' : (a b c : Ob (suc (ConePeeling.M k))) (g : SL.Δ≤ (suc (ConePeeling.M k)) b c) (f : SL.Δ≤ (suc (ConePeeling.M k)) a b) → F' a c (SL.Δ≤-comp (suc (ConePeeling.M k)) a b c g f) ≡ RCo.famcomp (Ob (suc (ConePeeling.M k))) (λ a _ → X' a) a b c (F' b c g) (F' a b f)) (t : (ConePeeling.AtData.Sm.Ftop k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ'))) (p : (ConePeeling.AtData.Sm.φtop k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) t) (w : (θ : Δ₊ (suc (ConePeeling.M k)) n) → Σ (X' fzero) ((ConePeeling.AtData.Qθ k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) θ t)) (nIc : (a : Ob (suc (ConePeeling.M k))) → ConeGraphs.Gr (ConePeeling.M k) n a fzero → ⊥) (nIT : (a : Ob (suc (suc (ConePeeling.M k)))) → ConeGraphs.Gr (suc (ConePeeling.M k)) n a fzero → ⊥) (cs : (π : (ConePeeling.AtData.Sm.AtTop.T⊤.Pc k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) t p k ((ConePeeling.AtData.Sm.B⊤.pr k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) k (ConePeeling.AtData.Sm.g⊤ k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')))) → isContr ((ConePeeling.AtData.Sm.AtTop.T⊤.Rest k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) t p k (ConePeeling.AtData.Sm.g⊤ k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) π)) (cb : (π : (ConePeeling.AtData.Bg.AtTop.T⊤.Pc k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) (HT.Sp.AtD.AtL.t' k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (HT.Sp.AtD.AtL.p' k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc k) ((ConePeeling.AtData.Bg.B⊤.pr k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) (suc k) (ConePeeling.AtData.Bg.g⊤ k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')))) → isContr ((ConePeeling.AtData.Bg.AtTop.T⊤.Rest k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) (HT.Sp.AtD.AtL.t' k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (HT.Sp.AtD.AtL.p' k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc k) (ConePeeling.AtData.Bg.g⊤ k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) π)) (λb : (ConePeeling.AtData.Bg.TS.Pc k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) (suc k) (ConePeeling.AtData.Bg.gs k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ'))) (nI : X' fzero → (a : Ob (suc (ConePeeling.M k))) → ConeGraphs.Gr (ConePeeling.M k) (suc (ConePeeling.M k)) a fzero → ⊥) (ν : (a : Ob (suc (ConePeeling.M k))) → ConeGraphs.Gr (ConePeeling.M k) (suc (ConePeeling.M k)) a fzero → ⊥) (cz : (θ : Δ₊ (suc (ConePeeling.M k)) n) → (π : (ConePeeling.AtData.Tp.AtTop.T⊤.Pc k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) ((ConePeeling.AtData.Ftx k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) (fst (w θ))) ((ConePeeling.AtData.φtx k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) (fst (w θ))) k ((ConePeeling.AtData.Tp.B⊤.pr k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) k (ConePeeling.AtData.Tp.g⊤ k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')))) → isContr ((ConePeeling.AtData.Tp.AtTop.T⊤.Rest k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) ((ConePeeling.AtData.Ftx k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) (fst (w θ))) ((ConePeeling.AtData.φtx k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) (fst (w θ))) k (ConePeeling.AtData.Tp.g⊤ k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) π)) (θ : Δ₊ (suc (ConePeeling.M k)) n) → KR9V.Sp.AtD.AtW.LemT k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz k θ
lemAll zero n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz θ = Sp.AtD.AtW.lem0 zero n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz θ
lemAll (suc j) n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz θ =
  CQBL.Sp.AtD.AtL.top2Suc (suc j) n hn' X' F' φ' (Ag.Sp.AtD.hM (suc j) n hn' X' F' φ') t p w θ nIc (nI (fst (w θ))) nIT j
