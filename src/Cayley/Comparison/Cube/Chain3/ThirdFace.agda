{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- The triangle (L, U, T′) over the state's own vertices and edges, at every
-- state: what chain 3 supplies to chain 2.
--
-- It is the third face of the tetrahedron over chain 3's given wedge, read
-- back and moved onto the given vertices and edges.
--
--   sup₂   the face (L, U, T′) over the state's own vertices and edges at
--          every state (Chain3.Step49.TgT₂): the third face of chain 3
--          (Chain3.Step41.P₃) moved onto the given lower data.
------------------------------------------------------------------------

module Cayley.Comparison.Cube.Chain3.ThirdFace where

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
open import Cayley.Correctness.Syntax.Base using (module Syntax)
open Syntax
import Cayley.Comparison.Cube.Chain3.WedgeTower as T4
import Cayley.Comparison.Cube.Chain3.Step25 as M1
import Cayley.Comparison.Cube.Chain3.Step29 as KNC
import Cayley.Comparison.Cube.Chain3.Step41 as Q8
import Cayley.Comparison.Cube.Chain3.Step49 as Q9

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

      sup₂ : Q9.Sp.AtD.AtW.TgT₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ
      sup₂ i g gU λU gC gL gθ gUθ r λ' τ θ = Q8.LowG.at (M1.Sp.AtD.AtL.ιLU k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (M1.Sp.AtD.AtL.ιUT' k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (M1.Sp.AtD.AtL.HL k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (M1.Sp.AtD.AtL.HU k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (M1.Sp.AtD.AtL.HT' k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (M1.Sp.AtD.AtL.mL k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (M1.Sp.AtD.AtL.mU k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (M1.Sp.AtD.AtL.mT' k n hn' X' F' φ' t p w θ nIc (nI (fst (w θ))) nIT) (KNC.Sp.AtD.AtW.Ch3.lut2T k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ θ i (T4.Sp.AtD.AtW.Ch3.face k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ θ i (T4.Sp.AtD.AtW.Ch3.XD k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ θ (Q9.Sp.AtD.AtW.Tg₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ i g gU λU gC gL gθ gUθ r λ' τ θ)) (T4.Sp.AtD.AtW.Ch3.XD' k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ θ (Q9.Sp.AtD.AtW.Tg₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ i g gU λU gC gL gθ gUθ r λ' τ θ)) (T4.Sp.AtD.AtW.Ch3.XD'' k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ θ (Q9.Sp.AtD.AtW.Tg₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ i g gU λU gC gL gθ gUθ r λ' τ θ)))) (Q8.Sp.AtD.AtW.Ch3.P₃ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ θ i (T4.Sp.AtD.AtW.Ch3.XD k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ θ (Q9.Sp.AtD.AtW.Tg₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ i g gU λU gC gL gθ gUθ r λ' τ θ)) (T4.Sp.AtD.AtW.Ch3.XD' k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ θ (Q9.Sp.AtD.AtW.Tg₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ i g gU λU gC gL gθ gUθ r λ' τ θ)) (T4.Sp.AtD.AtW.Ch3.XD'' k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ θ (Q9.Sp.AtD.AtW.Tg₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ i g gU λU gC gL gθ gUθ r λ' τ θ)))
