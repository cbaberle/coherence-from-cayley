{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- The comparison SST≤ N ≃ Dep≤ N holds for every N, given one last input: a
-- step from each level to the next for the triangles that naturality
-- supplies on chain 3.
--
-- The cube is the last hypothesis of the comparison.  Peel the top object,
-- and then the second object, off a big cone.  The part of its cells that
-- involves both must be a product over the faces θ of the simplex, whose
-- factor at θ is the same part for a smaller graph, T.  The proof compares
-- six graphs, which form three chains of maps from the lower data L to the
-- big cone T′ (Setup.Vertices and Setup.Chains):
--
--   (L, c, T, T′);
--   (L, U, T, T′);
--   (L, U, U′, T′).
--
-- Each chain is an edge path of a tetrahedron.  The naturality of the
-- interpretation supplies some of its faces, uniqueness of completion in the
-- simplicial model supplies the others, and the work is to show that the two
-- sources agree, at every level of the tower of cells.  LastLevel reduces
-- the cube to six such agreements, and Assembly proves them, except for the
-- input that remains here.  Comparison.Main takes it from Chain3.Main.
--
-- Module Inst₄, at the three-letter thinning σ : Thᵉ ₑ3 ₑ3:
--
--   s        a step of chain 3's given triangles, at every state of the
--            induction on levels; any step will do (type Chain3.Step60.ST₂);
--   c        a path that identifies its edges with the steps that the state
--            itself takes (type Chain3.Step60.CT₂, against
--            Chain3.Step59.stS);
--   SST≃Dep  SST≤ ⌈ N ⌉ ≃ Dep≤ N for every outer N, from
--            Assembly.OverChain3.Inst₃ at Chain3.Step60.ht₂.
------------------------------------------------------------------------

module Cayley.Comparison.Cube.Main where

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
import Cayley.Comparison.Cube.Chain3.Step60 as GU8
import Cayley.Comparison.Cube.Assembly.OverChain3 as HB5

module Inst₄ (σ : D.Thᵉ ₑ3 ₑ3)
  (s : (k : ℕᵉ) (n : ℕ) (hn' : suc (ConePeeling.M k) < n) (X' : Ob (suc (ConePeeling.M k)) → Set) (F' : (a b : Ob (suc (ConePeeling.M k))) → SL.Δ≤ (suc (ConePeeling.M k)) a b → RCo.Fam (Ob (suc (ConePeeling.M k))) (λ a _ → X' a) a b) (φ' : (a b c : Ob (suc (ConePeeling.M k))) (g : SL.Δ≤ (suc (ConePeeling.M k)) b c) (f : SL.Δ≤ (suc (ConePeeling.M k)) a b) → F' a c (SL.Δ≤-comp (suc (ConePeeling.M k)) a b c g f) ≡ RCo.famcomp (Ob (suc (ConePeeling.M k))) (λ a _ → X' a) a b c (F' b c g) (F' a b f)) (t : (ConePeeling.AtData.Sm.Ftop k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ'))) (p : (ConePeeling.AtData.Sm.φtop k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) t) (w : (θ : Δ₊ (suc (ConePeeling.M k)) n) → Σ (X' fzero) ((ConePeeling.AtData.Qθ k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) θ t)) (nIc : (a : Ob (suc (ConePeeling.M k))) → ConeGraphs.Gr (ConePeeling.M k) n a fzero → ⊥) (nIT : (a : Ob (suc (suc (ConePeeling.M k)))) → ConeGraphs.Gr (suc (ConePeeling.M k)) n a fzero → ⊥) (cs : (π : (ConePeeling.AtData.Sm.AtTop.T⊤.Pc k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) t p k ((ConePeeling.AtData.Sm.B⊤.pr k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) k (ConePeeling.AtData.Sm.g⊤ k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')))) → isContr ((ConePeeling.AtData.Sm.AtTop.T⊤.Rest k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) t p k (ConePeeling.AtData.Sm.g⊤ k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) π)) (cb : (π : (ConePeeling.AtData.Bg.AtTop.T⊤.Pc k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) (HT.Sp.AtD.AtL.t' k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (HT.Sp.AtD.AtL.p' k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc k) ((ConePeeling.AtData.Bg.B⊤.pr k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) (suc k) (ConePeeling.AtData.Bg.g⊤ k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')))) → isContr ((ConePeeling.AtData.Bg.AtTop.T⊤.Rest k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) (HT.Sp.AtD.AtL.t' k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (HT.Sp.AtD.AtL.p' k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc k) (ConePeeling.AtData.Bg.g⊤ k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) π)) (λb : (ConePeeling.AtData.Bg.TS.Pc k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) (suc k) (ConePeeling.AtData.Bg.gs k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ'))) (nI : X' fzero → (a : Ob (suc (ConePeeling.M k))) → ConeGraphs.Gr (ConePeeling.M k) (suc (ConePeeling.M k)) a fzero → ⊥) (ν : (a : Ob (suc (ConePeeling.M k))) → ConeGraphs.Gr (ConePeeling.M k) (suc (ConePeeling.M k)) a fzero → ⊥) (cz : (θ : Δ₊ (suc (ConePeeling.M k)) n) → (π : (ConePeeling.AtData.Tp.AtTop.T⊤.Pc k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) ((ConePeeling.AtData.Ftx k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) (fst (w θ))) ((ConePeeling.AtData.φtx k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) (fst (w θ))) k ((ConePeeling.AtData.Tp.B⊤.pr k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) k (ConePeeling.AtData.Tp.g⊤ k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')))) → isContr ((ConePeeling.AtData.Tp.AtTop.T⊤.Rest k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) ((ConePeeling.AtData.Ftx k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) (fst (w θ))) ((ConePeeling.AtData.φtx k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) (fst (w θ))) k (ConePeeling.AtData.Tp.g⊤ k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) π)) → GU8.Sp.AtD.AtW.ST₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ)
  (c : (k : ℕᵉ) (n : ℕ) (hn' : suc (ConePeeling.M k) < n) (X' : Ob (suc (ConePeeling.M k)) → Set) (F' : (a b : Ob (suc (ConePeeling.M k))) → SL.Δ≤ (suc (ConePeeling.M k)) a b → RCo.Fam (Ob (suc (ConePeeling.M k))) (λ a _ → X' a) a b) (φ' : (a b c : Ob (suc (ConePeeling.M k))) (g : SL.Δ≤ (suc (ConePeeling.M k)) b c) (f : SL.Δ≤ (suc (ConePeeling.M k)) a b) → F' a c (SL.Δ≤-comp (suc (ConePeeling.M k)) a b c g f) ≡ RCo.famcomp (Ob (suc (ConePeeling.M k))) (λ a _ → X' a) a b c (F' b c g) (F' a b f)) (t : (ConePeeling.AtData.Sm.Ftop k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ'))) (p : (ConePeeling.AtData.Sm.φtop k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) t) (w : (θ : Δ₊ (suc (ConePeeling.M k)) n) → Σ (X' fzero) ((ConePeeling.AtData.Qθ k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) θ t)) (nIc : (a : Ob (suc (ConePeeling.M k))) → ConeGraphs.Gr (ConePeeling.M k) n a fzero → ⊥) (nIT : (a : Ob (suc (suc (ConePeeling.M k)))) → ConeGraphs.Gr (suc (ConePeeling.M k)) n a fzero → ⊥) (cs : (π : (ConePeeling.AtData.Sm.AtTop.T⊤.Pc k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) t p k ((ConePeeling.AtData.Sm.B⊤.pr k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) k (ConePeeling.AtData.Sm.g⊤ k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')))) → isContr ((ConePeeling.AtData.Sm.AtTop.T⊤.Rest k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) t p k (ConePeeling.AtData.Sm.g⊤ k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) π)) (cb : (π : (ConePeeling.AtData.Bg.AtTop.T⊤.Pc k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) (HT.Sp.AtD.AtL.t' k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (HT.Sp.AtD.AtL.p' k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc k) ((ConePeeling.AtData.Bg.B⊤.pr k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) (suc k) (ConePeeling.AtData.Bg.g⊤ k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')))) → isContr ((ConePeeling.AtData.Bg.AtTop.T⊤.Rest k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) (HT.Sp.AtD.AtL.t' k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (HT.Sp.AtD.AtL.p' k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc k) (ConePeeling.AtData.Bg.g⊤ k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) π)) (λb : (ConePeeling.AtData.Bg.TS.Pc k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) (suc k) (ConePeeling.AtData.Bg.gs k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ'))) (nI : X' fzero → (a : Ob (suc (ConePeeling.M k))) → ConeGraphs.Gr (ConePeeling.M k) (suc (ConePeeling.M k)) a fzero → ⊥) (ν : (a : Ob (suc (ConePeeling.M k))) → ConeGraphs.Gr (ConePeeling.M k) (suc (ConePeeling.M k)) a fzero → ⊥) (cz : (θ : Δ₊ (suc (ConePeeling.M k)) n) → (π : (ConePeeling.AtData.Tp.AtTop.T⊤.Pc k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) ((ConePeeling.AtData.Ftx k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) (fst (w θ))) ((ConePeeling.AtData.φtx k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) (fst (w θ))) k ((ConePeeling.AtData.Tp.B⊤.pr k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) k (ConePeeling.AtData.Tp.g⊤ k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')))) → isContr ((ConePeeling.AtData.Tp.AtTop.T⊤.Rest k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) ((ConePeeling.AtData.Ftx k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) (fst (w θ))) ((ConePeeling.AtData.φtx k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) (fst (w θ))) k (ConePeeling.AtData.Tp.g⊤ k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) π)) → GU8.Sp.AtD.AtW.CT₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ (s k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz))
  where

  SST≃Dep : (N : DepN.ℕᵉ) → SL.SST≤ DepN.⌈ N ⌉ ≃ DepN.Dep≤ N
  SST≃Dep = HB5.Inst₃.SST≃Dep σ (λ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz → GU8.Sp.AtD.AtW.ht₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ (s k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz) (c k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz))
