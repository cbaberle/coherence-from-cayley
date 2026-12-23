{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- SST≤ N ≃ Dep≤ N for every N: the Cayley definition of semi-simplicial
-- types, truncated at degree N, agrees with the usual tower of families over
-- boundaries.
--
-- Here N is an outer natural number of two-level type theory, and the
-- theorem (SST≃Dep) has no hypotheses beyond the postulates of Axioms.
-- SST≤ N is defined in CayleySide.TruncatedTypes, and Dep≤ N in
-- DependentSide.Tower.
--
-- The proof is an induction on N.  CayleySide rewrites SST≤ N as simplices,
-- face maps, and cells read at points.  Assembly splits off the top
-- simplices and then builds their boundaries face by face, given four kinds
-- of hypotheses about the cells.  FreeFace, Naturality, Coherence, and Cube
-- prove these hypotheses, and the last of them needs a model of the language
-- in diagrams over a simplex (Model).
--
--   σ₃        the one thinning of three letters into three
--             (ContextWedges.Step12.σ-id);
--   SST≃Dep   SST≤ ⌈ N ⌉ ≃ Dep≤ N for every outer N: Cube.Main.Inst₄
--             at σ₃ and at Chain3.Main's step s₂ of chain 3's given
--             triangles and its 2-cell c₂.
------------------------------------------------------------------------

module Cayley.Comparison.Main where

open import Cayley.Foundations.Prelude
import Cayley.Comparison.CayleySide.TruncatedTypes as SL
import Cayley.Comparison.DependentSide.Tower as DepN
open import Cayley.Comparison.Model.Letters.Base using (ₑ3)
import Cayley.Comparison.Cube.Main as KI3
import Cayley.Comparison.Cube.Chain3.Main as GD

σ₃ : DepN.Thᵉ ₑ3 ₑ3
σ₃ = DepN.keep (DepN.keep (DepN.keep DepN.done))

SST≃Dep : (N : DepN.ℕᵉ) → SL.SST≤ DepN.⌈ N ⌉ ≃ DepN.Dep≤ N
SST≃Dep = KI3.Inst₄.SST≃Dep σ₃
  (λ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz → GD.Sp.AtD.AtW.s₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ₃)
  (λ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz → GD.Sp.AtD.AtW.c₂ k n hn' X' F' φ' t p w nIc nIT cs cb λb nI ν cz σ₃)
