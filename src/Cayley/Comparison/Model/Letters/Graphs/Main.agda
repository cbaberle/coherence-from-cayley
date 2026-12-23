{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- Over a chain of graphs, the simplicial model satisfies the hypotheses of
-- uniqueness at each face whose first edge acts on arrows as an embedding.
--
-- The data are a chain of functions with a chain of composition-preserving
-- maps of graphs over it.  The equations between composites, of object maps
-- (cmp) and of letter maps (lcmp), are inputs, so that a caller can choose
-- them.  The cube's three chains are instances (Cube.Setup.Chains).
--
--   clo        CloAt (Graphs.Step03.GCY.clo);
--   HN         the letter tower above dimension 2;
--   hypAtP     Uniqueness.Main's HypAt σ at every face σ of dimension
--              ≤ K − 1 and every level K = 3 + j, given that the letter map
--              of the edge (σ ⊙ ε₀₁) ⊙ id is an embedding
--              (Graphs.Step04.N2P);
--   EmbAtG ρ, embAt
--              "the letter map of ρ is an embedding", and the hypothesis
--              EmbAt ρ of Graphs.Step04 from it.
------------------------------------------------------------------------

module Cayley.Comparison.Model.Letters.Graphs.Main where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; suc ; Thᵉ ; done ; keep ; _⊙ᵉ_)
open import Cayley.Comparison.Model.Contexts using (DTw)
open import Cayley.Comparison.Model.Uniqueness.Statement using (ν₀ ; isEmb)
open import Cayley.Comparison.Model.Uniqueness.Step07 using (ε₀₁)
open import Cayley.Comparison.Model.Nerve.Base using (ν₁' ; module Nerve ; module Mv)
open import Cayley.Comparison.Model.Nerve.Chains using (Chain)
import Cayley.Comparison.Model.Nerve.Chains as Ch
open import Cayley.Comparison.Model.Interpretation.Base using (module IntM)
open import Cayley.Comparison.Model.Uniqueness.Main using (module UCW)
open import Cayley.Comparison.Model.Letters.Base using (ₑ1 ; ₑ2 ; module Lt)
open import Cayley.Comparison.Model.Letters.Strict.Main using (LChain ; module LCh)
open import Cayley.Comparison.Model.Letters.Uniqueness.Step02 using (Ge)
open import Cayley.Comparison.Model.Letters.Graphs.Chains using (LMu)
open import Cayley.Comparison.Model.Letters.Graphs.Step03 using (module GCY0 ; module GCY)
open import Cayley.Comparison.Model.Letters.Graphs.Step04 using (module N2P)

module GCR (d : ℕᵉ) (X : Thᵉ ₑ1 (suc d) → Set) (c : Chain d X)
           (Hv : (v : Thᵉ ₑ1 (suc d)) → X v → X v → Set)
           (mv : (v : Thᵉ ₑ1 (suc d)) (a b c : X v) → Hv v b c → Hv v a b → Hv v a c)
           (lc : LChain d X Hv c) (lm : LMu d X Hv mv c lc)
           (cmp : Mv.CmpTy X (Ch.g d X c)) (lcmp : GCY0.LcTy d X c Hv mv lc lm cmp) where

  module Y = GCY d X c Hv mv lc lm cmp lcmp
  module C = Y.C
  module R = C.GC1 Y.clo

  open Lt X C.g C.gc Hv mv C.S C.Sm C.cmp using (ℍ)
  open Nerve X C.g C.gc C.cmp using (O)

  HN : (j : ℕᵉ) → DTw (suc (suc (suc j))) (ℍ (suc (suc (suc j))))
  HN = R.HN

  ----------------------------------------------------------------------
  -- Embeddings only at the edges used.

  module P = N2P X C.g C.gc C.gid Hv mv C.S C.Sm C.cmp C.Tl R.Tlm (LCh.G d X Hv c lc) (LCh.gc'Ch d X Hv c lc)
                 R.T.ψ₃ R.T.nat₃ R.T.fv₃ C.funS C.triF

  EmbAtG : Thᵉ ₑ2 (suc d) → Set
  EmbAtG ρ = (a b : X (ρ ⊙ᵉ ν₀ ₑ1)) → isEmb (λ (u : Hv (ρ ⊙ᵉ ν₀ ₑ1) a b) → LCh.G d X Hv c lc ρ ν₁' u)

  embAt : (ρ : Thᵉ ₑ2 (suc d)) → EmbAtG ρ → P.EmbAt ρ
  embAt ρ e a b = C.GP.embGr (C.g ρ ν₁') (LCh.G d X Hv c lc ρ ν₁') a b (e a b)

  hypAtP : (j : ℕᵉ) (comp : IntM.CompTy (O (suc (suc (suc j)))) (HN j))
           (compC : IntM.CompCTy (O (suc (suc (suc j)))) (HN j) comp)
           (compN : IntM.CompNTy (O (suc (suc (suc j)))) (HN j) comp) (JNᴹ : IntM.JNTy (O (suc (suc (suc j)))) (HN j))
           {m : ℕᵉ} (σ : Thᵉ (suc (suc m)) (suc d)) → Ge (suc m) (suc (suc j))
         → EmbAtG ((σ ⊙ᵉ ε₀₁ m) ⊙ᵉ keep (keep done))
         → UCW.HypAt (O (suc (suc (suc j)))) (HN j) comp compC compN JNᴹ σ
  hypAtP j comp compC compN JNᴹ {m} σ ge e = P.hypAtP j comp compC compN JNᴹ σ ge (embAt _ e)
