{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- For a chain of three maps of graphs whose letter maps out of the first
-- vertex are embeddings, uniqueness of completion applies at every face
-- through that vertex.
--
-- HypAt is the hypothesis of the uniqueness theorem (Model.Uniqueness) at a
-- face.  The data are a chain of functions c, a dependent letter chain lc,
-- and preservation of composition lm (Letters.Graphs, at d = 3), with object
-- and letter equations cmp and lcmp; GCR is the module of
-- Letters.Graphs.Main; and embK says that the letter map of every edge keep
-- ρ out of vertex 0 is an embedding.
--
--   O         the object nerve at cmp (the letter tower is GCR.HN);
--   hyp0      HypAt at every face keep σ through vertex 0 of dimension
--             ≤ K − 1 at level K = 3 + j (GCR.hypAtP: the edge it uses,
--             (keep σ ⊙ ε₀₁) ⊙ id, is keep of something, judgmentally);
--   At4       at level 4 + j, for the 3-face keep σ (σ : Th 3 3 variable):
--             hyp3 is HypAt at keep σ itself, and hyp012, hyp013, and hyp023
--             are HypAt at its faces through the apex.
--
-- At level 3 HypAt at the 3-face is not available: Letters.Graphs gives
-- HypAt only at faces of dimension at most K − 1, and the uniqueness that it
-- needs in higher dimensions (Letters.Uniqueness.Step03's FCHi) is false in
-- general.  Only the first vertex of σ is fixed, which loses nothing at d =
-- 3.
------------------------------------------------------------------------

module Cayley.Comparison.Cube.Setup.ChainsGeneric where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; Thᵉ ; done ; keep ; _⊙ᵉ_)
open import Cayley.Comparison.Model.Contexts using (DTw)
import Cayley.Comparison.Model.Terms as Sig
open import Cayley.Comparison.Model.Uniqueness.Statement using (none)
open import Cayley.Comparison.Model.Nerve.Base using (module Nerve ; module Mv)
open import Cayley.Comparison.Model.Nerve.Chains using (Chain)
import Cayley.Comparison.Model.Nerve.Chains as Ch
open import Cayley.Comparison.Model.Interpretation.Base using (module IntM)
open import Cayley.Comparison.Model.Uniqueness.Main using (module UCW)
open import Cayley.Comparison.Model.Letters.Base using (ₑ1 ; ₑ2 ; ₑ3)
open import Cayley.Comparison.Model.Letters.Strict.Main using (LChain)
open import Cayley.Comparison.Model.Letters.Uniqueness.Step02 using (Ge ; ge-refl ; ge-suc)
open import Cayley.Comparison.Model.Letters.Graphs.Chains using (LMu)
open import Cayley.Comparison.Model.Letters.Graphs.Step03 using (module GCY0)
open import Cayley.Comparison.Model.Letters.Graphs.Main using (module GCR)
open import Cayley.Comparison.Cube.Setup.TriangleEdges using (e01 ; e02 ; e12)
open import Cayley.Correctness.Translation.Words using () renaming (ℕᵉ to ℕʷ)

------------------------------------------------------------------------
-- Orders.

ge2 : (j : ℕᵉ) → Ge ₑ2 (suc (suc j))
ge2 zero    = ge-refl
ge2 (suc j) = ge-suc (ge2 j)

ge3 : (j : ℕᵉ) → Ge ₑ3 (suc (suc (suc j)))
ge3 zero    = ge-refl
ge3 (suc j) = ge-suc (ge3 j)

------------------------------------------------------------------------
-- A chain of length 3 with embeddings out of the apex.

module ChG (X : Thᵉ ₑ1 (suc ₑ3) → Set) (c : Chain ₑ3 X)
           (Hv : (v : Thᵉ ₑ1 (suc ₑ3)) → X v → X v → Set)
           (mv : (v : Thᵉ ₑ1 (suc ₑ3)) (a b c : X v) → Hv v b c → Hv v a b → Hv v a c)
           (lc : LChain ₑ3 X Hv c) (lm : LMu ₑ3 X Hv mv c lc)
           (cmp : Mv.CmpTy X (Ch.g ₑ3 X c)) (lcmp : GCY0.LcTy ₑ3 X c Hv mv lc lm cmp)
           (embK : (ρ : Thᵉ ₑ1 ₑ3) → GCR.EmbAtG ₑ3 X c Hv mv lc lm cmp lcmp (keep ρ)) where

  O : (K : ℕᵉ) → DTw K (Sig.ε K {ₑ3})
  O = Nerve.O X (Ch.g ₑ3 X c) (Ch.gc ₑ3 X c) cmp

  -- HypAt at every face through vertex 0, below the level.
  hyp0 : (j : ℕᵉ) (comp : IntM.CompTy (O (suc (suc (suc j)))) (GCR.HN ₑ3 X c Hv mv lc lm cmp lcmp j))
         (compC : IntM.CompCTy (O (suc (suc (suc j)))) (GCR.HN ₑ3 X c Hv mv lc lm cmp lcmp j) comp)
         (compN : IntM.CompNTy (O (suc (suc (suc j)))) (GCR.HN ₑ3 X c Hv mv lc lm cmp lcmp j) comp)
         (JNᴹ : IntM.JNTy (O (suc (suc (suc j)))) (GCR.HN ₑ3 X c Hv mv lc lm cmp lcmp j))
         {m : ℕᵉ} (σ : Thᵉ (suc m) ₑ3) → Ge (suc m) (suc (suc j))
       → UCW.HypAt (O (suc (suc (suc j)))) (GCR.HN ₑ3 X c Hv mv lc lm cmp lcmp j) comp compC compN JNᴹ (keep σ)
  hyp0 j comp compC compN JNᴹ {m} σ ge =
    GCR.hypAtP ₑ3 X c Hv mv lc lm cmp lcmp j comp compC compN JNᴹ (keep σ) ge (embK ((σ ⊙ᵉ keep (none m)) ⊙ᵉ keep done))

  -- At level 4 + j: the 3-face keep σ and its three apex faces.
  module At4 (j : ℕᵉ) (comp : IntM.CompTy (O (suc (suc (suc (suc j))))) (GCR.HN ₑ3 X c Hv mv lc lm cmp lcmp (suc j)))
             (compC : IntM.CompCTy (O (suc (suc (suc (suc j))))) (GCR.HN ₑ3 X c Hv mv lc lm cmp lcmp (suc j)) comp)
             (compN : IntM.CompNTy (O (suc (suc (suc (suc j))))) (GCR.HN ₑ3 X c Hv mv lc lm cmp lcmp (suc j)) comp)
             (JNᴹ : IntM.JNTy (O (suc (suc (suc (suc j))))) (GCR.HN ₑ3 X c Hv mv lc lm cmp lcmp (suc j)))
             (σ : Thᵉ ₑ3 ₑ3) where

    hyp3 : UCW.HypAt (O (suc (suc (suc (suc j))))) (GCR.HN ₑ3 X c Hv mv lc lm cmp lcmp (suc j)) comp compC compN JNᴹ (keep σ)
    hyp3 = hyp0 (suc j) comp compC compN JNᴹ σ (ge3 j)

    hyp012 : UCW.HypAt (O (suc (suc (suc (suc j))))) (GCR.HN ₑ3 X c Hv mv lc lm cmp lcmp (suc j)) comp compC compN JNᴹ
                       (keep σ ⊙ᵉ keep e01)
    hyp012 = hyp0 (suc j) comp compC compN JNᴹ (σ ⊙ᵉ e01) (ge2 (suc j))

    hyp013 : UCW.HypAt (O (suc (suc (suc (suc j))))) (GCR.HN ₑ3 X c Hv mv lc lm cmp lcmp (suc j)) comp compC compN JNᴹ
                       (keep σ ⊙ᵉ keep e02)
    hyp013 = hyp0 (suc j) comp compC compN JNᴹ (σ ⊙ᵉ e02) (ge2 (suc j))

    hyp023 : UCW.HypAt (O (suc (suc (suc (suc j))))) (GCR.HN ₑ3 X c Hv mv lc lm cmp lcmp (suc j)) comp compC compN JNᴹ
                       (keep σ ⊙ᵉ keep e12)
    hyp023 = hyp0 (suc j) comp compC compN JNᴹ (σ ⊙ᵉ e12) (ge2 (suc j))
