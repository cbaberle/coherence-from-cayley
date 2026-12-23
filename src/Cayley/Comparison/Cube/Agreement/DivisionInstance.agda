{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- The small cone embeds in the model at a face, with decidable image and
-- bijective letters, as the division of the triangle (c, T, T′) needs.
--
--   embc, decc   c's image in T (Division.JIm at Squares.Letters's eWj):
--   F21c         c's letters are a graph of the equivalence eHj
--                (Division.equiv-fib).
--
-- The names are written out with all their parameters, not through copies of
-- the modules.
------------------------------------------------------------------------

module Cayley.Comparison.Cube.Agreement.DivisionInstance where

open import Cayley.Foundations.Prelude
open import Cayley.Instances.SemiSimplicialTypes using (_<_ ; Fin ; fzero ; Δ₊)
open import Cayley.Comparison.CayleySide.TruncatedData using (Ob)
open import Cayley.Instances.SimplexStructure using (Dec)
open import Cayley.Correctness.Syntax.Base using (module Syntax)
open Syntax
open import Cayley.Correctness.Translation.Words using (ℕᵉ ; suc)
import Cayley.Comparison.CayleySide.TruncatedTypes as SL
import Cayley.Recursion.Step as RCo
import Cayley.Comparison.Assembly.ConePeeling as ConePeeling
import Cayley.Comparison.Assembly.ConeGraphs as ConeGraphs
open import Cayley.Comparison.Assembly.PeelingInstance using (module Models)
open import Cayley.Comparison.Cube.Agreement.Division using (module JIm ; equiv-fib)
import Cayley.Comparison.Naturality.Squares.Letters as SqL
import Cayley.Comparison.Cube.Setup.Vertices as BC
import Cayley.Comparison.Cube.Setup.Triangles as CT

module Sp (k : ℕᵉ) where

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
      -- Setup.Triangles's names (references).

      Obc : Set
      Obc = CT.Sp.AtD.AtL.Obc k n hn' X' F' φ' t p w θ nIc nIU nIT

      Hc : Obc → Obc → Set
      Hc = CT.Sp.AtD.AtL.Hc k n hn' X' F' φ' t p w θ nIc nIU nIT

      ObT : Set
      ObT = CT.Sp.AtD.AtL.ObT k n hn' X' F' φ' t p w θ nIc nIU nIT

      HT : ObT → ObT → Set
      HT = CT.Sp.AtD.AtL.HT k n hn' X' F' φ' t p w θ nIc nIU nIT

      ιcT : Obc → ObT
      ιcT = CT.Sp.AtD.AtL.ιcT k n hn' X' F' φ' t p w θ nIc nIU nIT

      ScT : (a b : Obc) → Hc a b → HT (ιcT a) (ιcT b) → Set
      ScT = CT.Sp.AtD.AtL.ScT k n hn' X' F' φ' t p w θ nIc nIU nIT

      ----------------------------------------------------------------
      -- c's image in ⊤⊤_θ, and c's letters as a graph.

      eWc : (a : Fin (suc (suc M))) → _ ≃ _
      eWc = SqL.Sp.AtD.AtTh.eWj k n hn' X' F' φ' (BC.Sp.AtD.hM k n hn' X' F' φ') t p θ
              (BC.Sp.AtD.AtL.tz k n hn' X' F' φ' t p w θ nIc nIU nIT) (BC.Sp.AtD.AtL.pz k n hn' X' F' φ' t p w θ nIc nIU nIT)
              (snd (w θ)) nIc nIU

      eHc : (x y : Obc) → Hc x y ≃ HT (ιcT x) (ιcT y)
      eHc = SqL.Sp.AtD.AtTh.eHj k n hn' X' F' φ' (BC.Sp.AtD.hM k n hn' X' F' φ') t p θ
              (BC.Sp.AtD.AtL.tz k n hn' X' F' φ' t p w θ nIc nIU nIT) (BC.Sp.AtD.AtL.pz k n hn' X' F' φ' t p w θ nIc nIU nIT)
              (snd (w θ)) nIc nIU

      embc : (x : ObT) → isProp (Σ Obc (λ y → ιcT y ≡ x))
      embc = JIm.embJ {suc M} _ _ eWc

      decc : (x : ObT) → Dec (Σ Obc (λ y → ιcT y ≡ x))
      decc = JIm.decJ {suc M} _ _ eWc

      F21c : (a b : Obc) (u₂ : HT (ιcT a) (ιcT b)) → isContr (Σ (Hc a b) (λ u₁ → ScT a b u₁ u₂))
      F21c a b u₂ = equiv-fib (eHc a b) u₂
