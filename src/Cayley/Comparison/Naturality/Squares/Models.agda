{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- The ternary naturality relations of the two triangles in the square of the
-- second peel at a face.
--
-- Their arrows are those of Squares.Letters.
--
--   triangle A   L → U → T  (the label cone's tower, then the first peel);
--   triangle B   L → c → T  (the small cone's tower, then j);
--   N₁₃C         the shared 1→3 relation (L → T over fsuc ∘ fsuc): it is
--                triangle B's 1→3 side on the nose (TriB's last argument
--                checks against it at a variable level, although its
--                letter data is spelled with the label cone's restriction
--                and B's with the small cone's);
--   ctxCA        composites with their triangles in A at every cell
--                context (SqPi.ctxC): the R_LT of the second peel's
--                context (SqPi.ctxC): the relation R-LT of the second peel's
--   TriB         B's context triangles.
--
-- SqPi is referenced with its parameters, not applied as a module:
-- `module SqA = SqPi …` copies NatTri's definitions (SqPi opens SqTw,
-- which opens NatTri), which costs about 60 s and 15 GB each time.
------------------------------------------------------------------------

module Cayley.Comparison.Naturality.Squares.Models where

open import Cayley.Foundations.Prelude
open import Cayley.Instances.SemiSimplicialTypes using (_<_ ; fzero ; Δ₊)
open import Cayley.Comparison.CayleySide.TruncatedData using (Ob)
open import Cayley.Correctness.Translation.Words using (ℕᵉ ; suc)
open import Cayley.Correctness.Translation.Levels using (Γₖ)
import Cayley.Comparison.CayleySide.TruncatedTypes as SL
import Cayley.Recursion.Step as RCo
import Cayley.Comparison.Assembly.ConePeeling as ConePeeling
import Cayley.Comparison.Assembly.FaceModels as FaceModels
open import Cayley.Comparison.Naturality.Squares.Composites using (module SqPi)
open import Cayley.Comparison.Naturality.Relation using (module NatI)
open import Cayley.Comparison.Naturality.Squares.Composites using ()
import Cayley.Comparison.Naturality.Squares.Division as Dv
import Cayley.Comparison.Naturality.Squares.Letters as Let

module Sp (k : ℕᵉ) where

  open ConePeeling k using (M)

  module AtD (n : ℕ) (hn' : suc M < n) (X' : Ob (suc M) → Set)
    (F' : (a b : Ob (suc M)) → SL.Δ≤ (suc M) a b → RCo.Fam (Ob (suc M)) (λ a _ → X' a) a b)
    (φ' : (a b c : Ob (suc M)) (g : SL.Δ≤ (suc M) b c) (f : SL.Δ≤ (suc M) a b)
        → F' a c (SL.Δ≤-comp (suc M) a b c g f)
        ≡ RCo.famcomp (Ob (suc M)) (λ a _ → X' a) a b c (F' b c g) (F' a b f))
    (hM : M < suc M) where

    module LD = Let.Sp.AtD k n hn' X' F' φ' hM
    module A = LD.A

    module AtTh (t : A.Sm.Ftop) (p : A.Sm.φtop t) (θ : Δ₊ (suc M) n) (tz : A.Tp.Ftop) (pz : A.Tp.φtop tz)
                (q : FaceModels.AtTheta.Qθ k n θ A.X A.F A.φ t tz)
                (nIc : (a : Ob (suc M)) → LD.GN.Gr a fzero → ⊥) (nIU : (a : Ob (suc M)) → LD.G1.Gr a fzero → ⊥) where

      module L = LD.AtTh t p θ tz pz q nIc nIU
      open L using (module HI ; module TC ; module TU ; module RJ ; S₁₃ ; Sm₁₃)
      module I∫L = TU.Ms.I∫
      module I∫T = HI.T.Mb.I∫

      -- Direct references, not module applications: applying SqPi (which
      -- opens NatTri) copies its definitions, about 60 s and 15 GB each.
      N₁₃C : (i : ℕᵉ) → I∫L.⟦ Γₖ i ⟧C → I∫T.⟦ Γₖ i ⟧C → Set
      N₁₃C i = NatI.⟦_⟧Cᴺ L.ι₁₃ TU.Ms.∫H HI.T.Mb.∫H TU.Ms.∫m HI.T.Mb.∫m S₁₃ Sm₁₃ (Γₖ i)

      -- Composites in triangle A (ctxC), at every cell context.
      ctxCA : (i : ℕᵉ) {γ₁ : I∫L.⟦ Γₖ i ⟧C} {γ₂ : TU.Mb.I∫.⟦ Γₖ i ⟧C} {γ₃ : I∫T.⟦ Γₖ i ⟧C}
              (γ₁₂ : TU.R.N.⟦ Γₖ i ⟧Cᴺ γ₁ γ₂) (γ₂₃ : HI.TE.R.N.⟦ Γₖ i ⟧Cᴺ γ₂ γ₃)
            → isContr (Σ (N₁₃C i γ₁ γ₃)
                         (SqPi.⟦_⟧Cᵀ TU.R.ι HI.TE.R.ι TU.Ms.∫H TU.Mb.∫H HI.T.Mb.∫H TU.Ms.∫m TU.Mb.∫m HI.T.Mb.∫m
                                    TU.R.S TU.R.Sm HI.TE.R.S HI.TE.R.Sm S₁₃ Sm₁₃ L.TlA L.TlmA L.TlCA L.TlDA L.F1SA
                                    (Γₖ i) γ₁ γ₂ γ₃ γ₁₂ γ₂₃))
      ctxCA i γ₁₂ γ₂₃ =
        SqPi.ctxC TU.R.ι HI.TE.R.ι TU.Ms.∫H TU.Mb.∫H HI.T.Mb.∫H TU.Ms.∫m TU.Mb.∫m HI.T.Mb.∫m
                  TU.R.S TU.R.Sm HI.TE.R.S HI.TE.R.Sm S₁₃ Sm₁₃ L.TlA L.TlmA L.TlCA L.TlDA L.F1SA i γ₁₂ γ₂₃

      -- The context triangles of triangle B.
      TriB : (i : ℕᵉ) (γ₁ : TC.Ms.I∫.⟦ Γₖ i ⟧C) (γ₂ : TC.Mb.I∫.⟦ Γₖ i ⟧C) (γ₃ : I∫T.⟦ Γₖ i ⟧C)
           → TC.R.N.⟦ Γₖ i ⟧Cᴺ γ₁ γ₂ → RJ.N.⟦ Γₖ i ⟧Cᴺ γ₂ γ₃ → N₁₃C i γ₁ γ₃ → Set
      TriB i =
        SqPi.⟦_⟧Cᵀ TC.R.ι RJ.ι TC.Ms.∫H TC.Mb.∫H HI.T.Mb.∫H TC.Ms.∫m TC.Mb.∫m HI.T.Mb.∫m
                   TC.R.S TC.R.Sm RJ.S RJ.Sm S₁₃ Sm₁₃ L.TlB L.TlmB L.TlCB L.TlDB L.F1SB (Γₖ i)

      -- The division (Squares.Division) in triangle B: its hypotheses at the
      -- small cone's restriction (FsucIm), and the completions of the
      -- lower-rooted words, at every cell context.
      module FI = Dv.FsucIm (λ a → A.Sm.Q⊤ a tt)
