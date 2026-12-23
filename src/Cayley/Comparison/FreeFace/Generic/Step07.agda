{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- At the model of a face, the cells rooted at the face, and the cells one
-- level up through it, are products over the same words.
--
-- At the values of FreeFace.Statement.G.AtV, with Generic.Step06.Unf at the
-- ⊤⊤-model (top fzero, sec fsuc fzero: their labels and the letter
-- between them are ⊤), and jOf ℓ the length with Lvl.m (tower ℓ) =
-- suc (jOf ℓ):
--
--   I₀ ℓ          the words through sec (Unf.Ix (jOf ℓ)), jOf ℓ the
--                 length with Lvl.m (tower ℓ) = suc (jOf ℓ);
--   SLn, eRn      SecRV ℓ g π ≃ Π ι. SLn ℓ g π ι, the pointwise cell of
--                 level ℓ at the canonical word through sec;
--   CLs, eTs      at a level suc i: Top2 (suc (suc i)) g (π , c) ≃ Π ι.
--                 CLs i g π c ι, the pointwise cell of level suc (suc i)
--                 at the canonical chain top → sec → wd (it is a lift over
--                 the free face by Word.Step01.cellG).
--
-- eRn's forward map at a word is the flattened cell at the lift of root tt,
-- on the nose.  eRn has two clauses on ℓ.  The chain leaves are stated at
-- suc levels only: at the closed level 0, restating the leaf, or leaving it
-- to unfoldTop's type, ran past 120 s and 17 GB, because the checker
-- evaluates the closed tower.  Level 0 is treated in LevelZero.Step06 and
-- LevelZero.Step07.  The implicit arguments of PtTw and of the canonical
-- words are given explicitly: left to unification (Γ from ⟦ Γ ⟧Cᴿ) the suc
-- case also ran past 150 s and 17 GB.  With Generic.Step06.PerWord, GENT
-- (suc i) follows from a statement word by word (Generic.Step08).
------------------------------------------------------------------------

module Cayley.Comparison.FreeFace.Generic.Step07 where

open import Cayley.Foundations.Prelude
open import Cayley.Instances.SemiSimplicialTypes using (fzero ; fsuc ; Δ₊)
open import Cayley.Comparison.CayleySide.TruncatedData using (Ob)
import Cayley.Comparison.CayleySide.TruncatedTypes as SL
import Cayley.Recursion.Step as RCo
open import Cayley.Correctness.Translation.Words using (ℕᵉ ; zero ; suc ; fstW ; _▷W_)
open import Cayley.Correctness.Translation.Tower using (Lvl ; module Lvl ; module Next ; tower)
open import Cayley.Correctness.Syntax.RelationalModel using (module RelModel)
import Cayley.Correctness.NormalForms.Main as NC
open import Cayley.Comparison.CayleySide.PointwiseGeneric using (module Pointwise)
import Cayley.Comparison.Assembly.FaceGraphs as FaceGraphs
import Cayley.Comparison.Assembly.FaceModels as FaceModels
open import Cayley.Comparison.Assembly.PeelingInstance using (finDec)
open import Cayley.Comparison.FreeFace.Generic.Step01 using (module Wd)
open import Cayley.Comparison.FreeFace.Generic.Step06 using (module Unf)
import Cayley.Comparison.FreeFace.Statement as GN

module TTU (k : ℕᵉ) where

  module TTk = FaceModels k
  open TTk using (M)

  module AtV (n : ℕ) (θ : Δ₊ (suc M) n) (X : Ob M → Set)
             (F : (a b : Ob M) → SL.Δ≤ M a b → RCo.Fam (Ob M) (λ a _ → X a) a b)
             (φ : (a b c : Ob M) (g : SL.Δ≤ M b c) (f : SL.Δ≤ M a b)
                → F a c (SL.Δ≤-comp M a b c g f) ≡ RCo.famcomp (Ob M) (λ a _ → X a) a b c (F b c g) (F a b f))
             (t : TTk.AtTheta.Lab n θ X F φ) (p : TTk.AtTheta.LabP n θ X F φ t)
             (u : TTk.AtTheta.LabT n θ X F φ) (pu : TTk.AtTheta.LabTP n θ X F φ u)
             (q : TTk.AtTheta.Qθ n θ X F φ t u) where

    module GV = GN.G.AtV k n θ X F φ t p u pu q
    module V  = GV.V
    module S2 = GV.S2
    module LF = GV.LF
    open GV using (SecRV)

    open RelModel (FaceGraphs.Grθ M n θ) (RCo.Fam (Ob (suc (suc M))) (TTk.AtTheta.QTT n θ X F φ)) (FaceGraphs.Grθ-comp M n θ)
                  (RCo.famcomp (Ob (suc (suc M))) (TTk.AtTheta.QTT n θ X F φ)) V.FTT V.φTT
    open Pointwise (FaceGraphs.Grθ M n θ) (FaceGraphs.Grθ-comp M n θ) (TTk.AtTheta.QTT n θ X F φ) V.FTT V.φTT using (PtTw)
    module U  = Unf (FaceGraphs.Grθ M n θ) (FaceGraphs.Grθ-comp M n θ) (TTk.AtTheta.QTT n θ X F φ) V.FTT V.φTT finDec fzero (fsuc fzero) (tt , λ _ → refl) (tt , λ _ → refl) (tt , λ _ → refl)
    module WA = Wd.At (FaceGraphs.Grθ M n θ) (FaceGraphs.Grθ-comp M n θ) (TTk.AtTheta.QTT n θ X F φ) V.FTT V.φTT

    jOf : ℕᵉ → ℕᵉ
    jOf zero    = zero
    jOf (suc i) = Lvl.m (tower i)

    I₀ : ℕᵉ → Set
    I₀ ℓ = U.Ix (jOf ℓ)

    ------------------------------------------------------------------
    -- The cells rooted at sec.

    SLn : (ℓ : ℕᵉ) (g : V.BTT.G (suc ℓ)) (π : V.TTT.Pc ℓ (V.BTT.pr ℓ g)) → I₀ ℓ → Set
    SLn zero g π ι =
      PtTw (NC.bodyTw zero) (WA.Wᵣ (V.TTT.cpe zero g π) (fst (snd (snd g))) (suc zero) (U.sw' zero ι))
           (WA.Wω (V.TTT.cpe zero g π) (fst (snd (snd g))) (suc zero) (U.sw' zero ι) tt)
           (WA.ap₁ (V.TTT.cpe zero g π) (fst (snd (snd g))) (suc zero) (Lvl.B (tower zero)) (snd (fst g)) (U.sw' zero ι))
    SLn (suc i) g π ι =
      PtTw (NC.bodyTw (suc i)) (WA.Wᵣ (V.TTT.cpe (suc i) g π) (fst (snd (snd g))) (suc (Lvl.m (tower i))) (U.sw' (Lvl.m (tower i)) ι))
           (WA.Wω (V.TTT.cpe (suc i) g π) (fst (snd (snd g))) (suc (Lvl.m (tower i))) (U.sw' (Lvl.m (tower i)) ι) tt)
           (WA.ap₁ (V.TTT.cpe (suc i) g π) (fst (snd (snd g))) (suc (Lvl.m (tower i))) (Lvl.B (tower (suc i)))
                   (snd (fst g)) (U.sw' (Lvl.m (tower i)) ι))

    eRn : (ℓ : ℕᵉ) (g : V.BTT.G (suc ℓ)) (π : V.TTT.Pc ℓ (V.BTT.pr ℓ g)) → SecRV ℓ g π ≃ ((ι : I₀ ℓ) → SLn ℓ g π ι)
    eRn zero    g π = U.At.unfoldSec (V.TTT.cpe zero g π) (fst (snd (snd g))) zero (Lvl.B (tower zero)) (NC.bodyTw zero) (snd (fst g))
    eRn (suc i) g π =
      U.At.unfoldSec (V.TTT.cpe (suc i) g π) (fst (snd (snd g))) (Lvl.m (tower i)) (Lvl.B (tower (suc i)))
                     (NC.bodyTw (suc i)) (snd (fst g))

    ------------------------------------------------------------------
    -- The next level's cells through sec, in cellL's form.

    -- The chain leaves at a level suc i, as pointwise cells of level
    -- suc (suc i) (cellL's domain; its Lift form is FG.Level.cellL (suc i),
    -- pointwise).
    CLs : (i : ℕᵉ) (g : V.BTT.G (suc (suc (suc i)))) (π : V.TTT.Pc (suc i) (V.BTT.pr (suc i) (V.BTT.pr (suc (suc i)) g)))
        → V.TTT.Ac (suc i) (V.BTT.pr (suc (suc i)) g) π → I₀ (suc i) → Set
    CLs i g π c ι =
      PtTw {Γ = Next.Ξ (tower (suc i)) ▷W suc (suc j)} {r = fstW (suc (suc j))} {A = Lvl.B (tower (suc (suc i)))}
           (NC.bodyTw (suc (suc i))) {W.W₁ (suc (suc j)) (U.ch j ι)} {W.W₂ (suc (suc j)) (U.ch j ι)}
           (W.Wᵣ (suc (suc j)) (U.ch j ι)) (W.Wω (suc (suc j)) (U.ch j ι) tt)
           (W.ap₁ (suc (suc j)) (Lvl.B (tower (suc (suc i)))) (snd (fst g)) (U.ch j ι))
      where
        j = Lvl.m (tower i)
        module W = WA {Γ = Next.Ξ (tower (suc i))} {γ₁ = fst (fst g)} {γ₂ = fst (fst (snd g))}
                      (V.TTT.cpe (suc (suc i)) g (π , c)) (fst (snd (snd g)))

    eTs : (i : ℕᵉ) (g : V.BTT.G (suc (suc (suc i)))) (π : V.TTT.Pc (suc i) (V.BTT.pr (suc i) (V.BTT.pr (suc (suc i)) g)))
          (c : V.TTT.Ac (suc i) (V.BTT.pr (suc (suc i)) g) π)
        → S2.Top2 (suc (suc i)) g (π , c) ≃ ((ι : I₀ (suc i)) → CLs i g π c ι)
    eTs i g π c =
      U.At.unfoldTop {Γ = Next.Ξ (tower (suc i))} {γ₁ = fst (fst g)} {γ₂ = fst (fst (snd g))}
                     (V.TTT.cpe (suc (suc i)) g (π , c)) (fst (snd (snd g))) (Lvl.m (tower i)) (Lvl.B (tower (suc (suc i))))
                     (NC.bodyTw (suc (suc i))) (snd (fst g))
