{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- The condition on (R1) that (H1) needs: the equivalence between the rest
-- part of a face's model and the cone of its label respects where words
-- start.
--
-- At a face θ and a label (tz, pz), the ⊤⊤-model reads the label cone's
-- cells only through the first peel (Assembly.FaceRelation.ThG.PT): at each
-- level i, its rest part (the words not rooted at the top,
-- Assembly.PeelingInstance.Tele.Rest, an Off over the roots) is the label
-- cone's level i through the (R1) equivalence r π.  The words rooted at θ
-- (the root fsuc fzero, secOf) carry the label cone's top-rooted cells, and
-- the lower words its other cells; but r π is any equivalence, and a twist
-- of it that mixes the two makes the free face of the next level constant in
-- the label cone's cell, so (H1) at the cells does not follow from (R1)
-- alone.
--
--   SecR, secOf   the factor of the ⊤⊤-model's rest part at the root θ;
--   SplitAt       r is split by root at level i: the label cone's top
--                 part of r π x is e (secOf x), for an equivalence e;
--   SplitR1, SplitT   at every level of a first peel's (R1), and at the
--                 top (Assembly.FaceRelation's R1T).
--
-- Restriction along the inclusion of the label cone's graph is split, with e
-- the reindexing (Naturality.RestParts).
------------------------------------------------------------------------

module Cayley.Comparison.FreeFace.RootSplit where

open import Cayley.Foundations.Prelude
open import Cayley.Instances.SemiSimplicialTypes using (_<_ ; fzero ; fsuc ; Δ₊)
open import Cayley.Comparison.CayleySide.TruncatedData using (Ob)
import Cayley.Comparison.CayleySide.TruncatedTypes as SL
import Cayley.Recursion.Step as RCo
open import Cayley.Correctness.Syntax.Base using (module Syntax)
open Syntax using (Πo ; Π ; hom ; oz ; oso)
open import Cayley.Correctness.Translation.Words using (ℕᵉ ; zero ; suc ; fstW)
open import Cayley.Correctness.Translation.Tower using (Lvl ; module Lvl ; tower)
import Cayley.Correctness.NormalForms.Main as NC
import Cayley.Comparison.Assembly.ConePeeling as ConePeeling
import Cayley.Comparison.Assembly.FaceModels as FaceModels
import Cayley.Comparison.Assembly.FaceRelation as KTh

module Sp (k : ℕᵉ) where

  open ConePeeling k using (M)

  module AtD (n : ℕ) (hn' : suc M < n) (X' : Ob (suc M) → Set)
    (F' : (a b : Ob (suc M)) → SL.Δ≤ (suc M) a b → RCo.Fam (Ob (suc M)) (λ a _ → X' a) a b)
    (φ' : (a b c : Ob (suc M)) (g : SL.Δ≤ (suc M) b c) (f : SL.Δ≤ (suc M) a b)
        → F' a c (SL.Δ≤-comp (suc M) a b c g f)
        ≡ RCo.famcomp (Ob (suc M)) (λ a _ → X' a) a b c (F' b c g) (F' a b f))
    (hM : M < suc M) where

    module KD = KTh.AtD k n hn' X' F' φ' hM
    module A = KD.A

    module AtC (t : A.Sm.Ftop) (p : A.Sm.φtop t) (ρs : A.Sm.AtTop.R1c t p) (λs : A.Sm.TS.Pc k A.Sm.gs) where

      module C = KD.AtC t p ρs λs

      module AtG (θ : Δ₊ (suc M) n) (tz : A.Tp.Ftop) (pz : A.Tp.φtop tz)
                 (q : FaceModels.AtTheta.Qθ k n θ A.X A.F A.φ t tz) (rz : A.Tp.AtTop.R1c tz pz) where

        module G = C.ThG θ tz pz q rz

        -- The ⊤⊤-model's level-i cells at the words rooted at θ.
        SecR : (i : ℕᵉ) (g : G.V.BTT.G (suc i)) → G.V.TTT.Pc i (G.V.BTT.pr i g) → Set
        SecR zero    g π =
          G.V.TTT.W.SrcL zero (Πo (Π (hom oz (oso (fstW zero))) (Lvl.B (tower zero))))
            (G.V.TTT.Rt.RootLeaf zero (Lvl.B (tower zero)) (G.V.TTT.W.PtLeaf (suc zero) (NC.bodyTw zero)) (fsuc fzero))
            (G.V.TTT.cpe zero g π) ⊤ (λ _ → fst (snd (snd g))) (snd (fst g))
        SecR (suc i) g π =
          G.V.TTT.W.SrcL (Lvl.m (tower i)) (Πo (Π (hom oz (oso (fstW (Lvl.m (tower i))))) (Lvl.B (tower (suc i)))))
            (G.V.TTT.Rt.RootLeaf (Lvl.m (tower i)) (Lvl.B (tower (suc i)))
                                 (G.V.TTT.W.PtLeaf (suc (Lvl.m (tower i))) (NC.bodyTw (suc i))) (fsuc fzero))
            (G.V.TTT.cpe (suc i) g π) ⊤ (λ _ → fst (snd (snd g))) (snd (fst g))

        secOf : (i : ℕᵉ) (g : G.V.BTT.G (suc i)) (π : G.V.TTT.Pc i (G.V.BTT.pr i g)) → G.V.TTT.Rest i g π → SecR i g π
        secOf zero    g π x = x (fsuc fzero) (λ ())
        secOf (suc i) g π x = x (fsuc fzero) (λ ())

        -- The level-i (R1) of the first peel, split by root.
        SplitAt : (i : ℕᵉ) (gb : G.V.BTT.G (suc i)) (gs : A.Tp.B⊤.G (suc i))
                  (h : G.PT.R1 i (G.V.BTT.pr i gb) (A.Tp.B⊤.pr i gs))
                → ((π : G.V.TTT.Pc i (G.V.BTT.pr i gb))
                   → G.V.TTT.Rest i gb π
                   ≃ G.U.T⊤.Ac i gs (fst (fst (G.PT.E i (G.V.BTT.pr i gb) (A.Tp.B⊤.pr i gs) h) π)))
                → Set
        SplitAt i gb gs h r =
          (π : G.V.TTT.Pc i (G.V.BTT.pr i gb))
          → Σ (SecR i gb π ≃ G.U.T⊤.Top i gs (fst (fst (G.PT.E i (G.V.BTT.pr i gb) (A.Tp.B⊤.pr i gs) h) π))) (λ e →
              (x : G.V.TTT.Rest i gb π)
              → fst e (secOf i gb π x)
              ≡ fst (fst (G.U.T⊤.spl i gs (fst (fst (G.PT.E i (G.V.BTT.pr i gb) (A.Tp.B⊤.pr i gs) h) π))) (fst (r π) x)))

        SplitR1 : (i : ℕᵉ) (gb : G.V.BTT.G i) (gs : A.Tp.B⊤.G i) → G.PT.R1 i gb gs → Set
        SplitR1 zero    gb gs h       = ⊤
        SplitR1 (suc i) gb gs (h , r) = SplitR1 i (G.V.BTT.pr i gb) (A.Tp.B⊤.pr i gs) h × SplitAt i gb gs h r

        -- At the top: Assembly.FaceRelation's R1T, split at every level.
        SplitT : G.R1T → Set
        SplitT hT = SplitR1 (suc k) (G.V.BTT.pr (suc k) G.V.gTT) A.Tp.g⊤ hT
