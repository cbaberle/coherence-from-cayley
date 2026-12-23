{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- In the model at a face θ, the words that do not start at the top object
-- form the cone of the label at θ.
--
-- This is (R1) for the model at a face: its rest part is a smaller cone.  At
-- a face θ, the labels t, p of the small cone and tz, pz of the label cone,
-- and the paths q (Assembly.FaceRelation.ThG), the ⊤⊤-model over Gr|θ
-- (Assembly.FaceModels) is peeled against the label cone's ⊤-model over
-- Gr M (M+1) (Assembly.Cones), by RestParts.FaceTower.TowerG.  The embedding
-- of the label cone's category of elements into that of the ⊤⊤-model, over
-- fsuc, is given by cases on the objects:
--
--   eW, eH   the identity at every pair of objects where both graphs
--            have letters (the top fzero of the label cone is the
--            second object fsuc fzero: Gr M (M+1) and Gr|θ ∘ fsuc agree
--            there on the nose, and so do the face maps); between empty
--            hom-types (into the label cone's top), the equivalence of
--            empty types (the two models eliminate ⊥ differently);
--   μ        refl at composable letters, ⊥-elim otherwise.
--
--   r1T      the equivalences at every level (Assembly.FaceRelation's R1T);
--   splitG   they are split by the root of the word at every level
--            (FreeFace.RootSplit's SplitT, by TowerG's splitLev0 and
--            splitLevS).
------------------------------------------------------------------------

module Cayley.Comparison.Naturality.RestParts.FaceInstance where

open import Cayley.Foundations.Prelude
open import Cayley.Instances.SemiSimplicialTypes using (_<_ ; fzero ; fsuc ; Δ₊)
open import Cayley.Comparison.CayleySide.TruncatedData using (Ob)
open import Cayley.Correctness.Translation.Words using (ℕᵉ ; zero ; suc)
import Cayley.Comparison.CayleySide.TruncatedTypes as SL
import Cayley.Recursion.Step as RCo
import Cayley.Comparison.Assembly.ConeGraphs as ConeGraphs
import Cayley.Comparison.Assembly.FaceGraphs as FaceGraphs
import Cayley.Comparison.Assembly.ConePeeling as ConePeeling
import Cayley.Comparison.Assembly.FaceModels as FaceModels
import Cayley.Comparison.Assembly.FaceRelation as KTh
import Cayley.Comparison.FreeFace.RootSplit as HS
open import Cayley.Comparison.Naturality.RestParts.FaceTower using (module TowerG)

-- An equivalence of empty types.
emptyE : {B C : Set} → (B → ⊥) → (C → ⊥) → B ≃ C
emptyE nb nc = (λ b → ⊥-elim (nb b)) , qinv→isEquiv (λ c → ⊥-elim (nc c)) (λ b → ⊥-elim (nb b)) (λ c → ⊥-elim (nc c))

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
    module G1 = ConeGraphs M (suc M)

    -- At a face, the small cone's labels, the label cone's labels, and
    -- the paths between them: everything the first peel depends on.
    module AtTh (t : A.Sm.Ftop) (p : A.Sm.φtop t) (θ : Δ₊ (suc M) n) (tz : A.Tp.Ftop) (pz : A.Tp.φtop tz)
                (q : FaceModels.AtTheta.Qθ k n θ A.X A.F A.φ t tz) where

      module GT = FaceGraphs M n θ
      module V = FaceModels.AtTheta.AtValues k n θ A.X A.F A.φ t p tz pz q

      noInθ : (a : Ob (suc (suc M))) → GT.Grθ a fzero → ⊥
      noInθ fzero    h = h
      noInθ (fsuc a) h = h

      module T = TowerG {suc M} GT.Grθ GT.Grθ-comp GT.Grθ-isSet (FaceModels.AtTheta.QTT k n θ A.X A.F A.φ) V.FTT V.φTT noInθ
                        G1.Gr G1.Gr-comp G1.Gr-isSet A.Tp.Q⊤ (A.Tp.FT tz) (A.Tp.φT tz pz)

      -- The embedding, by cases on the objects.
      eW : (a : Ob (suc M)) → A.Tp.Q⊤ a tt ≃ FaceModels.AtTheta.QTT k n θ A.X A.F A.φ (fsuc a) tt
      eW fzero    = ≃-refl
      eW (fsuc a) = ≃-refl

      eH : (x y : T.Ms.∫Ob)
         → T.Ms.∫H x y ≃ T.Mb.∫H (fsuc (fst x) , fst (eW (fst x)) (snd x)) (fsuc (fst y) , fst (eW (fst y)) (snd y))
      eH (fzero , w)  (fzero , w')  = emptyE (λ z → GT.noTop fzero (fst z)) (λ z → GT.noTop fzero (fst z))
      eH (fzero , w)  (fsuc b , w') = ≃-refl
      eH (fsuc a , w) (fzero , w')  = emptyE (λ z → GT.noTop (fsuc a) (fst z)) (λ z → GT.noTop (fsuc a) (fst z))
      eH (fsuc a , w) (fsuc b , w') = ≃-refl

      μ : (x y z : T.Ms.∫Ob) (g : T.Ms.∫H y z) (f : T.Ms.∫H x y)
        → fst (eH x z) (T.Ms.∫m x y z g f)
          ≡ T.Mb.∫m (fsuc (fst x) , fst (eW (fst x)) (snd x)) (fsuc (fst y) , fst (eW (fst y)) (snd y))
                    (fsuc (fst z) , fst (eW (fst z)) (snd z)) (fst (eH y z) g) (fst (eH x y) f)
      μ x               (fzero , w₂)  (fzero , w₃)  g f = ⊥-elim (GT.noTop fzero (fst g))
      μ x               (fsuc b , w₂) (fzero , w₃)  g f = ⊥-elim (GT.noTop (fsuc b) (fst g))
      μ (fzero , w₁)    (fzero , w₂)  (fsuc c , w₃) g f = ⊥-elim (GT.noTop fzero (fst f))
      μ (fsuc a , w₁)   (fzero , w₂)  (fsuc c , w₃) g f = ⊥-elim (GT.noTop (fsuc a) (fst f))
      μ (fzero , w₁)    (fsuc b , w₂) (fsuc c , w₃) g f = refl
      μ (fsuc a , w₁)   (fsuc b , w₂) (fsuc c , w₃) g f = refl

      module TE = T.Emb eW eH μ

      -- (R1) for the first peel, at the top, with its invariant.
      r1T : T.P.R1 (suc k) (V.BTT.pr (suc k) V.gTT) A.Tp.g⊤
      r1T = TE.r1 (suc k) (V.BTT.pr (suc k) V.gTT) A.Tp.g⊤

    ----------------------------------------------------------------------
    -- In Assembly.FaceRelation's and FreeFace.RootSplit's modules.

    module AtC (t : A.Sm.Ftop) (p : A.Sm.φtop t) (ρs : A.Sm.AtTop.R1c t p) (λs : A.Sm.TS.Pc k A.Sm.gs) where

      module AtG (θ : Δ₊ (suc M) n) (tz : A.Tp.Ftop) (pz : A.Tp.φtop tz)
                 (q : FaceModels.AtTheta.Qθ k n θ A.X A.F A.φ t tz) (rz : A.Tp.AtTop.R1c tz pz) where

        module I = AtTh t p θ tz pz q

        r1G : KD.AtC.ThG.R1T t p ρs λs θ tz pz q rz
        r1G = I.r1T

        SR1 : (i : ℕᵉ) (gb : I.V.BTT.G i) (gs : A.Tp.B⊤.G i) → I.T.P.R1 i gb gs → Set
        SR1 = HS.Sp.AtD.AtC.AtG.SplitR1 k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz

        SAt : (i : ℕᵉ) (gb : I.V.BTT.G (suc i)) (gs : A.Tp.B⊤.G (suc i))
              (h : I.T.P.R1 i (I.V.BTT.pr i gb) (A.Tp.B⊤.pr i gs))
            → ((π : I.V.TTT.Pc i (I.V.BTT.pr i gb))
               → I.V.TTT.Rest i gb π ≃ I.T.Ts.Ac i gs (fst (fst (I.T.P.E i (I.V.BTT.pr i gb) (A.Tp.B⊤.pr i gs) h) π)))
            → Set
        SAt = HS.Sp.AtD.AtC.AtG.SplitAt k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz

        splitAt : (i : ℕᵉ) (gb : I.V.BTT.G (suc i)) (gs : A.Tp.B⊤.G (suc i))
                → SAt i gb gs (I.TE.r1 i (I.V.BTT.pr i gb) (A.Tp.B⊤.pr i gs))
                      (λ π → I.TE.R1lev i gb gs π _ (I.TE.invN i (I.V.BTT.pr i gb) (A.Tp.B⊤.pr i gs) π))
        splitAt zero    gb gs π = I.TE.splitLev0 gb gs π _ (I.TE.invN zero (I.V.BTT.pr zero gb) (A.Tp.B⊤.pr zero gs) π) _
        splitAt (suc i) gb gs π = I.TE.splitLevS i gb gs π _ (I.TE.invN (suc i) (I.V.BTT.pr (suc i) gb) (A.Tp.B⊤.pr (suc i) gs) π) _

        splitR1 : (i : ℕᵉ) (gb : I.V.BTT.G i) (gs : A.Tp.B⊤.G i) → SR1 i gb gs (I.TE.r1 i gb gs)
        splitR1 zero    gb gs = tt
        splitR1 (suc i) gb gs = splitR1 i (I.V.BTT.pr i gb) (A.Tp.B⊤.pr i gs) , splitAt i gb gs

        -- FreeFace.RootSplit's SplitT at the first peel's (R1).
        splitG : HS.Sp.AtD.AtC.AtG.SplitT k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz r1G
        splitG = splitR1 (suc k) (I.V.BTT.pr (suc k) I.V.gTT) A.Tp.g⊤
