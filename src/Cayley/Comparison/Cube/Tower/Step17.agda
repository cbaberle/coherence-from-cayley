{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- The counit of the second peel, on the side of the label cone, is
-- compatible with the passage from one level to the next.
--
-- This is Step16 for the other square, (L, c, U, T) of
-- SecondPeel.LabelConeGlue (the WG side); its peel is the G.T of
-- SecondPeel.LabelConeTower.AtL.
--
--   εG, CohG   ε of G.T.E on c-points, and its level coherence (stated in a
--            block unfolding Assembly.FaceRelation's stm: G.T's big step is
--            the opaque ≃-refl stm, and the statement needs it to compute);
--   CPG, eqE   TopParts.PeelingCoherence.CohPeel at G.T's Peel parameters
--            (Assembly.PeelingTails.Tail's spelling), and G.T.E j ≡ CPG.E j
--            by refl at a variable level j;
--   apB, CohC, cohC, cohG   Coh at CPG read on small points, and CohG for
--            every level, transported along eqE (Tower.Step16.cohT).  Type
--            signatures in an opaque block do not see its unfolding, so the
--            statements that need stm to compute (CohG, CohC) are bodies of
--            definitions.
------------------------------------------------------------------------

module Cayley.Comparison.Cube.Tower.Step17 where

open import Cayley.Foundations.Prelude
open import Cayley.Instances.SemiSimplicialTypes using (_<_ ; fzero ; Δ₊)
open import Cayley.Comparison.CayleySide.TruncatedData using (Ob)
open import Cayley.Correctness.Translation.Words using (ℕᵉ ; suc)
import Cayley.Comparison.CayleySide.TruncatedTypes as SL
import Cayley.Recursion.Step as RCo
import Cayley.Comparison.Assembly.ConePeeling as ConePeeling
import Cayley.Comparison.Assembly.FaceModels as FaceModels
import Cayley.Comparison.Assembly.ConeGraphs as ConeGraphs
open import Cayley.Comparison.Naturality.TopParts.CounitCoherence using (ε'ᵒ)
open import Cayley.Comparison.Naturality.TopParts.PeelingCoherence using (module CohPeel)
open import Cayley.Comparison.Cube.Tower.Step16 using (cohT)
import Cayley.Comparison.Assembly.FaceRelation as KTh
import Cayley.Comparison.Naturality.SecondPeel.LabelConeTower as Tw

module Sp (k : ℕᵉ) where

  open ConePeeling k using (M)

  module AtD (n : ℕ) (hn' : suc M < n) (X' : Ob (suc M) → Set)
    (F' : (a b : Ob (suc M)) → SL.Δ≤ (suc M) a b → RCo.Fam (Ob (suc M)) (λ a _ → X' a) a b)
    (φ' : (a b c : Ob (suc M)) (g : SL.Δ≤ (suc M) b c) (f : SL.Δ≤ (suc M) a b)
        → F' a c (SL.Δ≤-comp (suc M) a b c g f)
        ≡ RCo.famcomp (Ob (suc M)) (λ a _ → X' a) a b c (F' b c g) (F' a b f))
    (hM : M < suc M) where

    module A  = ConePeeling.AtData k n hn' X' F' φ' hM
    module GN = ConeGraphs M n
    module G1 = ConeGraphs M (suc M)

    module AtTh (t : A.Sm.Ftop) (p : A.Sm.φtop t) (θ : Δ₊ (suc M) n) (tz : A.Tp.Ftop) (pz : A.Tp.φtop tz)
                (q : FaceModels.AtTheta.Qθ k n θ A.X A.F A.φ t tz)
                (nIc : (a : Ob (suc M)) → GN.Gr a fzero → ⊥) (nIU : (a : Ob (suc M)) → G1.Gr a fzero → ⊥) where

      module AtL (cs : (π : A.Sm.AtTop.T⊤.Pc t p k (A.Sm.B⊤.pr k A.Sm.g⊤)) → isContr (A.Sm.AtTop.T⊤.Rest t p k A.Sm.g⊤ π))
                 (cz : (π : A.Tp.AtTop.T⊤.Pc tz pz k (A.Tp.B⊤.pr k A.Tp.g⊤)) → isContr (A.Tp.AtTop.T⊤.Rest tz pz k A.Tp.g⊤ π))
                 (λs : A.Sm.TS.Pc k A.Sm.gs) where

        -- CohPeel at G.T's Peel parameters (Assembly.PeelingTails.Tail's spelling).
        module CPG = CohPeel
          (Tw.Sp.AtD.AtTh.AtL.G.G k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (Tw.Sp.AtD.AtTh.AtL.G.pr k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (Tw.Sp.AtD.AtTh.AtL.P.Sml.G k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (Tw.Sp.AtD.AtTh.AtL.P.Sml.pr k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (Tw.Sp.AtD.AtTh.AtL.G.Pm k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs)
          (λ i x → (Tw.Sp.AtD.AtTh.AtL.G.Am k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) i ((Tw.Sp.AtD.AtTh.AtL.G.pr k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) i x))
          (Tw.Sp.AtD.AtTh.AtL.G.stm k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (Tw.Sp.AtD.AtTh.AtL.G.zm k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (Tw.Sp.AtD.AtTh.AtL.P.Sml.P k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs)
          (λ i x → (Tw.Sp.AtD.AtTh.AtL.P.Sml.A k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) i ((Tw.Sp.AtD.AtTh.AtL.P.Sml.pr k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) i x))
          (Tw.Sp.AtD.AtTh.AtL.P.Sml.st k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (Tw.Sp.AtD.AtTh.AtL.P.Sml.z k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs)
          (λ i x → (Tw.Sp.AtD.AtTh.AtL.G.Topm k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) i ((Tw.Sp.AtD.AtTh.AtL.G.pr k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) i x))
          (λ i x → (Tw.Sp.AtD.AtTh.AtL.G.Restm k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) i ((Tw.Sp.AtD.AtTh.AtL.G.pr k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) i x))
          (λ i x → (Tw.Sp.AtD.AtTh.AtL.G.splm k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) i ((Tw.Sp.AtD.AtTh.AtL.G.pr k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) i x))

        -- The two copies' E agree at a variable level, by refl.
        eqE : (j : ℕᵉ) (gb : (Tw.Sp.AtD.AtTh.AtL.G.G k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) j) (gs : (Tw.Sp.AtD.AtTh.AtL.P.Sml.G k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) j) (h : (Tw.Sp.AtD.AtTh.AtL.G.T.R1 k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) j gb gs)
            → (Tw.Sp.AtD.AtTh.AtL.G.T.E k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) j gb gs h ≡ CPG.E j gb gs h
        eqE j gb gs h = refl

        -- ε of the peel on c-points.
        εG : (j : ℕᵉ) (gb : (Tw.Sp.AtD.AtTh.AtL.G.G k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) j) (gs : (Tw.Sp.AtD.AtTh.AtL.P.Sml.G k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) j) (h : (Tw.Sp.AtD.AtTh.AtL.G.T.R1 k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) j gb gs)
             (μ : Σ ((Tw.Sp.AtD.AtTh.AtL.P.Sml.P k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) j gs) ((Tw.Sp.AtD.AtTh.AtL.G.T.Tops k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) j gb gs h))
           → fst (fst ((Tw.Sp.AtD.AtTh.AtL.G.T.E k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) j gb gs h) (inv ((Tw.Sp.AtD.AtTh.AtL.G.T.E k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) j gb gs h) μ)) ≡ fst μ
        εG j gb gs h μ = ap fst (ε'ᵒ ((Tw.Sp.AtD.AtTh.AtL.G.T.E k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) j gb gs h) μ)

        opaque
          unfolding KTh.AtD.AtC.ThG.stm

          -- Its level coherence.
          CohG : (i : ℕᵉ) (gb : (Tw.Sp.AtD.AtTh.AtL.G.G k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc i)) (gs : (Tw.Sp.AtD.AtTh.AtL.P.Sml.G k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc i)) (hr : (Tw.Sp.AtD.AtTh.AtL.G.T.R1 k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc i) gb gs)
                 (μ : Σ ((Tw.Sp.AtD.AtTh.AtL.P.Sml.P k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc i) gs) ((Tw.Sp.AtD.AtTh.AtL.G.T.Tops k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc i) gb gs hr)) → Set
          CohG i gb gs hr μ =
            ap fst (εG (suc i) gb gs hr μ) ≡ εG i ((Tw.Sp.AtD.AtTh.AtL.G.pr k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) i gb) ((Tw.Sp.AtD.AtTh.AtL.P.Sml.pr k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) i gs) (fst hr) (fst (fst μ) , fst (snd μ))

          apB : (i : ℕᵉ) (gb : (Tw.Sp.AtD.AtTh.AtL.G.G k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc i)) (gs : (Tw.Sp.AtD.AtTh.AtL.P.Sml.G k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc i)) (hr : CPG.R1 (suc i) gb gs)
                {u v : Σ ((Tw.Sp.AtD.AtTh.AtL.P.Sml.P k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc i) gs) (CPG.Tops (suc i) gb gs hr)} (P' : u ≡ v)
              → ap fst (ap fst P') ≡ ap fst (ap (CPG.Cm.pB i gb gs (fst hr) (snd hr)) P')
          apB i gb gs hr refl = refl

          -- Type signatures in an opaque block do not see its unfolding:
          -- the statement, as a body.
          CohC : (i : ℕᵉ) (gb : (Tw.Sp.AtD.AtTh.AtL.G.G k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc i)) (gs : (Tw.Sp.AtD.AtTh.AtL.P.Sml.G k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc i)) (hr : CPG.R1 (suc i) gb gs)
                 (μ : Σ ((Tw.Sp.AtD.AtTh.AtL.P.Sml.P k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc i) gs) (CPG.Tops (suc i) gb gs hr))
               → Set
          CohC i gb gs hr μ =
            ap fst (ap fst (ε'ᵒ (CPG.E (suc i) gb gs hr) μ))
              ≡ ap fst (ε'ᵒ (CPG.E i ((Tw.Sp.AtD.AtTh.AtL.G.pr k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) i gb) ((Tw.Sp.AtD.AtTh.AtL.P.Sml.pr k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) i gs) (fst hr)) (fst (fst μ) , fst (snd μ)))

          cohC : (i : ℕᵉ) (gb : (Tw.Sp.AtD.AtTh.AtL.G.G k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc i)) (gs : (Tw.Sp.AtD.AtTh.AtL.P.Sml.G k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc i)) (hr : CPG.R1 (suc i) gb gs)
                 (μ : Σ ((Tw.Sp.AtD.AtTh.AtL.P.Sml.P k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc i) gs) (CPG.Tops (suc i) gb gs hr))
               → CohC i gb gs hr μ
          cohC i gb gs hr μ = apB i gb gs hr (ε'ᵒ (CPG.E (suc i) gb gs hr) μ) ∙ ap (ap fst) (CPG.Coh i gb gs hr μ)

          cohG : (i : ℕᵉ) (gb : (Tw.Sp.AtD.AtTh.AtL.G.G k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc i)) (gs : (Tw.Sp.AtD.AtTh.AtL.P.Sml.G k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc i)) (hr : (Tw.Sp.AtD.AtTh.AtL.G.T.R1 k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc i) gb gs)
                 (μ : Σ ((Tw.Sp.AtD.AtTh.AtL.P.Sml.P k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc i) gs) ((Tw.Sp.AtD.AtTh.AtL.G.T.Tops k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc i) gb gs hr))
               → CohG i gb gs hr μ
          cohG i gb gs hr μ =
            cohT ((Tw.Sp.AtD.AtTh.AtL.G.T.E k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc i) gb gs hr) (CPG.E (suc i) gb gs hr) (eqE (suc i) gb gs hr)
                 ((Tw.Sp.AtD.AtTh.AtL.G.T.E k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) i ((Tw.Sp.AtD.AtTh.AtL.G.pr k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) i gb) ((Tw.Sp.AtD.AtTh.AtL.P.Sml.pr k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) i gs) (fst hr))
                 (CPG.E i ((Tw.Sp.AtD.AtTh.AtL.G.pr k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) i gb) ((Tw.Sp.AtD.AtTh.AtL.P.Sml.pr k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) i gs) (fst hr)) (eqE i ((Tw.Sp.AtD.AtTh.AtL.G.pr k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) i gb) ((Tw.Sp.AtD.AtTh.AtL.P.Sml.pr k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) i gs) (fst hr))
                 fst (λ s τ → fst τ) μ refl
                 (cohC i gb gs hr μ)
