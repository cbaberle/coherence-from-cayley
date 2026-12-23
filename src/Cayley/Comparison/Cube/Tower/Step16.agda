{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- The path along which Step15 moves the point of the small cone is
-- compatible with the passage from one level to the next.
--
-- This is the coherence of the counit of the big cone's peel TX.
--
--   CPX      TopParts.PeelingCoherence.CohPeel at TX's Peel parameters,
--            spelled as Assembly.PeelingTails.Tail passes them to Peel;
--   eqE      TX.E j ≡ CPX.E j, by refl at a variable level j (at a successor
--            level the same comparison would unfold the composite's η and
--            ε);
--   apB, cohC  CohPeel's Coh at CPX, read on small points (as
--            SecondPeel.Relocation.CohR; natP and mP reduce to refl, since
--            TX's stb and sts are ≃-refl).  apB is stated at CPX's own pB,
--            since inferring the projection families is too slow;
--   cohT     a generic transport of the projected ε-coherence along
--            paths of equivalences (J), with the endpoint identification
--            an explicit path (refl at the instance);
--   cohX     Tower.Step15's CohX, for every level: cohC transported along
--            eqE (suc i) and eqE i.  The successor-level comparison is
--            never made: eqE is instantiated, not checked, at suc i.
------------------------------------------------------------------------

module Cayley.Comparison.Cube.Tower.Step16 where

open import Cayley.Foundations.Prelude
open import Cayley.Instances.SemiSimplicialTypes using (_<_ ; fzero ; Δ₊)
open import Cayley.Comparison.CayleySide.TruncatedData using (Ob)
open import Cayley.Correctness.Translation.Words using (ℕᵉ ; suc)
import Cayley.Comparison.CayleySide.TruncatedTypes as SL
import Cayley.Recursion.Step as RCo
import Cayley.Comparison.Assembly.ConePeeling as ConePeeling
import Cayley.Comparison.Assembly.ConeGraphs as ConeGraphs
open import Cayley.Comparison.Naturality.TopParts.CounitCoherence using (ε'ᵒ)
open import Cayley.Comparison.Naturality.TopParts.PeelingCoherence using (module CohPeel)
import Cayley.Comparison.Naturality.SecondPeel.BigConeGlue as Gl
import Cayley.Comparison.Naturality.SecondPeel.BigConeTower as HT
import Cayley.Comparison.Cube.Tower.Step15 as R

------------------------------------------------------------------------
-- Generic: transport of the projected coherence along paths of
-- equivalences.

cohT : {A₁ A₀ S₁ S₀ : Set} {T₁ : S₁ → Set} {T₀ : S₀ → Set}
       (E₁ E₁' : A₁ ≃ Σ S₁ T₁) (q₁ : E₁ ≡ E₁') (E₀ E₀' : A₀ ≃ Σ S₀ T₀) (q₀ : E₀ ≡ E₀')
       (prS : S₁ → S₀) (prT : (s : S₁) → T₁ s → T₀ (prS s)) (μ : Σ S₁ T₁)
       (w : prS (fst (fst E₁ (inv E₁ μ))) ≡ fst (fst E₀ (inv E₀ (_,_ {B = T₀} (prS (fst μ)) (prT (fst μ) (snd μ))))))
     → ap prS (ap fst (ε'ᵒ E₁' μ))
       ≡ (ap (λ E → prS (fst (fst E (inv E μ)))) (sym q₁)
          ∙ (w ∙ ap (λ E → fst (fst E (inv E (_,_ {B = T₀} (prS (fst μ)) (prT (fst μ) (snd μ)))))) q₀))
         ∙ ap fst (ε'ᵒ E₀' (_,_ {B = T₀} (prS (fst μ)) (prT (fst μ) (snd μ))))
     → ap prS (ap fst (ε'ᵒ E₁ μ)) ≡ w ∙ ap fst (ε'ᵒ E₀ (_,_ {B = T₀} (prS (fst μ)) (prT (fst μ) (snd μ))))
cohT E₁ .E₁ refl E₀ .E₀ refl prS prT μ w c =
  c ∙ ap (λ z → z ∙ ap fst (ε'ᵒ E₀ (_,_ {B = _} (prS (fst μ)) (prT (fst μ) (snd μ))))) (ru w)
  where
    ru : {A : Set} {x y : A} (v : x ≡ y) → v ∙ refl ≡ v
    ru refl = refl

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
    module GB = ConeGraphs (suc M) n

    module AtL (t : A.Sm.Ftop) (p : A.Sm.φtop t) (w : (θ : Δ₊ (suc M) n) → Σ (X' fzero) (A.Qθ θ t))
               (nIc : (a : Ob (suc M)) → GN.Gr a fzero → ⊥) (nIT : (a : Ob (suc (suc M))) → GB.Gr a fzero → ⊥) where

      module AtB (cs : (π : A.Sm.AtTop.T⊤.Pc t p k (A.Sm.B⊤.pr k A.Sm.g⊤)) → isContr (A.Sm.AtTop.T⊤.Rest t p k A.Sm.g⊤ π))
                 (cb : (π : A.Bg.AtTop.T⊤.Pc (Gl.Sp.AtD.AtL.t' k n hn' X' F' φ' hM t p w nIc nIT)
                                             (Gl.Sp.AtD.AtL.p' k n hn' X' F' φ' hM t p w nIc nIT)
                                             (suc k) (A.Bg.B⊤.pr (suc k) A.Bg.g⊤))
                       → isContr (A.Bg.AtTop.T⊤.Rest (Gl.Sp.AtD.AtL.t' k n hn' X' F' φ' hM t p w nIc nIT)
                                                     (Gl.Sp.AtD.AtL.p' k n hn' X' F' φ' hM t p w nIc nIT) (suc k) A.Bg.g⊤ π))
                 (λb : A.Bg.TS.Pc (suc k) A.Bg.gs) where

        -- CohPeel at TX's Peel parameters (Assembly.PeelingTails.Tail's spelling).
        module CPX = CohPeel
          (HT.Sp.AtD.AtL.AtB.W.Big.G k n hn' X' F' φ' hM t p w nIc nIT cs cb λb)
          (HT.Sp.AtD.AtL.AtB.W.Big.pr k n hn' X' F' φ' hM t p w nIc nIT cs cb λb)
          (HT.Sp.AtD.AtL.AtB.P.Sml.G k n hn' X' F' φ' hM t p w nIc nIT cs cb λb)
          (HT.Sp.AtD.AtL.AtB.P.Sml.pr k n hn' X' F' φ' hM t p w nIc nIT cs cb λb)
          (HT.Sp.AtD.AtL.AtB.W.Big.P k n hn' X' F' φ' hM t p w nIc nIT cs cb λb)
          (λ i g → HT.Sp.AtD.AtL.AtB.W.Big.A k n hn' X' F' φ' hM t p w nIc nIT cs cb λb i
                     (HT.Sp.AtD.AtL.AtB.W.Big.pr k n hn' X' F' φ' hM t p w nIc nIT cs cb λb i g))
          (HT.Sp.AtD.AtL.AtB.W.Big.st k n hn' X' F' φ' hM t p w nIc nIT cs cb λb)
          (HT.Sp.AtD.AtL.AtB.W.Big.z k n hn' X' F' φ' hM t p w nIc nIT cs cb λb)
          (HT.Sp.AtD.AtL.AtB.P.Sml.P k n hn' X' F' φ' hM t p w nIc nIT cs cb λb)
          (λ i g → HT.Sp.AtD.AtL.AtB.P.Sml.A k n hn' X' F' φ' hM t p w nIc nIT cs cb λb i
                     (HT.Sp.AtD.AtL.AtB.P.Sml.pr k n hn' X' F' φ' hM t p w nIc nIT cs cb λb i g))
          (HT.Sp.AtD.AtL.AtB.P.Sml.st k n hn' X' F' φ' hM t p w nIc nIT cs cb λb)
          (HT.Sp.AtD.AtL.AtB.P.Sml.z k n hn' X' F' φ' hM t p w nIc nIT cs cb λb)
          (λ i g → HT.Sp.AtD.AtL.AtB.W.Big.Top k n hn' X' F' φ' hM t p w nIc nIT cs cb λb i
                     (HT.Sp.AtD.AtL.AtB.W.Big.pr k n hn' X' F' φ' hM t p w nIc nIT cs cb λb i g))
          (λ i g → HT.Sp.AtD.AtL.AtB.W.Big.Rest k n hn' X' F' φ' hM t p w nIc nIT cs cb λb i
                     (HT.Sp.AtD.AtL.AtB.W.Big.pr k n hn' X' F' φ' hM t p w nIc nIT cs cb λb i g))
          (λ i g → HT.Sp.AtD.AtL.AtB.W.Big.spl k n hn' X' F' φ' hM t p w nIc nIT cs cb λb i
                     (HT.Sp.AtD.AtL.AtB.W.Big.pr k n hn' X' F' φ' hM t p w nIc nIT cs cb λb i g))

        -- The two copies' E agree at a variable level, by refl.
        eqE : (j : ℕᵉ) (gb : (HT.Sp.AtD.AtL.AtB.W.Big.G k n hn' X' F' φ' hM t p w nIc nIT cs cb λb) j)
              (gs : (HT.Sp.AtD.AtL.AtB.P.Sml.G k n hn' X' F' φ' hM t p w nIc nIT cs cb λb) j)
              (h : (HT.Sp.AtD.AtL.AtB.W.ET.TX.R1 k n hn' X' F' φ' hM t p w nIc nIT cs cb λb) j gb gs)
            → (HT.Sp.AtD.AtL.AtB.W.ET.TX.E k n hn' X' F' φ' hM t p w nIc nIT cs cb λb) j gb gs h ≡ CPX.E j gb gs h
        eqE j gb gs h = refl

        -- ap fst ∘ ap fst through CPX's pB (as SecondPeel.Relocation.apfst-pB).
        apB : (i : ℕᵉ) (gb : (HT.Sp.AtD.AtL.AtB.W.Big.G k n hn' X' F' φ' hM t p w nIc nIT cs cb λb) (suc i))
              (gs : (HT.Sp.AtD.AtL.AtB.P.Sml.G k n hn' X' F' φ' hM t p w nIc nIT cs cb λb) (suc i))
              (hr : CPX.R1 (suc i) gb gs)
              {u v : Σ ((HT.Sp.AtD.AtL.AtB.P.Sml.P k n hn' X' F' φ' hM t p w nIc nIT cs cb λb) (suc i) gs) (CPX.Tops (suc i) gb gs hr)} (P : u ≡ v)
            → ap fst (ap fst P) ≡ ap fst (ap (CPX.Cm.pB i gb gs (fst hr) (snd hr)) P)
        apB i gb gs hr refl = refl

        -- Coh at CPX's own types, natP and mP reduced.
        cohC : (i : ℕᵉ) (gb : (HT.Sp.AtD.AtL.AtB.W.Big.G k n hn' X' F' φ' hM t p w nIc nIT cs cb λb) (suc i))
               (gs : (HT.Sp.AtD.AtL.AtB.P.Sml.G k n hn' X' F' φ' hM t p w nIc nIT cs cb λb) (suc i))
               (hr : CPX.R1 (suc i) gb gs)
               (μ : Σ ((HT.Sp.AtD.AtL.AtB.P.Sml.P k n hn' X' F' φ' hM t p w nIc nIT cs cb λb) (suc i) gs) (CPX.Tops (suc i) gb gs hr))
             → ap fst (ap fst (ε'ᵒ (CPX.E (suc i) gb gs hr) μ))
               ≡ ap fst (ε'ᵒ (CPX.E i ((HT.Sp.AtD.AtL.AtB.W.Big.pr k n hn' X' F' φ' hM t p w nIc nIT cs cb λb) i gb) ((HT.Sp.AtD.AtL.AtB.P.Sml.pr k n hn' X' F' φ' hM t p w nIc nIT cs cb λb) i gs) (fst hr)) (fst (fst μ) , fst (snd μ)))
        cohC i gb gs hr μ =
            apB i gb gs hr (ε'ᵒ (CPX.E (suc i) gb gs hr) μ)
          ∙ ap (ap fst) (CPX.Coh i gb gs hr μ)

        -- Tower.Step15's CohX, at every level: cohC transported along eqE.
        cohX : (i : ℕᵉ) (gb : (HT.Sp.AtD.AtL.AtB.W.Big.G k n hn' X' F' φ' hM t p w nIc nIT cs cb λb) (suc i))
               (gs : (HT.Sp.AtD.AtL.AtB.P.Sml.G k n hn' X' F' φ' hM t p w nIc nIT cs cb λb) (suc i))
               (hr : (HT.Sp.AtD.AtL.AtB.W.ET.TX.R1 k n hn' X' F' φ' hM t p w nIc nIT cs cb λb) (suc i) gb gs)
               (μ : Σ ((HT.Sp.AtD.AtL.AtB.P.Sml.P k n hn' X' F' φ' hM t p w nIc nIT cs cb λb) (suc i) gs)
                      ((HT.Sp.AtD.AtL.AtB.W.ET.TX.Tops k n hn' X' F' φ' hM t p w nIc nIT cs cb λb) (suc i) gb gs hr))
             → R.Sp.AtD.AtL.AtB.CohX k n hn' X' F' φ' hM t p w nIc nIT cs cb λb i gb gs hr μ
        cohX i gb gs hr μ =
          cohT ((HT.Sp.AtD.AtL.AtB.W.ET.TX.E k n hn' X' F' φ' hM t p w nIc nIT cs cb λb) (suc i) gb gs hr)
               (CPX.E (suc i) gb gs hr) (eqE (suc i) gb gs hr)
               ((HT.Sp.AtD.AtL.AtB.W.ET.TX.E k n hn' X' F' φ' hM t p w nIc nIT cs cb λb) i ((HT.Sp.AtD.AtL.AtB.W.Big.pr k n hn' X' F' φ' hM t p w nIc nIT cs cb λb) i gb) ((HT.Sp.AtD.AtL.AtB.P.Sml.pr k n hn' X' F' φ' hM t p w nIc nIT cs cb λb) i gs) (fst hr))
               (CPX.E i ((HT.Sp.AtD.AtL.AtB.W.Big.pr k n hn' X' F' φ' hM t p w nIc nIT cs cb λb) i gb) ((HT.Sp.AtD.AtL.AtB.P.Sml.pr k n hn' X' F' φ' hM t p w nIc nIT cs cb λb) i gs) (fst hr)) (eqE i ((HT.Sp.AtD.AtL.AtB.W.Big.pr k n hn' X' F' φ' hM t p w nIc nIT cs cb λb) i gb) ((HT.Sp.AtD.AtL.AtB.P.Sml.pr k n hn' X' F' φ' hM t p w nIc nIT cs cb λb) i gs) (fst hr))
               fst (λ s τ → fst τ) μ refl
               (cohC i gb gs hr μ)
