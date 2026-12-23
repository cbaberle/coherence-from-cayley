{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- For the face (L, c, T′), the level step of the (L, c) edge agrees with the
-- level step of its normal form.
--
-- This is Step06's statement Two′T, proved by path induction on the
-- relocation (Step02.NF2.two).  It is checked with --lossy-unification,
-- without which the same proof takes minutes.
--
--   Two′ : LcStep′ ∙ LcNF′ (level i)
--            ≡ ap fst (LcNF′ (level suc i)) ∙ NFStep′
------------------------------------------------------------------------

module Cayley.Comparison.Cube.GivenWedges.Step07 where

open import Cayley.Foundations.Prelude
open import Cayley.Instances.SemiSimplicialTypes using (_<_ ; fzero ; Δ₊)
open import Cayley.Comparison.CayleySide.TruncatedData using (Ob)
open import Cayley.Correctness.Translation.Words using (ℕᵉ ; suc)
import Cayley.Comparison.CayleySide.TruncatedTypes as SL
import Cayley.Recursion.Step as RCo
import Cayley.Comparison.Assembly.ConePeeling as ConePeeling
import Cayley.Comparison.Assembly.ConeGraphs as ConeGraphs
import Cayley.Comparison.Naturality.SecondPeel.BigConeGlue as GlH
import Cayley.Comparison.Naturality.SecondPeel.BigConeTower as HT
import Cayley.Comparison.Cube.Tower.Step15 as R
import Cayley.Comparison.Cube.Tower.Step18 as R2E
import Cayley.Comparison.Cube.Tower.Step16 as RC
import Cayley.Comparison.Cube.GivenWedges.Step05 as KK9
import Cayley.Comparison.Cube.GivenWedges.Step02 as KK11
import Cayley.Comparison.Cube.GivenWedges.Step06 as KK13

module Sp (k : ℕᵉ) where

  open ConePeeling k using (M)

  module AtD (n : ℕ) (hn' : suc M < n) (X' : Ob (suc M) → Set)
    (F' : (a b : Ob (suc M)) → SL.Δ≤ (suc M) a b → RCo.Fam (Ob (suc M)) (λ a _ → X' a) a b)
    (φ' : (a b c : Ob (suc M)) (g : SL.Δ≤ (suc M) b c) (f : SL.Δ≤ (suc M) a b)
        → F' a c (SL.Δ≤-comp (suc M) a b c g f)
        ≡ RCo.famcomp (Ob (suc M)) (λ a _ → X' a) a b c (F' b c g) (F' a b f))
    (hM : M < suc M) where

    module AtL (t : (R2E.Sp.AtD.A.Sm.Ftop k n hn' X' F' φ' hM)) (p : (R2E.Sp.AtD.A.Sm.φtop k n hn' X' F' φ' hM) t) (w : (θ : Δ₊ (suc M) n) → Σ (X' fzero) ((R2E.Sp.AtD.A.Qθ k n hn' X' F' φ' hM) θ t))
               (nIc : (a : Ob (suc M)) → ConeGraphs.Gr M n a fzero → ⊥) (nIT : (a : Ob (suc (suc M))) → ConeGraphs.Gr (suc M) n a fzero → ⊥) where

      module AtB (cs : (π : (R2E.Sp.AtD.A.Sm.AtTop.T⊤.Pc k n hn' X' F' φ' hM) t p k ((R2E.Sp.AtD.A.Sm.B⊤.pr k n hn' X' F' φ' hM) k (R2E.Sp.AtD.A.Sm.g⊤ k n hn' X' F' φ' hM))) → isContr ((R2E.Sp.AtD.A.Sm.AtTop.T⊤.Rest k n hn' X' F' φ' hM) t p k (R2E.Sp.AtD.A.Sm.g⊤ k n hn' X' F' φ' hM) π))
                 (cb : (π : (R2E.Sp.AtD.A.Bg.AtTop.T⊤.Pc k n hn' X' F' φ' hM) (GlH.Sp.AtD.AtL.t' k n hn' X' F' φ' hM t p w nIc nIT)
                                             (GlH.Sp.AtD.AtL.p' k n hn' X' F' φ' hM t p w nIc nIT)
                                             (suc k) ((R2E.Sp.AtD.A.Bg.B⊤.pr k n hn' X' F' φ' hM) (suc k) (R2E.Sp.AtD.A.Bg.g⊤ k n hn' X' F' φ' hM)))
                       → isContr ((R2E.Sp.AtD.A.Bg.AtTop.T⊤.Rest k n hn' X' F' φ' hM) (GlH.Sp.AtD.AtL.t' k n hn' X' F' φ' hM t p w nIc nIT)
                                                     (GlH.Sp.AtD.AtL.p' k n hn' X' F' φ' hM t p w nIc nIT) (suc k) (R2E.Sp.AtD.A.Bg.g⊤ k n hn' X' F' φ' hM) π))
                 (λb : (R2E.Sp.AtD.A.Bg.TS.Pc k n hn' X' F' φ' hM) (suc k) (R2E.Sp.AtD.A.Bg.gs k n hn' X' F' φ' hM)) where

        opaque
          unfolding KK13.Sp.AtD.AtL.AtB.Two′T KK9.Sp.AtD.AtL.AtB.LcStep′T KK9.Sp.AtD.AtL.AtB.LcStep′

          Two′ : (i : ℕᵉ) (g : (R2E.Sp.AtD.A.Bg.B⊤.G k n hn' X' F' φ' hM) (suc (suc i))) (gU : (R2E.Sp.AtD.A.Bg.BS.G k n hn' X' F' φ' hM) (suc i)) (λU : (R2E.Sp.AtD.A.Bg.TS.Pc k n hn' X' F' φ' hM) (suc i) gU) (gC : (R2E.Sp.AtD.A.Sm.B⊤.G k n hn' X' F' φ' hM) (suc (suc i))) (gL : (R2E.Sp.AtD.A.Sm.BS.G k n hn' X' F' φ' hM) (suc i)) (μ : (R.Sp.AtD.AtL.AtB.Tops k n hn' X' F' φ' hM t p w nIc nIT cs cb λb) (suc i) g gU λU gC gL) → (KK13.Sp.AtD.AtL.AtB.Two′T k n hn' X' F' φ' hM t p w nIc nIT cs cb λb) i g gU λU gC gL μ
          Two′ i g gU λU gC gL μ =
            KK11.NF2.two fst (fst μ) fst
              (λ σ ε → ((KK13.Sp.AtD.AtL.AtB.EH k n hn' X' F' φ' hM t p w nIc nIT cs cb λb) (suc i) gC gU gL λU (fst μ) σ ε)) (λ σ₀ ε₀ → ((KK13.Sp.AtD.AtL.AtB.EH k n hn' X' F' φ' hM t p w nIc nIT cs cb λb) i ((R2E.Sp.AtD.A.Sm.B⊤.pr k n hn' X' F' φ' hM) (suc i) gC) ((R2E.Sp.AtD.A.Bg.BS.pr k n hn' X' F' φ' hM) i gU) ((R2E.Sp.AtD.A.Sm.BS.pr k n hn' X' F' φ' hM) i gL) (fst λU) (fst (fst μ)) σ₀ ε₀))
              (λ σ ε → (KK13.Sp.AtD.AtL.AtB.NFJ′ k n hn' X' F' φ' hM t p w nIc nIT cs cb λb) (suc i) gC gU gL λU (fst μ) σ ε) refl
              (λ σ₀ ε₀ → (KK13.Sp.AtD.AtL.AtB.NFJ′ k n hn' X' F' φ' hM t p w nIc nIT cs cb λb) i ((R2E.Sp.AtD.A.Sm.B⊤.pr k n hn' X' F' φ' hM) (suc i) gC) ((R2E.Sp.AtD.A.Bg.BS.pr k n hn' X' F' φ' hM) i gU) ((R2E.Sp.AtD.A.Sm.BS.pr k n hn' X' F' φ' hM) i gL) (fst λU) (fst (fst μ)) σ₀ ε₀) refl
              ((KK13.Sp.AtD.AtL.AtB.StepV′ k n hn' X' F' φ' hM t p w nIc nIT cs cb λb) i g gU λU gC gL μ)
              ((HT.Sp.AtD.AtL.AtB.σOf k n hn' X' F' φ' hM t p w nIc nIT cs cb λb) (suc i) g gU λU gC gL ((R.Sp.AtD.AtL.AtB.πX k n hn' X' F' φ' hM t p w nIc nIT cs cb λb) (suc i) g gU λU gC gL μ)) ((R.Sp.AtD.AtL.AtB.εX k n hn' X' F' φ' hM t p w nIc nIT cs cb λb) (suc i) ((HT.Sp.AtD.AtL.AtB.bOf k n hn' X' F' φ' hM t p w nIc nIT cs cb λb) (suc i) g gU λU) ((HT.Sp.AtD.AtL.AtB.sOf k n hn' X' F' φ' hM t p w nIc nIT cs cb λb) (suc i) gC gL gU λU) ((HT.Sp.AtD.AtL.AtB.hx k n hn' X' F' φ' hM t p w nIc nIT cs cb λb) (suc i) g gU λU gC gL) μ) ((R.Sp.AtD.AtL.AtB.εX k n hn' X' F' φ' hM t p w nIc nIT cs cb λb) i ((HT.Sp.AtD.AtL.AtB.bOf k n hn' X' F' φ' hM t p w nIc nIT cs cb λb) i ((R2E.Sp.AtD.A.Bg.B⊤.pr k n hn' X' F' φ' hM) (suc i) g) ((R2E.Sp.AtD.A.Bg.BS.pr k n hn' X' F' φ' hM) i gU) (fst λU)) ((HT.Sp.AtD.AtL.AtB.sOf k n hn' X' F' φ' hM t p w nIc nIT cs cb λb) i ((R2E.Sp.AtD.A.Sm.B⊤.pr k n hn' X' F' φ' hM) (suc i) gC) ((R2E.Sp.AtD.A.Sm.BS.pr k n hn' X' F' φ' hM) i gL) ((R2E.Sp.AtD.A.Bg.BS.pr k n hn' X' F' φ' hM) i gU) (fst λU)) ((HT.Sp.AtD.AtL.AtB.hx k n hn' X' F' φ' hM t p w nIc nIT cs cb λb) i ((R2E.Sp.AtD.A.Bg.B⊤.pr k n hn' X' F' φ' hM) (suc i) g) ((R2E.Sp.AtD.A.Bg.BS.pr k n hn' X' F' φ' hM) i gU) (fst λU) ((R2E.Sp.AtD.A.Sm.B⊤.pr k n hn' X' F' φ' hM) (suc i) gC) ((R2E.Sp.AtD.A.Sm.BS.pr k n hn' X' F' φ' hM) i gL)) (fst (fst μ) , fst (snd μ))) ((RC.Sp.AtD.AtL.AtB.cohX k n hn' X' F' φ' hM t p w nIc nIT cs cb λb) i ((HT.Sp.AtD.AtL.AtB.bOf k n hn' X' F' φ' hM t p w nIc nIT cs cb λb) (suc i) g gU λU) ((HT.Sp.AtD.AtL.AtB.sOf k n hn' X' F' φ' hM t p w nIc nIT cs cb λb) (suc i) gC gL gU λU) ((HT.Sp.AtD.AtL.AtB.hx k n hn' X' F' φ' hM t p w nIc nIT cs cb λb) (suc i) g gU λU gC gL) μ)
