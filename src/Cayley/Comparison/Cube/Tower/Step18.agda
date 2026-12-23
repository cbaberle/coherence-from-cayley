{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- The naturality relation along c → T′ at the cube's points, and its step
-- from one level to the next.
--
--   relCᵒ, relCᵒ-step   Tower.Step15's relC and relC-step behind an
--            opaque wrapper: two relocated relations then compare by
--            their arguments, never through the transport along the
--            lifting path;
--   xT, rT   the c-partner at the HX square's c-point and the c → T′
--            relation (SecondPeel.BigConeGlue's Inv₂-rel at
--            SecondPeel.BigConeTower's inv2), with types restated at a
--            VARIABLE level: xT's index in εX's spelling (the peel's ε
--            endpoint), rT's T′-end as Tower.Step15's T'p.  Instantiated at
--            a successor level, they carry these spellings without a
--            comparison there;
--   eCTᵒ     the c → T′ edge at the cube's point, its c-end moved along εX
--            to the canonical c-partner at λ″, with relCᵒ, xT and rT;
--   eCTᵒ-step  its first component one level up is the edge at the
--            projections, given Tower.Step15's CohX;
--   eCTᵒ-stepC  the same, with CohX from Tower.Step16.cohX.
------------------------------------------------------------------------

module Cayley.Comparison.Cube.Tower.Step18 where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences using (ap-∘)
open import Cayley.Instances.SemiSimplicialTypes using (_<_ ; fzero ; Δ₊)
open import Cayley.Comparison.CayleySide.TruncatedData using (Ob)
open import Cayley.Correctness.Translation.Words using (ℕᵉ ; suc)
open import Cayley.Correctness.Translation.Levels using (Γₖ ; Aₖ)
import Cayley.Comparison.CayleySide.TruncatedTypes as SL
import Cayley.Recursion.Step as RCo
import Cayley.Comparison.Assembly.ConePeeling as ConePeeling
import Cayley.Comparison.Assembly.ConeGraphs as ConeGraphs
import Cayley.Comparison.Naturality.SecondPeel.BigConeGlue as Gl
import Cayley.Comparison.Naturality.SecondPeel.BigConeTower as HT
import Cayley.Comparison.Cube.Tower.Step15 as R
import Cayley.Comparison.Cube.Tower.Step16 as RC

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

      ------------------------------------------------------------------
      -- relC, opaque.

      opaque
        relCᵒ : (i : ℕᵉ) (gb : (Gl.Sp.AtD.AtL.XC.T.Bb.G k n hn' X' F' φ' hM t p w nIc nIT) i) (R : R.Sp.AtD.AtL.XC-C k n hn' X' F' φ' hM t p w nIc nIT i → Set)
                {a₁ a₂ : (Gl.Sp.AtD.AtL.XC.T.Tb.Pc k n hn' X' F' φ' hM t p w nIc nIT) i gb} (pa : a₁ ≡ a₂) (x : (Gl.Sp.AtD.AtL.XC.PartB k n hn' X' F' φ' hM t p w nIc nIT) i gb a₁)
              → R (fst x) → R (fst ((Gl.Sp.AtD.AtL.XC.canB k n hn' X' F' φ' hM t p w nIc nIT) i gb a₂))
        relCᵒ = R.Sp.AtD.AtL.relC k n hn' X' F' φ' hM t p w nIc nIT

        relCᵒ-step : (i : ℕᵉ) (gb : (Gl.Sp.AtD.AtL.XC.T.Bb.G k n hn' X' F' φ' hM t p w nIc nIT) (suc i)) (R₀ : R.Sp.AtD.AtL.XC-C k n hn' X' F' φ' hM t p w nIc nIT i → Set)
                     (S : (γ : R.Sp.AtD.AtL.XC-C k n hn' X' F' φ' hM t p w nIc nIT i) → R.Sp.AtD.AtL.XC-T k n hn' X' F' φ' hM t p w nIc nIT i γ → R₀ γ → Set)
                     {a₁ a₂ : (Gl.Sp.AtD.AtL.XC.T.Tb.Pc k n hn' X' F' φ' hM t p w nIc nIT) (suc i) gb} (pa : a₁ ≡ a₂) (x : (Gl.Sp.AtD.AtL.XC.PartB k n hn' X' F' φ' hM t p w nIc nIT) (suc i) gb a₁)
                     (pa₀ : fst a₁ ≡ fst a₂) (e : ap fst pa ≡ pa₀)
                     (r : Σ (R₀ (fst (fst x))) (S (fst (fst x)) (snd (fst x))))
                   → fst (relCᵒ (suc i) gb (λ γ → Σ (R₀ (fst γ)) (S (fst γ) (snd γ))) pa x r)
                     ≡ relCᵒ i ((Gl.Sp.AtD.AtL.XC.T.Bb.pr k n hn' X' F' φ' hM t p w nIc nIT) i gb) R₀ pa₀ (fst (fst x) , fst (snd x)) (fst r)
        relCᵒ-step = R.Sp.AtD.AtL.relC-step k n hn' X' F' φ' hM t p w nIc nIT

      module AtB (cs : (π : A.Sm.AtTop.T⊤.Pc t p k (A.Sm.B⊤.pr k A.Sm.g⊤)) → isContr (A.Sm.AtTop.T⊤.Rest t p k A.Sm.g⊤ π))
                 (cb : (π : A.Bg.AtTop.T⊤.Pc (Gl.Sp.AtD.AtL.t' k n hn' X' F' φ' hM t p w nIc nIT)
                                             (Gl.Sp.AtD.AtL.p' k n hn' X' F' φ' hM t p w nIc nIT)
                                             (suc k) (A.Bg.B⊤.pr (suc k) A.Bg.g⊤))
                       → isContr (A.Bg.AtTop.T⊤.Rest (Gl.Sp.AtD.AtL.t' k n hn' X' F' φ' hM t p w nIc nIT)
                                                     (Gl.Sp.AtD.AtL.p' k n hn' X' F' φ' hM t p w nIc nIT) (suc k) A.Bg.g⊤ π))
                 (λb : A.Bg.TS.Pc (suc k) A.Bg.gs) where

        ------------------------------------------------------------------
        -- The c-partner and the c → T′ relation at the cube's point, with
        -- types restated at a variable level j.

        xT : (j : ℕᵉ) (g : A.Bg.B⊤.G (suc j)) (gU : A.Bg.BS.G j) (λU : A.Bg.TS.Pc j gU) (gC : A.Sm.B⊤.G (suc j)) (gL : A.Sm.BS.G j)
             (μ : R.Sp.AtD.AtL.AtB.Tops k n hn' X' F' φ' hM t p w nIc nIT cs cb λb j g gU λU gC gL)
           → (Gl.Sp.AtD.AtL.XC.PartB k n hn' X' F' φ' hM t p w nIc nIT) j (A.Sm.B⊤.pr j gC)
               ((Gl.Sp.AtD.AtL.Cpt k n hn' X' F' φ' hM t p w nIc nIT) j (A.Sm.B⊤.pr j gC) gU gL λU (fst (fst ((HT.Sp.AtD.AtL.AtB.W.ET.TX.E k n hn' X' F' φ' hM t p w nIc nIT cs cb λb) j ((HT.Sp.AtD.AtL.AtB.bOf k n hn' X' F' φ' hM t p w nIc nIT cs cb λb) j g gU λU) ((HT.Sp.AtD.AtL.AtB.sOf k n hn' X' F' φ' hM t p w nIc nIT cs cb λb) j gC gL gU λU) ((HT.Sp.AtD.AtL.AtB.hx k n hn' X' F' φ' hM t p w nIc nIT cs cb λb) j g gU λU gC gL)) (inv ((HT.Sp.AtD.AtL.AtB.W.ET.TX.E k n hn' X' F' φ' hM t p w nIc nIT cs cb λb) j ((HT.Sp.AtD.AtL.AtB.bOf k n hn' X' F' φ' hM t p w nIc nIT cs cb λb) j g gU λU) ((HT.Sp.AtD.AtL.AtB.sOf k n hn' X' F' φ' hM t p w nIc nIT cs cb λb) j gC gL gU λU) ((HT.Sp.AtD.AtL.AtB.hx k n hn' X' F' φ' hM t p w nIc nIT cs cb λb) j g gU λU gC gL)) μ))))
        xT j g gU λU gC gL μ =
          fst ((Gl.Sp.AtD.AtL.XC.T.invN k n hn' X' F' φ' hM t p w nIc nIT) j (A.Sm.B⊤.pr j gC) gL
                 ((Gl.Sp.AtD.AtL.Cpt k n hn' X' F' φ' hM t p w nIc nIT) j (A.Sm.B⊤.pr j gC) gU gL λU
                    ((HT.Sp.AtD.AtL.AtB.σOf k n hn' X' F' φ' hM t p w nIc nIT cs cb λb) j g gU λU gC gL (R.Sp.AtD.AtL.AtB.πX k n hn' X' F' φ' hM t p w nIc nIT cs cb λb j g gU λU gC gL μ))))

        rT : (j : ℕᵉ) (g : A.Bg.B⊤.G (suc j)) (gU : A.Bg.BS.G j) (λU : A.Bg.TS.Pc j gU) (gC : A.Sm.B⊤.G (suc j)) (gL : A.Sm.BS.G j)
             (μ : R.Sp.AtD.AtL.AtB.Tops k n hn' X' F' φ' hM t p w nIc nIT cs cb λb j g gU λU gC gL)
           → (Gl.Sp.AtD.AtL.JE.R.N.⟦_⟧Cᴺ k n hn' X' F' φ' hM t p w nIc nIT) (Γₖ j) (fst (xT j g gU λU gC gL μ)) (R.Sp.AtD.AtL.AtB.T'p k n hn' X' F' φ' hM t p w nIc nIT cs cb λb j g gU λU gC gL μ)
        rT j g gU λU gC gL μ =
          (Gl.Sp.AtD.AtL.Inv₂-rel k n hn' X' F' φ' hM t p w nIc nIT) j (A.Bg.B⊤.pr j g) gU (A.Sm.B⊤.pr j gC) gL λU (R.Sp.AtD.AtL.AtB.πX k n hn' X' F' φ' hM t p w nIc nIT cs cb λb j g gU λU gC gL μ)
            ((HT.Sp.AtD.AtL.AtB.σOf k n hn' X' F' φ' hM t p w nIc nIT cs cb λb) j g gU λU gC gL (R.Sp.AtD.AtL.AtB.πX k n hn' X' F' φ' hM t p w nIc nIT cs cb λb j g gU λU gC gL μ))
            ((HT.Sp.AtD.AtL.AtB.inv2 k n hn' X' F' φ' hM t p w nIc nIT cs cb λb) j g gU λU gC gL (R.Sp.AtD.AtL.AtB.πX k n hn' X' F' φ' hM t p w nIc nIT cs cb λb j g gU λU gC gL μ))

        -- The c → T′ edge, its c-end moved to the canonical partner.
        eCTᵒ : (j : ℕᵉ) (g : A.Bg.B⊤.G (suc j)) (gU : A.Bg.BS.G j) (λU : A.Bg.TS.Pc j gU) (gC : A.Sm.B⊤.G (suc j)) (gL : A.Sm.BS.G j)
               (μ : R.Sp.AtD.AtL.AtB.Tops k n hn' X' F' φ' hM t p w nIc nIT cs cb λb j g gU λU gC gL)
             → (Gl.Sp.AtD.AtL.JE.R.N.⟦_⟧Cᴺ k n hn' X' F' φ' hM t p w nIc nIT) (Γₖ j)
                 (fst ((Gl.Sp.AtD.AtL.XC.canB k n hn' X' F' φ' hM t p w nIc nIT) j (A.Sm.B⊤.pr j gC) ((Gl.Sp.AtD.AtL.Cpt k n hn' X' F' φ' hM t p w nIc nIT) j (A.Sm.B⊤.pr j gC) gU gL λU (fst μ))))
                 (R.Sp.AtD.AtL.AtB.T'p k n hn' X' F' φ' hM t p w nIc nIT cs cb λb j g gU λU gC gL μ)
        eCTᵒ j g gU λU gC gL μ =
          relCᵒ j (A.Sm.B⊤.pr j gC) (λ γ → (Gl.Sp.AtD.AtL.JE.R.N.⟦_⟧Cᴺ k n hn' X' F' φ' hM t p w nIc nIT) (Γₖ j) γ (R.Sp.AtD.AtL.AtB.T'p k n hn' X' F' φ' hM t p w nIc nIT cs cb λb j g gU λU gC gL μ))
            (ap ((Gl.Sp.AtD.AtL.Cpt k n hn' X' F' φ' hM t p w nIc nIT) j (A.Sm.B⊤.pr j gC) gU gL λU)
                (R.Sp.AtD.AtL.AtB.εX k n hn' X' F' φ' hM t p w nIc nIT cs cb λb j ((HT.Sp.AtD.AtL.AtB.bOf k n hn' X' F' φ' hM t p w nIc nIT cs cb λb) j g gU λU) ((HT.Sp.AtD.AtL.AtB.sOf k n hn' X' F' φ' hM t p w nIc nIT cs cb λb) j gC gL gU λU) ((HT.Sp.AtD.AtL.AtB.hx k n hn' X' F' φ' hM t p w nIc nIT cs cb λb) j g gU λU gC gL) μ))
            (xT j g gU λU gC gL μ) (rT j g gU λU gC gL μ)

        ------------------------------------------------------------------
        -- One level up (unfolding Inv₂-rel's block: InvStep₂'s pair).

        opaque
          unfolding Gl.Sp.AtD.AtL.Inv₂-rel

          eCTᵒ-step : (i : ℕᵉ) (g : A.Bg.B⊤.G (suc (suc i))) (gU : A.Bg.BS.G (suc i)) (λU : A.Bg.TS.Pc (suc i) gU) (gC : A.Sm.B⊤.G (suc (suc i))) (gL : A.Sm.BS.G (suc i))
                      (μ : R.Sp.AtD.AtL.AtB.Tops k n hn' X' F' φ' hM t p w nIc nIT cs cb λb (suc i) g gU λU gC gL)
                    → R.Sp.AtD.AtL.AtB.CohX k n hn' X' F' φ' hM t p w nIc nIT cs cb λb i ((HT.Sp.AtD.AtL.AtB.bOf k n hn' X' F' φ' hM t p w nIc nIT cs cb λb) (suc i) g gU λU) ((HT.Sp.AtD.AtL.AtB.sOf k n hn' X' F' φ' hM t p w nIc nIT cs cb λb) (suc i) gC gL gU λU)
                                     ((HT.Sp.AtD.AtL.AtB.hx k n hn' X' F' φ' hM t p w nIc nIT cs cb λb) (suc i) g gU λU gC gL) μ
                    → fst (eCTᵒ (suc i) g gU λU gC gL μ)
                      ≡ eCTᵒ i (A.Bg.B⊤.pr (suc i) g) (A.Bg.BS.pr i gU) (fst λU) (A.Sm.B⊤.pr (suc i) gC) (A.Sm.BS.pr i gL) (fst (fst μ) , fst (snd μ))
          eCTᵒ-step i g gU λU gC gL μ cohX =
            relCᵒ-step i (A.Sm.B⊤.pr (suc i) gC)
              (λ γ → (Gl.Sp.AtD.AtL.JE.R.N.⟦_⟧Cᴺ k n hn' X' F' φ' hM t p w nIc nIT) (Γₖ i) γ (R.Sp.AtD.AtL.AtB.T'p k n hn' X' F' φ' hM t p w nIc nIT cs cb λb i (A.Bg.B⊤.pr (suc i) g) (A.Bg.BS.pr i gU) (fst λU) (A.Sm.B⊤.pr (suc i) gC) (A.Sm.BS.pr i gL) (fst (fst μ) , fst (snd μ))))
              (λ γ a r → (Gl.Sp.AtD.AtL.JE.R.N.⟦_⟧Tᴺ k n hn' X' F' φ' hM t p w nIc nIT) (Aₖ i) r a (snd (R.Sp.AtD.AtL.AtB.T'p k n hn' X' F' φ' hM t p w nIc nIT cs cb λb (suc i) g gU λU gC gL μ)))
              (ap ((Gl.Sp.AtD.AtL.Cpt k n hn' X' F' φ' hM t p w nIc nIT) (suc i) (A.Sm.B⊤.pr (suc i) gC) gU gL λU) (R.Sp.AtD.AtL.AtB.εX k n hn' X' F' φ' hM t p w nIc nIT cs cb λb (suc i) ((HT.Sp.AtD.AtL.AtB.bOf k n hn' X' F' φ' hM t p w nIc nIT cs cb λb) (suc i) g gU λU) ((HT.Sp.AtD.AtL.AtB.sOf k n hn' X' F' φ' hM t p w nIc nIT cs cb λb) (suc i) gC gL gU λU) ((HT.Sp.AtD.AtL.AtB.hx k n hn' X' F' φ' hM t p w nIc nIT cs cb λb) (suc i) g gU λU gC gL) μ))
              (xT (suc i) g gU λU gC gL μ)
              (ap ((Gl.Sp.AtD.AtL.Cpt k n hn' X' F' φ' hM t p w nIc nIT) i (A.Sm.B⊤.pr i (A.Sm.B⊤.pr (suc i) gC)) (A.Bg.BS.pr i gU) (A.Sm.BS.pr i gL) (fst λU)) (R.Sp.AtD.AtL.AtB.εX k n hn' X' F' φ' hM t p w nIc nIT cs cb λb i ((HT.Sp.AtD.AtL.AtB.bOf k n hn' X' F' φ' hM t p w nIc nIT cs cb λb) i (A.Bg.B⊤.pr (suc i) g) (A.Bg.BS.pr i gU) (fst λU)) ((HT.Sp.AtD.AtL.AtB.sOf k n hn' X' F' φ' hM t p w nIc nIT cs cb λb) i (A.Sm.B⊤.pr (suc i) gC) (A.Sm.BS.pr i gL) (A.Bg.BS.pr i gU) (fst λU)) ((HT.Sp.AtD.AtL.AtB.hx k n hn' X' F' φ' hM t p w nIc nIT cs cb λb) i (A.Bg.B⊤.pr (suc i) g) (A.Bg.BS.pr i gU) (fst λU) (A.Sm.B⊤.pr (suc i) gC) (A.Sm.BS.pr i gL)) (fst (fst μ) , fst (snd μ))))
              ( sym (ap-∘ ((Gl.Sp.AtD.AtL.Cpt k n hn' X' F' φ' hM t p w nIc nIT) (suc i) (A.Sm.B⊤.pr (suc i) gC) gU gL λU) fst (R.Sp.AtD.AtL.AtB.εX k n hn' X' F' φ' hM t p w nIc nIT cs cb λb (suc i) ((HT.Sp.AtD.AtL.AtB.bOf k n hn' X' F' φ' hM t p w nIc nIT cs cb λb) (suc i) g gU λU) ((HT.Sp.AtD.AtL.AtB.sOf k n hn' X' F' φ' hM t p w nIc nIT cs cb λb) (suc i) gC gL gU λU) ((HT.Sp.AtD.AtL.AtB.hx k n hn' X' F' φ' hM t p w nIc nIT cs cb λb) (suc i) g gU λU gC gL) μ))
              ∙ ap-∘ fst ((Gl.Sp.AtD.AtL.Cpt k n hn' X' F' φ' hM t p w nIc nIT) i (A.Sm.B⊤.pr i (A.Sm.B⊤.pr (suc i) gC)) (A.Bg.BS.pr i gU) (A.Sm.BS.pr i gL) (fst λU)) (R.Sp.AtD.AtL.AtB.εX k n hn' X' F' φ' hM t p w nIc nIT cs cb λb (suc i) ((HT.Sp.AtD.AtL.AtB.bOf k n hn' X' F' φ' hM t p w nIc nIT cs cb λb) (suc i) g gU λU) ((HT.Sp.AtD.AtL.AtB.sOf k n hn' X' F' φ' hM t p w nIc nIT cs cb λb) (suc i) gC gL gU λU) ((HT.Sp.AtD.AtL.AtB.hx k n hn' X' F' φ' hM t p w nIc nIT cs cb λb) (suc i) g gU λU gC gL) μ)
              ∙ ap (ap ((Gl.Sp.AtD.AtL.Cpt k n hn' X' F' φ' hM t p w nIc nIT) i (A.Sm.B⊤.pr i (A.Sm.B⊤.pr (suc i) gC)) (A.Bg.BS.pr i gU) (A.Sm.BS.pr i gL) (fst λU))) cohX)
              (rT (suc i) g gU λU gC gL μ)

        -- The step, with the ε-coherence proved.
        eCTᵒ-stepC : (i : ℕᵉ) (g : A.Bg.B⊤.G (suc (suc i))) (gU : A.Bg.BS.G (suc i)) (λU : A.Bg.TS.Pc (suc i) gU)
                     (gC : A.Sm.B⊤.G (suc (suc i))) (gL : A.Sm.BS.G (suc i))
                     (μ : R.Sp.AtD.AtL.AtB.Tops k n hn' X' F' φ' hM t p w nIc nIT cs cb λb (suc i) g gU λU gC gL)
                   → fst (eCTᵒ (suc i) g gU λU gC gL μ)
                     ≡ eCTᵒ i (A.Bg.B⊤.pr (suc i) g) (A.Bg.BS.pr i gU) (fst λU) (A.Sm.B⊤.pr (suc i) gC) (A.Sm.BS.pr i gL) (fst (fst μ) , fst (snd μ))
        eCTᵒ-stepC i g gU λU gC gL μ =
          eCTᵒ-step i g gU λU gC gL μ
            (RC.Sp.AtD.AtL.AtB.cohX k n hn' X' F' φ' hM t p w nIc nIT cs cb λb i ((HT.Sp.AtD.AtL.AtB.bOf k n hn' X' F' φ' hM t p w nIc nIT cs cb λb) (suc i) g gU λU) ((HT.Sp.AtD.AtL.AtB.sOf k n hn' X' F' φ' hM t p w nIc nIT cs cb λb) (suc i) gC gL gU λU)
                                    ((HT.Sp.AtD.AtL.AtB.hx k n hn' X' F' φ' hM t p w nIc nIT cs cb λb) (suc i) g gU λU gC gL) μ)
