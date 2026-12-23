{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- A relation at the point of the small cone that the big cone's square
-- supplies can be moved to the point that the cube uses, compatibly with the
-- levels.
--
-- The square is (L, c, U′, T′) of SecondPeel.BigConeGlue (the HX side); its
-- point of c is obtained through the peel of the big cone, and agrees with
-- the cube's only up to the counit of that equivalence.
--
-- At the cube's points the square's c-point σOf π
-- (SecondPeel.BigConeTower.AtB) is the cube's small point λ″ only up to ε of
-- the big cone's peel E, where π = inv E μ and μ = (λ″, τ).  The c → T′ edge
-- (Inv₂-rel of SecondPeel.BigConeGlue at SecondPeel.BigConeTower's inv2) is
-- moved to the canonical c-partner at λ″:
--
--   relocC, relC     XC's big partner moved along any path of c-points
--                    to the canonical one (XC.LB.liftP), and a relation
--                    on c's ∫-points carried along (XC.relRB);
--   relocC-step, relC-step   one level up, the projection of the
--                    relocation is the relocation, given that the base
--                    paths project (XC.LB.unique, as TowerX.bigP-step);
--   εX, CohX         the c-point path ap fst (ε'ᵒ (TX.E i) μ), and its level
--                    coherence as a statement (proved in Step16);
--   Tops, πX, T'p    the cube's level-i points (λ″, τ), the big point inv
--                    (TX.E i) μ, and its T′-partner
--                    (SecondPeel.BigConeGlue's).
------------------------------------------------------------------------

module Cayley.Comparison.Cube.Tower.Step15 where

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
open import Cayley.Comparison.Naturality.TopParts.CounitCoherence using (ε'ᵒ)
import Cayley.Comparison.Naturality.SecondPeel.BigConeGlue as Gl
import Cayley.Comparison.Naturality.SecondPeel.BigConeTower as HT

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
      -- XC's names (SecondPeel.BigConeGlue's copy).

      XC-C : ℕᵉ → Set
      XC-C i = Gl.Sp.AtD.AtL.XC.T.Mb.I∫.⟦_⟧C k n hn' X' F' φ' hM t p w nIc nIT (Γₖ i)

      XC-T : (i : ℕᵉ) → XC-C i → Set
      XC-T i γ = Gl.Sp.AtD.AtL.XC.T.Mb.I∫.⟦_⟧T k n hn' X' F' φ' hM t p w nIc nIT (Aₖ i) γ

      ------------------------------------------------------------------
      -- XC's big partner, relocated along a path of points.

      relocC : (i : ℕᵉ) (gb : (Gl.Sp.AtD.AtL.XC.T.Bb.G k n hn' X' F' φ' hM t p w nIc nIT) i) {a₁ a₂ : (Gl.Sp.AtD.AtL.XC.T.Tb.Pc k n hn' X' F' φ' hM t p w nIc nIT) i gb} (pa : a₁ ≡ a₂) (x : (Gl.Sp.AtD.AtL.XC.PartB k n hn' X' F' φ' hM t p w nIc nIT) i gb a₁)
             → _≡_ {A = (Gl.Sp.AtD.AtL.XC.SCB k n hn' X' F' φ' hM t p w nIc nIT) i gb} (a₁ , x) (a₂ , (Gl.Sp.AtD.AtL.XC.canB k n hn' X' F' φ' hM t p w nIc nIT) i gb a₂)
      relocC i gb pa x = Gl.Sp.AtD.AtL.XC.LB.liftP k n hn' X' F' φ' hM t p w nIc nIT i gb pa x ((Gl.Sp.AtD.AtL.XC.canB k n hn' X' F' φ' hM t p w nIc nIT) i gb _)

      relC : (i : ℕᵉ) (gb : (Gl.Sp.AtD.AtL.XC.T.Bb.G k n hn' X' F' φ' hM t p w nIc nIT) i) (R : XC-C i → Set) {a₁ a₂ : (Gl.Sp.AtD.AtL.XC.T.Tb.Pc k n hn' X' F' φ' hM t p w nIc nIT) i gb} (pa : a₁ ≡ a₂) (x : (Gl.Sp.AtD.AtL.XC.PartB k n hn' X' F' φ' hM t p w nIc nIT) i gb a₁)
           → R (fst x) → R (fst ((Gl.Sp.AtD.AtL.XC.canB k n hn' X' F' φ' hM t p w nIc nIT) i gb a₂))
      relC i gb R pa x = Gl.Sp.AtD.AtL.XC.relRB k n hn' X' F' φ' hM t p w nIc nIT i gb R (relocC i gb pa x)

      relocC-step : (i : ℕᵉ) (gb : (Gl.Sp.AtD.AtL.XC.T.Bb.G k n hn' X' F' φ' hM t p w nIc nIT) (suc i)) {a₁ a₂ : (Gl.Sp.AtD.AtL.XC.T.Tb.Pc k n hn' X' F' φ' hM t p w nIc nIT) (suc i) gb} (pa : a₁ ≡ a₂) (x : (Gl.Sp.AtD.AtL.XC.PartB k n hn' X' F' φ' hM t p w nIc nIT) (suc i) gb a₁)
                    (pa₀ : fst a₁ ≡ fst a₂) → ap fst pa ≡ pa₀
                  → ap ((Gl.Sp.AtD.AtL.XC.projB k n hn' X' F' φ' hM t p w nIc nIT) i gb) (relocC (suc i) gb pa x) ≡ relocC i ((Gl.Sp.AtD.AtL.XC.T.Bb.pr k n hn' X' F' φ' hM t p w nIc nIT) i gb) pa₀ (fst (fst x) , fst (snd x))
      relocC-step i gb pa x pa₀ e =
        Gl.Sp.AtD.AtL.XC.LB.unique k n hn' X' F' φ' hM t p w nIc nIT i ((Gl.Sp.AtD.AtL.XC.T.Bb.pr k n hn' X' F' φ' hM t p w nIc nIT) i gb)
          (ap ((Gl.Sp.AtD.AtL.XC.projB k n hn' X' F' φ' hM t p w nIc nIT) i gb) (relocC (suc i) gb pa x)) (relocC i ((Gl.Sp.AtD.AtL.XC.T.Bb.pr k n hn' X' F' φ' hM t p w nIc nIT) i gb) pa₀ (fst (fst x) , fst (snd x)))
          ( sym (ap-∘ ((Gl.Sp.AtD.AtL.XC.projB k n hn' X' F' φ' hM t p w nIc nIT) i gb) fst (relocC (suc i) gb pa x))
          ∙ ap-∘ fst fst (relocC (suc i) gb pa x)
          ∙ ap (ap fst) (Gl.Sp.AtD.AtL.XC.LB.liftP-fst k n hn' X' F' φ' hM t p w nIc nIT (suc i) gb pa x ((Gl.Sp.AtD.AtL.XC.canB k n hn' X' F' φ' hM t p w nIc nIT) (suc i) gb _))
          ∙ e
          ∙ sym (Gl.Sp.AtD.AtL.XC.LB.liftP-fst k n hn' X' F' φ' hM t p w nIc nIT i ((Gl.Sp.AtD.AtL.XC.T.Bb.pr k n hn' X' F' φ' hM t p w nIc nIT) i gb) pa₀
                   (fst (fst x) , fst (snd x)) ((Gl.Sp.AtD.AtL.XC.canB k n hn' X' F' φ' hM t p w nIc nIT) i ((Gl.Sp.AtD.AtL.XC.T.Bb.pr k n hn' X' F' φ' hM t p w nIc nIT) i gb) _)))

      relC-step : (i : ℕᵉ) (gb : (Gl.Sp.AtD.AtL.XC.T.Bb.G k n hn' X' F' φ' hM t p w nIc nIT) (suc i)) (R₀ : XC-C i → Set) (S : (γ : XC-C i) → XC-T i γ → R₀ γ → Set)
                  {a₁ a₂ : (Gl.Sp.AtD.AtL.XC.T.Tb.Pc k n hn' X' F' φ' hM t p w nIc nIT) (suc i) gb} (pa : a₁ ≡ a₂) (x : (Gl.Sp.AtD.AtL.XC.PartB k n hn' X' F' φ' hM t p w nIc nIT) (suc i) gb a₁)
                  (pa₀ : fst a₁ ≡ fst a₂) (e : ap fst pa ≡ pa₀)
                  (r : Σ (R₀ (fst (fst x))) (S (fst (fst x)) (snd (fst x))))
                → fst (relC (suc i) gb (λ γ → Σ (R₀ (fst γ)) (S (fst γ) (snd γ))) pa x r)
                  ≡ relC i ((Gl.Sp.AtD.AtL.XC.T.Bb.pr k n hn' X' F' φ' hM t p w nIc nIT) i gb) R₀ pa₀ (fst (fst x) , fst (snd x)) (fst r)
      relC-step i gb R₀ S pa x pa₀ e r =
          Gl.Sp.AtD.AtL.XC.relRB-step k n hn' X' F' φ' hM t p w nIc nIT i gb R₀ S (relocC (suc i) gb pa x) r
        ∙ ap (λ v → Gl.Sp.AtD.AtL.XC.relRB k n hn' X' F' φ' hM t p w nIc nIT i ((Gl.Sp.AtD.AtL.XC.T.Bb.pr k n hn' X' F' φ' hM t p w nIc nIT) i gb) R₀ v (fst r))
             (relocC-step i gb pa x pa₀ e)

      ------------------------------------------------------------------
      -- At SecondPeel.BigConeTower.AtB's point: the big cone's peel, its ε-path on
      -- c-points with its level coherence, and the relocated c → T′ edge.

      module AtB (cs : (π : A.Sm.AtTop.T⊤.Pc t p k (A.Sm.B⊤.pr k A.Sm.g⊤)) → isContr (A.Sm.AtTop.T⊤.Rest t p k A.Sm.g⊤ π))
                 (cb : (π : A.Bg.AtTop.T⊤.Pc (Gl.Sp.AtD.AtL.t' k n hn' X' F' φ' hM t p w nIc nIT)
                                             (Gl.Sp.AtD.AtL.p' k n hn' X' F' φ' hM t p w nIc nIT)
                                             (suc k) (A.Bg.B⊤.pr (suc k) A.Bg.g⊤))
                       → isContr (A.Bg.AtTop.T⊤.Rest (Gl.Sp.AtD.AtL.t' k n hn' X' F' φ' hM t p w nIc nIT)
                                                     (Gl.Sp.AtD.AtL.p' k n hn' X' F' φ' hM t p w nIc nIT) (suc k) A.Bg.g⊤ π))
                 (λb : A.Bg.TS.Pc (suc k) A.Bg.gs) where

        -- SecondPeel.BigConeTower.AtB's names (its P, W copies).

        -- The peel TX (EvalTail's, through SecondPeel.BigConeTower's W), by name.

        -- ε of the peel on c-points.
        εX : (i : ℕᵉ) (gb : (HT.Sp.AtD.AtL.AtB.W.Big.G k n hn' X' F' φ' hM t p w nIc nIT cs cb λb) i) (gs : (HT.Sp.AtD.AtL.AtB.P.Sml.G k n hn' X' F' φ' hM t p w nIc nIT cs cb λb) i) (h : (HT.Sp.AtD.AtL.AtB.W.ET.TX.R1 k n hn' X' F' φ' hM t p w nIc nIT cs cb λb) i gb gs) (μ : Σ ((HT.Sp.AtD.AtL.AtB.P.Sml.P k n hn' X' F' φ' hM t p w nIc nIT cs cb λb) i gs) ((HT.Sp.AtD.AtL.AtB.W.ET.TX.Tops k n hn' X' F' φ' hM t p w nIc nIT cs cb λb) i gb gs h))
           → fst (fst ((HT.Sp.AtD.AtL.AtB.W.ET.TX.E k n hn' X' F' φ' hM t p w nIc nIT cs cb λb) i gb gs h) (inv ((HT.Sp.AtD.AtL.AtB.W.ET.TX.E k n hn' X' F' φ' hM t p w nIc nIT cs cb λb) i gb gs h) μ)) ≡ fst μ
        εX i gb gs h μ = ap fst (ε'ᵒ ((HT.Sp.AtD.AtL.AtB.W.ET.TX.E k n hn' X' F' φ' hM t p w nIc nIT cs cb λb) i gb gs h) μ)

        -- The level coherence of εX, by name: TowerRel.CohR's statement at
        -- TX.  A hypothesis here: proving it through
        -- TopParts.CounitCoherence.Comp at TX's factors needs Comp's
        -- composite to be TX's E (suc i) by conversion, and that comparison
        -- (like TX's E (suc i) against a second CohPeel copy's) ran past 20
        -- GB.
        CohX : (i : ℕᵉ) (gb : (HT.Sp.AtD.AtL.AtB.W.Big.G k n hn' X' F' φ' hM t p w nIc nIT cs cb λb) (suc i)) (gs : (HT.Sp.AtD.AtL.AtB.P.Sml.G k n hn' X' F' φ' hM t p w nIc nIT cs cb λb) (suc i)) (hr : (HT.Sp.AtD.AtL.AtB.W.ET.TX.R1 k n hn' X' F' φ' hM t p w nIc nIT cs cb λb) (suc i) gb gs)
               (μ : Σ ((HT.Sp.AtD.AtL.AtB.P.Sml.P k n hn' X' F' φ' hM t p w nIc nIT cs cb λb) (suc i) gs) ((HT.Sp.AtD.AtL.AtB.W.ET.TX.Tops k n hn' X' F' φ' hM t p w nIc nIT cs cb λb) (suc i) gb gs hr)) → Set
        CohX i gb gs hr μ = ap fst (εX (suc i) gb gs hr μ) ≡ εX i ((HT.Sp.AtD.AtL.AtB.W.Big.pr k n hn' X' F' φ' hM t p w nIc nIT cs cb λb) i gb) ((HT.Sp.AtD.AtL.AtB.P.Sml.pr k n hn' X' F' φ' hM t p w nIc nIT cs cb λb) i gs) (fst hr) (fst (fst μ) , fst (snd μ))

        -- SecondPeel.BigConeTower's tower and SecondPeel.BigConeGlue's points
        -- and relations.

        -- The cube's points at level i: the small point with TX's top parts,
        -- and the big point through the inverse.
        Tops : (i : ℕᵉ) (g : A.Bg.B⊤.G (suc i)) (gU : A.Bg.BS.G i) (λU : A.Bg.TS.Pc i gU) (gC : A.Sm.B⊤.G (suc i)) (gL : A.Sm.BS.G i) → Set
        Tops i g gU λU gC gL = Σ ((HT.Sp.AtD.AtL.AtB.P.Sml.P k n hn' X' F' φ' hM t p w nIc nIT cs cb λb) i ((HT.Sp.AtD.AtL.AtB.sOf k n hn' X' F' φ' hM t p w nIc nIT cs cb λb) i gC gL gU λU)) ((HT.Sp.AtD.AtL.AtB.W.ET.TX.Tops k n hn' X' F' φ' hM t p w nIc nIT cs cb λb) i ((HT.Sp.AtD.AtL.AtB.bOf k n hn' X' F' φ' hM t p w nIc nIT cs cb λb) i g gU λU) ((HT.Sp.AtD.AtL.AtB.sOf k n hn' X' F' φ' hM t p w nIc nIT cs cb λb) i gC gL gU λU) ((HT.Sp.AtD.AtL.AtB.hx k n hn' X' F' φ' hM t p w nIc nIT cs cb λb) i g gU λU gC gL))

        πX : (i : ℕᵉ) (g : A.Bg.B⊤.G (suc i)) (gU : A.Bg.BS.G i) (λU : A.Bg.TS.Pc i gU) (gC : A.Sm.B⊤.G (suc i)) (gL : A.Sm.BS.G i)
           → Tops i g gU λU gC gL → (HT.Sp.AtD.AtL.AtB.W.Big.P k n hn' X' F' φ' hM t p w nIc nIT cs cb λb) i ((HT.Sp.AtD.AtL.AtB.bOf k n hn' X' F' φ' hM t p w nIc nIT cs cb λb) i g gU λU)
        πX i g gU λU gC gL μ = inv ((HT.Sp.AtD.AtL.AtB.W.ET.TX.E k n hn' X' F' φ' hM t p w nIc nIT cs cb λb) i ((HT.Sp.AtD.AtL.AtB.bOf k n hn' X' F' φ' hM t p w nIc nIT cs cb λb) i g gU λU) ((HT.Sp.AtD.AtL.AtB.sOf k n hn' X' F' φ' hM t p w nIc nIT cs cb λb) i gC gL gU λU) ((HT.Sp.AtD.AtL.AtB.hx k n hn' X' F' φ' hM t p w nIc nIT cs cb λb) i g gU λU gC gL)) μ

        -- The T′-partner at the cube's point (SecondPeel.BigConeGlue's, unmoved).
        T'p : (i : ℕᵉ) (g : A.Bg.B⊤.G (suc i)) (gU : A.Bg.BS.G i) (λU : A.Bg.TS.Pc i gU) (gC : A.Sm.B⊤.G (suc i)) (gL : A.Sm.BS.G i)
            → Tops i g gU λU gC gL → _
        T'p i g gU λU gC gL μ = fst (fst ((Gl.Sp.AtD.AtL.XT.T.invN k n hn' X' F' φ' hM t p w nIc nIT) i (A.Bg.B⊤.pr i g) gU ((Gl.Sp.AtD.AtL.Tpt k n hn' X' F' φ' hM t p w nIc nIT) i (A.Bg.B⊤.pr i g) gU λU (πX i g gU λU gC gL μ))))
