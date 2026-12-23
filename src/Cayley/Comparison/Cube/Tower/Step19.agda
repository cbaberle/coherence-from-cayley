{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- The naturality relation along c → T at the cube's points, and its step
-- from one level to the next.
--
-- It comes from the square (L, c, U, T) of the label cone (the WG side), and
-- is moved to the cube's points as in Steps 15 to 18.
--
-- The square (SecondPeel.LabelConeGlue at SecondPeel.LabelConeTower.AtL)
-- relates the c-partner to the T-partner by Inv₂-rel, at the c-point σOf π
-- of the big point π.  At the cube's points π = inv (G.T.E) μ, μ = (λ″, τ″),
-- that c-point is λ″ only up to the peel's ε, and the edge is moved to the
-- canonical c-partner at λ″:
--
--   relocC, relC, -step   SecondPeel.LabelConeGlue's XC's big partner moved
--            along a path of c-points to XC.canB (XC.LB.liftP), with a
--            relation carried by XC.relRB, and their level steps (as
--            Tower.Step15);
--   relCᵒ, relCᵒ-step     the same behind an opaque wrapper;
--   TopsW, πW   the cube's level-j points (λ″, τ″) on the WG side and
--            the big point inv (G.T.E j) μ;
--   εσ       ε of G.T.E on c-points, in σOf's spelling (opaque; body
--            Tower.Step17.εG under SecondPeel.LabelConeTower's unfolding);
--   TpW, xW, rW   the T-partner (RE's tower partner at Tpt ∘ pmTo), the
--            c-partner at σOf π, and the c → T relation (Inv₂-rel at
--            inv2), at a variable level j;
--   eCWᵒ     the c → T edge, its c-end moved along εσ to the canonical
--            partner at λ″;
--   StepW, eCW-step   its level step.  The statement needs two opaque blocks
--            to compute, so it is the body of a definition StepW that
--            unfolds them; the proof is relCᵒ-step over Step17.cohG.
------------------------------------------------------------------------

module Cayley.Comparison.Cube.Tower.Step19 where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences using (ap-∘)
open import Cayley.Instances.SemiSimplicialTypes using (_<_ ; fzero ; Δ₊)
open import Cayley.Comparison.CayleySide.TruncatedData using (Ob)
open import Cayley.Correctness.Translation.Words using (ℕᵉ ; suc)
open import Cayley.Correctness.Translation.Levels using (Γₖ ; Aₖ)
import Cayley.Comparison.CayleySide.TruncatedTypes as SL
import Cayley.Recursion.Step as RCo
import Cayley.Comparison.Assembly.ConePeeling as ConePeeling
import Cayley.Comparison.Assembly.FaceModels as FaceModels
import Cayley.Comparison.Assembly.ConeGraphs as ConeGraphs
import Cayley.Comparison.Naturality.SecondPeel.LabelConeGlue as Gl
import Cayley.Comparison.Naturality.SecondPeel.LabelConeTower as Tw
import Cayley.Comparison.Cube.Tower.Step17 as RCG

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

      ------------------------------------------------------------------
      -- XC's big partner (SecondPeel.LabelConeGlue's copy), relocated along a path
      -- of points.

      XC-C : ℕᵉ → Set
      XC-C i = (Gl.Sp.AtD.AtTh.XC.T.Mb.I∫.⟦_⟧C k n hn' X' F' φ' hM t p θ tz pz q nIc nIU) (Γₖ i)

      XC-T : (i : ℕᵉ) → XC-C i → Set
      XC-T i γ = (Gl.Sp.AtD.AtTh.XC.T.Mb.I∫.⟦_⟧T k n hn' X' F' φ' hM t p θ tz pz q nIc nIU) (Aₖ i) γ

      relocC : (i : ℕᵉ) (gb : (Gl.Sp.AtD.AtTh.XC.T.Bb.G k n hn' X' F' φ' hM t p θ tz pz q nIc nIU) i) {a₁ a₂ : (Gl.Sp.AtD.AtTh.XC.T.Tb.Pc k n hn' X' F' φ' hM t p θ tz pz q nIc nIU) i gb} (pa : a₁ ≡ a₂) (x : (Gl.Sp.AtD.AtTh.XC.PartB k n hn' X' F' φ' hM t p θ tz pz q nIc nIU) i gb a₁)
             → _≡_ {A = (Gl.Sp.AtD.AtTh.XC.SCB k n hn' X' F' φ' hM t p θ tz pz q nIc nIU) i gb} (a₁ , x) (a₂ , (Gl.Sp.AtD.AtTh.XC.canB k n hn' X' F' φ' hM t p θ tz pz q nIc nIU) i gb a₂)
      relocC i gb pa x = (Gl.Sp.AtD.AtTh.XC.LB.liftP k n hn' X' F' φ' hM t p θ tz pz q nIc nIU) i gb pa x ((Gl.Sp.AtD.AtTh.XC.canB k n hn' X' F' φ' hM t p θ tz pz q nIc nIU) i gb _)

      relC : (i : ℕᵉ) (gb : (Gl.Sp.AtD.AtTh.XC.T.Bb.G k n hn' X' F' φ' hM t p θ tz pz q nIc nIU) i) (R : XC-C i → Set) {a₁ a₂ : (Gl.Sp.AtD.AtTh.XC.T.Tb.Pc k n hn' X' F' φ' hM t p θ tz pz q nIc nIU) i gb} (pa : a₁ ≡ a₂) (x : (Gl.Sp.AtD.AtTh.XC.PartB k n hn' X' F' φ' hM t p θ tz pz q nIc nIU) i gb a₁)
           → R (fst x) → R (fst ((Gl.Sp.AtD.AtTh.XC.canB k n hn' X' F' φ' hM t p θ tz pz q nIc nIU) i gb a₂))
      relC i gb R pa x = (Gl.Sp.AtD.AtTh.XC.relRB k n hn' X' F' φ' hM t p θ tz pz q nIc nIU) i gb R (relocC i gb pa x)

      relocC-step : (i : ℕᵉ) (gb : (Gl.Sp.AtD.AtTh.XC.T.Bb.G k n hn' X' F' φ' hM t p θ tz pz q nIc nIU) (suc i)) {a₁ a₂ : (Gl.Sp.AtD.AtTh.XC.T.Tb.Pc k n hn' X' F' φ' hM t p θ tz pz q nIc nIU) (suc i) gb} (pa : a₁ ≡ a₂) (x : (Gl.Sp.AtD.AtTh.XC.PartB k n hn' X' F' φ' hM t p θ tz pz q nIc nIU) (suc i) gb a₁)
                    (pa₀ : fst a₁ ≡ fst a₂) → ap fst pa ≡ pa₀
                  → ap ((Gl.Sp.AtD.AtTh.XC.projB k n hn' X' F' φ' hM t p θ tz pz q nIc nIU) i gb) (relocC (suc i) gb pa x) ≡ relocC i ((Gl.Sp.AtD.AtTh.XC.T.Bb.pr k n hn' X' F' φ' hM t p θ tz pz q nIc nIU) i gb) pa₀ (fst (fst x) , fst (snd x))
      relocC-step i gb pa x pa₀ e =
        (Gl.Sp.AtD.AtTh.XC.LB.unique k n hn' X' F' φ' hM t p θ tz pz q nIc nIU) i ((Gl.Sp.AtD.AtTh.XC.T.Bb.pr k n hn' X' F' φ' hM t p θ tz pz q nIc nIU) i gb)
          (ap ((Gl.Sp.AtD.AtTh.XC.projB k n hn' X' F' φ' hM t p θ tz pz q nIc nIU) i gb) (relocC (suc i) gb pa x)) (relocC i ((Gl.Sp.AtD.AtTh.XC.T.Bb.pr k n hn' X' F' φ' hM t p θ tz pz q nIc nIU) i gb) pa₀ (fst (fst x) , fst (snd x)))
          ( sym (ap-∘ ((Gl.Sp.AtD.AtTh.XC.projB k n hn' X' F' φ' hM t p θ tz pz q nIc nIU) i gb) fst (relocC (suc i) gb pa x))
          ∙ ap-∘ fst fst (relocC (suc i) gb pa x)
          ∙ ap (ap fst) ((Gl.Sp.AtD.AtTh.XC.LB.liftP-fst k n hn' X' F' φ' hM t p θ tz pz q nIc nIU) (suc i) gb pa x ((Gl.Sp.AtD.AtTh.XC.canB k n hn' X' F' φ' hM t p θ tz pz q nIc nIU) (suc i) gb _))
          ∙ e
          ∙ sym ((Gl.Sp.AtD.AtTh.XC.LB.liftP-fst k n hn' X' F' φ' hM t p θ tz pz q nIc nIU) i ((Gl.Sp.AtD.AtTh.XC.T.Bb.pr k n hn' X' F' φ' hM t p θ tz pz q nIc nIU) i gb) pa₀
                   (fst (fst x) , fst (snd x)) ((Gl.Sp.AtD.AtTh.XC.canB k n hn' X' F' φ' hM t p θ tz pz q nIc nIU) i ((Gl.Sp.AtD.AtTh.XC.T.Bb.pr k n hn' X' F' φ' hM t p θ tz pz q nIc nIU) i gb) _)))

      relC-step : (i : ℕᵉ) (gb : (Gl.Sp.AtD.AtTh.XC.T.Bb.G k n hn' X' F' φ' hM t p θ tz pz q nIc nIU) (suc i)) (R₀ : XC-C i → Set) (S : (γ : XC-C i) → XC-T i γ → R₀ γ → Set)
                  {a₁ a₂ : (Gl.Sp.AtD.AtTh.XC.T.Tb.Pc k n hn' X' F' φ' hM t p θ tz pz q nIc nIU) (suc i) gb} (pa : a₁ ≡ a₂) (x : (Gl.Sp.AtD.AtTh.XC.PartB k n hn' X' F' φ' hM t p θ tz pz q nIc nIU) (suc i) gb a₁)
                  (pa₀ : fst a₁ ≡ fst a₂) (e : ap fst pa ≡ pa₀)
                  (r : Σ (R₀ (fst (fst x))) (S (fst (fst x)) (snd (fst x))))
                → fst (relC (suc i) gb (λ γ → Σ (R₀ (fst γ)) (S (fst γ) (snd γ))) pa x r)
                  ≡ relC i ((Gl.Sp.AtD.AtTh.XC.T.Bb.pr k n hn' X' F' φ' hM t p θ tz pz q nIc nIU) i gb) R₀ pa₀ (fst (fst x) , fst (snd x)) (fst r)
      relC-step i gb R₀ S pa x pa₀ e r =
          (Gl.Sp.AtD.AtTh.XC.relRB-step k n hn' X' F' φ' hM t p θ tz pz q nIc nIU) i gb R₀ S (relocC (suc i) gb pa x) r
        ∙ ap (λ v → (Gl.Sp.AtD.AtTh.XC.relRB k n hn' X' F' φ' hM t p θ tz pz q nIc nIU) i ((Gl.Sp.AtD.AtTh.XC.T.Bb.pr k n hn' X' F' φ' hM t p θ tz pz q nIc nIU) i gb) R₀ v (fst r))
             (relocC-step i gb pa x pa₀ e)

      -- The same, opaque: two relocated relations compare by their
      -- arguments, never through the transport along the lifting path.
      opaque
        relCᵒ : (i : ℕᵉ) (gb : (Gl.Sp.AtD.AtTh.XC.T.Bb.G k n hn' X' F' φ' hM t p θ tz pz q nIc nIU) i) (R : XC-C i → Set) {a₁ a₂ : (Gl.Sp.AtD.AtTh.XC.T.Tb.Pc k n hn' X' F' φ' hM t p θ tz pz q nIc nIU) i gb} (pa : a₁ ≡ a₂) (x : (Gl.Sp.AtD.AtTh.XC.PartB k n hn' X' F' φ' hM t p θ tz pz q nIc nIU) i gb a₁)
              → R (fst x) → R (fst ((Gl.Sp.AtD.AtTh.XC.canB k n hn' X' F' φ' hM t p θ tz pz q nIc nIU) i gb a₂))
        relCᵒ = relC

        relCᵒ-step : (i : ℕᵉ) (gb : (Gl.Sp.AtD.AtTh.XC.T.Bb.G k n hn' X' F' φ' hM t p θ tz pz q nIc nIU) (suc i)) (R₀ : XC-C i → Set) (S : (γ : XC-C i) → XC-T i γ → R₀ γ → Set)
                     {a₁ a₂ : (Gl.Sp.AtD.AtTh.XC.T.Tb.Pc k n hn' X' F' φ' hM t p θ tz pz q nIc nIU) (suc i) gb} (pa : a₁ ≡ a₂) (x : (Gl.Sp.AtD.AtTh.XC.PartB k n hn' X' F' φ' hM t p θ tz pz q nIc nIU) (suc i) gb a₁)
                     (pa₀ : fst a₁ ≡ fst a₂) (e : ap fst pa ≡ pa₀)
                     (r : Σ (R₀ (fst (fst x))) (S (fst (fst x)) (snd (fst x))))
                   → fst (relCᵒ (suc i) gb (λ γ → Σ (R₀ (fst γ)) (S (fst γ) (snd γ))) pa x r)
                     ≡ relCᵒ i ((Gl.Sp.AtD.AtTh.XC.T.Bb.pr k n hn' X' F' φ' hM t p θ tz pz q nIc nIU) i gb) R₀ pa₀ (fst (fst x) , fst (snd x)) (fst r)
        relCᵒ-step = relC-step

      ------------------------------------------------------------------
      -- At SecondPeel.LabelConeTower.AtL's point.

      module AtL (cs : (π : A.Sm.AtTop.T⊤.Pc t p k (A.Sm.B⊤.pr k A.Sm.g⊤)) → isContr (A.Sm.AtTop.T⊤.Rest t p k A.Sm.g⊤ π))
                 (cz : (π : A.Tp.AtTop.T⊤.Pc tz pz k (A.Tp.B⊤.pr k A.Tp.g⊤)) → isContr (A.Tp.AtTop.T⊤.Rest tz pz k A.Tp.g⊤ π))
                 (λs : A.Sm.TS.Pc k A.Sm.gs) where

        -- The cube's points at level j: the c-point λ″ with the second
        -- peel's top parts, and the big point through the inverse.
        TopsW : (j : ℕᵉ) (g : (Tw.Sp.AtD.AtTh.AtL.G.V.BTT.G k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc j)) (gU : A.Tp.B⊤.G j) (gC : A.Sm.B⊤.G (suc j)) (gL : A.Tp.BS.G j) (λ' : A.Tp.TS.Pc j gL) (τ : (Tw.Sp.AtD.AtTh.AtL.G.Tu k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) j ((Tw.Sp.AtD.AtTh.AtL.qOf k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) j g gU gC gL λ')) → Set
        TopsW j g gU gC gL λ' τ = Σ ((Tw.Sp.AtD.AtTh.AtL.P.Sml.P k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) j ((Tw.Sp.AtD.AtTh.AtL.G.gcQ k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) j (fst ((Tw.Sp.AtD.AtTh.AtL.qOf k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) j g gU gC gL λ')))) ((Tw.Sp.AtD.AtTh.AtL.G.T.Tops k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) j ((Tw.Sp.AtD.AtTh.AtL.G.bs k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) j (fst ((Tw.Sp.AtD.AtTh.AtL.qOf k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) j g gU gC gL λ')) ((Tw.Sp.AtD.AtTh.AtL.G.uOf k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) j ((Tw.Sp.AtD.AtTh.AtL.qOf k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) j g gU gC gL λ') τ)) ((Tw.Sp.AtD.AtTh.AtL.G.gcQ k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) j (fst ((Tw.Sp.AtD.AtTh.AtL.qOf k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) j g gU gC gL λ'))) ((Tw.Sp.AtD.AtTh.AtL.G.rl k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) j ((Tw.Sp.AtD.AtTh.AtL.qOf k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) j g gU gC gL λ') ((Tw.Sp.AtD.AtTh.AtL.stp k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) j g gU gC gL λ') τ))

        πW : (j : ℕᵉ) (g : (Tw.Sp.AtD.AtTh.AtL.G.V.BTT.G k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc j)) (gU : A.Tp.B⊤.G j) (gC : A.Sm.B⊤.G (suc j)) (gL : A.Tp.BS.G j) (λ' : A.Tp.TS.Pc j gL) (τ : (Tw.Sp.AtD.AtTh.AtL.G.Tu k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) j ((Tw.Sp.AtD.AtTh.AtL.qOf k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) j g gU gC gL λ')) (μ : TopsW j g gU gC gL λ' τ) → (Tw.Sp.AtD.AtTh.AtL.G.Pm k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) j ((Tw.Sp.AtD.AtTh.AtL.G.bs k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) j (fst ((Tw.Sp.AtD.AtTh.AtL.qOf k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) j g gU gC gL λ')) ((Tw.Sp.AtD.AtTh.AtL.G.uOf k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) j ((Tw.Sp.AtD.AtTh.AtL.qOf k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) j g gU gC gL λ') τ))
        πW j g gU gC gL λ' τ μ = inv ((Tw.Sp.AtD.AtTh.AtL.G.T.E k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) j ((Tw.Sp.AtD.AtTh.AtL.G.bs k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) j (fst ((Tw.Sp.AtD.AtTh.AtL.qOf k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) j g gU gC gL λ')) ((Tw.Sp.AtD.AtTh.AtL.G.uOf k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) j ((Tw.Sp.AtD.AtTh.AtL.qOf k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) j g gU gC gL λ') τ)) ((Tw.Sp.AtD.AtTh.AtL.G.gcQ k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) j (fst ((Tw.Sp.AtD.AtTh.AtL.qOf k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) j g gU gC gL λ'))) ((Tw.Sp.AtD.AtTh.AtL.G.rl k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) j ((Tw.Sp.AtD.AtTh.AtL.qOf k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) j g gU gC gL λ') ((Tw.Sp.AtD.AtTh.AtL.stp k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) j g gU gC gL λ') τ)) μ

        -- ε on c-points, in σOf's spelling.
        opaque
          unfolding Tw.Sp.AtD.AtTh.AtL.σOf

          εσ : (j : ℕᵉ) (g : (Tw.Sp.AtD.AtTh.AtL.G.V.BTT.G k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc j)) (gU : A.Tp.B⊤.G j) (gC : A.Sm.B⊤.G (suc j)) (gL : A.Tp.BS.G j) (λ' : A.Tp.TS.Pc j gL) (τ : (Tw.Sp.AtD.AtTh.AtL.G.Tu k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) j ((Tw.Sp.AtD.AtTh.AtL.qOf k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) j g gU gC gL λ')) (μ : TopsW j g gU gC gL λ' τ) → ((Tw.Sp.AtD.AtTh.AtL.σOf k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) j g gU gC gL λ' τ (πW j g gU gC gL λ' τ μ)) ≡ fst μ
          εσ j g gU gC gL λ' τ μ = (RCG.Sp.AtD.AtTh.AtL.εG k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) j ((Tw.Sp.AtD.AtTh.AtL.G.bs k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) j (fst ((Tw.Sp.AtD.AtTh.AtL.qOf k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) j g gU gC gL λ')) ((Tw.Sp.AtD.AtTh.AtL.G.uOf k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) j ((Tw.Sp.AtD.AtTh.AtL.qOf k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) j g gU gC gL λ') τ)) ((Tw.Sp.AtD.AtTh.AtL.G.gcQ k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) j (fst ((Tw.Sp.AtD.AtTh.AtL.qOf k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) j g gU gC gL λ'))) ((Tw.Sp.AtD.AtTh.AtL.G.rl k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) j ((Tw.Sp.AtD.AtTh.AtL.qOf k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) j g gU gC gL λ') ((Tw.Sp.AtD.AtTh.AtL.stp k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) j g gU gC gL λ') τ) μ

        -- The T-partner, the c-partner at σOf π, and the relation, at a
        -- variable level j.
        TpW : (j : ℕᵉ) (g : (Tw.Sp.AtD.AtTh.AtL.G.V.BTT.G k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc j)) (gU : A.Tp.B⊤.G j) (gC : A.Sm.B⊤.G (suc j)) (gL : A.Tp.BS.G j) (λ' : A.Tp.TS.Pc j gL) (τ : (Tw.Sp.AtD.AtTh.AtL.G.Tu k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) j ((Tw.Sp.AtD.AtTh.AtL.qOf k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) j g gU gC gL λ')) (μ : TopsW j g gU gC gL λ' τ) → _
        TpW j g gU gC gL λ' τ μ =
          fst (fst ((Gl.Sp.AtD.AtTh.RE.TE.invN k n hn' X' F' φ' hM t p θ tz pz q nIc nIU) j ((Tw.Sp.AtD.AtTh.AtL.G.V.BTT.pr k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) j g) gU ((Gl.Sp.AtD.AtTh.Tpt k n hn' X' F' φ' hM t p θ tz pz q nIc nIU) j ((Tw.Sp.AtD.AtTh.AtL.G.V.BTT.pr k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) j g) gU gL λ' τ ((Tw.Sp.AtD.AtTh.AtL.pmTo k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) j g gU gC gL λ' τ (πW j g gU gC gL λ' τ μ)))))

        xW : (j : ℕᵉ) (g : (Tw.Sp.AtD.AtTh.AtL.G.V.BTT.G k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc j)) (gU : A.Tp.B⊤.G j) (gC : A.Sm.B⊤.G (suc j)) (gL : A.Tp.BS.G j) (λ' : A.Tp.TS.Pc j gL) (τ : (Tw.Sp.AtD.AtTh.AtL.G.Tu k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) j ((Tw.Sp.AtD.AtTh.AtL.qOf k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) j g gU gC gL λ')) (μ : TopsW j g gU gC gL λ' τ) → (Gl.Sp.AtD.AtTh.XC.PartB k n hn' X' F' φ' hM t p θ tz pz q nIc nIU) j (A.Sm.B⊤.pr j gC) ((Gl.Sp.AtD.AtTh.Cpt k n hn' X' F' φ' hM t p θ tz pz q nIc nIU) j (A.Sm.B⊤.pr j gC) gL λ' ((Tw.Sp.AtD.AtTh.AtL.σOf k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) j g gU gC gL λ' τ (πW j g gU gC gL λ' τ μ)))
        xW j g gU gC gL λ' τ μ = fst ((Gl.Sp.AtD.AtTh.XC.T.invN k n hn' X' F' φ' hM t p θ tz pz q nIc nIU) j (A.Sm.B⊤.pr j gC) gL ((Gl.Sp.AtD.AtTh.Cpt k n hn' X' F' φ' hM t p θ tz pz q nIc nIU) j (A.Sm.B⊤.pr j gC) gL λ' ((Tw.Sp.AtD.AtTh.AtL.σOf k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) j g gU gC gL λ' τ (πW j g gU gC gL λ' τ μ))))

        rW : (j : ℕᵉ) (g : (Tw.Sp.AtD.AtTh.AtL.G.V.BTT.G k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc j)) (gU : A.Tp.B⊤.G j) (gC : A.Sm.B⊤.G (suc j)) (gL : A.Tp.BS.G j) (λ' : A.Tp.TS.Pc j gL) (τ : (Tw.Sp.AtD.AtTh.AtL.G.Tu k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) j ((Tw.Sp.AtD.AtTh.AtL.qOf k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) j g gU gC gL λ')) (μ : TopsW j g gU gC gL λ' τ) → (Gl.Sp.AtD.AtTh.JE.R.N.⟦_⟧Cᴺ k n hn' X' F' φ' hM t p θ tz pz q nIc nIU) (Γₖ j) (fst (xW j g gU gC gL λ' τ μ)) (TpW j g gU gC gL λ' τ μ)
        rW j g gU gC gL λ' τ μ =
          (Gl.Sp.AtD.AtTh.Inv₂-rel k n hn' X' F' φ' hM t p θ tz pz q nIc nIU) j ((Tw.Sp.AtD.AtTh.AtL.G.V.BTT.pr k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) j g) gU (A.Sm.B⊤.pr j gC) gL λ' τ ((Tw.Sp.AtD.AtTh.AtL.pmTo k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) j g gU gC gL λ' τ (πW j g gU gC gL λ' τ μ)) ((Tw.Sp.AtD.AtTh.AtL.σOf k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) j g gU gC gL λ' τ (πW j g gU gC gL λ' τ μ)) ((Tw.Sp.AtD.AtTh.AtL.inv2 k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) j g gU gC gL λ' τ (πW j g gU gC gL λ' τ μ))

        -- The c → T edge, its c-end moved to the canonical partner at λ″.
        eCWᵒ : (j : ℕᵉ) (g : (Tw.Sp.AtD.AtTh.AtL.G.V.BTT.G k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc j)) (gU : A.Tp.B⊤.G j) (gC : A.Sm.B⊤.G (suc j)) (gL : A.Tp.BS.G j) (λ' : A.Tp.TS.Pc j gL) (τ : (Tw.Sp.AtD.AtTh.AtL.G.Tu k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) j ((Tw.Sp.AtD.AtTh.AtL.qOf k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) j g gU gC gL λ')) (μ : TopsW j g gU gC gL λ' τ)
             → (Gl.Sp.AtD.AtTh.JE.R.N.⟦_⟧Cᴺ k n hn' X' F' φ' hM t p θ tz pz q nIc nIU) (Γₖ j) (fst ((Gl.Sp.AtD.AtTh.XC.canB k n hn' X' F' φ' hM t p θ tz pz q nIc nIU) j (A.Sm.B⊤.pr j gC) ((Gl.Sp.AtD.AtTh.Cpt k n hn' X' F' φ' hM t p θ tz pz q nIc nIU) j (A.Sm.B⊤.pr j gC) gL λ' (fst μ)))) (TpW j g gU gC gL λ' τ μ)
        eCWᵒ j g gU gC gL λ' τ μ =
          relCᵒ j (A.Sm.B⊤.pr j gC) (λ γ → (Gl.Sp.AtD.AtTh.JE.R.N.⟦_⟧Cᴺ k n hn' X' F' φ' hM t p θ tz pz q nIc nIU) (Γₖ j) γ (TpW j g gU gC gL λ' τ μ))
            (ap ((Gl.Sp.AtD.AtTh.Cpt k n hn' X' F' φ' hM t p θ tz pz q nIc nIU) j (A.Sm.B⊤.pr j gC) gL λ') (εσ j g gU gC gL λ' τ μ))
            (xW j g gU gC gL λ' τ μ) (rW j g gU gC gL λ' τ μ)

        ------------------------------------------------------------------
        -- One level up.  The statement needs SecondPeel.LabelConeTower's block and
        -- Assembly.FaceRelation's stm to compute: a Set-valued body.

        opaque
          unfolding Tw.Sp.AtD.AtTh.AtL.σOf Tw.Sp.AtD.AtTh.AtL.inv2 Tw.Sp.AtD.AtTh.AtL.pmTo Tw.Sp.AtD.AtTh.AtL.stp
                    Gl.Sp.AtD.AtTh.Inv₂-rel RCG.Sp.AtD.AtTh.AtL.CohG εσ

          StepW : (i : ℕᵉ) (g : (Tw.Sp.AtD.AtTh.AtL.G.V.BTT.G k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc (suc i))) (gU : A.Tp.B⊤.G (suc i)) (gC : A.Sm.B⊤.G (suc (suc i))) (gL : A.Tp.BS.G (suc i)) (λ' : A.Tp.TS.Pc (suc i) gL) (τ : (Tw.Sp.AtD.AtTh.AtL.G.Tu k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc i) ((Tw.Sp.AtD.AtTh.AtL.qOf k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc i) g gU gC gL λ')) (μ : TopsW (suc i) g gU gC gL λ' τ) → Set
          StepW i g gU gC gL λ' τ μ =
            fst (eCWᵒ (suc i) g gU gC gL λ' τ μ) ≡ eCWᵒ i ((Tw.Sp.AtD.AtTh.AtL.G.V.BTT.pr k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc i) g) (A.Tp.B⊤.pr i gU) (A.Sm.B⊤.pr (suc i) gC) (A.Tp.BS.pr i gL) (fst λ') (fst τ) (fst (fst μ) , fst (snd μ))

          eCW-step : (i : ℕᵉ) (g : (Tw.Sp.AtD.AtTh.AtL.G.V.BTT.G k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc (suc i))) (gU : A.Tp.B⊤.G (suc i)) (gC : A.Sm.B⊤.G (suc (suc i))) (gL : A.Tp.BS.G (suc i)) (λ' : A.Tp.TS.Pc (suc i) gL) (τ : (Tw.Sp.AtD.AtTh.AtL.G.Tu k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc i) ((Tw.Sp.AtD.AtTh.AtL.qOf k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc i) g gU gC gL λ')) (μ : TopsW (suc i) g gU gC gL λ' τ) → StepW i g gU gC gL λ' τ μ
          eCW-step i g gU gC gL λ' τ μ =
            relCᵒ-step i (A.Sm.B⊤.pr (suc i) gC)
              (λ γ → (Gl.Sp.AtD.AtTh.JE.R.N.⟦_⟧Cᴺ k n hn' X' F' φ' hM t p θ tz pz q nIc nIU) (Γₖ i) γ (TpW i ((Tw.Sp.AtD.AtTh.AtL.G.V.BTT.pr k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc i) g) (A.Tp.B⊤.pr i gU) (A.Sm.B⊤.pr (suc i) gC) (A.Tp.BS.pr i gL) (fst λ') (fst τ) (fst (fst μ) , fst (snd μ))))
              (λ γ a r → (Gl.Sp.AtD.AtTh.JE.R.N.⟦_⟧Tᴺ k n hn' X' F' φ' hM t p θ tz pz q nIc nIU) (Aₖ i) r a (snd (TpW (suc i) g gU gC gL λ' τ μ)))
              (ap ((Gl.Sp.AtD.AtTh.Cpt k n hn' X' F' φ' hM t p θ tz pz q nIc nIU) (suc i) (A.Sm.B⊤.pr (suc i) gC) gL λ') (εσ (suc i) g gU gC gL λ' τ μ))
              (xW (suc i) g gU gC gL λ' τ μ)
              (ap ((Gl.Sp.AtD.AtTh.Cpt k n hn' X' F' φ' hM t p θ tz pz q nIc nIU) i (A.Sm.B⊤.pr i (A.Sm.B⊤.pr (suc i) gC)) (A.Tp.BS.pr i gL) (fst λ')) (εσ i ((Tw.Sp.AtD.AtTh.AtL.G.V.BTT.pr k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc i) g) (A.Tp.B⊤.pr i gU) (A.Sm.B⊤.pr (suc i) gC) (A.Tp.BS.pr i gL) (fst λ') (fst τ) (fst (fst μ) , fst (snd μ))))
              ( sym (ap-∘ ((Gl.Sp.AtD.AtTh.Cpt k n hn' X' F' φ' hM t p θ tz pz q nIc nIU) (suc i) (A.Sm.B⊤.pr (suc i) gC) gL λ') fst (εσ (suc i) g gU gC gL λ' τ μ))
              ∙ ap-∘ fst ((Gl.Sp.AtD.AtTh.Cpt k n hn' X' F' φ' hM t p θ tz pz q nIc nIU) i (A.Sm.B⊤.pr i (A.Sm.B⊤.pr (suc i) gC)) (A.Tp.BS.pr i gL) (fst λ')) (εσ (suc i) g gU gC gL λ' τ μ)
              ∙ ap (ap ((Gl.Sp.AtD.AtTh.Cpt k n hn' X' F' φ' hM t p θ tz pz q nIc nIU) i (A.Sm.B⊤.pr i (A.Sm.B⊤.pr (suc i) gC)) (A.Tp.BS.pr i gL) (fst λ'))) ((RCG.Sp.AtD.AtTh.AtL.cohG k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) i ((Tw.Sp.AtD.AtTh.AtL.G.bs k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc i) (fst ((Tw.Sp.AtD.AtTh.AtL.qOf k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc i) g gU gC gL λ')) ((Tw.Sp.AtD.AtTh.AtL.G.uOf k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc i) ((Tw.Sp.AtD.AtTh.AtL.qOf k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc i) g gU gC gL λ') τ)) ((Tw.Sp.AtD.AtTh.AtL.G.gcQ k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc i) (fst ((Tw.Sp.AtD.AtTh.AtL.qOf k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc i) g gU gC gL λ'))) ((Tw.Sp.AtD.AtTh.AtL.G.rl k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc i) ((Tw.Sp.AtD.AtTh.AtL.qOf k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc i) g gU gC gL λ') ((Tw.Sp.AtD.AtTh.AtL.stp k n hn' X' F' φ' hM t p θ tz pz q nIc nIU cs cz λs) (suc i) g gU gC gL λ') τ) μ))
              (rW (suc i) g gU gC gL λ' τ μ)
