{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- The relation of Step13 follows from the hypothesis that the tower
-- supplies: the part of the pointwise cell at θ is the θ-component of the
-- big cone's.
--
-- At level i, the cells c₃ (of T′) and c₂ (of T at θ) are pointwise, and
-- Top2c₃ and Top2c₂ are their parts at the words through the top and the
-- second object.  The step of the tower knows that the second is the
-- θ-component of R2levθ (Step11) of the first.
--
--   imNS, imTL   the image facts at ι_c := Squares.Letters's j (jF on the
--                first component), by cases;
--   toHyp        the core's graph at the ∫ forms is Step13's HypK (by cases
--                on the length, each case on the nose);
--   hyp0, hypS   HypK at the ∫-partners (partT), from the hypothesis in
--                Tower.Step02's form (Top2 values y₃, y₂ equal to the
--                readings PreT/Top2T of the cells): Tower.Step02's top2R /
--                top2S and injLem0 / injLem; generic in the body (level 0)
--                and in the length K (levels n + 1);
--   top2Z, top2K
--                Step13's Top2F (Agreement.AgreementDivided's Top2) at the
--                ∫-partners: nrelTop2θ at hyp0 / hypS;
--   top2Suc i    the same at level i + 1 from the tower's hypothesis in
--                R2levθ's form (y := Top2c, the equations by refl).
--
-- The names of Step11 are spelled with all their parameters, and the
-- implicit points as BR₃ and BR₂ spell them: an alias, or an eta-expanded
-- point in an argument of siRt, makes the checker unfold the equivalences.
------------------------------------------------------------------------

module Cayley.Comparison.Cube.Tower.Step14 where

open import Cayley.Foundations.Prelude
open import Cayley.Instances.SemiSimplicialTypes using (_<_ ; fzero ; fsuc ; Δ₊)
open import Cayley.Comparison.CayleySide.TruncatedData using (Ob)
open import Cayley.Correctness.Syntax.Base using (module Syntax)
open Syntax
open import Cayley.Correctness.Syntax.Conversions using (_≡ˢ_)
open import Cayley.Correctness.Translation.CellShapes using (Tw)
open import Cayley.Correctness.Translation.Words using (ℕᵉ ; zero ; suc ; _▷W_ ; fstW ; ΠW)
open import Cayley.Correctness.Translation.Tower using (Lvl ; module Lvl ; tower)
open import Cayley.Correctness.Translation.Levels using (Γₖ)
import Cayley.Correctness.NormalForms.Main as NC
open import Cayley.Comparison.Assembly.PeelingInstance using (module Tele ; finDec)
open import Cayley.Comparison.Assembly.SecondObject using (module Sec)
open import Cayley.Comparison.Naturality.RestParts.PointwiseCells using (module AtModel)
import Cayley.Comparison.CayleySide.TruncatedTypes as SL
import Cayley.Recursion.Step as RCo
import Cayley.Comparison.Assembly.ConePeeling as ConePeeling
import Cayley.Comparison.Assembly.ConeGraphs as ConeGraphs
import Cayley.Comparison.Naturality.Squares.Letters as SqL
import Cayley.Comparison.Cube.Setup.FaceEvaluation as Th
import Cayley.Comparison.Cube.Tower.Step05 as CQL
import Cayley.Comparison.Cube.Tower.Step09 as CQB
import Cayley.Comparison.Cube.Tower.Step01 as CQSI
import Cayley.Comparison.Cube.Tower.Step11 as CQE
import Cayley.Comparison.Cube.Tower.Step13 as CQT
import Cayley.Comparison.Cube.Tower.Step02 as CQR

module Sp (k : ℕᵉ) where

  open ConePeeling k using (M)

  module AtD (n : ℕ) (hn' : suc M < n) (X' : Ob (suc M) → Set)
    (F' : (a b : Ob (suc M)) → SL.Δ≤ (suc M) a b → RCo.Fam (Ob (suc M)) (λ a _ → X' a) a b)
    (φ' : (a b c : Ob (suc M)) (g : SL.Δ≤ (suc M) b c) (f : SL.Δ≤ (suc M) a b)
        → F' a c (SL.Δ≤-comp (suc M) a b c g f)
        ≡ RCo.famcomp (Ob (suc M)) (λ a _ → X' a) a b c (F' b c g) (F' a b f))
    (hM : M < suc M) where

    module AtL (t : ConePeeling.AtData.Sm.Ftop k n hn' X' F' φ' hM)
               (p : ConePeeling.AtData.Sm.φtop k n hn' X' F' φ' hM t)
               (w : (θ : Δ₊ (suc M) n) → Σ (X' fzero) (ConePeeling.AtData.Qθ k n hn' X' F' φ' hM θ t))
               (θ : Δ₊ (suc M) n)
               (nIc : (a : Ob (suc M)) → ConeGraphs.Gr M n a fzero → ⊥)
               (nIU : (a : Ob (suc M)) → ConeGraphs.Gr M (suc M) a fzero → ⊥)
               (nIT : (a : Ob (suc (suc M))) → ConeGraphs.Gr (suc M) n a fzero → ⊥) where

      ----------------------------------------------------------------
      -- Tower.Step11's names are spelled out with all their parameters
      -- (E.X below stands for CQE.Sp.AtD.AtW.X k … nIT): at level 0 the
      -- body and tower are closed, so an alias in an argument of siRt
      -- makes the checker unfold siRt instead of comparing arguments.

      ----------------------------------------------------------------
      -- The concrete ι_c: Squares.Letters's j (c → T), with its image facts.

      tz : ConePeeling.AtData.Tp.Ftop k n hn' X' F' φ' hM
      tz = Th.Sp.AtD.AtL.tz k n hn' X' F' φ' hM t p w θ nIc nIU nIT

      pz : ConePeeling.AtData.Tp.φtop k n hn' X' F' φ' hM tz
      pz = Th.Sp.AtD.AtL.pz k n hn' X' F' φ' hM t p w θ nIc nIU nIT

      Obc : Set
      Obc = SqL.Sp.AtD.AtTh.TC.Mb.∫Ob k n hn' X' F' φ' hM t p θ tz pz (snd (w θ)) nIc nIU

      ObT : Set
      ObT = CQL.Sp.AtD.AtL.ObT k n hn' X' F' φ' hM t p w θ nIc nIU nIT

      ιc : Obc → ObT
      ιc = SqL.Sp.AtD.AtTh.ιj k n hn' X' F' φ' hM t p θ tz pz (snd (w θ)) nIc nIU

      imNS : (y : Obc) (s : ⊤) → ιc y ≡ (fsuc fzero , s) → ⊥
      imNS (fzero , w₀)  s ()
      imNS (fsuc a , w₀) s ()

      imTL : (o : ObT) → CQT.Sp.AtD.AtL.TL k n hn' X' F' φ' hM t p w θ nIc nIU nIT o → Σ Obc (λ y → ιc y ≡ o)
      imTL (fzero , u)         _  = (fzero , u) , refl
      imTL (fsuc fzero , u)    ()
      imTL (fsuc (fsuc a) , v) _  = (fsuc a , v) , refl

      ----------------------------------------------------------------
      -- The hypothesis at the ∫-partners, generic in the length.

      module _ {Γ : Con} (γ₃ : (CQE.Sp.AtD.AtW.I₃C k n hn' X' F' φ' hM t p w nIc nIU nIT) Γ) (γ₂ : (θ′ : Δ₊ (suc M) n) → (CQE.Sp.AtD.AtW.I₂C k n hn' X' F' φ' hM t p w nIc nIU nIT) θ′ Γ)
               (γᴺ : (θ′ : Δ₊ (suc M) n) → (CQE.Sp.AtD.AtW.NC k n hn' X' F' φ' hM t p w nIc nIU nIT) θ′ Γ (γ₂ θ′) γ₃)
               {γ₁₃ : AtModel.I₁.⟦_⟧C (CQE.Sp.AtD.AtW.H₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.m₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.Q₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.F₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.φ₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) Γ} {γ₂₃ : AtModel.I₂.⟦_⟧C (CQE.Sp.AtD.AtW.H₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.m₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.Q₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.F₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.φ₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) Γ}
               {γᵣ₃ : AtModel.⟦_⟧Cᴿ (CQE.Sp.AtD.AtW.H₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.m₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.Q₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.F₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.φ₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) Γ γ₁₃ γ₂₃} {ω₃ : AtModel.ΩC (CQE.Sp.AtD.AtW.H₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.m₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.Q₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.F₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.φ₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) Γ γ₂₃}
               (r₃ : AtModel.𝔅C (CQE.Sp.AtD.AtW.H₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.m₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.Q₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.F₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.φ₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) Γ γ₃ γ₁₃ γ₂₃ γᵣ₃ ω₃)
               {γ₁₂ : AtModel.I₁.⟦_⟧C ((CQE.Sp.AtD.AtW.H₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.m₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.Q₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.F₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.φ₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) Γ}
               {γ₂₂ : AtModel.I₂.⟦_⟧C ((CQE.Sp.AtD.AtW.H₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.m₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.Q₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.F₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.φ₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) Γ}
               {γᵣ₂ : AtModel.⟦_⟧Cᴿ ((CQE.Sp.AtD.AtW.H₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.m₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.Q₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.F₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.φ₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) Γ γ₁₂ γ₂₂}
               {ω₂ : AtModel.ΩC ((CQE.Sp.AtD.AtW.H₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.m₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.Q₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.F₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.φ₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) Γ γ₂₂}
               (r₂ : AtModel.𝔅C ((CQE.Sp.AtD.AtW.H₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.m₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.Q₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.F₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.φ₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) Γ (γ₂ θ) γ₁₂ γ₂₂ γᵣ₂ ω₂) where

        -- The core's graph at the ∫ forms, in HypK's case spelling.
        toHyp : (K : ℕᵉ) (B : Ty (Γ ▷W suc K)) (t' : Tw (fstW (suc K)) B) (bt : CQB.baseTgt t' ≡ˢ CQB.lastW (suc K))
                (cT : CQL.Sp.AtD.AtL.I₂.⟦_⟧T k n hn' X' F' φ' hM t p w θ nIc nIU nIT (ΠW (suc K) B) (γ₂ θ))
                (cT' : CQL.Sp.AtD.AtL.I₃.⟦_⟧T k n hn' X' F' φ' hM t p w θ nIc nIU nIT (ΠW (suc K) B) γ₃)
              → fst (CQE.Sp.AtD.AtW.coreK k n hn' X' F' φ' hM t p w nIc nIU nIT K B t' bt γ₃ γ₂ γᴺ)
                    (CQR.Br.restrI (CQE.Sp.AtD.AtW.H₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.m₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.Q₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.F₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.φ₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) finDec fzero (fsuc fzero) γ₃ K B
                       (fst (AtModel.IΠE (CQE.Sp.AtD.AtW.H₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.m₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.Q₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.F₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.φ₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (suc K) B γ₃) cT'))
                    θ
                ≡ CQR.Br.restrI ((CQE.Sp.AtD.AtW.H₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.m₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.Q₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.F₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.φ₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) finDec fzero (fsuc fzero) (γ₂ θ) K B
                    (fst (AtModel.IΠE ((CQE.Sp.AtD.AtW.H₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.m₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.Q₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.F₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.φ₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) (suc K) B (γ₂ θ)) cT)
              → CQT.Sp.AtD.AtL.AtC.HypK k n hn' X' F' φ' hM t p w θ nIc nIU nIT ιc imNS imTL γ₃ γ₂ γᴺ K B t' bt cT cT'
        toHyp zero    B t' bt cT cT' e = e
        toHyp (suc j) B t' bt cT cT' e = e

        -- Level 0 (no top label).
        hyp0 : (B : Ty (Γ ▷W suc zero)) (t' : Tw (fstW (suc zero)) B) (bt : CQB.baseTgt t' ≡ˢ CQB.lastW (suc zero))
               (hP₃ : (v : AtModel.I₁.⟦_⟧C (CQE.Sp.AtD.AtW.H₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.m₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.Q₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.F₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.φ₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (Γ ▷W suc zero)) → isProp (AtModel.I₁.⟦_⟧T (CQE.Sp.AtD.AtW.H₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.m₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.Q₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.F₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.φ₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) B v))
               (c₁₃ : AtModel.I₁.⟦_⟧T (CQE.Sp.AtD.AtW.H₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.m₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.Q₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.F₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.φ₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (ΠW (suc zero) B) γ₁₃)
               (c₃ : AtModel.SrcL (CQE.Sp.AtD.AtW.H₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.m₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.Q₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.F₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.φ₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (suc zero) B (AtModel.PtLeaf (CQE.Sp.AtD.AtW.H₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.m₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.Q₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.F₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.φ₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (suc zero) t') γᵣ₃ ⊤ (λ _ → ω₃) c₁₃)
               (hP₂ : (v : AtModel.I₁.⟦_⟧C ((CQE.Sp.AtD.AtW.H₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.m₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.Q₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.F₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.φ₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) (Γ ▷W suc zero))
                    → isProp (AtModel.I₁.⟦_⟧T ((CQE.Sp.AtD.AtW.H₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.m₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.Q₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.F₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.φ₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) B v))
               (c₁₂ : AtModel.I₁.⟦_⟧T ((CQE.Sp.AtD.AtW.H₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.m₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.Q₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.F₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.φ₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) (ΠW (suc zero) B) γ₁₂)
               (c₂ : AtModel.SrcL ((CQE.Sp.AtD.AtW.H₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.m₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.Q₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.F₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.φ₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) (suc zero) B
                       (AtModel.PtLeaf ((CQE.Sp.AtD.AtW.H₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.m₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.Q₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.F₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.φ₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) (suc zero) t') γᵣ₂ ⊤ (λ _ → ω₂) c₁₂)
               (y₃ : CQSI.Rd.AtPt.TopRt (CQE.Sp.AtD.AtW.H₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.m₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.Q₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.F₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.φ₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) finDec fzero (fsuc fzero) r₃ zero B t' c₁₃)
               (y₂ : CQSI.Rd.AtPt.TopRt ((CQE.Sp.AtD.AtW.H₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.m₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.Q₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.F₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.φ₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) finDec fzero (fsuc fzero) r₂ zero B t' c₁₂)
             → y₃ ≡ CQR.Br.AtPt.PreT (CQE.Sp.AtD.AtW.H₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.m₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.Q₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.F₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.φ₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) finDec fzero (fsuc fzero) r₃ zero B t' c₁₃
                      (CQR.Br.AtPt.RtC (CQE.Sp.AtD.AtW.H₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.m₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.Q₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.F₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.φ₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) finDec fzero (fsuc fzero) r₃ zero B t' c₁₃ c₃)
             → y₂ ≡ CQR.Br.AtPt.PreT ((CQE.Sp.AtD.AtW.H₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.m₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.Q₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.F₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.φ₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) finDec fzero (fsuc fzero) r₂ zero B t' c₁₂
                      (CQR.Br.AtPt.RtC ((CQE.Sp.AtD.AtW.H₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.m₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.Q₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.F₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.φ₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) finDec fzero (fsuc fzero) r₂ zero B t' c₁₂ c₂)
             → y₂
               ≡ fst (CQSI.Rd.AtPt.siRt ((CQE.Sp.AtD.AtW.H₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.m₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.Q₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.F₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.φ₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) finDec fzero (fsuc fzero) r₂ zero B t' hP₂ c₁₂)
                     (fst (CQE.Sp.AtD.AtW.coreK k n hn' X' F' φ' hM t p w nIc nIU nIT zero B t' bt γ₃ γ₂ γᴺ)
                          (inv (CQSI.Rd.AtPt.siRt (CQE.Sp.AtD.AtW.H₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.m₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.Q₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.F₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.φ₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) finDec fzero (fsuc fzero) r₃ zero B t' hP₃ c₁₃)
                               y₃)
                          θ)
             → CQT.Sp.AtD.AtL.AtC.HypK k n hn' X' F' φ' hM t p w θ nIc nIU nIT ιc imNS imTL γ₃ γ₂ γᴺ zero B t' bt
                 (AtModel.partT ((CQE.Sp.AtD.AtW.H₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.m₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.Q₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.F₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.φ₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) (suc zero) t' hP₂ r₂ c₁₂ c₂)
                 (AtModel.partT (CQE.Sp.AtD.AtW.H₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.m₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.Q₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.F₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.φ₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (suc zero) t' hP₃ r₃ c₁₃ c₃)
        hyp0 B t' bt hP₃ c₁₃ c₃ hP₂ c₁₂ c₂ y₃ y₂ e₃ e₂ h =
          toHyp zero B t' bt
            (AtModel.partT ((CQE.Sp.AtD.AtW.H₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.m₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.Q₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.F₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.φ₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) (suc zero) t' hP₂ r₂ c₁₂ c₂)
            (AtModel.partT (CQE.Sp.AtD.AtW.H₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.m₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.Q₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.F₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.φ₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (suc zero) t' hP₃ r₃ c₁₃ c₃)
            (CQR.injLem0
               (CQSI.Rd.AtPt.siRt (CQE.Sp.AtD.AtW.H₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.m₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.Q₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.F₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.φ₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) finDec fzero (fsuc fzero) r₃ zero B t' hP₃ c₁₃)
               (CQSI.Rd.AtPt.siRt ((CQE.Sp.AtD.AtW.H₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.m₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.Q₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.F₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.φ₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) finDec fzero (fsuc fzero) r₂ zero B t' hP₂ c₁₂)
               (λ X → fst (CQE.Sp.AtD.AtW.coreK k n hn' X' F' φ' hM t p w nIc nIU nIT zero B t' bt γ₃ γ₂ γᴺ) X θ)
               (e₃ ∙ CQR.Br.AtPt.top2R (CQE.Sp.AtD.AtW.H₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.m₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.Q₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.F₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.φ₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) finDec fzero (fsuc fzero) r₃ zero B t' hP₃ c₁₃ c₃)
               (e₂ ∙ CQR.Br.AtPt.top2R ((CQE.Sp.AtD.AtW.H₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.m₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.Q₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.F₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.φ₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) finDec fzero (fsuc fzero) r₂ zero B t' hP₂ c₁₂ c₂)
               h)

        -- Levels n + 1, generic in the length K.
        hypS : (K : ℕᵉ) (B : Ty (Γ ▷W suc K)) (t' : Tw (fstW (suc K)) B) (bt : CQB.baseTgt t' ≡ˢ CQB.lastW (suc K))
               (hP₃ : (v : AtModel.I₁.⟦_⟧C (CQE.Sp.AtD.AtW.H₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.m₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.Q₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.F₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.φ₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (Γ ▷W suc K)) → isProp (AtModel.I₁.⟦_⟧T (CQE.Sp.AtD.AtW.H₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.m₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.Q₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.F₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.φ₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) B v))
               (c₁₃ : AtModel.I₁.⟦_⟧T (CQE.Sp.AtD.AtW.H₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.m₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.Q₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.F₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.φ₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (ΠW (suc K) B) γ₁₃)
               (c₃ : AtModel.SrcL (CQE.Sp.AtD.AtW.H₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.m₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.Q₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.F₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.φ₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (suc K) B (AtModel.PtLeaf (CQE.Sp.AtD.AtW.H₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.m₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.Q₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.F₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.φ₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (suc K) t') γᵣ₃ ⊤ (λ _ → ω₃) c₁₃)
               (hP₂ : (v : AtModel.I₁.⟦_⟧C ((CQE.Sp.AtD.AtW.H₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.m₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.Q₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.F₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.φ₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) (Γ ▷W suc K))
                    → isProp (AtModel.I₁.⟦_⟧T ((CQE.Sp.AtD.AtW.H₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.m₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.Q₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.F₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.φ₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) B v))
               (c₁₂ : AtModel.I₁.⟦_⟧T ((CQE.Sp.AtD.AtW.H₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.m₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.Q₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.F₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.φ₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) (ΠW (suc K) B) γ₁₂)
               (c₂ : AtModel.SrcL ((CQE.Sp.AtD.AtW.H₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.m₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.Q₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.F₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.φ₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) (suc K) B
                       (AtModel.PtLeaf ((CQE.Sp.AtD.AtW.H₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.m₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.Q₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.F₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.φ₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) (suc K) t') γᵣ₂ ⊤ (λ _ → ω₂) c₁₂)
               (y₃ : CQSI.Rd.AtPt.TopF (CQE.Sp.AtD.AtW.H₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.m₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.Q₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.F₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.φ₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) finDec fzero (fsuc fzero) r₃ K B t' c₁₃)
               (y₂ : CQSI.Rd.AtPt.TopF ((CQE.Sp.AtD.AtW.H₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.m₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.Q₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.F₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.φ₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) finDec fzero (fsuc fzero) r₂ K B t' c₁₂)
             → y₃ ≡ CQR.Br.AtPt.Top2T (CQE.Sp.AtD.AtW.H₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.m₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.Q₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.F₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.φ₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) finDec fzero (fsuc fzero) r₃ K B t' c₁₃
                      (CQR.Br.AtPt.RtC (CQE.Sp.AtD.AtW.H₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.m₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.Q₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.F₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.φ₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) finDec fzero (fsuc fzero) r₃ K B t' c₁₃ c₃)
             → y₂ ≡ CQR.Br.AtPt.Top2T ((CQE.Sp.AtD.AtW.H₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.m₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.Q₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.F₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.φ₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) finDec fzero (fsuc fzero) r₂ K B t' c₁₂
                      (CQR.Br.AtPt.RtC ((CQE.Sp.AtD.AtW.H₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.m₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.Q₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.F₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.φ₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) finDec fzero (fsuc fzero) r₂ K B t' c₁₂ c₂)
             → y₂
               ≡ fst (CQSI.Rd.AtPt.teF ((CQE.Sp.AtD.AtW.H₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.m₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.Q₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.F₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.φ₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) finDec fzero (fsuc fzero) r₂ K B t' c₁₂)
                     (fst (CQSI.Rd.AtPt.siRt ((CQE.Sp.AtD.AtW.H₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.m₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.Q₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.F₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.φ₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) finDec fzero (fsuc fzero) r₂ K B t' hP₂ c₁₂)
                          (fst (CQE.Sp.AtD.AtW.coreK k n hn' X' F' φ' hM t p w nIc nIU nIT K B t' bt γ₃ γ₂ γᴺ)
                               (inv (CQSI.Rd.AtPt.siRt (CQE.Sp.AtD.AtW.H₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.m₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.Q₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.F₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.φ₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) finDec fzero (fsuc fzero) r₃ K B t' hP₃ c₁₃)
                                    (inv (CQSI.Rd.AtPt.teF (CQE.Sp.AtD.AtW.H₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.m₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.Q₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.F₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.φ₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) finDec fzero (fsuc fzero) r₃ K B t' c₁₃)
                                         y₃))
                               θ))
             → CQT.Sp.AtD.AtL.AtC.HypK k n hn' X' F' φ' hM t p w θ nIc nIU nIT ιc imNS imTL γ₃ γ₂ γᴺ K B t' bt
                 (AtModel.partT ((CQE.Sp.AtD.AtW.H₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.m₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.Q₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.F₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.φ₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) (suc K) t' hP₂ r₂ c₁₂ c₂)
                 (AtModel.partT (CQE.Sp.AtD.AtW.H₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.m₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.Q₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.F₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.φ₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (suc K) t' hP₃ r₃ c₁₃ c₃)
        hypS K B t' bt hP₃ c₁₃ c₃ hP₂ c₁₂ c₂ y₃ y₂ e₃ e₂ h =
          toHyp K B t' bt
            (AtModel.partT ((CQE.Sp.AtD.AtW.H₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.m₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.Q₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.F₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.φ₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) (suc K) t' hP₂ r₂ c₁₂ c₂)
            (AtModel.partT (CQE.Sp.AtD.AtW.H₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.m₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.Q₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.F₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.φ₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (suc K) t' hP₃ r₃ c₁₃ c₃)
            (CQR.injLem
               (CQSI.Rd.AtPt.siRt (CQE.Sp.AtD.AtW.H₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.m₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.Q₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.F₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.φ₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) finDec fzero (fsuc fzero) r₃ K B t' hP₃ c₁₃)
               (CQSI.Rd.AtPt.teF (CQE.Sp.AtD.AtW.H₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.m₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.Q₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.F₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.φ₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) finDec fzero (fsuc fzero) r₃ K B t' c₁₃)
               (CQSI.Rd.AtPt.siRt ((CQE.Sp.AtD.AtW.H₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.m₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.Q₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.F₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.φ₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) finDec fzero (fsuc fzero) r₂ K B t' hP₂ c₁₂)
               (CQSI.Rd.AtPt.teF ((CQE.Sp.AtD.AtW.H₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.m₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.Q₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.F₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.φ₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) finDec fzero (fsuc fzero) r₂ K B t' c₁₂)
               (λ X → fst (CQE.Sp.AtD.AtW.coreK k n hn' X' F' φ' hM t p w nIc nIU nIT K B t' bt γ₃ γ₂ γᴺ) X θ)
               (e₃ ∙ CQR.Br.AtPt.top2S (CQE.Sp.AtD.AtW.H₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.m₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.Q₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.F₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.φ₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) finDec fzero (fsuc fzero) r₃ K B t' hP₃ c₁₃ c₃)
               (e₂ ∙ CQR.Br.AtPt.top2S ((CQE.Sp.AtD.AtW.H₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.m₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.Q₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.F₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.φ₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) finDec fzero (fsuc fzero) r₂ K B t' hP₂ c₁₂ c₂)
               h)

        -- The graph lemma from the hypothesis, generic in the body (level
        -- 0) and in the length (levels n + 1): Tower.Step13.nrelTop2θ.
        top2Z : (B : Ty (Γ ▷W suc zero)) (t' : Tw (fstW (suc zero)) B) (bt : CQB.baseTgt t' ≡ˢ CQB.lastW (suc zero))
               (hP₃ : (v : AtModel.I₁.⟦_⟧C (CQE.Sp.AtD.AtW.H₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.m₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.Q₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.F₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.φ₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (Γ ▷W suc zero)) → isProp (AtModel.I₁.⟦_⟧T (CQE.Sp.AtD.AtW.H₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.m₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.Q₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.F₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.φ₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) B v))
               (c₁₃ : AtModel.I₁.⟦_⟧T (CQE.Sp.AtD.AtW.H₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.m₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.Q₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.F₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.φ₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (ΠW (suc zero) B) γ₁₃)
               (c₃ : AtModel.SrcL (CQE.Sp.AtD.AtW.H₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.m₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.Q₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.F₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.φ₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (suc zero) B (AtModel.PtLeaf (CQE.Sp.AtD.AtW.H₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.m₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.Q₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.F₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.φ₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (suc zero) t') γᵣ₃ ⊤ (λ _ → ω₃) c₁₃)
               (hP₂ : (v : AtModel.I₁.⟦_⟧C ((CQE.Sp.AtD.AtW.H₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.m₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.Q₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.F₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.φ₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) (Γ ▷W suc zero))
                    → isProp (AtModel.I₁.⟦_⟧T ((CQE.Sp.AtD.AtW.H₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.m₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.Q₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.F₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.φ₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) B v))
               (c₁₂ : AtModel.I₁.⟦_⟧T ((CQE.Sp.AtD.AtW.H₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.m₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.Q₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.F₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.φ₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) (ΠW (suc zero) B) γ₁₂)
               (c₂ : AtModel.SrcL ((CQE.Sp.AtD.AtW.H₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.m₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.Q₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.F₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.φ₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) (suc zero) B
                       (AtModel.PtLeaf ((CQE.Sp.AtD.AtW.H₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.m₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.Q₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.F₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.φ₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) (suc zero) t') γᵣ₂ ⊤ (λ _ → ω₂) c₁₂)
               (y₃ : CQSI.Rd.AtPt.TopRt (CQE.Sp.AtD.AtW.H₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.m₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.Q₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.F₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.φ₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) finDec fzero (fsuc fzero) r₃ zero B t' c₁₃)
               (y₂ : CQSI.Rd.AtPt.TopRt ((CQE.Sp.AtD.AtW.H₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.m₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.Q₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.F₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.φ₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) finDec fzero (fsuc fzero) r₂ zero B t' c₁₂)
             → y₃ ≡ CQR.Br.AtPt.PreT (CQE.Sp.AtD.AtW.H₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.m₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.Q₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.F₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.φ₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) finDec fzero (fsuc fzero) r₃ zero B t' c₁₃
                      (CQR.Br.AtPt.RtC (CQE.Sp.AtD.AtW.H₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.m₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.Q₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.F₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.φ₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) finDec fzero (fsuc fzero) r₃ zero B t' c₁₃ c₃)
             → y₂ ≡ CQR.Br.AtPt.PreT ((CQE.Sp.AtD.AtW.H₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.m₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.Q₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.F₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.φ₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) finDec fzero (fsuc fzero) r₂ zero B t' c₁₂
                      (CQR.Br.AtPt.RtC ((CQE.Sp.AtD.AtW.H₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.m₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.Q₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.F₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.φ₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) finDec fzero (fsuc fzero) r₂ zero B t' c₁₂ c₂)
             → y₂
               ≡ fst (CQSI.Rd.AtPt.siRt ((CQE.Sp.AtD.AtW.H₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.m₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.Q₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.F₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.φ₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) finDec fzero (fsuc fzero) r₂ zero B t' hP₂ c₁₂)
                     (fst (CQE.Sp.AtD.AtW.coreK k n hn' X' F' φ' hM t p w nIc nIU nIT zero B t' bt γ₃ γ₂ γᴺ)
                          (inv (CQSI.Rd.AtPt.siRt (CQE.Sp.AtD.AtW.H₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.m₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.Q₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.F₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.φ₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) finDec fzero (fsuc fzero) r₃ zero B t' hP₃ c₁₃)
                               y₃)
                          θ)
             → CQT.Sp.AtD.AtL.AtC.Top2F k n hn' X' F' φ' hM t p w θ nIc nIU nIT ιc imNS imTL (suc zero) B (γᴺ θ)
                 (AtModel.partT ((CQE.Sp.AtD.AtW.H₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.m₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.Q₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.F₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.φ₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) (suc zero) t' hP₂ r₂ c₁₂ c₂)
                 (AtModel.partT (CQE.Sp.AtD.AtW.H₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.m₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.Q₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.F₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.φ₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (suc zero) t' hP₃ r₃ c₁₃ c₃)
        top2Z B t' bt hP₃ c₁₃ c₃ hP₂ c₁₂ c₂ y₃ y₂ e₃ e₂ h =
          CQT.Sp.AtD.AtL.AtC.nrelTop2θ k n hn' X' F' φ' hM t p w θ nIc nIU nIT ιc imNS imTL γ₃ γ₂ γᴺ zero B t' bt
            (AtModel.partT ((CQE.Sp.AtD.AtW.H₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.m₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.Q₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.F₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.φ₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) (suc zero) t' hP₂ r₂ c₁₂ c₂) (AtModel.partT (CQE.Sp.AtD.AtW.H₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.m₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.Q₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.F₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.φ₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (suc zero) t' hP₃ r₃ c₁₃ c₃)
            (hyp0 B t' bt hP₃ c₁₃ c₃ hP₂ c₁₂ c₂ y₃ y₂ e₃ e₂ h)

        top2K : (K : ℕᵉ) (B : Ty (Γ ▷W suc K)) (t' : Tw (fstW (suc K)) B) (bt : CQB.baseTgt t' ≡ˢ CQB.lastW (suc K))
               (hP₃ : (v : AtModel.I₁.⟦_⟧C (CQE.Sp.AtD.AtW.H₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.m₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.Q₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.F₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.φ₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (Γ ▷W suc K)) → isProp (AtModel.I₁.⟦_⟧T (CQE.Sp.AtD.AtW.H₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.m₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.Q₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.F₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.φ₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) B v))
               (c₁₃ : AtModel.I₁.⟦_⟧T (CQE.Sp.AtD.AtW.H₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.m₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.Q₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.F₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.φ₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (ΠW (suc K) B) γ₁₃)
               (c₃ : AtModel.SrcL (CQE.Sp.AtD.AtW.H₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.m₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.Q₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.F₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.φ₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (suc K) B (AtModel.PtLeaf (CQE.Sp.AtD.AtW.H₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.m₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.Q₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.F₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.φ₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (suc K) t') γᵣ₃ ⊤ (λ _ → ω₃) c₁₃)
               (hP₂ : (v : AtModel.I₁.⟦_⟧C ((CQE.Sp.AtD.AtW.H₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.m₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.Q₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.F₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.φ₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) (Γ ▷W suc K))
                    → isProp (AtModel.I₁.⟦_⟧T ((CQE.Sp.AtD.AtW.H₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.m₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.Q₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.F₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.φ₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) B v))
               (c₁₂ : AtModel.I₁.⟦_⟧T ((CQE.Sp.AtD.AtW.H₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.m₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.Q₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.F₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.φ₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) (ΠW (suc K) B) γ₁₂)
               (c₂ : AtModel.SrcL ((CQE.Sp.AtD.AtW.H₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.m₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.Q₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.F₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.φ₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) (suc K) B
                       (AtModel.PtLeaf ((CQE.Sp.AtD.AtW.H₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.m₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.Q₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.F₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.φ₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) (suc K) t') γᵣ₂ ⊤ (λ _ → ω₂) c₁₂)
               (y₃ : CQSI.Rd.AtPt.TopF (CQE.Sp.AtD.AtW.H₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.m₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.Q₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.F₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.φ₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) finDec fzero (fsuc fzero) r₃ K B t' c₁₃)
               (y₂ : CQSI.Rd.AtPt.TopF ((CQE.Sp.AtD.AtW.H₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.m₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.Q₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.F₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.φ₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) finDec fzero (fsuc fzero) r₂ K B t' c₁₂)
             → y₃ ≡ CQR.Br.AtPt.Top2T (CQE.Sp.AtD.AtW.H₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.m₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.Q₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.F₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.φ₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) finDec fzero (fsuc fzero) r₃ K B t' c₁₃
                      (CQR.Br.AtPt.RtC (CQE.Sp.AtD.AtW.H₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.m₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.Q₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.F₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.φ₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) finDec fzero (fsuc fzero) r₃ K B t' c₁₃ c₃)
             → y₂ ≡ CQR.Br.AtPt.Top2T ((CQE.Sp.AtD.AtW.H₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.m₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.Q₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.F₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.φ₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) finDec fzero (fsuc fzero) r₂ K B t' c₁₂
                      (CQR.Br.AtPt.RtC ((CQE.Sp.AtD.AtW.H₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.m₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.Q₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.F₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.φ₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) finDec fzero (fsuc fzero) r₂ K B t' c₁₂ c₂)
             → y₂
               ≡ fst (CQSI.Rd.AtPt.teF ((CQE.Sp.AtD.AtW.H₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.m₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.Q₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.F₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.φ₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) finDec fzero (fsuc fzero) r₂ K B t' c₁₂)
                     (fst (CQSI.Rd.AtPt.siRt ((CQE.Sp.AtD.AtW.H₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.m₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.Q₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.F₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.φ₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) finDec fzero (fsuc fzero) r₂ K B t' hP₂ c₁₂)
                          (fst (CQE.Sp.AtD.AtW.coreK k n hn' X' F' φ' hM t p w nIc nIU nIT K B t' bt γ₃ γ₂ γᴺ)
                               (inv (CQSI.Rd.AtPt.siRt (CQE.Sp.AtD.AtW.H₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.m₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.Q₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.F₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.φ₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) finDec fzero (fsuc fzero) r₃ K B t' hP₃ c₁₃)
                                    (inv (CQSI.Rd.AtPt.teF (CQE.Sp.AtD.AtW.H₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.m₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.Q₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.F₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.φ₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) finDec fzero (fsuc fzero) r₃ K B t' c₁₃)
                                         y₃))
                               θ))
             → CQT.Sp.AtD.AtL.AtC.Top2F k n hn' X' F' φ' hM t p w θ nIc nIU nIT ιc imNS imTL (suc K) B (γᴺ θ)
                 (AtModel.partT ((CQE.Sp.AtD.AtW.H₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.m₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.Q₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.F₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.φ₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) (suc K) t' hP₂ r₂ c₁₂ c₂)
                 (AtModel.partT (CQE.Sp.AtD.AtW.H₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.m₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.Q₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.F₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.φ₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (suc K) t' hP₃ r₃ c₁₃ c₃)
        top2K K B t' bt hP₃ c₁₃ c₃ hP₂ c₁₂ c₂ y₃ y₂ e₃ e₂ h =
          CQT.Sp.AtD.AtL.AtC.nrelTop2θ k n hn' X' F' φ' hM t p w θ nIc nIU nIT ιc imNS imTL γ₃ γ₂ γᴺ K B t' bt
            (AtModel.partT ((CQE.Sp.AtD.AtW.H₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.m₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.Q₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.F₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.φ₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) (suc K) t' hP₂ r₂ c₁₂ c₂) (AtModel.partT (CQE.Sp.AtD.AtW.H₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.m₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.Q₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.F₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.φ₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (suc K) t' hP₃ r₃ c₁₃ c₃)
            (hypS K B t' bt hP₃ c₁₃ c₃ hP₂ c₁₂ c₂ y₃ y₂ e₃ e₂ h)

      ----------------------------------------------------------------
      -- At the levels' cells.

      -- A level's cell, and its Top2 part (Sec.sec2 after Tele.spl).
      Ac₃ : (i : ℕᵉ) (g : (CQE.Sp.AtD.AtW.G₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (suc i)) → (CQE.Sp.AtD.AtW.Pc₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) i ((CQE.Sp.AtD.AtW.pr₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) i g) → Set
      Ac₃ = Tele.Ac (CQE.Sp.AtD.AtW.O₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.H₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.m₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.Q₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.F₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.φ₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) finDec fzero

      Ac₂ : (θ′ : Δ₊ (suc M) n) (i : ℕᵉ) (g : (CQE.Sp.AtD.AtW.G₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ′ (suc i)) → (CQE.Sp.AtD.AtW.Pc₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ′ i ((CQE.Sp.AtD.AtW.pr₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ′ i g) → Set
      Ac₂ θ′ = Tele.Ac (CQE.Sp.AtD.AtW.O₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) ((CQE.Sp.AtD.AtW.H₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ′) ((CQE.Sp.AtD.AtW.m₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ′) ((CQE.Sp.AtD.AtW.Q₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ′) ((CQE.Sp.AtD.AtW.F₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ′) ((CQE.Sp.AtD.AtW.φ₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ′) finDec fzero

      Top2c₃ : (i : ℕᵉ) (g : (CQE.Sp.AtD.AtW.G₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (suc i)) (π : (CQE.Sp.AtD.AtW.Pc₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) i ((CQE.Sp.AtD.AtW.pr₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) i g)) → Ac₃ i g π
             → CQE.Sp.AtD.AtW.Top2₃ k n hn' X' F' φ' hM t p w nIc nIU nIT i g π
      Top2c₃ i g π c =
        fst (fst (Sec.sec2 (CQE.Sp.AtD.AtW.O₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.H₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.m₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.Q₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.F₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.φ₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) finDec fzero (fsuc fzero) i g π)
                 (fst (fst (Tele.spl (CQE.Sp.AtD.AtW.O₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.H₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.m₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.Q₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.F₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.φ₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) finDec fzero i g π) c)))

      Top2c₂ : (θ′ : Δ₊ (suc M) n) (i : ℕᵉ) (g : (CQE.Sp.AtD.AtW.G₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ′ (suc i)) (π : (CQE.Sp.AtD.AtW.Pc₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ′ i ((CQE.Sp.AtD.AtW.pr₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ′ i g)) → Ac₂ θ′ i g π
             → CQE.Sp.AtD.AtW.Top2₂ k n hn' X' F' φ' hM t p w nIc nIU nIT θ′ i g π
      Top2c₂ θ′ i g π c =
        fst (fst (Sec.sec2 (CQE.Sp.AtD.AtW.O₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) ((CQE.Sp.AtD.AtW.H₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ′) ((CQE.Sp.AtD.AtW.m₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ′) ((CQE.Sp.AtD.AtW.Q₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ′) ((CQE.Sp.AtD.AtW.F₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ′) ((CQE.Sp.AtD.AtW.φ₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ′) finDec fzero (fsuc fzero) i g π)
                 (fst (fst (Tele.spl (CQE.Sp.AtD.AtW.O₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) ((CQE.Sp.AtD.AtW.H₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ′) ((CQE.Sp.AtD.AtW.m₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ′) ((CQE.Sp.AtD.AtW.Q₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ′) ((CQE.Sp.AtD.AtW.F₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ′) ((CQE.Sp.AtD.AtW.φ₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ′) finDec fzero i g π) c)))

      -- Levels n + 1: the graph lemma from the tower's pointwise
      -- hypothesis, at R2levθ's points (the implicit points spelled as
      -- BR₃/BR₂ spell them).  Level 0's analogue (R2levθ zero's
      -- unfolding against hyp0's form at the closed body) did not check
      -- in 3 minutes and 6 GB; see the report.
      top2Suc : (i : ℕᵉ) (g₃ : (CQE.Sp.AtD.AtW.G₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (suc (suc i))) (π₃ : (CQE.Sp.AtD.AtW.Pc₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (suc i) ((CQE.Sp.AtD.AtW.pr₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (suc i) g₃)) (γ₃ : (CQE.Sp.AtD.AtW.I₃C k n hn' X' F' φ' hM t p w nIc nIU nIT) (Γₖ (suc i)))
                (r₃ : CQE.Sp.AtD.AtW.BR₃ k n hn' X' F' φ' hM t p w nIc nIU nIT (suc i) g₃ π₃ γ₃) (hP₃ : CQE.Sp.AtD.AtW.HP₃ k n hn' X' F' φ' hM t p w nIc nIU nIT (suc i))
                (g₂ : (θ′ : Δ₊ (suc M) n) → (CQE.Sp.AtD.AtW.G₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ′ (suc (suc i)))
                (π₂ : (θ′ : Δ₊ (suc M) n) → (CQE.Sp.AtD.AtW.Pc₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ′ (suc i) ((CQE.Sp.AtD.AtW.pr₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ′ (suc i) (g₂ θ′)))
                (γ₂ : (θ′ : Δ₊ (suc M) n) → (CQE.Sp.AtD.AtW.I₂C k n hn' X' F' φ' hM t p w nIc nIU nIT) θ′ (Γₖ (suc i)))
                (r₂ : (θ′ : Δ₊ (suc M) n) → CQE.Sp.AtD.AtW.BR₂ k n hn' X' F' φ' hM t p w nIc nIU nIT θ′ (suc i) (g₂ θ′) (π₂ θ′) (γ₂ θ′))
                (hP₂ : (θ′ : Δ₊ (suc M) n) → CQE.Sp.AtD.AtW.HP₂ k n hn' X' F' φ' hM t p w nIc nIU nIT θ′ (suc i))
                (γᴺ : (θ′ : Δ₊ (suc M) n) → (CQE.Sp.AtD.AtW.NC k n hn' X' F' φ' hM t p w nIc nIU nIT) θ′ (Γₖ (suc i)) (γ₂ θ′) γ₃)
                (c₃ : Ac₃ (suc i) g₃ π₃) (c₂ : Ac₂ θ (suc i) (g₂ θ) (π₂ θ))
              → Top2c₂ θ (suc i) (g₂ θ) (π₂ θ) c₂
                ≡ fst (CQE.Sp.AtD.AtW.R2levθ k n hn' X' F' φ' hM t p w nIc nIU nIT (suc i) g₃ π₃ γ₃ r₃ hP₃ g₂ π₂ γ₂ r₂ hP₂ γᴺ) (Top2c₃ (suc i) g₃ π₃ c₃) θ
              → CQT.Sp.AtD.AtL.AtC.Top2F k n hn' X' F' φ' hM t p w θ nIc nIU nIT ιc imNS imTL (suc (Lvl.m (tower i))) (Lvl.B (tower (suc i))) (γᴺ θ)
                  (AtModel.partT ((CQE.Sp.AtD.AtW.H₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.m₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.Q₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.F₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.φ₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) (suc (Lvl.m (tower i))) (NC.bodyTw (suc i)) (hP₂ θ) (r₂ θ) (snd (fst (g₂ θ))) c₂)
                  (AtModel.partT (CQE.Sp.AtD.AtW.H₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.m₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.Q₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.F₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.φ₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (suc (Lvl.m (tower i))) (NC.bodyTw (suc i)) hP₃ r₃ (snd (fst g₃)) c₃)
      top2Suc i g₃ π₃ γ₃ r₃ hP₃ g₂ π₂ γ₂ r₂ hP₂ γᴺ c₃ c₂ h =
        top2K {Γₖ (suc i)} γ₃ γ₂ γᴺ
          {fst (fst g₃)} {fst (fst (snd g₃))} {Tele.cpe (CQE.Sp.AtD.AtW.O₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.H₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.m₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.Q₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.F₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) (CQE.Sp.AtD.AtW.φ₃ k n hn' X' F' φ' hM t p w nIc nIU nIT) finDec fzero (suc i) g₃ π₃} {fst (snd (snd g₃))} r₃
          {fst (fst (g₂ θ))} {fst (fst (snd (g₂ θ)))} {Tele.cpe (CQE.Sp.AtD.AtW.O₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) ((CQE.Sp.AtD.AtW.H₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.m₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.Q₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.F₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) ((CQE.Sp.AtD.AtW.φ₂ k n hn' X' F' φ' hM t p w nIc nIU nIT) θ) finDec fzero (suc i) (g₂ θ) (π₂ θ)}
          {fst (snd (snd (g₂ θ)))} (r₂ θ)
          (Lvl.m (tower i)) (Lvl.B (tower (suc i))) (NC.bodyTw (suc i)) (CQB.bodyTgt (suc i))
          hP₃ (snd (fst g₃)) c₃ (hP₂ θ) (snd (fst (g₂ θ))) c₂
          (Top2c₃ (suc i) g₃ π₃ c₃) (Top2c₂ θ (suc i) (g₂ θ) (π₂ θ) c₂) refl refl h
