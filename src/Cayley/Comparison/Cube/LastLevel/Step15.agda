{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- At level 0, the equivalence of Tower.Step11 is the explicit composite of
-- TowerState.Step10, by refl.
--
--   eqZ      Tower.Step11.R2levθ zero is TowerState.Step10's E0G at level
--            0's closed body (Lvl.B (tower zero), NormalForms.Main.bodyTw
--            zero, Tower.Step09.bodyTgt zero), by refl, at any proof μ of
--            the fact that nothing maps into the top, and all points at μ.
--
-- The last level's q2 uses R2levθ at every level, 0 included, while the
-- lemma at level 0 (TowerState.Step10.top2Zero) takes its hypothesis in
-- E0G's form.  The comparison is cheap only with --lossy-unification, and is
-- therefore kept in a module of its own.
------------------------------------------------------------------------

module Cayley.Comparison.Cube.LastLevel.Step15 where

open import Cayley.Foundations.Prelude
open import Cayley.Instances.SemiSimplicialTypes using (_<_ ; fzero ; Δ₊)
open import Cayley.Comparison.CayleySide.TruncatedData using (Ob)
open import Cayley.Correctness.Syntax.Base using (module Syntax)
open Syntax
open import Cayley.Correctness.Translation.Words using (ℕᵉ ; zero ; suc)
open import Cayley.Correctness.Translation.Levels using (Γₖ)
import Cayley.Comparison.CayleySide.TruncatedTypes as SL
import Cayley.Recursion.Step as RCo
import Cayley.Comparison.Assembly.ConePeeling as ConePeeling
import Cayley.Comparison.Assembly.ConeGraphs as ConeGraphs
import Cayley.Comparison.Cube.Agreement.Main as Ag
import Cayley.Comparison.Naturality.SecondPeel.BigConeTower as HT
import Cayley.Comparison.Cube.Tower.Step11 as LE
import Cayley.Correctness.NormalForms.Main as NC
open import Cayley.Correctness.Translation.Tower using (Lvl ; module Lvl ; tower)
open import Cayley.Correctness.Translation.Words using ()
import Cayley.Comparison.Cube.TowerState.Step10 as CQKZ
open import Cayley.Comparison.Assembly.PeelingInstance using (module Tele ; finDec)
open import Cayley.Correctness.Translation.Tower using (Lvl ; module Lvl ; tower)
import Cayley.Correctness.NormalForms.Main as NC
import Cayley.Comparison.Cube.Tower.Step09 as CQB
module Sp (k : ℕᵉ) where

  open ConePeeling k using (M)

  module AtD (n : ℕ) (hn' : suc M < n) (X' : Ob (suc M) → Set)
    (F' : (a b : Ob (suc M)) → SL.Δ≤ (suc M) a b → RCo.Fam (Ob (suc M)) (λ a _ → X' a) a b)
    (φ' : (a b c : Ob (suc M)) (g : SL.Δ≤ (suc M) b c) (f : SL.Δ≤ (suc M) a b)
        → F' a c (SL.Δ≤-comp (suc M) a b c g f)
        ≡ RCo.famcomp (Ob (suc M)) (λ a _ → X' a) a b c (F' b c g) (F' a b f)) where

    module AtW (t : (ConePeeling.AtData.Sm.Ftop k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ'))) (p : (ConePeeling.AtData.Sm.φtop k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) t)
               (w : (θ : Δ₊ (suc M) n) → Σ (X' fzero) ((ConePeeling.AtData.Qθ k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) θ t))
               (nIc : (a : Ob (suc M)) → ConeGraphs.Gr M n a fzero → ⊥)
               (nIT : (a : Ob (suc (suc M))) → ConeGraphs.Gr (suc M) n a fzero → ⊥)
               (cs : (π : (ConePeeling.AtData.Sm.AtTop.T⊤.Pc k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) t p k ((ConePeeling.AtData.Sm.B⊤.pr k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) k (ConePeeling.AtData.Sm.g⊤ k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')))) → isContr ((ConePeeling.AtData.Sm.AtTop.T⊤.Rest k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) t p k (ConePeeling.AtData.Sm.g⊤ k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) π))
               (cb : (π : (ConePeeling.AtData.Bg.AtTop.T⊤.Pc k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) (HT.Sp.AtD.AtL.t' k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (HT.Sp.AtD.AtL.p' k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc k) ((ConePeeling.AtData.Bg.B⊤.pr k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) (suc k) (ConePeeling.AtData.Bg.g⊤ k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ'))))
                     → isContr ((ConePeeling.AtData.Bg.AtTop.T⊤.Rest k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) (HT.Sp.AtD.AtL.t' k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (HT.Sp.AtD.AtL.p' k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc k) (ConePeeling.AtData.Bg.g⊤ k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) π))
               (λb : (ConePeeling.AtData.Bg.TS.Pc k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) (suc k) (ConePeeling.AtData.Bg.gs k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')))
               (nI : X' fzero → (a : Ob (suc M)) → ConeGraphs.Gr M (suc M) a fzero → ⊥)
               (ν : (a : Ob (suc M)) → ConeGraphs.Gr M (suc M) a fzero → ⊥)
               (cz : (θ : Δ₊ (suc M) n) → (π : (ConePeeling.AtData.Tp.AtTop.T⊤.Pc k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) ((ConePeeling.AtData.Ftx k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) (fst (w θ))) ((ConePeeling.AtData.φtx k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) (fst (w θ))) k ((ConePeeling.AtData.Tp.B⊤.pr k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) k (ConePeeling.AtData.Tp.g⊤ k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')))) → isContr ((ConePeeling.AtData.Tp.AtTop.T⊤.Rest k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) ((ConePeeling.AtData.Ftx k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) (fst (w θ))) ((ConePeeling.AtData.φtx k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) (fst (w θ))) k (ConePeeling.AtData.Tp.g⊤ k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ')) π)) where

      -- R2levθ zero against E0G at level 0's closed body.
      eqZ : (μ : (a : Ob (suc M)) → ConeGraphs.Gr M (suc M) a fzero → ⊥) → (g₃ : (LE.Sp.AtD.AtW.G₃ k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc μ nIT) (suc zero)) (π₃ : (LE.Sp.AtD.AtW.Pc₃ k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc μ nIT) zero ((LE.Sp.AtD.AtW.pr₃ k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc μ nIT) zero g₃)) (γ₃ : (LE.Sp.AtD.AtW.I₃C k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc μ nIT) (Γₖ zero)) (r₃ : (LE.Sp.AtD.AtW.BR₃ k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc μ nIT) zero g₃ π₃ γ₃) (hP₃ : (LE.Sp.AtD.AtW.HP₃ k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc μ nIT) zero) (g₂ : (θ′ : Δ₊ (suc M) n) → (LE.Sp.AtD.AtW.G₂ k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc μ nIT) θ′ (suc zero)) (π₂ : (θ′ : Δ₊ (suc M) n) → (LE.Sp.AtD.AtW.Pc₂ k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc μ nIT) θ′ zero ((LE.Sp.AtD.AtW.pr₂ k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc μ nIT) θ′ zero (g₂ θ′))) (γ₂ : (θ′ : Δ₊ (suc M) n) → (LE.Sp.AtD.AtW.I₂C k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc μ nIT) θ′ (Γₖ zero)) (r₂ : (θ′ : Δ₊ (suc M) n) → (LE.Sp.AtD.AtW.BR₂ k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc μ nIT) θ′ zero (g₂ θ′) (π₂ θ′) (γ₂ θ′)) (hP₂ : (θ′ : Δ₊ (suc M) n) → (LE.Sp.AtD.AtW.HP₂ k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc μ nIT) θ′ zero) (γᴺ : (θ′ : Δ₊ (suc M) n) → (LE.Sp.AtD.AtW.NC k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc μ nIT) θ′ (Γₖ zero) (γ₂ θ′) γ₃) → (LE.Sp.AtD.AtW.R2levθ k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc μ nIT) zero g₃ π₃ γ₃ r₃ hP₃ g₂ π₂ γ₂ r₂ hP₂ γᴺ ≡ (CQKZ.Sp.AtD.AtW.G.E0G k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc μ nIT) {Γₖ zero} γ₃ γ₂ γᴺ {fst (fst g₃)} {fst (fst (snd g₃))} {(Tele.cpe (LE.Sp.AtD.AtW.O₂ k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc μ nIT) (LE.Sp.AtD.AtW.H₃ k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc μ nIT) (LE.Sp.AtD.AtW.m₃ k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc μ nIT) (LE.Sp.AtD.AtW.Q₃ k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc μ nIT) (LE.Sp.AtD.AtW.F₃ k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc μ nIT) (LE.Sp.AtD.AtW.φ₃ k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc μ nIT) finDec fzero) zero g₃ π₃} {fst (snd (snd g₃))} r₃ {λ θ′ → fst (fst (g₂ θ′))} {λ θ′ → fst (fst (snd (g₂ θ′)))} {λ θ′ → (Tele.cpe (LE.Sp.AtD.AtW.O₂ k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc μ nIT) ((LE.Sp.AtD.AtW.H₂ k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc μ nIT) θ′) ((LE.Sp.AtD.AtW.m₂ k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc μ nIT) θ′) ((LE.Sp.AtD.AtW.Q₂ k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc μ nIT) θ′) ((LE.Sp.AtD.AtW.F₂ k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc μ nIT) θ′) ((LE.Sp.AtD.AtW.φ₂ k n hn' X' F' φ' (Ag.Sp.AtD.hM k n hn' X' F' φ') t p w nIc μ nIT) θ′) finDec fzero) zero (g₂ θ′) (π₂ θ′)} {λ θ′ → fst (snd (snd (g₂ θ′)))} r₂ (Lvl.B (tower zero)) (NC.bodyTw zero) (CQB.bodyTgt zero) hP₃ (snd (fst g₃)) hP₂ (λ θ′ → snd (fst (g₂ θ′)))
      eqZ μ g₃ π₃ γ₃ r₃ hP₃ g₂ π₂ γ₂ r₂ hP₂ γᴺ = refl
