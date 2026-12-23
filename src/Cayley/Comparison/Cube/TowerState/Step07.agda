{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- The relation that the (R2) tower carries at one level projects to the one
-- at the level below, so the edge U → T′ steps.
--
--   nxG      generic in the (R2) tower's big data X, F, φ, nI
--            (TopParts.Tower.AtX): the (R2) tower's relation at x steps by
--            its context projection, fst (fst (outA (invX (suc i) …)
--            x)) ≡ fst (outA (invX i (pr …)) x).  Both sides compute through
--            TopParts.Invariant's step, whose round trip outA-inA gives the
--            path;
--   nx       the condition NxStepT of Step02, at the cube's point: nxG at
--            X := X', nI := the cube's nI, the point (Lpt λU, snd (E λU))
--            and x := fst (w θ).
------------------------------------------------------------------------

module Cayley.Comparison.Cube.TowerState.Step07 where

open import Cayley.Foundations.Prelude
open import Cayley.Instances.SemiSimplicialTypes using (_<_ ; fzero ; Δ₊)
open import Cayley.Comparison.CayleySide.TruncatedData using (Ob)
open import Cayley.Correctness.Translation.Words using (ℕᵉ ; suc)
import Cayley.Comparison.CayleySide.TruncatedTypes as SL
import Cayley.Recursion.Step as RCo
import Cayley.Comparison.Assembly.ConePeeling as ConePeeling
import Cayley.Comparison.Assembly.ConeGraphs as ConeGraphs
import Cayley.Comparison.Assembly.PeelingHypotheses as PHyp
import Cayley.Comparison.Assembly.LevelZeroSplit as LevelZeroSplit
import Cayley.Comparison.Cube.Setup.Vertices as BrC
import Cayley.Comparison.Naturality.SecondPeel.BigConeGlue as GlH
import Cayley.Comparison.Naturality.TopParts.Invariant as WI
import Cayley.Comparison.Naturality.TopParts.Tower as R2T
import Cayley.Comparison.Naturality.TopParts.Level as WLev
import Cayley.Comparison.Cube.TowerState.Step02 as KH

------------------------------------------------------------------------
-- Generic in the (R2) tower's data.

module Gen (j₀ : ℕᵉ) (X : LevelZeroSplit.ObB (PHyp.M j₀) → Set) (F : LevelZeroSplit.BigF (PHyp.M j₀) X)
           (φ : LevelZeroSplit.Bigφ (PHyp.M j₀) X F)
           (nI : X fzero → (a : Ob (suc (PHyp.M j₀))) → ConeGraphs.Gr (PHyp.M j₀) (suc (PHyp.M j₀)) a fzero → ⊥) where
  nxG : (i : ℕᵉ) (gX : (R2T.AtX.GX j₀ X F φ nI) (suc i)) (g⊤ : (R2T.AtX.A.B⊤.G j₀ X F φ nI) (suc i)) (gs : (R2T.AtX.GS j₀ X F φ nI) (suc i))
        (λ'' : (WI.AtX.RX.T.Ts.Pc j₀ X F φ nI) (suc i) gs)
        (τ'' : (WI.AtX.RX.CP.Tops j₀ X F φ nI) (suc i) gX gs ((R2T.AtX.r1X j₀ X F φ nI) (suc i) gX gs) λ'') (x : X fzero)
      → fst (fst ((WI.AtX.outA j₀ X F φ nI) ((R2T.AtX.invX j₀ X F φ nI) (suc i) gX g⊤ gs λ'' τ'') x))
      ≡ fst ((WI.AtX.outA j₀ X F φ nI) ((R2T.AtX.invX j₀ X F φ nI) i ((R2T.AtX.prX j₀ X F φ nI) i gX) ((R2T.AtX.A.B⊤.pr j₀ X F φ nI) i g⊤) ((R2T.AtX.prs j₀ X F φ nI) i gs) (fst λ'') (fst τ'')) x)
  nxG i gX g⊤ gs λ'' τ'' x =
    ap (λ H → fst (fst (H x)))
       ((WI.AtX.outA-inA j₀ X F φ nI) {suc i} {gX} {g⊤} {gs} {λ''} {τ''} {(λ v → (fst (PHyp.Big.ET.EvE j₀ X F φ (suc i) gX g⊤ gs ((R2T.AtX.r1X j₀ X F φ nI) (suc i) gX gs) (λ x' → (R2T.AtX.r1⊤ j₀ X F φ nI) x' (suc i) g⊤ gs) ((R2T.AtX.r2 j₀ X F φ nI) (suc i) gX g⊤ gs) λ'') τ'' v))} FF)
    where
      II = ((R2T.AtX.invX j₀ X F φ nI) i ((R2T.AtX.prX j₀ X F φ nI) i gX) ((R2T.AtX.A.B⊤.pr j₀ X F φ nI) i g⊤) ((R2T.AtX.prs j₀ X F φ nI) i gs) (fst λ'') (fst τ''))
      FF = λ y → (WI.AtX.AtX₂.stepX j₀ X F φ nI) y i gX g⊤ gs λ'' τ'' (fst (PHyp.Big.ET.EvE j₀ X F φ (suc i) gX g⊤ gs ((R2T.AtX.r1X j₀ X F φ nI) (suc i) gX gs) (λ x' → (R2T.AtX.r1⊤ j₀ X F φ nI) x' (suc i) g⊤ gs) ((R2T.AtX.r2 j₀ X F φ nI) (suc i) gX g⊤ gs) λ'') τ'' y)
                   ((WI.AtX.outA j₀ X F φ nI) II y)
                   (WLev.AtX.nrelTopK j₀ X F φ nI i gX g⊤ (WI.AtX.AtLvl.πX j₀ X F φ nI i gX g⊤ ((R2T.AtX.prs j₀ X F φ nI) i gs) (fst λ'') (fst τ'') (λ v → fst (fst (PHyp.Big.ET.EvE j₀ X F φ (suc i) gX g⊤ gs ((R2T.AtX.r1X j₀ X F φ nI) (suc i) gX gs) (λ x' → (R2T.AtX.r1⊤ j₀ X F φ nI) x' (suc i) g⊤ gs) ((R2T.AtX.r2 j₀ X F φ nI) (suc i) gX g⊤ gs) λ'') τ'' v)) II) (WI.AtX.AtLvl.π⊤ j₀ X F φ nI i gX g⊤ ((R2T.AtX.prs j₀ X F φ nI) i gs) (fst λ'') (fst τ'') (λ v → fst (fst (PHyp.Big.ET.EvE j₀ X F φ (suc i) gX g⊤ gs ((R2T.AtX.r1X j₀ X F φ nI) (suc i) gX gs) (λ x' → (R2T.AtX.r1⊤ j₀ X F φ nI) x' (suc i) g⊤ gs) ((R2T.AtX.r2 j₀ X F φ nI) (suc i) gX g⊤ gs) λ'') τ'' v)) II) (fst (WI.AtX.AtLvl.PX j₀ X F φ nI i gX g⊤ ((R2T.AtX.prs j₀ X F φ nI) i gs) (fst λ'') (fst τ'') (λ v → fst (fst (PHyp.Big.ET.EvE j₀ X F φ (suc i) gX g⊤ gs ((R2T.AtX.r1X j₀ X F φ nI) (suc i) gX gs) (λ x' → (R2T.AtX.r1⊤ j₀ X F φ nI) x' (suc i) g⊤ gs) ((R2T.AtX.r2 j₀ X F φ nI) (suc i) gX g⊤ gs) λ'') τ'' v)) II)) (snd (WI.AtX.AtLvl.PX j₀ X F φ nI i gX g⊤ ((R2T.AtX.prs j₀ X F φ nI) i gs) (fst λ'') (fst τ'') (λ v → fst (fst (PHyp.Big.ET.EvE j₀ X F φ (suc i) gX g⊤ gs ((R2T.AtX.r1X j₀ X F φ nI) (suc i) gX gs) (λ x' → (R2T.AtX.r1⊤ j₀ X F φ nI) x' (suc i) g⊤ gs) ((R2T.AtX.r2 j₀ X F φ nI) (suc i) gX g⊤ gs) λ'') τ'' v)) II)) (WI.AtX.AtLvl.P⊤ j₀ X F φ nI i gX g⊤ ((R2T.AtX.prs j₀ X F φ nI) i gs) (fst λ'') (fst τ'') (λ v → fst (fst (PHyp.Big.ET.EvE j₀ X F φ (suc i) gX g⊤ gs ((R2T.AtX.r1X j₀ X F φ nI) (suc i) gX gs) (λ x' → (R2T.AtX.r1⊤ j₀ X F φ nI) x' (suc i) g⊤ gs) ((R2T.AtX.r2 j₀ X F φ nI) (suc i) gX g⊤ gs) λ'') τ'' v)) II)
                      (snd (inv ((WI.AtX.RX.CP.E j₀ X F φ nI) (suc i) gX gs ((WI.AtX.RX.T.r1 j₀ X F φ nI) (suc i) gX gs)) (λ'' , τ'')))
                      y
                      (snd (inv ((WI.AtX.AtX₂.R⊤.CP.E j₀ X F φ nI) y (suc i) g⊤ gs ((WI.AtX.AtX₂.R⊤.T.r1 j₀ X F φ nI) y (suc i) g⊤ gs)) (λ'' , (fst (PHyp.Big.ET.EvE j₀ X F φ (suc i) gX g⊤ gs ((R2T.AtX.r1X j₀ X F φ nI) (suc i) gX gs) (λ x' → (R2T.AtX.r1⊤ j₀ X F φ nI) x' (suc i) g⊤ gs) ((R2T.AtX.r2 j₀ X F φ nI) (suc i) gX g⊤ gs) λ'') τ'' y))))
                      ( (WI.AtX.AtX₂.R⊤.topInv j₀ X F φ nI) y i g⊤ gs (λ'' , (fst (PHyp.Big.ET.EvE j₀ X F φ (suc i) gX g⊤ gs ((R2T.AtX.r1X j₀ X F φ nI) (suc i) gX gs) (λ x' → (R2T.AtX.r1⊤ j₀ X F φ nI) x' (suc i) g⊤ gs) ((R2T.AtX.r2 j₀ X F φ nI) (suc i) gX g⊤ gs) λ'') τ'' y))
                      ∙ refl
                      ∙ ap (λ z → fst (WI.AtX.AtLvl.R2L j₀ X F φ nI i gX g⊤ ((R2T.AtX.prs j₀ X F φ nI) i gs) (fst λ'') (fst τ'') (λ v → fst (fst (PHyp.Big.ET.EvE j₀ X F φ (suc i) gX g⊤ gs ((R2T.AtX.r1X j₀ X F φ nI) (suc i) gX gs) (λ x' → (R2T.AtX.r1⊤ j₀ X F φ nI) x' (suc i) g⊤ gs) ((R2T.AtX.r2 j₀ X F φ nI) (suc i) gX g⊤ gs) λ'') τ'' v)) II) z y) (sym ((WI.AtX.RX.topInv j₀ X F φ nI) i gX gs (λ'' , τ'')))))

------------------------------------------------------------------------
-- At the cube's point.

module Sp (k : ℕᵉ) where

  open ConePeeling k using (M)

  module AtD (n : ℕ) (hn' : suc M < n) (X' : Ob (suc M) → Set)
    (F' : (a b : Ob (suc M)) → SL.Δ≤ (suc M) a b → RCo.Fam (Ob (suc M)) (λ a _ → X' a) a b)
    (φ' : (a b c : Ob (suc M)) (g : SL.Δ≤ (suc M) b c) (f : SL.Δ≤ (suc M) a b)
        → F' a c (SL.Δ≤-comp (suc M) a b c g f)
        ≡ RCo.famcomp (Ob (suc M)) (λ a _ → X' a) a b c (F' b c g) (F' a b f)) where

    module AtL (t : ConePeeling.AtData.Sm.Ftop k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ'))
               (p : ConePeeling.AtData.Sm.φtop k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t)
               (w : (θ : Δ₊ (suc M) n) → Σ (X' fzero) (ConePeeling.AtData.Qθ k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') θ t))
               (θ : Δ₊ (suc M) n)
               (nIc : (a : Ob (suc M)) → ConeGraphs.Gr M n a fzero → ⊥)
               (nI : X' fzero → (a : Ob (suc M)) → ConeGraphs.Gr M (suc M) a fzero → ⊥)
               (nIT : (a : Ob (suc (suc M))) → ConeGraphs.Gr (suc M) n a fzero → ⊥)
               where

      nx : KH.Sp.AtD.AtL.NxStepT k n hn' X' F' φ' t p w θ nIc nI nIT
      nx i gU g⊤ gL λU =
        Gen.nxG k X' F' φ' nI i gU g⊤ gL (GlH.Sp.AtD.AtL.Lpt k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT (suc i) gU gL λU) (snd (fst ((GlH.Sp.AtD.AtL.XB.CP.E k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc i) gU gL ((GlH.Sp.AtD.AtL.XB.T.r1 k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc i) gU gL)) λU)) (fst (w θ))
