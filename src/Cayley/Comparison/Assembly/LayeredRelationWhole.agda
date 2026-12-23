{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- The layered relation at a face over the whole cone of its label, with
-- labels and paths as its first two layers, and its free faces.
--
-- DG z is the data through the face θ at any cone z of the label.  The
-- labels' layer is contractible without hypotheses; those at the paths and
-- at the cells are assumed here.
--
--   dEG : DG z ≃ Rel K (lay z)     (Assembly.LayeredRelation.relC, then one
--                                   transport along layCE's ε at the cells);
--   ffK : K has a free face in every layer, if it has one at the paths and
--         at the cells.  At the labels this is proved (labContr: the
--         layer-0 paths q make the labels a based path space at t ∘ θ).
--         Assembly.ConeStepFields supplies the other two from (H1)
--         (Assembly.LayeredRelation.Sup).
--
-- Over the cone's (R1) at every label (rB), and the hypotheses of the second
-- peel at every label (hTG, the first peel's (R1); WG,
-- Assembly.FaceRelation's tower StT at rB, which quantifies only over the
-- points of the label cone's ⊤-model over its own lower cells λs, through
-- their top parts τ).  DG reads WG at the cells' top part fst cs.
------------------------------------------------------------------------

open import Cayley.Correctness.Translation.Words using (ℕᵉ ; suc)

module Cayley.Comparison.Assembly.LayeredRelationWhole (k : ℕᵉ) where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences using (Σ-fib ; trE)
open import Cayley.Foundations.IteratedIdentity using (contr-≃)
open import Cayley.Instances.SemiSimplicialTypes using (_<_ ; fzero ; fsuc ; Δ₊ ; Δ₊-comp)
open import Cayley.Comparison.CayleySide.TruncatedData using (Ob)
open import Cayley.Correctness.Translation.Levels using (⌈_⌉)
import Cayley.Comparison.CayleySide.TruncatedTypes as SL
import Cayley.Recursion.Step as RCo
open import Cayley.Comparison.DependentSide.Layers using (Tel ; RelT ; Rel ; FFL ; ΠΣE ; Πcontr)
open import Cayley.Comparison.Assembly.LayeredCones using (module Layers)
import Cayley.Comparison.Assembly.ConePeeling as ConePeeling
import Cayley.Comparison.Assembly.FaceRelation as KTh
import Cayley.Comparison.Assembly.LayeredRelation as KTop
open ConePeeling k using (M)
open KTh k using (module TTk)

module AtD (n : ℕ) (hn' : suc M < n) (X' : Ob (suc M) → Set)
  (F' : (a b : Ob (suc M)) → SL.Δ≤ (suc M) a b → RCo.Fam (Ob (suc M)) (λ a _ → X' a) a b)
  (φ' : (a b c : Ob (suc M)) (g : SL.Δ≤ (suc M) b c) (f : SL.Δ≤ (suc M) a b)
      → F' a c (SL.Δ≤-comp (suc M) a b c g f)
      ≡ RCo.famcomp (Ob (suc M)) (λ a _ → X' a) a b c (F' b c g) (F' a b f))
  (hM : M < suc M) where

  module KT0 = KTop.AtD k n hn' X' F' φ' hM
  module A = KT0.A

  -- The label cone's layers, in Assembly.ConePeeling's spelling.
  module LyB = Layers k (suc M) hM A.X A.F A.φ

  module AtC (t : A.Sm.Ftop) (p : A.Sm.φtop t) (ρs : A.Sm.AtTop.R1c t p) (λs : A.Sm.TS.Pc k A.Sm.gs) where

    module C1 = KT0.AtC t p ρs λs

    -- The labels' layer: a based path space at t ∘ θ.
    labContr : (θ : Δ₊ (suc M) n) → isContr (Σ A.Tp.Ftop (TTk.AtTheta.Qθ n θ A.X A.F A.φ t))
    labContr θ =
      contr-≃ (ΠΣE {I = Ob M} {C = λ b → A.G1.Gr fzero (fsuc b) → A.X b}
                   {R = λ b f → (g : A.G1.Gr fzero (fsuc b)) → t b (Δ₊-comp θ g) ≡ f g})
              (Πcontr (λ b → contr-≃ (ΠΣE {I = A.G1.Gr fzero (fsuc b)} {C = λ _ → A.X b} {R = λ g x → t b (Δ₊-comp θ g) ≡ x})
                                    (Πcontr (λ g → singl-contr (t b (Δ₊-comp θ g))))))

    module KAll (θ : Δ₊ (suc M) n)
                (rB : (tz : A.Tp.Ftop) (pz : A.Tp.φtop tz) → A.Tp.AtTop.R1c tz pz)
                (hTG : (tz : A.Tp.Ftop) (pz : A.Tp.φtop tz) (q : TTk.AtTheta.Qθ n θ A.X A.F A.φ t tz) → C1.C0.ThG.R1T θ tz pz q (rB tz pz))
                (WG : (tz : A.Tp.Ftop) (pz : A.Tp.φtop tz) (q : TTk.AtTheta.Qθ n θ A.X A.F A.φ t tz)
                    → C1.C0.ThG.StT θ tz pz q (rB tz pz) (hTG tz pz q))
                (μ : C1.Cμ) where

      module Tz (tz : A.Tp.Ftop) (pz : A.Tp.φtop tz) (q : TTk.AtTheta.Qθ n θ A.X A.F A.φ t tz) =
        C1.ThT.Top θ tz pz q (rB tz pz) (hTG tz pz q) (WG tz pz q) μ

      TLK : Tel (suc (suc (suc ⌈ k ⌉)))
      TLK = LyB.TLc rB λs

      K : RelT (suc (suc (suc ⌈ k ⌉))) TLK
      K = (λ tz → TTk.AtTheta.Qθ n θ A.X A.F A.φ t tz) , (λ tz q → (λ pz → Tz.L0 tz pz q) , (λ pz r₁ → Tz.KC tz pz q r₁))

      -- The data through θ at a cone z of the label.
      DG : A.Tp.Cone rB λs → Set
      DG (tz , pz , cs) = Σ (TTk.AtTheta.Qθ n θ A.X A.F A.φ t tz) (λ q →
                            C1.C0.ThG.Θu θ tz pz q (rB tz pz) (hTG tz pz q) (WG tz pz q) cs μ)

      dEG : (z : A.Tp.Cone rB λs) → DG z ≃ Rel (suc (suc (suc ⌈ k ⌉))) TLK K (fst (LyB.layE rB λs) z)
      dEG (tz , pz , cs) =
        ≃-sym (Σ-fib (λ q → Tz.relC tz pz q (inv (C1.C0.ThG.LY.layCE θ tz pz q (rB tz pz) k A.Tp.g⊤ A.Tp.gs (fst (rB tz pz)) λs) cs)
                          ● trE (λ c → C1.C0.ThG.Θu θ tz pz q (rB tz pz) (hTG tz pz q) (WG tz pz q) c μ)
                                (inv-ε (C1.C0.ThG.LY.layCE θ tz pz q (rB tz pz) k A.Tp.g⊤ A.Tp.gs (fst (rB tz pz)) λs) cs)))

      ffK : ((tz : A.Tp.Ftop) (q : TTk.AtTheta.Qθ n θ A.X A.F A.φ t tz) → isContr (Σ (A.Tp.φtop tz) (λ pz → Tz.L0 tz pz q)))
          → ((tz : A.Tp.Ftop) (pz : A.Tp.φtop tz) (q : TTk.AtTheta.Qθ n θ A.X A.F A.φ t tz) (r₁ : Tz.L0 tz pz q)
             → FFL (suc ⌈ k ⌉) (LyB.layP rB λs tz pz) (Tz.KC tz pz q r₁))
          → FFL (suc (suc (suc ⌈ k ⌉))) TLK K
      ffK hp hc = labContr θ , (λ tz q → hp tz q , (λ pz r₁ → hc tz pz q r₁))
