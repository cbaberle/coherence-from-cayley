{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- At a triangle of the face, the points of an interpreted context are its
-- points in the face's own model, under the hypotheses of OverModelData.
--
-- The face's model has three levels and the original four, so Step84 is used
-- to drop one.
--
--   LocG     over any family of maps ι, ι⁻ with round trips sec, ret (Seq)
--            between F i and the restriction of the level-3 part of G i, and
--            a level drop D i for G i (FaceRestriction.Step84.Drop): locCS i
--            σ : CS 3 (F i) σ ≃ CS 4 (G i) (τ ⊙ σ), from the closure maps
--            (CS 3 (Rτ Γ) σ is CS 3 Γ (τ ⊙ σ) on the nose) and seq-S, ∘-S,
--            id-S, the drop's up, dn-up, up-dn;
--   G.Q.locCS
--            LocG at Gen.Q.RR's ιC, ιC⁻, secC, retC and
--            FaceRestriction.Step84's dropI: for every context Γ of
--            Syntax.Base and 2-face σ of Δ^{d′},
--            CS 3 ⟦Γ⟧′ σ ≃ CS 4 ⟦Γ⟧₄ (τ ⊙ σ).
--
-- The round trips are passed as whole functions, once: a proof that
-- names Gen.Q.RR.secC or retC inside a chain of paths met their types
-- (which carry the recursion's clauses) at every link, past 200 s inside
-- Gen.Q; inferring either type alone takes about 11 s and 10 GB.  So
-- locCS's type names no clause, and an instance pays nothing for it.
------------------------------------------------------------------------

module Cayley.Comparison.Model.FaceRestriction.Step85 where

open import Cayley.Foundations.Prelude hiding (id ; _∘_)
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; suc ; Thᵉ ; _⊙ᵉ_ ; _≡ᶠ_ ; symᶠ ; trᶠ ; apᶠ)
open import Cayley.Comparison.Model.OuterSigma using (fstᵉ ; sndᵉ)
open import Cayley.Comparison.Model.Contexts using (CTw ; DTw ; CS ; module LvlR)
open import Cayley.Comparison.Model.Terms using (ext ; DSec) renaming (ε to εₜ)
open import Cayley.Comparison.Model.Reindexing using (CMap ; cmS)
open import Cayley.Comparison.Model.SectionMaps using (prod)
open import Cayley.Comparison.Model.MapComposition using (cm∘ ; idm ; ∘-S ; id-S)
open import Cayley.Comparison.Model.Conversions.Relations using (Seq ; seq-S)
open import Cayley.Comparison.Model.Interpretation.Composition using (module CompM)
open import Cayley.Comparison.Model.Interpretation.Base using (module IntM)
open import Cayley.Correctness.Syntax.Base using (module Syntax)
open import Cayley.Comparison.Model.FaceRestriction.Restriction using (module Restr)
open import Cayley.Comparison.Model.FaceRestriction.Step03 using (N3)
open import Cayley.Comparison.Model.FaceRestriction.Recursion using (N4)
open import Cayley.Comparison.Model.FaceRestriction.Step84 using (Drop ; dropI ; ᶠ→≡)
open import Cayley.Comparison.Model.FaceRestriction.Step55 using (module CompR)
open import Cayley.Comparison.Model.FaceRestriction.OverModelData using (EOTy ; EHTy ; HDnTy ; module Gen)

------------------------------------------------------------------------
-- Generically.

module LocG {d d' : ℕᵉ} (τ : Thᵉ (suc d') (suc d)) {I : SSet}
  (F : I → CTw N3 d') (G : I → CTw N4 d) (D : (i : I) → Drop (G i))
  (ι : (i : I) → CMap N3 (F i) (Restr.Rτ₃ τ (fstᵉ (G i))))
  (ι⁻ : (i : I) → CMap N3 (Restr.Rτ₃ τ (fstᵉ (G i))) (F i))
  (sec : (i : I) → Seq N3 (cm∘ N3 (ι i) (ι⁻ i)) (idm N3 (Restr.Rτ₃ τ (fstᵉ (G i)))))
  (ret : (i : I) → Seq N3 (cm∘ N3 (ι⁻ i) (ι i)) (idm N3 (F i))) where

  module Loc (i : I) (σ : Thᵉ N3 (suc d')) where

    dn : CS N4 (G i) (τ ⊙ᵉ σ) → CS N3 (fstᵉ (G i)) (τ ⊙ᵉ σ)
    dn = LvlR.dec (sndᵉ (G i)) (τ ⊙ᵉ σ)

    fwd : CS N3 (F i) σ → CS N4 (G i) (τ ⊙ᵉ σ)
    fwd s = Drop.up (D i) (τ ⊙ᵉ σ) (cmS N3 (ι i) σ s)

    bwd : CS N4 (G i) (τ ⊙ᵉ σ) → CS N3 (F i) σ
    bwd z = cmS N3 (ι⁻ i) σ (dn z)

    bf : (s : CS N3 (F i) σ) → bwd (fwd s) ≡ᶠ s
    bf s = trᶠ (apᶠ (cmS N3 (ι⁻ i) σ) (Drop.dn-up (D i) (τ ⊙ᵉ σ) (cmS N3 (ι i) σ s)))
               (trᶠ (symᶠ (∘-S N3 (ι⁻ i) (ι i) σ s))
                    (trᶠ (seq-S N3 (ret i) σ s) (id-S N3 (F i) σ s)))

    fb : (z : CS N4 (G i) (τ ⊙ᵉ σ)) → fwd (bwd z) ≡ᶠ z
    fb z = trᶠ (apᶠ (Drop.up (D i) (τ ⊙ᵉ σ))
                    (trᶠ (symᶠ (∘-S N3 (ι i) (ι⁻ i) σ (dn z)))
                         (trᶠ (seq-S N3 (sec i) σ (dn z)) (id-S N3 (Restr.Rτ₃ τ (fstᵉ (G i))) σ (dn z)))))
               (Drop.up-dn (D i) (τ ⊙ᵉ σ) z)

  locCS : (i : I) (σ : Thᵉ N3 (suc d')) → CS N3 (F i) σ ≃ CS N4 (G i) (τ ⊙ᵉ σ)
  locCS i σ = Loc.fwd i σ , qinv→isEquiv (Loc.bwd i σ) (λ s → ᶠ→≡ (Loc.bf i σ s)) (λ z → ᶠ→≡ (Loc.fb i σ z))

------------------------------------------------------------------------
-- At F5 with all its clauses.

module G {d d' : ℕᵉ} (τ : Thᵉ (suc d') (suc d))
  (O : DTw N4 (εₜ N4 {d})) (H : DTw N4 (prod N4 (ext N4 (εₜ N4) O) (ext N4 (εₜ N4) O)))
  (comp : IntM.CompTy O H) (compC : IntM.CompCTy O H comp) (compN : IntM.CompNTy O H comp) (JNᴹ : IntM.JNTy O H)
  (O' : DTw N3 (εₜ N3 {d'})) (H' : DTw N3 (prod N3 (ext N3 (εₜ N3) O') (ext N3 (εₜ N3) O')))
  (mc' : DSec N3 (CompM.G O' H') (CompM.Hac O' H')) (JNᴹ' : IntM.JNTy O' H')
  -- MODEL HYPOTHESES: the object and hom towers.
  (eO : EOTy τ O O') (eH : EHTy τ O H O' H' eO)
  -- A K = 3 section over the original's level-3 data, and the MODEL
  -- HYPOTHESIS H↓ relating the K = 4 composition to it.
  (mc₃ : DSec N3 (CompM.G (fstᵉ O) (fstᵉ H)) (CompM.Hac (fstᵉ O) (fstᵉ H)))
  (H↓ : HDnTy O H comp mc₃) where

  module CR = CompR τ O H comp O' H' mc' eO mc₃ H↓

  module Q (eBC₀ : CR.CG.HBC) (eAB₀ : CR.CG.HAB eBC₀) (eHac₀ : CR.CG.HHac eBC₀ eAB₀) (emc : CR.CG.HMc eBC₀ eAB₀ eHac₀) where

    -- The closures of the face's model at σ are those of the original's
    -- K = 4 tower at τ ⊙ σ.
    locCS : (Γ : Syntax.Con) (σ : Thᵉ N3 (suc d'))
          → CS N3 (IntM.Interp.⟦_⟧C {N3} {d'} O' H' (CompM.FromSection.comp O' H' mc') (CompM.FromSection.compC O' H' mc')
                     (CompM.FromSection.compN O' H' mc') JNᴹ' Γ) σ
            ≃ CS N4 (IntM.Interp.⟦_⟧C {N4} {d} O H comp compC compN JNᴹ Γ) (τ ⊙ᵉ σ)
    locCS = LocG.locCS τ
      (λ Γ → IntM.Interp.⟦_⟧C {N3} {d'} O' H' (CompM.FromSection.comp O' H' mc') (CompM.FromSection.compC O' H' mc')
               (CompM.FromSection.compN O' H' mc') JNᴹ' Γ)
      (λ Γ → IntM.Interp.⟦_⟧C {N4} {d} O H comp compC compN JNᴹ Γ)
      (dropI {d} O H comp compC compN JNᴹ)
      (Gen.Q.RR.ιC τ O H comp compC compN JNᴹ O' H' mc' JNᴹ' eO eH mc₃ H↓ eBC₀ eAB₀ eHac₀ emc) (Gen.Q.RR.ιC⁻ τ O H comp compC compN JNᴹ O' H' mc' JNᴹ' eO eH mc₃ H↓ eBC₀ eAB₀ eHac₀ emc) (Gen.Q.RR.secC τ O H comp compC compN JNᴹ O' H' mc' JNᴹ' eO eH mc₃ H↓ eBC₀ eAB₀ eHac₀ emc) (Gen.Q.RR.retC τ O H comp compC compN JNᴹ O' H' mc' JNᴹ' eO eH mc₃ H↓ eBC₀ eAB₀ eHac₀ emc)
