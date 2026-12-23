{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- At a triangle, the points of a context with four levels are those of its
-- lower three levels.
--
-- At σ : Δ² → Δ^d a level-4 closure is a level-3 closure with, per
-- extension, labels at the 3-faces of σ: there are none, so the label
-- factor ΠTh 4 3 is a product of ⊤s, unique by η.  For a tower built by
-- extension from the empty one (Drop, dropε, dropExt) dec has an inverse
-- up to outer equality, so that
--
--   LvlR.dec : CS 4 Γ σ → CS 3 (fstᵉ Γ) σ
--
-- is an equivalence.  Every interpreted context is built so (dropI, by
-- recursion on Syntax.Base's contexts, for any model data at K = 4), so in
-- particular the cube's ⟦Γₖ i⟧ at its 2-faces.
------------------------------------------------------------------------

module Cayley.Comparison.Model.FaceRestriction.Step84 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; suc ; Thᵉ ; _⊙ᵉ_ ; ΠTh ; _≡ᶠ_ ; reflᶠ ; symᶠ ; apᶠ ; coeᶠ ; coe-irrᶠ)
open import Cayley.Comparison.Model.OuterSigma using (fstᵉ ; sndᵉ)
open import Cayley.Comparison.Model.OuterPairs using (pairᶠ)
open import Cayley.Comparison.Model.Contexts using (CTw ; CS ; DTw ; DSk ; module LvlR ; coe-cancel ; res ; dres)
open import Cayley.Comparison.Model.Terms using (ext) renaming (ε to εₜ)
open import Cayley.Comparison.Model.Reindexing using (rx ; !m)
open import Cayley.Comparison.Model.SectionMaps using (prod)
open import Cayley.Comparison.Model.Interpretation.Base using (module IntM)
open import Cayley.Correctness.Syntax.Base using (module Syntax)
open import Cayley.Comparison.Model.FaceRestriction.Step03 using (N3)

N4 : ℕᵉ
N4 = suc N3

ᶠ→≡ : {A : Set} {x y : A} → x ≡ᶠ y → x ≡ y
ᶠ→≡ reflᶠ = refl

-- A section of dec at every 2-face, inverse up to outer equality.
record Drop {d : ℕᵉ} (Γ : CTw N4 d) : SSet where
  field
    up    : (σ : Thᵉ N3 (suc d)) → CS N3 (fstᵉ Γ) σ → CS N4 Γ σ
    dn-up : (σ : Thᵉ N3 (suc d)) (s₀ : CS N3 (fstᵉ Γ) σ) → LvlR.dec (sndᵉ Γ) σ (up σ s₀) ≡ᶠ s₀
    up-dn : (σ : Thᵉ N3 (suc d)) (s : CS N4 Γ σ) → up σ (LvlR.dec (sndᵉ Γ) σ s) ≡ᶠ s

open Drop

-- A pair with a lower part moved along two paths, and an irrelevant
-- top part, is the original pair.
backG : {S X : Set} (g : S → X) (B : X → Set) (U : (s : S) → B (g s) → Set) {s' s : S} (p : s' ≡ᶠ s)
        (r : g s' ≡ᶠ g s) (q : B (g s)) (u : U s' (coeᶠ (apᶠ B (symᶠ r)) q)) (Q : U s q)
        (Up : (s₁ : S) (q₁ : B (g s₁)) (u₁ u₂ : U s₁ q₁) → u₁ ≡ᶠ u₂)
      → _≡ᶠ_ {A = Σ S (λ s₁ → Σ (B (g s₁)) (U s₁))} (s' , (coeᶠ (apᶠ B (symᶠ r)) q , u)) (s , (q , Q))
backG {S} g B U {s = s} reflᶠ r q u Q Up = bk (apᶠ B (symᶠ r)) (coe-irrᶠ (apᶠ B (symᶠ r)) reflᶠ q) u
  where
    bk : (c : B (g s) ≡ᶠ B (g s)) (e : coeᶠ c q ≡ᶠ q) (u' : U s (coeᶠ c q))
       → _≡ᶠ_ {A = Σ S (λ s₁ → Σ (B (g s₁)) (U s₁))} (s , (coeᶠ c q , u')) (s , (q , Q))
    bk c e u' = apᶠ {A = Σ (B (g s)) (U s)} {B = Σ S (λ s₁ → Σ (B (g s₁)) (U s₁))} (λ z → s , z)
                    (pairᶠ {A = B (g s)} {B = U s} e (Up s q _ Q))

module _ {d : ℕᵉ} where

  dropε : Drop (εₜ N4 {d})
  up    dropε σ s₀ = tt
  dn-up dropε σ s₀ = reflᶠ
  up-dn dropε σ s  = reflᶠ

  module DE {Γ : CTw N4 d} (A : DTw N4 Γ) (D : Drop Γ) where
    private
      Γ₀ = fstᵉ Γ
      A₀ = fstᵉ A
      module L = LvlR (sndᵉ Γ)

    upE : (σ : Thᵉ N3 (suc d)) → CS N3 (ext N3 Γ₀ A₀) σ → CS N4 (ext N4 Γ A) σ
    upE σ (s₀ , q₀) = up D σ s₀ , (coeᶠ (apᶠ (DSk N3 Γ₀ A₀ σ) (symᶠ (dn-up D σ s₀))) q₀ , _)

    dnupE : (σ : Thᵉ N3 (suc d)) (s₀ : CS N3 (ext N3 Γ₀ A₀) σ)
          → LvlR.dec (sndᵉ (ext N4 Γ A)) σ (upE σ s₀) ≡ᶠ s₀
    dnupE σ (s₀ , q₀) =
      pairᶠ {B = DSk N3 Γ₀ A₀ σ} (dn-up D σ s₀) (coe-cancel (DSk N3 Γ₀ A₀ σ) (dn-up D σ s₀) q₀)

    -- The label factor: no 3-faces in a 2-face.
    Lb : (σ : Thᵉ N3 (suc d)) (s : CS N4 Γ σ) → DSk N3 Γ₀ A₀ σ (L.dec σ s) → Set
    Lb σ s q = ΠTh N4 N3 (λ τ → sndᵉ A (σ ⊙ᵉ τ) (res N3 Γ₀ σ τ (L.dec σ s)) (L.lab σ s τ) (dres N3 Γ₀ A₀ σ τ (L.dec σ s) q))

    updnE : (σ : Thᵉ N3 (suc d)) (s : CS N4 (ext N4 Γ A) σ) → upE σ (LvlR.dec (sndᵉ (ext N4 Γ A)) σ s) ≡ᶠ s
    updnE σ (s , qQ) =
      backG {S = CS N4 Γ σ} (L.dec σ) (DSk N3 Γ₀ A₀ σ) (Lb σ) (up-dn D σ s) (dn-up D σ (L.dec σ s)) (fst qQ) _ (snd qQ)
            (λ _ _ _ _ → reflᶠ)

  dropExt : {Γ : CTw N4 d} (A : DTw N4 Γ) → Drop Γ → Drop (ext N4 Γ A)
  up    (dropExt A D) = DE.upE A D
  dn-up (dropExt A D) = DE.dnupE A D
  up-dn (dropExt A D) = DE.updnE A D

  -- Every interpreted context, at any model data.
  module _ (O : DTw N4 (εₜ N4 {d})) (H : DTw N4 (prod N4 (ext N4 (εₜ N4) O) (ext N4 (εₜ N4) O)))
           (comp : IntM.CompTy O H) (compC : IntM.CompCTy O H comp) (compN : IntM.CompNTy O H comp)
           (JNᴹ : IntM.JNTy O H) where

    open Syntax using (Con ; ε ; _▷_ ; _▷o)

    dropI : (Γ : Con) → Drop (IntM.Interp.⟦_⟧C {N4} {d} O H comp compC compN JNᴹ Γ)
    dropI ε       = dropε
    dropI (Γ ▷ A) = dropExt (IntM.Interp.⟦_⟧T {N4} {d} O H comp compC compN JNᴹ A) (dropI Γ)
    dropI (Γ ▷o)  = dropExt (rx N4 (!m N4 (IntM.Interp.⟦_⟧C {N4} {d} O H comp compC compN JNᴹ Γ)) O) (dropI Γ)
