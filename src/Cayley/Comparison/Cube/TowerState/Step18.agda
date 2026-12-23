{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- Uniqueness of completion passes from a context to its extension by a type,
-- so it holds for every context of the tower if it holds for every cell.
--
-- Over any model context tower Γ (level K = suc k, outer d):
--
--   ucExt       UC of the contexts is stable under extension: if res along
--               δ₀ at a face δ is an equivalence at Γ, and UCat holds for A
--               at every section over δ, then res along δ₀ is an equivalence
--               at Γ ▷ A (res there is the pair of res and dres,
--               Model.Terms.SigL, on the nose; Step04.ΣMap);
--   Ind.ucC     hence, at the simplicial model's interpretation of the
--               signature contexts (any model O, H, comp, compC, compN,
--               JNᴹ), UC of ⟦Γₖ i⟧C at δ for every i, from UCat of ⟦Aₖ i⟧T
--               at δ for every i (ChainModels.Models's ucᵢ,
--               ucᵢ·012/013/023);
--   R1E.Edge    the edges of a chain's faces: for a 3-face σ, the base edge
--               of keep e is (σ ⊙ keep e) ⊙ δ₀ 1; the base face's edge e
--               reaches it along ⊙ᵉ-assoc and eb : δb3 ⊙ e ≡ keep e ⊙ δ₀ 1
--               (reflᵉ at the literal edges), and the shared edge shᶠ comes
--               from res-⊙.
------------------------------------------------------------------------

module Cayley.Comparison.Cube.TowerState.Step18 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; Thᵉ ; keep ; _⊙ᵉ_ ; ⊙ᵉ-assoc ; _≡ᵉ_ ; reflᵉ ; _≡ᶠ_ ; reflᶠ ; symᶠ ; apᶠ)
open import Cayley.Comparison.Model.OuterTransport using (symᵉ ; trᵉ ; _∙ᶠ_)
open import Cayley.Comparison.Model.Contexts using (CTw ; DTw ; CS ; res ; DSk ; dres ; res-⊙)
import Cayley.Comparison.Model.Terms as Sig
open import Cayley.Comparison.Model.SectionMaps using (prod)
open import Cayley.Comparison.Model.Interpretation.Base using (module IntM)
open import Cayley.Comparison.Model.Uniqueness.Statement using (δ₀ ; UCat)
open import Cayley.Correctness.Translation.Words using () renaming (ℕᵉ to ℕʷ ; zero to zeroʷ ; suc to sucʷ)
open import Cayley.Correctness.Translation.Levels using (Γₖ ; Aₖ)
import Cayley.Comparison.Cube.TowerState.Step04 as U0

------------------------------------------------------------------------
-- Outer lemmas.

trᵉ-cancel : {I : SSet} (S : I → Set) {i j : I} (e : i ≡ᵉ j) (x : S j) → trᵉ S e (trᵉ S (symᵉ e) x) ≡ᶠ x
trᵉ-cancel S reflᵉ x = reflᶠ

trᵉ-res : (K : ℕᵉ) {d m l : ℕᵉ} (Γ : CTw K d) (σ : Thᵉ (suc m) (suc d)) {t t' : Thᵉ (suc l) (suc m)}
          (ee : t ≡ᵉ t') (z : CS K Γ σ)
        → trᵉ (λ u → CS K Γ (σ ⊙ᵉ u)) ee (res K Γ σ t z) ≡ᶠ res K Γ σ t' z
trᵉ-res K Γ σ reflᵉ z = reflᶠ

------------------------------------------------------------------------
-- UC of the contexts, one extension.

ucExt : (k : ℕᵉ) {d n : ℕᵉ} (Γ : CTw (suc k) d) (A : DTw (suc k) Γ) (δ : Thᵉ (suc (suc n)) (suc d))
      → isEquiv (res (suc k) Γ δ (δ₀ n))
      → ((z : CS (suc k) Γ δ) → UCat (suc k) Γ A δ z)
      → isEquiv (res (suc k) (Sig.ext (suc k) Γ A) δ (δ₀ n))
ucExt k {n = n} Γ A δ e u =
  U0.ΣMap.isEquivF {B = DSk (suc k) Γ A δ} {B' = DSk (suc k) Γ A (δ ⊙ᵉ δ₀ n)}
                   (res (suc k) Γ δ (δ₀ n)) (dres (suc k) Γ A δ (δ₀ n)) e u

-- At the simplicial model's interpretation of the signature contexts.
module Ind {k d : ℕᵉ} (O : DTw (suc k) (Sig.ε (suc k) {d}))
           (H : DTw (suc k) (prod (suc k) (Sig.ext (suc k) (Sig.ε (suc k)) O) (Sig.ext (suc k) (Sig.ε (suc k)) O)))
           (comp : IntM.CompTy O H) (compC : IntM.CompCTy O H comp) (compN : IntM.CompNTy O H comp)
           (JNᴹ : IntM.JNTy O H) {n : ℕᵉ} (δ : Thᵉ (suc (suc n)) (suc d))
           (uc : (i : ℕʷ) (z : CS (suc k) (IntM.Interp.⟦_⟧C {suc k} {d} O H comp compC compN JNᴹ (Γₖ i)) δ)
               → UCat (suc k) (IntM.Interp.⟦_⟧C {suc k} {d} O H comp compC compN JNᴹ (Γₖ i))
                      (IntM.Interp.⟦_⟧T {suc k} {d} O H comp compC compN JNᴹ (Aₖ i)) δ z) where

  ucC : (i : ℕʷ) → isEquiv (res (suc k) (IntM.Interp.⟦_⟧C {suc k} {d} O H comp compC compN JNᴹ (Γₖ i)) δ (δ₀ n))
  ucC zeroʷ    = qinv→isEquiv (λ _ → tt) (λ _ → refl) (λ _ → refl)
  ucC (sucʷ i) = ucExt k (IntM.Interp.⟦_⟧C {suc k} {d} O H comp compC compN JNᴹ (Γₖ i))
                         (IntM.Interp.⟦_⟧T {suc k} {d} O H comp compC compN JNᴹ (Aₖ i)) δ (ucC i) (uc i)

------------------------------------------------------------------------
-- A chain's edges at the simplicial model.

-- The base face of a 3-face, and its edges' spellings.
δb3 : Thᵉ (suc (suc (suc zero))) (suc (suc (suc (suc zero))))
δb3 = δ₀ (suc (suc zero))

Th23 : SSet
Th23 = Thᵉ (suc (suc zero)) (suc (suc (suc zero)))

module R1E (k : ℕᵉ) {d : ℕᵉ} (σ : Thᵉ (suc (suc (suc (suc zero)))) (suc d)) (Γ : CTw (suc k) d) where

  K = suc k

  -- the base edge of the face σ ⊙ keep e, reached from the base face's edge e
  module Edge (e : Th23) (eb : δb3 ⊙ᵉ e ≡ᵉ keep e ⊙ᵉ δ₀ (suc zero)) where

    Ed : Set
    Ed = CS K Γ ((σ ⊙ᵉ keep e) ⊙ᵉ δ₀ (suc zero))

    ∂e : CS K Γ (σ ⊙ᵉ keep e) → Ed
    ∂e = res K Γ (σ ⊙ᵉ keep e) (δ₀ (suc zero))

    mv : CS K Γ ((σ ⊙ᵉ δb3) ⊙ᵉ e) → Ed
    mv x = trᵉ (CS K Γ) (symᵉ (⊙ᵉ-assoc σ (keep e) (δ₀ (suc zero))))
             (trᵉ (λ u → CS K Γ (σ ⊙ᵉ u)) eb (trᵉ (CS K Γ) (⊙ᵉ-assoc σ δb3 e) x))

    eE : CS K Γ (σ ⊙ᵉ δb3) → Ed
    eE y = mv (res K Γ (σ ⊙ᵉ δb3) e y)

    shᶠ : (z : CS K Γ σ) → eE (res K Γ σ δb3 z) ≡ᶠ ∂e (res K Γ σ (keep e) z)
    shᶠ z =
         apᶠ (λ x → trᵉ (CS K Γ) (symᵉ (⊙ᵉ-assoc σ (keep e) (δ₀ (suc zero))))
                        (trᵉ (λ u → CS K Γ (σ ⊙ᵉ u)) eb (trᵉ (CS K Γ) (⊙ᵉ-assoc σ δb3 e) x)))
             (symᶠ (res-⊙ K Γ σ δb3 e z))
      ∙ᶠ apᶠ (λ x → trᵉ (CS K Γ) (symᵉ (⊙ᵉ-assoc σ (keep e) (δ₀ (suc zero)))) (trᵉ (λ u → CS K Γ (σ ⊙ᵉ u)) eb x))
             (trᵉ-cancel (CS K Γ) (⊙ᵉ-assoc σ δb3 e) (res K Γ σ (δb3 ⊙ᵉ e) z))
      ∙ᶠ apᶠ (trᵉ (CS K Γ) (symᵉ (⊙ᵉ-assoc σ (keep e) (δ₀ (suc zero))))) (trᵉ-res K Γ σ eb z)
      ∙ᶠ res-⊙ K Γ σ (keep e) (δ₀ (suc zero)) z
