{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- If the arrow relation of an edge is functional, then an arrow over that
-- edge, with its boundary, is determined by its letter at the first vertex.
--
-- The module also shows that, at an edge, the embedding property Emb∂
-- (restriction to the last vertex is an embedding, Uniqueness.Statement)
-- passes from each level to the next.
--
-- Generic, for any tower over any context at an edge (levels ≥ 3 have
-- no faces there, so their layers are units):
--   emb-up        Emb∂ at level K + 1 from Emb∂ at level K ≥ 2.
--
-- For Letters.Base's H (module E, over the nerve's and H's data):
--   FunS          for every edge ρ, objects a b and letter u₀, the type
--                 Σ u₁. S ρ a b u₀ u₁ is contractible (a graph);
--   funN, first-equiv   the same for homN; (boundary , label) at an edge
--                 projects to the first letter by an equivalence.
------------------------------------------------------------------------

module Cayley.Comparison.Model.Letters.Edges where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; _≡ᶠ_ ; symᶠ ; apᶠ ; coeᶠ ; Thᵉ ; _⊙ᵉ_ ; ⊙ᵉ-assoc)
open import Cayley.Comparison.Model.OuterTransport using (symᵉ ; trᵉ)
open import Cayley.Comparison.Model.OuterSigma using (fstᵉ ; sndᵉ)
open import Cayley.Comparison.Model.Contexts
open import Cayley.Comparison.Model.Uniqueness.Statement using (Emb∂ ; δ₀ ; coe-equiv ; ν₀)
open import Cayley.Comparison.Model.Uniqueness.Step02 using (equiv-∘ ; equiv→emb ; emb-∘ ; emb-htpy)
open import Cayley.Foundations.Equivalences using (Σ-contr-fib)
open import Cayley.Comparison.Model.Nerve.Base using (ν₁' ; module Mv)
open import Cayley.Comparison.Naturality.Relation using (module NatI)
open import Cayley.Comparison.Model.Nerve.Coercions using (module Pkg)
open import Cayley.Comparison.Model.Letters.Base

------------------------------------------------------------------------
-- At an edge, levels ≥ 3 are units: Emb∂ goes up a level.

emb-up : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw (suc (suc (suc k))) d) (A : DTw (suc (suc (suc k))) Γ)
         (σ : Thᵉ (suc (suc zero)) (suc d)) (γ : CS (suc (suc (suc k))) Γ σ)
       → Emb∂ (suc (suc k)) (fstᵉ Γ) (fstᵉ A) σ (LvlR.dec (sndᵉ Γ) σ γ)
       → Emb∂ (suc (suc (suc k))) Γ A σ γ
emb-up k Γ A σ γ e =
  emb-htpy (dres (suc (suc (suc k))) Γ A σ (δ₀ zero) γ) (λ w → pad (∂' (fst w))) (λ w → refl)
           (emb-∘ fst (λ q → pad (∂' q))
                  (equiv→emb fst (qinv→isEquiv (λ q → q , ((tt , tt) , (tt , tt))) (λ _ → refl) (λ _ → refl)))
                  (emb-∘ ∂' pad e (equiv→emb pad (equiv-∘ (coeᶠ E) (λ y → y , (tt , tt)) (coe-equiv E)
                                                         (qinv→isEquiv fst (λ _ → refl) (λ _ → refl))))))
  where
    ∂' = dres (suc (suc k)) (fstᵉ Γ) (fstᵉ A) σ (δ₀ zero) (LvlR.dec (sndᵉ Γ) σ γ)
    E = apᶠ (DSk (suc (suc k)) (fstᵉ Γ) (fstᵉ A) (σ ⊙ᵉ δ₀ zero)) (symᶠ (LvlR.dec-res (sndᵉ Γ) σ (δ₀ zero) γ))
    pad = λ z → coeᶠ E z , (tt , tt)

------------------------------------------------------------------------
-- The letter tower at an edge.

module E {d : ℕᵉ} (X : Thᵉ ₑ1 (suc d) → Set)
         (g : {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (v : Thᵉ ₑ1 (suc m)) → X (σ ⊙ᵉ ν₀ m) → X (σ ⊙ᵉ v))
         (gc : {m l : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (τ : Thᵉ (suc l) (suc m)) (v : Thᵉ ₑ1 (suc l))
               (x : X (σ ⊙ᵉ ν₀ m))
             → trᵉ X (symᵉ (⊙ᵉ-assoc σ τ v)) (g σ (τ ⊙ᵉ v) x)
               ≡ᶠ g (σ ⊙ᵉ τ) v (trᵉ X (symᵉ (⊙ᵉ-assoc σ τ (ν₀ l))) (g σ (τ ⊙ᵉ ν₀ l) x)))
         (Hv : (v : Thᵉ ₑ1 (suc d)) → X v → X v → Set)
         (mv : (v : Thᵉ ₑ1 (suc d)) (a b c : X v) → Hv v b c → Hv v a b → Hv v a c)
         (S : (σ : Thᵉ ₑ2 (suc d)) → Pkg.Rel X Hv mv (σ ⊙ᵉ ν₀ ₑ1) (σ ⊙ᵉ ν₁') (g σ ν₁'))
         (Sm : (σ : Thᵉ ₑ2 (suc d)) → Pkg.Clo X Hv mv (σ ⊙ᵉ ν₀ ₑ1) (σ ⊙ᵉ ν₁') (g σ ν₁') (S σ))
         (cmp : Mv.CmpTy X g) where

  open Lt X g gc Hv mv S Sm cmp

  -- FunS: the edge relation is functional (a graph).
  FunS : SSet
  FunS = (ρ : Thᵉ ₑ2 (suc d)) (a b : X (ρ ⊙ᵉ ν₀ ₑ1)) (u₀ : Hv (ρ ⊙ᵉ ν₀ ₑ1) a b)
       → isContr (Σ (Hv (ρ ⊙ᵉ ν₁') (g ρ ν₁' a) (g ρ ν₁' b)) (S ρ a b u₀))

  module _ (funS : FunS) where

    funN : (ρ : Thᵉ ₑ2 (suc d)) {x₀ y₀ : X (ρ ⊙ᵉ ν₀ ₑ1)} {x₁ y₁ : X (ρ ⊙ᵉ ν₁')} (pa : g ρ ν₁' x₀ ≡ x₁) (pb : g ρ ν₁' y₀ ≡ y₁)
           (u₀ : Hv (ρ ⊙ᵉ ν₀ ₑ1) x₀ y₀)
         → isContr (Σ (Hv (ρ ⊙ᵉ ν₁') x₁ y₁) (NatI.homN (g ρ ν₁') (Hv (ρ ⊙ᵉ ν₀ ₑ1)) (Hv (ρ ⊙ᵉ ν₁')) (mv _) (mv _) (S ρ) (Sm ρ) pa pb u₀))
    funN ρ {x₀} {y₀} refl refl u₀ = funS ρ x₀ y₀ u₀

    -- At an edge ρ, (boundary , label) projects to the first letter by an
    -- equivalence.
    first-equiv : (ρ : Thᵉ ₑ2 (suc d)) (s : CS ₑ1 (ℍ ₑ1) ρ) (l : LvlR.CL (sndᵉ (ℍ ₑ2)) ρ s)
                → isEquiv (λ (w : Σ (DSk ₑ1 (ℍ ₑ1) H1 ρ s) (L1 ρ s l)) → fst (snd (fst w)))
    first-equiv ρ s l =
      equiv-∘ (λ w → fst (snd (fst w)) , (fst (snd (snd (fst w))) , snd w)) fst
              (qinv→isEquiv (λ z → (tt , (fst z , (fst (snd z) , tt))) , snd (snd z)) (λ _ → refl) (λ _ → refl))
              (snd (Σ-contr-fib (λ u₀ → funN ρ (snd (fst l)) (snd (snd l)) u₀)))
