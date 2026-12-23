{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- A point of the nerve over a face of the simplex is determined by its first
-- vertex.
--
-- This is the property FC of Uniqueness.Statement, in the form that the
-- proof for Π-types uses (Uniqueness.Step04.ConeΠ.FCΠ).
--
-- Over Nerve.Base's data (X, g, gc, cmp) and one more hypothesis, gid (g at
-- the first vertex is the identity, up to outer equality), at every
-- level k, every face σ of dimension ≥ 1 and every closure γ:
--
--   FCface k σ τ₁   at the cone face keep τ₁ of σ (a k-face through σ's
--                   first vertex), the canonical sections φ restricted to
--                   it, as (lower skeleton , label), form an equivalence
--                   from the first-vertex type:
--                     x ↦ (dres σ (keep τ₁) (φ σ x) , can σ (keep τ₁) x);
--                   at k ≥ 3 its projection to the label's first
--                   component is tr0 σ (keep τ₁) on the nose, and the
--                   label types are fibres of φ, so this is fibre
--                   contraction; at a 2-face (TriO labels) and at an
--                   edge, the projection to the vertex-0 value (vtx),
--                   which is an equivalence on the total space (π₀-equiv,
--                   by TriSec2: singleton 01- and 02-paths, and the
--                   12-path with the triangle contractible by triO-c for
--                   any 02-path, so cmp needs no induction); at a
--                   vertex, g.
--
-- Every statement is about one face through the first vertex at a time.
------------------------------------------------------------------------

module Cayley.Comparison.Model.Nerve.Uniqueness where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; _≡ᵉ_ ; reflᵉ ; apᵉ ; _≡ᶠ_ ; reflᶠ ; symᶠ ; Thᵉ ; done ; keep ; skip ; _⊙ᵉ_ ; ⊙ᵉ-assoc)
open import Cayley.Comparison.Model.OuterTransport using (symᵉ ; trᵉ ; _∙ᶠ_)
open import Cayley.Comparison.Model.OuterSigma using (ttᵉ)
open import Cayley.Comparison.Model.Contexts
open import Cayley.Comparison.Model.Terms using (ε ; εpt)
open import Cayley.Comparison.Model.Uniqueness.Statement using (inn ; ν₀ ; none ; none-⊙)
open import Cayley.Comparison.Model.Uniqueness.Step01 using (isEquiv-htpy)
open import Cayley.Comparison.Model.Uniqueness.Step02 using (equiv-∘ ; equiv-cancelˡ)
open import Cayley.Comparison.Model.Uniqueness.Step05 using (dlab-equiv)
open import Cayley.Foundations.Equivalences using (Σ-contr-fib)
open import Cayley.Comparison.Naturality.Triangles.Objects using (module ObjT)
open import Cayley.Comparison.Model.Nerve.Coercions using (module PkgX)
open import Cayley.Comparison.Model.Nerve.FaceLemmas using (Σ-contr ; Σ-contr-pre ; module TriSec)
open import Cayley.Comparison.Model.Nerve.Base
open NvIx

------------------------------------------------------------------------
-- Generic lemmas.

trᵉ-equiv : {I : SSet} (S : I → Set) {i j : I} (e : i ≡ᵉ j) → isEquiv (trᵉ S e)
trᵉ-equiv S reflᵉ = qinv→isEquiv (λ z → z) (λ _ → refl) (λ _ → refl)

id-equiv : {A : Set} → isEquiv (λ (a : A) → a)
id-equiv = qinv→isEquiv (λ z → z) (λ _ → refl) (λ _ → refl)

none-uniq : {n : ℕᵉ} (t : Thᵉ zero n) → none n ≡ᵉ t
none-uniq done     = reflᵉ
none-uniq (skip t) = apᵉ skip (none-uniq t)

-- Contracting a singleton.
fib-pr : {A B : Set} (f : A → B) → isEquiv (λ (w : Σ B (λ q → Σ A (λ a → f a ≡ q))) → fst (snd w))
fib-pr f = qinv→isEquiv (λ a → f a , (a , refl)) (λ { (q , (a , refl)) → refl }) (λ a → refl)

edge-pr : {A₀ A₁ : Set} (h : A₀ → A₁)
        → isEquiv (λ (w : Σ (Σ ⊤ (λ _ → A₀ × (A₁ × ⊤))) (λ q → h (fst (snd q)) ≡ fst (snd (snd q)))) → fst (snd (fst w)))
edge-pr h = qinv→isEquiv (λ a → (tt , (a , (h a , tt))) , refl) (λ { ((tt , (a , (b , tt))) , refl) → refl }) (λ a → refl)

snd-pr : {A : Set} → isEquiv (λ (w : Σ ⊤ (λ _ → A)) → snd w)
snd-pr = qinv→isEquiv (λ a → tt , a) (λ { (tt , a) → refl }) (λ a → refl)

-- Triangles of paths over a first vertex.
module _ {O₁ O₂ O₃ : Set} (ι₁ : O₁ → O₂) (ι₂ : O₂ → O₃) where
  open ObjT ι₁ ι₂

  triO-c : {x₀ : O₁} {x₁ : O₂} {x₂ : O₃} (p : ι₁ x₀ ≡ x₁) (r : ι₂ (ι₁ x₀) ≡ x₂)
         → isContr (Σ (ι₂ x₁ ≡ x₂) (λ q → TriO p q r))
  triO-c {x₀} refl r = (r , t₀ r) , λ w → h r (fst w) (snd w)
    where
      t₀ : {y : O₃} (r' : ι₂ (ι₁ x₀) ≡ y) → TriO refl r' r'
      t₀ refl = refl
      h : {y : O₃} (r' q : ι₂ (ι₁ x₀) ≡ y) (t : TriO refl q r') → (r' , t₀ r') ≡ (q , t)
      h r' refl refl = refl

-- Nerve.FaceLemmas.TriSec without the top layer's padding: the total space of
-- a 2-face's boundary with a label projects to the first vertex by an
-- equivalence when the 01- and 02-edges are singletons and the 12-edge
-- with the label is contractible.
module TriSec2 {V₀ V₁ V₂ : Set} (E₀₁ : V₀ → V₁ → Set) (E₀₂ : V₀ → V₂ → Set) (E₁₂ : V₁ → V₂ → Set)
               (T : (u₀ : V₀) (u₁ : V₁) (u₂ : V₂) → E₀₁ u₀ u₁ → E₀₂ u₀ u₂ → E₁₂ u₁ u₂ → Set) where
  open TriSec E₀₁ E₀₂ E₁₂ T using (Q₂ ; Rest)

  W2 : Set
  W2 = Σ Q₂ (λ q → T (fst (snd (fst q))) (fst (snd (snd (fst q)))) (fst (snd (snd (snd (fst q)))))
                     (fst (fst (snd q))) (fst (snd (fst (snd q)))) (fst (fst (snd (snd q)))))

  Ψ : W2 → Σ V₀ Rest
  Ψ w = fst (snd (fst (fst w)))
      , ((fst (snd (snd (fst (fst w)))) , fst (fst (snd (fst w))))
      , ((fst (snd (snd (snd (fst (fst w))))) , fst (snd (fst (snd (fst w)))))
      , (fst (fst (snd (snd (fst w)))) , snd w)))

  Ψ⁻¹ : Σ V₀ Rest → W2
  Ψ⁻¹ z = ( (tt , (fst z , (fst (fst (snd z)) , (fst (fst (snd (snd z))) , tt))))
          , ((snd (fst (snd z)) , (snd (fst (snd (snd z))) , tt)) , ((fst (snd (snd (snd z))) , tt) , (tt , tt))))
        , snd (snd (snd (snd z)))

  module _ (c₀₁ : (u₀ : V₀) → isContr (Σ V₁ (E₀₁ u₀))) (c₀₂ : (u₀ : V₀) → isContr (Σ V₂ (E₀₂ u₀)))
           (c₁₂ : (u₀ : V₀) (u₁ : V₁) (u₂ : V₂) (e₀₁ : E₀₁ u₀ u₁) (e₀₂ : E₀₂ u₀ u₂)
                → isContr (Σ (E₁₂ u₁ u₂) (T u₀ u₁ u₂ e₀₁ e₀₂))) where

    first2 : isEquiv (λ (w : W2) → fst (snd (fst (fst w))))
    first2 = equiv-∘ Ψ fst (qinv→isEquiv Ψ⁻¹ (λ _ → refl) (λ _ → refl))
                     (snd (Σ-contr-fib (λ u₀ → Σ-contr (c₀₁ u₀) (λ p₁ → Σ-contr (c₀₂ u₀)
                                          (λ p₂ → c₁₂ u₀ (fst p₁) (fst p₂) (snd p₁) (snd p₂))))))

-- The moved inner paths are equivalences of path types.
trp-equiv : {I : SSet} (Xf : I → Set) {i i' j j' : I} (e₀ : i' ≡ᵉ i) (e₁ : j' ≡ᵉ j) (ι : Xf i → Xf j)
            {x₀ : Xf i'} {x₁ : Xf j'} {x₀' : Xf i} {x₁' : Xf j}
            (p₀ : trᵉ Xf e₀ x₀ ≡ᶠ x₀') (p₁ : trᵉ Xf e₁ x₁ ≡ᶠ x₁') → isEquiv (PkgX.trp Xf e₀ e₁ ι p₀ p₁)
trp-equiv Xf reflᵉ reflᵉ ι reflᶠ reflᶠ = id-equiv

------------------------------------------------------------------------
-- FC at the cone faces.

module FC {d : ℕᵉ} (X : Thᵉ (suc zero) (suc d) → Set)
          (g : {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (v : Thᵉ (suc zero) (suc m)) → X (σ ⊙ᵉ ν₀ m) → X (σ ⊙ᵉ v))
          (gc : {m l : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (τ : Thᵉ (suc l) (suc m)) (v : Thᵉ (suc zero) (suc l))
                (x : X (σ ⊙ᵉ ν₀ m))
              → trᵉ X (symᵉ (⊙ᵉ-assoc σ τ v)) (g σ (τ ⊙ᵉ v) x)
                ≡ᶠ g (σ ⊙ᵉ τ) v (trᵉ X (symᵉ (⊙ᵉ-assoc σ τ (ν₀ l))) (g σ (τ ⊙ᵉ ν₀ l) x)))
          (cmp : Mv.CmpTy X g)
          (gid : {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (x : X (σ ⊙ᵉ ν₀ m)) → g σ (ν₀ m) x ≡ᶠ x) where

  open Nerve X g gc cmp
  open Mv X g
  open PkgX X

  -- g at a vertex equal to the first one is an equivalence.
  g-equiv : {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) {v : Thᵉ (suc zero) (suc m)} (P : v ≡ᵉ ν₀ m) → isEquiv (g σ v)
  g-equiv σ {v} P =
    equiv-cancelˡ (g σ v) (trᵉ X (apᵉ (σ ⊙ᵉ_) P)) (trᵉ-equiv X (apᵉ (σ ⊙ᵉ_) P))
                  (isEquiv-htpy _ (λ a → a) (λ x → inn (g-path σ P x ∙ᶠ gid σ x)) id-equiv)

  -- The first vertex of a cone face is the first vertex.
  cone0 : {n k : ℕᵉ} (τ₁ : Thᵉ k (suc n)) → keep τ₁ ⊙ᵉ ν₀ k ≡ᵉ ν₀ (suc n)
  cone0 τ₁ = apᵉ keep (none-⊙ τ₁)

  tr0-cone : {n k : ℕᵉ} (σ : Thᵉ (suc (suc n)) (suc d)) (τ₁ : Thᵉ k (suc n)) → isEquiv (tr0 σ (keep τ₁))
  tr0-cone {k = k} σ τ₁ =
    equiv-∘ (g σ (keep τ₁ ⊙ᵉ ν₀ k)) (trᵉ X (symᵉ (⊙ᵉ-assoc σ (keep τ₁) (ν₀ k))))
            (g-equiv σ (cone0 τ₁)) (trᵉ-equiv X (symᵉ (⊙ᵉ-assoc σ (keep τ₁) (ν₀ k))))

  -- At a 2-face with any closure, the total space of (boundary , triangle
  -- label) is the first vertex: the 01- and
  -- 02-paths are singletons after dlab, the 12-path with the label is
  -- contractible by triO-c after trp, for any 02-path (so no induction on
  -- cmp is needed).
  module _ (σ : Thᵉ ₑ3 (suc d)) (sε : CS ₑ2 (ε ₑ2) σ) where
    open ObjT (ισ σ e01) (ισ σ e12)
    private
      s₁ = εpt ₑ1 σ
      Bq = DSk ₑ2 (ε ₑ2) (O ₑ2) σ sε
      T' : Bq → Set
      T' q = Lab ₑ2 σ sε tt q
      V : Thᵉ ₑ1 ₑ3 → Set
      V υ = X (σ ⊙ᵉ υ)
      D : (e : Thᵉ ₑ2 ₑ3) (υ : Thᵉ ₑ1 ₑ2) → V (e ⊙ᵉ υ) → X ((σ ⊙ᵉ e) ⊙ᵉ υ)
      D e υ = dlab zero (ε ₑ1) ttᵉ (Lab zero) σ e υ s₁ tt
      Ed : (e : Thᵉ ₑ2 ₑ3) → V (e ⊙ᵉ ν₀ ₑ1) → V (e ⊙ᵉ ν₁') → Set
      Ed e a b = g (σ ⊙ᵉ e) ν₁' (D e (ν₀ ₑ1) a) ≡ D e ν₁' b
      q* : (x₀ : V (e01 ⊙ᵉ ν₀ ₑ1)) (x₁ : V (e01 ⊙ᵉ ν₁')) (x₂ : V (e12 ⊙ᵉ ν₁'))
         → Ed e01 x₀ x₁ → Ed e02 x₀ x₂ → Ed e12 x₁ x₂ → Bq
      q* x₀ x₁ x₂ p01 p02 p12 = (tt , (x₀ , (x₁ , (x₂ , tt)))) , ((p01 , (p02 , tt)) , ((p12 , tt) , (tt , tt)))
      Tr : (x₀ : V (e01 ⊙ᵉ ν₀ ₑ1)) (x₁ : V (e01 ⊙ᵉ ν₁')) (x₂ : V (e12 ⊙ᵉ ν₁'))
         → Ed e01 x₀ x₁ → Ed e02 x₀ x₂ → Ed e12 x₁ x₂ → Set
      Tr x₀ x₁ x₂ p01 p02 p12 = T' (q* x₀ x₁ x₂ p01 p02 p12)
      P01e : (x₀ : V (e01 ⊙ᵉ ν₀ ₑ1)) (x₁ : V (e01 ⊙ᵉ ν₁')) → Ed e01 x₀ x₁ → ισ σ e01 x₀ ≡ x₁
      P01e x₀ x₁ p = trp (a₀ σ e01) (a₁ σ e01) (g (σ ⊙ᵉ e01) ν₁') (symᶠ (trG-cst X _ _ _ _ _)) (symᶠ (trG-cst X _ _ _ _ _)) p
      P12e : (x₁ : V (e01 ⊙ᵉ ν₁')) (x₂ : V (e12 ⊙ᵉ ν₁')) → Ed e12 x₁ x₂ → ισ σ e12 x₁ ≡ x₂
      P12e x₁ x₂ p = trp (a₀ σ e12) (a₁ σ e12) (g (σ ⊙ᵉ e12) ν₁') (symᶠ (trG-cst X _ _ _ _ _)) (symᶠ (trG-cst X _ _ _ _ _)) p
      P02e : (x₀ : V (e01 ⊙ᵉ ν₀ ₑ1)) (x₂ : V (e12 ⊙ᵉ ν₁')) → Ed e02 x₀ x₂ → ι₁₃ σ x₀ ≡ x₂
      P02e x₀ x₂ p = trpc (cmp σ) (trp (a₀ σ e02) (a₁ σ e02) (g (σ ⊙ᵉ e02) ν₁') (symᶠ (trG-cst X _ _ _ _ _)) (symᶠ (trG-cst X _ _ _ _ _)) p)

    π₀-equiv : isEquiv (λ (w : Σ Bq T') → fst (snd (fst (fst w))))
    π₀-equiv = TriSec2.first2 (Ed e01) (Ed e02) (Ed e12) Tr c01 c02 c12
      where
        c01 : (x₀ : V (e01 ⊙ᵉ ν₀ ₑ1)) → isContr (Σ (V (e01 ⊙ᵉ ν₁')) (Ed e01 x₀))
        c01 x₀ = Σ-contr-pre (D e01 ν₁') (dlab-equiv zero (ε ₑ1) ttᵉ (Lab zero) σ e01 ν₁' s₁ tt) (singl-contr _)
        c02 : (x₀ : V (e01 ⊙ᵉ ν₀ ₑ1)) → isContr (Σ (V (e12 ⊙ᵉ ν₁')) (Ed e02 x₀))
        c02 x₀ = Σ-contr-pre (D e02 ν₁') (dlab-equiv zero (ε ₑ1) ttᵉ (Lab zero) σ e02 ν₁' s₁ tt) (singl-contr _)
        c12 : (x₀ : V (e01 ⊙ᵉ ν₀ ₑ1)) (x₁ : V (e01 ⊙ᵉ ν₁')) (x₂ : V (e12 ⊙ᵉ ν₁')) (p01 : Ed e01 x₀ x₁) (p02 : Ed e02 x₀ x₂)
            → isContr (Σ (Ed e12 x₁ x₂) (Tr x₀ x₁ x₂ p01 p02))
        c12 x₀ x₁ x₂ p01 p02 =
          Σ-contr-pre {P = λ Q → TriO (P01e x₀ x₁ p01) Q (P02e x₀ x₂ p02)} (P12e x₁ x₂) (trp-equiv X _ _ _ _ _)
                      (triO-c (ισ σ e01) (ισ σ e12) (P01e x₀ x₁ p01) (P02e x₀ x₂ p02))

  FCface : (k : ℕᵉ) {n : ℕᵉ} (σ : Thᵉ (suc (suc n)) (suc d)) (τ₁ : Thᵉ k (suc n))
         → isEquiv {B = Σ (DSk k (ε k) (O k) (σ ⊙ᵉ keep τ₁) (res k (ε k) σ (keep τ₁) (εpt k σ)))
                          (λ q → Lab k (σ ⊙ᵉ keep τ₁) (res k (ε k) σ (keep τ₁) (εpt k σ)) tt q)}
                   (λ (x : X (σ ⊙ᵉ ν₀ (suc n))) → dres k (ε k) (O k) σ (keep τ₁) (εpt k σ) (φ k σ (εpt k σ) x)
                                                 , can k σ (keep τ₁) x)
  FCface zero σ τ₁ =
    equiv-cancelˡ _ snd (snd-pr {X (σ ⊙ᵉ keep τ₁)}) (g-equiv σ (apᵉ keep (symᵉ (none-uniq τ₁))))
  FCface (suc zero) {n} σ τ₁ =
    equiv-cancelˡ _ (λ w → fst (snd (fst w))) (edge-pr (g (σ ⊙ᵉ keep τ₁) ν₁'))
                  (isEquiv-htpy _ (tr0 σ (keep τ₁)) (λ x → inn (vtx σ (keep τ₁) (keep (skip done)) (εpt (suc zero) σ) x))
                                (tr0-cone σ τ₁))
  FCface (suc (suc zero)) σ τ₁ =
    equiv-cancelˡ _ (λ w → fst (snd (fst (fst w)))) (π₀-equiv (σ ⊙ᵉ keep τ₁) (res ₑ2 (ε ₑ2) σ (keep τ₁) (εpt ₑ2 σ)))
                  (isEquiv-htpy _ (tr0 σ (keep τ₁)) (λ x → inn (vtx σ (keep τ₁) _ _ x)) (tr0-cone σ τ₁))
  FCface (suc (suc (suc j))) σ τ₁ =
    equiv-cancelˡ _ (λ w → fst (snd w)) (fib-pr (φ (suc (suc (suc j))) (σ ⊙ᵉ keep τ₁) (res (suc (suc (suc j))) (ε (suc (suc (suc j)))) σ (keep τ₁) (εpt (suc (suc (suc j))) σ))))
                  (tr0-cone σ τ₁)
