{-# OPTIONS --without-K #-}

------------------------------------------------------------------------
-- The cones over the vertices, edges, and triangles of a 4-simplex are
-- equivalent to their labellings in the dependent tower.
--
-- The explicit lower data of ∂Δ⁴ over a dependent tower in degrees ≤ 2
-- (five vertices, ten edges, ten triangles) are the cones over the
-- faces of [4] of degree ≤ 2:
--
--   can₂E : LowerExp ≃ SkCone 4 Xs₂ G₂ Ψ₂
--
-- built from the explicit side, degree by degree (SkSplit₀, SkSplit₁ of
-- Degree4.ConesByDegree): the forward map is the canonical cone, whose laws
-- and squares are refl.  At an edge, the data of the cone (a point of X₁
-- and paths from the vertex labels) contract by edgeLemma; at a
-- triangle, by Degree3.FaceLemmas.triLemma.  The enumerations are those of
-- Degree4.Enumerations.
------------------------------------------------------------------------

module Cayley.Comparison.LowDegrees.Degree4.LowFaces (V : Set) (E : V → V → Set) (T : (a b c : V) → E a b → E b c → E a c → Set) where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences
open import Cayley.Instances.SemiSimplicialTypes using (z<s ; s<s ; fzero)
open import Cayley.Comparison.DependentSide.Thinnings
open import Cayley.Comparison.CayleySide.TruncatedData
open import Cayley.Foundations.IteratedIdentity using (contr-≃)
open import Cayley.Comparison.LowDegrees.Degree4.SkeletonCones
open import Cayley.Comparison.LowDegrees.Degree4.Enumerations
open import Cayley.Comparison.LowDegrees.Degree3.FaceLemmas using (TriData ; triLemma)
open import Cayley.Comparison.LowDegrees.Degree4.Regroupings
open import Cayley.Comparison.LowDegrees.Degree4.ConesByDegree V E T

------------------------------------------------------------------------
-- Vertices.

V5 : Set
V5 = V × V × V × V × V

can₀E : V5 ≃ SkCone 4 Xs₀ G₀ Ψ₀
can₀E = ≃-sym (enumV0 (λ b h → lookup Xs₀ b)) ● ≃-sym (Σ-contr-fib lsC)
  where
    lsC : (c : SkMaps 4 Xs₀ G₀) → isContr (Σ (SkLaw 4 Xs₀ G₀ c) (SkSq 4 Xs₀ G₀ Ψ₀ c))
    lsC c = contr-≃ (Σ-fib (λ Λ → vac0Q (SkSqAt 4 Xs₀ G₀ Ψ₀ c Λ))
                    ● Σ-base (vac0L (SkLawAt 4 Xs₀ G₀ c)) (λ _ → ⊤) ● ΣUnit)
                    (tt , λ _ → refl)

------------------------------------------------------------------------
-- Edges.

Etup : V5 → Set
Etup vs = E (fst vs) (fst (snd vs)) × E (fst vs) (fst (snd (snd vs))) × E (fst vs) (fst (snd (snd (snd vs)))) × E (fst vs) (snd (snd (snd (snd vs)))) × E (fst (snd vs)) (fst (snd (snd vs))) × E (fst (snd vs)) (fst (snd (snd (snd vs)))) × E (fst (snd vs)) (snd (snd (snd (snd vs)))) × E (fst (snd (snd vs))) (fst (snd (snd (snd vs)))) × E (fst (snd (snd vs))) (snd (snd (snd (snd vs)))) × E (fst (snd (snd (snd vs)))) (snd (snd (snd (snd vs))))

Y : Set
Y = Σ V5 Etup

-- The edge ab.
edgeC0 : (vs : V5) → Σ (Σ (V × V) (λ w → E (fst w) (snd w)))
                      (λ t → Σ ((fst vs ≡ fst (fst t)) × (fst (snd vs) ≡ snd (fst t))) (λ _ → ⊤))
                ≃ Top 4 C₁ G₀ Λ₁ Ψ₀ (fst can₀E vs) (keep (keep (skip (skip (skip done)))) , s<s z<s)
edgeC0 vs = Σ-fib (λ t →
    Σ-fib (λ ω → ≃-sym (vac0S (TopSqAt 4 C₁ G₀ Λ₁ Ψ₀ (fst (fst can₀E vs)) (fst (snd (fst can₀E vs))) (keep (keep (skip (skip (skip done)))) , s<s z<s) t (inv (enumM0 (TopMapsAt 4 C₁ G₀ Λ₁ Ψ₀ (fst (fst can₀E vs)) (keep (keep (skip (skip (skip done)))) , s<s z<s) t)) ω))))
  ● Σ-base (≃-sym (enumM0 (TopMapsAt 4 C₁ G₀ Λ₁ Ψ₀ (fst (fst can₀E vs)) (keep (keep (skip (skip (skip done)))) , s<s z<s) t))) (TopSq 4 C₁ G₀ Λ₁ Ψ₀ (fst (fst can₀E vs)) (fst (snd (fst can₀E vs))) (keep (keep (skip (skip (skip done)))) , s<s z<s) t))

edgeTop0 : (vs : V5) → E (fst vs) (fst (snd vs)) ≃ Top 4 C₁ G₀ Λ₁ Ψ₀ (fst can₀E vs) (keep (keep (skip (skip (skip done)))) , s<s z<s)
edgeTop0 vs = ≃-sym (edgeLemma E (fst vs) (fst (snd vs))) ● edgeC0 vs

-- The edge ac.
edgeC1 : (vs : V5) → Σ (Σ (V × V) (λ w → E (fst w) (snd w)))
                      (λ t → Σ ((fst vs ≡ fst (fst t)) × (fst (snd (snd vs)) ≡ snd (fst t))) (λ _ → ⊤))
                ≃ Top 4 C₁ G₀ Λ₁ Ψ₀ (fst can₀E vs) (keep (skip (keep (skip (skip done)))) , s<s z<s)
edgeC1 vs = Σ-fib (λ t →
    Σ-fib (λ ω → ≃-sym (vac0S (TopSqAt 4 C₁ G₀ Λ₁ Ψ₀ (fst (fst can₀E vs)) (fst (snd (fst can₀E vs))) (keep (skip (keep (skip (skip done)))) , s<s z<s) t (inv (enumM0 (TopMapsAt 4 C₁ G₀ Λ₁ Ψ₀ (fst (fst can₀E vs)) (keep (skip (keep (skip (skip done)))) , s<s z<s) t)) ω))))
  ● Σ-base (≃-sym (enumM0 (TopMapsAt 4 C₁ G₀ Λ₁ Ψ₀ (fst (fst can₀E vs)) (keep (skip (keep (skip (skip done)))) , s<s z<s) t))) (TopSq 4 C₁ G₀ Λ₁ Ψ₀ (fst (fst can₀E vs)) (fst (snd (fst can₀E vs))) (keep (skip (keep (skip (skip done)))) , s<s z<s) t))

edgeTop1 : (vs : V5) → E (fst vs) (fst (snd (snd vs))) ≃ Top 4 C₁ G₀ Λ₁ Ψ₀ (fst can₀E vs) (keep (skip (keep (skip (skip done)))) , s<s z<s)
edgeTop1 vs = ≃-sym (edgeLemma E (fst vs) (fst (snd (snd vs)))) ● edgeC1 vs

-- The edge ad.
edgeC2 : (vs : V5) → Σ (Σ (V × V) (λ w → E (fst w) (snd w)))
                      (λ t → Σ ((fst vs ≡ fst (fst t)) × (fst (snd (snd (snd vs))) ≡ snd (fst t))) (λ _ → ⊤))
                ≃ Top 4 C₁ G₀ Λ₁ Ψ₀ (fst can₀E vs) (keep (skip (skip (keep (skip done)))) , s<s z<s)
edgeC2 vs = Σ-fib (λ t →
    Σ-fib (λ ω → ≃-sym (vac0S (TopSqAt 4 C₁ G₀ Λ₁ Ψ₀ (fst (fst can₀E vs)) (fst (snd (fst can₀E vs))) (keep (skip (skip (keep (skip done)))) , s<s z<s) t (inv (enumM0 (TopMapsAt 4 C₁ G₀ Λ₁ Ψ₀ (fst (fst can₀E vs)) (keep (skip (skip (keep (skip done)))) , s<s z<s) t)) ω))))
  ● Σ-base (≃-sym (enumM0 (TopMapsAt 4 C₁ G₀ Λ₁ Ψ₀ (fst (fst can₀E vs)) (keep (skip (skip (keep (skip done)))) , s<s z<s) t))) (TopSq 4 C₁ G₀ Λ₁ Ψ₀ (fst (fst can₀E vs)) (fst (snd (fst can₀E vs))) (keep (skip (skip (keep (skip done)))) , s<s z<s) t))

edgeTop2 : (vs : V5) → E (fst vs) (fst (snd (snd (snd vs)))) ≃ Top 4 C₁ G₀ Λ₁ Ψ₀ (fst can₀E vs) (keep (skip (skip (keep (skip done)))) , s<s z<s)
edgeTop2 vs = ≃-sym (edgeLemma E (fst vs) (fst (snd (snd (snd vs))))) ● edgeC2 vs

-- The edge ae.
edgeC3 : (vs : V5) → Σ (Σ (V × V) (λ w → E (fst w) (snd w)))
                      (λ t → Σ ((fst vs ≡ fst (fst t)) × (snd (snd (snd (snd vs))) ≡ snd (fst t))) (λ _ → ⊤))
                ≃ Top 4 C₁ G₀ Λ₁ Ψ₀ (fst can₀E vs) (keep (skip (skip (skip (keep done)))) , s<s z<s)
edgeC3 vs = Σ-fib (λ t →
    Σ-fib (λ ω → ≃-sym (vac0S (TopSqAt 4 C₁ G₀ Λ₁ Ψ₀ (fst (fst can₀E vs)) (fst (snd (fst can₀E vs))) (keep (skip (skip (skip (keep done)))) , s<s z<s) t (inv (enumM0 (TopMapsAt 4 C₁ G₀ Λ₁ Ψ₀ (fst (fst can₀E vs)) (keep (skip (skip (skip (keep done)))) , s<s z<s) t)) ω))))
  ● Σ-base (≃-sym (enumM0 (TopMapsAt 4 C₁ G₀ Λ₁ Ψ₀ (fst (fst can₀E vs)) (keep (skip (skip (skip (keep done)))) , s<s z<s) t))) (TopSq 4 C₁ G₀ Λ₁ Ψ₀ (fst (fst can₀E vs)) (fst (snd (fst can₀E vs))) (keep (skip (skip (skip (keep done)))) , s<s z<s) t))

edgeTop3 : (vs : V5) → E (fst vs) (snd (snd (snd (snd vs)))) ≃ Top 4 C₁ G₀ Λ₁ Ψ₀ (fst can₀E vs) (keep (skip (skip (skip (keep done)))) , s<s z<s)
edgeTop3 vs = ≃-sym (edgeLemma E (fst vs) (snd (snd (snd (snd vs))))) ● edgeC3 vs

-- The edge bc.
edgeC4 : (vs : V5) → Σ (Σ (V × V) (λ w → E (fst w) (snd w)))
                      (λ t → Σ ((fst (snd vs) ≡ fst (fst t)) × (fst (snd (snd vs)) ≡ snd (fst t))) (λ _ → ⊤))
                ≃ Top 4 C₁ G₀ Λ₁ Ψ₀ (fst can₀E vs) (skip (keep (keep (skip (skip done)))) , s<s z<s)
edgeC4 vs = Σ-fib (λ t →
    Σ-fib (λ ω → ≃-sym (vac0S (TopSqAt 4 C₁ G₀ Λ₁ Ψ₀ (fst (fst can₀E vs)) (fst (snd (fst can₀E vs))) (skip (keep (keep (skip (skip done)))) , s<s z<s) t (inv (enumM0 (TopMapsAt 4 C₁ G₀ Λ₁ Ψ₀ (fst (fst can₀E vs)) (skip (keep (keep (skip (skip done)))) , s<s z<s) t)) ω))))
  ● Σ-base (≃-sym (enumM0 (TopMapsAt 4 C₁ G₀ Λ₁ Ψ₀ (fst (fst can₀E vs)) (skip (keep (keep (skip (skip done)))) , s<s z<s) t))) (TopSq 4 C₁ G₀ Λ₁ Ψ₀ (fst (fst can₀E vs)) (fst (snd (fst can₀E vs))) (skip (keep (keep (skip (skip done)))) , s<s z<s) t))

edgeTop4 : (vs : V5) → E (fst (snd vs)) (fst (snd (snd vs))) ≃ Top 4 C₁ G₀ Λ₁ Ψ₀ (fst can₀E vs) (skip (keep (keep (skip (skip done)))) , s<s z<s)
edgeTop4 vs = ≃-sym (edgeLemma E (fst (snd vs)) (fst (snd (snd vs)))) ● edgeC4 vs

-- The edge bd.
edgeC5 : (vs : V5) → Σ (Σ (V × V) (λ w → E (fst w) (snd w)))
                      (λ t → Σ ((fst (snd vs) ≡ fst (fst t)) × (fst (snd (snd (snd vs))) ≡ snd (fst t))) (λ _ → ⊤))
                ≃ Top 4 C₁ G₀ Λ₁ Ψ₀ (fst can₀E vs) (skip (keep (skip (keep (skip done)))) , s<s z<s)
edgeC5 vs = Σ-fib (λ t →
    Σ-fib (λ ω → ≃-sym (vac0S (TopSqAt 4 C₁ G₀ Λ₁ Ψ₀ (fst (fst can₀E vs)) (fst (snd (fst can₀E vs))) (skip (keep (skip (keep (skip done)))) , s<s z<s) t (inv (enumM0 (TopMapsAt 4 C₁ G₀ Λ₁ Ψ₀ (fst (fst can₀E vs)) (skip (keep (skip (keep (skip done)))) , s<s z<s) t)) ω))))
  ● Σ-base (≃-sym (enumM0 (TopMapsAt 4 C₁ G₀ Λ₁ Ψ₀ (fst (fst can₀E vs)) (skip (keep (skip (keep (skip done)))) , s<s z<s) t))) (TopSq 4 C₁ G₀ Λ₁ Ψ₀ (fst (fst can₀E vs)) (fst (snd (fst can₀E vs))) (skip (keep (skip (keep (skip done)))) , s<s z<s) t))

edgeTop5 : (vs : V5) → E (fst (snd vs)) (fst (snd (snd (snd vs)))) ≃ Top 4 C₁ G₀ Λ₁ Ψ₀ (fst can₀E vs) (skip (keep (skip (keep (skip done)))) , s<s z<s)
edgeTop5 vs = ≃-sym (edgeLemma E (fst (snd vs)) (fst (snd (snd (snd vs))))) ● edgeC5 vs

-- The edge be.
edgeC6 : (vs : V5) → Σ (Σ (V × V) (λ w → E (fst w) (snd w)))
                      (λ t → Σ ((fst (snd vs) ≡ fst (fst t)) × (snd (snd (snd (snd vs))) ≡ snd (fst t))) (λ _ → ⊤))
                ≃ Top 4 C₁ G₀ Λ₁ Ψ₀ (fst can₀E vs) (skip (keep (skip (skip (keep done)))) , s<s z<s)
edgeC6 vs = Σ-fib (λ t →
    Σ-fib (λ ω → ≃-sym (vac0S (TopSqAt 4 C₁ G₀ Λ₁ Ψ₀ (fst (fst can₀E vs)) (fst (snd (fst can₀E vs))) (skip (keep (skip (skip (keep done)))) , s<s z<s) t (inv (enumM0 (TopMapsAt 4 C₁ G₀ Λ₁ Ψ₀ (fst (fst can₀E vs)) (skip (keep (skip (skip (keep done)))) , s<s z<s) t)) ω))))
  ● Σ-base (≃-sym (enumM0 (TopMapsAt 4 C₁ G₀ Λ₁ Ψ₀ (fst (fst can₀E vs)) (skip (keep (skip (skip (keep done)))) , s<s z<s) t))) (TopSq 4 C₁ G₀ Λ₁ Ψ₀ (fst (fst can₀E vs)) (fst (snd (fst can₀E vs))) (skip (keep (skip (skip (keep done)))) , s<s z<s) t))

edgeTop6 : (vs : V5) → E (fst (snd vs)) (snd (snd (snd (snd vs)))) ≃ Top 4 C₁ G₀ Λ₁ Ψ₀ (fst can₀E vs) (skip (keep (skip (skip (keep done)))) , s<s z<s)
edgeTop6 vs = ≃-sym (edgeLemma E (fst (snd vs)) (snd (snd (snd (snd vs))))) ● edgeC6 vs

-- The edge cd.
edgeC7 : (vs : V5) → Σ (Σ (V × V) (λ w → E (fst w) (snd w)))
                      (λ t → Σ ((fst (snd (snd vs)) ≡ fst (fst t)) × (fst (snd (snd (snd vs))) ≡ snd (fst t))) (λ _ → ⊤))
                ≃ Top 4 C₁ G₀ Λ₁ Ψ₀ (fst can₀E vs) (skip (skip (keep (keep (skip done)))) , s<s z<s)
edgeC7 vs = Σ-fib (λ t →
    Σ-fib (λ ω → ≃-sym (vac0S (TopSqAt 4 C₁ G₀ Λ₁ Ψ₀ (fst (fst can₀E vs)) (fst (snd (fst can₀E vs))) (skip (skip (keep (keep (skip done)))) , s<s z<s) t (inv (enumM0 (TopMapsAt 4 C₁ G₀ Λ₁ Ψ₀ (fst (fst can₀E vs)) (skip (skip (keep (keep (skip done)))) , s<s z<s) t)) ω))))
  ● Σ-base (≃-sym (enumM0 (TopMapsAt 4 C₁ G₀ Λ₁ Ψ₀ (fst (fst can₀E vs)) (skip (skip (keep (keep (skip done)))) , s<s z<s) t))) (TopSq 4 C₁ G₀ Λ₁ Ψ₀ (fst (fst can₀E vs)) (fst (snd (fst can₀E vs))) (skip (skip (keep (keep (skip done)))) , s<s z<s) t))

edgeTop7 : (vs : V5) → E (fst (snd (snd vs))) (fst (snd (snd (snd vs)))) ≃ Top 4 C₁ G₀ Λ₁ Ψ₀ (fst can₀E vs) (skip (skip (keep (keep (skip done)))) , s<s z<s)
edgeTop7 vs = ≃-sym (edgeLemma E (fst (snd (snd vs))) (fst (snd (snd (snd vs))))) ● edgeC7 vs

-- The edge ce.
edgeC8 : (vs : V5) → Σ (Σ (V × V) (λ w → E (fst w) (snd w)))
                      (λ t → Σ ((fst (snd (snd vs)) ≡ fst (fst t)) × (snd (snd (snd (snd vs))) ≡ snd (fst t))) (λ _ → ⊤))
                ≃ Top 4 C₁ G₀ Λ₁ Ψ₀ (fst can₀E vs) (skip (skip (keep (skip (keep done)))) , s<s z<s)
edgeC8 vs = Σ-fib (λ t →
    Σ-fib (λ ω → ≃-sym (vac0S (TopSqAt 4 C₁ G₀ Λ₁ Ψ₀ (fst (fst can₀E vs)) (fst (snd (fst can₀E vs))) (skip (skip (keep (skip (keep done)))) , s<s z<s) t (inv (enumM0 (TopMapsAt 4 C₁ G₀ Λ₁ Ψ₀ (fst (fst can₀E vs)) (skip (skip (keep (skip (keep done)))) , s<s z<s) t)) ω))))
  ● Σ-base (≃-sym (enumM0 (TopMapsAt 4 C₁ G₀ Λ₁ Ψ₀ (fst (fst can₀E vs)) (skip (skip (keep (skip (keep done)))) , s<s z<s) t))) (TopSq 4 C₁ G₀ Λ₁ Ψ₀ (fst (fst can₀E vs)) (fst (snd (fst can₀E vs))) (skip (skip (keep (skip (keep done)))) , s<s z<s) t))

edgeTop8 : (vs : V5) → E (fst (snd (snd vs))) (snd (snd (snd (snd vs)))) ≃ Top 4 C₁ G₀ Λ₁ Ψ₀ (fst can₀E vs) (skip (skip (keep (skip (keep done)))) , s<s z<s)
edgeTop8 vs = ≃-sym (edgeLemma E (fst (snd (snd vs))) (snd (snd (snd (snd vs))))) ● edgeC8 vs

-- The edge de.
edgeC9 : (vs : V5) → Σ (Σ (V × V) (λ w → E (fst w) (snd w)))
                      (λ t → Σ ((fst (snd (snd (snd vs))) ≡ fst (fst t)) × (snd (snd (snd (snd vs))) ≡ snd (fst t))) (λ _ → ⊤))
                ≃ Top 4 C₁ G₀ Λ₁ Ψ₀ (fst can₀E vs) (skip (skip (skip (keep (keep done)))) , s<s z<s)
edgeC9 vs = Σ-fib (λ t →
    Σ-fib (λ ω → ≃-sym (vac0S (TopSqAt 4 C₁ G₀ Λ₁ Ψ₀ (fst (fst can₀E vs)) (fst (snd (fst can₀E vs))) (skip (skip (skip (keep (keep done)))) , s<s z<s) t (inv (enumM0 (TopMapsAt 4 C₁ G₀ Λ₁ Ψ₀ (fst (fst can₀E vs)) (skip (skip (skip (keep (keep done)))) , s<s z<s) t)) ω))))
  ● Σ-base (≃-sym (enumM0 (TopMapsAt 4 C₁ G₀ Λ₁ Ψ₀ (fst (fst can₀E vs)) (skip (skip (skip (keep (keep done)))) , s<s z<s) t))) (TopSq 4 C₁ G₀ Λ₁ Ψ₀ (fst (fst can₀E vs)) (fst (snd (fst can₀E vs))) (skip (skip (skip (keep (keep done)))) , s<s z<s) t))

edgeTop9 : (vs : V5) → E (fst (snd (snd (snd vs)))) (snd (snd (snd (snd vs)))) ≃ Top 4 C₁ G₀ Λ₁ Ψ₀ (fst can₀E vs) (skip (skip (skip (keep (keep done)))) , s<s z<s)
edgeTop9 vs = ≃-sym (edgeLemma E (fst (snd (snd (snd vs)))) (snd (snd (snd (snd vs))))) ● edgeC9 vs

edgesE : (vs : V5) → Etup vs ≃ ((ρ : Fc 1 4 fzero) → Top 4 C₁ G₀ Λ₁ Ψ₀ (fst can₀E vs) ρ)
edgesE vs =
    ×-equiv (edgeTop0 vs) (×-equiv (edgeTop1 vs) (×-equiv (edgeTop2 vs) (×-equiv (edgeTop3 vs) (×-equiv (edgeTop4 vs) (×-equiv (edgeTop5 vs) (×-equiv (edgeTop6 vs) (×-equiv (edgeTop7 vs) (×-equiv (edgeTop8 vs) (edgeTop9 vs)))))))))
  ● ≃-sym (enumF1 (Top 4 C₁ G₀ Λ₁ Ψ₀ (fst can₀E vs)))

can₁E : Y ≃ SkCone 4 Xs₁ G₁ Ψ₁
can₁E = Σ-fib edgesE ● Σ-base can₀E (λ lo → (ρ : Fc 1 4 fzero) → Top 4 C₁ G₀ Λ₁ Ψ₀ lo ρ) ● ≃-sym SkSplit₀

------------------------------------------------------------------------
-- Triangles.

Ttup : Y → Set
Ttup y = T (fst ((fst y))) (fst (snd ((fst y)))) (fst (snd (snd ((fst y))))) (fst ((snd y))) (fst (snd (snd (snd (snd ((snd y))))))) (fst (snd ((snd y)))) × T (fst ((fst y))) (fst (snd ((fst y)))) (fst (snd (snd (snd ((fst y)))))) (fst ((snd y))) (fst (snd (snd (snd (snd (snd ((snd y)))))))) (fst (snd (snd ((snd y))))) × T (fst ((fst y))) (fst (snd ((fst y)))) (snd (snd (snd (snd ((fst y)))))) (fst ((snd y))) (fst (snd (snd (snd (snd (snd (snd ((snd y))))))))) (fst (snd (snd (snd ((snd y)))))) × T (fst ((fst y))) (fst (snd (snd ((fst y))))) (fst (snd (snd (snd ((fst y)))))) (fst (snd ((snd y)))) (fst (snd (snd (snd (snd (snd (snd (snd ((snd y)))))))))) (fst (snd (snd ((snd y))))) × T (fst ((fst y))) (fst (snd (snd ((fst y))))) (snd (snd (snd (snd ((fst y)))))) (fst (snd ((snd y)))) (fst (snd (snd (snd (snd (snd (snd (snd (snd ((snd y))))))))))) (fst (snd (snd (snd ((snd y)))))) × T (fst ((fst y))) (fst (snd (snd (snd ((fst y)))))) (snd (snd (snd (snd ((fst y)))))) (fst (snd (snd ((snd y))))) (snd (snd (snd (snd (snd (snd (snd (snd (snd ((snd y))))))))))) (fst (snd (snd (snd ((snd y)))))) × T (fst (snd ((fst y)))) (fst (snd (snd ((fst y))))) (fst (snd (snd (snd ((fst y)))))) (fst (snd (snd (snd (snd ((snd y))))))) (fst (snd (snd (snd (snd (snd (snd (snd ((snd y)))))))))) (fst (snd (snd (snd (snd (snd ((snd y)))))))) × T (fst (snd ((fst y)))) (fst (snd (snd ((fst y))))) (snd (snd (snd (snd ((fst y)))))) (fst (snd (snd (snd (snd ((snd y))))))) (fst (snd (snd (snd (snd (snd (snd (snd (snd ((snd y))))))))))) (fst (snd (snd (snd (snd (snd (snd ((snd y))))))))) × T (fst (snd ((fst y)))) (fst (snd (snd (snd ((fst y)))))) (snd (snd (snd (snd ((fst y)))))) (fst (snd (snd (snd (snd (snd ((snd y)))))))) (snd (snd (snd (snd (snd (snd (snd (snd (snd ((snd y))))))))))) (fst (snd (snd (snd (snd (snd (snd ((snd y))))))))) × T (fst (snd (snd ((fst y))))) (fst (snd (snd (snd ((fst y)))))) (snd (snd (snd (snd ((fst y)))))) (fst (snd (snd (snd (snd (snd (snd (snd ((snd y)))))))))) (snd (snd (snd (snd (snd (snd (snd (snd (snd ((snd y))))))))))) (fst (snd (snd (snd (snd (snd (snd (snd (snd ((snd y)))))))))))

LowerExp : Set
LowerExp = Σ Y Ttup

-- The triangle abc.
triC0 : (y : Y) → TriData V E T (fst ((fst y))) (fst (snd ((fst y)))) (fst (snd (snd ((fst y))))) (fst ((snd y))) (fst (snd (snd (snd (snd ((snd y))))))) (fst (snd ((snd y)))) ≃ Top 4 C₂ G₁ Λ₂ Ψ₁ (fst can₁E y) (keep (keep (keep (skip (skip done)))) , s<s (s<s z<s))
triC0 y = Σ-fib (λ t →
    curry6E
  ● Σ-fib (λ ω → ≃-sym (enumS1 (TopSqAt 4 C₂ G₁ Λ₂ Ψ₁ (fst (fst can₁E y)) (fst (snd (fst can₁E y))) (keep (keep (keep (skip (skip done)))) , s<s (s<s z<s)) t (inv (enumM1 (TopMapsAt 4 C₂ G₁ Λ₂ Ψ₁ (fst (fst can₁E y)) (keep (keep (keep (skip (skip done)))) , s<s (s<s z<s)) t)) ω))))
  ● Σ-base (≃-sym (enumM1 (TopMapsAt 4 C₂ G₁ Λ₂ Ψ₁ (fst (fst can₁E y)) (keep (keep (keep (skip (skip done)))) , s<s (s<s z<s)) t))) (TopSq 4 C₂ G₁ Λ₂ Ψ₁ (fst (fst can₁E y)) (fst (snd (fst can₁E y))) (keep (keep (keep (skip (skip done)))) , s<s (s<s z<s)) t))

triTop0 : (y : Y) → T (fst ((fst y))) (fst (snd ((fst y)))) (fst (snd (snd ((fst y))))) (fst ((snd y))) (fst (snd (snd (snd (snd ((snd y))))))) (fst (snd ((snd y)))) ≃ Top 4 C₂ G₁ Λ₂ Ψ₁ (fst can₁E y) (keep (keep (keep (skip (skip done)))) , s<s (s<s z<s))
triTop0 y = ≃-sym (triLemma V E T (fst ((fst y))) (fst (snd ((fst y)))) (fst (snd (snd ((fst y))))) (fst ((snd y))) (fst (snd (snd (snd (snd ((snd y))))))) (fst (snd ((snd y))))) ● triC0 y

-- The triangle abd.
triC1 : (y : Y) → TriData V E T (fst ((fst y))) (fst (snd ((fst y)))) (fst (snd (snd (snd ((fst y)))))) (fst ((snd y))) (fst (snd (snd (snd (snd (snd ((snd y)))))))) (fst (snd (snd ((snd y))))) ≃ Top 4 C₂ G₁ Λ₂ Ψ₁ (fst can₁E y) (keep (keep (skip (keep (skip done)))) , s<s (s<s z<s))
triC1 y = Σ-fib (λ t →
    curry6E
  ● Σ-fib (λ ω → ≃-sym (enumS1 (TopSqAt 4 C₂ G₁ Λ₂ Ψ₁ (fst (fst can₁E y)) (fst (snd (fst can₁E y))) (keep (keep (skip (keep (skip done)))) , s<s (s<s z<s)) t (inv (enumM1 (TopMapsAt 4 C₂ G₁ Λ₂ Ψ₁ (fst (fst can₁E y)) (keep (keep (skip (keep (skip done)))) , s<s (s<s z<s)) t)) ω))))
  ● Σ-base (≃-sym (enumM1 (TopMapsAt 4 C₂ G₁ Λ₂ Ψ₁ (fst (fst can₁E y)) (keep (keep (skip (keep (skip done)))) , s<s (s<s z<s)) t))) (TopSq 4 C₂ G₁ Λ₂ Ψ₁ (fst (fst can₁E y)) (fst (snd (fst can₁E y))) (keep (keep (skip (keep (skip done)))) , s<s (s<s z<s)) t))

triTop1 : (y : Y) → T (fst ((fst y))) (fst (snd ((fst y)))) (fst (snd (snd (snd ((fst y)))))) (fst ((snd y))) (fst (snd (snd (snd (snd (snd ((snd y)))))))) (fst (snd (snd ((snd y))))) ≃ Top 4 C₂ G₁ Λ₂ Ψ₁ (fst can₁E y) (keep (keep (skip (keep (skip done)))) , s<s (s<s z<s))
triTop1 y = ≃-sym (triLemma V E T (fst ((fst y))) (fst (snd ((fst y)))) (fst (snd (snd (snd ((fst y)))))) (fst ((snd y))) (fst (snd (snd (snd (snd (snd ((snd y)))))))) (fst (snd (snd ((snd y)))))) ● triC1 y

-- The triangle abe.
triC2 : (y : Y) → TriData V E T (fst ((fst y))) (fst (snd ((fst y)))) (snd (snd (snd (snd ((fst y)))))) (fst ((snd y))) (fst (snd (snd (snd (snd (snd (snd ((snd y))))))))) (fst (snd (snd (snd ((snd y)))))) ≃ Top 4 C₂ G₁ Λ₂ Ψ₁ (fst can₁E y) (keep (keep (skip (skip (keep done)))) , s<s (s<s z<s))
triC2 y = Σ-fib (λ t →
    curry6E
  ● Σ-fib (λ ω → ≃-sym (enumS1 (TopSqAt 4 C₂ G₁ Λ₂ Ψ₁ (fst (fst can₁E y)) (fst (snd (fst can₁E y))) (keep (keep (skip (skip (keep done)))) , s<s (s<s z<s)) t (inv (enumM1 (TopMapsAt 4 C₂ G₁ Λ₂ Ψ₁ (fst (fst can₁E y)) (keep (keep (skip (skip (keep done)))) , s<s (s<s z<s)) t)) ω))))
  ● Σ-base (≃-sym (enumM1 (TopMapsAt 4 C₂ G₁ Λ₂ Ψ₁ (fst (fst can₁E y)) (keep (keep (skip (skip (keep done)))) , s<s (s<s z<s)) t))) (TopSq 4 C₂ G₁ Λ₂ Ψ₁ (fst (fst can₁E y)) (fst (snd (fst can₁E y))) (keep (keep (skip (skip (keep done)))) , s<s (s<s z<s)) t))

triTop2 : (y : Y) → T (fst ((fst y))) (fst (snd ((fst y)))) (snd (snd (snd (snd ((fst y)))))) (fst ((snd y))) (fst (snd (snd (snd (snd (snd (snd ((snd y))))))))) (fst (snd (snd (snd ((snd y)))))) ≃ Top 4 C₂ G₁ Λ₂ Ψ₁ (fst can₁E y) (keep (keep (skip (skip (keep done)))) , s<s (s<s z<s))
triTop2 y = ≃-sym (triLemma V E T (fst ((fst y))) (fst (snd ((fst y)))) (snd (snd (snd (snd ((fst y)))))) (fst ((snd y))) (fst (snd (snd (snd (snd (snd (snd ((snd y))))))))) (fst (snd (snd (snd ((snd y))))))) ● triC2 y

-- The triangle acd.
triC3 : (y : Y) → TriData V E T (fst ((fst y))) (fst (snd (snd ((fst y))))) (fst (snd (snd (snd ((fst y)))))) (fst (snd ((snd y)))) (fst (snd (snd (snd (snd (snd (snd (snd ((snd y)))))))))) (fst (snd (snd ((snd y))))) ≃ Top 4 C₂ G₁ Λ₂ Ψ₁ (fst can₁E y) (keep (skip (keep (keep (skip done)))) , s<s (s<s z<s))
triC3 y = Σ-fib (λ t →
    curry6E
  ● Σ-fib (λ ω → ≃-sym (enumS1 (TopSqAt 4 C₂ G₁ Λ₂ Ψ₁ (fst (fst can₁E y)) (fst (snd (fst can₁E y))) (keep (skip (keep (keep (skip done)))) , s<s (s<s z<s)) t (inv (enumM1 (TopMapsAt 4 C₂ G₁ Λ₂ Ψ₁ (fst (fst can₁E y)) (keep (skip (keep (keep (skip done)))) , s<s (s<s z<s)) t)) ω))))
  ● Σ-base (≃-sym (enumM1 (TopMapsAt 4 C₂ G₁ Λ₂ Ψ₁ (fst (fst can₁E y)) (keep (skip (keep (keep (skip done)))) , s<s (s<s z<s)) t))) (TopSq 4 C₂ G₁ Λ₂ Ψ₁ (fst (fst can₁E y)) (fst (snd (fst can₁E y))) (keep (skip (keep (keep (skip done)))) , s<s (s<s z<s)) t))

triTop3 : (y : Y) → T (fst ((fst y))) (fst (snd (snd ((fst y))))) (fst (snd (snd (snd ((fst y)))))) (fst (snd ((snd y)))) (fst (snd (snd (snd (snd (snd (snd (snd ((snd y)))))))))) (fst (snd (snd ((snd y))))) ≃ Top 4 C₂ G₁ Λ₂ Ψ₁ (fst can₁E y) (keep (skip (keep (keep (skip done)))) , s<s (s<s z<s))
triTop3 y = ≃-sym (triLemma V E T (fst ((fst y))) (fst (snd (snd ((fst y))))) (fst (snd (snd (snd ((fst y)))))) (fst (snd ((snd y)))) (fst (snd (snd (snd (snd (snd (snd (snd ((snd y)))))))))) (fst (snd (snd ((snd y)))))) ● triC3 y

-- The triangle ace.
triC4 : (y : Y) → TriData V E T (fst ((fst y))) (fst (snd (snd ((fst y))))) (snd (snd (snd (snd ((fst y)))))) (fst (snd ((snd y)))) (fst (snd (snd (snd (snd (snd (snd (snd (snd ((snd y))))))))))) (fst (snd (snd (snd ((snd y)))))) ≃ Top 4 C₂ G₁ Λ₂ Ψ₁ (fst can₁E y) (keep (skip (keep (skip (keep done)))) , s<s (s<s z<s))
triC4 y = Σ-fib (λ t →
    curry6E
  ● Σ-fib (λ ω → ≃-sym (enumS1 (TopSqAt 4 C₂ G₁ Λ₂ Ψ₁ (fst (fst can₁E y)) (fst (snd (fst can₁E y))) (keep (skip (keep (skip (keep done)))) , s<s (s<s z<s)) t (inv (enumM1 (TopMapsAt 4 C₂ G₁ Λ₂ Ψ₁ (fst (fst can₁E y)) (keep (skip (keep (skip (keep done)))) , s<s (s<s z<s)) t)) ω))))
  ● Σ-base (≃-sym (enumM1 (TopMapsAt 4 C₂ G₁ Λ₂ Ψ₁ (fst (fst can₁E y)) (keep (skip (keep (skip (keep done)))) , s<s (s<s z<s)) t))) (TopSq 4 C₂ G₁ Λ₂ Ψ₁ (fst (fst can₁E y)) (fst (snd (fst can₁E y))) (keep (skip (keep (skip (keep done)))) , s<s (s<s z<s)) t))

triTop4 : (y : Y) → T (fst ((fst y))) (fst (snd (snd ((fst y))))) (snd (snd (snd (snd ((fst y)))))) (fst (snd ((snd y)))) (fst (snd (snd (snd (snd (snd (snd (snd (snd ((snd y))))))))))) (fst (snd (snd (snd ((snd y)))))) ≃ Top 4 C₂ G₁ Λ₂ Ψ₁ (fst can₁E y) (keep (skip (keep (skip (keep done)))) , s<s (s<s z<s))
triTop4 y = ≃-sym (triLemma V E T (fst ((fst y))) (fst (snd (snd ((fst y))))) (snd (snd (snd (snd ((fst y)))))) (fst (snd ((snd y)))) (fst (snd (snd (snd (snd (snd (snd (snd (snd ((snd y))))))))))) (fst (snd (snd (snd ((snd y))))))) ● triC4 y

-- The triangle ade.
triC5 : (y : Y) → TriData V E T (fst ((fst y))) (fst (snd (snd (snd ((fst y)))))) (snd (snd (snd (snd ((fst y)))))) (fst (snd (snd ((snd y))))) (snd (snd (snd (snd (snd (snd (snd (snd (snd ((snd y))))))))))) (fst (snd (snd (snd ((snd y)))))) ≃ Top 4 C₂ G₁ Λ₂ Ψ₁ (fst can₁E y) (keep (skip (skip (keep (keep done)))) , s<s (s<s z<s))
triC5 y = Σ-fib (λ t →
    curry6E
  ● Σ-fib (λ ω → ≃-sym (enumS1 (TopSqAt 4 C₂ G₁ Λ₂ Ψ₁ (fst (fst can₁E y)) (fst (snd (fst can₁E y))) (keep (skip (skip (keep (keep done)))) , s<s (s<s z<s)) t (inv (enumM1 (TopMapsAt 4 C₂ G₁ Λ₂ Ψ₁ (fst (fst can₁E y)) (keep (skip (skip (keep (keep done)))) , s<s (s<s z<s)) t)) ω))))
  ● Σ-base (≃-sym (enumM1 (TopMapsAt 4 C₂ G₁ Λ₂ Ψ₁ (fst (fst can₁E y)) (keep (skip (skip (keep (keep done)))) , s<s (s<s z<s)) t))) (TopSq 4 C₂ G₁ Λ₂ Ψ₁ (fst (fst can₁E y)) (fst (snd (fst can₁E y))) (keep (skip (skip (keep (keep done)))) , s<s (s<s z<s)) t))

triTop5 : (y : Y) → T (fst ((fst y))) (fst (snd (snd (snd ((fst y)))))) (snd (snd (snd (snd ((fst y)))))) (fst (snd (snd ((snd y))))) (snd (snd (snd (snd (snd (snd (snd (snd (snd ((snd y))))))))))) (fst (snd (snd (snd ((snd y)))))) ≃ Top 4 C₂ G₁ Λ₂ Ψ₁ (fst can₁E y) (keep (skip (skip (keep (keep done)))) , s<s (s<s z<s))
triTop5 y = ≃-sym (triLemma V E T (fst ((fst y))) (fst (snd (snd (snd ((fst y)))))) (snd (snd (snd (snd ((fst y)))))) (fst (snd (snd ((snd y))))) (snd (snd (snd (snd (snd (snd (snd (snd (snd ((snd y))))))))))) (fst (snd (snd (snd ((snd y))))))) ● triC5 y

-- The triangle bcd.
triC6 : (y : Y) → TriData V E T (fst (snd ((fst y)))) (fst (snd (snd ((fst y))))) (fst (snd (snd (snd ((fst y)))))) (fst (snd (snd (snd (snd ((snd y))))))) (fst (snd (snd (snd (snd (snd (snd (snd ((snd y)))))))))) (fst (snd (snd (snd (snd (snd ((snd y)))))))) ≃ Top 4 C₂ G₁ Λ₂ Ψ₁ (fst can₁E y) (skip (keep (keep (keep (skip done)))) , s<s (s<s z<s))
triC6 y = Σ-fib (λ t →
    curry6E
  ● Σ-fib (λ ω → ≃-sym (enumS1 (TopSqAt 4 C₂ G₁ Λ₂ Ψ₁ (fst (fst can₁E y)) (fst (snd (fst can₁E y))) (skip (keep (keep (keep (skip done)))) , s<s (s<s z<s)) t (inv (enumM1 (TopMapsAt 4 C₂ G₁ Λ₂ Ψ₁ (fst (fst can₁E y)) (skip (keep (keep (keep (skip done)))) , s<s (s<s z<s)) t)) ω))))
  ● Σ-base (≃-sym (enumM1 (TopMapsAt 4 C₂ G₁ Λ₂ Ψ₁ (fst (fst can₁E y)) (skip (keep (keep (keep (skip done)))) , s<s (s<s z<s)) t))) (TopSq 4 C₂ G₁ Λ₂ Ψ₁ (fst (fst can₁E y)) (fst (snd (fst can₁E y))) (skip (keep (keep (keep (skip done)))) , s<s (s<s z<s)) t))

triTop6 : (y : Y) → T (fst (snd ((fst y)))) (fst (snd (snd ((fst y))))) (fst (snd (snd (snd ((fst y)))))) (fst (snd (snd (snd (snd ((snd y))))))) (fst (snd (snd (snd (snd (snd (snd (snd ((snd y)))))))))) (fst (snd (snd (snd (snd (snd ((snd y)))))))) ≃ Top 4 C₂ G₁ Λ₂ Ψ₁ (fst can₁E y) (skip (keep (keep (keep (skip done)))) , s<s (s<s z<s))
triTop6 y = ≃-sym (triLemma V E T (fst (snd ((fst y)))) (fst (snd (snd ((fst y))))) (fst (snd (snd (snd ((fst y)))))) (fst (snd (snd (snd (snd ((snd y))))))) (fst (snd (snd (snd (snd (snd (snd (snd ((snd y)))))))))) (fst (snd (snd (snd (snd (snd ((snd y))))))))) ● triC6 y

-- The triangle bce.
triC7 : (y : Y) → TriData V E T (fst (snd ((fst y)))) (fst (snd (snd ((fst y))))) (snd (snd (snd (snd ((fst y)))))) (fst (snd (snd (snd (snd ((snd y))))))) (fst (snd (snd (snd (snd (snd (snd (snd (snd ((snd y))))))))))) (fst (snd (snd (snd (snd (snd (snd ((snd y))))))))) ≃ Top 4 C₂ G₁ Λ₂ Ψ₁ (fst can₁E y) (skip (keep (keep (skip (keep done)))) , s<s (s<s z<s))
triC7 y = Σ-fib (λ t →
    curry6E
  ● Σ-fib (λ ω → ≃-sym (enumS1 (TopSqAt 4 C₂ G₁ Λ₂ Ψ₁ (fst (fst can₁E y)) (fst (snd (fst can₁E y))) (skip (keep (keep (skip (keep done)))) , s<s (s<s z<s)) t (inv (enumM1 (TopMapsAt 4 C₂ G₁ Λ₂ Ψ₁ (fst (fst can₁E y)) (skip (keep (keep (skip (keep done)))) , s<s (s<s z<s)) t)) ω))))
  ● Σ-base (≃-sym (enumM1 (TopMapsAt 4 C₂ G₁ Λ₂ Ψ₁ (fst (fst can₁E y)) (skip (keep (keep (skip (keep done)))) , s<s (s<s z<s)) t))) (TopSq 4 C₂ G₁ Λ₂ Ψ₁ (fst (fst can₁E y)) (fst (snd (fst can₁E y))) (skip (keep (keep (skip (keep done)))) , s<s (s<s z<s)) t))

triTop7 : (y : Y) → T (fst (snd ((fst y)))) (fst (snd (snd ((fst y))))) (snd (snd (snd (snd ((fst y)))))) (fst (snd (snd (snd (snd ((snd y))))))) (fst (snd (snd (snd (snd (snd (snd (snd (snd ((snd y))))))))))) (fst (snd (snd (snd (snd (snd (snd ((snd y))))))))) ≃ Top 4 C₂ G₁ Λ₂ Ψ₁ (fst can₁E y) (skip (keep (keep (skip (keep done)))) , s<s (s<s z<s))
triTop7 y = ≃-sym (triLemma V E T (fst (snd ((fst y)))) (fst (snd (snd ((fst y))))) (snd (snd (snd (snd ((fst y)))))) (fst (snd (snd (snd (snd ((snd y))))))) (fst (snd (snd (snd (snd (snd (snd (snd (snd ((snd y))))))))))) (fst (snd (snd (snd (snd (snd (snd ((snd y)))))))))) ● triC7 y

-- The triangle bde.
triC8 : (y : Y) → TriData V E T (fst (snd ((fst y)))) (fst (snd (snd (snd ((fst y)))))) (snd (snd (snd (snd ((fst y)))))) (fst (snd (snd (snd (snd (snd ((snd y)))))))) (snd (snd (snd (snd (snd (snd (snd (snd (snd ((snd y))))))))))) (fst (snd (snd (snd (snd (snd (snd ((snd y))))))))) ≃ Top 4 C₂ G₁ Λ₂ Ψ₁ (fst can₁E y) (skip (keep (skip (keep (keep done)))) , s<s (s<s z<s))
triC8 y = Σ-fib (λ t →
    curry6E
  ● Σ-fib (λ ω → ≃-sym (enumS1 (TopSqAt 4 C₂ G₁ Λ₂ Ψ₁ (fst (fst can₁E y)) (fst (snd (fst can₁E y))) (skip (keep (skip (keep (keep done)))) , s<s (s<s z<s)) t (inv (enumM1 (TopMapsAt 4 C₂ G₁ Λ₂ Ψ₁ (fst (fst can₁E y)) (skip (keep (skip (keep (keep done)))) , s<s (s<s z<s)) t)) ω))))
  ● Σ-base (≃-sym (enumM1 (TopMapsAt 4 C₂ G₁ Λ₂ Ψ₁ (fst (fst can₁E y)) (skip (keep (skip (keep (keep done)))) , s<s (s<s z<s)) t))) (TopSq 4 C₂ G₁ Λ₂ Ψ₁ (fst (fst can₁E y)) (fst (snd (fst can₁E y))) (skip (keep (skip (keep (keep done)))) , s<s (s<s z<s)) t))

triTop8 : (y : Y) → T (fst (snd ((fst y)))) (fst (snd (snd (snd ((fst y)))))) (snd (snd (snd (snd ((fst y)))))) (fst (snd (snd (snd (snd (snd ((snd y)))))))) (snd (snd (snd (snd (snd (snd (snd (snd (snd ((snd y))))))))))) (fst (snd (snd (snd (snd (snd (snd ((snd y))))))))) ≃ Top 4 C₂ G₁ Λ₂ Ψ₁ (fst can₁E y) (skip (keep (skip (keep (keep done)))) , s<s (s<s z<s))
triTop8 y = ≃-sym (triLemma V E T (fst (snd ((fst y)))) (fst (snd (snd (snd ((fst y)))))) (snd (snd (snd (snd ((fst y)))))) (fst (snd (snd (snd (snd (snd ((snd y)))))))) (snd (snd (snd (snd (snd (snd (snd (snd (snd ((snd y))))))))))) (fst (snd (snd (snd (snd (snd (snd ((snd y)))))))))) ● triC8 y

-- The triangle cde.
triC9 : (y : Y) → TriData V E T (fst (snd (snd ((fst y))))) (fst (snd (snd (snd ((fst y)))))) (snd (snd (snd (snd ((fst y)))))) (fst (snd (snd (snd (snd (snd (snd (snd ((snd y)))))))))) (snd (snd (snd (snd (snd (snd (snd (snd (snd ((snd y))))))))))) (fst (snd (snd (snd (snd (snd (snd (snd (snd ((snd y))))))))))) ≃ Top 4 C₂ G₁ Λ₂ Ψ₁ (fst can₁E y) (skip (skip (keep (keep (keep done)))) , s<s (s<s z<s))
triC9 y = Σ-fib (λ t →
    curry6E
  ● Σ-fib (λ ω → ≃-sym (enumS1 (TopSqAt 4 C₂ G₁ Λ₂ Ψ₁ (fst (fst can₁E y)) (fst (snd (fst can₁E y))) (skip (skip (keep (keep (keep done)))) , s<s (s<s z<s)) t (inv (enumM1 (TopMapsAt 4 C₂ G₁ Λ₂ Ψ₁ (fst (fst can₁E y)) (skip (skip (keep (keep (keep done)))) , s<s (s<s z<s)) t)) ω))))
  ● Σ-base (≃-sym (enumM1 (TopMapsAt 4 C₂ G₁ Λ₂ Ψ₁ (fst (fst can₁E y)) (skip (skip (keep (keep (keep done)))) , s<s (s<s z<s)) t))) (TopSq 4 C₂ G₁ Λ₂ Ψ₁ (fst (fst can₁E y)) (fst (snd (fst can₁E y))) (skip (skip (keep (keep (keep done)))) , s<s (s<s z<s)) t))

triTop9 : (y : Y) → T (fst (snd (snd ((fst y))))) (fst (snd (snd (snd ((fst y)))))) (snd (snd (snd (snd ((fst y)))))) (fst (snd (snd (snd (snd (snd (snd (snd ((snd y)))))))))) (snd (snd (snd (snd (snd (snd (snd (snd (snd ((snd y))))))))))) (fst (snd (snd (snd (snd (snd (snd (snd (snd ((snd y))))))))))) ≃ Top 4 C₂ G₁ Λ₂ Ψ₁ (fst can₁E y) (skip (skip (keep (keep (keep done)))) , s<s (s<s z<s))
triTop9 y = ≃-sym (triLemma V E T (fst (snd (snd ((fst y))))) (fst (snd (snd (snd ((fst y)))))) (snd (snd (snd (snd ((fst y)))))) (fst (snd (snd (snd (snd (snd (snd (snd ((snd y)))))))))) (snd (snd (snd (snd (snd (snd (snd (snd (snd ((snd y))))))))))) (fst (snd (snd (snd (snd (snd (snd (snd (snd ((snd y)))))))))))) ● triC9 y

trisE : (y : Y) → Ttup y ≃ ((ρ : Fc 2 4 fzero) → Top 4 C₂ G₁ Λ₂ Ψ₁ (fst can₁E y) ρ)
trisE y =
    ×-equiv (triTop0 y) (×-equiv (triTop1 y) (×-equiv (triTop2 y) (×-equiv (triTop3 y) (×-equiv (triTop4 y) (×-equiv (triTop5 y) (×-equiv (triTop6 y) (×-equiv (triTop7 y) (×-equiv (triTop8 y) (triTop9 y)))))))))
  ● ≃-sym (enumF2 (Top 4 C₂ G₁ Λ₂ Ψ₁ (fst can₁E y)))

-- The lower data of ∂Δ⁴, as a cone in degrees ≤ 2.
can₂E : LowerExp ≃ SkCone 4 Xs₂ G₂ Ψ₂
can₂E = Σ-fib trisE ● Σ-base can₁E (λ lo → (ρ : Fc 2 4 fzero) → Top 4 C₂ G₁ Λ₂ Ψ₁ lo ρ) ● ≃-sym SkSplit₁
