{-# OPTIONS --two-level --without-K --termination-depth=3 --lossy-unification #-}

------------------------------------------------------------------------
-- Based path types at edges and at triangles are equal when their data are
-- related by coercions.
--
-- At levels ≥ 3 a based path type is given by the Reedy J, and two of them
-- are compared by comparing J's.  At levels 1–2 it is NatI's PathOver2 or
-- NatTri's PO3, so here we compare two such types whose data are levelwise
-- coercions (DCo, Conversions.Step09) of each other:
--
--   pack2, pack3   the relations of two PathOver2 (PO3) data agree as a
--                  Σ-packed outer equality when they agree at related
--                  arguments (funextᴺ, after the vertex types);
--   po3-gen        PO3's form of Model.IdentityLayers.po2-coe, with the
--                  vertex types, points and paths also coerced;
--   PF1s-rel       the edge layer at two closures is the same type when
--                  A's labels agree at DCo-related skeleta, and the
--                  vertex values (q), vertex paths (r), a's labels (dsk)
--                  and the labels (a, y) are related;
--   PF2s-rel       the same for the (opaque) triangle layer; also A's
--                  edge labels at the restricted closures agree at
--                  related skeleta (the PO3's edge relations);
--   HAr            labels of A [f] at a closure are A's at f's image at
--                  any DCo-related skeleton (Conversions.Step12.HAt without
--                  a conversion);
--   HAc            labels of A and B at DCo-related skeleta agree, for a
--                  conversion e : A ≈ B;
--   Jstd-rel       Interp's Jstd (Jt's vertex labels) along coercions of
--                  every datum (as Conversions.Step09.Jb-rel).
------------------------------------------------------------------------

module Cayley.Comparison.Model.Conversions.Step10 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; reflᵉ ; _≡ᶠ_ ; reflᶠ ; apᶠ ; Thᵉ ; done ; keep ; skip ; _⊙ᵉ_)
open import Cayley.Comparison.Model.OuterTransport using (trF ; _∙ᶠ_)
open import Cayley.Comparison.Model.OuterSigma using (ttᵉ ; _,ᵉ_ ; fstᵉ ; sndᵉ)
open import Cayley.Comparison.Model.Contexts
open import Cayley.Comparison.Model.Terms using (ext ; pairCS ; DSec ; dsk)
open import Cayley.Comparison.Model.Reindexing using (CoeOf ; cmk ; c-co ; c-∘ ; c-inv ; dlab-c ; CMap ; cmS ; LvlM ; rx ; φ)
open import Cayley.Correctness.Syntax.RelationalModel using (PathOver2)
open import Cayley.Correctness.Syntax.Base using (Jstd)
open import Cayley.Comparison.Naturality.Triangles.Generic using (Tri ; PO3)
open import Cayley.Comparison.Model.IdentityLayers using (po2-coe ; P1s ; P2s ; PF1s ; PF2s ; PF2b)
open import Cayley.Comparison.Model.Conversions.Step07 using (funextᴺ)
open import Cayley.Comparison.Model.Conversions.Base using (Cv ; cvS)
open import Cayley.Comparison.Model.Conversions.Step09 using (DCo ; dco-same ; dco-φ ; dco-cvS)

------------------------------------------------------------------------
-- Generic lemmas.

private
  cr : {A : Set} {x : A} → CoeOf x x
  cr = cmk reflᶠ reflᶠ

pack2 : {A₀ A₁ B₀ B₁ : Set} {R : A₀ → A₁ → Set} {S : B₀ → B₁ → Set} (e₀ : A₀ ≡ᶠ B₀) (e₁ : A₁ ≡ᶠ B₁)
      → ((x₀ : A₀) (x₁ : A₁) (x₀' : B₀) (x₁' : B₁) → CoeOf x₀' x₀ → CoeOf x₁' x₁ → R x₀ x₁ ≡ᶠ S x₀' x₁')
      → _≡ᶠ_ {A = Σ Set (λ X → Σ Set (λ Y → X → Y → Set))} (A₀ , (A₁ , R)) (B₀ , (B₁ , S))
pack2 {A₀} {A₁} reflᶠ reflᶠ h =
  apᶠ (λ Z → A₀ , (A₁ , Z)) (funextᴺ (λ x₀ → funextᴺ (λ x₁ → h x₀ x₁ x₀ x₁ cr cr)))

Pk3 : Set₁
Pk3 = Σ Set (λ X₁ → Σ Set (λ X₂ → Σ Set (λ X₃ → Σ (X₁ → X₂ → Set) (λ X₁₂ → Σ (X₂ → X₃ → Set) (λ X₂₃ →
        Σ (X₁ → X₃ → Set) (λ X₁₃ → Tri X₁₂ X₂₃ X₁₃))))))

private
  pack3' : {A₁ A₂ A₃ : Set} {A₁₂ B₁₂ : A₁ → A₂ → Set} {A₂₃ B₂₃ : A₂ → A₃ → Set} {A₁₃ B₁₃ : A₁ → A₃ → Set}
           {Aᵀ : Tri A₁₂ A₂₃ A₁₃} {Bᵀ : Tri B₁₂ B₂₃ B₁₃}
         → A₁₂ ≡ᶠ B₁₂ → A₂₃ ≡ᶠ B₂₃ → A₁₃ ≡ᶠ B₁₃
         → ((x₁ : A₁) (x₂ : A₂) (x₃ : A₃) (x₁₂ : A₁₂ x₁ x₂) (x₂₃ : A₂₃ x₂ x₃) (x₁₃ : A₁₃ x₁ x₃)
            (x₁₂' : B₁₂ x₁ x₂) (x₂₃' : B₂₃ x₂ x₃) (x₁₃' : B₁₃ x₁ x₃)
            → CoeOf x₁₂' x₁₂ → CoeOf x₂₃' x₂₃ → CoeOf x₁₃' x₁₃ → Aᵀ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ ≡ᶠ Bᵀ x₁ x₂ x₃ x₁₂' x₂₃' x₁₃')
         → _≡ᶠ_ {A = Pk3} (A₁ , (A₂ , (A₃ , (A₁₂ , (A₂₃ , (A₁₃ , Aᵀ)))))) (A₁ , (A₂ , (A₃ , (B₁₂ , (B₂₃ , (B₁₃ , Bᵀ))))))
  pack3' {A₁} {A₂} {A₃} {A₁₂} {A₂₃ = A₂₃} {A₁₃ = A₁₃} reflᶠ reflᶠ reflᶠ h =
    apᶠ (λ Z → A₁ , (A₂ , (A₃ , (A₁₂ , (A₂₃ , (A₁₃ , Z))))))
        (funextᴺ (λ x₁ → funextᴺ (λ x₂ → funextᴺ (λ x₃ → funextᴺ (λ x₁₂ → funextᴺ (λ x₂₃ → funextᴺ (λ x₁₃ →
          h x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ x₁₂ x₂₃ x₁₃ cr cr cr)))))))

pack3 : {A₁ A₂ A₃ B₁ B₂ B₃ : Set} {A₁₂ : A₁ → A₂ → Set} {A₂₃ : A₂ → A₃ → Set} {A₁₃ : A₁ → A₃ → Set}
        {B₁₂ : B₁ → B₂ → Set} {B₂₃ : B₂ → B₃ → Set} {B₁₃ : B₁ → B₃ → Set} {Aᵀ : Tri A₁₂ A₂₃ A₁₃} {Bᵀ : Tri B₁₂ B₂₃ B₁₃}
      → A₁ ≡ᶠ B₁ → A₂ ≡ᶠ B₂ → A₃ ≡ᶠ B₃
      → ((x₁ : A₁) (x₂ : A₂) (x₁' : B₁) (x₂' : B₂) → CoeOf x₁' x₁ → CoeOf x₂' x₂ → A₁₂ x₁ x₂ ≡ᶠ B₁₂ x₁' x₂')
      → ((x₂ : A₂) (x₃ : A₃) (x₂' : B₂) (x₃' : B₃) → CoeOf x₂' x₂ → CoeOf x₃' x₃ → A₂₃ x₂ x₃ ≡ᶠ B₂₃ x₂' x₃')
      → ((x₁ : A₁) (x₃ : A₃) (x₁' : B₁) (x₃' : B₃) → CoeOf x₁' x₁ → CoeOf x₃' x₃ → A₁₃ x₁ x₃ ≡ᶠ B₁₃ x₁' x₃')
      → ((x₁ : A₁) (x₂ : A₂) (x₃ : A₃) (x₁₂ : A₁₂ x₁ x₂) (x₂₃ : A₂₃ x₂ x₃) (x₁₃ : A₁₃ x₁ x₃)
         (x₁' : B₁) (x₂' : B₂) (x₃' : B₃) (x₁₂' : B₁₂ x₁' x₂') (x₂₃' : B₂₃ x₂' x₃') (x₁₃' : B₁₃ x₁' x₃')
         → CoeOf x₁' x₁ → CoeOf x₂' x₂ → CoeOf x₃' x₃ → CoeOf x₁₂' x₁₂ → CoeOf x₂₃' x₂₃ → CoeOf x₁₃' x₁₃
         → Aᵀ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ ≡ᶠ Bᵀ x₁' x₂' x₃' x₁₂' x₂₃' x₁₃')
      → _≡ᶠ_ {A = Pk3} (A₁ , (A₂ , (A₃ , (A₁₂ , (A₂₃ , (A₁₃ , Aᵀ)))))) (B₁ , (B₂ , (B₃ , (B₁₂ , (B₂₃ , (B₁₃ , Bᵀ))))))
pack3 reflᶠ reflᶠ reflᶠ h₁₂ h₂₃ h₁₃ hᵀ =
  pack3' (funextᴺ (λ x → funextᴺ (λ y → h₁₂ x y x y cr cr))) (funextᴺ (λ x → funextᴺ (λ y → h₂₃ x y x y cr cr)))
         (funextᴺ (λ x → funextᴺ (λ y → h₁₃ x y x y cr cr)))
         (λ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ x₁₂' x₂₃' x₁₃' c₁₂ c₂₃ c₁₃ → hᵀ x₁ x₂ x₃ x₁₂ x₂₃ x₁₃ x₁ x₂ x₃ x₁₂' x₂₃' x₁₃' cr cr cr c₁₂ c₂₃ c₁₃)

-- PO3 along coercions of every datum (vertex types and points first).
po3-gen : {A₁ A₂ A₃ B₁ B₂ B₃ : Set} {A₁₂ : A₁ → A₂ → Set} {A₂₃ : A₂ → A₃ → Set} {A₁₃ : A₁ → A₃ → Set}
          {B₁₂ : B₁ → B₂ → Set} {B₂₃ : B₂ → B₃ → Set} {B₁₃ : B₁ → B₃ → Set} {Aᵀ : Tri A₁₂ A₂₃ A₁₃} {Bᵀ : Tri B₁₂ B₂₃ B₁₃}
          {a₁ y₁ : A₁} {a₂ y₂ : A₂} {a₃ y₃ : A₃} {b₁ z₁ : B₁} {b₂ z₂ : B₂} {b₃ z₃ : B₃}
          {a₁₂ : A₁₂ a₁ a₂} {y₁₂ : A₁₂ y₁ y₂} {a₂₃ : A₂₃ a₂ a₃} {y₂₃ : A₂₃ y₂ y₃} {a₁₃ : A₁₃ a₁ a₃} {y₁₃ : A₁₃ y₁ y₃}
          {b₁₂ : B₁₂ b₁ b₂} {z₁₂ : B₁₂ z₁ z₂} {b₂₃ : B₂₃ b₂ b₃} {z₂₃ : B₂₃ z₂ z₃} {b₁₃ : B₁₃ b₁ b₃} {z₁₃ : B₁₃ z₁ z₃}
          {p₁ : a₁ ≡ y₁} {p₂ : a₂ ≡ y₂} {p₃ : a₃ ≡ y₃} {p₁' : b₁ ≡ z₁} {p₂' : b₂ ≡ z₂} {p₃' : b₃ ≡ z₃}
          {c₁₂ : PathOver2 A₁₂ p₁ p₂ a₁₂ y₁₂} {c₂₃ : PathOver2 A₂₃ p₂ p₃ a₂₃ y₂₃} {c₁₃ : PathOver2 A₁₃ p₁ p₃ a₁₃ y₁₃}
          {c₁₂' : PathOver2 B₁₂ p₁' p₂' b₁₂ z₁₂} {c₂₃' : PathOver2 B₂₃ p₂' p₃' b₂₃ z₂₃} {c₁₃' : PathOver2 B₁₃ p₁' p₃' b₁₃ z₁₃}
          {u : Aᵀ a₁ a₂ a₃ a₁₂ a₂₃ a₁₃} {v : Aᵀ y₁ y₂ y₃ y₁₂ y₂₃ y₁₃}
          {u' : Bᵀ b₁ b₂ b₃ b₁₂ b₂₃ b₁₃} {v' : Bᵀ z₁ z₂ z₃ z₁₂ z₂₃ z₁₃}
        → CoeOf b₁ a₁ → CoeOf b₂ a₂ → CoeOf b₃ a₃ → CoeOf z₁ y₁ → CoeOf z₂ y₂ → CoeOf z₃ y₃
        → _≡ᶠ_ {A = Pk3} (A₁ , (A₂ , (A₃ , (A₁₂ , (A₂₃ , (A₁₃ , Aᵀ)))))) (B₁ , (B₂ , (B₃ , (B₁₂ , (B₂₃ , (B₁₃ , Bᵀ))))))
        → CoeOf b₁₂ a₁₂ → CoeOf b₂₃ a₂₃ → CoeOf b₁₃ a₁₃ → CoeOf z₁₂ y₁₂ → CoeOf z₂₃ y₂₃ → CoeOf z₁₃ y₁₃
        → CoeOf p₁' p₁ → CoeOf p₂' p₂ → CoeOf p₃' p₃ → CoeOf c₁₂' c₁₂ → CoeOf c₂₃' c₂₃ → CoeOf c₁₃' c₁₃
        → CoeOf u' u → CoeOf v' v
        → PO3 Aᵀ p₁ p₂ p₃ c₁₂ c₂₃ c₁₃ u v ≡ᶠ PO3 Bᵀ p₁' p₂' p₃' c₁₂' c₂₃' c₁₃' u' v'
po3-gen (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ) reflᶠ
        (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ)
        (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ)
        (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ) = reflᶠ

-- Relations of tuples over the vertices and edges of an edge or a
-- triangle, from their components.
two : {Z : Thᵉ (suc zero) (suc (suc zero)) → SSet₁} → Z (keep (skip done)) → Z (skip (keep done)) → (τ : Thᵉ (suc zero) (suc (suc zero))) → Z τ
two h₀ h₁ (keep (skip done)) = h₀
two h₀ h₁ (skip (keep done)) = h₁

three : {Z : Thᵉ (suc zero) (suc (suc (suc zero))) → SSet₁}
      → Z (keep (skip (skip done))) → Z (skip (keep (skip done))) → Z (skip (skip (keep done)))
      → (τ : Thᵉ (suc zero) (suc (suc (suc zero)))) → Z τ
three h₀ h₁ h₂ (keep (skip (skip done))) = h₀
three h₀ h₁ h₂ (skip (keep (skip done))) = h₁
three h₀ h₁ h₂ (skip (skip (keep done))) = h₂

three₂ : {Z : Thᵉ (suc (suc zero)) (suc (suc (suc zero))) → SSet₁}
       → Z (keep (keep (skip done))) → Z (keep (skip (keep done))) → Z (skip (keep (keep done)))
       → (τ : Thᵉ (suc (suc zero)) (suc (suc (suc zero)))) → Z τ
three₂ h₀₁ h₀₂ h₁₂ (keep (keep (skip done))) = h₀₁
three₂ h₀₁ h₀₂ h₁₂ (keep (skip (keep done))) = h₀₂
three₂ h₀₁ h₀₂ h₁₂ (skip (keep (keep done))) = h₁₂
three₂ h₀₁ h₀₂ h₁₂ (skip (skip (keep ())))
three₂ h₀₁ h₀₂ h₁₂ (skip (skip (skip ())))

------------------------------------------------------------------------
-- The edge layer.

PF1s-rel : {d : ℕᵉ} {Γ₁ Γ₂ : CTw (suc (suc zero)) d} {A₁ : DTw (suc (suc zero)) Γ₁} {A₂ : DTw (suc (suc zero)) Γ₂}
           {a₁ : DSec (suc (suc zero)) Γ₁ A₁} {a₂ : DSec (suc (suc zero)) Γ₂ A₂} {σ : Thᵉ (suc (suc zero)) (suc d)}
           {s₁ : CS (suc zero) (fstᵉ Γ₁) σ} {s₂ : CS (suc zero) (fstᵉ Γ₂) σ}
           {q₁ : DSk (suc zero) (fstᵉ Γ₁) (fstᵉ A₁) σ s₁} {q₂ : DSk (suc zero) (fstᵉ Γ₂) (fstᵉ A₂) σ s₂}
           {γ₁ : LvlR.CL (sndᵉ Γ₁) σ s₁} {γ₂ : LvlR.CL (sndᵉ Γ₂) σ s₂} {y₁ : sndᵉ A₁ σ s₁ γ₁ q₁} {y₂ : sndᵉ A₂ σ s₂ γ₂ q₂}
           {r₁ : DSk (suc zero) (ext (suc zero) (fstᵉ Γ₁) (fstᵉ A₁)) (P1s (fstᵉ Γ₁) (fstᵉ A₁) (fstᵉ a₁)) σ
                     (pairCS (suc zero) (fstᵉ Γ₁) (fstᵉ A₁) σ s₁ q₁)}
           {r₂ : DSk (suc zero) (ext (suc zero) (fstᵉ Γ₂) (fstᵉ A₂)) (P1s (fstᵉ Γ₂) (fstᵉ A₂) (fstᵉ a₂)) σ
                     (pairCS (suc zero) (fstᵉ Γ₂) (fstᵉ A₂) σ s₂ q₂)}
         → ((u : DSk (suc zero) (fstᵉ Γ₁) (fstᵉ A₁) σ s₁) (v : DSk (suc zero) (fstᵉ Γ₂) (fstᵉ A₂) σ s₂)
            → DCo (suc zero) {Γ = fstᵉ Γ₂} {fstᵉ Γ₁} {fstᵉ A₂} {fstᵉ A₁} {suc zero} {σ} {s₂} {s₁} v u
            → sndᵉ A₁ σ s₁ γ₁ u ≡ᶠ sndᵉ A₂ σ s₂ γ₂ v)
         → DCo (suc zero) {Γ = fstᵉ Γ₂} {fstᵉ Γ₁} {fstᵉ A₂} {fstᵉ A₁} {suc zero} {σ} {s₂} {s₁} q₂ q₁
         → DCo (suc zero) {Γ = ext (suc zero) (fstᵉ Γ₂) (fstᵉ A₂)} {ext (suc zero) (fstᵉ Γ₁) (fstᵉ A₁)}
               {P1s (fstᵉ Γ₂) (fstᵉ A₂) (fstᵉ a₂)} {P1s (fstᵉ Γ₁) (fstᵉ A₁) (fstᵉ a₁)} {suc zero} {σ}
               {pairCS (suc zero) (fstᵉ Γ₂) (fstᵉ A₂) σ s₂ q₂} {pairCS (suc zero) (fstᵉ Γ₁) (fstᵉ A₁) σ s₁ q₁} r₂ r₁
         → DCo (suc zero) {Γ = fstᵉ Γ₂} {fstᵉ Γ₁} {fstᵉ A₂} {fstᵉ A₁} {suc zero} {σ} {s₂} {s₁}
               (dsk (suc zero) (fstᵉ Γ₂) (fstᵉ A₂) (fstᵉ a₂) σ s₂) (dsk (suc zero) (fstᵉ Γ₁) (fstᵉ A₁) (fstᵉ a₁) σ s₁)
         → CoeOf (sndᵉ a₂ σ s₂ γ₂) (sndᵉ a₁ σ s₁ γ₁) → CoeOf y₂ y₁
         → PF1s Γ₁ A₁ a₁ σ s₁ q₁ γ₁ y₁ r₁ ≡ᶠ PF1s Γ₂ A₂ a₂ σ s₂ q₂ γ₂ y₂ r₂
PF1s-rel hA hq hr hav ha hy =
  po2-coe (sndᵉ hav v₀) (sndᵉ hav v₁) (sndᵉ hq v₀) (sndᵉ hq v₁)
          (pack2 (CoeOf.cp (sndᵉ hq v₀)) (CoeOf.cp (sndᵉ hq v₁))
                 (λ x₀ x₁ x₀' x₁' c₀ c₁ → hA (tt , (x₀ , (x₁ , tt))) (tt , (x₀' , (x₁' , tt))) (ttᵉ ,ᵉ two c₀ c₁)))
          (sndᵉ hr v₀) (sndᵉ hr v₁) ha hy
  where
    v₀ v₁ : Thᵉ (suc zero) (suc (suc zero))
    v₀ = keep (skip done)
    v₁ = skip (keep done)

------------------------------------------------------------------------
-- The triangle layer: PF2b relationally (transparent), then PF2s.

Lay2 : SSet₁
Lay2 = {d : ℕᵉ} (Γ : CTw (suc (suc (suc zero))) d) (A : DTw (suc (suc (suc zero))) Γ) (a : DSec (suc (suc (suc zero))) Γ A)
       (σ : Thᵉ (suc (suc (suc zero))) (suc d)) (s : CS (suc (suc zero)) (fstᵉ Γ) σ)
       (q : DSk (suc (suc zero)) (fstᵉ Γ) (fstᵉ A) σ s) (γ : LvlR.CL (sndᵉ Γ) σ s) (y : sndᵉ A σ s γ q)
     → DSk (suc (suc zero)) (ext (suc (suc zero)) (fstᵉ Γ) (fstᵉ A)) (P2s (fstᵉ Γ) (fstᵉ A) (fstᵉ a)) σ
           (pairCS (suc (suc zero)) (fstᵉ Γ) (fstᵉ A) σ s q) → Set

Rel2 : Lay2 → SSet₁
Rel2 F =
  {d : ℕᵉ} {Γ₁ Γ₂ : CTw (suc (suc (suc zero))) d} {A₁ : DTw (suc (suc (suc zero))) Γ₁} {A₂ : DTw (suc (suc (suc zero))) Γ₂}
  {a₁ : DSec (suc (suc (suc zero))) Γ₁ A₁} {a₂ : DSec (suc (suc (suc zero))) Γ₂ A₂} {σ : Thᵉ (suc (suc (suc zero))) (suc d)}
  {s₁ : CS (suc (suc zero)) (fstᵉ Γ₁) σ} {s₂ : CS (suc (suc zero)) (fstᵉ Γ₂) σ}
  {q₁ : DSk (suc (suc zero)) (fstᵉ Γ₁) (fstᵉ A₁) σ s₁} {q₂ : DSk (suc (suc zero)) (fstᵉ Γ₂) (fstᵉ A₂) σ s₂}
  {γ₁ : LvlR.CL (sndᵉ Γ₁) σ s₁} {γ₂ : LvlR.CL (sndᵉ Γ₂) σ s₂} {y₁ : sndᵉ A₁ σ s₁ γ₁ q₁} {y₂ : sndᵉ A₂ σ s₂ γ₂ q₂}
  {r₁ : DSk (suc (suc zero)) (ext (suc (suc zero)) (fstᵉ Γ₁) (fstᵉ A₁)) (P2s (fstᵉ Γ₁) (fstᵉ A₁) (fstᵉ a₁)) σ
            (pairCS (suc (suc zero)) (fstᵉ Γ₁) (fstᵉ A₁) σ s₁ q₁)}
  {r₂ : DSk (suc (suc zero)) (ext (suc (suc zero)) (fstᵉ Γ₂) (fstᵉ A₂)) (P2s (fstᵉ Γ₂) (fstᵉ A₂) (fstᵉ a₂)) σ
            (pairCS (suc (suc zero)) (fstᵉ Γ₂) (fstᵉ A₂) σ s₂ q₂)}
  → ((u : DSk (suc (suc zero)) (fstᵉ Γ₁) (fstᵉ A₁) σ s₁) (v : DSk (suc (suc zero)) (fstᵉ Γ₂) (fstᵉ A₂) σ s₂)
     → DCo (suc (suc zero)) {Γ = fstᵉ Γ₂} {fstᵉ Γ₁} {fstᵉ A₂} {fstᵉ A₁} {suc (suc zero)} {σ} {s₂} {s₁} v u
     → sndᵉ A₁ σ s₁ γ₁ u ≡ᶠ sndᵉ A₂ σ s₂ γ₂ v)
  → ((υ : Thᵉ (suc (suc zero)) (suc (suc (suc zero))))
     (u : DSk (suc zero) (fstᵉ (fstᵉ Γ₁)) (fstᵉ (fstᵉ A₁)) (σ ⊙ᵉ υ)
              (res (suc zero) (fstᵉ (fstᵉ Γ₁)) σ υ (LvlR.dec (sndᵉ (fstᵉ Γ₁)) σ s₁)))
     (v : DSk (suc zero) (fstᵉ (fstᵉ Γ₂)) (fstᵉ (fstᵉ A₂)) (σ ⊙ᵉ υ)
              (res (suc zero) (fstᵉ (fstᵉ Γ₂)) σ υ (LvlR.dec (sndᵉ (fstᵉ Γ₂)) σ s₂)))
     → DCo (suc zero) {Γ = fstᵉ (fstᵉ Γ₂)} {fstᵉ (fstᵉ Γ₁)} {fstᵉ (fstᵉ A₂)} {fstᵉ (fstᵉ A₁)} {suc zero} {σ ⊙ᵉ υ}
           {res (suc zero) (fstᵉ (fstᵉ Γ₂)) σ υ (LvlR.dec (sndᵉ (fstᵉ Γ₂)) σ s₂)}
           {res (suc zero) (fstᵉ (fstᵉ Γ₁)) σ υ (LvlR.dec (sndᵉ (fstᵉ Γ₁)) σ s₁)} v u
     → sndᵉ (fstᵉ A₁) (σ ⊙ᵉ υ) (res (suc zero) (fstᵉ (fstᵉ Γ₁)) σ υ (LvlR.dec (sndᵉ (fstᵉ Γ₁)) σ s₁))
            (LvlR.lab (sndᵉ (fstᵉ Γ₁)) σ s₁ υ) u
       ≡ᶠ sndᵉ (fstᵉ A₂) (σ ⊙ᵉ υ) (res (suc zero) (fstᵉ (fstᵉ Γ₂)) σ υ (LvlR.dec (sndᵉ (fstᵉ Γ₂)) σ s₂))
              (LvlR.lab (sndᵉ (fstᵉ Γ₂)) σ s₂ υ) v)
  → DCo (suc (suc zero)) {Γ = fstᵉ Γ₂} {fstᵉ Γ₁} {fstᵉ A₂} {fstᵉ A₁} {suc (suc zero)} {σ} {s₂} {s₁} q₂ q₁
  → DCo (suc (suc zero)) {Γ = ext (suc (suc zero)) (fstᵉ Γ₂) (fstᵉ A₂)} {ext (suc (suc zero)) (fstᵉ Γ₁) (fstᵉ A₁)}
        {P2s (fstᵉ Γ₂) (fstᵉ A₂) (fstᵉ a₂)} {P2s (fstᵉ Γ₁) (fstᵉ A₁) (fstᵉ a₁)} {suc (suc zero)} {σ}
        {pairCS (suc (suc zero)) (fstᵉ Γ₂) (fstᵉ A₂) σ s₂ q₂} {pairCS (suc (suc zero)) (fstᵉ Γ₁) (fstᵉ A₁) σ s₁ q₁} r₂ r₁
  → DCo (suc (suc zero)) {Γ = fstᵉ Γ₂} {fstᵉ Γ₁} {fstᵉ A₂} {fstᵉ A₁} {suc (suc zero)} {σ} {s₂} {s₁}
        (dsk (suc (suc zero)) (fstᵉ Γ₂) (fstᵉ A₂) (fstᵉ a₂) σ s₂) (dsk (suc (suc zero)) (fstᵉ Γ₁) (fstᵉ A₁) (fstᵉ a₁) σ s₁)
  → CoeOf (sndᵉ a₂ σ s₂ γ₂) (sndᵉ a₁ σ s₁ γ₁) → CoeOf y₂ y₁
  → F Γ₁ A₁ a₁ σ s₁ q₁ γ₁ y₁ r₁ ≡ᶠ F Γ₂ A₂ a₂ σ s₂ q₂ γ₂ y₂ r₂

PF2b-rel : Rel2 PF2b
PF2b-rel {Γ₁ = Γ₁} {Γ₂} {A₁} {A₂} {σ = σ} {s₁} {s₂} hT hE hq hr hav ha hy =
  po3-gen (sndᵉ (fstᵉ hav) v₀) (sndᵉ (fstᵉ hav) v₁) (sndᵉ (fstᵉ hav) v₂)
          (sndᵉ (fstᵉ hq) v₀) (sndᵉ (fstᵉ hq) v₁) (sndᵉ (fstᵉ hq) v₂)
          (pack3 (CoeOf.cp (sndᵉ (fstᵉ hq) v₀)) (CoeOf.cp (sndᵉ (fstᵉ hq) v₁)) (CoeOf.cp (sndᵉ (fstᵉ hq) v₂))
                 (λ x₀ x₁ x₀' x₁' c₀ c₁ →
                    hE e01 (tt , (dl₁ e01 w₀ x₀ , (dl₁ e01 w₁ x₁ , tt))) (tt , (dl₂ e01 w₀ x₀' , (dl₂ e01 w₁ x₁' , tt)))
                       (ttᵉ ,ᵉ two (c-∘ (dc₂ e01 w₀ x₀') (c-∘ c₀ (c-inv (dc₁ e01 w₀ x₀))))
                                   (c-∘ (dc₂ e01 w₁ x₁') (c-∘ c₁ (c-inv (dc₁ e01 w₁ x₁))))))
                 (λ x₁ x₂ x₁' x₂' c₁ c₂ →
                    hE e12 (tt , (dl₁ e12 w₀ x₁ , (dl₁ e12 w₁ x₂ , tt))) (tt , (dl₂ e12 w₀ x₁' , (dl₂ e12 w₁ x₂' , tt)))
                       (ttᵉ ,ᵉ two (c-∘ (dc₂ e12 w₀ x₁') (c-∘ c₁ (c-inv (dc₁ e12 w₀ x₁))))
                                   (c-∘ (dc₂ e12 w₁ x₂') (c-∘ c₂ (c-inv (dc₁ e12 w₁ x₂))))))
                 (λ x₀ x₂ x₀' x₂' c₀ c₂ →
                    hE e02 (tt , (dl₁ e02 w₀ x₀ , (dl₁ e02 w₁ x₂ , tt))) (tt , (dl₂ e02 w₀ x₀' , (dl₂ e02 w₁ x₂' , tt)))
                       (ttᵉ ,ᵉ two (c-∘ (dc₂ e02 w₀ x₀') (c-∘ c₀ (c-inv (dc₁ e02 w₀ x₀))))
                                   (c-∘ (dc₂ e02 w₁ x₂') (c-∘ c₂ (c-inv (dc₁ e02 w₁ x₂))))))
                 (λ x₀ x₁ x₂ x₀₁ x₁₂ x₀₂ x₀' x₁' x₂' x₀₁' x₁₂' x₀₂' c₀ c₁ c₂ c₀₁ c₁₂ c₀₂ →
                    hT ((tt , (x₀ , (x₁ , (x₂ , tt)))) , ((x₀₁ , (x₀₂ , tt)) , ((x₁₂ , tt) , (tt , tt))))
                       ((tt , (x₀' , (x₁' , (x₂' , tt)))) , ((x₀₁' , (x₀₂' , tt)) , ((x₁₂' , tt) , (tt , tt))))
                       ((ttᵉ ,ᵉ three c₀ c₁ c₂) ,ᵉ three₂ c₀₁ c₀₂ c₁₂)))
          (sndᵉ hav e01) (sndᵉ hav e12) (sndᵉ hav e02)
          (sndᵉ hq e01) (sndᵉ hq e12) (sndᵉ hq e02)
          (sndᵉ (fstᵉ hr) v₀) (sndᵉ (fstᵉ hr) v₁) (sndᵉ (fstᵉ hr) v₂)
          (c-∘ (c-co _ _) (c-∘ (sndᵉ hr e01) (c-inv (c-co _ _))))
          (c-∘ (c-co _ _) (c-∘ (sndᵉ hr e12) (c-inv (c-co _ _))))
          (c-∘ (c-co _ _) (c-∘ (sndᵉ hr e02) (c-inv (c-co _ _))))
          ha hy
  where
    v₀ v₁ v₂ : Thᵉ (suc zero) (suc (suc (suc zero)))
    v₀ = keep (skip (skip done))
    v₁ = skip (keep (skip done))
    v₂ = skip (skip (keep done))
    e01 e12 e02 : Thᵉ (suc (suc zero)) (suc (suc (suc zero)))
    e01 = keep (keep (skip done))
    e12 = skip (keep (keep done))
    e02 = keep (skip (keep done))
    w₀ w₁ : Thᵉ (suc zero) (suc (suc zero))
    w₀ = keep (skip done)
    w₁ = skip (keep done)
    G₁ = fstᵉ (fstᵉ Γ₁)
    G₂ = fstᵉ (fstᵉ Γ₂)
    V₁ = fstᵉ (fstᵉ A₁)
    V₂ = fstᵉ (fstᵉ A₂)
    t₁ = LvlR.dec (sndᵉ (fstᵉ Γ₁)) σ s₁
    t₂ = LvlR.dec (sndᵉ (fstᵉ Γ₂)) σ s₂
    dl₁ = λ υ w → dlab zero G₁ (fstᵉ V₁) (sndᵉ V₁) σ υ w t₁ tt
    dl₂ = λ υ w → dlab zero G₂ (fstᵉ V₂) (sndᵉ V₂) σ υ w t₂ tt
    dc₁ = λ υ w → dlab-c zero G₁ (fstᵉ V₁) (sndᵉ V₁) σ υ w t₁ tt
    dc₂ = λ υ w → dlab-c zero G₂ (fstᵉ V₂) (sndᵉ V₂) σ υ w t₂ tt

opaque
  unfolding PF2s
  PF2s-rel : Rel2 PF2s
  PF2s-rel = PF2b-rel

------------------------------------------------------------------------
-- Labels of A [f] at a closure are A's at f's image, at related skeleta.

HAr : (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw (suc k) d} (f : CMap (suc k) Δ Γ) (A : DTw (suc k) Γ)
      (ρ : Thᵉ (suc k) (suc d)) (c : CS k (fstᵉ Δ) ρ) (x : LvlR.CL (sndᵉ Δ) ρ c)
      {cΓ : CS k (fstᵉ Γ) ρ} (pc : cmS k (fstᵉ f) ρ c ≡ᶠ cΓ) {xΓ : LvlR.CL (sndᵉ Γ) ρ cΓ}
      (px : trF {S = λ i → CS k (fstᵉ Γ) i} (λ i c' → LvlR.CL (sndᵉ Γ) i c') reflᵉ pc (LvlM.mL (sndᵉ f) ρ c x) ≡ᶠ xΓ)
      (q : DSk k (fstᵉ Δ) (rx k (fstᵉ f) (fstᵉ A)) ρ c) (q* : DSk k (fstᵉ Γ) (fstᵉ A) ρ cΓ)
    → DCo k {Γ = fstᵉ Γ} {fstᵉ Δ} {fstᵉ A} {rx k (fstᵉ f) (fstᵉ A)} {k} {ρ} {cΓ} {c} q* q
    → sndᵉ (rx (suc k) f A) ρ c x q ≡ᶠ sndᵉ A ρ cΓ xΓ q*
HAr k f A ρ c x reflᶠ reflᶠ q q* h =
  apᶠ (sndᵉ A ρ (cmS k (fstᵉ f) ρ c) (LvlM.mL (sndᵉ f) ρ c x))
      (dco-same k (φ k (fstᵉ f) (fstᵉ A) ρ c q) q* q (dco-φ k (fstᵉ f) (fstᵉ A) ρ c q) h)

-- Labels of A and B at related skeleta, along a conversion e : A ≈ B.
HAc : (k : ℕᵉ) {d : ℕᵉ} {Γ : CTw (suc k) d} {A B : DTw (suc k) Γ} (e : Cv (suc k) Γ A B)
      (ρ : Thᵉ (suc k) (suc d)) (c : CS k (fstᵉ Γ) ρ) (x : LvlR.CL (sndᵉ Γ) ρ c)
      (q : DSk k (fstᵉ Γ) (fstᵉ A) ρ c) (q* : DSk k (fstᵉ Γ) (fstᵉ B) ρ c)
    → DCo k {Γ = fstᵉ Γ} {fstᵉ Γ} {fstᵉ B} {fstᵉ A} {k} {ρ} {c} {c} q* q
    → sndᵉ A ρ c x q ≡ᶠ sndᵉ B ρ c x q*
HAc k {Γ = Γ} {A} {B} e ρ c x q q* h =
  sndᵉ e ρ c x q
  ∙ᶠ apᶠ (sndᵉ B ρ c x)
         (dco-same k (cvS k {Γ = fstᵉ Γ} {fstᵉ A} {fstᵉ B} (fstᵉ e) ρ c q) q* q
                   (dco-cvS k {Γ = fstᵉ Γ} {fstᵉ A} {fstᵉ B} (fstᵉ e) ρ c q) h)

------------------------------------------------------------------------
-- Interp's Jstd (Jt's vertex labels) along coercions of every datum, as
-- Conversions.Step09.Jb-rel (motives compared by funextᴺ).

private
  Jstd-fin : {Z : Set} {z₀ : Z} {P' P : (z : Z) → z₀ ≡ z → Set} → P' ≡ᶠ P → {d' : P' z₀ refl} {d : P z₀ refl}
           → CoeOf d' d → {z : Z} (p : z₀ ≡ z) → CoeOf (Jstd P' d' p) (Jstd P d p)
  Jstd-fin reflᶠ (cmk reflᶠ reflᶠ) p = cmk reflᶠ reflᶠ

Jstd-rel : {Z' Z : Set} {z₀' : Z'} {z₀ : Z} → CoeOf z₀ z₀'
         → {P' : (z : Z') → z₀' ≡ z → Set} {P : (z : Z) → z₀ ≡ z → Set}
         → ((z' : Z') (p' : z₀' ≡ z') (z : Z) (p : z₀ ≡ z) → CoeOf z z' → CoeOf p p' → P' z' p' ≡ᶠ P z p)
         → {d' : P' z₀' refl} {d : P z₀ refl} → CoeOf d' d
         → {z' : Z'} {z : Z} (p' : z₀' ≡ z') (p : z₀ ≡ z) → CoeOf z z' → CoeOf p p' → CoeOf (Jstd P' d' p') (Jstd P d p)
Jstd-rel (cmk reflᶠ reflᶠ) {P'} {P} hP hd p' .p' (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ) =
  Jstd-fin (funextᴺ (λ z → funextᴺ (λ p → hP z p z p cr cr))) hd p'
