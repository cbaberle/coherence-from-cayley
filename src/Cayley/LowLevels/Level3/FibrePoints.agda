{-# OPTIONS --without-K #-}

------------------------------------------------------------------------
-- A 2-path between paths in the fibres of a map, with prescribed domain
-- component, is a 3-cell between their 2-cells, compatibly with composition
-- and whiskering.
--
-- FibPoint (Level2.GlueAssociators) solves a path in a fibre with prescribed
-- domain component: it is a 2-cell.  Here:
--
--   FibPoint-nat : FibPoint is natural in the prescribed component;
--   FibPoint₂    : a 2-path between two fibre paths, with prescribed
--                  domain component, is a 3-cell between their 2-cells;
--   FibPoint-∙   : the 2-cell of a composite is the pasting (paste, in
--                  Level3.Multiplihedron) of the 2-cells;
--   FibPoint-wh  : the 2-cell of a whiskered fibre path (by a normal-form
--                  map) is the whiskered 2-cell (whR, there).
--
-- These are what identify the fibre-level solution of the level-3 core
-- lemma with the multiplihedron J₄.
------------------------------------------------------------------------

module Cayley.LowLevels.Level3.FibrePoints (Ob : Set) where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences
open import Cayley.LowLevels.Level2.Base Ob using (ap₂ ; post∙)
open import Cayley.LowLevels.Level2.GlueAssociators Ob using (trfib ; FibPoint)
open import Cayley.LowLevels.Level3.IdentityPrinciple1 Ob using (symE)
open import Cayley.LowLevels.Level3.Multiplihedron Ob using (paste ; ∙-assoc ; whR ; ap₂-r)

cong∙ : {A : Set ℓ} {a b c : A} {p p' : a ≡ b} {q q' : b ≡ c}
      → p ≡ p' → q ≡ q' → p ∙ q ≡ p' ∙ q'
cong∙ refl refl = refl

ap-id-λ : {A : Set ℓ} {x y : A} (p : x ≡ y) → ap (λ z → z) p ≡ p
ap-id-λ refl = refl

-- (D ≡ W ∙ sym V) ≃ (sym D ∙ W ≡ V)
flipE : {A : Set ℓ} {x y z : A} (D : x ≡ y) (W : x ≡ z) (V : y ≡ z)
      → (D ≡ W ∙ sym V) ≃ (sym D ∙ W ≡ V)
flipE refl W refl = post∙ (∙-unitʳ W) ● symE

trPath : {A : Set ℓ} {B : Set ℓ'} (T : A → B) {b : B} {a a' : A} (d : a ≡ a') (w : T a ≡ b)
       → tr (λ a₁ → T a₁ ≡ b) d w ≡ sym (ap T d) ∙ w
trPath T refl w = refl

module _ {X C : Set} (f : X → C) where

  ----------------------------------------------------------------------
  -- Naturality in the prescribed domain component.

  FibPoint-nat : {c₁ c₂ : C} (q : c₁ ≡ c₂) (z₁ : fib f c₁) (z₂ : fib f c₂)
                 {a₀ a₁ : fst z₁ ≡ fst z₂} (p : tr (fib f) q z₁ ≡ z₂)
                 (Ω : trfib f q z₁ ∙ ap fst p ≡ a₀) (π : a₀ ≡ a₁)
               → fst (FibPoint f q z₁ z₂ a₁) (p , Ω ∙ π)
               ≡ fst (FibPoint f q z₁ z₂ a₀) (p , Ω) ∙ ap (λ a → ap f a ∙ snd z₂) π
  FibPoint-nat q z₁ z₂ {a₀} p Ω refl =
      ap (λ w → fst (FibPoint f q z₁ z₂ a₀) (p , w)) (∙-unitʳ Ω)
    ∙ sym (∙-unitʳ _)

  ----------------------------------------------------------------------
  -- One dimension up.

  FibPoint₂ : {c₁ c₂ : C} (q : c₁ ≡ c₂) (z₁ : fib f c₁) (z₂ : fib f c₂)
              {AL AR : fst z₁ ≡ fst z₂} (pL pR : tr (fib f) q z₁ ≡ z₂)
              (ΩL : trfib f q z₁ ∙ ap fst pL ≡ AL) (ΩR : trfib f q z₁ ∙ ap fst pR ≡ AR)
              (π : AL ≡ AR)
            → Σ (pL ≡ pR) (λ d → ap (λ p → trfib f q z₁ ∙ ap fst p) d ≡ ΩL ∙ π ∙ sym ΩR)
            ≃ (fst (FibPoint f q z₁ z₂ AL) (pL , ΩL) ∙ ap (λ a → ap f a ∙ snd z₂) π
               ≡ fst (FibPoint f q z₁ z₂ AR) (pR , ΩR))
  FibPoint₂ q z₁ z₂ {AL} {AR} pL pR ΩL ΩR π =
      Σ-fib (λ d →
          post∙ (sym (∙-assoc ΩL π (sym ΩR)))
        ● flipE (ap T d) (ΩL ∙ π) ΩR
        ● pre∙ (trPath T d (ΩL ∙ π)))
    ● ≃-sym (Σ≡E {B = λ p → T p ≡ AR} {u = pL , ΩL ∙ π} {v = pR , ΩR})
    ● apE (FibPoint f q z₁ z₂ AR)
    ● pre∙ (sym (FibPoint-nat q z₁ z₂ pL ΩL π))
    where
      T : tr (fib f) q z₁ ≡ z₂ → fst z₁ ≡ fst z₂
      T p = trfib f q z₁ ∙ ap fst p

  ----------------------------------------------------------------------
  -- Composites (over the identity in the codomain).

  Ωc : {c : C} {z₁ z₂ z₃ : fib f c} (d₁ : z₁ ≡ z₂) (d₂ : z₂ ≡ z₃)
     → ap fst (ap (λ u → u) d₁ ∙ d₂) ≡ ap fst d₁ ∙ ap fst d₂
  Ωc d₁ d₂ = ap-∙ fst (ap (λ u → u) d₁) d₂ ∙ ap (λ W → W ∙ ap fst d₂) (ap (ap fst) (ap-id-λ d₁))

  FibPoint-∙ : {c : C} {z₁ z₂ z₃ : fib f c} (d₁ : z₁ ≡ z₂) (d₂ : z₂ ≡ z₃)
               {A₁ : fst z₁ ≡ fst z₂} {A₂ : fst z₂ ≡ fst z₃}
               (t₁ : ap fst d₁ ≡ A₁) (t₂ : ap fst d₂ ≡ A₂)
             → fst (FibPoint f refl z₁ z₃ (A₁ ∙ A₂)) (ap (λ u → u) d₁ ∙ d₂ , Ωc d₁ d₂ ∙ cong∙ t₁ t₂)
             ≡ paste f {Φa = snd z₁} {Φb = snd z₂} {Φc = snd z₃} {A₁ = A₁} {A₂ = A₂}
                       {B₁ = refl} {B₂ = refl}
                       (fst (FibPoint f refl z₁ z₂ A₁) (d₁ , t₁))
                       (fst (FibPoint f refl z₂ z₃ A₂) (d₂ , t₂))
  FibPoint-∙ {z₁ = x , refl} refl refl refl refl = refl

------------------------------------------------------------------------
-- Whiskering by a normal-form map (u , w) ↦ (mk u , φk u ∙ ap₂ g₂ w refl).

module Wh {X₀ X₁ C₀ Ck C₁ : Set} (f₀ : X₀ → C₀) (f₁ : X₁ → C₁) (mk : X₀ → X₁)
          (g₂ : C₀ → Ck → C₁) (yk : Ck) (φk : (u : X₀) → f₁ (mk u) ≡ g₂ (f₀ u) yk) where

  G : C₀ → C₁
  G c = g₂ c yk

  Mf : {c : C₀} → fib f₀ c → fib f₁ (G c)
  Mf (u , w) = mk u , φk u ∙ ap₂ g₂ w refl

  Wfst : {c : C₀} {z₁ z₂ : fib f₀ c} (d : z₁ ≡ z₂) → ap fst (ap Mf d) ≡ ap mk (ap fst d)
  Wfst refl = refl

  private
    aux : {A : Set} {a b : A} (P : a ≡ b)
        → fst (pre∙ (∙-unitʳ (P ∙ refl))) refl ≡ (∙-assoc P refl refl ∙ refl) ∙ refl
    aux refl = refl

  FibPoint-wh : {c : C₀} {z₁ z₂ : fib f₀ c} (d : z₁ ≡ z₂) {A : fst z₁ ≡ fst z₂} (t : ap fst d ≡ A)
              → fst (FibPoint f₁ refl (Mf z₁) (Mf z₂) (ap mk A)) (ap Mf d , Wfst d ∙ ap (ap mk) t)
              ≡ ap (λ W → (φk (fst z₁) ∙ W) ∙ refl) (ap₂-r g₂ (snd z₁))
                ∙ whR f₀ f₁ mk G φk (snd z₁) refl A (snd z₂)
                      (fst (FibPoint f₀ refl z₁ z₂ A) (d , t))
                ∙ ap (λ W → ap f₁ (ap mk A) ∙ (φk (fst z₂) ∙ W)) (sym (ap₂-r g₂ (snd z₂)))
  FibPoint-wh {z₁ = u , refl} refl refl = aux (φk u)
