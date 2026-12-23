{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- The explicit cone of a family of labels, restricted to a triangle, is the
-- explicit cone of the restricted labels.
--
-- This is (SG) of Joint.Step05: S₁'s restriction along θ of the cone cEm (t,
-- p) is the cone cEm (t ∘ θ, pu*) over [2].
--
--   coneEq   two S₁ cones over [2] are equal given vertex paths, edge
--            label paths, and the squares between their face paths;
--   sqG      each square: both sides are p at the face, conjugated by
--            images of paths in the set Δ₊ (J, then Δ₊-isSet);
--   sg-pf    the vertex and label paths are ΔE-comp (with <-isProp).
------------------------------------------------------------------------

module Cayley.Comparison.Assembly.Joint.Step09 where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences using (pre∙ ; pre∙-β ; ap-∘)
open import Cayley.Instances.SemiSimplicialTypes using (z<s ; s<s ; <-trans ; fzero ; fsuc ; Δ₊ ; Δ₊-comp)
open import Cayley.Instances.SimplexStructure using (Δ₊-isSet ; <-isProp)
open import Cayley.Comparison.DependentSide.Thinnings using (Th ; _⊙_ ; ⊙-assoc ; ΔE ; ΔE-comp)
import Cayley.Comparison.DependentSide.Tower as DepN
open DepN using (⌈_⌉)
open import Cayley.Comparison.DependentSide.ThinningProducts using (⌜_⌝)
open import Cayley.Comparison.Assembly.Interface using (StepP)
import Cayley.Comparison.Assembly.Joint.Tower as Tw
import Cayley.Comparison.Assembly.Joint.Split as JS
import Cayley.Comparison.Assembly.Joint.Step05 as C3
import Cayley.Comparison.Assembly.Joint.FreeFace as P1

------------------------------------------------------------------------
-- Generic.

module _ {X₀ X₁ : Set} (d : X₁ → Th 1 2 → X₀) where

  Cone2 : Set
  Cone2 = Σ (Th 1 3 → X₀) (λ v → (τ : Th 2 3) → Σ X₁ (λ s → (σ : Th 1 2) → d s σ ≡ v (τ ⊙ σ)))

  private
    edgeEq : {v : Th 1 3 → X₀} {τ : Th 2 3} {s₁ s₂ : X₁} (e : s₁ ≡ s₂)
             {δ₁ : (σ : Th 1 2) → d s₁ σ ≡ v (τ ⊙ σ)} {δ₂ : (σ : Th 1 2) → d s₂ σ ≡ v (τ ⊙ σ)}
           → ((σ : Th 1 2) → δ₁ σ ∙ refl ≡ ap (λ s → d s σ) e ∙ δ₂ σ)
           → _≡_ {A = Σ X₁ (λ s → (σ : Th 1 2) → d s σ ≡ v (τ ⊙ σ))} (s₁ , δ₁) (s₂ , δ₂)
    edgeEq refl sq = ap (λ δ → _ , δ) (funext (λ σ → sym (∙-unitʳ _) ∙ sq σ))

    coneEqK : {v₁ v₂ : Th 1 3 → X₀} (K : v₁ ≡ v₂)
              {w₁ : (τ : Th 2 3) → Σ X₁ (λ s → (σ : Th 1 2) → d s σ ≡ v₁ (τ ⊙ σ))}
              {w₂ : (τ : Th 2 3) → Σ X₁ (λ s → (σ : Th 1 2) → d s σ ≡ v₂ (τ ⊙ σ))}
              (le : (τ : Th 2 3) → fst (w₁ τ) ≡ fst (w₂ τ))
            → ((τ : Th 2 3) (σ : Th 1 2) → snd (w₁ τ) σ ∙ happly K (τ ⊙ σ) ≡ ap (λ s → d s σ) (le τ) ∙ snd (w₂ τ) σ)
            → _≡_ {A = Cone2} (v₁ , w₁) (v₂ , w₂)
    coneEqK {v₁} refl le sq = ap (λ w → v₁ , w) (funext (λ τ → edgeEq {v = v₁} {τ = τ} (le τ) (sq τ)))

  coneEq : {v₁ v₂ : Th 1 3 → X₀} (kv : (σ : Th 1 3) → v₁ σ ≡ v₂ σ)
           {w₁ : (τ : Th 2 3) → Σ X₁ (λ s → (σ : Th 1 2) → d s σ ≡ v₁ (τ ⊙ σ))}
           {w₂ : (τ : Th 2 3) → Σ X₁ (λ s → (σ : Th 1 2) → d s σ ≡ v₂ (τ ⊙ σ))}
           (le : (τ : Th 2 3) → fst (w₁ τ) ≡ fst (w₂ τ))
         → ((τ : Th 2 3) (σ : Th 1 2) → snd (w₁ τ) σ ∙ kv (τ ⊙ σ) ≡ ap (λ s → d s σ) (le τ) ∙ snd (w₂ τ) σ)
         → _≡_ {A = Cone2} (v₁ , w₁) (v₂ , w₂)
  coneEq kv {w₁} le sq =
    coneEqK (funext kv) le (λ τ σ → ap (λ k → snd (w₁ τ) σ ∙ k) (happly (happly-funext kv) (τ ⊙ σ)) ∙ sq τ σ)

-- One square.
private
  aux : {V X : Set} (isSetV : (a b : V) (P Q : a ≡ b) → P ≡ Q) (tv : V → X) {a b x y' c₀ : V} {z : X}
        (A₀ : a ≡ c₀) (O' : a ≡ b) (Dv : b ≡ x) (A₁' : x ≡ y') (α : y' ≡ c₀) (π : tv c₀ ≡ z)
      → (sym (ap tv A₀ ∙ π) ∙ ap tv O') ∙ ap tv Dv ≡ sym (ap tv A₁' ∙ (ap tv α ∙ (π ∙ refl)))
  aux isSetV tv A₀ refl refl refl refl refl = ap (λ A → (sym (ap tv A ∙ refl) ∙ refl) ∙ refl) (isSetV _ _ A₀ refl)

sqG : {V Ed T' V' X₀ X₁ : Set} (isSetV : (a b : V) (P Q : a ≡ b) → P ≡ Q)
      (tv : V → X₀) (te : Ed → X₁) (dg : X₁ → X₀) (cg : Ed → V) (pg : (f : Ed) → tv (cg f) ≡ dg (te f))
      (k : T' → V) (j : V' → V)
      {f₀ f₁ : Ed} (E : f₀ ≡ f₁) {o₀ o₁ : T'} {y₀ y₁ : V'}
      (A₀ : k o₀ ≡ cg f₀) (O : o₀ ≡ o₁) (Dv : k o₁ ≡ j y₀) (A₁ : y₀ ≡ y₁) (α : j y₁ ≡ cg f₁)
    → (sym (fst (pre∙ (ap tv A₀)) (pg f₀)) ∙ ap (λ o → tv (k o)) O) ∙ ap tv Dv
    ≡ ap dg (ap te E) ∙ sym (fst (pre∙ (ap (λ y → tv (j y)) A₁)) (ap tv α ∙ (pg f₁ ∙ refl)))
sqG isSetV tv te dg cg pg k j {f₀} refl A₀ O Dv A₁ α =
    ap (λ w → (sym w ∙ ap (λ o → tv (k o)) O) ∙ ap tv Dv) (pre∙-β (ap tv A₀) (pg f₀))
  ∙ ap (λ w → (sym (ap tv A₀ ∙ pg f₀) ∙ w) ∙ ap tv Dv) (ap-∘ k tv O)
  ∙ aux isSetV tv A₀ (ap k O) Dv (ap j A₁) α (pg f₀)
  ∙ ap (λ w → sym (w ∙ (ap tv α ∙ (pg f₀ ∙ refl)))) (sym (ap-∘ j tv A₁))
  ∙ ap sym (sym (pre∙-β (ap (λ y → tv (j y)) A₁) (ap tv α ∙ (pg f₀ ∙ refl))))

------------------------------------------------------------------------
-- (SG).

sg-pf : C3.SG
sg-pf hP L' n h hm θ t p =
  coneEq (snd (snd (StepP.pL (Tw.P₂J hP) L')))
    (λ σ → ap (t (fsuc fzero)) (Dv σ))
    (λ τ → ap (t fzero) (De τ))
    (λ τ σ → sqG (Δ₊-isSet _ _) (t (fsuc fzero)) (t fzero) (λ s → LB.F fzero (fsuc fzero) (fst ΔE (σ , z<s)) tt s)
                 (λ f → Δ₊-comp f (fst ΔE (σ , z<s))) (λ f → p fzero (fsuc fzero) (fst ΔE (σ , z<s)) f)
                 (λ o → fst ΔE (o , TC.h0)) (λ x → Δ₊-comp θΔ x)
                 (De τ) (ΔE-comp (⌜ θ ⌝ ⊙ τ) LB.hn σ z<s) (⊙-assoc ⌜ θ ⌝ τ σ) (Dv (τ ⊙ σ))
                 (ΔE-comp τ (s<s z<s) σ z<s) (A.αΔ fzero (fsuc fzero) (fst ΔE (σ , z<s)) (fst ΔE (τ , s<s z<s))))
  where
    open JS.AtData ⌈ n ⌉ hm (fst L') (fst (snd L')) (fst (snd (snd L')))
    θΔ : Δ₊ (suc (suc zero)) ⌈ n ⌉
    θΔ = fst LB.ThΔ ⌜ θ ⌝
    module A = P1.AtΘ ⌈ n ⌉ θΔ LB.X LB.F LB.φ
    Dv : (σ : Th 1 3) → fst ΔE (⌜ θ ⌝ ⊙ σ , TC.h0) ≡ Δ₊-comp θΔ (fst ΔE (σ , T2.h0))
    Dv σ = ap (λ q → fst ΔE (⌜ θ ⌝ ⊙ σ , q)) (<-isProp TC.h0 (<-trans T2.h0 hm)) ∙ ΔE-comp ⌜ θ ⌝ hm σ T2.h0
    De : (τ : Th 2 3) → fst ΔE (⌜ θ ⌝ ⊙ τ , LB.hn) ≡ Δ₊-comp θΔ (fst ΔE (τ , s<s z<s))
    De τ = ap (λ q → fst ΔE (⌜ θ ⌝ ⊙ τ , q)) (<-isProp LB.hn (<-trans (s<s z<s) hm)) ∙ ΔE-comp ⌜ θ ⌝ hm τ (s<s z<s)
