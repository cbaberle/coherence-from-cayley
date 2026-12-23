{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- One level of a canonical section: from the section one level down and a
-- natural generator for the labels, the section one level up and its
-- naturality.
--
-- Strict.HigherLevels.Up builds the canonical letter sections above
-- dimension 2 one level at a time; this module is that level step over any
-- context tower Γ, lower tower Y₀ and label family Lab, so that the levels
-- 1-3 (vertices, edges, 2-faces) of the letter tower are instances
-- (Strict.Step03, Strict.Step04).
--
-- Step: given first-vertex data Z with its restriction tr0', canonical
--   closures c₁ with their naturality Nc₁ (and Nc₀ one level down), a
--   canonical section ψK of the lower tower with its naturality natK,
--   and a generator x i w : B i w over an index (I, W) with, at every
--   face σ and K-face τ of σ, an index (iσ σ τ, wσ σ τ y), the indices
--   related along τ ⊙ υ by (ce, cw), and a type path TP from B at that
--   index to the label type:
--     canL   the labels, coercions of the generator along TP;
--     ψ'     the canonical section one level up;
--     natL'  its naturality, in natK's form: the lower part by coe-irr
--            from natK, each label by agreeC2 at the related generator
--            indices (as Strict.HigherLevels.Up.natL).
-- TPg: a label type path from paths of closure, label and boundary.
-- ix-tab-equiv: a vertex read off a tabulation is an equivalence when
-- the entry is.
------------------------------------------------------------------------

module Cayley.Comparison.Model.Letters.Strict.Step01 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; _≡ᵉ_ ; _≡ᶠ_ ; reflᶠ ; symᶠ ; trᶠ ; apᶠ ; coeᶠ ; coe-irrᶠ ; Thᵉ ; done ; keep ; skip ; _⊙ᵉ_ ; ix ; tab ; ix-tab ; tab-cong)
open import Cayley.Comparison.Model.OuterTransport using (trᵉ ; _∙ᶠ_)
open import Cayley.Comparison.Model.OuterSigma using (_,ᵉ_ ; fstᵉ ; sndᵉ)
open import Cayley.Comparison.Model.Contexts
open import Cayley.Comparison.Model.OuterPairs using (pairᶠ ; coe-tab)
open import Cayley.Comparison.Model.Uniqueness.Statement using (ν₀)
open import Cayley.Comparison.Model.Letters.Strict.CanonicalSections

------------------------------------------------------------------------
-- Generic lemmas.

-- A label type path from paths of closure, label and boundary.
TPg : (K : ℕᵉ) {d : ℕᵉ} (Γ : CTw (suc K) d) (Y₀ : DTw K (fstᵉ Γ))
      (Lab : (σ₀ : Thᵉ (suc K) (suc d)) (s₀ : CS K (fstᵉ Γ) σ₀) → LvlR.CL (sndᵉ Γ) σ₀ s₀ → DSk K (fstᵉ Γ) Y₀ σ₀ s₀ → Set)
      (ρ : Thᵉ (suc K) (suc d)) {c c' : CS K (fstᵉ Γ) ρ} (N : c ≡ᶠ c')
      {l : LvlR.CL (sndᵉ Γ) ρ c} {l' : LvlR.CL (sndᵉ Γ) ρ c'} → coeᶠ (apᶠ (LvlR.CL (sndᵉ Γ) ρ) N) l ≡ᶠ l'
    → {r : DSk K (fstᵉ Γ) Y₀ ρ c} {r' : DSk K (fstᵉ Γ) Y₀ ρ c'} → coeᶠ (apᶠ (DSk K (fstᵉ Γ) Y₀ ρ) N) r ≡ᶠ r'
    → Lab ρ c l r ≡ᶠ Lab ρ c' l' r'
TPg K Γ Y₀ Lab ρ reflᶠ reflᶠ reflᶠ = reflᶠ

-- A coercion after an equivalence.
equiv-coe : {A B C : Set} (p : A ≡ᶠ B) (f : C → A) → isEquiv f → isEquiv (λ c → coeᶠ p (f c))
equiv-coe reflᶠ f e = e

-- An entry of a tabulation, read at a thinning.
ix-tab-equiv : {a b : ℕᵉ} {P : Thᵉ a b → Set} {A : Set} (F : (θ : Thᵉ a b) → A → P θ) (v : Thᵉ a b)
             → isEquiv (F v) → isEquiv (λ u → ix {a} {b} {P} (tab (λ θ → F θ u)) v)
ix-tab-equiv {zero}  {zero}  F done     e = e
ix-tab-equiv {zero}  {suc b} F (skip v) e = ix-tab-equiv (λ θ → F (skip θ)) v e
ix-tab-equiv {suc a} {suc b} F (skip v) e = ix-tab-equiv (λ θ → F (skip θ)) v e
ix-tab-equiv {suc a} {suc b} F (keep v) e = ix-tab-equiv (λ θ → F (keep θ)) v e

------------------------------------------------------------------------
-- One level.

module Step (K : ℕᵉ) {d : ℕᵉ} (Γ : CTw (suc K) d) (Y₀ : DTw K (fstᵉ Γ))
            (Lab : (σ₀ : Thᵉ (suc K) (suc d)) (s₀ : CS K (fstᵉ Γ) σ₀) → LvlR.CL (sndᵉ Γ) σ₀ s₀ → DSk K (fstᵉ Γ) Y₀ σ₀ s₀ → Set)
            (Z : Thᵉ (suc zero) (suc d) → Set)
            (tr0' : {m l : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (τ : Thᵉ (suc l) (suc m)) → Z (σ ⊙ᵉ ν₀ m) → Z ((σ ⊙ᵉ τ) ⊙ᵉ ν₀ l))
            (c₁ : {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) → Z (σ ⊙ᵉ ν₀ m) → CS (suc K) Γ σ)
            (Nc₀ : {m l : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (τ : Thᵉ (suc l) (suc m)) (y : Z (σ ⊙ᵉ ν₀ m))
                 → LvlR.dec (sndᵉ Γ) (σ ⊙ᵉ τ) (c₁ (σ ⊙ᵉ τ) (tr0' σ τ y)) ≡ᶠ res K (fstᵉ Γ) σ τ (LvlR.dec (sndᵉ Γ) σ (c₁ σ y)))
            (Nc₁ : {m l : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (τ : Thᵉ (suc l) (suc m)) (y : Z (σ ⊙ᵉ ν₀ m))
                 → c₁ (σ ⊙ᵉ τ) (tr0' σ τ y) ≡ᶠ res (suc K) Γ σ τ (c₁ σ y))
            (ψK : {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (y : Z (σ ⊙ᵉ ν₀ m)) → DSk K (fstᵉ Γ) Y₀ σ (LvlR.dec (sndᵉ Γ) σ (c₁ σ y)))
            (natK : {m l : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (τ : Thᵉ (suc l) (suc m)) (y : Z (σ ⊙ᵉ ν₀ m))
                  → coeᶠ (apᶠ (DSk K (fstᵉ Γ) Y₀ (σ ⊙ᵉ τ)) (Nc₀ σ τ y)) (ψK (σ ⊙ᵉ τ) (tr0' σ τ y))
                    ≡ᶠ dres K (fstᵉ Γ) Y₀ σ τ (LvlR.dec (sndᵉ Γ) σ (c₁ σ y)) (ψK σ y))
            {I : SSet} (W : I → Set) (B : (i : I) → W i → Set) (x : (i : I) (w : W i) → B i w)
            (iσ : {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (τ : Thᵉ (suc K) (suc m)) → I)
            (wσ : {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (τ : Thᵉ (suc K) (suc m)) → Z (σ ⊙ᵉ ν₀ m) → W (iσ σ τ))
            (ce : {m l : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (τ : Thᵉ (suc l) (suc m)) (υ : Thᵉ (suc K) (suc l))
                → iσ σ (τ ⊙ᵉ υ) ≡ᵉ iσ (σ ⊙ᵉ τ) υ)
            (cw : {m l : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (τ : Thᵉ (suc l) (suc m)) (υ : Thᵉ (suc K) (suc l)) (y : Z (σ ⊙ᵉ ν₀ m))
                → trᵉ W (ce σ τ υ) (wσ σ (τ ⊙ᵉ υ) y) ≡ᶠ wσ (σ ⊙ᵉ τ) υ (tr0' σ τ y))
            (TP : {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (τ : Thᵉ (suc K) (suc m)) (y : Z (σ ⊙ᵉ ν₀ m))
                → B (iσ σ τ) (wσ σ τ y)
                  ≡ᶠ Lab (σ ⊙ᵉ τ) (res K (fstᵉ Γ) σ τ (LvlR.dec (sndᵉ Γ) σ (c₁ σ y))) (LvlR.lab (sndᵉ Γ) σ (c₁ σ y) τ)
                         (dres K (fstᵉ Γ) Y₀ σ τ (LvlR.dec (sndᵉ Γ) σ (c₁ σ y)) (ψK σ y))) where

  canL : {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (τ : Thᵉ (suc K) (suc m)) (y : Z (σ ⊙ᵉ ν₀ m))
       → Lab (σ ⊙ᵉ τ) (res K (fstᵉ Γ) σ τ (LvlR.dec (sndᵉ Γ) σ (c₁ σ y))) (LvlR.lab (sndᵉ Γ) σ (c₁ σ y) τ)
             (dres K (fstᵉ Γ) Y₀ σ τ (LvlR.dec (sndᵉ Γ) σ (c₁ σ y)) (ψK σ y))
  canL σ τ y = coeᶠ (TP σ τ y) (x (iσ σ τ) (wσ σ τ y))

  ψ' : {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (y : Z (σ ⊙ᵉ ν₀ m)) → DSk (suc K) Γ (Y₀ ,ᵉ Lab) σ (c₁ σ y)
  ψ' σ y = ψK σ y , tab (λ τ → canL σ τ y)

  natL' : {m l : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (τ : Thᵉ (suc l) (suc m)) (y : Z (σ ⊙ᵉ ν₀ m))
        → coeᶠ (apᶠ (DSk (suc K) Γ (Y₀ ,ᵉ Lab) (σ ⊙ᵉ τ)) (Nc₁ σ τ y)) (ψ' (σ ⊙ᵉ τ) (tr0' σ τ y))
          ≡ᶠ dres (suc K) Γ (Y₀ ,ᵉ Lab) σ τ (c₁ σ y) (ψ' σ y)
  natL' {m} {l} σ τ y =
       coe-pt K Γ (Y₀ ,ᵉ Lab) (σ ⊙ᵉ τ) (Nc₁ σ τ y) (ψK (σ ⊙ᵉ τ) y'') (λ υ → canL (σ ⊙ᵉ τ) υ y'')
    ∙ᶠ pairᶠ P₁ (coe-tab Gq P₁ _ ∙ᶠ tab-cong _ _ stp)
    where
      y'' = tr0' σ τ y
      c₂ = res (suc K) Γ σ τ (c₁ σ y)
      dc₂ = LvlR.dec (sndᵉ Γ) (σ ⊙ᵉ τ) c₂
      z = ψK (σ ⊙ᵉ τ) y''
      Q₁ = apᶠ (λ c₀ → DSk K (fstᵉ Γ) Y₀ (σ ⊙ᵉ τ) (LvlR.dec (sndᵉ Γ) (σ ⊙ᵉ τ) c₀)) (Nc₁ σ τ y)
      Q₃ = apᶠ (DSk K (fstᵉ Γ) Y₀ (σ ⊙ᵉ τ)) (Nc₀ σ τ y)
      Q₂ = apᶠ (DSk K (fstᵉ Γ) Y₀ (σ ⊙ᵉ τ)) (symᶠ (LvlR.dec-res (sndᵉ Γ) σ τ (c₁ σ y)))
      P₁ : coeᶠ Q₁ z ≡ᶠ dq₁ K Γ Y₀ σ τ (c₁ σ y) (ψK σ y)
      P₁ = coe-irrᶠ Q₁ (trᶠ Q₃ Q₂) z ∙ᶠ symᶠ (coe2 Q₃ Q₂ z) ∙ᶠ apᶠ (coeᶠ Q₂) (natK σ τ y)
      Gq : DSk K (fstᵉ Γ) Y₀ (σ ⊙ᵉ τ) dc₂ → Thᵉ (suc K) (suc l) → Set
      Gq q υ = Lab ((σ ⊙ᵉ τ) ⊙ᵉ υ) (res K (fstᵉ Γ) (σ ⊙ᵉ τ) υ dc₂) (LvlR.lab (sndᵉ Γ) (σ ⊙ᵉ τ) c₂ υ)
                   (dres K (fstᵉ Γ) Y₀ (σ ⊙ᵉ τ) υ dc₂ q)
      Fυ : (υ : Thᵉ (suc K) (suc l))
         → Σ (CS (suc K) Γ (σ ⊙ᵉ τ)) (λ c₀ → DSk K (fstᵉ Γ) Y₀ (σ ⊙ᵉ τ) (LvlR.dec (sndᵉ Γ) (σ ⊙ᵉ τ) c₀)) → Set
      Fυ υ w = Lab ((σ ⊙ᵉ τ) ⊙ᵉ υ) (res K (fstᵉ Γ) (σ ⊙ᵉ τ) υ (LvlR.dec (sndᵉ Γ) (σ ⊙ᵉ τ) (fst w)))
                   (LvlR.lab (sndᵉ Γ) (σ ⊙ᵉ τ) (fst w) υ)
                   (dres K (fstᵉ Γ) Y₀ (σ ⊙ᵉ τ) υ (LvlR.dec (sndᵉ Γ) (σ ⊙ᵉ τ) (fst w)) (snd w))
      PF : (υ : Thᵉ (suc K) (suc l)) → _
      PF υ = apᶠ (Fυ υ) (pairᶠ {B = λ c₀ → DSk K (fstᵉ Γ) Y₀ (σ ⊙ᵉ τ) (LvlR.dec (sndᵉ Γ) (σ ⊙ᵉ τ) c₀)} (Nc₁ σ τ y) reflᶠ)
      stp : (υ : Thᵉ (suc K) (suc l))
          → coeᶠ (apᶠ (λ q → Gq q υ) P₁) (coeᶠ (PF υ) (canL (σ ⊙ᵉ τ) υ y''))
            ≡ᶠ dlab K Γ Y₀ Lab σ τ υ (c₁ σ y) (ψK σ y)
                    (ix {suc K} {suc m} {λ u → Lab (σ ⊙ᵉ u) (res K (fstᵉ Γ) σ u (LvlR.dec (sndᵉ Γ) σ (c₁ σ y)))
                                                   (LvlR.lab (sndᵉ Γ) σ (c₁ σ y) u)
                                                   (dres K (fstᵉ Γ) Y₀ σ u (LvlR.dec (sndᵉ Γ) σ (c₁ σ y)) (ψK σ y))}
                        (tab (λ τ' → canL σ τ' y)) (τ ⊙ᵉ υ))
      stp υ = symᶠ (   apᶠ (dlab K Γ Y₀ Lab σ τ υ (c₁ σ y) (ψK σ y)) (ix-tab (λ τ' → canL σ τ' y) (τ ⊙ᵉ υ))
                    ∙ᶠ agreeC2 {Y = W} B x (ce σ τ υ) (cw σ τ υ y)
                               (λ w → dlab K Γ Y₀ Lab σ τ υ (c₁ σ y) (ψK σ y) (coeᶠ (TP σ (τ ⊙ᵉ υ) y) w))
                               (λ w → coeᶠ (apᶠ (λ q → Gq q υ) P₁) (coeᶠ (PF υ) (coeᶠ (TP (σ ⊙ᵉ τ) υ y'') w)))
                               _ _
                               (λ w →    dlab-coe K Γ Y₀ Lab σ τ υ (c₁ σ y) (ψK σ y) (coeᶠ (TP σ (τ ⊙ᵉ υ) y) w)
                                      ∙ᶠ coe2 (TP σ (τ ⊙ᵉ υ) y) (dlabP K Γ Y₀ Lab σ τ υ (c₁ σ y) (ψK σ y)) w)
                               (λ w → coe3 (TP (σ ⊙ᵉ τ) υ y'') (PF υ) (apᶠ (λ q → Gq q υ) P₁) w))
