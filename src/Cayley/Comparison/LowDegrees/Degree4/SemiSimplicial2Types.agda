{-# OPTIONS --without-K #-}

------------------------------------------------------------------------
-- Semi-simplicial types whose types of simplices are 2-types are level-1
-- data with a cube at every point of every flag, in all degrees at once.
--
-- For X with every X n a 2-type: the truncation cutoff at level 2
-- (Recursion.Cutoffs); level-2 hom data along an arbitrary map into a family
-- graph (Instances.FamilyHomsLevel2); the source cells of the unique
-- structure on Δ₊ᵒᵖ are its associator and any pentagonator (a path in a
-- proposition); J₄ with the strict cells of the target is the cube of
-- Degree4.CubeLemma for the data transported along the source cells
-- (Degree4.StrictCubeAnySource).
------------------------------------------------------------------------

module Cayley.Comparison.LowDegrees.Degree4.SemiSimplicial2Types where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Propositions
open import Cayley.Foundations.Equivalences
open import Cayley.Instances.SemiSimplicialTypes hiding (Faces)
open import Cayley.Instances.SimplexStructure
import Cayley.Recursion.Structures ℕ as R
open import Cayley.LowLevels.Level1 ℕ using (Assoc)
open import Cayley.Instances.SetValuedGraphs ℕ using (isSet ; Σ-isProp ; prop→set)
open import Cayley.LowLevels.Level2.Correctness ℕ using (Pent)
open import Cayley.LowLevels.Level3.Base1 ℕ using (RHom₁)
open import Cayley.LowLevels.Level3.Multiplihedron ℕ using (J₄)
open import Cayley.LowLevels.Level3.TopEnd ℕ using (reflA ; reflP)
import Cayley.Instances.FamilyHomsLevel2 ℕ as HS2
open import Cayley.Comparison.LowDegrees.Degree4.StrictCubeAnySource ℕ using (module Gen)
open import Cayley.Recursion.Cutoffs using (Lvl ; Lvl-Π ; module Cor)
open Cor ℕ using (Fun∞-trunc ; HomLvl)
open import Cayley.Instances.SemiSimplicialSets using (set→Lvl2)

------------------------------------------------------------------------
-- 2-types.

isGpd : Set → Set
isGpd A = (x y : A) → isSet (x ≡ y)

is2Type : Set → Set
is2Type A = (x y : A) → isGpd (x ≡ y)

private
  2type→Lvl4 : {A : Set} → is2Type A → Lvl 4 A
  2type→Lvl4 h x y u v = set→Lvl2 (h x y u v)

  Assoc-isProp : (c : R.Comp Δ₊ᵒᵖ) → isProp (Assoc c)
  Assoc-isProp c =
    isProp-Π λ a → isProp-Π λ b → isProp-Π λ d → isProp-Π λ g → isProp-Π λ f → isProp-Π λ x → isProp-Π λ h →
      Δ₊ᵒᵖ-isSet x d _ _

  Pent-isProp : (α : Assoc Δ₊ᵒᵖ-comp) → isProp (Pent Δ₊ᵒᵖ-comp α)
  Pent-isProp α =
    isProp-Π λ a → isProp-Π λ b → isProp-Π λ d → isProp-Π λ x → isProp-Π λ g → isProp-Π λ f →
    isProp-Π λ h → isProp-Π λ z → isProp-Π λ k → prop→set (Δ₊ᵒᵖ-isSet z d _ _) _ _

-- A pentagonator for Δ₊ᵒᵖ: its homs are sets.
πΔ : Pent Δ₊ᵒᵖ-comp Δ₊ᵒᵖ-assoc
πΔ a b d x g f h z k = Δ₊ᵒᵖ-isSet z d _ _ _ _

------------------------------------------------------------------------
-- The theorem.

module _ (X : ℕ → Set) (hX : (n : ℕ) → is2Type (X n)) where

  private
    P : ℕ → ⊤ → Set
    P a _ = X a

    fc : R.Comp C[ X ]
    fc = R.famcomp P

    δ : R.SC Δ₊ᵒᵖ
    δ = fst δΔ

    CLvl : HomLvl 4 C[ X ]
    CLvl a b = Lvl-Π 4 (λ _ → Lvl-Π 4 (λ _ → 2type→Lvl4 (hX b)))

    Fam2 : (F : R.GMap Δ₊ᵒᵖ C[ X ]) → Σ (R.Comp Δ₊ᵒᵖ) (λ m → Σ (Assoc m) (Pent m)) → Set
    Fam2 F (m , α , π) = Σ (RHom₁ F m fc α (reflA P)) (λ r → J₄ F m fc (fst r) α (reflA P) (snd r) π (reflP P))

    srcPath : (F : R.GMap Δ₊ᵒᵖ C[ X ])
            → _≡_ {A = Σ (R.Comp Δ₊ᵒᵖ) (λ m → Σ (Assoc m) (Pent m))}
                  (HS2.m P F (fst δ 2) , HS2.α₂ P F (fst δ 2) , HS2.π₂ P F (fst δ 2))
                  (Δ₊ᵒᵖ-comp , Δ₊ᵒᵖ-assoc , πΔ)
    srcPath F =
      Σ-path (ap (λ u → lower (fst u)) (snd δ 1) ∙ ap lower (snd δ 0) ∙ snd δΔ)
             (Σ-isProp (Assoc-isProp Δ₊ᵒᵖ-comp) Pent-isProp _ _)

  -- For levelwise 2-types, ∞-functor data are level-1 data with a cube
  -- at every point of every flag.
  Fun∞-2type : Σ (R.GMap Δ₊ᵒᵖ C[ X ]) (λ F → R.Fun∞ F δ (R.canSC (λ a _ → X a)))
             ≃ Σ (R.GMap Δ₊ᵒᵖ C[ X ]) (λ F → Σ (RHom₁ F Δ₊ᵒᵖ-comp fc Δ₊ᵒᵖ-assoc (reflA P)) (λ r →
                 (a b d x : ℕ) (g : Δ₊ᵒᵖ b d) (f : Δ₊ᵒᵖ a b) (h : Δ₊ᵒᵖ x a) (z : ℕ) (k : Δ₊ᵒᵖ z x)
                 → Gen.At.Cube P F Δ₊ᵒᵖ-comp (fst r) Δ₊ᵒᵖ-assoc (snd r) πΔ a b d x g f h z k))
  Fun∞-2type =
    Σ-fib (λ F →
        Fun∞-trunc 2 F δ (R.canSC P) CLvl
      ● HS2.HomS2E P F (fst δ 2)
      ● trE (Fam2 F) (srcPath F)
      ● Σ-fib (λ r → Gen.J₄-cubesG P F Δ₊ᵒᵖ-comp (fst r) Δ₊ᵒᵖ-assoc (snd r) πΔ))

------------------------------------------------------------------------
-- The part of SST∞ with levelwise-2-type simplices.

SST-2type : Set₁
SST-2type = Σ SST∞ (λ s → (n : ℕ) → is2Type (fst s n))

Cubical : Set₁
Cubical = Σ (ℕ → Set) (λ X → ((n : ℕ) → is2Type (X n)) ×
  Σ (R.GMap Δ₊ᵒᵖ C[ X ]) (λ F →
    Σ (RHom₁ F Δ₊ᵒᵖ-comp (R.famcomp (λ a (_ : ⊤) → X a)) Δ₊ᵒᵖ-assoc (reflA (λ a (_ : ⊤) → X a))) (λ r →
      (a b d x : ℕ) (g : Δ₊ᵒᵖ b d) (f : Δ₊ᵒᵖ a b) (h : Δ₊ᵒᵖ x a) (z : ℕ) (k : Δ₊ᵒᵖ z x)
      → Gen.At.Cube (λ a (_ : ⊤) → X a) F Δ₊ᵒᵖ-comp (fst r) Δ₊ᵒᵖ-assoc (snd r) πΔ a b d x g f h z k)))

SST-2type≃Cubical : SST-2type ≃ Cubical
SST-2type≃Cubical =
    reassoc
  ● Σ-fib (λ X → Σ-fib (λ hX → Fun∞-2type X hX))
  where
    reassoc : SST-2type
            ≃ Σ (ℕ → Set) (λ X → ((n : ℕ) → is2Type (X n)) ×
                Σ (R.GMap Δ₊ᵒᵖ C[ X ]) (λ F → R.Fun∞ F (fst δΔ) (R.canSC (λ a _ → X a))))
    reassoc = (λ { ((X , F , h) , hX) → X , hX , F , h })
            , qinv→isEquiv (λ { (X , hX , F , h) → (X , F , h) , hX })
                           (λ _ → refl) (λ _ → refl)
