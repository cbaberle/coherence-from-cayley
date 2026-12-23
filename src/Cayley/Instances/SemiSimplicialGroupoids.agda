{-# OPTIONS --without-K #-}

------------------------------------------------------------------------
-- Semi-simplicial types whose types of simplices are 1-types are the same as
-- non-unital pseudofunctors from Δ₊ᵒᵖ to groupoids.
--
-- If every X n is a 1-type, the hom-types of C[X] are 1-types, so by the
-- truncation corollary (Fun∞-trunc in Recursion.Cutoffs, at r = 1) the
-- ∞-functor data on the face maps are their level-1 hom data.  By
-- Instances.FamilyHomsLevel1 these are, written out: a path for each
-- composable pair (the simplicial identities, up to paths), and for each
-- composable triple the coherence of those paths with the associativity of
-- Δ₊ (a path in a set), evaluated at points.  This is the data of a
-- pseudofunctor into the (2,1)-category of groupoids, without units.
--
-- This holds in all degrees at once, internally, as in
-- Instances.SemiSimplicialSets.
------------------------------------------------------------------------

module Cayley.Instances.SemiSimplicialGroupoids where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Propositions
open import Cayley.Foundations.Equivalences
open import Cayley.Instances.SemiSimplicialTypes hiding (Faces)
open import Cayley.Instances.SimplexStructure
import Cayley.Recursion.Structures ℕ as R
open import Cayley.LowLevels.Level1 ℕ using (isFunctor ; Assoc)
open import Cayley.Instances.SetValuedGraphs ℕ using (isSet)
open import Cayley.LowLevels.Level2.CoreLemma ℕ using (Hex')
open import Cayley.LowLevels.Level2.Correctness ℕ using (AE)
open import Cayley.Instances.FamilyHomsLevel1 ℕ
open import Cayley.Recursion.Cutoffs using (Lvl ; Lvl-Π ; module Cor)
open Cor ℕ using (Fun∞-trunc ; HomLvl)
open import Cayley.Instances.SemiSimplicialSets using (set→Lvl2)

isGpd : Set → Set
isGpd A = (x y : A) → isSet (x ≡ y)

-- Non-unital pseudofunctors Δ₊ᵒᵖ → Gpd with object part X: face maps,
-- a 2-cell for each composable pair, and the coherence for each
-- composable triple.
module _ (X : ℕ → Set) where

  Faces : Set
  Faces = (a b : ℕ) → Δ₊ b a → X a → X b

  Cells : Faces → Set
  Cells F = (a b c : ℕ) (g : Δ₊ c b) (f : Δ₊ b a) (x : X a)
          → F a c (Δ₊-comp f g) x ≡ F b c g (F a b f x)

  Coh : (F : Faces) → Cells F → Set
  Coh F φ = (a b d x : ℕ) (g : Δ₊ d b) (f : Δ₊ b a) (h : Δ₊ a x) (y : X x)
          → φ x a d (Δ₊-comp f g) h y ∙ φ a b d g f (F x a h y)
          ≡ ap (λ k → F x d k y) (Δ₊ᵒᵖ-assoc a b d g f x h)
            ∙ (φ x b d g (Δ₊-comp h f) y ∙ ap (F b d g) (φ x a b f h y))

Pseudo : Set₁
Pseudo = Σ (ℕ → Set) (λ X → ((n : ℕ) → isGpd (X n)) × Σ (Faces X) (λ F → Σ (Cells X F) (Coh X F)))

-- The part of SST∞ whose simplices form 1-types.
SST-gpd : Set₁
SST-gpd = Σ SST∞ (λ s → (n : ℕ) → isGpd (fst s n))

private
  ⊤-Π : {B : ⊤ → Set} → ((u : ⊤) → B u) ≃ B tt
  ⊤-Π = (λ φ → φ tt) , qinv→isEquiv (λ b _ → b) (λ _ → refl) (λ _ → refl)

  Assoc-isProp : (c : R.Comp Δ₊ᵒᵖ) → isProp (Assoc c)
  Assoc-isProp c =
    isProp-Π λ a → isProp-Π λ b → isProp-Π λ d → isProp-Π λ g → isProp-Π λ f → isProp-Π λ x → isProp-Π λ h →
      Δ₊ᵒᵖ-isSet x d _ _

  gpd→Lvl3 : {A : Set} → isGpd A → Lvl 3 A
  gpd→Lvl3 h x y = set→Lvl2 (h x y)

module _ (X : ℕ → Set) (hX : (n : ℕ) → isGpd (X n)) where

  private
    P : ℕ → ⊤ → Set
    P a _ = X a

    fc : R.Comp C[ X ]
    fc = R.famcomp P

    δ : R.SC Δ₊ᵒᵖ
    δ = fst δΔ

    u₁ = fst (fst δ 1)
    t₁ = snd (fst δ 1)
    m₁ = lower u₁
    α₁ = lower (fst (AE u₁) t₁)

    CLvl : HomLvl 3 C[ X ]
    CLvl a b = Lvl-Π 3 (λ _ → Lvl-Π 3 (λ _ → gpd→Lvl3 (hX b)))

    HexFam : (F : R.GMap Δ₊ᵒᵖ C[ X ]) → Σ (R.Comp Δ₊ᵒᵖ) Assoc → Set
    HexFam F (m , α) = Σ (isFunctor F m fc) (λ φ → Hex' F m fc φ α (reflA P))

    srcPath : _≡_ {A = Σ (R.Comp Δ₊ᵒᵖ) Assoc} (m₁ , α₁) (Δ₊ᵒᵖ-comp , Δ₊ᵒᵖ-assoc)
    srcPath = Σ-path (ap lower (snd δ 0) ∙ snd δΔ) (Assoc-isProp Δ₊ᵒᵖ-comp _ _)

    gmapE : R.GMap Δ₊ᵒᵖ C[ X ] ≃ Faces X
    gmapE = Π-fib (λ a → Π-fib (λ b → Π-fib (λ h → ⊤-Π)))

    fnE : (F : R.GMap Δ₊ᵒᵖ C[ X ]) → isFunctor F Δ₊ᵒᵖ-comp fc ≃ Cells X (fst gmapE F)
    fnE F = Π-fib (λ a → Π-fib (λ b → Π-fib (λ c → Π-fib (λ g → Π-fib (λ f → happly₂E ● ⊤-Π)))))

    sqE : (F : R.GMap Δ₊ᵒᵖ C[ X ]) (φ : isFunctor F Δ₊ᵒᵖ-comp fc)
        → PSq F Δ₊ᵒᵖ-comp φ Δ₊ᵒᵖ-assoc ≃ Coh X (fst gmapE F) (fst (fnE F) φ)
    sqE F φ = Π-fib λ a → Π-fib λ b → Π-fib λ d → Π-fib λ x → Π-fib λ g → Π-fib λ f → Π-fib λ h → ⊤-Π

  -- For levelwise 1-types, ∞-functor data are pseudofunctor data.
  Fun∞-gpd : Σ (R.GMap Δ₊ᵒᵖ C[ X ]) (λ F → R.Fun∞ F (fst δΔ) (R.canSC (λ a _ → X a)))
           ≃ Σ (Faces X) (λ F → Σ (Cells X F) (Coh X F))
  Fun∞-gpd =
      Σ-fib (λ F →
          Fun∞-trunc 1 F δ (R.canSC P) CLvl
        ● HomS1E P F u₁ t₁
        ● trE (HexFam F) srcPath
        ● Σ-fib (λ φ → HexSq F Δ₊ᵒᵖ-comp φ Δ₊ᵒᵖ-assoc ● sqE F φ)
        ● Σ-base (fnE F) (Coh X (fst gmapE F)))
    ● Σ-base gmapE (λ F → Σ (Cells X F) (Coh X F))

-- The part of SST∞ with levelwise-groupoid simplices is non-unital
-- pseudofunctors, uniformly in the degree.
SST-gpd≃Pseudo : SST-gpd ≃ Pseudo
SST-gpd≃Pseudo =
    reassoc
  ● Σ-fib (λ X → Σ-fib (λ hX → Fun∞-gpd X hX))
  where
    reassoc : SST-gpd
            ≃ Σ (ℕ → Set) (λ X → Σ ((n : ℕ) → isGpd (X n)) (λ _ →
                Σ (R.GMap Δ₊ᵒᵖ C[ X ]) (λ F → R.Fun∞ F (fst δΔ) (R.canSC (λ a _ → X a)))))
    reassoc = (λ { ((X , F , h) , hX) → X , hX , F , h })
            , qinv→isEquiv (λ { (X , hX , F , h) → (X , F , h) , hX })
                           (λ _ → refl) (λ _ → refl)
