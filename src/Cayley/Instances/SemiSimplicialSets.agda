{-# OPTIONS --without-K #-}

------------------------------------------------------------------------
-- Semi-simplicial types whose types of simplices are sets are the same as
-- semi-simplicial sets.
--
-- If every X n is a set, the hom-types of the family category C[X] are sets,
-- so by the truncation corollary (Fun∞-trunc in Recursion.Cutoffs, at r = 0)
-- the ∞-functor data on the face maps are their level-0 hom data.  By the
-- hom principle for composition laws (LowLevels.Level1, SHP-comp) these are
-- a proof that the face maps preserve composition: the simplicial
-- identities, stated as one equation per composable pair.
--
-- This holds for all degrees at once, internally: a comparison of SST∞
-- with the known answer that is uniform in n.
------------------------------------------------------------------------

module Cayley.Instances.SemiSimplicialSets where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Propositions
open import Cayley.Foundations.Equivalences
open import Cayley.Instances.SemiSimplicialTypes
open import Cayley.Instances.SimplexStructure
import Cayley.Recursion.Structures ℕ as R
open import Cayley.LowLevels.Level1 ℕ using (isFunctor ; SHP-comp)
open import Cayley.Instances.SetValuedGraphs ℕ using (isSet)
open import Cayley.Recursion.Cutoffs using (Lvl ; Lvl-Π ; module Cor)
open Cor ℕ using (Fun∞-trunc ; HomLvl)

------------------------------------------------------------------------
-- Semi-simplicial sets, in the usual form: sets of simplices with face
-- maps, one for each face inclusion, preserving composition.

FaceMaps : (ℕ → Set) → Set
FaceMaps X = (m n : ℕ) → Δ₊ m n → X n → X m

SimpId : (X : ℕ → Set) → FaceMaps X → Set
SimpId X d = (l m n : ℕ) (g : Δ₊ m n) (f : Δ₊ l m) (x : X n)
           → d l n (Δ₊-comp g f) x ≡ d l m f (d m n g x)

ssSet : Set₁
ssSet = Σ (ℕ → Set) (λ X → ((n : ℕ) → isSet (X n)) × Σ (FaceMaps X) (SimpId X))

-- The part of SST∞ whose types of simplices are sets.
SST-set : Set₁
SST-set = Σ SST∞ (λ s → (n : ℕ) → isSet (fst s n))

------------------------------------------------------------------------
-- Unfolding identity-on-objects functors into C[X], for any X.

module _ (X : ℕ → Set) where

  private
    P : ℕ → ⊤ → Set
    P a _ = X a

  -- Face-map data: the ⊤ argument of the family category is inert.
  GMapE : R.GMap Δ₊ᵒᵖ C[ X ] ≃ FaceMaps X
  GMapE = (λ F m n φ → F n m φ tt)
        , qinv→isEquiv (λ d a b φ _ → d b a φ) (λ _ → refl) (λ _ → refl)

  ⊤-Π : {B : ⊤ → Set} → ((u : ⊤) → B u) ≃ B tt
  ⊤-Π = (λ φ → φ tt) , qinv→isEquiv (λ b _ → b) (λ _ → refl) (λ _ → refl)

  -- Functoriality into C[X] is the simplicial identities, pointwise.
  FunctorE : (F : R.GMap Δ₊ᵒᵖ C[ X ])
           → isFunctor F Δ₊ᵒᵖ-comp (R.famcomp P) ≃ SimpId X (fst GMapE F)
  FunctorE F =
      Π-fib (λ a → Π-fib (λ b → Π-fib (λ c → Π-fib (λ g → Π-fib (λ f →
        happly₂E ● ⊤-Π)))))
    ● reorder
    where
      reorder : ((a b c : ℕ) (g : Δ₊ c b) (f : Δ₊ b a) (x : X a)
                  → F a c (Δ₊-comp f g) tt x ≡ F b c g tt (F a b f tt x))
              ≃ SimpId X (fst GMapE F)
      reorder = (λ h l m n g f x → h n m l f g x)
              , qinv→isEquiv (λ k a b c g f x → k c b a f g x) (λ _ → refl) (λ _ → refl)

------------------------------------------------------------------------
-- The comparison.

set→Lvl2 : {A : Set ℓ} → isSet A → Lvl 2 A
set→Lvl2 h x y p q = h x y p q , λ r → isProp→isSet (h x y) (h x y p q) r

private
  δ : R.SC Δ₊ᵒᵖ
  δ = fst δΔ

module _ (X : ℕ → Set) (hX : (n : ℕ) → isSet (X n)) where

  private
    P : ℕ → ⊤ → Set
    P a _ = X a

  CLvl : HomLvl 2 C[ X ]
  CLvl a b = Lvl-Π 2 (λ _ → Lvl-Π 2 (λ _ → set→Lvl2 (hX b)))

  -- For levelwise sets, ∞-functor data are the simplicial identities.
  Fun∞-set : (F : R.GMap Δ₊ᵒᵖ C[ X ])
           → R.Fun∞ F δ (R.canSC P) ≃ SimpId X (fst (GMapE X) F)
  Fun∞-set F =
      Fun∞-trunc 0 F δ (R.canSC P) CLvl
    ● SHP-comp F (lower (fst δ 0)) (R.famcomp P)
    ● trE (λ m → isFunctor F m (R.famcomp P)) (snd δΔ)
    ● FunctorE X F

-- The part of SST∞ with levelwise-set simplices is semi-simplicial sets,
-- uniformly in the degree.
SST-set≃ssSet : SST-set ≃ ssSet
SST-set≃ssSet =
    reassoc
  ● Σ-fib (λ X → Σ-fib (λ hX →
      ≃-sym (Σ-base (≃-sym (GMapE X)) (λ F → R.Fun∞ F δ (R.canSC (λ a _ → X a))))
    ● Σ-fib (λ d → Fun∞-set X hX (inv (GMapE X) d))))
  where
    reassoc : SST-set
            ≃ Σ (ℕ → Set) (λ X → Σ ((n : ℕ) → isSet (X n)) (λ _ →
                Σ (R.GMap Δ₊ᵒᵖ C[ X ]) (λ F → R.Fun∞ F δ (R.canSC (λ a _ → X a)))))
    reassoc = (λ { ((X , F , h) , hX) → X , hX , F , h })
            , qinv→isEquiv (λ { (X , hX , F , h) → (X , F , h) , hX })
                           (λ _ → refl) (λ _ → refl)
