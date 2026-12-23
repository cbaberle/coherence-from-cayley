{-# OPTIONS --without-K #-}

------------------------------------------------------------------------
-- SST≤ 3 is equivalent to explicit level-1 data: face maps, an equation for
-- each composable pair, and a square for each composable triple.
--
-- There are no composable words of length 4 in degrees ≤ 3, so by the
-- bounded-words cutoff the ∞-functor data are level-1 hom data (Fun∞-words
-- 1).  By Instances.FamilyHomsLevel1 these are functoriality witnesses with
-- hexagons, against the associator of the source; the source is the graph of
-- thinnings (LowDegrees.ThinningGraph), whose homs are sets, so its
-- associator may be taken to be the explicit one.  At points, the hexagons
-- are the squares of LowDegrees.TruncatedData1.
--
--   SST≤3-Data1 : SST≤ 3 ≃ Data1 3
------------------------------------------------------------------------

module Cayley.Comparison.LowDegrees.Degree3.CayleySide where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Propositions
open import Cayley.Foundations.Equivalences
open import Cayley.Instances.SemiSimplicialTypes using (z<s ; s<s)
open import Cayley.Comparison.CayleySide.TruncatedData
open import Cayley.Comparison.LowDegrees.TruncatedData1
import Cayley.Recursion.Structures (Ob 3) as R
open import Cayley.LowLevels.Level1 (Ob 3) using (isFunctor ; Assoc)
open import Cayley.LowLevels.Level2.CoreLemma (Ob 3) using (Hex')
open import Cayley.LowLevels.Level2.Correctness (Ob 3) using (AE)
open import Cayley.Instances.FamilyHomsLevel1 (Ob 3)
open import Cayley.Recursion.Cutoffs using (module Cor)
open Cor (Ob 3) using (Fun∞-words)
open import Cayley.Comparison.CayleySide.TruncatedTypes 3 using (C≤[_] ; lookupE ; SST≤)
open import Cayley.Comparison.LowDegrees.ThinningGraph 3

private
  ⊤-Π : {B : ⊤ → Set} → ((u : ⊤) → B u) ≃ B tt
  ⊤-Π = (λ φ → φ tt) , qinv→isEquiv (λ b _ → b) (λ _ → refl) (λ _ → refl)

  Assoc-isProp : (c : R.Comp TH) → isProp (Assoc c)
  Assoc-isProp c =
    isProp-Π λ a → isProp-Π λ b → isProp-Π λ d → isProp-Π λ g → isProp-Π λ f → isProp-Π λ x → isProp-Π λ h →
      TH-isSet x d _ _

module _ (Xs : Fam 3) where

  private
    X : Ob 3 → Set
    X = lookup Xs

    P : Ob 3 → ⊤ → Set
    P a _ = X a

    fc : R.Comp C≤[ X ]
    fc = R.famcomp P

    -- The level-1 structure of the source.
    u₁ = fst (fst (fst δTH) 1)
    t₁ = snd (fst (fst δTH) 1)
    m₁ = lower u₁
    α₁ = lower (fst (AE u₁) t₁)

    HexFam : (F : R.GMap TH C≤[ X ]) → Σ (R.Comp TH) Assoc → Set
    HexFam F (m , α) = Σ (isFunctor F m fc) (λ φ → Hex' F m fc φ α (reflA P))

    srcPath : _≡_ {A = Σ (R.Comp TH) Assoc} (m₁ , α₁) (TH-comp , TH-assoc)
    srcPath = Σ-path (ap lower (snd (fst δTH) 0) ∙ snd δTH) (Assoc-isProp TH-comp _ _)

  -- Hom data, as functoriality witnesses with hexagons against the
  -- explicit associator of thinnings.
  Fun∞-Hex : (F : R.GMap TH C≤[ X ])
           → R.Fun∞ F (fst δTH) (R.canSC (λ a _ → X a))
           ≃ Σ (isFunctor F TH-comp fc) (λ φ → Hex' F TH-comp fc φ TH-assoc (reflA P))
  Fun∞-Hex F =
      Fun∞-words 1 F (fst δTH) (R.canSC (λ a _ → X a)) (noLongTH 3 (s<s (s<s (s<s z<s))))
    ● HomS1E P F u₁ t₁
    ● trE (HexFam F) srcPath

  -- Stripping the inert ⊤ argument of the family category.
  gmapE : R.GMap TH C≤[ X ] ≃ ThForm 3 Xs
  gmapE = Π-fib (λ a → Π-fib (λ b → Π-fib (λ h → ⊤-Π)))

  fnE : (F : R.GMap TH C≤[ X ]) → isFunctor F TH-comp fc ≃ Fn 3 (fst gmapE F)
  fnE F = Π-fib (λ a → Π-fib (λ b → Π-fib (λ c → Π-fib (λ g → Π-fib (λ f → happly₂E ● ⊤-Π)))))

  sqE : (F : R.GMap TH C≤[ X ]) (φ : isFunctor F TH-comp fc)
      → PSq F TH-comp φ TH-assoc ≃ Sq 3 (fst gmapE F) (fst (fnE F) φ)
  sqE F φ = Π-fib λ a → Π-fib λ b → Π-fib λ d → Π-fib λ x → Π-fib λ g → Π-fib λ f → Π-fib λ h → ⊤-Π

  dataE : Σ (R.GMap TH C≤[ X ]) (λ F → R.Fun∞ F (fst δTH) (R.canSC (λ a _ → X a)))
        ≃ Σ (ThForm 3 Xs) (λ F → Σ (Fn 3 F) (Sq 3 F))
  dataE =
      Σ-fib (λ F →
          Fun∞-Hex F
        ● Σ-fib (λ φ → HexSq F TH-comp φ TH-assoc ● sqE F φ)
        ● Σ-base (fnE F) (Sq 3 (fst gmapE F)))
    ● Σ-base gmapE (λ F → Σ (Fn 3 F) (Sq 3 F))

SST≤3-Data1 : SST≤ ≃ Data1 3
SST≤3-Data1 =
    SST≤≃TH
  ● ≃-sym (Σ-base (lookupE 3) (λ X → Σ (R.GMap TH C≤[ X ]) (λ F → R.Fun∞ F (fst δTH) (R.canSC (λ a _ → X a)))))
  ● Σ-fib dataE
