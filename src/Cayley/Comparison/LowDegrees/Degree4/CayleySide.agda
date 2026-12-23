{-# OPTIONS --without-K #-}

------------------------------------------------------------------------
-- SST≤ 4 is equivalent to level-1 data over thinnings with a cube at every
-- point of every composable quadruple.
--
-- Over the thinning graph TH of degrees ≤ 4 (LowDegrees.ThinningGraph),
-- composable words have length ≤ 4, so the structures are determined at
-- level 2 (Fun∞-words 2).  Level-2 hom data along any F are level-1 data
-- with a filler of J₄ (Instances.FamilyHomsLevel2); the source cells of the
-- unique structure on TH are its associator and any pentagonator (a path in
-- a proposition); and J₄ with the strict cells of the target is the cube at
-- every point of every flag, for the data transported along the source cells
-- (Degree4.StrictCubeAnySource).  At a closed flag of thinnings the
-- associator computes to refl, which is what the comparison with the
-- dependent tower uses.
------------------------------------------------------------------------

module Cayley.Comparison.LowDegrees.Degree4.CayleySide where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Propositions
open import Cayley.Foundations.Equivalences
open import Cayley.Instances.SemiSimplicialTypes using (z<s ; s<s)
open import Cayley.Comparison.LowDegrees.Degree4.ThinningPentagonator using (πHm)
open import Cayley.Comparison.CayleySide.TruncatedData
import Cayley.Recursion.Structures (Ob 4) as R
open import Cayley.LowLevels.Level1 (Ob 4) using (Assoc)
open import Cayley.Instances.SetValuedGraphs (Ob 4) using (Σ-isProp ; prop→set)
open import Cayley.LowLevels.Level2.Correctness (Ob 4) using (Pent)
open import Cayley.LowLevels.Level3.Base1 (Ob 4) using (RHom₁)
open import Cayley.LowLevels.Level3.Multiplihedron (Ob 4) using (J₄)
open import Cayley.LowLevels.Level3.TopEnd (Ob 4) using (reflA ; reflP)
import Cayley.Instances.FamilyHomsLevel2 (Ob 4) as HS2
open import Cayley.Comparison.LowDegrees.Degree4.StrictCubeAnySource (Ob 4) using (module Gen)
open import Cayley.Recursion.Cutoffs using (module Cor)
open Cor (Ob 4) using (Fun∞-words)
open import Cayley.Comparison.CayleySide.TruncatedTypes 4 using (C≤[_] ; SST≤)
open import Cayley.Comparison.LowDegrees.ThinningGraph 4

private
  Assoc-isProp : (c : R.Comp TH) → isProp (Assoc c)
  Assoc-isProp c =
    isProp-Π λ a → isProp-Π λ b → isProp-Π λ d → isProp-Π λ g → isProp-Π λ f → isProp-Π λ x → isProp-Π λ h →
      TH-isSet x d _ _

  Pent-isProp : (α : Assoc TH-comp) → isProp (Pent TH-comp α)
  Pent-isProp α =
    isProp-Π λ a → isProp-Π λ b → isProp-Π λ d → isProp-Π λ x → isProp-Π λ g → isProp-Π λ f →
    isProp-Π λ h → isProp-Π λ z → isProp-Π λ k → prop→set (TH-isSet z d _ _) _ _

-- A pentagonator for thinnings that computes to refl at closed flags
-- (Degree4.ThinningPentagonator: Hedberg's construction from a decision
-- procedure that returns refl on equal closed thinnings).
πTH : Pent TH-comp TH-assoc
πTH a b d x g f h z k = πHm {4} {z} {x} {a} {b} {d} g f h k

private
  δ₂ : R.S 2 TH
  δ₂ = fst (fst δTH) 2

module _ (X : Ob 4 → Set) where

  private
    P : Ob 4 → ⊤ → Set
    P a _ = X a

    fc : R.Comp C≤[ X ]
    fc = R.famcomp P

    Fam2 : (F : R.GMap TH C≤[ X ]) → Σ (R.Comp TH) (λ m → Σ (Assoc m) (Pent m)) → Set
    Fam2 F (m , α , π) = Σ (RHom₁ F m fc α (reflA P)) (λ r → J₄ F m fc (fst r) α (reflA P) (snd r) π (reflP P))

    srcPath : (F : R.GMap TH C≤[ X ])
            → _≡_ {A = Σ (R.Comp TH) (λ m → Σ (Assoc m) (Pent m))}
                  (HS2.m P F δ₂ , HS2.α₂ P F δ₂ , HS2.π₂ P F δ₂)
                  (TH-comp , TH-assoc , πTH)
    srcPath F =
      Σ-path (ap (λ u → lower (fst u)) (snd (fst δTH) 1) ∙ ap lower (snd (fst δTH) 0) ∙ snd δTH)
             (Σ-isProp (Assoc-isProp TH-comp) Pent-isProp _ _)

  -- Level-1 data and a cube at every point of every flag.
  Cubes : (F : R.GMap TH C≤[ X ]) → RHom₁ F TH-comp fc TH-assoc (reflA P) → Set
  Cubes F r = (a b d x : Ob 4) (g : TH b d) (f : TH a b) (h : TH x a) (z : Ob 4) (k : TH z x)
            → Gen.At.Cube P F TH-comp (fst r) TH-assoc (snd r) πTH a b d x g f h z k

  Fun∞-cubes : (F : R.GMap TH C≤[ X ])
             → R.Fun∞ F (fst δTH) (R.canSC P)
             ≃ Σ (RHom₁ F TH-comp fc TH-assoc (reflA P)) (Cubes F)
  Fun∞-cubes F =
      Fun∞-words 2 F (fst δTH) (R.canSC P) (noLongTH 4 (s<s (s<s (s<s (s<s z<s)))))
    ● HS2.HomS2E P F δ₂
    ● trE (Fam2 F) (srcPath F)
    ● Σ-fib (λ r → Gen.J₄-cubesG P F TH-comp (fst r) TH-assoc (snd r) πTH)

-- SST≤ 4 as level-1 data with cubes, over thinnings.
Data2F : Set₁
Data2F = Σ (Ob 4 → Set) (λ X → Σ (R.GMap TH C≤[ X ]) (λ F →
           Σ (RHom₁ F TH-comp (R.famcomp (λ a (_ : ⊤) → X a)) TH-assoc (reflA (λ a (_ : ⊤) → X a))) (Cubes X F)))

SST≤4-cubes : SST≤ ≃ Data2F
SST≤4-cubes = SST≤≃TH ● Σ-fib (λ X → Σ-fib (λ F → Fun∞-cubes X F))
