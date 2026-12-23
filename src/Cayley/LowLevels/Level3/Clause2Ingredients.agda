{-# OPTIONS --without-K #-}

------------------------------------------------------------------------
-- The canonical pentagonator of a graph of functions is the trivial one, and
-- the other inputs to the description of top cells at level 3.
--
--  * the families: level-1 structures as E₁-structures (Eπ, through the
--    explicit base Θ₀), and level-2 top cells as pentagonators over them
--    (T₁F, from Level3.Clause1.T₁);
--  * the canonical level-2 cell on a family graph is the strict
--    pentagonator (canonical₂), by the uniqueness of level-2 oracles
--    (Level3.Oracle2) and an explicit oracle, defined for every type of
--    objects;
--  * the explicit hom of the core lemma is Θ₁ˣ (φ , h)  (Θ₁ˣ-k).
------------------------------------------------------------------------

module Cayley.LowLevels.Level3.Clause2Ingredients (Ob : Set) where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences
open import Cayley.Collage.Base
open import Cayley.Recursion.Structures Ob
open import Cayley.LowLevels.Level1 Ob using (isFunctor ; Assoc)
open import Cayley.LowLevels.Level2.CoreLemma Ob using (Hex')
open import Cayley.LowLevels.Level2.Base Ob using (ap₂)
open import Cayley.LowLevels.Level2.Correctness Ob
open import Cayley.LowLevels.Level3.Clause1 Ob
open import Cayley.LowLevels.Level3.Base1 Ob using (E₁)
open import Cayley.LowLevels.Level3.IdentityPrinciple2 Ob using (PentFam)
open import Cayley.LowLevels.Level3.TopEnd Ob using (reflA ; reflP)
open import Cayley.LowLevels.Level3.Base2 Ob using (Θ₁ˣ ; Θ₁ˣ-β)
open import Cayley.LowLevels.Level3.CoreLemma1 Ob using (kˣ ; σ₁ ; e⊤-β ; e⊥-β ; invε)
import Cayley.Recursion.Step as RC
import Cayley.LowLevels.Level2.Correctness as A2ᵘ
import Cayley.LowLevels.Level3.Clause1 as LClᵘ
import Cayley.LowLevels.Level3.TopEnd as LToᵘ
open import Cayley.LowLevels.Level3.Oracle2 using (PolyOracle₂-contr)

------------------------------------------------------------------------
-- The families.

Top₁Fam : (G : Graph) → S 1 G → Set₁
Top₁Fam G u = Top (Stage∞ 1) {G} u

-- Level-1 structures as composition laws with an associator.
Eπ : {G : Graph} → S 1 G → E₁ G
Eπ {G} u = fst u , fst (AE₀ (fst u)) (snd u)

PentS : (G : Graph) → S 1 G → Set₁
PentS G u = PentFam G (Eπ u)

-- (The opaque copy T₁ᵒ of T₁ is in Level3.Clause1.)

T₁F : {G : Graph} (u : S 1 G) → Top₁Fam G u ≃ PentS G u
T₁F u = T₁ᵒ u ● liftE

------------------------------------------------------------------------
-- The canonical cells on family categories.

-- The canonical associator is refl: Level3.Clause1.canonicalP.

-- An explicit level-1 oracle: the strict pentagonator, through T₁ᵒ.
StrictPent : (Ob' : Set) (P : Ob → Ob' → Set) → Pent (famcomp P) (assoc₁ (can (Stage∞ 1) Ob' P))
StrictPent Ob' P = tr (Pent (famcomp P)) (sym (ap lower (canonicalP Ob' P))) (reflP P)

oracle₁' : Oracle (Stage∞ 1)
oracle₁' Ob' P = inv (T₁ᵒ (can (Stage∞ 1) Ob' P)) (StrictPent Ob' P)

-- The same oracle for every type of objects X (spelled with the original
-- names, at X); at X = Ob it is oracle₁' judgmentally.
oracle₁ᵖ : Oracle' (stageAt' 1 (canon' 1))
oracle₁ᵖ X Ob' P =
  inv (LClᵘ.T₁ᵒ X (RC.can {X} (stageAt' 1 (canon' 1) X) Ob' P))
      (tr (A2ᵘ.Pent X (RC.famcomp X P)) (sym (ap lower (LClᵘ.canonicalP X Ob' P))) (LToᵘ.reflP X P))

oracle₁'-β : (Ob' : Set) (P : Ob → Ob' → Set)
           → fst (T₁ᵒ (can (Stage∞ 1) Ob' P)) (oracle₁' Ob' P) ≡ StrictPent Ob' P
oracle₁'-β Ob' P = invε (T₁ᵒ (can (Stage∞ 1) Ob' P)) (StrictPent Ob' P)

-- Level-2 oracles, polymorphic in the type of objects, are unique: the
-- second instance of Ax∞ in form (B), a theorem (Level3.Oracle2).  The
-- postulate is not used.
oracle-unique₂ : ext 1 (canon 1) ≡ oracle₁'
oracle-unique₂ = happly (isContr→isProp PolyOracle₂-contr (ext' 1 (canon' 1)) oracle₁ᵖ) Ob

private
  trPent : {G : Graph} {fc : Comp G} {a b : Lift₁ (Assoc fc)} (c : a ≡ b) (X : Pent fc (lower b))
         → tr (PentFam G) (ap (λ a' → lift fc , a') c) (lift (tr (Pent fc) (sym (ap lower c)) X)) ≡ lift X
  trPent refl X = refl

-- The canonical level-2 cell on a Yoneda target is the strict pentagonator.
canonical₂ : (G : Graph)
           → tr (PentFam (Yon G)) (ap (λ a → lift (famcomp (YonP G)) , a) (canonicalP Ob (YonP G)))
                (fst (T₁F {Yon G} (can (Stage∞ 1) Ob (YonP G))) (ext 1 (canon 1) Ob (YonP G)))
           ≡ lift (reflP (YonP G))
canonical₂ G =
    ap (λ c → tr (PentFam (Yon G)) (ap (λ a → lift (famcomp (YonP G)) , a) (canonicalP Ob (YonP G)))
                 (fst (T₁F {Yon G} (can (Stage∞ 1) Ob (YonP G))) c))
       (happly (happly oracle-unique₂ Ob) (YonP G))
  ∙ ap (λ X → tr (PentFam (Yon G)) (ap (λ a → lift (famcomp (YonP G)) , a) (canonicalP Ob (YonP G))) (lift X))
       (oracle₁'-β Ob (YonP G))
  ∙ trPent (canonicalP Ob (YonP G)) (reflP (YonP G))

------------------------------------------------------------------------
-- The explicit hom of the core lemma is Θ₁ˣ (φ , h).

module _ {H : Graph} {Ob' : Set} (P : Ob → Ob' → Set) (F : GMap H (Fam P)) (m : Comp H)
         (φ : isFunctor F m (famcomp P)) (α : Assoc m)
         (hh : Hex' F m (famcomp P) φ α (reflA P)) (π : Pent m α) where

  Θ₁ˣ-k : fst (Θ₁ˣ F m (famcomp P) α (reflA P)) (φ , hh) ≡ kˣ P F m φ α hh π
  Θ₁ˣ-k = Θ₁ˣ-β F m (famcomp P) α (reflA P) φ hh
        ∙ ap₂ (λ a b → σ₁ P F m φ α hh π , a , b) (sym (e⊤-β P F m φ α hh π)) (sym (e⊥-β P F m φ α hh π))
