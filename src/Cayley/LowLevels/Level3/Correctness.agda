{-# OPTIONS --without-K #-}

------------------------------------------------------------------------
-- Correctness at level 3: a structure of level 3 on a graph is a composition
-- law with an associator, a filler of the pentagon, and a filler of Mac
-- Lane's associahedron K₅.
--
-- This is the paper's theorem for level 3.
--
--   S₃K : S 3 G ≃ Σ (m : Comp G). Σ (α : Assoc m). Σ (π : Pent m α).
--                   K5 m α π
--
-- The type K5 is defined in Level3.MacLaneK5.  By Level3.Coordinates, the
-- fibre over the Cayley data (φ , h) is the multiplihedron J₄ at the Cayley
-- map.  This evaluates to K₅ for the associator hA φ and the pentagonator
-- HexPent φ h (J₄≃K5 in Level3.MultiplihedronFaces), and (φ , h) ↦
-- (hA φ , HexPent φ h) is an equivalence.
------------------------------------------------------------------------

module Cayley.LowLevels.Level3.Correctness (Ob : Set) where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences
open import Cayley.Recursion.Structures Ob
open import Cayley.LowLevels.Level1 Ob using (isFunctor ; Assoc)
open import Cayley.Foundations.SigmaSplitting using (≃-htpy)
import Cayley.LowLevels.Level2.Correctness as A2
import Cayley.LowLevels.Level3.CoreLemma as LC6
import Cayley.LowLevels.Level3.Coordinates as SC
open import Cayley.LowLevels.Level3.MacLaneK5 Ob using (K5)
open import Cayley.LowLevels.Level3.MultiplihedronFaces Ob using (J₄≃K5)

module _ {G : Graph} where

  private
    Σ-assoc : {A : Set ℓ} {B : A → Set ℓ'} {C : Σ A B → Set ℓ''}
            → Σ (Σ A B) C ≃ Σ A (λ a → Σ (B a) (λ b → C (a , b)))
    Σ-assoc = (λ w → fst (fst w) , snd (fst w) , snd w)
            , qinv→isEquiv (λ v → (fst v , fst (snd v)) , snd (snd v)) (λ _ → refl) (λ _ → refl)

  -- The level-3 cell over Cayley data is K₅.
  KC : (c : SC.CD₂ Ob {G})
     → SC.J₄C Ob {G} c
     ≃ K5 (fst c) (A2.hA Ob {G} (fst c) (fst (snd c))) (fst (A2.HexPent Ob {G} (fst c) (fst (snd c))) (snd (snd c)))
  KC c =
      trE (λ X → X) (SC.J₄C-β Ob {G} c)
    ● trE (λ X → X) (LC6.J₄ᴬ-β Ob {G} {Ob} (YonP G) (L {G} (fst c)) (fst c) (fst (snd c))
                               (A2.hA Ob {G} (fst c) (fst (snd c))) (snd (snd c))
                               (fst (A2.HexPent Ob {G} (fst c) (fst (snd c))) (snd (snd c))))
    ● J₄≃K5 {H = G} (fst c) (fst (snd c)) (snd (snd c))

  -- Cayley data are an associator and a pentagonator.
  APe : (m : Comp G)
      → Σ (isFunctor (L {G} m) m (famcomp (YonP G))) (λ φ → SC.HexC Ob {G} (m , φ))
      ≃ Σ (Assoc m) (A2.Pent Ob {G} m)
  APe m = (λ w → A2.hA Ob {G} m (fst w) , fst (A2.HexPent Ob {G} m (fst w)) (snd w))
        , ≃-htpy (Σ-fib (λ φ → A2.HexPent Ob {G} m φ) ● Σ-base (A2.hAE Ob {G} m) (A2.Pent Ob {G} m))
                 (λ w → refl)

  -- Correctness at level 3.
  S₃K : S 3 G ≃ Σ (Comp G) (λ m → Σ (Assoc m) (λ α → Σ (A2.Pent Ob {G} m α) (λ π → K5 m α π)))
  S₃K =
      SC.S₃c Ob {G}
    ● Σ-fib (λ m → Σ-fib (λ φ → Σ-fib (λ h → KC (m , φ , h))))
    ● Σ-fib (λ m →
          ≃-sym (Σ-assoc {A = isFunctor (L {G} m) m (famcomp (YonP G))} {B = λ φ → SC.HexC Ob {G} (m , φ)}
                         {C = λ w → K5 m (A2.hA Ob {G} m (fst w)) (fst (A2.HexPent Ob {G} m (fst w)) (snd w))})
        ● Σ-base (APe m) (λ v → K5 m (fst v) (snd v))
        ● Σ-assoc {A = Assoc m} {B = A2.Pent Ob {G} m} {C = λ v → K5 m (fst v) (snd v)})
