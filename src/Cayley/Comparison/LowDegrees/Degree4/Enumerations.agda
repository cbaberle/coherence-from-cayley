{-# OPTIONS --without-K #-}

------------------------------------------------------------------------
-- Products over the faces, the faces of faces, and the flags of a 4-simplex
-- are finite products, for any family of types.
--
-- Each enumeration is an equivalence whose forward map evaluates at the
-- closed faces, and whose inverse is defined by cases (so at a closed face
-- it computes to the corresponding component).  All cases have the same
-- shape.  The orders of the components are those of the dependent towers
-- (Degree3.FaceLemmas.TriData, Degree3.Cones.Maps3, Laws3, Sqs3).
------------------------------------------------------------------------

module Cayley.Comparison.LowDegrees.Degree4.Enumerations where

open import Cayley.Foundations.Prelude
open import Cayley.Instances.SemiSimplicialTypes using (z<s ; s<s ; fzero ; fsuc)
open import Cayley.Comparison.DependentSide.Thinnings
open import Cayley.Comparison.CayleySide.TruncatedData
open import Cayley.Comparison.LowDegrees.Degree4.FlagCubes using (noTh ; FlagH ; FlagF ; FlagG)
open import Cayley.Comparison.LowDegrees.Degree4.SkeletonCones using (Fc)

-- The faces of [4] of dimension 0.
module _ (B : Fc 0 4 fzero → Set) where

  enumF0 : ((ρ : Fc 0 4 fzero) → B ρ) ≃ (B (keep (skip (skip (skip (skip done)))) , z<s) × B (skip (keep (skip (skip (skip done)))) , z<s) × B (skip (skip (keep (skip (skip done)))) , z<s) × B (skip (skip (skip (keep (skip done)))) , z<s) × B (skip (skip (skip (skip (keep done)))) , z<s))
  enumF0 = (λ Φ → Φ (keep (skip (skip (skip (skip done)))) , z<s) , Φ (skip (keep (skip (skip (skip done)))) , z<s) , Φ (skip (skip (keep (skip (skip done)))) , z<s) , Φ (skip (skip (skip (keep (skip done)))) , z<s) , Φ (skip (skip (skip (skip (keep done)))) , z<s)) , qinv→isEquiv bwd (λ Φ → funext λ ρ → lem Φ ρ) (λ _ → refl)
    where
      bwd : (B (keep (skip (skip (skip (skip done)))) , z<s) × B (skip (keep (skip (skip (skip done)))) , z<s) × B (skip (skip (keep (skip (skip done)))) , z<s) × B (skip (skip (skip (keep (skip done)))) , z<s) × B (skip (skip (skip (skip (keep done)))) , z<s)) → (ρ : Fc 0 4 fzero) → B ρ
      bwd ps (keep (skip (skip (skip (skip done)))) , z<s) = fst ps
      bwd ps (skip (keep (skip (skip (skip done)))) , z<s) = fst (snd ps)
      bwd ps (skip (skip (keep (skip (skip done)))) , z<s) = fst (snd (snd ps))
      bwd ps (skip (skip (skip (keep (skip done)))) , z<s) = fst (snd (snd (snd ps)))
      bwd ps (skip (skip (skip (skip (keep done)))) , z<s) = snd (snd (snd (snd ps)))
      bwd ps (skip (skip (skip (skip (skip t1001')))) , _) = ⊥-elim (noTh z<s t1001')
      lem : (Φ : (ρ : Fc 0 4 fzero) → B ρ) (ρ : Fc 0 4 fzero) → bwd (Φ (keep (skip (skip (skip (skip done)))) , z<s) , Φ (skip (keep (skip (skip (skip done)))) , z<s) , Φ (skip (skip (keep (skip (skip done)))) , z<s) , Φ (skip (skip (skip (keep (skip done)))) , z<s) , Φ (skip (skip (skip (skip (keep done)))) , z<s)) ρ ≡ Φ ρ
      lem Φ (keep (skip (skip (skip (skip done)))) , z<s) = refl
      lem Φ (skip (keep (skip (skip (skip done)))) , z<s) = refl
      lem Φ (skip (skip (keep (skip (skip done)))) , z<s) = refl
      lem Φ (skip (skip (skip (keep (skip done)))) , z<s) = refl
      lem Φ (skip (skip (skip (skip (keep done)))) , z<s) = refl
      lem Φ (skip (skip (skip (skip (skip t1001')))) , _) = ⊥-elim (noTh z<s t1001')

-- The faces of [4] of dimension 1.
module _ (B : Fc 1 4 fzero → Set) where

  enumF1 : ((ρ : Fc 1 4 fzero) → B ρ) ≃ (B (keep (keep (skip (skip (skip done)))) , s<s z<s) × B (keep (skip (keep (skip (skip done)))) , s<s z<s) × B (keep (skip (skip (keep (skip done)))) , s<s z<s) × B (keep (skip (skip (skip (keep done)))) , s<s z<s) × B (skip (keep (keep (skip (skip done)))) , s<s z<s) × B (skip (keep (skip (keep (skip done)))) , s<s z<s) × B (skip (keep (skip (skip (keep done)))) , s<s z<s) × B (skip (skip (keep (keep (skip done)))) , s<s z<s) × B (skip (skip (keep (skip (keep done)))) , s<s z<s) × B (skip (skip (skip (keep (keep done)))) , s<s z<s))
  enumF1 = (λ Φ → Φ (keep (keep (skip (skip (skip done)))) , s<s z<s) , Φ (keep (skip (keep (skip (skip done)))) , s<s z<s) , Φ (keep (skip (skip (keep (skip done)))) , s<s z<s) , Φ (keep (skip (skip (skip (keep done)))) , s<s z<s) , Φ (skip (keep (keep (skip (skip done)))) , s<s z<s) , Φ (skip (keep (skip (keep (skip done)))) , s<s z<s) , Φ (skip (keep (skip (skip (keep done)))) , s<s z<s) , Φ (skip (skip (keep (keep (skip done)))) , s<s z<s) , Φ (skip (skip (keep (skip (keep done)))) , s<s z<s) , Φ (skip (skip (skip (keep (keep done)))) , s<s z<s)) , qinv→isEquiv bwd (λ Φ → funext λ ρ → lem Φ ρ) (λ _ → refl)
    where
      bwd : (B (keep (keep (skip (skip (skip done)))) , s<s z<s) × B (keep (skip (keep (skip (skip done)))) , s<s z<s) × B (keep (skip (skip (keep (skip done)))) , s<s z<s) × B (keep (skip (skip (skip (keep done)))) , s<s z<s) × B (skip (keep (keep (skip (skip done)))) , s<s z<s) × B (skip (keep (skip (keep (skip done)))) , s<s z<s) × B (skip (keep (skip (skip (keep done)))) , s<s z<s) × B (skip (skip (keep (keep (skip done)))) , s<s z<s) × B (skip (skip (keep (skip (keep done)))) , s<s z<s) × B (skip (skip (skip (keep (keep done)))) , s<s z<s)) → (ρ : Fc 1 4 fzero) → B ρ
      bwd ps (keep (keep (skip (skip (skip done)))) , s<s z<s) = fst ps
      bwd ps (keep (skip (keep (skip (skip done)))) , s<s z<s) = fst (snd ps)
      bwd ps (keep (skip (skip (keep (skip done)))) , s<s z<s) = fst (snd (snd ps))
      bwd ps (keep (skip (skip (skip (keep done)))) , s<s z<s) = fst (snd (snd (snd ps)))
      bwd ps (keep (skip (skip (skip (skip t1001')))) , _) = ⊥-elim (noTh z<s t1001')
      bwd ps (skip (keep (keep (skip (skip done)))) , s<s z<s) = fst (snd (snd (snd (snd ps))))
      bwd ps (skip (keep (skip (keep (skip done)))) , s<s z<s) = fst (snd (snd (snd (snd (snd ps)))))
      bwd ps (skip (keep (skip (skip (keep done)))) , s<s z<s) = fst (snd (snd (snd (snd (snd (snd ps))))))
      bwd ps (skip (keep (skip (skip (skip t1002')))) , _) = ⊥-elim (noTh z<s t1002')
      bwd ps (skip (skip (keep (keep (skip done)))) , s<s z<s) = fst (snd (snd (snd (snd (snd (snd (snd ps)))))))
      bwd ps (skip (skip (keep (skip (keep done)))) , s<s z<s) = fst (snd (snd (snd (snd (snd (snd (snd (snd ps))))))))
      bwd ps (skip (skip (keep (skip (skip t1003')))) , _) = ⊥-elim (noTh z<s t1003')
      bwd ps (skip (skip (skip (keep (keep done)))) , s<s z<s) = snd (snd (snd (snd (snd (snd (snd (snd (snd ps))))))))
      bwd ps (skip (skip (skip (keep (skip t1004')))) , _) = ⊥-elim (noTh z<s t1004')
      bwd ps (skip (skip (skip (skip t1005'))) , _) = ⊥-elim (noTh (s<s z<s) t1005')
      lem : (Φ : (ρ : Fc 1 4 fzero) → B ρ) (ρ : Fc 1 4 fzero) → bwd (Φ (keep (keep (skip (skip (skip done)))) , s<s z<s) , Φ (keep (skip (keep (skip (skip done)))) , s<s z<s) , Φ (keep (skip (skip (keep (skip done)))) , s<s z<s) , Φ (keep (skip (skip (skip (keep done)))) , s<s z<s) , Φ (skip (keep (keep (skip (skip done)))) , s<s z<s) , Φ (skip (keep (skip (keep (skip done)))) , s<s z<s) , Φ (skip (keep (skip (skip (keep done)))) , s<s z<s) , Φ (skip (skip (keep (keep (skip done)))) , s<s z<s) , Φ (skip (skip (keep (skip (keep done)))) , s<s z<s) , Φ (skip (skip (skip (keep (keep done)))) , s<s z<s)) ρ ≡ Φ ρ
      lem Φ (keep (keep (skip (skip (skip done)))) , s<s z<s) = refl
      lem Φ (keep (skip (keep (skip (skip done)))) , s<s z<s) = refl
      lem Φ (keep (skip (skip (keep (skip done)))) , s<s z<s) = refl
      lem Φ (keep (skip (skip (skip (keep done)))) , s<s z<s) = refl
      lem Φ (keep (skip (skip (skip (skip t1001')))) , _) = ⊥-elim (noTh z<s t1001')
      lem Φ (skip (keep (keep (skip (skip done)))) , s<s z<s) = refl
      lem Φ (skip (keep (skip (keep (skip done)))) , s<s z<s) = refl
      lem Φ (skip (keep (skip (skip (keep done)))) , s<s z<s) = refl
      lem Φ (skip (keep (skip (skip (skip t1002')))) , _) = ⊥-elim (noTh z<s t1002')
      lem Φ (skip (skip (keep (keep (skip done)))) , s<s z<s) = refl
      lem Φ (skip (skip (keep (skip (keep done)))) , s<s z<s) = refl
      lem Φ (skip (skip (keep (skip (skip t1003')))) , _) = ⊥-elim (noTh z<s t1003')
      lem Φ (skip (skip (skip (keep (keep done)))) , s<s z<s) = refl
      lem Φ (skip (skip (skip (keep (skip t1004')))) , _) = ⊥-elim (noTh z<s t1004')
      lem Φ (skip (skip (skip (skip t1005'))) , _) = ⊥-elim (noTh (s<s z<s) t1005')

-- The faces of [4] of dimension 2.
module _ (B : Fc 2 4 fzero → Set) where

  enumF2 : ((ρ : Fc 2 4 fzero) → B ρ) ≃ (B (keep (keep (keep (skip (skip done)))) , s<s (s<s z<s)) × B (keep (keep (skip (keep (skip done)))) , s<s (s<s z<s)) × B (keep (keep (skip (skip (keep done)))) , s<s (s<s z<s)) × B (keep (skip (keep (keep (skip done)))) , s<s (s<s z<s)) × B (keep (skip (keep (skip (keep done)))) , s<s (s<s z<s)) × B (keep (skip (skip (keep (keep done)))) , s<s (s<s z<s)) × B (skip (keep (keep (keep (skip done)))) , s<s (s<s z<s)) × B (skip (keep (keep (skip (keep done)))) , s<s (s<s z<s)) × B (skip (keep (skip (keep (keep done)))) , s<s (s<s z<s)) × B (skip (skip (keep (keep (keep done)))) , s<s (s<s z<s)))
  enumF2 = (λ Φ → Φ (keep (keep (keep (skip (skip done)))) , s<s (s<s z<s)) , Φ (keep (keep (skip (keep (skip done)))) , s<s (s<s z<s)) , Φ (keep (keep (skip (skip (keep done)))) , s<s (s<s z<s)) , Φ (keep (skip (keep (keep (skip done)))) , s<s (s<s z<s)) , Φ (keep (skip (keep (skip (keep done)))) , s<s (s<s z<s)) , Φ (keep (skip (skip (keep (keep done)))) , s<s (s<s z<s)) , Φ (skip (keep (keep (keep (skip done)))) , s<s (s<s z<s)) , Φ (skip (keep (keep (skip (keep done)))) , s<s (s<s z<s)) , Φ (skip (keep (skip (keep (keep done)))) , s<s (s<s z<s)) , Φ (skip (skip (keep (keep (keep done)))) , s<s (s<s z<s))) , qinv→isEquiv bwd (λ Φ → funext λ ρ → lem Φ ρ) (λ _ → refl)
    where
      bwd : (B (keep (keep (keep (skip (skip done)))) , s<s (s<s z<s)) × B (keep (keep (skip (keep (skip done)))) , s<s (s<s z<s)) × B (keep (keep (skip (skip (keep done)))) , s<s (s<s z<s)) × B (keep (skip (keep (keep (skip done)))) , s<s (s<s z<s)) × B (keep (skip (keep (skip (keep done)))) , s<s (s<s z<s)) × B (keep (skip (skip (keep (keep done)))) , s<s (s<s z<s)) × B (skip (keep (keep (keep (skip done)))) , s<s (s<s z<s)) × B (skip (keep (keep (skip (keep done)))) , s<s (s<s z<s)) × B (skip (keep (skip (keep (keep done)))) , s<s (s<s z<s)) × B (skip (skip (keep (keep (keep done)))) , s<s (s<s z<s))) → (ρ : Fc 2 4 fzero) → B ρ
      bwd ps (keep (keep (keep (skip (skip done)))) , s<s (s<s z<s)) = fst ps
      bwd ps (keep (keep (skip (keep (skip done)))) , s<s (s<s z<s)) = fst (snd ps)
      bwd ps (keep (keep (skip (skip (keep done)))) , s<s (s<s z<s)) = fst (snd (snd ps))
      bwd ps (keep (keep (skip (skip (skip t1001')))) , _) = ⊥-elim (noTh z<s t1001')
      bwd ps (keep (skip (keep (keep (skip done)))) , s<s (s<s z<s)) = fst (snd (snd (snd ps)))
      bwd ps (keep (skip (keep (skip (keep done)))) , s<s (s<s z<s)) = fst (snd (snd (snd (snd ps))))
      bwd ps (keep (skip (keep (skip (skip t1002')))) , _) = ⊥-elim (noTh z<s t1002')
      bwd ps (keep (skip (skip (keep (keep done)))) , s<s (s<s z<s)) = fst (snd (snd (snd (snd (snd ps)))))
      bwd ps (keep (skip (skip (keep (skip t1003')))) , _) = ⊥-elim (noTh z<s t1003')
      bwd ps (keep (skip (skip (skip t1004'))) , _) = ⊥-elim (noTh (s<s z<s) t1004')
      bwd ps (skip (keep (keep (keep (skip done)))) , s<s (s<s z<s)) = fst (snd (snd (snd (snd (snd (snd ps))))))
      bwd ps (skip (keep (keep (skip (keep done)))) , s<s (s<s z<s)) = fst (snd (snd (snd (snd (snd (snd (snd ps)))))))
      bwd ps (skip (keep (keep (skip (skip t1005')))) , _) = ⊥-elim (noTh z<s t1005')
      bwd ps (skip (keep (skip (keep (keep done)))) , s<s (s<s z<s)) = fst (snd (snd (snd (snd (snd (snd (snd (snd ps))))))))
      bwd ps (skip (keep (skip (keep (skip t1006')))) , _) = ⊥-elim (noTh z<s t1006')
      bwd ps (skip (keep (skip (skip t1007'))) , _) = ⊥-elim (noTh (s<s z<s) t1007')
      bwd ps (skip (skip (keep (keep (keep done)))) , s<s (s<s z<s)) = snd (snd (snd (snd (snd (snd (snd (snd (snd ps))))))))
      bwd ps (skip (skip (keep (keep (skip t1008')))) , _) = ⊥-elim (noTh z<s t1008')
      bwd ps (skip (skip (keep (skip t1009'))) , _) = ⊥-elim (noTh (s<s z<s) t1009')
      bwd ps (skip (skip (skip t1010')) , _) = ⊥-elim (noTh (s<s (s<s z<s)) t1010')
      lem : (Φ : (ρ : Fc 2 4 fzero) → B ρ) (ρ : Fc 2 4 fzero) → bwd (Φ (keep (keep (keep (skip (skip done)))) , s<s (s<s z<s)) , Φ (keep (keep (skip (keep (skip done)))) , s<s (s<s z<s)) , Φ (keep (keep (skip (skip (keep done)))) , s<s (s<s z<s)) , Φ (keep (skip (keep (keep (skip done)))) , s<s (s<s z<s)) , Φ (keep (skip (keep (skip (keep done)))) , s<s (s<s z<s)) , Φ (keep (skip (skip (keep (keep done)))) , s<s (s<s z<s)) , Φ (skip (keep (keep (keep (skip done)))) , s<s (s<s z<s)) , Φ (skip (keep (keep (skip (keep done)))) , s<s (s<s z<s)) , Φ (skip (keep (skip (keep (keep done)))) , s<s (s<s z<s)) , Φ (skip (skip (keep (keep (keep done)))) , s<s (s<s z<s))) ρ ≡ Φ ρ
      lem Φ (keep (keep (keep (skip (skip done)))) , s<s (s<s z<s)) = refl
      lem Φ (keep (keep (skip (keep (skip done)))) , s<s (s<s z<s)) = refl
      lem Φ (keep (keep (skip (skip (keep done)))) , s<s (s<s z<s)) = refl
      lem Φ (keep (keep (skip (skip (skip t1001')))) , _) = ⊥-elim (noTh z<s t1001')
      lem Φ (keep (skip (keep (keep (skip done)))) , s<s (s<s z<s)) = refl
      lem Φ (keep (skip (keep (skip (keep done)))) , s<s (s<s z<s)) = refl
      lem Φ (keep (skip (keep (skip (skip t1002')))) , _) = ⊥-elim (noTh z<s t1002')
      lem Φ (keep (skip (skip (keep (keep done)))) , s<s (s<s z<s)) = refl
      lem Φ (keep (skip (skip (keep (skip t1003')))) , _) = ⊥-elim (noTh z<s t1003')
      lem Φ (keep (skip (skip (skip t1004'))) , _) = ⊥-elim (noTh (s<s z<s) t1004')
      lem Φ (skip (keep (keep (keep (skip done)))) , s<s (s<s z<s)) = refl
      lem Φ (skip (keep (keep (skip (keep done)))) , s<s (s<s z<s)) = refl
      lem Φ (skip (keep (keep (skip (skip t1005')))) , _) = ⊥-elim (noTh z<s t1005')
      lem Φ (skip (keep (skip (keep (keep done)))) , s<s (s<s z<s)) = refl
      lem Φ (skip (keep (skip (keep (skip t1006')))) , _) = ⊥-elim (noTh z<s t1006')
      lem Φ (skip (keep (skip (skip t1007'))) , _) = ⊥-elim (noTh (s<s z<s) t1007')
      lem Φ (skip (skip (keep (keep (keep done)))) , s<s (s<s z<s)) = refl
      lem Φ (skip (skip (keep (keep (skip t1008')))) , _) = ⊥-elim (noTh z<s t1008')
      lem Φ (skip (skip (keep (skip t1009'))) , _) = ⊥-elim (noTh (s<s z<s) t1009')
      lem Φ (skip (skip (skip t1010')) , _) = ⊥-elim (noTh (s<s (s<s z<s)) t1010')

-- The faces of [4] of dimension 3.
module _ (B : Fc 3 4 fzero → Set) where

  enumF3 : ((ρ : Fc 3 4 fzero) → B ρ) ≃ (B (keep (keep (keep (keep (skip done)))) , s<s (s<s (s<s z<s))) × B (keep (keep (keep (skip (keep done)))) , s<s (s<s (s<s z<s))) × B (keep (keep (skip (keep (keep done)))) , s<s (s<s (s<s z<s))) × B (keep (skip (keep (keep (keep done)))) , s<s (s<s (s<s z<s))) × B (skip (keep (keep (keep (keep done)))) , s<s (s<s (s<s z<s))))
  enumF3 = (λ Φ → Φ (keep (keep (keep (keep (skip done)))) , s<s (s<s (s<s z<s))) , Φ (keep (keep (keep (skip (keep done)))) , s<s (s<s (s<s z<s))) , Φ (keep (keep (skip (keep (keep done)))) , s<s (s<s (s<s z<s))) , Φ (keep (skip (keep (keep (keep done)))) , s<s (s<s (s<s z<s))) , Φ (skip (keep (keep (keep (keep done)))) , s<s (s<s (s<s z<s)))) , qinv→isEquiv bwd (λ Φ → funext λ ρ → lem Φ ρ) (λ _ → refl)
    where
      bwd : (B (keep (keep (keep (keep (skip done)))) , s<s (s<s (s<s z<s))) × B (keep (keep (keep (skip (keep done)))) , s<s (s<s (s<s z<s))) × B (keep (keep (skip (keep (keep done)))) , s<s (s<s (s<s z<s))) × B (keep (skip (keep (keep (keep done)))) , s<s (s<s (s<s z<s))) × B (skip (keep (keep (keep (keep done)))) , s<s (s<s (s<s z<s)))) → (ρ : Fc 3 4 fzero) → B ρ
      bwd ps (keep (keep (keep (keep (skip done)))) , s<s (s<s (s<s z<s))) = fst ps
      bwd ps (keep (keep (keep (skip (keep done)))) , s<s (s<s (s<s z<s))) = fst (snd ps)
      bwd ps (keep (keep (keep (skip (skip t1001')))) , _) = ⊥-elim (noTh z<s t1001')
      bwd ps (keep (keep (skip (keep (keep done)))) , s<s (s<s (s<s z<s))) = fst (snd (snd ps))
      bwd ps (keep (keep (skip (keep (skip t1002')))) , _) = ⊥-elim (noTh z<s t1002')
      bwd ps (keep (keep (skip (skip t1003'))) , _) = ⊥-elim (noTh (s<s z<s) t1003')
      bwd ps (keep (skip (keep (keep (keep done)))) , s<s (s<s (s<s z<s))) = fst (snd (snd (snd ps)))
      bwd ps (keep (skip (keep (keep (skip t1004')))) , _) = ⊥-elim (noTh z<s t1004')
      bwd ps (keep (skip (keep (skip t1005'))) , _) = ⊥-elim (noTh (s<s z<s) t1005')
      bwd ps (keep (skip (skip t1006')) , _) = ⊥-elim (noTh (s<s (s<s z<s)) t1006')
      bwd ps (skip (keep (keep (keep (keep done)))) , s<s (s<s (s<s z<s))) = snd (snd (snd (snd ps)))
      bwd ps (skip (keep (keep (keep (skip t1007')))) , _) = ⊥-elim (noTh z<s t1007')
      bwd ps (skip (keep (keep (skip t1008'))) , _) = ⊥-elim (noTh (s<s z<s) t1008')
      bwd ps (skip (keep (skip t1009')) , _) = ⊥-elim (noTh (s<s (s<s z<s)) t1009')
      bwd ps (skip (skip t1010') , _) = ⊥-elim (noTh (s<s (s<s (s<s z<s))) t1010')
      lem : (Φ : (ρ : Fc 3 4 fzero) → B ρ) (ρ : Fc 3 4 fzero) → bwd (Φ (keep (keep (keep (keep (skip done)))) , s<s (s<s (s<s z<s))) , Φ (keep (keep (keep (skip (keep done)))) , s<s (s<s (s<s z<s))) , Φ (keep (keep (skip (keep (keep done)))) , s<s (s<s (s<s z<s))) , Φ (keep (skip (keep (keep (keep done)))) , s<s (s<s (s<s z<s))) , Φ (skip (keep (keep (keep (keep done)))) , s<s (s<s (s<s z<s)))) ρ ≡ Φ ρ
      lem Φ (keep (keep (keep (keep (skip done)))) , s<s (s<s (s<s z<s))) = refl
      lem Φ (keep (keep (keep (skip (keep done)))) , s<s (s<s (s<s z<s))) = refl
      lem Φ (keep (keep (keep (skip (skip t1001')))) , _) = ⊥-elim (noTh z<s t1001')
      lem Φ (keep (keep (skip (keep (keep done)))) , s<s (s<s (s<s z<s))) = refl
      lem Φ (keep (keep (skip (keep (skip t1002')))) , _) = ⊥-elim (noTh z<s t1002')
      lem Φ (keep (keep (skip (skip t1003'))) , _) = ⊥-elim (noTh (s<s z<s) t1003')
      lem Φ (keep (skip (keep (keep (keep done)))) , s<s (s<s (s<s z<s))) = refl
      lem Φ (keep (skip (keep (keep (skip t1004')))) , _) = ⊥-elim (noTh z<s t1004')
      lem Φ (keep (skip (keep (skip t1005'))) , _) = ⊥-elim (noTh (s<s z<s) t1005')
      lem Φ (keep (skip (skip t1006')) , _) = ⊥-elim (noTh (s<s (s<s z<s)) t1006')
      lem Φ (skip (keep (keep (keep (keep done)))) , s<s (s<s (s<s z<s))) = refl
      lem Φ (skip (keep (keep (keep (skip t1007')))) , _) = ⊥-elim (noTh z<s t1007')
      lem Φ (skip (keep (keep (skip t1008'))) , _) = ⊥-elim (noTh (s<s z<s) t1008')
      lem Φ (skip (keep (skip t1009')) , _) = ⊥-elim (noTh (s<s (s<s z<s)) t1009')
      lem Φ (skip (skip t1010') , _) = ⊥-elim (noTh (s<s (s<s (s<s z<s))) t1010')

-- The labels of the vertices of [4].
module _ (B : (b : Ob 0) → Fc 0 4 b → Set) where

  enumV0 : ((b : Ob 0) (h : Fc 0 4 b) → B b h) ≃ (B fzero (keep (skip (skip (skip (skip done)))) , z<s) × B fzero (skip (keep (skip (skip (skip done)))) , z<s) × B fzero (skip (skip (keep (skip (skip done)))) , z<s) × B fzero (skip (skip (skip (keep (skip done)))) , z<s) × B fzero (skip (skip (skip (skip (keep done)))) , z<s))
  enumV0 = (λ Φ → Φ fzero (keep (skip (skip (skip (skip done)))) , z<s) , Φ fzero (skip (keep (skip (skip (skip done)))) , z<s) , Φ fzero (skip (skip (keep (skip (skip done)))) , z<s) , Φ fzero (skip (skip (skip (keep (skip done)))) , z<s) , Φ fzero (skip (skip (skip (skip (keep done)))) , z<s)) , qinv→isEquiv bwd (λ Φ → funext λ b → funext λ h → lem Φ b h) (λ _ → refl)
    where
      bwd : (B fzero (keep (skip (skip (skip (skip done)))) , z<s) × B fzero (skip (keep (skip (skip (skip done)))) , z<s) × B fzero (skip (skip (keep (skip (skip done)))) , z<s) × B fzero (skip (skip (skip (keep (skip done)))) , z<s) × B fzero (skip (skip (skip (skip (keep done)))) , z<s)) → (b : Ob 0) (h : Fc 0 4 b) → B b h
      bwd ps fzero (keep (skip (skip (skip (skip done)))) , z<s) = fst ps
      bwd ps fzero (skip (keep (skip (skip (skip done)))) , z<s) = fst (snd ps)
      bwd ps fzero (skip (skip (keep (skip (skip done)))) , z<s) = fst (snd (snd ps))
      bwd ps fzero (skip (skip (skip (keep (skip done)))) , z<s) = fst (snd (snd (snd ps)))
      bwd ps fzero (skip (skip (skip (skip (keep done)))) , z<s) = snd (snd (snd (snd ps)))
      bwd ps fzero (skip (skip (skip (skip (skip t2001')))) , _) = ⊥-elim (noTh z<s t2001')
      bwd ps (fsuc ()) h
      lem : (Φ : (b : Ob 0) (h : Fc 0 4 b) → B b h) (b : Ob 0) (h : Fc 0 4 b) → bwd (Φ fzero (keep (skip (skip (skip (skip done)))) , z<s) , Φ fzero (skip (keep (skip (skip (skip done)))) , z<s) , Φ fzero (skip (skip (keep (skip (skip done)))) , z<s) , Φ fzero (skip (skip (skip (keep (skip done)))) , z<s) , Φ fzero (skip (skip (skip (skip (keep done)))) , z<s)) b h ≡ Φ b h
      lem Φ fzero (keep (skip (skip (skip (skip done)))) , z<s) = refl
      lem Φ fzero (skip (keep (skip (skip (skip done)))) , z<s) = refl
      lem Φ fzero (skip (skip (keep (skip (skip done)))) , z<s) = refl
      lem Φ fzero (skip (skip (skip (keep (skip done)))) , z<s) = refl
      lem Φ fzero (skip (skip (skip (skip (keep done)))) , z<s) = refl
      lem Φ fzero (skip (skip (skip (skip (skip t2001')))) , _) = ⊥-elim (noTh z<s t2001')
      lem Φ (fsuc ()) h

-- Laws and squares in degree 0 (none).
module _ (B : (b b' : Ob 0) → Hm 0 b b' → Fc 0 4 b → Set) where

  vac0L : ((b b' : Ob 0) (g : Hm 0 b b') (f : Fc 0 4 b) → B b b' g f) ≃ (⊤)
  vac0L = (λ _ → tt) , qinv→isEquiv bwd (λ Φ → funext λ b → funext λ b' → funext λ g → funext λ f → lem Φ b b' g f) (λ _ → refl)
    where
      bwd : (⊤) → (b b' : Ob 0) (g : Hm 0 b b') (f : Fc 0 4 b) → B b b' g f
      bwd ps fzero fzero (_ , ()) f
      bwd ps fzero (fsuc ()) g f
      bwd ps (fsuc ()) b' g f
      lem : (Φ : (b b' : Ob 0) (g : Hm 0 b b') (f : Fc 0 4 b) → B b b' g f) (b b' : Ob 0) (g : Hm 0 b b') (f : Fc 0 4 b) → bwd tt b b' g f ≡ Φ b b' g f
      lem Φ fzero fzero (_ , ()) f
      lem Φ fzero (fsuc ()) g f
      lem Φ (fsuc ()) b' g f

module _ (B : (a b d : Ob 0) → Hm 0 b d → Hm 0 a b → Fc 0 4 a → Set) where

  vac0Q : ((a b d : Ob 0) (g : Hm 0 b d) (f : Hm 0 a b) (h : Fc 0 4 a) → B a b d g f h) ≃ (⊤)
  vac0Q = (λ _ → tt) , qinv→isEquiv bwd (λ Φ → funext λ a → funext λ b → funext λ d → funext λ g → funext λ f → funext λ h → lem Φ a b d g f h) (λ _ → refl)
    where
      bwd : (⊤) → (a b d : Ob 0) (g : Hm 0 b d) (f : Hm 0 a b) (h : Fc 0 4 a) → B a b d g f h
      bwd ps fzero fzero fzero (_ , ()) f h
      bwd ps fzero fzero (fsuc ()) g f h
      bwd ps fzero (fsuc ()) d g f h
      bwd ps (fsuc ()) b d g f h
      lem : (Φ : (a b d : Ob 0) (g : Hm 0 b d) (f : Hm 0 a b) (h : Fc 0 4 a) → B a b d g f h) (a b d : Ob 0) (g : Hm 0 b d) (f : Hm 0 a b) (h : Fc 0 4 a) → bwd tt a b d g f h ≡ Φ a b d g f h
      lem Φ fzero fzero fzero (_ , ()) f h
      lem Φ fzero fzero (fsuc ()) g f h
      lem Φ fzero (fsuc ()) d g f h
      lem Φ (fsuc ()) b d g f h

module _ (B : (b d : Ob 0) → Hm 0 b d → Hm 1 fzero (fsuc b) → Set) where

  vac0S : ((b d : Ob 0) (g : Hm 0 b d) (f : Hm 1 fzero (fsuc b)) → B b d g f) ≃ (⊤)
  vac0S = (λ _ → tt) , qinv→isEquiv bwd (λ Φ → funext λ b → funext λ d → funext λ g → funext λ f → lem Φ b d g f) (λ _ → refl)
    where
      bwd : (⊤) → (b d : Ob 0) (g : Hm 0 b d) (f : Hm 1 fzero (fsuc b)) → B b d g f
      bwd ps fzero fzero (_ , ()) f
      bwd ps fzero (fsuc ()) g f
      bwd ps (fsuc ()) d g f
      lem : (Φ : (b d : Ob 0) (g : Hm 0 b d) (f : Hm 1 fzero (fsuc b)) → B b d g f) (b d : Ob 0) (g : Hm 0 b d) (f : Hm 1 fzero (fsuc b)) → bwd tt b d g f ≡ Φ b d g f
      lem Φ fzero fzero (_ , ()) f
      lem Φ fzero (fsuc ()) g f
      lem Φ (fsuc ()) d g f

-- The faces of an edge.
module _ (B : (b : Ob 0) → Hm 1 fzero (fsuc b) → Set) where

  enumM0 : ((b : Ob 0) (g : Hm 1 fzero (fsuc b)) → B b g) ≃ (B fzero (keep (skip done) , z<s) × B fzero (skip (keep done) , z<s))
  enumM0 = (λ Φ → Φ fzero (keep (skip done) , z<s) , Φ fzero (skip (keep done) , z<s)) , qinv→isEquiv bwd (λ Φ → funext λ b → funext λ g → lem Φ b g) (λ _ → refl)
    where
      bwd : (B fzero (keep (skip done) , z<s) × B fzero (skip (keep done) , z<s)) → (b : Ob 0) (g : Hm 1 fzero (fsuc b)) → B b g
      bwd ps fzero (keep (skip done) , z<s) = fst ps
      bwd ps fzero (skip (keep done) , z<s) = snd ps
      bwd ps fzero (skip (skip t2001') , _) = ⊥-elim (noTh z<s t2001')
      bwd ps (fsuc ()) g
      lem : (Φ : (b : Ob 0) (g : Hm 1 fzero (fsuc b)) → B b g) (b : Ob 0) (g : Hm 1 fzero (fsuc b)) → bwd (Φ fzero (keep (skip done) , z<s) , Φ fzero (skip (keep done) , z<s)) b g ≡ Φ b g
      lem Φ fzero (keep (skip done) , z<s) = refl
      lem Φ fzero (skip (keep done) , z<s) = refl
      lem Φ fzero (skip (skip t2001') , _) = ⊥-elim (noTh z<s t2001')
      lem Φ (fsuc ()) g

-- The faces of a triangle, and its flags (in the order of
-- Degree3.FaceLemmas.TriData).
module _ (B : (b : Ob 1) → Hm 2 fzero (fsuc b) → Set) where

  enumM1 : ((b : Ob 1) (g : Hm 2 fzero (fsuc b)) → B b g) ≃ (B (fsuc fzero) (keep (skip (skip done)) , z<s) × B (fsuc fzero) (skip (keep (skip done)) , z<s) × B (fsuc fzero) (skip (skip (keep done)) , z<s) × B fzero (keep (keep (skip done)) , s<s z<s) × B fzero (skip (keep (keep done)) , s<s z<s) × B fzero (keep (skip (keep done)) , s<s z<s))
  enumM1 = (λ Φ → Φ (fsuc fzero) (keep (skip (skip done)) , z<s) , Φ (fsuc fzero) (skip (keep (skip done)) , z<s) , Φ (fsuc fzero) (skip (skip (keep done)) , z<s) , Φ fzero (keep (keep (skip done)) , s<s z<s) , Φ fzero (skip (keep (keep done)) , s<s z<s) , Φ fzero (keep (skip (keep done)) , s<s z<s)) , qinv→isEquiv bwd (λ Φ → funext λ b → funext λ g → lem Φ b g) (λ _ → refl)
    where
      bwd : (B (fsuc fzero) (keep (skip (skip done)) , z<s) × B (fsuc fzero) (skip (keep (skip done)) , z<s) × B (fsuc fzero) (skip (skip (keep done)) , z<s) × B fzero (keep (keep (skip done)) , s<s z<s) × B fzero (skip (keep (keep done)) , s<s z<s) × B fzero (keep (skip (keep done)) , s<s z<s)) → (b : Ob 1) (g : Hm 2 fzero (fsuc b)) → B b g
      bwd ps fzero (keep (keep (skip done)) , s<s z<s) = fst (snd (snd (snd ps)))
      bwd ps fzero (keep (skip (keep done)) , s<s z<s) = snd (snd (snd (snd (snd ps))))
      bwd ps fzero (keep (skip (skip t2001')) , _) = ⊥-elim (noTh z<s t2001')
      bwd ps fzero (skip (keep (keep done)) , s<s z<s) = fst (snd (snd (snd (snd ps))))
      bwd ps fzero (skip (keep (skip t2002')) , _) = ⊥-elim (noTh z<s t2002')
      bwd ps fzero (skip (skip t2003') , _) = ⊥-elim (noTh (s<s z<s) t2003')
      bwd ps (fsuc fzero) (keep (skip (skip done)) , z<s) = fst ps
      bwd ps (fsuc fzero) (skip (keep (skip done)) , z<s) = fst (snd ps)
      bwd ps (fsuc fzero) (skip (skip (keep done)) , z<s) = fst (snd (snd ps))
      bwd ps (fsuc fzero) (skip (skip (skip t2001')) , _) = ⊥-elim (noTh z<s t2001')
      bwd ps (fsuc (fsuc ())) g
      lem : (Φ : (b : Ob 1) (g : Hm 2 fzero (fsuc b)) → B b g) (b : Ob 1) (g : Hm 2 fzero (fsuc b)) → bwd (Φ (fsuc fzero) (keep (skip (skip done)) , z<s) , Φ (fsuc fzero) (skip (keep (skip done)) , z<s) , Φ (fsuc fzero) (skip (skip (keep done)) , z<s) , Φ fzero (keep (keep (skip done)) , s<s z<s) , Φ fzero (skip (keep (keep done)) , s<s z<s) , Φ fzero (keep (skip (keep done)) , s<s z<s)) b g ≡ Φ b g
      lem Φ fzero (keep (keep (skip done)) , s<s z<s) = refl
      lem Φ fzero (keep (skip (keep done)) , s<s z<s) = refl
      lem Φ fzero (keep (skip (skip t2001')) , _) = ⊥-elim (noTh z<s t2001')
      lem Φ fzero (skip (keep (keep done)) , s<s z<s) = refl
      lem Φ fzero (skip (keep (skip t2002')) , _) = ⊥-elim (noTh z<s t2002')
      lem Φ fzero (skip (skip t2003') , _) = ⊥-elim (noTh (s<s z<s) t2003')
      lem Φ (fsuc fzero) (keep (skip (skip done)) , z<s) = refl
      lem Φ (fsuc fzero) (skip (keep (skip done)) , z<s) = refl
      lem Φ (fsuc fzero) (skip (skip (keep done)) , z<s) = refl
      lem Φ (fsuc fzero) (skip (skip (skip t2001')) , _) = ⊥-elim (noTh z<s t2001')
      lem Φ (fsuc (fsuc ())) g

module _ (B : (b d : Ob 1) → Hm 1 b d → Hm 2 fzero (fsuc b) → Set) where

  enumS1 : ((b d : Ob 1) (g : Hm 1 b d) (f : Hm 2 fzero (fsuc b)) → B b d g f) ≃ (B fzero (fsuc fzero) (keep (skip done) , z<s) (keep (keep (skip done)) , s<s z<s) × B fzero (fsuc fzero) (skip (keep done) , z<s) (keep (keep (skip done)) , s<s z<s) × B fzero (fsuc fzero) (keep (skip done) , z<s) (skip (keep (keep done)) , s<s z<s) × B fzero (fsuc fzero) (skip (keep done) , z<s) (skip (keep (keep done)) , s<s z<s) × B fzero (fsuc fzero) (keep (skip done) , z<s) (keep (skip (keep done)) , s<s z<s) × B fzero (fsuc fzero) (skip (keep done) , z<s) (keep (skip (keep done)) , s<s z<s))
  enumS1 = (λ Φ → Φ fzero (fsuc fzero) (keep (skip done) , z<s) (keep (keep (skip done)) , s<s z<s) , Φ fzero (fsuc fzero) (skip (keep done) , z<s) (keep (keep (skip done)) , s<s z<s) , Φ fzero (fsuc fzero) (keep (skip done) , z<s) (skip (keep (keep done)) , s<s z<s) , Φ fzero (fsuc fzero) (skip (keep done) , z<s) (skip (keep (keep done)) , s<s z<s) , Φ fzero (fsuc fzero) (keep (skip done) , z<s) (keep (skip (keep done)) , s<s z<s) , Φ fzero (fsuc fzero) (skip (keep done) , z<s) (keep (skip (keep done)) , s<s z<s)) , qinv→isEquiv bwd (λ Φ → funext λ b → funext λ d → funext λ g → funext λ f → lem Φ b d g f) (λ _ → refl)
    where
      bwd : (B fzero (fsuc fzero) (keep (skip done) , z<s) (keep (keep (skip done)) , s<s z<s) × B fzero (fsuc fzero) (skip (keep done) , z<s) (keep (keep (skip done)) , s<s z<s) × B fzero (fsuc fzero) (keep (skip done) , z<s) (skip (keep (keep done)) , s<s z<s) × B fzero (fsuc fzero) (skip (keep done) , z<s) (skip (keep (keep done)) , s<s z<s) × B fzero (fsuc fzero) (keep (skip done) , z<s) (keep (skip (keep done)) , s<s z<s) × B fzero (fsuc fzero) (skip (keep done) , z<s) (keep (skip (keep done)) , s<s z<s)) → (b d : Ob 1) (g : Hm 1 b d) (f : Hm 2 fzero (fsuc b)) → B b d g f
      bwd ps fzero fzero (_ , s<s ()) f
      bwd ps fzero (fsuc fzero) (keep (skip done) , z<s) (keep (keep (skip done)) , s<s z<s) = fst ps
      bwd ps fzero (fsuc fzero) (keep (skip done) , z<s) (keep (skip (keep done)) , s<s z<s) = fst (snd (snd (snd (snd ps))))
      bwd ps fzero (fsuc fzero) (keep (skip done) , z<s) (keep (skip (skip t4001')) , _) = ⊥-elim (noTh z<s t4001')
      bwd ps fzero (fsuc fzero) (keep (skip done) , z<s) (skip (keep (keep done)) , s<s z<s) = fst (snd (snd ps))
      bwd ps fzero (fsuc fzero) (keep (skip done) , z<s) (skip (keep (skip t4002')) , _) = ⊥-elim (noTh z<s t4002')
      bwd ps fzero (fsuc fzero) (keep (skip done) , z<s) (skip (skip t4003') , _) = ⊥-elim (noTh (s<s z<s) t4003')
      bwd ps fzero (fsuc fzero) (skip (keep done) , z<s) (keep (keep (skip done)) , s<s z<s) = fst (snd ps)
      bwd ps fzero (fsuc fzero) (skip (keep done) , z<s) (keep (skip (keep done)) , s<s z<s) = snd (snd (snd (snd (snd ps))))
      bwd ps fzero (fsuc fzero) (skip (keep done) , z<s) (keep (skip (skip t4001')) , _) = ⊥-elim (noTh z<s t4001')
      bwd ps fzero (fsuc fzero) (skip (keep done) , z<s) (skip (keep (keep done)) , s<s z<s) = fst (snd (snd (snd ps)))
      bwd ps fzero (fsuc fzero) (skip (keep done) , z<s) (skip (keep (skip t4002')) , _) = ⊥-elim (noTh z<s t4002')
      bwd ps fzero (fsuc fzero) (skip (keep done) , z<s) (skip (skip t4003') , _) = ⊥-elim (noTh (s<s z<s) t4003')
      bwd ps fzero (fsuc fzero) (skip (skip t3001') , _) f = ⊥-elim (noTh z<s t3001')
      bwd ps fzero (fsuc (fsuc ())) g f
      bwd ps (fsuc fzero) fzero (_ , ()) f
      bwd ps (fsuc fzero) (fsuc fzero) (_ , ()) f
      bwd ps (fsuc fzero) (fsuc (fsuc ())) g f
      bwd ps (fsuc (fsuc ())) d g f
      lem : (Φ : (b d : Ob 1) (g : Hm 1 b d) (f : Hm 2 fzero (fsuc b)) → B b d g f) (b d : Ob 1) (g : Hm 1 b d) (f : Hm 2 fzero (fsuc b)) → bwd (Φ fzero (fsuc fzero) (keep (skip done) , z<s) (keep (keep (skip done)) , s<s z<s) , Φ fzero (fsuc fzero) (skip (keep done) , z<s) (keep (keep (skip done)) , s<s z<s) , Φ fzero (fsuc fzero) (keep (skip done) , z<s) (skip (keep (keep done)) , s<s z<s) , Φ fzero (fsuc fzero) (skip (keep done) , z<s) (skip (keep (keep done)) , s<s z<s) , Φ fzero (fsuc fzero) (keep (skip done) , z<s) (keep (skip (keep done)) , s<s z<s) , Φ fzero (fsuc fzero) (skip (keep done) , z<s) (keep (skip (keep done)) , s<s z<s)) b d g f ≡ Φ b d g f
      lem Φ fzero fzero (_ , s<s ()) f
      lem Φ fzero (fsuc fzero) (keep (skip done) , z<s) (keep (keep (skip done)) , s<s z<s) = refl
      lem Φ fzero (fsuc fzero) (keep (skip done) , z<s) (keep (skip (keep done)) , s<s z<s) = refl
      lem Φ fzero (fsuc fzero) (keep (skip done) , z<s) (keep (skip (skip t4001')) , _) = ⊥-elim (noTh z<s t4001')
      lem Φ fzero (fsuc fzero) (keep (skip done) , z<s) (skip (keep (keep done)) , s<s z<s) = refl
      lem Φ fzero (fsuc fzero) (keep (skip done) , z<s) (skip (keep (skip t4002')) , _) = ⊥-elim (noTh z<s t4002')
      lem Φ fzero (fsuc fzero) (keep (skip done) , z<s) (skip (skip t4003') , _) = ⊥-elim (noTh (s<s z<s) t4003')
      lem Φ fzero (fsuc fzero) (skip (keep done) , z<s) (keep (keep (skip done)) , s<s z<s) = refl
      lem Φ fzero (fsuc fzero) (skip (keep done) , z<s) (keep (skip (keep done)) , s<s z<s) = refl
      lem Φ fzero (fsuc fzero) (skip (keep done) , z<s) (keep (skip (skip t4001')) , _) = ⊥-elim (noTh z<s t4001')
      lem Φ fzero (fsuc fzero) (skip (keep done) , z<s) (skip (keep (keep done)) , s<s z<s) = refl
      lem Φ fzero (fsuc fzero) (skip (keep done) , z<s) (skip (keep (skip t4002')) , _) = ⊥-elim (noTh z<s t4002')
      lem Φ fzero (fsuc fzero) (skip (keep done) , z<s) (skip (skip t4003') , _) = ⊥-elim (noTh (s<s z<s) t4003')
      lem Φ fzero (fsuc fzero) (skip (skip t3001') , _) f = ⊥-elim (noTh z<s t3001')
      lem Φ fzero (fsuc (fsuc ())) g f
      lem Φ (fsuc fzero) fzero (_ , ()) f
      lem Φ (fsuc fzero) (fsuc fzero) (_ , ()) f
      lem Φ (fsuc fzero) (fsuc (fsuc ())) g f
      lem Φ (fsuc (fsuc ())) d g f

-- The faces of a tetrahedron, its laws and its flags (in the order of
-- Degree3.Cones).
module _ (B : (b : Ob 2) → Hm 3 fzero (fsuc b) → Set) where

  enumM2 : ((b : Ob 2) (g : Hm 3 fzero (fsuc b)) → B b g) ≃ (B (fsuc (fsuc fzero)) (keep (skip (skip (skip done))) , z<s) × B (fsuc (fsuc fzero)) (skip (keep (skip (skip done))) , z<s) × B (fsuc (fsuc fzero)) (skip (skip (keep (skip done))) , z<s) × B (fsuc (fsuc fzero)) (skip (skip (skip (keep done))) , z<s) × B (fsuc fzero) (keep (keep (skip (skip done))) , s<s z<s) × B (fsuc fzero) (keep (skip (keep (skip done))) , s<s z<s) × B (fsuc fzero) (keep (skip (skip (keep done))) , s<s z<s) × B (fsuc fzero) (skip (keep (keep (skip done))) , s<s z<s) × B (fsuc fzero) (skip (keep (skip (keep done))) , s<s z<s) × B (fsuc fzero) (skip (skip (keep (keep done))) , s<s z<s) × B fzero (keep (keep (keep (skip done))) , s<s (s<s z<s)) × B fzero (keep (keep (skip (keep done))) , s<s (s<s z<s)) × B fzero (keep (skip (keep (keep done))) , s<s (s<s z<s)) × B fzero (skip (keep (keep (keep done))) , s<s (s<s z<s)))
  enumM2 = (λ Φ → Φ (fsuc (fsuc fzero)) (keep (skip (skip (skip done))) , z<s) , Φ (fsuc (fsuc fzero)) (skip (keep (skip (skip done))) , z<s) , Φ (fsuc (fsuc fzero)) (skip (skip (keep (skip done))) , z<s) , Φ (fsuc (fsuc fzero)) (skip (skip (skip (keep done))) , z<s) , Φ (fsuc fzero) (keep (keep (skip (skip done))) , s<s z<s) , Φ (fsuc fzero) (keep (skip (keep (skip done))) , s<s z<s) , Φ (fsuc fzero) (keep (skip (skip (keep done))) , s<s z<s) , Φ (fsuc fzero) (skip (keep (keep (skip done))) , s<s z<s) , Φ (fsuc fzero) (skip (keep (skip (keep done))) , s<s z<s) , Φ (fsuc fzero) (skip (skip (keep (keep done))) , s<s z<s) , Φ fzero (keep (keep (keep (skip done))) , s<s (s<s z<s)) , Φ fzero (keep (keep (skip (keep done))) , s<s (s<s z<s)) , Φ fzero (keep (skip (keep (keep done))) , s<s (s<s z<s)) , Φ fzero (skip (keep (keep (keep done))) , s<s (s<s z<s))) , qinv→isEquiv bwd (λ Φ → funext λ b → funext λ g → lem Φ b g) (λ _ → refl)
    where
      bwd : (B (fsuc (fsuc fzero)) (keep (skip (skip (skip done))) , z<s) × B (fsuc (fsuc fzero)) (skip (keep (skip (skip done))) , z<s) × B (fsuc (fsuc fzero)) (skip (skip (keep (skip done))) , z<s) × B (fsuc (fsuc fzero)) (skip (skip (skip (keep done))) , z<s) × B (fsuc fzero) (keep (keep (skip (skip done))) , s<s z<s) × B (fsuc fzero) (keep (skip (keep (skip done))) , s<s z<s) × B (fsuc fzero) (keep (skip (skip (keep done))) , s<s z<s) × B (fsuc fzero) (skip (keep (keep (skip done))) , s<s z<s) × B (fsuc fzero) (skip (keep (skip (keep done))) , s<s z<s) × B (fsuc fzero) (skip (skip (keep (keep done))) , s<s z<s) × B fzero (keep (keep (keep (skip done))) , s<s (s<s z<s)) × B fzero (keep (keep (skip (keep done))) , s<s (s<s z<s)) × B fzero (keep (skip (keep (keep done))) , s<s (s<s z<s)) × B fzero (skip (keep (keep (keep done))) , s<s (s<s z<s))) → (b : Ob 2) (g : Hm 3 fzero (fsuc b)) → B b g
      bwd ps fzero (keep (keep (keep (skip done))) , s<s (s<s z<s)) = fst (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd ps))))))))))
      bwd ps fzero (keep (keep (skip (keep done))) , s<s (s<s z<s)) = fst (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd ps)))))))))))
      bwd ps fzero (keep (keep (skip (skip t2001'))) , _) = ⊥-elim (noTh z<s t2001')
      bwd ps fzero (keep (skip (keep (keep done))) , s<s (s<s z<s)) = fst (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd ps))))))))))))
      bwd ps fzero (keep (skip (keep (skip t2002'))) , _) = ⊥-elim (noTh z<s t2002')
      bwd ps fzero (keep (skip (skip t2003')) , _) = ⊥-elim (noTh (s<s z<s) t2003')
      bwd ps fzero (skip (keep (keep (keep done))) , s<s (s<s z<s)) = snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd ps))))))))))))
      bwd ps fzero (skip (keep (keep (skip t2004'))) , _) = ⊥-elim (noTh z<s t2004')
      bwd ps fzero (skip (keep (skip t2005')) , _) = ⊥-elim (noTh (s<s z<s) t2005')
      bwd ps fzero (skip (skip t2006') , _) = ⊥-elim (noTh (s<s (s<s z<s)) t2006')
      bwd ps (fsuc fzero) (keep (keep (skip (skip done))) , s<s z<s) = fst (snd (snd (snd (snd ps))))
      bwd ps (fsuc fzero) (keep (skip (keep (skip done))) , s<s z<s) = fst (snd (snd (snd (snd (snd ps)))))
      bwd ps (fsuc fzero) (keep (skip (skip (keep done))) , s<s z<s) = fst (snd (snd (snd (snd (snd (snd ps))))))
      bwd ps (fsuc fzero) (keep (skip (skip (skip t2001'))) , _) = ⊥-elim (noTh z<s t2001')
      bwd ps (fsuc fzero) (skip (keep (keep (skip done))) , s<s z<s) = fst (snd (snd (snd (snd (snd (snd (snd ps)))))))
      bwd ps (fsuc fzero) (skip (keep (skip (keep done))) , s<s z<s) = fst (snd (snd (snd (snd (snd (snd (snd (snd ps))))))))
      bwd ps (fsuc fzero) (skip (keep (skip (skip t2002'))) , _) = ⊥-elim (noTh z<s t2002')
      bwd ps (fsuc fzero) (skip (skip (keep (keep done))) , s<s z<s) = fst (snd (snd (snd (snd (snd (snd (snd (snd (snd ps)))))))))
      bwd ps (fsuc fzero) (skip (skip (keep (skip t2003'))) , _) = ⊥-elim (noTh z<s t2003')
      bwd ps (fsuc fzero) (skip (skip (skip t2004')) , _) = ⊥-elim (noTh (s<s z<s) t2004')
      bwd ps (fsuc (fsuc fzero)) (keep (skip (skip (skip done))) , z<s) = fst ps
      bwd ps (fsuc (fsuc fzero)) (skip (keep (skip (skip done))) , z<s) = fst (snd ps)
      bwd ps (fsuc (fsuc fzero)) (skip (skip (keep (skip done))) , z<s) = fst (snd (snd ps))
      bwd ps (fsuc (fsuc fzero)) (skip (skip (skip (keep done))) , z<s) = fst (snd (snd (snd ps)))
      bwd ps (fsuc (fsuc fzero)) (skip (skip (skip (skip t2001'))) , _) = ⊥-elim (noTh z<s t2001')
      bwd ps (fsuc (fsuc (fsuc ()))) g
      lem : (Φ : (b : Ob 2) (g : Hm 3 fzero (fsuc b)) → B b g) (b : Ob 2) (g : Hm 3 fzero (fsuc b)) → bwd (Φ (fsuc (fsuc fzero)) (keep (skip (skip (skip done))) , z<s) , Φ (fsuc (fsuc fzero)) (skip (keep (skip (skip done))) , z<s) , Φ (fsuc (fsuc fzero)) (skip (skip (keep (skip done))) , z<s) , Φ (fsuc (fsuc fzero)) (skip (skip (skip (keep done))) , z<s) , Φ (fsuc fzero) (keep (keep (skip (skip done))) , s<s z<s) , Φ (fsuc fzero) (keep (skip (keep (skip done))) , s<s z<s) , Φ (fsuc fzero) (keep (skip (skip (keep done))) , s<s z<s) , Φ (fsuc fzero) (skip (keep (keep (skip done))) , s<s z<s) , Φ (fsuc fzero) (skip (keep (skip (keep done))) , s<s z<s) , Φ (fsuc fzero) (skip (skip (keep (keep done))) , s<s z<s) , Φ fzero (keep (keep (keep (skip done))) , s<s (s<s z<s)) , Φ fzero (keep (keep (skip (keep done))) , s<s (s<s z<s)) , Φ fzero (keep (skip (keep (keep done))) , s<s (s<s z<s)) , Φ fzero (skip (keep (keep (keep done))) , s<s (s<s z<s))) b g ≡ Φ b g
      lem Φ fzero (keep (keep (keep (skip done))) , s<s (s<s z<s)) = refl
      lem Φ fzero (keep (keep (skip (keep done))) , s<s (s<s z<s)) = refl
      lem Φ fzero (keep (keep (skip (skip t2001'))) , _) = ⊥-elim (noTh z<s t2001')
      lem Φ fzero (keep (skip (keep (keep done))) , s<s (s<s z<s)) = refl
      lem Φ fzero (keep (skip (keep (skip t2002'))) , _) = ⊥-elim (noTh z<s t2002')
      lem Φ fzero (keep (skip (skip t2003')) , _) = ⊥-elim (noTh (s<s z<s) t2003')
      lem Φ fzero (skip (keep (keep (keep done))) , s<s (s<s z<s)) = refl
      lem Φ fzero (skip (keep (keep (skip t2004'))) , _) = ⊥-elim (noTh z<s t2004')
      lem Φ fzero (skip (keep (skip t2005')) , _) = ⊥-elim (noTh (s<s z<s) t2005')
      lem Φ fzero (skip (skip t2006') , _) = ⊥-elim (noTh (s<s (s<s z<s)) t2006')
      lem Φ (fsuc fzero) (keep (keep (skip (skip done))) , s<s z<s) = refl
      lem Φ (fsuc fzero) (keep (skip (keep (skip done))) , s<s z<s) = refl
      lem Φ (fsuc fzero) (keep (skip (skip (keep done))) , s<s z<s) = refl
      lem Φ (fsuc fzero) (keep (skip (skip (skip t2001'))) , _) = ⊥-elim (noTh z<s t2001')
      lem Φ (fsuc fzero) (skip (keep (keep (skip done))) , s<s z<s) = refl
      lem Φ (fsuc fzero) (skip (keep (skip (keep done))) , s<s z<s) = refl
      lem Φ (fsuc fzero) (skip (keep (skip (skip t2002'))) , _) = ⊥-elim (noTh z<s t2002')
      lem Φ (fsuc fzero) (skip (skip (keep (keep done))) , s<s z<s) = refl
      lem Φ (fsuc fzero) (skip (skip (keep (skip t2003'))) , _) = ⊥-elim (noTh z<s t2003')
      lem Φ (fsuc fzero) (skip (skip (skip t2004')) , _) = ⊥-elim (noTh (s<s z<s) t2004')
      lem Φ (fsuc (fsuc fzero)) (keep (skip (skip (skip done))) , z<s) = refl
      lem Φ (fsuc (fsuc fzero)) (skip (keep (skip (skip done))) , z<s) = refl
      lem Φ (fsuc (fsuc fzero)) (skip (skip (keep (skip done))) , z<s) = refl
      lem Φ (fsuc (fsuc fzero)) (skip (skip (skip (keep done))) , z<s) = refl
      lem Φ (fsuc (fsuc fzero)) (skip (skip (skip (skip t2001'))) , _) = ⊥-elim (noTh z<s t2001')
      lem Φ (fsuc (fsuc (fsuc ()))) g

module _ (B : (b d : Ob 2) → Hm 2 b d → Hm 3 fzero (fsuc b) → Set) where

  enumS2 : ((b d : Ob 2) (g : Hm 2 b d) (f : Hm 3 fzero (fsuc b)) → B b d g f) ≃ (B (fsuc fzero) (fsuc (fsuc fzero)) (keep (skip done) , z<s) (keep (keep (skip (skip done))) , s<s z<s) × B (fsuc fzero) (fsuc (fsuc fzero)) (skip (keep done) , z<s) (keep (keep (skip (skip done))) , s<s z<s) × B (fsuc fzero) (fsuc (fsuc fzero)) (keep (skip done) , z<s) (keep (skip (keep (skip done))) , s<s z<s) × B (fsuc fzero) (fsuc (fsuc fzero)) (skip (keep done) , z<s) (keep (skip (keep (skip done))) , s<s z<s) × B (fsuc fzero) (fsuc (fsuc fzero)) (keep (skip done) , z<s) (keep (skip (skip (keep done))) , s<s z<s) × B (fsuc fzero) (fsuc (fsuc fzero)) (skip (keep done) , z<s) (keep (skip (skip (keep done))) , s<s z<s) × B (fsuc fzero) (fsuc (fsuc fzero)) (keep (skip done) , z<s) (skip (keep (keep (skip done))) , s<s z<s) × B (fsuc fzero) (fsuc (fsuc fzero)) (skip (keep done) , z<s) (skip (keep (keep (skip done))) , s<s z<s) × B (fsuc fzero) (fsuc (fsuc fzero)) (keep (skip done) , z<s) (skip (keep (skip (keep done))) , s<s z<s) × B (fsuc fzero) (fsuc (fsuc fzero)) (skip (keep done) , z<s) (skip (keep (skip (keep done))) , s<s z<s) × B (fsuc fzero) (fsuc (fsuc fzero)) (keep (skip done) , z<s) (skip (skip (keep (keep done))) , s<s z<s) × B (fsuc fzero) (fsuc (fsuc fzero)) (skip (keep done) , z<s) (skip (skip (keep (keep done))) , s<s z<s) × B fzero (fsuc (fsuc fzero)) (keep (skip (skip done)) , z<s) (keep (keep (keep (skip done))) , s<s (s<s z<s)) × B fzero (fsuc (fsuc fzero)) (skip (keep (skip done)) , z<s) (keep (keep (keep (skip done))) , s<s (s<s z<s)) × B fzero (fsuc (fsuc fzero)) (skip (skip (keep done)) , z<s) (keep (keep (keep (skip done))) , s<s (s<s z<s)) × B fzero (fsuc fzero) (keep (keep (skip done)) , s<s z<s) (keep (keep (keep (skip done))) , s<s (s<s z<s)) × B fzero (fsuc fzero) (skip (keep (keep done)) , s<s z<s) (keep (keep (keep (skip done))) , s<s (s<s z<s)) × B fzero (fsuc fzero) (keep (skip (keep done)) , s<s z<s) (keep (keep (keep (skip done))) , s<s (s<s z<s)) × B fzero (fsuc (fsuc fzero)) (keep (skip (skip done)) , z<s) (keep (keep (skip (keep done))) , s<s (s<s z<s)) × B fzero (fsuc (fsuc fzero)) (skip (keep (skip done)) , z<s) (keep (keep (skip (keep done))) , s<s (s<s z<s)) × B fzero (fsuc (fsuc fzero)) (skip (skip (keep done)) , z<s) (keep (keep (skip (keep done))) , s<s (s<s z<s)) × B fzero (fsuc fzero) (keep (keep (skip done)) , s<s z<s) (keep (keep (skip (keep done))) , s<s (s<s z<s)) × B fzero (fsuc fzero) (skip (keep (keep done)) , s<s z<s) (keep (keep (skip (keep done))) , s<s (s<s z<s)) × B fzero (fsuc fzero) (keep (skip (keep done)) , s<s z<s) (keep (keep (skip (keep done))) , s<s (s<s z<s)) × B fzero (fsuc (fsuc fzero)) (keep (skip (skip done)) , z<s) (keep (skip (keep (keep done))) , s<s (s<s z<s)) × B fzero (fsuc (fsuc fzero)) (skip (keep (skip done)) , z<s) (keep (skip (keep (keep done))) , s<s (s<s z<s)) × B fzero (fsuc (fsuc fzero)) (skip (skip (keep done)) , z<s) (keep (skip (keep (keep done))) , s<s (s<s z<s)) × B fzero (fsuc fzero) (keep (keep (skip done)) , s<s z<s) (keep (skip (keep (keep done))) , s<s (s<s z<s)) × B fzero (fsuc fzero) (skip (keep (keep done)) , s<s z<s) (keep (skip (keep (keep done))) , s<s (s<s z<s)) × B fzero (fsuc fzero) (keep (skip (keep done)) , s<s z<s) (keep (skip (keep (keep done))) , s<s (s<s z<s)) × B fzero (fsuc (fsuc fzero)) (keep (skip (skip done)) , z<s) (skip (keep (keep (keep done))) , s<s (s<s z<s)) × B fzero (fsuc (fsuc fzero)) (skip (keep (skip done)) , z<s) (skip (keep (keep (keep done))) , s<s (s<s z<s)) × B fzero (fsuc (fsuc fzero)) (skip (skip (keep done)) , z<s) (skip (keep (keep (keep done))) , s<s (s<s z<s)) × B fzero (fsuc fzero) (keep (keep (skip done)) , s<s z<s) (skip (keep (keep (keep done))) , s<s (s<s z<s)) × B fzero (fsuc fzero) (skip (keep (keep done)) , s<s z<s) (skip (keep (keep (keep done))) , s<s (s<s z<s)) × B fzero (fsuc fzero) (keep (skip (keep done)) , s<s z<s) (skip (keep (keep (keep done))) , s<s (s<s z<s)))
  enumS2 = (λ Φ → Φ (fsuc fzero) (fsuc (fsuc fzero)) (keep (skip done) , z<s) (keep (keep (skip (skip done))) , s<s z<s) , Φ (fsuc fzero) (fsuc (fsuc fzero)) (skip (keep done) , z<s) (keep (keep (skip (skip done))) , s<s z<s) , Φ (fsuc fzero) (fsuc (fsuc fzero)) (keep (skip done) , z<s) (keep (skip (keep (skip done))) , s<s z<s) , Φ (fsuc fzero) (fsuc (fsuc fzero)) (skip (keep done) , z<s) (keep (skip (keep (skip done))) , s<s z<s) , Φ (fsuc fzero) (fsuc (fsuc fzero)) (keep (skip done) , z<s) (keep (skip (skip (keep done))) , s<s z<s) , Φ (fsuc fzero) (fsuc (fsuc fzero)) (skip (keep done) , z<s) (keep (skip (skip (keep done))) , s<s z<s) , Φ (fsuc fzero) (fsuc (fsuc fzero)) (keep (skip done) , z<s) (skip (keep (keep (skip done))) , s<s z<s) , Φ (fsuc fzero) (fsuc (fsuc fzero)) (skip (keep done) , z<s) (skip (keep (keep (skip done))) , s<s z<s) , Φ (fsuc fzero) (fsuc (fsuc fzero)) (keep (skip done) , z<s) (skip (keep (skip (keep done))) , s<s z<s) , Φ (fsuc fzero) (fsuc (fsuc fzero)) (skip (keep done) , z<s) (skip (keep (skip (keep done))) , s<s z<s) , Φ (fsuc fzero) (fsuc (fsuc fzero)) (keep (skip done) , z<s) (skip (skip (keep (keep done))) , s<s z<s) , Φ (fsuc fzero) (fsuc (fsuc fzero)) (skip (keep done) , z<s) (skip (skip (keep (keep done))) , s<s z<s) , Φ fzero (fsuc (fsuc fzero)) (keep (skip (skip done)) , z<s) (keep (keep (keep (skip done))) , s<s (s<s z<s)) , Φ fzero (fsuc (fsuc fzero)) (skip (keep (skip done)) , z<s) (keep (keep (keep (skip done))) , s<s (s<s z<s)) , Φ fzero (fsuc (fsuc fzero)) (skip (skip (keep done)) , z<s) (keep (keep (keep (skip done))) , s<s (s<s z<s)) , Φ fzero (fsuc fzero) (keep (keep (skip done)) , s<s z<s) (keep (keep (keep (skip done))) , s<s (s<s z<s)) , Φ fzero (fsuc fzero) (skip (keep (keep done)) , s<s z<s) (keep (keep (keep (skip done))) , s<s (s<s z<s)) , Φ fzero (fsuc fzero) (keep (skip (keep done)) , s<s z<s) (keep (keep (keep (skip done))) , s<s (s<s z<s)) , Φ fzero (fsuc (fsuc fzero)) (keep (skip (skip done)) , z<s) (keep (keep (skip (keep done))) , s<s (s<s z<s)) , Φ fzero (fsuc (fsuc fzero)) (skip (keep (skip done)) , z<s) (keep (keep (skip (keep done))) , s<s (s<s z<s)) , Φ fzero (fsuc (fsuc fzero)) (skip (skip (keep done)) , z<s) (keep (keep (skip (keep done))) , s<s (s<s z<s)) , Φ fzero (fsuc fzero) (keep (keep (skip done)) , s<s z<s) (keep (keep (skip (keep done))) , s<s (s<s z<s)) , Φ fzero (fsuc fzero) (skip (keep (keep done)) , s<s z<s) (keep (keep (skip (keep done))) , s<s (s<s z<s)) , Φ fzero (fsuc fzero) (keep (skip (keep done)) , s<s z<s) (keep (keep (skip (keep done))) , s<s (s<s z<s)) , Φ fzero (fsuc (fsuc fzero)) (keep (skip (skip done)) , z<s) (keep (skip (keep (keep done))) , s<s (s<s z<s)) , Φ fzero (fsuc (fsuc fzero)) (skip (keep (skip done)) , z<s) (keep (skip (keep (keep done))) , s<s (s<s z<s)) , Φ fzero (fsuc (fsuc fzero)) (skip (skip (keep done)) , z<s) (keep (skip (keep (keep done))) , s<s (s<s z<s)) , Φ fzero (fsuc fzero) (keep (keep (skip done)) , s<s z<s) (keep (skip (keep (keep done))) , s<s (s<s z<s)) , Φ fzero (fsuc fzero) (skip (keep (keep done)) , s<s z<s) (keep (skip (keep (keep done))) , s<s (s<s z<s)) , Φ fzero (fsuc fzero) (keep (skip (keep done)) , s<s z<s) (keep (skip (keep (keep done))) , s<s (s<s z<s)) , Φ fzero (fsuc (fsuc fzero)) (keep (skip (skip done)) , z<s) (skip (keep (keep (keep done))) , s<s (s<s z<s)) , Φ fzero (fsuc (fsuc fzero)) (skip (keep (skip done)) , z<s) (skip (keep (keep (keep done))) , s<s (s<s z<s)) , Φ fzero (fsuc (fsuc fzero)) (skip (skip (keep done)) , z<s) (skip (keep (keep (keep done))) , s<s (s<s z<s)) , Φ fzero (fsuc fzero) (keep (keep (skip done)) , s<s z<s) (skip (keep (keep (keep done))) , s<s (s<s z<s)) , Φ fzero (fsuc fzero) (skip (keep (keep done)) , s<s z<s) (skip (keep (keep (keep done))) , s<s (s<s z<s)) , Φ fzero (fsuc fzero) (keep (skip (keep done)) , s<s z<s) (skip (keep (keep (keep done))) , s<s (s<s z<s))) , qinv→isEquiv bwd (λ Φ → funext λ b → funext λ d → funext λ g → funext λ f → lem Φ b d g f) (λ _ → refl)
    where
      bwd : (B (fsuc fzero) (fsuc (fsuc fzero)) (keep (skip done) , z<s) (keep (keep (skip (skip done))) , s<s z<s) × B (fsuc fzero) (fsuc (fsuc fzero)) (skip (keep done) , z<s) (keep (keep (skip (skip done))) , s<s z<s) × B (fsuc fzero) (fsuc (fsuc fzero)) (keep (skip done) , z<s) (keep (skip (keep (skip done))) , s<s z<s) × B (fsuc fzero) (fsuc (fsuc fzero)) (skip (keep done) , z<s) (keep (skip (keep (skip done))) , s<s z<s) × B (fsuc fzero) (fsuc (fsuc fzero)) (keep (skip done) , z<s) (keep (skip (skip (keep done))) , s<s z<s) × B (fsuc fzero) (fsuc (fsuc fzero)) (skip (keep done) , z<s) (keep (skip (skip (keep done))) , s<s z<s) × B (fsuc fzero) (fsuc (fsuc fzero)) (keep (skip done) , z<s) (skip (keep (keep (skip done))) , s<s z<s) × B (fsuc fzero) (fsuc (fsuc fzero)) (skip (keep done) , z<s) (skip (keep (keep (skip done))) , s<s z<s) × B (fsuc fzero) (fsuc (fsuc fzero)) (keep (skip done) , z<s) (skip (keep (skip (keep done))) , s<s z<s) × B (fsuc fzero) (fsuc (fsuc fzero)) (skip (keep done) , z<s) (skip (keep (skip (keep done))) , s<s z<s) × B (fsuc fzero) (fsuc (fsuc fzero)) (keep (skip done) , z<s) (skip (skip (keep (keep done))) , s<s z<s) × B (fsuc fzero) (fsuc (fsuc fzero)) (skip (keep done) , z<s) (skip (skip (keep (keep done))) , s<s z<s) × B fzero (fsuc (fsuc fzero)) (keep (skip (skip done)) , z<s) (keep (keep (keep (skip done))) , s<s (s<s z<s)) × B fzero (fsuc (fsuc fzero)) (skip (keep (skip done)) , z<s) (keep (keep (keep (skip done))) , s<s (s<s z<s)) × B fzero (fsuc (fsuc fzero)) (skip (skip (keep done)) , z<s) (keep (keep (keep (skip done))) , s<s (s<s z<s)) × B fzero (fsuc fzero) (keep (keep (skip done)) , s<s z<s) (keep (keep (keep (skip done))) , s<s (s<s z<s)) × B fzero (fsuc fzero) (skip (keep (keep done)) , s<s z<s) (keep (keep (keep (skip done))) , s<s (s<s z<s)) × B fzero (fsuc fzero) (keep (skip (keep done)) , s<s z<s) (keep (keep (keep (skip done))) , s<s (s<s z<s)) × B fzero (fsuc (fsuc fzero)) (keep (skip (skip done)) , z<s) (keep (keep (skip (keep done))) , s<s (s<s z<s)) × B fzero (fsuc (fsuc fzero)) (skip (keep (skip done)) , z<s) (keep (keep (skip (keep done))) , s<s (s<s z<s)) × B fzero (fsuc (fsuc fzero)) (skip (skip (keep done)) , z<s) (keep (keep (skip (keep done))) , s<s (s<s z<s)) × B fzero (fsuc fzero) (keep (keep (skip done)) , s<s z<s) (keep (keep (skip (keep done))) , s<s (s<s z<s)) × B fzero (fsuc fzero) (skip (keep (keep done)) , s<s z<s) (keep (keep (skip (keep done))) , s<s (s<s z<s)) × B fzero (fsuc fzero) (keep (skip (keep done)) , s<s z<s) (keep (keep (skip (keep done))) , s<s (s<s z<s)) × B fzero (fsuc (fsuc fzero)) (keep (skip (skip done)) , z<s) (keep (skip (keep (keep done))) , s<s (s<s z<s)) × B fzero (fsuc (fsuc fzero)) (skip (keep (skip done)) , z<s) (keep (skip (keep (keep done))) , s<s (s<s z<s)) × B fzero (fsuc (fsuc fzero)) (skip (skip (keep done)) , z<s) (keep (skip (keep (keep done))) , s<s (s<s z<s)) × B fzero (fsuc fzero) (keep (keep (skip done)) , s<s z<s) (keep (skip (keep (keep done))) , s<s (s<s z<s)) × B fzero (fsuc fzero) (skip (keep (keep done)) , s<s z<s) (keep (skip (keep (keep done))) , s<s (s<s z<s)) × B fzero (fsuc fzero) (keep (skip (keep done)) , s<s z<s) (keep (skip (keep (keep done))) , s<s (s<s z<s)) × B fzero (fsuc (fsuc fzero)) (keep (skip (skip done)) , z<s) (skip (keep (keep (keep done))) , s<s (s<s z<s)) × B fzero (fsuc (fsuc fzero)) (skip (keep (skip done)) , z<s) (skip (keep (keep (keep done))) , s<s (s<s z<s)) × B fzero (fsuc (fsuc fzero)) (skip (skip (keep done)) , z<s) (skip (keep (keep (keep done))) , s<s (s<s z<s)) × B fzero (fsuc fzero) (keep (keep (skip done)) , s<s z<s) (skip (keep (keep (keep done))) , s<s (s<s z<s)) × B fzero (fsuc fzero) (skip (keep (keep done)) , s<s z<s) (skip (keep (keep (keep done))) , s<s (s<s z<s)) × B fzero (fsuc fzero) (keep (skip (keep done)) , s<s z<s) (skip (keep (keep (keep done))) , s<s (s<s z<s))) → (b d : Ob 2) (g : Hm 2 b d) (f : Hm 3 fzero (fsuc b)) → B b d g f
      bwd ps fzero fzero (_ , s<s (s<s ())) f
      bwd ps fzero (fsuc fzero) (keep (keep (skip done)) , s<s z<s) (keep (keep (keep (skip done))) , s<s (s<s z<s)) = fst (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd ps)))))))))))))))
      bwd ps fzero (fsuc fzero) (keep (keep (skip done)) , s<s z<s) (keep (keep (skip (keep done))) , s<s (s<s z<s)) = fst (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd ps)))))))))))))))))))))
      bwd ps fzero (fsuc fzero) (keep (keep (skip done)) , s<s z<s) (keep (keep (skip (skip t4001'))) , _) = ⊥-elim (noTh z<s t4001')
      bwd ps fzero (fsuc fzero) (keep (keep (skip done)) , s<s z<s) (keep (skip (keep (keep done))) , s<s (s<s z<s)) = fst (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd ps)))))))))))))))))))))))))))
      bwd ps fzero (fsuc fzero) (keep (keep (skip done)) , s<s z<s) (keep (skip (keep (skip t4002'))) , _) = ⊥-elim (noTh z<s t4002')
      bwd ps fzero (fsuc fzero) (keep (keep (skip done)) , s<s z<s) (keep (skip (skip t4003')) , _) = ⊥-elim (noTh (s<s z<s) t4003')
      bwd ps fzero (fsuc fzero) (keep (keep (skip done)) , s<s z<s) (skip (keep (keep (keep done))) , s<s (s<s z<s)) = fst (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd ps)))))))))))))))))))))))))))))))))
      bwd ps fzero (fsuc fzero) (keep (keep (skip done)) , s<s z<s) (skip (keep (keep (skip t4004'))) , _) = ⊥-elim (noTh z<s t4004')
      bwd ps fzero (fsuc fzero) (keep (keep (skip done)) , s<s z<s) (skip (keep (skip t4005')) , _) = ⊥-elim (noTh (s<s z<s) t4005')
      bwd ps fzero (fsuc fzero) (keep (keep (skip done)) , s<s z<s) (skip (skip t4006') , _) = ⊥-elim (noTh (s<s (s<s z<s)) t4006')
      bwd ps fzero (fsuc fzero) (keep (skip (keep done)) , s<s z<s) (keep (keep (keep (skip done))) , s<s (s<s z<s)) = fst (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd ps)))))))))))))))))
      bwd ps fzero (fsuc fzero) (keep (skip (keep done)) , s<s z<s) (keep (keep (skip (keep done))) , s<s (s<s z<s)) = fst (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd ps)))))))))))))))))))))))
      bwd ps fzero (fsuc fzero) (keep (skip (keep done)) , s<s z<s) (keep (keep (skip (skip t4001'))) , _) = ⊥-elim (noTh z<s t4001')
      bwd ps fzero (fsuc fzero) (keep (skip (keep done)) , s<s z<s) (keep (skip (keep (keep done))) , s<s (s<s z<s)) = fst (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd ps)))))))))))))))))))))))))))))
      bwd ps fzero (fsuc fzero) (keep (skip (keep done)) , s<s z<s) (keep (skip (keep (skip t4002'))) , _) = ⊥-elim (noTh z<s t4002')
      bwd ps fzero (fsuc fzero) (keep (skip (keep done)) , s<s z<s) (keep (skip (skip t4003')) , _) = ⊥-elim (noTh (s<s z<s) t4003')
      bwd ps fzero (fsuc fzero) (keep (skip (keep done)) , s<s z<s) (skip (keep (keep (keep done))) , s<s (s<s z<s)) = snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd ps))))))))))))))))))))))))))))))))))
      bwd ps fzero (fsuc fzero) (keep (skip (keep done)) , s<s z<s) (skip (keep (keep (skip t4004'))) , _) = ⊥-elim (noTh z<s t4004')
      bwd ps fzero (fsuc fzero) (keep (skip (keep done)) , s<s z<s) (skip (keep (skip t4005')) , _) = ⊥-elim (noTh (s<s z<s) t4005')
      bwd ps fzero (fsuc fzero) (keep (skip (keep done)) , s<s z<s) (skip (skip t4006') , _) = ⊥-elim (noTh (s<s (s<s z<s)) t4006')
      bwd ps fzero (fsuc fzero) (keep (skip (skip t3001')) , _) f = ⊥-elim (noTh z<s t3001')
      bwd ps fzero (fsuc fzero) (skip (keep (keep done)) , s<s z<s) (keep (keep (keep (skip done))) , s<s (s<s z<s)) = fst (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd ps))))))))))))))))
      bwd ps fzero (fsuc fzero) (skip (keep (keep done)) , s<s z<s) (keep (keep (skip (keep done))) , s<s (s<s z<s)) = fst (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd ps))))))))))))))))))))))
      bwd ps fzero (fsuc fzero) (skip (keep (keep done)) , s<s z<s) (keep (keep (skip (skip t4001'))) , _) = ⊥-elim (noTh z<s t4001')
      bwd ps fzero (fsuc fzero) (skip (keep (keep done)) , s<s z<s) (keep (skip (keep (keep done))) , s<s (s<s z<s)) = fst (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd ps))))))))))))))))))))))))))))
      bwd ps fzero (fsuc fzero) (skip (keep (keep done)) , s<s z<s) (keep (skip (keep (skip t4002'))) , _) = ⊥-elim (noTh z<s t4002')
      bwd ps fzero (fsuc fzero) (skip (keep (keep done)) , s<s z<s) (keep (skip (skip t4003')) , _) = ⊥-elim (noTh (s<s z<s) t4003')
      bwd ps fzero (fsuc fzero) (skip (keep (keep done)) , s<s z<s) (skip (keep (keep (keep done))) , s<s (s<s z<s)) = fst (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd ps))))))))))))))))))))))))))))))))))
      bwd ps fzero (fsuc fzero) (skip (keep (keep done)) , s<s z<s) (skip (keep (keep (skip t4004'))) , _) = ⊥-elim (noTh z<s t4004')
      bwd ps fzero (fsuc fzero) (skip (keep (keep done)) , s<s z<s) (skip (keep (skip t4005')) , _) = ⊥-elim (noTh (s<s z<s) t4005')
      bwd ps fzero (fsuc fzero) (skip (keep (keep done)) , s<s z<s) (skip (skip t4006') , _) = ⊥-elim (noTh (s<s (s<s z<s)) t4006')
      bwd ps fzero (fsuc fzero) (skip (keep (skip t3002')) , _) f = ⊥-elim (noTh z<s t3002')
      bwd ps fzero (fsuc fzero) (skip (skip t3003') , _) f = ⊥-elim (noTh (s<s z<s) t3003')
      bwd ps fzero (fsuc (fsuc fzero)) (keep (skip (skip done)) , z<s) (keep (keep (keep (skip done))) , s<s (s<s z<s)) = fst (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd ps))))))))))))
      bwd ps fzero (fsuc (fsuc fzero)) (keep (skip (skip done)) , z<s) (keep (keep (skip (keep done))) , s<s (s<s z<s)) = fst (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd ps))))))))))))))))))
      bwd ps fzero (fsuc (fsuc fzero)) (keep (skip (skip done)) , z<s) (keep (keep (skip (skip t4001'))) , _) = ⊥-elim (noTh z<s t4001')
      bwd ps fzero (fsuc (fsuc fzero)) (keep (skip (skip done)) , z<s) (keep (skip (keep (keep done))) , s<s (s<s z<s)) = fst (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd ps))))))))))))))))))))))))
      bwd ps fzero (fsuc (fsuc fzero)) (keep (skip (skip done)) , z<s) (keep (skip (keep (skip t4002'))) , _) = ⊥-elim (noTh z<s t4002')
      bwd ps fzero (fsuc (fsuc fzero)) (keep (skip (skip done)) , z<s) (keep (skip (skip t4003')) , _) = ⊥-elim (noTh (s<s z<s) t4003')
      bwd ps fzero (fsuc (fsuc fzero)) (keep (skip (skip done)) , z<s) (skip (keep (keep (keep done))) , s<s (s<s z<s)) = fst (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd ps))))))))))))))))))))))))))))))
      bwd ps fzero (fsuc (fsuc fzero)) (keep (skip (skip done)) , z<s) (skip (keep (keep (skip t4004'))) , _) = ⊥-elim (noTh z<s t4004')
      bwd ps fzero (fsuc (fsuc fzero)) (keep (skip (skip done)) , z<s) (skip (keep (skip t4005')) , _) = ⊥-elim (noTh (s<s z<s) t4005')
      bwd ps fzero (fsuc (fsuc fzero)) (keep (skip (skip done)) , z<s) (skip (skip t4006') , _) = ⊥-elim (noTh (s<s (s<s z<s)) t4006')
      bwd ps fzero (fsuc (fsuc fzero)) (skip (keep (skip done)) , z<s) (keep (keep (keep (skip done))) , s<s (s<s z<s)) = fst (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd ps)))))))))))))
      bwd ps fzero (fsuc (fsuc fzero)) (skip (keep (skip done)) , z<s) (keep (keep (skip (keep done))) , s<s (s<s z<s)) = fst (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd ps)))))))))))))))))))
      bwd ps fzero (fsuc (fsuc fzero)) (skip (keep (skip done)) , z<s) (keep (keep (skip (skip t4001'))) , _) = ⊥-elim (noTh z<s t4001')
      bwd ps fzero (fsuc (fsuc fzero)) (skip (keep (skip done)) , z<s) (keep (skip (keep (keep done))) , s<s (s<s z<s)) = fst (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd ps)))))))))))))))))))))))))
      bwd ps fzero (fsuc (fsuc fzero)) (skip (keep (skip done)) , z<s) (keep (skip (keep (skip t4002'))) , _) = ⊥-elim (noTh z<s t4002')
      bwd ps fzero (fsuc (fsuc fzero)) (skip (keep (skip done)) , z<s) (keep (skip (skip t4003')) , _) = ⊥-elim (noTh (s<s z<s) t4003')
      bwd ps fzero (fsuc (fsuc fzero)) (skip (keep (skip done)) , z<s) (skip (keep (keep (keep done))) , s<s (s<s z<s)) = fst (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd ps)))))))))))))))))))))))))))))))
      bwd ps fzero (fsuc (fsuc fzero)) (skip (keep (skip done)) , z<s) (skip (keep (keep (skip t4004'))) , _) = ⊥-elim (noTh z<s t4004')
      bwd ps fzero (fsuc (fsuc fzero)) (skip (keep (skip done)) , z<s) (skip (keep (skip t4005')) , _) = ⊥-elim (noTh (s<s z<s) t4005')
      bwd ps fzero (fsuc (fsuc fzero)) (skip (keep (skip done)) , z<s) (skip (skip t4006') , _) = ⊥-elim (noTh (s<s (s<s z<s)) t4006')
      bwd ps fzero (fsuc (fsuc fzero)) (skip (skip (keep done)) , z<s) (keep (keep (keep (skip done))) , s<s (s<s z<s)) = fst (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd ps))))))))))))))
      bwd ps fzero (fsuc (fsuc fzero)) (skip (skip (keep done)) , z<s) (keep (keep (skip (keep done))) , s<s (s<s z<s)) = fst (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd ps))))))))))))))))))))
      bwd ps fzero (fsuc (fsuc fzero)) (skip (skip (keep done)) , z<s) (keep (keep (skip (skip t4001'))) , _) = ⊥-elim (noTh z<s t4001')
      bwd ps fzero (fsuc (fsuc fzero)) (skip (skip (keep done)) , z<s) (keep (skip (keep (keep done))) , s<s (s<s z<s)) = fst (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd ps))))))))))))))))))))))))))
      bwd ps fzero (fsuc (fsuc fzero)) (skip (skip (keep done)) , z<s) (keep (skip (keep (skip t4002'))) , _) = ⊥-elim (noTh z<s t4002')
      bwd ps fzero (fsuc (fsuc fzero)) (skip (skip (keep done)) , z<s) (keep (skip (skip t4003')) , _) = ⊥-elim (noTh (s<s z<s) t4003')
      bwd ps fzero (fsuc (fsuc fzero)) (skip (skip (keep done)) , z<s) (skip (keep (keep (keep done))) , s<s (s<s z<s)) = fst (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd ps))))))))))))))))))))))))))))))))
      bwd ps fzero (fsuc (fsuc fzero)) (skip (skip (keep done)) , z<s) (skip (keep (keep (skip t4004'))) , _) = ⊥-elim (noTh z<s t4004')
      bwd ps fzero (fsuc (fsuc fzero)) (skip (skip (keep done)) , z<s) (skip (keep (skip t4005')) , _) = ⊥-elim (noTh (s<s z<s) t4005')
      bwd ps fzero (fsuc (fsuc fzero)) (skip (skip (keep done)) , z<s) (skip (skip t4006') , _) = ⊥-elim (noTh (s<s (s<s z<s)) t4006')
      bwd ps fzero (fsuc (fsuc fzero)) (skip (skip (skip t3001')) , _) f = ⊥-elim (noTh z<s t3001')
      bwd ps fzero (fsuc (fsuc (fsuc ()))) g f
      bwd ps (fsuc fzero) fzero (_ , s<s ()) f
      bwd ps (fsuc fzero) (fsuc fzero) (_ , s<s ()) f
      bwd ps (fsuc fzero) (fsuc (fsuc fzero)) (keep (skip done) , z<s) (keep (keep (skip (skip done))) , s<s z<s) = fst ps
      bwd ps (fsuc fzero) (fsuc (fsuc fzero)) (keep (skip done) , z<s) (keep (skip (keep (skip done))) , s<s z<s) = fst (snd (snd ps))
      bwd ps (fsuc fzero) (fsuc (fsuc fzero)) (keep (skip done) , z<s) (keep (skip (skip (keep done))) , s<s z<s) = fst (snd (snd (snd (snd ps))))
      bwd ps (fsuc fzero) (fsuc (fsuc fzero)) (keep (skip done) , z<s) (keep (skip (skip (skip t4001'))) , _) = ⊥-elim (noTh z<s t4001')
      bwd ps (fsuc fzero) (fsuc (fsuc fzero)) (keep (skip done) , z<s) (skip (keep (keep (skip done))) , s<s z<s) = fst (snd (snd (snd (snd (snd (snd ps))))))
      bwd ps (fsuc fzero) (fsuc (fsuc fzero)) (keep (skip done) , z<s) (skip (keep (skip (keep done))) , s<s z<s) = fst (snd (snd (snd (snd (snd (snd (snd (snd ps))))))))
      bwd ps (fsuc fzero) (fsuc (fsuc fzero)) (keep (skip done) , z<s) (skip (keep (skip (skip t4002'))) , _) = ⊥-elim (noTh z<s t4002')
      bwd ps (fsuc fzero) (fsuc (fsuc fzero)) (keep (skip done) , z<s) (skip (skip (keep (keep done))) , s<s z<s) = fst (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd ps))))))))))
      bwd ps (fsuc fzero) (fsuc (fsuc fzero)) (keep (skip done) , z<s) (skip (skip (keep (skip t4003'))) , _) = ⊥-elim (noTh z<s t4003')
      bwd ps (fsuc fzero) (fsuc (fsuc fzero)) (keep (skip done) , z<s) (skip (skip (skip t4004')) , _) = ⊥-elim (noTh (s<s z<s) t4004')
      bwd ps (fsuc fzero) (fsuc (fsuc fzero)) (skip (keep done) , z<s) (keep (keep (skip (skip done))) , s<s z<s) = fst (snd ps)
      bwd ps (fsuc fzero) (fsuc (fsuc fzero)) (skip (keep done) , z<s) (keep (skip (keep (skip done))) , s<s z<s) = fst (snd (snd (snd ps)))
      bwd ps (fsuc fzero) (fsuc (fsuc fzero)) (skip (keep done) , z<s) (keep (skip (skip (keep done))) , s<s z<s) = fst (snd (snd (snd (snd (snd ps)))))
      bwd ps (fsuc fzero) (fsuc (fsuc fzero)) (skip (keep done) , z<s) (keep (skip (skip (skip t4001'))) , _) = ⊥-elim (noTh z<s t4001')
      bwd ps (fsuc fzero) (fsuc (fsuc fzero)) (skip (keep done) , z<s) (skip (keep (keep (skip done))) , s<s z<s) = fst (snd (snd (snd (snd (snd (snd (snd ps)))))))
      bwd ps (fsuc fzero) (fsuc (fsuc fzero)) (skip (keep done) , z<s) (skip (keep (skip (keep done))) , s<s z<s) = fst (snd (snd (snd (snd (snd (snd (snd (snd (snd ps)))))))))
      bwd ps (fsuc fzero) (fsuc (fsuc fzero)) (skip (keep done) , z<s) (skip (keep (skip (skip t4002'))) , _) = ⊥-elim (noTh z<s t4002')
      bwd ps (fsuc fzero) (fsuc (fsuc fzero)) (skip (keep done) , z<s) (skip (skip (keep (keep done))) , s<s z<s) = fst (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd ps)))))))))))
      bwd ps (fsuc fzero) (fsuc (fsuc fzero)) (skip (keep done) , z<s) (skip (skip (keep (skip t4003'))) , _) = ⊥-elim (noTh z<s t4003')
      bwd ps (fsuc fzero) (fsuc (fsuc fzero)) (skip (keep done) , z<s) (skip (skip (skip t4004')) , _) = ⊥-elim (noTh (s<s z<s) t4004')
      bwd ps (fsuc fzero) (fsuc (fsuc fzero)) (skip (skip t3001') , _) f = ⊥-elim (noTh z<s t3001')
      bwd ps (fsuc fzero) (fsuc (fsuc (fsuc ()))) g f
      bwd ps (fsuc (fsuc fzero)) fzero (_ , ()) f
      bwd ps (fsuc (fsuc fzero)) (fsuc fzero) (_ , ()) f
      bwd ps (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (_ , ()) f
      bwd ps (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc ()))) g f
      bwd ps (fsuc (fsuc (fsuc ()))) d g f
      lem : (Φ : (b d : Ob 2) (g : Hm 2 b d) (f : Hm 3 fzero (fsuc b)) → B b d g f) (b d : Ob 2) (g : Hm 2 b d) (f : Hm 3 fzero (fsuc b)) → bwd (Φ (fsuc fzero) (fsuc (fsuc fzero)) (keep (skip done) , z<s) (keep (keep (skip (skip done))) , s<s z<s) , Φ (fsuc fzero) (fsuc (fsuc fzero)) (skip (keep done) , z<s) (keep (keep (skip (skip done))) , s<s z<s) , Φ (fsuc fzero) (fsuc (fsuc fzero)) (keep (skip done) , z<s) (keep (skip (keep (skip done))) , s<s z<s) , Φ (fsuc fzero) (fsuc (fsuc fzero)) (skip (keep done) , z<s) (keep (skip (keep (skip done))) , s<s z<s) , Φ (fsuc fzero) (fsuc (fsuc fzero)) (keep (skip done) , z<s) (keep (skip (skip (keep done))) , s<s z<s) , Φ (fsuc fzero) (fsuc (fsuc fzero)) (skip (keep done) , z<s) (keep (skip (skip (keep done))) , s<s z<s) , Φ (fsuc fzero) (fsuc (fsuc fzero)) (keep (skip done) , z<s) (skip (keep (keep (skip done))) , s<s z<s) , Φ (fsuc fzero) (fsuc (fsuc fzero)) (skip (keep done) , z<s) (skip (keep (keep (skip done))) , s<s z<s) , Φ (fsuc fzero) (fsuc (fsuc fzero)) (keep (skip done) , z<s) (skip (keep (skip (keep done))) , s<s z<s) , Φ (fsuc fzero) (fsuc (fsuc fzero)) (skip (keep done) , z<s) (skip (keep (skip (keep done))) , s<s z<s) , Φ (fsuc fzero) (fsuc (fsuc fzero)) (keep (skip done) , z<s) (skip (skip (keep (keep done))) , s<s z<s) , Φ (fsuc fzero) (fsuc (fsuc fzero)) (skip (keep done) , z<s) (skip (skip (keep (keep done))) , s<s z<s) , Φ fzero (fsuc (fsuc fzero)) (keep (skip (skip done)) , z<s) (keep (keep (keep (skip done))) , s<s (s<s z<s)) , Φ fzero (fsuc (fsuc fzero)) (skip (keep (skip done)) , z<s) (keep (keep (keep (skip done))) , s<s (s<s z<s)) , Φ fzero (fsuc (fsuc fzero)) (skip (skip (keep done)) , z<s) (keep (keep (keep (skip done))) , s<s (s<s z<s)) , Φ fzero (fsuc fzero) (keep (keep (skip done)) , s<s z<s) (keep (keep (keep (skip done))) , s<s (s<s z<s)) , Φ fzero (fsuc fzero) (skip (keep (keep done)) , s<s z<s) (keep (keep (keep (skip done))) , s<s (s<s z<s)) , Φ fzero (fsuc fzero) (keep (skip (keep done)) , s<s z<s) (keep (keep (keep (skip done))) , s<s (s<s z<s)) , Φ fzero (fsuc (fsuc fzero)) (keep (skip (skip done)) , z<s) (keep (keep (skip (keep done))) , s<s (s<s z<s)) , Φ fzero (fsuc (fsuc fzero)) (skip (keep (skip done)) , z<s) (keep (keep (skip (keep done))) , s<s (s<s z<s)) , Φ fzero (fsuc (fsuc fzero)) (skip (skip (keep done)) , z<s) (keep (keep (skip (keep done))) , s<s (s<s z<s)) , Φ fzero (fsuc fzero) (keep (keep (skip done)) , s<s z<s) (keep (keep (skip (keep done))) , s<s (s<s z<s)) , Φ fzero (fsuc fzero) (skip (keep (keep done)) , s<s z<s) (keep (keep (skip (keep done))) , s<s (s<s z<s)) , Φ fzero (fsuc fzero) (keep (skip (keep done)) , s<s z<s) (keep (keep (skip (keep done))) , s<s (s<s z<s)) , Φ fzero (fsuc (fsuc fzero)) (keep (skip (skip done)) , z<s) (keep (skip (keep (keep done))) , s<s (s<s z<s)) , Φ fzero (fsuc (fsuc fzero)) (skip (keep (skip done)) , z<s) (keep (skip (keep (keep done))) , s<s (s<s z<s)) , Φ fzero (fsuc (fsuc fzero)) (skip (skip (keep done)) , z<s) (keep (skip (keep (keep done))) , s<s (s<s z<s)) , Φ fzero (fsuc fzero) (keep (keep (skip done)) , s<s z<s) (keep (skip (keep (keep done))) , s<s (s<s z<s)) , Φ fzero (fsuc fzero) (skip (keep (keep done)) , s<s z<s) (keep (skip (keep (keep done))) , s<s (s<s z<s)) , Φ fzero (fsuc fzero) (keep (skip (keep done)) , s<s z<s) (keep (skip (keep (keep done))) , s<s (s<s z<s)) , Φ fzero (fsuc (fsuc fzero)) (keep (skip (skip done)) , z<s) (skip (keep (keep (keep done))) , s<s (s<s z<s)) , Φ fzero (fsuc (fsuc fzero)) (skip (keep (skip done)) , z<s) (skip (keep (keep (keep done))) , s<s (s<s z<s)) , Φ fzero (fsuc (fsuc fzero)) (skip (skip (keep done)) , z<s) (skip (keep (keep (keep done))) , s<s (s<s z<s)) , Φ fzero (fsuc fzero) (keep (keep (skip done)) , s<s z<s) (skip (keep (keep (keep done))) , s<s (s<s z<s)) , Φ fzero (fsuc fzero) (skip (keep (keep done)) , s<s z<s) (skip (keep (keep (keep done))) , s<s (s<s z<s)) , Φ fzero (fsuc fzero) (keep (skip (keep done)) , s<s z<s) (skip (keep (keep (keep done))) , s<s (s<s z<s))) b d g f ≡ Φ b d g f
      lem Φ fzero fzero (_ , s<s (s<s ())) f
      lem Φ fzero (fsuc fzero) (keep (keep (skip done)) , s<s z<s) (keep (keep (keep (skip done))) , s<s (s<s z<s)) = refl
      lem Φ fzero (fsuc fzero) (keep (keep (skip done)) , s<s z<s) (keep (keep (skip (keep done))) , s<s (s<s z<s)) = refl
      lem Φ fzero (fsuc fzero) (keep (keep (skip done)) , s<s z<s) (keep (keep (skip (skip t4001'))) , _) = ⊥-elim (noTh z<s t4001')
      lem Φ fzero (fsuc fzero) (keep (keep (skip done)) , s<s z<s) (keep (skip (keep (keep done))) , s<s (s<s z<s)) = refl
      lem Φ fzero (fsuc fzero) (keep (keep (skip done)) , s<s z<s) (keep (skip (keep (skip t4002'))) , _) = ⊥-elim (noTh z<s t4002')
      lem Φ fzero (fsuc fzero) (keep (keep (skip done)) , s<s z<s) (keep (skip (skip t4003')) , _) = ⊥-elim (noTh (s<s z<s) t4003')
      lem Φ fzero (fsuc fzero) (keep (keep (skip done)) , s<s z<s) (skip (keep (keep (keep done))) , s<s (s<s z<s)) = refl
      lem Φ fzero (fsuc fzero) (keep (keep (skip done)) , s<s z<s) (skip (keep (keep (skip t4004'))) , _) = ⊥-elim (noTh z<s t4004')
      lem Φ fzero (fsuc fzero) (keep (keep (skip done)) , s<s z<s) (skip (keep (skip t4005')) , _) = ⊥-elim (noTh (s<s z<s) t4005')
      lem Φ fzero (fsuc fzero) (keep (keep (skip done)) , s<s z<s) (skip (skip t4006') , _) = ⊥-elim (noTh (s<s (s<s z<s)) t4006')
      lem Φ fzero (fsuc fzero) (keep (skip (keep done)) , s<s z<s) (keep (keep (keep (skip done))) , s<s (s<s z<s)) = refl
      lem Φ fzero (fsuc fzero) (keep (skip (keep done)) , s<s z<s) (keep (keep (skip (keep done))) , s<s (s<s z<s)) = refl
      lem Φ fzero (fsuc fzero) (keep (skip (keep done)) , s<s z<s) (keep (keep (skip (skip t4001'))) , _) = ⊥-elim (noTh z<s t4001')
      lem Φ fzero (fsuc fzero) (keep (skip (keep done)) , s<s z<s) (keep (skip (keep (keep done))) , s<s (s<s z<s)) = refl
      lem Φ fzero (fsuc fzero) (keep (skip (keep done)) , s<s z<s) (keep (skip (keep (skip t4002'))) , _) = ⊥-elim (noTh z<s t4002')
      lem Φ fzero (fsuc fzero) (keep (skip (keep done)) , s<s z<s) (keep (skip (skip t4003')) , _) = ⊥-elim (noTh (s<s z<s) t4003')
      lem Φ fzero (fsuc fzero) (keep (skip (keep done)) , s<s z<s) (skip (keep (keep (keep done))) , s<s (s<s z<s)) = refl
      lem Φ fzero (fsuc fzero) (keep (skip (keep done)) , s<s z<s) (skip (keep (keep (skip t4004'))) , _) = ⊥-elim (noTh z<s t4004')
      lem Φ fzero (fsuc fzero) (keep (skip (keep done)) , s<s z<s) (skip (keep (skip t4005')) , _) = ⊥-elim (noTh (s<s z<s) t4005')
      lem Φ fzero (fsuc fzero) (keep (skip (keep done)) , s<s z<s) (skip (skip t4006') , _) = ⊥-elim (noTh (s<s (s<s z<s)) t4006')
      lem Φ fzero (fsuc fzero) (keep (skip (skip t3001')) , _) f = ⊥-elim (noTh z<s t3001')
      lem Φ fzero (fsuc fzero) (skip (keep (keep done)) , s<s z<s) (keep (keep (keep (skip done))) , s<s (s<s z<s)) = refl
      lem Φ fzero (fsuc fzero) (skip (keep (keep done)) , s<s z<s) (keep (keep (skip (keep done))) , s<s (s<s z<s)) = refl
      lem Φ fzero (fsuc fzero) (skip (keep (keep done)) , s<s z<s) (keep (keep (skip (skip t4001'))) , _) = ⊥-elim (noTh z<s t4001')
      lem Φ fzero (fsuc fzero) (skip (keep (keep done)) , s<s z<s) (keep (skip (keep (keep done))) , s<s (s<s z<s)) = refl
      lem Φ fzero (fsuc fzero) (skip (keep (keep done)) , s<s z<s) (keep (skip (keep (skip t4002'))) , _) = ⊥-elim (noTh z<s t4002')
      lem Φ fzero (fsuc fzero) (skip (keep (keep done)) , s<s z<s) (keep (skip (skip t4003')) , _) = ⊥-elim (noTh (s<s z<s) t4003')
      lem Φ fzero (fsuc fzero) (skip (keep (keep done)) , s<s z<s) (skip (keep (keep (keep done))) , s<s (s<s z<s)) = refl
      lem Φ fzero (fsuc fzero) (skip (keep (keep done)) , s<s z<s) (skip (keep (keep (skip t4004'))) , _) = ⊥-elim (noTh z<s t4004')
      lem Φ fzero (fsuc fzero) (skip (keep (keep done)) , s<s z<s) (skip (keep (skip t4005')) , _) = ⊥-elim (noTh (s<s z<s) t4005')
      lem Φ fzero (fsuc fzero) (skip (keep (keep done)) , s<s z<s) (skip (skip t4006') , _) = ⊥-elim (noTh (s<s (s<s z<s)) t4006')
      lem Φ fzero (fsuc fzero) (skip (keep (skip t3002')) , _) f = ⊥-elim (noTh z<s t3002')
      lem Φ fzero (fsuc fzero) (skip (skip t3003') , _) f = ⊥-elim (noTh (s<s z<s) t3003')
      lem Φ fzero (fsuc (fsuc fzero)) (keep (skip (skip done)) , z<s) (keep (keep (keep (skip done))) , s<s (s<s z<s)) = refl
      lem Φ fzero (fsuc (fsuc fzero)) (keep (skip (skip done)) , z<s) (keep (keep (skip (keep done))) , s<s (s<s z<s)) = refl
      lem Φ fzero (fsuc (fsuc fzero)) (keep (skip (skip done)) , z<s) (keep (keep (skip (skip t4001'))) , _) = ⊥-elim (noTh z<s t4001')
      lem Φ fzero (fsuc (fsuc fzero)) (keep (skip (skip done)) , z<s) (keep (skip (keep (keep done))) , s<s (s<s z<s)) = refl
      lem Φ fzero (fsuc (fsuc fzero)) (keep (skip (skip done)) , z<s) (keep (skip (keep (skip t4002'))) , _) = ⊥-elim (noTh z<s t4002')
      lem Φ fzero (fsuc (fsuc fzero)) (keep (skip (skip done)) , z<s) (keep (skip (skip t4003')) , _) = ⊥-elim (noTh (s<s z<s) t4003')
      lem Φ fzero (fsuc (fsuc fzero)) (keep (skip (skip done)) , z<s) (skip (keep (keep (keep done))) , s<s (s<s z<s)) = refl
      lem Φ fzero (fsuc (fsuc fzero)) (keep (skip (skip done)) , z<s) (skip (keep (keep (skip t4004'))) , _) = ⊥-elim (noTh z<s t4004')
      lem Φ fzero (fsuc (fsuc fzero)) (keep (skip (skip done)) , z<s) (skip (keep (skip t4005')) , _) = ⊥-elim (noTh (s<s z<s) t4005')
      lem Φ fzero (fsuc (fsuc fzero)) (keep (skip (skip done)) , z<s) (skip (skip t4006') , _) = ⊥-elim (noTh (s<s (s<s z<s)) t4006')
      lem Φ fzero (fsuc (fsuc fzero)) (skip (keep (skip done)) , z<s) (keep (keep (keep (skip done))) , s<s (s<s z<s)) = refl
      lem Φ fzero (fsuc (fsuc fzero)) (skip (keep (skip done)) , z<s) (keep (keep (skip (keep done))) , s<s (s<s z<s)) = refl
      lem Φ fzero (fsuc (fsuc fzero)) (skip (keep (skip done)) , z<s) (keep (keep (skip (skip t4001'))) , _) = ⊥-elim (noTh z<s t4001')
      lem Φ fzero (fsuc (fsuc fzero)) (skip (keep (skip done)) , z<s) (keep (skip (keep (keep done))) , s<s (s<s z<s)) = refl
      lem Φ fzero (fsuc (fsuc fzero)) (skip (keep (skip done)) , z<s) (keep (skip (keep (skip t4002'))) , _) = ⊥-elim (noTh z<s t4002')
      lem Φ fzero (fsuc (fsuc fzero)) (skip (keep (skip done)) , z<s) (keep (skip (skip t4003')) , _) = ⊥-elim (noTh (s<s z<s) t4003')
      lem Φ fzero (fsuc (fsuc fzero)) (skip (keep (skip done)) , z<s) (skip (keep (keep (keep done))) , s<s (s<s z<s)) = refl
      lem Φ fzero (fsuc (fsuc fzero)) (skip (keep (skip done)) , z<s) (skip (keep (keep (skip t4004'))) , _) = ⊥-elim (noTh z<s t4004')
      lem Φ fzero (fsuc (fsuc fzero)) (skip (keep (skip done)) , z<s) (skip (keep (skip t4005')) , _) = ⊥-elim (noTh (s<s z<s) t4005')
      lem Φ fzero (fsuc (fsuc fzero)) (skip (keep (skip done)) , z<s) (skip (skip t4006') , _) = ⊥-elim (noTh (s<s (s<s z<s)) t4006')
      lem Φ fzero (fsuc (fsuc fzero)) (skip (skip (keep done)) , z<s) (keep (keep (keep (skip done))) , s<s (s<s z<s)) = refl
      lem Φ fzero (fsuc (fsuc fzero)) (skip (skip (keep done)) , z<s) (keep (keep (skip (keep done))) , s<s (s<s z<s)) = refl
      lem Φ fzero (fsuc (fsuc fzero)) (skip (skip (keep done)) , z<s) (keep (keep (skip (skip t4001'))) , _) = ⊥-elim (noTh z<s t4001')
      lem Φ fzero (fsuc (fsuc fzero)) (skip (skip (keep done)) , z<s) (keep (skip (keep (keep done))) , s<s (s<s z<s)) = refl
      lem Φ fzero (fsuc (fsuc fzero)) (skip (skip (keep done)) , z<s) (keep (skip (keep (skip t4002'))) , _) = ⊥-elim (noTh z<s t4002')
      lem Φ fzero (fsuc (fsuc fzero)) (skip (skip (keep done)) , z<s) (keep (skip (skip t4003')) , _) = ⊥-elim (noTh (s<s z<s) t4003')
      lem Φ fzero (fsuc (fsuc fzero)) (skip (skip (keep done)) , z<s) (skip (keep (keep (keep done))) , s<s (s<s z<s)) = refl
      lem Φ fzero (fsuc (fsuc fzero)) (skip (skip (keep done)) , z<s) (skip (keep (keep (skip t4004'))) , _) = ⊥-elim (noTh z<s t4004')
      lem Φ fzero (fsuc (fsuc fzero)) (skip (skip (keep done)) , z<s) (skip (keep (skip t4005')) , _) = ⊥-elim (noTh (s<s z<s) t4005')
      lem Φ fzero (fsuc (fsuc fzero)) (skip (skip (keep done)) , z<s) (skip (skip t4006') , _) = ⊥-elim (noTh (s<s (s<s z<s)) t4006')
      lem Φ fzero (fsuc (fsuc fzero)) (skip (skip (skip t3001')) , _) f = ⊥-elim (noTh z<s t3001')
      lem Φ fzero (fsuc (fsuc (fsuc ()))) g f
      lem Φ (fsuc fzero) fzero (_ , s<s ()) f
      lem Φ (fsuc fzero) (fsuc fzero) (_ , s<s ()) f
      lem Φ (fsuc fzero) (fsuc (fsuc fzero)) (keep (skip done) , z<s) (keep (keep (skip (skip done))) , s<s z<s) = refl
      lem Φ (fsuc fzero) (fsuc (fsuc fzero)) (keep (skip done) , z<s) (keep (skip (keep (skip done))) , s<s z<s) = refl
      lem Φ (fsuc fzero) (fsuc (fsuc fzero)) (keep (skip done) , z<s) (keep (skip (skip (keep done))) , s<s z<s) = refl
      lem Φ (fsuc fzero) (fsuc (fsuc fzero)) (keep (skip done) , z<s) (keep (skip (skip (skip t4001'))) , _) = ⊥-elim (noTh z<s t4001')
      lem Φ (fsuc fzero) (fsuc (fsuc fzero)) (keep (skip done) , z<s) (skip (keep (keep (skip done))) , s<s z<s) = refl
      lem Φ (fsuc fzero) (fsuc (fsuc fzero)) (keep (skip done) , z<s) (skip (keep (skip (keep done))) , s<s z<s) = refl
      lem Φ (fsuc fzero) (fsuc (fsuc fzero)) (keep (skip done) , z<s) (skip (keep (skip (skip t4002'))) , _) = ⊥-elim (noTh z<s t4002')
      lem Φ (fsuc fzero) (fsuc (fsuc fzero)) (keep (skip done) , z<s) (skip (skip (keep (keep done))) , s<s z<s) = refl
      lem Φ (fsuc fzero) (fsuc (fsuc fzero)) (keep (skip done) , z<s) (skip (skip (keep (skip t4003'))) , _) = ⊥-elim (noTh z<s t4003')
      lem Φ (fsuc fzero) (fsuc (fsuc fzero)) (keep (skip done) , z<s) (skip (skip (skip t4004')) , _) = ⊥-elim (noTh (s<s z<s) t4004')
      lem Φ (fsuc fzero) (fsuc (fsuc fzero)) (skip (keep done) , z<s) (keep (keep (skip (skip done))) , s<s z<s) = refl
      lem Φ (fsuc fzero) (fsuc (fsuc fzero)) (skip (keep done) , z<s) (keep (skip (keep (skip done))) , s<s z<s) = refl
      lem Φ (fsuc fzero) (fsuc (fsuc fzero)) (skip (keep done) , z<s) (keep (skip (skip (keep done))) , s<s z<s) = refl
      lem Φ (fsuc fzero) (fsuc (fsuc fzero)) (skip (keep done) , z<s) (keep (skip (skip (skip t4001'))) , _) = ⊥-elim (noTh z<s t4001')
      lem Φ (fsuc fzero) (fsuc (fsuc fzero)) (skip (keep done) , z<s) (skip (keep (keep (skip done))) , s<s z<s) = refl
      lem Φ (fsuc fzero) (fsuc (fsuc fzero)) (skip (keep done) , z<s) (skip (keep (skip (keep done))) , s<s z<s) = refl
      lem Φ (fsuc fzero) (fsuc (fsuc fzero)) (skip (keep done) , z<s) (skip (keep (skip (skip t4002'))) , _) = ⊥-elim (noTh z<s t4002')
      lem Φ (fsuc fzero) (fsuc (fsuc fzero)) (skip (keep done) , z<s) (skip (skip (keep (keep done))) , s<s z<s) = refl
      lem Φ (fsuc fzero) (fsuc (fsuc fzero)) (skip (keep done) , z<s) (skip (skip (keep (skip t4003'))) , _) = ⊥-elim (noTh z<s t4003')
      lem Φ (fsuc fzero) (fsuc (fsuc fzero)) (skip (keep done) , z<s) (skip (skip (skip t4004')) , _) = ⊥-elim (noTh (s<s z<s) t4004')
      lem Φ (fsuc fzero) (fsuc (fsuc fzero)) (skip (skip t3001') , _) f = ⊥-elim (noTh z<s t3001')
      lem Φ (fsuc fzero) (fsuc (fsuc (fsuc ()))) g f
      lem Φ (fsuc (fsuc fzero)) fzero (_ , ()) f
      lem Φ (fsuc (fsuc fzero)) (fsuc fzero) (_ , ()) f
      lem Φ (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (_ , ()) f
      lem Φ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc ()))) g f
      lem Φ (fsuc (fsuc (fsuc ()))) d g f

module _ (B : FlagH → FlagF → FlagG → Set) where

  enumFl3 : ((h : FlagH) (f : FlagF) (g : FlagG) → B h f g) ≃ (B (keep (keep (keep (skip done))) , s<s (s<s z<s)) (keep (keep (skip done)) , s<s z<s) (keep (skip done) , z<s) × B (keep (keep (keep (skip done))) , s<s (s<s z<s)) (keep (keep (skip done)) , s<s z<s) (skip (keep done) , z<s) × B (keep (keep (keep (skip done))) , s<s (s<s z<s)) (skip (keep (keep done)) , s<s z<s) (keep (skip done) , z<s) × B (keep (keep (keep (skip done))) , s<s (s<s z<s)) (skip (keep (keep done)) , s<s z<s) (skip (keep done) , z<s) × B (keep (keep (keep (skip done))) , s<s (s<s z<s)) (keep (skip (keep done)) , s<s z<s) (keep (skip done) , z<s) × B (keep (keep (keep (skip done))) , s<s (s<s z<s)) (keep (skip (keep done)) , s<s z<s) (skip (keep done) , z<s) × B (keep (keep (skip (keep done))) , s<s (s<s z<s)) (keep (keep (skip done)) , s<s z<s) (keep (skip done) , z<s) × B (keep (keep (skip (keep done))) , s<s (s<s z<s)) (keep (keep (skip done)) , s<s z<s) (skip (keep done) , z<s) × B (keep (keep (skip (keep done))) , s<s (s<s z<s)) (skip (keep (keep done)) , s<s z<s) (keep (skip done) , z<s) × B (keep (keep (skip (keep done))) , s<s (s<s z<s)) (skip (keep (keep done)) , s<s z<s) (skip (keep done) , z<s) × B (keep (keep (skip (keep done))) , s<s (s<s z<s)) (keep (skip (keep done)) , s<s z<s) (keep (skip done) , z<s) × B (keep (keep (skip (keep done))) , s<s (s<s z<s)) (keep (skip (keep done)) , s<s z<s) (skip (keep done) , z<s) × B (keep (skip (keep (keep done))) , s<s (s<s z<s)) (keep (keep (skip done)) , s<s z<s) (keep (skip done) , z<s) × B (keep (skip (keep (keep done))) , s<s (s<s z<s)) (keep (keep (skip done)) , s<s z<s) (skip (keep done) , z<s) × B (keep (skip (keep (keep done))) , s<s (s<s z<s)) (skip (keep (keep done)) , s<s z<s) (keep (skip done) , z<s) × B (keep (skip (keep (keep done))) , s<s (s<s z<s)) (skip (keep (keep done)) , s<s z<s) (skip (keep done) , z<s) × B (keep (skip (keep (keep done))) , s<s (s<s z<s)) (keep (skip (keep done)) , s<s z<s) (keep (skip done) , z<s) × B (keep (skip (keep (keep done))) , s<s (s<s z<s)) (keep (skip (keep done)) , s<s z<s) (skip (keep done) , z<s) × B (skip (keep (keep (keep done))) , s<s (s<s z<s)) (keep (keep (skip done)) , s<s z<s) (keep (skip done) , z<s) × B (skip (keep (keep (keep done))) , s<s (s<s z<s)) (keep (keep (skip done)) , s<s z<s) (skip (keep done) , z<s) × B (skip (keep (keep (keep done))) , s<s (s<s z<s)) (skip (keep (keep done)) , s<s z<s) (keep (skip done) , z<s) × B (skip (keep (keep (keep done))) , s<s (s<s z<s)) (skip (keep (keep done)) , s<s z<s) (skip (keep done) , z<s) × B (skip (keep (keep (keep done))) , s<s (s<s z<s)) (keep (skip (keep done)) , s<s z<s) (keep (skip done) , z<s) × B (skip (keep (keep (keep done))) , s<s (s<s z<s)) (keep (skip (keep done)) , s<s z<s) (skip (keep done) , z<s))
  enumFl3 = (λ Φ → Φ (keep (keep (keep (skip done))) , s<s (s<s z<s)) (keep (keep (skip done)) , s<s z<s) (keep (skip done) , z<s) , Φ (keep (keep (keep (skip done))) , s<s (s<s z<s)) (keep (keep (skip done)) , s<s z<s) (skip (keep done) , z<s) , Φ (keep (keep (keep (skip done))) , s<s (s<s z<s)) (skip (keep (keep done)) , s<s z<s) (keep (skip done) , z<s) , Φ (keep (keep (keep (skip done))) , s<s (s<s z<s)) (skip (keep (keep done)) , s<s z<s) (skip (keep done) , z<s) , Φ (keep (keep (keep (skip done))) , s<s (s<s z<s)) (keep (skip (keep done)) , s<s z<s) (keep (skip done) , z<s) , Φ (keep (keep (keep (skip done))) , s<s (s<s z<s)) (keep (skip (keep done)) , s<s z<s) (skip (keep done) , z<s) , Φ (keep (keep (skip (keep done))) , s<s (s<s z<s)) (keep (keep (skip done)) , s<s z<s) (keep (skip done) , z<s) , Φ (keep (keep (skip (keep done))) , s<s (s<s z<s)) (keep (keep (skip done)) , s<s z<s) (skip (keep done) , z<s) , Φ (keep (keep (skip (keep done))) , s<s (s<s z<s)) (skip (keep (keep done)) , s<s z<s) (keep (skip done) , z<s) , Φ (keep (keep (skip (keep done))) , s<s (s<s z<s)) (skip (keep (keep done)) , s<s z<s) (skip (keep done) , z<s) , Φ (keep (keep (skip (keep done))) , s<s (s<s z<s)) (keep (skip (keep done)) , s<s z<s) (keep (skip done) , z<s) , Φ (keep (keep (skip (keep done))) , s<s (s<s z<s)) (keep (skip (keep done)) , s<s z<s) (skip (keep done) , z<s) , Φ (keep (skip (keep (keep done))) , s<s (s<s z<s)) (keep (keep (skip done)) , s<s z<s) (keep (skip done) , z<s) , Φ (keep (skip (keep (keep done))) , s<s (s<s z<s)) (keep (keep (skip done)) , s<s z<s) (skip (keep done) , z<s) , Φ (keep (skip (keep (keep done))) , s<s (s<s z<s)) (skip (keep (keep done)) , s<s z<s) (keep (skip done) , z<s) , Φ (keep (skip (keep (keep done))) , s<s (s<s z<s)) (skip (keep (keep done)) , s<s z<s) (skip (keep done) , z<s) , Φ (keep (skip (keep (keep done))) , s<s (s<s z<s)) (keep (skip (keep done)) , s<s z<s) (keep (skip done) , z<s) , Φ (keep (skip (keep (keep done))) , s<s (s<s z<s)) (keep (skip (keep done)) , s<s z<s) (skip (keep done) , z<s) , Φ (skip (keep (keep (keep done))) , s<s (s<s z<s)) (keep (keep (skip done)) , s<s z<s) (keep (skip done) , z<s) , Φ (skip (keep (keep (keep done))) , s<s (s<s z<s)) (keep (keep (skip done)) , s<s z<s) (skip (keep done) , z<s) , Φ (skip (keep (keep (keep done))) , s<s (s<s z<s)) (skip (keep (keep done)) , s<s z<s) (keep (skip done) , z<s) , Φ (skip (keep (keep (keep done))) , s<s (s<s z<s)) (skip (keep (keep done)) , s<s z<s) (skip (keep done) , z<s) , Φ (skip (keep (keep (keep done))) , s<s (s<s z<s)) (keep (skip (keep done)) , s<s z<s) (keep (skip done) , z<s) , Φ (skip (keep (keep (keep done))) , s<s (s<s z<s)) (keep (skip (keep done)) , s<s z<s) (skip (keep done) , z<s)) , qinv→isEquiv bwd (λ Φ → funext λ h → funext λ f → funext λ g → lem Φ h f g) (λ _ → refl)
    where
      bwd : (B (keep (keep (keep (skip done))) , s<s (s<s z<s)) (keep (keep (skip done)) , s<s z<s) (keep (skip done) , z<s) × B (keep (keep (keep (skip done))) , s<s (s<s z<s)) (keep (keep (skip done)) , s<s z<s) (skip (keep done) , z<s) × B (keep (keep (keep (skip done))) , s<s (s<s z<s)) (skip (keep (keep done)) , s<s z<s) (keep (skip done) , z<s) × B (keep (keep (keep (skip done))) , s<s (s<s z<s)) (skip (keep (keep done)) , s<s z<s) (skip (keep done) , z<s) × B (keep (keep (keep (skip done))) , s<s (s<s z<s)) (keep (skip (keep done)) , s<s z<s) (keep (skip done) , z<s) × B (keep (keep (keep (skip done))) , s<s (s<s z<s)) (keep (skip (keep done)) , s<s z<s) (skip (keep done) , z<s) × B (keep (keep (skip (keep done))) , s<s (s<s z<s)) (keep (keep (skip done)) , s<s z<s) (keep (skip done) , z<s) × B (keep (keep (skip (keep done))) , s<s (s<s z<s)) (keep (keep (skip done)) , s<s z<s) (skip (keep done) , z<s) × B (keep (keep (skip (keep done))) , s<s (s<s z<s)) (skip (keep (keep done)) , s<s z<s) (keep (skip done) , z<s) × B (keep (keep (skip (keep done))) , s<s (s<s z<s)) (skip (keep (keep done)) , s<s z<s) (skip (keep done) , z<s) × B (keep (keep (skip (keep done))) , s<s (s<s z<s)) (keep (skip (keep done)) , s<s z<s) (keep (skip done) , z<s) × B (keep (keep (skip (keep done))) , s<s (s<s z<s)) (keep (skip (keep done)) , s<s z<s) (skip (keep done) , z<s) × B (keep (skip (keep (keep done))) , s<s (s<s z<s)) (keep (keep (skip done)) , s<s z<s) (keep (skip done) , z<s) × B (keep (skip (keep (keep done))) , s<s (s<s z<s)) (keep (keep (skip done)) , s<s z<s) (skip (keep done) , z<s) × B (keep (skip (keep (keep done))) , s<s (s<s z<s)) (skip (keep (keep done)) , s<s z<s) (keep (skip done) , z<s) × B (keep (skip (keep (keep done))) , s<s (s<s z<s)) (skip (keep (keep done)) , s<s z<s) (skip (keep done) , z<s) × B (keep (skip (keep (keep done))) , s<s (s<s z<s)) (keep (skip (keep done)) , s<s z<s) (keep (skip done) , z<s) × B (keep (skip (keep (keep done))) , s<s (s<s z<s)) (keep (skip (keep done)) , s<s z<s) (skip (keep done) , z<s) × B (skip (keep (keep (keep done))) , s<s (s<s z<s)) (keep (keep (skip done)) , s<s z<s) (keep (skip done) , z<s) × B (skip (keep (keep (keep done))) , s<s (s<s z<s)) (keep (keep (skip done)) , s<s z<s) (skip (keep done) , z<s) × B (skip (keep (keep (keep done))) , s<s (s<s z<s)) (skip (keep (keep done)) , s<s z<s) (keep (skip done) , z<s) × B (skip (keep (keep (keep done))) , s<s (s<s z<s)) (skip (keep (keep done)) , s<s z<s) (skip (keep done) , z<s) × B (skip (keep (keep (keep done))) , s<s (s<s z<s)) (keep (skip (keep done)) , s<s z<s) (keep (skip done) , z<s) × B (skip (keep (keep (keep done))) , s<s (s<s z<s)) (keep (skip (keep done)) , s<s z<s) (skip (keep done) , z<s)) → (h : FlagH) (f : FlagF) (g : FlagG) → B h f g
      bwd ps (keep (keep (keep (skip done))) , s<s (s<s z<s)) (keep (keep (skip done)) , s<s z<s) (keep (skip done) , z<s) = fst ps
      bwd ps (keep (keep (keep (skip done))) , s<s (s<s z<s)) (keep (keep (skip done)) , s<s z<s) (skip (keep done) , z<s) = fst (snd ps)
      bwd ps (keep (keep (keep (skip done))) , s<s (s<s z<s)) (keep (keep (skip done)) , s<s z<s) (skip (skip t3001') , _) = ⊥-elim (noTh z<s t3001')
      bwd ps (keep (keep (keep (skip done))) , s<s (s<s z<s)) (keep (skip (keep done)) , s<s z<s) (keep (skip done) , z<s) = fst (snd (snd (snd (snd ps))))
      bwd ps (keep (keep (keep (skip done))) , s<s (s<s z<s)) (keep (skip (keep done)) , s<s z<s) (skip (keep done) , z<s) = fst (snd (snd (snd (snd (snd ps)))))
      bwd ps (keep (keep (keep (skip done))) , s<s (s<s z<s)) (keep (skip (keep done)) , s<s z<s) (skip (skip t3001') , _) = ⊥-elim (noTh z<s t3001')
      bwd ps (keep (keep (keep (skip done))) , s<s (s<s z<s)) (keep (skip (skip t2001')) , _) g = ⊥-elim (noTh z<s t2001')
      bwd ps (keep (keep (keep (skip done))) , s<s (s<s z<s)) (skip (keep (keep done)) , s<s z<s) (keep (skip done) , z<s) = fst (snd (snd ps))
      bwd ps (keep (keep (keep (skip done))) , s<s (s<s z<s)) (skip (keep (keep done)) , s<s z<s) (skip (keep done) , z<s) = fst (snd (snd (snd ps)))
      bwd ps (keep (keep (keep (skip done))) , s<s (s<s z<s)) (skip (keep (keep done)) , s<s z<s) (skip (skip t3001') , _) = ⊥-elim (noTh z<s t3001')
      bwd ps (keep (keep (keep (skip done))) , s<s (s<s z<s)) (skip (keep (skip t2002')) , _) g = ⊥-elim (noTh z<s t2002')
      bwd ps (keep (keep (keep (skip done))) , s<s (s<s z<s)) (skip (skip t2003') , _) g = ⊥-elim (noTh (s<s z<s) t2003')
      bwd ps (keep (keep (skip (keep done))) , s<s (s<s z<s)) (keep (keep (skip done)) , s<s z<s) (keep (skip done) , z<s) = fst (snd (snd (snd (snd (snd (snd ps))))))
      bwd ps (keep (keep (skip (keep done))) , s<s (s<s z<s)) (keep (keep (skip done)) , s<s z<s) (skip (keep done) , z<s) = fst (snd (snd (snd (snd (snd (snd (snd ps)))))))
      bwd ps (keep (keep (skip (keep done))) , s<s (s<s z<s)) (keep (keep (skip done)) , s<s z<s) (skip (skip t3001') , _) = ⊥-elim (noTh z<s t3001')
      bwd ps (keep (keep (skip (keep done))) , s<s (s<s z<s)) (keep (skip (keep done)) , s<s z<s) (keep (skip done) , z<s) = fst (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd ps))))))))))
      bwd ps (keep (keep (skip (keep done))) , s<s (s<s z<s)) (keep (skip (keep done)) , s<s z<s) (skip (keep done) , z<s) = fst (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd ps)))))))))))
      bwd ps (keep (keep (skip (keep done))) , s<s (s<s z<s)) (keep (skip (keep done)) , s<s z<s) (skip (skip t3001') , _) = ⊥-elim (noTh z<s t3001')
      bwd ps (keep (keep (skip (keep done))) , s<s (s<s z<s)) (keep (skip (skip t2001')) , _) g = ⊥-elim (noTh z<s t2001')
      bwd ps (keep (keep (skip (keep done))) , s<s (s<s z<s)) (skip (keep (keep done)) , s<s z<s) (keep (skip done) , z<s) = fst (snd (snd (snd (snd (snd (snd (snd (snd ps))))))))
      bwd ps (keep (keep (skip (keep done))) , s<s (s<s z<s)) (skip (keep (keep done)) , s<s z<s) (skip (keep done) , z<s) = fst (snd (snd (snd (snd (snd (snd (snd (snd (snd ps)))))))))
      bwd ps (keep (keep (skip (keep done))) , s<s (s<s z<s)) (skip (keep (keep done)) , s<s z<s) (skip (skip t3001') , _) = ⊥-elim (noTh z<s t3001')
      bwd ps (keep (keep (skip (keep done))) , s<s (s<s z<s)) (skip (keep (skip t2002')) , _) g = ⊥-elim (noTh z<s t2002')
      bwd ps (keep (keep (skip (keep done))) , s<s (s<s z<s)) (skip (skip t2003') , _) g = ⊥-elim (noTh (s<s z<s) t2003')
      bwd ps (keep (keep (skip (skip t1001'))) , _) f g = ⊥-elim (noTh z<s t1001')
      bwd ps (keep (skip (keep (keep done))) , s<s (s<s z<s)) (keep (keep (skip done)) , s<s z<s) (keep (skip done) , z<s) = fst (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd ps))))))))))))
      bwd ps (keep (skip (keep (keep done))) , s<s (s<s z<s)) (keep (keep (skip done)) , s<s z<s) (skip (keep done) , z<s) = fst (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd ps)))))))))))))
      bwd ps (keep (skip (keep (keep done))) , s<s (s<s z<s)) (keep (keep (skip done)) , s<s z<s) (skip (skip t3001') , _) = ⊥-elim (noTh z<s t3001')
      bwd ps (keep (skip (keep (keep done))) , s<s (s<s z<s)) (keep (skip (keep done)) , s<s z<s) (keep (skip done) , z<s) = fst (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd ps))))))))))))))))
      bwd ps (keep (skip (keep (keep done))) , s<s (s<s z<s)) (keep (skip (keep done)) , s<s z<s) (skip (keep done) , z<s) = fst (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd ps)))))))))))))))))
      bwd ps (keep (skip (keep (keep done))) , s<s (s<s z<s)) (keep (skip (keep done)) , s<s z<s) (skip (skip t3001') , _) = ⊥-elim (noTh z<s t3001')
      bwd ps (keep (skip (keep (keep done))) , s<s (s<s z<s)) (keep (skip (skip t2001')) , _) g = ⊥-elim (noTh z<s t2001')
      bwd ps (keep (skip (keep (keep done))) , s<s (s<s z<s)) (skip (keep (keep done)) , s<s z<s) (keep (skip done) , z<s) = fst (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd ps))))))))))))))
      bwd ps (keep (skip (keep (keep done))) , s<s (s<s z<s)) (skip (keep (keep done)) , s<s z<s) (skip (keep done) , z<s) = fst (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd ps)))))))))))))))
      bwd ps (keep (skip (keep (keep done))) , s<s (s<s z<s)) (skip (keep (keep done)) , s<s z<s) (skip (skip t3001') , _) = ⊥-elim (noTh z<s t3001')
      bwd ps (keep (skip (keep (keep done))) , s<s (s<s z<s)) (skip (keep (skip t2002')) , _) g = ⊥-elim (noTh z<s t2002')
      bwd ps (keep (skip (keep (keep done))) , s<s (s<s z<s)) (skip (skip t2003') , _) g = ⊥-elim (noTh (s<s z<s) t2003')
      bwd ps (keep (skip (keep (skip t1002'))) , _) f g = ⊥-elim (noTh z<s t1002')
      bwd ps (keep (skip (skip t1003')) , _) f g = ⊥-elim (noTh (s<s z<s) t1003')
      bwd ps (skip (keep (keep (keep done))) , s<s (s<s z<s)) (keep (keep (skip done)) , s<s z<s) (keep (skip done) , z<s) = fst (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd ps))))))))))))))))))
      bwd ps (skip (keep (keep (keep done))) , s<s (s<s z<s)) (keep (keep (skip done)) , s<s z<s) (skip (keep done) , z<s) = fst (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd ps)))))))))))))))))))
      bwd ps (skip (keep (keep (keep done))) , s<s (s<s z<s)) (keep (keep (skip done)) , s<s z<s) (skip (skip t3001') , _) = ⊥-elim (noTh z<s t3001')
      bwd ps (skip (keep (keep (keep done))) , s<s (s<s z<s)) (keep (skip (keep done)) , s<s z<s) (keep (skip done) , z<s) = fst (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd ps))))))))))))))))))))))
      bwd ps (skip (keep (keep (keep done))) , s<s (s<s z<s)) (keep (skip (keep done)) , s<s z<s) (skip (keep done) , z<s) = snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd ps))))))))))))))))))))))
      bwd ps (skip (keep (keep (keep done))) , s<s (s<s z<s)) (keep (skip (keep done)) , s<s z<s) (skip (skip t3001') , _) = ⊥-elim (noTh z<s t3001')
      bwd ps (skip (keep (keep (keep done))) , s<s (s<s z<s)) (keep (skip (skip t2001')) , _) g = ⊥-elim (noTh z<s t2001')
      bwd ps (skip (keep (keep (keep done))) , s<s (s<s z<s)) (skip (keep (keep done)) , s<s z<s) (keep (skip done) , z<s) = fst (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd ps))))))))))))))))))))
      bwd ps (skip (keep (keep (keep done))) , s<s (s<s z<s)) (skip (keep (keep done)) , s<s z<s) (skip (keep done) , z<s) = fst (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd ps)))))))))))))))))))))
      bwd ps (skip (keep (keep (keep done))) , s<s (s<s z<s)) (skip (keep (keep done)) , s<s z<s) (skip (skip t3001') , _) = ⊥-elim (noTh z<s t3001')
      bwd ps (skip (keep (keep (keep done))) , s<s (s<s z<s)) (skip (keep (skip t2002')) , _) g = ⊥-elim (noTh z<s t2002')
      bwd ps (skip (keep (keep (keep done))) , s<s (s<s z<s)) (skip (skip t2003') , _) g = ⊥-elim (noTh (s<s z<s) t2003')
      bwd ps (skip (keep (keep (skip t1004'))) , _) f g = ⊥-elim (noTh z<s t1004')
      bwd ps (skip (keep (skip t1005')) , _) f g = ⊥-elim (noTh (s<s z<s) t1005')
      bwd ps (skip (skip t1006') , _) f g = ⊥-elim (noTh (s<s (s<s z<s)) t1006')
      lem : (Φ : (h : FlagH) (f : FlagF) (g : FlagG) → B h f g) (h : FlagH) (f : FlagF) (g : FlagG) → bwd (Φ (keep (keep (keep (skip done))) , s<s (s<s z<s)) (keep (keep (skip done)) , s<s z<s) (keep (skip done) , z<s) , Φ (keep (keep (keep (skip done))) , s<s (s<s z<s)) (keep (keep (skip done)) , s<s z<s) (skip (keep done) , z<s) , Φ (keep (keep (keep (skip done))) , s<s (s<s z<s)) (skip (keep (keep done)) , s<s z<s) (keep (skip done) , z<s) , Φ (keep (keep (keep (skip done))) , s<s (s<s z<s)) (skip (keep (keep done)) , s<s z<s) (skip (keep done) , z<s) , Φ (keep (keep (keep (skip done))) , s<s (s<s z<s)) (keep (skip (keep done)) , s<s z<s) (keep (skip done) , z<s) , Φ (keep (keep (keep (skip done))) , s<s (s<s z<s)) (keep (skip (keep done)) , s<s z<s) (skip (keep done) , z<s) , Φ (keep (keep (skip (keep done))) , s<s (s<s z<s)) (keep (keep (skip done)) , s<s z<s) (keep (skip done) , z<s) , Φ (keep (keep (skip (keep done))) , s<s (s<s z<s)) (keep (keep (skip done)) , s<s z<s) (skip (keep done) , z<s) , Φ (keep (keep (skip (keep done))) , s<s (s<s z<s)) (skip (keep (keep done)) , s<s z<s) (keep (skip done) , z<s) , Φ (keep (keep (skip (keep done))) , s<s (s<s z<s)) (skip (keep (keep done)) , s<s z<s) (skip (keep done) , z<s) , Φ (keep (keep (skip (keep done))) , s<s (s<s z<s)) (keep (skip (keep done)) , s<s z<s) (keep (skip done) , z<s) , Φ (keep (keep (skip (keep done))) , s<s (s<s z<s)) (keep (skip (keep done)) , s<s z<s) (skip (keep done) , z<s) , Φ (keep (skip (keep (keep done))) , s<s (s<s z<s)) (keep (keep (skip done)) , s<s z<s) (keep (skip done) , z<s) , Φ (keep (skip (keep (keep done))) , s<s (s<s z<s)) (keep (keep (skip done)) , s<s z<s) (skip (keep done) , z<s) , Φ (keep (skip (keep (keep done))) , s<s (s<s z<s)) (skip (keep (keep done)) , s<s z<s) (keep (skip done) , z<s) , Φ (keep (skip (keep (keep done))) , s<s (s<s z<s)) (skip (keep (keep done)) , s<s z<s) (skip (keep done) , z<s) , Φ (keep (skip (keep (keep done))) , s<s (s<s z<s)) (keep (skip (keep done)) , s<s z<s) (keep (skip done) , z<s) , Φ (keep (skip (keep (keep done))) , s<s (s<s z<s)) (keep (skip (keep done)) , s<s z<s) (skip (keep done) , z<s) , Φ (skip (keep (keep (keep done))) , s<s (s<s z<s)) (keep (keep (skip done)) , s<s z<s) (keep (skip done) , z<s) , Φ (skip (keep (keep (keep done))) , s<s (s<s z<s)) (keep (keep (skip done)) , s<s z<s) (skip (keep done) , z<s) , Φ (skip (keep (keep (keep done))) , s<s (s<s z<s)) (skip (keep (keep done)) , s<s z<s) (keep (skip done) , z<s) , Φ (skip (keep (keep (keep done))) , s<s (s<s z<s)) (skip (keep (keep done)) , s<s z<s) (skip (keep done) , z<s) , Φ (skip (keep (keep (keep done))) , s<s (s<s z<s)) (keep (skip (keep done)) , s<s z<s) (keep (skip done) , z<s) , Φ (skip (keep (keep (keep done))) , s<s (s<s z<s)) (keep (skip (keep done)) , s<s z<s) (skip (keep done) , z<s)) h f g ≡ Φ h f g
      lem Φ (keep (keep (keep (skip done))) , s<s (s<s z<s)) (keep (keep (skip done)) , s<s z<s) (keep (skip done) , z<s) = refl
      lem Φ (keep (keep (keep (skip done))) , s<s (s<s z<s)) (keep (keep (skip done)) , s<s z<s) (skip (keep done) , z<s) = refl
      lem Φ (keep (keep (keep (skip done))) , s<s (s<s z<s)) (keep (keep (skip done)) , s<s z<s) (skip (skip t3001') , _) = ⊥-elim (noTh z<s t3001')
      lem Φ (keep (keep (keep (skip done))) , s<s (s<s z<s)) (keep (skip (keep done)) , s<s z<s) (keep (skip done) , z<s) = refl
      lem Φ (keep (keep (keep (skip done))) , s<s (s<s z<s)) (keep (skip (keep done)) , s<s z<s) (skip (keep done) , z<s) = refl
      lem Φ (keep (keep (keep (skip done))) , s<s (s<s z<s)) (keep (skip (keep done)) , s<s z<s) (skip (skip t3001') , _) = ⊥-elim (noTh z<s t3001')
      lem Φ (keep (keep (keep (skip done))) , s<s (s<s z<s)) (keep (skip (skip t2001')) , _) g = ⊥-elim (noTh z<s t2001')
      lem Φ (keep (keep (keep (skip done))) , s<s (s<s z<s)) (skip (keep (keep done)) , s<s z<s) (keep (skip done) , z<s) = refl
      lem Φ (keep (keep (keep (skip done))) , s<s (s<s z<s)) (skip (keep (keep done)) , s<s z<s) (skip (keep done) , z<s) = refl
      lem Φ (keep (keep (keep (skip done))) , s<s (s<s z<s)) (skip (keep (keep done)) , s<s z<s) (skip (skip t3001') , _) = ⊥-elim (noTh z<s t3001')
      lem Φ (keep (keep (keep (skip done))) , s<s (s<s z<s)) (skip (keep (skip t2002')) , _) g = ⊥-elim (noTh z<s t2002')
      lem Φ (keep (keep (keep (skip done))) , s<s (s<s z<s)) (skip (skip t2003') , _) g = ⊥-elim (noTh (s<s z<s) t2003')
      lem Φ (keep (keep (skip (keep done))) , s<s (s<s z<s)) (keep (keep (skip done)) , s<s z<s) (keep (skip done) , z<s) = refl
      lem Φ (keep (keep (skip (keep done))) , s<s (s<s z<s)) (keep (keep (skip done)) , s<s z<s) (skip (keep done) , z<s) = refl
      lem Φ (keep (keep (skip (keep done))) , s<s (s<s z<s)) (keep (keep (skip done)) , s<s z<s) (skip (skip t3001') , _) = ⊥-elim (noTh z<s t3001')
      lem Φ (keep (keep (skip (keep done))) , s<s (s<s z<s)) (keep (skip (keep done)) , s<s z<s) (keep (skip done) , z<s) = refl
      lem Φ (keep (keep (skip (keep done))) , s<s (s<s z<s)) (keep (skip (keep done)) , s<s z<s) (skip (keep done) , z<s) = refl
      lem Φ (keep (keep (skip (keep done))) , s<s (s<s z<s)) (keep (skip (keep done)) , s<s z<s) (skip (skip t3001') , _) = ⊥-elim (noTh z<s t3001')
      lem Φ (keep (keep (skip (keep done))) , s<s (s<s z<s)) (keep (skip (skip t2001')) , _) g = ⊥-elim (noTh z<s t2001')
      lem Φ (keep (keep (skip (keep done))) , s<s (s<s z<s)) (skip (keep (keep done)) , s<s z<s) (keep (skip done) , z<s) = refl
      lem Φ (keep (keep (skip (keep done))) , s<s (s<s z<s)) (skip (keep (keep done)) , s<s z<s) (skip (keep done) , z<s) = refl
      lem Φ (keep (keep (skip (keep done))) , s<s (s<s z<s)) (skip (keep (keep done)) , s<s z<s) (skip (skip t3001') , _) = ⊥-elim (noTh z<s t3001')
      lem Φ (keep (keep (skip (keep done))) , s<s (s<s z<s)) (skip (keep (skip t2002')) , _) g = ⊥-elim (noTh z<s t2002')
      lem Φ (keep (keep (skip (keep done))) , s<s (s<s z<s)) (skip (skip t2003') , _) g = ⊥-elim (noTh (s<s z<s) t2003')
      lem Φ (keep (keep (skip (skip t1001'))) , _) f g = ⊥-elim (noTh z<s t1001')
      lem Φ (keep (skip (keep (keep done))) , s<s (s<s z<s)) (keep (keep (skip done)) , s<s z<s) (keep (skip done) , z<s) = refl
      lem Φ (keep (skip (keep (keep done))) , s<s (s<s z<s)) (keep (keep (skip done)) , s<s z<s) (skip (keep done) , z<s) = refl
      lem Φ (keep (skip (keep (keep done))) , s<s (s<s z<s)) (keep (keep (skip done)) , s<s z<s) (skip (skip t3001') , _) = ⊥-elim (noTh z<s t3001')
      lem Φ (keep (skip (keep (keep done))) , s<s (s<s z<s)) (keep (skip (keep done)) , s<s z<s) (keep (skip done) , z<s) = refl
      lem Φ (keep (skip (keep (keep done))) , s<s (s<s z<s)) (keep (skip (keep done)) , s<s z<s) (skip (keep done) , z<s) = refl
      lem Φ (keep (skip (keep (keep done))) , s<s (s<s z<s)) (keep (skip (keep done)) , s<s z<s) (skip (skip t3001') , _) = ⊥-elim (noTh z<s t3001')
      lem Φ (keep (skip (keep (keep done))) , s<s (s<s z<s)) (keep (skip (skip t2001')) , _) g = ⊥-elim (noTh z<s t2001')
      lem Φ (keep (skip (keep (keep done))) , s<s (s<s z<s)) (skip (keep (keep done)) , s<s z<s) (keep (skip done) , z<s) = refl
      lem Φ (keep (skip (keep (keep done))) , s<s (s<s z<s)) (skip (keep (keep done)) , s<s z<s) (skip (keep done) , z<s) = refl
      lem Φ (keep (skip (keep (keep done))) , s<s (s<s z<s)) (skip (keep (keep done)) , s<s z<s) (skip (skip t3001') , _) = ⊥-elim (noTh z<s t3001')
      lem Φ (keep (skip (keep (keep done))) , s<s (s<s z<s)) (skip (keep (skip t2002')) , _) g = ⊥-elim (noTh z<s t2002')
      lem Φ (keep (skip (keep (keep done))) , s<s (s<s z<s)) (skip (skip t2003') , _) g = ⊥-elim (noTh (s<s z<s) t2003')
      lem Φ (keep (skip (keep (skip t1002'))) , _) f g = ⊥-elim (noTh z<s t1002')
      lem Φ (keep (skip (skip t1003')) , _) f g = ⊥-elim (noTh (s<s z<s) t1003')
      lem Φ (skip (keep (keep (keep done))) , s<s (s<s z<s)) (keep (keep (skip done)) , s<s z<s) (keep (skip done) , z<s) = refl
      lem Φ (skip (keep (keep (keep done))) , s<s (s<s z<s)) (keep (keep (skip done)) , s<s z<s) (skip (keep done) , z<s) = refl
      lem Φ (skip (keep (keep (keep done))) , s<s (s<s z<s)) (keep (keep (skip done)) , s<s z<s) (skip (skip t3001') , _) = ⊥-elim (noTh z<s t3001')
      lem Φ (skip (keep (keep (keep done))) , s<s (s<s z<s)) (keep (skip (keep done)) , s<s z<s) (keep (skip done) , z<s) = refl
      lem Φ (skip (keep (keep (keep done))) , s<s (s<s z<s)) (keep (skip (keep done)) , s<s z<s) (skip (keep done) , z<s) = refl
      lem Φ (skip (keep (keep (keep done))) , s<s (s<s z<s)) (keep (skip (keep done)) , s<s z<s) (skip (skip t3001') , _) = ⊥-elim (noTh z<s t3001')
      lem Φ (skip (keep (keep (keep done))) , s<s (s<s z<s)) (keep (skip (skip t2001')) , _) g = ⊥-elim (noTh z<s t2001')
      lem Φ (skip (keep (keep (keep done))) , s<s (s<s z<s)) (skip (keep (keep done)) , s<s z<s) (keep (skip done) , z<s) = refl
      lem Φ (skip (keep (keep (keep done))) , s<s (s<s z<s)) (skip (keep (keep done)) , s<s z<s) (skip (keep done) , z<s) = refl
      lem Φ (skip (keep (keep (keep done))) , s<s (s<s z<s)) (skip (keep (keep done)) , s<s z<s) (skip (skip t3001') , _) = ⊥-elim (noTh z<s t3001')
      lem Φ (skip (keep (keep (keep done))) , s<s (s<s z<s)) (skip (keep (skip t2002')) , _) g = ⊥-elim (noTh z<s t2002')
      lem Φ (skip (keep (keep (keep done))) , s<s (s<s z<s)) (skip (skip t2003') , _) g = ⊥-elim (noTh (s<s z<s) t2003')
      lem Φ (skip (keep (keep (skip t1004'))) , _) f g = ⊥-elim (noTh z<s t1004')
      lem Φ (skip (keep (skip t1005')) , _) f g = ⊥-elim (noTh (s<s z<s) t1005')
      lem Φ (skip (skip t1006') , _) f g = ⊥-elim (noTh (s<s (s<s z<s)) t1006')
