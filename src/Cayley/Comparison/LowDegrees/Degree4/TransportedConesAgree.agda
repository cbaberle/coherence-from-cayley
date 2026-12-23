{-# OPTIONS --without-K #-}

------------------------------------------------------------------------
-- At closed flags the transports compute away, so the cones with transported
-- cubes are equivalent to the cones with plain cubes.
--
-- The two kinds of cone are those of Degree4.TransportedCones (ConeT) and of
-- Degree4.TruncatedData2 (Cone2, with the cubes of
-- Degree4.FlagCubes.ConeCubeAt).
--
-- At a closed flag Degree4.TransportedCones's transports along the
-- associativity paths of thinnings and the pentagonator compute to refl, and
-- both cubes are CubeT of the same data, so each of the 120 clauses is
-- ≃-refl.
--
--   coneBridge : (L : Data1 3) → ConeT L ≃ Cone2 L
------------------------------------------------------------------------

module Cayley.Comparison.LowDegrees.Degree4.TransportedConesAgree where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences
open import Cayley.Instances.SemiSimplicialTypes using (z<s ; s<s)
open import Cayley.Comparison.DependentSide.Thinnings
open import Cayley.Comparison.LowDegrees.TruncatedData1
open import Cayley.Comparison.LowDegrees.Degree4.FlagCubes using (ConeCubeAt ; FlagK ; FlagH ; FlagF ; FlagG ; noTh)
open import Cayley.Comparison.LowDegrees.Degree4.TruncatedData2 using (Cone2)
open import Cayley.Comparison.LowDegrees.Degree4.TransportedCones using (CubeCaseL ; ConeT)

bridge : (L : Data1 3) (c : Cone1Of L) (k : FlagK) (h : FlagH) (f : FlagF) (g : FlagG)
       → CubeCaseL L c k h f g ≃ ConeCubeAt L c k h f g
bridge (Xs , G , Ψ , Θ) (cm , cΛ , cΘ) (keep (keep (keep (keep (skip done)))) , s<s (s<s (s<s z<s))) (keep (keep (keep (skip done))) , s<s (s<s z<s)) (keep (keep (skip done)) , s<s z<s) (keep (skip done) , z<s) = ≃-refl
bridge (Xs , G , Ψ , Θ) (cm , cΛ , cΘ) (keep (keep (keep (keep (skip done)))) , s<s (s<s (s<s z<s))) (keep (keep (keep (skip done))) , s<s (s<s z<s)) (keep (keep (skip done)) , s<s z<s) (skip (keep done) , z<s) = ≃-refl
bridge L c (keep (keep (keep (keep (skip done)))) , s<s (s<s (s<s z<s))) (keep (keep (keep (skip done))) , s<s (s<s z<s)) (keep (keep (skip done)) , s<s z<s) (skip (skip t401') , _) = ⊥-elim (noTh z<s t401')
bridge (Xs , G , Ψ , Θ) (cm , cΛ , cΘ) (keep (keep (keep (keep (skip done)))) , s<s (s<s (s<s z<s))) (keep (keep (keep (skip done))) , s<s (s<s z<s)) (keep (skip (keep done)) , s<s z<s) (keep (skip done) , z<s) = ≃-refl
bridge (Xs , G , Ψ , Θ) (cm , cΛ , cΘ) (keep (keep (keep (keep (skip done)))) , s<s (s<s (s<s z<s))) (keep (keep (keep (skip done))) , s<s (s<s z<s)) (keep (skip (keep done)) , s<s z<s) (skip (keep done) , z<s) = ≃-refl
bridge L c (keep (keep (keep (keep (skip done)))) , s<s (s<s (s<s z<s))) (keep (keep (keep (skip done))) , s<s (s<s z<s)) (keep (skip (keep done)) , s<s z<s) (skip (skip t401') , _) = ⊥-elim (noTh z<s t401')
bridge L c (keep (keep (keep (keep (skip done)))) , s<s (s<s (s<s z<s))) (keep (keep (keep (skip done))) , s<s (s<s z<s)) (keep (skip (skip t301')) , _) g = ⊥-elim (noTh z<s t301')
bridge (Xs , G , Ψ , Θ) (cm , cΛ , cΘ) (keep (keep (keep (keep (skip done)))) , s<s (s<s (s<s z<s))) (keep (keep (keep (skip done))) , s<s (s<s z<s)) (skip (keep (keep done)) , s<s z<s) (keep (skip done) , z<s) = ≃-refl
bridge (Xs , G , Ψ , Θ) (cm , cΛ , cΘ) (keep (keep (keep (keep (skip done)))) , s<s (s<s (s<s z<s))) (keep (keep (keep (skip done))) , s<s (s<s z<s)) (skip (keep (keep done)) , s<s z<s) (skip (keep done) , z<s) = ≃-refl
bridge L c (keep (keep (keep (keep (skip done)))) , s<s (s<s (s<s z<s))) (keep (keep (keep (skip done))) , s<s (s<s z<s)) (skip (keep (keep done)) , s<s z<s) (skip (skip t401') , _) = ⊥-elim (noTh z<s t401')
bridge L c (keep (keep (keep (keep (skip done)))) , s<s (s<s (s<s z<s))) (keep (keep (keep (skip done))) , s<s (s<s z<s)) (skip (keep (skip t302')) , _) g = ⊥-elim (noTh z<s t302')
bridge L c (keep (keep (keep (keep (skip done)))) , s<s (s<s (s<s z<s))) (keep (keep (keep (skip done))) , s<s (s<s z<s)) (skip (skip t303') , _) g = ⊥-elim (noTh (s<s z<s) t303')
bridge (Xs , G , Ψ , Θ) (cm , cΛ , cΘ) (keep (keep (keep (keep (skip done)))) , s<s (s<s (s<s z<s))) (keep (keep (skip (keep done))) , s<s (s<s z<s)) (keep (keep (skip done)) , s<s z<s) (keep (skip done) , z<s) = ≃-refl
bridge (Xs , G , Ψ , Θ) (cm , cΛ , cΘ) (keep (keep (keep (keep (skip done)))) , s<s (s<s (s<s z<s))) (keep (keep (skip (keep done))) , s<s (s<s z<s)) (keep (keep (skip done)) , s<s z<s) (skip (keep done) , z<s) = ≃-refl
bridge L c (keep (keep (keep (keep (skip done)))) , s<s (s<s (s<s z<s))) (keep (keep (skip (keep done))) , s<s (s<s z<s)) (keep (keep (skip done)) , s<s z<s) (skip (skip t401') , _) = ⊥-elim (noTh z<s t401')
bridge (Xs , G , Ψ , Θ) (cm , cΛ , cΘ) (keep (keep (keep (keep (skip done)))) , s<s (s<s (s<s z<s))) (keep (keep (skip (keep done))) , s<s (s<s z<s)) (keep (skip (keep done)) , s<s z<s) (keep (skip done) , z<s) = ≃-refl
bridge (Xs , G , Ψ , Θ) (cm , cΛ , cΘ) (keep (keep (keep (keep (skip done)))) , s<s (s<s (s<s z<s))) (keep (keep (skip (keep done))) , s<s (s<s z<s)) (keep (skip (keep done)) , s<s z<s) (skip (keep done) , z<s) = ≃-refl
bridge L c (keep (keep (keep (keep (skip done)))) , s<s (s<s (s<s z<s))) (keep (keep (skip (keep done))) , s<s (s<s z<s)) (keep (skip (keep done)) , s<s z<s) (skip (skip t401') , _) = ⊥-elim (noTh z<s t401')
bridge L c (keep (keep (keep (keep (skip done)))) , s<s (s<s (s<s z<s))) (keep (keep (skip (keep done))) , s<s (s<s z<s)) (keep (skip (skip t301')) , _) g = ⊥-elim (noTh z<s t301')
bridge (Xs , G , Ψ , Θ) (cm , cΛ , cΘ) (keep (keep (keep (keep (skip done)))) , s<s (s<s (s<s z<s))) (keep (keep (skip (keep done))) , s<s (s<s z<s)) (skip (keep (keep done)) , s<s z<s) (keep (skip done) , z<s) = ≃-refl
bridge (Xs , G , Ψ , Θ) (cm , cΛ , cΘ) (keep (keep (keep (keep (skip done)))) , s<s (s<s (s<s z<s))) (keep (keep (skip (keep done))) , s<s (s<s z<s)) (skip (keep (keep done)) , s<s z<s) (skip (keep done) , z<s) = ≃-refl
bridge L c (keep (keep (keep (keep (skip done)))) , s<s (s<s (s<s z<s))) (keep (keep (skip (keep done))) , s<s (s<s z<s)) (skip (keep (keep done)) , s<s z<s) (skip (skip t401') , _) = ⊥-elim (noTh z<s t401')
bridge L c (keep (keep (keep (keep (skip done)))) , s<s (s<s (s<s z<s))) (keep (keep (skip (keep done))) , s<s (s<s z<s)) (skip (keep (skip t302')) , _) g = ⊥-elim (noTh z<s t302')
bridge L c (keep (keep (keep (keep (skip done)))) , s<s (s<s (s<s z<s))) (keep (keep (skip (keep done))) , s<s (s<s z<s)) (skip (skip t303') , _) g = ⊥-elim (noTh (s<s z<s) t303')
bridge L c (keep (keep (keep (keep (skip done)))) , s<s (s<s (s<s z<s))) (keep (keep (skip (skip t201'))) , _) f g = ⊥-elim (noTh z<s t201')
bridge (Xs , G , Ψ , Θ) (cm , cΛ , cΘ) (keep (keep (keep (keep (skip done)))) , s<s (s<s (s<s z<s))) (keep (skip (keep (keep done))) , s<s (s<s z<s)) (keep (keep (skip done)) , s<s z<s) (keep (skip done) , z<s) = ≃-refl
bridge (Xs , G , Ψ , Θ) (cm , cΛ , cΘ) (keep (keep (keep (keep (skip done)))) , s<s (s<s (s<s z<s))) (keep (skip (keep (keep done))) , s<s (s<s z<s)) (keep (keep (skip done)) , s<s z<s) (skip (keep done) , z<s) = ≃-refl
bridge L c (keep (keep (keep (keep (skip done)))) , s<s (s<s (s<s z<s))) (keep (skip (keep (keep done))) , s<s (s<s z<s)) (keep (keep (skip done)) , s<s z<s) (skip (skip t401') , _) = ⊥-elim (noTh z<s t401')
bridge (Xs , G , Ψ , Θ) (cm , cΛ , cΘ) (keep (keep (keep (keep (skip done)))) , s<s (s<s (s<s z<s))) (keep (skip (keep (keep done))) , s<s (s<s z<s)) (keep (skip (keep done)) , s<s z<s) (keep (skip done) , z<s) = ≃-refl
bridge (Xs , G , Ψ , Θ) (cm , cΛ , cΘ) (keep (keep (keep (keep (skip done)))) , s<s (s<s (s<s z<s))) (keep (skip (keep (keep done))) , s<s (s<s z<s)) (keep (skip (keep done)) , s<s z<s) (skip (keep done) , z<s) = ≃-refl
bridge L c (keep (keep (keep (keep (skip done)))) , s<s (s<s (s<s z<s))) (keep (skip (keep (keep done))) , s<s (s<s z<s)) (keep (skip (keep done)) , s<s z<s) (skip (skip t401') , _) = ⊥-elim (noTh z<s t401')
bridge L c (keep (keep (keep (keep (skip done)))) , s<s (s<s (s<s z<s))) (keep (skip (keep (keep done))) , s<s (s<s z<s)) (keep (skip (skip t301')) , _) g = ⊥-elim (noTh z<s t301')
bridge (Xs , G , Ψ , Θ) (cm , cΛ , cΘ) (keep (keep (keep (keep (skip done)))) , s<s (s<s (s<s z<s))) (keep (skip (keep (keep done))) , s<s (s<s z<s)) (skip (keep (keep done)) , s<s z<s) (keep (skip done) , z<s) = ≃-refl
bridge (Xs , G , Ψ , Θ) (cm , cΛ , cΘ) (keep (keep (keep (keep (skip done)))) , s<s (s<s (s<s z<s))) (keep (skip (keep (keep done))) , s<s (s<s z<s)) (skip (keep (keep done)) , s<s z<s) (skip (keep done) , z<s) = ≃-refl
bridge L c (keep (keep (keep (keep (skip done)))) , s<s (s<s (s<s z<s))) (keep (skip (keep (keep done))) , s<s (s<s z<s)) (skip (keep (keep done)) , s<s z<s) (skip (skip t401') , _) = ⊥-elim (noTh z<s t401')
bridge L c (keep (keep (keep (keep (skip done)))) , s<s (s<s (s<s z<s))) (keep (skip (keep (keep done))) , s<s (s<s z<s)) (skip (keep (skip t302')) , _) g = ⊥-elim (noTh z<s t302')
bridge L c (keep (keep (keep (keep (skip done)))) , s<s (s<s (s<s z<s))) (keep (skip (keep (keep done))) , s<s (s<s z<s)) (skip (skip t303') , _) g = ⊥-elim (noTh (s<s z<s) t303')
bridge L c (keep (keep (keep (keep (skip done)))) , s<s (s<s (s<s z<s))) (keep (skip (keep (skip t202'))) , _) f g = ⊥-elim (noTh z<s t202')
bridge L c (keep (keep (keep (keep (skip done)))) , s<s (s<s (s<s z<s))) (keep (skip (skip t203')) , _) f g = ⊥-elim (noTh (s<s z<s) t203')
bridge (Xs , G , Ψ , Θ) (cm , cΛ , cΘ) (keep (keep (keep (keep (skip done)))) , s<s (s<s (s<s z<s))) (skip (keep (keep (keep done))) , s<s (s<s z<s)) (keep (keep (skip done)) , s<s z<s) (keep (skip done) , z<s) = ≃-refl
bridge (Xs , G , Ψ , Θ) (cm , cΛ , cΘ) (keep (keep (keep (keep (skip done)))) , s<s (s<s (s<s z<s))) (skip (keep (keep (keep done))) , s<s (s<s z<s)) (keep (keep (skip done)) , s<s z<s) (skip (keep done) , z<s) = ≃-refl
bridge L c (keep (keep (keep (keep (skip done)))) , s<s (s<s (s<s z<s))) (skip (keep (keep (keep done))) , s<s (s<s z<s)) (keep (keep (skip done)) , s<s z<s) (skip (skip t401') , _) = ⊥-elim (noTh z<s t401')
bridge (Xs , G , Ψ , Θ) (cm , cΛ , cΘ) (keep (keep (keep (keep (skip done)))) , s<s (s<s (s<s z<s))) (skip (keep (keep (keep done))) , s<s (s<s z<s)) (keep (skip (keep done)) , s<s z<s) (keep (skip done) , z<s) = ≃-refl
bridge (Xs , G , Ψ , Θ) (cm , cΛ , cΘ) (keep (keep (keep (keep (skip done)))) , s<s (s<s (s<s z<s))) (skip (keep (keep (keep done))) , s<s (s<s z<s)) (keep (skip (keep done)) , s<s z<s) (skip (keep done) , z<s) = ≃-refl
bridge L c (keep (keep (keep (keep (skip done)))) , s<s (s<s (s<s z<s))) (skip (keep (keep (keep done))) , s<s (s<s z<s)) (keep (skip (keep done)) , s<s z<s) (skip (skip t401') , _) = ⊥-elim (noTh z<s t401')
bridge L c (keep (keep (keep (keep (skip done)))) , s<s (s<s (s<s z<s))) (skip (keep (keep (keep done))) , s<s (s<s z<s)) (keep (skip (skip t301')) , _) g = ⊥-elim (noTh z<s t301')
bridge (Xs , G , Ψ , Θ) (cm , cΛ , cΘ) (keep (keep (keep (keep (skip done)))) , s<s (s<s (s<s z<s))) (skip (keep (keep (keep done))) , s<s (s<s z<s)) (skip (keep (keep done)) , s<s z<s) (keep (skip done) , z<s) = ≃-refl
bridge (Xs , G , Ψ , Θ) (cm , cΛ , cΘ) (keep (keep (keep (keep (skip done)))) , s<s (s<s (s<s z<s))) (skip (keep (keep (keep done))) , s<s (s<s z<s)) (skip (keep (keep done)) , s<s z<s) (skip (keep done) , z<s) = ≃-refl
bridge L c (keep (keep (keep (keep (skip done)))) , s<s (s<s (s<s z<s))) (skip (keep (keep (keep done))) , s<s (s<s z<s)) (skip (keep (keep done)) , s<s z<s) (skip (skip t401') , _) = ⊥-elim (noTh z<s t401')
bridge L c (keep (keep (keep (keep (skip done)))) , s<s (s<s (s<s z<s))) (skip (keep (keep (keep done))) , s<s (s<s z<s)) (skip (keep (skip t302')) , _) g = ⊥-elim (noTh z<s t302')
bridge L c (keep (keep (keep (keep (skip done)))) , s<s (s<s (s<s z<s))) (skip (keep (keep (keep done))) , s<s (s<s z<s)) (skip (skip t303') , _) g = ⊥-elim (noTh (s<s z<s) t303')
bridge L c (keep (keep (keep (keep (skip done)))) , s<s (s<s (s<s z<s))) (skip (keep (keep (skip t204'))) , _) f g = ⊥-elim (noTh z<s t204')
bridge L c (keep (keep (keep (keep (skip done)))) , s<s (s<s (s<s z<s))) (skip (keep (skip t205')) , _) f g = ⊥-elim (noTh (s<s z<s) t205')
bridge L c (keep (keep (keep (keep (skip done)))) , s<s (s<s (s<s z<s))) (skip (skip t206') , _) f g = ⊥-elim (noTh (s<s (s<s z<s)) t206')
bridge (Xs , G , Ψ , Θ) (cm , cΛ , cΘ) (keep (keep (keep (skip (keep done)))) , s<s (s<s (s<s z<s))) (keep (keep (keep (skip done))) , s<s (s<s z<s)) (keep (keep (skip done)) , s<s z<s) (keep (skip done) , z<s) = ≃-refl
bridge (Xs , G , Ψ , Θ) (cm , cΛ , cΘ) (keep (keep (keep (skip (keep done)))) , s<s (s<s (s<s z<s))) (keep (keep (keep (skip done))) , s<s (s<s z<s)) (keep (keep (skip done)) , s<s z<s) (skip (keep done) , z<s) = ≃-refl
bridge L c (keep (keep (keep (skip (keep done)))) , s<s (s<s (s<s z<s))) (keep (keep (keep (skip done))) , s<s (s<s z<s)) (keep (keep (skip done)) , s<s z<s) (skip (skip t401') , _) = ⊥-elim (noTh z<s t401')
bridge (Xs , G , Ψ , Θ) (cm , cΛ , cΘ) (keep (keep (keep (skip (keep done)))) , s<s (s<s (s<s z<s))) (keep (keep (keep (skip done))) , s<s (s<s z<s)) (keep (skip (keep done)) , s<s z<s) (keep (skip done) , z<s) = ≃-refl
bridge (Xs , G , Ψ , Θ) (cm , cΛ , cΘ) (keep (keep (keep (skip (keep done)))) , s<s (s<s (s<s z<s))) (keep (keep (keep (skip done))) , s<s (s<s z<s)) (keep (skip (keep done)) , s<s z<s) (skip (keep done) , z<s) = ≃-refl
bridge L c (keep (keep (keep (skip (keep done)))) , s<s (s<s (s<s z<s))) (keep (keep (keep (skip done))) , s<s (s<s z<s)) (keep (skip (keep done)) , s<s z<s) (skip (skip t401') , _) = ⊥-elim (noTh z<s t401')
bridge L c (keep (keep (keep (skip (keep done)))) , s<s (s<s (s<s z<s))) (keep (keep (keep (skip done))) , s<s (s<s z<s)) (keep (skip (skip t301')) , _) g = ⊥-elim (noTh z<s t301')
bridge (Xs , G , Ψ , Θ) (cm , cΛ , cΘ) (keep (keep (keep (skip (keep done)))) , s<s (s<s (s<s z<s))) (keep (keep (keep (skip done))) , s<s (s<s z<s)) (skip (keep (keep done)) , s<s z<s) (keep (skip done) , z<s) = ≃-refl
bridge (Xs , G , Ψ , Θ) (cm , cΛ , cΘ) (keep (keep (keep (skip (keep done)))) , s<s (s<s (s<s z<s))) (keep (keep (keep (skip done))) , s<s (s<s z<s)) (skip (keep (keep done)) , s<s z<s) (skip (keep done) , z<s) = ≃-refl
bridge L c (keep (keep (keep (skip (keep done)))) , s<s (s<s (s<s z<s))) (keep (keep (keep (skip done))) , s<s (s<s z<s)) (skip (keep (keep done)) , s<s z<s) (skip (skip t401') , _) = ⊥-elim (noTh z<s t401')
bridge L c (keep (keep (keep (skip (keep done)))) , s<s (s<s (s<s z<s))) (keep (keep (keep (skip done))) , s<s (s<s z<s)) (skip (keep (skip t302')) , _) g = ⊥-elim (noTh z<s t302')
bridge L c (keep (keep (keep (skip (keep done)))) , s<s (s<s (s<s z<s))) (keep (keep (keep (skip done))) , s<s (s<s z<s)) (skip (skip t303') , _) g = ⊥-elim (noTh (s<s z<s) t303')
bridge (Xs , G , Ψ , Θ) (cm , cΛ , cΘ) (keep (keep (keep (skip (keep done)))) , s<s (s<s (s<s z<s))) (keep (keep (skip (keep done))) , s<s (s<s z<s)) (keep (keep (skip done)) , s<s z<s) (keep (skip done) , z<s) = ≃-refl
bridge (Xs , G , Ψ , Θ) (cm , cΛ , cΘ) (keep (keep (keep (skip (keep done)))) , s<s (s<s (s<s z<s))) (keep (keep (skip (keep done))) , s<s (s<s z<s)) (keep (keep (skip done)) , s<s z<s) (skip (keep done) , z<s) = ≃-refl
bridge L c (keep (keep (keep (skip (keep done)))) , s<s (s<s (s<s z<s))) (keep (keep (skip (keep done))) , s<s (s<s z<s)) (keep (keep (skip done)) , s<s z<s) (skip (skip t401') , _) = ⊥-elim (noTh z<s t401')
bridge (Xs , G , Ψ , Θ) (cm , cΛ , cΘ) (keep (keep (keep (skip (keep done)))) , s<s (s<s (s<s z<s))) (keep (keep (skip (keep done))) , s<s (s<s z<s)) (keep (skip (keep done)) , s<s z<s) (keep (skip done) , z<s) = ≃-refl
bridge (Xs , G , Ψ , Θ) (cm , cΛ , cΘ) (keep (keep (keep (skip (keep done)))) , s<s (s<s (s<s z<s))) (keep (keep (skip (keep done))) , s<s (s<s z<s)) (keep (skip (keep done)) , s<s z<s) (skip (keep done) , z<s) = ≃-refl
bridge L c (keep (keep (keep (skip (keep done)))) , s<s (s<s (s<s z<s))) (keep (keep (skip (keep done))) , s<s (s<s z<s)) (keep (skip (keep done)) , s<s z<s) (skip (skip t401') , _) = ⊥-elim (noTh z<s t401')
bridge L c (keep (keep (keep (skip (keep done)))) , s<s (s<s (s<s z<s))) (keep (keep (skip (keep done))) , s<s (s<s z<s)) (keep (skip (skip t301')) , _) g = ⊥-elim (noTh z<s t301')
bridge (Xs , G , Ψ , Θ) (cm , cΛ , cΘ) (keep (keep (keep (skip (keep done)))) , s<s (s<s (s<s z<s))) (keep (keep (skip (keep done))) , s<s (s<s z<s)) (skip (keep (keep done)) , s<s z<s) (keep (skip done) , z<s) = ≃-refl
bridge (Xs , G , Ψ , Θ) (cm , cΛ , cΘ) (keep (keep (keep (skip (keep done)))) , s<s (s<s (s<s z<s))) (keep (keep (skip (keep done))) , s<s (s<s z<s)) (skip (keep (keep done)) , s<s z<s) (skip (keep done) , z<s) = ≃-refl
bridge L c (keep (keep (keep (skip (keep done)))) , s<s (s<s (s<s z<s))) (keep (keep (skip (keep done))) , s<s (s<s z<s)) (skip (keep (keep done)) , s<s z<s) (skip (skip t401') , _) = ⊥-elim (noTh z<s t401')
bridge L c (keep (keep (keep (skip (keep done)))) , s<s (s<s (s<s z<s))) (keep (keep (skip (keep done))) , s<s (s<s z<s)) (skip (keep (skip t302')) , _) g = ⊥-elim (noTh z<s t302')
bridge L c (keep (keep (keep (skip (keep done)))) , s<s (s<s (s<s z<s))) (keep (keep (skip (keep done))) , s<s (s<s z<s)) (skip (skip t303') , _) g = ⊥-elim (noTh (s<s z<s) t303')
bridge L c (keep (keep (keep (skip (keep done)))) , s<s (s<s (s<s z<s))) (keep (keep (skip (skip t201'))) , _) f g = ⊥-elim (noTh z<s t201')
bridge (Xs , G , Ψ , Θ) (cm , cΛ , cΘ) (keep (keep (keep (skip (keep done)))) , s<s (s<s (s<s z<s))) (keep (skip (keep (keep done))) , s<s (s<s z<s)) (keep (keep (skip done)) , s<s z<s) (keep (skip done) , z<s) = ≃-refl
bridge (Xs , G , Ψ , Θ) (cm , cΛ , cΘ) (keep (keep (keep (skip (keep done)))) , s<s (s<s (s<s z<s))) (keep (skip (keep (keep done))) , s<s (s<s z<s)) (keep (keep (skip done)) , s<s z<s) (skip (keep done) , z<s) = ≃-refl
bridge L c (keep (keep (keep (skip (keep done)))) , s<s (s<s (s<s z<s))) (keep (skip (keep (keep done))) , s<s (s<s z<s)) (keep (keep (skip done)) , s<s z<s) (skip (skip t401') , _) = ⊥-elim (noTh z<s t401')
bridge (Xs , G , Ψ , Θ) (cm , cΛ , cΘ) (keep (keep (keep (skip (keep done)))) , s<s (s<s (s<s z<s))) (keep (skip (keep (keep done))) , s<s (s<s z<s)) (keep (skip (keep done)) , s<s z<s) (keep (skip done) , z<s) = ≃-refl
bridge (Xs , G , Ψ , Θ) (cm , cΛ , cΘ) (keep (keep (keep (skip (keep done)))) , s<s (s<s (s<s z<s))) (keep (skip (keep (keep done))) , s<s (s<s z<s)) (keep (skip (keep done)) , s<s z<s) (skip (keep done) , z<s) = ≃-refl
bridge L c (keep (keep (keep (skip (keep done)))) , s<s (s<s (s<s z<s))) (keep (skip (keep (keep done))) , s<s (s<s z<s)) (keep (skip (keep done)) , s<s z<s) (skip (skip t401') , _) = ⊥-elim (noTh z<s t401')
bridge L c (keep (keep (keep (skip (keep done)))) , s<s (s<s (s<s z<s))) (keep (skip (keep (keep done))) , s<s (s<s z<s)) (keep (skip (skip t301')) , _) g = ⊥-elim (noTh z<s t301')
bridge (Xs , G , Ψ , Θ) (cm , cΛ , cΘ) (keep (keep (keep (skip (keep done)))) , s<s (s<s (s<s z<s))) (keep (skip (keep (keep done))) , s<s (s<s z<s)) (skip (keep (keep done)) , s<s z<s) (keep (skip done) , z<s) = ≃-refl
bridge (Xs , G , Ψ , Θ) (cm , cΛ , cΘ) (keep (keep (keep (skip (keep done)))) , s<s (s<s (s<s z<s))) (keep (skip (keep (keep done))) , s<s (s<s z<s)) (skip (keep (keep done)) , s<s z<s) (skip (keep done) , z<s) = ≃-refl
bridge L c (keep (keep (keep (skip (keep done)))) , s<s (s<s (s<s z<s))) (keep (skip (keep (keep done))) , s<s (s<s z<s)) (skip (keep (keep done)) , s<s z<s) (skip (skip t401') , _) = ⊥-elim (noTh z<s t401')
bridge L c (keep (keep (keep (skip (keep done)))) , s<s (s<s (s<s z<s))) (keep (skip (keep (keep done))) , s<s (s<s z<s)) (skip (keep (skip t302')) , _) g = ⊥-elim (noTh z<s t302')
bridge L c (keep (keep (keep (skip (keep done)))) , s<s (s<s (s<s z<s))) (keep (skip (keep (keep done))) , s<s (s<s z<s)) (skip (skip t303') , _) g = ⊥-elim (noTh (s<s z<s) t303')
bridge L c (keep (keep (keep (skip (keep done)))) , s<s (s<s (s<s z<s))) (keep (skip (keep (skip t202'))) , _) f g = ⊥-elim (noTh z<s t202')
bridge L c (keep (keep (keep (skip (keep done)))) , s<s (s<s (s<s z<s))) (keep (skip (skip t203')) , _) f g = ⊥-elim (noTh (s<s z<s) t203')
bridge (Xs , G , Ψ , Θ) (cm , cΛ , cΘ) (keep (keep (keep (skip (keep done)))) , s<s (s<s (s<s z<s))) (skip (keep (keep (keep done))) , s<s (s<s z<s)) (keep (keep (skip done)) , s<s z<s) (keep (skip done) , z<s) = ≃-refl
bridge (Xs , G , Ψ , Θ) (cm , cΛ , cΘ) (keep (keep (keep (skip (keep done)))) , s<s (s<s (s<s z<s))) (skip (keep (keep (keep done))) , s<s (s<s z<s)) (keep (keep (skip done)) , s<s z<s) (skip (keep done) , z<s) = ≃-refl
bridge L c (keep (keep (keep (skip (keep done)))) , s<s (s<s (s<s z<s))) (skip (keep (keep (keep done))) , s<s (s<s z<s)) (keep (keep (skip done)) , s<s z<s) (skip (skip t401') , _) = ⊥-elim (noTh z<s t401')
bridge (Xs , G , Ψ , Θ) (cm , cΛ , cΘ) (keep (keep (keep (skip (keep done)))) , s<s (s<s (s<s z<s))) (skip (keep (keep (keep done))) , s<s (s<s z<s)) (keep (skip (keep done)) , s<s z<s) (keep (skip done) , z<s) = ≃-refl
bridge (Xs , G , Ψ , Θ) (cm , cΛ , cΘ) (keep (keep (keep (skip (keep done)))) , s<s (s<s (s<s z<s))) (skip (keep (keep (keep done))) , s<s (s<s z<s)) (keep (skip (keep done)) , s<s z<s) (skip (keep done) , z<s) = ≃-refl
bridge L c (keep (keep (keep (skip (keep done)))) , s<s (s<s (s<s z<s))) (skip (keep (keep (keep done))) , s<s (s<s z<s)) (keep (skip (keep done)) , s<s z<s) (skip (skip t401') , _) = ⊥-elim (noTh z<s t401')
bridge L c (keep (keep (keep (skip (keep done)))) , s<s (s<s (s<s z<s))) (skip (keep (keep (keep done))) , s<s (s<s z<s)) (keep (skip (skip t301')) , _) g = ⊥-elim (noTh z<s t301')
bridge (Xs , G , Ψ , Θ) (cm , cΛ , cΘ) (keep (keep (keep (skip (keep done)))) , s<s (s<s (s<s z<s))) (skip (keep (keep (keep done))) , s<s (s<s z<s)) (skip (keep (keep done)) , s<s z<s) (keep (skip done) , z<s) = ≃-refl
bridge (Xs , G , Ψ , Θ) (cm , cΛ , cΘ) (keep (keep (keep (skip (keep done)))) , s<s (s<s (s<s z<s))) (skip (keep (keep (keep done))) , s<s (s<s z<s)) (skip (keep (keep done)) , s<s z<s) (skip (keep done) , z<s) = ≃-refl
bridge L c (keep (keep (keep (skip (keep done)))) , s<s (s<s (s<s z<s))) (skip (keep (keep (keep done))) , s<s (s<s z<s)) (skip (keep (keep done)) , s<s z<s) (skip (skip t401') , _) = ⊥-elim (noTh z<s t401')
bridge L c (keep (keep (keep (skip (keep done)))) , s<s (s<s (s<s z<s))) (skip (keep (keep (keep done))) , s<s (s<s z<s)) (skip (keep (skip t302')) , _) g = ⊥-elim (noTh z<s t302')
bridge L c (keep (keep (keep (skip (keep done)))) , s<s (s<s (s<s z<s))) (skip (keep (keep (keep done))) , s<s (s<s z<s)) (skip (skip t303') , _) g = ⊥-elim (noTh (s<s z<s) t303')
bridge L c (keep (keep (keep (skip (keep done)))) , s<s (s<s (s<s z<s))) (skip (keep (keep (skip t204'))) , _) f g = ⊥-elim (noTh z<s t204')
bridge L c (keep (keep (keep (skip (keep done)))) , s<s (s<s (s<s z<s))) (skip (keep (skip t205')) , _) f g = ⊥-elim (noTh (s<s z<s) t205')
bridge L c (keep (keep (keep (skip (keep done)))) , s<s (s<s (s<s z<s))) (skip (skip t206') , _) f g = ⊥-elim (noTh (s<s (s<s z<s)) t206')
bridge L c (keep (keep (keep (skip (skip t101')))) , _) h f g = ⊥-elim (noTh z<s t101')
bridge (Xs , G , Ψ , Θ) (cm , cΛ , cΘ) (keep (keep (skip (keep (keep done)))) , s<s (s<s (s<s z<s))) (keep (keep (keep (skip done))) , s<s (s<s z<s)) (keep (keep (skip done)) , s<s z<s) (keep (skip done) , z<s) = ≃-refl
bridge (Xs , G , Ψ , Θ) (cm , cΛ , cΘ) (keep (keep (skip (keep (keep done)))) , s<s (s<s (s<s z<s))) (keep (keep (keep (skip done))) , s<s (s<s z<s)) (keep (keep (skip done)) , s<s z<s) (skip (keep done) , z<s) = ≃-refl
bridge L c (keep (keep (skip (keep (keep done)))) , s<s (s<s (s<s z<s))) (keep (keep (keep (skip done))) , s<s (s<s z<s)) (keep (keep (skip done)) , s<s z<s) (skip (skip t401') , _) = ⊥-elim (noTh z<s t401')
bridge (Xs , G , Ψ , Θ) (cm , cΛ , cΘ) (keep (keep (skip (keep (keep done)))) , s<s (s<s (s<s z<s))) (keep (keep (keep (skip done))) , s<s (s<s z<s)) (keep (skip (keep done)) , s<s z<s) (keep (skip done) , z<s) = ≃-refl
bridge (Xs , G , Ψ , Θ) (cm , cΛ , cΘ) (keep (keep (skip (keep (keep done)))) , s<s (s<s (s<s z<s))) (keep (keep (keep (skip done))) , s<s (s<s z<s)) (keep (skip (keep done)) , s<s z<s) (skip (keep done) , z<s) = ≃-refl
bridge L c (keep (keep (skip (keep (keep done)))) , s<s (s<s (s<s z<s))) (keep (keep (keep (skip done))) , s<s (s<s z<s)) (keep (skip (keep done)) , s<s z<s) (skip (skip t401') , _) = ⊥-elim (noTh z<s t401')
bridge L c (keep (keep (skip (keep (keep done)))) , s<s (s<s (s<s z<s))) (keep (keep (keep (skip done))) , s<s (s<s z<s)) (keep (skip (skip t301')) , _) g = ⊥-elim (noTh z<s t301')
bridge (Xs , G , Ψ , Θ) (cm , cΛ , cΘ) (keep (keep (skip (keep (keep done)))) , s<s (s<s (s<s z<s))) (keep (keep (keep (skip done))) , s<s (s<s z<s)) (skip (keep (keep done)) , s<s z<s) (keep (skip done) , z<s) = ≃-refl
bridge (Xs , G , Ψ , Θ) (cm , cΛ , cΘ) (keep (keep (skip (keep (keep done)))) , s<s (s<s (s<s z<s))) (keep (keep (keep (skip done))) , s<s (s<s z<s)) (skip (keep (keep done)) , s<s z<s) (skip (keep done) , z<s) = ≃-refl
bridge L c (keep (keep (skip (keep (keep done)))) , s<s (s<s (s<s z<s))) (keep (keep (keep (skip done))) , s<s (s<s z<s)) (skip (keep (keep done)) , s<s z<s) (skip (skip t401') , _) = ⊥-elim (noTh z<s t401')
bridge L c (keep (keep (skip (keep (keep done)))) , s<s (s<s (s<s z<s))) (keep (keep (keep (skip done))) , s<s (s<s z<s)) (skip (keep (skip t302')) , _) g = ⊥-elim (noTh z<s t302')
bridge L c (keep (keep (skip (keep (keep done)))) , s<s (s<s (s<s z<s))) (keep (keep (keep (skip done))) , s<s (s<s z<s)) (skip (skip t303') , _) g = ⊥-elim (noTh (s<s z<s) t303')
bridge (Xs , G , Ψ , Θ) (cm , cΛ , cΘ) (keep (keep (skip (keep (keep done)))) , s<s (s<s (s<s z<s))) (keep (keep (skip (keep done))) , s<s (s<s z<s)) (keep (keep (skip done)) , s<s z<s) (keep (skip done) , z<s) = ≃-refl
bridge (Xs , G , Ψ , Θ) (cm , cΛ , cΘ) (keep (keep (skip (keep (keep done)))) , s<s (s<s (s<s z<s))) (keep (keep (skip (keep done))) , s<s (s<s z<s)) (keep (keep (skip done)) , s<s z<s) (skip (keep done) , z<s) = ≃-refl
bridge L c (keep (keep (skip (keep (keep done)))) , s<s (s<s (s<s z<s))) (keep (keep (skip (keep done))) , s<s (s<s z<s)) (keep (keep (skip done)) , s<s z<s) (skip (skip t401') , _) = ⊥-elim (noTh z<s t401')
bridge (Xs , G , Ψ , Θ) (cm , cΛ , cΘ) (keep (keep (skip (keep (keep done)))) , s<s (s<s (s<s z<s))) (keep (keep (skip (keep done))) , s<s (s<s z<s)) (keep (skip (keep done)) , s<s z<s) (keep (skip done) , z<s) = ≃-refl
bridge (Xs , G , Ψ , Θ) (cm , cΛ , cΘ) (keep (keep (skip (keep (keep done)))) , s<s (s<s (s<s z<s))) (keep (keep (skip (keep done))) , s<s (s<s z<s)) (keep (skip (keep done)) , s<s z<s) (skip (keep done) , z<s) = ≃-refl
bridge L c (keep (keep (skip (keep (keep done)))) , s<s (s<s (s<s z<s))) (keep (keep (skip (keep done))) , s<s (s<s z<s)) (keep (skip (keep done)) , s<s z<s) (skip (skip t401') , _) = ⊥-elim (noTh z<s t401')
bridge L c (keep (keep (skip (keep (keep done)))) , s<s (s<s (s<s z<s))) (keep (keep (skip (keep done))) , s<s (s<s z<s)) (keep (skip (skip t301')) , _) g = ⊥-elim (noTh z<s t301')
bridge (Xs , G , Ψ , Θ) (cm , cΛ , cΘ) (keep (keep (skip (keep (keep done)))) , s<s (s<s (s<s z<s))) (keep (keep (skip (keep done))) , s<s (s<s z<s)) (skip (keep (keep done)) , s<s z<s) (keep (skip done) , z<s) = ≃-refl
bridge (Xs , G , Ψ , Θ) (cm , cΛ , cΘ) (keep (keep (skip (keep (keep done)))) , s<s (s<s (s<s z<s))) (keep (keep (skip (keep done))) , s<s (s<s z<s)) (skip (keep (keep done)) , s<s z<s) (skip (keep done) , z<s) = ≃-refl
bridge L c (keep (keep (skip (keep (keep done)))) , s<s (s<s (s<s z<s))) (keep (keep (skip (keep done))) , s<s (s<s z<s)) (skip (keep (keep done)) , s<s z<s) (skip (skip t401') , _) = ⊥-elim (noTh z<s t401')
bridge L c (keep (keep (skip (keep (keep done)))) , s<s (s<s (s<s z<s))) (keep (keep (skip (keep done))) , s<s (s<s z<s)) (skip (keep (skip t302')) , _) g = ⊥-elim (noTh z<s t302')
bridge L c (keep (keep (skip (keep (keep done)))) , s<s (s<s (s<s z<s))) (keep (keep (skip (keep done))) , s<s (s<s z<s)) (skip (skip t303') , _) g = ⊥-elim (noTh (s<s z<s) t303')
bridge L c (keep (keep (skip (keep (keep done)))) , s<s (s<s (s<s z<s))) (keep (keep (skip (skip t201'))) , _) f g = ⊥-elim (noTh z<s t201')
bridge (Xs , G , Ψ , Θ) (cm , cΛ , cΘ) (keep (keep (skip (keep (keep done)))) , s<s (s<s (s<s z<s))) (keep (skip (keep (keep done))) , s<s (s<s z<s)) (keep (keep (skip done)) , s<s z<s) (keep (skip done) , z<s) = ≃-refl
bridge (Xs , G , Ψ , Θ) (cm , cΛ , cΘ) (keep (keep (skip (keep (keep done)))) , s<s (s<s (s<s z<s))) (keep (skip (keep (keep done))) , s<s (s<s z<s)) (keep (keep (skip done)) , s<s z<s) (skip (keep done) , z<s) = ≃-refl
bridge L c (keep (keep (skip (keep (keep done)))) , s<s (s<s (s<s z<s))) (keep (skip (keep (keep done))) , s<s (s<s z<s)) (keep (keep (skip done)) , s<s z<s) (skip (skip t401') , _) = ⊥-elim (noTh z<s t401')
bridge (Xs , G , Ψ , Θ) (cm , cΛ , cΘ) (keep (keep (skip (keep (keep done)))) , s<s (s<s (s<s z<s))) (keep (skip (keep (keep done))) , s<s (s<s z<s)) (keep (skip (keep done)) , s<s z<s) (keep (skip done) , z<s) = ≃-refl
bridge (Xs , G , Ψ , Θ) (cm , cΛ , cΘ) (keep (keep (skip (keep (keep done)))) , s<s (s<s (s<s z<s))) (keep (skip (keep (keep done))) , s<s (s<s z<s)) (keep (skip (keep done)) , s<s z<s) (skip (keep done) , z<s) = ≃-refl
bridge L c (keep (keep (skip (keep (keep done)))) , s<s (s<s (s<s z<s))) (keep (skip (keep (keep done))) , s<s (s<s z<s)) (keep (skip (keep done)) , s<s z<s) (skip (skip t401') , _) = ⊥-elim (noTh z<s t401')
bridge L c (keep (keep (skip (keep (keep done)))) , s<s (s<s (s<s z<s))) (keep (skip (keep (keep done))) , s<s (s<s z<s)) (keep (skip (skip t301')) , _) g = ⊥-elim (noTh z<s t301')
bridge (Xs , G , Ψ , Θ) (cm , cΛ , cΘ) (keep (keep (skip (keep (keep done)))) , s<s (s<s (s<s z<s))) (keep (skip (keep (keep done))) , s<s (s<s z<s)) (skip (keep (keep done)) , s<s z<s) (keep (skip done) , z<s) = ≃-refl
bridge (Xs , G , Ψ , Θ) (cm , cΛ , cΘ) (keep (keep (skip (keep (keep done)))) , s<s (s<s (s<s z<s))) (keep (skip (keep (keep done))) , s<s (s<s z<s)) (skip (keep (keep done)) , s<s z<s) (skip (keep done) , z<s) = ≃-refl
bridge L c (keep (keep (skip (keep (keep done)))) , s<s (s<s (s<s z<s))) (keep (skip (keep (keep done))) , s<s (s<s z<s)) (skip (keep (keep done)) , s<s z<s) (skip (skip t401') , _) = ⊥-elim (noTh z<s t401')
bridge L c (keep (keep (skip (keep (keep done)))) , s<s (s<s (s<s z<s))) (keep (skip (keep (keep done))) , s<s (s<s z<s)) (skip (keep (skip t302')) , _) g = ⊥-elim (noTh z<s t302')
bridge L c (keep (keep (skip (keep (keep done)))) , s<s (s<s (s<s z<s))) (keep (skip (keep (keep done))) , s<s (s<s z<s)) (skip (skip t303') , _) g = ⊥-elim (noTh (s<s z<s) t303')
bridge L c (keep (keep (skip (keep (keep done)))) , s<s (s<s (s<s z<s))) (keep (skip (keep (skip t202'))) , _) f g = ⊥-elim (noTh z<s t202')
bridge L c (keep (keep (skip (keep (keep done)))) , s<s (s<s (s<s z<s))) (keep (skip (skip t203')) , _) f g = ⊥-elim (noTh (s<s z<s) t203')
bridge (Xs , G , Ψ , Θ) (cm , cΛ , cΘ) (keep (keep (skip (keep (keep done)))) , s<s (s<s (s<s z<s))) (skip (keep (keep (keep done))) , s<s (s<s z<s)) (keep (keep (skip done)) , s<s z<s) (keep (skip done) , z<s) = ≃-refl
bridge (Xs , G , Ψ , Θ) (cm , cΛ , cΘ) (keep (keep (skip (keep (keep done)))) , s<s (s<s (s<s z<s))) (skip (keep (keep (keep done))) , s<s (s<s z<s)) (keep (keep (skip done)) , s<s z<s) (skip (keep done) , z<s) = ≃-refl
bridge L c (keep (keep (skip (keep (keep done)))) , s<s (s<s (s<s z<s))) (skip (keep (keep (keep done))) , s<s (s<s z<s)) (keep (keep (skip done)) , s<s z<s) (skip (skip t401') , _) = ⊥-elim (noTh z<s t401')
bridge (Xs , G , Ψ , Θ) (cm , cΛ , cΘ) (keep (keep (skip (keep (keep done)))) , s<s (s<s (s<s z<s))) (skip (keep (keep (keep done))) , s<s (s<s z<s)) (keep (skip (keep done)) , s<s z<s) (keep (skip done) , z<s) = ≃-refl
bridge (Xs , G , Ψ , Θ) (cm , cΛ , cΘ) (keep (keep (skip (keep (keep done)))) , s<s (s<s (s<s z<s))) (skip (keep (keep (keep done))) , s<s (s<s z<s)) (keep (skip (keep done)) , s<s z<s) (skip (keep done) , z<s) = ≃-refl
bridge L c (keep (keep (skip (keep (keep done)))) , s<s (s<s (s<s z<s))) (skip (keep (keep (keep done))) , s<s (s<s z<s)) (keep (skip (keep done)) , s<s z<s) (skip (skip t401') , _) = ⊥-elim (noTh z<s t401')
bridge L c (keep (keep (skip (keep (keep done)))) , s<s (s<s (s<s z<s))) (skip (keep (keep (keep done))) , s<s (s<s z<s)) (keep (skip (skip t301')) , _) g = ⊥-elim (noTh z<s t301')
bridge (Xs , G , Ψ , Θ) (cm , cΛ , cΘ) (keep (keep (skip (keep (keep done)))) , s<s (s<s (s<s z<s))) (skip (keep (keep (keep done))) , s<s (s<s z<s)) (skip (keep (keep done)) , s<s z<s) (keep (skip done) , z<s) = ≃-refl
bridge (Xs , G , Ψ , Θ) (cm , cΛ , cΘ) (keep (keep (skip (keep (keep done)))) , s<s (s<s (s<s z<s))) (skip (keep (keep (keep done))) , s<s (s<s z<s)) (skip (keep (keep done)) , s<s z<s) (skip (keep done) , z<s) = ≃-refl
bridge L c (keep (keep (skip (keep (keep done)))) , s<s (s<s (s<s z<s))) (skip (keep (keep (keep done))) , s<s (s<s z<s)) (skip (keep (keep done)) , s<s z<s) (skip (skip t401') , _) = ⊥-elim (noTh z<s t401')
bridge L c (keep (keep (skip (keep (keep done)))) , s<s (s<s (s<s z<s))) (skip (keep (keep (keep done))) , s<s (s<s z<s)) (skip (keep (skip t302')) , _) g = ⊥-elim (noTh z<s t302')
bridge L c (keep (keep (skip (keep (keep done)))) , s<s (s<s (s<s z<s))) (skip (keep (keep (keep done))) , s<s (s<s z<s)) (skip (skip t303') , _) g = ⊥-elim (noTh (s<s z<s) t303')
bridge L c (keep (keep (skip (keep (keep done)))) , s<s (s<s (s<s z<s))) (skip (keep (keep (skip t204'))) , _) f g = ⊥-elim (noTh z<s t204')
bridge L c (keep (keep (skip (keep (keep done)))) , s<s (s<s (s<s z<s))) (skip (keep (skip t205')) , _) f g = ⊥-elim (noTh (s<s z<s) t205')
bridge L c (keep (keep (skip (keep (keep done)))) , s<s (s<s (s<s z<s))) (skip (skip t206') , _) f g = ⊥-elim (noTh (s<s (s<s z<s)) t206')
bridge L c (keep (keep (skip (keep (skip t102')))) , _) h f g = ⊥-elim (noTh z<s t102')
bridge L c (keep (keep (skip (skip t103'))) , _) h f g = ⊥-elim (noTh (s<s z<s) t103')
bridge (Xs , G , Ψ , Θ) (cm , cΛ , cΘ) (keep (skip (keep (keep (keep done)))) , s<s (s<s (s<s z<s))) (keep (keep (keep (skip done))) , s<s (s<s z<s)) (keep (keep (skip done)) , s<s z<s) (keep (skip done) , z<s) = ≃-refl
bridge (Xs , G , Ψ , Θ) (cm , cΛ , cΘ) (keep (skip (keep (keep (keep done)))) , s<s (s<s (s<s z<s))) (keep (keep (keep (skip done))) , s<s (s<s z<s)) (keep (keep (skip done)) , s<s z<s) (skip (keep done) , z<s) = ≃-refl
bridge L c (keep (skip (keep (keep (keep done)))) , s<s (s<s (s<s z<s))) (keep (keep (keep (skip done))) , s<s (s<s z<s)) (keep (keep (skip done)) , s<s z<s) (skip (skip t401') , _) = ⊥-elim (noTh z<s t401')
bridge (Xs , G , Ψ , Θ) (cm , cΛ , cΘ) (keep (skip (keep (keep (keep done)))) , s<s (s<s (s<s z<s))) (keep (keep (keep (skip done))) , s<s (s<s z<s)) (keep (skip (keep done)) , s<s z<s) (keep (skip done) , z<s) = ≃-refl
bridge (Xs , G , Ψ , Θ) (cm , cΛ , cΘ) (keep (skip (keep (keep (keep done)))) , s<s (s<s (s<s z<s))) (keep (keep (keep (skip done))) , s<s (s<s z<s)) (keep (skip (keep done)) , s<s z<s) (skip (keep done) , z<s) = ≃-refl
bridge L c (keep (skip (keep (keep (keep done)))) , s<s (s<s (s<s z<s))) (keep (keep (keep (skip done))) , s<s (s<s z<s)) (keep (skip (keep done)) , s<s z<s) (skip (skip t401') , _) = ⊥-elim (noTh z<s t401')
bridge L c (keep (skip (keep (keep (keep done)))) , s<s (s<s (s<s z<s))) (keep (keep (keep (skip done))) , s<s (s<s z<s)) (keep (skip (skip t301')) , _) g = ⊥-elim (noTh z<s t301')
bridge (Xs , G , Ψ , Θ) (cm , cΛ , cΘ) (keep (skip (keep (keep (keep done)))) , s<s (s<s (s<s z<s))) (keep (keep (keep (skip done))) , s<s (s<s z<s)) (skip (keep (keep done)) , s<s z<s) (keep (skip done) , z<s) = ≃-refl
bridge (Xs , G , Ψ , Θ) (cm , cΛ , cΘ) (keep (skip (keep (keep (keep done)))) , s<s (s<s (s<s z<s))) (keep (keep (keep (skip done))) , s<s (s<s z<s)) (skip (keep (keep done)) , s<s z<s) (skip (keep done) , z<s) = ≃-refl
bridge L c (keep (skip (keep (keep (keep done)))) , s<s (s<s (s<s z<s))) (keep (keep (keep (skip done))) , s<s (s<s z<s)) (skip (keep (keep done)) , s<s z<s) (skip (skip t401') , _) = ⊥-elim (noTh z<s t401')
bridge L c (keep (skip (keep (keep (keep done)))) , s<s (s<s (s<s z<s))) (keep (keep (keep (skip done))) , s<s (s<s z<s)) (skip (keep (skip t302')) , _) g = ⊥-elim (noTh z<s t302')
bridge L c (keep (skip (keep (keep (keep done)))) , s<s (s<s (s<s z<s))) (keep (keep (keep (skip done))) , s<s (s<s z<s)) (skip (skip t303') , _) g = ⊥-elim (noTh (s<s z<s) t303')
bridge (Xs , G , Ψ , Θ) (cm , cΛ , cΘ) (keep (skip (keep (keep (keep done)))) , s<s (s<s (s<s z<s))) (keep (keep (skip (keep done))) , s<s (s<s z<s)) (keep (keep (skip done)) , s<s z<s) (keep (skip done) , z<s) = ≃-refl
bridge (Xs , G , Ψ , Θ) (cm , cΛ , cΘ) (keep (skip (keep (keep (keep done)))) , s<s (s<s (s<s z<s))) (keep (keep (skip (keep done))) , s<s (s<s z<s)) (keep (keep (skip done)) , s<s z<s) (skip (keep done) , z<s) = ≃-refl
bridge L c (keep (skip (keep (keep (keep done)))) , s<s (s<s (s<s z<s))) (keep (keep (skip (keep done))) , s<s (s<s z<s)) (keep (keep (skip done)) , s<s z<s) (skip (skip t401') , _) = ⊥-elim (noTh z<s t401')
bridge (Xs , G , Ψ , Θ) (cm , cΛ , cΘ) (keep (skip (keep (keep (keep done)))) , s<s (s<s (s<s z<s))) (keep (keep (skip (keep done))) , s<s (s<s z<s)) (keep (skip (keep done)) , s<s z<s) (keep (skip done) , z<s) = ≃-refl
bridge (Xs , G , Ψ , Θ) (cm , cΛ , cΘ) (keep (skip (keep (keep (keep done)))) , s<s (s<s (s<s z<s))) (keep (keep (skip (keep done))) , s<s (s<s z<s)) (keep (skip (keep done)) , s<s z<s) (skip (keep done) , z<s) = ≃-refl
bridge L c (keep (skip (keep (keep (keep done)))) , s<s (s<s (s<s z<s))) (keep (keep (skip (keep done))) , s<s (s<s z<s)) (keep (skip (keep done)) , s<s z<s) (skip (skip t401') , _) = ⊥-elim (noTh z<s t401')
bridge L c (keep (skip (keep (keep (keep done)))) , s<s (s<s (s<s z<s))) (keep (keep (skip (keep done))) , s<s (s<s z<s)) (keep (skip (skip t301')) , _) g = ⊥-elim (noTh z<s t301')
bridge (Xs , G , Ψ , Θ) (cm , cΛ , cΘ) (keep (skip (keep (keep (keep done)))) , s<s (s<s (s<s z<s))) (keep (keep (skip (keep done))) , s<s (s<s z<s)) (skip (keep (keep done)) , s<s z<s) (keep (skip done) , z<s) = ≃-refl
bridge (Xs , G , Ψ , Θ) (cm , cΛ , cΘ) (keep (skip (keep (keep (keep done)))) , s<s (s<s (s<s z<s))) (keep (keep (skip (keep done))) , s<s (s<s z<s)) (skip (keep (keep done)) , s<s z<s) (skip (keep done) , z<s) = ≃-refl
bridge L c (keep (skip (keep (keep (keep done)))) , s<s (s<s (s<s z<s))) (keep (keep (skip (keep done))) , s<s (s<s z<s)) (skip (keep (keep done)) , s<s z<s) (skip (skip t401') , _) = ⊥-elim (noTh z<s t401')
bridge L c (keep (skip (keep (keep (keep done)))) , s<s (s<s (s<s z<s))) (keep (keep (skip (keep done))) , s<s (s<s z<s)) (skip (keep (skip t302')) , _) g = ⊥-elim (noTh z<s t302')
bridge L c (keep (skip (keep (keep (keep done)))) , s<s (s<s (s<s z<s))) (keep (keep (skip (keep done))) , s<s (s<s z<s)) (skip (skip t303') , _) g = ⊥-elim (noTh (s<s z<s) t303')
bridge L c (keep (skip (keep (keep (keep done)))) , s<s (s<s (s<s z<s))) (keep (keep (skip (skip t201'))) , _) f g = ⊥-elim (noTh z<s t201')
bridge (Xs , G , Ψ , Θ) (cm , cΛ , cΘ) (keep (skip (keep (keep (keep done)))) , s<s (s<s (s<s z<s))) (keep (skip (keep (keep done))) , s<s (s<s z<s)) (keep (keep (skip done)) , s<s z<s) (keep (skip done) , z<s) = ≃-refl
bridge (Xs , G , Ψ , Θ) (cm , cΛ , cΘ) (keep (skip (keep (keep (keep done)))) , s<s (s<s (s<s z<s))) (keep (skip (keep (keep done))) , s<s (s<s z<s)) (keep (keep (skip done)) , s<s z<s) (skip (keep done) , z<s) = ≃-refl
bridge L c (keep (skip (keep (keep (keep done)))) , s<s (s<s (s<s z<s))) (keep (skip (keep (keep done))) , s<s (s<s z<s)) (keep (keep (skip done)) , s<s z<s) (skip (skip t401') , _) = ⊥-elim (noTh z<s t401')
bridge (Xs , G , Ψ , Θ) (cm , cΛ , cΘ) (keep (skip (keep (keep (keep done)))) , s<s (s<s (s<s z<s))) (keep (skip (keep (keep done))) , s<s (s<s z<s)) (keep (skip (keep done)) , s<s z<s) (keep (skip done) , z<s) = ≃-refl
bridge (Xs , G , Ψ , Θ) (cm , cΛ , cΘ) (keep (skip (keep (keep (keep done)))) , s<s (s<s (s<s z<s))) (keep (skip (keep (keep done))) , s<s (s<s z<s)) (keep (skip (keep done)) , s<s z<s) (skip (keep done) , z<s) = ≃-refl
bridge L c (keep (skip (keep (keep (keep done)))) , s<s (s<s (s<s z<s))) (keep (skip (keep (keep done))) , s<s (s<s z<s)) (keep (skip (keep done)) , s<s z<s) (skip (skip t401') , _) = ⊥-elim (noTh z<s t401')
bridge L c (keep (skip (keep (keep (keep done)))) , s<s (s<s (s<s z<s))) (keep (skip (keep (keep done))) , s<s (s<s z<s)) (keep (skip (skip t301')) , _) g = ⊥-elim (noTh z<s t301')
bridge (Xs , G , Ψ , Θ) (cm , cΛ , cΘ) (keep (skip (keep (keep (keep done)))) , s<s (s<s (s<s z<s))) (keep (skip (keep (keep done))) , s<s (s<s z<s)) (skip (keep (keep done)) , s<s z<s) (keep (skip done) , z<s) = ≃-refl
bridge (Xs , G , Ψ , Θ) (cm , cΛ , cΘ) (keep (skip (keep (keep (keep done)))) , s<s (s<s (s<s z<s))) (keep (skip (keep (keep done))) , s<s (s<s z<s)) (skip (keep (keep done)) , s<s z<s) (skip (keep done) , z<s) = ≃-refl
bridge L c (keep (skip (keep (keep (keep done)))) , s<s (s<s (s<s z<s))) (keep (skip (keep (keep done))) , s<s (s<s z<s)) (skip (keep (keep done)) , s<s z<s) (skip (skip t401') , _) = ⊥-elim (noTh z<s t401')
bridge L c (keep (skip (keep (keep (keep done)))) , s<s (s<s (s<s z<s))) (keep (skip (keep (keep done))) , s<s (s<s z<s)) (skip (keep (skip t302')) , _) g = ⊥-elim (noTh z<s t302')
bridge L c (keep (skip (keep (keep (keep done)))) , s<s (s<s (s<s z<s))) (keep (skip (keep (keep done))) , s<s (s<s z<s)) (skip (skip t303') , _) g = ⊥-elim (noTh (s<s z<s) t303')
bridge L c (keep (skip (keep (keep (keep done)))) , s<s (s<s (s<s z<s))) (keep (skip (keep (skip t202'))) , _) f g = ⊥-elim (noTh z<s t202')
bridge L c (keep (skip (keep (keep (keep done)))) , s<s (s<s (s<s z<s))) (keep (skip (skip t203')) , _) f g = ⊥-elim (noTh (s<s z<s) t203')
bridge (Xs , G , Ψ , Θ) (cm , cΛ , cΘ) (keep (skip (keep (keep (keep done)))) , s<s (s<s (s<s z<s))) (skip (keep (keep (keep done))) , s<s (s<s z<s)) (keep (keep (skip done)) , s<s z<s) (keep (skip done) , z<s) = ≃-refl
bridge (Xs , G , Ψ , Θ) (cm , cΛ , cΘ) (keep (skip (keep (keep (keep done)))) , s<s (s<s (s<s z<s))) (skip (keep (keep (keep done))) , s<s (s<s z<s)) (keep (keep (skip done)) , s<s z<s) (skip (keep done) , z<s) = ≃-refl
bridge L c (keep (skip (keep (keep (keep done)))) , s<s (s<s (s<s z<s))) (skip (keep (keep (keep done))) , s<s (s<s z<s)) (keep (keep (skip done)) , s<s z<s) (skip (skip t401') , _) = ⊥-elim (noTh z<s t401')
bridge (Xs , G , Ψ , Θ) (cm , cΛ , cΘ) (keep (skip (keep (keep (keep done)))) , s<s (s<s (s<s z<s))) (skip (keep (keep (keep done))) , s<s (s<s z<s)) (keep (skip (keep done)) , s<s z<s) (keep (skip done) , z<s) = ≃-refl
bridge (Xs , G , Ψ , Θ) (cm , cΛ , cΘ) (keep (skip (keep (keep (keep done)))) , s<s (s<s (s<s z<s))) (skip (keep (keep (keep done))) , s<s (s<s z<s)) (keep (skip (keep done)) , s<s z<s) (skip (keep done) , z<s) = ≃-refl
bridge L c (keep (skip (keep (keep (keep done)))) , s<s (s<s (s<s z<s))) (skip (keep (keep (keep done))) , s<s (s<s z<s)) (keep (skip (keep done)) , s<s z<s) (skip (skip t401') , _) = ⊥-elim (noTh z<s t401')
bridge L c (keep (skip (keep (keep (keep done)))) , s<s (s<s (s<s z<s))) (skip (keep (keep (keep done))) , s<s (s<s z<s)) (keep (skip (skip t301')) , _) g = ⊥-elim (noTh z<s t301')
bridge (Xs , G , Ψ , Θ) (cm , cΛ , cΘ) (keep (skip (keep (keep (keep done)))) , s<s (s<s (s<s z<s))) (skip (keep (keep (keep done))) , s<s (s<s z<s)) (skip (keep (keep done)) , s<s z<s) (keep (skip done) , z<s) = ≃-refl
bridge (Xs , G , Ψ , Θ) (cm , cΛ , cΘ) (keep (skip (keep (keep (keep done)))) , s<s (s<s (s<s z<s))) (skip (keep (keep (keep done))) , s<s (s<s z<s)) (skip (keep (keep done)) , s<s z<s) (skip (keep done) , z<s) = ≃-refl
bridge L c (keep (skip (keep (keep (keep done)))) , s<s (s<s (s<s z<s))) (skip (keep (keep (keep done))) , s<s (s<s z<s)) (skip (keep (keep done)) , s<s z<s) (skip (skip t401') , _) = ⊥-elim (noTh z<s t401')
bridge L c (keep (skip (keep (keep (keep done)))) , s<s (s<s (s<s z<s))) (skip (keep (keep (keep done))) , s<s (s<s z<s)) (skip (keep (skip t302')) , _) g = ⊥-elim (noTh z<s t302')
bridge L c (keep (skip (keep (keep (keep done)))) , s<s (s<s (s<s z<s))) (skip (keep (keep (keep done))) , s<s (s<s z<s)) (skip (skip t303') , _) g = ⊥-elim (noTh (s<s z<s) t303')
bridge L c (keep (skip (keep (keep (keep done)))) , s<s (s<s (s<s z<s))) (skip (keep (keep (skip t204'))) , _) f g = ⊥-elim (noTh z<s t204')
bridge L c (keep (skip (keep (keep (keep done)))) , s<s (s<s (s<s z<s))) (skip (keep (skip t205')) , _) f g = ⊥-elim (noTh (s<s z<s) t205')
bridge L c (keep (skip (keep (keep (keep done)))) , s<s (s<s (s<s z<s))) (skip (skip t206') , _) f g = ⊥-elim (noTh (s<s (s<s z<s)) t206')
bridge L c (keep (skip (keep (keep (skip t104')))) , _) h f g = ⊥-elim (noTh z<s t104')
bridge L c (keep (skip (keep (skip t105'))) , _) h f g = ⊥-elim (noTh (s<s z<s) t105')
bridge L c (keep (skip (skip t106')) , _) h f g = ⊥-elim (noTh (s<s (s<s z<s)) t106')
bridge (Xs , G , Ψ , Θ) (cm , cΛ , cΘ) (skip (keep (keep (keep (keep done)))) , s<s (s<s (s<s z<s))) (keep (keep (keep (skip done))) , s<s (s<s z<s)) (keep (keep (skip done)) , s<s z<s) (keep (skip done) , z<s) = ≃-refl
bridge (Xs , G , Ψ , Θ) (cm , cΛ , cΘ) (skip (keep (keep (keep (keep done)))) , s<s (s<s (s<s z<s))) (keep (keep (keep (skip done))) , s<s (s<s z<s)) (keep (keep (skip done)) , s<s z<s) (skip (keep done) , z<s) = ≃-refl
bridge L c (skip (keep (keep (keep (keep done)))) , s<s (s<s (s<s z<s))) (keep (keep (keep (skip done))) , s<s (s<s z<s)) (keep (keep (skip done)) , s<s z<s) (skip (skip t401') , _) = ⊥-elim (noTh z<s t401')
bridge (Xs , G , Ψ , Θ) (cm , cΛ , cΘ) (skip (keep (keep (keep (keep done)))) , s<s (s<s (s<s z<s))) (keep (keep (keep (skip done))) , s<s (s<s z<s)) (keep (skip (keep done)) , s<s z<s) (keep (skip done) , z<s) = ≃-refl
bridge (Xs , G , Ψ , Θ) (cm , cΛ , cΘ) (skip (keep (keep (keep (keep done)))) , s<s (s<s (s<s z<s))) (keep (keep (keep (skip done))) , s<s (s<s z<s)) (keep (skip (keep done)) , s<s z<s) (skip (keep done) , z<s) = ≃-refl
bridge L c (skip (keep (keep (keep (keep done)))) , s<s (s<s (s<s z<s))) (keep (keep (keep (skip done))) , s<s (s<s z<s)) (keep (skip (keep done)) , s<s z<s) (skip (skip t401') , _) = ⊥-elim (noTh z<s t401')
bridge L c (skip (keep (keep (keep (keep done)))) , s<s (s<s (s<s z<s))) (keep (keep (keep (skip done))) , s<s (s<s z<s)) (keep (skip (skip t301')) , _) g = ⊥-elim (noTh z<s t301')
bridge (Xs , G , Ψ , Θ) (cm , cΛ , cΘ) (skip (keep (keep (keep (keep done)))) , s<s (s<s (s<s z<s))) (keep (keep (keep (skip done))) , s<s (s<s z<s)) (skip (keep (keep done)) , s<s z<s) (keep (skip done) , z<s) = ≃-refl
bridge (Xs , G , Ψ , Θ) (cm , cΛ , cΘ) (skip (keep (keep (keep (keep done)))) , s<s (s<s (s<s z<s))) (keep (keep (keep (skip done))) , s<s (s<s z<s)) (skip (keep (keep done)) , s<s z<s) (skip (keep done) , z<s) = ≃-refl
bridge L c (skip (keep (keep (keep (keep done)))) , s<s (s<s (s<s z<s))) (keep (keep (keep (skip done))) , s<s (s<s z<s)) (skip (keep (keep done)) , s<s z<s) (skip (skip t401') , _) = ⊥-elim (noTh z<s t401')
bridge L c (skip (keep (keep (keep (keep done)))) , s<s (s<s (s<s z<s))) (keep (keep (keep (skip done))) , s<s (s<s z<s)) (skip (keep (skip t302')) , _) g = ⊥-elim (noTh z<s t302')
bridge L c (skip (keep (keep (keep (keep done)))) , s<s (s<s (s<s z<s))) (keep (keep (keep (skip done))) , s<s (s<s z<s)) (skip (skip t303') , _) g = ⊥-elim (noTh (s<s z<s) t303')
bridge (Xs , G , Ψ , Θ) (cm , cΛ , cΘ) (skip (keep (keep (keep (keep done)))) , s<s (s<s (s<s z<s))) (keep (keep (skip (keep done))) , s<s (s<s z<s)) (keep (keep (skip done)) , s<s z<s) (keep (skip done) , z<s) = ≃-refl
bridge (Xs , G , Ψ , Θ) (cm , cΛ , cΘ) (skip (keep (keep (keep (keep done)))) , s<s (s<s (s<s z<s))) (keep (keep (skip (keep done))) , s<s (s<s z<s)) (keep (keep (skip done)) , s<s z<s) (skip (keep done) , z<s) = ≃-refl
bridge L c (skip (keep (keep (keep (keep done)))) , s<s (s<s (s<s z<s))) (keep (keep (skip (keep done))) , s<s (s<s z<s)) (keep (keep (skip done)) , s<s z<s) (skip (skip t401') , _) = ⊥-elim (noTh z<s t401')
bridge (Xs , G , Ψ , Θ) (cm , cΛ , cΘ) (skip (keep (keep (keep (keep done)))) , s<s (s<s (s<s z<s))) (keep (keep (skip (keep done))) , s<s (s<s z<s)) (keep (skip (keep done)) , s<s z<s) (keep (skip done) , z<s) = ≃-refl
bridge (Xs , G , Ψ , Θ) (cm , cΛ , cΘ) (skip (keep (keep (keep (keep done)))) , s<s (s<s (s<s z<s))) (keep (keep (skip (keep done))) , s<s (s<s z<s)) (keep (skip (keep done)) , s<s z<s) (skip (keep done) , z<s) = ≃-refl
bridge L c (skip (keep (keep (keep (keep done)))) , s<s (s<s (s<s z<s))) (keep (keep (skip (keep done))) , s<s (s<s z<s)) (keep (skip (keep done)) , s<s z<s) (skip (skip t401') , _) = ⊥-elim (noTh z<s t401')
bridge L c (skip (keep (keep (keep (keep done)))) , s<s (s<s (s<s z<s))) (keep (keep (skip (keep done))) , s<s (s<s z<s)) (keep (skip (skip t301')) , _) g = ⊥-elim (noTh z<s t301')
bridge (Xs , G , Ψ , Θ) (cm , cΛ , cΘ) (skip (keep (keep (keep (keep done)))) , s<s (s<s (s<s z<s))) (keep (keep (skip (keep done))) , s<s (s<s z<s)) (skip (keep (keep done)) , s<s z<s) (keep (skip done) , z<s) = ≃-refl
bridge (Xs , G , Ψ , Θ) (cm , cΛ , cΘ) (skip (keep (keep (keep (keep done)))) , s<s (s<s (s<s z<s))) (keep (keep (skip (keep done))) , s<s (s<s z<s)) (skip (keep (keep done)) , s<s z<s) (skip (keep done) , z<s) = ≃-refl
bridge L c (skip (keep (keep (keep (keep done)))) , s<s (s<s (s<s z<s))) (keep (keep (skip (keep done))) , s<s (s<s z<s)) (skip (keep (keep done)) , s<s z<s) (skip (skip t401') , _) = ⊥-elim (noTh z<s t401')
bridge L c (skip (keep (keep (keep (keep done)))) , s<s (s<s (s<s z<s))) (keep (keep (skip (keep done))) , s<s (s<s z<s)) (skip (keep (skip t302')) , _) g = ⊥-elim (noTh z<s t302')
bridge L c (skip (keep (keep (keep (keep done)))) , s<s (s<s (s<s z<s))) (keep (keep (skip (keep done))) , s<s (s<s z<s)) (skip (skip t303') , _) g = ⊥-elim (noTh (s<s z<s) t303')
bridge L c (skip (keep (keep (keep (keep done)))) , s<s (s<s (s<s z<s))) (keep (keep (skip (skip t201'))) , _) f g = ⊥-elim (noTh z<s t201')
bridge (Xs , G , Ψ , Θ) (cm , cΛ , cΘ) (skip (keep (keep (keep (keep done)))) , s<s (s<s (s<s z<s))) (keep (skip (keep (keep done))) , s<s (s<s z<s)) (keep (keep (skip done)) , s<s z<s) (keep (skip done) , z<s) = ≃-refl
bridge (Xs , G , Ψ , Θ) (cm , cΛ , cΘ) (skip (keep (keep (keep (keep done)))) , s<s (s<s (s<s z<s))) (keep (skip (keep (keep done))) , s<s (s<s z<s)) (keep (keep (skip done)) , s<s z<s) (skip (keep done) , z<s) = ≃-refl
bridge L c (skip (keep (keep (keep (keep done)))) , s<s (s<s (s<s z<s))) (keep (skip (keep (keep done))) , s<s (s<s z<s)) (keep (keep (skip done)) , s<s z<s) (skip (skip t401') , _) = ⊥-elim (noTh z<s t401')
bridge (Xs , G , Ψ , Θ) (cm , cΛ , cΘ) (skip (keep (keep (keep (keep done)))) , s<s (s<s (s<s z<s))) (keep (skip (keep (keep done))) , s<s (s<s z<s)) (keep (skip (keep done)) , s<s z<s) (keep (skip done) , z<s) = ≃-refl
bridge (Xs , G , Ψ , Θ) (cm , cΛ , cΘ) (skip (keep (keep (keep (keep done)))) , s<s (s<s (s<s z<s))) (keep (skip (keep (keep done))) , s<s (s<s z<s)) (keep (skip (keep done)) , s<s z<s) (skip (keep done) , z<s) = ≃-refl
bridge L c (skip (keep (keep (keep (keep done)))) , s<s (s<s (s<s z<s))) (keep (skip (keep (keep done))) , s<s (s<s z<s)) (keep (skip (keep done)) , s<s z<s) (skip (skip t401') , _) = ⊥-elim (noTh z<s t401')
bridge L c (skip (keep (keep (keep (keep done)))) , s<s (s<s (s<s z<s))) (keep (skip (keep (keep done))) , s<s (s<s z<s)) (keep (skip (skip t301')) , _) g = ⊥-elim (noTh z<s t301')
bridge (Xs , G , Ψ , Θ) (cm , cΛ , cΘ) (skip (keep (keep (keep (keep done)))) , s<s (s<s (s<s z<s))) (keep (skip (keep (keep done))) , s<s (s<s z<s)) (skip (keep (keep done)) , s<s z<s) (keep (skip done) , z<s) = ≃-refl
bridge (Xs , G , Ψ , Θ) (cm , cΛ , cΘ) (skip (keep (keep (keep (keep done)))) , s<s (s<s (s<s z<s))) (keep (skip (keep (keep done))) , s<s (s<s z<s)) (skip (keep (keep done)) , s<s z<s) (skip (keep done) , z<s) = ≃-refl
bridge L c (skip (keep (keep (keep (keep done)))) , s<s (s<s (s<s z<s))) (keep (skip (keep (keep done))) , s<s (s<s z<s)) (skip (keep (keep done)) , s<s z<s) (skip (skip t401') , _) = ⊥-elim (noTh z<s t401')
bridge L c (skip (keep (keep (keep (keep done)))) , s<s (s<s (s<s z<s))) (keep (skip (keep (keep done))) , s<s (s<s z<s)) (skip (keep (skip t302')) , _) g = ⊥-elim (noTh z<s t302')
bridge L c (skip (keep (keep (keep (keep done)))) , s<s (s<s (s<s z<s))) (keep (skip (keep (keep done))) , s<s (s<s z<s)) (skip (skip t303') , _) g = ⊥-elim (noTh (s<s z<s) t303')
bridge L c (skip (keep (keep (keep (keep done)))) , s<s (s<s (s<s z<s))) (keep (skip (keep (skip t202'))) , _) f g = ⊥-elim (noTh z<s t202')
bridge L c (skip (keep (keep (keep (keep done)))) , s<s (s<s (s<s z<s))) (keep (skip (skip t203')) , _) f g = ⊥-elim (noTh (s<s z<s) t203')
bridge (Xs , G , Ψ , Θ) (cm , cΛ , cΘ) (skip (keep (keep (keep (keep done)))) , s<s (s<s (s<s z<s))) (skip (keep (keep (keep done))) , s<s (s<s z<s)) (keep (keep (skip done)) , s<s z<s) (keep (skip done) , z<s) = ≃-refl
bridge (Xs , G , Ψ , Θ) (cm , cΛ , cΘ) (skip (keep (keep (keep (keep done)))) , s<s (s<s (s<s z<s))) (skip (keep (keep (keep done))) , s<s (s<s z<s)) (keep (keep (skip done)) , s<s z<s) (skip (keep done) , z<s) = ≃-refl
bridge L c (skip (keep (keep (keep (keep done)))) , s<s (s<s (s<s z<s))) (skip (keep (keep (keep done))) , s<s (s<s z<s)) (keep (keep (skip done)) , s<s z<s) (skip (skip t401') , _) = ⊥-elim (noTh z<s t401')
bridge (Xs , G , Ψ , Θ) (cm , cΛ , cΘ) (skip (keep (keep (keep (keep done)))) , s<s (s<s (s<s z<s))) (skip (keep (keep (keep done))) , s<s (s<s z<s)) (keep (skip (keep done)) , s<s z<s) (keep (skip done) , z<s) = ≃-refl
bridge (Xs , G , Ψ , Θ) (cm , cΛ , cΘ) (skip (keep (keep (keep (keep done)))) , s<s (s<s (s<s z<s))) (skip (keep (keep (keep done))) , s<s (s<s z<s)) (keep (skip (keep done)) , s<s z<s) (skip (keep done) , z<s) = ≃-refl
bridge L c (skip (keep (keep (keep (keep done)))) , s<s (s<s (s<s z<s))) (skip (keep (keep (keep done))) , s<s (s<s z<s)) (keep (skip (keep done)) , s<s z<s) (skip (skip t401') , _) = ⊥-elim (noTh z<s t401')
bridge L c (skip (keep (keep (keep (keep done)))) , s<s (s<s (s<s z<s))) (skip (keep (keep (keep done))) , s<s (s<s z<s)) (keep (skip (skip t301')) , _) g = ⊥-elim (noTh z<s t301')
bridge (Xs , G , Ψ , Θ) (cm , cΛ , cΘ) (skip (keep (keep (keep (keep done)))) , s<s (s<s (s<s z<s))) (skip (keep (keep (keep done))) , s<s (s<s z<s)) (skip (keep (keep done)) , s<s z<s) (keep (skip done) , z<s) = ≃-refl
bridge (Xs , G , Ψ , Θ) (cm , cΛ , cΘ) (skip (keep (keep (keep (keep done)))) , s<s (s<s (s<s z<s))) (skip (keep (keep (keep done))) , s<s (s<s z<s)) (skip (keep (keep done)) , s<s z<s) (skip (keep done) , z<s) = ≃-refl
bridge L c (skip (keep (keep (keep (keep done)))) , s<s (s<s (s<s z<s))) (skip (keep (keep (keep done))) , s<s (s<s z<s)) (skip (keep (keep done)) , s<s z<s) (skip (skip t401') , _) = ⊥-elim (noTh z<s t401')
bridge L c (skip (keep (keep (keep (keep done)))) , s<s (s<s (s<s z<s))) (skip (keep (keep (keep done))) , s<s (s<s z<s)) (skip (keep (skip t302')) , _) g = ⊥-elim (noTh z<s t302')
bridge L c (skip (keep (keep (keep (keep done)))) , s<s (s<s (s<s z<s))) (skip (keep (keep (keep done))) , s<s (s<s z<s)) (skip (skip t303') , _) g = ⊥-elim (noTh (s<s z<s) t303')
bridge L c (skip (keep (keep (keep (keep done)))) , s<s (s<s (s<s z<s))) (skip (keep (keep (skip t204'))) , _) f g = ⊥-elim (noTh z<s t204')
bridge L c (skip (keep (keep (keep (keep done)))) , s<s (s<s (s<s z<s))) (skip (keep (skip t205')) , _) f g = ⊥-elim (noTh (s<s z<s) t205')
bridge L c (skip (keep (keep (keep (keep done)))) , s<s (s<s (s<s z<s))) (skip (skip t206') , _) f g = ⊥-elim (noTh (s<s (s<s z<s)) t206')
bridge L c (skip (keep (keep (keep (skip t107')))) , _) h f g = ⊥-elim (noTh z<s t107')
bridge L c (skip (keep (keep (skip t108'))) , _) h f g = ⊥-elim (noTh (s<s z<s) t108')
bridge L c (skip (keep (skip t109')) , _) h f g = ⊥-elim (noTh (s<s (s<s z<s)) t109')
bridge L c (skip (skip t110') , _) h f g = ⊥-elim (noTh (s<s (s<s (s<s z<s))) t110')

coneBridge : (L : Data1 3) → ConeT L ≃ Cone2 L
coneBridge L = Σ-fib (λ c → Π-fib λ k → Π-fib λ h → Π-fib λ f → Π-fib λ g → bridge L c k h f g)
