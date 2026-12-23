{-# OPTIONS --without-K #-}

------------------------------------------------------------------------
-- A cone over the boundary of a tetrahedron, enumerated: 14 labels, 36
-- incidence paths, and 24 squares.
--
-- These cones are the ones of LowDegrees.TruncatedData1, over the dependent
-- tower in degrees ≤ 2.  Degree3.ConesContracted contracts the enumerated
-- cone to a boundary of the dependent tower.
--
--   coneExpl : Σ (m : Maps3). Σ (l : Laws3 m). Sqs3 m l  ≃  Cone1 Xs₂ G₂ Ψ₂
--
-- There is a label for each of the 14 proper faces (Maps3), a path for each
-- face of a face (Laws3), and a square for each flag triangle > edge >
-- vertex (Sqs3).  The three parts are enumerated by maps3E, laws3E, and
-- sqs3E, whose cases all have the same shape.
------------------------------------------------------------------------

module Cayley.Comparison.LowDegrees.Degree3.Cones where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences
open import Cayley.Instances.SemiSimplicialTypes using (_<_ ; z<s ; s<s ; fzero ; fsuc)
open import Cayley.Comparison.DependentSide.Thinnings
open import Cayley.Comparison.CayleySide.TruncatedData
open import Cayley.Comparison.LowDegrees.TruncatedData1
open import Cayley.Comparison.LowDegrees.Degree2 using (Dep≤2)
open import Cayley.Comparison.LowDegrees.Degree3.DependentSide
open import Cayley.Comparison.LowDegrees.Degree3.FaceLemmas

------------------------------------------------------------------------
-- Thinnings into [1], [2] and [3].

pattern S0 = keep (skip done)
pattern S1 = skip (keep done)
pattern E01 = keep (keep (skip done))
pattern E02 = keep (skip (keep done))
pattern E12 = skip (keep (keep done))
pattern W0 = keep (skip (skip done))
pattern W1 = skip (keep (skip done))
pattern W2 = skip (skip (keep done))
pattern A012 = keep (keep (keep (skip done)))
pattern A013 = keep (keep (skip (keep done)))
pattern A023 = keep (skip (keep (keep done)))
pattern A123 = skip (keep (keep (keep done)))
pattern F01 = keep (keep (skip (skip done)))
pattern F02 = keep (skip (keep (skip done)))
pattern F03 = keep (skip (skip (keep done)))
pattern F12 = skip (keep (keep (skip done)))
pattern F13 = skip (keep (skip (keep done)))
pattern F23 = skip (skip (keep (keep done)))
pattern V0 = keep (skip (skip (skip done)))
pattern V1 = skip (keep (skip (skip done)))
pattern V2 = skip (skip (keep (skip done)))
pattern V3 = skip (skip (skip (keep done)))

private
  lt-pred : {m n : ℕ} → suc n < m → n < m
  lt-pred (s<s z<s)     = z<s
  lt-pred (s<s (s<s p)) = s<s (lt-pred (s<s p))

-- There are no thinnings Th m n with n < m.
noTh : {m n : ℕ} → n < m → Th m n → ⊥
noTh ()      done
noTh (s<s p) (keep t) = noTh p t
noTh p       (skip t) = noTh (lt-pred p) t

module Tet (V : Set) (E : V → V → Set) (T : (a b c : V) → E a b → E b c → E a c → Set) where

  D : Dep≤2
  D = V , E , T

  L₂ : Data1 2
  L₂ = fst e2' D

  Xs₂ : Fam 2
  Xs₂ = fst L₂

  G₂ : ThForm 2 Xs₂
  G₂ = fst (snd L₂)

  Ψ₂ : Fn 2 G₂
  Ψ₂ = fst (snd (snd L₂))

  X1 : Set
  X1 = X₁ V E T

  X2 : Set
  X2 = X₂ V E T

  src' tgt' : X1 → V
  src' = src V E T
  tgt' = tgt V E T

  Maps3 : Set
  Maps3 = V × V × V × V × X1 × X1 × X1 × X1 × X1 × X1 × X2 × X2 × X2 × X2

  maps3 : Maps3 → ConeMaps Xs₂ G₂
  maps3 (v0 , v1 , v2 , v3 , y01 , y02 , y03 , y12 , y13 , y23 , t012 , t013 , t023 , t123) fzero (A012 , (s<s (s<s z<s))) = t012
  maps3 (v0 , v1 , v2 , v3 , y01 , y02 , y03 , y12 , y13 , y23 , t012 , t013 , t023 , t123) fzero (A013 , (s<s (s<s z<s))) = t013
  maps3 m fzero (keep (keep (skip (skip t1'))) , _) = ⊥-elim (noTh z<s t1')
  maps3 (v0 , v1 , v2 , v3 , y01 , y02 , y03 , y12 , y13 , y23 , t012 , t013 , t023 , t123) fzero (A023 , (s<s (s<s z<s))) = t023
  maps3 m fzero (keep (skip (keep (skip t2'))) , _) = ⊥-elim (noTh z<s t2')
  maps3 m fzero (keep (skip (skip t3')) , _) = ⊥-elim (noTh (s<s z<s) t3')
  maps3 (v0 , v1 , v2 , v3 , y01 , y02 , y03 , y12 , y13 , y23 , t012 , t013 , t023 , t123) fzero (A123 , (s<s (s<s z<s))) = t123
  maps3 m fzero (skip (keep (keep (skip t4'))) , _) = ⊥-elim (noTh z<s t4')
  maps3 m fzero (skip (keep (skip t5')) , _) = ⊥-elim (noTh (s<s z<s) t5')
  maps3 m fzero (skip (skip t6') , _) = ⊥-elim (noTh (s<s (s<s z<s)) t6')
  maps3 (v0 , v1 , v2 , v3 , y01 , y02 , y03 , y12 , y13 , y23 , t012 , t013 , t023 , t123) (fsuc fzero) (F01 , (s<s z<s)) = y01
  maps3 (v0 , v1 , v2 , v3 , y01 , y02 , y03 , y12 , y13 , y23 , t012 , t013 , t023 , t123) (fsuc fzero) (F02 , (s<s z<s)) = y02
  maps3 (v0 , v1 , v2 , v3 , y01 , y02 , y03 , y12 , y13 , y23 , t012 , t013 , t023 , t123) (fsuc fzero) (F03 , (s<s z<s)) = y03
  maps3 m (fsuc fzero) (keep (skip (skip (skip t1'))) , _) = ⊥-elim (noTh z<s t1')
  maps3 (v0 , v1 , v2 , v3 , y01 , y02 , y03 , y12 , y13 , y23 , t012 , t013 , t023 , t123) (fsuc fzero) (F12 , (s<s z<s)) = y12
  maps3 (v0 , v1 , v2 , v3 , y01 , y02 , y03 , y12 , y13 , y23 , t012 , t013 , t023 , t123) (fsuc fzero) (F13 , (s<s z<s)) = y13
  maps3 m (fsuc fzero) (skip (keep (skip (skip t2'))) , _) = ⊥-elim (noTh z<s t2')
  maps3 (v0 , v1 , v2 , v3 , y01 , y02 , y03 , y12 , y13 , y23 , t012 , t013 , t023 , t123) (fsuc fzero) (F23 , (s<s z<s)) = y23
  maps3 m (fsuc fzero) (skip (skip (keep (skip t3'))) , _) = ⊥-elim (noTh z<s t3')
  maps3 m (fsuc fzero) (skip (skip (skip t4')) , _) = ⊥-elim (noTh (s<s z<s) t4')
  maps3 (v0 , v1 , v2 , v3 , y01 , y02 , y03 , y12 , y13 , y23 , t012 , t013 , t023 , t123) (fsuc (fsuc fzero)) (V0 , z<s) = v0
  maps3 (v0 , v1 , v2 , v3 , y01 , y02 , y03 , y12 , y13 , y23 , t012 , t013 , t023 , t123) (fsuc (fsuc fzero)) (V1 , z<s) = v1
  maps3 (v0 , v1 , v2 , v3 , y01 , y02 , y03 , y12 , y13 , y23 , t012 , t013 , t023 , t123) (fsuc (fsuc fzero)) (V2 , z<s) = v2
  maps3 (v0 , v1 , v2 , v3 , y01 , y02 , y03 , y12 , y13 , y23 , t012 , t013 , t023 , t123) (fsuc (fsuc fzero)) (V3 , z<s) = v3
  maps3 m (fsuc (fsuc fzero)) (skip (skip (skip (skip t1'))) , _) = ⊥-elim (noTh z<s t1')
  maps3 m (fsuc (fsuc (fsuc ()))) h

  rest3 : ConeMaps Xs₂ G₂ → Maps3
  rest3 c = c (fsuc (fsuc fzero)) (V0 , z<s) , c (fsuc (fsuc fzero)) (V1 , z<s) , c (fsuc (fsuc fzero)) (V2 , z<s) , c (fsuc (fsuc fzero)) (V3 , z<s) , c (fsuc fzero) (F01 , (s<s z<s)) , c (fsuc fzero) (F02 , (s<s z<s)) , c (fsuc fzero) (F03 , (s<s z<s)) , c (fsuc fzero) (F12 , (s<s z<s)) , c (fsuc fzero) (F13 , (s<s z<s)) , c (fsuc fzero) (F23 , (s<s z<s)) , c fzero (A012 , (s<s (s<s z<s))) , c fzero (A013 , (s<s (s<s z<s))) , c fzero (A023 , (s<s (s<s z<s))) , c fzero (A123 , (s<s (s<s z<s)))

  maps3E : Maps3 ≃ ConeMaps Xs₂ G₂
  maps3E = maps3 , qinv→isEquiv rest3 (λ _ → refl) (λ c → funext (λ b → funext (lem c b)))
    where
      lem : (c : ConeMaps Xs₂ G₂) (b : Ob 2) (h : Up 2 b) → maps3 (rest3 c) b h ≡ c b h
      lem c fzero (A012 , (s<s (s<s z<s))) = refl
      lem c fzero (A013 , (s<s (s<s z<s))) = refl
      lem c fzero (keep (keep (skip (skip t1'))) , _) = ⊥-elim (noTh z<s t1')
      lem c fzero (A023 , (s<s (s<s z<s))) = refl
      lem c fzero (keep (skip (keep (skip t2'))) , _) = ⊥-elim (noTh z<s t2')
      lem c fzero (keep (skip (skip t3')) , _) = ⊥-elim (noTh (s<s z<s) t3')
      lem c fzero (A123 , (s<s (s<s z<s))) = refl
      lem c fzero (skip (keep (keep (skip t4'))) , _) = ⊥-elim (noTh z<s t4')
      lem c fzero (skip (keep (skip t5')) , _) = ⊥-elim (noTh (s<s z<s) t5')
      lem c fzero (skip (skip t6') , _) = ⊥-elim (noTh (s<s (s<s z<s)) t6')
      lem c (fsuc fzero) (F01 , (s<s z<s)) = refl
      lem c (fsuc fzero) (F02 , (s<s z<s)) = refl
      lem c (fsuc fzero) (F03 , (s<s z<s)) = refl
      lem c (fsuc fzero) (keep (skip (skip (skip t1'))) , _) = ⊥-elim (noTh z<s t1')
      lem c (fsuc fzero) (F12 , (s<s z<s)) = refl
      lem c (fsuc fzero) (F13 , (s<s z<s)) = refl
      lem c (fsuc fzero) (skip (keep (skip (skip t2'))) , _) = ⊥-elim (noTh z<s t2')
      lem c (fsuc fzero) (F23 , (s<s z<s)) = refl
      lem c (fsuc fzero) (skip (skip (keep (skip t3'))) , _) = ⊥-elim (noTh z<s t3')
      lem c (fsuc fzero) (skip (skip (skip t4')) , _) = ⊥-elim (noTh (s<s z<s) t4')
      lem c (fsuc (fsuc fzero)) (V0 , z<s) = refl
      lem c (fsuc (fsuc fzero)) (V1 , z<s) = refl
      lem c (fsuc (fsuc fzero)) (V2 , z<s) = refl
      lem c (fsuc (fsuc fzero)) (V3 , z<s) = refl
      lem c (fsuc (fsuc fzero)) (skip (skip (skip (skip t1'))) , _) = ⊥-elim (noTh z<s t1')
      lem c (fsuc (fsuc (fsuc ()))) h

  Laws3 : Maps3 → Set
  Laws3 m =
    (maps3 m (fsuc (fsuc fzero)) (cmpH {3} {fzero} {fsuc (fsuc fzero)} {fsuc (fsuc (fsuc fzero))} (S0 , z<s) (F01 , (s<s z<s))) ≡ G₂ (fsuc fzero) (fsuc (fsuc fzero)) (S0 , z<s) (maps3 m (fsuc fzero) (F01 , (s<s z<s))))
    × (maps3 m (fsuc (fsuc fzero)) (cmpH {3} {fzero} {fsuc (fsuc fzero)} {fsuc (fsuc (fsuc fzero))} (S1 , z<s) (F01 , (s<s z<s))) ≡ G₂ (fsuc fzero) (fsuc (fsuc fzero)) (S1 , z<s) (maps3 m (fsuc fzero) (F01 , (s<s z<s))))
    × (maps3 m (fsuc (fsuc fzero)) (cmpH {3} {fzero} {fsuc (fsuc fzero)} {fsuc (fsuc (fsuc fzero))} (S0 , z<s) (F02 , (s<s z<s))) ≡ G₂ (fsuc fzero) (fsuc (fsuc fzero)) (S0 , z<s) (maps3 m (fsuc fzero) (F02 , (s<s z<s))))
    × (maps3 m (fsuc (fsuc fzero)) (cmpH {3} {fzero} {fsuc (fsuc fzero)} {fsuc (fsuc (fsuc fzero))} (S1 , z<s) (F02 , (s<s z<s))) ≡ G₂ (fsuc fzero) (fsuc (fsuc fzero)) (S1 , z<s) (maps3 m (fsuc fzero) (F02 , (s<s z<s))))
    × (maps3 m (fsuc (fsuc fzero)) (cmpH {3} {fzero} {fsuc (fsuc fzero)} {fsuc (fsuc (fsuc fzero))} (S0 , z<s) (F03 , (s<s z<s))) ≡ G₂ (fsuc fzero) (fsuc (fsuc fzero)) (S0 , z<s) (maps3 m (fsuc fzero) (F03 , (s<s z<s))))
    × (maps3 m (fsuc (fsuc fzero)) (cmpH {3} {fzero} {fsuc (fsuc fzero)} {fsuc (fsuc (fsuc fzero))} (S1 , z<s) (F03 , (s<s z<s))) ≡ G₂ (fsuc fzero) (fsuc (fsuc fzero)) (S1 , z<s) (maps3 m (fsuc fzero) (F03 , (s<s z<s))))
    × (maps3 m (fsuc (fsuc fzero)) (cmpH {3} {fzero} {fsuc (fsuc fzero)} {fsuc (fsuc (fsuc fzero))} (S0 , z<s) (F12 , (s<s z<s))) ≡ G₂ (fsuc fzero) (fsuc (fsuc fzero)) (S0 , z<s) (maps3 m (fsuc fzero) (F12 , (s<s z<s))))
    × (maps3 m (fsuc (fsuc fzero)) (cmpH {3} {fzero} {fsuc (fsuc fzero)} {fsuc (fsuc (fsuc fzero))} (S1 , z<s) (F12 , (s<s z<s))) ≡ G₂ (fsuc fzero) (fsuc (fsuc fzero)) (S1 , z<s) (maps3 m (fsuc fzero) (F12 , (s<s z<s))))
    × (maps3 m (fsuc (fsuc fzero)) (cmpH {3} {fzero} {fsuc (fsuc fzero)} {fsuc (fsuc (fsuc fzero))} (S0 , z<s) (F13 , (s<s z<s))) ≡ G₂ (fsuc fzero) (fsuc (fsuc fzero)) (S0 , z<s) (maps3 m (fsuc fzero) (F13 , (s<s z<s))))
    × (maps3 m (fsuc (fsuc fzero)) (cmpH {3} {fzero} {fsuc (fsuc fzero)} {fsuc (fsuc (fsuc fzero))} (S1 , z<s) (F13 , (s<s z<s))) ≡ G₂ (fsuc fzero) (fsuc (fsuc fzero)) (S1 , z<s) (maps3 m (fsuc fzero) (F13 , (s<s z<s))))
    × (maps3 m (fsuc (fsuc fzero)) (cmpH {3} {fzero} {fsuc (fsuc fzero)} {fsuc (fsuc (fsuc fzero))} (S0 , z<s) (F23 , (s<s z<s))) ≡ G₂ (fsuc fzero) (fsuc (fsuc fzero)) (S0 , z<s) (maps3 m (fsuc fzero) (F23 , (s<s z<s))))
    × (maps3 m (fsuc (fsuc fzero)) (cmpH {3} {fzero} {fsuc (fsuc fzero)} {fsuc (fsuc (fsuc fzero))} (S1 , z<s) (F23 , (s<s z<s))) ≡ G₂ (fsuc fzero) (fsuc (fsuc fzero)) (S1 , z<s) (maps3 m (fsuc fzero) (F23 , (s<s z<s))))
    × (maps3 m (fsuc (fsuc fzero)) (cmpH {3} {fzero} {fsuc fzero} {fsuc (fsuc (fsuc fzero))} (W0 , z<s) (A012 , (s<s (s<s z<s)))) ≡ G₂ fzero (fsuc (fsuc fzero)) (W0 , z<s) (maps3 m fzero (A012 , (s<s (s<s z<s)))))
    × (maps3 m (fsuc (fsuc fzero)) (cmpH {3} {fzero} {fsuc fzero} {fsuc (fsuc (fsuc fzero))} (W1 , z<s) (A012 , (s<s (s<s z<s)))) ≡ G₂ fzero (fsuc (fsuc fzero)) (W1 , z<s) (maps3 m fzero (A012 , (s<s (s<s z<s)))))
    × (maps3 m (fsuc (fsuc fzero)) (cmpH {3} {fzero} {fsuc fzero} {fsuc (fsuc (fsuc fzero))} (W2 , z<s) (A012 , (s<s (s<s z<s)))) ≡ G₂ fzero (fsuc (fsuc fzero)) (W2 , z<s) (maps3 m fzero (A012 , (s<s (s<s z<s)))))
    × (maps3 m (fsuc fzero) (cmpH {3} {fzero} {fsuc fzero} {fsuc (fsuc fzero)} (E01 , (s<s z<s)) (A012 , (s<s (s<s z<s)))) ≡ G₂ fzero (fsuc fzero) (E01 , (s<s z<s)) (maps3 m fzero (A012 , (s<s (s<s z<s)))))
    × (maps3 m (fsuc fzero) (cmpH {3} {fzero} {fsuc fzero} {fsuc (fsuc fzero)} (E12 , (s<s z<s)) (A012 , (s<s (s<s z<s)))) ≡ G₂ fzero (fsuc fzero) (E12 , (s<s z<s)) (maps3 m fzero (A012 , (s<s (s<s z<s)))))
    × (maps3 m (fsuc fzero) (cmpH {3} {fzero} {fsuc fzero} {fsuc (fsuc fzero)} (E02 , (s<s z<s)) (A012 , (s<s (s<s z<s)))) ≡ G₂ fzero (fsuc fzero) (E02 , (s<s z<s)) (maps3 m fzero (A012 , (s<s (s<s z<s)))))
    × (maps3 m (fsuc (fsuc fzero)) (cmpH {3} {fzero} {fsuc fzero} {fsuc (fsuc (fsuc fzero))} (W0 , z<s) (A013 , (s<s (s<s z<s)))) ≡ G₂ fzero (fsuc (fsuc fzero)) (W0 , z<s) (maps3 m fzero (A013 , (s<s (s<s z<s)))))
    × (maps3 m (fsuc (fsuc fzero)) (cmpH {3} {fzero} {fsuc fzero} {fsuc (fsuc (fsuc fzero))} (W1 , z<s) (A013 , (s<s (s<s z<s)))) ≡ G₂ fzero (fsuc (fsuc fzero)) (W1 , z<s) (maps3 m fzero (A013 , (s<s (s<s z<s)))))
    × (maps3 m (fsuc (fsuc fzero)) (cmpH {3} {fzero} {fsuc fzero} {fsuc (fsuc (fsuc fzero))} (W2 , z<s) (A013 , (s<s (s<s z<s)))) ≡ G₂ fzero (fsuc (fsuc fzero)) (W2 , z<s) (maps3 m fzero (A013 , (s<s (s<s z<s)))))
    × (maps3 m (fsuc fzero) (cmpH {3} {fzero} {fsuc fzero} {fsuc (fsuc fzero)} (E01 , (s<s z<s)) (A013 , (s<s (s<s z<s)))) ≡ G₂ fzero (fsuc fzero) (E01 , (s<s z<s)) (maps3 m fzero (A013 , (s<s (s<s z<s)))))
    × (maps3 m (fsuc fzero) (cmpH {3} {fzero} {fsuc fzero} {fsuc (fsuc fzero)} (E12 , (s<s z<s)) (A013 , (s<s (s<s z<s)))) ≡ G₂ fzero (fsuc fzero) (E12 , (s<s z<s)) (maps3 m fzero (A013 , (s<s (s<s z<s)))))
    × (maps3 m (fsuc fzero) (cmpH {3} {fzero} {fsuc fzero} {fsuc (fsuc fzero)} (E02 , (s<s z<s)) (A013 , (s<s (s<s z<s)))) ≡ G₂ fzero (fsuc fzero) (E02 , (s<s z<s)) (maps3 m fzero (A013 , (s<s (s<s z<s)))))
    × (maps3 m (fsuc (fsuc fzero)) (cmpH {3} {fzero} {fsuc fzero} {fsuc (fsuc (fsuc fzero))} (W0 , z<s) (A023 , (s<s (s<s z<s)))) ≡ G₂ fzero (fsuc (fsuc fzero)) (W0 , z<s) (maps3 m fzero (A023 , (s<s (s<s z<s)))))
    × (maps3 m (fsuc (fsuc fzero)) (cmpH {3} {fzero} {fsuc fzero} {fsuc (fsuc (fsuc fzero))} (W1 , z<s) (A023 , (s<s (s<s z<s)))) ≡ G₂ fzero (fsuc (fsuc fzero)) (W1 , z<s) (maps3 m fzero (A023 , (s<s (s<s z<s)))))
    × (maps3 m (fsuc (fsuc fzero)) (cmpH {3} {fzero} {fsuc fzero} {fsuc (fsuc (fsuc fzero))} (W2 , z<s) (A023 , (s<s (s<s z<s)))) ≡ G₂ fzero (fsuc (fsuc fzero)) (W2 , z<s) (maps3 m fzero (A023 , (s<s (s<s z<s)))))
    × (maps3 m (fsuc fzero) (cmpH {3} {fzero} {fsuc fzero} {fsuc (fsuc fzero)} (E01 , (s<s z<s)) (A023 , (s<s (s<s z<s)))) ≡ G₂ fzero (fsuc fzero) (E01 , (s<s z<s)) (maps3 m fzero (A023 , (s<s (s<s z<s)))))
    × (maps3 m (fsuc fzero) (cmpH {3} {fzero} {fsuc fzero} {fsuc (fsuc fzero)} (E12 , (s<s z<s)) (A023 , (s<s (s<s z<s)))) ≡ G₂ fzero (fsuc fzero) (E12 , (s<s z<s)) (maps3 m fzero (A023 , (s<s (s<s z<s)))))
    × (maps3 m (fsuc fzero) (cmpH {3} {fzero} {fsuc fzero} {fsuc (fsuc fzero)} (E02 , (s<s z<s)) (A023 , (s<s (s<s z<s)))) ≡ G₂ fzero (fsuc fzero) (E02 , (s<s z<s)) (maps3 m fzero (A023 , (s<s (s<s z<s)))))
    × (maps3 m (fsuc (fsuc fzero)) (cmpH {3} {fzero} {fsuc fzero} {fsuc (fsuc (fsuc fzero))} (W0 , z<s) (A123 , (s<s (s<s z<s)))) ≡ G₂ fzero (fsuc (fsuc fzero)) (W0 , z<s) (maps3 m fzero (A123 , (s<s (s<s z<s)))))
    × (maps3 m (fsuc (fsuc fzero)) (cmpH {3} {fzero} {fsuc fzero} {fsuc (fsuc (fsuc fzero))} (W1 , z<s) (A123 , (s<s (s<s z<s)))) ≡ G₂ fzero (fsuc (fsuc fzero)) (W1 , z<s) (maps3 m fzero (A123 , (s<s (s<s z<s)))))
    × (maps3 m (fsuc (fsuc fzero)) (cmpH {3} {fzero} {fsuc fzero} {fsuc (fsuc (fsuc fzero))} (W2 , z<s) (A123 , (s<s (s<s z<s)))) ≡ G₂ fzero (fsuc (fsuc fzero)) (W2 , z<s) (maps3 m fzero (A123 , (s<s (s<s z<s)))))
    × (maps3 m (fsuc fzero) (cmpH {3} {fzero} {fsuc fzero} {fsuc (fsuc fzero)} (E01 , (s<s z<s)) (A123 , (s<s (s<s z<s)))) ≡ G₂ fzero (fsuc fzero) (E01 , (s<s z<s)) (maps3 m fzero (A123 , (s<s (s<s z<s)))))
    × (maps3 m (fsuc fzero) (cmpH {3} {fzero} {fsuc fzero} {fsuc (fsuc fzero)} (E12 , (s<s z<s)) (A123 , (s<s (s<s z<s)))) ≡ G₂ fzero (fsuc fzero) (E12 , (s<s z<s)) (maps3 m fzero (A123 , (s<s (s<s z<s)))))
    × (maps3 m (fsuc fzero) (cmpH {3} {fzero} {fsuc fzero} {fsuc (fsuc fzero)} (E02 , (s<s z<s)) (A123 , (s<s (s<s z<s)))) ≡ G₂ fzero (fsuc fzero) (E02 , (s<s z<s)) (maps3 m fzero (A123 , (s<s (s<s z<s)))))

  asmL : {m : Maps3} → Laws3 m → ConeLaw Xs₂ G₂ (maps3 m)
  asmL l fzero (fsuc fzero) (E01 , (s<s z<s)) (A012 , (s<s (s<s z<s))) = fst (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd l)))))))))))))))
  asmL l fzero (fsuc fzero) (E01 , (s<s z<s)) (A013 , (s<s (s<s z<s))) = fst (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd l)))))))))))))))))))))
  asmL l fzero (fsuc fzero) (E01 , (s<s z<s)) (keep (keep (skip (skip t201'))) , _) = ⊥-elim (noTh z<s t201')
  asmL l fzero (fsuc fzero) (E01 , (s<s z<s)) (A023 , (s<s (s<s z<s))) = fst (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd l)))))))))))))))))))))))))))
  asmL l fzero (fsuc fzero) (E01 , (s<s z<s)) (keep (skip (keep (skip t202'))) , _) = ⊥-elim (noTh z<s t202')
  asmL l fzero (fsuc fzero) (E01 , (s<s z<s)) (keep (skip (skip t203')) , _) = ⊥-elim (noTh (s<s z<s) t203')
  asmL l fzero (fsuc fzero) (E01 , (s<s z<s)) (A123 , (s<s (s<s z<s))) = fst (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd l)))))))))))))))))))))))))))))))))
  asmL l fzero (fsuc fzero) (E01 , (s<s z<s)) (skip (keep (keep (skip t204'))) , _) = ⊥-elim (noTh z<s t204')
  asmL l fzero (fsuc fzero) (E01 , (s<s z<s)) (skip (keep (skip t205')) , _) = ⊥-elim (noTh (s<s z<s) t205')
  asmL l fzero (fsuc fzero) (E01 , (s<s z<s)) (skip (skip t206') , _) = ⊥-elim (noTh (s<s (s<s z<s)) t206')
  asmL l fzero (fsuc fzero) (E02 , (s<s z<s)) (A012 , (s<s (s<s z<s))) = fst (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd l)))))))))))))))))
  asmL l fzero (fsuc fzero) (E02 , (s<s z<s)) (A013 , (s<s (s<s z<s))) = fst (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd l)))))))))))))))))))))))
  asmL l fzero (fsuc fzero) (E02 , (s<s z<s)) (keep (keep (skip (skip t201'))) , _) = ⊥-elim (noTh z<s t201')
  asmL l fzero (fsuc fzero) (E02 , (s<s z<s)) (A023 , (s<s (s<s z<s))) = fst (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd l)))))))))))))))))))))))))))))
  asmL l fzero (fsuc fzero) (E02 , (s<s z<s)) (keep (skip (keep (skip t202'))) , _) = ⊥-elim (noTh z<s t202')
  asmL l fzero (fsuc fzero) (E02 , (s<s z<s)) (keep (skip (skip t203')) , _) = ⊥-elim (noTh (s<s z<s) t203')
  asmL l fzero (fsuc fzero) (E02 , (s<s z<s)) (A123 , (s<s (s<s z<s))) = snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd l))))))))))))))))))))))))))))))))))
  asmL l fzero (fsuc fzero) (E02 , (s<s z<s)) (skip (keep (keep (skip t204'))) , _) = ⊥-elim (noTh z<s t204')
  asmL l fzero (fsuc fzero) (E02 , (s<s z<s)) (skip (keep (skip t205')) , _) = ⊥-elim (noTh (s<s z<s) t205')
  asmL l fzero (fsuc fzero) (E02 , (s<s z<s)) (skip (skip t206') , _) = ⊥-elim (noTh (s<s (s<s z<s)) t206')
  asmL l fzero (fsuc fzero) (keep (skip (skip t101')) , _) f = ⊥-elim (noTh z<s t101')
  asmL l fzero (fsuc fzero) (E12 , (s<s z<s)) (A012 , (s<s (s<s z<s))) = fst (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd l))))))))))))))))
  asmL l fzero (fsuc fzero) (E12 , (s<s z<s)) (A013 , (s<s (s<s z<s))) = fst (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd l))))))))))))))))))))))
  asmL l fzero (fsuc fzero) (E12 , (s<s z<s)) (keep (keep (skip (skip t201'))) , _) = ⊥-elim (noTh z<s t201')
  asmL l fzero (fsuc fzero) (E12 , (s<s z<s)) (A023 , (s<s (s<s z<s))) = fst (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd l))))))))))))))))))))))))))))
  asmL l fzero (fsuc fzero) (E12 , (s<s z<s)) (keep (skip (keep (skip t202'))) , _) = ⊥-elim (noTh z<s t202')
  asmL l fzero (fsuc fzero) (E12 , (s<s z<s)) (keep (skip (skip t203')) , _) = ⊥-elim (noTh (s<s z<s) t203')
  asmL l fzero (fsuc fzero) (E12 , (s<s z<s)) (A123 , (s<s (s<s z<s))) = fst (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd l))))))))))))))))))))))))))))))))))
  asmL l fzero (fsuc fzero) (E12 , (s<s z<s)) (skip (keep (keep (skip t204'))) , _) = ⊥-elim (noTh z<s t204')
  asmL l fzero (fsuc fzero) (E12 , (s<s z<s)) (skip (keep (skip t205')) , _) = ⊥-elim (noTh (s<s z<s) t205')
  asmL l fzero (fsuc fzero) (E12 , (s<s z<s)) (skip (skip t206') , _) = ⊥-elim (noTh (s<s (s<s z<s)) t206')
  asmL l fzero (fsuc fzero) (skip (keep (skip t102')) , _) f = ⊥-elim (noTh z<s t102')
  asmL l fzero (fsuc fzero) (skip (skip t103') , _) f = ⊥-elim (noTh (s<s z<s) t103')
  asmL l fzero (fsuc (fsuc fzero)) (W0 , z<s) (A012 , (s<s (s<s z<s))) = fst (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd l))))))))))))
  asmL l fzero (fsuc (fsuc fzero)) (W0 , z<s) (A013 , (s<s (s<s z<s))) = fst (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd l))))))))))))))))))
  asmL l fzero (fsuc (fsuc fzero)) (W0 , z<s) (keep (keep (skip (skip t201'))) , _) = ⊥-elim (noTh z<s t201')
  asmL l fzero (fsuc (fsuc fzero)) (W0 , z<s) (A023 , (s<s (s<s z<s))) = fst (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd l))))))))))))))))))))))))
  asmL l fzero (fsuc (fsuc fzero)) (W0 , z<s) (keep (skip (keep (skip t202'))) , _) = ⊥-elim (noTh z<s t202')
  asmL l fzero (fsuc (fsuc fzero)) (W0 , z<s) (keep (skip (skip t203')) , _) = ⊥-elim (noTh (s<s z<s) t203')
  asmL l fzero (fsuc (fsuc fzero)) (W0 , z<s) (A123 , (s<s (s<s z<s))) = fst (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd l))))))))))))))))))))))))))))))
  asmL l fzero (fsuc (fsuc fzero)) (W0 , z<s) (skip (keep (keep (skip t204'))) , _) = ⊥-elim (noTh z<s t204')
  asmL l fzero (fsuc (fsuc fzero)) (W0 , z<s) (skip (keep (skip t205')) , _) = ⊥-elim (noTh (s<s z<s) t205')
  asmL l fzero (fsuc (fsuc fzero)) (W0 , z<s) (skip (skip t206') , _) = ⊥-elim (noTh (s<s (s<s z<s)) t206')
  asmL l fzero (fsuc (fsuc fzero)) (W1 , z<s) (A012 , (s<s (s<s z<s))) = fst (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd l)))))))))))))
  asmL l fzero (fsuc (fsuc fzero)) (W1 , z<s) (A013 , (s<s (s<s z<s))) = fst (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd l)))))))))))))))))))
  asmL l fzero (fsuc (fsuc fzero)) (W1 , z<s) (keep (keep (skip (skip t201'))) , _) = ⊥-elim (noTh z<s t201')
  asmL l fzero (fsuc (fsuc fzero)) (W1 , z<s) (A023 , (s<s (s<s z<s))) = fst (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd l)))))))))))))))))))))))))
  asmL l fzero (fsuc (fsuc fzero)) (W1 , z<s) (keep (skip (keep (skip t202'))) , _) = ⊥-elim (noTh z<s t202')
  asmL l fzero (fsuc (fsuc fzero)) (W1 , z<s) (keep (skip (skip t203')) , _) = ⊥-elim (noTh (s<s z<s) t203')
  asmL l fzero (fsuc (fsuc fzero)) (W1 , z<s) (A123 , (s<s (s<s z<s))) = fst (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd l)))))))))))))))))))))))))))))))
  asmL l fzero (fsuc (fsuc fzero)) (W1 , z<s) (skip (keep (keep (skip t204'))) , _) = ⊥-elim (noTh z<s t204')
  asmL l fzero (fsuc (fsuc fzero)) (W1 , z<s) (skip (keep (skip t205')) , _) = ⊥-elim (noTh (s<s z<s) t205')
  asmL l fzero (fsuc (fsuc fzero)) (W1 , z<s) (skip (skip t206') , _) = ⊥-elim (noTh (s<s (s<s z<s)) t206')
  asmL l fzero (fsuc (fsuc fzero)) (W2 , z<s) (A012 , (s<s (s<s z<s))) = fst (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd l))))))))))))))
  asmL l fzero (fsuc (fsuc fzero)) (W2 , z<s) (A013 , (s<s (s<s z<s))) = fst (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd l))))))))))))))))))))
  asmL l fzero (fsuc (fsuc fzero)) (W2 , z<s) (keep (keep (skip (skip t201'))) , _) = ⊥-elim (noTh z<s t201')
  asmL l fzero (fsuc (fsuc fzero)) (W2 , z<s) (A023 , (s<s (s<s z<s))) = fst (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd l))))))))))))))))))))))))))
  asmL l fzero (fsuc (fsuc fzero)) (W2 , z<s) (keep (skip (keep (skip t202'))) , _) = ⊥-elim (noTh z<s t202')
  asmL l fzero (fsuc (fsuc fzero)) (W2 , z<s) (keep (skip (skip t203')) , _) = ⊥-elim (noTh (s<s z<s) t203')
  asmL l fzero (fsuc (fsuc fzero)) (W2 , z<s) (A123 , (s<s (s<s z<s))) = fst (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd l))))))))))))))))))))))))))))))))
  asmL l fzero (fsuc (fsuc fzero)) (W2 , z<s) (skip (keep (keep (skip t204'))) , _) = ⊥-elim (noTh z<s t204')
  asmL l fzero (fsuc (fsuc fzero)) (W2 , z<s) (skip (keep (skip t205')) , _) = ⊥-elim (noTh (s<s z<s) t205')
  asmL l fzero (fsuc (fsuc fzero)) (W2 , z<s) (skip (skip t206') , _) = ⊥-elim (noTh (s<s (s<s z<s)) t206')
  asmL l fzero (fsuc (fsuc fzero)) (skip (skip (skip t101')) , _) f = ⊥-elim (noTh z<s t101')
  asmL l (fsuc fzero) (fsuc (fsuc fzero)) (S0 , z<s) (F01 , (s<s z<s)) = fst l
  asmL l (fsuc fzero) (fsuc (fsuc fzero)) (S0 , z<s) (F02 , (s<s z<s)) = fst (snd (snd l))
  asmL l (fsuc fzero) (fsuc (fsuc fzero)) (S0 , z<s) (F03 , (s<s z<s)) = fst (snd (snd (snd (snd l))))
  asmL l (fsuc fzero) (fsuc (fsuc fzero)) (S0 , z<s) (keep (skip (skip (skip t201'))) , _) = ⊥-elim (noTh z<s t201')
  asmL l (fsuc fzero) (fsuc (fsuc fzero)) (S0 , z<s) (F12 , (s<s z<s)) = fst (snd (snd (snd (snd (snd (snd l))))))
  asmL l (fsuc fzero) (fsuc (fsuc fzero)) (S0 , z<s) (F13 , (s<s z<s)) = fst (snd (snd (snd (snd (snd (snd (snd (snd l))))))))
  asmL l (fsuc fzero) (fsuc (fsuc fzero)) (S0 , z<s) (skip (keep (skip (skip t202'))) , _) = ⊥-elim (noTh z<s t202')
  asmL l (fsuc fzero) (fsuc (fsuc fzero)) (S0 , z<s) (F23 , (s<s z<s)) = fst (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd l))))))))))
  asmL l (fsuc fzero) (fsuc (fsuc fzero)) (S0 , z<s) (skip (skip (keep (skip t203'))) , _) = ⊥-elim (noTh z<s t203')
  asmL l (fsuc fzero) (fsuc (fsuc fzero)) (S0 , z<s) (skip (skip (skip t204')) , _) = ⊥-elim (noTh (s<s z<s) t204')
  asmL l (fsuc fzero) (fsuc (fsuc fzero)) (S1 , z<s) (F01 , (s<s z<s)) = fst (snd l)
  asmL l (fsuc fzero) (fsuc (fsuc fzero)) (S1 , z<s) (F02 , (s<s z<s)) = fst (snd (snd (snd l)))
  asmL l (fsuc fzero) (fsuc (fsuc fzero)) (S1 , z<s) (F03 , (s<s z<s)) = fst (snd (snd (snd (snd (snd l)))))
  asmL l (fsuc fzero) (fsuc (fsuc fzero)) (S1 , z<s) (keep (skip (skip (skip t201'))) , _) = ⊥-elim (noTh z<s t201')
  asmL l (fsuc fzero) (fsuc (fsuc fzero)) (S1 , z<s) (F12 , (s<s z<s)) = fst (snd (snd (snd (snd (snd (snd (snd l)))))))
  asmL l (fsuc fzero) (fsuc (fsuc fzero)) (S1 , z<s) (F13 , (s<s z<s)) = fst (snd (snd (snd (snd (snd (snd (snd (snd (snd l)))))))))
  asmL l (fsuc fzero) (fsuc (fsuc fzero)) (S1 , z<s) (skip (keep (skip (skip t202'))) , _) = ⊥-elim (noTh z<s t202')
  asmL l (fsuc fzero) (fsuc (fsuc fzero)) (S1 , z<s) (F23 , (s<s z<s)) = fst (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd l)))))))))))
  asmL l (fsuc fzero) (fsuc (fsuc fzero)) (S1 , z<s) (skip (skip (keep (skip t203'))) , _) = ⊥-elim (noTh z<s t203')
  asmL l (fsuc fzero) (fsuc (fsuc fzero)) (S1 , z<s) (skip (skip (skip t204')) , _) = ⊥-elim (noTh (s<s z<s) t204')
  asmL l (fsuc fzero) (fsuc (fsuc fzero)) (skip (skip t101') , _) f = ⊥-elim (noTh z<s t101')
  asmL l fzero fzero g f = ⊥-elim (Hm-top 2 g)
  asmL l (fsuc fzero) fzero g f = ⊥-elim (Hm-up 1 fzero g)
  asmL l (fsuc fzero) (fsuc fzero) g f = ⊥-elim (Hm-top 1 g)
  asmL l (fsuc (fsuc fzero)) fzero g f = ⊥-elim (Hm-up 1 (fsuc fzero) g)
  asmL l (fsuc (fsuc fzero)) (fsuc fzero) g f = ⊥-elim (Hm-up 0 fzero g)
  asmL l (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) g f = ⊥-elim (Hm-top 0 g)
  asmL l (fsuc (fsuc (fsuc ()))) b2 g f
  asmL l b (fsuc (fsuc (fsuc ()))) g f

  restL : {m : Maps3} → ConeLaw Xs₂ G₂ (maps3 m) → Laws3 m
  restL λ' = λ' (fsuc fzero) (fsuc (fsuc fzero)) (S0 , z<s) (F01 , (s<s z<s))
            , λ' (fsuc fzero) (fsuc (fsuc fzero)) (S1 , z<s) (F01 , (s<s z<s))
            , λ' (fsuc fzero) (fsuc (fsuc fzero)) (S0 , z<s) (F02 , (s<s z<s))
            , λ' (fsuc fzero) (fsuc (fsuc fzero)) (S1 , z<s) (F02 , (s<s z<s))
            , λ' (fsuc fzero) (fsuc (fsuc fzero)) (S0 , z<s) (F03 , (s<s z<s))
            , λ' (fsuc fzero) (fsuc (fsuc fzero)) (S1 , z<s) (F03 , (s<s z<s))
            , λ' (fsuc fzero) (fsuc (fsuc fzero)) (S0 , z<s) (F12 , (s<s z<s))
            , λ' (fsuc fzero) (fsuc (fsuc fzero)) (S1 , z<s) (F12 , (s<s z<s))
            , λ' (fsuc fzero) (fsuc (fsuc fzero)) (S0 , z<s) (F13 , (s<s z<s))
            , λ' (fsuc fzero) (fsuc (fsuc fzero)) (S1 , z<s) (F13 , (s<s z<s))
            , λ' (fsuc fzero) (fsuc (fsuc fzero)) (S0 , z<s) (F23 , (s<s z<s))
            , λ' (fsuc fzero) (fsuc (fsuc fzero)) (S1 , z<s) (F23 , (s<s z<s))
            , λ' fzero (fsuc (fsuc fzero)) (W0 , z<s) (A012 , (s<s (s<s z<s)))
            , λ' fzero (fsuc (fsuc fzero)) (W1 , z<s) (A012 , (s<s (s<s z<s)))
            , λ' fzero (fsuc (fsuc fzero)) (W2 , z<s) (A012 , (s<s (s<s z<s)))
            , λ' fzero (fsuc fzero) (E01 , (s<s z<s)) (A012 , (s<s (s<s z<s)))
            , λ' fzero (fsuc fzero) (E12 , (s<s z<s)) (A012 , (s<s (s<s z<s)))
            , λ' fzero (fsuc fzero) (E02 , (s<s z<s)) (A012 , (s<s (s<s z<s)))
            , λ' fzero (fsuc (fsuc fzero)) (W0 , z<s) (A013 , (s<s (s<s z<s)))
            , λ' fzero (fsuc (fsuc fzero)) (W1 , z<s) (A013 , (s<s (s<s z<s)))
            , λ' fzero (fsuc (fsuc fzero)) (W2 , z<s) (A013 , (s<s (s<s z<s)))
            , λ' fzero (fsuc fzero) (E01 , (s<s z<s)) (A013 , (s<s (s<s z<s)))
            , λ' fzero (fsuc fzero) (E12 , (s<s z<s)) (A013 , (s<s (s<s z<s)))
            , λ' fzero (fsuc fzero) (E02 , (s<s z<s)) (A013 , (s<s (s<s z<s)))
            , λ' fzero (fsuc (fsuc fzero)) (W0 , z<s) (A023 , (s<s (s<s z<s)))
            , λ' fzero (fsuc (fsuc fzero)) (W1 , z<s) (A023 , (s<s (s<s z<s)))
            , λ' fzero (fsuc (fsuc fzero)) (W2 , z<s) (A023 , (s<s (s<s z<s)))
            , λ' fzero (fsuc fzero) (E01 , (s<s z<s)) (A023 , (s<s (s<s z<s)))
            , λ' fzero (fsuc fzero) (E12 , (s<s z<s)) (A023 , (s<s (s<s z<s)))
            , λ' fzero (fsuc fzero) (E02 , (s<s z<s)) (A023 , (s<s (s<s z<s)))
            , λ' fzero (fsuc (fsuc fzero)) (W0 , z<s) (A123 , (s<s (s<s z<s)))
            , λ' fzero (fsuc (fsuc fzero)) (W1 , z<s) (A123 , (s<s (s<s z<s)))
            , λ' fzero (fsuc (fsuc fzero)) (W2 , z<s) (A123 , (s<s (s<s z<s)))
            , λ' fzero (fsuc fzero) (E01 , (s<s z<s)) (A123 , (s<s (s<s z<s)))
            , λ' fzero (fsuc fzero) (E12 , (s<s z<s)) (A123 , (s<s (s<s z<s)))
            , λ' fzero (fsuc fzero) (E02 , (s<s z<s)) (A123 , (s<s (s<s z<s)))

  laws3E : (m : Maps3) → Laws3 m ≃ ConeLaw Xs₂ G₂ (maps3 m)
  laws3E m = asmL , qinv→isEquiv restL (λ _ → refl)
    (λ λ' → funext (λ b → funext (λ b2 → funext (λ g → funext (λ f → lem λ' b b2 g f)))))
    where
      lem : (λ' : ConeLaw Xs₂ G₂ (maps3 m)) (b b2 : Ob 2) (g : Hm 2 b b2) (f : Up 2 b)
          → asmL {m} (restL {m} λ') b b2 g f ≡ λ' b b2 g f
      lem λ' fzero (fsuc fzero) (E01 , (s<s z<s)) (A012 , (s<s (s<s z<s))) = refl
      lem λ' fzero (fsuc fzero) (E01 , (s<s z<s)) (A013 , (s<s (s<s z<s))) = refl
      lem λ' fzero (fsuc fzero) (E01 , (s<s z<s)) (keep (keep (skip (skip t201'))) , _) = ⊥-elim (noTh z<s t201')
      lem λ' fzero (fsuc fzero) (E01 , (s<s z<s)) (A023 , (s<s (s<s z<s))) = refl
      lem λ' fzero (fsuc fzero) (E01 , (s<s z<s)) (keep (skip (keep (skip t202'))) , _) = ⊥-elim (noTh z<s t202')
      lem λ' fzero (fsuc fzero) (E01 , (s<s z<s)) (keep (skip (skip t203')) , _) = ⊥-elim (noTh (s<s z<s) t203')
      lem λ' fzero (fsuc fzero) (E01 , (s<s z<s)) (A123 , (s<s (s<s z<s))) = refl
      lem λ' fzero (fsuc fzero) (E01 , (s<s z<s)) (skip (keep (keep (skip t204'))) , _) = ⊥-elim (noTh z<s t204')
      lem λ' fzero (fsuc fzero) (E01 , (s<s z<s)) (skip (keep (skip t205')) , _) = ⊥-elim (noTh (s<s z<s) t205')
      lem λ' fzero (fsuc fzero) (E01 , (s<s z<s)) (skip (skip t206') , _) = ⊥-elim (noTh (s<s (s<s z<s)) t206')
      lem λ' fzero (fsuc fzero) (E02 , (s<s z<s)) (A012 , (s<s (s<s z<s))) = refl
      lem λ' fzero (fsuc fzero) (E02 , (s<s z<s)) (A013 , (s<s (s<s z<s))) = refl
      lem λ' fzero (fsuc fzero) (E02 , (s<s z<s)) (keep (keep (skip (skip t201'))) , _) = ⊥-elim (noTh z<s t201')
      lem λ' fzero (fsuc fzero) (E02 , (s<s z<s)) (A023 , (s<s (s<s z<s))) = refl
      lem λ' fzero (fsuc fzero) (E02 , (s<s z<s)) (keep (skip (keep (skip t202'))) , _) = ⊥-elim (noTh z<s t202')
      lem λ' fzero (fsuc fzero) (E02 , (s<s z<s)) (keep (skip (skip t203')) , _) = ⊥-elim (noTh (s<s z<s) t203')
      lem λ' fzero (fsuc fzero) (E02 , (s<s z<s)) (A123 , (s<s (s<s z<s))) = refl
      lem λ' fzero (fsuc fzero) (E02 , (s<s z<s)) (skip (keep (keep (skip t204'))) , _) = ⊥-elim (noTh z<s t204')
      lem λ' fzero (fsuc fzero) (E02 , (s<s z<s)) (skip (keep (skip t205')) , _) = ⊥-elim (noTh (s<s z<s) t205')
      lem λ' fzero (fsuc fzero) (E02 , (s<s z<s)) (skip (skip t206') , _) = ⊥-elim (noTh (s<s (s<s z<s)) t206')
      lem λ' fzero (fsuc fzero) (keep (skip (skip t101')) , _) f = ⊥-elim (noTh z<s t101')
      lem λ' fzero (fsuc fzero) (E12 , (s<s z<s)) (A012 , (s<s (s<s z<s))) = refl
      lem λ' fzero (fsuc fzero) (E12 , (s<s z<s)) (A013 , (s<s (s<s z<s))) = refl
      lem λ' fzero (fsuc fzero) (E12 , (s<s z<s)) (keep (keep (skip (skip t201'))) , _) = ⊥-elim (noTh z<s t201')
      lem λ' fzero (fsuc fzero) (E12 , (s<s z<s)) (A023 , (s<s (s<s z<s))) = refl
      lem λ' fzero (fsuc fzero) (E12 , (s<s z<s)) (keep (skip (keep (skip t202'))) , _) = ⊥-elim (noTh z<s t202')
      lem λ' fzero (fsuc fzero) (E12 , (s<s z<s)) (keep (skip (skip t203')) , _) = ⊥-elim (noTh (s<s z<s) t203')
      lem λ' fzero (fsuc fzero) (E12 , (s<s z<s)) (A123 , (s<s (s<s z<s))) = refl
      lem λ' fzero (fsuc fzero) (E12 , (s<s z<s)) (skip (keep (keep (skip t204'))) , _) = ⊥-elim (noTh z<s t204')
      lem λ' fzero (fsuc fzero) (E12 , (s<s z<s)) (skip (keep (skip t205')) , _) = ⊥-elim (noTh (s<s z<s) t205')
      lem λ' fzero (fsuc fzero) (E12 , (s<s z<s)) (skip (skip t206') , _) = ⊥-elim (noTh (s<s (s<s z<s)) t206')
      lem λ' fzero (fsuc fzero) (skip (keep (skip t102')) , _) f = ⊥-elim (noTh z<s t102')
      lem λ' fzero (fsuc fzero) (skip (skip t103') , _) f = ⊥-elim (noTh (s<s z<s) t103')
      lem λ' fzero (fsuc (fsuc fzero)) (W0 , z<s) (A012 , (s<s (s<s z<s))) = refl
      lem λ' fzero (fsuc (fsuc fzero)) (W0 , z<s) (A013 , (s<s (s<s z<s))) = refl
      lem λ' fzero (fsuc (fsuc fzero)) (W0 , z<s) (keep (keep (skip (skip t201'))) , _) = ⊥-elim (noTh z<s t201')
      lem λ' fzero (fsuc (fsuc fzero)) (W0 , z<s) (A023 , (s<s (s<s z<s))) = refl
      lem λ' fzero (fsuc (fsuc fzero)) (W0 , z<s) (keep (skip (keep (skip t202'))) , _) = ⊥-elim (noTh z<s t202')
      lem λ' fzero (fsuc (fsuc fzero)) (W0 , z<s) (keep (skip (skip t203')) , _) = ⊥-elim (noTh (s<s z<s) t203')
      lem λ' fzero (fsuc (fsuc fzero)) (W0 , z<s) (A123 , (s<s (s<s z<s))) = refl
      lem λ' fzero (fsuc (fsuc fzero)) (W0 , z<s) (skip (keep (keep (skip t204'))) , _) = ⊥-elim (noTh z<s t204')
      lem λ' fzero (fsuc (fsuc fzero)) (W0 , z<s) (skip (keep (skip t205')) , _) = ⊥-elim (noTh (s<s z<s) t205')
      lem λ' fzero (fsuc (fsuc fzero)) (W0 , z<s) (skip (skip t206') , _) = ⊥-elim (noTh (s<s (s<s z<s)) t206')
      lem λ' fzero (fsuc (fsuc fzero)) (W1 , z<s) (A012 , (s<s (s<s z<s))) = refl
      lem λ' fzero (fsuc (fsuc fzero)) (W1 , z<s) (A013 , (s<s (s<s z<s))) = refl
      lem λ' fzero (fsuc (fsuc fzero)) (W1 , z<s) (keep (keep (skip (skip t201'))) , _) = ⊥-elim (noTh z<s t201')
      lem λ' fzero (fsuc (fsuc fzero)) (W1 , z<s) (A023 , (s<s (s<s z<s))) = refl
      lem λ' fzero (fsuc (fsuc fzero)) (W1 , z<s) (keep (skip (keep (skip t202'))) , _) = ⊥-elim (noTh z<s t202')
      lem λ' fzero (fsuc (fsuc fzero)) (W1 , z<s) (keep (skip (skip t203')) , _) = ⊥-elim (noTh (s<s z<s) t203')
      lem λ' fzero (fsuc (fsuc fzero)) (W1 , z<s) (A123 , (s<s (s<s z<s))) = refl
      lem λ' fzero (fsuc (fsuc fzero)) (W1 , z<s) (skip (keep (keep (skip t204'))) , _) = ⊥-elim (noTh z<s t204')
      lem λ' fzero (fsuc (fsuc fzero)) (W1 , z<s) (skip (keep (skip t205')) , _) = ⊥-elim (noTh (s<s z<s) t205')
      lem λ' fzero (fsuc (fsuc fzero)) (W1 , z<s) (skip (skip t206') , _) = ⊥-elim (noTh (s<s (s<s z<s)) t206')
      lem λ' fzero (fsuc (fsuc fzero)) (W2 , z<s) (A012 , (s<s (s<s z<s))) = refl
      lem λ' fzero (fsuc (fsuc fzero)) (W2 , z<s) (A013 , (s<s (s<s z<s))) = refl
      lem λ' fzero (fsuc (fsuc fzero)) (W2 , z<s) (keep (keep (skip (skip t201'))) , _) = ⊥-elim (noTh z<s t201')
      lem λ' fzero (fsuc (fsuc fzero)) (W2 , z<s) (A023 , (s<s (s<s z<s))) = refl
      lem λ' fzero (fsuc (fsuc fzero)) (W2 , z<s) (keep (skip (keep (skip t202'))) , _) = ⊥-elim (noTh z<s t202')
      lem λ' fzero (fsuc (fsuc fzero)) (W2 , z<s) (keep (skip (skip t203')) , _) = ⊥-elim (noTh (s<s z<s) t203')
      lem λ' fzero (fsuc (fsuc fzero)) (W2 , z<s) (A123 , (s<s (s<s z<s))) = refl
      lem λ' fzero (fsuc (fsuc fzero)) (W2 , z<s) (skip (keep (keep (skip t204'))) , _) = ⊥-elim (noTh z<s t204')
      lem λ' fzero (fsuc (fsuc fzero)) (W2 , z<s) (skip (keep (skip t205')) , _) = ⊥-elim (noTh (s<s z<s) t205')
      lem λ' fzero (fsuc (fsuc fzero)) (W2 , z<s) (skip (skip t206') , _) = ⊥-elim (noTh (s<s (s<s z<s)) t206')
      lem λ' fzero (fsuc (fsuc fzero)) (skip (skip (skip t101')) , _) f = ⊥-elim (noTh z<s t101')
      lem λ' (fsuc fzero) (fsuc (fsuc fzero)) (S0 , z<s) (F01 , (s<s z<s)) = refl
      lem λ' (fsuc fzero) (fsuc (fsuc fzero)) (S0 , z<s) (F02 , (s<s z<s)) = refl
      lem λ' (fsuc fzero) (fsuc (fsuc fzero)) (S0 , z<s) (F03 , (s<s z<s)) = refl
      lem λ' (fsuc fzero) (fsuc (fsuc fzero)) (S0 , z<s) (keep (skip (skip (skip t201'))) , _) = ⊥-elim (noTh z<s t201')
      lem λ' (fsuc fzero) (fsuc (fsuc fzero)) (S0 , z<s) (F12 , (s<s z<s)) = refl
      lem λ' (fsuc fzero) (fsuc (fsuc fzero)) (S0 , z<s) (F13 , (s<s z<s)) = refl
      lem λ' (fsuc fzero) (fsuc (fsuc fzero)) (S0 , z<s) (skip (keep (skip (skip t202'))) , _) = ⊥-elim (noTh z<s t202')
      lem λ' (fsuc fzero) (fsuc (fsuc fzero)) (S0 , z<s) (F23 , (s<s z<s)) = refl
      lem λ' (fsuc fzero) (fsuc (fsuc fzero)) (S0 , z<s) (skip (skip (keep (skip t203'))) , _) = ⊥-elim (noTh z<s t203')
      lem λ' (fsuc fzero) (fsuc (fsuc fzero)) (S0 , z<s) (skip (skip (skip t204')) , _) = ⊥-elim (noTh (s<s z<s) t204')
      lem λ' (fsuc fzero) (fsuc (fsuc fzero)) (S1 , z<s) (F01 , (s<s z<s)) = refl
      lem λ' (fsuc fzero) (fsuc (fsuc fzero)) (S1 , z<s) (F02 , (s<s z<s)) = refl
      lem λ' (fsuc fzero) (fsuc (fsuc fzero)) (S1 , z<s) (F03 , (s<s z<s)) = refl
      lem λ' (fsuc fzero) (fsuc (fsuc fzero)) (S1 , z<s) (keep (skip (skip (skip t201'))) , _) = ⊥-elim (noTh z<s t201')
      lem λ' (fsuc fzero) (fsuc (fsuc fzero)) (S1 , z<s) (F12 , (s<s z<s)) = refl
      lem λ' (fsuc fzero) (fsuc (fsuc fzero)) (S1 , z<s) (F13 , (s<s z<s)) = refl
      lem λ' (fsuc fzero) (fsuc (fsuc fzero)) (S1 , z<s) (skip (keep (skip (skip t202'))) , _) = ⊥-elim (noTh z<s t202')
      lem λ' (fsuc fzero) (fsuc (fsuc fzero)) (S1 , z<s) (F23 , (s<s z<s)) = refl
      lem λ' (fsuc fzero) (fsuc (fsuc fzero)) (S1 , z<s) (skip (skip (keep (skip t203'))) , _) = ⊥-elim (noTh z<s t203')
      lem λ' (fsuc fzero) (fsuc (fsuc fzero)) (S1 , z<s) (skip (skip (skip t204')) , _) = ⊥-elim (noTh (s<s z<s) t204')
      lem λ' (fsuc fzero) (fsuc (fsuc fzero)) (skip (skip t101') , _) f = ⊥-elim (noTh z<s t101')
      lem λ' fzero fzero g f = ⊥-elim (Hm-top 2 g)
      lem λ' (fsuc fzero) fzero g f = ⊥-elim (Hm-up 1 fzero g)
      lem λ' (fsuc fzero) (fsuc fzero) g f = ⊥-elim (Hm-top 1 g)
      lem λ' (fsuc (fsuc fzero)) fzero g f = ⊥-elim (Hm-up 1 (fsuc fzero) g)
      lem λ' (fsuc (fsuc fzero)) (fsuc fzero) g f = ⊥-elim (Hm-up 0 fzero g)
      lem λ' (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) g f = ⊥-elim (Hm-top 0 g)
      lem λ' (fsuc (fsuc (fsuc ()))) b2 g f
      lem λ' b (fsuc (fsuc (fsuc ()))) g f

  Sqs3 : (m : Maps3) → Laws3 m → Set
  Sqs3 m l =
    (asmL {m} l fzero (fsuc (fsuc fzero)) (cmpH {2} {fzero} {(fsuc fzero)} {(fsuc (fsuc fzero))} (S0 , z<s) (E01 , (s<s z<s))) (A012 , (s<s (s<s z<s))) ∙ Ψ₂ fzero (fsuc fzero) (fsuc (fsuc fzero)) (S0 , z<s) (E01 , (s<s z<s)) (maps3 m fzero (A012 , (s<s (s<s z<s)))) ≡ ap (maps3 m (fsuc (fsuc fzero))) (assocH {3} {fzero} {fsuc fzero} {fsuc (fsuc fzero)} {fsuc (fsuc (fsuc fzero))} (S0 , z<s) (E01 , (s<s z<s)) (A012 , (s<s (s<s z<s)))) ∙ (asmL {m} l (fsuc fzero) (fsuc (fsuc fzero)) (S0 , z<s) (cmpH {3} {fzero} {fsuc fzero} {fsuc (fsuc fzero)} (E01 , (s<s z<s)) (A012 , (s<s (s<s z<s)))) ∙ ap (G₂ (fsuc fzero) (fsuc (fsuc fzero)) (S0 , z<s)) (asmL {m} l fzero (fsuc fzero) (E01 , (s<s z<s)) (A012 , (s<s (s<s z<s))))))
    × (asmL {m} l fzero (fsuc (fsuc fzero)) (cmpH {2} {fzero} {(fsuc fzero)} {(fsuc (fsuc fzero))} (S1 , z<s) (E01 , (s<s z<s))) (A012 , (s<s (s<s z<s))) ∙ Ψ₂ fzero (fsuc fzero) (fsuc (fsuc fzero)) (S1 , z<s) (E01 , (s<s z<s)) (maps3 m fzero (A012 , (s<s (s<s z<s)))) ≡ ap (maps3 m (fsuc (fsuc fzero))) (assocH {3} {fzero} {fsuc fzero} {fsuc (fsuc fzero)} {fsuc (fsuc (fsuc fzero))} (S1 , z<s) (E01 , (s<s z<s)) (A012 , (s<s (s<s z<s)))) ∙ (asmL {m} l (fsuc fzero) (fsuc (fsuc fzero)) (S1 , z<s) (cmpH {3} {fzero} {fsuc fzero} {fsuc (fsuc fzero)} (E01 , (s<s z<s)) (A012 , (s<s (s<s z<s)))) ∙ ap (G₂ (fsuc fzero) (fsuc (fsuc fzero)) (S1 , z<s)) (asmL {m} l fzero (fsuc fzero) (E01 , (s<s z<s)) (A012 , (s<s (s<s z<s))))))
    × (asmL {m} l fzero (fsuc (fsuc fzero)) (cmpH {2} {fzero} {(fsuc fzero)} {(fsuc (fsuc fzero))} (S0 , z<s) (E12 , (s<s z<s))) (A012 , (s<s (s<s z<s))) ∙ Ψ₂ fzero (fsuc fzero) (fsuc (fsuc fzero)) (S0 , z<s) (E12 , (s<s z<s)) (maps3 m fzero (A012 , (s<s (s<s z<s)))) ≡ ap (maps3 m (fsuc (fsuc fzero))) (assocH {3} {fzero} {fsuc fzero} {fsuc (fsuc fzero)} {fsuc (fsuc (fsuc fzero))} (S0 , z<s) (E12 , (s<s z<s)) (A012 , (s<s (s<s z<s)))) ∙ (asmL {m} l (fsuc fzero) (fsuc (fsuc fzero)) (S0 , z<s) (cmpH {3} {fzero} {fsuc fzero} {fsuc (fsuc fzero)} (E12 , (s<s z<s)) (A012 , (s<s (s<s z<s)))) ∙ ap (G₂ (fsuc fzero) (fsuc (fsuc fzero)) (S0 , z<s)) (asmL {m} l fzero (fsuc fzero) (E12 , (s<s z<s)) (A012 , (s<s (s<s z<s))))))
    × (asmL {m} l fzero (fsuc (fsuc fzero)) (cmpH {2} {fzero} {(fsuc fzero)} {(fsuc (fsuc fzero))} (S1 , z<s) (E12 , (s<s z<s))) (A012 , (s<s (s<s z<s))) ∙ Ψ₂ fzero (fsuc fzero) (fsuc (fsuc fzero)) (S1 , z<s) (E12 , (s<s z<s)) (maps3 m fzero (A012 , (s<s (s<s z<s)))) ≡ ap (maps3 m (fsuc (fsuc fzero))) (assocH {3} {fzero} {fsuc fzero} {fsuc (fsuc fzero)} {fsuc (fsuc (fsuc fzero))} (S1 , z<s) (E12 , (s<s z<s)) (A012 , (s<s (s<s z<s)))) ∙ (asmL {m} l (fsuc fzero) (fsuc (fsuc fzero)) (S1 , z<s) (cmpH {3} {fzero} {fsuc fzero} {fsuc (fsuc fzero)} (E12 , (s<s z<s)) (A012 , (s<s (s<s z<s)))) ∙ ap (G₂ (fsuc fzero) (fsuc (fsuc fzero)) (S1 , z<s)) (asmL {m} l fzero (fsuc fzero) (E12 , (s<s z<s)) (A012 , (s<s (s<s z<s))))))
    × (asmL {m} l fzero (fsuc (fsuc fzero)) (cmpH {2} {fzero} {(fsuc fzero)} {(fsuc (fsuc fzero))} (S0 , z<s) (E02 , (s<s z<s))) (A012 , (s<s (s<s z<s))) ∙ Ψ₂ fzero (fsuc fzero) (fsuc (fsuc fzero)) (S0 , z<s) (E02 , (s<s z<s)) (maps3 m fzero (A012 , (s<s (s<s z<s)))) ≡ ap (maps3 m (fsuc (fsuc fzero))) (assocH {3} {fzero} {fsuc fzero} {fsuc (fsuc fzero)} {fsuc (fsuc (fsuc fzero))} (S0 , z<s) (E02 , (s<s z<s)) (A012 , (s<s (s<s z<s)))) ∙ (asmL {m} l (fsuc fzero) (fsuc (fsuc fzero)) (S0 , z<s) (cmpH {3} {fzero} {fsuc fzero} {fsuc (fsuc fzero)} (E02 , (s<s z<s)) (A012 , (s<s (s<s z<s)))) ∙ ap (G₂ (fsuc fzero) (fsuc (fsuc fzero)) (S0 , z<s)) (asmL {m} l fzero (fsuc fzero) (E02 , (s<s z<s)) (A012 , (s<s (s<s z<s))))))
    × (asmL {m} l fzero (fsuc (fsuc fzero)) (cmpH {2} {fzero} {(fsuc fzero)} {(fsuc (fsuc fzero))} (S1 , z<s) (E02 , (s<s z<s))) (A012 , (s<s (s<s z<s))) ∙ Ψ₂ fzero (fsuc fzero) (fsuc (fsuc fzero)) (S1 , z<s) (E02 , (s<s z<s)) (maps3 m fzero (A012 , (s<s (s<s z<s)))) ≡ ap (maps3 m (fsuc (fsuc fzero))) (assocH {3} {fzero} {fsuc fzero} {fsuc (fsuc fzero)} {fsuc (fsuc (fsuc fzero))} (S1 , z<s) (E02 , (s<s z<s)) (A012 , (s<s (s<s z<s)))) ∙ (asmL {m} l (fsuc fzero) (fsuc (fsuc fzero)) (S1 , z<s) (cmpH {3} {fzero} {fsuc fzero} {fsuc (fsuc fzero)} (E02 , (s<s z<s)) (A012 , (s<s (s<s z<s)))) ∙ ap (G₂ (fsuc fzero) (fsuc (fsuc fzero)) (S1 , z<s)) (asmL {m} l fzero (fsuc fzero) (E02 , (s<s z<s)) (A012 , (s<s (s<s z<s))))))
    × (asmL {m} l fzero (fsuc (fsuc fzero)) (cmpH {2} {fzero} {(fsuc fzero)} {(fsuc (fsuc fzero))} (S0 , z<s) (E01 , (s<s z<s))) (A013 , (s<s (s<s z<s))) ∙ Ψ₂ fzero (fsuc fzero) (fsuc (fsuc fzero)) (S0 , z<s) (E01 , (s<s z<s)) (maps3 m fzero (A013 , (s<s (s<s z<s)))) ≡ ap (maps3 m (fsuc (fsuc fzero))) (assocH {3} {fzero} {fsuc fzero} {fsuc (fsuc fzero)} {fsuc (fsuc (fsuc fzero))} (S0 , z<s) (E01 , (s<s z<s)) (A013 , (s<s (s<s z<s)))) ∙ (asmL {m} l (fsuc fzero) (fsuc (fsuc fzero)) (S0 , z<s) (cmpH {3} {fzero} {fsuc fzero} {fsuc (fsuc fzero)} (E01 , (s<s z<s)) (A013 , (s<s (s<s z<s)))) ∙ ap (G₂ (fsuc fzero) (fsuc (fsuc fzero)) (S0 , z<s)) (asmL {m} l fzero (fsuc fzero) (E01 , (s<s z<s)) (A013 , (s<s (s<s z<s))))))
    × (asmL {m} l fzero (fsuc (fsuc fzero)) (cmpH {2} {fzero} {(fsuc fzero)} {(fsuc (fsuc fzero))} (S1 , z<s) (E01 , (s<s z<s))) (A013 , (s<s (s<s z<s))) ∙ Ψ₂ fzero (fsuc fzero) (fsuc (fsuc fzero)) (S1 , z<s) (E01 , (s<s z<s)) (maps3 m fzero (A013 , (s<s (s<s z<s)))) ≡ ap (maps3 m (fsuc (fsuc fzero))) (assocH {3} {fzero} {fsuc fzero} {fsuc (fsuc fzero)} {fsuc (fsuc (fsuc fzero))} (S1 , z<s) (E01 , (s<s z<s)) (A013 , (s<s (s<s z<s)))) ∙ (asmL {m} l (fsuc fzero) (fsuc (fsuc fzero)) (S1 , z<s) (cmpH {3} {fzero} {fsuc fzero} {fsuc (fsuc fzero)} (E01 , (s<s z<s)) (A013 , (s<s (s<s z<s)))) ∙ ap (G₂ (fsuc fzero) (fsuc (fsuc fzero)) (S1 , z<s)) (asmL {m} l fzero (fsuc fzero) (E01 , (s<s z<s)) (A013 , (s<s (s<s z<s))))))
    × (asmL {m} l fzero (fsuc (fsuc fzero)) (cmpH {2} {fzero} {(fsuc fzero)} {(fsuc (fsuc fzero))} (S0 , z<s) (E12 , (s<s z<s))) (A013 , (s<s (s<s z<s))) ∙ Ψ₂ fzero (fsuc fzero) (fsuc (fsuc fzero)) (S0 , z<s) (E12 , (s<s z<s)) (maps3 m fzero (A013 , (s<s (s<s z<s)))) ≡ ap (maps3 m (fsuc (fsuc fzero))) (assocH {3} {fzero} {fsuc fzero} {fsuc (fsuc fzero)} {fsuc (fsuc (fsuc fzero))} (S0 , z<s) (E12 , (s<s z<s)) (A013 , (s<s (s<s z<s)))) ∙ (asmL {m} l (fsuc fzero) (fsuc (fsuc fzero)) (S0 , z<s) (cmpH {3} {fzero} {fsuc fzero} {fsuc (fsuc fzero)} (E12 , (s<s z<s)) (A013 , (s<s (s<s z<s)))) ∙ ap (G₂ (fsuc fzero) (fsuc (fsuc fzero)) (S0 , z<s)) (asmL {m} l fzero (fsuc fzero) (E12 , (s<s z<s)) (A013 , (s<s (s<s z<s))))))
    × (asmL {m} l fzero (fsuc (fsuc fzero)) (cmpH {2} {fzero} {(fsuc fzero)} {(fsuc (fsuc fzero))} (S1 , z<s) (E12 , (s<s z<s))) (A013 , (s<s (s<s z<s))) ∙ Ψ₂ fzero (fsuc fzero) (fsuc (fsuc fzero)) (S1 , z<s) (E12 , (s<s z<s)) (maps3 m fzero (A013 , (s<s (s<s z<s)))) ≡ ap (maps3 m (fsuc (fsuc fzero))) (assocH {3} {fzero} {fsuc fzero} {fsuc (fsuc fzero)} {fsuc (fsuc (fsuc fzero))} (S1 , z<s) (E12 , (s<s z<s)) (A013 , (s<s (s<s z<s)))) ∙ (asmL {m} l (fsuc fzero) (fsuc (fsuc fzero)) (S1 , z<s) (cmpH {3} {fzero} {fsuc fzero} {fsuc (fsuc fzero)} (E12 , (s<s z<s)) (A013 , (s<s (s<s z<s)))) ∙ ap (G₂ (fsuc fzero) (fsuc (fsuc fzero)) (S1 , z<s)) (asmL {m} l fzero (fsuc fzero) (E12 , (s<s z<s)) (A013 , (s<s (s<s z<s))))))
    × (asmL {m} l fzero (fsuc (fsuc fzero)) (cmpH {2} {fzero} {(fsuc fzero)} {(fsuc (fsuc fzero))} (S0 , z<s) (E02 , (s<s z<s))) (A013 , (s<s (s<s z<s))) ∙ Ψ₂ fzero (fsuc fzero) (fsuc (fsuc fzero)) (S0 , z<s) (E02 , (s<s z<s)) (maps3 m fzero (A013 , (s<s (s<s z<s)))) ≡ ap (maps3 m (fsuc (fsuc fzero))) (assocH {3} {fzero} {fsuc fzero} {fsuc (fsuc fzero)} {fsuc (fsuc (fsuc fzero))} (S0 , z<s) (E02 , (s<s z<s)) (A013 , (s<s (s<s z<s)))) ∙ (asmL {m} l (fsuc fzero) (fsuc (fsuc fzero)) (S0 , z<s) (cmpH {3} {fzero} {fsuc fzero} {fsuc (fsuc fzero)} (E02 , (s<s z<s)) (A013 , (s<s (s<s z<s)))) ∙ ap (G₂ (fsuc fzero) (fsuc (fsuc fzero)) (S0 , z<s)) (asmL {m} l fzero (fsuc fzero) (E02 , (s<s z<s)) (A013 , (s<s (s<s z<s))))))
    × (asmL {m} l fzero (fsuc (fsuc fzero)) (cmpH {2} {fzero} {(fsuc fzero)} {(fsuc (fsuc fzero))} (S1 , z<s) (E02 , (s<s z<s))) (A013 , (s<s (s<s z<s))) ∙ Ψ₂ fzero (fsuc fzero) (fsuc (fsuc fzero)) (S1 , z<s) (E02 , (s<s z<s)) (maps3 m fzero (A013 , (s<s (s<s z<s)))) ≡ ap (maps3 m (fsuc (fsuc fzero))) (assocH {3} {fzero} {fsuc fzero} {fsuc (fsuc fzero)} {fsuc (fsuc (fsuc fzero))} (S1 , z<s) (E02 , (s<s z<s)) (A013 , (s<s (s<s z<s)))) ∙ (asmL {m} l (fsuc fzero) (fsuc (fsuc fzero)) (S1 , z<s) (cmpH {3} {fzero} {fsuc fzero} {fsuc (fsuc fzero)} (E02 , (s<s z<s)) (A013 , (s<s (s<s z<s)))) ∙ ap (G₂ (fsuc fzero) (fsuc (fsuc fzero)) (S1 , z<s)) (asmL {m} l fzero (fsuc fzero) (E02 , (s<s z<s)) (A013 , (s<s (s<s z<s))))))
    × (asmL {m} l fzero (fsuc (fsuc fzero)) (cmpH {2} {fzero} {(fsuc fzero)} {(fsuc (fsuc fzero))} (S0 , z<s) (E01 , (s<s z<s))) (A023 , (s<s (s<s z<s))) ∙ Ψ₂ fzero (fsuc fzero) (fsuc (fsuc fzero)) (S0 , z<s) (E01 , (s<s z<s)) (maps3 m fzero (A023 , (s<s (s<s z<s)))) ≡ ap (maps3 m (fsuc (fsuc fzero))) (assocH {3} {fzero} {fsuc fzero} {fsuc (fsuc fzero)} {fsuc (fsuc (fsuc fzero))} (S0 , z<s) (E01 , (s<s z<s)) (A023 , (s<s (s<s z<s)))) ∙ (asmL {m} l (fsuc fzero) (fsuc (fsuc fzero)) (S0 , z<s) (cmpH {3} {fzero} {fsuc fzero} {fsuc (fsuc fzero)} (E01 , (s<s z<s)) (A023 , (s<s (s<s z<s)))) ∙ ap (G₂ (fsuc fzero) (fsuc (fsuc fzero)) (S0 , z<s)) (asmL {m} l fzero (fsuc fzero) (E01 , (s<s z<s)) (A023 , (s<s (s<s z<s))))))
    × (asmL {m} l fzero (fsuc (fsuc fzero)) (cmpH {2} {fzero} {(fsuc fzero)} {(fsuc (fsuc fzero))} (S1 , z<s) (E01 , (s<s z<s))) (A023 , (s<s (s<s z<s))) ∙ Ψ₂ fzero (fsuc fzero) (fsuc (fsuc fzero)) (S1 , z<s) (E01 , (s<s z<s)) (maps3 m fzero (A023 , (s<s (s<s z<s)))) ≡ ap (maps3 m (fsuc (fsuc fzero))) (assocH {3} {fzero} {fsuc fzero} {fsuc (fsuc fzero)} {fsuc (fsuc (fsuc fzero))} (S1 , z<s) (E01 , (s<s z<s)) (A023 , (s<s (s<s z<s)))) ∙ (asmL {m} l (fsuc fzero) (fsuc (fsuc fzero)) (S1 , z<s) (cmpH {3} {fzero} {fsuc fzero} {fsuc (fsuc fzero)} (E01 , (s<s z<s)) (A023 , (s<s (s<s z<s)))) ∙ ap (G₂ (fsuc fzero) (fsuc (fsuc fzero)) (S1 , z<s)) (asmL {m} l fzero (fsuc fzero) (E01 , (s<s z<s)) (A023 , (s<s (s<s z<s))))))
    × (asmL {m} l fzero (fsuc (fsuc fzero)) (cmpH {2} {fzero} {(fsuc fzero)} {(fsuc (fsuc fzero))} (S0 , z<s) (E12 , (s<s z<s))) (A023 , (s<s (s<s z<s))) ∙ Ψ₂ fzero (fsuc fzero) (fsuc (fsuc fzero)) (S0 , z<s) (E12 , (s<s z<s)) (maps3 m fzero (A023 , (s<s (s<s z<s)))) ≡ ap (maps3 m (fsuc (fsuc fzero))) (assocH {3} {fzero} {fsuc fzero} {fsuc (fsuc fzero)} {fsuc (fsuc (fsuc fzero))} (S0 , z<s) (E12 , (s<s z<s)) (A023 , (s<s (s<s z<s)))) ∙ (asmL {m} l (fsuc fzero) (fsuc (fsuc fzero)) (S0 , z<s) (cmpH {3} {fzero} {fsuc fzero} {fsuc (fsuc fzero)} (E12 , (s<s z<s)) (A023 , (s<s (s<s z<s)))) ∙ ap (G₂ (fsuc fzero) (fsuc (fsuc fzero)) (S0 , z<s)) (asmL {m} l fzero (fsuc fzero) (E12 , (s<s z<s)) (A023 , (s<s (s<s z<s))))))
    × (asmL {m} l fzero (fsuc (fsuc fzero)) (cmpH {2} {fzero} {(fsuc fzero)} {(fsuc (fsuc fzero))} (S1 , z<s) (E12 , (s<s z<s))) (A023 , (s<s (s<s z<s))) ∙ Ψ₂ fzero (fsuc fzero) (fsuc (fsuc fzero)) (S1 , z<s) (E12 , (s<s z<s)) (maps3 m fzero (A023 , (s<s (s<s z<s)))) ≡ ap (maps3 m (fsuc (fsuc fzero))) (assocH {3} {fzero} {fsuc fzero} {fsuc (fsuc fzero)} {fsuc (fsuc (fsuc fzero))} (S1 , z<s) (E12 , (s<s z<s)) (A023 , (s<s (s<s z<s)))) ∙ (asmL {m} l (fsuc fzero) (fsuc (fsuc fzero)) (S1 , z<s) (cmpH {3} {fzero} {fsuc fzero} {fsuc (fsuc fzero)} (E12 , (s<s z<s)) (A023 , (s<s (s<s z<s)))) ∙ ap (G₂ (fsuc fzero) (fsuc (fsuc fzero)) (S1 , z<s)) (asmL {m} l fzero (fsuc fzero) (E12 , (s<s z<s)) (A023 , (s<s (s<s z<s))))))
    × (asmL {m} l fzero (fsuc (fsuc fzero)) (cmpH {2} {fzero} {(fsuc fzero)} {(fsuc (fsuc fzero))} (S0 , z<s) (E02 , (s<s z<s))) (A023 , (s<s (s<s z<s))) ∙ Ψ₂ fzero (fsuc fzero) (fsuc (fsuc fzero)) (S0 , z<s) (E02 , (s<s z<s)) (maps3 m fzero (A023 , (s<s (s<s z<s)))) ≡ ap (maps3 m (fsuc (fsuc fzero))) (assocH {3} {fzero} {fsuc fzero} {fsuc (fsuc fzero)} {fsuc (fsuc (fsuc fzero))} (S0 , z<s) (E02 , (s<s z<s)) (A023 , (s<s (s<s z<s)))) ∙ (asmL {m} l (fsuc fzero) (fsuc (fsuc fzero)) (S0 , z<s) (cmpH {3} {fzero} {fsuc fzero} {fsuc (fsuc fzero)} (E02 , (s<s z<s)) (A023 , (s<s (s<s z<s)))) ∙ ap (G₂ (fsuc fzero) (fsuc (fsuc fzero)) (S0 , z<s)) (asmL {m} l fzero (fsuc fzero) (E02 , (s<s z<s)) (A023 , (s<s (s<s z<s))))))
    × (asmL {m} l fzero (fsuc (fsuc fzero)) (cmpH {2} {fzero} {(fsuc fzero)} {(fsuc (fsuc fzero))} (S1 , z<s) (E02 , (s<s z<s))) (A023 , (s<s (s<s z<s))) ∙ Ψ₂ fzero (fsuc fzero) (fsuc (fsuc fzero)) (S1 , z<s) (E02 , (s<s z<s)) (maps3 m fzero (A023 , (s<s (s<s z<s)))) ≡ ap (maps3 m (fsuc (fsuc fzero))) (assocH {3} {fzero} {fsuc fzero} {fsuc (fsuc fzero)} {fsuc (fsuc (fsuc fzero))} (S1 , z<s) (E02 , (s<s z<s)) (A023 , (s<s (s<s z<s)))) ∙ (asmL {m} l (fsuc fzero) (fsuc (fsuc fzero)) (S1 , z<s) (cmpH {3} {fzero} {fsuc fzero} {fsuc (fsuc fzero)} (E02 , (s<s z<s)) (A023 , (s<s (s<s z<s)))) ∙ ap (G₂ (fsuc fzero) (fsuc (fsuc fzero)) (S1 , z<s)) (asmL {m} l fzero (fsuc fzero) (E02 , (s<s z<s)) (A023 , (s<s (s<s z<s))))))
    × (asmL {m} l fzero (fsuc (fsuc fzero)) (cmpH {2} {fzero} {(fsuc fzero)} {(fsuc (fsuc fzero))} (S0 , z<s) (E01 , (s<s z<s))) (A123 , (s<s (s<s z<s))) ∙ Ψ₂ fzero (fsuc fzero) (fsuc (fsuc fzero)) (S0 , z<s) (E01 , (s<s z<s)) (maps3 m fzero (A123 , (s<s (s<s z<s)))) ≡ ap (maps3 m (fsuc (fsuc fzero))) (assocH {3} {fzero} {fsuc fzero} {fsuc (fsuc fzero)} {fsuc (fsuc (fsuc fzero))} (S0 , z<s) (E01 , (s<s z<s)) (A123 , (s<s (s<s z<s)))) ∙ (asmL {m} l (fsuc fzero) (fsuc (fsuc fzero)) (S0 , z<s) (cmpH {3} {fzero} {fsuc fzero} {fsuc (fsuc fzero)} (E01 , (s<s z<s)) (A123 , (s<s (s<s z<s)))) ∙ ap (G₂ (fsuc fzero) (fsuc (fsuc fzero)) (S0 , z<s)) (asmL {m} l fzero (fsuc fzero) (E01 , (s<s z<s)) (A123 , (s<s (s<s z<s))))))
    × (asmL {m} l fzero (fsuc (fsuc fzero)) (cmpH {2} {fzero} {(fsuc fzero)} {(fsuc (fsuc fzero))} (S1 , z<s) (E01 , (s<s z<s))) (A123 , (s<s (s<s z<s))) ∙ Ψ₂ fzero (fsuc fzero) (fsuc (fsuc fzero)) (S1 , z<s) (E01 , (s<s z<s)) (maps3 m fzero (A123 , (s<s (s<s z<s)))) ≡ ap (maps3 m (fsuc (fsuc fzero))) (assocH {3} {fzero} {fsuc fzero} {fsuc (fsuc fzero)} {fsuc (fsuc (fsuc fzero))} (S1 , z<s) (E01 , (s<s z<s)) (A123 , (s<s (s<s z<s)))) ∙ (asmL {m} l (fsuc fzero) (fsuc (fsuc fzero)) (S1 , z<s) (cmpH {3} {fzero} {fsuc fzero} {fsuc (fsuc fzero)} (E01 , (s<s z<s)) (A123 , (s<s (s<s z<s)))) ∙ ap (G₂ (fsuc fzero) (fsuc (fsuc fzero)) (S1 , z<s)) (asmL {m} l fzero (fsuc fzero) (E01 , (s<s z<s)) (A123 , (s<s (s<s z<s))))))
    × (asmL {m} l fzero (fsuc (fsuc fzero)) (cmpH {2} {fzero} {(fsuc fzero)} {(fsuc (fsuc fzero))} (S0 , z<s) (E12 , (s<s z<s))) (A123 , (s<s (s<s z<s))) ∙ Ψ₂ fzero (fsuc fzero) (fsuc (fsuc fzero)) (S0 , z<s) (E12 , (s<s z<s)) (maps3 m fzero (A123 , (s<s (s<s z<s)))) ≡ ap (maps3 m (fsuc (fsuc fzero))) (assocH {3} {fzero} {fsuc fzero} {fsuc (fsuc fzero)} {fsuc (fsuc (fsuc fzero))} (S0 , z<s) (E12 , (s<s z<s)) (A123 , (s<s (s<s z<s)))) ∙ (asmL {m} l (fsuc fzero) (fsuc (fsuc fzero)) (S0 , z<s) (cmpH {3} {fzero} {fsuc fzero} {fsuc (fsuc fzero)} (E12 , (s<s z<s)) (A123 , (s<s (s<s z<s)))) ∙ ap (G₂ (fsuc fzero) (fsuc (fsuc fzero)) (S0 , z<s)) (asmL {m} l fzero (fsuc fzero) (E12 , (s<s z<s)) (A123 , (s<s (s<s z<s))))))
    × (asmL {m} l fzero (fsuc (fsuc fzero)) (cmpH {2} {fzero} {(fsuc fzero)} {(fsuc (fsuc fzero))} (S1 , z<s) (E12 , (s<s z<s))) (A123 , (s<s (s<s z<s))) ∙ Ψ₂ fzero (fsuc fzero) (fsuc (fsuc fzero)) (S1 , z<s) (E12 , (s<s z<s)) (maps3 m fzero (A123 , (s<s (s<s z<s)))) ≡ ap (maps3 m (fsuc (fsuc fzero))) (assocH {3} {fzero} {fsuc fzero} {fsuc (fsuc fzero)} {fsuc (fsuc (fsuc fzero))} (S1 , z<s) (E12 , (s<s z<s)) (A123 , (s<s (s<s z<s)))) ∙ (asmL {m} l (fsuc fzero) (fsuc (fsuc fzero)) (S1 , z<s) (cmpH {3} {fzero} {fsuc fzero} {fsuc (fsuc fzero)} (E12 , (s<s z<s)) (A123 , (s<s (s<s z<s)))) ∙ ap (G₂ (fsuc fzero) (fsuc (fsuc fzero)) (S1 , z<s)) (asmL {m} l fzero (fsuc fzero) (E12 , (s<s z<s)) (A123 , (s<s (s<s z<s))))))
    × (asmL {m} l fzero (fsuc (fsuc fzero)) (cmpH {2} {fzero} {(fsuc fzero)} {(fsuc (fsuc fzero))} (S0 , z<s) (E02 , (s<s z<s))) (A123 , (s<s (s<s z<s))) ∙ Ψ₂ fzero (fsuc fzero) (fsuc (fsuc fzero)) (S0 , z<s) (E02 , (s<s z<s)) (maps3 m fzero (A123 , (s<s (s<s z<s)))) ≡ ap (maps3 m (fsuc (fsuc fzero))) (assocH {3} {fzero} {fsuc fzero} {fsuc (fsuc fzero)} {fsuc (fsuc (fsuc fzero))} (S0 , z<s) (E02 , (s<s z<s)) (A123 , (s<s (s<s z<s)))) ∙ (asmL {m} l (fsuc fzero) (fsuc (fsuc fzero)) (S0 , z<s) (cmpH {3} {fzero} {fsuc fzero} {fsuc (fsuc fzero)} (E02 , (s<s z<s)) (A123 , (s<s (s<s z<s)))) ∙ ap (G₂ (fsuc fzero) (fsuc (fsuc fzero)) (S0 , z<s)) (asmL {m} l fzero (fsuc fzero) (E02 , (s<s z<s)) (A123 , (s<s (s<s z<s))))))
    × (asmL {m} l fzero (fsuc (fsuc fzero)) (cmpH {2} {fzero} {(fsuc fzero)} {(fsuc (fsuc fzero))} (S1 , z<s) (E02 , (s<s z<s))) (A123 , (s<s (s<s z<s))) ∙ Ψ₂ fzero (fsuc fzero) (fsuc (fsuc fzero)) (S1 , z<s) (E02 , (s<s z<s)) (maps3 m fzero (A123 , (s<s (s<s z<s)))) ≡ ap (maps3 m (fsuc (fsuc fzero))) (assocH {3} {fzero} {fsuc fzero} {fsuc (fsuc fzero)} {fsuc (fsuc (fsuc fzero))} (S1 , z<s) (E02 , (s<s z<s)) (A123 , (s<s (s<s z<s)))) ∙ (asmL {m} l (fsuc fzero) (fsuc (fsuc fzero)) (S1 , z<s) (cmpH {3} {fzero} {fsuc fzero} {fsuc (fsuc fzero)} (E02 , (s<s z<s)) (A123 , (s<s (s<s z<s)))) ∙ ap (G₂ (fsuc fzero) (fsuc (fsuc fzero)) (S1 , z<s)) (asmL {m} l fzero (fsuc fzero) (E02 , (s<s z<s)) (A123 , (s<s (s<s z<s))))))

  asmS : {m : Maps3} {l : Laws3 m} → Sqs3 m l → ConeSq Xs₂ G₂ Ψ₂ (maps3 m) (asmL {m} l)
  asmS q fzero (fsuc fzero) (fsuc (fsuc fzero)) (S0 , z<s) (E01 , (s<s z<s)) (A012 , (s<s (s<s z<s))) = fst q
  asmS q fzero (fsuc fzero) (fsuc (fsuc fzero)) (S0 , z<s) (E01 , (s<s z<s)) (A013 , (s<s (s<s z<s))) = fst (snd (snd (snd (snd (snd (snd q))))))
  asmS q fzero (fsuc fzero) (fsuc (fsuc fzero)) (S0 , z<s) (E01 , (s<s z<s)) (keep (keep (skip (skip t401'))) , _) = ⊥-elim (noTh z<s t401')
  asmS q fzero (fsuc fzero) (fsuc (fsuc fzero)) (S0 , z<s) (E01 , (s<s z<s)) (A023 , (s<s (s<s z<s))) = fst (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd q))))))))))))
  asmS q fzero (fsuc fzero) (fsuc (fsuc fzero)) (S0 , z<s) (E01 , (s<s z<s)) (keep (skip (keep (skip t402'))) , _) = ⊥-elim (noTh z<s t402')
  asmS q fzero (fsuc fzero) (fsuc (fsuc fzero)) (S0 , z<s) (E01 , (s<s z<s)) (keep (skip (skip t403')) , _) = ⊥-elim (noTh (s<s z<s) t403')
  asmS q fzero (fsuc fzero) (fsuc (fsuc fzero)) (S0 , z<s) (E01 , (s<s z<s)) (A123 , (s<s (s<s z<s))) = fst (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd q))))))))))))))))))
  asmS q fzero (fsuc fzero) (fsuc (fsuc fzero)) (S0 , z<s) (E01 , (s<s z<s)) (skip (keep (keep (skip t404'))) , _) = ⊥-elim (noTh z<s t404')
  asmS q fzero (fsuc fzero) (fsuc (fsuc fzero)) (S0 , z<s) (E01 , (s<s z<s)) (skip (keep (skip t405')) , _) = ⊥-elim (noTh (s<s z<s) t405')
  asmS q fzero (fsuc fzero) (fsuc (fsuc fzero)) (S0 , z<s) (E01 , (s<s z<s)) (skip (skip t406') , _) = ⊥-elim (noTh (s<s (s<s z<s)) t406')
  asmS q fzero (fsuc fzero) (fsuc (fsuc fzero)) (S0 , z<s) (E02 , (s<s z<s)) (A012 , (s<s (s<s z<s))) = fst (snd (snd (snd (snd q))))
  asmS q fzero (fsuc fzero) (fsuc (fsuc fzero)) (S0 , z<s) (E02 , (s<s z<s)) (A013 , (s<s (s<s z<s))) = fst (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd q))))))))))
  asmS q fzero (fsuc fzero) (fsuc (fsuc fzero)) (S0 , z<s) (E02 , (s<s z<s)) (keep (keep (skip (skip t401'))) , _) = ⊥-elim (noTh z<s t401')
  asmS q fzero (fsuc fzero) (fsuc (fsuc fzero)) (S0 , z<s) (E02 , (s<s z<s)) (A023 , (s<s (s<s z<s))) = fst (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd q))))))))))))))))
  asmS q fzero (fsuc fzero) (fsuc (fsuc fzero)) (S0 , z<s) (E02 , (s<s z<s)) (keep (skip (keep (skip t402'))) , _) = ⊥-elim (noTh z<s t402')
  asmS q fzero (fsuc fzero) (fsuc (fsuc fzero)) (S0 , z<s) (E02 , (s<s z<s)) (keep (skip (skip t403')) , _) = ⊥-elim (noTh (s<s z<s) t403')
  asmS q fzero (fsuc fzero) (fsuc (fsuc fzero)) (S0 , z<s) (E02 , (s<s z<s)) (A123 , (s<s (s<s z<s))) = fst (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd q))))))))))))))))))))))
  asmS q fzero (fsuc fzero) (fsuc (fsuc fzero)) (S0 , z<s) (E02 , (s<s z<s)) (skip (keep (keep (skip t404'))) , _) = ⊥-elim (noTh z<s t404')
  asmS q fzero (fsuc fzero) (fsuc (fsuc fzero)) (S0 , z<s) (E02 , (s<s z<s)) (skip (keep (skip t405')) , _) = ⊥-elim (noTh (s<s z<s) t405')
  asmS q fzero (fsuc fzero) (fsuc (fsuc fzero)) (S0 , z<s) (E02 , (s<s z<s)) (skip (skip t406') , _) = ⊥-elim (noTh (s<s (s<s z<s)) t406')
  asmS q fzero (fsuc fzero) (fsuc (fsuc fzero)) (S0 , z<s) (keep (skip (skip t101')) , _) h = ⊥-elim (noTh z<s t101')
  asmS q fzero (fsuc fzero) (fsuc (fsuc fzero)) (S0 , z<s) (E12 , (s<s z<s)) (A012 , (s<s (s<s z<s))) = fst (snd (snd q))
  asmS q fzero (fsuc fzero) (fsuc (fsuc fzero)) (S0 , z<s) (E12 , (s<s z<s)) (A013 , (s<s (s<s z<s))) = fst (snd (snd (snd (snd (snd (snd (snd (snd q))))))))
  asmS q fzero (fsuc fzero) (fsuc (fsuc fzero)) (S0 , z<s) (E12 , (s<s z<s)) (keep (keep (skip (skip t401'))) , _) = ⊥-elim (noTh z<s t401')
  asmS q fzero (fsuc fzero) (fsuc (fsuc fzero)) (S0 , z<s) (E12 , (s<s z<s)) (A023 , (s<s (s<s z<s))) = fst (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd q))))))))))))))
  asmS q fzero (fsuc fzero) (fsuc (fsuc fzero)) (S0 , z<s) (E12 , (s<s z<s)) (keep (skip (keep (skip t402'))) , _) = ⊥-elim (noTh z<s t402')
  asmS q fzero (fsuc fzero) (fsuc (fsuc fzero)) (S0 , z<s) (E12 , (s<s z<s)) (keep (skip (skip t403')) , _) = ⊥-elim (noTh (s<s z<s) t403')
  asmS q fzero (fsuc fzero) (fsuc (fsuc fzero)) (S0 , z<s) (E12 , (s<s z<s)) (A123 , (s<s (s<s z<s))) = fst (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd q))))))))))))))))))))
  asmS q fzero (fsuc fzero) (fsuc (fsuc fzero)) (S0 , z<s) (E12 , (s<s z<s)) (skip (keep (keep (skip t404'))) , _) = ⊥-elim (noTh z<s t404')
  asmS q fzero (fsuc fzero) (fsuc (fsuc fzero)) (S0 , z<s) (E12 , (s<s z<s)) (skip (keep (skip t405')) , _) = ⊥-elim (noTh (s<s z<s) t405')
  asmS q fzero (fsuc fzero) (fsuc (fsuc fzero)) (S0 , z<s) (E12 , (s<s z<s)) (skip (skip t406') , _) = ⊥-elim (noTh (s<s (s<s z<s)) t406')
  asmS q fzero (fsuc fzero) (fsuc (fsuc fzero)) (S0 , z<s) (skip (keep (skip t102')) , _) h = ⊥-elim (noTh z<s t102')
  asmS q fzero (fsuc fzero) (fsuc (fsuc fzero)) (S0 , z<s) (skip (skip t103') , _) h = ⊥-elim (noTh (s<s z<s) t103')
  asmS q fzero (fsuc fzero) (fsuc (fsuc fzero)) (S1 , z<s) (E01 , (s<s z<s)) (A012 , (s<s (s<s z<s))) = fst (snd q)
  asmS q fzero (fsuc fzero) (fsuc (fsuc fzero)) (S1 , z<s) (E01 , (s<s z<s)) (A013 , (s<s (s<s z<s))) = fst (snd (snd (snd (snd (snd (snd (snd q)))))))
  asmS q fzero (fsuc fzero) (fsuc (fsuc fzero)) (S1 , z<s) (E01 , (s<s z<s)) (keep (keep (skip (skip t401'))) , _) = ⊥-elim (noTh z<s t401')
  asmS q fzero (fsuc fzero) (fsuc (fsuc fzero)) (S1 , z<s) (E01 , (s<s z<s)) (A023 , (s<s (s<s z<s))) = fst (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd q)))))))))))))
  asmS q fzero (fsuc fzero) (fsuc (fsuc fzero)) (S1 , z<s) (E01 , (s<s z<s)) (keep (skip (keep (skip t402'))) , _) = ⊥-elim (noTh z<s t402')
  asmS q fzero (fsuc fzero) (fsuc (fsuc fzero)) (S1 , z<s) (E01 , (s<s z<s)) (keep (skip (skip t403')) , _) = ⊥-elim (noTh (s<s z<s) t403')
  asmS q fzero (fsuc fzero) (fsuc (fsuc fzero)) (S1 , z<s) (E01 , (s<s z<s)) (A123 , (s<s (s<s z<s))) = fst (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd q)))))))))))))))))))
  asmS q fzero (fsuc fzero) (fsuc (fsuc fzero)) (S1 , z<s) (E01 , (s<s z<s)) (skip (keep (keep (skip t404'))) , _) = ⊥-elim (noTh z<s t404')
  asmS q fzero (fsuc fzero) (fsuc (fsuc fzero)) (S1 , z<s) (E01 , (s<s z<s)) (skip (keep (skip t405')) , _) = ⊥-elim (noTh (s<s z<s) t405')
  asmS q fzero (fsuc fzero) (fsuc (fsuc fzero)) (S1 , z<s) (E01 , (s<s z<s)) (skip (skip t406') , _) = ⊥-elim (noTh (s<s (s<s z<s)) t406')
  asmS q fzero (fsuc fzero) (fsuc (fsuc fzero)) (S1 , z<s) (E02 , (s<s z<s)) (A012 , (s<s (s<s z<s))) = fst (snd (snd (snd (snd (snd q)))))
  asmS q fzero (fsuc fzero) (fsuc (fsuc fzero)) (S1 , z<s) (E02 , (s<s z<s)) (A013 , (s<s (s<s z<s))) = fst (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd q)))))))))))
  asmS q fzero (fsuc fzero) (fsuc (fsuc fzero)) (S1 , z<s) (E02 , (s<s z<s)) (keep (keep (skip (skip t401'))) , _) = ⊥-elim (noTh z<s t401')
  asmS q fzero (fsuc fzero) (fsuc (fsuc fzero)) (S1 , z<s) (E02 , (s<s z<s)) (A023 , (s<s (s<s z<s))) = fst (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd q)))))))))))))))))
  asmS q fzero (fsuc fzero) (fsuc (fsuc fzero)) (S1 , z<s) (E02 , (s<s z<s)) (keep (skip (keep (skip t402'))) , _) = ⊥-elim (noTh z<s t402')
  asmS q fzero (fsuc fzero) (fsuc (fsuc fzero)) (S1 , z<s) (E02 , (s<s z<s)) (keep (skip (skip t403')) , _) = ⊥-elim (noTh (s<s z<s) t403')
  asmS q fzero (fsuc fzero) (fsuc (fsuc fzero)) (S1 , z<s) (E02 , (s<s z<s)) (A123 , (s<s (s<s z<s))) = snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd q))))))))))))))))))))))
  asmS q fzero (fsuc fzero) (fsuc (fsuc fzero)) (S1 , z<s) (E02 , (s<s z<s)) (skip (keep (keep (skip t404'))) , _) = ⊥-elim (noTh z<s t404')
  asmS q fzero (fsuc fzero) (fsuc (fsuc fzero)) (S1 , z<s) (E02 , (s<s z<s)) (skip (keep (skip t405')) , _) = ⊥-elim (noTh (s<s z<s) t405')
  asmS q fzero (fsuc fzero) (fsuc (fsuc fzero)) (S1 , z<s) (E02 , (s<s z<s)) (skip (skip t406') , _) = ⊥-elim (noTh (s<s (s<s z<s)) t406')
  asmS q fzero (fsuc fzero) (fsuc (fsuc fzero)) (S1 , z<s) (keep (skip (skip t101')) , _) h = ⊥-elim (noTh z<s t101')
  asmS q fzero (fsuc fzero) (fsuc (fsuc fzero)) (S1 , z<s) (E12 , (s<s z<s)) (A012 , (s<s (s<s z<s))) = fst (snd (snd (snd q)))
  asmS q fzero (fsuc fzero) (fsuc (fsuc fzero)) (S1 , z<s) (E12 , (s<s z<s)) (A013 , (s<s (s<s z<s))) = fst (snd (snd (snd (snd (snd (snd (snd (snd (snd q)))))))))
  asmS q fzero (fsuc fzero) (fsuc (fsuc fzero)) (S1 , z<s) (E12 , (s<s z<s)) (keep (keep (skip (skip t401'))) , _) = ⊥-elim (noTh z<s t401')
  asmS q fzero (fsuc fzero) (fsuc (fsuc fzero)) (S1 , z<s) (E12 , (s<s z<s)) (A023 , (s<s (s<s z<s))) = fst (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd q)))))))))))))))
  asmS q fzero (fsuc fzero) (fsuc (fsuc fzero)) (S1 , z<s) (E12 , (s<s z<s)) (keep (skip (keep (skip t402'))) , _) = ⊥-elim (noTh z<s t402')
  asmS q fzero (fsuc fzero) (fsuc (fsuc fzero)) (S1 , z<s) (E12 , (s<s z<s)) (keep (skip (skip t403')) , _) = ⊥-elim (noTh (s<s z<s) t403')
  asmS q fzero (fsuc fzero) (fsuc (fsuc fzero)) (S1 , z<s) (E12 , (s<s z<s)) (A123 , (s<s (s<s z<s))) = fst (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd q)))))))))))))))))))))
  asmS q fzero (fsuc fzero) (fsuc (fsuc fzero)) (S1 , z<s) (E12 , (s<s z<s)) (skip (keep (keep (skip t404'))) , _) = ⊥-elim (noTh z<s t404')
  asmS q fzero (fsuc fzero) (fsuc (fsuc fzero)) (S1 , z<s) (E12 , (s<s z<s)) (skip (keep (skip t405')) , _) = ⊥-elim (noTh (s<s z<s) t405')
  asmS q fzero (fsuc fzero) (fsuc (fsuc fzero)) (S1 , z<s) (E12 , (s<s z<s)) (skip (skip t406') , _) = ⊥-elim (noTh (s<s (s<s z<s)) t406')
  asmS q fzero (fsuc fzero) (fsuc (fsuc fzero)) (S1 , z<s) (skip (keep (skip t102')) , _) h = ⊥-elim (noTh z<s t102')
  asmS q fzero (fsuc fzero) (fsuc (fsuc fzero)) (S1 , z<s) (skip (skip t103') , _) h = ⊥-elim (noTh (s<s z<s) t103')
  asmS q fzero (fsuc fzero) (fsuc (fsuc fzero)) (skip (skip t101') , _) f h = ⊥-elim (noTh z<s t101')
  asmS q fzero fzero fzero g f h = ⊥-elim (Hm-top 2 f)
  asmS q fzero fzero (fsuc fzero) g f h = ⊥-elim (Hm-top 2 f)
  asmS q fzero fzero (fsuc (fsuc fzero)) g f h = ⊥-elim (Hm-top 2 f)
  asmS q fzero (fsuc fzero) fzero g f h = ⊥-elim (Hm-up 1 fzero g)
  asmS q fzero (fsuc fzero) (fsuc fzero) g f h = ⊥-elim (Hm-top 1 g)
  asmS q fzero (fsuc (fsuc fzero)) fzero g f h = ⊥-elim (Hm-up 1 (fsuc fzero) g)
  asmS q fzero (fsuc (fsuc fzero)) (fsuc fzero) g f h = ⊥-elim (Hm-up 0 fzero g)
  asmS q fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) g f h = ⊥-elim (Hm-top 0 g)
  asmS q (fsuc fzero) fzero fzero g f h = ⊥-elim (Hm-up 1 fzero f)
  asmS q (fsuc fzero) fzero (fsuc fzero) g f h = ⊥-elim (Hm-up 1 fzero f)
  asmS q (fsuc fzero) fzero (fsuc (fsuc fzero)) g f h = ⊥-elim (Hm-up 1 fzero f)
  asmS q (fsuc fzero) (fsuc fzero) fzero g f h = ⊥-elim (Hm-top 1 f)
  asmS q (fsuc fzero) (fsuc fzero) (fsuc fzero) g f h = ⊥-elim (Hm-top 1 f)
  asmS q (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) g f h = ⊥-elim (Hm-top 1 f)
  asmS q (fsuc fzero) (fsuc (fsuc fzero)) fzero g f h = ⊥-elim (Hm-up 1 (fsuc fzero) g)
  asmS q (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) g f h = ⊥-elim (Hm-up 0 fzero g)
  asmS q (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) g f h = ⊥-elim (Hm-top 0 g)
  asmS q (fsuc (fsuc fzero)) fzero fzero g f h = ⊥-elim (Hm-up 1 (fsuc fzero) f)
  asmS q (fsuc (fsuc fzero)) fzero (fsuc fzero) g f h = ⊥-elim (Hm-up 1 (fsuc fzero) f)
  asmS q (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) g f h = ⊥-elim (Hm-up 1 (fsuc fzero) f)
  asmS q (fsuc (fsuc fzero)) (fsuc fzero) fzero g f h = ⊥-elim (Hm-up 0 fzero f)
  asmS q (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) g f h = ⊥-elim (Hm-up 0 fzero f)
  asmS q (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) g f h = ⊥-elim (Hm-up 0 fzero f)
  asmS q (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero g f h = ⊥-elim (Hm-top 0 f)
  asmS q (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) g f h = ⊥-elim (Hm-top 0 f)
  asmS q (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) g f h = ⊥-elim (Hm-top 0 f)
  asmS q (fsuc (fsuc (fsuc ()))) b d g f h
  asmS q a (fsuc (fsuc (fsuc ()))) d g f h
  asmS q a b (fsuc (fsuc (fsuc ()))) g f h

  restS : {m : Maps3} {l : Laws3 m} → ConeSq Xs₂ G₂ Ψ₂ (maps3 m) (asmL {m} l) → Sqs3 m l
  restS θ = θ fzero (fsuc fzero) (fsuc (fsuc fzero)) (S0 , z<s) (E01 , (s<s z<s)) (A012 , (s<s (s<s z<s)))
            , θ fzero (fsuc fzero) (fsuc (fsuc fzero)) (S1 , z<s) (E01 , (s<s z<s)) (A012 , (s<s (s<s z<s)))
            , θ fzero (fsuc fzero) (fsuc (fsuc fzero)) (S0 , z<s) (E12 , (s<s z<s)) (A012 , (s<s (s<s z<s)))
            , θ fzero (fsuc fzero) (fsuc (fsuc fzero)) (S1 , z<s) (E12 , (s<s z<s)) (A012 , (s<s (s<s z<s)))
            , θ fzero (fsuc fzero) (fsuc (fsuc fzero)) (S0 , z<s) (E02 , (s<s z<s)) (A012 , (s<s (s<s z<s)))
            , θ fzero (fsuc fzero) (fsuc (fsuc fzero)) (S1 , z<s) (E02 , (s<s z<s)) (A012 , (s<s (s<s z<s)))
            , θ fzero (fsuc fzero) (fsuc (fsuc fzero)) (S0 , z<s) (E01 , (s<s z<s)) (A013 , (s<s (s<s z<s)))
            , θ fzero (fsuc fzero) (fsuc (fsuc fzero)) (S1 , z<s) (E01 , (s<s z<s)) (A013 , (s<s (s<s z<s)))
            , θ fzero (fsuc fzero) (fsuc (fsuc fzero)) (S0 , z<s) (E12 , (s<s z<s)) (A013 , (s<s (s<s z<s)))
            , θ fzero (fsuc fzero) (fsuc (fsuc fzero)) (S1 , z<s) (E12 , (s<s z<s)) (A013 , (s<s (s<s z<s)))
            , θ fzero (fsuc fzero) (fsuc (fsuc fzero)) (S0 , z<s) (E02 , (s<s z<s)) (A013 , (s<s (s<s z<s)))
            , θ fzero (fsuc fzero) (fsuc (fsuc fzero)) (S1 , z<s) (E02 , (s<s z<s)) (A013 , (s<s (s<s z<s)))
            , θ fzero (fsuc fzero) (fsuc (fsuc fzero)) (S0 , z<s) (E01 , (s<s z<s)) (A023 , (s<s (s<s z<s)))
            , θ fzero (fsuc fzero) (fsuc (fsuc fzero)) (S1 , z<s) (E01 , (s<s z<s)) (A023 , (s<s (s<s z<s)))
            , θ fzero (fsuc fzero) (fsuc (fsuc fzero)) (S0 , z<s) (E12 , (s<s z<s)) (A023 , (s<s (s<s z<s)))
            , θ fzero (fsuc fzero) (fsuc (fsuc fzero)) (S1 , z<s) (E12 , (s<s z<s)) (A023 , (s<s (s<s z<s)))
            , θ fzero (fsuc fzero) (fsuc (fsuc fzero)) (S0 , z<s) (E02 , (s<s z<s)) (A023 , (s<s (s<s z<s)))
            , θ fzero (fsuc fzero) (fsuc (fsuc fzero)) (S1 , z<s) (E02 , (s<s z<s)) (A023 , (s<s (s<s z<s)))
            , θ fzero (fsuc fzero) (fsuc (fsuc fzero)) (S0 , z<s) (E01 , (s<s z<s)) (A123 , (s<s (s<s z<s)))
            , θ fzero (fsuc fzero) (fsuc (fsuc fzero)) (S1 , z<s) (E01 , (s<s z<s)) (A123 , (s<s (s<s z<s)))
            , θ fzero (fsuc fzero) (fsuc (fsuc fzero)) (S0 , z<s) (E12 , (s<s z<s)) (A123 , (s<s (s<s z<s)))
            , θ fzero (fsuc fzero) (fsuc (fsuc fzero)) (S1 , z<s) (E12 , (s<s z<s)) (A123 , (s<s (s<s z<s)))
            , θ fzero (fsuc fzero) (fsuc (fsuc fzero)) (S0 , z<s) (E02 , (s<s z<s)) (A123 , (s<s (s<s z<s)))
            , θ fzero (fsuc fzero) (fsuc (fsuc fzero)) (S1 , z<s) (E02 , (s<s z<s)) (A123 , (s<s (s<s z<s)))

  sqs3E : (m : Maps3) (l : Laws3 m) → Sqs3 m l ≃ ConeSq Xs₂ G₂ Ψ₂ (maps3 m) (asmL {m} l)
  sqs3E m l = asmS , qinv→isEquiv restS (λ _ → refl)
    (λ θ → funext (λ a → funext (λ b → funext (λ d → funext (λ g → funext (λ f → funext (lem θ a b d g f)))))))
    where
      lem : (θ : ConeSq Xs₂ G₂ Ψ₂ (maps3 m) (asmL {m} l)) (a b d : Ob 2) (g : Hm 2 b d) (f : Hm 2 a b) (h : Up 2 a)
          → asmS {m} {l} (restS {m} {l} θ) a b d g f h ≡ θ a b d g f h
      lem θ fzero (fsuc fzero) (fsuc (fsuc fzero)) (S0 , z<s) (E01 , (s<s z<s)) (A012 , (s<s (s<s z<s))) = refl
      lem θ fzero (fsuc fzero) (fsuc (fsuc fzero)) (S0 , z<s) (E01 , (s<s z<s)) (A013 , (s<s (s<s z<s))) = refl
      lem θ fzero (fsuc fzero) (fsuc (fsuc fzero)) (S0 , z<s) (E01 , (s<s z<s)) (keep (keep (skip (skip t401'))) , _) = ⊥-elim (noTh z<s t401')
      lem θ fzero (fsuc fzero) (fsuc (fsuc fzero)) (S0 , z<s) (E01 , (s<s z<s)) (A023 , (s<s (s<s z<s))) = refl
      lem θ fzero (fsuc fzero) (fsuc (fsuc fzero)) (S0 , z<s) (E01 , (s<s z<s)) (keep (skip (keep (skip t402'))) , _) = ⊥-elim (noTh z<s t402')
      lem θ fzero (fsuc fzero) (fsuc (fsuc fzero)) (S0 , z<s) (E01 , (s<s z<s)) (keep (skip (skip t403')) , _) = ⊥-elim (noTh (s<s z<s) t403')
      lem θ fzero (fsuc fzero) (fsuc (fsuc fzero)) (S0 , z<s) (E01 , (s<s z<s)) (A123 , (s<s (s<s z<s))) = refl
      lem θ fzero (fsuc fzero) (fsuc (fsuc fzero)) (S0 , z<s) (E01 , (s<s z<s)) (skip (keep (keep (skip t404'))) , _) = ⊥-elim (noTh z<s t404')
      lem θ fzero (fsuc fzero) (fsuc (fsuc fzero)) (S0 , z<s) (E01 , (s<s z<s)) (skip (keep (skip t405')) , _) = ⊥-elim (noTh (s<s z<s) t405')
      lem θ fzero (fsuc fzero) (fsuc (fsuc fzero)) (S0 , z<s) (E01 , (s<s z<s)) (skip (skip t406') , _) = ⊥-elim (noTh (s<s (s<s z<s)) t406')
      lem θ fzero (fsuc fzero) (fsuc (fsuc fzero)) (S0 , z<s) (E02 , (s<s z<s)) (A012 , (s<s (s<s z<s))) = refl
      lem θ fzero (fsuc fzero) (fsuc (fsuc fzero)) (S0 , z<s) (E02 , (s<s z<s)) (A013 , (s<s (s<s z<s))) = refl
      lem θ fzero (fsuc fzero) (fsuc (fsuc fzero)) (S0 , z<s) (E02 , (s<s z<s)) (keep (keep (skip (skip t401'))) , _) = ⊥-elim (noTh z<s t401')
      lem θ fzero (fsuc fzero) (fsuc (fsuc fzero)) (S0 , z<s) (E02 , (s<s z<s)) (A023 , (s<s (s<s z<s))) = refl
      lem θ fzero (fsuc fzero) (fsuc (fsuc fzero)) (S0 , z<s) (E02 , (s<s z<s)) (keep (skip (keep (skip t402'))) , _) = ⊥-elim (noTh z<s t402')
      lem θ fzero (fsuc fzero) (fsuc (fsuc fzero)) (S0 , z<s) (E02 , (s<s z<s)) (keep (skip (skip t403')) , _) = ⊥-elim (noTh (s<s z<s) t403')
      lem θ fzero (fsuc fzero) (fsuc (fsuc fzero)) (S0 , z<s) (E02 , (s<s z<s)) (A123 , (s<s (s<s z<s))) = refl
      lem θ fzero (fsuc fzero) (fsuc (fsuc fzero)) (S0 , z<s) (E02 , (s<s z<s)) (skip (keep (keep (skip t404'))) , _) = ⊥-elim (noTh z<s t404')
      lem θ fzero (fsuc fzero) (fsuc (fsuc fzero)) (S0 , z<s) (E02 , (s<s z<s)) (skip (keep (skip t405')) , _) = ⊥-elim (noTh (s<s z<s) t405')
      lem θ fzero (fsuc fzero) (fsuc (fsuc fzero)) (S0 , z<s) (E02 , (s<s z<s)) (skip (skip t406') , _) = ⊥-elim (noTh (s<s (s<s z<s)) t406')
      lem θ fzero (fsuc fzero) (fsuc (fsuc fzero)) (S0 , z<s) (keep (skip (skip t101')) , _) h = ⊥-elim (noTh z<s t101')
      lem θ fzero (fsuc fzero) (fsuc (fsuc fzero)) (S0 , z<s) (E12 , (s<s z<s)) (A012 , (s<s (s<s z<s))) = refl
      lem θ fzero (fsuc fzero) (fsuc (fsuc fzero)) (S0 , z<s) (E12 , (s<s z<s)) (A013 , (s<s (s<s z<s))) = refl
      lem θ fzero (fsuc fzero) (fsuc (fsuc fzero)) (S0 , z<s) (E12 , (s<s z<s)) (keep (keep (skip (skip t401'))) , _) = ⊥-elim (noTh z<s t401')
      lem θ fzero (fsuc fzero) (fsuc (fsuc fzero)) (S0 , z<s) (E12 , (s<s z<s)) (A023 , (s<s (s<s z<s))) = refl
      lem θ fzero (fsuc fzero) (fsuc (fsuc fzero)) (S0 , z<s) (E12 , (s<s z<s)) (keep (skip (keep (skip t402'))) , _) = ⊥-elim (noTh z<s t402')
      lem θ fzero (fsuc fzero) (fsuc (fsuc fzero)) (S0 , z<s) (E12 , (s<s z<s)) (keep (skip (skip t403')) , _) = ⊥-elim (noTh (s<s z<s) t403')
      lem θ fzero (fsuc fzero) (fsuc (fsuc fzero)) (S0 , z<s) (E12 , (s<s z<s)) (A123 , (s<s (s<s z<s))) = refl
      lem θ fzero (fsuc fzero) (fsuc (fsuc fzero)) (S0 , z<s) (E12 , (s<s z<s)) (skip (keep (keep (skip t404'))) , _) = ⊥-elim (noTh z<s t404')
      lem θ fzero (fsuc fzero) (fsuc (fsuc fzero)) (S0 , z<s) (E12 , (s<s z<s)) (skip (keep (skip t405')) , _) = ⊥-elim (noTh (s<s z<s) t405')
      lem θ fzero (fsuc fzero) (fsuc (fsuc fzero)) (S0 , z<s) (E12 , (s<s z<s)) (skip (skip t406') , _) = ⊥-elim (noTh (s<s (s<s z<s)) t406')
      lem θ fzero (fsuc fzero) (fsuc (fsuc fzero)) (S0 , z<s) (skip (keep (skip t102')) , _) h = ⊥-elim (noTh z<s t102')
      lem θ fzero (fsuc fzero) (fsuc (fsuc fzero)) (S0 , z<s) (skip (skip t103') , _) h = ⊥-elim (noTh (s<s z<s) t103')
      lem θ fzero (fsuc fzero) (fsuc (fsuc fzero)) (S1 , z<s) (E01 , (s<s z<s)) (A012 , (s<s (s<s z<s))) = refl
      lem θ fzero (fsuc fzero) (fsuc (fsuc fzero)) (S1 , z<s) (E01 , (s<s z<s)) (A013 , (s<s (s<s z<s))) = refl
      lem θ fzero (fsuc fzero) (fsuc (fsuc fzero)) (S1 , z<s) (E01 , (s<s z<s)) (keep (keep (skip (skip t401'))) , _) = ⊥-elim (noTh z<s t401')
      lem θ fzero (fsuc fzero) (fsuc (fsuc fzero)) (S1 , z<s) (E01 , (s<s z<s)) (A023 , (s<s (s<s z<s))) = refl
      lem θ fzero (fsuc fzero) (fsuc (fsuc fzero)) (S1 , z<s) (E01 , (s<s z<s)) (keep (skip (keep (skip t402'))) , _) = ⊥-elim (noTh z<s t402')
      lem θ fzero (fsuc fzero) (fsuc (fsuc fzero)) (S1 , z<s) (E01 , (s<s z<s)) (keep (skip (skip t403')) , _) = ⊥-elim (noTh (s<s z<s) t403')
      lem θ fzero (fsuc fzero) (fsuc (fsuc fzero)) (S1 , z<s) (E01 , (s<s z<s)) (A123 , (s<s (s<s z<s))) = refl
      lem θ fzero (fsuc fzero) (fsuc (fsuc fzero)) (S1 , z<s) (E01 , (s<s z<s)) (skip (keep (keep (skip t404'))) , _) = ⊥-elim (noTh z<s t404')
      lem θ fzero (fsuc fzero) (fsuc (fsuc fzero)) (S1 , z<s) (E01 , (s<s z<s)) (skip (keep (skip t405')) , _) = ⊥-elim (noTh (s<s z<s) t405')
      lem θ fzero (fsuc fzero) (fsuc (fsuc fzero)) (S1 , z<s) (E01 , (s<s z<s)) (skip (skip t406') , _) = ⊥-elim (noTh (s<s (s<s z<s)) t406')
      lem θ fzero (fsuc fzero) (fsuc (fsuc fzero)) (S1 , z<s) (E02 , (s<s z<s)) (A012 , (s<s (s<s z<s))) = refl
      lem θ fzero (fsuc fzero) (fsuc (fsuc fzero)) (S1 , z<s) (E02 , (s<s z<s)) (A013 , (s<s (s<s z<s))) = refl
      lem θ fzero (fsuc fzero) (fsuc (fsuc fzero)) (S1 , z<s) (E02 , (s<s z<s)) (keep (keep (skip (skip t401'))) , _) = ⊥-elim (noTh z<s t401')
      lem θ fzero (fsuc fzero) (fsuc (fsuc fzero)) (S1 , z<s) (E02 , (s<s z<s)) (A023 , (s<s (s<s z<s))) = refl
      lem θ fzero (fsuc fzero) (fsuc (fsuc fzero)) (S1 , z<s) (E02 , (s<s z<s)) (keep (skip (keep (skip t402'))) , _) = ⊥-elim (noTh z<s t402')
      lem θ fzero (fsuc fzero) (fsuc (fsuc fzero)) (S1 , z<s) (E02 , (s<s z<s)) (keep (skip (skip t403')) , _) = ⊥-elim (noTh (s<s z<s) t403')
      lem θ fzero (fsuc fzero) (fsuc (fsuc fzero)) (S1 , z<s) (E02 , (s<s z<s)) (A123 , (s<s (s<s z<s))) = refl
      lem θ fzero (fsuc fzero) (fsuc (fsuc fzero)) (S1 , z<s) (E02 , (s<s z<s)) (skip (keep (keep (skip t404'))) , _) = ⊥-elim (noTh z<s t404')
      lem θ fzero (fsuc fzero) (fsuc (fsuc fzero)) (S1 , z<s) (E02 , (s<s z<s)) (skip (keep (skip t405')) , _) = ⊥-elim (noTh (s<s z<s) t405')
      lem θ fzero (fsuc fzero) (fsuc (fsuc fzero)) (S1 , z<s) (E02 , (s<s z<s)) (skip (skip t406') , _) = ⊥-elim (noTh (s<s (s<s z<s)) t406')
      lem θ fzero (fsuc fzero) (fsuc (fsuc fzero)) (S1 , z<s) (keep (skip (skip t101')) , _) h = ⊥-elim (noTh z<s t101')
      lem θ fzero (fsuc fzero) (fsuc (fsuc fzero)) (S1 , z<s) (E12 , (s<s z<s)) (A012 , (s<s (s<s z<s))) = refl
      lem θ fzero (fsuc fzero) (fsuc (fsuc fzero)) (S1 , z<s) (E12 , (s<s z<s)) (A013 , (s<s (s<s z<s))) = refl
      lem θ fzero (fsuc fzero) (fsuc (fsuc fzero)) (S1 , z<s) (E12 , (s<s z<s)) (keep (keep (skip (skip t401'))) , _) = ⊥-elim (noTh z<s t401')
      lem θ fzero (fsuc fzero) (fsuc (fsuc fzero)) (S1 , z<s) (E12 , (s<s z<s)) (A023 , (s<s (s<s z<s))) = refl
      lem θ fzero (fsuc fzero) (fsuc (fsuc fzero)) (S1 , z<s) (E12 , (s<s z<s)) (keep (skip (keep (skip t402'))) , _) = ⊥-elim (noTh z<s t402')
      lem θ fzero (fsuc fzero) (fsuc (fsuc fzero)) (S1 , z<s) (E12 , (s<s z<s)) (keep (skip (skip t403')) , _) = ⊥-elim (noTh (s<s z<s) t403')
      lem θ fzero (fsuc fzero) (fsuc (fsuc fzero)) (S1 , z<s) (E12 , (s<s z<s)) (A123 , (s<s (s<s z<s))) = refl
      lem θ fzero (fsuc fzero) (fsuc (fsuc fzero)) (S1 , z<s) (E12 , (s<s z<s)) (skip (keep (keep (skip t404'))) , _) = ⊥-elim (noTh z<s t404')
      lem θ fzero (fsuc fzero) (fsuc (fsuc fzero)) (S1 , z<s) (E12 , (s<s z<s)) (skip (keep (skip t405')) , _) = ⊥-elim (noTh (s<s z<s) t405')
      lem θ fzero (fsuc fzero) (fsuc (fsuc fzero)) (S1 , z<s) (E12 , (s<s z<s)) (skip (skip t406') , _) = ⊥-elim (noTh (s<s (s<s z<s)) t406')
      lem θ fzero (fsuc fzero) (fsuc (fsuc fzero)) (S1 , z<s) (skip (keep (skip t102')) , _) h = ⊥-elim (noTh z<s t102')
      lem θ fzero (fsuc fzero) (fsuc (fsuc fzero)) (S1 , z<s) (skip (skip t103') , _) h = ⊥-elim (noTh (s<s z<s) t103')
      lem θ fzero (fsuc fzero) (fsuc (fsuc fzero)) (skip (skip t101') , _) f h = ⊥-elim (noTh z<s t101')
      lem θ fzero fzero fzero g f h = ⊥-elim (Hm-top 2 f)
      lem θ fzero fzero (fsuc fzero) g f h = ⊥-elim (Hm-top 2 f)
      lem θ fzero fzero (fsuc (fsuc fzero)) g f h = ⊥-elim (Hm-top 2 f)
      lem θ fzero (fsuc fzero) fzero g f h = ⊥-elim (Hm-up 1 fzero g)
      lem θ fzero (fsuc fzero) (fsuc fzero) g f h = ⊥-elim (Hm-top 1 g)
      lem θ fzero (fsuc (fsuc fzero)) fzero g f h = ⊥-elim (Hm-up 1 (fsuc fzero) g)
      lem θ fzero (fsuc (fsuc fzero)) (fsuc fzero) g f h = ⊥-elim (Hm-up 0 fzero g)
      lem θ fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) g f h = ⊥-elim (Hm-top 0 g)
      lem θ (fsuc fzero) fzero fzero g f h = ⊥-elim (Hm-up 1 fzero f)
      lem θ (fsuc fzero) fzero (fsuc fzero) g f h = ⊥-elim (Hm-up 1 fzero f)
      lem θ (fsuc fzero) fzero (fsuc (fsuc fzero)) g f h = ⊥-elim (Hm-up 1 fzero f)
      lem θ (fsuc fzero) (fsuc fzero) fzero g f h = ⊥-elim (Hm-top 1 f)
      lem θ (fsuc fzero) (fsuc fzero) (fsuc fzero) g f h = ⊥-elim (Hm-top 1 f)
      lem θ (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) g f h = ⊥-elim (Hm-top 1 f)
      lem θ (fsuc fzero) (fsuc (fsuc fzero)) fzero g f h = ⊥-elim (Hm-up 1 (fsuc fzero) g)
      lem θ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) g f h = ⊥-elim (Hm-up 0 fzero g)
      lem θ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) g f h = ⊥-elim (Hm-top 0 g)
      lem θ (fsuc (fsuc fzero)) fzero fzero g f h = ⊥-elim (Hm-up 1 (fsuc fzero) f)
      lem θ (fsuc (fsuc fzero)) fzero (fsuc fzero) g f h = ⊥-elim (Hm-up 1 (fsuc fzero) f)
      lem θ (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) g f h = ⊥-elim (Hm-up 1 (fsuc fzero) f)
      lem θ (fsuc (fsuc fzero)) (fsuc fzero) fzero g f h = ⊥-elim (Hm-up 0 fzero f)
      lem θ (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) g f h = ⊥-elim (Hm-up 0 fzero f)
      lem θ (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) g f h = ⊥-elim (Hm-up 0 fzero f)
      lem θ (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero g f h = ⊥-elim (Hm-top 0 f)
      lem θ (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) g f h = ⊥-elim (Hm-top 0 f)
      lem θ (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) g f h = ⊥-elim (Hm-top 0 f)
      lem θ (fsuc (fsuc (fsuc ()))) b d g f h
      lem θ a (fsuc (fsuc (fsuc ()))) d g f h
      lem θ a b (fsuc (fsuc (fsuc ()))) g f h

  coneExpl : Σ Maps3 (λ m → Σ (Laws3 m) (Sqs3 m)) ≃ Cone1 Xs₂ G₂ Ψ₂
  coneExpl =
      Σ-fib (λ m → Σ-fib (λ l → sqs3E m l) ● Σ-base (laws3E m) (ConeSq Xs₂ G₂ Ψ₂ (maps3 m)))
    ● Σ-base maps3E (λ c → Σ (ConeLaw Xs₂ G₂ c) (ConeSq Xs₂ G₂ Ψ₂ c))
