{-# OPTIONS --without-K #-}

------------------------------------------------------------------------
-- The cones over the boundary of a tetrahedron are equivalent to the
-- boundary labellings of the dependent tower: six edges and four triangles
-- over four vertices.
--
--   cone3E : (D : Dep≤2) → B₃ D ≃ Cone1Of (fst e2' D)
--
-- flatE contracts each edge of the cone with its two incidences (the
-- edge types are total spaces, so an edge with given endpoints is an
-- element of the family E) and rearranges the triangle data; trisE
-- applies Degree3.FaceLemmas.triLemma to each of the four triangles.
------------------------------------------------------------------------

module Cayley.Comparison.LowDegrees.Degree3.ConesContracted where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences
open import Cayley.Comparison.LowDegrees.TruncatedData1
open import Cayley.Comparison.LowDegrees.Degree3.DependentSide
open import Cayley.Comparison.LowDegrees.Degree3.FaceLemmas
open import Cayley.Comparison.LowDegrees.Degree3.Cones

module _ (V : Set) (E : V → V → Set) (T : (a b c : V) → E a b → E b c → E a c → Set) where

  open Tet V E T

  Grouped' : Set
  Grouped' =
    Σ V λ v0 → Σ V λ v1 → Σ V λ v2 → Σ V λ v3 →
    Σ (E v0 v1) λ ê01 → Σ (E v0 v2) λ ê02 → Σ (E v0 v3) λ ê03 → Σ (E v1 v2) λ ê12 → Σ (E v1 v3) λ ê13 → Σ (E v2 v3) λ ê23 →
      TriData V E T v0 v1 v2 ê01 ê12 ê02
    × TriData V E T v0 v1 v3 ê01 ê13 ê03
    × TriData V E T v0 v2 v3 ê02 ê23 ê03
    × TriData V E T v1 v2 v3 ê12 ê23 ê13

  flatE : Σ Maps3 (λ m → Σ (Laws3 m) (Sqs3 m)) ≃ Grouped'
  flatE =
      (λ { ((v0 , v1 , v2 , v3 , ((_ , _) , ê01) , ((_ , _) , ê02) , ((_ , _) , ê03) , ((_ , _) , ê12) , ((_ , _) , ê13) , ((_ , _) , ê23) , t012 , t013 , t023 , t123) , (refl , refl , refl , refl , refl , refl , refl , refl , refl , refl , refl , refl , lv0120 , lv0121 , lv0122 , ls01201 , ls01212 , ls01202 , lv0130 , lv0131 , lv0132 , ls01301 , ls01312 , ls01302 , lv0230 , lv0231 , lv0232 , ls02301 , ls02312 , ls02302 , lv1230 , lv1231 , lv1232 , ls12301 , ls12312 , ls12302) , (q0 , q1 , q2 , q3 , q4 , q5 , q6 , q7 , q8 , q9 , q10 , q11 , q12 , q13 , q14 , q15 , q16 , q17 , q18 , q19 , q20 , q21 , q22 , q23)) →
             (v0 , v1 , v2 , v3 , ê01 , ê02 , ê03 , ê12 , ê13 , ê23 , (t012 , lv0120 , lv0121 , lv0122 , ls01201 , ls01212 , ls01202 , q0 , q1 , q2 , q3 , q4 , q5) , (t013 , lv0130 , lv0131 , lv0132 , ls01301 , ls01312 , ls01302 , q6 , q7 , q8 , q9 , q10 , q11) , (t023 , lv0230 , lv0231 , lv0232 , ls02301 , ls02312 , ls02302 , q12 , q13 , q14 , q15 , q16 , q17) , (t123 , lv1230 , lv1231 , lv1232 , ls12301 , ls12312 , ls12302 , q18 , q19 , q20 , q21 , q22 , q23)) })
    , qinv→isEquiv
        (λ { (v0 , v1 , v2 , v3 , ê01 , ê02 , ê03 , ê12 , ê13 , ê23 , (t012 , lv0120 , lv0121 , lv0122 , ls01201 , ls01212 , ls01202 , q0 , q1 , q2 , q3 , q4 , q5) , (t013 , lv0130 , lv0131 , lv0132 , ls01301 , ls01312 , ls01302 , q6 , q7 , q8 , q9 , q10 , q11) , (t023 , lv0230 , lv0231 , lv0232 , ls02301 , ls02312 , ls02302 , q12 , q13 , q14 , q15 , q16 , q17) , (t123 , lv1230 , lv1231 , lv1232 , ls12301 , ls12312 , ls12302 , q18 , q19 , q20 , q21 , q22 , q23)) →
               ((v0 , v1 , v2 , v3 , ((v0 , v1) , ê01) , ((v0 , v2) , ê02) , ((v0 , v3) , ê03) , ((v1 , v2) , ê12) , ((v1 , v3) , ê13) , ((v2 , v3) , ê23) , t012 , t013 , t023 , t123) , (refl , refl , refl , refl , refl , refl , refl , refl , refl , refl , refl , refl , lv0120 , lv0121 , lv0122 , ls01201 , ls01212 , ls01202 , lv0130 , lv0131 , lv0132 , ls01301 , ls01312 , ls01302 , lv0230 , lv0231 , lv0232 , ls02301 , ls02312 , ls02302 , lv1230 , lv1231 , lv1232 , ls12301 , ls12312 , ls12302) , (q0 , q1 , q2 , q3 , q4 , q5 , q6 , q7 , q8 , q9 , q10 , q11 , q12 , q13 , q14 , q15 , q16 , q17 , q18 , q19 , q20 , q21 , q22 , q23)) })
        (λ { ((v0 , v1 , v2 , v3 , ((_ , _) , ê01) , ((_ , _) , ê02) , ((_ , _) , ê03) , ((_ , _) , ê12) , ((_ , _) , ê13) , ((_ , _) , ê23) , t012 , t013 , t023 , t123) , (refl , refl , refl , refl , refl , refl , refl , refl , refl , refl , refl , refl , lv0120 , lv0121 , lv0122 , ls01201 , ls01212 , ls01202 , lv0130 , lv0131 , lv0132 , ls01301 , ls01312 , ls01302 , lv0230 , lv0231 , lv0232 , ls02301 , ls02312 , ls02302 , lv1230 , lv1231 , lv1232 , ls12301 , ls12312 , ls12302) , (q0 , q1 , q2 , q3 , q4 , q5 , q6 , q7 , q8 , q9 , q10 , q11 , q12 , q13 , q14 , q15 , q16 , q17 , q18 , q19 , q20 , q21 , q22 , q23)) → refl })
        (λ { (v0 , v1 , v2 , v3 , ê01 , ê02 , ê03 , ê12 , ê13 , ê23 , (t012 , lv0120 , lv0121 , lv0122 , ls01201 , ls01212 , ls01202 , q0 , q1 , q2 , q3 , q4 , q5) , (t013 , lv0130 , lv0131 , lv0132 , ls01301 , ls01312 , ls01302 , q6 , q7 , q8 , q9 , q10 , q11) , (t023 , lv0230 , lv0231 , lv0232 , ls02301 , ls02312 , ls02302 , q12 , q13 , q14 , q15 , q16 , q17) , (t123 , lv1230 , lv1231 , lv1232 , ls12301 , ls12312 , ls12302 , q18 , q19 , q20 , q21 , q22 , q23)) → refl })

  B₃' : Set
  B₃' =
    Σ V λ v0 → Σ V λ v1 → Σ V λ v2 → Σ V λ v3 →
    Σ (E v0 v1) λ ê01 → Σ (E v0 v2) λ ê02 → Σ (E v0 v3) λ ê03 → Σ (E v1 v2) λ ê12 → Σ (E v1 v3) λ ê13 → Σ (E v2 v3) λ ê23 →
      T v0 v1 v2 ê01 ê12 ê02
    × T v0 v1 v3 ê01 ê13 ê03
    × T v0 v2 v3 ê02 ê23 ê03
    × T v1 v2 v3 ê12 ê23 ê13

  trisE : Grouped' ≃ B₃'
  trisE = Σ-fib (λ v0 → Σ-fib (λ v1 → Σ-fib (λ v2 → Σ-fib (λ v3 → Σ-fib (λ ê01 → Σ-fib (λ ê02 → Σ-fib (λ ê03 → Σ-fib (λ ê12 → Σ-fib (λ ê13 → Σ-fib (λ ê23 → ×-equiv (triLemma V E T _ _ _ _ _ _) (×-equiv (triLemma V E T _ _ _ _ _ _) (×-equiv (triLemma V E T _ _ _ _ _ _) (triLemma V E T _ _ _ _ _ _)))))))))))))

  reorderB : B₃ (V , E , T) ≃ B₃'
  reorderB =
      (λ { (v0 , v1 , v2 , v3 , ê01 , ê12 , ê23 , ê02 , ê13 , ê03 , T0 , T1 , T2 , T3) → (v0 , v1 , v2 , v3 , ê01 , ê02 , ê03 , ê12 , ê13 , ê23 , T0 , T1 , T2 , T3) })
    , qinv→isEquiv (λ { (v0 , v1 , v2 , v3 , ê01 , ê02 , ê03 , ê12 , ê13 , ê23 , T0 , T1 , T2 , T3) → (v0 , v1 , v2 , v3 , ê01 , ê12 , ê23 , ê02 , ê13 , ê03 , T0 , T1 , T2 , T3) }) (λ _ → refl) (λ _ → refl)

  cone3E : B₃ (V , E , T) ≃ Cone1Of (fst e2' (V , E , T))
  cone3E = reorderB ● ≃-sym trisE ● ≃-sym flatE ● coneExpl
