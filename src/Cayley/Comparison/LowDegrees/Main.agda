{-# OPTIONS --two-level --without-K #-}

------------------------------------------------------------------------
-- In degrees at most 4, the tower Dep≤ N of every degree is the explicit
-- one, so SST≤ N ≃ Dep≤ N holds there in the form of the general theorem.
--
-- The four equivalences below do not use the general theorem
-- (Comparison.Main), and it does not use them.
--
-- The tower of DependentSide.Tower is compared with the explicit ones of
-- LowDegrees.Degree2, Degree3.DependentSide, and Degree4.DependentSide.  At
-- closed degrees every restriction computes, so the two are the same nested
-- Σ-type up to currying and the order of the faces, and both round trips
-- hold by refl (agree1 … agree4).  With the comparisons of
-- LowDegrees.Degree2, Degree3.Main, and Degree4.Main this gives SST≃Dep₁ …
-- SST≃Dep₄.
------------------------------------------------------------------------

module Cayley.Comparison.LowDegrees.Main where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.LowDegrees.Degree2 using (Dep≤1 ; Dep≤2 ; SST≤1≃Dep≤1 ; SST≤2≃Dep≤2)
open import Cayley.Comparison.LowDegrees.Degree3.DependentSide using (Dep≤3)
open import Cayley.Comparison.LowDegrees.Degree3.Main using (SST≤3≃Dep≤3)
open import Cayley.Comparison.LowDegrees.Degree4.DependentSide using (Dep≤4)
open import Cayley.Comparison.LowDegrees.Degree4.Main using (SST≤4≃Dep≤4)
import Cayley.Comparison.CayleySide.TruncatedTypes as SL
open import Cayley.Comparison.DependentSide.Tower

1ᵉ 2ᵉ 3ᵉ 4ᵉ : ℕᵉ
1ᵉ = suc zero
2ᵉ = suc 1ᵉ
3ᵉ = suc 2ᵉ
4ᵉ = suc 3ᵉ

to1 : Dep≤ 1ᵉ → Dep≤1
to1 ((_ , X0) , X1) =
    X0 tt
  , (λ a b → X1 (tt , (a , (b , tt))))

from1 : Dep≤1 → Dep≤ 1ᵉ
from1 (V , E) =
  ((_ , (λ _ → V))
  , (λ { (tt , (a , (b , tt))) → E a b }))

agree1 : Dep≤ 1ᵉ ≃ Dep≤1
agree1 = to1 , qinv→isEquiv from1 (λ _ → refl) (λ _ → refl)

to2 : Dep≤ 2ᵉ → Dep≤2
to2 (((_ , X0) , X1) , X2) =
    X0 tt
  , (λ a b → X1 (tt , (a , (b , tt))))
  , (λ a b c ab bc ac → X2 ((tt , (a , (b , (c , tt)))) , ((ab , (ac , tt)) , ((bc , tt) , (tt , tt)))))

from2 : Dep≤2 → Dep≤ 2ᵉ
from2 (V , E , T) =
  (((_ , (λ _ → V))
  , (λ { (tt , (a , (b , tt))) → E a b }))
  , (λ { ((tt , (a , (b , (c , tt)))) , ((ab , (ac , tt)) , ((bc , tt) , (tt , tt)))) → T a b c ab bc ac }))

agree2 : Dep≤ 2ᵉ ≃ Dep≤2
agree2 = to2 , qinv→isEquiv from2 (λ _ → refl) (λ _ → refl)

to3 : Dep≤ 3ᵉ → Dep≤3
to3 ((((_ , X0) , X1) , X2) , X3) =
    X0 tt
  , (λ a b → X1 (tt , (a , (b , tt))))
  , (λ a b c ab bc ac → X2 ((tt , (a , (b , (c , tt)))) , ((ab , (ac , tt)) , ((bc , tt) , (tt , tt)))))
  , (λ a b c d ab bc cd ac bd ad abc abd acd bcd → X3 (((tt , (a , (b , (c , (d , tt))))) , ((ab , (ac , (ad , tt))) , ((bc , (bd , tt)) , ((cd , tt) , (tt , tt))))) , (((abc , (abd , tt)) , ((acd , tt) , (tt , tt))) , (((bcd , tt) , (tt , tt)) , ((tt , tt) , (tt , tt))))))

from3 : Dep≤3 → Dep≤ 3ᵉ
from3 (V , E , T , Q) =
  ((((_ , (λ _ → V))
  , (λ { (tt , (a , (b , tt))) → E a b }))
  , (λ { ((tt , (a , (b , (c , tt)))) , ((ab , (ac , tt)) , ((bc , tt) , (tt , tt)))) → T a b c ab bc ac }))
  , (λ { (((tt , (a , (b , (c , (d , tt))))) , ((ab , (ac , (ad , tt))) , ((bc , (bd , tt)) , ((cd , tt) , (tt , tt))))) , (((abc , (abd , tt)) , ((acd , tt) , (tt , tt))) , (((bcd , tt) , (tt , tt)) , ((tt , tt) , (tt , tt))))) → Q a b c d ab bc cd ac bd ad abc abd acd bcd }))

agree3 : Dep≤ 3ᵉ ≃ Dep≤3
agree3 = to3 , qinv→isEquiv from3 (λ _ → refl) (λ _ → refl)

to4 : Dep≤ 4ᵉ → Dep≤4
to4 (((((_ , X0) , X1) , X2) , X3) , X4) =
    X0 tt
  , (λ a b → X1 (tt , (a , (b , tt))))
  , (λ a b c ab bc ac → X2 ((tt , (a , (b , (c , tt)))) , ((ab , (ac , tt)) , ((bc , tt) , (tt , tt)))))
  , (λ a b c d ab bc cd ac bd ad abc abd acd bcd → X3 (((tt , (a , (b , (c , (d , tt))))) , ((ab , (ac , (ad , tt))) , ((bc , (bd , tt)) , ((cd , tt) , (tt , tt))))) , (((abc , (abd , tt)) , ((acd , tt) , (tt , tt))) , (((bcd , tt) , (tt , tt)) , ((tt , tt) , (tt , tt))))))
  , (λ a b c d e ab bc cd de ac bd ce ad be ae abc abd abe acd ace ade bcd bce bde cde abcd abce abde acde bcde → X4 ((((tt , (a , (b , (c , (d , (e , tt)))))) , ((ab , (ac , (ad , (ae , tt)))) , ((bc , (bd , (be , tt))) , ((cd , (ce , tt)) , ((de , tt) , (tt , tt)))))) , (((abc , (abd , (abe , tt))) , ((acd , (ace , tt)) , ((ade , tt) , (tt , tt)))) , (((bcd , (bce , tt)) , ((bde , tt) , (tt , tt))) , (((cde , tt) , (tt , tt)) , ((tt , tt) , (tt , tt)))))) , ((((abcd , (abce , tt)) , ((abde , tt) , (tt , tt))) , (((acde , tt) , (tt , tt)) , ((tt , tt) , (tt , tt)))) , ((((bcde , tt) , (tt , tt)) , ((tt , tt) , (tt , tt))) , (((tt , tt) , (tt , tt)) , ((tt , tt) , (tt , tt)))))))

from4 : Dep≤4 → Dep≤ 4ᵉ
from4 (V , E , T , Q , K) =
  (((((_ , (λ _ → V))
  , (λ { (tt , (a , (b , tt))) → E a b }))
  , (λ { ((tt , (a , (b , (c , tt)))) , ((ab , (ac , tt)) , ((bc , tt) , (tt , tt)))) → T a b c ab bc ac }))
  , (λ { (((tt , (a , (b , (c , (d , tt))))) , ((ab , (ac , (ad , tt))) , ((bc , (bd , tt)) , ((cd , tt) , (tt , tt))))) , (((abc , (abd , tt)) , ((acd , tt) , (tt , tt))) , (((bcd , tt) , (tt , tt)) , ((tt , tt) , (tt , tt))))) → Q a b c d ab bc cd ac bd ad abc abd acd bcd }))
  , (λ { ((((tt , (a , (b , (c , (d , (e , tt)))))) , ((ab , (ac , (ad , (ae , tt)))) , ((bc , (bd , (be , tt))) , ((cd , (ce , tt)) , ((de , tt) , (tt , tt)))))) , (((abc , (abd , (abe , tt))) , ((acd , (ace , tt)) , ((ade , tt) , (tt , tt)))) , (((bcd , (bce , tt)) , ((bde , tt) , (tt , tt))) , (((cde , tt) , (tt , tt)) , ((tt , tt) , (tt , tt)))))) , ((((abcd , (abce , tt)) , ((abde , tt) , (tt , tt))) , (((acde , tt) , (tt , tt)) , ((tt , tt) , (tt , tt)))) , ((((bcde , tt) , (tt , tt)) , ((tt , tt) , (tt , tt))) , (((tt , tt) , (tt , tt)) , ((tt , tt) , (tt , tt)))))) → K a b c d e ab bc cd de ac bd ce ad be ae abc abd abe acd ace ade bcd bce bde cde abcd abce abde acde bcde }))

agree4 : Dep≤ 4ᵉ ≃ Dep≤4
agree4 = to4 , qinv→isEquiv from4 (λ _ → refl) (λ _ → refl)

-- The comparisons of degrees ≤ 4, in the form of every outer degree.
-- Each is transported along refl : N ≡ ⌈ Nᵉ ⌉ with both endpoints given,
-- so that SST≤ is never compared at two spellings of its degree: stated
-- directly, the comparison of SL.SST≤ ⌈ 4ᵉ ⌉ with Degree4.Main's SST≤ 4
-- unfolds SST≤ on both sides before it reduces ⌈ 4ᵉ ⌉, and did not finish in
-- ten minutes.

SST≃Dep₁ : SL.SST≤ ⌈ 1ᵉ ⌉ ≃ Dep≤ 1ᵉ
SST≃Dep₁ = tr (λ k → SL.SST≤ k ≃ Dep≤ 1ᵉ) {1} {⌈ 1ᵉ ⌉} refl (SST≤1≃Dep≤1 ● ≃-sym agree1)

SST≃Dep₂ : SL.SST≤ ⌈ 2ᵉ ⌉ ≃ Dep≤ 2ᵉ
SST≃Dep₂ = tr (λ k → SL.SST≤ k ≃ Dep≤ 2ᵉ) {2} {⌈ 2ᵉ ⌉} refl (SST≤2≃Dep≤2 ● ≃-sym agree2)

SST≃Dep₃ : SL.SST≤ ⌈ 3ᵉ ⌉ ≃ Dep≤ 3ᵉ
SST≃Dep₃ = tr (λ k → SL.SST≤ k ≃ Dep≤ 3ᵉ) {3} {⌈ 3ᵉ ⌉} refl (SST≤3≃Dep≤3 ● ≃-sym agree3)

SST≃Dep₄ : SL.SST≤ ⌈ 4ᵉ ⌉ ≃ Dep≤ 4ᵉ
SST≃Dep₄ = tr (λ k → SL.SST≤ k ≃ Dep≤ 4ᵉ) {4} {⌈ 4ᵉ ⌉} refl (SST≤4≃Dep≤4 ● ≃-sym agree4)
