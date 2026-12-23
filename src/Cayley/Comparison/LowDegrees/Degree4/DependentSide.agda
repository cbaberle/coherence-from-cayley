{-# OPTIONS --without-K #-}

------------------------------------------------------------------------
-- The dependent tower in degree 4: definitions of Dep≤4 and of the boundary
-- labellings of a 4-simplex.
--
--   Dep≤4 = Σ V E T Q. (a b c d e : V)
--             (ab : E a b) (bc : E b c) (cd : E c d) (de : E d e)
--             (ac : E a c) (bd : E b d) (ce : E c e)
--             (ad : E a d) (be : E b e) (ae : E a e)
--             (abc : T ab bc ac) (abd : T ab bd ad) (abe : T ab be ae)
--             (acd : T ac cd ad) (ace : T ac ce ae) (ade : T ad de ae)
--             (bcd : T bc cd bd) (bce : T bc ce be) (bde : T bd de be)
--             (cde : T cd de ce)
--           → Q abcd → Q abce → Q abde → Q acde → Q bcde → Set
--
-- (edges ordered by the gap between their endpoints, as in Dep≤3;
-- triangles and tetrahedra lexicographically; vertices of T and Q left
-- implicit above), and B₄ D, the boundary of a 4-simplex in a dependent
-- tower D : Dep≤3, so that Dep≤4 ≃ Σ (D : Dep≤3). B₄ D → Set.  Also
-- curry3', the currying of degree 3 (as in Degree3.Main), with its
-- family of tetrahedra exposed.
------------------------------------------------------------------------

module Cayley.Comparison.LowDegrees.Degree4.DependentSide where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.LowDegrees.Degree2 using (Dep≤2)
open import Cayley.Comparison.LowDegrees.Degree3.DependentSide using (Dep≤3 ; B₃)

-- The type families of a dependent tower in degree 3.
module _ (V : Set) (E : V → V → Set) (T : (a b c : V) → E a b → E b c → E a c → Set) where

  Tet : Set₁
  Tet = (a b c d : V) (ab : E a b) (bc : E b c) (cd : E c d) (ac : E a c) (bd : E b d) (ad : E a d)
      → T a b c ab bc ac → T a b d ab bd ad → T a c d ac cd ad → T b c d bc cd bd → Set

-- The boundary of a 4-simplex.
B₄ : Dep≤3 → Set
B₄ (V , E , T , Q) =
  Σ V λ a → Σ V λ b → Σ V λ c → Σ V λ d → Σ V λ e →
  Σ (E a b) λ ab → Σ (E b c) λ bc → Σ (E c d) λ cd → Σ (E d e) λ de →
  Σ (E a c) λ ac → Σ (E b d) λ bd → Σ (E c e) λ ce →
  Σ (E a d) λ ad → Σ (E b e) λ be → Σ (E a e) λ ae →
  Σ (T a b c ab bc ac) λ abc → Σ (T a b d ab bd ad) λ abd → Σ (T a b e ab be ae) λ abe →
  Σ (T a c d ac cd ad) λ acd → Σ (T a c e ac ce ae) λ ace → Σ (T a d e ad de ae) λ ade →
  Σ (T b c d bc cd bd) λ bcd → Σ (T b c e bc ce be) λ bce → Σ (T b d e bd de be) λ bde →
  Σ (T c d e cd de ce) λ cde →
    Q a b c d ab bc cd ac bd ad abc abd acd bcd
  × Q a b c e ab bc ce ac be ae abc abe ace bce
  × Q a b d e ab bd de ad be ae abd abe ade bde
  × Q a c d e ac cd de ad ce ae acd ace ade cde
  × Q b c d e bc cd de bd ce be bcd bce bde cde

-- The dependent tower in degree 4.
Dep≤4 : Set₁
Dep≤4 =
  Σ Set (λ V → Σ (V → V → Set) (λ E → Σ ((a b c : V) → E a b → E b c → E a c → Set) (λ T →
  Σ (Tet V E T) (λ Q →
    (a b c d e : V)
    (ab : E a b) (bc : E b c) (cd : E c d) (de : E d e)
    (ac : E a c) (bd : E b d) (ce : E c e)
    (ad : E a d) (be : E b e) (ae : E a e)
    (abc : T a b c ab bc ac) (abd : T a b d ab bd ad) (abe : T a b e ab be ae)
    (acd : T a c d ac cd ad) (ace : T a c e ac ce ae) (ade : T a d e ad de ae)
    (bcd : T b c d bc cd bd) (bce : T b c e bc ce be) (bde : T b d e bd de be)
    (cde : T c d e cd de ce)
    → Q a b c d ab bc cd ac bd ad abc abd acd bcd
    → Q a b c e ab bc ce ac be ae abc abe ace bce
    → Q a b d e ab bd de ad be ae abd abe ade bde
    → Q a c d e ac cd de ad ce ae acd ace ade cde
    → Q b c d e bc cd de bd ce be bcd bce bde cde
    → Set))))

-- Currying the top level.
curry4 : Dep≤4 ≃ Σ Dep≤3 (λ D → B₄ D → Set)
curry4 =
    (λ { (V , E , T , Q , K) →
           (V , E , T , Q)
         , (λ { (a , b , c , d , e , ab , bc , cd , de , ac , bd , ce , ad , be , ae
                 , abc , abd , abe , acd , ace , ade , bcd , bce , bde , cde , q0 , q1 , q2 , q3 , q4) →
                  K a b c d e ab bc cd de ac bd ce ad be ae abc abd abe acd ace ade bcd bce bde cde
                    q0 q1 q2 q3 q4 }) })
  , qinv→isEquiv
      (λ { ((V , E , T , Q) , R) →
             V , E , T , Q
           , (λ a b c d e ab bc cd de ac bd ce ad be ae abc abd abe acd ace ade bcd bce bde cde q0 q1 q2 q3 q4 →
                R (a , b , c , d , e , ab , bc , cd , de , ac , bd , ce , ad , be , ae
                  , abc , abd , abe , acd , ace , ade , bcd , bce , bde , cde , q0 , q1 , q2 , q3 , q4)) })
      (λ _ → refl) (λ _ → refl)

-- Currying degree 3, as Degree3.Main.e3 does.
curry3' : Dep≤3 ≃ Σ Dep≤2 (λ D → B₃ D → Set)
curry3' =
    (λ { (V , E , T , Q) →
           (V , E , T)
         , (λ { (a , b , c , d , ab , bc , cd , ac , bd , ad , x , y , z , w) →
                  Q a b c d ab bc cd ac bd ad x y z w }) })
  , qinv→isEquiv
      (λ { ((V , E , T) , R) →
             V , E , T , (λ a b c d ab bc cd ac bd ad x y z w →
                            R (a , b , c , d , ab , bc , cd , ac , bd , ad , x , y , z , w)) })
      (λ _ → refl) (λ _ → refl)
