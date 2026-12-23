{-# OPTIONS --without-K #-}

------------------------------------------------------------------------
-- There is only one oracle at level 3: every polymorphic filler of K₅ for
-- function composition is trivial.
--
-- This is the third instance of the uniqueness of the canonical towers
-- (Recursion.TowerUniqueness), with a proof that identifies the cells.
--
-- The proof has four steps.
--
--   1. Top cells over a level-2 structure are K₅-fillers for its
--      associator and pentagonator (fact1: T₂ᶜ, J₄C-β and KC, the pieces
--      of S₃c and S₃K, fibrewise).
--   2. On a family graph, the canonical associator and pentagonator are
--      the strict ones (fact2: canonicalP, oracle-unique₂, oracle₁'-β).
--   3. K₅ for the strict cells is, judgmentally, the type of 3-loops at
--      the 5-fold composite.
--   4. Polymorphic families of such 3-loops are contractible, because
--      polymorphic 5-fold compositions are (Recursion.UniformUniverse).
--
--   PolyOracle₃-contr : isContr (Oracle' (stageAt' 2 (canon' 2)))
--   Partial'₃-contr   : isContr (Partial' 3)
------------------------------------------------------------------------

module Cayley.LowLevels.Level3.Oracle3 where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Propositions
open import Cayley.Foundations.Equivalences
import Cayley.Recursion.Step as RC
open import Cayley.Recursion.CanonicalTower
open import Cayley.Recursion.UniformUniverse
open import Cayley.LowLevels.Level3.Oracle2 using (Partial'₂-contr ; Σ-contr-at)
import Cayley.LowLevels.Level1 as L1
import Cayley.LowLevels.Level2.Correctness as A2
import Cayley.LowLevels.Level3.TopEnd as LT
import Cayley.LowLevels.Level3.Clause1 as LCl
import Cayley.LowLevels.Level3.Clause2Ingredients as LCan
import Cayley.LowLevels.Level3.Clause2 as LL
import Cayley.LowLevels.Level3.ClauseCompatibility as LB
import Cayley.LowLevels.Level3.Coordinates as SC
import Cayley.LowLevels.Level3.Correctness as SK
import Cayley.LowLevels.Level3.MacLaneK5 as K

------------------------------------------------------------------------
-- Facts 3 and 4: K₅-fillers for the strict cells, polymorphically.

K5Poly : Set₁
K5Poly = (X Ob' : Set) (P : X → Ob' → Set) → K.K5 X {RC.Fam X P} (RC.famcomp X P) (LT.reflA X P) (LT.reflP X P)

private
  -- The data of a K₅ in a family graph.
  Z : Set₁
  Z = Σ Set λ X → Σ Set λ Ob' → Σ (X → Ob' → Set) λ P →
      Σ X λ a → Σ X λ b → Σ X λ d → Σ X λ x →
      Σ (RC.Fam X P b d) λ g → Σ (RC.Fam X P a b) λ f → Σ (RC.Fam X P x a) λ h →
      Σ X λ z → Σ (RC.Fam X P z x) λ k → Σ X λ y → RC.Fam X P y z

  B : Z → Set
  B (X , Ob' , P , a , b , d , x , g , f , h , z , k , y , l) = RC.Fam X P y d

  s : (w : Z) → B w
  s (X , Ob' , P , a , b , d , x , g , f , h , z , k , y , l) = λ w u → g w (f w (h w (k w (l w u))))

  objs : {X : Set} (y z x a b d : X) → Fin 6 → X
  objs y z x a b d fz                               = y
  objs y z x a b d (fs fz)                          = z
  objs y z x a b d (fs (fs fz))                     = x
  objs y z x a b d (fs (fs (fs fz)))                = a
  objs y z x a b d (fs (fs (fs (fs fz))))           = b
  objs y z x a b d (fs (fs (fs (fs (fs fz)))))      = d
  objs y z x a b d (fs (fs (fs (fs (fs (fs ()))))))

  maps : {X Ob' : Set} {P : X → Ob' → Set} {y z x a b d : X}
         (l : RC.Fam X P y z) (k : RC.Fam X P z x) (h : RC.Fam X P x a)
         (f : RC.Fam X P a b) (g : RC.Fam X P b d)
       → (i : Fin 5) → FamHom P (objs y z x a b d (inj i)) (objs y z x a b d (fs i))
  maps l k h f g fz                           = l
  maps l k h f g (fs fz)                      = k
  maps l k h f g (fs (fs fz))                 = h
  maps l k h f g (fs (fs (fs fz)))            = f
  maps l k h f g (fs (fs (fs (fs fz))))       = g
  maps l k h f g (fs (fs (fs (fs (fs ())))))

  r : famComp 5 → (w : Z) → B w
  r c (X , Ob' , P , a , b , d , x , g , f , h , z , k , y , l) =
    c X Ob' P (objs y z x a b d) (maps {X} {Ob'} {P} {y} {z} {x} {a} {b} {d} l k h f g)

  r⁻ : ((w : Z) → B w) → famComp 5
  r⁻ F Ob Ob' P xs ms =
    F ( Ob , Ob' , P , xs (fs (fs (fs fz))) , xs (fs (fs (fs (fs fz)))) , xs (fs (fs (fs (fs (fs fz)))))
      , xs (fs (fs fz)) , ms (fs (fs (fs (fs fz)))) , ms (fs (fs (fs fz))) , ms (fs (fs fz))
      , xs (fs fz) , ms (fs fz) , xs fz , ms fz )

  C-contr : isContr ((w : Z) → B w)
  C-contr = retract-contr r r⁻ (λ F → refl) (famComp-contr 5)

  Ω³-Π-contr : {Z : Set ℓ} {B : Z → Set ℓ'} (s : (z : Z) → B z)
             → isContr ((z : Z) → B z)
             → isContr ((z : Z) → _≡_ {A = _≡_ {A = s z ≡ s z} refl refl} refl refl)
  Ω³-Π-contr s c =
    retract-contr happly (inv happlyE) (inv-ε happlyE)
      (isContr-path (Ω²-Π-contr s c) (λ z → refl) (λ z → refl))

K5Poly-contr : isContr K5Poly
K5Poly-contr =
  retract-contr
    (λ G X Ob' P a b d x g f h z k y l → G (X , Ob' , P , a , b , d , x , g , f , h , z , k , y , l))
    (λ π → λ { (X , Ob' , P , a , b , d , x , g , f , h , z , k , y , l) → π X Ob' P a b d x g f h z k y l })
    (λ π → refl)
    (Ω³-Π-contr s C-contr)

------------------------------------------------------------------------
-- Level-3 oracles.
--
-- (Every term below is spelled out in full, identically wherever it
-- recurs: T₁h, HexPent and K5 are transparent, and an abbreviation
-- compared with its unfolding would make the checker unfold them.)

PolyOracle₃ : Set₁
PolyOracle₃ = Oracle' (stageAt' 2 (canon' 2))

private
  tr-cancel : {A : Set ℓ} (F : A → Set ℓ') {x y : A} (p : x ≡ y) (b : F y)
            → tr F p (tr F (sym p) b) ≡ b
  tr-cancel F refl b = refl

  -- Fact 1, fibrewise at the canonical level-2 structure on Fam P.
  fact1 : (X Ob' : Set) (P : X → Ob' → Set)
        → RC.Top X (stageAt' 2 (canon' 2) X) (RC.can {X} (stageAt' 2 (canon' 2) X) Ob' P)
        ≃ K.K5 X {RC.Fam X P} (lower (fst (LL.s₁ X {RC.Fam X P} (RC.can {X} (stageAt' 2 (canon' 2) X) Ob' P)))) (A2.hA X {RC.Fam X P} (lower (fst (LL.s₁ X {RC.Fam X P} (RC.can {X} (stageAt' 2 (canon' 2) X) Ob' P)))) (LCl.φ* X {RC.Fam X P} (LL.s₁ X {RC.Fam X P} (RC.can {X} (stageAt' 2 (canon' 2) X) Ob' P)))) (fst (A2.HexPent X {RC.Fam X P} (lower (fst (LL.s₁ X {RC.Fam X P} (RC.can {X} (stageAt' 2 (canon' 2) X) Ob' P)))) (LCl.φ* X {RC.Fam X P} (LL.s₁ X {RC.Fam X P} (RC.can {X} (stageAt' 2 (canon' 2) X) Ob' P)))) (fst (LCl.T₁h X {RC.Fam X P} (LL.s₁ X {RC.Fam X P} (RC.can {X} (stageAt' 2 (canon' 2) X) Ob' P))) (LL.t₁ X {RC.Fam X P} (RC.can {X} (stageAt' 2 (canon' 2) X) Ob' P))))
  fact1 X Ob' P =
      LB.T₂ᶜ X {RC.Fam X P} (RC.can {X} (stageAt' 2 (canon' 2) X) Ob' P)
    ● trE (λ Y → Y) (sym (SC.J₄C-β X {RC.Fam X P} ((lower (fst (LL.s₁ X {RC.Fam X P} (RC.can {X} (stageAt' 2 (canon' 2) X) Ob' P)))) , (LCl.φ* X {RC.Fam X P} (LL.s₁ X {RC.Fam X P} (RC.can {X} (stageAt' 2 (canon' 2) X) Ob' P))) , (fst (LCl.T₁h X {RC.Fam X P} (LL.s₁ X {RC.Fam X P} (RC.can {X} (stageAt' 2 (canon' 2) X) Ob' P))) (LL.t₁ X {RC.Fam X P} (RC.can {X} (stageAt' 2 (canon' 2) X) Ob' P))))))
    ● SK.KC X {RC.Fam X P} ((lower (fst (LL.s₁ X {RC.Fam X P} (RC.can {X} (stageAt' 2 (canon' 2) X) Ob' P)))) , (LCl.φ* X {RC.Fam X P} (LL.s₁ X {RC.Fam X P} (RC.can {X} (stageAt' 2 (canon' 2) X) Ob' P))) , (fst (LCl.T₁h X {RC.Fam X P} (LL.s₁ X {RC.Fam X P} (RC.can {X} (stageAt' 2 (canon' 2) X) Ob' P))) (LL.t₁ X {RC.Fam X P} (RC.can {X} (stageAt' 2 (canon' 2) X) Ob' P))))

  -- Fact 2: the canonical associator and pentagonator are the strict ones.
  module F2 (X Ob' : Set) (P : X → Ob' → Set) where
    αpath : _≡_ {A = L1.Assoc X {RC.Fam X P} (lower (fst (LL.s₁ X {RC.Fam X P} (RC.can {X} (stageAt' 2 (canon' 2) X) Ob' P))))} (A2.hA X {RC.Fam X P} (lower (fst (LL.s₁ X {RC.Fam X P} (RC.can {X} (stageAt' 2 (canon' 2) X) Ob' P)))) (LCl.φ* X {RC.Fam X P} (LL.s₁ X {RC.Fam X P} (RC.can {X} (stageAt' 2 (canon' 2) X) Ob' P)))) (LT.reflA X P)
    αpath = ap lower (LCl.canonicalP X Ob' P)

    πpath : (fst (A2.HexPent X {RC.Fam X P} (lower (fst (LL.s₁ X {RC.Fam X P} (RC.can {X} (stageAt' 2 (canon' 2) X) Ob' P)))) (LCl.φ* X {RC.Fam X P} (LL.s₁ X {RC.Fam X P} (RC.can {X} (stageAt' 2 (canon' 2) X) Ob' P)))) (fst (LCl.T₁h X {RC.Fam X P} (LL.s₁ X {RC.Fam X P} (RC.can {X} (stageAt' 2 (canon' 2) X) Ob' P))) (LL.t₁ X {RC.Fam X P} (RC.can {X} (stageAt' 2 (canon' 2) X) Ob' P)))) ≡ tr (A2.Pent X {RC.Fam X P} (lower (fst (LL.s₁ X {RC.Fam X P} (RC.can {X} (stageAt' 2 (canon' 2) X) Ob' P))))) (sym αpath) (LT.reflP X P)
    πpath =
        sym (ap (λ E → fst E (LL.t₁ X {RC.Fam X P} (RC.can {X} (stageAt' 2 (canon' 2) X) Ob' P))) (LCl.T₁ᵒ-β X {RC.Fam X P} (LL.s₁ X {RC.Fam X P} (RC.can {X} (stageAt' 2 (canon' 2) X) Ob' P))))
      ∙ ap (fst (LCl.T₁ᵒ X {RC.Fam X P} (LL.s₁ X {RC.Fam X P} (RC.can {X} (stageAt' 2 (canon' 2) X) Ob' P)))) (happly (happly (LCan.oracle-unique₂ X) Ob') P)
      ∙ LCan.oracle₁'-β X Ob' P

    pair : _≡_ {A = Σ (L1.Assoc X {RC.Fam X P} (lower (fst (LL.s₁ X {RC.Fam X P} (RC.can {X} (stageAt' 2 (canon' 2) X) Ob' P))))) (A2.Pent X {RC.Fam X P} (lower (fst (LL.s₁ X {RC.Fam X P} (RC.can {X} (stageAt' 2 (canon' 2) X) Ob' P)))))} ((A2.hA X {RC.Fam X P} (lower (fst (LL.s₁ X {RC.Fam X P} (RC.can {X} (stageAt' 2 (canon' 2) X) Ob' P)))) (LCl.φ* X {RC.Fam X P} (LL.s₁ X {RC.Fam X P} (RC.can {X} (stageAt' 2 (canon' 2) X) Ob' P)))) , (fst (A2.HexPent X {RC.Fam X P} (lower (fst (LL.s₁ X {RC.Fam X P} (RC.can {X} (stageAt' 2 (canon' 2) X) Ob' P)))) (LCl.φ* X {RC.Fam X P} (LL.s₁ X {RC.Fam X P} (RC.can {X} (stageAt' 2 (canon' 2) X) Ob' P)))) (fst (LCl.T₁h X {RC.Fam X P} (LL.s₁ X {RC.Fam X P} (RC.can {X} (stageAt' 2 (canon' 2) X) Ob' P))) (LL.t₁ X {RC.Fam X P} (RC.can {X} (stageAt' 2 (canon' 2) X) Ob' P))))) (LT.reflA X P , LT.reflP X P)
    pair = Σ-path αpath
             (ap (tr (A2.Pent X {RC.Fam X P} (lower (fst (LL.s₁ X {RC.Fam X P} (RC.can {X} (stageAt' 2 (canon' 2) X) Ob' P))))) αpath) πpath
              ∙ tr-cancel (A2.Pent X {RC.Fam X P} (lower (fst (LL.s₁ X {RC.Fam X P} (RC.can {X} (stageAt' 2 (canon' 2) X) Ob' P))))) αpath (LT.reflP X P))

  fact2 : (X Ob' : Set) (P : X → Ob' → Set)
        → K.K5 X {RC.Fam X P} (lower (fst (LL.s₁ X {RC.Fam X P} (RC.can {X} (stageAt' 2 (canon' 2) X) Ob' P)))) (A2.hA X {RC.Fam X P} (lower (fst (LL.s₁ X {RC.Fam X P} (RC.can {X} (stageAt' 2 (canon' 2) X) Ob' P)))) (LCl.φ* X {RC.Fam X P} (LL.s₁ X {RC.Fam X P} (RC.can {X} (stageAt' 2 (canon' 2) X) Ob' P)))) (fst (A2.HexPent X {RC.Fam X P} (lower (fst (LL.s₁ X {RC.Fam X P} (RC.can {X} (stageAt' 2 (canon' 2) X) Ob' P)))) (LCl.φ* X {RC.Fam X P} (LL.s₁ X {RC.Fam X P} (RC.can {X} (stageAt' 2 (canon' 2) X) Ob' P)))) (fst (LCl.T₁h X {RC.Fam X P} (LL.s₁ X {RC.Fam X P} (RC.can {X} (stageAt' 2 (canon' 2) X) Ob' P))) (LL.t₁ X {RC.Fam X P} (RC.can {X} (stageAt' 2 (canon' 2) X) Ob' P)))) ≃ K.K5 X {RC.Fam X P} (lower (fst (LL.s₁ X {RC.Fam X P} (RC.can {X} (stageAt' 2 (canon' 2) X) Ob' P)))) (LT.reflA X P) (LT.reflP X P)
  fact2 X Ob' P = trE (λ w → K.K5 X {RC.Fam X P} (lower (fst (LL.s₁ X {RC.Fam X P} (RC.can {X} (stageAt' 2 (canon' 2) X) Ob' P)))) (fst w) (snd w)) (F2.pair X Ob' P)

PolyOracle₃≃ : PolyOracle₃ ≃ K5Poly
PolyOracle₃≃ = Π-fib λ X → Π-fib λ Ob' → Π-fib λ P → fact1 X Ob' P ● fact2 X Ob' P

PolyOracle₃-contr : isContr PolyOracle₃
PolyOracle₃-contr = ≃-contr PolyOracle₃≃ K5Poly-contr

Partial'₃-contr : isContr (Partial' 3)
Partial'₃-contr = Σ-contr-at Partial'₂-contr (canon' 2) PolyOracle₃-contr
