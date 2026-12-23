{-# OPTIONS --without-K #-}

------------------------------------------------------------------------
-- There is only one oracle at level 2: every polymorphic filler of the
-- pentagon for function composition is trivial.
--
-- This is the second instance of the uniqueness of the canonical towers
-- (Recursion.TowerUniqueness), with a proof that identifies the cells.
--
-- Over the canonical level-1 stage, a level-2 oracle is, for every type of
-- objects X and every family P, a top cell over the canonical level-1
-- structure on Fam P.  By T₁ᵒ such top cells are fillers of Mac Lane's
-- pentagon for the canonical associator, which is refl (canonicalP, from the
-- first instance).  With refl associators the pentagon is a 2-loop at the
-- 4-fold composite.  So level-2 oracles are families of 2-loops at
-- polymorphic 4-fold composites in family graphs, and these form a
-- contractible type because the type of polymorphic 4-fold compositions is
-- contractible (Recursion.UniformUniverse).
--
--   PolyOracle₂-contr : isContr (Oracle' (stageAt' 1 (canon' 1)))
--   Partial'₂-contr   : isContr (Partial' 2)
--
-- Only the uniqueness of the canonical first oracle is used (Level2.Oracle).
------------------------------------------------------------------------

module Cayley.LowLevels.Level3.Oracle2 where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences
import Cayley.Recursion.Step as RC
open import Cayley.Recursion.CanonicalTower
open import Cayley.Recursion.UniformUniverse
open import Cayley.LowLevels.Level2.Oracle using (PolyOracle₁-contr)
import Cayley.LowLevels.Level2.Correctness as A2
import Cayley.LowLevels.Level3.TopEnd as LT
import Cayley.LowLevels.Level3.Clause1 as LC

------------------------------------------------------------------------
-- Pentagon fillers for the strict associators, polymorphically.

PentPoly : Set₁
PentPoly = (X Ob' : Set) (P : X → Ob' → Set) → A2.Pent X (RC.famcomp X P) (LT.reflA X P)

private
  -- The data of a pentagon in a family graph.
  Z : Set₁
  Z = Σ Set λ X → Σ Set λ Ob' → Σ (X → Ob' → Set) λ P →
      Σ X λ a → Σ X λ b → Σ X λ d → Σ X λ x →
      Σ (RC.Fam X P b d) λ g → Σ (RC.Fam X P a b) λ f → Σ (RC.Fam X P x a) λ h →
      Σ X λ z → RC.Fam X P z x

  B : Z → Set
  B (X , Ob' , P , a , b , d , x , g , f , h , z , k) = RC.Fam X P z d

  s : (w : Z) → B w
  s (X , Ob' , P , a , b , d , x , g , f , h , z , k) = λ y u → g y (f y (h y (k y u)))

  objs : {X : Set} (z x a b d : X) → Fin 5 → X
  objs z x a b d fz                          = z
  objs z x a b d (fs fz)                     = x
  objs z x a b d (fs (fs fz))                = a
  objs z x a b d (fs (fs (fs fz)))           = b
  objs z x a b d (fs (fs (fs (fs fz))))      = d
  objs z x a b d (fs (fs (fs (fs (fs ())))))

  maps : {X Ob' : Set} {P : X → Ob' → Set} {z x a b d : X}
         (k : RC.Fam X P z x) (h : RC.Fam X P x a) (f : RC.Fam X P a b) (g : RC.Fam X P b d)
       → (i : Fin 4) → FamHom P (objs z x a b d (inj i)) (objs z x a b d (fs i))
  maps k h f g fz                      = k
  maps k h f g (fs fz)                 = h
  maps k h f g (fs (fs fz))            = f
  maps k h f g (fs (fs (fs fz)))       = g
  maps k h f g (fs (fs (fs (fs ()))))

  -- Families of 4-fold composites form a retract of famComp 4.
  r : famComp 4 → (w : Z) → B w
  r c (X , Ob' , P , a , b , d , x , g , f , h , z , k) =
    c X Ob' P (objs z x a b d) (maps {X} {Ob'} {P} {z} {x} {a} {b} {d} k h f g)

  r⁻ : ((w : Z) → B w) → famComp 4
  r⁻ F Ob Ob' P xs ms =
    F ( Ob , Ob' , P , xs (fs (fs fz)) , xs (fs (fs (fs fz))) , xs (fs (fs (fs (fs fz)))) , xs (fs fz)
      , ms (fs (fs (fs fz))) , ms (fs (fs fz)) , ms (fs fz) , xs fz , ms fz )

  C-contr : isContr ((w : Z) → B w)
  C-contr = retract-contr r r⁻ (λ F → refl) (famComp-contr 4)

PentPoly-contr : isContr PentPoly
PentPoly-contr =
  retract-contr
    (λ G X Ob' P a b d x g f h z k → G (X , Ob' , P , a , b , d , x , g , f , h , z , k))
    (λ π → λ { (X , Ob' , P , a , b , d , x , g , f , h , z , k) → π X Ob' P a b d x g f h z k })
    (λ π → refl)
    (Ω²-Π-contr s C-contr)

------------------------------------------------------------------------
-- Level-2 oracles.

PolyOracle₂ : Set₁
PolyOracle₂ = Oracle' (stageAt' 1 (canon' 1))

private
  s₁ : (X Ob' : Set) (P : X → Ob' → Set) → RC.Str {X} (stageAt' 1 (canon' 1) X) (RC.Fam X P)
  s₁ X Ob' P = RC.can {X} (stageAt' 1 (canon' 1) X) Ob' P

PolyOracle₂≃ : PolyOracle₂ ≃ PentPoly
PolyOracle₂≃ =
  Π-fib λ X → Π-fib λ Ob' → Π-fib λ P →
      LC.T₁ᵒ X {RC.Fam X P} (s₁ X Ob' P)
    ● idtoeqv (ap (A2.Pent X (RC.famcomp X P)) (ap lower (LC.canonicalP X Ob' P)))

PolyOracle₂-contr : isContr PolyOracle₂
PolyOracle₂-contr = ≃-contr PolyOracle₂≃ PentPoly-contr

------------------------------------------------------------------------
-- The first two instances of Ax∞, as theorems.

Partial'₁-contr : isContr (Partial' 1)
Partial'₁-contr =
    (tt₂ , fst PolyOracle₁-contr)
  , λ { (tt₂ , c) → ap (λ c' → _,_ {B = λ p → Oracle' (stageAt' 0 p)} tt₂ c') (snd PolyOracle₁-contr c) }

Σ-contr-at : {A : Set ℓ} {F : A → Set ℓ'} → isContr A → (a₀ : A) → isContr (F a₀)
           → isContr (Σ A F)
Σ-contr-at {F = F} (c , h) a₀ cF =
  (c , fst (cF' c)) , λ { (a , b) → Σ-path (h a) (isContr→isProp (cF' a) _ b) }
  where
    cF' : (a : _) → isContr (F a)
    cF' a = ≃-contr (idtoeqv (ap F (sym (h a) ∙ h a₀))) cF

Partial'₂-contr : isContr (Partial' 2)
Partial'₂-contr = Σ-contr-at Partial'₁-contr (canon' 1) PolyOracle₂-contr
