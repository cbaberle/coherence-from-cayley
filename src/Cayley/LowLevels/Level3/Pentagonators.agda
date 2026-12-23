{-# OPTIONS --without-K #-}

------------------------------------------------------------------------
-- Pentagonators at the collage, over a composition law and an associator in
-- normal form, are the sections of a glue type of paths.
--
-- This is the step of Level2.GlueAssociators, one dimension up.
--
-- Fix the normal-form composition law at the collage (from φ) and an
-- associator section in normal form ν (identity-glue normal data for the two
-- sides of associativity).  For four composable arguments, the two sides of
-- the pentagon are path composites: two associators, and an associator
-- whiskered on the right, an associator, and an associator whiskered on the
-- left.  By PE-∙ and PE-ap, their components are judgmentally rec of normal
-- data νL ν and νR ν for the identity glue data between the outer vertices
-- ((gf)h)k and g(f(hk)).  So
--
--   Ψ₂ ν p : Pent (mp p) (αp ν p) ≃ GlueSHP.Fib Φ₄ C'' D'' p
--
-- with (C'', D'') the identity glue data between νL ν and νR ν: glue data
-- one dimension up.
------------------------------------------------------------------------

module Cayley.LowLevels.Level3.Pentagonators (Ob : Set) where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences
open import Cayley.Collage.Base
open import Cayley.Recursion.Structures Ob
open import Cayley.LowLevels.Level1 Ob using (isFunctor ; Assoc)
open import Cayley.Collage.Glue
open import Cayley.LowLevels.Level2.Base Ob using (sec ; nφ ; post∙)
open import Cayley.LowLevels.Level2.GlueAssociators Ob using (Y₃ ; Φ₃ ; module Sides)
open import Cayley.LowLevels.Level2.CoreLemma Ob using (N')
open import Cayley.LowLevels.Level3.CollageAssociators Ob using (βᵒ ; PEαᵒ)
open import Cayley.LowLevels.Level2.Correctness Ob using (Pent)
open import Cayley.LowLevels.Level3.GluePaths

ap₂' : {A : Set ℓ} {B : Set ℓ'} {E : Set ℓ''} (g : A → B → E)
        {a a' : A} {b b' : B} → a ≡ a' → b ≡ b' → g a b ≡ g a' b'
ap₂' g refl refl = refl

module _ {H K : Graph} (F : GMap H K) (m : Comp H) (n : Comp K)
         (φ : isFunctor F m n) (α : Assoc m) (α' : Assoc n) where

  private
    n' = nφ F m n φ
    cc = fst n'
    dd = snd n'

  open Sides F n'

  mp : (p : hProp) → Comp (GIG F p)
  mp p = lower (sec F n' p)

  αp : N' F m n φ α α' → (p : hProp) → Assoc (mp p)
  αp ν p = βᵒ F m n φ α α' ν p

  ----------------------------------------------------------------------
  -- Glue data with four arguments, and the outer vertices.

  Y₄ : Set
  Y₄ = Σ Ob λ a → Σ Ob λ b → Σ Ob λ d → Σ Ob λ x → Σ Ob λ z →
       K b d × K a b × K x a × K z x

  Φ₄ : Y₄ → Set
  Φ₄ (a , b , d , x , z , yg , yf , yh , yk) =
    fib (F b d) yg × fib (F a b) yf × fib (F x a) yh × fib (F z x) yk

  C₄ : Y₄ → Set
  C₄ (a , b , d , x , z , _) = K z d

  D₄ : (y : Y₄) → C₄ y → Φ₄ y → Set
  D₄ (a , b , d , x , z , _) w _ = fib (F z d) w

  cV1 cV3 : (y : Y₄) → C₄ y
  cV1 (a , b , d , x , z , yg , yf , yh , yk) =
    cc (z , x , d , cc (x , a , d , cc (a , b , d , yg , yf) , yh) , yk)
  cV3 (a , b , d , x , z , yg , yf , yh , yk) =
    cc (z , b , d , yg , cc (z , a , b , yf , cc (z , x , a , yh , yk)))

  dV1 : (y : Y₄) (e : Φ₄ y) → D₄ y (cV1 y) e
  dV1 (a , b , d , x , z , yg , yf , yh , yk) (eg , ef , eh , ek) =
    dd (z , x , d , cc (x , a , d , cc (a , b , d , yg , yf) , yh) , yk)
       (dd (x , a , d , cc (a , b , d , yg , yf) , yh) (dd (a , b , d , yg , yf) (eg , ef) , eh) , ek)

  dV3 : (y : Y₄) (e : Φ₄ y) → D₄ y (cV3 y) e
  dV3 (a , b , d , x , z , yg , yf , yh , yk) (eg , ef , eh , ek) =
    dd (z , b , d , yg , cc (z , a , b , yf , cc (z , x , a , yh , yk)))
       (eg , dd (z , a , b , yf , cc (z , x , a , yh , yk)) (ef , dd (z , x , a , yh , yk) (eh , ek)))

  nV1 nV3 : GlueSHP.N Φ₄ C₄ D₄
  nV1 = cV1 , dV1
  nV3 = cV3 , dV3

  module V = GlueId Φ₄ C₄ D₄ nV1 nV3

  ----------------------------------------------------------------------
  -- The normal data of the two sides of the pentagon.

  module _ (ν : N' F m n φ α α') where

    private
      c' = fst ν
      d' = snd ν

    νL : GlueSHP.N Φ₄ V.C' V.D'
    νL = (λ { (a , b , d , x , z , yg , yf , yh , yk) →
              c' (x , a , d , z , cc (a , b , d , yg , yf) , yh , yk)
            ∙ c' (a , b , d , z , yg , yf , cc (z , x , a , yh , yk)) })
       , (λ { (a , b , d , x , z , yg , yf , yh , yk) (eg , ef , eh , ek) →
              compF' (fib (F z d))
                (c' (x , a , d , z , cc (a , b , d , yg , yf) , yh , yk))
                (c' (a , b , d , z , yg , yf , cc (z , x , a , yh , yk)))
                (d' (x , a , d , z , cc (a , b , d , yg , yf) , yh , yk)
                    (dd (a , b , d , yg , yf) (eg , ef) , eh , ek))
                (d' (a , b , d , z , yg , yf , cc (z , x , a , yh , yk))
                    (eg , ef , dd (z , x , a , yh , yk) (eh , ek))) })

    νR : GlueSHP.N Φ₄ V.C' V.D'
    νR = (λ { (a , b , d , x , z , yg , yf , yh , yk) →
              ap (λ w → cc (z , x , d , w , yk)) (c' (a , b , d , x , yg , yf , yh))
            ∙ ( c' (x , b , d , z , yg , cc (x , a , b , yf , yh) , yk)
              ∙ ap (λ w → cc (z , b , d , yg , w)) (c' (x , a , b , z , yf , yh , yk))) })
       , (λ { (a , b , d , x , z , yg , yf , yh , yk) (eg , ef , eh , ek) →
              compF' (fib (F z d))
                (ap (λ w → cc (z , x , d , w , yk)) (c' (a , b , d , x , yg , yf , yh)))
                ( c' (x , b , d , z , yg , cc (x , a , b , yf , yh) , yk)
                ∙ ap (λ w → cc (z , b , d , yg , w)) (c' (x , a , b , z , yf , yh , yk)))
                ( trNat' (fib (F x d)) (fib (F z d)) (λ w → cc (z , x , d , w , yk))
                         (λ w ε → dd (z , x , d , w , yk) (ε , ek))
                         (c' (a , b , d , x , yg , yf , yh))
                         (dd (x , a , d , cc (a , b , d , yg , yf) , yh) (dd (a , b , d , yg , yf) (eg , ef) , eh))
                ∙ ap (λ ε → dd (z , x , d , cc (x , b , d , yg , cc (x , a , b , yf , yh)) , yk) (ε , ek))
                     (d' (a , b , d , x , yg , yf , yh) (eg , ef , eh)))
                (compF' (fib (F z d))
                   (c' (x , b , d , z , yg , cc (x , a , b , yf , yh) , yk))
                   (ap (λ w → cc (z , b , d , yg , w)) (c' (x , a , b , z , yf , yh , yk)))
                   (d' (x , b , d , z , yg , cc (x , a , b , yf , yh) , yk)
                       (eg , dd (x , a , b , yf , yh) (ef , eh) , ek))
                   ( trNat' (fib (F z b)) (fib (F z d)) (λ w → cc (z , b , d , yg , w))
                            (λ w ε → dd (z , b , d , yg , w) (eg , ε))
                            (c' (x , a , b , z , yf , yh , yk))
                            (dd (z , x , b , cc (x , a , b , yf , yh) , yk) (dd (x , a , b , yf , yh) (ef , eh) , ek))
                   ∙ ap (λ ε → dd (z , b , d , yg , cc (z , a , b , yf , cc (z , x , a , yh , yk))) (eg , ε))
                        (d' (x , a , b , z , yf , yh , yk) (ef , eh , ek)))) })

    module P2 = GlueId Φ₄ V.C' V.D' νL νR

    ----------------------------------------------------------------------
    -- Pointwise: the pentagon at the collage is the identity glue type.

    module _ (p : hProp) where

      -- The data of the pentagon at one point of the collage.
      module PtD (a b d x : Ob) (g : GI (F b d) p) (f : GI (F a b) p) (h : GI (F x a) p)
                 (z : Ob) (k : GI (F z x) p) where

        B : K z d → ⟨ p ⟩ → Set
        B w _ = fib (F z d) w

        y : Y₄
        y = (a , b , d , x , z , fst g , fst f , fst h , fst k)

        u : ⟨ p ⟩ → Φ₄ y
        u π = snd g π , snd f π , snd h π , snd k π

        y₁ y₂ y₃ y₄ y₅ : Y₃ F
        y₁ = (x , a , d , z , cc (a , b , d , fst g , fst f) , fst h , fst k)
        y₂ = (a , b , d , z , fst g , fst f , cc (z , x , a , fst h , fst k))
        y₃ = (a , b , d , x , fst g , fst f , fst h)
        y₄ = (x , b , d , z , fst g , cc (x , a , b , fst f , fst h) , fst k)
        y₅ = (x , a , b , z , fst f , fst h , fst k)

        u₁ : ⟨ p ⟩ → Φ₃ F y₁
        u₁ π = dd (a , b , d , fst g , fst f) (snd g π , snd f π) , snd h π , snd k π
        u₂ : ⟨ p ⟩ → Φ₃ F y₂
        u₂ π = snd g π , snd f π , dd (z , x , a , fst h , fst k) (snd h π , snd k π)
        u₃ : ⟨ p ⟩ → Φ₃ F y₃
        u₃ π = snd g π , snd f π , snd h π
        u₄ : ⟨ p ⟩ → Φ₃ F y₄
        u₄ π = snd g π , dd (x , a , b , fst f , fst h) (snd f π , snd h π) , snd k π
        u₅ : ⟨ p ⟩ → Φ₃ F y₅
        u₅ π = snd f π , snd h π , snd k π

        module M₃ = PathMap (λ w (_ : ⟨ p ⟩) → fib (F x d) w) B
                            (λ w → cc (z , x , d , w , fst k))
                            (λ w π ε → dd (z , x , d , w , fst k) (ε , snd k π))
        module M₅ = PathMap (λ w (_ : ⟨ p ⟩) → fib (F z b) w) B
                            (λ w → cc (z , b , d , fst g , w))
                            (λ w π ε → dd (z , b , d , fst g , w) (snd g π , ε))

        A₁ = αp ν p x a d (mp p a b d g f) h z k
        A₂ = αp ν p a b d g f z (mp p z x a h k)
        A₃ = αp ν p a b d g f x h
        A₄ = αp ν p x b d g (mp p x a b f h) z k
        A₅ = αp ν p x a b f h z k

        Lp : fst (PathSig.PE B) (A₁ ∙ A₂) ≡ GlueSHP.rec Φ₄ V.C' V.D' νL p y u
        Lp = PathSig.PE-∙ B A₁ A₂
           ∙ ap₂' (PathSig.comp B) (PEαᵒ F m n φ α α' ν p x a d (mp p a b d g f) h z k)
                                  (PEαᵒ F m n φ α α' ν p a b d g f z (mp p z x a h k))

        Rp : fst (PathSig.PE B) (ap M₃.W A₃ ∙ A₄ ∙ ap M₅.W A₅) ≡ GlueSHP.rec Φ₄ V.C' V.D' νR p y u
        Rp = PathSig.PE-∙ B (ap M₃.W A₃) (A₄ ∙ ap M₅.W A₅)
           ∙ ap₂' (PathSig.comp B)
                  (M₃.PE-ap A₃ ∙ ap M₃.apComp (PEαᵒ F m n φ α α' ν p a b d g f x h))
                  ( PathSig.PE-∙ B A₄ (ap M₅.W A₅)
                  ∙ ap₂' (PathSig.comp B) (PEαᵒ F m n φ α α' ν p x b d g (mp p x a b f h) z k)
                           (M₅.PE-ap A₅ ∙ ap M₅.apComp (PEαᵒ F m n φ α α' ν p x a b f h z k)))

      PentPt : (a b d x : Ob) (g : GI (F b d) p) (f : GI (F a b) p) (h : GI (F x a) p)
               (z : Ob) (k : GI (F z x) p)
             → ( αp ν p x a d (mp p a b d g f) h z k ∙ αp ν p a b d g f z (mp p z x a h k)
               ≡ ap (λ u → mp p z x d u k) (αp ν p a b d g f x h)
                 ∙ αp ν p x b d g (mp p x a b f h) z k
                 ∙ ap (mp p z b d g) (αp ν p x a b f h z k))
             ≃ GlueSHP.Gl Φ₄ P2.C' P2.D' p
                 (a , b , d , x , z , fst g , fst f , fst h , fst k)
                 (λ π → snd g π , snd f π , snd h π , snd k π)
      PentPt a b d x g f h z k =
          apE (PathSig.PE (PtD.B a b d x g f h z k))
        ● pre∙ (sym (PtD.Lp a b d x g f h z k))
        ● post∙ (PtD.Rp a b d x g f h z k)
        ● P2.pathE p (a , b , d , x , z , fst g , fst f , fst h , fst k)
                     (λ π → snd g π , snd f π , snd h π , snd k π)

      -- Sections: pentagonators at p are sections of the glue fibre at p.
      Ψ₂ : Pent (mp p) (αp ν p) ≃ GlueSHP.Fib Φ₄ P2.C' P2.D' p
      Ψ₂ =
          Π-fib (λ a → Π-fib (λ b → Π-fib (λ d → Π-fib (λ x → Π-fib (λ g → Π-fib (λ f →
            Π-fib (λ h → Π-fib (λ z → Π-fib (λ k → PentPt a b d x g f h z k)))))))))
        ● ( (λ s → λ { (a , b , d , x , z , yg , yf , yh , yk) u →
                         s a b d x (yg , λ π → fst (u π)) (yf , λ π → fst (snd (u π)))
                           (yh , λ π → fst (snd (snd (u π)))) z (yk , λ π → snd (snd (snd (u π)))) })
          , qinv→isEquiv
              (λ s' a b d x g f h z k →
                 s' (a , b , d , x , z , fst g , fst f , fst h , fst k)
                    (λ π → snd g π , snd f π , snd h π , snd k π))
              (λ _ → refl) (λ _ → refl))
