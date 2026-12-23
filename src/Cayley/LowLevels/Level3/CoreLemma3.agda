{-# OPTIONS --without-K #-}

------------------------------------------------------------------------
-- At the canonical points of the fibres, the condition at ⊤ is the
-- multiplihedron J₄, which completes the core lemma at level 3.
--
-- The parts: reindexing to canonical points (Rcan), the level-2 hexagon at
-- canonical points (hkk), and the identification of the two fibre 2-cells
-- with the pastings CL and CR (Level3.CanonicalPoints).
------------------------------------------------------------------------

module Cayley.LowLevels.Level3.CoreLemma3 (Ob : Set) where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences
open import Cayley.Collage.Base
open import Cayley.Recursion.Structures Ob
open import Cayley.Collage.HomSigma Ob
open import Cayley.LowLevels.Level1 Ob using (isFunctor ; Assoc)
open import Cayley.LowLevels.Level2.GlueAssociators Ob using (Y₃ ; Φ₃)
open import Cayley.LowLevels.Level2.CoreLemma Ob using (Hex' ; Hx ; Pt)
open import Cayley.LowLevels.Level2.Correctness Ob using (Pent)
open import Cayley.LowLevels.Level3.IdentityPrinciple2 Ob using (PentFam)
open import Cayley.LowLevels.Level3.Pentagonators Ob
open import Cayley.LowLevels.Level3.TopEnd Ob using (reflA ; reflP)
open import Cayley.LowLevels.Level3.Base2 Ob using (E5ᵒ ; Ptᵒ ; Ptᵒ-fst ; Reidxᵒ-fst)
open import Cayley.LowLevels.Level3.CoreLemma1 Ob using (kˣ ; d'h ; tth ; invε)
open import Cayley.LowLevels.Level3.CoreLemma2 Ob
open import Cayley.LowLevels.Level3.Multiplihedron Ob
open import Cayley.LowLevels.Level3.CanonicalPoints Ob using (matchL ; matchR')

-- Rewriting both fibre 2-cells of a FibPoint₂-equation.
rwFP : {A : Set} {a b c : A} {FL CL' : a ≡ b} {FR CR' : a ≡ c} {X : b ≡ c}
     → FL ≡ CL' → FR ≡ CR' → (FL ∙ X ≡ FR) ≃ (CL' ∙ X ≡ refl ∙ CR')
rwFP refl refl = ≃-refl

module _ {H : Graph} {Ob' : Set} (P : Ob → Ob' → Set) (F : GMap H (Fam P)) (m : Comp H)
         (φ : isFunctor F m (famcomp P)) (α : Assoc m)
         (hh : Hex' F m (famcomp P) φ α (reflA P)) (π : Pent m α) where

  private
    n = famcomp P
    α' = reflA P
    Y₄' = Y₄ F m n φ α α'
    Φ₄' = Φ₄ F m n φ α α'
    d'₀ = d'h P F m φ α hh π
    t'₀ = tth P F m φ α hh π

  ----------------------------------------------------------------------
  -- Reindexing fibre points to canonical points.

  Rcan : (T' : (y : Y₄') (e : Φ₄' y) → Set)
       → ((y : Y₄') (e : Φ₄' y) → T' y e)
       ≃ ((a b d x z : Ob) (g : H b d) (f : H a b) (h : H x a) (k : H z x)
          → T' (a , b , d , x , z , F b d g , F a b f , F x a h , F z x k)
               ((g , refl) , (f , refl) , (h , refl) , (k , refl)))
  Rcan T' =
      ( (λ s a b d x z zg zf zh zk → s (a , b , d , x , z , fst zg , fst zf , fst zh , fst zk)
                                       (snd zg , snd zf , snd zh , snd zk))
      , qinv→isEquiv
          (λ t y e → t (fst y) (fst (snd y)) (fst (snd (snd y))) (fst (snd (snd (snd y))))
                       (fst (snd (snd (snd (snd y)))))
                       (fst (snd (snd (snd (snd (snd y))))) , fst e)
                       (fst (snd (snd (snd (snd (snd (snd y)))))) , fst (snd e))
                       (fst (snd (snd (snd (snd (snd (snd (snd y))))))) , fst (snd (snd e)))
                       (snd (snd (snd (snd (snd (snd (snd (snd y))))))) , snd (snd (snd e))))
          (λ _ → refl) (λ _ → refl))
    ● Π-fib (λ a → Π-fib (λ b → Π-fib (λ d → Π-fib (λ x → Π-fib (λ z →
        Π-base (tot (F b d))
               (λ zg → (zf : Σ (Fam P a b) (fib (F a b))) (zh : Σ (Fam P x a) (fib (F x a)))
                       (zk : Σ (Fam P z x) (fib (F z x)))
                     → T' (a , b , d , x , z , fst zg , fst zf , fst zh , fst zk) (snd zg , snd zf , snd zh , snd zk))
      ● Π-fib (λ g →
          Π-base (tot (F a b))
                 (λ zf → (zh : Σ (Fam P x a) (fib (F x a))) (zk : Σ (Fam P z x) (fib (F z x)))
                       → T' (a , b , d , x , z , F b d g , fst zf , fst zh , fst zk) ((g , refl) , snd zf , snd zh , snd zk))
        ● Π-fib (λ f →
            Π-base (tot (F x a))
                   (λ zh → (zk : Σ (Fam P z x) (fib (F z x)))
                         → T' (a , b , d , x , z , F b d g , F a b f , fst zh , fst zk)
                              ((g , refl) , (f , refl) , snd zh , snd zk))
          ● Π-fib (λ h →
              Π-base (tot (F z x))
                     (λ zk → T' (a , b , d , x , z , F b d g , F a b f , F x a h , fst zk)
                                ((g , refl) , (f , refl) , (h , refl) , snd zk))))))))))

  CoreG : HomD PentFam F (kˣ P F m φ α hh π) (lift π) (lift (reflP P)) ≃ _
  CoreG = CoreF P F m φ α hh π ● Rcan (FPC P F m φ α hh π)

  ----------------------------------------------------------------------
  -- The level-2 hexagon at canonical points, from the normal data of hh.

  hkk : (a b d x : Ob) (g : H b d) (f : H a b) (h : H x a)
      → fst (Pt F m n φ α α' (a , b , d , x , F b d g , F a b f , F x a h) ((g , refl) , (f , refl) , (h , refl)))
            (d'₀ (a , b , d , x , F b d g , F a b f , F x a h) ((g , refl) , (f , refl) , (h , refl))
            , t'₀ (a , b , d , x , F b d g , F a b f , F x a h) ((g , refl) , (f , refl) , (h , refl)))
        ≡ hh a b d x g f h
  hkk a b d x g f h =
      sym (Ptᵒ-fst F m n φ α α' (a , b , d , x , F b d g , F a b f , F x a h) ((g , refl) , (f , refl) , (h , refl))
                   (d'₀ (a , b , d , x , F b d g , F a b f , F x a h) ((g , refl) , (f , refl) , (h , refl))
                   , t'₀ (a , b , d , x , F b d g , F a b f , F x a h) ((g , refl) , (f , refl) , (h , refl))))
    ∙ happly (happly (happly (happly (happly (happly (happly
        (sym (Reidxᵒ-fst F m n φ α α' K) ∙ invε (E5ᵒ F m n φ α α') hh) a) b) d) x) g) f) h
    where
      K : (y : Y₃ F) (e : Φ₃ F y) → Hx F m n φ α α' y e
      K y e = fst (Ptᵒ F m n φ α α' y e) (d'₀ y e , t'₀ y e)

  ----------------------------------------------------------------------
  -- At a canonical point, the two fibre 2-cells are the pastings.

  Mt : (a b d x z : Ob) (g : H b d) (f : H a b) (h : H x a) (k : H z x)
     → FPC P F m φ α hh π (a , b , d , x , z , F b d g , F a b f , F x a h , F z x k)
                            ((g , refl) , (f , refl) , (h , refl) , (k , refl))
     ≃ (let open Args F m n φ α α' hh a b d x z g f h k in
        CL ∙ ap (λ P' → ap (F z d) P' ∙ ΦV3) (π a b d x g f h z k) ≡ refl ∙ CR)
  Mt a b d x z g f h k =
    rwFP (matchL P F m φ α d'₀ t'₀ hh hkk a b d x z g f h k)
         (matchR' P F m φ α d'₀ t'₀ hh hkk a b d x z g f h k)

  ----------------------------------------------------------------------
  -- The core lemma at level 3.

  CoreL3 : HomD PentFam F (kˣ P F m φ α hh π) (lift π) (lift (reflP P))
         ≃ J₄ F m (famcomp P) φ α (reflA P) hh π (reflP P)
  CoreL3 =
      CoreG
    ● Π-fib (λ a → Π-fib (λ b → Π-fib (λ d → Π-fib (λ x → Π-fib (λ z →
      Π-fib (λ g → Π-fib (λ f → Π-fib (λ h → Π-fib (λ k → Mt a b d x z g f h k)))))))))
    ● ( (λ s a b d x g f h z k → s a b d x z g f h k)
      , qinv→isEquiv (λ t a b d x z g f h k → t a b d x g f h z k) (λ _ → refl) (λ _ → refl))
