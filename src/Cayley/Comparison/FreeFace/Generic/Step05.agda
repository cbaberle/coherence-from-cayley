{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- On abstract data: if the cells through a face are lifts over a free face
-- at the face's model, they are so over the cells of the label's cone, for a
-- split (R1).
--
-- The notion of free face is a parameter, a package (Arg, PtA, LiftA).
-- Level 0 uses it with LevelZero.Statement's (IdArg, IdPt, IdLift); above
-- level 0 the same argument is FreeFace.LevelStep, with the package of
-- Assembly.SupportForms.
--
--   ⊤⊤ side   lower points PcV, the cells AcV π split by root into
--             TopV π × RestV π (splV), the cells rooted at θ (SecR,
--             secOf), and the next level's top-rooted cells through θ,
--             Top2 π c;
--   GENTP     the generic core (FreeFace.Statement.GENT) for the package:
--             over a top part X, Σ I δ eS. ∀ Y. Top2 π (splV⁻¹ (X , Y)) ≃ Π
--             ι. LiftA (δ ι) (eS (secOf Y) ι);
--   label     lower points PcU with the second peel's top parts Tops, the
--             cells AcU u with their top parts (splU), the first peel's
--             (R1) at the level, E : PcV ≃ Σ PcU Tops and r π : RestV π ≃
--             AcU (fst (E π));
--   SplitAtP  r split by root (FreeFace.RootSplit.SplitAt);
--   Fam.lf    LiftFormP for the family a ↦ Top2 π₀ (splV⁻¹ (Xa a , Ya a)),
--             the next level's cells over the label cone's cell ua a with
--             top part Ea a (FreeFace.LevelStep's B'E: the peel's inverse
--             computes to this): Xa a is X₀ (pathX), and secOf (Ya a) is
--             e⁻¹ of the label's top part (pathS).
------------------------------------------------------------------------

module Cayley.Comparison.FreeFace.Generic.Step05 where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences using (Π-fib ; trE ; ε')
open import Cayley.Comparison.Support.LevelZero.Statement using (LiftFormP)

------------------------------------------------------------------------
-- Transport lemmas (as in FreeFace.LevelStep).

trEqL : {A : Set} (P : A → Set) {x y : A} → x ≡ y → P x ≃ P y
trEqL P p = tr P p , qinv→isEquiv (tr P (sym p)) (l p) (r p)
  where
    l : {x y : _} (p : x ≡ y) (z : P x) → tr P (sym p) (tr P p z) ≡ z
    l refl z = refl
    r : {x y : _} (p : x ≡ y) (z : P y) → tr P p (tr P (sym p) z) ≡ z
    r refl z = refl

trFstL : {A : Set} (P Q : A → Set) {x y : A} (p : x ≡ y) (s : P x) (t : Q x)
       → fst (tr (λ z → P z × Q z) p (s , t)) ≡ tr P p s
trFstL P Q refl s t = refl

trSndL : {A : Set} (P Q : A → Set) {x y : A} (p : x ≡ y) (s : P x) (t : Q x)
       → snd (tr (λ z → P z × Q z) p (s , t)) ≡ tr Q p t
trSndL P Q refl s t = refl

trMapL : {A : Set} (P Q : A → Set) (f : (z : A) → P z → Q z) {x y : A} (p : x ≡ y) (c : P x)
       → f y (tr P p c) ≡ tr Q p (f x c)
trMapL P Q f refl c = refl

------------------------------------------------------------------------
-- The ⊤⊤ side, and the generic core for a package.

module TT {ℓa : Level} (Arg : Set ℓa) (PtA : Arg → Set) (LiftA : (a : Arg) → PtA a → Set)
          {PcV : Set} (TopV RestV : PcV → Set) {AcV : PcV → Set}
          (splV : (π : PcV) → AcV π ≃ (TopV π × RestV π))
          (SecR : PcV → Set) (secOf : (π : PcV) → RestV π → SecR π)
          (Top2 : (π : PcV) → AcV π → Set) where

  GENTP : Set (lsuc lzero ⊔ ℓa)
  GENTP = (π : PcV) (X : TopV π)
        → Σ Set (λ I → Σ (I → Arg) (λ δ →
            Σ (SecR π ≃ ((ι : I) → PtA (δ ι))) (λ eS →
              (Y : RestV π) → Top2 π (inv (splV π) (X , Y)) ≃ ((ι : I) → LiftA (δ ι) (fst eS (secOf π Y) ι)))))

  ----------------------------------------------------------------------
  -- With the label cone and the first peel's (R1).

  module Lab {PcU : Set} (Tops : PcU → Set) (TopU : PcU → Set) {AcU RestU : PcU → Set}
             (splU : (u : PcU) → AcU u ≃ (TopU u × RestU u))
             (E : PcV ≃ Σ PcU Tops) (r : (π : PcV) → RestV π ≃ AcU (fst (fst E π))) where

    SplitAtP : Set
    SplitAtP = (π : PcV)
             → Σ (SecR π ≃ TopU (fst (fst E π))) (λ e →
                 (x : RestV π) → fst e (secOf π x) ≡ fst (fst (splU (fst (fst E π))) (fst (r π) x)))

    module Fam (u₀ : PcU) (τ₀ : Tops u₀) (t₀ : TopV (inv E (u₀ , τ₀)))
               (A₀ : Set) (Ea : A₀ ≃ TopU u₀) (ua : A₀ → AcU u₀)
               (ptop : (a : A₀) → fst (fst (splU u₀) (ua a)) ≡ fst Ea a)
               (spA : SplitAtP) (gen : GENTP) where

      π₀ : PcV
      π₀ = inv E (u₀ , τ₀)

      Pt Pa Pτ : Σ PcU Tops → Set
      Pt μ = TopV (inv E μ)
      Pa μ = AcU (fst μ)
      Pτ μ = TopU (fst μ)

      ε₀ : (u₀ , τ₀) ≡ fst E π₀
      ε₀ = sym (ε' E (u₀ , τ₀))

      -- The level's top part, independent of the label cone's cell.
      X₀ : TopV π₀
      X₀ = inv (trE TopV (sym (inv-η E π₀))) (tr Pt ε₀ t₀)

      xa : (a : A₀) → Pt (fst E π₀) × Pa (fst E π₀)
      xa a = tr (λ μ → Pt μ × Pa μ) ε₀ (t₀ , ua a)

      Xa : (a : A₀) → TopV π₀
      Xa a = inv (trE TopV (sym (inv-η E π₀))) (fst (xa a))

      Ya : (a : A₀) → RestV π₀
      Ya a = inv (r π₀) (snd (xa a))

      pathX : (a : A₀) → Xa a ≡ X₀
      pathX a = ap (inv (trE TopV (sym (inv-η E π₀)))) (trFstL Pt Pa ε₀ t₀ (ua a))

      e : SecR π₀ ≃ TopU (fst (fst E π₀))
      e = fst (spA π₀)

      pathS : (a : A₀) → secOf π₀ (Ya a) ≡ inv e (tr Pτ ε₀ (fst Ea a))
      pathS a =
          sym (inv-η e (secOf π₀ (Ya a)))
        ∙ ap (inv e) (snd (spA π₀) (Ya a)
                      ∙ ap (λ z → fst (fst (splU (fst (fst E π₀))) z)) (inv-ε (r π₀) (snd (xa a)) ∙ trSndL Pt Pa ε₀ t₀ (ua a))
                      ∙ trMapL Pa Pτ (λ μ z → fst (fst (splU (fst μ)) z)) ε₀ (ua a)
                      ∙ ap (tr Pτ ε₀) (ptop a))

      cg : Σ Set (λ I → Σ (I → Arg) (λ δ → Σ (SecR π₀ ≃ ((ι : I) → PtA (δ ι))) (λ eS →
             (Y : RestV π₀) → Top2 π₀ (inv (splV π₀) (X₀ , Y)) ≃ ((ι : I) → LiftA (δ ι) (fst eS (secOf π₀ Y) ι)))))
      cg = gen π₀ X₀

      I : Set
      I = fst cg

      δ : I → Arg
      δ = fst (snd cg)

      eS : SecR π₀ ≃ ((ι : I) → PtA (δ ι))
      eS = fst (snd (snd cg))

      eA : A₀ ≃ ((ι : I) → PtA (δ ι))
      eA = Ea ● trEqL Pτ ε₀ ● ≃-sym e ● eS

      eB : (a : A₀) → Top2 π₀ (inv (splV π₀) (Xa a , Ya a)) ≃ ((ι : I) → LiftA (δ ι) (fst eA a ι))
      eB a =
          trE (λ X → Top2 π₀ (inv (splV π₀) (X , Ya a))) (pathX a)
        ● snd (snd (snd cg)) (Ya a)
        ● Π-fib (λ ι → trE (λ s → LiftA (δ ι) (fst eS s ι)) (pathS a))

      lf : LiftFormP Arg PtA LiftA A₀ (λ a → Top2 π₀ (inv (splV π₀) (Xa a , Ya a)))
      lf = I , δ , eA , eB
