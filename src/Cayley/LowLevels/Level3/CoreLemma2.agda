{-# OPTIONS --without-K #-}

------------------------------------------------------------------------
-- Once the condition at ⊥ is used to remove the codomain part, a
-- homomorphism between pentagonators is data on the fibres with the
-- condition at ⊤.
--
-- The ⊥-end condition says that the codomain part of the normal data is
-- refl; contracting it leaves the fibre part, subject to the ⊤-end condition
-- pointwise.
------------------------------------------------------------------------

module Cayley.LowLevels.Level3.CoreLemma2 (Ob : Set) where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences
open import Cayley.Collage.Base
open import Cayley.Recursion.Structures Ob
open import Cayley.Collage.HomSigma Ob
open import Cayley.LowLevels.Level1 Ob using (isFunctor ; Assoc)
open import Cayley.Collage.Glue
open import Cayley.LowLevels.Level2.Base Ob using (nφ)
open import Cayley.LowLevels.Level2.GlueAssociators Ob using (Φ₃ ; module Sides)
open import Cayley.LowLevels.Level2.CoreLemma Ob using (Hex')
open import Cayley.LowLevels.Level2.Correctness Ob using (Pent)
open import Cayley.LowLevels.Level3.IdentityPrinciple2 Ob using (PentFam)
open import Cayley.LowLevels.Level3.Pentagonators Ob
open import Cayley.LowLevels.Level3.TopEnd Ob using (reflA ; reflP)
open import Cayley.LowLevels.Level3.Base2 Ob using (hx⊤)
open import Cayley.LowLevels.Level3.IdentityPrinciple1 Ob using (fE)
open import Cayley.LowLevels.Level3.Base0 Ob using (Eᵀ)
open import Cayley.LowLevels.Level3.FibrePoints Ob using (cong∙ ; FibPoint₂)
open import Cayley.LowLevels.Level2.GlueAssociators Ob using ()
open import Cayley.LowLevels.Level3.EndProjections Ob using (module Top ; module TopMap)
open import Cayley.LowLevels.Level2.GlueAssociators Ob using (trfib)
open import Cayley.LowLevels.Level3.CoreLemma1 Ob
import Cayley.LowLevels.Level3.EndProjections as LPj
import Cayley.LowLevels.Level3.TopEnd as LTo

------------------------------------------------------------------------
-- Generic reshufflings (judgmental inverses).

-- A double Π distributes over Σ.
ΠΣ² : {Y : Set} {E : Y → Set} {D : (y : Y) → E y → Set} {C : (y : Y) (e : E y) → D y e → Set}
    → Σ ((y : Y) (e : E y) → D y e) (λ d → (y : Y) (e : E y) → C y e (d y e))
    ≃ ((y : Y) (e : E y) → Σ (D y e) (C y e))
ΠΣ² = (λ w y e → fst w y e , snd w y e)
    , qinv→isEquiv (λ k → (λ y e → fst (k y e)) , (λ y e → snd (k y e))) (λ _ → refl) (λ _ → refl)

-- Contracting the first component of a Σ-type against a fixed value.
ΣN-contr : {A : Set} {B : A → Set} {T : Σ A B → Set} (a₀ : A)
         → Σ (Σ A B) (λ w → T w × (fst w ≡ a₀)) ≃ Σ (B a₀) (λ b → T (a₀ , b))
ΣN-contr {A} {B} {T} a₀ =
    ( (λ w → fst (fst w) , snd (snd w) , snd (fst w) , fst (snd w))
    , qinv→isEquiv (λ v → (fst v , fst (snd (snd v))) , snd (snd (snd v)) , fst (snd v))
                   (λ _ → refl) (λ _ → refl))
  ● Σ-singl-l {P = λ a → Σ (B a) (λ b → T (a , b))} a₀

-- The codomain of an equivalence (to name inferred types).
Cod₀ : {A : Set} {B : Set} → A ≃ B → Set
Cod₀ {A} {B} _ = B

-- The graph of a function as a Σ over its fibres.
tot : {X Y' : Set} (f : X → Y') → X ≃ Σ Y' (fib f)
tot f = (λ x → f x , x , refl)
      , qinv→isEquiv (λ z → fst (snd z)) (λ _ → refl) (λ { (y , x , refl) → refl })

------------------------------------------------------------------------

module _ {H : Graph} {Ob' : Set} (P : Ob → Ob' → Set) (F : GMap H (Fam P)) (m : Comp H)
         (φ : isFunctor F m (famcomp P)) (α : Assoc m)
         (hh : Hex' F m (famcomp P) φ α (reflA P)) (π : Pent m α) where

  private
    n = famcomp P
    α' = reflA P

  CoreC : HomD PentFam F (kˣ P F m φ α hh π) (lift π) (lift (reflP P)) ≃ _
  CoreC = CoreA P F m φ α hh π
        ● CoreB P F m φ α hh π
        ● Σ-fib (λ ν'' → ×-equiv (A⊤ₚ P F m φ α hh π ν'') (A⊥ₚ P F m φ α hh π ν''))

  ----------------------------------------------------------------------
  -- The ⊥-end: the codomain part of the normal data is refl.

  private
    Y₄' = Y₄ F m n φ α α'
    Φ₄' = Φ₄ F m n φ α α'
    C'' = Q.C' P F m φ α hh π

  Bot≃ : (c : (y : Y₄') → C'' y)
       → (c ≡ (λ y → refl))
       ≃ ((a b d x : Ob) (g : GI (F b d) ⊥ₚ) (f : GI (F a b) ⊥ₚ) (h : GI (F x a) ⊥ₚ)
          (z : Ob) (k : GI (F z x) ⊥ₚ)
          → c (a , b , d , x , z , fst g , fst f , fst h , fst k) ≡ refl)
  Bot≃ c =
      happlyE
    ● ( (λ s a b d x yg yf yh z yk → s (a , b , d , x , z , yg , yf , yh , yk))
      , qinv→isEquiv (λ t y → t (fst y) (fst (snd y)) (fst (snd (snd y))) (fst (snd (snd (snd y))))
                                 (fst (snd (snd (snd (snd (snd y))))))
                                 (fst (snd (snd (snd (snd (snd (snd y)))))))
                                 (fst (snd (snd (snd (snd (snd (snd (snd y))))))))
                                 (fst (snd (snd (snd (snd y)))))
                                 (snd (snd (snd (snd (snd (snd (snd (snd y)))))))))
                     (λ _ → refl) (λ _ → refl))
    ● Π-fib (λ a → Π-fib (λ b → Π-fib (λ d → Π-fib (λ x →
        Π-base (GI-⊥ (F b d))
               (λ yg → (yf : Fam P a b) (yh : Fam P x a) (z : Ob) (yk : Fam P z x)
                     → c (a , b , d , x , z , yg , yf , yh , yk) ≡ refl)
      ● Π-fib (λ g →
          Π-base (GI-⊥ (F a b))
                 (λ yf → (yh : Fam P x a) (z : Ob) (yk : Fam P z x)
                       → c (a , b , d , x , z , fst g , yf , yh , yk) ≡ refl)
        ● Π-fib (λ f →
            Π-base (GI-⊥ (F x a))
                   (λ yh → (z : Ob) (yk : Fam P z x)
                         → c (a , b , d , x , z , fst g , fst f , yh , yk) ≡ refl)
          ● Π-fib (λ h → Π-fib (λ z →
              Π-base (GI-⊥ (F z x))
                     (λ yk → c (a , b , d , x , z , fst g , fst f , fst h , yk) ≡ refl)))))))))

  CoreD : HomD PentFam F (kˣ P F m φ α hh π) (lift π) (lift (reflP P)) ≃ _
  CoreD = CoreC
        ● Σ-fib (λ ν'' → ×-equiv ≃-refl (≃-sym (Bot≃ (fst ν''))))
        ● ΣN-contr (λ y → refl)

  ----------------------------------------------------------------------
  -- The ⊤-end, pointwise: the components of the two sides, free of the
  -- normal data (Level3.TopEnd states them inside its module over ν'', on which
  -- they do not depend).

  private
    n' = nφ F m n φ
    cc = fst n'
    dd = snd n'
    ν₂' = ν₂ P F m φ α hh π
    ttₕ = tth P F m φ α hh π
    μ = μ⊤ P F m φ α hh π

  open Sides F n'

  module PtT (a b d x : Ob) (g : GI (F b d) ⊤ₚ) (f : GI (F a b) ⊤ₚ) (h : GI (F x a) ⊤ₚ)
             (z : Ob) (k : GI (F z x) ⊤ₚ) where

    to : {a b : Ob} → GI (F a b) ⊤ₚ → H a b
    to {a} {b} = fE (Eᵀ F) a b

    gf = μ a b d g f
    hk = μ z x a h k
    fh = μ x a b f h

    w₃ : H x d → H z d
    w₃ v = m z x d v (to k)
    w₅ : H z b → H z d
    w₅ v = m z b d (to g) v

    module T = Top (F z d)
    module W₃ = TopMap (F x d) (F z d) (λ c → cc (z , x , d , c , fst k)) w₃
                       (λ c ε → snd (dd (z , x , d , c , fst k) (ε , snd k tt)))
    module W₅ = TopMap (F z b) (F z d) (λ c → cc (z , b , d , fst g , c)) w₅
                       (λ c ε → snd (dd (z , b , d , fst g , c) (snd g tt , ε)))

    R₁ = GlueSHP.rec (Φ₃ F) C' D' ν₂' ⊤ₚ (x , a , d , z , fst gf , fst h , fst k) (λ π' → snd gf π' , snd h π' , snd k π')
    R₂ = GlueSHP.rec (Φ₃ F) C' D' ν₂' ⊤ₚ (a , b , d , z , fst g , fst f , fst hk) (λ π' → snd g π' , snd f π' , snd hk π')
    R₃ = GlueSHP.rec (Φ₃ F) C' D' ν₂' ⊤ₚ (a , b , d , x , fst g , fst f , fst h) (λ π' → snd g π' , snd f π' , snd h π')
    R₄ = GlueSHP.rec (Φ₃ F) C' D' ν₂' ⊤ₚ (x , b , d , z , fst g , fst fh , fst k) (λ π' → snd g π' , snd fh π' , snd k π')
    R₅ = GlueSHP.rec (Φ₃ F) C' D' ν₂' ⊤ₚ (x , a , b , z , fst f , fst h , fst k) (λ π' → snd f π' , snd h π' , snd k π')

    t₁ = ttₕ (x , a , d , z , fst gf , fst h , fst k) (snd gf tt , snd h tt , snd k tt)
    t₂ = ttₕ (a , b , d , z , fst g , fst f , fst hk) (snd g tt , snd f tt , snd hk tt)
    t₃ = ttₕ (a , b , d , x , fst g , fst f , fst h) (snd g tt , snd f tt , snd h tt)
    t₄ = ttₕ (x , b , d , z , fst g , fst fh , fst k) (snd g tt , snd fh tt , snd k tt)
    t₅ = ttₕ (x , a , b , z , fst f , fst h , fst k) (snd f tt , snd h tt , snd k tt)

    ΩL₀ = T.toC-comp R₁ R₂ ∙ cong∙ t₁ t₂

    ΩR₀ = T.toC-comp (W₃.apComp R₃) (T.comp R₄ (W₅.apComp R₅))
        ∙ cong∙ (W₃.toC-apComp R₃ ∙ ap (ap w₃) t₃)
                (T.toC-comp R₄ (W₅.apComp R₅) ∙ cong∙ t₄ (W₅.toC-apComp R₅ ∙ ap (ap w₅) t₅))

    πt₀ = π a b d x (to g) (to f) (to h) z (to k)

    yv : Y₄'
    yv = (a , b , d , x , z , fst g , fst f , fst h , fst k)

    ev : Φ₄ F m n φ α α' yv
    ev = (snd g tt , snd f tt , snd h tt , snd k tt)

    q₀ = fst (νL F m n φ α α' ν₂') yv
    z₁ = dV1 F m n φ α α' yv ev
    z₂ = dV3 F m n φ α α' yv ev

    -- The ⊤-condition at a point, as a condition on a 2-path w.
    Cnd : Q.D' P F m φ α hh π yv refl ev → Set
    Cnd w = ap (λ e' → trfib (F z d) q₀ z₁ ∙ ap fst e') w ≡ ΩL₀ ∙ πt₀ ∙ sym ΩR₀

  ptE : (d'' : (y : Y₄') (e : Φ₄ F m n φ α α' y) → Q.D' P F m φ α hh π y refl e)
        (a b d x : Ob) (g : GI (F b d) ⊤ₚ) (f : GI (F a b) ⊤ₚ) (h : GI (F x a) ⊤ₚ)
        (z : Ob) (k : GI (F z x) ⊤ₚ)
      → ( ap (LPj.Top.toC Ob (F z d))
             (LTo.Z Ob P F m φ α (d'h P F m φ α hh π) ttₕ (hx⊤ F m n φ α α' hh) (hxE⊤ P F m φ α hh π)
                    ((λ y → refl) , d'') π a b d x g f h z k)
          ≡ LTo.ΩL' Ob P F m φ α (d'h P F m φ α hh π) ttₕ (hx⊤ F m n φ α α' hh) (hxE⊤ P F m φ α hh π)
                    ((λ y → refl) , d'') π a b d x g f h z k
          ∙ LTo.πt Ob P F m φ α (d'h P F m φ α hh π) ttₕ (hx⊤ F m n φ α α' hh) (hxE⊤ P F m φ α hh π)
                    ((λ y → refl) , d'') π a b d x g f h z k
          ∙ sym (LTo.ΩR' Ob P F m φ α (d'h P F m φ α hh π) ttₕ (hx⊤ F m n φ α α' hh) (hxE⊤ P F m φ α hh π)
                    ((λ y → refl) , d'') π a b d x g f h z k))
      ≃ PtT.Cnd a b d x g f h z k (d'' (PtT.yv a b d x g f h z k) (PtT.ev a b d x g f h z k))
  ptE d'' a b d x g f h z k =
    pre∙ (sym (LPj.Top.apToC-Σ≡ Ob (F z d) (PtT.q₀ a b d x g f h z k)
                (λ π' → d'' (PtT.yv a b d x g f h z k) (snd g π' , snd f π' , snd h π' , snd k π'))))

  CoreE : HomD PentFam F (kˣ P F m φ α hh π) (lift π) (lift (reflP P)) ≃ _
  CoreE = CoreD
        ● Σ-fib (λ d'' →
            Π-fib (λ a → Π-fib (λ b → Π-fib (λ d → Π-fib (λ x → Π-fib (λ g → Π-fib (λ f → Π-fib (λ h →
            Π-fib (λ z → Π-fib (λ k → ptE d'' a b d x g f h z k))))))))))

  ----------------------------------------------------------------------
  -- Reindexing by fibre points (y , e), distributing over the fibre part
  -- of the normal data, and FibPoint₂.

  -- The GI-arguments of a fibre point.
  module At (y : Y₄') (e : Φ₄' y) where
    a = fst y
    b = fst (snd y)
    d = fst (snd (snd y))
    x = fst (snd (snd (snd y)))
    z = fst (snd (snd (snd (snd y))))
    g : GI (F b d) ⊤ₚ
    g = fst (snd (snd (snd (snd (snd y))))) , λ _ → fst e
    f : GI (F a b) ⊤ₚ
    f = fst (snd (snd (snd (snd (snd (snd y)))))) , λ _ → fst (snd e)
    h : GI (F x a) ⊤ₚ
    h = fst (snd (snd (snd (snd (snd (snd (snd y))))))) , λ _ → fst (snd (snd e))
    k : GI (F z x) ⊤ₚ
    k = snd (snd (snd (snd (snd (snd (snd (snd y))))))) , λ _ → snd (snd (snd e))

    D₀ : Set
    D₀ = Q.D' P F m φ α hh π y refl e

    FP = FibPoint₂ (F z d) (PtT.q₀ a b d x g f h z k) (PtT.z₁ a b d x g f h z k) (PtT.z₂ a b d x g f h z k)
                   (snd (νL F m n φ α α' ν₂') y e) (snd (νR F m n φ α α' ν₂') y e)
                   (PtT.ΩL₀ a b d x g f h z k) (PtT.ΩR₀ a b d x g f h z k) (PtT.πt₀ a b d x g f h z k)

  -- Reindexing GI-arguments by fibre points.
  R⊤ : (Cf : (a b d x : Ob) (g : GI (F b d) ⊤ₚ) (f : GI (F a b) ⊤ₚ) (h : GI (F x a) ⊤ₚ)
             (z : Ob) (k : GI (F z x) ⊤ₚ) → Set)
     → ((a b d x : Ob) (g : GI (F b d) ⊤ₚ) (f : GI (F a b) ⊤ₚ) (h : GI (F x a) ⊤ₚ)
        (z : Ob) (k : GI (F z x) ⊤ₚ) → Cf a b d x g f h z k)
     ≃ ((y : Y₄') (e : Φ₄' y) → Cf (At.a y e) (At.b y e) (At.d y e) (At.x y e)
                                   (At.g y e) (At.f y e) (At.h y e) (At.z y e) (At.k y e))
  R⊤ Cf =
      (λ s y e → s (At.a y e) (At.b y e) (At.d y e) (At.x y e)
                   (At.g y e) (At.f y e) (At.h y e) (At.z y e) (At.k y e))
    , qinv→isEquiv
        (λ t a b d x g f h z k →
           t (a , b , d , x , z , fst g , fst f , fst h , fst k) (snd g tt , snd f tt , snd h tt , snd k tt))
        (λ _ → refl) (λ _ → refl)

  -- The codomain of the ⊤-end at a fibre point (named, so that the
  -- statement of CoreF is the same term in importing modules).
  FPC : (y : Y₄') (e : Φ₄ F m n φ α α' y) → Set
  FPC y e = Cod₀ (At.FP y e)

  CoreF : HomD PentFam F (kˣ P F m φ α hh π) (lift π) (lift (reflP P))
        ≃ ((y : Y₄') (e : Φ₄ F m n φ α α' y) → FPC y e)
  CoreF = CoreE
        ● Σ-fib (λ d'' → R⊤ (λ a b d x g f h z k →
                              PtT.Cnd a b d x g f h z k (d'' (PtT.yv a b d x g f h z k) (PtT.ev a b d x g f h z k))))
        ● ΠΣ² {D = λ y e → At.D₀ y e}
              {C = λ y e w → PtT.Cnd (At.a y e) (At.b y e) (At.d y e) (At.x y e)
                                     (At.g y e) (At.f y e) (At.h y e) (At.z y e) (At.k y e) w}
        ● Π-fib (λ y → Π-fib (λ e → At.FP y e))
