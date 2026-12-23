{-# OPTIONS --without-K #-}

------------------------------------------------------------------------
-- Generic lemmas for contracting a face of a cone against its own boundary:
-- what remains is an element of the dependent family at the labels.
--
-- They are used at the tetrahedra (Degree4.Tetrahedron, Degree4.Cones), and
-- again in every degree (Assembly.FaceStep).
--
-- A face of a cone, of dimension k, is a point t of X_k together with
-- the components of a path from the labels of its boundary to the
-- boundary of t.  If X_k is the total space of a family Q over the
-- boundary type B, and the boundary of t is e (fst t) for an equivalence
-- e : B ≃ C onto a type of cones, then reparametrising by e (reparam)
-- and contracting the components of the path (contrΣ×) leaves Q at the
-- labels.  The components of a path of cones of level 1 are paths,
-- squares and cubes; at the centre, each cube is a based path space
-- (cubeCentre, from contrEq).
------------------------------------------------------------------------

module Cayley.Comparison.LowDegrees.Degree4.FaceContraction where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Propositions
open import Cayley.Foundations.Equivalences
open import Cayley.Comparison.LowDegrees.Degree4.CubeLemma using (_∙'_ ; module Faces)
open import Cayley.Comparison.LowDegrees.Degree4.FlagCube using (CubeT ; CubeT-β ; ∙≡∙')
open import Cayley.Foundations.IteratedIdentity using (contr-≃)
open import Cayley.LowLevels.Level3.IdentityPrinciple1 ⊤ using (symE)

------------------------------------------------------------------------
-- Reparametrising a total space along an equivalence.

reparam : {B C : Set} (e : B ≃ C) (Q : B → Set) (R : C → Set)
        → Σ (Σ B Q) (λ t → R (fst e (fst t))) ≃ Σ C (λ c → Q (inv e c) × R c)
reparam e Q R =
    assoc
  ● Σ-fib (λ b → ×-equiv (trE Q (sym (inv-η e b))) ≃-refl)
  ● Σ-base e (λ c → Q (inv e c) × R c)
  where
    assoc : Σ (Σ _ Q) (λ t → R (fst e (fst t))) ≃ Σ _ (λ b → Q b × R (fst e b))
    assoc = (λ { ((b , q) , r) → b , q , r })
          , qinv→isEquiv (λ { (b , q , r) → (b , q) , r }) (λ _ → refl) (λ _ → refl)

-- If the components R form a contractible total space, a family Q over
-- them is its value at the centre.
contrΣ× : {C : Set} {Q R : C → Set} (h : isContr (Σ C R))
        → Σ C (λ c → Q c × R c) ≃ Q (fst (fst h))
contrΣ× {C} {Q} {R} h =
    assoc
  ● Σ-contr-base h
  where
    assoc : Σ C (λ c → Q c × R c) ≃ Σ (Σ C R) (λ cr → Q (fst cr))
    assoc = (λ { (c , q , r) → (c , r) , q })
          , qinv→isEquiv (λ { ((c , r) , q) → c , q , r }) (λ _ → refl) (λ _ → refl)

    Σ-contr-base : {A : Set} {P : A → Set} (k : isContr A) → Σ A P ≃ P (fst k)
    Σ-contr-base {A} {P} (a₀ , ctr) =
        (λ { (a , u) → tr P (sym (ctr a)) u })
      , qinv→isEquiv (λ u → a₀ , u)
          (λ { (a , u) → Σ-path (ctr a) (tr-sym-cancel P (ctr a) u) })
          (λ u → ap (λ p → tr P p u) (sym-refl (ctr a₀)) )
      where
        sym-refl : (p : a₀ ≡ a₀) → sym p ≡ refl
        sym-refl p = ap sym (isContr→isProp (isContr-path (a₀ , ctr) a₀ a₀) p refl)

------------------------------------------------------------------------
-- Contracting the components of a path of cones, two blocks at a time.

-- Products of contractible total spaces.
contr× : {A B : Set} {R : A → Set} {S : B → Set}
       → isContr (Σ A R) → isContr (Σ B S)
       → isContr (Σ (A × B) (λ ab → R (fst ab) × S (snd ab)))
contr× {A} {B} {R} {S} ((a₀ , r₀) , ca) ((b₀ , s₀) , cb) =
    ((a₀ , b₀) , r₀ , s₀)
  , (λ { ((a , b) , r , s) → lem (ca (a , r)) (cb (b , s)) })
  where
    lem : {ar : Σ A R} {bs : Σ B S} → (a₀ , r₀) ≡ ar → (b₀ , s₀) ≡ bs
        → _≡_ {A = Σ (A × B) (λ ab → R (fst ab) × S (snd ab))}
              ((a₀ , b₀) , r₀ , s₀) ((fst ar , fst bs) , snd ar , snd bs)
    lem refl refl = refl

-- Based path spaces, on either side.
contrR : {A : Set} (a : A) → isContr (Σ A (λ x → a ≡ x))
contrR a = singl-contr a

contrL : {A : Set} (a : A) → isContr (Σ A (λ x → x ≡ a))
contrL a = (a , refl) , (λ { (x , refl) → refl })

-- Three blocks: if the first block is contractible, the total space is
-- the rest at its centre.
contr-base : {A : Set} {P : A → Set} (k : isContr A) → isContr (P (fst k)) → isContr (Σ A P)
contr-base {A} {P} (a₀ , ctr) (p₀ , cp) =
    (a₀ , p₀)
  , (λ { (a , p) → lem (ctr a) p })
  where
    lem : {a : A} (e : a₀ ≡ a) (p : P a) → _≡_ {A = Σ A P} (a₀ , p₀) (a , p)
    lem refl p = ap (λ q → a₀ , q) (cp p)

------------------------------------------------------------------------
-- A cube whose three edges at one vertex are trivial, as a based path
-- space in its last square.

-- Σ s. X ≡ Y ∙ (Z ∙ sym s) is a based path space.
contrEq : {A : Set} {x y z u : A} (X : x ≡ u) (Y : x ≡ y) (Z : y ≡ z)
        → isContr (Σ (u ≡ z) (λ s → X ≡ Y ∙ (Z ∙ sym s)))
contrEq X refl refl =
  contr-≃ {B = Σ _ (λ s' → X ≡ s')}
    (Σ-base symE (λ s' → X ≡ s'))
    (contrR X)

-- At the centre of a path of cones (trivial paths, unit-padded laws,
-- trivial squares), the cube of a flag is a based path space in the
-- square of the target.
cubeCentre : {B C D : Set} (g : B → C) (h : C → D) (j : B → D) (θ : (β : B) → j β ≡ h (g β))
             {b : B} {c : C} {d : D} (p : c ≡ g b) (q : d ≡ h c) (r : d ≡ j b)
             (ΘS : r ∙ θ b ≡ q ∙ ap h p)
           → isContr (Σ ((r ∙ refl) ∙ θ b ≡ (q ∙ refl) ∙ ap h (p ∙ refl)) (λ s →
               CubeT g h j θ p q r (p ∙ refl) (q ∙ refl) (r ∙ refl) refl refl refl ΘS s refl refl refl))
cubeCentre g h j θ p q r ΘS =
  contr-≃ (Σ-fib (λ s → trE (λ X → X) (CubeT-β g h j θ p q r (p ∙ refl) (q ∙ refl) (r ∙ refl)
                                                refl refl refl ΘS s refl refl refl)))
          (contrEq ((FA.FS (sym ΘS) ∙' FA.FN) ∙' FA.FR (sym (∙≡∙' r (ap j refl)) ∙ sym refl))
                   (FA.FP (sym (∙≡∙' p (ap g refl)) ∙ sym refl))
                   (FA.FQ (sym (∙≡∙' q (ap h refl)) ∙ sym refl)))
  where
    module FA = Faces g h j θ p q r (p ∙ refl) (q ∙ refl) (r ∙ refl) refl refl refl

------------------------------------------------------------------------
-- Regrouping a Σ of six blocks.

interchange : {A : Set} {B : A → Set} {C : (a : A) → B a → Set} {D : A → Set}
              {E : (a : A) → B a → D a → Set} {F : (a : A) (b : B a) → C a b → (x : D a) → E a b x → Set}
            → Σ (Σ A (λ a → Σ (B a) (C a))) (λ abc →
                Σ (D (fst abc)) (λ x → Σ (E (fst abc) (fst (snd abc)) x) (λ y →
                  F (fst abc) (fst (snd abc)) (snd (snd abc)) x y)))
            ≃ Σ (Σ A D) (λ ax → Σ (Σ (B (fst ax)) (λ b → E (fst ax) b (snd ax))) (λ by →
                Σ (C (fst ax) (fst by)) (λ c → F (fst ax) (fst by) c (snd ax) (snd by))))
interchange =
    (λ { ((a , b , c) , x , y , z) → (a , x) , (b , y) , c , z })
  , qinv→isEquiv (λ { ((a , x) , (b , y) , c , z) → (a , b , c) , x , y , z }) (λ _ → refl) (λ _ → refl)

------------------------------------------------------------------------
-- Products of 24 contractible total spaces (with abstract types, so
-- that the families are only written once at a use).

module _ {S0 : Set} {K0 : S0 → Set} {S1 : Set} {K1 : S1 → Set} {S2 : Set} {K2 : S2 → Set} {S3 : Set} {K3 : S3 → Set} {S4 : Set} {K4 : S4 → Set} {S5 : Set} {K5 : S5 → Set} {S6 : Set} {K6 : S6 → Set} {S7 : Set} {K7 : S7 → Set} {S8 : Set} {K8 : S8 → Set} {S9 : Set} {K9 : S9 → Set} {S10 : Set} {K10 : S10 → Set} {S11 : Set} {K11 : S11 → Set} {S12 : Set} {K12 : S12 → Set} {S13 : Set} {K13 : S13 → Set} {S14 : Set} {K14 : S14 → Set} {S15 : Set} {K15 : S15 → Set} {S16 : Set} {K16 : S16 → Set} {S17 : Set} {K17 : S17 → Set} {S18 : Set} {K18 : S18 → Set} {S19 : Set} {K19 : S19 → Set} {S20 : Set} {K20 : S20 → Set} {S21 : Set} {K21 : S21 → Set} {S22 : Set} {K22 : S22 → Set} {S23 : Set} {K23 : S23 → Set} where

  PS23 : Set
  PS23 = S23
  PK23 : PS23 → Set
  PK23 = K23
  PS22 : Set
  PS22 = S22 × PS23
  PK22 : PS22 → Set
  PK22 s = K22 (fst s) × PK23 (snd s)
  PS21 : Set
  PS21 = S21 × PS22
  PK21 : PS21 → Set
  PK21 s = K21 (fst s) × PK22 (snd s)
  PS20 : Set
  PS20 = S20 × PS21
  PK20 : PS20 → Set
  PK20 s = K20 (fst s) × PK21 (snd s)
  PS19 : Set
  PS19 = S19 × PS20
  PK19 : PS19 → Set
  PK19 s = K19 (fst s) × PK20 (snd s)
  PS18 : Set
  PS18 = S18 × PS19
  PK18 : PS18 → Set
  PK18 s = K18 (fst s) × PK19 (snd s)
  PS17 : Set
  PS17 = S17 × PS18
  PK17 : PS17 → Set
  PK17 s = K17 (fst s) × PK18 (snd s)
  PS16 : Set
  PS16 = S16 × PS17
  PK16 : PS16 → Set
  PK16 s = K16 (fst s) × PK17 (snd s)
  PS15 : Set
  PS15 = S15 × PS16
  PK15 : PS15 → Set
  PK15 s = K15 (fst s) × PK16 (snd s)
  PS14 : Set
  PS14 = S14 × PS15
  PK14 : PS14 → Set
  PK14 s = K14 (fst s) × PK15 (snd s)
  PS13 : Set
  PS13 = S13 × PS14
  PK13 : PS13 → Set
  PK13 s = K13 (fst s) × PK14 (snd s)
  PS12 : Set
  PS12 = S12 × PS13
  PK12 : PS12 → Set
  PK12 s = K12 (fst s) × PK13 (snd s)
  PS11 : Set
  PS11 = S11 × PS12
  PK11 : PS11 → Set
  PK11 s = K11 (fst s) × PK12 (snd s)
  PS10 : Set
  PS10 = S10 × PS11
  PK10 : PS10 → Set
  PK10 s = K10 (fst s) × PK11 (snd s)
  PS9 : Set
  PS9 = S9 × PS10
  PK9 : PS9 → Set
  PK9 s = K9 (fst s) × PK10 (snd s)
  PS8 : Set
  PS8 = S8 × PS9
  PK8 : PS8 → Set
  PK8 s = K8 (fst s) × PK9 (snd s)
  PS7 : Set
  PS7 = S7 × PS8
  PK7 : PS7 → Set
  PK7 s = K7 (fst s) × PK8 (snd s)
  PS6 : Set
  PS6 = S6 × PS7
  PK6 : PS6 → Set
  PK6 s = K6 (fst s) × PK7 (snd s)
  PS5 : Set
  PS5 = S5 × PS6
  PK5 : PS5 → Set
  PK5 s = K5 (fst s) × PK6 (snd s)
  PS4 : Set
  PS4 = S4 × PS5
  PK4 : PS4 → Set
  PK4 s = K4 (fst s) × PK5 (snd s)
  PS3 : Set
  PS3 = S3 × PS4
  PK3 : PS3 → Set
  PK3 s = K3 (fst s) × PK4 (snd s)
  PS2 : Set
  PS2 = S2 × PS3
  PK2 : PS2 → Set
  PK2 s = K2 (fst s) × PK3 (snd s)
  PS1 : Set
  PS1 = S1 × PS2
  PK1 : PS1 → Set
  PK1 s = K1 (fst s) × PK2 (snd s)
  PS0 : Set
  PS0 = S0 × PS1
  PK0 : PS0 → Set
  PK0 s = K0 (fst s) × PK1 (snd s)

  contrProd24 : isContr (Σ S0 K0) → isContr (Σ S1 K1) → isContr (Σ S2 K2) → isContr (Σ S3 K3) → isContr (Σ S4 K4) → isContr (Σ S5 K5) → isContr (Σ S6 K6) → isContr (Σ S7 K7) → isContr (Σ S8 K8) → isContr (Σ S9 K9) → isContr (Σ S10 K10) → isContr (Σ S11 K11) → isContr (Σ S12 K12) → isContr (Σ S13 K13) → isContr (Σ S14 K14) → isContr (Σ S15 K15) → isContr (Σ S16 K16) → isContr (Σ S17 K17) → isContr (Σ S18 K18) → isContr (Σ S19 K19) → isContr (Σ S20 K20) → isContr (Σ S21 K21) → isContr (Σ S22 K22) → isContr (Σ S23 K23)
             → isContr (Σ PS0 PK0)
  contrProd24 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 c17 c18 c19 c20 c21 c22 c23 = p0
    where
      p23 : isContr (Σ PS23 PK23)
      p23 = c23
      p22 : isContr (Σ PS22 PK22)
      p22 = contr× {R = K22} {S = PK23} c22 p23
      p21 : isContr (Σ PS21 PK21)
      p21 = contr× {R = K21} {S = PK22} c21 p22
      p20 : isContr (Σ PS20 PK20)
      p20 = contr× {R = K20} {S = PK21} c20 p21
      p19 : isContr (Σ PS19 PK19)
      p19 = contr× {R = K19} {S = PK20} c19 p20
      p18 : isContr (Σ PS18 PK18)
      p18 = contr× {R = K18} {S = PK19} c18 p19
      p17 : isContr (Σ PS17 PK17)
      p17 = contr× {R = K17} {S = PK18} c17 p18
      p16 : isContr (Σ PS16 PK16)
      p16 = contr× {R = K16} {S = PK17} c16 p17
      p15 : isContr (Σ PS15 PK15)
      p15 = contr× {R = K15} {S = PK16} c15 p16
      p14 : isContr (Σ PS14 PK14)
      p14 = contr× {R = K14} {S = PK15} c14 p15
      p13 : isContr (Σ PS13 PK13)
      p13 = contr× {R = K13} {S = PK14} c13 p14
      p12 : isContr (Σ PS12 PK12)
      p12 = contr× {R = K12} {S = PK13} c12 p13
      p11 : isContr (Σ PS11 PK11)
      p11 = contr× {R = K11} {S = PK12} c11 p12
      p10 : isContr (Σ PS10 PK10)
      p10 = contr× {R = K10} {S = PK11} c10 p11
      p9 : isContr (Σ PS9 PK9)
      p9 = contr× {R = K9} {S = PK10} c9 p10
      p8 : isContr (Σ PS8 PK8)
      p8 = contr× {R = K8} {S = PK9} c8 p9
      p7 : isContr (Σ PS7 PK7)
      p7 = contr× {R = K7} {S = PK8} c7 p8
      p6 : isContr (Σ PS6 PK6)
      p6 = contr× {R = K6} {S = PK7} c6 p7
      p5 : isContr (Σ PS5 PK5)
      p5 = contr× {R = K5} {S = PK6} c5 p6
      p4 : isContr (Σ PS4 PK4)
      p4 = contr× {R = K4} {S = PK5} c4 p5
      p3 : isContr (Σ PS3 PK3)
      p3 = contr× {R = K3} {S = PK4} c3 p4
      p2 : isContr (Σ PS2 PK2)
      p2 = contr× {R = K2} {S = PK3} c2 p3
      p1 : isContr (Σ PS1 PK1)
      p1 = contr× {R = K1} {S = PK2} c1 p2
      p0 : isContr (Σ PS0 PK0)
      p0 = contr× {R = K0} {S = PK1} c0 p1
