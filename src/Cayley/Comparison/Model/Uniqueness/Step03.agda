{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- Squares of types in which the maps between fibres are equivalences, and a
-- criterion for extending such a square by one more layer.
--
-- These are generic lemmas for the Π-types in Uniqueness.Step05.
--
--   Sq h g u u' H   a square  Q --h--> Q'  over X-indexed bottoms
--                             |u x     |u' x
--                             P x -g x-> P' x,   H : g ∘ u ~ u' ∘ h;
--     Ψ q'          its fibre map fib h q' → Π x. fib (g x) (u' x q'),
--                   (q , p) ↦ λ x → (u x q , H x q ∙ ap (u' x) p);
--     Pb            every Ψ q' is an equivalence;
--     Pb-equiv      Pb and every g x an equivalence ⇒ h an equivalence.
--   Pb-chg, Pb-chgᶠ Pb is kept when g changes by a pointwise path
--                   (with H changed compatibly; for outer paths the
--                   compatibility is outer K).
--   Fstep           for ĥ (q, (c, s)) = (h q, φ q s) with every φ q
--                   an equivalence, the map
--                     fib ĥ (q₁ , s₁) → Σ (fib h q₁) (C ∘ fst),
--                     ((q , (c , s)) , pp) ↦ ((q , ap fst pp) , c)
--                   is an equivalence.
--   Step            one level up: if the square of the lower parts is Pb,
--                   the top layers split into a cone part C (sent by an
--                   equivalence κ to Π x. D x) and a base part (sent to
--                   the target's top layer by fibrewise equivalences φ,
--                   χ), and ap fst of the new homotopy is the old one, then
--                   the square one level up is Pb.  The proof compares
--                   the forward maps only: Π x. R after Ψ̂ is homotopic
--                   to ΠΣ ∘ Σ(Ψ, κ) ∘ R, by ap-∙ and the compatibility.
--   Pb-⊤            the square of unit types is Pb (level zero).
------------------------------------------------------------------------

module Cayley.Comparison.Model.Uniqueness.Step03 where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences using (Π-fib ; Σ-fib ; pre∙ ; pre∙-β ; apE ; ap-∙)
open import Cayley.Foundations.IteratedIdentity using (contr-≃)
open import Cayley.Comparison.DependentSide.Tower using (_≡ᶠ_ ; reflᶠ ; apᶠ)
open import Cayley.Comparison.Model.OuterTransport using (_∙ᶠ_)
open import Cayley.Comparison.Model.Uniqueness.Statement using (inn)
open import Cayley.Comparison.Model.Uniqueness.Step01 using (isEquiv-htpy)
open import Cayley.Comparison.Model.Uniqueness.Step02 using (equiv-∘ ; equiv-cancelˡ ; Σ-equiv)

------------------------------------------------------------------------
-- Outer paths seen inside (outer K).

inn-irr : {ℓ : Level} {A : Set ℓ} {x y : A} (p q : x ≡ᶠ y) → inn p ≡ inn q
inn-irr reflᶠ reflᶠ = refl

inn-∙ : {ℓ : Level} {A : Set ℓ} {x y z : A} (p : x ≡ᶠ y) (q : y ≡ᶠ z) → inn (p ∙ᶠ q) ≡ inn p ∙ inn q
inn-∙ reflᶠ q = refl

ap-inn : {A B : Set} (f : A → B) {x y : A} (p : x ≡ᶠ y) → ap f (inn p) ≡ inn (apᶠ f p)
ap-inn f reflᶠ = refl

------------------------------------------------------------------------
-- Plain lemmas.

∙-assoc : {A : Set} {x y z w : A} (p : x ≡ y) (q : y ≡ z) (r : z ≡ w) → (p ∙ q) ∙ r ≡ p ∙ (q ∙ r)
∙-assoc refl q r = refl

singl-contr' : {B : Set} (b : B) → isContr (Σ B (λ y → y ≡ b))
singl-contr' b = (b , refl) , λ { (y , refl) → refl }

Π-isContr : {X : Set} {B : X → Set} → ((x : X) → isContr (B x)) → isContr ((x : X) → B x)
Π-isContr c = (λ x → fst (c x)) , λ f → funext (λ x → snd (c x) (f x))

contr-equiv : {A B : Set} (f : A → B) → isContr A → isContr B → isEquiv f
contr-equiv f (a , ha) cB = qinv→isEquiv (λ _ → a) ha (λ b → isContr→isProp cB _ _)

equiv-fib-contr : {A B : Set} (f : A → B) → isEquiv f → (b : B) → isContr (fib f b)
equiv-fib-contr f ef b =
  contr-≃ (Σ-fib (λ a → apE (≃-sym (f , ef)) ● pre∙ (sym (inv-η (f , ef) a)))) (singl-contr' (inv (f , ef) b))

contr-fib→isEquiv : {A B : Set} (f : A → B) → ((b : B) → isContr (fib f b)) → isEquiv f
contr-fib→isEquiv f c =
  qinv→isEquiv (λ b → fst (fst (c b))) (λ a → ap fst (snd (c (f a)) (a , refl))) (λ b → snd (fst (c b)))

------------------------------------------------------------------------
-- Squares and their fibre maps.

module Sq {X Q Q' : Set} {P P' : X → Set} (h : Q → Q') (g : (x : X) → P x → P' x)
          (u : (x : X) → Q → P x) (u' : (x : X) → Q' → P' x)
          (H : (x : X) (q : Q) → g x (u x q) ≡ u' x (h q)) where

  Ψ : (q' : Q') → fib h q' → (x : X) → fib (g x) (u' x q')
  Ψ q' (q , p) x = u x q , H x q ∙ ap (u' x) p

  Pb : Set
  Pb = (q' : Q') → isEquiv (Ψ q')

  Pb-equiv : Pb → ((x : X) → isEquiv (g x)) → isEquiv h
  Pb-equiv pb eg =
    contr-fib→isEquiv h (λ q' → contr-≃ (Ψ q' , pb q') (Π-isContr (λ x → equiv-fib-contr (g x) (eg x) (u' x q'))))

Pb-chg : {X Q Q' : Set} {P P' : X → Set} (h : Q → Q') (g g' : (x : X) → P x → P' x)
         (u : (x : X) → Q → P x) (u' : (x : X) → Q' → P' x)
         (H : (x : X) (q : Q) → g x (u x q) ≡ u' x (h q)) (H' : (x : X) (q : Q) → g' x (u x q) ≡ u' x (h q))
         (ε : (x : X) (b : P x) → g' x b ≡ g x b) → ((x : X) (q : Q) → H' x q ≡ ε x (u x q) ∙ H x q)
       → Sq.Pb h g u u' H → Sq.Pb h g' u u' H'
Pb-chg {X} {Q} {Q'} {P} {P'} h g g' u u' H H' ε cp pb q' =
  isEquiv-htpy (Sq.Ψ h g' u u' H' q') (λ z → ζ (Sq.Ψ h g u u' H q' z)) ht
               (equiv-∘ (Sq.Ψ h g u u' H q') ζ (pb q') eζ)
  where
    ζ : ((x : X) → fib (g x) (u' x q')) → (x : X) → fib (g' x) (u' x q')
    ζ F x = fst (F x) , fst (pre∙ (ε x (fst (F x)))) (snd (F x))
    eζ : isEquiv ζ
    eζ = snd (Π-fib (λ x → Σ-fib (λ b → pre∙ (ε x b))))
    ht : (z : fib h q') → Sq.Ψ h g' u u' H' q' z ≡ ζ (Sq.Ψ h g u u' H q' z)
    ht (q , p) = funext (λ x → ap (λ r → u x q , r)
                   (  ap (λ r → r ∙ ap (u' x) p) (cp x q)
                    ∙ ∙-assoc (ε x (u x q)) (H x q) (ap (u' x) p)
                    ∙ sym (pre∙-β (ε x (u x q)) (H x q ∙ ap (u' x) p))))

Pb-chgᶠ : {X Q Q' : Set} {P P' : X → Set} (h : Q → Q') (g g' : (x : X) → P x → P' x)
          (u : (x : X) → Q → P x) (u' : (x : X) → Q' → P' x)
          (H : (x : X) (q : Q) → g x (u x q) ≡ᶠ u' x (h q)) (H' : (x : X) (q : Q) → g' x (u x q) ≡ᶠ u' x (h q))
          (ε : (x : X) (b : P x) → g' x b ≡ᶠ g x b)
        → Sq.Pb h g u u' (λ x q → inn (H x q)) → Sq.Pb h g' u u' (λ x q → inn (H' x q))
Pb-chgᶠ h g g' u u' H H' ε =
  Pb-chg h g g' u u' _ _ (λ x b → inn (ε x b))
         (λ x q → inn-irr (H' x q) (ε x (u x q) ∙ᶠ H x q) ∙ inn-∙ (ε x (u x q)) (H x q))

------------------------------------------------------------------------
-- R1: the fibre step.

module Fstep {Q Q₁ : Set} {C S : Q → Set} {S₁ : Q₁ → Set}
             (h : Q → Q₁) (φ : (q : Q) → S q → S₁ (h q)) (eφ : (q : Q) → isEquiv (φ q)) where

  ĥ : Σ Q (λ q → C q × S q) → Σ Q₁ S₁
  ĥ z = h (fst z) , φ (fst z) (snd (snd z))

  R : (w : Σ Q₁ S₁) → fib ĥ w → Σ (fib h (fst w)) (λ y → C (fst y))
  R w (z , pp) = (fst z , ap fst pp) , fst (snd z)

  private
    pr : (q : Q) → S₁ (h q) → Σ Q₁ S₁
    pr q v = h q , v

    back : (q : Q) (c : C q) {q₁ : Q₁} (p : h q ≡ q₁) (s₁ : S₁ q₁) → fib ĥ (q₁ , s₁)
    back q c refl s₁ = (q , (c , fst (fst (equiv-fib-contr (φ q) (eφ q) s₁))))
                     , ap (pr q) (snd (fst (equiv-fib-contr (φ q) (eφ q) s₁)))

    lem : {q : Q} {a b : S₁ (h q)} (r : a ≡ b) → ap fst (ap (pr q) r) ≡ refl
    lem refl = refl

    Rb : (q : Q) (c : C q) {q₁ : Q₁} (p : h q ≡ q₁) (s₁ : S₁ q₁) → R (q₁ , s₁) (back q c p s₁) ≡ ((q , p) , c)
    Rb q c refl s₁ = ap (λ r → (q , r) , c) (lem (snd (fst (equiv-fib-contr (φ q) (eφ q) s₁))))

    bR : (z : Σ Q (λ q → C q × S q)) {w : Σ Q₁ S₁} (pp : ĥ z ≡ w)
       → back (fst z) (fst (snd z)) (ap fst pp) (snd w) ≡ (z , pp)
    bR z refl =
      ap (λ t → (fst z , (fst (snd z) , fst t)) , ap (pr (fst z)) (snd t))
         (snd (equiv-fib-contr (φ (fst z)) (eφ (fst z)) (φ (fst z) (snd (snd z)))) (snd (snd z) , refl))

  R-equiv : (w : Σ Q₁ S₁) → isEquiv (R w)
  R-equiv w = qinv→isEquiv (λ y → back (fst (fst y)) (snd y) (snd (fst y)) (snd w))
                           (λ y → bR (fst y) (snd y))
                           (λ y → Rb (fst (fst y)) (snd y) (snd (fst y)) (snd w))

------------------------------------------------------------------------
-- One level up.

module Step {X Q Q₁ : Set} {P P₁ : X → Set}
            (h : Q → Q₁) (g : (x : X) → P x → P₁ x) (u : (x : X) → Q → P x) (u₁ : (x : X) → Q₁ → P₁ x)
            (H : (x : X) (q : Q) → g x (u x q) ≡ u₁ x (h q))
            {C S : Q → Set} {S₁ : Q₁ → Set} {D T : (x : X) → P x → Set} {T₁ : (x : X) → P₁ x → Set}
            (φ : (q : Q) → S q → S₁ (h q)) (eφ : (q : Q) → isEquiv (φ q))
            (χ : (x : X) (p : P x) → T x p → T₁ x (g x p)) (eχ : (x : X) (p : P x) → isEquiv (χ x p))
            (κ : (q : Q) → C q → (x : X) → D x (u x q)) (eκ : (q : Q) → isEquiv (κ q))
            (ρ : (x : X) (q : Q) → C q → S q → T x (u x q)) (ρ₁ : (x : X) (q₁ : Q₁) → S₁ q₁ → T₁ x (u₁ x q₁)) where

  ĥ : Σ Q (λ q → C q × S q) → Σ Q₁ S₁
  ĥ z = h (fst z) , φ (fst z) (snd (snd z))

  ĝ : (x : X) → Σ (P x) (λ p → D x p × T x p) → Σ (P₁ x) (T₁ x)
  ĝ x y = g x (fst y) , χ x (fst y) (snd (snd y))

  û : (x : X) → Σ Q (λ q → C q × S q) → Σ (P x) (λ p → D x p × T x p)
  û x z = u x (fst z) , (κ (fst z) (fst (snd z)) x , ρ x (fst z) (fst (snd z)) (snd (snd z)))

  û₁ : (x : X) → Σ Q₁ S₁ → Σ (P₁ x) (T₁ x)
  û₁ x w = u₁ x (fst w) , ρ₁ x (fst w) (snd w)

  module _ (Ĥ : (x : X) (z : Σ Q (λ q → C q × S q)) → ĝ x (û x z) ≡ û₁ x (ĥ z))
           (cp : (x : X) (z : Σ Q (λ q → C q × S q)) → ap fst (Ĥ x z) ≡ H x (fst z)) where

    step : Sq.Pb h g u u₁ H → Sq.Pb ĥ ĝ û û₁ Ĥ
    step pb w = equiv-cancelˡ (Sq.Ψ ĥ ĝ û û₁ Ĥ w) RB eRB (isEquiv-htpy _ RHS ht eRHS)
      where
        RΠ : fib ĥ w → Σ (fib h (fst w)) (λ y → C (fst y))
        RΠ = Fstep.R {C = C} h φ eφ w
        RBx : (x : X) → fib (ĝ x) (û₁ x w) → Σ (fib (g x) (u₁ x (fst w))) (λ y → D x (fst y))
        RBx x = Fstep.R {C = D x} (g x) (χ x) (eχ x) (û₁ x w)
        RB : ((x : X) → fib (ĝ x) (û₁ x w)) → (x : X) → Σ (fib (g x) (u₁ x (fst w))) (λ y → D x (fst y))
        RB F x = RBx x (F x)
        eRB : isEquiv RB
        eRB = snd (Π-fib (λ x → RBx x , Fstep.R-equiv {C = D x} (g x) (χ x) (eχ x) (û₁ x w)))
        ΣΨ : Σ (fib h (fst w)) (λ y → C (fst y))
           → Σ ((x : X) → fib (g x) (u₁ x (fst w))) (λ F → (x : X) → D x (fst (F x)))
        ΣΨ y = Sq.Ψ h g u u₁ H (fst w) (fst y) , κ (fst (fst y)) (snd y)
        ΠΣ : Σ ((x : X) → fib (g x) (u₁ x (fst w))) (λ F → (x : X) → D x (fst (F x)))
           → (x : X) → Σ (fib (g x) (u₁ x (fst w))) (λ y → D x (fst y))
        ΠΣ y x = fst y x , snd y x
        eΠΣ : isEquiv ΠΣ
        eΠΣ = qinv→isEquiv (λ F → (λ x → fst (F x)) , (λ x → snd (F x))) (λ _ → refl) (λ _ → refl)
        RHS : fib ĥ w → (x : X) → Σ (fib (g x) (u₁ x (fst w))) (λ y → D x (fst y))
        RHS z = ΠΣ (ΣΨ (RΠ z))
        eRHS : isEquiv RHS
        eRHS = equiv-∘ RΠ (λ y → ΠΣ (ΣΨ y)) (Fstep.R-equiv {C = C} h φ eφ w)
                 (equiv-∘ ΣΨ ΠΣ (Σ-equiv {B' = λ F → (x : X) → D x (fst (F x))} (Sq.Ψ h g u u₁ H (fst w))
                                          (λ y c → κ (fst y) c) (pb (fst w)) (λ y → eκ (fst y)))
                          eΠΣ)
        apû₁ : (x : X) {a b : Σ Q₁ S₁} (r : a ≡ b) → ap fst (ap (û₁ x) r) ≡ ap (u₁ x) (ap fst r)
        apû₁ x refl = refl
        ht : (z : fib ĥ w) → RB (Sq.Ψ ĥ ĝ û û₁ Ĥ w z) ≡ RHS z
        ht (z , pp) =
          funext (λ x → ap (λ r → (u x (fst z) , r) , κ (fst z) (fst (snd z)) x)
                           (  ap-∙ fst (Ĥ x z) (ap (û₁ x) pp)
                            ∙ ap (λ r → r ∙ ap fst (ap (û₁ x) pp)) (cp x z)
                            ∙ ap (λ r → H x (fst z) ∙ r) (apû₁ x pp)))

------------------------------------------------------------------------
-- Level zero: the square of unit types.

Pb-⊤ : {X : Set} (h : ⊤ → ⊤) (g : X → ⊤ → ⊤) (u : X → ⊤ → ⊤) (u' : X → ⊤ → ⊤)
       (H : (x : X) (q : ⊤) → g x (u x q) ≡ u' x (h q)) → Sq.Pb h g u u' H
Pb-⊤ h g u u' H q' = contr-equiv _ (singl-contr' q') (Π-isContr (λ x → singl-contr' (u' x q')))
