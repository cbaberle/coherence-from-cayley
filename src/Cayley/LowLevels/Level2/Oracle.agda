{-# OPTIONS --without-K #-}

------------------------------------------------------------------------
-- There is only one oracle at level 1: every associator of function
-- composition that is polymorphic in all of the types involved is trivial.
--
-- This is the first instance of the uniqueness of the canonical towers
-- (Recursion.TowerUniqueness), with a direct proof.
--
-- An oracle is polymorphic in the type of objects as well:
--
--   PolyOracle₁ := (Ob : Set) → Oracle stage₀   (over that Ob)
--               ≃ (Ob Ob' : Set) (P : Ob → Ob' → Set) → Assoc (famcomp P),
--
-- a polymorphic family of loops at g ∘ f ∘ h in every family graph.  We
-- prove that every such family is refl (poly-assoc-trivial), so that
-- PolyOracle₁ is contractible (PolyOracle₁-contr).  If the type of objects
-- were fixed, this would be false in general
-- (LowLevels.FixedObjectsObstruction).
--
-- The proof is a free-instance argument.  Each step moves the family t
-- along one map of the data, by the collage argument: the value at p : hProp
-- lies in a small type that does not depend on p, so it is constant by PA,
-- and at the two ends it is t at the source and at the target.
--
--   lemC  objects:     t at (Ob, P, x, a, b, c) is t at (Four, P ∘ pick),
--                      along pick : Four → Ob;
--   lemD  parameters:  t at (Ob', P) evaluated at y is t at (⊤, P(−, y)),
--                      along y : ⊤ → Ob';
--   lemE  fibres:      t at four types Q with maps h, f, g and a point u is
--                      refl, along the maps ⊤ → Q i picking out u, h u,
--                      f h u, g f h u.  At ⊤ₚ the collage is contractible.
--
-- The ⊥-ends are equivalences of the data that are the identity on the
-- relevant components (lemA, lemB, lemF), by univalence induction.  No
-- naturality theorem has to be assumed: the hom operator's collages and
-- PA supply it in each case.
------------------------------------------------------------------------

module Cayley.LowLevels.Level2.Oracle where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Propositions
open import Cayley.Foundations.Equivalences
open import Cayley.Collage.Base
open import Cayley.Foundations.Parametricity
import Cayley.Recursion.Step as R
import Cayley.LowLevels.Level1 as L1

------------------------------------------------------------------------
-- Family graphs and their associators, for every type of objects.

FamG : {Ob Ob' : Set} (P : Ob → Ob' → Set) → Ob → Ob → Set
FamG P a b = (y : _) → P a y → P b y

AssocF : (Ob Ob' : Set) (P : Ob → Ob' → Set) → Set
AssocF Ob Ob' P = (a b c : Ob) (g : FamG P b c) (f : FamG P a b) (x : Ob) (h : FamG P x a)
                → _≡_ {A = FamG P x c} (λ y u → g y (f y (h y u))) (λ y u → g y (f y (h y u)))

-- This is the associator type of family composition, judgmentally.
AssocF-is : (Ob Ob' : Set) (P : Ob → Ob' → Set)
          → AssocF Ob Ob' P ≡ L1.Assoc Ob {R.Fam Ob P} (R.famcomp Ob P)
AssocF-is Ob Ob' P = refl

PolyAssoc : Set₁
PolyAssoc = (Ob Ob' : Set) (P : Ob → Ob' → Set) → AssocF Ob Ob' P

ev : {Ob' : Set} {Px Pc : Ob' → Set} {φ : (y : Ob') → Px y → Pc y}
   → φ ≡ φ → (y : Ob') (u : Px y) → φ y u ≡ φ y u
ev L y u = happly (happly L y) u

------------------------------------------------------------------------
-- Generic tools.

-- Induction on equivalences (univalence).
≃-ind : {ℓ : Level} {X : Set} (Q : (Y : Set) → X ≃ Y → Set ℓ) → Q X ≃-refl
      → {Y : Set} (e : X ≃ Y) → Q Y e
≃-ind {X = X} Q q {Y} e = tr (Q Y) (inv-ε (idtoeqv , univalence) e) (J' Y (ua e))
  where
    J' : (Y : Set) (p : X ≡ Y) → Q Y (idtoeqv p)
    J' .X refl = q

-- Induction on homotopies (function extensionality).
htpy-ind : {ℓ : Level} {A B : Set} {g' : A → B}
           (S : (g : A → B) → ((y : A) → g' y ≡ g y) → Set ℓ) → S g' (λ _ → refl)
         → (g : A → B) (H : (y : A) → g' y ≡ g y) → S g H
htpy-ind {A = A} {B} {g'} S s g H = tr (S g) (happly-funext H) (J' g (funext H))
  where
    J' : (g : A → B) (π : g' ≡ g) → S g (happly π)
    J' .g' refl = s

-- A loop whose pointwise values are refl is refl.
loop-from-happly : {A : Set} {B : A → Set} {f : (a : A) → B a} (L : f ≡ f)
                 → ((a : A) → happly L a ≡ refl) → L ≡ refl
loop-from-happly L H = sym (inv-η happlyE L) ∙ ap funext (funext H) ∙ inv-η happlyE refl

-- Loops in a contractible type are refl.
contr-loop : {X : Set} → isContr X → {x : X} (q : x ≡ x) → q ≡ refl
contr-loop c q = isProp→isSet (isContr→isProp c) q refl

GI⊤-contr : {Y : Set} (k : ⊤ → Y) → isContr (GI k ⊤ₚ)
GI⊤-contr k = inv (GI-⊤ k) tt , λ w → ap (inv (GI-⊤ k)) (⊤-isProp tt (fst (GI-⊤ k) w)) ∙ inv-η (GI-⊤ k) w

data Four : Set where
  oX oA oB oC : Four

pick : {Ob : Set} (x a b c : Ob) → Four → Ob
pick x a b c oX = x
pick x a b c oA = a
pick x a b c oB = b
pick x a b c oC = c

------------------------------------------------------------------------
-- The argument, for a fixed polymorphic family t.

module _ (t : PolyAssoc) where

  -- Pulling the data back along an equivalence of objects.
  lemA : {Ob₁ Ob Ob' : Set} (e : Ob₁ ≃ Ob) (P : Ob → Ob' → Set) (a b c : Ob₁)
         (g : FamG P (fst e b) (fst e c)) (f : FamG P (fst e a) (fst e b)) (x : Ob₁)
         (h : FamG P (fst e x) (fst e a))
       → t Ob₁ Ob' (λ o w → P (fst e o) w) a b c g f x h
       ≡ t Ob Ob' P (fst e a) (fst e b) (fst e c) g f (fst e x) h
  lemA {Ob₁} {Ob' = Ob'} e =
    ≃-ind (λ Y e' → (P : Y → Ob' → Set) (a b c : Ob₁)
                    (g : FamG P (fst e' b) (fst e' c)) (f : FamG P (fst e' a) (fst e' b)) (x : Ob₁)
                    (h : FamG P (fst e' x) (fst e' a))
                  → t Ob₁ Ob' (λ o w → P (fst e' o) w) a b c g f x h
                  ≡ t Y Ob' P (fst e' a) (fst e' b) (fst e' c) g f (fst e' x) h)
          (λ P a b c g f x h → refl) e

  -- Pulling the data back along an equivalence of parameters.
  lemB : {Ob Ob'₁ Ob' : Set} (e : Ob'₁ ≃ Ob') (P : Ob → Ob' → Set) (a b c : Ob)
         (g : FamG P b c) (f : FamG P a b) (x : Ob) (h : FamG P x a)
         (w₁ : Ob'₁) (u : P x (fst e w₁))
       → ev (t Ob Ob'₁ (λ o w → P o (fst e w)) a b c
               (λ w → g (fst e w)) (λ w → f (fst e w)) x (λ w → h (fst e w))) w₁ u
       ≡ ev (t Ob Ob' P a b c g f x h) (fst e w₁) u
  lemB {Ob} {Ob'₁} e =
    ≃-ind (λ Y e' → (P : Ob → Y → Set) (a b c : Ob)
                    (g : FamG P b c) (f : FamG P a b) (x : Ob) (h : FamG P x a)
                    (w₁ : Ob'₁) (u : P x (fst e' w₁))
                  → ev (t Ob Ob'₁ (λ o w → P o (fst e' w)) a b c
                          (λ w → g (fst e' w)) (λ w → f (fst e' w)) x (λ w → h (fst e' w))) w₁ u
                  ≡ ev (t Ob Y P a b c g f x h) (fst e' w₁) u)
          (λ P a b c g f x h w₁ u → refl) e

  -- Step 1: from any type of objects to Four.
  lemC : (Ob Ob' : Set) (P : Ob → Ob' → Set) (a b c : Ob) (g : FamG P b c) (f : FamG P a b)
         (x : Ob) (h : FamG P x a)
       → t Ob Ob' P a b c g f x h ≡ t Four Ob' (λ i w → P (pick x a b c i) w) oA oB oC g f oX h
  lemC Ob Ob' P a b c g f x h =
      sym (lemA (GI-⊥ φ) P (cp ⊥ₚ oA) (cp ⊥ₚ oB) (cp ⊥ₚ oC) g f (cp ⊥ₚ oX) h)
    ∙ hProp-const F ⊥ₚ ⊤ₚ
    ∙ sym (lemA (≃-sym (GI-⊤ φ)) (λ o w → P (fst o) w) oA oB oC g f oX h)
    where
      φ = pick x a b c

      cp : (p : hProp) (i : Four) → GI φ p
      cp p i = φ i , λ _ → i , refl

      F : hProp → _≡_ {A = FamG P x c} (λ y u → g y (f y (h y u))) (λ y u → g y (f y (h y u)))
      F p = t (GI φ p) Ob' (λ o w → P (fst o) w) (cp p oA) (cp p oB) (cp p oC) g f (cp p oX) h

  -- Step 0: from any type of parameters to ⊤, pointwise.
  lemD : (Ob Ob' : Set) (Q : Ob → Ob' → Set) (a b c : Ob) (g : FamG Q b c) (f : FamG Q a b)
         (x : Ob) (h : FamG Q x a) (y : Ob') (u : Q x y)
       → ev (t Ob Ob' Q a b c g f x h) y u
       ≡ ev (t Ob ⊤ (λ o _ → Q o y) a b c (λ _ → g y) (λ _ → f y) x (λ _ → h y)) tt u
  lemD Ob Ob' Q a b c g f x h y u =
      sym (lemB (GI-⊥ r) Q a b c g f x h (cpt ⊥ₚ) u)
    ∙ hProp-const G ⊥ₚ ⊤ₚ
    ∙ sym (lemB (≃-sym (GI-⊤ r)) (λ o w → Q o (fst w)) a b c
                (λ w → g (fst w)) (λ w → f (fst w)) x (λ w → h (fst w)) tt u)
    where
      r : ⊤ → Ob'
      r _ = y

      cpt : (p : hProp) → GI r p
      cpt p = y , λ _ → tt , refl

      G : hProp → g y (f y (h y u)) ≡ g y (f y (h y u))
      G p = ev (t Ob (GI r p) (λ o w → Q o (fst w)) a b c
                  (λ w → g (fst w)) (λ w → f (fst w)) x (λ w → h (fst w))) (cpt p) u

  -- Equivalences of the fibres that commute with the operations up to
  -- homotopy (the ⊥-end of step 2).
  lemF : {Ob : Set} (Q' Q : Ob → ⊤ → Set) (e : (o : Ob) (w : ⊤) → Q' o w ≃ Q o w)
         (a b c x : Ob)
         (g' : Q' b tt → Q' c tt) (f' : Q' a tt → Q' b tt) (h' : Q' x tt → Q' a tt)
         (g : Q b tt → Q c tt) (f : Q a tt → Q b tt) (h : Q x tt → Q a tt)
         (Hg : (y : Q' b tt) → fst (e c tt) (g' y) ≡ g (fst (e b tt) y))
         (Hf : (y : Q' a tt) → fst (e b tt) (f' y) ≡ f (fst (e a tt) y))
         (Hh : (y : Q' x tt) → fst (e a tt) (h' y) ≡ h (fst (e x tt) y))
         (q : Q' x tt)
       → ap (fst (e c tt)) (ev (t Ob ⊤ Q' a b c (λ _ → g') (λ _ → f') x (λ _ → h')) tt q)
         ∙ (Hg (f' (h' q)) ∙ ap g (Hf (h' q) ∙ ap f (Hh q)))
       ≡ (Hg (f' (h' q)) ∙ ap g (Hf (h' q) ∙ ap f (Hh q)))
         ∙ ev (t Ob ⊤ Q a b c (λ _ → g) (λ _ → f) x (λ _ → h)) tt (fst (e x tt) q)
  lemF {Ob} Q' Q e a b c x g' f' h' g f h Hg Hf Hh q =
    tr (λ e' → Stmt e') (inv-ε famE e) (byPath Q' (inv famE e)) g' f' h' g f h Hg Hf Hh q
    where
      famE : {Q' : Ob → ⊤ → Set} → (Q' ≡ Q) ≃ ((o : Ob) (w : ⊤) → Q' o w ≃ Q o w)
      famE = happly₂E ● Π-fib (λ o → Π-fib (λ w → idtoeqv , univalence))

      Stmt : {Q' : Ob → ⊤ → Set} → ((o : Ob) (w : ⊤) → Q' o w ≃ Q o w) → Set
      Stmt {Q'} e' =
        (g' : Q' b tt → Q' c tt) (f' : Q' a tt → Q' b tt) (h' : Q' x tt → Q' a tt)
        (g : Q b tt → Q c tt) (f : Q a tt → Q b tt) (h : Q x tt → Q a tt)
        (Hg : (y : Q' b tt) → fst (e' c tt) (g' y) ≡ g (fst (e' b tt) y))
        (Hf : (y : Q' a tt) → fst (e' b tt) (f' y) ≡ f (fst (e' a tt) y))
        (Hh : (y : Q' x tt) → fst (e' a tt) (h' y) ≡ h (fst (e' x tt) y))
        (q : Q' x tt)
        → ap (fst (e' c tt)) (ev (t Ob ⊤ Q' a b c (λ _ → g') (λ _ → f') x (λ _ → h')) tt q)
          ∙ (Hg (f' (h' q)) ∙ ap g (Hf (h' q) ∙ ap f (Hh q)))
        ≡ (Hg (f' (h' q)) ∙ ap g (Hf (h' q) ∙ ap f (Hh q)))
          ∙ ev (t Ob ⊤ Q a b c (λ _ → g) (λ _ → f) x (λ _ → h)) tt (fst (e' x tt) q)

      -- With the identity equivalences, induct on the three homotopies.
      byPath : (Q' : Ob → ⊤ → Set) (π : Q' ≡ Q) → Stmt (fst famE π)
      byPath .Q refl g' f' h' g f h Hg Hf Hh q =
        htpy-ind (λ g Hg → Body g Hg f Hf h Hh)
          (htpy-ind (λ f Hf → Body g' (λ _ → refl) f Hf h Hh)
            (htpy-ind (λ h Hh → Body g' (λ _ → refl) f' (λ _ → refl) h Hh)
               (∙-unitʳ (ap id X) ∙ ap-id X) h Hh)
            f Hf)
          g Hg
        where
          X = ev (t Ob ⊤ Q a b c (λ _ → g') (λ _ → f') x (λ _ → h')) tt q

          Body : (g : Q b tt → Q c tt) (Hg : (y : Q b tt) → g' y ≡ g y)
                 (f : Q a tt → Q b tt) (Hf : (y : Q a tt) → f' y ≡ f y)
                 (h : Q x tt → Q a tt) (Hh : (y : Q x tt) → h' y ≡ h y) → Set
          Body g Hg f Hf h Hh =
              ap id X ∙ (Hg (f' (h' q)) ∙ ap g (Hf (h' q) ∙ ap f (Hh q)))
            ≡ (Hg (f' (h' q)) ∙ ap g (Hf (h' q) ∙ ap f (Hh q)))
              ∙ ev (t Ob ⊤ Q a b c (λ _ → g) (λ _ → f) x (λ _ → h)) tt q

  -- Step 2: at four types, the family is trivial (free instance).
  lemE : (Q : Four → ⊤ → Set) (g₀ : Q oB tt → Q oC tt) (f₀ : Q oA tt → Q oB tt)
         (h₀ : Q oX tt → Q oA tt) (u : Q oX tt)
       → ev (t Four ⊤ Q oA oB oC (λ _ → g₀) (λ _ → f₀) oX (λ _ → h₀)) tt u ≡ refl
  lemE Q g₀ f₀ h₀ u =
      sym (lemF (Qp ⊥ₚ) Q (λ o w → GI-⊥ (k o)) oA oB oC oX
                (gp ⊥ₚ) (fp ⊥ₚ) (hp ⊥ₚ) g₀ f₀ h₀ (λ _ → refl) (λ _ → refl) (λ _ → refl) (pt ⊥ₚ))
    ∙ ∙-unitʳ (Φ ⊥ₚ)
    ∙ hProp-const Φ ⊥ₚ ⊤ₚ
    ∙ ap (ap fst) (contr-loop (GI⊤-contr (k oC)) (ev (Lp ⊤ₚ) tt (pt ⊤ₚ)))
    where
      k : (i : Four) → ⊤ → Q i tt
      k oX _ = u
      k oA _ = h₀ u
      k oB _ = f₀ (h₀ u)
      k oC _ = g₀ (f₀ (h₀ u))

      Qp : hProp → Four → ⊤ → Set
      Qp p i _ = GI (k i) p

      gp : (p : hProp) → Qp p oB tt → Qp p oC tt
      gp p (y , v) = g₀ y , λ π → fst (v π) , ap g₀ (snd (v π))

      fp : (p : hProp) → Qp p oA tt → Qp p oB tt
      fp p (y , v) = f₀ y , λ π → fst (v π) , ap f₀ (snd (v π))

      hp : (p : hProp) → Qp p oX tt → Qp p oA tt
      hp p (y , v) = h₀ y , λ π → fst (v π) , ap h₀ (snd (v π))

      pt : (p : hProp) → Qp p oX tt
      pt p = u , λ _ → tt , refl

      Lp : (p : hProp) → _
      Lp p = t Four ⊤ (Qp p) oA oB oC (λ _ → gp p) (λ _ → fp p) oX (λ _ → hp p)

      Φ : hProp → g₀ (f₀ (h₀ u)) ≡ g₀ (f₀ (h₀ u))
      Φ p = ap fst (ev (Lp p) tt (pt p))

  -- The theorem.
  poly-assoc-trivial : (Ob Ob' : Set) (P : Ob → Ob' → Set) (a b c : Ob) (g : FamG P b c)
                       (f : FamG P a b) (x : Ob) (h : FamG P x a)
                     → t Ob Ob' P a b c g f x h ≡ refl
  poly-assoc-trivial Ob Ob' P a b c g f x h =
    loop-from-happly (t Ob Ob' P a b c g f x h) λ y →
      loop-from-happly (happly (t Ob Ob' P a b c g f x h) y) λ u →
          ap (λ L → ev L y u) (lemC Ob Ob' P a b c g f x h)
        ∙ lemD Four Ob' (λ i w → P (pick x a b c i) w) oA oB oC g f oX h y u
        ∙ lemE (λ i _ → P (pick x a b c i) y) (g y) (f y) (h y) u

------------------------------------------------------------------------
-- The level-1 instance of Ax∞ in form (B).

PolyAssoc-contr : isContr PolyAssoc
PolyAssoc-contr = (λ Ob Ob' P a b c g f x h → refl)
                , λ t → funext λ Ob → funext λ Ob' → funext λ P → funext λ a → funext λ b →
                        funext λ c → funext λ g → funext λ f → funext λ x → funext λ h →
                          sym (poly-assoc-trivial t Ob Ob' P a b c g f x h)

-- Level-1 oracles, polymorphic in the type of objects.
PolyOracle₁ : Set₁
PolyOracle₁ = (Ob : Set) → R.Oracle Ob (R.stage₀ Ob)

PolyOracle₁≃ : PolyOracle₁ ≃ PolyAssoc
PolyOracle₁≃ = Π-fib λ Ob → Π-fib λ Ob' → Π-fib λ P → L1.Top₀≃Assoc Ob (R.famcomp Ob P)

PolyOracle₁-contr : isContr PolyOracle₁
PolyOracle₁-contr =
    inv PolyOracle₁≃ (fst PolyAssoc-contr)
  , λ o → ap (inv PolyOracle₁≃) (snd PolyAssoc-contr (fst PolyOracle₁≃ o)) ∙ inv-η PolyOracle₁≃ o
