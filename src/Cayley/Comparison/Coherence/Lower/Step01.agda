{-# OPTIONS --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- By the parametricity axiom, a polymorphic point of a type family is one of
-- the points it was given, transported along a path.
--
-- Loops.Step01.FreeFam.famConst is the case of a small value type V: a
-- polymorphic value does not see the family.  Here the value lies in the
-- family itself, at a fixed base point b₀ : W:
--
--   t : (A : W → Set) (a : Pts A) → A b₀
--
-- (Pts A = (s : S) → A (w s): the points of A over the boundaries of the
-- faces s).  By the collage of A along its points (FreeFam.Col) and PA
-- (Foundations.Parametricity.hProp-const):
--
--   nat      t commutes with fibrewise equivalences of families (by
--            transport along funext ∘ ua, as FreeFam.famPath);
--   famPt    t A a ≡ tr A q (a s), where (s , q) := t Rep rep is t's
--            value at the representable family Rep b = Σ s. w s ≡ b: a
--            polymorphic point is a transported input point, and which
--            one (s) and along which path (q) is read off at Rep;
--   agree    two polymorphic points agree everywhere iff they agree at
--            Rep.
--
-- So a polymorphic per-face datum of a cone (a label with its section,
-- i.e. a point of the next level's family over the face's boundary) is
-- fixed by one computation at the representable family: a face index (a
-- set-level fact) and a path between boundaries (a loop, for PL).
--
-- It uses PA through Loops.Step01 and Foundations.Parametricity.hProp-const.
------------------------------------------------------------------------

module Cayley.Comparison.Coherence.Lower.Step01 where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Parametricity using (hProp-const)
open import Cayley.Comparison.Coherence.Loops.Step01 using (trApp ; module FreeFam)

module FreePt {W S : Set} (w : S → W) (b₀ : W) where

  open FreeFam w using (Pts ; Rep ; rep ; module Col)

  -- transport along the path of families made from a fibrewise equivalence
  trFam : {A B : W → Set} (e : (b : W) → A b ≃ B b) (b : W) (x : A b)
        → tr (λ X → X b) (funext (λ b' → ua (e b'))) x ≡ fst (e b) x
  trFam e b x =
      trApp (funext (λ b' → ua (e b'))) b x
    ∙ ap (λ q → tr (λ X → X) q x) (happly (happly-funext (λ b' → ua (e b'))) b)
    ∙ tr-ua (e b) x

  module _ (t : (A : W → Set) → Pts A → A b₀) where

    natP : {A B : W → Set} (P : A ≡ B) (a : Pts A)
         → t B (λ s → tr (λ X → X (w s)) P (a s)) ≡ tr (λ X → X b₀) P (t A a)
    natP refl a = refl

    nat : {A B : W → Set} (e : (b : W) → A b ≃ B b) (a : Pts A)
        → t B (λ s → fst (e (w s)) (a s)) ≡ fst (e b₀) (t A a)
    nat {A} {B} e a =
        ap (t B) (funext (λ s → sym (trFam e (w s) (a s))))
      ∙ natP (funext (λ b' → ua (e b'))) a
      ∙ trFam e b₀ (t A a)

    famPt : (A : W → Set) (a : Pts A) → t A a ≡ tr A (snd (t Rep rep)) (a (fst (t Rep rep)))
    famPt A a = nat e⊥ (cpt ⊥ₚ) ∙ hProp-const F ⊥ₚ ⊤ₚ ∙ top
      where
        open Col A a

        F : hProp → A b₀
        F p = fst (t (C p) (cpt p))

        X⊤ : C ⊤ₚ b₀
        X⊤ = t (C ⊤ₚ) (cpt ⊤ₚ)

        top : F ⊤ₚ ≡ tr A (snd (t Rep rep)) (a (fst (t Rep rep)))
        top = ap fst (sym (from-to b₀ X⊤) ∙ ap (from⊤ b₀) (sym (nat e⊤ (cpt ⊤ₚ))))

  agree : (t t' : (A : W → Set) → Pts A → A b₀) → t Rep rep ≡ t' Rep rep
        → (A : W → Set) (a : Pts A) → t A a ≡ t' A a
  agree t t' e A a = famPt t A a ∙ ap (λ r → tr A (snd r) (a (fst r))) e ∙ sym (famPt t' A a)
