{-# OPTIONS --without-K #-}

------------------------------------------------------------------------
-- Under the parametricity axiom, a 2-loop at every point of every type,
-- chosen polymorphically, is trivial.
--
-- So the obstruction of LowLevels.FixedObjectsObstruction disappears when
-- the oracles are polymorphic in the type of objects.
--
-- That obstruction uses a global 2-loop θ : (c : Ob) → refl {c} ≡ refl {c}
-- of a *fixed* type of objects.  If the oracles are polymorphic in the type
-- of objects as well, a twist would need such a loop for every type at once:
--
--   θ : (X : Set) (x : X) → refl {x} ≡ refl {x}.
--
-- Under PA every such family is trivial (poly-2-loops-trivial).  The proof
-- is the collage argument that recurs throughout the development, here in
-- its simplest form.  For x : X, let k : ⊤ → X pick out x.  The canonical
-- point of the collage GI k p projects to x for every p, so
--
--   F p := ap (ap fst) (θ (GI k p) (pt p))  :  refl {x} ≡ refl {x}
--
-- is a map from hProp into a small type, hence constant.  At ⊥ₚ the
-- collage is X (by fst), so F ⊥ₚ is θ X x.  At ⊤ₚ it is contractible, so
-- F ⊤ₚ is refl.  So the Ob-polymorphic twisted associators are the
-- standard ones (twist-trivial).
------------------------------------------------------------------------

module Cayley.LowLevels.PolymorphicLoops where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Propositions
open import Cayley.Foundations.Equivalences
open import Cayley.Collage.Base
open import Cayley.Foundations.Parametricity
import Cayley.LowLevels.FixedObjectsObstruction as Obs

Ω² : (X : Set) (x : X) → Set
Ω² X x = _≡_ {A = x ≡ x} refl refl

private
  ap-ap-id : {X : Set} {x : X} (θ : Ω² X x) → ap (ap id) θ ≡ θ
  ap-ap-id θ = sym (∙-unitʳ (ap (ap id) θ)) ∙ sym (nat-htpy ap-id θ) ∙ ap-id θ

  -- Two-paths in a contractible type are trivial.
  contr-Ω² : {X : Set} → isContr X → (x : X) (θ : Ω² X x) → θ ≡ refl
  contr-Ω² c x θ = isProp→isSet (λ p q → isProp→isSet (isContr→isProp c) p q) θ refl

-- A polymorphic family of 2-loops commutes with equivalences.
poly-equiv : (t : (X : Set) (x : X) → Ω² X x) {X Y : Set} (e : X ≃ Y) (x : X)
           → t Y (fst e x) ≡ ap (ap (fst e)) (t X x)
poly-equiv t {X} {Y} e x =
  tr (λ e' → t Y (fst e' x) ≡ ap (ap (fst e')) (t X x))
     (inv-ε (idtoeqv , univalence) e)
     (lemma (ua e))
  where
    lemma : (p : X ≡ Y) → t Y (fst (idtoeqv p) x) ≡ ap (ap (fst (idtoeqv p))) (t X x)
    lemma refl = sym (ap-ap-id (t X x))

-- Polymorphic global 2-loops are trivial.
poly-2-loops-trivial : (t : (X : Set) (x : X) → Ω² X x) (X : Set) (x : X) → t X x ≡ refl
poly-2-loops-trivial t X x =
    poly-equiv t (GI-⊥ k) (pt ⊥ₚ)
  ∙ hProp-const F ⊥ₚ ⊤ₚ
  ∙ ap (ap (ap fst)) (contr-Ω² contr⊤ (pt ⊤ₚ) (t (GI k ⊤ₚ) (pt ⊤ₚ)))
  where
    k : ⊤ → X
    k _ = x

    pt : (p : hProp) → GI k p
    pt p = x , λ _ → tt , refl

    F : hProp → Ω² X x
    F p = ap (ap fst) (t (GI k p) (pt p))

    contr⊤ : isContr (GI k ⊤ₚ)
    contr⊤ = inv (GI-⊤ k) tt , λ w → ap (inv (GI-⊤ k)) (⊤-isProp tt (fst (GI-⊤ k) w)) ∙ inv-η (GI-⊤ k) w

-- Consequently, with oracles polymorphic in the type of objects, the
-- twist of LowLevels.FixedObjectsObstruction is trivial: a polymorphic family of
-- global 2-loops only produces the standard associators.
funext-refl : {A : Set} {B : A → Set} {f : (a : A) → B a} → funext (λ a → refl {x = f a}) ≡ refl {x = f}
funext-refl = inv-η (happly , funext-isEquiv) refl

twist-trivial : (θ : (X : Set) (x : X) → Ω² X x) (Ob : Set)
              → Obs.assocθ Ob (θ Ob) ≡ Obs.assocR Ob
twist-trivial θ Ob = ap (Obs.assocθ Ob) (funext λ c → poly-2-loops-trivial θ Ob c)
                   ∙ funext λ Ob' → funext λ P → funext λ a → funext λ b → funext λ c →
                       funext λ g → funext λ f → funext λ x → funext λ h →
                         ap funext (funext λ y → funext-refl) ∙ funext-refl
