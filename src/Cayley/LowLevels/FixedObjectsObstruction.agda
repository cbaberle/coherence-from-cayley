{-# OPTIONS --without-K #-}

------------------------------------------------------------------------
-- If oracles were not polymorphic in the type of objects, the uniqueness of
-- the first canonical oracle would force every global 2-loop of the type of
-- objects to be trivial.
--
-- Form (A) of Ax∞ takes the oracles at a fixed type of objects Ob; form (B),
-- the one used in the development (Recursion.Oracles), quantifies over Ob as
-- well.  This is why form (A) is not used.
--
-- A level-1 oracle at a fixed Ob is a choice, for every family graph Fam P,
-- of a top cell over its composition, and by Top₀≃Assoc (PA) that is an
-- associator for famcomp P: a family of *loops* at g ∘ f ∘ h in Fam P x c.
-- The choice is polymorphic in (Ob', P), but not in Ob, which is fixed.  So
-- a global 2-loop of Ob,
--
--   θ : (c : Ob) → refl {c} ≡ refl {c},
--
-- gives an oracle of its own: transport along θ c in the family
-- z ↦ P z y turns every point of P c y into a loop (assocθ).  At the
-- representable family P z _ = (c ≡ z) with identity maps, this loop is θ c
-- itself (untwist).  So if Oracle stage₀ is a proposition, as the first
-- instance of Ax∞ in form (A) asserts, then every global 2-loop of Ob is
-- trivial (oracle-prop⇒).
--
-- Consequently the first instance of Ax∞ in form (A) is not a theorem of
-- HoTT + PA for arbitrary Ob: it fails in any model whose universe contains
-- a type with a nontrivial global 2-loop, such as K(ℤ,2).  Analogous
-- constructions with global (n+1)-loops obstruct the instance at level n.
-- All of these vanish when Ob is a 1-type, and they cannot be formed if the
-- oracles are also polymorphic in the type of objects
-- (LowLevels.PolymorphicLoops).
------------------------------------------------------------------------

module Cayley.LowLevels.FixedObjectsObstruction (Ob : Set) where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Propositions
open import Cayley.Foundations.Equivalences
open import Cayley.Recursion.Step Ob
open import Cayley.LowLevels.Level1 Ob using (Assoc ; Top₀≃Assoc)

-- Global 2-loops of Ob.
Glob2 : Set
Glob2 = (c : Ob) → _≡_ {A = c ≡ c} refl refl

-- The associator of function composition, twisted by a global 2-loop.
assocθ : Glob2 → (Ob' : Set) (P : Ob → Ob' → Set) → Assoc (famcomp P)
assocθ θ Ob' P a b c g f x h =
  funext λ y → funext λ u → ap (λ (p : c ≡ c) → tr (λ z → P z y) p (g y (f y (h y u)))) (θ c)

assocR : (Ob' : Set) (P : Ob → Ob' → Set) → Assoc (famcomp P)
assocR Ob' P a b c g f x h = refl

oracleθ : Glob2 → Oracle stage₀
oracleθ θ Ob' P = inv (Top₀≃Assoc (famcomp P)) (assocθ θ Ob' P)

oracleR : Oracle stage₀
oracleR Ob' P = inv (Top₀≃Assoc (famcomp P)) (assocR Ob' P)

-- If the twisted oracle is the standard one, the 2-loop is trivial.
untwist : (θ : Glob2) → oracleθ θ ≡ oracleR → (c : Ob) → θ c ≡ refl
untwist θ e c =
    sym (ap-id (θ c))
  ∙ nat-htpy K (θ c)
  ∙ ∙-unitʳ (ap T (θ c))
  ∙ L₃
  where
    P : Ob → ⊤ → Set
    P z _ = c ≡ z

    idF : Fam P c c
    idF _ u = u

    T : c ≡ c → c ≡ c
    T p = tr (λ z → c ≡ z) p refl

    K : (p : c ≡ c) → T p ≡ p
    K p = tr-path-right p refl

    A-eq : assocθ θ ⊤ P ≡ assocR ⊤ P
    A-eq = sym (inv-ε (Top₀≃Assoc (famcomp P)) (assocθ θ ⊤ P))
         ∙ ap (fst (Top₀≃Assoc (famcomp P))) (happly (happly e ⊤) P)
         ∙ inv-ε (Top₀≃Assoc (famcomp P)) (assocR ⊤ P)

    loop : (y : ⊤) (u : c ≡ c) → u ≡ u
    loop y u = ap (λ (p : c ≡ c) → tr (λ z → P z y) p u) (θ c)

    L₁ : funext (λ y → funext (loop y)) ≡ refl
    L₁ = happly (happly (happly (happly (happly (happly (happly A-eq c) c) c) idF) idF) c) idF

    L₂ : funext (loop tt) ≡ refl
    L₂ = happly (sym (happly-funext (λ y → funext (loop y))) ∙ ap happly L₁) tt

    L₃ : ap T (θ c) ≡ refl
    L₃ = happly (sym (happly-funext (loop tt)) ∙ ap happly L₂) refl

-- If the level-1 oracles form a proposition, global 2-loops are trivial.
oracle-prop⇒ : isProp (Oracle stage₀) → (θ : Glob2) (c : Ob) → θ c ≡ refl
oracle-prop⇒ h θ = untwist θ (h (oracleθ θ) oracleR)
