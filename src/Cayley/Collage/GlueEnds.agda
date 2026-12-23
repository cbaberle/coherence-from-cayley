{-# OPTIONS --without-K #-}

------------------------------------------------------------------------
-- If a structure family is, at each collage, equivalent to the sections of a
-- glue type, then its homs are given by the relational condition between the
-- two ends of a section.
--
-- The two notions of end differ: the hom operator's ends are transports
-- along the univalence paths GIG-⊤ F and GIG-⊥ F; glue sections have
-- evaluation ends.  Given only a pointwise equivalence
--
--     Ψ p : S (GIG F p) ≃ Fib p        (for every p : hProp)
--
-- between the structure family at the collage and a glue fibre, the two
-- notions of hom agree, with the ends matched by transporting back to the
-- collage and applying Ψ.  Nothing about how S transports is needed: the
-- bridge is the same for every structure family.
--
-- Combined with HomE≃Rel (Collage.Glue) this gives, for any S whose collage
-- instances are glue types, Hom S F s t ≃ Rel s' t' (SHP).  The dependent
-- form of the bridge is at the end.
------------------------------------------------------------------------

module Cayley.Collage.GlueEnds (Ob : Set) where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences
open import Cayley.Collage.Base
open import Cayley.Collage.Hom Ob
open import Cayley.Collage.Glue

-- Moving a transport to the other side of an equation.
tr-adj : {A : Set ℓ} (P : A → Set ℓ') {x y : A} (q : x ≡ y) (a : P x) (b : P y)
       → (tr P q a ≡ b) ≃ (a ≡ tr P (sym q) b)
tr-adj P refl a b = ≃-refl

module _ {S : Graph → Set₁} {H K : Graph} (F : GMap H K)
         {Y : Set} {Φ : Y → Set} {C : Y → Set} {D : (y : Y) → C y → Φ y → Set}
         (Ψ : (p : hProp) → S (GIG F p) ≃ GlueSHP.Fib Φ C D p) where

  open GlueSHP Φ C D

  -- The ends of S-structures, as glue ends.
  end⊤ : S H → End⊤
  end⊤ s = fst E⊤ (fst (Ψ ⊤ₚ) (tr S (sym (GIG-⊤ F)) s))

  end⊥ : S K → End⊥
  end⊥ t = fst E⊥ (fst (Ψ ⊥ₚ) (tr S (sym (GIG-⊥ F)) t))

  Bridge : (s : S H) (t : S K) → Hom S F s t ≃ HomE (end⊤ s) (end⊥ t)
  Bridge s t =
      Σ-fib (λ σ → ×-equiv
        (tr-adj S (GIG-⊤ F) (σ ⊤ₚ) s ● apE (Ψ ⊤ₚ ● E⊤))
        (tr-adj S (GIG-⊥ F) (σ ⊥ₚ) t ● apE (Ψ ⊥ₚ ● E⊥)))
    ● Σ-base (Π-fib Ψ) (λ σ' → (ev⊤ σ' ≡ end⊤ s) × (ev⊥ σ' ≡ end⊥ t))

  -- The general structure-homomorphism principle, for glue-shaped S.
  SHP : (s : S H) (t : S K) → Hom S F s t ≃ Rel (end⊤ s) (end⊥ t)
  SHP s t = Bridge s t ● HomE≃Rel (end⊤ s) (end⊥ t)

------------------------------------------------------------------------
-- The dependent bridge.
--
-- A dependent hom (Collage.HomSigma.HomD) over a hom h = (σ , e⊤ , e⊥) has ends
-- given by dependent transport along the univalence paths, over e⊤ and
-- e⊥.  Given a pointwise equivalence of the dependent family over σ with
-- a glue fibre, dependent homs are glue sections with prescribed ends.

open import Cayley.Collage.HomSigma Ob using (HomD)

-- Moving a dependent transport to the other side.
module _ {A : Set ℓ} {S : A → Set ℓ'} (T : (a : A) → S a → Set ℓ'') where

  trD-back : {x y : A} (P : x ≡ y) {u : S x} {s : S y} → tr S P u ≡ s → T y s → T x u
  trD-back refl refl t = t

  trD-adj : {x y : A} (P : x ≡ y) {u : S x} {s : S y} (e : tr S P u ≡ s)
            (v : T x u) (t : T y s)
          → (tr (T y) e (trD T P v) ≡ t) ≃ (v ≡ trD-back P e t)
  trD-adj refl refl v t = ≃-refl

module _ {S : Graph → Set₁} (T : (G : Graph) → S G → Set₁)
         {H K : Graph} (F : GMap H K) {s : S H} {s' : S K}
         (σ : (p : hProp) → S (GIG F p))
         (e⊤ : tr S (GIG-⊤ F) (σ ⊤ₚ) ≡ s) (e⊥ : tr S (GIG-⊥ F) (σ ⊥ₚ) ≡ s')
         {Y : Set} {Φ : Y → Set} {C : Y → Set} {D : (y : Y) → C y → Φ y → Set}
         (Ψ : (p : hProp) → T (GIG F p) (σ p) ≃ GlueSHP.Fib Φ C D p) where

  open GlueSHP Φ C D

  endD⊤ : T H s → End⊤
  endD⊤ t = fst E⊤ (fst (Ψ ⊤ₚ) (trD-back T (GIG-⊤ F) e⊤ t))

  endD⊥ : T K s' → End⊥
  endD⊥ t' = fst E⊥ (fst (Ψ ⊥ₚ) (trD-back T (GIG-⊥ F) e⊥ t'))

  BridgeD : (t : T H s) (t' : T K s')
          → HomD T F (σ , e⊤ , e⊥) t t' ≃ HomE (endD⊤ t) (endD⊥ t')
  BridgeD t t' =
      Σ-fib (λ τ → ×-equiv
        (trD-adj T (GIG-⊤ F) e⊤ (τ ⊤ₚ) t ● apE (Ψ ⊤ₚ ● E⊤))
        (trD-adj T (GIG-⊥ F) e⊥ (τ ⊥ₚ) t' ● apE (Ψ ⊥ₚ ● E⊥)))
    ● Σ-base (Π-fib Ψ) (λ τ' → (ev⊤ τ' ≡ endD⊤ t) × (ev⊥ τ' ≡ endD⊥ t'))

  SHPD : (t : T H s) (t' : T K s')
       → HomD T F (σ , e⊤ , e⊥) t t' ≃ Rel (endD⊤ t) (endD⊥ t')
  SHPD t t' = BridgeD t t' ● HomE≃Rel (endD⊤ t) (endD⊥ t')
