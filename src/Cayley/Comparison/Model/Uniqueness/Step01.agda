{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- The total space of a based path type over a face of the simplex is
-- contractible, and a fibrewise map between two such families over an
-- embedding is an equivalence.
--
-- This is for the identity types in the proof of UC (Uniqueness.Statement):
-- restricting a value to the face without its first vertex is an
-- equivalence. There it comes down to two facts:
--
--   singD     the Reedy based-path total over a face σ, over a closure
--             s of Γ, is contractible: centre (dsk a σ s , reflD), and
--             the contraction is J itself, so that the paths at the
--             subfaces are never assembled into one;
--   fibEquiv  a fibrewise map between two such families over a map f
--             that is an embedding, sending centre to centre, is a
--             fibrewise equivalence (it is ap f, by fundE).
--
-- So for identity types UC needs only that the restriction of A's sections
-- to the base face is an embedding (for hom along letter embeddings: ap
-- μ₀₁), plus the restriction's action on the based-path totals with reflD ↦
-- reflD (Model.BasedPaths.dres-refl, an outer equality).
------------------------------------------------------------------------

module Cayley.Comparison.Model.Uniqueness.Step01 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; suc ; Thᵉ)
open import Cayley.Comparison.Model.Contexts
open import Cayley.Comparison.Model.Terms using (ext ; pairCS ; DSec ; dsk)
open import Cayley.Comparison.Model.BasedPaths using (P ; reflD ; JD)
open import Cayley.Comparison.Model.Uniqueness.FundamentalTheorem using (fundE)

------------------------------------------------------------------------
-- Plain lemmas.

isEquiv-htpy : {A B : Set} (f g : A → B) → ((a : A) → f a ≡ g a) → isEquiv g → isEquiv f
isEquiv-htpy f g h ((l , η) , (r , ε)) = (l , λ a → ap l (h a) ∙ η a) , (r , λ b → h (r b) ∙ ε b)

trap : {X Y : Set} (f : X → Y) {P' : X → Set} {Q : Y → Set} (g : (x : X) → P' x → Q (f x))
       {x₀ x : X} (e : x₀ ≡ x) (p : P' x₀)
     → g x (tr P' e p) ≡ tr Q (ap f e) (g x₀ p)
trap f g refl p = refl

-- A fibrewise map between identity systems over an embedding.
fibEquiv : {X Y : Set} (f : X → Y) (emb : (x x' : X) → isEquiv (ap f {x} {x'}))
           {P' : X → Set} {Q : Y → Set} {x₀ : X} (p₀ : P' x₀) (q₀ : Q (f x₀))
           (cP : isContr (Σ X P')) (cQ : isContr (Σ Y Q))
           (g : (x : X) → P' x → Q (f x)) → g x₀ p₀ ≡ q₀ → (x : X) → isEquiv (g x)
fibEquiv f emb {P'} {Q} {x₀} p₀ q₀ cP cQ g g₀ x = isEquiv-htpy (g x) (fst E) pt (snd E)
  where
    eP : P' x ≃ (x₀ ≡ x)
    eP = fundE p₀ cP x
    eQ : Q (f x) ≃ (f x₀ ≡ f x)
    eQ = fundE q₀ cQ (f x)
    E : P' x ≃ Q (f x)
    E = eP ● (ap f , emb x₀ x) ● ≃-sym eQ
    pt : (p : P' x) → g x p ≡ fst E p
    pt p = ap (g x) (sym (snd (fst (snd eP)) p)) ∙ trap f g (fst eP p) p₀ ∙ ap (tr Q (ap f (fst eP p))) g₀

------------------------------------------------------------------------
-- The Reedy based-path total at any face, uniformly in d.

module Sing (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw k d) (A : DTw k Γ) (a : DSec k Γ A)
            {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (s : CS k Γ σ) where

  PSk : DSk k Γ A σ s → Set
  PSk q = DSk k (ext k Γ A) (P k Γ A a) σ (pairCS k Γ A σ s q)

  Tot : Set
  Tot = Σ (DSk k Γ A σ s) PSk

  centre : Tot
  centre = dsk k Γ A a σ s , reflD k Γ A a σ s

  singD : isContr Tot
  singD = centre , λ { (q , r) → JD k Γ A a σ s (λ q' r' → centre ≡ (q' , r')) refl q r }
