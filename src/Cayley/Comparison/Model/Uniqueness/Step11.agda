{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- Identity types over A are determined by the face without its first vertex,
-- if restriction to that face is an embedding on A.
--
-- The property is first proved for based path types, and then transfers to
-- identity types by substitution.
--
-- At a face σ (dimension ≥ 1) over a closure γ of Γ, with
-- f := ∂ σ γ : Sec_σ(A) → Sec_σ'(A) an embedding:
--
--   g q          ∂ on P's sections over (γ , q), read over pairCS of the
--                restricted pair (Model.Pi.rp, an outer equality);
--   g-equiv      g q is an equivalence for every q: fibEquivᶠ (fibEquiv
--                with the target centre reached along an outer path,
--                here dres-dsk) over the two based-path totals
--                (Model.Uniqueness.Step01.Sing.singD, at σ and at σ'), with
--                the centre sent to the centre by dres-refl;
--   UC-P         UCat for P A a at every closure pairCS γ q;
--   UC-P'        at every closure of Γ ▷ A (every closure is a pairCS,
--                by cases on the level: spγ, spq, sp≡).
--
--   UC-Id        UCat for IdT A s t = P A s [⟨t⟩] at every closure, by
--                Model.Uniqueness.Step02.UC-rx (UC transfers along
--                reindexing).
------------------------------------------------------------------------

module Cayley.Comparison.Model.Uniqueness.Step11 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; _≡ᶠ_ ; reflᶠ ; symᶠ ; trᶠ ; apᶠ ; coeᶠ ; coe-irrᶠ ; Thᵉ ; _⊙ᵉ_)
open import Cayley.Comparison.Model.OuterTransport using (_∙ᶠ_ ; coe-trᶠ)
open import Cayley.Comparison.Model.Contexts
open import Cayley.Comparison.Model.Terms using (ext ; pairCS ; DSec ; dsk ; dres-dsk)
open import Cayley.Comparison.Model.BasedPaths using (P ; reflD ; dres-refl)
open import Cayley.Comparison.Model.Pi using (rp)
open import Cayley.Comparison.Model.Uniqueness.Step01 using (fibEquiv ; module Sing)
open import Cayley.Comparison.Model.Uniqueness.Statement
open import Cayley.Comparison.Model.Reindexing using (cmS)
open import Cayley.Comparison.Model.IdentityTypes using (IdT ; sm)
open import Cayley.Comparison.Model.Uniqueness.Step02 using (UC-rx)

------------------------------------------------------------------------
-- fibEquiv with the target centre reached along an outer path.

fibEquivᶠ : {X Y : Set} (f : X → Y) (emb : isEmb f)
            {P' : X → Set} {Q : Y → Set} {x₀ : X} (p₀ : P' x₀) {y₀ : Y} (e : f x₀ ≡ᶠ y₀) (q₀ : Q y₀)
            (cP : isContr (Σ X P')) (cQ : isContr (Σ Y Q))
            (g : (x : X) → P' x → Q (f x)) → coeᶠ (apᶠ Q e) (g x₀ p₀) ≡ q₀ → (x : X) → isEquiv (g x)
fibEquivᶠ f emb p₀ reflᶠ q₀ cP cQ g g₀ = fibEquiv f emb p₀ q₀ cP cQ g g₀

------------------------------------------------------------------------
-- Every closure of Γ ▷ A is a pair.

spγ : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw k d) (A : DTw k Γ) {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) → CS k (ext k Γ A) σ → CS k Γ σ
spγ zero    Γ A σ c = tt
spγ (suc k) Γ A σ c = fst c

spq : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw k d) (A : DTw k Γ) {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (c : CS k (ext k Γ A) σ)
    → DSk k Γ A σ (spγ k Γ A σ c)
spq zero    Γ A σ c = tt
spq (suc k) Γ A σ c = snd c

sp≡ : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw k d) (A : DTw k Γ) {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (c : CS k (ext k Γ A) σ)
    → pairCS k Γ A σ (spγ k Γ A σ c) (spq k Γ A σ c) ≡ᶠ c
sp≡ zero    Γ A σ c = reflᶠ
sp≡ (suc k) Γ A σ c = reflᶠ

------------------------------------------------------------------------
-- UC for P A a.

module IdU (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw k d) (A : DTw k Γ) (a : DSec k Γ A)
           {n : ℕᵉ} (σ : Thᵉ (suc (suc n)) (suc d)) (γ : CS k Γ σ) (emb : Emb∂ k Γ A σ γ) where

  τ = δ₀ n
  γ' = res k Γ σ τ γ

  D' : CS k (ext k Γ A) (σ ⊙ᵉ τ) → Set
  D' = DSk k (ext k Γ A) (P k Γ A a) (σ ⊙ᵉ τ)

  Q : DSk k Γ A (σ ⊙ᵉ τ) γ' → Set
  Q y = D' (pairCS k Γ A (σ ⊙ᵉ τ) γ' y)

  rpE : (q : DSk k Γ A σ γ) → res k (ext k Γ A) σ τ (pairCS k Γ A σ γ q) ≡ᶠ pairCS k Γ A (σ ⊙ᵉ τ) γ' (dres k Γ A σ τ γ q)
  rpE q = symᶠ (rp k Γ A σ τ γ q)

  g : (q : DSk k Γ A σ γ) → DSk k (ext k Γ A) (P k Γ A a) σ (pairCS k Γ A σ γ q) → Q (dres k Γ A σ τ γ q)
  g q r = coeᶠ (apᶠ D' (rpE q)) (∂ k (ext k Γ A) (P k Γ A a) σ (pairCS k Γ A σ γ q) r)

  x₀ = dsk k Γ A a σ γ

  g₀ : coeᶠ (apᶠ Q (dres-dsk k Γ A a σ τ γ)) (g x₀ (reflD k Γ A a σ γ)) ≡ reflD k Γ A a (σ ⊙ᵉ τ) γ'
  g₀ = inn (  coe-trᶠ (apᶠ D' (rpE x₀)) (apᶠ Q (dres-dsk k Γ A a σ τ γ)) z
           ∙ᶠ coe-irrᶠ (trᶠ (apᶠ D' (rpE x₀)) (apᶠ Q (dres-dsk k Γ A a σ τ γ))) (apᶠ D' pp) z
           ∙ᶠ dres-refl k Γ A a σ τ γ pp)
    where
      z = dres k (ext k Γ A) (P k Γ A a) σ τ (pairCS k Γ A σ γ x₀) (reflD k Γ A a σ γ)
      pp = rpE x₀ ∙ᶠ apᶠ (pairCS k Γ A (σ ⊙ᵉ τ) γ') (dres-dsk k Γ A a σ τ γ)

  g-equiv : (q : DSk k Γ A σ γ) → isEquiv (g q)
  g-equiv = fibEquivᶠ (dres k Γ A σ τ γ) emb (reflD k Γ A a σ γ) (dres-dsk k Γ A a σ τ γ)
                      (reflD k Γ A a (σ ⊙ᵉ τ) γ') (Sing.singD k Γ A a σ γ) (Sing.singD k Γ A a (σ ⊙ᵉ τ) γ') g g₀

  UC-P : (q : DSk k Γ A σ γ) → UCat k (ext k Γ A) (P k Γ A a) σ (pairCS k Γ A σ γ q)
  UC-P q = equiv-post (apᶠ D' (rpE q)) (∂ k (ext k Γ A) (P k Γ A a) σ (pairCS k Γ A σ γ q)) (g-equiv q)

-- At every closure of Γ ▷ A, given the embedding at every closure of Γ.
UC-P' : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw k d) (A : DTw k Γ) (a : DSec k Γ A)
        {n : ℕᵉ} (σ : Thᵉ (suc (suc n)) (suc d)) (emb : (γ : CS k Γ σ) → Emb∂ k Γ A σ γ)
        (c : CS k (ext k Γ A) σ) → UCat k (ext k Γ A) (P k Γ A a) σ c
UC-P' k Γ A a σ emb c = tr (UCat k (ext k Γ A) (P k Γ A a) σ) (inn (sp≡ k Γ A σ c))
                            (IdU.UC-P k Γ A a σ (spγ k Γ A σ c) (emb (spγ k Γ A σ c)) (spq k Γ A σ c))

------------------------------------------------------------------------
-- UC for Id A s t = P A s [⟨t⟩], at every closure.

UC-Id : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw k d) (A : DTw k Γ) (s t : DSec k Γ A)
        {n : ℕᵉ} (σ : Thᵉ (suc (suc n)) (suc d)) (emb : (γ : CS k Γ σ) → Emb∂ k Γ A σ γ)
        (γ : CS k Γ σ) → UCat k Γ (IdT k Γ A s t) σ γ
UC-Id k Γ A s t σ emb γ =
  UC-rx k (sm k Γ A t) (P k Γ A s) σ γ (UC-P' k Γ A s σ emb (cmS k (sm k Γ A t) σ γ))
