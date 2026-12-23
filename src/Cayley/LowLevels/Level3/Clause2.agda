{-# OPTIONS --without-K #-}

------------------------------------------------------------------------
-- Top cells at level 3 are fillers of the multiplihedron J₄ at the Cayley
-- map.
--
-- The main steps are the core lemma of level 3 (Level3.CoreLemma) and the
-- uniqueness of the canonical oracle at level 2 (Level3.Oracle2).
--
-- For a level-2 structure s₂ = (s₁ , t₁) on a graph G,
--
--   T₂ : Top (Stage∞ 2) s₂ ≃ J₄ (L m) m fc φ α refl h π refl
--
-- where m, α = assoc₁ s₁, and π = T₁ s₁ t₁ are the composition law,
-- associator, and pentagonator of s₂, and (φ , h) is the level-1 hom data of
-- t₁ read through the explicit base Θ₁ˣ.  By Level3.ClauseCompatibility,
-- (φ , h) is also the data that Level3.Clause1 reads off s₂.
--
-- The steps are: Top-Σ; level-2 top cells are pentagons (T₁); base change
-- from S 1 to E₁ (HomD-restrict); the canonical ends (canonical', and
-- canonical₂ from the uniqueness of level-2 oracles and an explicit oracle);
-- the explicit base (Θ₁ˣ, Θ₁ˣ-β); and the core lemma.
------------------------------------------------------------------------

module Cayley.LowLevels.Level3.Clause2 (Ob : Set) where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences
open import Cayley.Collage.Base
open import Cayley.Recursion.Structures Ob
open import Cayley.Collage.HomSigma Ob
open import Cayley.LowLevels.Level1 Ob using (isFunctor ; Assoc)
open import Cayley.LowLevels.Level2.CoreLemma Ob using (Hex')
open import Cayley.LowLevels.Level2.Correctness Ob
open import Cayley.LowLevels.Level3.Clause1 Ob
open import Cayley.LowLevels.Level3.Base1 Ob using (RHom₁ ; E₁)
open import Cayley.LowLevels.Level3.IdentityPrinciple2 Ob using (PentFam)
open import Cayley.LowLevels.Level3.TopEnd Ob using (reflA ; reflP)
open import Cayley.LowLevels.Level3.CoreLemma1 Ob using (kˣ ; invε)
open import Cayley.LowLevels.Level3.Clause2Ingredients Ob
open import Cayley.LowLevels.Level3.Base2Opaque Ob using (Θ₁ˣᵒ ; Θ₁ˣᵒ-β)
open import Cayley.LowLevels.Level3.CoreLemma Ob using (CoreL3ᴬ)

------------------------------------------------------------------------
-- Base change of dependent homs along a map of structure families.

module _ {S S' : Graph → Set₁} (πS : {G : Graph} → S G → S' G) (Z : (G : Graph) → S' G → Set₁)
         {H K : Graph} (F : GMap H K) {s : S H} {s' : S K} where

  private
    lemma : {G G' : Graph} (P : G ≡ G') {u : S G} (v : Z G (πS u)) {s₀ : S G'} (e : tr S P u ≡ s₀)
          → tr (Z G') (tr-nat S S' πS P u ∙ ap πS e) (trD Z P v)
          ≡ tr (λ w → Z G' (πS w)) e (trD (λ G w → Z G (πS w)) P v)
    lemma refl v refl = refl

  HomD-restrict : (h : Hom S F s s') (x : Z H (πS s)) (x' : Z K (πS s'))
                → HomD (λ G w → Z G (πS w)) F h x x' ≃ HomD Z F (restrict πS h) x x'
  HomD-restrict (σ , e⊤ , e⊥) x x' =
    Σ-fib (λ τ → ×-equiv (pre∙ (lemma (GIG-⊤ F) (τ ⊤ₚ) e⊤)) (pre∙ (lemma (GIG-⊥ F) (τ ⊥ₚ) e⊥)))

-- Transfer along a fibrewise equivalence into a family pulled back along
-- πS, followed by base change: over variables.
module _ {S S' : Graph → Set₁} (πS : {G : Graph} → S G → S' G)
         (T : (G : Graph) → S G → Set₁) (Z : (G : Graph) → S' G → Set₁)
         (e : {G : Graph} (u : S G) → T G u ≃ Z G (πS u))
         {H K : Graph} (F : GMap H K) {s : S H} {s' : S K} where

  HomD-fibR : (h : Hom S F s s') (t : T H s) (t' : T K s')
            → HomD T F h t t' ≃ HomD Z F (restrict πS h) (fst (e s) t) (fst (e s') t')
  HomD-fibR h t t' =
      HomD-fib {S = S} {T = T} {T' = λ G w → Z G (πS w)} e F {s = s} {s' = s'} h t t'
    ● HomD-restrict πS Z F {s = s} {s' = s'} h (fst (e s) t) (fst (e s') t')

-- Moving the target structure of a dependent hom along a path.
module _ {S : Graph → Set₁} (T : (G : Graph) → S G → Set₁) {H K : Graph} (F : GMap H K) {s : S H} where

  HomD-tgt : {s' s'' : S K} (q : s' ≡ s'') (h : Hom S F s s') (t : T H s) (t' : T K s')
           → HomD T F h t t' ≃ HomD T F (tr (Hom S F s) q h) t (tr (T K) q t')
  HomD-tgt refl h t t' = ≃-refl

------------------------------------------------------------------------
-- The explicit base is used through its opaque copy (Level3.Base2Opaque), and the
-- core lemma through its opaque codomain (Level3.CoreLemma).

------------------------------------------------------------------------
-- Clause 2, first part: down to dependent homs of pentagonators over E₁.

module _ {G : Graph} (s₂ : S 2 G) where

  -- (Public, so that later modules can name these by their original
  -- names: Level3.ClauseCompatibility.)
  s₁ = fst s₂
  t₁ = snd s₂
  m = lower (fst s₁)
  k₁ = fst t₁
  fcG = famcomp (YonP G)
  can₁ : S 1 (Yon G)
  can₁ = can (Stage∞ 1) Ob (YonP G)
  c₁ : Top₁Fam (Yon G) can₁
  c₁ = ext 1 (canon 1) Ob (YonP G)

  q₁ : Eπ {Yon G} can₁ ≡ (lift fcG , lift (reflA (YonP G)))
  q₁ = ap (λ a → lift fcG , a) (canonicalP Ob (YonP G))

  h₁ : Hom E₁ (L m) (Eπ s₁) (lift fcG , lift (reflA (YonP G)))
  h₁ = tr (Hom E₁ (L m) (Eπ s₁)) q₁ (restrict {S = S 1} {S' = E₁} Eπ {F = L m} {s = s₁} {t = can₁} k₁)

  Sa : Top (Stage∞ 2) s₂ ≃ _
  Sa = Top-Σ {S = S 1} Top₁Fam (L m) {s = s₁} {t = t₁} {s' = can₁} {t' = c₁} k₁

  SfR : _ ≃ _
  SfR = HomD-fibR {S = S 1} {S' = E₁} Eπ Top₁Fam PentFam T₁F (L m) {s = s₁} {s' = can₁} k₁ t₁ c₁

  Sd : _ ≃ _
  Sd = HomD-tgt {S = E₁} PentFam (L m) q₁ (restrict {S = S 1} {S' = E₁} Eπ {F = L m} {s = s₁} {t = can₁} k₁)
               (fst (T₁F s₁) t₁) (fst (T₁F {Yon G} can₁) c₁)

  Sab : Top (Stage∞ 2) s₂ ≃ _
  Sab = Sa ● SfR

  Sabd : Top (Stage∞ 2) s₂ ≃ _
  Sabd = Sab ● Sd

  ----------------------------------------------------------------------
  -- The canonical end, the explicit base, and the core lemma.

  -- The associator and pentagonator of s₂, and the level-1 hom data of
  -- its top cell through the explicit base.
  α₂ : Assoc m
  α₂ = lower (snd (Eπ s₁))

  π₂ : Pent m α₂
  π₂ = lower (fst (T₁F s₁) t₁)

  rh₂ : RHom₁ (L m) m fcG α₂ (reflA (YonP G))
  rh₂ = inv (Θ₁ˣᵒ (L m) m fcG α₂ (reflA (YonP G)))
            (tr (Hom E₁ (L m) (Eπ s₁)) q₁ (restrict {S = S 1} {S' = E₁} Eπ {F = L m} {s = s₁} {t = can₁} k₁))

  φ₂ : isFunctor (L m) m fcG
  φ₂ = fst rh₂

  h₂ : Hex' (L m) m fcG φ₂ α₂ (reflA (YonP G))
  h₂ = snd rh₂

  pathk : tr (Hom E₁ (L m) (Eπ s₁)) q₁ (restrict {S = S 1} {S' = E₁} Eπ {F = L m} {s = s₁} {t = can₁} k₁)
        ≡ kˣ (YonP G) (L m) m φ₂ α₂ h₂ π₂
  pathk = sym (invε (Θ₁ˣᵒ (L m) m fcG α₂ (reflA (YonP G)))
                    (tr (Hom E₁ (L m) (Eπ s₁)) q₁ (restrict {S = S 1} {S' = E₁} Eπ {F = L m} {s = s₁} {t = can₁} k₁)))
        ∙ ap (λ e → fst e rh₂) (Θ₁ˣᵒ-β (L m) m fcG α₂ (reflA (YonP G)))
        ∙ Θ₁ˣ-k (YonP G) (L m) m φ₂ α₂ h₂ π₂

  U1 : Top (Stage∞ 2) s₂ ≃ _
  U1 = Sabd
     ● HomD-ends PentFam (L m)
         (tr (Hom E₁ (L m) (Eπ s₁)) q₁ (restrict {S = S 1} {S' = E₁} Eπ {F = L m} {s = s₁} {t = can₁} k₁))
         refl (canonical₂ G)

  U2 : Top (Stage∞ 2) s₂ ≃ _
  U2 = U1 ● trE (λ k → HomD PentFam (L m) k (fst (T₁F s₁) t₁) (lift (reflP (YonP G)))) pathk

  -- Clause 2 at level 3: level-3 top cells are multiplihedron fillers.
  T₂ : Top (Stage∞ 2) s₂ ≃ _
  T₂ = U2 ● CoreL3ᴬ (YonP G) (L m) m φ₂ α₂ h₂ π₂
