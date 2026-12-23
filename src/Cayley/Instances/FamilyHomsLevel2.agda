{-# OPTIONS --without-K #-}

------------------------------------------------------------------------
-- Homomorphisms of level 2 into a graph of functions are homomorphisms of
-- level 1 together with fillers of the multiplihedron J₄.
--
-- This is the description of top cells at level 3 (Level3.Clause2), with the
-- Cayley map replaced by any map into a graph of functions.
--
-- For F : H → Fam P and a level-2 structure s₂ on H, hom data at level 2
-- from s₂ to the canonical structure on Fam P are level-1 hom data
-- (functoriality witnesses and hexagons, read through the explicit base
-- Θ₁ˣ) with a filler of the multiplihedron J₄:
--
--   HomS2E : Hom (S 2) F s₂ can₂
--          ≃ Σ (RHom₁ F m fc α (reflA P))
--              (λ r → J₄ F m fc (fst r) α (reflA P) (snd r) π (reflP P))
--
-- where m, α, π are the composition, associator, and pentagonator of s₂.
-- Restriction along the structure map Eπ is an equivalence (resE), and the
-- canonical level-2 cell is the strict pentagonator on every family graph
-- (canonical₂P).
------------------------------------------------------------------------

module Cayley.Instances.FamilyHomsLevel2 (Ob : Set) where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences
open import Cayley.Collage.Base
open import Cayley.Recursion.Structures Ob
open import Cayley.Collage.HomSigma Ob
open import Cayley.Collage.HomSigmaNatural Ob using (HomΣ-restrict)
open import Cayley.Foundations.SigmaSplitting using (≃-htpy)
open import Cayley.LowLevels.Level1 Ob using (S₀ ; Assoc)
open import Cayley.LowLevels.Level2.Explicit Ob using (Top₀Fam ; AssocFam)
open import Cayley.LowLevels.Level2.Correctness Ob using (Pent)
open import Cayley.LowLevels.Level3.Clause1 Ob using (canonicalP ; AE₀)
open import Cayley.LowLevels.Level3.Base1 Ob using (RHom₁ ; E₁)
open import Cayley.LowLevels.Level3.IdentityPrinciple2 Ob using (PentFam)
open import Cayley.LowLevels.Level3.Multiplihedron Ob using (J₄)
open import Cayley.LowLevels.Level3.TopEnd Ob using (reflA ; reflP)
open import Cayley.LowLevels.Level3.Base2Opaque Ob using (Θ₁ˣᵒ ; Θ₁ˣᵒ-β)
open import Cayley.LowLevels.Level3.CoreLemma1 Ob using (kˣ ; invε)
open import Cayley.LowLevels.Level3.Clause2Ingredients Ob using (Top₁Fam ; Eπ ; T₁F ; oracle₁'-β ; oracle-unique₂ ; Θ₁ˣ-k)
open import Cayley.LowLevels.Level3.Clause2 Ob using (HomD-fibR ; HomD-tgt)
open import Cayley.LowLevels.Level3.CoreLemma3 Ob using (CoreL3)

------------------------------------------------------------------------
-- Restriction along the structure map is an equivalence.

module _ {H K : Graph} (F : GMap H K) {u : S₀ H} {t : Top₀Fam H u} {u' : S₀ K} {t' : Top₀Fam K u'} where

  private
    HΣ = Hom-Σ Top₀Fam F {s = u} {t = t} {s' = u'} {t' = t'}
    HΣ' = Hom-Σ AssocFam F {s = u} {t = fst (AE₀ u) t} {s' = u'} {t' = fst (AE₀ u') t'}

    composite : Hom (S 1) F (u , t) (u' , t') ≃ Hom E₁ F (Eπ (u , t)) (Eπ (u' , t'))
    composite = HΣ ● Σ-fib (λ k → HomD-fib AE₀ F {s = u} {s' = u'} k t t') ● ≃-sym HΣ'

  resE : isEquiv (restrict {S = S 1} {S' = E₁} Eπ {F = F} {s = u , t} {t = u' , t'})
  resE = ≃-htpy composite λ h' →
      ap (inv HΣ') (sym (HomΣ-restrict AE₀ F {s = u} {t = t} {s' = u'} {t' = t'} h'))
    ∙ inv-η HΣ' (restrict {S = S 1} {S' = E₁} Eπ {F = F} {s = u , t} {t = u' , t'} h')

-- Transport, with forward map tr.
trEq : {A : Set ℓ} (B : A → Set ℓ') {x y : A} (q : x ≡ y) → B x ≃ B y
trEq B q = tr B q , isE q
  where
    isE : {y : _} (q : _ ≡ y) → isEquiv (tr B q)
    isE refl = snd (≃-refl {A = B _})

------------------------------------------------------------------------
-- The canonical level-2 cell on any family graph is the strict
-- pentagonator (canonical₂ of Level3.Clause2Ingredients, for any P).

private
  trPent : {G : Graph} {fc : Comp G} {a b : Lift₁ (Assoc fc)} (c : a ≡ b) (X : Pent fc (lower b))
         → tr (PentFam G) (ap (λ a' → lift fc , a') c) (lift (tr (Pent fc) (sym (ap lower c)) X)) ≡ lift X
  trPent refl X = refl

canonical₂P : (Ob' : Set) (P : Ob → Ob' → Set)
            → tr (PentFam (Fam P)) (ap (λ a → lift (famcomp P) , a) (canonicalP Ob' P))
                 (fst (T₁F {Fam P} (can (Stage∞ 1) Ob' P)) (ext 1 (canon 1) Ob' P))
            ≡ lift (reflP P)
canonical₂P Ob' P =
    ap (λ c → tr (PentFam (Fam P)) (ap (λ a → lift (famcomp P) , a) (canonicalP Ob' P))
                 (fst (T₁F {Fam P} (can (Stage∞ 1) Ob' P)) c))
       (happly (happly oracle-unique₂ Ob') P)
  ∙ ap (λ X → tr (PentFam (Fam P)) (ap (λ a → lift (famcomp P) , a) (canonicalP Ob' P)) (lift X))
       (oracle₁'-β Ob' P)
  ∙ trPent (canonicalP Ob' P) (reflP P)

------------------------------------------------------------------------
-- Level-2 hom data.

module _ {H : Graph} {Ob' : Set} (P : Ob → Ob' → Set) (F : GMap H (Fam P)) (s₂ : S 2 H) where

  s₁ = fst s₂
  t₁ = snd s₂
  m = lower (fst s₁)
  fc = famcomp P
  can₁ : S 1 (Fam P)
  can₁ = can (Stage∞ 1) Ob' P
  c₁ : Top₁Fam (Fam P) can₁
  c₁ = ext 1 (canon 1) Ob' P

  -- The associator and pentagonator of s₂.
  α₂ : Assoc m
  α₂ = lower (snd (Eπ s₁))

  π₂ : Pent m α₂
  π₂ = lower (fst (T₁F s₁) t₁)

  q₁ : Eπ {Fam P} can₁ ≡ (lift fc , lift (reflA P))
  q₁ = ap (λ a → lift fc , a) (canonicalP Ob' P)

  -- Level-1 hom data, through the explicit base.
  gE : Hom (S 1) F s₁ can₁ ≃ RHom₁ F m fc α₂ (reflA P)
  gE = (restrict {S = S 1} {S' = E₁} Eπ {F = F} {s = s₁} {t = can₁} , resE F)
     ● trEq (Hom E₁ F (Eπ s₁)) q₁
     ● ≃-sym (Θ₁ˣᵒ F m fc α₂ (reflA P))

  private
    r₀ : Hom (S 1) F s₁ can₁ → Hom E₁ F (Eπ s₁) (lift fc , lift (reflA P))
    r₀ k = tr (Hom E₁ F (Eπ s₁)) q₁ (restrict {S = S 1} {S' = E₁} Eπ {F = F} {s = s₁} {t = can₁} k)

    pathk : (k : Hom (S 1) F s₁ can₁)
          → r₀ k ≡ kˣ P F m (fst (fst gE k)) α₂ (snd (fst gE k)) π₂
    pathk k = sym (invε (Θ₁ˣᵒ F m fc α₂ (reflA P)) (r₀ k))
            ∙ ap (λ e → fst e (fst gE k)) (Θ₁ˣᵒ-β F m fc α₂ (reflA P))
            ∙ Θ₁ˣ-k P F m (fst (fst gE k)) α₂ (snd (fst gE k)) π₂

  -- The fibre over level-1 hom data k is J₄ at the explicit data of k.
  fibre : (k : Hom (S 1) F s₁ can₁)
        → HomD Top₁Fam F k t₁ c₁
        ≃ J₄ F m fc (fst (fst gE k)) α₂ (reflA P) (snd (fst gE k)) π₂ (reflP P)
  fibre k =
      HomD-fibR {S = S 1} {S' = E₁} Eπ Top₁Fam PentFam T₁F F {s = s₁} {s' = can₁} k t₁ c₁
    ● HomD-tgt {S = E₁} PentFam F q₁ (restrict {S = S 1} {S' = E₁} Eπ {F = F} {s = s₁} {t = can₁} k)
               (fst (T₁F s₁) t₁) (fst (T₁F {Fam P} can₁) c₁)
    ● HomD-ends PentFam F (r₀ k) refl (canonical₂P Ob' P)
    ● trE (λ k' → HomD PentFam F k' (fst (T₁F s₁) t₁) (lift (reflP P))) (pathk k)
    ● CoreL3 P F m (fst (fst gE k)) α₂ (snd (fst gE k)) π₂

  HomS2E : Hom (S 2) F s₂ (can₁ , c₁)
         ≃ Σ (RHom₁ F m fc α₂ (reflA P)) (λ r → J₄ F m fc (fst r) α₂ (reflA P) (snd r) π₂ (reflP P))
  HomS2E =
      Hom-Σ Top₁Fam F {s = s₁} {t = t₁} {s' = can₁} {t' = c₁}
    ● Σ-fib fibre
    ● Σ-base gE (λ r → J₄ F m fc (fst r) α₂ (reflA P) (snd r) π₂ (reflP P))
