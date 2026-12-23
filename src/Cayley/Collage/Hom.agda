{-# OPTIONS --without-K #-}

------------------------------------------------------------------------
-- The hom operator: a homomorphism between two structures along a map of
-- graphs is a section of the structure family over the collage of the map,
-- with the two structures as its ends.
--
-- The definition is the same for every family of structures, so that the
-- recursion can use it at a level whose structures are not known explicitly.
--
-- For any structure family S on graphs (S : Graph → Set₁) and any
-- identity-on-objects map of graphs F : H → K, the type of S-homomorphism
-- structures on F between s : S H and t : S K is the type of sections of
-- S over the collage of F whose two ends are s and t:
--
--   Hom S F s t  :≡
--     Σ (σ : (p : hProp) → S (GIG F p)).
--       (σ ⊤ = s, along GIG F ⊤ ≡ H) × (σ ⊥ = t, along GIG F ⊥ ≡ K)
--
-- Nothing about S is assumed: it may use H in any variance.  Under the
-- parametricity axiom, Hom S F computes the homotopy-coherent homomorphism
-- data (the relational translation of S at the graph of F); see
-- Collage.HomomorphismPrinciple for the first instances.
------------------------------------------------------------------------

module Cayley.Collage.Hom (Ob : Set) where

open import Cayley.Foundations.Prelude
open import Cayley.Collage.Base
open Graphs Ob public

Hom : (S : Graph → Set₁) {H K : Graph} (F : GMap H K) → S H → S K → Set₁
Hom S F s t =
  Σ ((p : hProp) → S (GIG F p))
    (λ σ → (tr S (GIG-⊤ F) (σ ⊤ₚ) ≡ s) × (tr S (GIG-⊥ F) (σ ⊥ₚ) ≡ t))

-- Restriction of hom data along a map of structure families
-- (in practice: forgetting the top layer of a structure).
restrict : {S S' : Graph → Set₁} (π : {G : Graph} → S G → S' G)
           {H K : Graph} {F : GMap H K} {s : S H} {t : S K}
         → Hom S F s t → Hom S' F (π s) (π t)
restrict {S = S} {S'} π {F = F} (σ , e⊤ , e⊥) =
    (λ p → π (σ p))
  , tr-nat S S' π (GIG-⊤ F) (σ ⊤ₚ) ∙ ap π e⊤
  , tr-nat S S' π (GIG-⊥ F) (σ ⊥ₚ) ∙ ap π e⊥
