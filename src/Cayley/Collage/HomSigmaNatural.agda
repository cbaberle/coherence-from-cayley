{-# OPTIONS --without-K #-}

------------------------------------------------------------------------
-- The decomposition of a hom of two-layer structures is natural in the
-- family of second layers.
--
-- For a fibrewise equivalence e : T ≃ T' over S, write πe for the
-- induced map ΣS T → ΣS T'.  Decomposing the restriction along πe of a
-- hom of Σ-structures is the same as decomposing first and then
-- transferring the dependent part along e (HomD-fib):
--
--   Hom-Σ T' (restrict πe h')
--     ≡ (fst (Hom-Σ T h') , HomD-fib e (snd (Hom-Σ T h')))
--
-- and likewise after moving the hom and the target cell along paths (Lgen).
-- This is the bookkeeping that relates the two ways of reading a top cell in
-- the correctness proofs: at level n through Top-Σ and HomD-fib, and at
-- level n + 1 by restricting along the structure map first.
------------------------------------------------------------------------

module Cayley.Collage.HomSigmaNatural (Ob : Set) where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences
open import Cayley.Collage.Base
open import Cayley.Collage.Hom Ob
import Cayley.Collage.HomSigma as HS

module _ {S : Graph → Set₁} {T T' : (G : Graph) → S G → Set₁}
         (e : {G : Graph} (u : S G) → T G u ≃ T' G u) where

  πe : {G : Graph} → HS.ΣS Ob T G → HS.ΣS Ob T' G
  πe w = fst w , fst (e (fst w)) (snd w)

  -- A copy of the end equivalence inside HomD-fib (it is private there;
  -- the two are convertible).
  end' : {G G' : Graph} (P : G ≡ G') {u : S G} (v : T G u)
         {s₀ : S G'} (q : tr S P u ≡ s₀) (t₀ : T G' s₀)
       → (tr (T' G') q (trD T' P (fst (e u) v)) ≡ fst (e s₀) t₀) ≃ (tr (T G') q (trD T P v) ≡ t₀)
  end' {G' = G'} P {u} v q t₀ =
      pre∙ (sym ( ap (tr (T' G') q) (trD-nat T T' (λ {a} {u'} → fst (e u')) P v)
                ∙ tr-nat-dep (T G') (T' G') (λ {u'} → fst (e u')) q (trD T P v)))
    ● ≃-sym (apE (e _))

  -- One end.
  endL : {G G' : Graph} (P : G ≡ G') (u : S G) (v : T G u)
         {s₀ : S G'} {t₀ : T G' s₀} (w : tr (HS.ΣS Ob T) P (u , v) ≡ (s₀ , t₀))
       → fst (HS.endE Ob T' P u (fst (e u) v) {s = s₀} {t = fst (e s₀) t₀})
             (tr-nat (HS.ΣS Ob T) (HS.ΣS Ob T') πe P (u , v) ∙ ap πe w)
       ≡ ( fst (fst (HS.endE Ob T P u v {s = s₀} {t = t₀}) w)
         , inv (end' P v (fst (fst (HS.endE Ob T P u v {s = s₀} {t = t₀}) w)) t₀)
               (snd (fst (HS.endE Ob T P u v {s = s₀} {t = t₀}) w)) )
  endL refl u v refl = refl

  module _ {H K : Graph} (F : GMap H K) {s : S H} {t : T H s} {s' : S K} {t' : T K s'} where

    private
      HΣ = HS.Hom-Σ Ob T F {s = s} {t = t} {s' = s'} {t' = t'}

    HomΣ-restrict : (h' : Hom (HS.ΣS Ob T) F (s , t) (s' , t'))
                  → fst (HS.Hom-Σ Ob T' F {s = s} {t = fst (e s) t} {s' = s'} {t' = fst (e s') t'})
                        (restrict {S = HS.ΣS Ob T} {S' = HS.ΣS Ob T'} πe {F = F} {s = s , t} {t = s' , t'} h')
                  ≡ ( fst (fst HΣ h')
                    , fst (HS.HomD-fib Ob e F {s = s} {s' = s'} (fst (fst HΣ h')) t t') (snd (fst HΣ h')) )
    HomΣ-restrict (ς , w⊤ , w⊥) =
        ap₂' assemble (endL (GIG-⊤ F) (fst (ς ⊤ₚ)) (snd (ς ⊤ₚ)) w⊤)
                      (endL (GIG-⊥ F) (fst (ς ⊥ₚ)) (snd (ς ⊥ₚ)) w⊥)
      where
        σ : (p : hProp) → S (GIG F p)
        σ p = fst (ς p)

        τ' : (p : hProp) → T' (GIG F p) (σ p)
        τ' p = fst (e (σ p)) (snd (ς p))

        X⊤ = Σ (tr S (GIG-⊤ F) (σ ⊤ₚ) ≡ s)
               (λ q → tr (T' H) q (trD T' (GIG-⊤ F) (τ' ⊤ₚ)) ≡ fst (e s) t)
        X⊥ = Σ (tr S (GIG-⊥ F) (σ ⊥ₚ) ≡ s')
               (λ q → tr (T' K) q (trD T' (GIG-⊥ F) (τ' ⊥ₚ)) ≡ fst (e s') t')

        assemble : X⊤ → X⊥ → Σ (Hom S F s s') (λ h → HS.HomD Ob T' F h (fst (e s) t) (fst (e s') t'))
        assemble x⊤ x⊥ = (σ , fst x⊤ , fst x⊥) , τ' , snd x⊤ , snd x⊥

        ap₂' : {A : Set ℓ} {B : Set ℓ'} {C : Set ℓ''} (g : A → B → C)
               {a a' : A} {b b' : B} → a ≡ a' → b ≡ b' → g a b ≡ g a' b'
        ap₂' g refl refl = refl

    -- With the hom and the target cell moved along paths.
    Lgen : (h' : Hom (HS.ΣS Ob T) F (s , t) (s' , t'))
           {k : Hom S F s s'} (r' : fst (fst HΣ h') ≡ k)
           {a₁ : T' K s'} (cq : fst (e s') t' ≡ a₁)
         → fst (HS.Hom-Σ Ob T' F {s = s} {t = fst (e s) t} {s' = s'} {t' = a₁})
               (tr (Hom (HS.ΣS Ob T') F (s , fst (e s) t)) (ap (λ a → s' , a) cq)
                   (restrict {S = HS.ΣS Ob T} {S' = HS.ΣS Ob T'} πe {F = F} {s = s , t} {t = s' , t'} h'))
         ≡ ( k
           , fst (HS.HomD-ends Ob T' F {s = s} {s' = s'} k refl cq)
                 (fst (HS.HomD-fib Ob e F {s = s} {s' = s'} k t t')
                      (tr (λ h → HS.HomD Ob T F h t t') r' (snd (fst HΣ h')))) )
    Lgen h' refl refl = HomΣ-restrict h'
