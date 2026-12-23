{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- Dependent homs can be transferred along a change of the family of
-- structures, and the decomposition of homs of two-layer structures is
-- natural in it.
--
-- Nothing here refers to the syntax.
--
--   * HomD-restrict, HomD-fibR: the base change of dependent homs along
--     πS : S → S', and the transfer along a fibrewise equivalence T ≃ Z ∘ πS
--     followed by it, with the end lemma (endR) public, so that
--     Induction.ClauseCompatibility can name it.
--   * LgenR: Lgen of Collage.HomSigmaNatural with a change of base.
--     Restricting a hom of Σ-structures along
--     πR w = (πS (fst w) , eT (snd w)) and then decomposing it by Hom-Σ is
--     decomposing first and transferring the dependent part by HomD-fibR
--     (after moving the hom along r').  This identifies the reading of the
--     hom data of a top cell at level k + 1 (restrict along e (k+1), then
--     the inverse of Θnext, which decomposes by Hom-Σ) with the
--     description of the top cell there (Top-Σ, then HomD-fibR).
--     Proof: πR is πe (Collage.HomSigmaNatural, fibrewise) followed by the
--     base change πB; restriction respects composition (restrict-∘); Hom-Σ
--     is natural in the base change (HΣB, by path induction at the ends).
------------------------------------------------------------------------

module Cayley.Correctness.Induction.DependentHoms (Ob : Set) where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences
open import Cayley.Collage.Base
open import Cayley.Collage.Hom Ob
import Cayley.Collage.HomSigma as HS
import Cayley.Collage.HomSigmaNatural as HN

------------------------------------------------------------------------
-- Base change of dependent homs.

module _ {S S' : Graph → Set₁} (πS : {G : Graph} → S G → S' G) (Z : (G : Graph) → S' G → Set₁) where

  endR : {G G' : Graph} (P : G ≡ G') {u : S G} (v : Z G (πS u)) {s₀ : S G'} (e : tr S P u ≡ s₀)
       → tr (Z G') (tr-nat S S' πS P u ∙ ap πS e) (trD Z P v)
       ≡ tr (λ w → Z G' (πS w)) e (trD (λ G w → Z G (πS w)) P v)
  endR refl v refl = refl

  HomD-restrict : {H K : Graph} (F : GMap H K) {s : S H} {s' : S K}
                  (h : Hom S F s s') (x : Z H (πS s)) (x' : Z K (πS s'))
                → HS.HomD Ob (λ G w → Z G (πS w)) F h x x' ≃ HS.HomD Ob Z F (restrict πS h) x x'
  HomD-restrict F (σ , e⊤ , e⊥) x x' =
    Σ-fib (λ τ → ×-equiv (pre∙ (endR (GIG-⊤ F) (τ ⊤ₚ) e⊤)) (pre∙ (endR (GIG-⊥ F) (τ ⊥ₚ) e⊥)))

module _ {S S' : Graph → Set₁} (πS : {G : Graph} → S G → S' G)
         (T : (G : Graph) → S G → Set₁) (Z : (G : Graph) → S' G → Set₁)
         (eT : {G : Graph} (u : S G) → T G u ≃ Z G (πS u)) where

  HomD-fibR : {H K : Graph} (F : GMap H K) {s : S H} {s' : S K} (h : Hom S F s s') (t : T H s) (t' : T K s')
            → HS.HomD Ob T F h t t' ≃ HS.HomD Ob Z F (restrict πS h) (fst (eT s) t) (fst (eT s') t')
  HomD-fibR F {s} {s'} h t t' =
      HS.HomD-fib Ob {S = S} {T = T} {T' = λ G w → Z G (πS w)} eT F {s = s} {s' = s'} h t t'
    ● HomD-restrict πS Z F {s = s} {s' = s'} h (fst (eT s) t) (fst (eT s') t')

------------------------------------------------------------------------
-- Restriction respects composition.

module _ {S₁ S₂ S₃ : Graph → Set₁} (f : {G : Graph} → S₁ G → S₂ G) (g : {G : Graph} → S₂ G → S₃ G) where

  private
    endC : {G G' : Graph} (P : G ≡ G') (x : S₁ G) {s₀ : S₁ G'} (e : tr S₁ P x ≡ s₀)
         → tr-nat S₁ S₃ (λ z → g (f z)) P x ∙ ap (λ z → g (f z)) e
         ≡ tr-nat S₂ S₃ g P (f x) ∙ ap g (tr-nat S₁ S₂ f P x ∙ ap f e)
    endC refl x refl = refl

  restrict-∘ : {H K : Graph} {F : GMap H K} {s : S₁ H} {t : S₁ K} (h : Hom S₁ F s t)
             → restrict {S = S₁} {S' = S₃} (λ z → g (f z)) {F = F} {s = s} {t = t} h
             ≡ restrict {S = S₂} {S' = S₃} g {F = F} {s = f s} {t = f t}
                        (restrict {S = S₁} {S' = S₂} f {F = F} {s = s} {t = t} h)
  restrict-∘ {F = F} (σ , e⊤ , e⊥) =
    ap (λ z → (λ p → g (f (σ p))) , z) (×-path (endC (GIG-⊤ F) (σ ⊤ₚ) e⊤) (endC (GIG-⊥ F) (σ ⊥ₚ) e⊥))

------------------------------------------------------------------------
-- Hom-Σ is natural in a change of base.

module _ {S S' : Graph → Set₁} (πS : {G : Graph} → S G → S' G) (Z : (G : Graph) → S' G → Set₁) where

  private
    Zπ : (G : Graph) → S G → Set₁
    Zπ G w = Z G (πS w)

  πB : {G : Graph} → HS.ΣS Ob Zπ G → HS.ΣS Ob Z G
  πB w = πS (fst w) , snd w

  private
    endB : {G G' : Graph} (P : G ≡ G') (u : S G) (z : Z G (πS u)) {s₀ : S G'} {z₀ : Z G' (πS s₀)}
           (w : tr (HS.ΣS Ob Zπ) P (u , z) ≡ (s₀ , z₀))
         → fst (HS.endE Ob Z P (πS u) z {s = πS s₀} {t = z₀}) (tr-nat (HS.ΣS Ob Zπ) (HS.ΣS Ob Z) πB P (u , z) ∙ ap πB w)
         ≡ ( tr-nat S S' πS P u ∙ ap πS (fst (fst (HS.endE Ob Zπ P u z {s = s₀} {t = z₀}) w))
           , fst (pre∙ (endR πS Z P z (fst (fst (HS.endE Ob Zπ P u z {s = s₀} {t = z₀}) w))))
                 (snd (fst (HS.endE Ob Zπ P u z {s = s₀} {t = z₀}) w)) )
    endB refl u z refl = refl

    ap₂' : {A : Set ℓ} {B : Set ℓ'} {C : Set ℓ''} (g : A → B → C) {a a' : A} {b b' : B} → a ≡ a' → b ≡ b' → g a b ≡ g a' b'
    ap₂' g refl refl = refl

  HΣB : {H K : Graph} (F : GMap H K) {s : S H} {z : Z H (πS s)} {s' : S K} {z' : Z K (πS s')}
        (Hm : Hom (HS.ΣS Ob Zπ) F (s , z) (s' , z'))
      → fst (HS.Hom-Σ Ob Z F {s = πS s} {t = z} {s' = πS s'} {t' = z'})
            (restrict {S = HS.ΣS Ob Zπ} {S' = HS.ΣS Ob Z} πB {F = F} {s = s , z} {t = s' , z'} Hm)
      ≡ ( restrict {S = S} {S' = S'} πS {F = F} {s = s} {t = s'}
                   (fst (fst (HS.Hom-Σ Ob Zπ F {s = s} {t = z} {s' = s'} {t' = z'}) Hm))
        , fst (HomD-restrict πS Z F {s = s} {s' = s'} (fst (fst (HS.Hom-Σ Ob Zπ F {s = s} {t = z} {s' = s'} {t' = z'}) Hm)) z z')
              (snd (fst (HS.Hom-Σ Ob Zπ F {s = s} {t = z} {s' = s'} {t' = z'}) Hm)) )
  HΣB F {s} {z} {s'} {z'} (ς , w⊤ , w⊥) =
    ap₂' assemble (endB (GIG-⊤ F) (fst (ς ⊤ₚ)) (snd (ς ⊤ₚ)) w⊤) (endB (GIG-⊥ F) (fst (ς ⊥ₚ)) (snd (ς ⊥ₚ)) w⊥)
    where
      X⊤ = Σ (tr S' (GIG-⊤ F) (πS (fst (ς ⊤ₚ))) ≡ πS s)
             (λ q → tr (Z _) q (trD Z (GIG-⊤ F) (snd (ς ⊤ₚ))) ≡ z)
      X⊥ = Σ (tr S' (GIG-⊥ F) (πS (fst (ς ⊥ₚ))) ≡ πS s')
             (λ q → tr (Z _) q (trD Z (GIG-⊥ F) (snd (ς ⊥ₚ))) ≡ z')
      assemble : X⊤ → X⊥ → Σ (Hom S' F (πS s) (πS s')) (λ h → HS.HomD Ob Z F h z z')
      assemble x⊤ x⊥ = ((λ p → πS (fst (ς p))) , fst x⊤ , fst x⊥) , (λ p → snd (ς p)) , snd x⊤ , snd x⊥

------------------------------------------------------------------------
-- Lgen with a change of base.

module _ {S S' : Graph → Set₁} (πS : {G : Graph} → S G → S' G)
         (T : (G : Graph) → S G → Set₁) (Z : (G : Graph) → S' G → Set₁)
         (eT : {G : Graph} (u : S G) → T G u ≃ Z G (πS u)) where

  πR : {G : Graph} → HS.ΣS Ob T G → HS.ΣS Ob Z G
  πR w = πS (fst w) , fst (eT (fst w)) (snd w)

  LgenR : {H K : Graph} (F : GMap H K) {s : S H} {t : T H s} {s' : S K} {t' : T K s'}
          (h' : Hom (HS.ΣS Ob T) F (s , t) (s' , t'))
          {k : Hom S F s s'} (r' : fst (fst (HS.Hom-Σ Ob T F {s = s} {t = t} {s' = s'} {t' = t'}) h') ≡ k)
        → fst (HS.Hom-Σ Ob Z F {s = πS s} {t = fst (eT s) t} {s' = πS s'} {t' = fst (eT s') t'})
              (restrict {S = HS.ΣS Ob T} {S' = HS.ΣS Ob Z} πR {F = F} {s = s , t} {t = s' , t'} h')
        ≡ ( restrict {S = S} {S' = S'} πS {F = F} {s = s} {t = s'} k
          , fst (HomD-fibR πS T Z eT F {s = s} {s' = s'} k t t')
                (tr (λ h → HS.HomD Ob T F h t t') r' (snd (fst (HS.Hom-Σ Ob T F {s = s} {t = t} {s' = s'} {t' = t'}) h'))) )
  LgenR F {s} {t} {s'} {t'} h' {k} r' =
      ap (fst (HS.Hom-Σ Ob Z F {s = πS s} {t = fst (eT s) t} {s' = πS s'} {t' = fst (eT s') t'}))
         (restrict-∘ {S₁ = HS.ΣS Ob T} {S₂ = HS.ΣS Ob (λ G w → Z G (πS w))} {S₃ = HS.ΣS Ob Z}
                     (HN.πe Ob {S = S} {T = T} {T' = λ G w → Z G (πS w)} eT) (πB πS Z) {F = F} h')
    ∙ HΣB πS Z F {s = s} {z = fst (eT s) t} {s' = s'} {z' = fst (eT s') t'}
          (restrict {S = HS.ΣS Ob T} {S' = HS.ΣS Ob (λ G w → Z G (πS w))}
                    (HN.πe Ob {S = S} {T = T} {T' = λ G w → Z G (πS w)} eT) {F = F} {s = s , t} {t = s' , t'} h')
    ∙ ap (λ x → restrict {S = S} {S' = S'} πS {F = F} {s = s} {t = s'} (fst x)
              , fst (HomD-restrict πS Z F {s = s} {s' = s'} (fst x) (fst (eT s) t) (fst (eT s') t')) (snd x))
         (HN.Lgen Ob {S = S} {T = T} {T' = λ G w → Z G (πS w)} eT F {s = s} {t = t} {s' = s'} {t' = t'}
                  h' r' {a₁ = fst (eT s') t'} refl)
