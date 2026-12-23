{-# OPTIONS --without-K #-}

------------------------------------------------------------------------
-- A hom of structures with two layers is a hom of the first layers together
-- with a dependent hom of the second layers over it.
--
-- The recursion uses this to split off the top cell of a structure.
--
-- For S' G = Σ (s : S G). T G s, a hom of S'-structures is a hom h of
-- S-structures together with a *dependent* hom of T-structures over h:
--
--   Hom S' F (s , t) (s' , t')  ≃  Σ (h : Hom S F s s'). HomD T F h t t'
--
-- and the equivalence sends restriction along fst to the first component.
-- Consequently the type of top cells over a structure whose top layer
-- already determines the hom data one level down is a dependent hom
-- (Top-Σ).  Dependent homs transfer along fibrewise equivalences
-- (HomD-fib), with no naturality condition to check: transport commutes
-- with every fibrewise map.
------------------------------------------------------------------------

module Cayley.Collage.HomSigma (Ob : Set) where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences
open import Cayley.Collage.Base
open import Cayley.Collage.Hom Ob

------------------------------------------------------------------------
-- Dependent homs

module _ {S : Graph → Set₁} (T : (G : Graph) → S G → Set₁)
         {H K : Graph} (F : GMap H K) {s : S H} {s' : S K} where

  HomD : Hom S F s s' → T H s → T K s' → Set₁
  HomD (σ , e⊤ , e⊥) t t' =
    Σ ((p : hProp) → T (GIG F p) (σ p))
      (λ τ → (tr (T H) e⊤ (trD T (GIG-⊤ F) (τ ⊤ₚ)) ≡ t)
           × (tr (T K) e⊥ (trD T (GIG-⊥ F) (τ ⊥ₚ)) ≡ t'))

------------------------------------------------------------------------
-- Decomposition of homs of Σ-structures

module _ {S : Graph → Set₁} (T : (G : Graph) → S G → Set₁) where

  ΣS : Graph → Set₁
  ΣS G = Σ (S G) (T G)

  -- The end condition for a pair.
  endE : {G G' : Graph} (P : G ≡ G') (u : S G) (v : T G u) {s : S G'} {t : T G' s}
       → (tr ΣS P (u , v) ≡ (s , t))
       ≃ Σ (tr S P u ≡ s) (λ q → tr (T G') q (trD T P v) ≡ t)
  endE P u v = pre∙ (sym (tr-Σ T P u v)) ● Σ≡E

  -- The first component of endE is restriction along fst.
  endE-fst : {G G' : Graph} (P : G ≡ G') (u : S G) (v : T G u) {s : S G'} {t : T G' s}
             (w : tr ΣS P (u , v) ≡ (s , t))
           → tr-nat ΣS S fst P (u , v) ∙ ap fst w ≡ fst (fst (endE P u v) w)
  endE-fst P u v w =
      ap (λ r → r ∙ ap fst w) (lem P)
    ∙ sym (ap-∙ fst (sym (tr-Σ T P u v)) w)
    ∙ sym (Σ≡-to-fst (sym (tr-Σ T P u v) ∙ w))
    ∙ ap (λ r → fst (Σ≡-to r)) (sym (pre∙-β (sym (tr-Σ T P u v)) w))
    where
      lem : {G G' : Graph} (P : G ≡ G') {u : S G} {v : T G u}
          → tr-nat ΣS S fst P (u , v) ≡ ap fst (sym (tr-Σ T P u v))
      lem refl = refl

  module _ {H K : Graph} (F : GMap H K)
           {s : S H} {t : T H s} {s' : S K} {t' : T K s'} where

    private
      P⊤ = GIG-⊤ F
      P⊥ = GIG-⊥ F

      Ends : ((p : hProp) → ΣS (GIG F p)) → Set₁
      Ends ς = (tr ΣS P⊤ (ς ⊤ₚ) ≡ (s , t)) × (tr ΣS P⊥ (ς ⊥ₚ) ≡ (s' , t'))

      ST : Set₁
      ST = Σ ((p : hProp) → S (GIG F p)) (λ σ → (p : hProp) → T (GIG F p) (σ p))

      End2 : ST → Set₁
      End2 στ = Σ (tr S P⊤ (fst στ ⊤ₚ) ≡ s)
                  (λ q → tr (T H) q (trD T P⊤ (snd στ ⊤ₚ)) ≡ t)
              × Σ (tr S P⊥ (fst στ ⊥ₚ) ≡ s')
                  (λ q → tr (T K) q (trD T P⊥ (snd στ ⊥ₚ)) ≡ t')

      ac : ST ≃ ((p : hProp) → ΣS (GIG F p))
      ac = (λ { (σ , τ) p → σ p , τ p })
         , qinv→isEquiv (λ ς → (λ p → fst (ς p)) , (λ p → snd (ς p)))
                        (λ _ → refl) (λ _ → refl)

      E1 : Hom ΣS F (s , t) (s' , t') ≃ Σ ST (λ στ → Ends (fst ac στ))
      E1 = ≃-sym (Σ-base ac Ends)

      E2 : Σ ST (λ στ → Ends (fst ac στ)) ≃ Σ ST End2
      E2 = Σ-fib (λ στ → ×-equiv (endE P⊤ (fst στ ⊤ₚ) (snd στ ⊤ₚ) {s} {t})
                                 (endE P⊥ (fst στ ⊥ₚ) (snd στ ⊥ₚ) {s'} {t'}))

      E3 : Σ ST End2 ≃ Σ (Hom S F s s') (λ h → HomD T F h t t')
      E3 = (λ { ((σ , τ) , (q⊤ , c⊤) , (q⊥ , c⊥)) → (σ , q⊤ , q⊥) , τ , c⊤ , c⊥ })
         , qinv→isEquiv
             (λ { ((σ , q⊤ , q⊥) , τ , c⊤ , c⊥) → (σ , τ) , (q⊤ , c⊤) , (q⊥ , c⊥) })
             (λ _ → refl) (λ _ → refl)

    Hom-Σ : Hom ΣS F (s , t) (s' , t') ≃ Σ (Hom S F s s') (λ h → HomD T F h t t')
    Hom-Σ = E1 ● E2 ● E3

    -- Restriction along fst is the first component of Hom-Σ.
    restrict-fst : (h' : Hom ΣS F (s , t) (s' , t'))
                 → restrict {S = ΣS} {S' = S} fst h' ≡ fst (fst Hom-Σ h')
    restrict-fst (ς , w⊤ , w⊥) =
      Σ-path refl (×-path (endE-fst P⊤ (fst (ς ⊤ₚ)) (snd (ς ⊤ₚ)) w⊤)
                          (endE-fst P⊥ (fst (ς ⊥ₚ)) (snd (ς ⊥ₚ)) w⊥))

    -- Top cells over a Σ-structure: the fibre of restriction over a
    -- given hom k is the type of dependent homs over k.
    Top-Σ : (k : Hom S F s s')
          → Σ (Hom ΣS F (s , t) (s' , t')) (λ h' → restrict {S = ΣS} {S' = S} fst h' ≡ k)
          ≃ HomD T F k t t'
    Top-Σ k =
        Σ-fib (λ h' → pre∙ (sym (restrict-fst h')))
      ● Σ-base Hom-Σ (λ z → fst z ≡ k)
      ● ( (λ { ((h , d) , r) → h , r , d })
        , qinv→isEquiv (λ { (h , r , d) → (h , d) , r }) (λ _ → refl) (λ _ → refl))
      ● Σ-singl-l {P = λ h → HomD T F h t t'} k

------------------------------------------------------------------------
-- Transfer of dependent homs along fibrewise equivalences

module _ {S : Graph → Set₁} {T T' : (G : Graph) → S G → Set₁}
         (e : {G : Graph} (u : S G) → T G u ≃ T' G u)
         {H K : Graph} (F : GMap H K) {s : S H} {s' : S K} where

  private
    π : {G : Graph} {u : S G} → T G u → T' G u
    π {u = u} = fst (e u)

    end : {G G' : Graph} (P : G ≡ G') {u : S G} (v : T G u)
          {s₀ : S G'} (q : tr S P u ≡ s₀) (t₀ : T G' s₀)
        → (tr (T' G') q (trD T' P (π v)) ≡ π t₀) ≃ (tr (T G') q (trD T P v) ≡ t₀)
    end {G' = G'} P v q t₀ =
        pre∙ (sym ( ap (tr (T' G') q) (trD-nat T T' π P v)
                  ∙ tr-nat-dep (T G') (T' G') π q (trD T P v)))
      ● ≃-sym (apE (e _))

  HomD-fib : (h : Hom S F s s') (t : T H s) (t' : T K s')
           → HomD T F h t t' ≃ HomD T' F h (π t) (π t')
  HomD-fib (σ , e⊤ , e⊥) t t' =
      Σ-fib (λ τ → ×-equiv (≃-sym (end (GIG-⊤ F) (τ ⊤ₚ) e⊤ t))
                           (≃-sym (end (GIG-⊥ F) (τ ⊥ₚ) e⊥ t')))
    ● Σ-base (Π-fib (λ p → e (σ p)))
             (λ τ' → (tr (T' H) e⊤ (trD T' (GIG-⊤ F) (τ' ⊤ₚ)) ≡ π t)
                   × (tr (T' K) e⊥ (trD T' (GIG-⊥ F) (τ' ⊥ₚ)) ≡ π t'))

------------------------------------------------------------------------
-- Changing the end points of a dependent hom along paths

module _ {S : Graph → Set₁} (T : (G : Graph) → S G → Set₁)
         {H K : Graph} (F : GMap H K) {s : S H} {s' : S K} (h : Hom S F s s') where

  HomD-ends : {t₁ t₂ : T H s} {t₁' t₂' : T K s'} → t₁ ≡ t₂ → t₁' ≡ t₂'
            → HomD T F h t₁ t₁' ≃ HomD T F h t₂ t₂'
  HomD-ends refl refl = ≃-refl
