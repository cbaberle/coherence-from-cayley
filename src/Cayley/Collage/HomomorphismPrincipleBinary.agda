{-# OPTIONS --without-K #-}

------------------------------------------------------------------------
-- Under the parametricity axiom, a homomorphism between two binary
-- operations is a proof that the maps on the carriers carry one operation to
-- the other.
--
-- Given maps f₁ f₂ f₃ and binary operations m (on the domains) and n (on the
-- codomains), a binary operation on the collages of f₁, f₂, f₃ whose ⊤-end
-- is m and whose ⊥-end is n is the same thing as a proof that (f₁, f₂, f₃)
-- carries m to n.  Uses PA (through the cone lemma,
-- Collage.ConeContraction).
------------------------------------------------------------------------

module Cayley.Collage.HomomorphismPrincipleBinary where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences
open import Cayley.Collage.Base
open import Cayley.Collage.ConeContraction
open import Cayley.Collage.HomomorphismPrinciple using (pointed-hProp-contr)

module Bin {X₁ Y₁ X₂ Y₂ X₃ Y₃ : Set}
           (f₁ : X₁ → Y₁) (f₂ : X₂ → Y₂) (f₃ : X₃ → Y₃)
           (m : X₁ → X₂ → X₃) (n : Y₁ → Y₂ → Y₃) where

  BinOp : hProp → Set
  BinOp p = GI f₁ p → GI f₂ p → GI f₃ p

  -- The two end conditions, stated exactly as transport along the
  -- collage paths computes them.
  TopC : ((p : hProp) → BinOp p) → Set
  TopC τ = (x₁ : X₁) (x₂ : X₂)
         → fst (GI-⊤ f₃) (τ ⊤ₚ (inv (GI-⊤ f₁) x₁) (inv (GI-⊤ f₂) x₂)) ≡ m x₁ x₂

  BotC : ((p : hProp) → BinOp p) → Set
  BotC τ = (y₁ : Y₁) (y₂ : Y₂)
         → fst (GI-⊥ f₃) (τ ⊥ₚ (inv (GI-⊥ f₁) y₁) (inv (GI-⊥ f₂) y₂)) ≡ n y₁ y₂

  BinHom : Set₁
  BinHom = Σ ((p : hProp) → BinOp p) (λ τ → TopC τ × BotC τ)

  Law : (Y₁ → Y₂ → Y₃) → Set
  Law n' = (x₁ : X₁) (x₂ : X₂) → f₃ (m x₁ x₂) ≡ n' (f₁ x₁) (f₂ x₂)

  ----------------------------------------------------------------------
  -- Splitting an operation on collages into its codomain part and its
  -- fibre part.

  Ypart : Set₁
  Ypart = (p : hProp) (y₁ : Y₁) (u₁ : ⟨ p ⟩ → fib f₁ y₁)
                      (y₂ : Y₂) (u₂ : ⟨ p ⟩ → fib f₂ y₂) → Y₃

  Fpart : Ypart → Set₁
  Fpart ν = (p : hProp) (y₁ : Y₁) (u₁ : ⟨ p ⟩ → fib f₁ y₁)
                        (y₂ : Y₂) (u₂ : ⟨ p ⟩ → fib f₂ y₂)
          → ⟨ p ⟩ → fib f₃ (ν p y₁ u₁ y₂ u₂)

  recombine : Σ Ypart Fpart → (p : hProp) → BinOp p
  recombine (ν , φ) p (y₁ , u₁) (y₂ , u₂) = ν p y₁ u₁ y₂ u₂ , φ p y₁ u₁ y₂ u₂

  D : Σ Ypart Fpart ≃ ((p : hProp) → BinOp p)
  D = recombine
    , qinv→isEquiv
        (λ τ → (λ p y₁ u₁ y₂ u₂ → fst (τ p (y₁ , u₁) (y₂ , u₂)))
             , (λ p y₁ u₁ y₂ u₂ → snd (τ p (y₁ , u₁) (y₂ , u₂))))
        (λ _ → refl) (λ _ → refl)

  -- The end conditions in terms of the two parts.
  Bpart : Ypart → Set₁
  Bpart ν = Σ (Fpart ν) (λ φ → TopC (recombine (ν , φ)) × BotC (recombine (ν , φ)))

  ----------------------------------------------------------------------
  -- The fibre part, over a fixed codomain operation n'.

  module Fibre (n' : Y₁ → Y₂ → Y₃) where

    Φ : Set₁
    Φ = (p : hProp) (y₁ : Y₁) (u₁ : ⟨ p ⟩ → fib f₁ y₁)
                    (y₂ : Y₂) (u₂ : ⟨ p ⟩ → fib f₂ y₂)
      → ⟨ p ⟩ → fib f₃ (n' y₁ y₂)

    Ψ : Σ hProp ⟨_⟩ → Set
    Ψ pw = (y₁ : Y₁) (u₁ : ⟨ fst pw ⟩ → fib f₁ y₁)
           (y₂ : Y₂) (u₂ : ⟨ fst pw ⟩ → fib f₂ y₂) → fib f₃ (n' y₁ y₂)

    Ψ' : Set
    Ψ' = (w₁ : GI f₁ ⊤ₚ) (w₂ : GI f₂ ⊤ₚ) → fib f₃ (n' (fst w₁) (fst w₂))

    Χ : Set
    Χ = (x₁ : X₁) (x₂ : X₂) → fib f₃ (n' (f₁ x₁) (f₂ x₂))

    TopΧ : Χ → Set
    TopΧ χ = (x₁ : X₁) (x₂ : X₂) → fst (χ x₁ x₂) ≡ m x₁ x₂

    E1 : Φ ≃ ((pw : Σ hProp ⟨_⟩) → Ψ pw)
    E1 = (λ φ pw y₁ u₁ y₂ u₂ → φ (fst pw) y₁ u₁ y₂ u₂ (snd pw))
       , qinv→isEquiv (λ ψ p y₁ u₁ y₂ u₂ w → ψ (p , w) y₁ u₁ y₂ u₂)
                      (λ _ → refl) (λ _ → refl)

    E2 : ((pw : Σ hProp ⟨_⟩) → Ψ pw) ≃ Ψ (⊤ₚ , tt)
    E2 = Π-contr {D = Ψ} pointed-hProp-contr

    E3 : Ψ (⊤ₚ , tt) ≃ Ψ'
    E3 = (λ ψ w₁ w₂ → ψ (fst w₁) (snd w₁) (fst w₂) (snd w₂))
       , qinv→isEquiv (λ ψ y₁ u₁ y₂ u₂ → ψ (y₁ , u₁) (y₂ , u₂))
                      (λ _ → refl) (λ _ → refl)

    E4 : Ψ' ≃ Χ
    E4 = Π-base (≃-sym (GI-⊤ f₁)) (λ w₁ → (w₂ : GI f₂ ⊤ₚ) → fib f₃ (n' (fst w₁) (fst w₂)))
       ● Π-fib (λ x₁ → Π-base (≃-sym (GI-⊤ f₂)) (λ w₂ → fib f₃ (n' (f₁ x₁) (fst w₂))))

    E : Φ ≃ Χ
    E = E1 ● E2 ● E3 ● E4

    AC : Σ Χ TopΧ ≃ ((x₁ : X₁) (x₂ : X₂)
                      → Σ (fib f₃ (n' (f₁ x₁) (f₂ x₂))) (λ w → fst w ≡ m x₁ x₂))
    AC = (λ { (χ , h) x₁ x₂ → χ x₁ x₂ , h x₁ x₂ })
       , qinv→isEquiv (λ k → (λ x₁ x₂ → fst (k x₁ x₂)) , (λ x₁ x₂ → snd (k x₁ x₂)))
                      (λ _ → refl) (λ _ → refl)

    point : {M : X₃} {N : Y₃}
          → Σ (fib f₃ N) (λ w → fst w ≡ M) ≃ (f₃ M ≡ N)
    point {M} {N} =
        ( (λ { ((x , q) , r) → x , r , q })
        , qinv→isEquiv (λ { (x , r , q) → (x , q) , r }) (λ _ → refl) (λ _ → refl))
      ● Σ-singl-l {P = λ x → f₃ x ≡ N} M

    fibre : Σ Φ (λ φ → TopΧ (fst E φ)) ≃ Law n'
    fibre = Σ-base E TopΧ ● AC ● Π-fib (λ x₁ → Π-fib (λ x₂ → point))

  ----------------------------------------------------------------------
  -- The theorem.

  private
    S1 : BinHom ≃ Σ (Σ Ypart Fpart) (λ w → TopC (recombine w) × BotC (recombine w))
    S1 = ≃-sym (Σ-base D (λ τ → TopC τ × BotC τ))

    S2 : Σ (Σ Ypart Fpart) (λ w → TopC (recombine w) × BotC (recombine w))
       ≃ Σ Ypart Bpart
    S2 = (λ { ((ν , φ) , c) → ν , φ , c })
       , qinv→isEquiv (λ { (ν , φ , c) → (ν , φ) , c }) (λ _ → refl) (λ _ → refl)

    S3 : Σ Ypart Bpart ≃ Σ (Y₁ → Y₂ → Y₃) (λ n' → Bpart (fst (coneE (fib f₁) (fib f₂)) n'))
    S3 = ≃-sym (Σ-base (coneE (fib f₁) (fib f₂)) Bpart)

    S4 : (n' : Y₁ → Y₂ → Y₃)
       → Bpart (fst (coneE (fib f₁) (fib f₂)) n')
       ≃ (((y₁ : Y₁) (y₂ : Y₂) → n' y₁ y₂ ≡ n y₁ y₂) × Law n')
    S4 n' = ( (λ { (φ , t , b) → b , φ , t })
            , qinv→isEquiv (λ { (b , φ , t) → φ , t , b }) (λ _ → refl) (λ _ → refl))
          ● ×-equiv ≃-refl (Fibre.fibre n')

    S5 : Σ (Y₁ → Y₂ → Y₃) (λ n' → ((y₁ : Y₁) (y₂ : Y₂) → n' y₁ y₂ ≡ n y₁ y₂) × Law n')
       ≃ Law n
    S5 = Σ-fib (λ n' → ×-equiv (≃-sym happly₂E) ≃-refl)
       ● Σ-singl-l {P = Law} n

  SHP-bin : BinHom ≃ Law n
  SHP-bin = S1 ● S2 ● S3 ● Σ-fib S4 ● S5
