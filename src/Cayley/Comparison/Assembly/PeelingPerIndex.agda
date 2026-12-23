{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- The evaluation step of the general peel, for a family of models that each
-- have their own base point, as the models at the faces of a cone do.
--
-- In Assembly.Peeling.Eval the ⊤-models of the top simplices x share one
-- graph and one base point.  In the split of a cone, the models at the faces
-- θ (the ⊤⊤-models of Assembly.ConePeeling) live over a graph that depends
-- on θ (Gr|θ: the top's letters to the second object restricted to θ), so
-- their bases do too.  Otherwise as Eval: the X-model and, for each index x,
-- the x-model, are peeled against the same small telescope (Peel, with
-- (R1)); (R2) at every level says the top part of the X-model is the product
-- over x of the x-models' top parts at the point evaluated at x; then
--
--   EvalI.EvE : TopsX i λ ≃ (x : I) → Tops x i λ
--
-- Plain HoTT over outer levels; generic in every type.
------------------------------------------------------------------------

module Cayley.Comparison.Assembly.PeelingPerIndex where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences using (Σ-fib ; Σ-base)
open import Cayley.Correctness.Translation.Words using (ℕᵉ ; zero ; suc)
open import Cayley.Comparison.Assembly.Peeling using (module Peel ; ΠΣ)

module EvalI
  (I : Set)
  (Gs : ℕᵉ → Set) (prs : (i : ℕᵉ) → Gs (suc i) → Gs i)
  (Ps : (i : ℕᵉ) → Gs i → Set) (As : (i : ℕᵉ) (g : Gs (suc i)) → Ps i (prs i g) → Set)
  (sts : (i : ℕᵉ) (g : Gs (suc i)) → Ps (suc i) g ≃ Σ (Ps i (prs i g)) (As i g))
  (zs : (g : Gs zero) → Ps zero g ≃ ⊤)
  -- The X-model.
  (GX : ℕᵉ → Set) (prX : (i : ℕᵉ) → GX (suc i) → GX i)
  (PX : (i : ℕᵉ) → GX i → Set) (AX : (i : ℕᵉ) (g : GX (suc i)) → PX i (prX i g) → Set)
  (stX : (i : ℕᵉ) (g : GX (suc i)) → PX (suc i) g ≃ Σ (PX i (prX i g)) (AX i g))
  (zX : (g : GX zero) → PX zero g ≃ ⊤)
  (TopX RestX : (i : ℕᵉ) (g : GX (suc i)) → PX i (prX i g) → Set)
  (splX : (i : ℕᵉ) (g : GX (suc i)) (π : PX i (prX i g)) → AX i g π ≃ (TopX i g π × RestX i g π))
  -- The x-models, one for each index x, each on its own base.
  (G⊤ : I → ℕᵉ → Set) (pr⊤ : (x : I) (i : ℕᵉ) → G⊤ x (suc i) → G⊤ x i)
  (P⊤ : (x : I) (i : ℕᵉ) → G⊤ x i → Set) (A⊤ : (x : I) (i : ℕᵉ) (g : G⊤ x (suc i)) → P⊤ x i (pr⊤ x i g) → Set)
  (st⊤ : (x : I) (i : ℕᵉ) (g : G⊤ x (suc i)) → P⊤ x (suc i) g ≃ Σ (P⊤ x i (pr⊤ x i g)) (A⊤ x i g))
  (z⊤ : (x : I) (g : G⊤ x zero) → P⊤ x zero g ≃ ⊤)
  (Top⊤ Rest⊤ : (x : I) (i : ℕᵉ) (g : G⊤ x (suc i)) → P⊤ x i (pr⊤ x i g) → Set)
  (spl⊤ : (x : I) (i : ℕᵉ) (g : G⊤ x (suc i)) (π : P⊤ x i (pr⊤ x i g)) → A⊤ x i g π ≃ (Top⊤ x i g π × Rest⊤ x i g π))
  where

  module PX = Peel GX prX Gs prs PX AX stX zX Ps As sts zs TopX RestX splX
  module P⊤ (x : I) = Peel (G⊤ x) (pr⊤ x) Gs prs (P⊤ x) (A⊤ x) (st⊤ x) (z⊤ x) Ps As sts zs (Top⊤ x) (Rest⊤ x) (spl⊤ x)

  mutual
    -- (R2) below level i, at base points gX and g⊤ x.
    R2 : (i : ℕᵉ) (gX : GX i) (g⊤ : (x : I) → G⊤ x i) (gs : Gs i)
       → PX.R1 i gX gs → ((x : I) → P⊤.R1 x i (g⊤ x) gs) → Set
    R2 zero    gX g⊤ gs hX       h⊤ = ⊤
    R2 (suc i) gX g⊤ gs (hX , rX) h⊤ =
      Σ (R2 i (prX i gX) (λ x → pr⊤ x i (g⊤ x)) (prs i gs) hX (λ x → fst (h⊤ x))) (λ g →
        (λ' : Ps i (prs i gs)) (τ : PX.Tops i (prX i gX) (prs i gs) hX λ')
        → TopX i gX (inv (PX.E i (prX i gX) (prs i gs) hX) (λ' , τ))
        ≃ ((x : I) → Top⊤ x i (g⊤ x)
                       (inv (P⊤.E x i (pr⊤ x i (g⊤ x)) (prs i gs) (fst (h⊤ x)))
                            (λ' , fst (EvE i (prX i gX) (λ x → pr⊤ x i (g⊤ x)) (prs i gs) hX (λ x → fst (h⊤ x)) g λ')
                                      τ x))))

    EvE : (i : ℕᵉ) (gX : GX i) (g⊤ : (x : I) → G⊤ x i) (gs : Gs i) (hX : PX.R1 i gX gs)
          (h⊤ : (x : I) → P⊤.R1 x i (g⊤ x) gs)
        → R2 i gX g⊤ gs hX h⊤ → (λ' : Ps i gs) → PX.Tops i gX gs hX λ' ≃ ((x : I) → P⊤.Tops x i (g⊤ x) gs (h⊤ x) λ')
    EvE zero    gX g⊤ gs hX        h⊤ g       λ' = (λ _ _ → tt) , qinv→isEquiv (λ _ → tt) (λ _ → refl) (λ _ → refl)
    EvE (suc i) gX g⊤ gs (hX , rX) h⊤ (g , q) λ' =
        Σ-fib (λ τ → q (fst (fst (sts i gs) λ')) τ)
      ● Σ-base (EvE i (prX i gX) (λ x → pr⊤ x i (g⊤ x)) (prs i gs) hX (λ x → fst (h⊤ x)) g (fst (fst (sts i gs) λ')))
               (λ f → (x : I) → Top⊤ x i (g⊤ x) (inv (P⊤.E x i (pr⊤ x i (g⊤ x)) (prs i gs) (fst (h⊤ x)))
                                                       (fst (fst (sts i gs) λ') , f x)))
      ● ΠΣ
