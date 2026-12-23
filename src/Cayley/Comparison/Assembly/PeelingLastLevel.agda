{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- The first peel in the form that the cones need, where the big data have
-- one more level of cells than the lower data.
--
-- Assembly.Peeling peels a big telescope against a small one of the same
-- length.  The data of degree M + 1 have one level more than those of degree
-- M, and a cone consists of the small cells λ, the top parts below the last
-- level, and the top part of the last level.
--
--   R2top   (R2) below level i (Eval.R2 i) and at the last level i: the
--           top part of the X-model is the product over x of the top
--           parts of the ⊤-models (the second component of Eval.R2 (suc i),
--           stated at the small point itself, so no small point one
--           level up is needed);
--   B1top   PX (suc i) gX
--             ≃ Σ (λ : Ps i gs). (x : I) →
--                 Σ (τ : Tops⊤ x i λ). Top⊤ x i g⊤ (λ , τ)
--           from (R1) below level i with a contractible last rest part
--           (Peel.Etop's hypotheses) and R2top.  The ⊤-models' own last
--           rest parts are not read: only their top parts enter.
--
-- Generic in every type, over Assembly.Peeling.Eval's parameters (it opens
-- Eval at the same arguments, so Eval's R2 and EvE are the ones
-- Assembly.PeelingInstance states).
------------------------------------------------------------------------

module Cayley.Comparison.Assembly.PeelingLastLevel where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences using (Σ-fib ; Σ-base)
open import Cayley.Correctness.Translation.Words using (ℕᵉ ; zero ; suc)
open import Cayley.Comparison.Assembly.Peeling using (module Eval ; ΠΣ)

module EvalTop
  (I : Set)
  (Gs : ℕᵉ → Set) (prs : (i : ℕᵉ) → Gs (suc i) → Gs i)
  (Ps : (i : ℕᵉ) → Gs i → Set) (As : (i : ℕᵉ) (g : Gs (suc i)) → Ps i (prs i g) → Set)
  (sts : (i : ℕᵉ) (g : Gs (suc i)) → Ps (suc i) g ≃ Σ (Ps i (prs i g)) (As i g))
  (zs : (g : Gs zero) → Ps zero g ≃ ⊤)
  (GX : ℕᵉ → Set) (prX : (i : ℕᵉ) → GX (suc i) → GX i)
  (PX : (i : ℕᵉ) → GX i → Set) (AX : (i : ℕᵉ) (g : GX (suc i)) → PX i (prX i g) → Set)
  (stX : (i : ℕᵉ) (g : GX (suc i)) → PX (suc i) g ≃ Σ (PX i (prX i g)) (AX i g))
  (zX : (g : GX zero) → PX zero g ≃ ⊤)
  (TopX RestX : (i : ℕᵉ) (g : GX (suc i)) → PX i (prX i g) → Set)
  (splX : (i : ℕᵉ) (g : GX (suc i)) (π : PX i (prX i g)) → AX i g π ≃ (TopX i g π × RestX i g π))
  (G⊤ : ℕᵉ → Set) (pr⊤ : (i : ℕᵉ) → G⊤ (suc i) → G⊤ i)
  (P⊤ : I → (i : ℕᵉ) → G⊤ i → Set) (A⊤ : (x : I) (i : ℕᵉ) (g : G⊤ (suc i)) → P⊤ x i (pr⊤ i g) → Set)
  (st⊤ : (x : I) (i : ℕᵉ) (g : G⊤ (suc i)) → P⊤ x (suc i) g ≃ Σ (P⊤ x i (pr⊤ i g)) (A⊤ x i g))
  (z⊤ : (x : I) (g : G⊤ zero) → P⊤ x zero g ≃ ⊤)
  (Top⊤ Rest⊤ : (x : I) (i : ℕᵉ) (g : G⊤ (suc i)) → P⊤ x i (pr⊤ i g) → Set)
  (spl⊤ : (x : I) (i : ℕᵉ) (g : G⊤ (suc i)) (π : P⊤ x i (pr⊤ i g)) → A⊤ x i g π ≃ (Top⊤ x i g π × Rest⊤ x i g π))
  where

  open Eval I Gs prs Ps As sts zs GX prX PX AX stX zX TopX RestX splX
            G⊤ pr⊤ P⊤ A⊤ st⊤ z⊤ Top⊤ Rest⊤ spl⊤ public

  -- (R2) at a big point one level up, over a small point at level i.
  R2top : (i : ℕᵉ) (gX : GX (suc i)) (g⊤ : G⊤ (suc i)) (gs : Gs i)
          (hX : PX.R1 i (prX i gX) gs) (h⊤ : (x : I) → P⊤.R1 x i (pr⊤ i g⊤) gs) → Set
  R2top i gX g⊤ gs hX h⊤ =
    Σ (R2 i (prX i gX) (pr⊤ i g⊤) gs hX h⊤) (λ g →
      (λ' : Ps i gs) (τ : PX.Tops i (prX i gX) gs hX λ')
      → TopX i gX (inv (PX.E i (prX i gX) gs hX) (λ' , τ))
      ≃ ((x : I) → Top⊤ x i g⊤ (inv (P⊤.E x i (pr⊤ i g⊤) gs (h⊤ x))
                                     (λ' , fst (EvE i (prX i gX) (pr⊤ i g⊤) gs hX h⊤ g λ') τ x))))

  -- The ⊤-model's cells over λ at x, in Etop's shape
  -- (Assembly.Cones.AtL.AtTop.Cells).
  Cells⊤ : (x : I) (i : ℕᵉ) (g⊤ : G⊤ (suc i)) (gs : Gs i) → P⊤.R1 x i (pr⊤ i g⊤) gs → Ps i gs → Set
  Cells⊤ x i g⊤ gs h λ' =
    Σ (P⊤.Tops x i (pr⊤ i g⊤) gs h λ') (λ τ → Top⊤ x i g⊤ (inv (P⊤.E x i (pr⊤ i g⊤) gs h) (λ' , τ)))

  -- The first peel, one big level more than small ones.
  B1top : (i : ℕᵉ) (gX : GX (suc i)) (g⊤ : G⊤ (suc i)) (gs : Gs i)
          (hX : PX.R1 i (prX i gX) gs) (cX : (π : PX i (prX i gX)) → isContr (RestX i gX π))
          (h⊤ : (x : I) → P⊤.R1 x i (pr⊤ i g⊤) gs) → R2top i gX g⊤ gs hX h⊤
        → PX (suc i) gX ≃ Σ (Ps i gs) (λ λ' → (x : I) → Cells⊤ x i g⊤ gs (h⊤ x) λ')
  B1top i gX g⊤ gs hX cX h⊤ (g , q) =
      PX.Etop i gX gs hX cX
    ● Σ-fib (λ λ' →
          Σ-fib (λ τ → q λ' τ)
        ● Σ-base (EvE i (prX i gX) (pr⊤ i g⊤) gs hX h⊤ g λ')
                 (λ f → (x : I) → Top⊤ x i g⊤ (inv (P⊤.E x i (pr⊤ i g⊤) gs (h⊤ x)) (λ' , f x)))
        ● ΠΣ)
