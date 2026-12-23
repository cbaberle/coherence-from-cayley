{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- Telescopes nested to the left, as a peel produces them, rewritten as
-- telescopes of layers nested to the right, together with relations over
-- them.
--
--   snoc, snocE    one more layer at the end of a Tel
--                  (DependentSide.Layers), as a family over its points: Pt
--                  (snoc T A) ≃ Σ (Pt T) A;
--   snocR, snocRE  the same for a layered relation: a family over the
--                  new layer's value and the relation below,
--                  Rel (snocR K R) (π , a) ≃ Σ (Rel K π) (λ r → R π r a);
--   Lay.layT       the top telescope Tops i of Assembly.Peeling, as a Tel of
--                  length ⌈ i ⌉;
--   Lay.layE       Pt (layT i) ≃ Tops i, whose forward map computes level by
--                  level (no transport: Σ-base forwards only).
--
-- Each level's family reads the levels below through layE's forward map
-- and the peel's inverse E⁻¹ at that level, as Tops does.  Plain HoTT
-- over outer levels.
------------------------------------------------------------------------

module Cayley.Comparison.Assembly.Layers where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences using (Σ-fib ; Σ-base)
open import Cayley.Correctness.Translation.Words using (ℕᵉ ; zero ; suc)
open import Cayley.Correctness.Translation.Levels using (⌈_⌉)
open import Cayley.Comparison.DependentSide.Layers using (Tel ; Pt ; RelT ; Rel ; FFL)
open import Cayley.Comparison.Assembly.Peeling using (module Peel)

------------------------------------------------------------------------
-- One more layer at the end.

snoc : (n : ℕ) (T : Tel n) → (Pt n T → Set) → Tel (suc n)
snoc zero    T       A = A tt , (λ _ → tt₁)
snoc (suc n) (C , T) A = C , (λ c → snoc n (T c) (λ π → A (c , π)))

snocE : (n : ℕ) (T : Tel n) (A : Pt n T → Set) → Pt (suc n) (snoc n T A) ≃ Σ (Pt n T) A
snocE zero    T       A = (λ { (a , _) → tt , a }) , qinv→isEquiv (λ { (_ , a) → a , tt }) (λ _ → refl) (λ _ → refl)
snocE (suc n) (C , T) A =
    Σ-fib (λ c → snocE n (T c) (λ π → A (c , π)))
  ● ((λ { (c , π , a) → (c , π) , a }) , qinv→isEquiv (λ { ((c , π) , a) → c , π , a }) (λ _ → refl) (λ _ → refl))

snocR : (n : ℕ) (T : Tel n) (A : Pt n T → Set) (K : RelT n T) (R : (π : Pt n T) → Rel n T K π → A π → Set)
      → RelT (suc n) (snoc n T A)
snocR zero    T       A K       R = (λ a → R tt tt a) , (λ _ _ → tt₁)
snocR (suc n) (C , T) A (S , K) R =
  S , (λ c s → snocR n (T c) (λ π → A (c , π)) (K c s) (λ π r a → R (c , π) (s , r) a))

snocRE : (n : ℕ) (T : Tel n) (A : Pt n T → Set) (K : RelT n T) (R : (π : Pt n T) → Rel n T K π → A π → Set)
         (π : Pt (suc n) (snoc n T A))
       → Rel (suc n) (snoc n T A) (snocR n T A K R) π
       ≃ Σ (Rel n T K (fst (fst (snocE n T A) π))) (λ r → R (fst (fst (snocE n T A) π)) r (snd (fst (snocE n T A) π)))
snocRE zero    T       A K       R (a , _) =
  (λ { (r , _) → tt , r }) , qinv→isEquiv (λ { (_ , r) → r , tt }) (λ _ → refl) (λ _ → refl)
snocRE (suc n) (C , T) A (S , K) R (c , π) =
    Σ-fib (λ s → snocRE n (T c) (λ π → A (c , π)) (K c s) (λ π r a → R (c , π) (s , r) a) π)
  ● ((λ { (s , r , x) → (s , r) , x }) , qinv→isEquiv (λ { ((s , r) , x) → s , r , x }) (λ _ → refl) (λ _ → refl))

-- (FF) for a snoc: (FF) below, and at the new layer.
snocFF : (n : ℕ) (T : Tel n) (A : Pt n T → Set) (K : RelT n T) (R : (π : Pt n T) → Rel n T K π → A π → Set)
       → ((π : Pt n T) (r : Rel n T K π) → isContr (Σ (A π) (R π r)))
       → FFL n T K → FFL (suc n) (snoc n T A) (snocR n T A K R)
snocFF zero    T       A K       R h f = h tt tt , (λ _ _ → tt)
snocFF (suc n) (C , T) A (S , K) R h (f₀ , f) =
  f₀ , (λ c s → snocFF n (T c) (λ π → A (c , π)) (K c s) (λ π r a → R (c , π) (s , r) a)
                       (λ π r → h (c , π) (s , r)) (f c s))

------------------------------------------------------------------------
-- Peel's top telescope, as a Tel.

module Lay
  (Gb : ℕᵉ → Set) (prb : (i : ℕᵉ) → Gb (suc i) → Gb i)
  (Gs : ℕᵉ → Set) (prs : (i : ℕᵉ) → Gs (suc i) → Gs i)
  (Pb : (i : ℕᵉ) → Gb i → Set) (Ab : (i : ℕᵉ) (g : Gb (suc i)) → Pb i (prb i g) → Set)
  (stb : (i : ℕᵉ) (g : Gb (suc i)) → Pb (suc i) g ≃ Σ (Pb i (prb i g)) (Ab i g))
  (zb : (g : Gb zero) → Pb zero g ≃ ⊤)
  (Ps : (i : ℕᵉ) → Gs i → Set) (As : (i : ℕᵉ) (g : Gs (suc i)) → Ps i (prs i g) → Set)
  (sts : (i : ℕᵉ) (g : Gs (suc i)) → Ps (suc i) g ≃ Σ (Ps i (prs i g)) (As i g))
  (zs : (g : Gs zero) → Ps zero g ≃ ⊤)
  (Top Rest : (i : ℕᵉ) (g : Gb (suc i)) → Pb i (prb i g) → Set)
  (spl : (i : ℕᵉ) (g : Gb (suc i)) (π : Pb i (prb i g)) → Ab i g π ≃ (Top i g π × Rest i g π))
  where

  open Peel Gb prb Gs prs Pb Ab stb zb Ps As sts zs Top Rest spl

  mutual
    layT : (i : ℕᵉ) (gb : Gb i) (gs : Gs i) → R1 i gb gs → Ps i gs → Tel ⌈ i ⌉
    layT zero    gb gs h       λ' = tt₁
    layT (suc i) gb gs (h , r) λ' =
      snoc ⌈ i ⌉ (layT i (prb i gb) (prs i gs) h (fst (fst (sts i gs) λ')))
           (λ π → Top i gb (inv (E i (prb i gb) (prs i gs) h)
                                (fst (fst (sts i gs) λ') , fst (layE i (prb i gb) (prs i gs) h (fst (fst (sts i gs) λ'))) π)))

    layE : (i : ℕᵉ) (gb : Gb i) (gs : Gs i) (h : R1 i gb gs) (λ' : Ps i gs) → Pt ⌈ i ⌉ (layT i gb gs h λ') ≃ Tops i gb gs h λ'
    layE zero    gb gs h       λ' = ≃-refl
    layE (suc i) gb gs (h , r) λ' =
        snocE ⌈ i ⌉ (layT i (prb i gb) (prs i gs) h (fst (fst (sts i gs) λ')))
              (λ π → Top i gb (inv (E i (prb i gb) (prs i gs) h)
                                   (fst (fst (sts i gs) λ') , fst (layE i (prb i gb) (prs i gs) h (fst (fst (sts i gs) λ'))) π)))
      ● Σ-base (layE i (prb i gb) (prs i gs) h (fst (fst (sts i gs) λ')))
               (λ τ → Top i gb (inv (E i (prb i gb) (prs i gs) h) (fst (fst (sts i gs) λ') , τ)))

  -- The cells of a cone (Etop's right-hand side) as a Tel of length ⌈ i ⌉ + 1.
  layC : (i : ℕᵉ) (gb : Gb (suc i)) (gs : Gs i) (h : R1 i (prb i gb) gs) (λ' : Ps i gs) → Tel (suc ⌈ i ⌉)
  layC i gb gs h λ' =
    snoc ⌈ i ⌉ (layT i (prb i gb) gs h λ')
         (λ π → Top i gb (inv (E i (prb i gb) gs h) (λ' , fst (layE i (prb i gb) gs h λ') π)))

  layCE : (i : ℕᵉ) (gb : Gb (suc i)) (gs : Gs i) (h : R1 i (prb i gb) gs) (λ' : Ps i gs)
        → Pt (suc ⌈ i ⌉) (layC i gb gs h λ')
        ≃ Σ (Tops i (prb i gb) gs h λ') (λ τ → Top i gb (inv (E i (prb i gb) gs h) (λ' , τ)))
  layCE i gb gs h λ' =
      snocE ⌈ i ⌉ (layT i (prb i gb) gs h λ')
            (λ π → Top i gb (inv (E i (prb i gb) gs h) (λ' , fst (layE i (prb i gb) gs h λ') π)))
    ● Σ-base (layE i (prb i gb) gs h λ') (λ τ → Top i gb (inv (E i (prb i gb) gs h) (λ' , τ)))
