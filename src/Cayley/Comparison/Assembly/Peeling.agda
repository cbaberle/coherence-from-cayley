{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- Given (R1) and (R2) at each level, a telescope of cells splits into the
-- cells of the lower data and, for each top simplex, the cells of its cone.
--
-- The pointwise cells of the Cayley side form a telescope by level over a
-- base (the source, target and Ω points of the signature context;
-- CayleySide.PointwiseCells's Cellsᴾ (suc k) γ = Σ (Cellsᴾ k (fst γ)) (CellP
-- k …)), and each level splits into the words rooted at the top object and
-- the rest (Assembly.PeelingLevel.topSplit;
-- Support.RootedWords.Roots.Sep.sepE at level 0).  Each level's type reads
-- the whole point below it, so the split of one level does not split the
-- telescope.  Two hypotheses do:
--
--   Peel.R1   (R1) at every level, the rest part at a big point is the
--             small level at the projected point;
--   Eval.R2   (R2) at every level, the top part at a big point is a
--             product over the top simplices x of the top part of the
--             ⊤-model (the top type replaced by the unit, the top face
--             maps by their values at x) at the point evaluated at x.
--
-- Both are towers: the projection (and the evaluation) at level i + 1
-- is built from the equivalences at the levels below, so the hypothesis
-- at level i is stated at the point they produce.  This is how
-- naturality of a dependent telescope is stated: a morphism of
-- telescopes, level by level.
--
--   Peel.E   : Pb i ≃ Σ (Ps i). Tops i    (the top parts over the small
--                                          point)
--   Eval.EvE : TopsX i λ ≃ (x : I) → Tops⊤ x i λ
--
-- Together they give PX i ≃ Σ (λ : Ps i). (x : I) → Tops⊤ x i λ, the
-- telescope part of Σ (L : Dataᴾ k). Σ X. (X → Cone L): the cone is the
-- ⊤-model's top telescope over L.  Plain HoTT over outer levels; generic in
-- every type.
------------------------------------------------------------------------

module Cayley.Comparison.Assembly.Peeling where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences using (Σ-fib ; Σ-base ; trE ; ×-equiv)
open import Cayley.Correctness.Translation.Words using (ℕᵉ ; zero ; suc)

------------------------------------------------------------------------
-- Generic equivalences.

Σ⊤ : {A : Set} → Σ A (λ _ → ⊤) ≃ A
Σ⊤ = fst , qinv→isEquiv (λ a → a , tt) (λ _ → refl) (λ _ → refl)

reassoc : {A : Set} {T As : A → Set} {Tp : (a : A) → T a → Set}
        → Σ (Σ A T) (λ μ → Tp (fst μ) (snd μ) × As (fst μ))
        ≃ Σ (Σ A As) (λ la → Σ (T (fst la)) (Tp (fst la)))
reassoc = (λ { ((a , τ) , (p , s)) → (a , s) , (τ , p) })
        , qinv→isEquiv (λ { ((a , s) , (τ , p)) → (a , τ) , (p , s) }) (λ _ → refl) (λ _ → refl)

-- A Σ over the points of a Π, and a Π of Σ's.
ΠΣ : {I : Set} {A : I → Set} {B : (x : I) → A x → Set}
   → Σ ((x : I) → A x) (λ f → (x : I) → B x (f x)) ≃ ((x : I) → Σ (A x) (B x))
ΠΣ = (λ { (f , g) x → f x , g x }) , qinv→isEquiv (λ h → (λ x → fst (h x)) , (λ x → snd (h x))) (λ _ → refl) (λ _ → refl)

------------------------------------------------------------------------
-- A telescope over a base, peeled against a smaller one (R1).

module Peel
  -- The bases, with their projections.
  (Gb : ℕᵉ → Set) (prb : (i : ℕᵉ) → Gb (suc i) → Gb i)
  (Gs : ℕᵉ → Set) (prs : (i : ℕᵉ) → Gs (suc i) → Gs i)
  -- The big telescope.
  (Pb : (i : ℕᵉ) → Gb i → Set) (Ab : (i : ℕᵉ) (g : Gb (suc i)) → Pb i (prb i g) → Set)
  (stb : (i : ℕᵉ) (g : Gb (suc i)) → Pb (suc i) g ≃ Σ (Pb i (prb i g)) (Ab i g))
  (zb : (g : Gb zero) → Pb zero g ≃ ⊤)
  -- The small telescope.
  (Ps : (i : ℕᵉ) → Gs i → Set) (As : (i : ℕᵉ) (g : Gs (suc i)) → Ps i (prs i g) → Set)
  (sts : (i : ℕᵉ) (g : Gs (suc i)) → Ps (suc i) g ≃ Σ (Ps i (prs i g)) (As i g))
  (zs : (g : Gs zero) → Ps zero g ≃ ⊤)
  -- Each big level, split into its top part and the rest.
  (Top Rest : (i : ℕᵉ) (g : Gb (suc i)) → Pb i (prb i g) → Set)
  (spl : (i : ℕᵉ) (g : Gb (suc i)) (π : Pb i (prb i g)) → Ab i g π ≃ (Top i g π × Rest i g π))
  where

  mutual
    -- (R1) below level i: at every level, the rest part is the small
    -- level at the projected point.
    R1 : (i : ℕᵉ) → Gb i → Gs i → Set
    R1 zero    gb gs = ⊤
    R1 (suc i) gb gs =
      Σ (R1 i (prb i gb) (prs i gs)) (λ h →
        (π : Pb i (prb i gb)) → Rest i gb π ≃ As i gs (fst (fst (E i (prb i gb) (prs i gs) h) π)))

    -- The top parts, as a telescope over the small points.
    Tops : (i : ℕᵉ) (gb : Gb i) (gs : Gs i) → R1 i gb gs → Ps i gs → Set
    Tops zero    gb gs h       λ' = ⊤
    Tops (suc i) gb gs (h , r) λ' =
      Σ (Tops i (prb i gb) (prs i gs) h (fst (fst (sts i gs) λ')))
        (λ τ → Top i gb (inv (E i (prb i gb) (prs i gs) h) (fst (fst (sts i gs) λ') , τ)))

    -- The big telescope is the small one with the top parts over it.
    E : (i : ℕᵉ) (gb : Gb i) (gs : Gs i) (h : R1 i gb gs) → Pb i gb ≃ Σ (Ps i gs) (Tops i gb gs h)
    E zero    gb gs h       = zb gb ● ≃-sym (Σ⊤ ● zs gs)
    E (suc i) gb gs (h , r) =
        stb i gb
      ● Σ-fib (λ π → spl i gb π
                   ● ×-equiv (trE (Top i gb) (sym (inv-η (E i (prb i gb) (prs i gs) h) π))) (r π))
      ● Σ-base (E i (prb i gb) (prs i gs) h)
               (λ μ → Top i gb (inv (E i (prb i gb) (prs i gs) h) μ) × As i gs (fst μ))
      ● reassoc
      ● ≃-sym (Σ-base (sts i gs)
                 (λ la → Σ (Tops i (prb i gb) (prs i gs) h (fst la))
                           (λ τ → Top i gb (inv (E i (prb i gb) (prs i gs) h) (fst la , τ)))))

  -- One more big level than small ones, whose rest is contractible (the
  -- small graph has no words that long): the big telescope is the small
  -- one with, over it, the top parts including the last level.
  Etop : (i : ℕᵉ) (gb : Gb (suc i)) (gs : Gs i) (h : R1 i (prb i gb) gs)
       → ((π : Pb i (prb i gb)) → isContr (Rest i gb π))
       → Pb (suc i) gb
       ≃ Σ (Ps i gs) (λ λ' → Σ (Tops i (prb i gb) gs h λ')
                                (λ τ → Top i gb (inv (E i (prb i gb) gs h) (λ' , τ))))
  Etop i gb gs h c =
      stb i gb
    ● Σ-fib (λ π → spl i gb π
                 ● ×-equiv (trE (Top i gb) (sym (inv-η (E i (prb i gb) gs h) π))) (contr⊤ (c π))
                 ● ×⊤)
    ● Σ-base (E i (prb i gb) gs h) (λ μ → Top i gb (inv (E i (prb i gb) gs h) μ))
    ● Σassoc
    where
      contr⊤ : {A : Set} → isContr A → A ≃ ⊤
      contr⊤ (a , p) = (λ _ → tt) , qinv→isEquiv (λ _ → a) p (λ _ → refl)

      ×⊤ : {A : Set} → (A × ⊤) ≃ A
      ×⊤ = fst , qinv→isEquiv (λ a → a , tt) (λ _ → refl) (λ _ → refl)

      Σassoc : {A : Set} {B : A → Set} {C : (a : A) → B a → Set}
             → Σ (Σ A B) (λ μ → C (fst μ) (snd μ)) ≃ Σ A (λ a → Σ (B a) (C a))
      Σassoc = (λ { ((a , b) , c) → a , b , c }) , qinv→isEquiv (λ { (a , b , c) → (a , b) , c }) (λ _ → refl) (λ _ → refl)

------------------------------------------------------------------------
-- Evaluation at the top simplices (R2).  The X-model (top type I) and,
-- for each x : I, the ⊤-model at x, are peeled against the same small
-- telescope; the top parts of the X-model are products over x of those
-- of the ⊤-models.

module Eval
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
  -- The ⊤-models, one for each top simplex x (on a common base).
  (G⊤ : ℕᵉ → Set) (pr⊤ : (i : ℕᵉ) → G⊤ (suc i) → G⊤ i)
  (P⊤ : I → (i : ℕᵉ) → G⊤ i → Set) (A⊤ : (x : I) (i : ℕᵉ) (g : G⊤ (suc i)) → P⊤ x i (pr⊤ i g) → Set)
  (st⊤ : (x : I) (i : ℕᵉ) (g : G⊤ (suc i)) → P⊤ x (suc i) g ≃ Σ (P⊤ x i (pr⊤ i g)) (A⊤ x i g))
  (z⊤ : (x : I) (g : G⊤ zero) → P⊤ x zero g ≃ ⊤)
  (Top⊤ Rest⊤ : (x : I) (i : ℕᵉ) (g : G⊤ (suc i)) → P⊤ x i (pr⊤ i g) → Set)
  (spl⊤ : (x : I) (i : ℕᵉ) (g : G⊤ (suc i)) (π : P⊤ x i (pr⊤ i g)) → A⊤ x i g π ≃ (Top⊤ x i g π × Rest⊤ x i g π))
  where

  module PX = Peel GX prX Gs prs PX AX stX zX Ps As sts zs TopX RestX splX
  module P⊤ (x : I) = Peel G⊤ pr⊤ Gs prs (P⊤ x) (A⊤ x) (st⊤ x) (z⊤ x) Ps As sts zs (Top⊤ x) (Rest⊤ x) (spl⊤ x)

  mutual
    -- (R2) below level i: at every level, the top part of the X-model is
    -- the product over x of the top parts of the ⊤-models, at the point
    -- evaluated at x.
    R2 : (i : ℕᵉ) (gX : GX i) (g⊤ : G⊤ i) (gs : Gs i)
       → PX.R1 i gX gs → ((x : I) → P⊤.R1 x i g⊤ gs) → Set
    R2 zero    gX g⊤ gs hX       h⊤ = ⊤
    R2 (suc i) gX g⊤ gs (hX , rX) h⊤ =
      Σ (R2 i (prX i gX) (pr⊤ i g⊤) (prs i gs) hX (λ x → fst (h⊤ x))) (λ g →
        (λ' : Ps i (prs i gs)) (τ : PX.Tops i (prX i gX) (prs i gs) hX λ')
        → TopX i gX (inv (PX.E i (prX i gX) (prs i gs) hX) (λ' , τ))
        ≃ ((x : I) → Top⊤ x i g⊤ (inv (P⊤.E x i (pr⊤ i g⊤) (prs i gs) (fst (h⊤ x)))
                                       (λ' , fst (EvE i (prX i gX) (pr⊤ i g⊤) (prs i gs) hX (λ x → fst (h⊤ x)) g λ') τ x))))

    EvE : (i : ℕᵉ) (gX : GX i) (g⊤ : G⊤ i) (gs : Gs i) (hX : PX.R1 i gX gs) (h⊤ : (x : I) → P⊤.R1 x i g⊤ gs)
        → R2 i gX g⊤ gs hX h⊤ → (λ' : Ps i gs) → PX.Tops i gX gs hX λ' ≃ ((x : I) → P⊤.Tops x i g⊤ gs (h⊤ x) λ')
    EvE zero    gX g⊤ gs hX        h⊤ g       λ' = (λ _ _ → tt) , qinv→isEquiv (λ _ → tt) (λ _ → refl) (λ _ → refl)
    EvE (suc i) gX g⊤ gs (hX , rX) h⊤ (g , q) λ' =
        Σ-fib (λ τ → q (fst (fst (sts i gs) λ')) τ)
      ● Σ-base (EvE i (prX i gX) (pr⊤ i g⊤) (prs i gs) hX (λ x → fst (h⊤ x)) g (fst (fst (sts i gs) λ')))
               (λ f → (x : I) → Top⊤ x i g⊤ (inv (P⊤.E x i (pr⊤ i g⊤) (prs i gs) (fst (h⊤ x)))
                                                   (fst (fst (sts i gs) λ') , f x)))
      ● ΠΣ
