{-# OPTIONS --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- The level-0 data of degree M + 1 split at the top object: the lower data,
-- a type of new simplices, and for each of them its labels and paths.
--
-- This is the part of the first peel that concerns the types of simplices,
-- the face maps, and the functoriality witnesses.
--
-- Over any families Λ (the cells of the lower data) and Cl (the cells of
-- the cone of a top simplex, with top data t, p, over the lower cells λ):
--
--   splitE : Σ X. Σ F. Σ φ. Body (X fzero) X' T' Fs Pp φs
--          ≃ Σ (L : Σ Xs. Σ Fs. Σ φs. Λ). Σ X₀. X₀ → Σ t. Σ p. Cl L t p
--
-- with Body X₀ Xs T Fs Pp φs = Σ λ. (x : X₀) → Cl Xs Fs φs (T x) (Pp x) λ,
-- and X', T', Fs, Pp, φs the restrictions of X, F, φ to the lower objects
-- and to the top object (spelled as Assembly.PeelingInstance.Models.AtX
-- spells them: Fs, φs, Ftx, φtx).  Every forward map is a restriction, so
-- the composite computes: the lower data of (X, F, φ, c) is its restriction,
-- the new simplices are X fzero, and the cone of x is (Ftx x, φtx x, c x).
--
-- Plain; no parameters beyond M, Λ and Cl.
------------------------------------------------------------------------

open import Agda.Builtin.Nat using () renaming (Nat to ℕ)

module Cayley.Comparison.Assembly.LevelZeroSplit (M : ℕ) where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences using (Σ-base ; Σ-fib)
open import Cayley.Instances.SemiSimplicialTypes using (<-trans ; fzero ; fsuc)
open import Cayley.Comparison.CayleySide.TruncatedData using (Ob ; <-irrefl ; deg-bound)
import Cayley.Comparison.CayleySide.TruncatedTypes as SL
import Cayley.Recursion.Step as RCo
open import Cayley.Comparison.Assembly.ConeGraphs M (suc M) using (Gr ; Gr-comp)

ObB ObS : Set
ObB = Ob (suc M)
ObS = Ob M

module B = SL (suc M)
module S = SL M

------------------------------------------------------------------------
-- The types.

BigF : (ObB → Set) → Set
BigF X = (a b : ObB) → B.Δ≤ a b → RCo.Fam ObB {⊤} (λ a _ → X a) a b

Bigφ : (X : ObB → Set) → BigF X → Set
Bigφ X F = (a b c : ObB) (g : B.Δ≤ b c) (f : B.Δ≤ a b)
         → F a c (B.Δ≤-comp a b c g f) ≡ RCo.famcomp ObB {⊤} (λ a _ → X a) a b c (F b c g) (F a b f)

SmallF : (ObS → Set) → Set
SmallF Xs = (a b : ObS) → S.Δ≤ a b → RCo.Fam ObS {⊤} (λ a _ → Xs a) a b

Smallφ : (Xs : ObS → Set) → SmallF Xs → Set
Smallφ Xs Fs = (a b c : ObS) (g : S.Δ≤ b c) (f : S.Δ≤ a b)
             → Fs a c (S.Δ≤-comp a b c g f) ≡ RCo.famcomp ObS {⊤} (λ a _ → Xs a) a b c (Fs b c g) (Fs a b f)

-- The top data of a cone (Assembly.PeelingInstance.TopModel M (M+1)'s Ftop
-- and φtop).
Ftop : (ObS → Set) → Set
Ftop Xs = (b : ObS) → Gr fzero (fsuc b) → Xs b

φtop : (Xs : ObS → Set) (Fs : SmallF Xs) → Ftop Xs → Set
φtop Xs Fs t = (b c : ObS) (g : S.Δ≤ b c) (f : Gr fzero (fsuc b))
             → t c (Gr-comp fzero (fsuc b) (fsuc c) g f) ≡ Fs b c g tt (t b f)

PφT : (X₀ : Set) (Xs : ObS → Set) → (X₀ → Ftop Xs) → SmallF Xs → Set
PφT X₀ Xs T Fs = ((x : X₀) → φtop Xs Fs (T x)) × Smallφ Xs Fs

------------------------------------------------------------------------
-- The restrictions (Assembly.PeelingInstance.Models.AtX's Fs, φs, Ftx, φtx).

rXs : (ObB → Set) → ObS → Set
rXs X a = X (fsuc a)

rFs : (X : ObB → Set) → BigF X → SmallF (rXs X)
rFs X F a b f = F (fsuc a) (fsuc b) f

rφs : (X : ObB → Set) (F : BigF X) → Bigφ X F → Smallφ (rXs X) (rFs X F)
rφs X F φ a b c g f = φ (fsuc a) (fsuc b) (fsuc c) g f

rFt : (X : ObB → Set) → BigF X → X fzero → Ftop (rXs X)
rFt X F x b h = F fzero (fsuc b) h tt x

rφt : (X : ObB → Set) (F : BigF X) → Bigφ X F → (x : X fzero) → φtop (rXs X) (rFs X F) (rFt X F x)
rφt X F φ x b c g f = happly (happly (φ fzero (fsuc b) (fsuc c) g f) tt) x

------------------------------------------------------------------------
-- The empty homs.

private
  top-top : B.Δ≤ fzero fzero → ⊥
  top-top h = <-irrefl (snd (snd h))

  noUp : (a : ObS) → B.Δ≤ (fsuc a) fzero → ⊥
  noUp a h = <-irrefl (<-trans (snd (snd h)) (deg-bound M a))

  -- funext twice undoes happly twice (the inner variable at the unit).
  fe2 : {Y Z : Set} {f g : ⊤ → Y → Z} (p : f ≡ g)
      → funext (λ u → funext (λ x → happly (happly p tt) x)) ≡ p
  fe2 p = ap funext (funext (λ u → inv-η (happly , funext-isEquiv) (happly p u)))
        ∙ inv-η (happly , funext-isEquiv) p

  -- happly twice undoes funext twice.
  hf2 : {Y Z : Set} {f g : ⊤ → Y → Z} (H : (u : ⊤) (x : Y) → f u x ≡ g u x) (x : Y)
      → happly (happly (funext (λ u → funext (H u))) tt) x ≡ H tt x
  hf2 H x = ap (λ k → happly (k tt) x) (happly-funext (λ u → funext (H u)))
          ∙ happly (happly-funext (H tt)) x

------------------------------------------------------------------------
-- The objects.

ext : Set → (ObS → Set) → ObB → Set
ext X₀ Xs fzero    = X₀
ext X₀ Xs (fsuc a) = Xs a

eX : (ObB → Set) ≃ (Set × (ObS → Set))
eX = (λ X → X fzero , rXs X)
   , qinv→isEquiv (λ p → ext (fst p) (snd p))
       (λ X → funext (λ { fzero → refl ; (fsuc a) → refl }))
       (λ _ → refl)

------------------------------------------------------------------------
-- The face maps: the top ones, curried at the top simplex, and the rest.

module _ (X : ObB → Set) where

  asmF : (X fzero → Ftop (rXs X)) → SmallF (rXs X) → BigF X
  asmF T Fs fzero    fzero    h     = ⊥-elim (top-top h)
  asmF T Fs fzero    (fsuc b) h u x = T x b h
  asmF T Fs (fsuc a) fzero    h     = ⊥-elim (noUp a h)
  asmF T Fs (fsuc a) (fsuc b) h     = Fs a b h

  eF : BigF X ≃ ((X fzero → Ftop (rXs X)) × SmallF (rXs X))
  eF = (λ F → (λ x → rFt X F x) , rFs X F)
     , qinv→isEquiv (λ TF → asmF (fst TF) (snd TF))
         (λ F → funext (λ a → funext (λ b → funext (lem F a b))))
         (λ _ → refl)
    where
      lem : (F : BigF X) (a b : ObB) (h : B.Δ≤ a b) → asmF (λ x → rFt X F x) (rFs X F) a b h ≡ F a b h
      lem F fzero    fzero    h = ⊥-elim (top-top h)
      lem F fzero    (fsuc b) h = refl
      lem F (fsuc a) fzero    h = ⊥-elim (noUp a h)
      lem F (fsuc a) (fsuc b) h = refl

  -- The functoriality witnesses: at the top, pointwise in the top simplex.
  module _ (F : BigF X) where

    asmφ : ((x : X fzero) → φtop (rXs X) (rFs X F) (rFt X F x)) → Smallφ (rXs X) (rFs X F) → Bigφ X F
    asmφ Pp φs fzero    fzero    c        g f = ⊥-elim (top-top f)
    asmφ Pp φs fzero    (fsuc b) fzero    g f = ⊥-elim (noUp b g)
    asmφ Pp φs fzero    (fsuc b) (fsuc c) g f = funext (λ u → funext (λ x → Pp x b c g f))
    asmφ Pp φs (fsuc a) fzero    c        g f = ⊥-elim (noUp a f)
    asmφ Pp φs (fsuc a) (fsuc b) fzero    g f = ⊥-elim (noUp b g)
    asmφ Pp φs (fsuc a) (fsuc b) (fsuc c) g f = φs a b c g f

    fwdφ : Bigφ X F → PφT (X fzero) (rXs X) (λ x → rFt X F x) (rFs X F)
    fwdφ φ = (λ x → rφt X F φ x) , rφs X F φ

    bwdφ : PφT (X fzero) (rXs X) (λ x → rFt X F x) (rFs X F) → Bigφ X F
    bwdφ Pφ = asmφ (fst Pφ) (snd Pφ)

    private
      lemφ : (φ : Bigφ X F) (a b c : ObB) (g : B.Δ≤ b c) (f : B.Δ≤ a b)
           → asmφ (λ x → rφt X F φ x) (rφs X F φ) a b c g f ≡ φ a b c g f
      lemφ φ fzero    fzero    c        g f = ⊥-elim (top-top f)
      lemφ φ fzero    (fsuc b) fzero    g f = ⊥-elim (noUp b g)
      lemφ φ fzero    (fsuc b) (fsuc c) g f = fe2 (φ fzero (fsuc b) (fsuc c) g f)
      lemφ φ (fsuc a) fzero    c        g f = ⊥-elim (noUp a f)
      lemφ φ (fsuc a) (fsuc b) fzero    g f = ⊥-elim (noUp b g)
      lemφ φ (fsuc a) (fsuc b) (fsuc c) g f = refl

      ηφ : (φ : Bigφ X F) → bwdφ (fwdφ φ) ≡ φ
      ηφ φ = funext (λ a → funext (λ b → funext (λ c → funext (λ g → funext (lemφ φ a b c g)))))

      εφ : (Pφ : PφT (X fzero) (rXs X) (λ x → rFt X F x) (rFs X F)) → fwdφ (bwdφ Pφ) ≡ Pφ
      εφ (Pp , φs) =
        ×-path (funext (λ x → funext (λ b → funext (λ c → funext (λ g → funext (λ f →
                  hf2 (λ u x' → Pp x' b c g f) x))))))
               refl

    eφ : Bigφ X F ≃ PφT (X fzero) (rXs X) (λ x → rFt X F x) (rFs X F)
    eφ = fwdφ , qinv→isEquiv bwdφ ηφ εφ

------------------------------------------------------------------------
-- The split, over the cells.

module Over (Λ : (Xs : ObS → Set) (Fs : SmallF Xs) → Smallφ Xs Fs → Set)
            (Cl : (Xs : ObS → Set) (Fs : SmallF Xs) (φs : Smallφ Xs Fs) (t : Ftop Xs) → φtop Xs Fs t → Λ Xs Fs φs → Set) where

  -- The cells of degree M + 1, over the top simplices X₀.
  Body : (X₀ : Set) (Xs : ObS → Set) (T : X₀ → Ftop Xs) (Fs : SmallF Xs) → ((x : X₀) → φtop Xs Fs (T x)) → Smallφ Xs Fs → Set
  Body X₀ Xs T Fs Pp φs = Σ (Λ Xs Fs φs) (λ λ' → (x : X₀) → Cl Xs Fs φs (T x) (Pp x) λ')

  B₃ : Set → (ObS → Set) → Set
  B₃ X₀ Xs = Σ ((X₀ → Ftop Xs) × SmallF Xs) (λ TF →
               Σ (PφT X₀ Xs (fst TF) (snd TF)) (λ Pφ → Body X₀ Xs (fst TF) (snd TF) (fst Pφ) (snd Pφ)))

  -- The lower data, and the cones.
  Low : Set₁
  Low = Σ (ObS → Set) (λ Xs → Σ (SmallF Xs) (λ Fs → Σ (Smallφ Xs Fs) (λ φs → Λ Xs Fs φs)))

  ConeL : Low → Set
  ConeL L = Σ (Ftop (fst L)) (λ t → Σ (φtop (fst L) (fst (snd L)) t) (λ p →
              Cl (fst L) (fst (snd L)) (fst (snd (snd L))) t p (snd (snd (snd L)))))

  Dom : Set₁
  Dom = Σ (ObB → Set) (λ X → Σ (BigF X) (λ F → Σ (Bigφ X F) (λ φ →
          Body (X fzero) (rXs X) (λ x → rFt X F x) (rFs X F) (λ x → rφt X F φ x) (rφs X F φ))))

  reorder : Σ (Set × (ObS → Set)) (λ p → B₃ (fst p) (snd p)) ≃ Σ Low (λ L → Σ Set (λ X₀ → X₀ → ConeL L))
  reorder =
      (λ { ((X₀ , Xs) , (T , Fs) , (Pp , φs) , λ' , c) → (Xs , Fs , φs , λ') , X₀ , (λ x → T x , Pp x , c x) })
    , qinv→isEquiv
        (λ { ((Xs , Fs , φs , λ') , X₀ , k) →
               (X₀ , Xs) , ((λ x → fst (k x)) , Fs) , ((λ x → fst (snd (k x))) , φs) , λ' , (λ x → snd (snd (k x))) })
        (λ _ → refl) (λ _ → refl)

  splitE : Dom ≃ Σ Low (λ L → Σ Set (λ X₀ → X₀ → ConeL L))
  splitE =
      Σ-fib (λ X →
          Σ-fib (λ F → Σ-base (eφ X F) (λ Pφ → Body (X fzero) (rXs X) (λ x → rFt X F x) (rFs X F) (fst Pφ) (snd Pφ)))
        ● Σ-base (eF X) (λ TF → Σ (PφT (X fzero) (rXs X) (fst TF) (snd TF)) (λ Pφ →
                                   Body (X fzero) (rXs X) (fst TF) (snd TF) (fst Pφ) (snd Pφ))))
    ● Σ-base eX (λ p → B₃ (fst p) (snd p))
    ● reorder
