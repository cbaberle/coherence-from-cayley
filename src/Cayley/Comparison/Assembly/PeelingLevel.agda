{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- At one level, the cells split into the words that start at the top object
-- and the others, and the former are a product over the top simplices.
--
-- At each top simplex x, that factor is a product over the chains θ₁ :: w of
-- the cell over the fat cones of the chain whose top label is x.
--
--   fibΠ      a Π over a type is a Π over a map's values and its fibres
--             (no equivalence needed);
--   topLeafE  at the top root, the leaf of the longer word (a Π over its
--             fat cones, PtWords.LS) is a Π over the top label x of the
--             leaf over the fat cones with top label x (FibLeaf);
--   topE      the top-rooted factor of Support.RootedWords.Roots.rootE is
--             (x : Q top tt) → SrcL … (FibLeaf … x): the top simplex
--             outermost (SrcL-Π), the chains θ₁ :: w inside;
--   topSplit  CellP (suc n) ≃ (x ↦ the chains through x) × (the words
--             with any other root) (Support.RootedWords.Roots.Sep.sepE);
--   single    the fat cones of a chain with top label x form a
--             contractible type (the single cone of x), given the root
--             equivalence of the lifts that SrcL threads (rootZ, rootS).
--
-- The split is of one level only.  The levels form a telescope
-- (PtWords.Cellsᴾ), in which each level's type reads the relational point of
-- all lower levels, and the maps F and φ, at every word.  So the split of
-- the whole telescope needs (R1) and (R2) (Assembly.Peeling).
------------------------------------------------------------------------

module Cayley.Comparison.Assembly.PeelingLevel where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences using (Π-fib ; Σ-base ; ×-equiv)
open import Cayley.Foundations.IteratedIdentity using (contr-≃)
open import Cayley.Comparison.LowDegrees.Degree4.FaceContraction using (contrL)
open import Cayley.Instances.SimplexStructure using (Dec)
open import Cayley.Correctness.Syntax.Base using (module Syntax)
open Syntax using (Con ; Ty ; hom ; Π ; Πo ; oz ; oso)
open import Cayley.Correctness.Translation.Words using (ℕᵉ ; suc ; _▷W_ ; fstW ; ΠW)
open import Cayley.Correctness.Translation.Tower using (Lvl ; module Lvl ; tower)
open import Cayley.Correctness.Translation.Levels using (Γₖ ; Aₖ)
open import Cayley.Correctness.Translation.CellShapes using (Tw)
open import Cayley.Correctness.Syntax.RelationalModel using (module RelModel)
import Cayley.Recursion.Step as RCo
import Cayley.Correctness.NormalForms.Main as NC
open import Cayley.Comparison.CayleySide.LetterContraction using (module Letters)
open import Cayley.Comparison.CayleySide.PointwiseGeneric using (module Pointwise)
open import Cayley.Comparison.CayleySide.PointwiseCells using (module PtWords ; rootS)
open import Cayley.Comparison.Support.RootedWords using (module Roots ; module Split)

------------------------------------------------------------------------
-- Generic lemmas.

-- A Π over a type, as a Π over the values of a map and its fibres.
fibΠ : {A X : Set} (f : A → X) (P : A → Set) → ((a : A) → P a) ≃ ((x : X) (a : A) → f a ≡ x → P a)
fibΠ {A} {X} f P = (λ g x a _ → g a) , qinv→isEquiv (λ k a → k (f a) a refl) (λ _ → refl) ε
  where
    lem : (k : (x : X) (a : A) → f a ≡ x → P a) (a : A) {x : X} (p : f a ≡ x) → k (f a) a refl ≡ k x a p
    lem k a refl = refl

    ε : (k : (x : X) (a : A) → f a ≡ x → P a) → (λ x a _ → k (f a) a refl) ≡ k
    ε k = funext λ x → funext λ a → funext λ p → lem k a p

swap₂ : {A X : Set} {P : A → X → Set} → ((a : A) (x : X) → P a x) ≃ ((x : X) (a : A) → P a x)
swap₂ = (λ g x a → g a x) , qinv→isEquiv (λ k a x → k x a) (λ _ → refl) (λ _ → refl)

-- The fibres of an equivalence are contractible.
fib-contr : {A X : Set} (f : A → X) → isEquiv f → (x : X) → isContr (Σ A (λ a → f a ≡ x))
fib-contr f fE x = contr-≃ (Σ-base (f , fE) (λ x' → x' ≡ x)) (contrL x)

------------------------------------------------------------------------
-- At a fixed type of objects, with a chosen top object.

module Peel {Ob : Set} (H : Ob → Ob → Set) (m : (a b c : Ob) → H b c → H a b → H a c)
            (Q : Ob → ⊤ → Set)
            (F : (a b : Ob) → H a b → RCo.Fam Ob Q a b)
            (φ : (a b c : Ob) (g : H b c) (f : H a b)
               → F a c (m a b c g f) ≡ RCo.famcomp Ob Q a b c (F b c g) (F a b f))
            (dec : (x y : Ob) → Dec (x ≡ y)) (top : Ob) where

  open RelModel H (RCo.Fam Ob Q) m (RCo.famcomp Ob Q) F φ
  open Letters H (RCo.Fam Ob Q) m (RCo.famcomp Ob Q) F φ using (rᴿ)
  open Pointwise H m Q F φ using (module Ω ; PtTw)
  open Ω using (ΩC ; Ωo)
  open PtWords H m Q F φ
  open Roots H m Q F φ using (SrcL-fib ; SrcL-Π ; RootLeaf ; module Sep)
  open Sep dec top using (sepE)
  open Split dec top using (Off)

  -- The leaf over the fat cones of the chain θ₁ :: w whose top label is x.
  FibLeaf : (j : ℕᵉ) {Γ : Con} (B : Ty (Γ ▷W suc j)) (t : Tw (fstW (suc j)) B) → Q top tt
          → Leaf j (Πo (Π (hom oz (oso (fstW j))) B))
  FibLeaf j B t x w₁ w₂ wᵣ L ext d₁ =
    (θ₁ : H top (I₁.⟦ fstW j ⟧o w₁)) (l : LS L ext (fstW j) (hᴿ j wᵣ θ₁)) → fst (snd l) ≡ x
    → PtTw t ((wᵣ , refl) , rᴿ refl (⟦ fstW j ⟧oᴿ wᵣ) θ₁) (extS j ext (hᴿ j wᵣ θ₁) l) (d₁ top θ₁)

  -- At the top root, the leaf is a Π over the top label.
  topLeafE : (j : ℕᵉ) {Γ : Con} (B : Ty (Γ ▷W suc j)) (t : Tw (fstW (suc j)) B)
             (w₁ : I₁.⟦ Γ ▷W j ⟧C) (w₂ : I₂.⟦ Γ ▷W j ⟧C) (wᵣ : ⟦ Γ ▷W j ⟧Cᴿ w₁ w₂)
             (L : Set) (ext : L → ΩC (Γ ▷W j) w₂) (d₁ : I₁.⟦ Πo (Π (hom oz (oso (fstW j))) B) ⟧T w₁)
           → RootLeaf j B (PtLeaf (suc j) t) top w₁ w₂ wᵣ L ext d₁
           ≃ ((x : Q top tt) → FibLeaf j B t x w₁ w₂ wᵣ L ext d₁)
  topLeafE j B t w₁ w₂ wᵣ L ext d₁ =
      Π-fib (λ θ₁ → fibΠ (λ (l : LS L ext (fstW j) (hᴿ j wᵣ θ₁)) → fst (snd l)) _)
    ● swap₂

  -- The top-rooted factor: the top simplex outermost.
  topE : (j : ℕᵉ) {Γ : Con} (B : Ty (Γ ▷W suc j)) (t : Tw (fstW (suc j)) B)
       → {γ₁ : I₁.⟦ Γ ⟧C} {γ₂ : I₂.⟦ Γ ⟧C} (γᵣ : ⟦ Γ ⟧Cᴿ γ₁ γ₂) (L₀ : Set) (ext₀ : L₀ → ΩC Γ γ₂)
         (c₁ : I₁.⟦ ΠW (suc j) B ⟧T γ₁)
       → SrcL j (Πo (Π (hom oz (oso (fstW j))) B)) (RootLeaf j B (PtLeaf (suc j) t) top) γᵣ L₀ ext₀ c₁
       ≃ ((x : Q top tt) → SrcL j (Πo (Π (hom oz (oso (fstW j))) B)) (FibLeaf j B t x) γᵣ L₀ ext₀ c₁)
  topE j B t γᵣ L₀ ext₀ c₁ =
      SrcL-fib j (Πo (Π (hom oz (oso (fstW j))) B))
               (RootLeaf j B (PtLeaf (suc j) t) top)
               (λ w₁ w₂ wᵣ L ext d₁ → (x : Q top tt) → FibLeaf j B t x w₁ w₂ wᵣ L ext d₁)
               (topLeafE j B t) γᵣ L₀ ext₀ c₁
    ● SrcL-Π j (Πo (Π (hom oz (oso (fstW j))) B)) (Q top tt) (λ x → FibLeaf j B t x) γᵣ L₀ ext₀ c₁

  ----------------------------------------------------------------------
  -- At the Cayley side's cells of level n + 1.

  module AtLevel (n : ℕᵉ) where

    private
      j : ℕᵉ
      j = Lvl.m (tower n)

      B' : Ty (Γₖ (suc n) ▷W suc j)
      B' = Lvl.B (tower (suc n))

      Bₒ : Ty (Γₖ (suc n) ▷W j)
      Bₒ = Πo (Π (hom oz (oso (fstW j))) B')

    -- The chains through the top simplex x, and the words with any
    -- other root.
    TopPart : {γ₁ : I₁.⟦ Γₖ (suc n) ⟧C} {γ₂ : I₂.⟦ Γₖ (suc n) ⟧C} → ⟦ Γₖ (suc n) ⟧Cᴿ γ₁ γ₂
            → ΩC (Γₖ (suc n)) γ₂ → I₁.⟦ Aₖ (suc n) ⟧T γ₁ → Set
    TopPart γᵣ ω₀ c₁ = (x : Q top tt) → SrcL j Bₒ (FibLeaf j B' (NC.bodyTw (suc n)) x) γᵣ ⊤ (λ _ → ω₀) c₁

    RestPart : {γ₁ : I₁.⟦ Γₖ (suc n) ⟧C} {γ₂ : I₂.⟦ Γₖ (suc n) ⟧C} → ⟦ Γₖ (suc n) ⟧Cᴿ γ₁ γ₂
             → ΩC (Γₖ (suc n)) γ₂ → I₁.⟦ Aₖ (suc n) ⟧T γ₁ → Set
    RestPart γᵣ ω₀ c₁ = Off (λ y → SrcL j Bₒ (RootLeaf j B' (PtLeaf (suc j) (NC.bodyTw (suc n))) y) γᵣ ⊤ (λ _ → ω₀) c₁)

    topSplit : {γ₁ : I₁.⟦ Γₖ (suc n) ⟧C} {γ₂ : I₂.⟦ Γₖ (suc n) ⟧C} (γᵣ : ⟦ Γₖ (suc n) ⟧Cᴿ γ₁ γ₂)
               (ω₀ : ΩC (Γₖ (suc n)) γ₂) (c₁ : I₁.⟦ Aₖ (suc n) ⟧T γ₁)
             → CellP (suc n) γᵣ ω₀ c₁ ≃ (TopPart γᵣ ω₀ c₁ × RestPart γᵣ ω₀ c₁)
    topSplit γᵣ ω₀ c₁ =
        sepE j B' (PtLeaf (suc j) (NC.bodyTw (suc n))) γᵣ ⊤ (λ _ → ω₀) c₁
      ● ×-equiv (topE j B' (NC.bodyTw (suc n)) γᵣ ⊤ (λ _ → ω₀) c₁) ≃-refl

  ----------------------------------------------------------------------
  -- The single cone: the fat cones of a chain with a given top label
  -- form a contractible type, given the root equivalence of the lifts.

  single : (j : ℕᵉ) {Γ : Con} {w₁ : I₁.⟦ Γ ▷W j ⟧C} {w₂ : I₂.⟦ Γ ▷W j ⟧C} (wᵣ : ⟦ Γ ▷W j ⟧Cᴿ w₁ w₂)
           (L : Set) (ext : L → ΩC (Γ ▷W j) w₂) → isEquiv (λ l → Ωo (fstW j) (ext l))
         → (θ₁ : H top (I₁.⟦ fstW j ⟧o w₁)) (x : Q top tt)
         → isContr (Σ (LS L ext (fstW j) (hᴿ j wᵣ θ₁)) (λ l → fst (snd l) ≡ x))
  single j wᵣ L ext rE θ₁ x =
    fib-contr (λ (l : LS L ext (fstW j) (hᴿ j wᵣ θ₁)) → fst (snd l))
              (rootS (λ l → Ωo (fstW j) (ext l)) rE (λ ŵx → hᴿ j wᵣ θ₁ tt ŵx)) x
