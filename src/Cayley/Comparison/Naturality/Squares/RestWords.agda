{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- The words whose second object is not a given one can be singled out inside
-- the leaf of a Π over words, by a guard.
--
-- Assembly.SecondObject splits a level's top-rooted words by their second
-- object (the root of the shorter word): TopR, the words whose second object
-- is not sec, is Support.RootedWords's Split.Off at sec.  Moving the
-- condition into the leaf lets Squares.RestLevel restrict to the smaller
-- graph.  For any word length k and a model with a top and a second object
-- sec:
--
--   Guard, G∫    a leaf guarded by "the head (first object of the
--                shorter word) is not sec", at the source words and at
--                the ∫-words;
--   OffL         Split.Off at sec moved into the leaf:
--                SrcL k B (Guard K) ≃ Off (λ y → RP k B K y), by cases
--                on k; OffL-β its forward map under the words;
--   GSIL         the guarded leaf's SIL (RestParts.PointwiseCells), from the
--                leaf's: the guards agree along the bridge's object paths;
--   κtop         a cell's words rooted at top, guarded;
--   gather       Assembly.PeelingLevel.topE with the guard: at level n + 1
--                the top label outermost; gather-β, topE-β;
--   claim0, claimS
--                Assembly.SecondObject's TopR of a cell's top part (rootE,
--                topE, rootP) is OffL (and gather) of κtop of the cell, at
--                level 0's shape (refl) and level n + 1's (by cases on k; at
--                suc j a chain of SrcL-Π-fwd, SL-fib-map and SrcL-map-∘
--                whose two ends agree judgmentally);
--   EvW          ∫-cells read at Squares.Division's uncurried words: evI,
--                with evIE (IΠE) and evI-map (IΠ-map).
------------------------------------------------------------------------

module Cayley.Comparison.Naturality.Squares.RestWords where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences using (Π-fib)
open import Cayley.Instances.SimplexStructure using (Dec)
open import Cayley.Correctness.Syntax.Base using (module Syntax ; module Interp)
open Syntax
open import Cayley.Correctness.Translation.Words using (ℕᵉ ; zero ; suc ; _▷W_ ; fstW ; ΠW)
open import Cayley.Correctness.Translation.CellShapes using (Tw)
import Cayley.Recursion.Step as RCo
open import Cayley.Comparison.Support.RootedWords using (module Split ; ¬-isProp)
open import Cayley.Comparison.Assembly.PeelingLevel using () renaming (module Peel to B1P)
open import Cayley.Comparison.Assembly.SecondObject using (module RootP)
open import Cayley.Comparison.Naturality.RestParts.PointwiseCells using (module AtModel)
open import Cayley.Comparison.Naturality.RestParts.Words using (module IPi)
open import Cayley.Comparison.Naturality.Squares.Division using (module Words)

module OffM {Ob : Set} (H : Ob → Ob → Set) (m : (a b c : Ob) → H b c → H a b → H a c)
            (Q : Ob → ⊤ → Set)
            (F : (a b : Ob) → H a b → RCo.Fam Ob Q a b)
            (φ : (a b c : Ob) (g : H b c) (f : H a b)
               → F a c (m a b c g f) ≡ RCo.famcomp Ob Q a b c (F b c g) (F a b f))
            (dec : (x y : Ob) → Dec (x ≡ y)) (top sec : Ob) where

  module M  = AtModel H m Q F φ
  module RP = RootP H m Q F φ
  module Pl = B1P H m Q F φ dec top
  open Split dec sec using (Off)

  ----------------------------------------------------------------------
  -- Guards.

  Guard : (k : ℕᵉ) {Γ : Con} (B : Ty (Γ ▷W k)) → M.Leaf k B → M.Leaf k B
  Guard k B K w₁ w₂ wᵣ L ext d₁ = (M.I₁.⟦ fstW k ⟧o w₁ ≡ sec → ⊥) → K w₁ w₂ wᵣ L ext d₁

  G∫ : (k : ℕᵉ) {Γ : Con} → (M.I∫.⟦ Γ ▷W k ⟧C → Set) → M.I∫.⟦ Γ ▷W k ⟧C → Set
  G∫ k K∫ δ = (fst (M.I∫.⟦ fstW k ⟧o δ) ≡ sec → ⊥) → K∫ δ

  ----------------------------------------------------------------------
  -- Split.Off at sec moved into the leaf.

  OffL : (k : ℕᵉ) {Γ : Con} (B : Ty (Γ ▷W k)) (K : M.Leaf k B)
         {γ₁ : M.I₁.⟦ Γ ⟧C} {γ₂ : M.I₂.⟦ Γ ⟧C} (γᵣ : M.⟦ Γ ⟧Cᴿ γ₁ γ₂) (L₀ : Set) (ext₀ : L₀ → M.ΩC Γ γ₂)
         (c₁ : M.I₁.⟦ ΠW k B ⟧T γ₁)
       → M.SrcL k B (Guard k B K) γᵣ L₀ ext₀ c₁ ≃ Off (λ y → RP.RP k B K γᵣ L₀ ext₀ c₁ y)
  OffL zero B K γᵣ L₀ ext₀ c₁ =
    (λ s y ne b c g f → s y b c g f ne) , qinv→isEquiv (λ r a b c g f ne → r a ne b c g f) (λ _ → refl) (λ _ → refl)
  OffL (suc j) B K γᵣ L₀ ext₀ c₁ =
      M.SrcL-fib j (Πo (Π (hom oz (oso (fstW j))) B)) (M.sucLeaf j B (Guard (suc j) B K))
                 (λ w₁ w₂ wᵣ L ext d₁ → (x : Ob) → (x ≡ sec → ⊥) → M.RootLeaf j B K x w₁ w₂ wᵣ L ext d₁)
                 (λ w₁ w₂ wᵣ L ext d₁ →
                    (λ φ' x ne h → φ' x h ne) , qinv→isEquiv (λ ψ x h ne → ψ x ne h) (λ _ → refl) (λ _ → refl))
                 γᵣ L₀ ext₀ c₁
    ● M.SrcL-Π j (Πo (Π (hom oz (oso (fstW j))) B)) Ob
               (λ x w₁ w₂ wᵣ L ext d₁ → (x ≡ sec → ⊥) → M.RootLeaf j B K x w₁ w₂ wᵣ L ext d₁) γᵣ L₀ ext₀ c₁
    ● Π-fib (λ x → M.SrcL-Π j (Πo (Π (hom oz (oso (fstW j))) B)) (x ≡ sec → ⊥) (λ _ → M.RootLeaf j B K x) γᵣ L₀ ext₀ c₁)

  OffL-β : (j : ℕᵉ) {Γ : Con} (B : Ty (Γ ▷W suc j)) (K : M.Leaf (suc j) B)
           {γ₁ : M.I₁.⟦ Γ ⟧C} {γ₂ : M.I₂.⟦ Γ ⟧C} (γᵣ : M.⟦ Γ ⟧Cᴿ γ₁ γ₂) (L₀ : Set) (ext₀ : L₀ → M.ΩC Γ γ₂)
           (c₁ : M.I₁.⟦ ΠW (suc j) B ⟧T γ₁) (s : M.SrcL (suc j) B (Guard (suc j) B K) γᵣ L₀ ext₀ c₁)
           (y : Ob) (ne : y ≡ sec → ⊥)
         → fst (OffL (suc j) B K γᵣ L₀ ext₀ c₁) s y ne
           ≡ M.SrcL-map j (Πo (Π (hom oz (oso (fstW j))) B)) {M.sucLeaf j B (Guard (suc j) B K)} {M.RootLeaf j B K y}
                        (λ w₁ w₂ wᵣ L ext d₁ k h → k y h ne) γᵣ L₀ ext₀ c₁ s
  OffL-β j B K γᵣ L₀ ext₀ c₁ s y ne =
      M.SrcL-Π-fwd j B₂ (y ≡ sec → ⊥) (λ _ → M.RootLeaf j B K y) γᵣ L₀ ext₀ c₁ (fst Π₁ s₁ y) ne
    ∙ ap (M.SrcL-map j B₂ {K₂ y} {M.RootLeaf j B K y} (λ w₁ w₂ wᵣ L ext d₁ k → k ne) γᵣ L₀ ext₀ c₁)
         ( M.SrcL-Π-fwd j B₂ Ob K₂ γᵣ L₀ ext₀ c₁ s₁ y
         ∙ ap (M.SrcL-map j B₂ {K₁} {K₂ y} (λ w₁ w₂ wᵣ L ext d₁ k → k y) γᵣ L₀ ext₀ c₁)
              (M.SL-fib-map j B₂ (M.sucLeaf j B (Guard (suc j) B K)) K₁ sw γᵣ L₀ ext₀ c₁ s)
         ∙ M.SrcL-map-∘ j B₂ {M.sucLeaf j B (Guard (suc j) B K)} {K₁} {K₂ y} (λ w₁ w₂ wᵣ L ext d₁ k → k y)
                        (λ w₁ w₂ wᵣ L ext d₁ → fst (sw w₁ w₂ wᵣ L ext d₁)) γᵣ L₀ ext₀ c₁ s)
    ∙ M.SrcL-map-∘ j B₂ {M.sucLeaf j B (Guard (suc j) B K)} {K₂ y} {M.RootLeaf j B K y}
                   (λ w₁ w₂ wᵣ L ext d₁ k → k ne) (λ w₁ w₂ wᵣ L ext d₁ k → fst (sw w₁ w₂ wᵣ L ext d₁) k y) γᵣ L₀ ext₀ c₁ s
    where
      B₂ : Ty _
      B₂ = Πo (Π (hom oz (oso (fstW j))) B)

      K₁ : M.Leaf j B₂
      K₁ w₁ w₂ wᵣ L ext d₁ = (x : Ob) → (x ≡ sec → ⊥) → M.RootLeaf j B K x w₁ w₂ wᵣ L ext d₁

      K₂ : Ob → M.Leaf j B₂
      K₂ x w₁ w₂ wᵣ L ext d₁ = (x ≡ sec → ⊥) → M.RootLeaf j B K x w₁ w₂ wᵣ L ext d₁

      sw : (w₁ : M.I₁.⟦ _ ▷W j ⟧C) (w₂ : M.I₂.⟦ _ ▷W j ⟧C) (wᵣ : M.⟦ _ ▷W j ⟧Cᴿ w₁ w₂) (L : Set)
           (ext : L → M.ΩC (_ ▷W j) w₂) (d₁ : M.I₁.⟦ B₂ ⟧T w₁)
         → M.sucLeaf j B (Guard (suc j) B K) w₁ w₂ wᵣ L ext d₁ ≃ K₁ w₁ w₂ wᵣ L ext d₁
      sw w₁ w₂ wᵣ L ext d₁ =
        (λ φ' x ne h → φ' x h ne) , qinv→isEquiv (λ ψ x h ne → ψ x ne h) (λ _ → refl) (λ _ → refl)

      Π₁ = M.SrcL-Π j B₂ Ob K₂ γᵣ L₀ ext₀ c₁
      s₁ = fst (M.SrcL-fib j B₂ (M.sucLeaf j B (Guard (suc j) B K)) K₁ sw γᵣ L₀ ext₀ c₁) s

  ----------------------------------------------------------------------
  -- The guarded leaf's SIL.

  -- Moving a guard along a path of heads (forward map a λ, so that maps
  -- that ignore the guard pass through it judgmentally).
  gE : {a b : Ob} → a ≡ b → {P : Set} → ((a ≡ sec → ⊥) → P) ≃ ((b ≡ sec → ⊥) → P)
  gE e = (λ φ' ne → φ' (λ p → ne (sym e ∙ p)))
       , qinv→isEquiv (λ ψ ne → ψ (λ p → ne (e ∙ p)))
                      (λ φ' → funext (λ ne → ap φ' (¬-isProp _ _)))
                      (λ ψ → funext (λ ne → ap ψ (¬-isProp _ _)))

  GSIL : (k : ℕᵉ) {Γ : Con} (B : Ty (Γ ▷W k)) (K : M.Leaf k B) (K∫ : M.I∫.⟦ Γ ▷W k ⟧C → Set)
       → M.SIL k B K K∫ → M.SIL k B (Guard k B K) (G∫ k K∫)
  GSIL k B K K∫ siL w₁ w₂ wᵣ L ext ρ d₁ =
      Π-fib (λ l → gE (ap fst (M.𝔅o (fstW k) (snd (ρ l))) ∙ sym (M.⟦ fstW k ⟧oᴿ wᵣ)))
    ● ((λ φ' ne l → φ' l ne) , qinv→isEquiv (λ ψ l ne → ψ ne l) (λ _ → refl) (λ _ → refl))
    ● Π-fib (λ ne → siL w₁ w₂ wᵣ L ext ρ d₁)

  ----------------------------------------------------------------------
  -- The words rooted at top, guarded; at level n + 1, the top label
  -- outermost.

  κtop : (k : ℕᵉ) {Γ : Con} (B : Ty (Γ ▷W suc k)) (t : Tw (fstW (suc k)) B)
       → M.LeafMap k (Πo (Π (hom oz (oso (fstW k))) B)) (M.sucLeaf k B (M.PtLeaf (suc k) t))
                   (Guard k (Πo (Π (hom oz (oso (fstW k))) B)) (M.RootLeaf k B (M.PtLeaf (suc k) t) top))
  κtop k B t w₁ w₂ wᵣ L ext d₁ k₀ ne = k₀ top

  gsw : (k : ℕᵉ) {Γ : Con} (B : Ty (Γ ▷W suc k)) (t : Tw (fstW (suc k)) B)
        (w₁ : M.I₁.⟦ Γ ▷W k ⟧C) (w₂ : M.I₂.⟦ Γ ▷W k ⟧C) (wᵣ : M.⟦ Γ ▷W k ⟧Cᴿ w₁ w₂) (L : Set)
        (ext : L → M.ΩC (Γ ▷W k) w₂) (d₁ : M.I₁.⟦ Πo (Π (hom oz (oso (fstW k))) B) ⟧T w₁)
      → Guard k (Πo (Π (hom oz (oso (fstW k))) B)) (M.RootLeaf k B (M.PtLeaf (suc k) t) top) w₁ w₂ wᵣ L ext d₁
      ≃ ((x : Q top tt) → Guard k (Πo (Π (hom oz (oso (fstW k))) B)) (Pl.FibLeaf k B t x) w₁ w₂ wᵣ L ext d₁)
  gsw k B t w₁ w₂ wᵣ L ext d₁ =
      Π-fib (λ ne → Pl.topLeafE k B t w₁ w₂ wᵣ L ext d₁)
    ● ((λ φ' x ne → φ' ne x) , qinv→isEquiv (λ ψ ne x → ψ x ne) (λ _ → refl) (λ _ → refl))

  gather : (k : ℕᵉ) {Γ : Con} (B : Ty (Γ ▷W suc k)) (t : Tw (fstW (suc k)) B)
           {γ₁ : M.I₁.⟦ Γ ⟧C} {γ₂ : M.I₂.⟦ Γ ⟧C} (γᵣ : M.⟦ Γ ⟧Cᴿ γ₁ γ₂) (L₀ : Set) (ext₀ : L₀ → M.ΩC Γ γ₂)
           (c₁ : M.I₁.⟦ ΠW (suc k) B ⟧T γ₁)
         → M.SrcL k (Πo (Π (hom oz (oso (fstW k))) B))
                  (Guard k (Πo (Π (hom oz (oso (fstW k))) B)) (M.RootLeaf k B (M.PtLeaf (suc k) t) top)) γᵣ L₀ ext₀ c₁
         ≃ ((x : Q top tt) → M.SrcL k (Πo (Π (hom oz (oso (fstW k))) B))
                                     (Guard k (Πo (Π (hom oz (oso (fstW k))) B)) (Pl.FibLeaf k B t x)) γᵣ L₀ ext₀ c₁)
  gather k B t γᵣ L₀ ext₀ c₁ =
      M.SrcL-fib k (Πo (Π (hom oz (oso (fstW k))) B))
                 (Guard k (Πo (Π (hom oz (oso (fstW k))) B)) (M.RootLeaf k B (M.PtLeaf (suc k) t) top))
                 (λ w₁ w₂ wᵣ L ext d₁ → (x : Q top tt) → Guard k (Πo (Π (hom oz (oso (fstW k))) B)) (Pl.FibLeaf k B t x)
                                                               w₁ w₂ wᵣ L ext d₁)
                 (gsw k B t) γᵣ L₀ ext₀ c₁
    ● M.SrcL-Π k (Πo (Π (hom oz (oso (fstW k))) B)) (Q top tt)
               (λ x → Guard k (Πo (Π (hom oz (oso (fstW k))) B)) (Pl.FibLeaf k B t x)) γᵣ L₀ ext₀ c₁

  ----------------------------------------------------------------------
  -- Forward maps under the words.

  topE-β : (k : ℕᵉ) {Γ : Con} (B : Ty (Γ ▷W suc k)) (t : Tw (fstW (suc k)) B)
           {γ₁ : M.I₁.⟦ Γ ⟧C} {γ₂ : M.I₂.⟦ Γ ⟧C} (γᵣ : M.⟦ Γ ⟧Cᴿ γ₁ γ₂) (L₀ : Set) (ext₀ : L₀ → M.ΩC Γ γ₂)
           (c₁ : M.I₁.⟦ ΠW (suc k) B ⟧T γ₁)
           (W : M.SrcL k (Πo (Π (hom oz (oso (fstW k))) B)) (M.RootLeaf k B (M.PtLeaf (suc k) t) top) γᵣ L₀ ext₀ c₁)
           (x : Q top tt)
         → fst (Pl.topE k B t γᵣ L₀ ext₀ c₁) W x
           ≡ M.SrcL-map k (Πo (Π (hom oz (oso (fstW k))) B)) {M.RootLeaf k B (M.PtLeaf (suc k) t) top} {Pl.FibLeaf k B t x}
                        (λ w₁ w₂ wᵣ L ext d₁ k₀ → fst (Pl.topLeafE k B t w₁ w₂ wᵣ L ext d₁) k₀ x) γᵣ L₀ ext₀ c₁ W
  topE-β k B t γᵣ L₀ ext₀ c₁ W x =
      M.SrcL-Π-fwd k (Πo (Π (hom oz (oso (fstW k))) B)) (Q top tt) (Pl.FibLeaf k B t) γᵣ L₀ ext₀ c₁
                   (fst (M.SrcL-fib k (Πo (Π (hom oz (oso (fstW k))) B)) (M.RootLeaf k B (M.PtLeaf (suc k) t) top) KF
                                    (Pl.topLeafE k B t) γᵣ L₀ ext₀ c₁) W) x
    ∙ ap (M.SrcL-map k (Πo (Π (hom oz (oso (fstW k))) B)) {KF} {Pl.FibLeaf k B t x} (λ w₁ w₂ wᵣ L ext d₁ k₀ → k₀ x) γᵣ L₀ ext₀ c₁)
         (M.SL-fib-map k (Πo (Π (hom oz (oso (fstW k))) B)) (M.RootLeaf k B (M.PtLeaf (suc k) t) top) KF
                       (Pl.topLeafE k B t) γᵣ L₀ ext₀ c₁ W)
    ∙ M.SrcL-map-∘ k (Πo (Π (hom oz (oso (fstW k))) B)) {M.RootLeaf k B (M.PtLeaf (suc k) t) top} {KF} {Pl.FibLeaf k B t x}
                   (λ w₁ w₂ wᵣ L ext d₁ k₀ → k₀ x) (λ w₁ w₂ wᵣ L ext d₁ → fst (Pl.topLeafE k B t w₁ w₂ wᵣ L ext d₁))
                   γᵣ L₀ ext₀ c₁ W
    where
      KF : M.Leaf k (Πo (Π (hom oz (oso (fstW k))) B))
      KF w₁ w₂ wᵣ L ext d₁ = (x : Q top tt) → Pl.FibLeaf k B t x w₁ w₂ wᵣ L ext d₁

  gather-β : (k : ℕᵉ) {Γ : Con} (B : Ty (Γ ▷W suc k)) (t : Tw (fstW (suc k)) B)
             {γ₁ : M.I₁.⟦ Γ ⟧C} {γ₂ : M.I₂.⟦ Γ ⟧C} (γᵣ : M.⟦ Γ ⟧Cᴿ γ₁ γ₂) (L₀ : Set) (ext₀ : L₀ → M.ΩC Γ γ₂)
             (c₁ : M.I₁.⟦ ΠW (suc k) B ⟧T γ₁)
             (V : M.SrcL k (Πo (Π (hom oz (oso (fstW k))) B))
                         (Guard k (Πo (Π (hom oz (oso (fstW k))) B)) (M.RootLeaf k B (M.PtLeaf (suc k) t) top)) γᵣ L₀ ext₀ c₁)
             (x : Q top tt)
           → fst (gather k B t γᵣ L₀ ext₀ c₁) V x
             ≡ M.SrcL-map k (Πo (Π (hom oz (oso (fstW k))) B))
                          {Guard k (Πo (Π (hom oz (oso (fstW k))) B)) (M.RootLeaf k B (M.PtLeaf (suc k) t) top)}
                          {Guard k (Πo (Π (hom oz (oso (fstW k))) B)) (Pl.FibLeaf k B t x)}
                          (λ w₁ w₂ wᵣ L ext d₁ g ne → fst (Pl.topLeafE k B t w₁ w₂ wᵣ L ext d₁) (g ne) x) γᵣ L₀ ext₀ c₁ V
  gather-β k B t γᵣ L₀ ext₀ c₁ V x =
      M.SrcL-Π-fwd k (Πo (Π (hom oz (oso (fstW k))) B)) (Q top tt)
                   (λ x → Guard k (Πo (Π (hom oz (oso (fstW k))) B)) (Pl.FibLeaf k B t x)) γᵣ L₀ ext₀ c₁
                   (fst (M.SrcL-fib k (Πo (Π (hom oz (oso (fstW k))) B)) GR KG (gsw k B t) γᵣ L₀ ext₀ c₁) V) x
    ∙ ap (M.SrcL-map k (Πo (Π (hom oz (oso (fstW k))) B)) {KG} {Guard k (Πo (Π (hom oz (oso (fstW k))) B)) (Pl.FibLeaf k B t x)}
                     (λ w₁ w₂ wᵣ L ext d₁ k₀ → k₀ x) γᵣ L₀ ext₀ c₁)
         (M.SL-fib-map k (Πo (Π (hom oz (oso (fstW k))) B)) GR KG (gsw k B t) γᵣ L₀ ext₀ c₁ V)
    ∙ M.SrcL-map-∘ k (Πo (Π (hom oz (oso (fstW k))) B)) {GR} {KG} {Guard k (Πo (Π (hom oz (oso (fstW k))) B)) (Pl.FibLeaf k B t x)}
                   (λ w₁ w₂ wᵣ L ext d₁ k₀ → k₀ x) (λ w₁ w₂ wᵣ L ext d₁ → fst (gsw k B t w₁ w₂ wᵣ L ext d₁))
                   γᵣ L₀ ext₀ c₁ V
    where
      GR : M.Leaf k (Πo (Π (hom oz (oso (fstW k))) B))
      GR = Guard k (Πo (Π (hom oz (oso (fstW k))) B)) (M.RootLeaf k B (M.PtLeaf (suc k) t) top)

      KG : M.Leaf k (Πo (Π (hom oz (oso (fstW k))) B))
      KG w₁ w₂ wᵣ L ext d₁ = (x : Q top tt) → Guard k (Πo (Π (hom oz (oso (fstW k))) B)) (Pl.FibLeaf k B t x) w₁ w₂ wᵣ L ext d₁

  ----------------------------------------------------------------------
  -- Assembly.SecondObject's TopR of a cell's top part is OffL (and gather) of κtop.

  -- Level 0's shape (the shorter word has length zero).
  claim0 : {Γ : Con} (B : Ty (Γ ▷W suc zero)) (t : Tw (fstW (suc zero)) B)
           {γ₁ : M.I₁.⟦ Γ ⟧C} {γ₂ : M.I₂.⟦ Γ ⟧C} (γᵣ : M.⟦ Γ ⟧Cᴿ γ₁ γ₂) (L₀ : Set) (ext₀ : L₀ → M.ΩC Γ γ₂)
           (c₁ : M.I₁.⟦ ΠW (suc zero) B ⟧T γ₁) (c : M.SrcL (suc zero) B (M.PtLeaf (suc zero) t) γᵣ L₀ ext₀ c₁)
         → _≡_ {A = Off (λ y → RP.RP zero (Πo (Π (hom oz (oso (fstW zero))) B))
                                       (M.RootLeaf zero B (M.PtLeaf (suc zero) t) top) γᵣ L₀ ext₀ c₁ y)}
               (λ y _ → fst (M.SrcL-Π zero (Πo (Π (hom oz (oso (fstW zero))) B)) Ob (M.RootLeaf zero B (M.PtLeaf (suc zero) t))
                                      γᵣ L₀ ext₀ c₁) c top y)
               (fst (OffL zero (Πo (Π (hom oz (oso (fstW zero))) B)) (M.RootLeaf zero B (M.PtLeaf (suc zero) t) top) γᵣ L₀ ext₀ c₁)
                    (M.SrcL-map zero (Πo (Π (hom oz (oso (fstW zero))) B)) (κtop zero B t) γᵣ L₀ ext₀ c₁ c))
  claim0 B t γᵣ L₀ ext₀ c₁ c = refl

  -- Level n + 1's shape, for any length k of the shorter word.
  claimS : (k : ℕᵉ) {Γ : Con} (B : Ty (Γ ▷W suc k)) (t : Tw (fstW (suc k)) B)
           {γ₁ : M.I₁.⟦ Γ ⟧C} {γ₂ : M.I₂.⟦ Γ ⟧C} (γᵣ : M.⟦ Γ ⟧Cᴿ γ₁ γ₂) (L₀ : Set) (ext₀ : L₀ → M.ΩC Γ γ₂)
           (c₁ : M.I₁.⟦ ΠW (suc k) B ⟧T γ₁) (c : M.SrcL (suc k) B (M.PtLeaf (suc k) t) γᵣ L₀ ext₀ c₁)
           (x : Q top tt) (y : Ob) (ne : y ≡ sec → ⊥)
         → fst (RP.rootP k (Πo (Π (hom oz (oso (fstW k))) B)) (Pl.FibLeaf k B t x) γᵣ L₀ ext₀ c₁)
               (fst (Pl.topE k B t γᵣ L₀ ext₀ c₁)
                    (fst (M.SrcL-Π k (Πo (Π (hom oz (oso (fstW k))) B)) Ob (M.RootLeaf k B (M.PtLeaf (suc k) t)) γᵣ L₀ ext₀ c₁) c top)
                    x)
               y
           ≡ fst (OffL k (Πo (Π (hom oz (oso (fstW k))) B)) (Pl.FibLeaf k B t x) γᵣ L₀ ext₀ c₁)
                 (fst (gather k B t γᵣ L₀ ext₀ c₁) (M.SrcL-map k (Πo (Π (hom oz (oso (fstW k))) B)) (κtop k B t) γᵣ L₀ ext₀ c₁ c) x)
                 y ne
  claimS zero    B t γᵣ L₀ ext₀ c₁ c x y ne = refl
  claimS (suc j) {Γ} B t γᵣ L₀ ext₀ c₁ c x y ne =
      ( M.SrcL-Π-fwd j B₂ Ob (M.RootLeaf j Bₒ (FX x)) γᵣ L₀ ext₀ c₁ Z y
      ∙ ap (M.SrcL-map j B₂ {KY} {RLY} evy γᵣ L₀ ext₀ c₁) (topE-β (suc j) B t γᵣ L₀ ext₀ c₁ W x)
      ∙ ap (λ z → M.SrcL-map j B₂ {KY} {RLY} evy γᵣ L₀ ext₀ c₁ (M.SrcL-map (suc j) Bₒ {RLt} {FX x} κT γᵣ L₀ ext₀ c₁ z))
           (M.SrcL-Π-fwd (suc j) Bₒ Ob (M.RootLeaf (suc j) B PL) γᵣ L₀ ext₀ c₁ c top)
      ∙ ap (M.SrcL-map j B₂ {KY} {RLY} evy γᵣ L₀ ext₀ c₁)
           (M.SrcL-map-∘ (suc j) Bₒ {KR} {RLt} {FX x} κT evtop γᵣ L₀ ext₀ c₁ c)
      ∙ M.SrcL-map-∘ j B₂ {M.sucLeaf j Bₒ KR} {KY} {RLY} evy (M.sucMap j Bₒ {KR} {FX x} κ1) γᵣ L₀ ext₀ c₁ c)
    ∙ sym ( OffL-β j Bₒ (FX x) γᵣ L₀ ext₀ c₁ S y ne
          ∙ ap (M.SrcL-map j B₂ {M.sucLeaf j Bₒ (GFX x)} {RLY} evyne γᵣ L₀ ext₀ c₁) (gather-β (suc j) B t γᵣ L₀ ext₀ c₁ V x)
          ∙ ap (M.SrcL-map j B₂ {M.sucLeaf j Bₒ (GFX x)} {RLY} evyne γᵣ L₀ ext₀ c₁)
               (M.SrcL-map-∘ (suc j) Bₒ {KR} {GRt} {GFX x} κG (κtop (suc j) B t) γᵣ L₀ ext₀ c₁ c)
          ∙ M.SrcL-map-∘ j B₂ {M.sucLeaf j Bₒ KR} {M.sucLeaf j Bₒ (GFX x)} {RLY} evyne (M.sucMap j Bₒ {KR} {GFX x} κ2)
                         γᵣ L₀ ext₀ c₁ c)
    where
      Bₒ : Ty (Γ ▷W suc j)
      Bₒ = Πo (Π (hom oz (oso (fstW (suc j)))) B)

      B₂ : Ty (Γ ▷W j)
      B₂ = Πo (Π (hom oz (oso (fstW j))) Bₒ)

      PL : M.Leaf (suc (suc j)) B
      PL = M.PtLeaf (suc (suc j)) t

      KR RLt GRt : M.Leaf (suc j) Bₒ
      KR  = M.sucLeaf (suc j) B PL
      RLt = M.RootLeaf (suc j) B PL top
      GRt = Guard (suc j) Bₒ RLt

      FX GFX : Q top tt → M.Leaf (suc j) Bₒ
      FX x  = Pl.FibLeaf (suc j) B t x
      GFX x = Guard (suc j) Bₒ (FX x)

      KY RLY : M.Leaf j B₂
      KY  = M.sucLeaf j Bₒ (FX x)
      RLY = M.RootLeaf j Bₒ (FX x) y

      κT : M.LeafMap (suc j) Bₒ RLt (FX x)
      κT w₁ w₂ wᵣ L ext d₁ k₀ = fst (Pl.topLeafE (suc j) B t w₁ w₂ wᵣ L ext d₁) k₀ x

      evtop : M.LeafMap (suc j) Bₒ KR RLt
      evtop w₁ w₂ wᵣ L ext d₁ k₀ = k₀ top

      κ1 : M.LeafMap (suc j) Bₒ KR (FX x)
      κ1 w₁ w₂ wᵣ L ext d₁ k₀ = κT w₁ w₂ wᵣ L ext d₁ (evtop w₁ w₂ wᵣ L ext d₁ k₀)

      κG : M.LeafMap (suc j) Bₒ GRt (GFX x)
      κG w₁ w₂ wᵣ L ext d₁ g ne = fst (Pl.topLeafE (suc j) B t w₁ w₂ wᵣ L ext d₁) (g ne) x

      κ2 : M.LeafMap (suc j) Bₒ KR (GFX x)
      κ2 w₁ w₂ wᵣ L ext d₁ k₀ = κG w₁ w₂ wᵣ L ext d₁ (κtop (suc j) B t w₁ w₂ wᵣ L ext d₁ k₀)

      evy : M.LeafMap j B₂ KY RLY
      evy w₁ w₂ wᵣ L ext d₁ k₀ = k₀ y

      evyne : M.LeafMap j B₂ (M.sucLeaf j Bₒ (GFX x)) RLY
      evyne w₁ w₂ wᵣ L ext d₁ k₀ h = k₀ y h ne

      W = fst (M.SrcL-Π (suc j) Bₒ Ob (M.RootLeaf (suc j) B PL) γᵣ L₀ ext₀ c₁) c top
      Z = fst (Pl.topE (suc j) B t γᵣ L₀ ext₀ c₁) W x
      V = M.SrcL-map (suc j) Bₒ (κtop (suc j) B t) γᵣ L₀ ext₀ c₁ c
      S = fst (gather (suc j) B t γᵣ L₀ ext₀ c₁) V x

------------------------------------------------------------------------
-- ∫-cells read at Squares.Division's uncurried words.

module EvW {Ob : Set} (H : Ob → Ob → Set) (m : (a b c : Ob) → H b c → H a b → H a c) where

  open Interp H m
  open IPi H m
  open Words H m

  evI : (j : ℕᵉ) {Γ : Con} (K : ⟦ Γ ▷W j ⟧C → Set) (γ : ⟦ Γ ⟧C) → IΠ j {Γ} K γ → (w : Wd j γ) → K (ext j γ w)
  evI zero    K γ u (a , b , c , g , f) = u a b c g f
  evI (suc j) K γ u (w , x , h)         =
    evI j (λ δ → (x : Ob) (h : H x (⟦ fstW j ⟧o δ)) → K ((δ , x) , h)) γ u w x h

  evIE : (j : ℕᵉ) {Γ : Con} (B : Ty (Γ ▷W j)) (γ : ⟦ Γ ⟧C) (c : ⟦ ΠW j B ⟧T γ) (w : Wd j γ)
       → ev j B γ c w ≡ evI j ⟦ B ⟧T γ (fst (IΠE j B γ) c) w
  evIE zero    B γ c (a , b , d , g , f) = refl
  evIE (suc j) B γ c (w , x , h)         = happly (happly (evIE j (Πo (Π (hom oz (oso (fstW j))) B)) γ c w) x) h

  evI-map : (j : ℕᵉ) {Γ : Con} {K K' : ⟦ Γ ▷W j ⟧C → Set} (ν : (δ : ⟦ Γ ▷W j ⟧C) → K δ → K' δ)
            (γ : ⟦ Γ ⟧C) (u : IΠ j {Γ} K γ) (w : Wd j γ)
          → evI j K' γ (IΠ-map j {Γ} ν γ u) w ≡ ν (ext j γ w) (evI j K γ u w)
  evI-map zero    ν γ u (a , b , c , g , f) = refl
  evI-map (suc j) ν γ u (w , x , h)         = happly (happly (evI-map j (λ δ k x h → ν _ (k x h)) γ u w) x) h
