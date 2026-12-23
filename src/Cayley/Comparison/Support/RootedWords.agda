{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- A pointwise cell, as a product over words, splits by the object at which
-- the words start: those that start at one chosen object are a factor.
--
-- The pointwise cell of level k (CayleySide.PointwiseCells.PtWords.CellP) is
-- a Π over source words, in continuation-passing style (SrcL), whose leaf is
-- a Π over fat cones.  The root of a word of length j + 1 (its first object,
-- the source of the composite) is bound innermost, by sucLeaf.
--
--   SrcL-fib   pointwise equivalences of leaves, under the source words;
--   SrcL-Π     a Π over any index commutes with the source words;
--   rootE      SrcL (suc j) B K ≃ (x : Ob) → SrcL j _ (RootLeaf j B K x):
--              the root outermost, its letter and leaf in RootLeaf;
--   Split      with decidable equality, (x : Ob) → P x ≃
--              P a × ((x : Ob) → x ≢ a → P x), forward map (φ a , φ);
--   sepE       the two together: the a-rooted words are one factor, all
--              other roots the other.
--
-- At a chain θ₁ :: w through a face a, the free face is the cell at the
-- shorter word w, in the root-a factor, and the canonical substitution reads
-- the cell only at words that start at the new root y, in the other factor,
-- since y ≠ a.
------------------------------------------------------------------------

module Cayley.Comparison.Support.RootedWords where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences using (Π-fib)
open import Cayley.Instances.SimplexStructure using (Dec ; yes ; no ; hedberg)
open import Cayley.Correctness.Syntax.Base using (module Syntax)
open Syntax using (Con ; Ty ; hom ; Π ; Πo ; oz ; oso)
open import Cayley.Correctness.Translation.Words using (ℕᵉ ; zero ; suc ; _▷W_ ; fstW ; ΠW)
open import Cayley.Correctness.Syntax.RelationalModel using (module RelModel)
import Cayley.Recursion.Step as RCo
open import Cayley.Comparison.CayleySide.LetterContraction using (module Letters)
open import Cayley.Comparison.CayleySide.PointwiseGeneric using (module Pointwise)
open import Cayley.Comparison.CayleySide.PointwiseCells using (module PtWords)

------------------------------------------------------------------------
-- A Π over a type with decidable equality, split at a point.

¬-isProp : {A : Set} → isProp (A → ⊥)
¬-isProp f g = funext (λ x → ⊥-elim (f x))

module Split {Ob : Set} (dec : (x y : Ob) → Dec (x ≡ y)) (a : Ob) where

  Off : (Ob → Set) → Set
  Off P = (x : Ob) → (x ≡ a → ⊥) → P x

  pick : {P : Ob → Set} → P a → Off P → (x : Ob) → Dec (x ≡ a) → P x
  pick {P} pa g x (yes p) = tr P (sym p) pa
  pick {P} pa g x (no q)  = g x q

  split : {P : Ob → Set} → ((x : Ob) → P x) ≃ (P a × Off P)
  split {P} = fwd , qinv→isEquiv bwd η ε
    where
      fwd : ((x : Ob) → P x) → P a × Off P
      fwd φ = φ a , (λ x _ → φ x)

      bwd : P a × Off P → (x : Ob) → P x
      bwd (pa , g) x = pick pa g x (dec x a)

      trs : (φ : (x : Ob) → P x) {x : Ob} (p : x ≡ a) → tr P (sym p) (φ a) ≡ φ x
      trs φ refl = refl

      η' : (φ : (x : Ob) → P x) (x : Ob) (d : Dec (x ≡ a)) → pick (φ a) (λ x _ → φ x) x d ≡ φ x
      η' φ x (yes p) = trs φ p
      η' φ x (no q)  = refl

      η : (φ : (x : Ob) → P x) → bwd (fwd φ) ≡ φ
      η φ = funext (λ x → η' φ x (dec x a))

      ε₁ : (pa : P a) (g : Off P) (d : Dec (a ≡ a)) → pick pa g a d ≡ pa
      ε₁ pa g (yes p) = ap (λ r → tr P (sym r) pa) (hedberg dec a a p refl)
      ε₁ pa g (no q)  = ⊥-elim (q refl)

      ε₂ : (pa : P a) (g : Off P) (x : Ob) (q : x ≡ a → ⊥) (d : Dec (x ≡ a)) → pick pa g x d ≡ g x q
      ε₂ pa g x q (yes p)  = ⊥-elim (q p)
      ε₂ pa g x q (no q')  = ap (g x) (¬-isProp q' q)

      ε : (z : P a × Off P) → fwd (bwd z) ≡ z
      ε (pa , g) = ×-path (ε₁ pa g (dec a a)) (funext (λ x → funext (λ q → ε₂ pa g x q (dec x a))))

------------------------------------------------------------------------
-- Roots in the Cayley side's source words.

module Roots {Ob : Set} (H : Ob → Ob → Set) (m : (a b c : Ob) → H b c → H a b → H a c)
             (Q : Ob → ⊤ → Set)
             (F : (a b : Ob) → H a b → RCo.Fam Ob Q a b)
             (φ : (a b c : Ob) (g : H b c) (f : H a b)
                → F a c (m a b c g f) ≡ RCo.famcomp Ob Q a b c (F b c g) (F a b f)) where

  open RelModel H (RCo.Fam Ob Q) m (RCo.famcomp Ob Q) F φ
  open Letters H (RCo.Fam Ob Q) m (RCo.famcomp Ob Q) F φ using (rᴿ)
  open Pointwise H m Q F φ using (module Ω)
  open PtWords H m Q F φ
  open Ω using (ΩC)

  -- Pointwise equivalences of leaves, under the source words.
  SrcL-fib : (j : ℕᵉ) {Γ : Con} (B : Ty (Γ ▷W j)) (K K' : Leaf j B)
           → ((w₁ : I₁.⟦ Γ ▷W j ⟧C) (w₂ : I₂.⟦ Γ ▷W j ⟧C) (wᵣ : ⟦ Γ ▷W j ⟧Cᴿ w₁ w₂)
              (L : Set) (ext : L → ΩC (Γ ▷W j) w₂) (d₁ : I₁.⟦ B ⟧T w₁)
              → K w₁ w₂ wᵣ L ext d₁ ≃ K' w₁ w₂ wᵣ L ext d₁)
           → {γ₁ : I₁.⟦ Γ ⟧C} {γ₂ : I₂.⟦ Γ ⟧C} (γᵣ : ⟦ Γ ⟧Cᴿ γ₁ γ₂) (L₀ : Set) (ext₀ : L₀ → ΩC Γ γ₂)
             (c₁ : I₁.⟦ ΠW j B ⟧T γ₁)
           → SrcL j B K γᵣ L₀ ext₀ c₁ ≃ SrcL j B K' γᵣ L₀ ext₀ c₁
  SrcL-fib zero B K K' e γᵣ L₀ ext₀ c₁ =
    Π-fib λ a → Π-fib λ b → Π-fib λ c → Π-fib λ g → Π-fib λ f → e _ _ _ _ _ _
  SrcL-fib (suc j) B K K' e γᵣ L₀ ext₀ c₁ =
    SrcL-fib j (Πo (Π (hom oz (oso (fstW j))) B)) (sucLeaf j B K) (sucLeaf j B K')
             (λ w₁ w₂ wᵣ L ext d₁ → Π-fib λ x → Π-fib λ h → e _ _ _ _ _ _) γᵣ L₀ ext₀ c₁

  private
    swap5 : {A₁ : Set} {A₂ : A₁ → Set} {A₃ : (a₁ : A₁) → A₂ a₁ → Set}
            {A₄ : (a₁ : A₁) (a₂ : A₂ a₁) → A₃ a₁ a₂ → Set}
            {A₅ : (a₁ : A₁) (a₂ : A₂ a₁) (a₃ : A₃ a₁ a₂) → A₄ a₁ a₂ a₃ → Set} {X : Set}
            {P : (a₁ : A₁) (a₂ : A₂ a₁) (a₃ : A₃ a₁ a₂) (a₄ : A₄ a₁ a₂ a₃) → A₅ a₁ a₂ a₃ a₄ → X → Set}
          → ((a₁ : A₁) (a₂ : A₂ a₁) (a₃ : A₃ a₁ a₂) (a₄ : A₄ a₁ a₂ a₃) (a₅ : A₅ a₁ a₂ a₃ a₄) (x : X)
             → P a₁ a₂ a₃ a₄ a₅ x)
            ≃ ((x : X) (a₁ : A₁) (a₂ : A₂ a₁) (a₃ : A₃ a₁ a₂) (a₄ : A₄ a₁ a₂ a₃) (a₅ : A₅ a₁ a₂ a₃ a₄)
               → P a₁ a₂ a₃ a₄ a₅ x)
    swap5 = (λ φ x a₁ a₂ a₃ a₄ a₅ → φ a₁ a₂ a₃ a₄ a₅ x)
          , qinv→isEquiv (λ ψ a₁ a₂ a₃ a₄ a₅ x → ψ x a₁ a₂ a₃ a₄ a₅) (λ _ → refl) (λ _ → refl)

    swap2 : {A₁ : Set} {A₂ : A₁ → Set} {X : Set} {P : (a₁ : A₁) → A₂ a₁ → X → Set}
          → ((a₁ : A₁) (a₂ : A₂ a₁) (x : X) → P a₁ a₂ x) ≃ ((x : X) (a₁ : A₁) (a₂ : A₂ a₁) → P a₁ a₂ x)
    swap2 = (λ φ x a₁ a₂ → φ a₁ a₂ x) , qinv→isEquiv (λ ψ a₁ a₂ x → ψ x a₁ a₂) (λ _ → refl) (λ _ → refl)

  -- A Π over any index commutes with the source words.
  SrcL-Π : (j : ℕᵉ) {Γ : Con} (B : Ty (Γ ▷W j)) (X : Set) (K : X → Leaf j B)
         → {γ₁ : I₁.⟦ Γ ⟧C} {γ₂ : I₂.⟦ Γ ⟧C} (γᵣ : ⟦ Γ ⟧Cᴿ γ₁ γ₂) (L₀ : Set) (ext₀ : L₀ → ΩC Γ γ₂)
           (c₁ : I₁.⟦ ΠW j B ⟧T γ₁)
         → SrcL j B (λ w₁ w₂ wᵣ L ext d₁ → (x : X) → K x w₁ w₂ wᵣ L ext d₁) γᵣ L₀ ext₀ c₁
           ≃ ((x : X) → SrcL j B (K x) γᵣ L₀ ext₀ c₁)
  SrcL-Π zero B X K γᵣ L₀ ext₀ c₁ = swap5
  SrcL-Π (suc j) B X K γᵣ L₀ ext₀ c₁ =
      SrcL-fib j (Πo (Π (hom oz (oso (fstW j))) B))
               (sucLeaf j B (λ w₁ w₂ wᵣ L ext d₁ → (x : X) → K x w₁ w₂ wᵣ L ext d₁))
               (λ w₁ w₂ wᵣ L ext d₁ → (x : X) → sucLeaf j B (K x) w₁ w₂ wᵣ L ext d₁)
               (λ w₁ w₂ wᵣ L ext d₁ → swap2) γᵣ L₀ ext₀ c₁
    ● SrcL-Π j (Πo (Π (hom oz (oso (fstW j))) B)) X (λ x → sucLeaf j B (K x)) γᵣ L₀ ext₀ c₁

  -- The leaf of the words of length j + 1 with root x: their last
  -- letter h : H x (first object of the prefix), then the leaf.
  RootLeaf : (j : ℕᵉ) {Γ : Con} (B : Ty (Γ ▷W suc j)) → Leaf (suc j) B → Ob
           → Leaf j (Πo (Π (hom oz (oso (fstW j))) B))
  RootLeaf j B K x w₁ w₂ wᵣ L ext d₁ =
    (h : H x (I₁.⟦ fstW j ⟧o w₁))
    → K ((w₁ , x) , h) ((w₂ , x) , hᴿ j wᵣ h) ((wᵣ , refl) , rᴿ refl (⟦ fstW j ⟧oᴿ wᵣ) h)
        (LS L ext (fstW j) (hᴿ j wᵣ h)) (extS j ext (hᴿ j wᵣ h)) (d₁ x h)

  -- The root, outermost.
  rootE : (j : ℕᵉ) {Γ : Con} (B : Ty (Γ ▷W suc j)) (K : Leaf (suc j) B)
        → {γ₁ : I₁.⟦ Γ ⟧C} {γ₂ : I₂.⟦ Γ ⟧C} (γᵣ : ⟦ Γ ⟧Cᴿ γ₁ γ₂) (L₀ : Set) (ext₀ : L₀ → ΩC Γ γ₂)
          (c₁ : I₁.⟦ ΠW (suc j) B ⟧T γ₁)
        → SrcL (suc j) B K γᵣ L₀ ext₀ c₁
          ≃ ((x : Ob) → SrcL j (Πo (Π (hom oz (oso (fstW j))) B)) (RootLeaf j B K x) γᵣ L₀ ext₀ c₁)
  rootE j B K γᵣ L₀ ext₀ c₁ = SrcL-Π j (Πo (Π (hom oz (oso (fstW j))) B)) Ob (RootLeaf j B K) γᵣ L₀ ext₀ c₁

  -- With decidable objects: the a-rooted words, and all the others.
  module Sep (dec : (x y : Ob) → Dec (x ≡ y)) (a : Ob) where

    open Split dec a using (Off ; split)

    sepE : (j : ℕᵉ) {Γ : Con} (B : Ty (Γ ▷W suc j)) (K : Leaf (suc j) B)
         → {γ₁ : I₁.⟦ Γ ⟧C} {γ₂ : I₂.⟦ Γ ⟧C} (γᵣ : ⟦ Γ ⟧Cᴿ γ₁ γ₂) (L₀ : Set) (ext₀ : L₀ → ΩC Γ γ₂)
           (c₁ : I₁.⟦ ΠW (suc j) B ⟧T γ₁)
         → SrcL (suc j) B K γᵣ L₀ ext₀ c₁
           ≃ (SrcL j (Πo (Π (hom oz (oso (fstW j))) B)) (RootLeaf j B K a) γᵣ L₀ ext₀ c₁
              × Off (λ x → SrcL j (Πo (Π (hom oz (oso (fstW j))) B)) (RootLeaf j B K x) γᵣ L₀ ext₀ c₁))
    sepE j B K γᵣ L₀ ext₀ c₁ = rootE j B K γᵣ L₀ ext₀ c₁ ● split
