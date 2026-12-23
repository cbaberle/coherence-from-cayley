{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- In the relational reading along a map of graphs F, every target letter
-- contracts onto the image of its source letter, which leaves products over
-- the source words only.
--
-- In the relational model along any F : H → K with functoriality φ
-- (Syntax.RelationalModel.RelModel), the relational interpretation of a cell
-- type ΠW j B quantifies, for each object of the word, over a source object,
-- a target object and a path between them, and for each letter over a source
-- letter u, a target letter v and homR p q u v (F u ≡ v at refl object
-- paths).  Each such pair is a singleton, so only the source word remains:
--
--   SrcF j B Bᴿ γᵣ c₁ c₂   Π over the source word (objects and source
--                          letters) of the body relation Bᴿ, at the
--                          relational point with refl object paths and
--                          the letters' targets Fᴿ p q u (F u when the
--                          object paths are refl, which they are, except
--                          that at a variable word length the path of
--                          the word's first object is not refl on the
--                          nose);
--   SrcE                   ⟦ ΠW j B ⟧Tᴿ γᵣ c₁ c₂ ≃ SrcF j B Bᴿ γᵣ c₁ c₂, for
--                          any Bᴿ equivalent to ⟦ B ⟧Tᴿ; by recursion on
--                          the word, with the binders contracted by
--                          ΠoJ and ΠhomJ (forward maps: evaluation at
--                          the centre);
--   CellR k, CellE k       the relational cell at level k with its letters
--                          contracted, and
--                          CellE k : ⟦ Aₖ k ⟧Tᴿ γᵣ c₁ c₂ ≃ CellR k γᵣ c₁ c₂.
--
-- Generic in the word, the body, and the level.
------------------------------------------------------------------------

module Cayley.Comparison.CayleySide.LetterContraction where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences using (Π-fib)
open import Cayley.Correctness.Syntax.Base using (module Syntax)
open Syntax
open import Cayley.Correctness.Translation.Words using (ℕᵉ ; zero ; suc ; _▷W_ ; fstW ; ΠW)
open import Cayley.Correctness.Translation.Tower using (Lvl ; module Lvl ; tower)
open import Cayley.Correctness.Translation.Levels using (Γₖ ; Aₖ)
open import Cayley.Correctness.Syntax.RelationalModel using (module RelModel ; RelF)
open import Cayley.Comparison.CayleySide.RestrictionLemmas using (ΠJ ; ΠoJ)

module Letters {Ob : Set} (H K : Ob → Ob → Set)
               (m : (a b c : Ob) → H b c → H a b → H a c) (n : (a b c : Ob) → K b c → K a b → K a c)
               (F : (a b : Ob) → H a b → K a b)
               (φ : (a b c : Ob) (g : H b c) (f : H a b) → F a c (m a b c g f) ≡ n a b c (F b c g) (F a b f)) where

  open RelModel H K m n F φ

  ----------------------------------------------------------------------
  -- One letter.

  -- The centre of the singleton of target letters over a source letter.
  Fᴿ : {x₁ x₂ y₁ y₂ : Ob} (p : x₁ ≡ x₂) (q : y₁ ≡ y₂) → H x₁ y₁ → K x₂ y₂
  Fᴿ {x} {_} {y} refl refl u = F x y u

  rᴿ : {x₁ x₂ y₁ y₂ : Ob} (p : x₁ ≡ x₂) (q : y₁ ≡ y₂) (u : H x₁ y₁) → homR p q u (Fᴿ p q u)
  rᴿ refl refl u = refl

  ΠhomJ : {x₁ x₂ y₁ y₂ : Ob} (p : x₁ ≡ x₂) (q : y₁ ≡ y₂) (u : H x₁ y₁) (R : (v : K x₂ y₂) → homR p q u v → Set)
        → ((v : K x₂ y₂) (r : homR p q u v) → R v r) ≃ R (Fᴿ p q u) (rᴿ p q u)
  ΠhomJ refl refl u R = ΠJ R

  ----------------------------------------------------------------------
  -- Through the word.

  -- The relation of the inner binders of a word of length j + 1, x and
  -- h : hom x a (a the first object of the length-j word), contracted.
  sucRel : (j : ℕᵉ) {Γ : Con} (B : Ty (Γ ▷W suc j)) (Bᴿ : RelF ⟦ Γ ▷W suc j ⟧Cᴿ I₁.⟦ B ⟧T I₂.⟦ B ⟧T)
         → RelF ⟦ Γ ▷W j ⟧Cᴿ I₁.⟦ Πo (Π (hom oz (oso (fstW j))) B) ⟧T I₂.⟦ Πo (Π (hom oz (oso (fstW j))) B) ⟧T
  sucRel j B Bᴿ w₁ w₂ wᵣ d₁ d₂ =
    (x : Ob) (h : H x (I₁.⟦ fstW j ⟧o w₁))
    → Bᴿ ((w₁ , x) , h) ((w₂ , x) , Fᴿ refl (⟦ fstW j ⟧oᴿ wᵣ) h) ((wᵣ , refl) , rᴿ refl (⟦ fstW j ⟧oᴿ wᵣ) h)
         (d₁ x h) (d₂ x (Fᴿ refl (⟦ fstW j ⟧oᴿ wᵣ) h))

  -- Π over the source word of a relation on the body.
  SrcF : (j : ℕᵉ) {Γ : Con} (B : Ty (Γ ▷W j)) (Bᴿ : RelF ⟦ Γ ▷W j ⟧Cᴿ I₁.⟦ B ⟧T I₂.⟦ B ⟧T)
         {γ₁ : I₁.⟦ Γ ⟧C} {γ₂ : I₂.⟦ Γ ⟧C} (γᵣ : ⟦ Γ ⟧Cᴿ γ₁ γ₂)
       → I₁.⟦ ΠW j B ⟧T γ₁ → I₂.⟦ ΠW j B ⟧T γ₂ → Set
  SrcF zero    B Bᴿ {γ₁} {γ₂} γᵣ c₁ c₂ =
    (a b c : Ob) (g : H b c) (f : H a b)
    → Bᴿ (((((γ₁ , a) , b) , c) , g) , f) (((((γ₂ , a) , b) , c) , F b c g) , F a b f)
         (((((γᵣ , refl) , refl) , refl) , refl) , refl) (c₁ a b c g f) (c₂ a b c (F b c g) (F a b f))
  SrcF (suc j) B Bᴿ γᵣ c₁ c₂ = SrcF j (Πo (Π (hom oz (oso (fstW j))) B)) (sucRel j B Bᴿ) γᵣ c₁ c₂

  -- The relational interpretation of the Π-closure is Π over the source
  -- word, for any body relation equivalent to the body's.
  SrcE : (j : ℕᵉ) {Γ : Con} (B : Ty (Γ ▷W j)) (Bᴿ : RelF ⟦ Γ ▷W j ⟧Cᴿ I₁.⟦ B ⟧T I₂.⟦ B ⟧T)
         (hyp : (w₁ : I₁.⟦ Γ ▷W j ⟧C) (w₂ : I₂.⟦ Γ ▷W j ⟧C) (wᵣ : ⟦ Γ ▷W j ⟧Cᴿ w₁ w₂)
                (d₁ : I₁.⟦ B ⟧T w₁) (d₂ : I₂.⟦ B ⟧T w₂) → ⟦ B ⟧Tᴿ wᵣ d₁ d₂ ≃ Bᴿ w₁ w₂ wᵣ d₁ d₂)
         {γ₁ : I₁.⟦ Γ ⟧C} {γ₂ : I₂.⟦ Γ ⟧C} (γᵣ : ⟦ Γ ⟧Cᴿ γ₁ γ₂)
         (c₁ : I₁.⟦ ΠW j B ⟧T γ₁) (c₂ : I₂.⟦ ΠW j B ⟧T γ₂)
       → ⟦ ΠW j B ⟧Tᴿ γᵣ c₁ c₂ ≃ SrcF j B Bᴿ γᵣ c₁ c₂
  SrcE zero    B Bᴿ hyp γᵣ c₁ c₂ =
      ΠoJ _ ● Π-fib (λ a → ΠoJ _ ● Π-fib (λ b → ΠoJ _ ● Π-fib (λ c →
        Π-fib (λ g → ΠJ _ ● Π-fib (λ f → ΠJ _ ● hyp _ _ _ _ _)))))
  SrcE (suc j) {Γ} B Bᴿ hyp γᵣ c₁ c₂ = SrcE j (Πo (Π (hom oz (oso (fstW j))) B)) (sucRel j B Bᴿ) hyp' γᵣ c₁ c₂
    where
      hyp' : (w₁ : I₁.⟦ Γ ▷W j ⟧C) (w₂ : I₂.⟦ Γ ▷W j ⟧C) (wᵣ : ⟦ Γ ▷W j ⟧Cᴿ w₁ w₂)
             (d₁ : I₁.⟦ Πo (Π (hom oz (oso (fstW j))) B) ⟧T w₁) (d₂ : I₂.⟦ Πo (Π (hom oz (oso (fstW j))) B) ⟧T w₂)
           → ⟦ Πo (Π (hom oz (oso (fstW j))) B) ⟧Tᴿ wᵣ d₁ d₂ ≃ sucRel j B Bᴿ w₁ w₂ wᵣ d₁ d₂
      hyp' w₁ w₂ wᵣ d₁ d₂ =
        ΠoJ _ ● Π-fib (λ x → Π-fib (λ h → ΠhomJ refl (⟦ fstW j ⟧oᴿ wᵣ) h _ ● hyp _ _ _ _ _))

  ----------------------------------------------------------------------
  -- At the cells of the tower.

  -- The relational cell at level k, with its letters contracted.
  CellR : (k : ℕᵉ) {γ₁ : I₁.⟦ Γₖ k ⟧C} {γ₂ : I₂.⟦ Γₖ k ⟧C} → ⟦ Γₖ k ⟧Cᴿ γ₁ γ₂
        → I₁.⟦ Aₖ k ⟧T γ₁ → I₂.⟦ Aₖ k ⟧T γ₂ → Set
  CellR k γᵣ c₁ c₂ =
    SrcF (Lvl.m (tower k)) (Lvl.B (tower k)) (λ w₁ w₂ wᵣ → ⟦ Lvl.B (tower k) ⟧Tᴿ wᵣ) γᵣ c₁ c₂

  CellE : (k : ℕᵉ) {γ₁ : I₁.⟦ Γₖ k ⟧C} {γ₂ : I₂.⟦ Γₖ k ⟧C} (γᵣ : ⟦ Γₖ k ⟧Cᴿ γ₁ γ₂)
          (c₁ : I₁.⟦ Aₖ k ⟧T γ₁) (c₂ : I₂.⟦ Aₖ k ⟧T γ₂)
        → ⟦ Aₖ k ⟧Tᴿ γᵣ c₁ c₂ ≃ CellR k γᵣ c₁ c₂
  CellE k γᵣ c₁ c₂ =
    SrcE (Lvl.m (tower k)) (Lvl.B (tower k)) (λ w₁ w₂ wᵣ → ⟦ Lvl.B (tower k) ⟧Tᴿ wᵣ)
         (λ _ _ _ _ _ → ≃-refl) γᵣ c₁ c₂

  -- Relational points of the signature context, letters contracted.
