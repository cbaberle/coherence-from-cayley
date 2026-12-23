{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- At the last level the rest part is contractible: no word of that length
-- starts below the top object.
--
-- The rest part of a level is its part at the words that do not start at the
-- top object.
--
-- In a graph whose letters lower a rank, a Π over words
-- (CayleySide.PointwiseCells's SrcL, in continuation-passing style) is
-- contractible when its leaf is at every word whose first object has rank
-- above the word length (SrcL-contr: the first object of a longer word has a
-- larger rank). At the Cayley side's level j in degree M + 1 = 3 + ⌈ j ⌉,
-- the words rooted at an object over fsuc (rank ≤ M) would need rank M + 1
-- there (restContr): no such words.
------------------------------------------------------------------------

module Cayley.Comparison.Naturality.RestParts.LastLevel where

open import Cayley.Foundations.Prelude
open import Cayley.Instances.SemiSimplicialTypes using (_<_ ; z<s ; s<s ; Fin ; fzero ; fsuc)
open import Cayley.Correctness.Syntax.Base using (module Syntax ; module Interp)
open Syntax
open import Cayley.Correctness.Translation.Words using (ℕᵉ ; zero ; suc ; _▷W_ ; fstW ; ΠW)
open import Cayley.Correctness.Translation.Tower using (Lvl ; module Lvl ; tower)
open import Cayley.Correctness.Translation.Levels using (⌈_⌉)
import Cayley.Correctness.NormalForms.Main as NC
import Cayley.Recursion.Step as RCo
open import Cayley.Comparison.CayleySide.PointwiseCells using (module PtWords)
open import Cayley.Comparison.Support.RootedWords using (module Roots)
open import Cayley.Comparison.Naturality.RestParts.FiniteProducts using (OffFin ; Π-isContr ; Π⊥-contr)
open import Cayley.Comparison.Assembly.PeelingInstance using (module Base ; module Tele ; finDec)
open import Cayley.Foundations.IteratedIdentity using (contr-≃)

------------------------------------------------------------------------
-- Arithmetic.

private
  lt1 : {x y z : ℕ} → x < y → y < z → suc zero < z
  lt1 z<s     (s<s z<s)     = s<s z<s
  lt1 z<s     (s<s (s<s q)) = s<s z<s
  lt1 (s<s p) (s<s (s<s q)) = s<s z<s

  lt2 : {a b c : ℕ} → a < b → b < c → suc a < c
  lt2 z<s     (s<s z<s)     = s<s z<s
  lt2 z<s     (s<s (s<s q)) = s<s z<s
  lt2 (s<s p) (s<s q)       = s<s (lt2 p q)

  absurd3 : (a : ℕ) {x y : ℕ} → suc a < x → x < y → y < suc (suc (suc a)) → ⊥
  absurd3 zero    (s<s z<s) (s<s (s<s z<s)) (s<s (s<s (s<s ())))
  absurd3 zero    (s<s z<s) (s<s (s<s (s<s q))) (s<s (s<s (s<s ())))
  absurd3 (suc a) (s<s p) (s<s q) (s<s r) = absurd3 a p q r

-- The word length of a level.
levJ : ℕᵉ → ℕᵉ
levJ zero    = zero
levJ (suc n) = Lvl.m (tower n)

levJ-⌈⌉ : (j : ℕᵉ) → ⌈ levJ j ⌉ ≡ ⌈ j ⌉
levJ-⌈⌉ zero    = refl
levJ-⌈⌉ (suc n) = go n
  where
    go : (n : ℕᵉ) → ⌈ Lvl.m (tower n) ⌉ ≡ suc ⌈ n ⌉
    go zero    = refl
    go (suc n) = ap suc (go n)

------------------------------------------------------------------------
-- Π over words that are too long.

module Contr {Ob : Set} (H : Ob → Ob → Set) (m : (a b c : Ob) → H b c → H a b → H a c)
             (Q : Ob → ⊤ → Set)
             (F : (a b : Ob) → H a b → RCo.Fam Ob Q a b)
             (φ : (a b c : Ob) (g : H b c) (f : H a b)
                → F a c (m a b c g f) ≡ RCo.famcomp Ob Q a b c (F b c g) (F a b f))
             (rk : Ob → ℕ) (rk< : (a b : Ob) → H a b → rk b < rk a) where

  open PtWords H m Q F φ using (Leaf ; SrcL ; sucLeaf)
  module I₁ = Interp H m

  SrcL-contr : (j : ℕᵉ) {Γ : Con} (B : Ty (Γ ▷W j)) (K : Leaf j B)
             → ((w₁ : I₁.⟦ Γ ▷W j ⟧C) (w₂ : _) (wᵣ : _) (L : Set) (ext : _) (d₁ : I₁.⟦ B ⟧T w₁)
                → suc ⌈ j ⌉ < rk (I₁.⟦ fstW j ⟧o w₁) → isContr (K w₁ w₂ wᵣ L ext d₁))
             → {γ₁ : _} {γ₂ : _} (γᵣ : _) (L₀ : Set) (ext₀ : _) (c₁ : I₁.⟦ ΠW j B ⟧T γ₁)
             → isContr (SrcL j B K {γ₁} {γ₂} γᵣ L₀ ext₀ c₁)
  SrcL-contr zero    B K hK γᵣ L₀ ext₀ c₁ =
    Π-isContr λ a → Π-isContr λ b → Π-isContr λ c → Π-isContr λ g → Π-isContr λ f →
      hK _ _ _ _ _ _ (lt1 (rk< b c g) (rk< a b f))
  SrcL-contr (suc j) B K hK γᵣ L₀ ext₀ c₁ =
    SrcL-contr j (Πo (Π (hom oz (oso (fstW j))) B)) (sucLeaf j B K)
      (λ w₁ w₂ wᵣ L ext d₁ p → Π-isContr λ x → Π-isContr λ h → hK _ _ _ _ _ _ (lt2 p (rk< x _ h)))
      γᵣ L₀ ext₀ c₁

------------------------------------------------------------------------
-- The rest part at the last level.

module Last {n : ℕ} (H : Fin (suc (suc n)) → Fin (suc (suc n)) → Set)
            (m : (a b c : Fin (suc (suc n))) → H b c → H a b → H a c)
            (Q : Fin (suc (suc n)) → ⊤ → Set)
            (F : (a b : Fin (suc (suc n))) → H a b → RCo.Fam (Fin (suc (suc n))) Q a b)
            (φ : (a b c : Fin (suc (suc n))) (g : H b c) (f : H a b)
               → F a c (m a b c g f) ≡ RCo.famcomp (Fin (suc (suc n))) Q a b c (F b c g) (F a b f))
            (rk : Fin (suc (suc n)) → ℕ) (rk< : (a b : Fin (suc (suc n))) → H a b → rk b < rk a)
            (rkB : (y : Fin (suc n)) → rk (fsuc y) < suc n) where

  module T = Tele (Fin (suc (suc n))) H m Q F φ finDec fzero
  module BT = Base (Fin (suc (suc n))) H m Q
  open Contr H m Q F φ rk rk<
  open PtWords H m Q F φ using (PtLeaf ; SrcL)
  open Roots H m Q F φ using (RootLeaf)

  -- At level j, in degree n = 2 + ⌈ j ⌉.
  restContr : (j : ℕᵉ) → n ≡ suc (suc ⌈ j ⌉) → (g : BT.G (suc j)) (π : T.Pc j (BT.pr j g)) → isContr (T.Rest j g π)
  restContr zero    e g π =
    contr-≃ (OffFin (λ y → SrcL zero B₀ (RootLeaf zero (Lvl.B (tower zero)) PL₀ y) (T.cpe zero g π) ⊤ (λ _ → fst (snd (snd g)))
                                (snd (fst g))))
      (Π-isContr λ y' →
        SrcL-contr zero B₀ (RootLeaf zero (Lvl.B (tower zero)) PL₀ (fsuc y'))
          (λ w₁ w₂ wᵣ L ext d₁ p → Π⊥-contr (λ h → absurd3 zero p (rk< (fsuc y') _ h) (tr (λ k → rk (fsuc y') < suc k) e (rkB y'))))
          (T.cpe zero g π) ⊤ (λ _ → fst (snd (snd g))) (snd (fst g)))
    where
      B₀ = Πo (Π (hom oz (oso (fstW zero))) (Lvl.B (tower zero)))
      PL₀ = PtLeaf (suc zero) (NC.bodyTw zero)
  restContr (suc i) e g π =
    contr-≃ (OffFin (λ y → SrcL j Bₒ (RootLeaf j B' PL y) (T.cpe (suc i) g π) ⊤ (λ _ → fst (snd (snd g))) (snd (fst g))))
      (Π-isContr λ y' →
        SrcL-contr j Bₒ (RootLeaf j B' PL (fsuc y'))
          (λ w₁ w₂ wᵣ L ext d₁ p →
             Π⊥-contr (λ h → absurd3 ⌈ suc i ⌉ (tr (λ k → suc k < rk (Interp.⟦_⟧o H m (fstW j) w₁)) (levJ-⌈⌉ (suc i)) p)
                                     (rk< (fsuc y') _ h)
                                     (tr (λ k → rk (fsuc y') < suc k) e (rkB y'))))
          (T.cpe (suc i) g π) ⊤ (λ _ → fst (snd (snd g))) (snd (fst g)))
    where
      j  = Lvl.m (tower i)
      B' = Lvl.B (tower (suc i))
      Bₒ = Πo (Π (hom oz (oso (fstW j))) B')
      PL = PtLeaf (suc j) (NC.bodyTw (suc i))
