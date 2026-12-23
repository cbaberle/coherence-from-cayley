{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- Polymorphic loops at the restrictions of table cones are trivial, by
-- transport along their comparison with the dependent side.
--
-- Step04 proves the statement (PL) for the cones of the dependent side.  The
-- proof of (C) works with the table cones of Relations.Step06, and this
-- module moves it there.
--
--   Transfer     PL over I' with vertex z' gives PL over I with vertex
--                z, along an equivalence φ : I ≃ I', fibrewise
--                equivalences ψ x : V x ≃ V' (φ x) and paths
--                ψ x (z x) ≡ z' (φ x).  No coherence of φ is used: a
--                loop family on I is moved to I' along inv φ and
--                inv-ε, and read back along inv-η.
--   AtTables     the instance at cones CS over data C with e : C ≃ Δ, eS L :
--                CS L n ≃ Sk k (π (e L)) n and restriction restr, compatible
--                with DependentSide.Tower.res up to an inner path compat at
--                every L (Relations.Step06's compatA has this form; an outer
--                compatᶠ, as in Relations.Level.Lev, gives one by ≡ᶠ→≡):
--                Loops.Step02.Sections.PL at I = Σ C (λ L → CS L n hn) with
--                vertex restr υ (restr θ c), from
--     PLtab      Δ = Dep< k, π = id  (Loops.Step04.PLSk), and
--     PLTab⁺     Δ = Dep< (suc k), π = fst (Loops.Step04.PLSk⁺: the
--                data one level up, the cones of the lower levels, as
--                Relations.Hypotheses.R1T has them).
------------------------------------------------------------------------

module Cayley.Comparison.Coherence.Loops.Step05 where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences using (Σ-fib ; Σ-base)
open import Cayley.Comparison.DependentSide.Tower
open import Cayley.Comparison.Assembly.Interface using (_≤ᵉ_)
open import Cayley.Comparison.Coherence.Loops.Step01 using (apInj)
open import Cayley.Comparison.Coherence.Loops.Step03 using (loopTr)
open import Cayley.Comparison.Coherence.Loops.Step04 using (PLSk⁺)

------------------------------------------------------------------------
-- Moving PL along equivalences.

trLoop-refl : {B : Set ℓ} {F : B → Set} (pt : (b : B) → F b) {b b' : B} (p : b ≡ b') (u : pt b ≡ pt b)
            → tr (λ y → pt y ≡ pt y) p u ≡ refl → u ≡ refl
trLoop-refl pt refl u e = e

module Transfer {ℓ₁ ℓ₂ : Level} {I : Set ℓ₁} {I' : Set ℓ₂} (φ : I ≃ I')
  (V : I → Set) (V' : I' → Set) (ψ : (x : I) → V x ≃ V' (fst φ x))
  (z : (x : I) → V x) (z' : (x' : I') → V' x') (q : (x : I) → fst (ψ x) (z x) ≡ z' (fst φ x)) where

  PL : Set ℓ₁
  PL = (t : (x : I) → z x ≡ z x) (x : I) → t x ≡ refl

  PL' : Set ℓ₂
  PL' = (t : (x' : I') → z' x' ≡ z' x') (x' : I') → t x' ≡ refl

  conj : (x : I) → z x ≡ z x → z' (fst φ x) ≡ z' (fst φ x)
  conj x L = tr (λ y → y ≡ y) (q x) (ap (fst (ψ x)) L)

  conj-refl : (x : I) (L : z x ≡ z x) → conj x L ≡ refl → L ≡ refl
  conj-refl x L e =
    apInj (fst (ψ x)) (inv (ψ x)) (inv-η (ψ x)) L
          (trLoop-refl {F = λ _ → V' (fst φ x)} (λ y → y) (q x) (ap (fst (ψ x)) L) e)

  transfer : PL' → PL
  transfer pl' t x =
    loopTr {F = V} z t (inv-η φ x)
      (conj-refl x₁ (t x₁) (trLoop-refl {F = V'} z' (inv-ε φ (fst φ x)) (conj x₁ (t x₁)) (pl' t' (fst φ x))))
    where
      x₁ : I
      x₁ = inv φ (fst φ x)

      t' : (x' : I') → z' x' ≡ z' x'
      t' x' = tr (λ y → z' y ≡ z' y) (inv-ε φ x') (conj (inv φ x') (t (inv φ x')))

------------------------------------------------------------------------
-- At the table cones.

module AtTables (k : ℕᵉ) {Δ : Set₁} (π : Δ → Dep< k) {C : Set₁} (e : C ≃ Δ)
  (CS : C → (n : ℕᵉ) → k ≤ᵉ n → Set)
  (eS : (L : C) (n : ℕᵉ) (h : k ≤ᵉ n) → CS L n h ≃ Sk k (π (fst e L)) n)
  (restr : (L : C) {m n : ℕᵉ} (θ : Thᵉ (suc m) (suc n)) (hm : k ≤ᵉ m) (hn : k ≤ᵉ n) → CS L n hn → CS L m hm)
  (compat : (L : C) {m n : ℕᵉ} (θ : Thᵉ (suc m) (suc n)) (hm : k ≤ᵉ m) (hn : k ≤ᵉ n) (c : CS L n hn)
           → res k (π (fst e L)) θ (fst (eS L n hn) c) ≡ fst (eS L m hm) (restr L θ hm hn c))
  {l m n : ℕᵉ} (θ : Thᵉ (suc m) (suc n)) (υ : Thᵉ (suc l) (suc m)) (hl : k ≤ᵉ l) (hm : k ≤ᵉ m) (hn : k ≤ᵉ n)
  where

  I : Set₁
  I = Σ C (λ L → CS L n hn)

  I' : Set₁
  I' = Σ Δ (λ D → Sk k (π D) n)

  φ : I ≃ I'
  φ = Σ-fib (λ L → eS L n hn) ● Σ-base e (λ D → Sk k (π D) n)

  vx : (x : I) → CS (fst x) l hl
  vx x = restr (fst x) υ hl hm (restr (fst x) θ hm hn (snd x))

  vx' : (x' : I') → Sk k (π (fst x')) l
  vx' x' = res k (π (fst x')) υ (res k (π (fst x')) θ (snd x'))

  q : (x : I) → fst (eS (fst x) l hl) (vx x) ≡ vx' (fst φ x)
  q (L , c) =
    sym (ap (res k (π (fst e L)) υ) (compat L θ hm hn c) ∙ compat L υ hl hm (restr L θ hm hn c))

  module Tf = Transfer φ (λ x → CS (fst x) l hl) (λ x' → Sk k (π (fst x')) l) (λ x → eS (fst x) l hl) vx vx' q

  -- PA0.Sections.PL (and PA0.AtLev.Tr's S.PL) at the table cones
  PLtab : Tf.PL' → Tf.PL
  PLtab = Tf.transfer

-- The data one level up, the cones of the lower levels (R1T's form).
PLTab⁺ : (k : ℕᵉ) {C' : Set₁} (e' : C' ≃ Dep< (suc k)) (CS : C' → (n : ℕᵉ) → k ≤ᵉ n → Set)
         (eS : (L' : C') (n : ℕᵉ) (h : k ≤ᵉ n) → CS L' n h ≃ Sk k (fst (fst e' L')) n)
         (restr : (L' : C') {m n : ℕᵉ} (θ : Thᵉ (suc m) (suc n)) (hm : k ≤ᵉ m) (hn : k ≤ᵉ n) → CS L' n hn → CS L' m hm)
         (compat : (L' : C') {m n : ℕᵉ} (θ : Thᵉ (suc m) (suc n)) (hm : k ≤ᵉ m) (hn : k ≤ᵉ n) (c : CS L' n hn)
                  → res k (fst (fst e' L')) θ (fst (eS L' n hn) c) ≡ fst (eS L' m hm) (restr L' θ hm hn c))
         {l m n : ℕᵉ} (θ : Thᵉ (suc m) (suc n)) (υ : Thᵉ (suc l) (suc m)) (hl : k ≤ᵉ l) (hm : k ≤ᵉ m) (hn : k ≤ᵉ n)
       → (t : (x : Σ C' (λ L' → CS L' n hn)) → restr (fst x) υ hl hm (restr (fst x) θ hm hn (snd x))
                                             ≡ restr (fst x) υ hl hm (restr (fst x) θ hm hn (snd x)))
         (x : Σ C' (λ L' → CS L' n hn)) → t x ≡ refl
PLTab⁺ k e' CS eS restr compat θ υ hl hm hn =
  AtTables.PLtab k fst e' CS eS restr compat θ υ hl hm hn (PLSk⁺ k θ υ)
