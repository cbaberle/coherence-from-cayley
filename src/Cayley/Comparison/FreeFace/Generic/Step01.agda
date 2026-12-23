{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- Source words written without mention of a base point, and the canonical
-- word over a given point, in all four readings of the language.
--
-- The Cayley side's Π over source words (CayleySide.PointwiseCells.SrcL,
-- CayleySide.LetterContraction.SrcF) builds the word's points at its leaves;
-- their source letters have types that read the base point (the first object
-- of a word of variable length is stuck), so a source word over one base is
-- not one over another.  Here the source words are base-free:
--
--   Wrd j, fstWrd     source words of length j, as a Σ, and their first
--                     object;
--   At γᵣ ω           at a relational base point γᵣ (over γ₁, γ₂) with
--                     an Ω lift ω, the canonical word over a source word:
--                     W₁, W₂, Wᵣ, its lifts Lw and their extension ew, all
--                     spelled as SrcL and SrcF spell them (the target
--                     letters hᴿ, the relational letters rᴿ), with the
--                     source letter moved along f₁ (lt);
--   l⁰, rl, Wω        the lift whose root label is a given label, and its
--                     Ω point;
--   ap₁, ap₂          a source or target cell applied to the word;
--   flatB, flatF      SrcL j B K γᵣ ⊤ (λ _ → ω) c₁ ≃ Π (wd : Wrd j). K at
--                     the canonical word; SrcF likewise.
--
-- Generic in the model, the context, and the word length.
------------------------------------------------------------------------

module Cayley.Comparison.FreeFace.Generic.Step01 where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences using (Π-fib ; Π-base)
open import Cayley.Correctness.Syntax.Base using (module Syntax ; _≡ᶠ_ ; reflᶠ ; coeᶠ ; apᶠ)
open Syntax using (Con ; Ty ; hom ; Π ; Πo ; oz ; oso)
open import Cayley.Correctness.Translation.Words using (ℕᵉ ; zero ; suc ; _▷W_ ; fstW ; ΠW)
open import Cayley.Correctness.Syntax.RelationalModel using (module RelModel ; RelF)
import Cayley.Recursion.Step as RCo
open import Cayley.Comparison.CayleySide.LetterContraction using (module Letters)
open import Cayley.Comparison.CayleySide.PointwiseGeneric using (module Pointwise)
open import Cayley.Comparison.CayleySide.PointwiseCells using (module PtWords)
open import Cayley.Comparison.Support.FreeFaceProperty using (coeE)

-- Currying.
cur5 : {A₁ : Set} {A₂ : A₁ → Set} {A₃ : (a₁ : A₁) → A₂ a₁ → Set}
       {A₄ : (a₁ : A₁) (a₂ : A₂ a₁) → A₃ a₁ a₂ → Set}
       {A₅ : (a₁ : A₁) (a₂ : A₂ a₁) (a₃ : A₃ a₁ a₂) → A₄ a₁ a₂ a₃ → Set}
       {P : (a₁ : A₁) (a₂ : A₂ a₁) (a₃ : A₃ a₁ a₂) (a₄ : A₄ a₁ a₂ a₃) → A₅ a₁ a₂ a₃ a₄ → Set}
     → ((a₁ : A₁) (a₂ : A₂ a₁) (a₃ : A₃ a₁ a₂) (a₄ : A₄ a₁ a₂ a₃) (a₅ : A₅ a₁ a₂ a₃ a₄) → P a₁ a₂ a₃ a₄ a₅)
     ≃ ((z : Σ A₁ (λ a₁ → Σ (A₂ a₁) (λ a₂ → Σ (A₃ a₁ a₂) (λ a₃ → Σ (A₄ a₁ a₂ a₃) (A₅ a₁ a₂ a₃)))))
        → P (fst z) (fst (snd z)) (fst (snd (snd z))) (fst (snd (snd (snd z)))) (snd (snd (snd (snd z)))))
cur5 = (λ k z → k (fst z) (fst (snd z)) (fst (snd (snd z))) (fst (snd (snd (snd z)))) (snd (snd (snd (snd z)))))
     , qinv→isEquiv (λ k a₁ a₂ a₃ a₄ a₅ → k (a₁ , a₂ , a₃ , a₄ , a₅)) (λ _ → refl) (λ _ → refl)

cur3 : {A₁ : Set} {A₂ : A₁ → Set} {A₃ : (a₁ : A₁) → A₂ a₁ → Set}
       {P : (a₁ : A₁) (a₂ : A₂ a₁) → A₃ a₁ a₂ → Set}
     → ((a₁ : A₁) (a₂ : A₂ a₁) (a₃ : A₃ a₁ a₂) → P a₁ a₂ a₃)
     ≃ ((z : Σ A₁ (λ a₁ → Σ (A₂ a₁) (A₃ a₁))) → P (fst z) (fst (snd z)) (snd (snd z)))
cur3 = (λ k z → k (fst z) (fst (snd z)) (snd (snd z)))
     , qinv→isEquiv (λ k a₁ a₂ a₃ → k (a₁ , a₂ , a₃)) (λ _ → refl) (λ _ → refl)

module Wd {Ob : Set} (H : Ob → Ob → Set) (m : (a b c : Ob) → H b c → H a b → H a c)
          (Q : Ob → ⊤ → Set)
          (F : (a b : Ob) → H a b → RCo.Fam Ob Q a b)
          (φ : (a b c : Ob) (g : H b c) (f : H a b)
             → F a c (m a b c g f) ≡ RCo.famcomp Ob Q a b c (F b c g) (F a b f)) where

  open RelModel H (RCo.Fam Ob Q) m (RCo.famcomp Ob Q) F φ
  open Letters H (RCo.Fam Ob Q) m (RCo.famcomp Ob Q) F φ using (rᴿ ; SrcF ; sucRel)
  open Pointwise H m Q F φ using (module Ω)
  open Ω using (ΩC ; Ωo)
  open PtWords H m Q F φ using (LZ ; extZ ; LS ; extS ; hᴿ ; Leaf ; SrcL ; sucLeaf)

  -- Source words, free of the base.
  Wrd : ℕᵉ → Set
  fstWrd : (j : ℕᵉ) → Wrd j → Ob

  Wrd zero    = Σ Ob (λ a → Σ Ob (λ b → Σ Ob (λ c → Σ (H b c) (λ _ → H a b))))
  Wrd (suc j) = Σ (Wrd j) (λ wd → Σ Ob (λ x → H x (fstWrd j wd)))

  fstWrd zero    (a , b , c , g , f) = a
  fstWrd (suc j) (wd , x , h)        = x

  module At {Γ : Con} {γ₁ : I₁.⟦ Γ ⟧C} {γ₂ : I₂.⟦ Γ ⟧C} (γᵣ : ⟦ Γ ⟧Cᴿ γ₁ γ₂) (ω : ΩC Γ γ₂) where

    mutual
      W₁ : (j : ℕᵉ) → Wrd j → I₁.⟦ Γ ▷W j ⟧C
      W₁ zero    (a , b , c , g , f) = ((((γ₁ , a) , b) , c) , g) , f
      W₁ (suc j) (wd , x , h)        = (W₁ j wd , x) , coeᶠ (apᶠ (H x) (f₁ j wd)) h

      -- The first object, base-free.
      f₁ : (j : ℕᵉ) (wd : Wrd j) → fstWrd j wd ≡ᶠ I₁.⟦ fstW j ⟧o (W₁ j wd)
      f₁ zero    (a , b , c , g , f) = reflᶠ
      f₁ (suc j) (wd , x , h)        = reflᶠ

    -- The source letter, moved to the canonical word.
    lt : (j : ℕᵉ) (wd : Wrd j) (x : Ob) → H x (fstWrd j wd) → H x (I₁.⟦ fstW j ⟧o (W₁ j wd))
    lt j wd x h = coeᶠ (apᶠ (H x) (f₁ j wd)) h

    mutual
      W₂ : (j : ℕᵉ) → Wrd j → I₂.⟦ Γ ▷W j ⟧C
      W₂ zero    (a , b , c , g , f) = ((((γ₂ , a) , b) , c) , F b c g) , F a b f
      W₂ (suc j) (wd , x , h)        = (W₂ j wd , x) , hᴿ j (Wᵣ j wd) (lt j wd x h)

      Wᵣ : (j : ℕᵉ) (wd : Wrd j) → ⟦ Γ ▷W j ⟧Cᴿ (W₁ j wd) (W₂ j wd)
      Wᵣ zero    (a , b , c , g , f) = ((((γᵣ , refl) , refl) , refl) , refl) , refl
      Wᵣ (suc j) (wd , x , h)        = (Wᵣ j wd , refl) , rᴿ refl (⟦ fstW j ⟧oᴿ (Wᵣ j wd)) (lt j wd x h)

    -- The fat cones of the target word (SrcL's), and their Ω points.
    mutual
      Lw : (j : ℕᵉ) → Wrd j → Set
      Lw zero    (a , b , c , g , f) = LZ ⊤ (F b c g) (F a b f)
      Lw (suc j) (wd , x , h)        = LS (Lw j wd) (ew j wd) (fstW j) (hᴿ j (Wᵣ j wd) (lt j wd x h))

      ew : (j : ℕᵉ) (wd : Wrd j) → Lw j wd → ΩC (Γ ▷W j) (W₂ j wd)
      ew zero    (a , b , c , g , f) = extZ (λ _ → ω) (F b c g) (F a b f)
      ew (suc j) (wd , x , h)        = extS j (ew j wd) (hᴿ j (Wᵣ j wd) (lt j wd x h))

    -- The cone with a given root label.
    mutual
      l⁰ : (j : ℕᵉ) (wd : Wrd j) → Q (I₂.⟦ fstW j ⟧o (W₂ j wd)) tt → Lw j wd
      l⁰ zero    (a , b , c , g , f) ŵ = tt , ŵ , F a b f tt ŵ , F b c g tt (F a b f tt ŵ) , refl , refl
      l⁰ (suc j) (wd , x , h)        ŵ =
        l⁰ j wd (hᴿ j (Wᵣ j wd) (lt j wd x h) tt ŵ) , ŵ , sym (rl j wd (hᴿ j (Wᵣ j wd) (lt j wd x h) tt ŵ))

      rl : (j : ℕᵉ) (wd : Wrd j) (ŵ : Q (I₂.⟦ fstW j ⟧o (W₂ j wd)) tt) → Ωo (fstW j) (ew j wd (l⁰ j wd ŵ)) ≡ ŵ
      rl zero    (a , b , c , g , f) ŵ = refl
      rl (suc j) (wd , x , h)        ŵ = refl

    Wω : (j : ℕᵉ) (wd : Wrd j) → Q (I₂.⟦ fstW j ⟧o (W₂ j wd)) tt → ΩC (Γ ▷W j) (W₂ j wd)
    Wω j wd ŵ = ew j wd (l⁰ j wd ŵ)

    -- Cells applied to the word.
    ap₁ : (j : ℕᵉ) (B : Ty (Γ ▷W j)) → I₁.⟦ ΠW j B ⟧T γ₁ → (wd : Wrd j) → I₁.⟦ B ⟧T (W₁ j wd)
    ap₁ zero    B c₁ (a , b , c , g , f) = c₁ a b c g f
    ap₁ (suc j) B c₁ (wd , x , h)        = ap₁ j (Πo (Π (hom oz (oso (fstW j))) B)) c₁ wd x (lt j wd x h)

    ap₂ : (j : ℕᵉ) (B : Ty (Γ ▷W j)) → I₂.⟦ ΠW j B ⟧T γ₂ → (wd : Wrd j) → I₂.⟦ B ⟧T (W₂ j wd)
    ap₂ zero    B c₂ (a , b , c , g , f) = c₂ a b c (F b c g) (F a b f)
    ap₂ (suc j) B c₂ (wd , x , h)        =
      ap₂ j (Πo (Π (hom oz (oso (fstW j))) B)) c₂ wd x (hᴿ j (Wᵣ j wd) (lt j wd x h))

    ----------------------------------------------------------------------
    -- the Cayley side's Π over source words, flattened.

    FlatL : (j : ℕᵉ) (B : Ty (Γ ▷W j)) → Leaf j B → I₁.⟦ ΠW j B ⟧T γ₁ → Set
    FlatL j B K c₁ = (wd : Wrd j) → K (W₁ j wd) (W₂ j wd) (Wᵣ j wd) (Lw j wd) (ew j wd) (ap₁ j B c₁ wd)

    flatB : (j : ℕᵉ) (B : Ty (Γ ▷W j)) (K : Leaf j B) (c₁ : I₁.⟦ ΠW j B ⟧T γ₁)
          → SrcL j B K γᵣ ⊤ (λ _ → ω) c₁ ≃ FlatL j B K c₁
    flatB zero    B K c₁ = cur5
    flatB (suc j) B K c₁ =
        flatB j (Πo (Π (hom oz (oso (fstW j))) B)) (sucLeaf j B K) c₁
      ● Π-fib (λ wd → Π-fib (λ x → Π-base (coeE (apᶠ (H x) (f₁ j wd))) _))
      ● cur3

    FlatF : (j : ℕᵉ) (B : Ty (Γ ▷W j)) → RelF ⟦ Γ ▷W j ⟧Cᴿ I₁.⟦ B ⟧T I₂.⟦ B ⟧T
          → I₁.⟦ ΠW j B ⟧T γ₁ → I₂.⟦ ΠW j B ⟧T γ₂ → Set
    FlatF j B Bᴿ c₁ c₂ = (wd : Wrd j) → Bᴿ (W₁ j wd) (W₂ j wd) (Wᵣ j wd) (ap₁ j B c₁ wd) (ap₂ j B c₂ wd)

    flatF : (j : ℕᵉ) (B : Ty (Γ ▷W j)) (Bᴿ : RelF ⟦ Γ ▷W j ⟧Cᴿ I₁.⟦ B ⟧T I₂.⟦ B ⟧T)
            (c₁ : I₁.⟦ ΠW j B ⟧T γ₁) (c₂ : I₂.⟦ ΠW j B ⟧T γ₂)
          → SrcF j B Bᴿ γᵣ c₁ c₂ ≃ FlatF j B Bᴿ c₁ c₂
    flatF zero    B Bᴿ c₁ c₂ = cur5
    flatF (suc j) B Bᴿ c₁ c₂ =
        flatF j (Πo (Π (hom oz (oso (fstW j))) B)) (sucRel j B Bᴿ) c₁ c₂
      ● Π-fib (λ wd → Π-fib (λ x → Π-base (coeE (apᶠ (H x) (f₁ j wd))) _))
      ● cur3
