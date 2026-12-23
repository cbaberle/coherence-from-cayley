{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- The restricted cell depends only on the words that start at the top
-- object, not on the rest of the cell.
--
-- A cell splits into its part X at the words that start at the top object
-- and the rest, Y (spl).  The theorem (rloc) says that the restriction of
-- the cell with parts (X , Y) is a value Rval X that does not mention Y.
-- Word.Step08 needs this to fix the point where the free face is read before
-- Y is known.
--
-- At a level ℓ, over a point ξ of Next.Ξ (tower ℓ) and cells c₁ c₂ č of the
-- next level:
--
--   E_R      RT ≃ Π wd h₁. Lᵀ wd h₁ (SrcE, flatF, ΠhomJ), and its value
--            at a word and letter (srcE-fwd, ΠhomJ's β-law);
--   Xval, τ′ X's value at the word through top, and its relation
--            (PtHyp's inverse);
--   Rval X   inv E_R (λ wd h₁ → coeᶠ TE (τ′ X wd h));
--   kAt, kBt the cell of spl⁻¹ (X , Y), at a word through top, is τ′
--            (the Cayley side's CellE, CellPE; the split at top: srcLΠ-inv,
--            srcLfib-inv);
--   rloc     rv (cR (spl⁻¹ (X , Y))) ≡ Rval X: E_R's value there is, by
--            Word.Step04's relational chain, the cell at the word through
--            top, hence τ′ (kAt, kBt), hence coeᶠ TE τ′ (by K).
------------------------------------------------------------------------

module Cayley.Comparison.FreeFace.Word.Step07 where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences using (Π-fib)
open import Cayley.Instances.SimplexStructure using (Dec ; yes ; no ; hedberg)
open import Cayley.Correctness.Syntax.Base using (module Syntax ; _≡ᶠ_ ; reflᶠ ; coeᶠ ; apᶠ ; symᶠ ; trᶠ)
open Syntax
open import Cayley.Correctness.Translation.Words using (ℕᵉ ; suc ; _▷W_ ; fstW)
open import Cayley.Correctness.Translation.JExtension using (module JExt)
open import Cayley.Correctness.Translation.PulledBackTelescope using (y')
open import Cayley.Correctness.Translation.Tower using (Lvl ; module Lvl ; module Next ; tower)
open import Cayley.Correctness.Translation.Levels using (Γₖ ; Aₖ)
open import Cayley.Correctness.Syntax.RelationalModel using (module RelModel)
open import Cayley.Correctness.Evaluation.Generic using (_≅ᶠ_ ; hᶠ ; coe≅ᶠ ; ≅ᶠ-sym)
open import Cayley.Correctness.Evaluation.Restriction using (apˢᶠ)
import Cayley.Recursion.Step as RCo
import Cayley.Correctness.NormalForms.Main as NC
open import Cayley.Comparison.CayleySide.LetterContraction using (module Letters)
open import Cayley.Comparison.CayleySide.PointwiseGeneric using (module Pointwise)
open import Cayley.Comparison.CayleySide.PointwiseCells using (module PtWords)
open import Cayley.Comparison.Support.RootedWords using (module Roots ; module Split)
open import Cayley.Comparison.Assembly.PeelingLevel using (module Peel)
open import Cayley.Comparison.FreeFace.Generic.Step01 using (module Wd)
open import Cayley.Comparison.FreeFace.Word.Step04 using (module RC)
open import Cayley.Comparison.FreeFace.Word.Step06 using (module TEM)
import Cayley.Comparison.Support.Factorisation as HF

-- Outer to inner.
≡ᶠ→≡' : {A : Set} {x y : A} → x ≡ᶠ y → x ≡ y
≡ᶠ→≡' reflᶠ = refl

-- By K: a value ≅ᶠ another is its coercion along any equality of types.
≅→coe : {A B : Set} {x : A} {y : B} → x ≅ᶠ y → (P : B ≡ᶠ A) → x ≡ᶠ coeᶠ P y
≅→coe (hᶠ reflᶠ reflᶠ) P = symᶠ (kc P _)
  where
    kc : {A : Set} (P : A ≡ᶠ A) (z : A) → coeᶠ P z ≡ᶠ z
    kc reflᶠ z = reflᶠ

module RL {Ob : Set} (H : Ob → Ob → Set) (m : (a b c : Ob) → H b c → H a b → H a c)
          (Q : Ob → ⊤ → Set)
          (F : (a b : Ob) → H a b → RCo.Fam Ob Q a b)
          (φ : (a b c : Ob) (g : H b c) (f : H a b)
             → F a c (m a b c g f) ≡ RCo.famcomp Ob Q a b c (F b c g) (F a b f))
          (dec : (x y : Ob) → Dec (x ≡ y)) (top : Ob) where

  open Wd H m Q F φ using (Wrd ; fstWrd)
  open RelModel H (RCo.Fam Ob Q) m (RCo.famcomp Ob Q) F φ
  open Letters H (RCo.Fam Ob Q) m (RCo.famcomp Ob Q) F φ using (Fᴿ ; rᴿ ; SrcE ; ΠhomJ ; CellE)
  open Pointwise H m Q F φ using (module Ω)
  open Ω using (ΩC ; ΩT)
  open PtWords H m Q F φ using (PtLeaf ; PtHyp ; CellPE ; SrcL)
  open RC H m Q F φ using (module FAt ; module RCh)
  module TE = TEM H m Q F φ
  module Pl = Peel H m Q F φ dec top
  open Roots H m Q F φ using (SrcL-Π ; RootLeaf)

  -- The split at top, read back at top.
  pickTop : {P : Ob → Set} (pa : P top) (g : Split.Off dec top P) → Split.pick dec top {P} pa g top (dec top top) ≡ pa
  pickTop {P} pa g with dec top top
  ... | yes p = ap (λ r → tr P (sym r) pa) (hedberg dec top top p refl)
  ... | no q  = ⊥-elim (q refl)

  -- ΠhomJ's β-law, at any paths.
  ΠhomJβ : {x₁ x₂ y₁ y₂ : Ob} (p : x₁ ≡ x₂) (q : y₁ ≡ y₂) (u : H x₁ y₁)
           (R : (v : RCo.Fam Ob Q x₂ y₂) → homR p q u v → Set) (k : (v : RCo.Fam Ob Q x₂ y₂) (r : homR p q u v) → R v r)
         → fst (ΠhomJ p q u R) k ≡ k (Fᴿ p q u) (rᴿ p q u)
  ΠhomJβ refl refl u R k = refl

  -- kA at any canonical word, generic in the level: the relational cell
  -- of a pointwise one, at the word, is PtHyp's inverse at the pointwise
  -- cell's value (Generic.Step08.kA, at any word).
  module KA (k : ℕᵉ) {γ₁ : I₁.⟦ Γₖ k ⟧C} {γ₂ : I₂.⟦ Γₖ k ⟧C} (γᵣ : ⟦ Γₖ k ⟧Cᴿ γ₁ γ₂) (ω₀ : ΩC (Γₖ k) γ₂)
            (c₁ : I₁.⟦ Aₖ k ⟧T γ₁) (c₂ : I₂.⟦ Aₖ k ⟧T γ₂) (č : ΩT (Aₖ k) ω₀ c₂) where

    module K = FAt {Γₖ k} {γ₁} {γ₂} γᵣ ω₀

    PtHk : (wd : Wrd (Lvl.m (tower k))) → _
    PtHk wd = PtHyp (Lvl.m (tower k)) (NC.bodyTw k) (K.A.W₁ (Lvl.m (tower k)) wd) (K.A.W₂ (Lvl.m (tower k)) wd)
                    (K.A.Wᵣ (Lvl.m (tower k)) wd) (K.A.Lw (Lvl.m (tower k)) wd) (K.A.ew (Lvl.m (tower k)) wd)
                    (K.FA.rE (tt , λ _ → refl) (Lvl.m (tower k)) wd)
                    (K.A.ap₁ (Lvl.m (tower k)) (Lvl.B (tower k)) c₁ wd) (K.A.ap₂ (Lvl.m (tower k)) (Lvl.B (tower k)) c₂ wd)
                    (K.FA.ď (Lvl.m (tower k)) (Lvl.B (tower k)) (λ _ → č) wd)

    kAg : (c : _) (wd : Wrd (Lvl.m (tower k)))
        → K.FA.apᴿ (Lvl.m (tower k)) (Lvl.B (tower k)) (inv (CellE k γᵣ c₁ c₂ ● CellPE k γᵣ ω₀ c₁ c₂ č) c) wd
        ≡ inv (PtHk wd) (fst (K.A.flatB (Lvl.m (tower k)) (Lvl.B (tower k)) (PtLeaf (Lvl.m (tower k)) (NC.bodyTw k)) c₁) c wd)
    kAg c wd =
        sym (inv-η (PtHk wd) _)
      ∙ ap (inv (PtHk wd))
           (  ap (fst (PtHk wd))
                 (sym (K.FA.srcE-fwd (Lvl.m (tower k)) (Lvl.B (tower k)) (λ w₁ w₂ wᵣ → ⟦ Lvl.B (tower k) ⟧Tᴿ wᵣ)
                                     (λ _ _ _ _ _ → ≃-refl) c₁ c₂ cᵣ wd))
            ∙ sym (K.FA.srcLE-fwd (Lvl.m (tower k)) (Lvl.B (tower k)) (λ w₁ w₂ wᵣ → ⟦ Lvl.B (tower k) ⟧Tᴿ wᵣ)
                                  (PtLeaf (Lvl.m (tower k)) (NC.bodyTw k)) (PtHyp (Lvl.m (tower k)) (NC.bodyTw k))
                                  (tt , λ _ → refl) c₁ c₂ (λ _ → č) (fst (CellE k γᵣ c₁ c₂) cᵣ) wd)
            ∙ ap (λ z → fst (K.A.flatB (Lvl.m (tower k)) (Lvl.B (tower k)) (PtLeaf (Lvl.m (tower k)) (NC.bodyTw k)) c₁) z wd)
                 (inv-ε (CellE k γᵣ c₁ c₂ ● CellPE k γᵣ ω₀ c₁ c₂ č) c))
      where
        cᵣ = inv (CellE k γᵣ c₁ c₂ ● CellPE k γᵣ ω₀ c₁ c₂ č) c

  -- The next cell at a word, in the two spellings of its level (at a
  -- variable word, where the two compare without unfolding apᴿ).
  bridgeAp : (n : ℕᵉ) {ξ₁ : I₁.⟦ Next.Ξ (tower n) ⟧C} {ξ₂ : I₂.⟦ Next.Ξ (tower n) ⟧C}
             (ξᵣ : ⟦ Next.Ξ (tower n) ⟧Cᴿ ξ₁ ξ₂) (ξω : ΩC (Next.Ξ (tower n)) ξ₂)
             {c₁ : I₁.⟦ Aₖ (suc n) ⟧T ξ₁} {c₂ : I₂.⟦ Aₖ (suc n) ⟧T ξ₂} (cᵣ : ⟦ Aₖ (suc n) ⟧Tᴿ ξᵣ c₁ c₂)
             (w : Wrd (suc (Lvl.m (tower n))))
           → FAt.FA.apᴿ {Next.Ξ (tower n)} {ξ₁} {ξ₂} ξᵣ ξω (suc (Lvl.m (tower n))) (Next.B' (tower n)) cᵣ w
           ≡ FAt.FA.apᴿ {Γₖ (suc n)} {ξ₁} {ξ₂} ξᵣ ξω (Lvl.m (tower (suc n))) (Lvl.B (tower (suc n))) cᵣ w
  bridgeAp n ξᵣ ξω cᵣ w = refl

  module At (ℓ : ℕᵉ) {ξ₁ : I₁.⟦ Next.Ξ (tower ℓ) ⟧C} {ξ₂ : I₂.⟦ Next.Ξ (tower ℓ) ⟧C}
            (ξᵣ : ⟦ Next.Ξ (tower ℓ) ⟧Cᴿ ξ₁ ξ₂) (ξω : ΩC (Next.Ξ (tower ℓ)) ξ₂)
            (c₁ : I₁.⟦ Next.K' (tower ℓ) ⟧T ξ₁) (c₂ : I₂.⟦ Next.K' (tower ℓ) ⟧T ξ₂) (č : ΩT (Next.K' (tower ℓ)) ξω c₂)
            (ŵt : Q top tt) where

    module B = FAt {Next.Ξ (tower ℓ) ▷o} {ξ₁ , top} {ξ₂ , top} (ξᵣ , refl {x = top}) (ξω , ŵt)
    module C = FAt {Next.Ξ (tower ℓ)} {ξ₁} {ξ₂} ξᵣ ξω

    BR : Ty (Next.Ξ (tower ℓ) ▷o ▷W Lvl.m (tower ℓ))
    BR = Π (hom (JExt.yW (y' (HF.AtL.b⁻ (tower ℓ))) (Lvl.m (tower ℓ))) (fstW (Lvl.m (tower ℓ)))) (HF.AtL.T₀ (tower ℓ))

    r₁⁰ = I₁.⟦ HF.AtL.r (tower ℓ) ⟧t ((ξ₁ , c₁) , top)
    r₂⁰ = I₂.⟦ HF.AtL.r (tower ℓ) ⟧t ((ξ₂ , c₂) , top)

    RT : Set
    RT = ⟦ HF.AtL.R (tower ℓ) ⟧Tᴿ {ξ₁ , top} {ξ₂ , top} (ξᵣ , refl) r₁⁰ r₂⁰

    -- The relational cell's R-component (Word.Step03.rv).
    rv : ⟦ Next.K' (tower ℓ) ⟧Tᴿ ξᵣ c₁ c₂ → RT
    rv cᵣ = ⟦ HF.AtL.r (tower ℓ) ⟧tᴿ {(ξ₁ , c₁) , top} {(ξ₂ , c₂) , top} ((ξᵣ , cᵣ) , refl)

    p⁻ : (wd : Wrd (Lvl.m (tower ℓ))) → _
    p⁻ wd = ⟦ JExt.yW (y' (HF.AtL.b⁻ (tower ℓ))) (Lvl.m (tower ℓ)) ⟧oᴿ (B.A.Wᵣ (Lvl.m (tower ℓ)) wd)

    q⁻ : (wd : Wrd (Lvl.m (tower ℓ))) → _
    q⁻ wd = ⟦ fstW (Lvl.m (tower ℓ)) ⟧oᴿ (B.A.Wᵣ (Lvl.m (tower ℓ)) wd)

    -- The letters of the restriction's words.
    Hw : Wrd (Lvl.m (tower ℓ)) → Set
    Hw wd = H (I₁.⟦ JExt.yW (y' (HF.AtL.b⁻ (tower ℓ))) (Lvl.m (tower ℓ)) ⟧o (B.A.W₁ (Lvl.m (tower ℓ)) wd))
              (I₁.⟦ fstW (Lvl.m (tower ℓ)) ⟧o (B.A.W₁ (Lvl.m (tower ℓ)) wd))

    Lᵀ : (wd : Wrd (Lvl.m (tower ℓ))) → Hw wd → Set
    Lᵀ wd h₁ = ⟦ HF.AtL.T₀ (tower ℓ) ⟧Tᴿ {B.A.W₁ (Lvl.m (tower ℓ)) wd , h₁} {B.A.W₂ (Lvl.m (tower ℓ)) wd , Fᴿ (p⁻ wd) (q⁻ wd) h₁}
                 (B.A.Wᵣ (Lvl.m (tower ℓ)) wd , rᴿ (p⁻ wd) (q⁻ wd) h₁)
                 (B.A.ap₁ (Lvl.m (tower ℓ)) BR r₁⁰ wd h₁) (B.A.ap₂ (Lvl.m (tower ℓ)) BR r₂⁰ wd (Fᴿ (p⁻ wd) (q⁻ wd) h₁))

    E_R : RT ≃ ((wd : Wrd (Lvl.m (tower ℓ))) (h₁ : Hw wd) → Lᵀ wd h₁)
    E_R = SrcE (Lvl.m (tower ℓ)) BR (λ w₁ w₂ wᵣ → ⟦ BR ⟧Tᴿ wᵣ) (λ _ _ _ _ _ → ≃-refl) (ξᵣ , refl) r₁⁰ r₂⁰
        ● B.A.flatF (Lvl.m (tower ℓ)) BR (λ w₁ w₂ wᵣ → ⟦ BR ⟧Tᴿ wᵣ) r₁⁰ r₂⁰
        ● Π-fib (λ wd → Π-fib (λ h₁ → ΠhomJ (p⁻ wd) (q⁻ wd) h₁ _))

    E_Rβ : (ρ : RT) (wd : Wrd (Lvl.m (tower ℓ))) (h₁ : Hw wd)
         → fst E_R ρ wd h₁ ≡ B.FA.apᴿ (Lvl.m (tower ℓ)) BR ρ wd h₁ (Fᴿ (p⁻ wd) (q⁻ wd) h₁) (rᴿ (p⁻ wd) (q⁻ wd) h₁)
    E_Rβ ρ wd h₁ =
        ΠhomJβ (p⁻ wd) (q⁻ wd) h₁ _ _
      ∙ ap (λ k → k h₁ (Fᴿ (p⁻ wd) (q⁻ wd) h₁) (rᴿ (p⁻ wd) (q⁻ wd) h₁))
           (B.FA.srcE-fwd (Lvl.m (tower ℓ)) BR (λ w₁ w₂ wᵣ → ⟦ BR ⟧Tᴿ wᵣ) (λ _ _ _ _ _ → ≃-refl) r₁⁰ r₂⁰ ρ wd)

    -- The letter at the base object top.
    Hmov : (wd : Wrd (Lvl.m (tower ℓ))) → Hw wd ≡ᶠ H top (fstWrd (Lvl.m (tower ℓ)) wd)
    Hmov wd = trᶠ (apᶠ (λ o → H o (I₁.⟦ fstW (Lvl.m (tower ℓ)) ⟧o (B.A.W₁ (Lvl.m (tower ℓ)) wd)))
                       (trᶠ (B.o₁ (y' (HF.AtL.b⁻ (tower ℓ))) (Lvl.m (tower ℓ)) wd)
                            (apˢᶠ (λ o → I₁.⟦ o ⟧o (ξ₁ , top)) (Lvl.yl (tower ℓ)))))
                  (apᶠ (H top) (symᶠ (B.A.f₁ (Lvl.m (tower ℓ)) wd)))

    hOf : (wd : Wrd (Lvl.m (tower ℓ))) → Hw wd → H top (fstWrd (Lvl.m (tower ℓ)) wd)
    hOf wd h₁ = coeᶠ (Hmov wd) h₁

    eOf : (wd : Wrd (Lvl.m (tower ℓ))) (h₁ : Hw wd) → h₁ ≅ᶠ hOf wd h₁
    eOf wd h₁ = ≅ᶠ-sym (coe≅ᶠ (Hmov wd) h₁)

    -- The next cell's word through top.
    w⁺ : (wd : Wrd (Lvl.m (tower ℓ))) → H top (fstWrd (Lvl.m (tower ℓ)) wd) → Wrd (suc (Lvl.m (tower ℓ)))
    w⁺ wd h = wd , top , h

    module KAs = KA (suc ℓ) {ξ₁} {ξ₂} ξᵣ ξω c₁ c₂ č

    module _ (X : Pl.AtLevel.TopPart ℓ ξᵣ ξω c₁) where

      Xval : (wd : Wrd (Lvl.m (tower ℓ))) (h : H top (fstWrd (Lvl.m (tower ℓ)) wd))
           → PtLeaf (suc (Lvl.m (tower ℓ))) (NC.bodyTw (suc ℓ))
               (C.A.W₁ (suc (Lvl.m (tower ℓ))) (w⁺ wd h)) (C.A.W₂ (suc (Lvl.m (tower ℓ))) (w⁺ wd h))
               (C.A.Wᵣ (suc (Lvl.m (tower ℓ))) (w⁺ wd h)) (C.A.Lw (suc (Lvl.m (tower ℓ))) (w⁺ wd h))
               (C.A.ew (suc (Lvl.m (tower ℓ))) (w⁺ wd h)) (C.A.ap₁ (suc (Lvl.m (tower ℓ))) (Lvl.B (tower (suc ℓ))) c₁ (w⁺ wd h))
      Xval wd h l =
        fst (C.A.flatB (Lvl.m (tower ℓ)) (Πo (Π (hom oz (oso (fstW (Lvl.m (tower ℓ))))) (Lvl.B (tower (suc ℓ)))))
                       (Pl.FibLeaf (Lvl.m (tower ℓ)) (Lvl.B (tower (suc ℓ))) (NC.bodyTw (suc ℓ)) (fst (snd l))) c₁)
            (X (fst (snd l))) wd (C.A.lt (Lvl.m (tower ℓ)) wd top h) l refl

      τ' : (wd : Wrd (Lvl.m (tower ℓ))) (h : H top (fstWrd (Lvl.m (tower ℓ)) wd)) → _
      τ' wd h = inv (KAs.PtHk (w⁺ wd h)) (Xval wd h)

      Rval : RT
      Rval = inv E_R (λ wd h₁ → coeᶠ (TE.At.TE (tower ℓ) ξᵣ ξω c₁ c₂ top ŵt wd (hOf wd h₁) h₁ (eOf wd h₁))
                                     (τ' wd (hOf wd h₁)))

    -- kB at the word through top: the pointwise cell of spl⁻¹ (X , Y)
    -- there is X's value.
    kBt : (X : Pl.AtLevel.TopPart ℓ ξᵣ ξω c₁) (Y : Pl.AtLevel.RestPart ℓ ξᵣ ξω c₁)
          (wd : Wrd (Lvl.m (tower ℓ))) (h : H top (fstWrd (Lvl.m (tower ℓ)) wd)) (l : C.A.Lw (suc (Lvl.m (tower ℓ))) (w⁺ wd h))
        → fst (KAs.K.A.flatB (Lvl.m (tower (suc ℓ))) (Lvl.B (tower (suc ℓ))) (PtLeaf (Lvl.m (tower (suc ℓ))) (NC.bodyTw (suc ℓ))) c₁)
              (inv (Pl.AtLevel.topSplit ℓ ξᵣ ξω c₁) (X , Y)) (w⁺ wd h) l
        ≡ Xval X wd h l
    kBt X Y wd h l =
        ap (λ k → k top (KAs.K.A.lt (Lvl.m (tower ℓ)) wd top h) l)
           (KAs.K.FA.srcLΠ-inv (Lvl.m (tower ℓ)) Bo Ob (RootLeaf (Lvl.m (tower ℓ)) (Lvl.B (tower (suc ℓ))) PL) c₁
                               (λ x → Split.pick dec top {λ x → SL x} Xs Y x (dec x top)) wd)
      ∙ ap (λ z → fst (KAs.K.A.flatB (Lvl.m (tower ℓ)) Bo (RootLeaf (Lvl.m (tower ℓ)) (Lvl.B (tower (suc ℓ))) PL top) c₁) z wd
                      (KAs.K.A.lt (Lvl.m (tower ℓ)) wd top h) l)
           (pickTop {λ x → SL x} Xs Y)
      ∙ ap (λ k → k (KAs.K.A.lt (Lvl.m (tower ℓ)) wd top h) l)
           (KAs.K.FA.srcLfib-inv (Lvl.m (tower ℓ)) Bo (RootLeaf (Lvl.m (tower ℓ)) (Lvl.B (tower (suc ℓ))) PL top)
                                 (λ w₁ w₂ wᵣ L ext d₁ → (x : Q top tt) → Pl.FibLeaf (Lvl.m (tower ℓ)) (Lvl.B (tower (suc ℓ))) (NC.bodyTw (suc ℓ)) x w₁ w₂ wᵣ L ext d₁)
                                 (Pl.topLeafE (Lvl.m (tower ℓ)) (Lvl.B (tower (suc ℓ))) (NC.bodyTw (suc ℓ))) c₁ s' wd)
      ∙ ap (λ k → inv (Pl.topLeafE (Lvl.m (tower ℓ)) (Lvl.B (tower (suc ℓ))) (NC.bodyTw (suc ℓ))
                                   (KAs.K.A.W₁ (Lvl.m (tower ℓ)) wd) (KAs.K.A.W₂ (Lvl.m (tower ℓ)) wd) (KAs.K.A.Wᵣ (Lvl.m (tower ℓ)) wd)
                                   (KAs.K.A.Lw (Lvl.m (tower ℓ)) wd) (KAs.K.A.ew (Lvl.m (tower ℓ)) wd)
                                   (KAs.K.A.ap₁ (Lvl.m (tower ℓ)) Bo c₁ wd)) k (KAs.K.A.lt (Lvl.m (tower ℓ)) wd top h) l)
           (KAs.K.FA.srcLΠ-inv (Lvl.m (tower ℓ)) Bo (Q top tt) (λ x → Pl.FibLeaf (Lvl.m (tower ℓ)) (Lvl.B (tower (suc ℓ))) (NC.bodyTw (suc ℓ)) x) c₁ X wd)
      where
        Bo = Πo (Π (hom oz (oso (fstW (Lvl.m (tower ℓ))))) (Lvl.B (tower (suc ℓ))))
        PL = PtLeaf (suc (Lvl.m (tower ℓ))) (NC.bodyTw (suc ℓ))
        SL : Ob → Set
        SL x = SrcL (Lvl.m (tower ℓ)) Bo (RootLeaf (Lvl.m (tower ℓ)) (Lvl.B (tower (suc ℓ))) PL x) ξᵣ ⊤ (λ _ → ξω) c₁
        Xs = inv (Pl.topE (Lvl.m (tower ℓ)) (Lvl.B (tower (suc ℓ))) (NC.bodyTw (suc ℓ)) ξᵣ ⊤ (λ _ → ξω) c₁) X
        s' = inv (SrcL-Π (Lvl.m (tower ℓ)) Bo (Q top tt) (λ x → Pl.FibLeaf (Lvl.m (tower ℓ)) (Lvl.B (tower (suc ℓ))) (NC.bodyTw (suc ℓ)) x) ξᵣ ⊤ (λ _ → ξω) c₁) X

    -- R-locality.
    module _ (X : Pl.AtLevel.TopPart ℓ ξᵣ ξω c₁) (Y : Pl.AtLevel.RestPart ℓ ξᵣ ξω c₁) where

      cY = inv (Pl.AtLevel.topSplit ℓ ξᵣ ξω c₁) (X , Y)
      cᵣY = inv (CellE (suc ℓ) ξᵣ c₁ c₂ ● CellPE (suc ℓ) ξᵣ ξω c₁ c₂ č) cY

      atTop : (wd : Wrd (Lvl.m (tower ℓ))) (h : H top (fstWrd (Lvl.m (tower ℓ)) wd))
            → KAs.K.FA.apᴿ (Lvl.m (tower (suc ℓ))) (Lvl.B (tower (suc ℓ))) cᵣY (w⁺ wd h) ≡ τ' X wd h
      atTop wd h = KAs.kAg cY (w⁺ wd h) ∙ ap (inv (KAs.PtHk (w⁺ wd h))) (funext (kBt X Y wd h))

      -- At a word and letter: E_R's value (E_Rβ), the relational chain
      -- (by K, the coercion along TE), the two spellings of the level
      -- (bridgeAp), and atTop.  (Composed with inferred types: stated,
      -- the composite's type is compared by unfolding E_R.)
      module _ (wd : Wrd (Lvl.m (tower ℓ))) (h₁ : Hw wd) where
        p1 : _
        p1 = E_Rβ (rv cᵣY) wd h₁
        p2 : _
        p2 = ≡ᶠ→≡' (≅→coe (RCh.rchain (tower ℓ) ξᵣ ξω cᵣY č top ŵt wd (hOf wd h₁) h₁ (eOf wd h₁))
                          (TE.At.TE (tower ℓ) ξᵣ ξω c₁ c₂ top ŵt wd (hOf wd h₁) h₁ (eOf wd h₁)))
        p3 : _
        p3 = ap (coeᶠ (TE.At.TE (tower ℓ) ξᵣ ξω c₁ c₂ top ŵt wd (hOf wd h₁) h₁ (eOf wd h₁)))
                (bridgeAp ℓ ξᵣ ξω cᵣY (w⁺ wd (hOf wd h₁)) ∙ atTop wd (hOf wd h₁))
        per : _
        per = p1 ∙ p2 ∙ p3

      rloc : rv cᵣY ≡ Rval X
      rloc = sym (inv-η E_R (rv cᵣY)) ∙ ap (inv E_R) (funext (λ wd → funext (λ h₁ → per wd h₁)))
