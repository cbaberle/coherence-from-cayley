{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- In the relational reading too, the type of the restricted cell at a word
-- is the type of the cell at the longer word.
--
-- At a canonical word and letter, the relation of the restricted cell is
-- that of the cell at the word through the base object, as an outer equality
-- of types that does not mention the relational cell.
--
-- At a level L, over a point ξ of Next.Ξ L, I₁ and I₂ next cells c₁ c₂
-- (no relational cell), the base object x, a canonical word wd and a
-- letter h (and h₁ ≅ᶠ h at the restriction's word):
--
--   e₁, e₂   the restriction's I₁ / I₂ values at (wd , h₁) are c₁ / c₂ at
--            the word through x (Word.Step04.IC through Word.Step02.Ind);
--   TE       ⟦ B′ ⟧ᴿ at the word through x, between c₁ and c₂ there,
--            ≡ᶠ ⟦ T₀ ⟧ᴿ at (wd , h₁), between the restriction's values:
--            Word.Step05.E₀ read at the canonical point, with the readings
--            of ι′ᵢ, liftW (suc m) (wko ∘ id) and N.σΨ, and e₁, e₂.
------------------------------------------------------------------------

module Cayley.Comparison.FreeFace.Word.Step06 where

open import Cayley.Foundations.Prelude
open import Cayley.Correctness.Syntax.Base using (module Syntax ; _≡ᶠ_ ; reflᶠ ; coeᶠ ; apᶠ ; symᶠ ; trᶠ ; hap)
open Syntax
open import Cayley.Correctness.Syntax.Conversions renaming (_≅∙_ to _≅∙ˢ_)
open import Cayley.Correctness.Translation.Words using (suc ; _▷W_ ; fstW ; liftW)
open import Cayley.Correctness.Translation.JExtension using (module JExt)
open import Cayley.Correctness.Translation.PulledBackTelescope using (y')
open import Cayley.Correctness.Translation.Tower using (Lvl ; module Lvl ; module Next)
open import Cayley.Correctness.Syntax.RelationalModel using (module RelModel ; rx)
open import Cayley.Correctness.Evaluation.Generic using (_≅ᶠ_ ; hᶠ ; coe≅ᶠ ; ≡→≅ᶠ ; ≅ᶠ-sym)
open import Cayley.Correctness.Evaluation.Restriction using (pairᶠ ; apˢᶠ)
import Cayley.Recursion.Step as RCo
open import Cayley.Comparison.CayleySide.LetterContraction using (module Letters)
open import Cayley.Comparison.CayleySide.PointwiseGeneric using (module Pointwise)
open import Cayley.Comparison.FreeFace.Generic.Step01 using (module Wd)
open import Cayley.Comparison.FreeFace.Generic.Step03 using (module Rd ; pairᴿ ; _≅∙_)
open import Cayley.Comparison.FreeFace.Word.Step02 using (module W0)
open import Cayley.Comparison.FreeFace.Word.Step04 using (module RC)
import Cayley.Comparison.FreeFace.Word.Step05 as Wm
import Cayley.Comparison.Support.Factorisation as HF

module TEM {Ob : Set} (H : Ob → Ob → Set) (m : (a b c : Ob) → H b c → H a b → H a c)
           (Q : Ob → ⊤ → Set)
           (F : (a b : Ob) → H a b → RCo.Fam Ob Q a b)
           (φ : (a b c : Ob) (g : H b c) (f : H a b)
              → F a c (m a b c g f) ≡ RCo.famcomp Ob Q a b c (F b c g) (F a b f)) where

  open Wd H m Q F φ using (Wrd ; fstWrd)
  open RelModel H (RCo.Fam Ob Q) m (RCo.famcomp Ob Q) F φ
  open Letters H (RCo.Fam Ob Q) m (RCo.famcomp Ob Q) F φ using (Fᴿ ; rᴿ)
  open Pointwise H m Q F φ using (module Ω)
  open Ω using (ΩC)
  open RC H m Q F φ
  open W0 H m Q F φ using (module G₁ ; module G₂ ; module Ind)
  module IC₁ = IC H m (λ a b h → h)
  module IC₂ = IC (RCo.Fam Ob Q) (RCo.famcomp Ob Q) F

  -- Relational types along a conversion, and along points.
  relE : {Γ : Con} {A B : Ty Γ} (e : A ≈ B) {x₁ : I₁.⟦ Γ ⟧C} {x₂ : I₂.⟦ Γ ⟧C} (xᵣ : ⟦ Γ ⟧Cᴿ x₁ x₂)
         {a₁ : I₁.⟦ A ⟧T x₁} {a₂ : I₂.⟦ A ⟧T x₂} {b₁ : I₁.⟦ B ⟧T x₁} {b₂ : I₂.⟦ B ⟧T x₂}
       → a₁ ≅ᶠ b₁ → a₂ ≅ᶠ b₂ → ⟦ A ⟧Tᴿ xᵣ a₁ a₂ ≡ᶠ ⟦ B ⟧Tᴿ xᵣ b₁ b₂
  relE {Γ} {A} {B} e {x₁} {x₂} xᵣ = gen I₁.⟦ e ⟧≈ I₂.⟦ e ⟧≈ ⟦ e ⟧≈ᴿ
    where
      gen : {F₁ G₁ : I₁.⟦ Γ ⟧C → Set} {F₂ G₂ : I₂.⟦ Γ ⟧C → Set} (P₁ : F₁ ≡ᶠ G₁) (P₂ : F₂ ≡ᶠ G₂)
            {R : (y₁ : I₁.⟦ Γ ⟧C) (y₂ : I₂.⟦ Γ ⟧C) → ⟦ Γ ⟧Cᴿ y₁ y₂ → F₁ y₁ → F₂ y₂ → Set}
            {R' : (y₁ : I₁.⟦ Γ ⟧C) (y₂ : I₂.⟦ Γ ⟧C) → ⟦ Γ ⟧Cᴿ y₁ y₂ → G₁ y₁ → G₂ y₂ → Set}
          → R ≡ᶠ rx P₁ P₂ R'
          → {a₁ : F₁ x₁} {a₂ : F₂ x₂} {b₁ : G₁ x₁} {b₂ : G₂ x₂} → a₁ ≅ᶠ b₁ → a₂ ≅ᶠ b₂ → R x₁ x₂ xᵣ a₁ a₂ ≡ᶠ R' x₁ x₂ xᵣ b₁ b₂
      gen reflᶠ reflᶠ reflᶠ (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) = reflᶠ

  relP : {Γ : Con} (A : Ty Γ) {x₁ x₁' : I₁.⟦ Γ ⟧C} {x₂ x₂' : I₂.⟦ Γ ⟧C} {xᵣ : ⟦ Γ ⟧Cᴿ x₁ x₂} {xᵣ' : ⟦ Γ ⟧Cᴿ x₁' x₂'}
       → x₁ ≡ᶠ x₁' → x₂ ≡ᶠ x₂' → xᵣ ≅ᶠ xᵣ'
       → {a₁ : I₁.⟦ A ⟧T x₁} {a₂ : I₂.⟦ A ⟧T x₂} {b₁ : I₁.⟦ A ⟧T x₁'} {b₂ : I₂.⟦ A ⟧T x₂'}
       → a₁ ≅ᶠ b₁ → a₂ ≅ᶠ b₂ → ⟦ A ⟧Tᴿ xᵣ a₁ a₂ ≡ᶠ ⟦ A ⟧Tᴿ xᵣ' b₁ b₂
  relP A reflᶠ reflᶠ (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) = reflᶠ

  module At (L : Lvl) {ξ₁ : I₁.⟦ Next.Ξ L ⟧C} {ξ₂ : I₂.⟦ Next.Ξ L ⟧C} (ξᵣ : ⟦ Next.Ξ L ⟧Cᴿ ξ₁ ξ₂) (ξω : ΩC (Next.Ξ L) ξ₂)
            (c₁ : I₁.⟦ Next.K' L ⟧T ξ₁) (c₂ : I₂.⟦ Next.K' L ⟧T ξ₂) (x : Ob) (ŵx : Q x tt)
            (wd : Wrd (Lvl.m L)) (h : H x (fstWrd (Lvl.m L) wd))
            (h₁ : H (I₁.⟦ JExt.yW (y' (HF.AtL.b⁻ L)) (Lvl.m L) ⟧o (Wd.At.W₁ H m Q F φ {Next.Ξ L ▷o} {ξ₁ , x} {ξ₂ , x} (ξᵣ , refl) (ξω , ŵx) (Lvl.m L) wd))
                    (I₁.⟦ fstW (Lvl.m L) ⟧o (Wd.At.W₁ H m Q F φ {Next.Ξ L ▷o} {ξ₁ , x} {ξ₂ , x} (ξᵣ , refl) (ξω , ŵx) (Lvl.m L) wd)))
            (eR : h₁ ≅ᶠ h) where

    module B = FAt {Next.Ξ L ▷o} {ξ₁ , x} {ξ₂ , x} (ξᵣ , refl {x = x}) (ξω , ŵx)
    module C = FAt {Next.Ξ L} {ξ₁} {ξ₂} ξᵣ ξω

    BR : Ty (Next.Ξ L ▷o ▷W Lvl.m L)
    BR = Π (hom (JExt.yW (y' (HF.AtL.b⁻ L)) (Lvl.m L)) (fstW (Lvl.m L))) (HF.AtL.T₀ L)

    p⁻ = ⟦ JExt.yW (y' (HF.AtL.b⁻ L)) (Lvl.m L) ⟧oᴿ (B.A.Wᵣ (Lvl.m L) wd)
    q⁻ = ⟦ fstW (Lvl.m L) ⟧oᴿ (B.A.Wᵣ (Lvl.m L) wd)

    yxB₁ : I₁.⟦ JExt.yW (y' (HF.AtL.b⁻ L)) (Lvl.m L) ⟧o (B.A.W₁ (Lvl.m L) wd) ≡ᶠ x
    yxB₁ = trᶠ (B.o₁ (y' (HF.AtL.b⁻ L)) (Lvl.m L) wd) (apˢᶠ (λ o → I₁.⟦ o ⟧o (ξ₁ , x)) (Lvl.yl L))

    yxB₂ : I₂.⟦ JExt.yW (y' (HF.AtL.b⁻ L)) (Lvl.m L) ⟧o (B.A.W₂ (Lvl.m L) wd) ≡ᶠ x
    yxB₂ = trᶠ (B.o₂ (y' (HF.AtL.b⁻ L)) (Lvl.m L) wd) (apˢᶠ (λ o → I₂.⟦ o ⟧o (ξ₂ , x)) (Lvl.yl L))

    yxBᵣ : p⁻ ≅ᶠ refl {x = x}
    yxBᵣ = B.oᵣ (y' (HF.AtL.b⁻ L)) (Lvl.m L) wd ≅∙ apˢ≅ (λ o → ⟦ o ⟧oᴿ {ξ₁ , x} {ξ₂ , x} (ξᵣ , refl)) (Lvl.yl L)

    -- The letter, in the three readings.
    h₂ = Fᴿ p⁻ q⁻ h₁
    hᵣ = rᴿ p⁻ q⁻ h₁

    hB : h₁ ≅ᶠ B.A.lt (Lvl.m L) wd x h
    hB = eR ≅∙ ≅ᶠ-sym (coe≅ᶠ (apᶠ (H x) (B.A.f₁ (Lvl.m L) wd)) h)

    -- e₁, e₂.
    r₁⁰ = I₁.⟦ HF.AtL.r L ⟧t ((ξ₁ , c₁) , x)
    r₂⁰ = I₂.⟦ HF.AtL.r L ⟧t ((ξ₂ , c₂) , x)

    module I1 = Ind {Next.Ξ L ▷o} {ξ₁ , x} {ξ₂ , x} (ξᵣ , refl) (ξω , ŵx)
    module I1C = Ind {Next.Ξ L} {ξ₁} {ξ₂} ξᵣ ξω

    e₁ : B.A.ap₁ (Lvl.m L) BR r₁⁰ wd h₁ ≅ᶠ C.A.ap₁ (suc (Lvl.m L)) (Next.B' L) c₁ (wd , x , h)
    e₁ = IC₁.appK (λ p → I₁.⟦ hom (JExt.yW (y' (HF.AtL.b⁻ L)) (Lvl.m L)) (fstW (Lvl.m L)) ⟧T p)
                  (λ p a → I₁.⟦ HF.AtL.T₀ L ⟧T (p , a)) (I1.ind₁ (Lvl.m L) wd)
                  (B.A.ap₁ (Lvl.m L) BR r₁⁰ wd) (G₁.ap⁰ (ξ₁ , x) (Lvl.m L) BR r₁⁰ wd)
                  (I1.ap₁≅ (Lvl.m L) BR r₁⁰ wd) h₁ hR (≅ᶠ-sym (coe≅ᶠ (apᶠ (λ p → I₁.⟦ hom (JExt.yW (y' (HF.AtL.b⁻ L)) (Lvl.m L)) (fstW (Lvl.m L)) ⟧T p) (I1.ind₁ (Lvl.m L) wd)) h₁))
       ≅∙ IC₁.At.ichain L ξ₁ c₁ x wd h hR (coe≅ᶠ (apᶠ (λ p → I₁.⟦ hom (JExt.yW (y' (HF.AtL.b⁻ L)) (Lvl.m L)) (fstW (Lvl.m L)) ⟧T p) (I1.ind₁ (Lvl.m L) wd)) h₁ ≅∙ eR)
       ≅∙ ≅ᶠ-sym (I1C.ap₁≅ (suc (Lvl.m L)) (Next.B' L) c₁ (wd , x , h))
      where
        hR = coeᶠ (apᶠ (λ p → I₁.⟦ hom (JExt.yW (y' (HF.AtL.b⁻ L)) (Lvl.m L)) (fstW (Lvl.m L)) ⟧T p) (I1.ind₁ (Lvl.m L) wd)) h₁

    h₂F : h₂ ≅ᶠ F x (fstWrd (Lvl.m L) wd) h
    h₂F = Fᴿc2 yxB₁ yxB₂ (symᶠ (B.A.f₁ (Lvl.m L) wd)) (B.f₂ (Lvl.m L) wd) yxBᵣ (B.fstR (Lvl.m L) wd) eR

    e₂ : B.A.ap₂ (Lvl.m L) BR r₂⁰ wd h₂ ≅ᶠ C.A.ap₂ (suc (Lvl.m L)) (Next.B' L) c₂ (wd , x , h)
    e₂ = IC₂.appK (λ p → I₂.⟦ hom (JExt.yW (y' (HF.AtL.b⁻ L)) (Lvl.m L)) (fstW (Lvl.m L)) ⟧T p)
                  (λ p a → I₂.⟦ HF.AtL.T₀ L ⟧T (p , a)) (I1.ind₂ (Lvl.m L) wd)
                  (B.A.ap₂ (Lvl.m L) BR r₂⁰ wd) (G₂.ap⁰ (ξ₂ , x) (Lvl.m L) BR r₂⁰ wd)
                  (I1.ap₂≅ (Lvl.m L) BR r₂⁰ wd) h₂ hR (≅ᶠ-sym (coe≅ᶠ P h₂))
       ≅∙ IC₂.At.ichain L ξ₂ c₂ x wd h hR (coe≅ᶠ P h₂ ≅∙ h₂F)
       ≅∙ ≅ᶠ-sym (I1C.ap₂≅ (suc (Lvl.m L)) (Next.B' L) c₂ (wd , x , h))
      where
        P = apᶠ (λ p → I₂.⟦ hom (JExt.yW (y' (HF.AtL.b⁻ L)) (Lvl.m L)) (fstW (Lvl.m L)) ⟧T p) (I1.ind₂ (Lvl.m L) wd)
        hR = coeᶠ P h₂

    -- The readings of ι′ᵢ, liftW (suc m) (wko ∘ id), and N.σΨ at the
    -- canonical point.
    module RLi = Rd.Lift H m Q F φ (Wm.AtL.Pkᵢ L) {ξ₁ , x} {ξ₂ , x} (ξᵣ , refl) (ξω , ŵx)
    module RLd = Rd.Lift H m Q F φ (Syntax.id {Next.Ξ L ▷o}) {ξ₁ , x} {ξ₂ , x} (ξᵣ , refl) (ξω , ŵx)

    ι'i₁ : I₁.⟦ Wm.AtL.ι'ᵢ L ⟧S (B.A.W₁ (Lvl.m L) wd , h₁) ≡ᶠ B.A.W₁ (suc (Lvl.m L)) (wd , x , h)
    ι'i₁ = pairᶠ (pairᶠ reflᶠ (≡→≅ᶠ yxB₁)) hB

    ι'i₂ : I₂.⟦ Wm.AtL.ι'ᵢ L ⟧S (B.A.W₂ (Lvl.m L) wd , h₂) ≡ᶠ B.A.W₂ (suc (Lvl.m L)) (wd , x , h)
    ι'i₂ = pairᶠ (pairᶠ reflᶠ (≡→≅ᶠ yxB₂)) (Fᴿc yxB₁ yxB₂ yxBᵣ hB)

    ι'iᵣ : ⟦ Wm.AtL.ι'ᵢ L ⟧Sᴿ {B.A.W₁ (Lvl.m L) wd , h₁} {B.A.W₂ (Lvl.m L) wd , h₂} (B.A.Wᵣ (Lvl.m L) wd , hᵣ)
         ≅ᶠ B.A.Wᵣ (suc (Lvl.m L)) (wd , x , h)
    ι'iᵣ = pairᴿ {Xᵣ = ⟦ Next.Ξ L ▷o ▷W Lvl.m L ▷o ⟧Cᴿ} (λ w₁ w₂ wᵣ → ⟦ hom oz (oso (fstW (Lvl.m L))) ⟧Tᴿ {w₁} {w₂} wᵣ)
                 (pairᶠ reflᶠ (≡→≅ᶠ yxB₁)) hB (pairᶠ reflᶠ (≡→≅ᶠ yxB₂)) (Fᴿc yxB₁ yxB₂ yxBᵣ hB)
                 (pairᴿ {Xᵣ = ⟦ Next.Ξ L ▷o ▷W Lvl.m L ⟧Cᴿ} (λ w₁ w₂ wᵣ o₁ o₂ → o₁ ≡ o₂) reflᶠ (≡→≅ᶠ yxB₁) reflᶠ (≡→≅ᶠ yxB₂)
                        (hᶠ reflᶠ reflᶠ) yxBᵣ)
                 (rᴿc yxB₁ yxB₂ yxBᵣ hB)

    PI₁ : I₁.⟦ liftW (suc (Lvl.m L)) (Wm.AtL.Pkᵢ L) ⟧S (I₁.⟦ Wm.AtL.ι'ᵢ L ⟧S (B.A.W₁ (Lvl.m L) wd , h₁))
        ≡ᶠ C.A.W₁ (suc (Lvl.m L)) (wd , x , h)
    PI₁ = trᶠ (apᶠ I₁.⟦ liftW (suc (Lvl.m L)) (Wm.AtL.Pkᵢ L) ⟧S ι'i₁) (RLi.L₁ (suc (Lvl.m L)) (wd , x , h))

    PI₂ : I₂.⟦ liftW (suc (Lvl.m L)) (Wm.AtL.Pkᵢ L) ⟧S (I₂.⟦ Wm.AtL.ι'ᵢ L ⟧S (B.A.W₂ (Lvl.m L) wd , h₂))
        ≡ᶠ C.A.W₂ (suc (Lvl.m L)) (wd , x , h)
    PI₂ = trᶠ (apᶠ I₂.⟦ liftW (suc (Lvl.m L)) (Wm.AtL.Pkᵢ L) ⟧S ι'i₂) (RLi.L₂ (suc (Lvl.m L)) (wd , x , h))

    PIᵣ : ⟦ liftW (suc (Lvl.m L)) (Wm.AtL.Pkᵢ L) ⟧Sᴿ (⟦ Wm.AtL.ι'ᵢ L ⟧Sᴿ {B.A.W₁ (Lvl.m L) wd , h₁} {B.A.W₂ (Lvl.m L) wd , h₂} (B.A.Wᵣ (Lvl.m L) wd , hᵣ))
        ≅ᶠ C.A.Wᵣ (suc (Lvl.m L)) (wd , x , h)
    PIᵣ = apd3 (λ a b c → ⟦ liftW (suc (Lvl.m L)) (Wm.AtL.Pkᵢ L) ⟧Sᴿ {a} {b} c) ι'i₁ ι'i₂ ι'iᵣ
        ≅∙ RLi.Lᵣ (suc (Lvl.m L)) (wd , x , h)

    PS₁ : I₁.⟦ Wm.AtL.N.σΨ L ⟧S (B.A.W₁ (Lvl.m L) wd , h₁) ≡ᶠ (B.A.W₁ (Lvl.m L) wd , h₁)
    PS₁ = pairᶠ (RLd.L₁ (Lvl.m L) wd) (ccI₁ (Wm.AtL.N.eh L) (B.A.W₁ (Lvl.m L) wd) h₁)

    PS₂ : I₂.⟦ Wm.AtL.N.σΨ L ⟧S (B.A.W₂ (Lvl.m L) wd , h₂) ≡ᶠ (B.A.W₂ (Lvl.m L) wd , h₂)
    PS₂ = pairᶠ (RLd.L₂ (Lvl.m L) wd) (ccI₂ (Wm.AtL.N.eh L) (B.A.W₂ (Lvl.m L) wd) h₂)

    PSᵣ : ⟦ Wm.AtL.N.σΨ L ⟧Sᴿ {B.A.W₁ (Lvl.m L) wd , h₁} {B.A.W₂ (Lvl.m L) wd , h₂} (B.A.Wᵣ (Lvl.m L) wd , hᵣ)
        ≅ᶠ _,_ {B = λ wᵣ → ⟦ hom (JExt.yW (y' (HF.AtL.b⁻ L)) (Lvl.m L)) (fstW (Lvl.m L)) ⟧Tᴿ wᵣ h₁ h₂} (B.A.Wᵣ (Lvl.m L) wd) hᵣ
    PSᵣ = pairᴿ {Xᵣ = ⟦ Next.Ξ L ▷o ▷W Lvl.m L ⟧Cᴿ}
                (λ w₁ w₂ wᵣ → ⟦ hom (JExt.yW (y' (HF.AtL.b⁻ L)) (Lvl.m L)) (fstW (Lvl.m L)) ⟧Tᴿ {w₁} {w₂} wᵣ)
                (RLd.L₁ (Lvl.m L) wd) (ccI₁ (Wm.AtL.N.eh L) (B.A.W₁ (Lvl.m L) wd) h₁)
                (RLd.L₂ (Lvl.m L) wd) (ccI₂ (Wm.AtL.N.eh L) (B.A.W₂ (Lvl.m L) wd) h₂)
                (RLd.Lᵣ (Lvl.m L) wd) (ccIᵣ (Wm.AtL.N.eh L) (B.A.Wᵣ (Lvl.m L) wd) hᵣ)

    -- The restriction's relation at (wd , h₁), and the next cell's at the
    -- word through x.
    Lᵀ : Set
    Lᵀ = ⟦ HF.AtL.T₀ L ⟧Tᴿ {B.A.W₁ (Lvl.m L) wd , h₁} {B.A.W₂ (Lvl.m L) wd , h₂} (B.A.Wᵣ (Lvl.m L) wd , hᵣ)
           (B.A.ap₁ (Lvl.m L) BR r₁⁰ wd h₁) (B.A.ap₂ (Lvl.m L) BR r₂⁰ wd h₂)

    Bx : Set
    Bx = ⟦ Next.B' L ⟧Tᴿ (C.A.Wᵣ (suc (Lvl.m L)) (wd , x , h))
           (C.A.ap₁ (suc (Lvl.m L)) (Next.B' L) c₁ (wd , x , h)) (C.A.ap₂ (suc (Lvl.m L)) (Next.B' L) c₂ (wd , x , h))

    private
      a₁ = coeᶠ (apᶠ I₁.⟦ Next.B' L ⟧T (symᶠ PI₁)) (C.A.ap₁ (suc (Lvl.m L)) (Next.B' L) c₁ (wd , x , h))
      a₂ = coeᶠ (apᶠ I₂.⟦ Next.B' L ⟧T (symᶠ PI₂)) (C.A.ap₂ (suc (Lvl.m L)) (Next.B' L) c₂ (wd , x , h))

    TE : Bx ≡ᶠ Lᵀ
    TE = trᶠ (symᶠ (relP (Next.B' L) PI₁ PI₂ PIᵣ
                         (coe≅ᶠ (apᶠ I₁.⟦ Next.B' L ⟧T (symᶠ PI₁)) (C.A.ap₁ (suc (Lvl.m L)) (Next.B' L) c₁ (wd , x , h)))
                         (coe≅ᶠ (apᶠ I₂.⟦ Next.B' L ⟧T (symᶠ PI₂)) (C.A.ap₂ (suc (Lvl.m L)) (Next.B' L) c₂ (wd , x , h)))))
             (trᶠ (relE (Wm.AtL.E₀ L) {B.A.W₁ (Lvl.m L) wd , h₁} {B.A.W₂ (Lvl.m L) wd , h₂} (B.A.Wᵣ (Lvl.m L) wd , hᵣ)
                        (≅ᶠ-sym (coe≅ᶠ (hap I₁.⟦ Wm.AtL.E₀ L ⟧≈ (B.A.W₁ (Lvl.m L) wd , h₁)) a₁))
                        (≅ᶠ-sym (coe≅ᶠ (hap I₂.⟦ Wm.AtL.E₀ L ⟧≈ (B.A.W₂ (Lvl.m L) wd , h₂)) a₂)))
                  (relP (HF.AtL.T₀ L) PS₁ PS₂ PSᵣ
                        (coe≅ᶠ (hap I₁.⟦ Wm.AtL.E₀ L ⟧≈ (B.A.W₁ (Lvl.m L) wd , h₁)) a₁
                          ≅∙ coe≅ᶠ (apᶠ I₁.⟦ Next.B' L ⟧T (symᶠ PI₁)) (C.A.ap₁ (suc (Lvl.m L)) (Next.B' L) c₁ (wd , x , h))
                          ≅∙ ≅ᶠ-sym e₁)
                        (coe≅ᶠ (hap I₂.⟦ Wm.AtL.E₀ L ⟧≈ (B.A.W₂ (Lvl.m L) wd , h₂)) a₂
                          ≅∙ coe≅ᶠ (apᶠ I₂.⟦ Next.B' L ⟧T (symᶠ PI₂)) (C.A.ap₂ (suc (Lvl.m L)) (Next.B' L) c₂ (wd , x , h))
                          ≅∙ ≅ᶠ-sym e₂)))
