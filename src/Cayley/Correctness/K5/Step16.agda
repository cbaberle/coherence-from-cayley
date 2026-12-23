{-# OPTIONS --two-level --without-K --lossy-unification --save-metas #-}

------------------------------------------------------------------------
-- The J-extension of the pentagonator, at reflexive lifts, is the
-- pentagonator.
--
-- At L₃, the level of K₃ (cell in L3): the translated associator
-- ⟦ Next.ĉ L₃ ⟧ at a point γ₄ of Ξ' ▷o, applied to the translated word with
-- refl lifts (cast along eWc), is heterogeneously equal to the pentagonator
-- cell (snd (fst γ₄)) applied to the word of length two, g f h x̂.
--
-- The β-law of K5.Step15 is written at the length suc zero, while Next
-- spells the length Lvl.m L, and comparing two spellings of JCell's terms
-- unfolds JCell.D and the chain map.  So one lemma (allE) matches on n ≡ˢ
-- suc zero, and its statement (ConclE, with XT and ψpt) is a type family
-- defined by matching, with the cell's value and d's boxed value as
-- arguments: at the instance it reduces to a statement about Next's own ĉ
-- and d.  No term is cast.
--
-- The base case (part4 in L3): Next.d is a coercion of appL (suc m) Pk tk [
-- ι' ]t; at the word, ι' is the word of length two (s3), and the application
-- is tk's value there (appLN'), which is the cell variable.  The junctions
-- are boxed (coeKT, evT≅): a coercion's spelling of its source type meets
-- the term's own only inside BoxT.
------------------------------------------------------------------------

module Cayley.Correctness.K5.Step16 where

open import Agda.Primitive
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
open import Cayley.Correctness.Syntax.Base
open Syntax
open import Cayley.Correctness.Syntax.Conversions
open import Cayley.Correctness.Translation.Translation
open import Cayley.Correctness.Translation.Words
open import Cayley.Correctness.Translation.Application using (appL)
open import Cayley.Correctness.Translation.Tower
open import Cayley.Correctness.Translation.PulledBackTelescope
open import Cayley.Correctness.Translation.JExtension
open import Cayley.Correctness.Translation.CellExtension
open import Cayley.Correctness.Evaluation.Generic
open import Cayley.Correctness.Evaluation.CellExtension
open import Cayley.Correctness.K5.Step14
open import Cayley.Correctness.K5.Step15

module _ {Ob : Set} (H : Ob → Ob → Set) (m : (a b c : Ob) → H b c → H a b → H a c) where
  open Interp H m

  ------------------------------------------------------------------------
  -- Application along a word of length two, at a length spelled n with
  -- n ≡ˢ 1: the point and the application are built after matching, and
  -- the length is read off the applied term's type by unification.

  ptN : {Y₀ : Con} (n : ℕᵉ) → n ≡ˢ suc zero → (γ : ⟦ Y₀ ⟧C) (a b c : Ob) (g : H b c) (f : H a b) (x : Ob) (h : H x a)
        (y : Ob) (x̂ : H y x) → ⟦ Y₀ ▷W suc n ⟧C
  ptN .(suc zero) reflˢ γ a b c g f x h y x̂ = (((((((((γ , a) , b) , c) , g) , f) , x) , h) , y) , x̂)

  appN : {Γ' Y₀ : Con} (n : ℕᵉ) (en : n ≡ˢ suc zero) {B : Ty (Γ' ▷W suc n)} (P : Sub Y₀ Γ') (γ : ⟦ Y₀ ⟧C)
       → ⟦ ΠW (suc n) B [ P ]T ⟧T γ
       → (a b c : Ob) (g : H b c) (f : H a b) (x : Ob) (h : H x a) (y : Ob) (x̂ : H y x)
       → ⟦ B [ liftW (suc n) P ]T ⟧T (ptN n en γ a b c g f x h y x̂)
  appN .(suc zero) reflˢ P γ F a b c g f x h y x̂ = F a b c g f x h y x̂

  appLN' : {Γ' Y₀ : Con} {n : ℕᵉ} {B : Ty (Γ' ▷W suc n)} (P : Sub Y₀ Γ')
           (t : Tm Y₀ (ΠW (suc n) B [ P ]T)) (en : n ≡ˢ suc zero) (γ : ⟦ Y₀ ⟧C) {F : ⟦ ΠW (suc n) B [ P ]T ⟧T γ} → ⟦ t ⟧t γ ≡ᶠ F
         → (a b c : Ob) (g : H b c) (f : H a b) (x : Ob) (h : H x a) (y : Ob) (x̂ : H y x)
         → ⟦ appL (suc n) P t ⟧t (ptN n en γ a b c g f x h y x̂) ≡ᶠ appN n en P γ F a b c g f x h y x̂
  appLN' P t reflˢ γ reflᶠ a b c g f x h y x̂ = reflᶠ

  -- A coerced term's value, boxed: the coercion's own spelling of the
  -- source type meets another only inside BoxT.
  coeKT : {X : Con} {A B : Ty X} (u : Tm X B) {e : A ≈ B} {t : Tm X A} → u ≡ˢ coe e t
        → (P : ⟦ X ⟧C) → ⟦ u ⟧t P ≅ᶠ evT H m t P
  coeKT .(coe e t) {e} {t} reflˢ P = ≅ᶠ-tr (coe≅ᶠ (hap ⟦ e ⟧≈ P) (⟦ t ⟧t P)) (≅ᶠ-sym (evT≅ H m t P))

  -- Coercion along a loop (K).
  coeId : {A : Set} (p : A ≡ᶠ A) (x : A) → coeᶠ p x ≡ᶠ x
  coeId reflᶠ x = reflᶠ

  -- A substituted term, read off its definition.
  tmSubK : {X Z : Con} {A : Ty Z} {s₁ : Sub X Z} (u : Tm X (A [ s₁ ]T)) {t : Tm Z A} → u ≡ˢ t [ s₁ ]t
         → (P : ⟦ X ⟧C) → ⟦ u ⟧t P ≡ᶠ ⟦ t ⟧t (⟦ s₁ ⟧S P)
  tmSubK {s₁ = s₁} .(t [ s₁ ]t) {t = t} reflˢ P = reflᶠ

  ------------------------------------------------------------------------
  -- The bridge: the β-law at refl lifts (K5.Step15) at a length spelled n
  -- with n ≡ˢ 1.  One lemma matches on the equation; its statement is a
  -- type family defined by matching, with the cell's value an argument,
  -- so that at an instance it reduces to the instance's own ĉ and d.  No
  -- second spelling of JCell's terms is ever compared, and d is never
  -- cast.

  -- The world's type at the word.
  XT : {Γ : Con} (n : ℕᵉ) → n ≡ˢ suc zero → (B : Ty (Γ ▷W n)) (b : PB Γ) → Tm (Y b) (ΠW n B [ 𝒞p Γ ]T [ ρ b ]T)
     → (P₀ : ⟦ Y b ⟧C) (a b' c x : Ob) (g : H b' c) (f' : H a b') (h : H x a) → Set
  XT .(suc zero) reflˢ B b f P₀ a b' c x g f' h =
    ⟦_⟧T {Γ = Y b ▷W suc zero} (hom (JExt.yW (y' b) (suc zero)) (fstW (suc zero))) (((((((P₀ , a) , b') , c) , g) , f') , x) , h)

  -- The word as a point of Ψ₀.
  ψpt : {Γ : Con} (n : ℕᵉ) (en : n ≡ˢ suc zero) (B : Ty (Γ ▷W n)) (b : PB Γ) (f : Tm (Y b) (ΠW n B [ 𝒞p Γ ]T [ ρ b ]T))
        (P₀ : ⟦ Y b ⟧C) (a b' c x : Ob) (g : H b' c) (f' : H a b') (h : H x a)
      → XT n en B b f P₀ a b' c x g f' h → ⟦ JCell.Ψ₀ n B b f ⟧C
  ψpt .(suc zero) reflˢ B b f P₀ a b' c x g f' h x̂ₜ = ((((((((P₀ , a) , b') , c) , g) , f') , x) , h) , x̂ₜ)

  -- The statement: v at the word with refl lifts is W.  Both values are
  -- arguments, so that the instance's spelling of ĉ and of d's box is
  -- the one its statement is made in.
  ConclE : {Γ : Con} (n : ℕᵉ) (en : n ≡ˢ suc zero) (B : Ty (Γ ▷W n)) (b : PB Γ) (f : Tm (Y b) (ΠW n B [ 𝒞p Γ ]T [ ρ b ]T))
           (P₀ : ⟦ Y b ⟧C) (v : ⟦ 𝒞T (ΠW n B) [ ρ b , f ]T ⟧T P₀)
           (a b' c x : Ob) (g : H b' c) (f' : H a b') (h : H x a) (x̂ : H (⟦ 𝒞y Γ ⟧o (⟦ ρ b ⟧S P₀)) x)
           {W' : Set} (W : W') → SSet₁
  ConclE .(suc zero) reflˢ B b f P₀ v a b' c x g f' h x̂ W =
    castv H m (JC1.eWc H m B b f) {pt = ⟦ ρ b ⟧S P₀} {F = ⟦ f ⟧t P₀} v
          a (m _ _ _ h x̂) b' (m _ _ _ f' (m _ _ _ h x̂)) c (m _ _ _ g (m _ _ _ f' (m _ _ _ h x̂))) g refl f' refl x x̂ h refl
    ≅ᶠ W

  allE : {Γ : Con} (n : ℕᵉ) (en : n ≡ˢ suc zero) (B : Ty (Γ ▷W n)) (b : PB Γ) (f : Tm (Y b) (ΠW n B [ 𝒞p Γ ]T [ ρ b ]T))
         (d : Tm (JCell.Ψ₀ n B b f) (JCell.D n B b f [ JExt.sec (y' b) n (JCell.Ψ₀ n B b f) (JCell.τ₀ n B b f) (JCell.w₀ n B b f) ]T))
         (P₀ : ⟦ Y b ⟧C) (a b' c x : Ob) (g : H b' c) (f' : H a b') (h : H x a) (x̂ : H (⟦ 𝒞y Γ ⟧o (⟦ ρ b ⟧S P₀)) x)
         (x̂ₜ : XT n en B b f P₀ a b' c x g f' h) → x̂ ≅ᶠ x̂ₜ
       → ConclE n en B b f P₀ (⟦ JCell.ĉ n B b f d ⟧t P₀) a b' c x g f' h x̂ (evT H m d (ψpt n en B b f P₀ a b' c x g f' h x̂ₜ))
  allE {Γ} .(suc zero) reflˢ B b f d P₀ a b' c x g f' h x̂ x̂ₜ ex =
    ≅ᶠ-tr (Asm.WithD.At.totalT H m B b f d P₀ a b' c x g f' h x̂)
          (apd≅ (evT H m {Γ' = JCell.Ψ₀ (suc zero) B b f}
                     {A = _[_]T {JExt.ext (y' b) (suc zero) (JCell.Ψ₀ (suc zero) B b f) (JCell.τ₀ (suc zero) B b f) (JCell.w₀ (suc zero) B b f)}
                                (JCell.D (suc zero) B b f)
                                (JExt.sec (y' b) (suc zero) (JCell.Ψ₀ (suc zero) B b f) (JCell.τ₀ (suc zero) B b f) (JCell.w₀ (suc zero) B b f))} d)
                (Asm.WithD.At.ψ-eq H m B b f d P₀ a b' c x g f' h x̂ x̂ₜ ex))

  ------------------------------------------------------------------------
  -- At L₃: the translated associator at the word with refl lifts is the
  -- pentagonator cell π at the word of length two.

  module L3 (ξ : ⟦ Next.Ξ L₃ ⟧C) (π : ⟦ Next.K' L₃ ⟧T ξ) (y₀ : Ob) (a b' c x : Ob) (g : H b' c) (f' : H a b') (h : H x a)
            (x̂ : H y₀ x) where

    γ₄ : ⟦ Next.Ξ' L₃ ▷o ⟧C
    γ₄ = ((ξ , π) , y₀)

    -- The β-law, through the bridge.
    βL : _
    βL = allE {Γ = Lvl.Γ L₃} (Lvl.m L₃) reflˢ (Lvl.B L₃) (Next.b L₃) (Next.f L₃) (Next.d L₃) γ₄ a b' c x g f' h x̂ x̂ (≡→≅ᶠ reflᶠ)

    -- d at the word is π at the word of length two.
    ψT : ⟦ JCell.Ψ₀ (Lvl.m L₃) (Lvl.B L₃) (Next.b L₃) (Next.f L₃) ⟧C
    ψT = ((((((((γ₄ , a) , b') , c) , g) , f') , x) , h) , x̂)

    s1 : _
    s1 = coeKT (Next.d L₃) reflˢ ψT

    s2 : _
    s2 = tmSubK (Next.d₀ L₃) reflˢ ψT

    s3 : ⟦ Next.ι' L₃ ⟧S ψT ≡ᶠ ptN {Y₀ = Next.Ξ' L₃ ▷o} (Lvl.m L₃) reflˢ γ₄ a b' c g f' x h y₀ x̂
    s3 = apᶠ (λ z → (((((((((γ₄ , a) , b') , c) , g) , f') , x) , h) , y₀) , z)) (coeId _ x̂)

    s4 : _
    s4 = appLN' (Next.Pk L₃) (Next.tk L₃) reflˢ γ₄ {F = π} reflᶠ a b' c g f' x h y₀ x̂

    s23 : _
    s23 = ≅ᶠ-tr (≡→≅ᶠ s2) (≅ᶠ-tr (apd≅ ⟦ appL (suc (Lvl.m L₃)) (Next.Pk L₃) (Next.tk L₃) ⟧t s3) (≡→≅ᶠ s4))

    part4 : _
    part4 = ≅ᶠ-tr (evT≅ H m (Next.d L₃) ψT) (≅ᶠ-tr s1 (≅ᶠ-tr (evT≅ H m (Next.d₀ L₃) ψT) s23))

    -- The translated associator at the word with refl lifts.
    cell : _
    cell = ≅ᶠ-tr βL part4
