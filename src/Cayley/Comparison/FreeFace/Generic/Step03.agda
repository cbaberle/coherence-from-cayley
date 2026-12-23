{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- Substitution under a word, and moving a word's first object to the front,
-- take canonical words to canonical words, in all four readings.
--
-- The four readings are I₁, I₂, the relational one, and Ω, and the
-- statements are outer equalities.
--
--   pairᴿ, pairΩ         heterogeneous pairs in relational and Ω points;
--   NF lemmas            each letter of a canonical word is, up to an
--                        outer equality, base-free: lt ≅ h, hᴿ ≅ F h,
--                        rᴿ ≅ refl, rl ≅ refl (by cases on the length:
--                        at a constructor they compute);
--   Lift.L₁ L₂ Lᵣ Lω     ⟦ liftW j σ ⟧ at the canonical word over δ is the
--                        canonical word over ⟦ σ ⟧ δ;
--   Sw.S₁ S₂ Sᵣ Sω       ⟦ sw j ⟧ (Support.CanonicalSubstitution) at the
--                        canonical word over ξ with a root x is the
--                        canonical word over (ξ , x).
--
-- Each by induction on the word length, two clauses.
------------------------------------------------------------------------

module Cayley.Comparison.FreeFace.Generic.Step03 where

open import Cayley.Foundations.Prelude
open import Cayley.Correctness.Syntax.Base using (module Syntax ; _≡ᶠ_ ; reflᶠ ; apᶠ ; hap)
open Syntax
open import Cayley.Correctness.Translation.Words using (ℕᵉ ; zero ; suc ; _▷W_ ; fstW ; liftW ; eW)
open import Cayley.Correctness.Syntax.RelationalModel using (module RelModel ; RelF ; ΣR)
open import Cayley.Correctness.Evaluation.StrictLifts using (PredF ; ΣΩ)
open import Cayley.Correctness.Evaluation.Generic using (_≅ᶠ_ ; hᶠ ; coe≅ᶠ ; ≡→≅ᶠ ; ≅→≡ᶠ ; ≅ᶠ-sym ; ≅ᶠ-tr)
open import Cayley.Correctness.Evaluation.Restriction using (pairᶠ)
import Cayley.Recursion.Step as RCo
open import Cayley.Comparison.CayleySide.LetterContraction using (module Letters)
open import Cayley.Comparison.CayleySide.PointwiseGeneric using (module Pointwise)
open import Cayley.Comparison.CayleySide.PointwiseCells using (module PtWords)
open import Cayley.Comparison.Support.CanonicalSubstitution using (sw ; swf ; πs)
open import Cayley.Correctness.Syntax.Conversions using (reflˢ ; symˢ ; apˢ)
open import Cayley.Correctness.Translation.ConversionLemmas using (homˢ)
open import Cayley.Comparison.FreeFace.Generic.Step01 using (module Wd)

------------------------------------------------------------------------
-- Heterogeneous pairs.

pairᴿ : {X₁ X₂ : Set} {Xᵣ : X₁ → X₂ → Set} {F₁ : X₁ → Set} {F₂ : X₂ → Set} (R : RelF Xᵣ F₁ F₂)
        {x₁ x₁' : X₁} {a₁ : F₁ x₁} {a₁' : F₁ x₁'} {x₂ x₂' : X₂} {a₂ : F₂ x₂} {a₂' : F₂ x₂'}
        {xᵣ : Xᵣ x₁ x₂} {xᵣ' : Xᵣ x₁' x₂'} {aᵣ : R x₁ x₂ xᵣ a₁ a₂} {aᵣ' : R x₁' x₂' xᵣ' a₁' a₂'}
      → x₁ ≡ᶠ x₁' → a₁ ≅ᶠ a₁' → x₂ ≡ᶠ x₂' → a₂ ≅ᶠ a₂' → xᵣ ≅ᶠ xᵣ' → aᵣ ≅ᶠ aᵣ'
      → _≅ᶠ_ {A = ΣR Xᵣ R (x₁ , a₁) (x₂ , a₂)} {B = ΣR Xᵣ R (x₁' , a₁') (x₂' , a₂')} (xᵣ , aᵣ) (xᵣ' , aᵣ')
pairᴿ R reflᶠ (hᶠ reflᶠ reflᶠ) reflᶠ (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) = hᶠ reflᶠ reflᶠ

pairΩ : {X : Set} {Xω : X → Set} {F : X → Set} (P : PredF Xω F)
        {x x' : X} {a : F x} {a' : F x'} {w : Xω x} {w' : Xω x'} {p : P x w a} {p' : P x' w' a'}
      → x ≡ᶠ x' → a ≅ᶠ a' → w ≅ᶠ w' → p ≅ᶠ p'
      → _≅ᶠ_ {A = ΣΩ Xω P (x , a)} {B = ΣΩ Xω P (x' , a')} (w , p) (w' , p')
pairΩ P reflᶠ (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) = hᶠ reflᶠ reflᶠ

sndᶠ : {A : Set} {B : A → Set} {p q : Σ A B} → p ≡ᶠ q → snd p ≅ᶠ snd q
sndᶠ reflᶠ = hᶠ reflᶠ reflᶠ

-- Paths.
refl≅ : {A A' : Set} {a : A} {a' : A'} → a ≅ᶠ a' → refl {x = a} ≅ᶠ refl {x = a'}
refl≅ (hᶠ reflᶠ reflᶠ) = hᶠ reflᶠ reflᶠ

-- Three-fold transitivity.
_≅∙_ : {A B C : Set} {x : A} {y : B} {z : C} → x ≅ᶠ y → y ≅ᶠ z → x ≅ᶠ z
_≅∙_ = ≅ᶠ-tr
infixr 5 _≅∙_

module Rd {Ob : Set} (H : Ob → Ob → Set) (m : (a b c : Ob) → H b c → H a b → H a c)
          (Q : Ob → ⊤ → Set)
          (F : (a b : Ob) → H a b → RCo.Fam Ob Q a b)
          (φ : (a b c : Ob) (g : H b c) (f : H a b)
             → F a c (m a b c g f) ≡ RCo.famcomp Ob Q a b c (F b c g) (F a b f)) where

  open RelModel H (RCo.Fam Ob Q) m (RCo.famcomp Ob Q) F φ
  open Letters H (RCo.Fam Ob Q) m (RCo.famcomp Ob Q) F φ using (rᴿ)
  open Pointwise H m Q F φ using (module Ω)
  open Ω using (ΩC ; ΩT ; ΩS)
  open PtWords H m Q F φ using (hᴿ)
  open Wd H m Q F φ using (Wrd ; fstWrd)
  module WA = Wd.At H m Q F φ

  ----------------------------------------------------------------------
  -- Normal forms of the letters of a canonical word.

  module NF {Γ : Con} {γ₁ : I₁.⟦ Γ ⟧C} {γ₂ : I₂.⟦ Γ ⟧C} (γᵣ : ⟦ Γ ⟧Cᴿ γ₁ γ₂) (ω : ΩC Γ γ₂) where
    open WA γᵣ ω

    ltNF : (j : ℕᵉ) (wd : Wrd j) (x : Ob) (h : H x (fstWrd j wd)) → lt j wd x h ≅ᶠ h
    ltNF j wd x h = coe≅ᶠ (apᶠ (H x) (f₁ j wd)) h

    hNF : (j : ℕᵉ) (wd : Wrd j) (x : Ob) (h : H x (fstWrd j wd))
        → hᴿ j (Wᵣ j wd) (lt j wd x h) ≅ᶠ F x (fstWrd j wd) h
    hNF zero    (a , b , c , g , f) x h = hᶠ reflᶠ reflᶠ
    hNF (suc j) (wd , x' , h') x h      = hᶠ reflᶠ reflᶠ

    rNF : (j : ℕᵉ) (wd : Wrd j) (x : Ob) (h : H x (fstWrd j wd))
        → rᴿ refl (⟦ fstW j ⟧oᴿ (Wᵣ j wd)) (lt j wd x h) ≅ᶠ refl {x = F x (fstWrd j wd) h}
    rNF zero    (a , b , c , g , f) x h = hᶠ reflᶠ reflᶠ
    rNF (suc j) (wd , x' , h') x h      = hᶠ reflᶠ reflᶠ

    rlNF : (j : ℕᵉ) (wd : Wrd j) (ŵ : Q (I₂.⟦ fstW j ⟧o (W₂ j wd)) tt) → sym (rl j wd ŵ) ≅ᶠ refl {x = ŵ}
    rlNF zero    (a , b , c , g , f) ŵ = hᶠ reflᶠ reflᶠ
    rlNF (suc j) (wd , x , h)        ŵ = hᶠ reflᶠ reflᶠ

    -- The label carried down one letter.
    lab : (j : ℕᵉ) (wd : Wrd j) (x : Ob) (h : H x (fstWrd j wd)) (ŵ : Q x tt)
        → hᴿ j (Wᵣ j wd) (lt j wd x h) tt ŵ ≅ᶠ F x (fstWrd j wd) h tt ŵ
    lab zero    (a , b , c , g , f) x h ŵ = hᶠ reflᶠ reflᶠ
    lab (suc j) (wd , x' , h') x h      ŵ = hᶠ reflᶠ reflᶠ

  ----------------------------------------------------------------------
  -- liftW at the canonical word.

  module Lift {Γ Δ : Con} (σ : Sub Δ Γ) {δ₁ : I₁.⟦ Δ ⟧C} {δ₂ : I₂.⟦ Δ ⟧C} (δᵣ : ⟦ Δ ⟧Cᴿ δ₁ δ₂) (δω : ΩC Δ δ₂) where

    module A  = WA δᵣ δω
    module B  = WA (⟦ σ ⟧Sᴿ δᵣ) (ΩS σ δω)
    module NA = NF δᵣ δω
    module NB = NF (⟦ σ ⟧Sᴿ δᵣ) (ΩS σ δω)

    L₁ : (j : ℕᵉ) (wd : Wrd j) → I₁.⟦ liftW j σ ⟧S (A.W₁ j wd) ≡ᶠ B.W₁ j wd
    L₁ zero    (a , b , c , g , f) = pairᶠ (pairᶠ reflᶠ (coe≅ᶠ _ g)) (coe≅ᶠ _ f)
    L₁ (suc j) (wd , x , h)        =
      pairᶠ (pairᶠ (L₁ j wd) (hᶠ reflᶠ reflᶠ))
            (coe≅ᶠ (hap I₁.⟦ []≈ {σ = wk {A = hom oz (oso (fstW j))}} (eW j σ) ⟧≈ (A.W₁ (suc j) (wd , x , h))) (A.lt j wd x h)
             ≅∙ NA.ltNF j wd x h ≅∙ ≅ᶠ-sym (NB.ltNF j wd x h))

    -- The new target letter.
    l₂ : (j : ℕᵉ) (wd : Wrd j) (x : Ob) (h : H x (fstWrd j wd))
       → snd (I₂.⟦ liftW (suc j) σ ⟧S (A.W₂ (suc j) (wd , x , h))) ≅ᶠ hᴿ j (B.Wᵣ j wd) (B.lt j wd x h)
    l₂ j wd x h = coe≅ᶠ (hap I₂.⟦ []≈ {σ = wk {A = hom oz (oso (fstW j))}} (eW j σ) ⟧≈ (A.W₂ (suc j) (wd , x , h))) (hᴿ j (A.Wᵣ j wd) (A.lt j wd x h))
                ≅∙ NA.hNF j wd x h ≅∙ ≅ᶠ-sym (NB.hNF j wd x h)

    L₂ : (j : ℕᵉ) (wd : Wrd j) → I₂.⟦ liftW j σ ⟧S (A.W₂ j wd) ≡ᶠ B.W₂ j wd
    L₂ zero    (a , b , c , g , f) = pairᶠ (pairᶠ reflᶠ (coe≅ᶠ _ _)) (coe≅ᶠ _ _)
    L₂ (suc j) (wd , x , h)        =
      pairᶠ (pairᶠ (L₂ j wd) (hᶠ reflᶠ reflᶠ)) (l₂ j wd x h)

    Lᵣ : (j : ℕᵉ) (wd : Wrd j) → ⟦ liftW j σ ⟧Sᴿ (A.Wᵣ j wd) ≅ᶠ B.Wᵣ j wd
    Lᵣ zero    (a , b , c , g , f) =
      pairᴿ {Xᵣ = ⟦ Γ ▷o ▷o ▷o ▷ hom (oso oz) oz ⟧Cᴿ}
            (λ γ₁ γ₂ γᵣ → ⟦_⟧Tᴿ {Γ = Γ ▷o ▷o ▷o ▷ hom (oso oz) oz} (hom (os (oso (oso oz))) (os (oso oz))) {γ₁} {γ₂} γᵣ)
            (apᶠ fst (L₁ zero (a , b , c , g , f))) (sndᶠ (L₁ zero (a , b , c , g , f)))
            (apᶠ fst (L₂ zero (a , b , c , g , f))) (sndᶠ (L₂ zero (a , b , c , g , f)))
            (pairᴿ {Xᵣ = ⟦ Γ ▷o ▷o ▷o ⟧Cᴿ} (λ γ₁ γ₂ γᵣ → ⟦_⟧Tᴿ {Γ = Γ ▷o ▷o ▷o} (hom (oso oz) oz) {γ₁} {γ₂} γᵣ)
                   reflᶠ (sndᶠ (apᶠ fst (L₁ zero (a , b , c , g , f))))
                   reflᶠ (sndᶠ (apᶠ fst (L₂ zero (a , b , c , g , f)))) (hᶠ reflᶠ reflᶠ) (coe≅ᶠ _ _))
            (coe≅ᶠ _ _)
    Lᵣ (suc j) (wd , x , h)        =
      pairᴿ {Xᵣ = ⟦ Γ ▷W j ▷o ⟧Cᴿ} (λ γ₁ γ₂ γᵣ → ⟦_⟧Tᴿ {Γ = Γ ▷W j ▷o} (hom oz (oso (fstW j))) {γ₁} {γ₂} γᵣ)
            (apᶠ fst (L₁ (suc j) (wd , x , h))) (sndᶠ (L₁ (suc j) (wd , x , h)))
            (apᶠ fst (L₂ (suc j) (wd , x , h))) (sndᶠ (L₂ (suc j) (wd , x , h)))
            (pairᴿ {Xᵣ = ⟦ Γ ▷W j ⟧Cᴿ} (λ γ₁ γ₂ γᵣ o₁ o₂ → o₁ ≡ o₂)
                   (L₁ j wd) (hᶠ reflᶠ reflᶠ) (L₂ j wd) (hᶠ reflᶠ reflᶠ) (Lᵣ j wd) (hᶠ reflᶠ reflᶠ))
            (coe≅ᶠ _ _ ≅∙ NA.rNF j wd x h ≅∙ ≅ᶠ-sym (NB.rNF j wd x h))

    Lω : (j : ℕᵉ) (wd : Wrd j) (ŵ : Q (I₂.⟦ fstW j ⟧o (A.W₂ j wd)) tt) (ŵ' : Q (I₂.⟦ fstW j ⟧o (B.W₂ j wd)) tt)
       → ŵ ≅ᶠ ŵ' → ΩS (liftW j σ) (A.Wω j wd ŵ) ≅ᶠ B.Wω j wd ŵ'
    Lω zero    (a , b , c , g , f) ŵ ŵ' (hᶠ reflᶠ reflᶠ) =
      pairΩ {Xω = ΩC (Γ ▷o ▷o ▷o ▷ hom (oso oz) oz)}
            (λ γ w u → ΩT {Γ ▷o ▷o ▷o ▷ hom (oso oz) oz} (hom (os (oso (oso oz))) (os (oso oz))) {γ} w u)
            (apᶠ fst (L₂ zero (a , b , c , g , f))) (sndᶠ (L₂ zero (a , b , c , g , f)))
            (pairΩ {Xω = ΩC (Γ ▷o ▷o ▷o)} (λ γ w u → ΩT {Γ ▷o ▷o ▷o} (hom (oso oz) oz) {γ} w u)
                   reflᶠ (sndᶠ (apᶠ fst (L₂ zero (a , b , c , g , f)))) (hᶠ reflᶠ reflᶠ) (coe≅ᶠ _ _))
            (coe≅ᶠ _ _)
    Lω (suc j) (wd , x , h)        ŵ ŵ' eŵ =
      pairΩ {Xω = ΩC (Γ ▷W j ▷o)} (λ γ w a → ΩT {Γ ▷W j ▷o} (hom oz (oso (fstW j))) {γ} w a)
              (apᶠ fst (L₂ (suc j) (wd , x , h))) (sndᶠ (L₂ (suc j) (wd , x , h)))
              (pairΩ {Xω = ΩC (Γ ▷W j)} (λ γ w o → Q o tt) (L₂ j wd) (hᶠ reflᶠ reflᶠ)
                     (Lω j wd _ _ (NA.lab j wd x h ŵ ≅∙ lab' ≅∙ ≅ᶠ-sym (NB.lab j wd x h ŵ')))
                     eŵ)
              (coe≅ᶠ _ _ ≅∙ NA.rlNF j wd _ ≅∙ refl≅ (NA.lab j wd x h ŵ ≅∙ lab' ≅∙ ≅ᶠ-sym (NB.lab j wd x h ŵ'))
                          ≅∙ ≅ᶠ-sym (NB.rlNF j wd _))
      where
        lab' : F x (fstWrd j wd) h tt ŵ ≅ᶠ F x (fstWrd j wd) h tt ŵ'
        lab' = ≡→≅ᶠ (apᶠ (F x (fstWrd j wd) h tt) (≅→≡ᶠ eŵ))

  ----------------------------------------------------------------------
  -- sw at the canonical word with a root.

  module Sw {Ξ : Con} {ξ₁ : I₁.⟦ Ξ ⟧C} {ξ₂ : I₂.⟦ Ξ ⟧C} (ξᵣ : ⟦ Ξ ⟧Cᴿ ξ₁ ξ₂) (ξω : ΩC Ξ ξ₂)
            (x : Ob) (ŵx : Q x tt) where

    module A  = WA ξᵣ ξω
    module B  = WA {Ξ ▷o} {ξ₁ , x} {ξ₂ , x} (ξᵣ , refl) (ξω , ŵx)
    module NA = NF ξᵣ ξω
    module NB = NF {Ξ ▷o} {ξ₁ , x} {ξ₂ , x} (ξᵣ , refl) (ξω , ŵx)

    S₁ : (j : ℕᵉ) (wd : Wrd j) → I₁.⟦ sw j ⟧S (A.W₁ j wd , x) ≡ᶠ B.W₁ j wd
    S₁ zero    (a , b , c , g , f) = pairᶠ (pairᶠ reflᶠ (coe≅ᶠ _ g)) (coe≅ᶠ _ f)
    S₁ (suc j) (wd , x' , h)       =
      pairᶠ (pairᶠ (S₁ j wd) (hᶠ reflᶠ reflᶠ))
            (coe≅ᶠ (hap I₁.⟦ tr≈ ([∘] {A = hom oz (oso (fstW j))} {σ = wk} {τ = wko})
                                      (tr≈ (hom[] {a = oz} {b = oso (fstW j)}) (tr≈ (homˢ reflˢ (symˢ (apˢ (_[ πs j ]o) (swf j))))
                                                           (sym≈ (hom[] {a = oz} {b = oso (fstW j)} {σ = (Syntax._∘_ (sw j) (πs j)) ,o oso (os oz)})))) ⟧≈
                         ((A.W₁ (suc j) (wd , x' , h)) , x))
                   (A.lt j wd x' h)
             ≅∙ NA.ltNF j wd x' h ≅∙ ≅ᶠ-sym (NB.ltNF j wd x' h))

    S₂ : (j : ℕᵉ) (wd : Wrd j) → I₂.⟦ sw j ⟧S (A.W₂ j wd , x) ≡ᶠ B.W₂ j wd
    S₂ zero    (a , b , c , g , f) = pairᶠ (pairᶠ reflᶠ (coe≅ᶠ _ (F b c g))) (coe≅ᶠ _ (F a b f))
    S₂ (suc j) (wd , x' , h)       =
      pairᶠ (pairᶠ (S₂ j wd) (hᶠ reflᶠ reflᶠ))
            (coe≅ᶠ (hap I₂.⟦ tr≈ ([∘] {A = hom oz (oso (fstW j))} {σ = wk} {τ = wko})
                                      (tr≈ (hom[] {a = oz} {b = oso (fstW j)}) (tr≈ (homˢ reflˢ (symˢ (apˢ (_[ πs j ]o) (swf j))))
                                                           (sym≈ (hom[] {a = oz} {b = oso (fstW j)} {σ = (Syntax._∘_ (sw j) (πs j)) ,o oso (os oz)})))) ⟧≈
                         ((A.W₂ (suc j) (wd , x' , h)) , x))
                   (hᴿ j (A.Wᵣ j wd) (A.lt j wd x' h))
             ≅∙ NA.hNF j wd x' h ≅∙ ≅ᶠ-sym (NB.hNF j wd x' h))

    Sᵣ : (j : ℕᵉ) (wd : Wrd j) → ⟦ sw j ⟧Sᴿ {A.W₁ j wd , x} {A.W₂ j wd , x} (A.Wᵣ j wd , refl) ≅ᶠ B.Wᵣ j wd
    Sᵣ zero    (a , b , c , g , f) =
      pairᴿ {Xᵣ = ⟦ Ξ ▷o ▷o ▷o ▷o ▷ hom (oso oz) oz ⟧Cᴿ}
            (λ γ₁ γ₂ γᵣ → ⟦_⟧Tᴿ {Γ = Ξ ▷o ▷o ▷o ▷o ▷ hom (oso oz) oz} (hom (os (oso (oso oz))) (os (oso oz))) {γ₁} {γ₂} γᵣ)
            (apᶠ fst (S₁ zero (a , b , c , g , f))) (sndᶠ (S₁ zero (a , b , c , g , f)))
            (apᶠ fst (S₂ zero (a , b , c , g , f))) (sndᶠ (S₂ zero (a , b , c , g , f)))
            (pairᴿ {Xᵣ = ⟦ Ξ ▷o ▷o ▷o ▷o ⟧Cᴿ} (λ γ₁ γ₂ γᵣ → ⟦_⟧Tᴿ {Γ = Ξ ▷o ▷o ▷o ▷o} (hom (oso oz) oz) {γ₁} {γ₂} γᵣ)
                   reflᶠ (sndᶠ (apᶠ fst (S₁ zero (a , b , c , g , f))))
                   reflᶠ (sndᶠ (apᶠ fst (S₂ zero (a , b , c , g , f)))) (hᶠ reflᶠ reflᶠ) (coe≅ᶠ _ refl))
            (coe≅ᶠ _ refl)
    Sᵣ (suc j) (wd , x' , h)       =
      pairᴿ {Xᵣ = ⟦ Ξ ▷o ▷W j ▷o ⟧Cᴿ} (λ γ₁ γ₂ γᵣ → ⟦_⟧Tᴿ {Γ = Ξ ▷o ▷W j ▷o} (hom oz (oso (fstW j))) {γ₁} {γ₂} γᵣ)
            (apᶠ fst (S₁ (suc j) (wd , x' , h))) (sndᶠ (S₁ (suc j) (wd , x' , h)))
            (apᶠ fst (S₂ (suc j) (wd , x' , h))) (sndᶠ (S₂ (suc j) (wd , x' , h)))
            (pairᴿ {Xᵣ = ⟦ Ξ ▷o ▷W j ⟧Cᴿ} (λ γ₁ γ₂ γᵣ o₁ o₂ → o₁ ≡ o₂)
                   (S₁ j wd) (hᶠ reflᶠ reflᶠ) (S₂ j wd) (hᶠ reflᶠ reflᶠ) (Sᵣ j wd) (hᶠ reflᶠ reflᶠ))
            (coe≅ᶠ _ (rᴿ refl (⟦ fstW j ⟧oᴿ (A.Wᵣ j wd)) (A.lt j wd x' h))
             ≅∙ NA.rNF j wd x' h ≅∙ ≅ᶠ-sym (NB.rNF j wd x' h))

    Sω : (j : ℕᵉ) (wd : Wrd j) (ŵ : Q (I₂.⟦ fstW j ⟧o (A.W₂ j wd)) tt) (ŵ' : Q (I₂.⟦ fstW j ⟧o (B.W₂ j wd)) tt)
       → ŵ ≅ᶠ ŵ' → ΩS (sw j) (A.Wω j wd ŵ , ŵx) ≅ᶠ B.Wω j wd ŵ'
    Sω zero    (a , b , c , g , f) ŵ ŵ' (hᶠ reflᶠ reflᶠ) =
      pairΩ {Xω = ΩC (Ξ ▷o ▷o ▷o ▷o ▷ hom (oso oz) oz)}
            (λ γ w u → ΩT {Ξ ▷o ▷o ▷o ▷o ▷ hom (oso oz) oz} (hom (os (oso (oso oz))) (os (oso oz))) {γ} w u)
            (apᶠ fst (S₂ zero (a , b , c , g , f))) (sndᶠ (S₂ zero (a , b , c , g , f)))
            (pairΩ {Xω = ΩC (Ξ ▷o ▷o ▷o ▷o)} (λ γ w u → ΩT {Ξ ▷o ▷o ▷o ▷o} (hom (oso oz) oz) {γ} w u)
                   reflᶠ (sndᶠ (apᶠ fst (S₂ zero (a , b , c , g , f)))) (hᶠ reflᶠ reflᶠ) (coe≅ᶠ _ refl))
            (coe≅ᶠ _ refl)
    Sω (suc j) (wd , x' , h)       ŵ ŵ' eŵ =
      pairΩ {Xω = ΩC (Ξ ▷o ▷W j ▷o)} (λ γ w a → ΩT {Ξ ▷o ▷W j ▷o} (hom oz (oso (fstW j))) {γ} w a)
            (apᶠ fst (S₂ (suc j) (wd , x' , h))) (sndᶠ (S₂ (suc j) (wd , x' , h)))
            (pairΩ {Xω = ΩC (Ξ ▷o ▷W j)} (λ γ w o → Q o tt) (S₂ j wd) (hᶠ reflᶠ reflᶠ)
                   (Sω j wd _ _ (NA.lab j wd x' h ŵ ≅∙ lab' ≅∙ ≅ᶠ-sym (NB.lab j wd x' h ŵ')))
                   eŵ)
            (coe≅ᶠ _ _ ≅∙ NA.rlNF j wd _ ≅∙ refl≅ (NA.lab j wd x' h ŵ ≅∙ lab' ≅∙ ≅ᶠ-sym (NB.lab j wd x' h ŵ'))
                        ≅∙ ≅ᶠ-sym (NB.rlNF j wd _))
      where
        lab' : F x' (fstWrd j wd) h tt ŵ ≅ᶠ F x' (fstWrd j wd) h tt ŵ'
        lab' = ≡→≅ᶠ (apᶠ (F x' (fstWrd j wd) h tt) (≅→≡ᶠ eŵ))
