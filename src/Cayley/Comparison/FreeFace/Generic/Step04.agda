{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- A term applied to a word, read at a canonical word, is the term's value
-- applied to the canonical word over the substituted base, in all four
-- readings.
--
--   AL₁, AL₂   I⟦ appL j σ t ⟧ (W δ wd) ≅ ap (⟦ σ ⟧ δ) j B (I⟦ t ⟧ δ) wd;
--   ALᵣ        the relational one, with Generic.Step02's apᴿ;
--   ALω        the Ω one, with Generic.Step02's ď at the lift of root
--              label ŵ'.
--
-- By induction on the length, from Generic.Step03's readings of liftW (the
-- coercions of the letters are those of liftW, on the nose), and
-- congruences of application (appPt…).
------------------------------------------------------------------------

module Cayley.Comparison.FreeFace.Generic.Step04 where

open import Cayley.Foundations.Prelude
open import Cayley.Correctness.Syntax.Base using (module Syntax ; _≡ᶠ_ ; reflᶠ ; apᶠ)
open Syntax
open import Cayley.Correctness.Translation.Words using (ℕᵉ ; zero ; suc ; _▷W_ ; fstW ; ΠW)
open import Cayley.Correctness.Translation.Application using (appL)
open import Cayley.Correctness.Syntax.RelationalModel using (module RelModel)
open import Cayley.Correctness.Evaluation.Generic using (_≅ᶠ_ ; hᶠ ; coe≅ᶠ ; ≡→≅ᶠ ; ≅→≡ᶠ ; ≅ᶠ-sym)
import Cayley.Recursion.Step as RCo
open import Cayley.Comparison.CayleySide.PointwiseGeneric using (module Pointwise)
open import Cayley.Comparison.CayleySide.PointwiseCells using (module PtWords)
open import Cayley.Comparison.FreeFace.Generic.Step01 using (module Wd)
open import Cayley.Comparison.FreeFace.Generic.Step02 using (module FF)
open import Cayley.Comparison.FreeFace.Generic.Step03 using (module Rd ; sndᶠ ; _≅∙_ ; refl≅)

module Ap {Ob : Set} (H : Ob → Ob → Set) (m : (a b c : Ob) → H b c → H a b → H a c)
          (Q : Ob → ⊤ → Set)
          (F : (a b : Ob) → H a b → RCo.Fam Ob Q a b)
          (φ : (a b c : Ob) (g : H b c) (f : H a b)
             → F a c (m a b c g f) ≡ RCo.famcomp Ob Q a b c (F b c g) (F a b f)) where

  open RelModel H (RCo.Fam Ob Q) m (RCo.famcomp Ob Q) F φ
  open Pointwise H m Q F φ using (module Ω)
  open Ω using (ΩC ; ΩT ; Ωo ; ΩS ; Ωt)
  open PtWords H m Q F φ using (hᴿ)
  open Wd H m Q F φ using (Wrd ; fstWrd)

  ----------------------------------------------------------------------
  -- Congruences of application.

  module _ {Γ : Con} where

    app0₁ : {P : I₁.⟦ Γ ⟧C} {B' : Ty (Γ ▷W zero)} (φ' : I₁.⟦ ΠW zero B' ⟧T P) {a b c : Ob} {g g' : H b c} {f f' : H a b}
          → _≡ᶠ_ {A = I₁.⟦ Γ ▷W zero ⟧C} (((((P , a) , b) , c) , g) , f) (((((P , a) , b) , c) , g') , f')
          → φ' a b c g f ≅ᶠ φ' a b c g' f'
    app0₁ φ' reflᶠ = hᶠ reflᶠ reflᶠ

    app0₂ : {P : I₂.⟦ Γ ⟧C} {B' : Ty (Γ ▷W zero)} (φ' : I₂.⟦ ΠW zero B' ⟧T P) {a b c : Ob}
            {g g' : RCo.Fam Ob Q b c} {f f' : RCo.Fam Ob Q a b}
          → _≡ᶠ_ {A = I₂.⟦ Γ ▷W zero ⟧C} (((((P , a) , b) , c) , g) , f) (((((P , a) , b) , c) , g') , f')
          → φ' a b c g f ≅ᶠ φ' a b c g' f'
    app0₂ φ' reflᶠ = hᶠ reflᶠ reflᶠ

    app0ᴿ : {P₁ : I₁.⟦ Γ ⟧C} {P₂ : I₂.⟦ Γ ⟧C} {Pᵣ : ⟦ Γ ⟧Cᴿ P₁ P₂} {B' : Ty (Γ ▷W zero)}
            {C₁ : I₁.⟦ ΠW zero B' ⟧T P₁} {C₂ : I₂.⟦ ΠW zero B' ⟧T P₂} (φ' : ⟦ ΠW zero B' ⟧Tᴿ Pᵣ C₁ C₂) {a b c : Ob}
            {g₁ g₁' : H b c} {f₁ f₁' : H a b} {g₂ g₂' : RCo.Fam Ob Q b c} {f₂ f₂' : RCo.Fam Ob Q a b}
            {gᵣ : homR refl refl g₁ g₂} {gᵣ' : homR refl refl g₁' g₂'}
            {fᵣ : homR refl refl f₁ f₂} {fᵣ' : homR refl refl f₁' f₂'}
          → g₁ ≡ᶠ g₁' → f₁ ≡ᶠ f₁' → g₂ ≡ᶠ g₂' → f₂ ≡ᶠ f₂' → gᵣ ≅ᶠ gᵣ' → fᵣ ≅ᶠ fᵣ'
          → φ' a a refl b b refl c c refl g₁ g₂ gᵣ f₁ f₂ fᵣ ≅ᶠ φ' a a refl b b refl c c refl g₁' g₂' gᵣ' f₁' f₂' fᵣ'
    app0ᴿ φ' reflᶠ reflᶠ reflᶠ reflᶠ (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) = hᶠ reflᶠ reflᶠ

    app0ω : {P₂ : I₂.⟦ Γ ⟧C} {ω : ΩC Γ P₂} {B' : Ty (Γ ▷W zero)} {C₂ : I₂.⟦ ΠW zero B' ⟧T P₂}
            (ψ : ΩT (ΠW zero B') ω C₂) {a b c : Ob} {ŵa : Q a tt} {ŵb ŵb' : Q b tt} {ŵc ŵc' : Q c tt}
            {g₂ g₂' : RCo.Fam Ob Q b c} {f₂ f₂' : RCo.Fam Ob Q a b}
            {ǧ : g₂ tt ŵb ≡ ŵc} {ǧ' : g₂' tt ŵb' ≡ ŵc'} {f̌ : f₂ tt ŵa ≡ ŵb} {f̌' : f₂' tt ŵa ≡ ŵb'}
          → ŵb ≡ᶠ ŵb' → ŵc ≡ᶠ ŵc' → g₂ ≡ᶠ g₂' → f₂ ≡ᶠ f₂' → ǧ ≅ᶠ ǧ' → f̌ ≅ᶠ f̌'
          → ψ a ŵa b ŵb c ŵc g₂ ǧ f₂ f̌ ≅ᶠ ψ a ŵa b ŵb' c ŵc' g₂' ǧ' f₂' f̌'
    app0ω ψ reflᶠ reflᶠ reflᶠ reflᶠ (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) = hᶠ reflᶠ reflᶠ

  appPt : {X : Set} {A : X → Ob → Set} {C : (p : X) (o : Ob) → A p o → Set} {p p' : X}
          {φ' : (o : Ob) (h : A p o) → C p o h} {φ'' : (o : Ob) (h : A p' o) → C p' o h} (o : Ob)
          {h : A p o} {h' : A p' o} → p ≡ᶠ p' → φ' ≅ᶠ φ'' → h ≅ᶠ h' → φ' o h ≅ᶠ φ'' o h'
  appPt o reflᶠ (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) = hᶠ reflᶠ reflᶠ

  appPtᴿ : {Γ : Con} (j : ℕᵉ) (B' : Ty (Γ ▷W j ▷o ▷ hom oz (oso (fstW j))))
           {p₁ p₁' : I₁.⟦ Γ ▷W j ⟧C} {p₂ p₂' : I₂.⟦ Γ ▷W j ⟧C} {pᵣ : ⟦ Γ ▷W j ⟧Cᴿ p₁ p₂} {pᵣ' : ⟦ Γ ▷W j ⟧Cᴿ p₁' p₂'}
           {F₁ : I₁.⟦ Πo (Π (hom oz (oso (fstW j))) B') ⟧T p₁} {F₁' : I₁.⟦ Πo (Π (hom oz (oso (fstW j))) B') ⟧T p₁'}
           {F₂ : I₂.⟦ Πo (Π (hom oz (oso (fstW j))) B') ⟧T p₂} {F₂' : I₂.⟦ Πo (Π (hom oz (oso (fstW j))) B') ⟧T p₂'}
           {φ' : ⟦ Πo (Π (hom oz (oso (fstW j))) B') ⟧Tᴿ pᵣ F₁ F₂} {φ'' : ⟦ Πo (Π (hom oz (oso (fstW j))) B') ⟧Tᴿ pᵣ' F₁' F₂'}
           (x : Ob) {h₁ : H x (I₁.⟦ fstW j ⟧o p₁)} {h₁' : H x (I₁.⟦ fstW j ⟧o p₁')}
           {h₂ : RCo.Fam Ob Q x (I₂.⟦ fstW j ⟧o p₂)} {h₂' : RCo.Fam Ob Q x (I₂.⟦ fstW j ⟧o p₂')}
           {hᵣ : homR refl (⟦ fstW j ⟧oᴿ pᵣ) h₁ h₂} {hᵣ' : homR refl (⟦ fstW j ⟧oᴿ pᵣ') h₁' h₂'}
         → p₁ ≡ᶠ p₁' → p₂ ≡ᶠ p₂' → pᵣ ≅ᶠ pᵣ' → F₁ ≅ᶠ F₁' → F₂ ≅ᶠ F₂' → φ' ≅ᶠ φ''
         → h₁ ≅ᶠ h₁' → h₂ ≅ᶠ h₂' → hᵣ ≅ᶠ hᵣ'
         → φ' x x refl h₁ h₂ hᵣ ≅ᶠ φ'' x x refl h₁' h₂' hᵣ'
  appPtᴿ j B' x reflᶠ reflᶠ (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ)
         (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) = hᶠ reflᶠ reflᶠ

  appPtω : {Γ : Con} (j : ℕᵉ) (B' : Ty (Γ ▷W j ▷o ▷ hom oz (oso (fstW j))))
           {p₂ p₂' : I₂.⟦ Γ ▷W j ⟧C} {w : ΩC (Γ ▷W j) p₂} {w' : ΩC (Γ ▷W j) p₂'}
           {F₂ : I₂.⟦ Πo (Π (hom oz (oso (fstW j))) B') ⟧T p₂} {F₂' : I₂.⟦ Πo (Π (hom oz (oso (fstW j))) B') ⟧T p₂'}
           {ψ : ΩT (Πo (Π (hom oz (oso (fstW j))) B')) w F₂} {ψ' : ΩT (Πo (Π (hom oz (oso (fstW j))) B')) w' F₂'}
           (x : Ob) {ŵ ŵ' : Q x tt}
           {h₂ : RCo.Fam Ob Q x (I₂.⟦ fstW j ⟧o p₂)} {h₂' : RCo.Fam Ob Q x (I₂.⟦ fstW j ⟧o p₂')}
           {ȟ : h₂ tt ŵ ≡ Ωo (fstW j) w} {ȟ' : h₂' tt ŵ' ≡ Ωo (fstW j) w'}
         → p₂ ≡ᶠ p₂' → w ≅ᶠ w' → F₂ ≅ᶠ F₂' → ψ ≅ᶠ ψ' → ŵ ≅ᶠ ŵ' → h₂ ≅ᶠ h₂' → ȟ ≅ᶠ ȟ'
         → ψ x ŵ h₂ ȟ ≅ᶠ ψ' x ŵ' h₂' ȟ'
  appPtω j B' x reflᶠ (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ)
         (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) = hᶠ reflᶠ reflᶠ

  ----------------------------------------------------------------------
  -- appL at the canonical word.

  module AL {Γ Δ : Con} (σ : Sub Δ Γ) {δ₁ : I₁.⟦ Δ ⟧C} {δ₂ : I₂.⟦ Δ ⟧C} (δᵣ : ⟦ Δ ⟧Cᴿ δ₁ δ₂) (δω : ΩC Δ δ₂) where

    open Rd.Lift H m Q F φ σ δᵣ δω using (L₁ ; L₂ ; Lᵣ ; Lω)
    module A  = Wd.At H m Q F φ δᵣ δω
    module B  = Wd.At H m Q F φ (⟦ σ ⟧Sᴿ δᵣ) (ΩS σ δω)
    module NA = Rd.NF H m Q F φ δᵣ δω
    module NB = Rd.NF H m Q F φ (⟦ σ ⟧Sᴿ δᵣ) (ΩS σ δω)
    module FB = FF.AtF H m Q F φ (⟦ σ ⟧Sᴿ δᵣ) (ΩS σ δω)

    AL₁ : (j : ℕᵉ) (B' : Ty (Γ ▷W j)) (t : Tm Δ (ΠW j B' [ σ ]T)) (wd : Wrd j)
        → I₁.⟦ appL j σ t ⟧t (A.W₁ j wd) ≅ᶠ B.ap₁ j B' (I₁.⟦ t ⟧t δ₁) wd
    AL₁ zero    B' t (a , b , c , g , f) = app0₁ {B' = B'} (I₁.⟦ t ⟧t δ₁) (L₁ zero (a , b , c , g , f))
    AL₁ (suc j) B' t (wd , x , h)        =
      appPt {X = I₁.⟦ Γ ▷W j ⟧C} {A = λ p o → H o (I₁.⟦ fstW j ⟧o p)} {C = λ p o h' → I₁.⟦ B' ⟧T ((p , o) , h')}
            x (L₁ j wd) (AL₁ j (Πo (Π (hom oz (oso (fstW j))) B')) t wd) (sndᶠ (L₁ (suc j) (wd , x , h)))

    AL₂ : (j : ℕᵉ) (B' : Ty (Γ ▷W j)) (t : Tm Δ (ΠW j B' [ σ ]T)) (wd : Wrd j)
        → I₂.⟦ appL j σ t ⟧t (A.W₂ j wd) ≅ᶠ B.ap₂ j B' (I₂.⟦ t ⟧t δ₂) wd
    AL₂ zero    B' t (a , b , c , g , f) = app0₂ {B' = B'} (I₂.⟦ t ⟧t δ₂) (L₂ zero (a , b , c , g , f))
    AL₂ (suc j) B' t (wd , x , h)        =
      appPt {X = I₂.⟦ Γ ▷W j ⟧C} {A = λ p o → RCo.Fam Ob Q o (I₂.⟦ fstW j ⟧o p)} {C = λ p o h' → I₂.⟦ B' ⟧T ((p , o) , h')}
            x (L₂ j wd) (AL₂ j (Πo (Π (hom oz (oso (fstW j))) B')) t wd) (sndᶠ (L₂ (suc j) (wd , x , h)))

    ALᵣ : (j : ℕᵉ) (B' : Ty (Γ ▷W j)) (t : Tm Δ (ΠW j B' [ σ ]T)) (wd : Wrd j)
        → ⟦ appL j σ t ⟧tᴿ (A.Wᵣ j wd) ≅ᶠ FB.apᴿ j B' (⟦ t ⟧tᴿ δᵣ) wd
    ALᵣ zero    B' t (a , b , c , g , f) =
      app0ᴿ {B' = B'} (⟦ t ⟧tᴿ δᵣ)
            (≅→≡ᶠ (sndᶠ (apᶠ fst (L₁ zero (a , b , c , g , f))))) (≅→≡ᶠ (sndᶠ (L₁ zero (a , b , c , g , f))))
            (≅→≡ᶠ (sndᶠ (apᶠ fst (L₂ zero (a , b , c , g , f))))) (≅→≡ᶠ (sndᶠ (L₂ zero (a , b , c , g , f))))
            (coe≅ᶠ _ refl) (coe≅ᶠ _ refl)
    ALᵣ (suc j) B' t (wd , x , h)        =
      appPtᴿ j B' x (L₁ j wd) (L₂ j wd) (Lᵣ j wd)
             (AL₁ j (Πo (Π (hom oz (oso (fstW j))) B')) t wd) (AL₂ j (Πo (Π (hom oz (oso (fstW j))) B')) t wd)
             (ALᵣ j (Πo (Π (hom oz (oso (fstW j))) B')) t wd)
             (sndᶠ (L₁ (suc j) (wd , x , h))) (sndᶠ (L₂ (suc j) (wd , x , h)))
             (coe≅ᶠ _ _ ≅∙ NA.rNF j wd x h ≅∙ ≅ᶠ-sym (NB.rNF j wd x h))

    ALω : (j : ℕᵉ) (B' : Ty (Γ ▷W j)) (t : Tm Δ (ΠW j B' [ σ ]T)) (wd : Wrd j)
          (ŵ : Q (I₂.⟦ fstW j ⟧o (A.W₂ j wd)) tt) (ŵ' : Q (I₂.⟦ fstW j ⟧o (B.W₂ j wd)) tt) → ŵ ≅ᶠ ŵ'
        → Ωt (appL j σ t) (A.Wω j wd ŵ) ≅ᶠ FB.ď j B' (λ _ → Ωt t δω) wd (B.l⁰ j wd ŵ')
    ALω zero    B' t (a , b , c , g , f) ŵ ŵ' (hᶠ reflᶠ reflᶠ) =
      app0ω {B' = B'} (Ωt t δω) reflᶠ reflᶠ
            (≅→≡ᶠ (sndᶠ (apᶠ fst (L₂ zero (a , b , c , g , f))))) (≅→≡ᶠ (sndᶠ (L₂ zero (a , b , c , g , f))))
            (coe≅ᶠ _ refl) (coe≅ᶠ _ refl)
    ALω (suc j) B' t (wd , x , h)        ŵ ŵ' eŵ =
      appPtω j B' x (L₂ j wd) (Lω j wd _ _ lab) (AL₂ j (Πo (Π (hom oz (oso (fstW j))) B')) t wd)
             (ALω j (Πo (Π (hom oz (oso (fstW j))) B')) t wd _ _ lab) eŵ
             (sndᶠ (L₂ (suc j) (wd , x , h)))
             (coe≅ᶠ _ _ ≅∙ NA.rlNF j wd _ ≅∙ refl≅ lab ≅∙ ≅ᶠ-sym (NB.rlNF j wd _))
      where
        lab : hᴿ j (A.Wᵣ j wd) (A.lt j wd x h) tt ŵ ≅ᶠ hᴿ j (B.Wᵣ j wd) (B.lt j wd x h) tt ŵ'
        lab = NA.lab j wd x h ŵ ≅∙ ≡→≅ᶠ (apᶠ (F x (fstWrd j wd) h tt) (≅→≡ᶠ eŵ)) ≅∙ ≅ᶠ-sym (NB.lab j wd x h ŵ')
