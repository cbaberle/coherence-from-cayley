{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- The canonical word over a point, in one reading at a time, so that nothing
-- mentions the relational cell.
--
-- Generic.Step01's canonical words live in a module over a relational base
-- point, so their I₁ and I₂ readings name that point (at a variable word
-- length the stuck recursion keeps it).  Over a context with the cell c
-- (Ξ ▷ K′) there is no relational point free of c, so terms that must
-- not depend on the cell (the source lift of KCore's Arg, and the types
-- of the relational restriction) are read through words in one model
-- only.  For any model of the syntax (K, mK) with a letter map
-- lam : H → K:
--
--   W⁰, ap⁰           the canonical word over a point γ of the model, its
--                     letters lam h moved along the first-object equality;
--   L⁰, S⁰, AL⁰       the readings of liftW, sw
--                     (Support.CanonicalSubstitution) and appL at it
--                     (Generic.Step03's and Generic.Step04's, in one
--                     reading);
--   wkO⁰              the base object read through wkW;
--   ind₁, ind₂        Generic.Step01's W₁, W₂ (and ap₁, ap₂) are W⁰ at the
--                     models (H, id) and (Fam Q, F), at every relational
--                     point.
--
-- By induction on the word length, two clauses each.
------------------------------------------------------------------------

module Cayley.Comparison.FreeFace.Word.Step02 where

open import Cayley.Foundations.Prelude
open import Cayley.Correctness.Syntax.Base using (module Syntax ; module Interp ; _≡ᶠ_ ; reflᶠ ; coeᶠ ; apᶠ ; hap)
open Syntax
open import Cayley.Correctness.Syntax.Conversions using (reflˢ ; symˢ ; apˢ)
open import Cayley.Correctness.Translation.ConversionLemmas using (homˢ)
open import Cayley.Correctness.Translation.Words using (ℕᵉ ; zero ; suc ; _▷W_ ; fstW ; ΠW ; liftW ; eW)
open import Cayley.Correctness.Translation.CanonicalSubstitution using (wkW)
open import Cayley.Correctness.Translation.Application using (appL)
open import Cayley.Correctness.Syntax.RelationalModel using (module RelModel)
open import Cayley.Correctness.Evaluation.Generic using (_≅ᶠ_ ; hᶠ ; coe≅ᶠ ; ≅ᶠ-sym)
open import Cayley.Correctness.Evaluation.Restriction using (pairᶠ)
import Cayley.Recursion.Step as RCo
open import Cayley.Comparison.CayleySide.PointwiseGeneric using (module Pointwise)
open import Cayley.Comparison.FreeFace.Generic.Step01 using (module Wd)
open import Cayley.Comparison.FreeFace.Generic.Step03 using (module Rd ; sndᶠ ; _≅∙_)
open import Cayley.Comparison.FreeFace.Generic.Step04 using (module Ap)
open import Cayley.Comparison.Support.CanonicalSubstitution using (sw ; swf ; πs)

module W0 {Ob : Set} (H : Ob → Ob → Set) (m : (a b c : Ob) → H b c → H a b → H a c)
          (Q : Ob → ⊤ → Set)
          (F : (a b : Ob) → H a b → RCo.Fam Ob Q a b)
          (φ : (a b c : Ob) (g : H b c) (f : H a b)
             → F a c (m a b c g f) ≡ RCo.famcomp Ob Q a b c (F b c g) (F a b f)) where

  open Wd H m Q F φ using (Wrd ; fstWrd)
  open Ap H m Q F φ using (appPt)

  module G (K : Ob → Ob → Set) (mK : (a b c : Ob) → K b c → K a b → K a c)
           (lam : (a b : Ob) → H a b → K a b) where

    module I = Interp K mK

    mutual
      W⁰ : {Γ : Con} → I.⟦ Γ ⟧C → (j : ℕᵉ) → Wrd j → I.⟦ Γ ▷W j ⟧C
      W⁰ γ zero    (a , b , c , g , f) = ((((γ , a) , b) , c) , lam b c g) , lam a b f
      W⁰ γ (suc j) (wd , x , h)        = (W⁰ γ j wd , x) , coeᶠ (apᶠ (K x) (f⁰ γ j wd)) (lam x (fstWrd j wd) h)

      f⁰ : {Γ : Con} (γ : I.⟦ Γ ⟧C) (j : ℕᵉ) (wd : Wrd j) → fstWrd j wd ≡ᶠ I.⟦ fstW j ⟧o (W⁰ γ j wd)
      f⁰ γ zero    (a , b , c , g , f) = reflᶠ
      f⁰ γ (suc j) (wd , x , h)        = reflᶠ

    -- The letter, moved to the canonical word.
    lt⁰ : {Γ : Con} (γ : I.⟦ Γ ⟧C) (j : ℕᵉ) (wd : Wrd j) (x : Ob) → H x (fstWrd j wd)
        → K x (I.⟦ fstW j ⟧o (W⁰ γ j wd))
    lt⁰ γ j wd x h = coeᶠ (apᶠ (K x) (f⁰ γ j wd)) (lam x (fstWrd j wd) h)

    ap⁰ : {Γ : Con} (γ : I.⟦ Γ ⟧C) (j : ℕᵉ) (B : Ty (Γ ▷W j)) → I.⟦ ΠW j B ⟧T γ → (wd : Wrd j) → I.⟦ B ⟧T (W⁰ γ j wd)
    ap⁰ γ zero    B c₀ (a , b , c , g , f) = c₀ a b c (lam b c g) (lam a b f)
    ap⁰ γ (suc j) B c₀ (wd , x , h)        = ap⁰ γ j (Πo (Π (hom oz (oso (fstW j))) B)) c₀ wd x (lt⁰ γ j wd x h)

    -- Moving the base point (to bridge two spellings of one point).
    ap⁰≅ : {Γ : Con} {γ γ' : I.⟦ Γ ⟧C} (j : ℕᵉ) (B : Ty (Γ ▷W j)) (c₀ : I.⟦ ΠW j B ⟧T γ) (c₀' : I.⟦ ΠW j B ⟧T γ')
           (wd : Wrd j) → γ ≡ᶠ γ' → c₀ ≅ᶠ c₀' → ap⁰ γ j B c₀ wd ≅ᶠ ap⁰ γ' j B c₀' wd
    ap⁰≅ j B c₀ .c₀ wd reflᶠ (hᶠ reflᶠ reflᶠ) = hᶠ reflᶠ reflᶠ

    -- The base object, through wkW.
    wkO⁰ : {Γ : Con} (γ : I.⟦ Γ ⟧C) (y : Obj Γ) (j : ℕᵉ) (wd : Wrd j) → I.⟦ y [ wkW j ]o ⟧o (W⁰ γ j wd) ≡ᶠ I.⟦ y ⟧o γ
    wkO⁰ γ y zero    (a , b , c , g , f) = reflᶠ
    wkO⁰ γ y (suc j) (wd , x , h)        = wkO⁰ γ y j wd

    -- liftW at the canonical word.
    L⁰ : {Γ Δ : Con} (σ : Sub Δ Γ) (δ : I.⟦ Δ ⟧C) (j : ℕᵉ) (wd : Wrd j)
       → I.⟦ liftW j σ ⟧S (W⁰ δ j wd) ≡ᶠ W⁰ (I.⟦ σ ⟧S δ) j wd
    L⁰ σ δ zero    (a , b , c , g , f) = pairᶠ (pairᶠ reflᶠ (coe≅ᶠ _ (lam b c g))) (coe≅ᶠ _ (lam a b f))
    L⁰ σ δ (suc j) (wd , x , h)        =
      pairᶠ (pairᶠ (L⁰ σ δ j wd) (hᶠ reflᶠ reflᶠ))
            (coe≅ᶠ (hap I.⟦ []≈ {σ = wk {A = hom oz (oso (fstW j))}} (eW j σ) ⟧≈ (W⁰ δ (suc j) (wd , x , h))) (lt⁰ δ j wd x h)
             ≅∙ coe≅ᶠ (apᶠ (K x) (f⁰ δ j wd)) (lam x (fstWrd j wd) h)
             ≅∙ ≅ᶠ-sym (coe≅ᶠ (apᶠ (K x) (f⁰ (I.⟦ σ ⟧S δ) j wd)) (lam x (fstWrd j wd) h)))

    -- sw at the canonical word with a root.
    S⁰ : {Ξ : Con} (ξ : I.⟦ Ξ ⟧C) (x : Ob) (j : ℕᵉ) (wd : Wrd j)
       → I.⟦ sw j ⟧S (W⁰ ξ j wd , x) ≡ᶠ W⁰ {Ξ ▷o} (ξ , x) j wd
    S⁰ {Ξ} ξ x zero    (a , b , c , g , f) = pairᶠ (pairᶠ reflᶠ (coe≅ᶠ _ (lam b c g))) (coe≅ᶠ _ (lam a b f))
    S⁰ {Ξ} ξ x (suc j) (wd , x' , h)       =
      pairᶠ (pairᶠ (S⁰ ξ x j wd) (hᶠ reflᶠ reflᶠ))
            (coe≅ᶠ (hap I.⟦ tr≈ ([∘] {A = hom oz (oso (fstW j))} {σ = wk} {τ = wko})
                                    (tr≈ (hom[] {a = oz} {b = oso (fstW j)}) (tr≈ (homˢ reflˢ (symˢ (apˢ (_[ πs j ]o) (swf j))))
                                                         (sym≈ (hom[] {a = oz} {b = oso (fstW j)} {σ = (Syntax._∘_ (sw j) (πs j)) ,o oso (os oz)})))) ⟧≈
                       ((W⁰ ξ (suc j) (wd , x' , h)) , x))
                   (lt⁰ ξ j wd x' h)
             ≅∙ coe≅ᶠ (apᶠ (K x') (f⁰ ξ j wd)) (lam x' (fstWrd j wd) h)
             ≅∙ ≅ᶠ-sym (coe≅ᶠ (apᶠ (K x') (f⁰ {Ξ ▷o} (ξ , x) j wd)) (lam x' (fstWrd j wd) h)))

    -- appL at the canonical word.
    private
      app0 : {Γ : Con} {P : I.⟦ Γ ⟧C} {B' : Ty (Γ ▷W zero)} (φ' : I.⟦ ΠW zero B' ⟧T P) {a b c : Ob} {g g' : K b c} {f f' : K a b}
           → _≡ᶠ_ {A = I.⟦ Γ ▷W zero ⟧C} (((((P , a) , b) , c) , g) , f) (((((P , a) , b) , c) , g') , f')
           → φ' a b c g f ≅ᶠ φ' a b c g' f'
      app0 φ' reflᶠ = hᶠ reflᶠ reflᶠ

    AL⁰ : {Γ Δ : Con} (σ : Sub Δ Γ) (δ : I.⟦ Δ ⟧C) (j : ℕᵉ) (B' : Ty (Γ ▷W j)) (t : Tm Δ (ΠW j B' [ σ ]T)) (wd : Wrd j)
        → I.⟦ appL j σ t ⟧t (W⁰ δ j wd) ≅ᶠ ap⁰ (I.⟦ σ ⟧S δ) j B' (I.⟦ t ⟧t δ) wd
    AL⁰ σ δ zero    B' t (a , b , c , g , f) = app0 {B' = B'} (I.⟦ t ⟧t δ) (L⁰ σ δ zero (a , b , c , g , f))
    AL⁰ {Γ} σ δ (suc j) B' t (wd , x , h)    =
      appPt {X = I.⟦ Γ ▷W j ⟧C} {A = λ p o → K o (I.⟦ fstW j ⟧o p)} {C = λ p o h' → I.⟦ B' ⟧T ((p , o) , h')}
            x (L⁰ σ δ j wd) (AL⁰ σ δ j (Πo (Π (hom oz (oso (fstW j))) B')) t wd) (sndᶠ (L⁰ σ δ (suc j) (wd , x , h)))

  ----------------------------------------------------------------------
  -- The two readings of Generic.Step01's words.

  open RelModel H (RCo.Fam Ob Q) m (RCo.famcomp Ob Q) F φ
  open Pointwise H m Q F φ using (module Ω)
  open Ω using (ΩC)

  module G₁ = G H m (λ a b h → h)
  module G₂ = G (RCo.Fam Ob Q) (RCo.famcomp Ob Q) F

  module Ind {Γ : Con} {γ₁ : I₁.⟦ Γ ⟧C} {γ₂ : I₂.⟦ Γ ⟧C} (γᵣ : ⟦ Γ ⟧Cᴿ γ₁ γ₂) (ω : ΩC Γ γ₂) where

    module A  = Wd.At H m Q F φ γᵣ ω
    module NA = Rd.NF H m Q F φ γᵣ ω

    ind₁ : (j : ℕᵉ) (wd : Wrd j) → A.W₁ j wd ≡ᶠ G₁.W⁰ γ₁ j wd
    ind₁ zero    (a , b , c , g , f) = reflᶠ
    ind₁ (suc j) (wd , x , h)        =
      pairᶠ (apᶠ (λ w → w , x) (ind₁ j wd))
            (coe≅ᶠ (apᶠ (H x) (A.f₁ j wd)) h ≅∙ ≅ᶠ-sym (coe≅ᶠ (apᶠ (H x) (G₁.f⁰ γ₁ j wd)) h))

    ind₂ : (j : ℕᵉ) (wd : Wrd j) → A.W₂ j wd ≡ᶠ G₂.W⁰ γ₂ j wd
    ind₂ zero    (a , b , c , g , f) = reflᶠ
    ind₂ (suc j) (wd , x , h)        =
      pairᶠ (apᶠ (λ w → w , x) (ind₂ j wd))
            (NA.hNF j wd x h ≅∙ ≅ᶠ-sym (coe≅ᶠ (apᶠ (RCo.Fam Ob Q x) (G₂.f⁰ γ₂ j wd)) (F x (fstWrd j wd) h)))

    ap₁≅ : (j : ℕᵉ) (B : Ty (Γ ▷W j)) (c₁ : I₁.⟦ ΠW j B ⟧T γ₁) (wd : Wrd j)
         → A.ap₁ j B c₁ wd ≅ᶠ G₁.ap⁰ γ₁ j B c₁ wd
    ap₁≅ zero    B c₁ (a , b , c , g , f) = hᶠ reflᶠ reflᶠ
    ap₁≅ (suc j) B c₁ (wd , x , h)        =
      appPt {X = I₁.⟦ Γ ▷W j ⟧C} {A = λ p o → H o (I₁.⟦ fstW j ⟧o p)} {C = λ p o h' → I₁.⟦ B ⟧T ((p , o) , h')}
            x (ind₁ j wd) (ap₁≅ j (Πo (Π (hom oz (oso (fstW j))) B)) c₁ wd) (sndᶠ (ind₁ (suc j) (wd , x , h)))

    ap₂≅ : (j : ℕᵉ) (B : Ty (Γ ▷W j)) (c₂ : I₂.⟦ ΠW j B ⟧T γ₂) (wd : Wrd j)
         → A.ap₂ j B c₂ wd ≅ᶠ G₂.ap⁰ γ₂ j B c₂ wd
    ap₂≅ zero    B c₂ (a , b , c , g , f) = hᶠ reflᶠ reflᶠ
    ap₂≅ (suc j) B c₂ (wd , x , h)        =
      appPt {X = I₂.⟦ Γ ▷W j ⟧C} {A = λ p o → RCo.Fam Ob Q o (I₂.⟦ fstW j ⟧o p)} {C = λ p o h' → I₂.⟦ B ⟧T ((p , o) , h')}
            x (ind₂ j wd) (ap₂≅ j (Πo (Π (hom oz (oso (fstW j))) B)) c₂ wd) (sndᶠ (ind₂ (suc j) (wd , x , h)))
