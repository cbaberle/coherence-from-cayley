{-# OPTIONS --two-level --without-K #-}

------------------------------------------------------------------------
-- The J-extension of a cell, interpreted and applied to a translated word,
-- agrees layer by layer with a function on the pulled-back telescope.
--
-- This is needed to show that the J-extension of a cell, at canonical lifts,
-- is the cell (Evaluation.JBetaRestricted).
--
-- The J-extension JCell.ĉ is λ over the pulled-back telescope of the
-- extension JE, coerced along the conversion TPB of
-- Translation.PulledBackTelescope.  Neither the conversion checker nor the
-- normaliser can evaluate it at a closed instance, so it is computed here
-- from generic lemmas, at generic syntax:
--
--   * img, BoxT: the datum's substitution at a point and the model's
--     types, opaque, so that the checker compares two spellings by their
--     arguments;
--   * casts along syntactic equations (castF, castv, castT), checked as
--     syntax;
--   * LO, LL: one object layer and one letter layer of TPB (LayerO and
--     LayerL in Translation.PulledBackTelescope), at a generic datum, by
--     Evaluation.GenericApplication.ΠKv.  The codomain equation is the point
--     one layer up and the rest of TPB interpreted (R), used as a proof
--     only.  The lemmas export the next layer's point, function, and applied
--     functions (boxed), their unboxings (vβ, Gβ), and the telescope
--     function applied at the folded context (Gap);
--   * apGO, apGL: an equation of telescope functions applied to one
--     layer's arguments, typed at the folded context;
--   * JC1: the seven layers at a word of length one, the rests of TPB
--     after each layer (R1 … R7, typed by syntax over the data as the
--     layers spell them: T1 … T6, X'), and the chain, forward, one
--     nested module per layer, each layer's outputs passed on as opaque
--     names; the telescope's lifts are spelled as its
--     context spells them (ΠPBlY), so that its points are plain pairs.
--     JC1.Chain…L7.result: v applied to the translated word (cast to the
--     layers' spelling) is heterogeneously equal to G applied to the
--     telescope's point.
------------------------------------------------------------------------

module Cayley.Correctness.Evaluation.CellExtension where

open import Agda.Primitive
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
open import Agda.Builtin.Unit
open import Cayley.Correctness.Syntax.Base
open Syntax
open import Cayley.Correctness.Syntax.Conversions
open import Cayley.Correctness.Translation.Translation
open import Cayley.Correctness.Translation.Words
open import Cayley.Correctness.Translation.PulledBackTelescope
open import Cayley.Correctness.Evaluation.Generic
open import Cayley.Correctness.Evaluation.GenericApplication

module _ {Ob : Set} (H : Ob → Ob → Set) (m : (a b c : Ob) → H b c → H a b → H a c) where

  open Interp H m
  open App H m using (uapp ; uappo ; SLiftoG≡ ; coeTm≅)

  opaque
    img : {Γ' : Con} (b' : PB Γ') → ⟦ Y b' ⟧C → ⟦ 𝒞C Γ' ⟧C
    img b' P = ⟦ ρ b' ⟧S P

  opaque
    unfolding img
    imgβ : {Γ' : Con} (b' : PB Γ') (P : ⟦ Y b' ⟧C) → img b' P ≡ᶠ ⟦ ρ b' ⟧S P
    imgβ b' P = reflᶠ

  -- The point of an image equation.
  imgPt : {Γ' : Con} {b' : PB Γ'} {Q : ⟦ 𝒞C Γ' ⟧C} {P : ⟦ Y b' ⟧C} → Q ≡ᶠ img b' P → ⟦ Y b' ⟧C
  imgPt {P = P} _ = P

  -- A type of the model, boxed: the layers pass their functions in boxes,
  -- so that the checker compares two boxed types by their arguments.  An
  -- application checked against a stated interpreted type is first
  -- compared with metavariables for its arguments; where these occur only
  -- deep in the type (the telescope's, inside ⟦ ρ (PBW m b) ⟧S), that
  -- comparison unfolds every layer and exhausts 10 GB.
  opaque
    BoxT : {Γ' : Con} (A : Ty Γ') → ⟦ Γ' ⟧C → Set
    BoxT A γ = ⟦ A ⟧T γ

  opaque
    unfolding BoxT
    boxβ : {Γ' : Con} (A : Ty Γ') (γ : ⟦ Γ' ⟧C) → BoxT A γ ≡ᶠ ⟦ A ⟧T γ
    boxβ A γ = reflᶠ

  box : {Γ' : Con} (A : Ty Γ') (γ : ⟦ Γ' ⟧C) → ⟦ A ⟧T γ → BoxT A γ
  box A γ x = coeᶠ (symᶠ (boxβ A γ)) x

  unbox : {Γ' : Con} (A : Ty Γ') (γ : ⟦ Γ' ⟧C) → BoxT A γ → ⟦ A ⟧T γ
  unbox A γ x = coeᶠ (boxβ A γ) x

  box≅ : {Γ' : Con} (A : Ty Γ') (γ : ⟦ Γ' ⟧C) (x : ⟦ A ⟧T γ) → box A γ x ≅ᶠ x
  box≅ A γ x = coe≅ᶠ (symᶠ (boxβ A γ)) x

  unbox≅ : {Γ' : Con} (A : Ty Γ') (γ : ⟦ Γ' ⟧C) (x : BoxT A γ) → unbox A γ x ≅ᶠ x
  unbox≅ A γ x = coe≅ᶠ (boxβ A γ) x

  coeCancel : {X Z : Set} (e : X ≡ᶠ Z) (x : Z) → coeᶠ e (coeᶠ (symᶠ e) x) ≡ᶠ x
  coeCancel reflᶠ x = reflᶠ

  unboxbox : {Γ' : Con} (A : Ty Γ') (γ : ⟦ Γ' ⟧C) (x : ⟦ A ⟧T γ) → unbox A γ (box A γ x) ≡ᶠ x
  unboxbox A γ x = coeCancel (boxβ A γ) x

  -- A term's value, opaque (evt), and boxed (evT): where two spellings of
  -- one coerced term meet, the checker compares these by their arguments
  -- rather than unfolding the coercion.
  opaque
    evt : {Γ' : Con} {A : Ty Γ'} → Tm Γ' A → (γ : ⟦ Γ' ⟧C) → ⟦ A ⟧T γ
    evt t γ = ⟦ t ⟧t γ

  opaque
    unfolding evt
    evtβ : {Γ' : Con} {A : Ty Γ'} (t : Tm Γ' A) (γ : ⟦ Γ' ⟧C) → evt t γ ≡ᶠ ⟦ t ⟧t γ
    evtβ t γ = reflᶠ

  opaque
    evT : {Γ' : Con} {A : Ty Γ'} → Tm Γ' A → (γ : ⟦ Γ' ⟧C) → BoxT A γ
    evT {A = A} t γ = box A γ (⟦ t ⟧t γ)

  opaque
    unfolding evT
    evT≅ : {Γ' : Con} {A : Ty Γ'} (t : Tm Γ' A) (γ : ⟦ Γ' ⟧C) → evT t γ ≅ᶠ ⟦ t ⟧t γ
    evT≅ {A = A} t γ = box≅ A γ (⟦ t ⟧t γ)

  ----------------------------------------------------------------------
  -- A translated value along a syntactic equation of its type, so that an
  -- instance spelled one way meets a lemma spelled another by a
  -- comparison of syntax (reflˢ), not of interpreted types.

  castF : {Γ' : Con} {C C' : Ty Γ'} → C ≡ˢ C' → {pt : ⟦ 𝒞C Γ' ⟧C} → ⟦ C [ 𝒞p Γ' ]T ⟧T pt → ⟦ C' [ 𝒞p Γ' ]T ⟧T pt
  castF reflˢ F = F

  castF≅ : {Γ' : Con} {C C' : Ty Γ'} (e : C ≡ˢ C') {pt : ⟦ 𝒞C Γ' ⟧C} (F : ⟦ C [ 𝒞p Γ' ]T ⟧T pt) → castF e F ≅ᶠ F
  castF≅ reflˢ F = hᶠ reflᶠ reflᶠ

  castv : {Γ' : Con} {C C' : Ty Γ'} (e : C ≡ˢ C') {pt : ⟦ 𝒞C Γ' ⟧C} {F : ⟦ C [ 𝒞p Γ' ]T ⟧T pt}
        → ⟦ 𝒞T C ⟧T (pt , F) → ⟦ 𝒞T C' ⟧T (pt , castF e F)
  castv reflˢ v = v

  castv≅ : {Γ' : Con} {C C' : Ty Γ'} (e : C ≡ˢ C') {pt : ⟦ 𝒞C Γ' ⟧C} {F : ⟦ C [ 𝒞p Γ' ]T ⟧T pt}
           (v : ⟦ 𝒞T C ⟧T (pt , F)) → castv e v ≅ᶠ v
  castv≅ reflˢ v = hᶠ reflᶠ reflᶠ

  castT : {Γ' : Con} {A A' : Ty Γ'} → A ≡ˢ A' → {P : ⟦ Γ' ⟧C} → ⟦ A ⟧T P → ⟦ A' ⟧T P
  castT reflˢ x = x

  castT≅ : {Γ' : Con} {A A' : Ty Γ'} (e : A ≡ˢ A') {P : ⟦ Γ' ⟧C} (x : ⟦ A ⟧T P) → castT e x ≅ᶠ x
  castT≅ reflˢ x = hᶠ reflᶠ reflᶠ

  ----------------------------------------------------------------------
  -- The next function of a layer, typed by the next datum.  Top-level, so
  -- that the types a chain passes along mention only small terms: a
  -- definition inside a parameterised module carries all the module's
  -- arguments (here big proofs) into every type that mentions it.

  fnO : {Γ : Con} (b : PB Γ) (B' : Ty (Γ ▷o)) (f : Tm (Y b) (Πo B' [ 𝒞p Γ ]T [ ρ b ]T))
      → Tm (Y (PBo b)) (B' [ 𝒞p (Γ ▷o) ]T [ ρ (PBo b) ]T)
  fnO b B' f = LayerO.f₂ b B' f

  fnL : {Γ : Con} (b : PB Γ) (A : Ty Γ) (B' : Ty (Γ ▷ A)) (f : Tm (Y b) (Π A B' [ 𝒞p Γ ]T [ ρ b ]T))
      → Tm (Y (PBl A b)) (B' [ 𝒞p (Γ ▷ A) ]T [ ρ (PBl A b) ]T)
  fnL b A B' f = LayerL.f₂ b A B' f

  -- The telescope's Π over a letter, with the lift's type spelled as
  -- the telescope's context spells it (cc unfolded), so that the points
  -- of a chain are plain pairs.
  ΠPBlY : {Γ : Con} (A : Ty Γ) (b : PB Γ) → Ty (Y (PBl A b)) → Ty (Y b)
  ΠPBlY A b X = Π (A [ σ b ]T [ p' b ]T) (Π (𝒞T A [ ρ b ↑ ∘ (wk , coe ([]≈ (Nb b A)) vz) ]T) X)

  -- The letter at a datum: the telescope's, coerced.
  cAL : {Γ : Con} (b : PB Γ) (A : Ty Γ) (P : ⟦ Y b ⟧C) → ⟦ A [ σ b ]T [ p' b ]T ⟧T P → ⟦ A [ 𝒞p Γ ]T [ ρ b ]T ⟧T P
  cAL b A P a₁ = ⟦ coe ([]≈ (Nb b A)) (vz {Γ = Y b} {A = A [ σ b ]T [ p' b ]T}) ⟧t (P , a₁)

  -- An equation of telescope functions applied to one layer's arguments,
  -- with the result typed at the folded context (Y of the next datum).
  -- At the chain's level a Π-reduction would type it at the unfolded
  -- context, and the two spellings meet in the next step; here the datum is
  -- generic, so the two are compared cheaply.
  apGO : {Γ : Con} (b : PB Γ) (Rest : Ty (Y (PBo b))) (P : ⟦ Y b ⟧C) {F F' : ⟦ ΠPBo b Rest ⟧T P}
       → F ≡ᶠ F' → (o : Ob) (ô : H (⟦ y' b ⟧o P) o)
       → _≡ᶠ_ {A = ⟦ Rest ⟧T ((P , o) , ô)} (F o ô) (F' o ô)
  apGO b Rest P reflᶠ o ô = reflᶠ

  apGL : {Γ : Con} (b : PB Γ) (A : Ty Γ) (Rest : Ty (Y (PBl A b))) (P : ⟦ Y b ⟧C) {F F' : ⟦ ΠPBlY A b Rest ⟧T P}
       → F ≡ᶠ F' → (a₁ : ⟦ A [ σ b ]T [ p' b ]T ⟧T P) (p₁ : ⟦ 𝒞T A [ ρ b ↑ ∘ (wk , coe ([]≈ (Nb b A)) vz) ]T ⟧T (P , a₁))
       → _≡ᶠ_ {A = ⟦ Rest ⟧T ((P , a₁) , p₁)} (F a₁ p₁) (F' a₁ p₁)
  apGL b A Rest P reflᶠ a₁ p₁ = reflᶠ

  -- λ over a letter layer at its two arguments, typed at the folded
  -- context (as apGL), so that an instance meets apGL's results by syntax.
  lamGL : {Γ : Con} (b : PB Γ) (A : Ty Γ) (Rest : Ty (Y (PBl A b))) (P : ⟦ Y b ⟧C) (t : Tm (Y (PBl A b)) Rest)
          (a₁ : ⟦ A [ σ b ]T [ p' b ]T ⟧T P) (p₁ : ⟦ 𝒞T A [ ρ b ↑ ∘ (wk , coe ([]≈ (Nb b A)) vz) ]T ⟧T (P , a₁))
        → _≡ᶠ_ {A = ⟦ Rest ⟧T ((P , a₁) , p₁)} (⟦ lam (lam t) ⟧t P a₁ p₁) (⟦ t ⟧t ((P , a₁) , p₁))
  lamGL b A Rest P t a₁ p₁ = reflᶠ

  ----------------------------------------------------------------------
  -- One object layer.  The exported types mention only the parameters
  -- b, B', f, Rest, P, pt, F, v, G and explicit pairs.

  module LO {Γ : Con} (b : PB Γ) (B' : Ty (Γ ▷o)) (f : Tm (Y b) (Πo B' [ 𝒞p Γ ]T [ ρ b ]T))
            (Rest : Ty (Y (PBo b))) (R : 𝒞T B' [ LayerO.S₁ b B' , LayerO.f₂ b B' f ]T ≈ Rest)
            (P : ⟦ Y b ⟧C) {pt : ⟦ 𝒞C Γ ⟧C} (ept : pt ≡ᶠ img b P)
            {F : ⟦ Πo B' [ 𝒞p Γ ]T ⟧T pt} (eF : F ≅ᶠ ⟦ f ⟧t P)
            (vb : BoxT (𝒞T (Πo B')) (pt , F)) (RestP : Ty (Y b)) (eRP : RestP ≡ˢ ΠPBo b Rest)
            (Gb : BoxT RestP P) (vG : vb ≅ᶠ Gb) where

    v : ⟦ 𝒞T (Πo B') ⟧T (pt , F)
    v = unbox (𝒞T (Πo B')) (pt , F) vb
    G : ⟦ ΠPBo b Rest ⟧T P
    G = castT eRP (unbox RestP P Gb)
    vG' : v ≅ᶠ G
    vG' = ≅ᶠ-tr (unbox≅ (𝒞T (Πo B')) (pt , F) vb)
                (≅ᶠ-tr vG (≅ᶠ-sym (≅ᶠ-tr (castT≅ eRP (unbox RestP P Gb)) (unbox≅ RestP P Gb))))

    ept₀ : pt ≡ᶠ ⟦ ρ b ⟧S P
    ept₀ = trᶠ ept (imgβ b P)

    ey : ⟦ 𝒞y Γ ⟧o pt ≡ᶠ ⟦ y' b ⟧o P
    ey = trᶠ (apᶠ ⟦ 𝒞y Γ ⟧o ept₀) (apᶠ (λ h → h P) (oL (𝒞y Γ) (ρ b)))

    nP : ⟦ 𝒞p Γ ⟧S pt ≡ᶠ ⟦ σ b ⟧S (⟦ p' b ⟧S P)
    nP = trᶠ (apᶠ ⟦ 𝒞p Γ ⟧S ept₀) (apᶠ (λ h → h P) ⟦ nσ b ⟧≈s)

    -- A world on the translated side, on the telescope's side.
    cô : (o : Ob) → H (⟦ 𝒞y Γ ⟧o pt) o → H (⟦ y' b ⟧o P) o
    cô o ô = coeᶠ (apᶠ (λ y → H y o) ey) ô

    ecô : (o : Ob) (ô : H (⟦ 𝒞y Γ ⟧o pt) o) → ô ≅ᶠ cô o ô
    ecô o ô = ≅ᶠ-sym (coe≅ᶠ (apᶠ (λ y → H y o) ey) ô)

    -- The next point and function.
    ept' : (o₂ o₁ : Ob) → o₂ ≡ᶠ o₁ → (ô : H (⟦ 𝒞y Γ ⟧o pt) o₂) (ô' : H (⟦ y' b ⟧o P) o₁) → ô ≅ᶠ ô'
         → _≡ᶠ_ {A = ⟦ 𝒞C (Γ ▷o) ⟧C} ((pt , o₂) , ô) (img (PBo b) ((P , o₁) , ô'))
    ept' o₂ o₁ eo ô ô' e = trᶠ (lift ept₀ eo ô e) (symᶠ (imgβ (PBo b) ((P , o₁) , ô')))
      where
        lift : {pt' : ⟦ 𝒞C Γ ⟧C} → pt' ≡ᶠ ⟦ ρ b ⟧S P → {o₃ : Ob} → o₃ ≡ᶠ o₁ → (ô₁ : H (⟦ 𝒞y Γ ⟧o pt') o₃) → ô₁ ≅ᶠ ô'
             → _≡ᶠ_ {A = ⟦ 𝒞C (Γ ▷o) ⟧C} ((pt' , o₃) , ô₁) (⟦ LayerO.S₁ b B' ⟧S ((P , o₁) , ô'))
        lift reflᶠ reflᶠ ô₁ e₁ = symᶠ (SLiftoG≡ (𝒞y Γ) (ρ b) reflˢ P o₁ o₁ reflᶠ ô' ô₁ (≅ᶠ-sym e₁))

    eF₀ : (o₂ o₁ : Ob) → o₂ ≡ᶠ o₁ → (ô' : H (⟦ y' b ⟧o P) o₁) → F o₂ ≅ᶠ ⟦ LayerO.f₂ b B' f ⟧t ((P , o₁) , ô')
    eF₀ o₂ o₁ eo ô' =
      ≅ᶠ-tr (uappo {B = B'} nP (≅ᶠ-tr eF (≅ᶠ-sym (coe≅ᶠ (hap ⟦ LayerO.d b B' ⟧≈ P) (⟦ f ⟧t P)))) eo)
            (≅ᶠ-sym (coe≅ᶠ (hap ⟦ tr≈ [∘] (LayerO.N↑ b B') ⟧≈ ((P , o₁) , ô'))
                           ((coeᶠ (hap ⟦ LayerO.d b B' ⟧≈ P) (⟦ f ⟧t P)) o₁)))

    eF' : (o₂ o₁ : Ob) → o₂ ≡ᶠ o₁ → (ô : H (⟦ 𝒞y Γ ⟧o pt) o₂) (ô' : H (⟦ y' b ⟧o P) o₁)
        → _≅ᶠ_ {A = ⟦ B' [ 𝒞p (Γ ▷o) ]T ⟧T ((pt , o₂) , ô)} {B = ⟦ B' [ 𝒞p (Γ ▷o) ]T [ ρ (PBo b) ]T ⟧T ((P , o₁) , ô')}
               (F o₂) (⟦ fnO b B' f ⟧t ((P , o₁) , ô'))
    eF' o₂ o₁ eo ô ô' = eF₀ o₂ o₁ eo ô'

    -- The applied functions, boxed for the next layer.
    vnext : (o₂ : Ob) (ô : H (⟦ 𝒞y Γ ⟧o pt) o₂) → BoxT (𝒞T B') (((pt , o₂) , ô) , F o₂)
    vnext o₂ ô = box (𝒞T B') (((pt , o₂) , ô) , F o₂) (v o₂ ô)
    -- The telescope function applied, typed at the folded context.
    Gap : (o₁ : Ob) (ô' : H (⟦ y' b ⟧o P) o₁) → ⟦ Rest ⟧T ((P , o₁) , ô')
    Gap o₁ ô' = G o₁ ô'
    Gnext : (o₁ : Ob) (ô' : H (⟦ y' b ⟧o P) o₁) → BoxT Rest ((P , o₁) , ô')
    Gnext o₁ ô' = box Rest ((P , o₁) , ô') (Gap o₁ ô')

    vβ : (o₂ : Ob) (ô : H (⟦ 𝒞y Γ ⟧o pt) o₂) → unbox (𝒞T B') (((pt , o₂) , ô) , F o₂) (vnext o₂ ô) ≡ᶠ v o₂ ô
    vβ o₂ ô = unboxbox (𝒞T B') (((pt , o₂) , ô) , F o₂) (v o₂ ô)
    Gβ : (o₁ : Ob) (ô' : H (⟦ y' b ⟧o P) o₁) → unbox Rest ((P , o₁) , ô') (Gnext o₁ ô') ≡ᶠ Gap o₁ ô'
    Gβ o₁ ô' = unboxbox Rest ((P , o₁) , ô') (Gap o₁ ô')

    -- One layer of application.
    app₀ : (o₂ o₁ : Ob) → o₂ ≡ᶠ o₁ → (ô : H (⟦ 𝒞y Γ ⟧o pt) o₂) (ô' : H (⟦ y' b ⟧o P) o₁) → ô ≅ᶠ ô'
         → _≅ᶠ_ {A = ⟦ 𝒞T B' ⟧T (((pt , o₂) , ô) , F o₂)} {B = ⟦ Rest ⟧T ((P , o₁) , ô')} (v o₂ ô) (G o₁ ô')
    app₀ o₂ o₁ eo ô ô' e = ΠKv v G vG' reflᶠ eP eC (≡→≅ᶠ eo) e
      where
        eP : (a₂ a₁ : Ob) → a₂ ≅ᶠ a₁ → H (⟦ 𝒞y Γ ⟧o pt) a₂ ≡ᶠ H (⟦ y' b ⟧o P) a₁
        eP a₂ .a₂ (hᶠ reflᶠ reflᶠ) = apᶠ (λ y → H y a₂) ey
        eC : (a₂ a₁ : Ob) → a₂ ≅ᶠ a₁ → (p₂ : H (⟦ 𝒞y Γ ⟧o pt) a₂) (p₁ : H (⟦ y' b ⟧o P) a₁) → p₂ ≅ᶠ p₁
           → ⟦ 𝒞T B' ⟧T (((pt , a₂) , p₂) , F a₂) ≡ᶠ ⟦ Rest ⟧T ((P , a₁) , p₁)
        eC a₂ .a₂ (hᶠ reflᶠ reflᶠ) p₂ p₁ ep =
          trᶠ (apᶠ ⟦ 𝒞T B' ⟧T (pair≡ᶠ (trᶠ (ept' a₂ a₂ reflᶠ p₂ p₁ ep) (imgβ (PBo b) ((P , a₂) , p₁))) (eF₀ a₂ a₂ reflᶠ p₁)))
              (hap ⟦ R ⟧≈ ((P , a₂) , p₁))

    app : (o₂ o₁ : Ob) → o₂ ≡ᶠ o₁ → (ô : H (⟦ 𝒞y Γ ⟧o pt) o₂) (ô' : H (⟦ y' b ⟧o P) o₁) → ô ≅ᶠ ô'
        → vnext o₂ ô ≅ᶠ Gnext o₁ ô'
    app o₂ o₁ eo ô ô' e =
      ≅ᶠ-tr (box≅ (𝒞T B') (((pt , o₂) , ô) , F o₂) (v o₂ ô))
            (≅ᶠ-tr (app₀ o₂ o₁ eo ô ô' e) (≅ᶠ-sym (box≅ Rest ((P , o₁) , ô') (Gap o₁ ô'))))

  ----------------------------------------------------------------------
  -- One letter layer.

  module LL {Γ : Con} (b : PB Γ) (A : Ty Γ) (B' : Ty (Γ ▷ A)) (f : Tm (Y b) (Π A B' [ 𝒞p Γ ]T [ ρ b ]T))
            (Rest : Ty (Y (PBl A b))) (R : 𝒞T B' [ LayerL.S₁ b A B' , LayerL.f₂ b A B' f ]T ≈ Rest)
            (P : ⟦ Y b ⟧C) {pt : ⟦ 𝒞C Γ ⟧C} (ept : pt ≡ᶠ img b P)
            {F : ⟦ Π A B' [ 𝒞p Γ ]T ⟧T pt} (eF : F ≅ᶠ ⟦ f ⟧t P)
            (vb : BoxT (𝒞T (Π A B')) (pt , F)) (RestP : Ty (Y b)) (eRP : RestP ≡ˢ ΠPBlY A b Rest)
            (Gb : BoxT RestP P) (vG : vb ≅ᶠ Gb) where

    v : ⟦ 𝒞T (Π A B') ⟧T (pt , F)
    v = unbox (𝒞T (Π A B')) (pt , F) vb
    G : ⟦ ΠPBlY A b Rest ⟧T P
    G = castT eRP (unbox RestP P Gb)
    vG' : v ≅ᶠ G
    vG' = ≅ᶠ-tr (unbox≅ (𝒞T (Π A B')) (pt , F) vb)
                (≅ᶠ-tr vG (≅ᶠ-sym (≅ᶠ-tr (castT≅ eRP (unbox RestP P Gb)) (unbox≅ RestP P Gb))))

    ept₀ : pt ≡ᶠ ⟦ ρ b ⟧S P
    ept₀ = trᶠ ept (imgβ b P)

    nP : ⟦ 𝒞p Γ ⟧S pt ≡ᶠ ⟦ σ b ⟧S (⟦ p' b ⟧S P)
    nP = trᶠ (apᶠ ⟦ 𝒞p Γ ⟧S ept₀) (apᶠ (λ h → h P) ⟦ nσ b ⟧≈s)

    ecA : (a₁ : ⟦ A [ σ b ]T [ p' b ]T ⟧T P) → cAL b A P a₁ ≅ᶠ a₁
    ecA a₁ = coeTm≅ ([]≈ (Nb b A)) (vz {Γ = Y b} {A = A [ σ b ]T [ p' b ]T}) (P , a₁)

    eP : (x₂ : ⟦ A ⟧T (⟦ 𝒞p Γ ⟧S pt)) (x₁ : ⟦ A [ σ b ]T [ p' b ]T ⟧T P) → x₂ ≅ᶠ x₁
       → ⟦ 𝒞T A ⟧T (pt , x₂) ≡ᶠ ⟦ 𝒞T A [ ρ b ↑ ∘ (wk , coe ([]≈ (Nb b A)) vz) ]T ⟧T (P , x₁)
    eP x₂ x₁ ex = apᶠ ⟦ 𝒞T A ⟧T (pair≡ᶠ ept₀ (≅ᶠ-tr ex (≅ᶠ-sym (ecA x₁))))

    -- A letter and its lift on the translated side, on the telescope's.
    ca : ⟦ A ⟧T (⟦ 𝒞p Γ ⟧S pt) → ⟦ A [ σ b ]T [ p' b ]T ⟧T P
    ca a₂ = coeᶠ (apᶠ ⟦ A ⟧T nP) a₂

    eca : (a₂ : ⟦ A ⟧T (⟦ 𝒞p Γ ⟧S pt)) → a₂ ≅ᶠ ca a₂
    eca a₂ = ≅ᶠ-sym (coe≅ᶠ (apᶠ ⟦ A ⟧T nP) a₂)

    câ : (a₂ : ⟦ A ⟧T (⟦ 𝒞p Γ ⟧S pt)) → ⟦ 𝒞T A ⟧T (pt , a₂) → ⟦ 𝒞T A [ ρ b ↑ ∘ (wk , coe ([]≈ (Nb b A)) vz) ]T ⟧T (P , ca a₂)
    câ a₂ â₂ = coeᶠ (eP a₂ (ca a₂) (eca a₂)) â₂

    ecâ : (a₂ : ⟦ A ⟧T (⟦ 𝒞p Γ ⟧S pt)) (â₂ : ⟦ 𝒞T A ⟧T (pt , a₂)) → â₂ ≅ᶠ câ a₂ â₂
    ecâ a₂ â₂ = ≅ᶠ-sym (coe≅ᶠ (eP a₂ (ca a₂) (eca a₂)) â₂)

    ept' : (a₂ : ⟦ A ⟧T (⟦ 𝒞p Γ ⟧S pt)) (a₁ : ⟦ A [ σ b ]T [ p' b ]T ⟧T P) → a₂ ≅ᶠ a₁
         → (p₂ : ⟦ 𝒞T A ⟧T (pt , a₂)) (p₁ : ⟦ 𝒞T A [ ρ b ↑ ∘ (wk , coe ([]≈ (Nb b A)) vz) ]T ⟧T (P , a₁)) → p₂ ≅ᶠ p₁
         → _≡ᶠ_ {A = ⟦ 𝒞C (Γ ▷ A) ⟧C} ((pt , a₂) , p₂) (img (PBl A b) ((P , a₁) , p₁))
    ept' a₂ a₁ ea p₂ p₁ ep =
      trᶠ (pair≡ᶠ (pair≡ᶠ ept₀ (≅ᶠ-tr ea (≅ᶠ-sym (ecA a₁)))) ep) (symᶠ (imgβ (PBl A b) ((P , a₁) , p₁)))

    eF₀ : (a₂ : ⟦ A ⟧T (⟦ 𝒞p Γ ⟧S pt)) (a₁ : ⟦ A [ σ b ]T [ p' b ]T ⟧T P) → a₂ ≅ᶠ a₁
        → (p₁ : ⟦ 𝒞T A [ ρ b ↑ ∘ (wk , coe ([]≈ (Nb b A)) vz) ]T ⟧T (P , a₁)) → F a₂ ≅ᶠ ⟦ LayerL.f₂ b A B' f ⟧t ((P , a₁) , p₁)
    eF₀ a₂ a₁ ea p₁ =
      ≅ᶠ-tr (uapp {A = A} {B = B'} nP (≅ᶠ-tr eF (≅ᶠ-sym (coe≅ᶠ (hap ⟦ LayerL.d b A B' ⟧≈ P) (⟦ f ⟧t P)))) ea)
            (≅ᶠ-sym (coe≅ᶠ (hap ⟦ tr≈ [∘] (LayerL.N↑ b A B') ⟧≈ ((P , a₁) , p₁))
                           ((coeᶠ (hap ⟦ LayerL.d b A B' ⟧≈ P) (⟦ f ⟧t P)) a₁)))

    eF' : (a₂ : ⟦ A ⟧T (⟦ 𝒞p Γ ⟧S pt)) (a₁ : ⟦ A [ σ b ]T [ p' b ]T ⟧T P) → a₂ ≅ᶠ a₁
        → (p₂ : ⟦ 𝒞T A ⟧T (pt , a₂)) (p₁ : ⟦ 𝒞T A [ ρ b ↑ ∘ (wk , coe ([]≈ (Nb b A)) vz) ]T ⟧T (P , a₁))
        → _≅ᶠ_ {A = ⟦ B' [ 𝒞p (Γ ▷ A) ]T ⟧T ((pt , a₂) , p₂)} {B = ⟦ B' [ 𝒞p (Γ ▷ A) ]T [ ρ (PBl A b) ]T ⟧T ((P , a₁) , p₁)}
               (F a₂) (⟦ fnL b A B' f ⟧t ((P , a₁) , p₁))
    eF' a₂ a₁ ea p₂ p₁ = eF₀ a₂ a₁ ea p₁

    -- The applied functions, boxed for the next layer.
    vnext : (a₂ : ⟦ A ⟧T (⟦ 𝒞p Γ ⟧S pt)) (p₂ : ⟦ 𝒞T A ⟧T (pt , a₂)) → BoxT (𝒞T B') (((pt , a₂) , p₂) , F a₂)
    vnext a₂ p₂ = box (𝒞T B') (((pt , a₂) , p₂) , F a₂) (v a₂ p₂)
    -- The telescope function applied, typed at the folded context.
    Gap : (a₁ : ⟦ A [ σ b ]T [ p' b ]T ⟧T P) (p₁ : ⟦ 𝒞T A [ ρ b ↑ ∘ (wk , coe ([]≈ (Nb b A)) vz) ]T ⟧T (P , a₁)) → ⟦ Rest ⟧T ((P , a₁) , p₁)
    Gap a₁ p₁ = G a₁ p₁
    Gnext : (a₁ : ⟦ A [ σ b ]T [ p' b ]T ⟧T P) (p₁ : ⟦ 𝒞T A [ ρ b ↑ ∘ (wk , coe ([]≈ (Nb b A)) vz) ]T ⟧T (P , a₁)) → BoxT Rest ((P , a₁) , p₁)
    Gnext a₁ p₁ = box Rest ((P , a₁) , p₁) (Gap a₁ p₁)

    vβ : (a₂ : ⟦ A ⟧T (⟦ 𝒞p Γ ⟧S pt)) (p₂ : ⟦ 𝒞T A ⟧T (pt , a₂)) → unbox (𝒞T B') (((pt , a₂) , p₂) , F a₂) (vnext a₂ p₂) ≡ᶠ v a₂ p₂
    vβ a₂ p₂ = unboxbox (𝒞T B') (((pt , a₂) , p₂) , F a₂) (v a₂ p₂)
    Gβ : (a₁ : ⟦ A [ σ b ]T [ p' b ]T ⟧T P) (p₁ : ⟦ 𝒞T A [ ρ b ↑ ∘ (wk , coe ([]≈ (Nb b A)) vz) ]T ⟧T (P , a₁))
       → unbox Rest ((P , a₁) , p₁) (Gnext a₁ p₁) ≡ᶠ Gap a₁ p₁
    Gβ a₁ p₁ = unboxbox Rest ((P , a₁) , p₁) (Gap a₁ p₁)

    -- One layer of application.
    app₀ : (a₂ : ⟦ A ⟧T (⟦ 𝒞p Γ ⟧S pt)) (a₁ : ⟦ A [ σ b ]T [ p' b ]T ⟧T P) → a₂ ≅ᶠ a₁
         → (p₂ : ⟦ 𝒞T A ⟧T (pt , a₂)) (p₁ : ⟦ 𝒞T A [ ρ b ↑ ∘ (wk , coe ([]≈ (Nb b A)) vz) ]T ⟧T (P , a₁)) → p₂ ≅ᶠ p₁
         → _≅ᶠ_ {A = ⟦ 𝒞T B' ⟧T (((pt , a₂) , p₂) , F a₂)} {B = ⟦ Rest ⟧T ((P , a₁) , p₁)} (v a₂ p₂) (G a₁ p₁)
    app₀ a₂ a₁ ea p₂ p₁ ep = ΠKv v G vG' (apᶠ ⟦ A ⟧T nP) eP eC ea ep
      where
        eC : (x₂ : ⟦ A ⟧T (⟦ 𝒞p Γ ⟧S pt)) (x₁ : ⟦ A [ σ b ]T [ p' b ]T ⟧T P) → x₂ ≅ᶠ x₁
           → (q₂ : ⟦ 𝒞T A ⟧T (pt , x₂)) (q₁ : ⟦ 𝒞T A [ ρ b ↑ ∘ (wk , coe ([]≈ (Nb b A)) vz) ]T ⟧T (P , x₁)) → q₂ ≅ᶠ q₁
           → ⟦ 𝒞T B' ⟧T (((pt , x₂) , q₂) , F x₂) ≡ᶠ ⟦ Rest ⟧T ((P , x₁) , q₁)
        eC x₂ x₁ ex q₂ q₁ eq =
          trᶠ (apᶠ ⟦ 𝒞T B' ⟧T (pair≡ᶠ (trᶠ (ept' x₂ x₁ ex q₂ q₁ eq) (imgβ (PBl A b) ((P , x₁) , q₁))) (eF₀ x₂ x₁ ex q₁)))
              (hap ⟦ R ⟧≈ ((P , x₁) , q₁))

    app : (a₂ : ⟦ A ⟧T (⟦ 𝒞p Γ ⟧S pt)) (a₁ : ⟦ A [ σ b ]T [ p' b ]T ⟧T P) → a₂ ≅ᶠ a₁
        → (p₂ : ⟦ 𝒞T A ⟧T (pt , a₂)) (p₁ : ⟦ 𝒞T A [ ρ b ↑ ∘ (wk , coe ([]≈ (Nb b A)) vz) ]T ⟧T (P , a₁)) → p₂ ≅ᶠ p₁
        → vnext a₂ p₂ ≅ᶠ Gnext a₁ p₁
    app a₂ a₁ ea p₂ p₁ ep =
      ≅ᶠ-tr (box≅ (𝒞T B') (((pt , a₂) , p₂) , F a₂) (v a₂ p₂))
            (≅ᶠ-tr (app₀ a₂ a₁ ea p₂ p₁ ep) (≅ᶠ-sym (box≅ Rest ((P , a₁) , p₁) (Gap a₁ p₁))))

  ----------------------------------------------------------------------
  -- The seven layers of TPB at a word of length one.

  module JC1 {Γ : Con} (B : Ty (Γ ▷W suc zero)) (b : PB Γ) (f : Tm (Y b) (ΠW (suc zero) B [ 𝒞p Γ ]T [ ρ b ]T)) where

    Ag : Ty (Γ ▷o ▷o ▷o)
    Ag = hom (oso oz) oz
    Af : Ty (Γ ▷o ▷o ▷o ▷ Ag)
    Af = hom (os (oso (oso oz))) (os (oso oz))
    Ah : Ty (Γ ▷o ▷o ▷o ▷ Ag ▷ Af ▷o)
    Ah = hom oz (oso (fstW zero))

    b₃ : PB (Γ ▷o ▷o ▷o)
    b₃ = PBo (PBo (PBo b))
    b₄ : PB (Γ ▷o ▷o ▷o ▷ Ag)
    b₄ = PBl Ag b₃

    -- The functions at each layer (Translation.PulledBackTelescope.appPB),
    -- with each layer's B' spelled out as the next layer's function type.
    f² : _
    f² = LayerO.f₂ b (Πo (Πo (Π Ag (Π Af (Πo (Π Ah B)))))) f
    f³ : _
    f³ = LayerO.f₂ (PBo b) (Πo (Π Ag (Π Af (Πo (Π Ah B))))) f²
    f⁴ : _
    f⁴ = LayerO.f₂ (PBo (PBo b)) (Π Ag (Π Af (Πo (Π Ah B)))) f³
    f⁵ : _
    f⁵ = LayerL.f₂ b₃ Ag (Π Af (Πo (Π Ah B))) f⁴
    f⁶ : _
    f⁶ = LayerL.f₂ b₄ Af (Πo (Π Ah B)) f⁵
    f⁷ : _
    f⁷ = LayerO.f₂ (PBW zero b) (Π Ah B) f⁶

    -- The telescope's codomain, and the rest of TPB after each layer.
    X : Ty (Y (PBW (suc zero) b))
    X = 𝒞T B [ ρ (PBW (suc zero) b) , appPB (suc zero) b B f ]T

    -- The telescope after each layer, named, and typed over the data as
    -- the layers spell them: two consecutive layers then differ by one
    -- unfolding of a name.
    X' : Ty (Y (PBl Ah (PBo (PBl Af (PBl Ag (PBo (PBo (PBo b))))))))
    X' = X
    T6 : Ty (Y (PBo (PBl Af (PBl Ag (PBo (PBo (PBo b)))))))
    T6 = ΠPBlY Ah (PBo (PBl Af (PBl Ag (PBo (PBo (PBo b)))))) X'
    T5 : Ty (Y (PBl Af (PBl Ag (PBo (PBo (PBo b))))))
    T5 = ΠPBo (PBl Af (PBl Ag (PBo (PBo (PBo b))))) T6
    T4 : Ty (Y (PBl Ag (PBo (PBo (PBo b)))))
    T4 = ΠPBlY Af (PBl Ag (PBo (PBo (PBo b)))) T5
    T3 : Ty (Y (PBo (PBo (PBo b))))
    T3 = ΠPBlY Ag (PBo (PBo (PBo b))) T4
    T2 : Ty (Y (PBo (PBo b)))
    T2 = ΠPBo (PBo (PBo b)) T3
    T1 : Ty (Y (PBo b))
    T1 = ΠPBo (PBo b) T2

    R7 : 𝒞T B [ LayerL.S₁ (PBo (PBl Af (PBl Ag (PBo (PBo (PBo b)))))) Ah B , LayerL.f₂ (PBo (PBl Af (PBl Ag (PBo (PBo (PBo b)))))) Ah B f⁷ ]T ≈ X'
    R7 = refl≈
    R6 : 𝒞T (Π Ah B) [ LayerO.S₁ (PBl Af (PBl Ag (PBo (PBo (PBo b))))) (Π Ah B) , f⁷ ]T ≈ T6
    R6 = tr≈ (LayerL.step (PBo (PBl Af (PBl Ag (PBo (PBo (PBo b)))))) Ah B f⁷) (ΠC₂ (ΠC₂ R7))
    R5 : 𝒞T (Πo (Π Ah B)) [ LayerL.S₁ (PBl Ag (PBo (PBo (PBo b)))) Af (Πo (Π Ah B)) , f⁶ ]T ≈ T5
    R5 = tr≈ (LayerO.step (PBl Af (PBl Ag (PBo (PBo (PBo b))))) (Π Ah B) f⁶) (ΠoC (ΠC₂ R6))
    R4 : 𝒞T (Π Af (Πo (Π Ah B))) [ LayerL.S₁ (PBo (PBo (PBo b))) Ag (Π Af (Πo (Π Ah B))) , f⁵ ]T ≈ T4
    R4 = tr≈ (LayerL.step (PBl Ag (PBo (PBo (PBo b)))) Af (Πo (Π Ah B)) f⁵) (ΠC₂ (ΠC₂ R5))
    R3 : 𝒞T (Π Ag (Π Af (Πo (Π Ah B)))) [ LayerO.S₁ (PBo (PBo b)) (Π Ag (Π Af (Πo (Π Ah B)))) , f⁴ ]T ≈ T3
    R3 = tr≈ (LayerL.step (PBo (PBo (PBo b))) Ag (Π Af (Πo (Π Ah B))) f⁴) (ΠC₂ (ΠC₂ R4))
    R2 : 𝒞T (Πo (Π Ag (Π Af (Πo (Π Ah B))))) [ LayerO.S₁ (PBo b) (Πo (Π Ag (Π Af (Πo (Π Ah B))))) , f³ ]T ≈ T2
    R2 = tr≈ (LayerO.step (PBo (PBo b)) (Π Ag (Π Af (Πo (Π Ah B)))) f³) (ΠoC (ΠC₂ R3))
    R1 : 𝒞T (Πo (Πo (Π Ag (Π Af (Πo (Π Ah B)))))) [ LayerO.S₁ b (Πo (Πo (Π Ag (Π Af (Πo (Π Ah B)))))) , f² ]T ≈ T1
    R1 = tr≈ (LayerO.step (PBo b) (Πo (Π Ag (Π Af (Πo (Π Ah B))))) f²) (ΠoC (ΠC₂ R2))

    -- The two Π-types, as the first layer states them: by syntax.
    eWc : ΠW (suc zero) B ≡ˢ Πo (Πo (Πo (Π Ag (Π Af (Πo (Π Ah B))))))
    eWc = reflˢ
    eG : ΠPBW (suc zero) b X ≡ˢ ΠPBo b T1
    eG = reflˢ

    -- The chain, forward: at each layer the arguments on both sides and
    -- their relations, in the layer's own types; the layer lemmas give
    -- the next layer's point, function, and applied functions.
    -- The chain, forward: at each layer the arguments on both sides and
    -- their relations; each layer's outputs are passed on as opaque names,
    -- with their unboxings (Vβ, Gβ), and the next layer's unboxed functions
    -- are the previous ones applied (ev, eg). The chain, forward: at each
    -- layer the arguments on both sides and their relations; each layer's
    -- outputs are passed on as opaque names, with their unboxings (Vβ, Gβ),
    -- and the next layer's unboxed functions are the previous ones applied
    -- (ev, eg).
    module Chain (P₀ : ⟦ Y b ⟧C) {pt₀ : ⟦ 𝒞C Γ ⟧C} (ept₀ : pt₀ ≡ᶠ img b P₀)
                 {F₁ : ⟦ ΠW (suc zero) B [ 𝒞p Γ ]T ⟧T pt₀} (eF₁ : F₁ ≅ᶠ ⟦ f ⟧t P₀)
                 (v : ⟦ 𝒞T (ΠW (suc zero) B) ⟧T (pt₀ , F₁)) (G : ⟦ ΠPBW (suc zero) b X ⟧T P₀) (vG : v ≅ᶠ G) where

      v₀ : BoxT (𝒞T (Πo (Πo (Πo (Π Ag (Π Af (Πo (Π Ah B)))))))) (pt₀ , castF eWc F₁)
      v₀ = box (𝒞T (Πo (Πo (Πo (Π Ag (Π Af (Πo (Π Ah B)))))))) (pt₀ , castF eWc F₁) (castv eWc v)
      G₀ : BoxT (ΠPBW (suc zero) b X) P₀
      G₀ = box (ΠPBW (suc zero) b X) P₀ G
      vG₀ : v₀ ≅ᶠ G₀
      vG₀ = ≅ᶠ-tr (box≅ (𝒞T (Πo (Πo (Πo (Π Ag (Π Af (Πo (Π Ah B)))))))) (pt₀ , castF eWc F₁) (castv eWc v))
                  (≅ᶠ-tr (castv≅ eWc v) (≅ᶠ-tr vG (≅ᶠ-sym (box≅ (ΠPBW (suc zero) b X) P₀ G))))

      module M1 = LO b (Πo (Πo (Π Ag (Π Af (Πo (Π Ah B)))))) f T1 R1 P₀ ept₀ (≅ᶠ-tr (castF≅ eWc F₁) eF₁) v₀ (ΠPBW (suc zero) b X) eG G₀ vG₀

      module L1 (a₂ a₁ : Ob) (ea : a₂ ≡ᶠ a₁) (â₂ : H (⟦ 𝒞y Γ ⟧o pt₀) a₂) (â₁ : H (⟦ y' b ⟧o P₀) a₁) (eâ : â₂ ≅ᶠ â₁) where
        opaque
          E1 : ((pt₀ , a₂) , â₂) ≡ᶠ img (PBo b) ((P₀ , a₁) , â₁)
          E1 = M1.ept' a₂ a₁ ea â₂ â₁ eâ
          F1 : _≅ᶠ_ {A = ⟦ (Πo (Πo (Π Ag (Π Af (Πo (Π Ah B)))))) [ 𝒞p (Γ ▷o) ]T ⟧T ((pt₀ , a₂) , â₂)} {B = ⟦ (Πo (Πo (Π Ag (Π Af (Πo (Π Ah B)))))) [ 𝒞p (Γ ▷o) ]T [ ρ (PBo b) ]T ⟧T ((P₀ , a₁) , â₁)} (castF eWc F₁ a₂) (⟦ (fnO b (Πo (Πo (Π Ag (Π Af (Πo (Π Ah B)))))) f) ⟧t ((P₀ , a₁) , â₁))
          F1 = M1.eF' a₂ a₁ ea â₂ â₁
          V1 : BoxT (𝒞T (Πo (Πo (Π Ag (Π Af (Πo (Π Ah B))))))) (((pt₀ , a₂) , â₂) , (castF eWc F₁ a₂))
          V1 = M1.vnext a₂ â₂
          G1 : BoxT T1 ((P₀ , a₁) , â₁)
          G1 = M1.Gnext a₁ â₁
          A1 : V1 ≅ᶠ G1
          A1 = M1.app a₂ a₁ ea â₂ â₁ eâ
          Vβ1 : V1 ≡ᶠ M1.vnext a₂ â₂
          Vβ1 = reflᶠ
          Gβ1 : G1 ≡ᶠ M1.Gnext a₁ â₁
          Gβ1 = reflᶠ

        ev1 : _
        ev1 = trᶠ (apᶠ (unbox (𝒞T (Πo (Πo (Π Ag (Π Af (Πo (Π Ah B))))))) (((pt₀ , a₂) , â₂) , (castF eWc F₁ a₂))) Vβ1) (M1.vβ a₂ â₂)
        eg1 : _
        eg1 = trᶠ (apᶠ (λ x → castT {A = T1} {A' = ΠPBo (PBo b) T2} reflˢ {P = ((P₀ , a₁) , â₁)} (unbox T1 ((P₀ , a₁) , â₁) x)) Gβ1)
                   (apᶠ (castT {A = T1} {A' = ΠPBo (PBo b) T2} reflˢ {P = ((P₀ , a₁) , â₁)}) (M1.Gβ a₁ â₁))

        module M2 = LO (PBo b) (Πo (Π Ag (Π Af (Πo (Π Ah B))))) (fnO b (Πo (Πo (Π Ag (Π Af (Πo (Π Ah B)))))) f) T2 R2 ((P₀ , a₁) , â₁) E1 F1 V1 T1 reflˢ G1 A1

        module L2 (b₂ b₁ : Ob) (eb : b₂ ≡ᶠ b₁) (b̂₂ : H (⟦ 𝒞y (Γ ▷o) ⟧o ((pt₀ , a₂) , â₂)) b₂) (b̂₁ : H (⟦ y' (PBo b) ⟧o ((P₀ , a₁) , â₁)) b₁) (eb̂ : b̂₂ ≅ᶠ b̂₁) where
          opaque
            E2 : ((((pt₀ , a₂) , â₂) , b₂) , b̂₂) ≡ᶠ img (PBo (PBo b)) ((((P₀ , a₁) , â₁) , b₁) , b̂₁)
            E2 = M2.ept' b₂ b₁ eb b̂₂ b̂₁ eb̂
            F2 : _≅ᶠ_ {A = ⟦ (Πo (Π Ag (Π Af (Πo (Π Ah B))))) [ 𝒞p (Γ ▷o ▷o) ]T ⟧T ((((pt₀ , a₂) , â₂) , b₂) , b̂₂)} {B = ⟦ (Πo (Π Ag (Π Af (Πo (Π Ah B))))) [ 𝒞p (Γ ▷o ▷o) ]T [ ρ (PBo (PBo b)) ]T ⟧T ((((P₀ , a₁) , â₁) , b₁) , b̂₁)} (castF eWc F₁ a₂ b₂) (⟦ (fnO (PBo b) (Πo (Π Ag (Π Af (Πo (Π Ah B))))) (fnO b (Πo (Πo (Π Ag (Π Af (Πo (Π Ah B)))))) f)) ⟧t ((((P₀ , a₁) , â₁) , b₁) , b̂₁))
            F2 = M2.eF' b₂ b₁ eb b̂₂ b̂₁
            V2 : BoxT (𝒞T (Πo (Π Ag (Π Af (Πo (Π Ah B)))))) (((((pt₀ , a₂) , â₂) , b₂) , b̂₂) , (castF eWc F₁ a₂ b₂))
            V2 = M2.vnext b₂ b̂₂
            G2 : BoxT T2 ((((P₀ , a₁) , â₁) , b₁) , b̂₁)
            G2 = M2.Gnext b₁ b̂₁
            A2 : V2 ≅ᶠ G2
            A2 = M2.app b₂ b₁ eb b̂₂ b̂₁ eb̂
            Vβ2 : V2 ≡ᶠ M2.vnext b₂ b̂₂
            Vβ2 = reflᶠ
            Gβ2 : G2 ≡ᶠ M2.Gnext b₁ b̂₁
            Gβ2 = reflᶠ

          ev2 : _
          ev2 = trᶠ (apᶠ (unbox (𝒞T (Πo (Π Ag (Π Af (Πo (Π Ah B)))))) (((((pt₀ , a₂) , â₂) , b₂) , b̂₂) , (castF eWc F₁ a₂ b₂))) Vβ2) (M2.vβ b₂ b̂₂)
          eg2 : _
          eg2 = trᶠ (apᶠ (λ x → castT {A = T2} {A' = ΠPBo (PBo (PBo b)) T3} reflˢ {P = ((((P₀ , a₁) , â₁) , b₁) , b̂₁)} (unbox T2 ((((P₀ , a₁) , â₁) , b₁) , b̂₁) x)) Gβ2)
                     (apᶠ (castT {A = T2} {A' = ΠPBo (PBo (PBo b)) T3} reflˢ {P = ((((P₀ , a₁) , â₁) , b₁) , b̂₁)}) (M2.Gβ b₁ b̂₁))

          module M3 = LO (PBo (PBo b)) (Π Ag (Π Af (Πo (Π Ah B)))) (fnO (PBo b) (Πo (Π Ag (Π Af (Πo (Π Ah B))))) (fnO b (Πo (Πo (Π Ag (Π Af (Πo (Π Ah B)))))) f)) T3 R3 ((((P₀ , a₁) , â₁) , b₁) , b̂₁) E2 F2 V2 T2 reflˢ G2 A2

          module L3 (c₂ c₁ : Ob) (ec : c₂ ≡ᶠ c₁) (ĉ₂ : H (⟦ 𝒞y (Γ ▷o ▷o) ⟧o ((((pt₀ , a₂) , â₂) , b₂) , b̂₂)) c₂) (ĉ₁ : H (⟦ y' (PBo (PBo b)) ⟧o ((((P₀ , a₁) , â₁) , b₁) , b̂₁)) c₁) (eĉ : ĉ₂ ≅ᶠ ĉ₁) where
            opaque
              E3 : ((((((pt₀ , a₂) , â₂) , b₂) , b̂₂) , c₂) , ĉ₂) ≡ᶠ img (PBo (PBo (PBo b))) ((((((P₀ , a₁) , â₁) , b₁) , b̂₁) , c₁) , ĉ₁)
              E3 = M3.ept' c₂ c₁ ec ĉ₂ ĉ₁ eĉ
              F3 : _≅ᶠ_ {A = ⟦ (Π Ag (Π Af (Πo (Π Ah B)))) [ 𝒞p (Γ ▷o ▷o ▷o) ]T ⟧T ((((((pt₀ , a₂) , â₂) , b₂) , b̂₂) , c₂) , ĉ₂)} {B = ⟦ (Π Ag (Π Af (Πo (Π Ah B)))) [ 𝒞p (Γ ▷o ▷o ▷o) ]T [ ρ (PBo (PBo (PBo b))) ]T ⟧T ((((((P₀ , a₁) , â₁) , b₁) , b̂₁) , c₁) , ĉ₁)} (castF eWc F₁ a₂ b₂ c₂) (⟦ (fnO (PBo (PBo b)) (Π Ag (Π Af (Πo (Π Ah B)))) (fnO (PBo b) (Πo (Π Ag (Π Af (Πo (Π Ah B))))) (fnO b (Πo (Πo (Π Ag (Π Af (Πo (Π Ah B)))))) f))) ⟧t ((((((P₀ , a₁) , â₁) , b₁) , b̂₁) , c₁) , ĉ₁))
              F3 = M3.eF' c₂ c₁ ec ĉ₂ ĉ₁
              V3 : BoxT (𝒞T (Π Ag (Π Af (Πo (Π Ah B))))) (((((((pt₀ , a₂) , â₂) , b₂) , b̂₂) , c₂) , ĉ₂) , (castF eWc F₁ a₂ b₂ c₂))
              V3 = M3.vnext c₂ ĉ₂
              G3 : BoxT T3 ((((((P₀ , a₁) , â₁) , b₁) , b̂₁) , c₁) , ĉ₁)
              G3 = M3.Gnext c₁ ĉ₁
              A3 : V3 ≅ᶠ G3
              A3 = M3.app c₂ c₁ ec ĉ₂ ĉ₁ eĉ
              Vβ3 : V3 ≡ᶠ M3.vnext c₂ ĉ₂
              Vβ3 = reflᶠ
              Gβ3 : G3 ≡ᶠ M3.Gnext c₁ ĉ₁
              Gβ3 = reflᶠ

            ev3 : _
            ev3 = trᶠ (apᶠ (unbox (𝒞T (Π Ag (Π Af (Πo (Π Ah B))))) (((((((pt₀ , a₂) , â₂) , b₂) , b̂₂) , c₂) , ĉ₂) , (castF eWc F₁ a₂ b₂ c₂))) Vβ3) (M3.vβ c₂ ĉ₂)
            eg3 : _
            eg3 = trᶠ (apᶠ (λ x → castT {A = T3} {A' = ΠPBlY Ag (PBo (PBo (PBo b))) T4} reflˢ {P = ((((((P₀ , a₁) , â₁) , b₁) , b̂₁) , c₁) , ĉ₁)} (unbox T3 ((((((P₀ , a₁) , â₁) , b₁) , b̂₁) , c₁) , ĉ₁) x)) Gβ3)
                       (apᶠ (castT {A = T3} {A' = ΠPBlY Ag (PBo (PBo (PBo b))) T4} reflˢ {P = ((((((P₀ , a₁) , â₁) , b₁) , b̂₁) , c₁) , ĉ₁)}) (M3.Gβ c₁ ĉ₁))

            module M4 = LL (PBo (PBo (PBo b))) Ag (Π Af (Πo (Π Ah B))) (fnO (PBo (PBo b)) (Π Ag (Π Af (Πo (Π Ah B)))) (fnO (PBo b) (Πo (Π Ag (Π Af (Πo (Π Ah B))))) (fnO b (Πo (Πo (Π Ag (Π Af (Πo (Π Ah B)))))) f))) T4 R4 ((((((P₀ , a₁) , â₁) , b₁) , b̂₁) , c₁) , ĉ₁) E3 F3 V3 T3 reflˢ G3 A3

            module L4 (g₂ : ⟦ Ag ⟧T (⟦ 𝒞p (Γ ▷o ▷o ▷o) ⟧S ((((((pt₀ , a₂) , â₂) , b₂) , b̂₂) , c₂) , ĉ₂))) (g₁ : ⟦ Ag [ σ (PBo (PBo (PBo b))) ]T [ p' (PBo (PBo (PBo b))) ]T ⟧T ((((((P₀ , a₁) , â₁) , b₁) , b̂₁) , c₁) , ĉ₁)) (eg : g₂ ≅ᶠ g₁)
                      (ĝ₂ : ⟦ 𝒞T Ag ⟧T (((((((pt₀ , a₂) , â₂) , b₂) , b̂₂) , c₂) , ĉ₂) , g₂)) (ĝ₁ : ⟦ 𝒞T Ag [ ρ (PBo (PBo (PBo b))) ↑ ∘ (wk , coe ([]≈ (Nb (PBo (PBo (PBo b))) Ag)) vz) ]T ⟧T (((((((P₀ , a₁) , â₁) , b₁) , b̂₁) , c₁) , ĉ₁) , g₁)) (eĝ : ĝ₂ ≅ᶠ ĝ₁) where
              opaque
                E4 : ((((((((pt₀ , a₂) , â₂) , b₂) , b̂₂) , c₂) , ĉ₂) , g₂) , ĝ₂) ≡ᶠ img (PBl Ag (PBo (PBo (PBo b)))) ((((((((P₀ , a₁) , â₁) , b₁) , b̂₁) , c₁) , ĉ₁) , g₁) , ĝ₁)
                E4 = M4.ept' g₂ g₁ eg ĝ₂ ĝ₁ eĝ
                F4 : _≅ᶠ_ {A = ⟦ (Π Af (Πo (Π Ah B))) [ 𝒞p (Γ ▷o ▷o ▷o ▷ Ag) ]T ⟧T ((((((((pt₀ , a₂) , â₂) , b₂) , b̂₂) , c₂) , ĉ₂) , g₂) , ĝ₂)} {B = ⟦ (Π Af (Πo (Π Ah B))) [ 𝒞p (Γ ▷o ▷o ▷o ▷ Ag) ]T [ ρ (PBl Ag (PBo (PBo (PBo b)))) ]T ⟧T ((((((((P₀ , a₁) , â₁) , b₁) , b̂₁) , c₁) , ĉ₁) , g₁) , ĝ₁)} (castF eWc F₁ a₂ b₂ c₂ g₂) (⟦ (fnL (PBo (PBo (PBo b))) Ag (Π Af (Πo (Π Ah B))) (fnO (PBo (PBo b)) (Π Ag (Π Af (Πo (Π Ah B)))) (fnO (PBo b) (Πo (Π Ag (Π Af (Πo (Π Ah B))))) (fnO b (Πo (Πo (Π Ag (Π Af (Πo (Π Ah B)))))) f)))) ⟧t ((((((((P₀ , a₁) , â₁) , b₁) , b̂₁) , c₁) , ĉ₁) , g₁) , ĝ₁))
                F4 = M4.eF' g₂ g₁ eg ĝ₂ ĝ₁
                V4 : BoxT (𝒞T (Π Af (Πo (Π Ah B)))) (((((((((pt₀ , a₂) , â₂) , b₂) , b̂₂) , c₂) , ĉ₂) , g₂) , ĝ₂) , (castF eWc F₁ a₂ b₂ c₂ g₂))
                V4 = M4.vnext g₂ ĝ₂
                G4 : BoxT T4 ((((((((P₀ , a₁) , â₁) , b₁) , b̂₁) , c₁) , ĉ₁) , g₁) , ĝ₁)
                G4 = M4.Gnext g₁ ĝ₁
                A4 : V4 ≅ᶠ G4
                A4 = M4.app g₂ g₁ eg ĝ₂ ĝ₁ eĝ
                Vβ4 : V4 ≡ᶠ M4.vnext g₂ ĝ₂
                Vβ4 = reflᶠ
                Gβ4 : G4 ≡ᶠ M4.Gnext g₁ ĝ₁
                Gβ4 = reflᶠ

              ev4 : _
              ev4 = trᶠ (apᶠ (unbox (𝒞T (Π Af (Πo (Π Ah B)))) (((((((((pt₀ , a₂) , â₂) , b₂) , b̂₂) , c₂) , ĉ₂) , g₂) , ĝ₂) , (castF eWc F₁ a₂ b₂ c₂ g₂))) Vβ4) (M4.vβ g₂ ĝ₂)
              eg4 : _
              eg4 = trᶠ (apᶠ (λ x → castT {A = T4} {A' = ΠPBlY Af (PBl Ag (PBo (PBo (PBo b)))) T5} reflˢ {P = ((((((((P₀ , a₁) , â₁) , b₁) , b̂₁) , c₁) , ĉ₁) , g₁) , ĝ₁)} (unbox T4 ((((((((P₀ , a₁) , â₁) , b₁) , b̂₁) , c₁) , ĉ₁) , g₁) , ĝ₁) x)) Gβ4)
                         (apᶠ (castT {A = T4} {A' = ΠPBlY Af (PBl Ag (PBo (PBo (PBo b)))) T5} reflˢ {P = ((((((((P₀ , a₁) , â₁) , b₁) , b̂₁) , c₁) , ĉ₁) , g₁) , ĝ₁)}) (M4.Gβ g₁ ĝ₁))

              module M5 = LL (PBl Ag (PBo (PBo (PBo b)))) Af (Πo (Π Ah B)) (fnL (PBo (PBo (PBo b))) Ag (Π Af (Πo (Π Ah B))) (fnO (PBo (PBo b)) (Π Ag (Π Af (Πo (Π Ah B)))) (fnO (PBo b) (Πo (Π Ag (Π Af (Πo (Π Ah B))))) (fnO b (Πo (Πo (Π Ag (Π Af (Πo (Π Ah B)))))) f)))) T5 R5 ((((((((P₀ , a₁) , â₁) , b₁) , b̂₁) , c₁) , ĉ₁) , g₁) , ĝ₁) E4 F4 V4 T4 reflˢ G4 A4

              module L5 (l₂ : ⟦ Af ⟧T (⟦ 𝒞p (Γ ▷o ▷o ▷o ▷ Ag) ⟧S ((((((((pt₀ , a₂) , â₂) , b₂) , b̂₂) , c₂) , ĉ₂) , g₂) , ĝ₂))) (l₁ : ⟦ Af [ σ (PBl Ag (PBo (PBo (PBo b)))) ]T [ p' (PBl Ag (PBo (PBo (PBo b)))) ]T ⟧T ((((((((P₀ , a₁) , â₁) , b₁) , b̂₁) , c₁) , ĉ₁) , g₁) , ĝ₁)) (el : l₂ ≅ᶠ l₁)
                        (l̂₂ : ⟦ 𝒞T Af ⟧T (((((((((pt₀ , a₂) , â₂) , b₂) , b̂₂) , c₂) , ĉ₂) , g₂) , ĝ₂) , l₂)) (l̂₁ : ⟦ 𝒞T Af [ ρ (PBl Ag (PBo (PBo (PBo b)))) ↑ ∘ (wk , coe ([]≈ (Nb (PBl Ag (PBo (PBo (PBo b)))) Af)) vz) ]T ⟧T (((((((((P₀ , a₁) , â₁) , b₁) , b̂₁) , c₁) , ĉ₁) , g₁) , ĝ₁) , l₁)) (el̂ : l̂₂ ≅ᶠ l̂₁) where
                opaque
                  E5 : ((((((((((pt₀ , a₂) , â₂) , b₂) , b̂₂) , c₂) , ĉ₂) , g₂) , ĝ₂) , l₂) , l̂₂) ≡ᶠ img (PBl Af (PBl Ag (PBo (PBo (PBo b))))) ((((((((((P₀ , a₁) , â₁) , b₁) , b̂₁) , c₁) , ĉ₁) , g₁) , ĝ₁) , l₁) , l̂₁)
                  E5 = M5.ept' l₂ l₁ el l̂₂ l̂₁ el̂
                  F5 : _≅ᶠ_ {A = ⟦ (Πo (Π Ah B)) [ 𝒞p (Γ ▷o ▷o ▷o ▷ Ag ▷ Af) ]T ⟧T ((((((((((pt₀ , a₂) , â₂) , b₂) , b̂₂) , c₂) , ĉ₂) , g₂) , ĝ₂) , l₂) , l̂₂)} {B = ⟦ (Πo (Π Ah B)) [ 𝒞p (Γ ▷o ▷o ▷o ▷ Ag ▷ Af) ]T [ ρ (PBl Af (PBl Ag (PBo (PBo (PBo b))))) ]T ⟧T ((((((((((P₀ , a₁) , â₁) , b₁) , b̂₁) , c₁) , ĉ₁) , g₁) , ĝ₁) , l₁) , l̂₁)} (castF eWc F₁ a₂ b₂ c₂ g₂ l₂) (⟦ (fnL (PBl Ag (PBo (PBo (PBo b)))) Af (Πo (Π Ah B)) (fnL (PBo (PBo (PBo b))) Ag (Π Af (Πo (Π Ah B))) (fnO (PBo (PBo b)) (Π Ag (Π Af (Πo (Π Ah B)))) (fnO (PBo b) (Πo (Π Ag (Π Af (Πo (Π Ah B))))) (fnO b (Πo (Πo (Π Ag (Π Af (Πo (Π Ah B)))))) f))))) ⟧t ((((((((((P₀ , a₁) , â₁) , b₁) , b̂₁) , c₁) , ĉ₁) , g₁) , ĝ₁) , l₁) , l̂₁))
                  F5 = M5.eF' l₂ l₁ el l̂₂ l̂₁
                  V5 : BoxT (𝒞T (Πo (Π Ah B))) (((((((((((pt₀ , a₂) , â₂) , b₂) , b̂₂) , c₂) , ĉ₂) , g₂) , ĝ₂) , l₂) , l̂₂) , (castF eWc F₁ a₂ b₂ c₂ g₂ l₂))
                  V5 = M5.vnext l₂ l̂₂
                  G5 : BoxT T5 ((((((((((P₀ , a₁) , â₁) , b₁) , b̂₁) , c₁) , ĉ₁) , g₁) , ĝ₁) , l₁) , l̂₁)
                  G5 = M5.Gnext l₁ l̂₁
                  A5 : V5 ≅ᶠ G5
                  A5 = M5.app l₂ l₁ el l̂₂ l̂₁ el̂
                  Vβ5 : V5 ≡ᶠ M5.vnext l₂ l̂₂
                  Vβ5 = reflᶠ
                  Gβ5 : G5 ≡ᶠ M5.Gnext l₁ l̂₁
                  Gβ5 = reflᶠ

                ev5 : _
                ev5 = trᶠ (apᶠ (unbox (𝒞T (Πo (Π Ah B))) (((((((((((pt₀ , a₂) , â₂) , b₂) , b̂₂) , c₂) , ĉ₂) , g₂) , ĝ₂) , l₂) , l̂₂) , (castF eWc F₁ a₂ b₂ c₂ g₂ l₂))) Vβ5) (M5.vβ l₂ l̂₂)
                eg5 : _
                eg5 = trᶠ (apᶠ (λ x → castT {A = T5} {A' = ΠPBo (PBl Af (PBl Ag (PBo (PBo (PBo b))))) T6} reflˢ {P = ((((((((((P₀ , a₁) , â₁) , b₁) , b̂₁) , c₁) , ĉ₁) , g₁) , ĝ₁) , l₁) , l̂₁)} (unbox T5 ((((((((((P₀ , a₁) , â₁) , b₁) , b̂₁) , c₁) , ĉ₁) , g₁) , ĝ₁) , l₁) , l̂₁) x)) Gβ5)
                           (apᶠ (castT {A = T5} {A' = ΠPBo (PBl Af (PBl Ag (PBo (PBo (PBo b))))) T6} reflˢ {P = ((((((((((P₀ , a₁) , â₁) , b₁) , b̂₁) , c₁) , ĉ₁) , g₁) , ĝ₁) , l₁) , l̂₁)}) (M5.Gβ l₁ l̂₁))

                module M6 = LO (PBl Af (PBl Ag (PBo (PBo (PBo b))))) (Π Ah B) (fnL (PBl Ag (PBo (PBo (PBo b)))) Af (Πo (Π Ah B)) (fnL (PBo (PBo (PBo b))) Ag (Π Af (Πo (Π Ah B))) (fnO (PBo (PBo b)) (Π Ag (Π Af (Πo (Π Ah B)))) (fnO (PBo b) (Πo (Π Ag (Π Af (Πo (Π Ah B))))) (fnO b (Πo (Πo (Π Ag (Π Af (Πo (Π Ah B)))))) f))))) T6 R6 ((((((((((P₀ , a₁) , â₁) , b₁) , b̂₁) , c₁) , ĉ₁) , g₁) , ĝ₁) , l₁) , l̂₁) E5 F5 V5 T5 reflˢ G5 A5

                module L6 (x₂ x₁ : Ob) (ex : x₂ ≡ᶠ x₁) (x̂₂ : H (⟦ 𝒞y (Γ ▷o ▷o ▷o ▷ Ag ▷ Af) ⟧o ((((((((((pt₀ , a₂) , â₂) , b₂) , b̂₂) , c₂) , ĉ₂) , g₂) , ĝ₂) , l₂) , l̂₂)) x₂) (x̂₁ : H (⟦ y' (PBl Af (PBl Ag (PBo (PBo (PBo b))))) ⟧o ((((((((((P₀ , a₁) , â₁) , b₁) , b̂₁) , c₁) , ĉ₁) , g₁) , ĝ₁) , l₁) , l̂₁)) x₁) (ex̂ : x̂₂ ≅ᶠ x̂₁) where
                  opaque
                    E6 : ((((((((((((pt₀ , a₂) , â₂) , b₂) , b̂₂) , c₂) , ĉ₂) , g₂) , ĝ₂) , l₂) , l̂₂) , x₂) , x̂₂) ≡ᶠ img (PBo (PBl Af (PBl Ag (PBo (PBo (PBo b)))))) ((((((((((((P₀ , a₁) , â₁) , b₁) , b̂₁) , c₁) , ĉ₁) , g₁) , ĝ₁) , l₁) , l̂₁) , x₁) , x̂₁)
                    E6 = M6.ept' x₂ x₁ ex x̂₂ x̂₁ ex̂
                    F6 : _≅ᶠ_ {A = ⟦ (Π Ah B) [ 𝒞p (Γ ▷o ▷o ▷o ▷ Ag ▷ Af ▷o) ]T ⟧T ((((((((((((pt₀ , a₂) , â₂) , b₂) , b̂₂) , c₂) , ĉ₂) , g₂) , ĝ₂) , l₂) , l̂₂) , x₂) , x̂₂)} {B = ⟦ (Π Ah B) [ 𝒞p (Γ ▷o ▷o ▷o ▷ Ag ▷ Af ▷o) ]T [ ρ (PBo (PBl Af (PBl Ag (PBo (PBo (PBo b)))))) ]T ⟧T ((((((((((((P₀ , a₁) , â₁) , b₁) , b̂₁) , c₁) , ĉ₁) , g₁) , ĝ₁) , l₁) , l̂₁) , x₁) , x̂₁)} (castF eWc F₁ a₂ b₂ c₂ g₂ l₂ x₂) (⟦ (fnO (PBl Af (PBl Ag (PBo (PBo (PBo b))))) (Π Ah B) (fnL (PBl Ag (PBo (PBo (PBo b)))) Af (Πo (Π Ah B)) (fnL (PBo (PBo (PBo b))) Ag (Π Af (Πo (Π Ah B))) (fnO (PBo (PBo b)) (Π Ag (Π Af (Πo (Π Ah B)))) (fnO (PBo b) (Πo (Π Ag (Π Af (Πo (Π Ah B))))) (fnO b (Πo (Πo (Π Ag (Π Af (Πo (Π Ah B)))))) f)))))) ⟧t ((((((((((((P₀ , a₁) , â₁) , b₁) , b̂₁) , c₁) , ĉ₁) , g₁) , ĝ₁) , l₁) , l̂₁) , x₁) , x̂₁))
                    F6 = M6.eF' x₂ x₁ ex x̂₂ x̂₁
                    V6 : BoxT (𝒞T (Π Ah B)) (((((((((((((pt₀ , a₂) , â₂) , b₂) , b̂₂) , c₂) , ĉ₂) , g₂) , ĝ₂) , l₂) , l̂₂) , x₂) , x̂₂) , (castF eWc F₁ a₂ b₂ c₂ g₂ l₂ x₂))
                    V6 = M6.vnext x₂ x̂₂
                    G6 : BoxT T6 ((((((((((((P₀ , a₁) , â₁) , b₁) , b̂₁) , c₁) , ĉ₁) , g₁) , ĝ₁) , l₁) , l̂₁) , x₁) , x̂₁)
                    G6 = M6.Gnext x₁ x̂₁
                    A6 : V6 ≅ᶠ G6
                    A6 = M6.app x₂ x₁ ex x̂₂ x̂₁ ex̂
                    Vβ6 : V6 ≡ᶠ M6.vnext x₂ x̂₂
                    Vβ6 = reflᶠ
                    Gβ6 : G6 ≡ᶠ M6.Gnext x₁ x̂₁
                    Gβ6 = reflᶠ

                  ev6 : _
                  ev6 = trᶠ (apᶠ (unbox (𝒞T (Π Ah B)) (((((((((((((pt₀ , a₂) , â₂) , b₂) , b̂₂) , c₂) , ĉ₂) , g₂) , ĝ₂) , l₂) , l̂₂) , x₂) , x̂₂) , (castF eWc F₁ a₂ b₂ c₂ g₂ l₂ x₂))) Vβ6) (M6.vβ x₂ x̂₂)
                  eg6 : _
                  eg6 = trᶠ (apᶠ (λ x → castT {A = T6} {A' = ΠPBlY Ah (PBo (PBl Af (PBl Ag (PBo (PBo (PBo b)))))) X'} reflˢ {P = ((((((((((((P₀ , a₁) , â₁) , b₁) , b̂₁) , c₁) , ĉ₁) , g₁) , ĝ₁) , l₁) , l̂₁) , x₁) , x̂₁)} (unbox T6 ((((((((((((P₀ , a₁) , â₁) , b₁) , b̂₁) , c₁) , ĉ₁) , g₁) , ĝ₁) , l₁) , l̂₁) , x₁) , x̂₁) x)) Gβ6)
                             (apᶠ (castT {A = T6} {A' = ΠPBlY Ah (PBo (PBl Af (PBl Ag (PBo (PBo (PBo b)))))) X'} reflˢ {P = ((((((((((((P₀ , a₁) , â₁) , b₁) , b̂₁) , c₁) , ĉ₁) , g₁) , ĝ₁) , l₁) , l̂₁) , x₁) , x̂₁)}) (M6.Gβ x₁ x̂₁))

                  module M7 = LL (PBo (PBl Af (PBl Ag (PBo (PBo (PBo b)))))) Ah B (fnO (PBl Af (PBl Ag (PBo (PBo (PBo b))))) (Π Ah B) (fnL (PBl Ag (PBo (PBo (PBo b)))) Af (Πo (Π Ah B)) (fnL (PBo (PBo (PBo b))) Ag (Π Af (Πo (Π Ah B))) (fnO (PBo (PBo b)) (Π Ag (Π Af (Πo (Π Ah B)))) (fnO (PBo b) (Πo (Π Ag (Π Af (Πo (Π Ah B))))) (fnO b (Πo (Πo (Π Ag (Π Af (Πo (Π Ah B)))))) f)))))) X' R7 ((((((((((((P₀ , a₁) , â₁) , b₁) , b̂₁) , c₁) , ĉ₁) , g₁) , ĝ₁) , l₁) , l̂₁) , x₁) , x̂₁) E6 F6 V6 T6 reflˢ G6 A6

                  module L7 (h₂ : ⟦ Ah ⟧T (⟦ 𝒞p (Γ ▷o ▷o ▷o ▷ Ag ▷ Af ▷o) ⟧S ((((((((((((pt₀ , a₂) , â₂) , b₂) , b̂₂) , c₂) , ĉ₂) , g₂) , ĝ₂) , l₂) , l̂₂) , x₂) , x̂₂))) (h₁ : ⟦ Ah [ σ (PBo (PBl Af (PBl Ag (PBo (PBo (PBo b)))))) ]T [ p' (PBo (PBl Af (PBl Ag (PBo (PBo (PBo b)))))) ]T ⟧T ((((((((((((P₀ , a₁) , â₁) , b₁) , b̂₁) , c₁) , ĉ₁) , g₁) , ĝ₁) , l₁) , l̂₁) , x₁) , x̂₁)) (eh : h₂ ≅ᶠ h₁)
                            (ĥ₂ : ⟦ 𝒞T Ah ⟧T (((((((((((((pt₀ , a₂) , â₂) , b₂) , b̂₂) , c₂) , ĉ₂) , g₂) , ĝ₂) , l₂) , l̂₂) , x₂) , x̂₂) , h₂)) (ĥ₁ : ⟦ 𝒞T Ah [ ρ (PBo (PBl Af (PBl Ag (PBo (PBo (PBo b)))))) ↑ ∘ (wk , coe ([]≈ (Nb (PBo (PBl Af (PBl Ag (PBo (PBo (PBo b)))))) Ah)) vz) ]T ⟧T (((((((((((((P₀ , a₁) , â₁) , b₁) , b̂₁) , c₁) , ĉ₁) , g₁) , ĝ₁) , l₁) , l̂₁) , x₁) , x̂₁) , h₁)) (eĥ : ĥ₂ ≅ᶠ ĥ₁) where
                    opaque
                      V7 : BoxT (𝒞T B) (((((((((((((((pt₀ , a₂) , â₂) , b₂) , b̂₂) , c₂) , ĉ₂) , g₂) , ĝ₂) , l₂) , l̂₂) , x₂) , x̂₂) , h₂) , ĥ₂) , (castF eWc F₁ a₂ b₂ c₂ g₂ l₂ x₂ h₂))
                      V7 = M7.vnext h₂ ĥ₂
                      G7 : BoxT X' ((((((((((((((P₀ , a₁) , â₁) , b₁) , b̂₁) , c₁) , ĉ₁) , g₁) , ĝ₁) , l₁) , l̂₁) , x₁) , x̂₁) , h₁) , ĥ₁)
                      G7 = M7.Gnext h₁ ĥ₁
                      A7 : V7 ≅ᶠ G7
                      A7 = M7.app h₂ h₁ eh ĥ₂ ĥ₁ eĥ
                      Vβ7 : V7 ≡ᶠ M7.vnext h₂ ĥ₂
                      Vβ7 = reflᶠ
                      Gβ7 : G7 ≡ᶠ M7.Gnext h₁ ĥ₁
                      Gβ7 = reflᶠ

                    ev7 : _
                    ev7 = trᶠ (apᶠ (unbox (𝒞T B) (((((((((((((((pt₀ , a₂) , â₂) , b₂) , b̂₂) , c₂) , ĉ₂) , g₂) , ĝ₂) , l₂) , l̂₂) , x₂) , x̂₂) , h₂) , ĥ₂) , (castF eWc F₁ a₂ b₂ c₂ g₂ l₂ x₂ h₂))) Vβ7) (M7.vβ h₂ ĥ₂)
                    eg7 : _
                    eg7 = trᶠ (apᶠ (unbox X' ((((((((((((((P₀ , a₁) , â₁) , b₁) , b̂₁) , c₁) , ĉ₁) , g₁) , ĝ₁) , l₁) , l̂₁) , x₁) , x̂₁) , h₁) , ĥ₁)) Gβ7) (M7.Gβ h₁ ĥ₁)

                    -- The translated side: V7 is the cast translated function
                    -- applied to the translated word.
                    tv : _
                    tv = ≅ᶠ-tr (≅ᶠ-sym (unbox≅ (𝒞T B) (((((((((((((((pt₀ , a₂) , â₂) , b₂) , b̂₂) , c₂) , ĉ₂) , g₂) , ĝ₂) , l₂) , l̂₂) , x₂) , x̂₂) , h₂) , ĥ₂) , (castF eWc F₁ a₂ b₂ c₂ g₂ l₂ x₂ h₂)) V7)) (≡→≅ᶠ (trᶠ ev7 (trᶠ (apᶠ (λ F → F h₂ ĥ₂) ev6) (trᶠ (apᶠ (λ F → F x₂ x̂₂ h₂ ĥ₂) ev5) (trᶠ (apᶠ (λ F → F l₂ l̂₂ x₂ x̂₂ h₂ ĥ₂) ev4) (trᶠ (apᶠ (λ F → F g₂ ĝ₂ l₂ l̂₂ x₂ x̂₂ h₂ ĥ₂) ev3) (trᶠ (apᶠ (λ F → F c₂ ĉ₂ g₂ ĝ₂ l₂ l̂₂ x₂ x̂₂ h₂ ĥ₂) ev2) (trᶠ (apᶠ (λ F → F b₂ b̂₂ c₂ ĉ₂ g₂ ĝ₂ l₂ l̂₂ x₂ x̂₂ h₂ ĥ₂) ev1) (apᶠ (λ F → F a₂ â₂ b₂ b̂₂ c₂ ĉ₂ g₂ ĝ₂ l₂ l̂₂ x₂ x̂₂ h₂ ĥ₂) (unboxbox (𝒞T (Πo (Πo (Πo (Π Ag (Π Af (Πo (Π Ah B)))))))) (pt₀ , castF eWc F₁) (castv eWc v)))))))))))

                    -- The telescope side: G7 is the cast telescope function
                    -- applied to the telescope's point, each equation applied
                    -- through the remaining layers at the folded contexts
                    -- (apGO, apGL).
                    gs6 : _
                    gs6 = (apGL (PBo (PBl Af (PBl Ag (PBo (PBo (PBo b)))))) Ah X' ((((((((((((P₀ , a₁) , â₁) , b₁) , b̂₁) , c₁) , ĉ₁) , g₁) , ĝ₁) , l₁) , l̂₁) , x₁) , x̂₁) eg6 h₁ ĥ₁)
                    gs5 : _
                    gs5 = (apGL (PBo (PBl Af (PBl Ag (PBo (PBo (PBo b)))))) Ah X' ((((((((((((P₀ , a₁) , â₁) , b₁) , b̂₁) , c₁) , ĉ₁) , g₁) , ĝ₁) , l₁) , l̂₁) , x₁) , x̂₁) (apGO (PBl Af (PBl Ag (PBo (PBo (PBo b))))) T6 ((((((((((P₀ , a₁) , â₁) , b₁) , b̂₁) , c₁) , ĉ₁) , g₁) , ĝ₁) , l₁) , l̂₁) eg5 x₁ x̂₁) h₁ ĥ₁)
                    gs4 : _
                    gs4 = (apGL (PBo (PBl Af (PBl Ag (PBo (PBo (PBo b)))))) Ah X' ((((((((((((P₀ , a₁) , â₁) , b₁) , b̂₁) , c₁) , ĉ₁) , g₁) , ĝ₁) , l₁) , l̂₁) , x₁) , x̂₁) (apGO (PBl Af (PBl Ag (PBo (PBo (PBo b))))) T6 ((((((((((P₀ , a₁) , â₁) , b₁) , b̂₁) , c₁) , ĉ₁) , g₁) , ĝ₁) , l₁) , l̂₁) (apGL (PBl Ag (PBo (PBo (PBo b)))) Af T5 ((((((((P₀ , a₁) , â₁) , b₁) , b̂₁) , c₁) , ĉ₁) , g₁) , ĝ₁) eg4 l₁ l̂₁) x₁ x̂₁) h₁ ĥ₁)
                    gs3 : _
                    gs3 = (apGL (PBo (PBl Af (PBl Ag (PBo (PBo (PBo b)))))) Ah X' ((((((((((((P₀ , a₁) , â₁) , b₁) , b̂₁) , c₁) , ĉ₁) , g₁) , ĝ₁) , l₁) , l̂₁) , x₁) , x̂₁) (apGO (PBl Af (PBl Ag (PBo (PBo (PBo b))))) T6 ((((((((((P₀ , a₁) , â₁) , b₁) , b̂₁) , c₁) , ĉ₁) , g₁) , ĝ₁) , l₁) , l̂₁) (apGL (PBl Ag (PBo (PBo (PBo b)))) Af T5 ((((((((P₀ , a₁) , â₁) , b₁) , b̂₁) , c₁) , ĉ₁) , g₁) , ĝ₁) (apGL (PBo (PBo (PBo b))) Ag T4 ((((((P₀ , a₁) , â₁) , b₁) , b̂₁) , c₁) , ĉ₁) eg3 g₁ ĝ₁) l₁ l̂₁) x₁ x̂₁) h₁ ĥ₁)
                    gs2 : _
                    gs2 = (apGL (PBo (PBl Af (PBl Ag (PBo (PBo (PBo b)))))) Ah X' ((((((((((((P₀ , a₁) , â₁) , b₁) , b̂₁) , c₁) , ĉ₁) , g₁) , ĝ₁) , l₁) , l̂₁) , x₁) , x̂₁) (apGO (PBl Af (PBl Ag (PBo (PBo (PBo b))))) T6 ((((((((((P₀ , a₁) , â₁) , b₁) , b̂₁) , c₁) , ĉ₁) , g₁) , ĝ₁) , l₁) , l̂₁) (apGL (PBl Ag (PBo (PBo (PBo b)))) Af T5 ((((((((P₀ , a₁) , â₁) , b₁) , b̂₁) , c₁) , ĉ₁) , g₁) , ĝ₁) (apGL (PBo (PBo (PBo b))) Ag T4 ((((((P₀ , a₁) , â₁) , b₁) , b̂₁) , c₁) , ĉ₁) (apGO (PBo (PBo b)) T3 ((((P₀ , a₁) , â₁) , b₁) , b̂₁) eg2 c₁ ĉ₁) g₁ ĝ₁) l₁ l̂₁) x₁ x̂₁) h₁ ĥ₁)
                    gs1 : _
                    gs1 = (apGL (PBo (PBl Af (PBl Ag (PBo (PBo (PBo b)))))) Ah X' ((((((((((((P₀ , a₁) , â₁) , b₁) , b̂₁) , c₁) , ĉ₁) , g₁) , ĝ₁) , l₁) , l̂₁) , x₁) , x̂₁) (apGO (PBl Af (PBl Ag (PBo (PBo (PBo b))))) T6 ((((((((((P₀ , a₁) , â₁) , b₁) , b̂₁) , c₁) , ĉ₁) , g₁) , ĝ₁) , l₁) , l̂₁) (apGL (PBl Ag (PBo (PBo (PBo b)))) Af T5 ((((((((P₀ , a₁) , â₁) , b₁) , b̂₁) , c₁) , ĉ₁) , g₁) , ĝ₁) (apGL (PBo (PBo (PBo b))) Ag T4 ((((((P₀ , a₁) , â₁) , b₁) , b̂₁) , c₁) , ĉ₁) (apGO (PBo (PBo b)) T3 ((((P₀ , a₁) , â₁) , b₁) , b̂₁) (apGO (PBo b) T2 ((P₀ , a₁) , â₁) eg1 b₁ b̂₁) c₁ ĉ₁) g₁ ĝ₁) l₁ l̂₁) x₁ x̂₁) h₁ ĥ₁)
                    gs0 : _
                    gs0 = (apGL (PBo (PBl Af (PBl Ag (PBo (PBo (PBo b)))))) Ah X' ((((((((((((P₀ , a₁) , â₁) , b₁) , b̂₁) , c₁) , ĉ₁) , g₁) , ĝ₁) , l₁) , l̂₁) , x₁) , x̂₁) (apGO (PBl Af (PBl Ag (PBo (PBo (PBo b))))) T6 ((((((((((P₀ , a₁) , â₁) , b₁) , b̂₁) , c₁) , ĉ₁) , g₁) , ĝ₁) , l₁) , l̂₁) (apGL (PBl Ag (PBo (PBo (PBo b)))) Af T5 ((((((((P₀ , a₁) , â₁) , b₁) , b̂₁) , c₁) , ĉ₁) , g₁) , ĝ₁) (apGL (PBo (PBo (PBo b))) Ag T4 ((((((P₀ , a₁) , â₁) , b₁) , b̂₁) , c₁) , ĉ₁) (apGO (PBo (PBo b)) T3 ((((P₀ , a₁) , â₁) , b₁) , b̂₁) (apGO (PBo b) T2 ((P₀ , a₁) , â₁) (apGO b T1 P₀ (apᶠ (castT eG {P = P₀}) (unboxbox (ΠPBW (suc zero) b X) P₀ G)) a₁ â₁) b₁ b̂₁) c₁ ĉ₁) g₁ ĝ₁) l₁ l̂₁) x₁ x̂₁) h₁ ĥ₁)
                    tg : _
                    tg = ≅ᶠ-tr (≅ᶠ-sym (unbox≅ X' ((((((((((((((P₀ , a₁) , â₁) , b₁) , b̂₁) , c₁) , ĉ₁) , g₁) , ĝ₁) , l₁) , l̂₁) , x₁) , x̂₁) , h₁) , ĥ₁) G7)) (≡→≅ᶠ (trᶠ eg7 (trᶠ gs6 (trᶠ gs5 (trᶠ gs4 (trᶠ gs3 (trᶠ gs2 (trᶠ gs1 gs0))))))))

                    result : _
                    result = ≅ᶠ-tr (≅ᶠ-sym tv) (≅ᶠ-tr A7 tg)

                    -- The translated point is the image of the telescope's.
                    imgP7 : _
                    imgP7 = M7.ept' h₂ h₁ eh ĥ₂ ĥ₁ eĥ

                    -- Where G is λ over the telescope (opaque), its value at the
                    -- telescope's point is the body's (boxed).
                    module Lam (t : Tm (Y (PBl Ah (PBo (PBl Af (PBl Ag (PBo (PBo (PBo b)))))))) X')
                               (eGt : G ≡ᶠ evt (lamPB (suc zero) b t) P₀) where

                      gsL : _
                      gsL = (apGL (PBo (PBl Af (PBl Ag (PBo (PBo (PBo b)))))) Ah X' ((((((((((((P₀ , a₁) , â₁) , b₁) , b̂₁) , c₁) , ĉ₁) , g₁) , ĝ₁) , l₁) , l̂₁) , x₁) , x̂₁) (apGO (PBl Af (PBl Ag (PBo (PBo (PBo b))))) T6 ((((((((((P₀ , a₁) , â₁) , b₁) , b̂₁) , c₁) , ĉ₁) , g₁) , ĝ₁) , l₁) , l̂₁) (apGL (PBl Ag (PBo (PBo (PBo b)))) Af T5 ((((((((P₀ , a₁) , â₁) , b₁) , b̂₁) , c₁) , ĉ₁) , g₁) , ĝ₁) (apGL (PBo (PBo (PBo b))) Ag T4 ((((((P₀ , a₁) , â₁) , b₁) , b̂₁) , c₁) , ĉ₁) (apGO (PBo (PBo b)) T3 ((((P₀ , a₁) , â₁) , b₁) , b̂₁) (apGO (PBo b) T2 ((P₀ , a₁) , â₁) (apGO b T1 P₀ (apᶠ (castT eG {P = P₀}) (trᶠ eGt (evtβ (lamPB (suc zero) b t) P₀))) a₁ â₁) b₁ b̂₁) c₁ ĉ₁) g₁ ĝ₁) l₁ l̂₁) x₁ x̂₁) h₁ ĥ₁)

                      lgl : _
                      lgl = lamGL (PBo (PBl Af (PBl Ag (PBo (PBo (PBo b)))))) Ah X' ((((((((((((P₀ , a₁) , â₁) , b₁) , b̂₁) , c₁) , ĉ₁) , g₁) , ĝ₁) , l₁) , l̂₁) , x₁) , x̂₁) t h₁ ĥ₁

                      lamβ : _
                      lamβ = ≅ᶠ-tr (≡→≅ᶠ (trᶠ gsL lgl)) (≅ᶠ-sym (evT≅ t ((((((((((((((P₀ , a₁) , â₁) , b₁) , b̂₁) , c₁) , ĉ₁) , g₁) , ĝ₁) , l₁) , l̂₁) , x₁) , x̂₁) , h₁) , ĥ₁)))

                      resultL : _
                      resultL = ≅ᶠ-tr result lamβ

                      -- The same, stated small and opaque: an instance then
                      -- carries this type, not the inferred one assembled
                      -- from the chain.
                      opaque
                        resultLO : castv eWc v a₂ â₂ b₂ b̂₂ c₂ ĉ₂ g₂ ĝ₂ l₂ l̂₂ x₂ x̂₂ h₂ ĥ₂ ≅ᶠ evT t ((((((((((((((P₀ , a₁) , â₁) , b₁) , b̂₁) , c₁) , ĉ₁) , g₁) , ĝ₁) , l₁) , l̂₁) , x₁) , x̂₁) , h₁) , ĥ₁)
                        resultLO = resultL

  ----------------------------------------------------------------------
  -- The chain at the translated word with refl lifts (a, b', c, x, the
  -- letters g, f', h, and the first world x̂), at a word of length one.
  -- The telescope's worlds are named; its letters and lifts are left to
  -- unification from the equations relating them (written out, a letter's
  -- coercion is spelled through the layer's copy where the types mention
  -- the original).  Outside JC1, and its names applied in full: a module
  -- application of the chain at an instance copies every definition in
  -- it, whose inferred types contain the letters' expanded solutions, and
  -- exhausts 12 GB.  Exported in one opaque block with
  -- small stated types: the telescope's point (P7R), its image (rimg),
  -- and part (i) through λ over the telescope (rres).  Use the exports
  -- applied in full, not through a module application of ChainR.
  module ChainR {Γ : Con} (B : Ty (Γ ▷W suc zero)) (b : PB Γ) (f : Tm (Y b) (ΠW (suc zero) B [ 𝒞p Γ ]T [ ρ b ]T))
                (P₀ : ⟦ Y b ⟧C) {pt₀ : ⟦ 𝒞C Γ ⟧C} (ept₀ : pt₀ ≡ᶠ img b P₀)
                {F₁ : ⟦ ΠW (suc zero) B [ 𝒞p Γ ]T ⟧T pt₀} (eF₁ : F₁ ≅ᶠ ⟦ f ⟧t P₀)
                (v : ⟦ 𝒞T (ΠW (suc zero) B) ⟧T (pt₀ , F₁)) (G : ⟦ ΠPBW (suc zero) b (JC1.X B b f) ⟧T P₀) (vG : v ≅ᶠ G)
                (a b' c x : Ob) (g : H b' c) (f' : H a b') (h : H x a) (x̂ : H (⟦ 𝒞y Γ ⟧o pt₀) x) where
    A1 : _
    A1 = JC1.Chain.M1.cô B b f P₀ ept₀ eF₁ v G vG a (m _ _ _ h x̂)
    E1 : _
    E1 = JC1.Chain.M1.ecô B b f P₀ ept₀ eF₁ v G vG a (m _ _ _ h x̂)
    A2 : _
    A2 = JC1.Chain.L1.M2.cô B b f P₀ ept₀ eF₁ v G vG a a reflᶠ (m _ _ _ h x̂) A1 E1 b' (m _ _ _ f' (m _ _ _ h x̂))
    E2 : _
    E2 = JC1.Chain.L1.M2.ecô B b f P₀ ept₀ eF₁ v G vG a a reflᶠ (m _ _ _ h x̂) A1 E1 b' (m _ _ _ f' (m _ _ _ h x̂))
    A3 : _
    A3 = JC1.Chain.L1.L2.M3.cô B b f P₀ ept₀ eF₁ v G vG a a reflᶠ (m _ _ _ h x̂) A1 E1 b' b' reflᶠ (m _ _ _ f' (m _ _ _ h x̂)) A2 E2 c (m _ _ _ g (m _ _ _ f' (m _ _ _ h x̂)))
    E3 : _
    E3 = JC1.Chain.L1.L2.M3.ecô B b f P₀ ept₀ eF₁ v G vG a a reflᶠ (m _ _ _ h x̂) A1 E1 b' b' reflᶠ (m _ _ _ f' (m _ _ _ h x̂)) A2 E2 c (m _ _ _ g (m _ _ _ f' (m _ _ _ h x̂)))
    EG4 : _
    EG4 = JC1.Chain.L1.L2.L3.M4.eca B b f P₀ ept₀ eF₁ v G vG a a reflᶠ (m _ _ _ h x̂) A1 E1 b' b' reflᶠ (m _ _ _ f' (m _ _ _ h x̂)) A2 E2 c c reflᶠ (m _ _ _ g (m _ _ _ f' (m _ _ _ h x̂))) A3 E3 g
    EĜ4 : _
    EĜ4 = JC1.Chain.L1.L2.L3.M4.ecâ B b f P₀ ept₀ eF₁ v G vG a a reflᶠ (m _ _ _ h x̂) A1 E1 b' b' reflᶠ (m _ _ _ f' (m _ _ _ h x̂)) A2 E2 c c reflᶠ (m _ _ _ g (m _ _ _ f' (m _ _ _ h x̂))) A3 E3 g refl
    EF5 : _
    EF5 = JC1.Chain.L1.L2.L3.L4.M5.eca B b f P₀ ept₀ eF₁ v G vG a a reflᶠ (m _ _ _ h x̂) A1 E1 b' b' reflᶠ (m _ _ _ f' (m _ _ _ h x̂)) A2 E2 c c reflᶠ (m _ _ _ g (m _ _ _ f' (m _ _ _ h x̂))) A3 E3 g _ EG4 refl _ EĜ4 f'
    EF̂5 : _
    EF̂5 = JC1.Chain.L1.L2.L3.L4.M5.ecâ B b f P₀ ept₀ eF₁ v G vG a a reflᶠ (m _ _ _ h x̂) A1 E1 b' b' reflᶠ (m _ _ _ f' (m _ _ _ h x̂)) A2 E2 c c reflᶠ (m _ _ _ g (m _ _ _ f' (m _ _ _ h x̂))) A3 E3 g _ EG4 refl _ EĜ4 f' refl
    X6 : _
    X6 = JC1.Chain.L1.L2.L3.L4.L5.M6.cô B b f P₀ ept₀ eF₁ v G vG a a reflᶠ (m _ _ _ h x̂) A1 E1 b' b' reflᶠ (m _ _ _ f' (m _ _ _ h x̂)) A2 E2 c c reflᶠ (m _ _ _ g (m _ _ _ f' (m _ _ _ h x̂))) A3 E3 g _ EG4 refl _ EĜ4 f' _ EF5 refl _ EF̂5 x x̂
    EX6 : _
    EX6 = JC1.Chain.L1.L2.L3.L4.L5.M6.ecô B b f P₀ ept₀ eF₁ v G vG a a reflᶠ (m _ _ _ h x̂) A1 E1 b' b' reflᶠ (m _ _ _ f' (m _ _ _ h x̂)) A2 E2 c c reflᶠ (m _ _ _ g (m _ _ _ f' (m _ _ _ h x̂))) A3 E3 g _ EG4 refl _ EĜ4 f' _ EF5 refl _ EF̂5 x x̂
    EH7 : _
    EH7 = JC1.Chain.L1.L2.L3.L4.L5.L6.M7.eca B b f P₀ ept₀ eF₁ v G vG a a reflᶠ (m _ _ _ h x̂) A1 E1 b' b' reflᶠ (m _ _ _ f' (m _ _ _ h x̂)) A2 E2 c c reflᶠ (m _ _ _ g (m _ _ _ f' (m _ _ _ h x̂))) A3 E3 g _ EG4 refl _ EĜ4 f' _ EF5 refl _ EF̂5 x x reflᶠ x̂ X6 EX6 h
    EĤ7 : _
    EĤ7 = JC1.Chain.L1.L2.L3.L4.L5.L6.M7.ecâ B b f P₀ ept₀ eF₁ v G vG a a reflᶠ (m _ _ _ h x̂) A1 E1 b' b' reflᶠ (m _ _ _ f' (m _ _ _ h x̂)) A2 E2 c c reflᶠ (m _ _ _ g (m _ _ _ f' (m _ _ _ h x̂))) A3 E3 g _ EG4 refl _ EĜ4 f' _ EF5 refl _ EF̂5 x x reflᶠ x̂ X6 EX6 h refl

    img7 : _
    img7 = JC1.Chain.L1.L2.L3.L4.L5.L6.L7.imgP7 B b f P₀ ept₀ eF₁ v G vG a a reflᶠ (m _ _ _ h x̂) A1 E1 b' b' reflᶠ (m _ _ _ f' (m _ _ _ h x̂)) A2 E2 c c reflᶠ (m _ _ _ g (m _ _ _ f' (m _ _ _ h x̂))) A3 E3 g _ EG4 refl _ EĜ4 f' _ EF5 refl _ EF̂5 x x reflᶠ x̂ X6 EX6 h _ EH7 refl _ EĤ7

    opaque
      P7R : ⟦ Y (PBl (JC1.Ah B b f) (PBo (PBl (JC1.Af B b f) (PBl (JC1.Ag B b f) (PBo (PBo (PBo b))))))) ⟧C
      P7R = imgPt img7

      rimg : ((((((((((((((pt₀ , a) , (m _ _ _ h x̂)) , b') , (m _ _ _ f' (m _ _ _ h x̂))) , c) , (m _ _ _ g (m _ _ _ f' (m _ _ _ h x̂)))) , g) , refl) , f') , refl) , x) , x̂) , h) , refl) ≡ᶠ img (PBl (JC1.Ah B b f) (PBo (PBl (JC1.Af B b f) (PBl (JC1.Ag B b f) (PBo (PBo (PBo b))))))) P7R
      rimg = img7

      rres : (t : Tm (Y (PBl (JC1.Ah B b f) (PBo (PBl (JC1.Af B b f) (PBl (JC1.Ag B b f) (PBo (PBo (PBo b)))))))) (JC1.X' B b f)) → G ≡ᶠ evt (lamPB (suc zero) b t) P₀
           → castv (JC1.eWc B b f) v a (m _ _ _ h x̂) b' (m _ _ _ f' (m _ _ _ h x̂)) c (m _ _ _ g (m _ _ _ f' (m _ _ _ h x̂))) g refl f' refl x x̂ h refl ≅ᶠ evT t P7R
      rres t eGt = JC1.Chain.L1.L2.L3.L4.L5.L6.L7.Lam.resultLO B b f P₀ ept₀ eF₁ v G vG a a reflᶠ (m _ _ _ h x̂) A1 E1 b' b' reflᶠ (m _ _ _ f' (m _ _ _ h x̂)) A2 E2 c c reflᶠ (m _ _ _ g (m _ _ _ f' (m _ _ _ h x̂))) A3 E3 g _ EG4 refl _ EĜ4 f' _ EF5 refl _ EF̂5 x x reflᶠ x̂ X6 EX6 h _ EH7 refl _ EĤ7 t eGt

      -- The point's components: its base, objects, and letters.
      P7R-base : fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst P7R))))))))))))) ≡ᶠ P₀
      P7R-base = reflᶠ
      P7R-a : snd (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst P7R))))))))))))) ≡ᶠ a
      P7R-a = reflᶠ
      P7R-b : snd (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst P7R))))))))))) ≡ᶠ b'
      P7R-b = reflᶠ
      P7R-c : snd (fst (fst (fst (fst (fst (fst (fst (fst (fst P7R))))))))) ≡ᶠ c
      P7R-c = reflᶠ
      P7R-x : snd (fst (fst (fst P7R))) ≡ᶠ x
      P7R-x = reflᶠ
      P7R-g : snd (fst (fst (fst (fst (fst (fst (fst P7R))))))) ≅ᶠ g
      P7R-g = ≅ᶠ-sym EG4
      P7R-f : snd (fst (fst (fst (fst (fst P7R))))) ≅ᶠ f'
      P7R-f = ≅ᶠ-sym EF5
      P7R-h : snd (fst P7R) ≅ᶠ h
      P7R-h = ≅ᶠ-sym EH7
