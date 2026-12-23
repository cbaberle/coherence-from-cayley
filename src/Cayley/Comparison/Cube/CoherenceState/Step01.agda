{-# OPTIONS --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- If κ is a composite of three paths, then κ′ and the compatibility N3
-- follow from how these paths project from one level to the level below.
--
-- The three pieces are the canonical end E, a path κC between horns, read by
-- L, and the given end Ξ: κ := E ∙ ap L κC ∙ Ξ.  The chains build κ in this
-- way, so that only the first-projection steps of the three pieces remain to
-- be proved.  Plain homotopy type theory.
--
--   N3gen       κ and κ′ as composites of the pieces and of their cell parts
--               (κOf, κ′Of), the reading one level up (L₊), and the
--               agreement of the composite one level up with the Σ-path of κ
--               and κ′, by J (N3core);
--   cellOf, cellη   a path between pairs, with its first projection known,
--               determines its second component, and is their Σ-path;
--   N3proj.N3fromProj   the condition N3 from the three pieces one level up
--               and their first-projection steps; κ′ is the composite of
--               their cell parts.
------------------------------------------------------------------------

module Cayley.Comparison.Cube.CoherenceState.Step01 where

open import Cayley.Foundations.Prelude

------------------------------------------------------------------------
-- (1) N3 by construction.

module N3gen {ℓ : Level}
  (Hc : Set ℓ) (H′ : Hc → Set ℓ)        -- the model's horns, cell horns over them
  (B : Set ℓ) (BA : B → Set ℓ)          -- FL₂'s lower data, cell lower data
  (L : Hc → B)                           -- the reading of horns
  (L′ : (h : Hc) → H′ h → BA (L h))     -- and of cell horns over them
  where

  -- the reading one level up (its level compatibility, as a definition)
  L₊ : Σ Hc H′ → Σ B BA
  L₊ u = L (fst u) , L′ (fst u) (snd u)

  κOf : {wc wg : B} {hc hg : Hc} → wc ≡ L hc → hc ≡ hg → L hg ≡ wg → wc ≡ wg
  κOf E κC Ξ = E ∙ ap L κC ∙ Ξ

  -- the composite of the pieces' cell parts
  κ′Of : {wc wg : B} {hc hg : Hc} {vc : BA wc} {vg : BA wg} {h′c : H′ hc} {h′g : H′ hg}
         (E : wc ≡ L hc) → tr BA E vc ≡ L′ hc h′c
       → (κC : hc ≡ hg) → tr H′ κC h′c ≡ h′g
       → (Ξ : L hg ≡ wg) → tr BA Ξ (L′ hg h′g) ≡ vg
       → tr BA (κOf E κC Ξ) vc ≡ vg
  κ′Of refl refl refl refl refl refl = refl

  -- the core: the composite one level up is the Σ-path of κ and κ′
  N3core : {wc wg : B} {hc hg : Hc} {vc : BA wc} {vg : BA wg} {h′c : H′ hc} {h′g : H′ hg}
           (E : wc ≡ L hc) (E′ : tr BA E vc ≡ L′ hc h′c)
           (κC : hc ≡ hg) (κ′C : tr H′ κC h′c ≡ h′g)
           (Ξ : L hg ≡ wg) (Ξ′ : tr BA Ξ (L′ hg h′g) ≡ vg)
         → Σ-path {B = BA} {u = wc , vc} {v = L hc , L′ hc h′c} E E′
           ∙ ap L₊ (Σ-path {B = H′} {u = hc , h′c} {v = hg , h′g} κC κ′C)
           ∙ Σ-path {B = BA} {u = L hg , L′ hg h′g} {v = wg , vg} Ξ Ξ′
         ≡ Σ-path {B = BA} {u = wc , vc} {v = wg , vg} (κOf E κC Ξ) (κ′Of E E′ κC κ′C Ξ Ξ′)
  N3core refl refl refl refl refl refl = refl

------------------------------------------------------------------------
-- (1′) The cell parts need no construction: a piece one level up with
-- its first-projection step determines its cell part (cellOf), and is
-- then the Σ-path (cellη).  So N3 and κ′ need only the pieces'
-- first-projection steps (and the reading's level compatibility, L₊),
-- provided each piece one level up exists in the transfers' frame.

cellOf : {A : Set ℓ} {P : A → Set ℓ'} {a b : A} {x : P a} {y : P b}
         (Q : _≡_ {A = Σ A P} (a , x) (b , y)) (p : a ≡ b) → ap fst Q ≡ p → tr P p x ≡ y
cellOf refl _ refl = refl

cellη : {A : Set ℓ} {P : A → Set ℓ'} {a b : A} {x : P a} {y : P b}
        (Q : _≡_ {A = Σ A P} (a , x) (b , y)) (p : a ≡ b) (s : ap fst Q ≡ p)
      → Q ≡ Σ-path {B = P} {u = a , x} {v = b , y} p (cellOf {P = P} Q p s)
cellη refl _ refl = refl

module N3proj {ℓ : Level}
  (Hc : Set ℓ) (H′ : Hc → Set ℓ) (B : Set ℓ) (BA : B → Set ℓ)
  (L : Hc → B) (L′ : (h : Hc) → H′ h → BA (L h)) where

  open N3gen Hc H′ B BA L L′

  -- N3 from the three pieces one level up (between the canonical and
  -- given pairs, after N1 and before N2) and their first-projection
  -- steps; κ′ is the composite of the pieces' cell parts.
  N3fromProj : {wc wg : B} {hc hg : Hc} {vc : BA wc} {vg : BA wg} {h′c : H′ hc} {h′g : H′ hg}
               {U₀ U₁ : Σ B BA} (N1 : U₀ ≡ (wc , vc)) (N2 : (wg , vg) ≡ U₁)
               (E : wc ≡ L hc) (κC : hc ≡ hg) (Ξ : L hg ≡ wg)
               (Ê : _≡_ {A = Σ B BA} (wc , vc) (L hc , L′ hc h′c)) (pE : ap fst Ê ≡ E)
               (κ̂ : _≡_ {A = Σ Hc H′} (hc , h′c) (hg , h′g)) (pC : ap fst κ̂ ≡ κC)
               (Ξ̂ : _≡_ {A = Σ B BA} (L hg , L′ hg h′g) (wg , vg)) (pΞ : ap fst Ξ̂ ≡ Ξ)
             → (N1 ∙ Ê) ∙ ap L₊ κ̂ ∙ (Ξ̂ ∙ N2)
             ≡ N1 ∙ (Σ-path {B = BA} {u = wc , vc} {v = wg , vg} (κOf E κC Ξ)
                       (κ′Of E (cellOf {P = BA} Ê E pE) κC (cellOf {P = H′} κ̂ κC pC) Ξ (cellOf {P = BA} Ξ̂ Ξ pΞ)) ∙ N2)
  N3fromProj refl refl E κC Ξ Ê pE κ̂ pC Ξ̂ pΞ =
      ap (λ q → q ∙ ap L₊ κ̂ ∙ (Ξ̂ ∙ refl)) (cellη {P = BA} Ê E pE)
    ∙ ap (λ q → Σ-path {B = BA} E (cellOf {P = BA} Ê E pE) ∙ ap L₊ q ∙ (Ξ̂ ∙ refl)) (cellη {P = H′} κ̂ κC pC)
    ∙ ap (λ q → Σ-path {B = BA} E (cellOf {P = BA} Ê E pE) ∙ ap L₊ (Σ-path {B = H′} κC (cellOf {P = H′} κ̂ κC pC)) ∙ q)
         (∙-unitʳ Ξ̂ ∙ cellη {P = BA} Ξ̂ Ξ pΞ)
    ∙ N3core E (cellOf {P = BA} Ê E pE) κC (cellOf {P = H′} κ̂ κC pC) Ξ (cellOf {P = BA} Ξ̂ Ξ pΞ)
    ∙ sym (∙-unitʳ _)
