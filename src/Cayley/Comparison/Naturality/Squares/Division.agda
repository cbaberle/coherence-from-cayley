{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- Given cells related along a map ι₁ and along a composite ι₂ ∘ ι₁, we build
-- the relation along ι₂ and the triangle between the three.
--
-- This is division of one naturality relation by another.  It goes by the
-- object that a word starts from: at the objects in the image of ι₁ the
-- quotient is unique, and at the others the relation is part of the input.
-- The equivalences of the second peel (SecondPeel) and (R2) (TopParts) are
-- extended from one level to the next in this way.
--
-- Over NatTri's data along ι₁ : Ob₁ → Ob₂ and ι₂ : Ob₂ → Ob₃, at a cell
-- type ΠW j B over a context triangle γᵀ, given the 1→2 and 1→3 cell
-- relations c₁₂, c₁₃, this builds the 2→3 cell relation c₂₃ and the cell
-- triangle, with c₂₃ split by the root of the 2-word:
--
--   roots in the image of ι₁   by quotients at the body B (D23, e.g.
--                              Squares.IdentityTowers.twCD's second
--                              component), at the unique completion of the
--                              word to a 1-word with its relations and
--                              triangle;
--   the other roots            given (top; e.g. Squares.RestLevel.nrelTopK).
--
-- The cell triangle quantifies over 1-words only, so it never meets the
-- given part.  Hypotheses, besides NatTri's (no fullness):
--
--   TlC    composites of letter relations (Squares.IdentityTowers.C13 at
--          every Tl);
--   F21h   the 1→2 letter relation is a bijection between H₁ a b and
--          H₂ (ι₁ a) (ι₁ b): every 2-letter has a contractible type of
--          related 1-letters;
--   emb    ι₁ is an embedding (its fibres Im are propositions);
--   clo    letters out of the image land in the image (for SST: nothing
--          maps into the top object), so a word whose root is in the
--          image lies in the image;
--   dec    the image is decidable.
--
-- Words are uncurried here (Words, WordsN, and WdT: binders as Σ-types
-- over a point, with ext, ev, evN, lamN, lamT), so that the completion of
-- a whole lower-rooted word is one contractible type (cplC, by induction
-- on the word, the root's membership propagated outward by clo), as in
-- Squares.Composites.PiC.pt with the roles of 1 and 3 exchanged.
--
--   divCell : Σ (c₂₃ : N₂₃.⟦ ΠW j B ⟧Tᴺ γ₂₃ c₂ c₃).
--               ⟦ ΠW j B ⟧Tᵀ γᵀ c₁ c₂ c₃ c₁₂ c₂₃ c₁₃.
--
-- Reference Div's names with its parameters; do not apply it as a module
-- to concrete data (it opens NatTri, whose copy costs minutes and GB at
-- concrete models, Squares.Models).
------------------------------------------------------------------------

module Cayley.Comparison.Naturality.Squares.Division where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences using (Σ-fib ; Π-contr)
open import Cayley.Instances.SimplexStructure using (Dec ; yes ; no ; Fin-isSet)
open import Cayley.Instances.SemiSimplicialTypes using (Fin ; fzero ; fsuc)
open import Cayley.Correctness.Syntax.Base using (module Syntax ; module Interp)
open Syntax
open import Cayley.Correctness.Translation.Words using (ℕᵉ ; zero ; suc ; _▷W_ ; fstW ; ΠW)
open import Cayley.Comparison.Naturality.Relation using (module NatI)
open import Cayley.Comparison.Naturality.Triangles.Generic using (Tri)
open import Cayley.Comparison.Naturality.Triangles.Main using (module NatTri)
open import Cayley.Comparison.Naturality.Squares.IdentityTowers using (contr-≃ ; C13 ; D23)
open import Cayley.Comparison.Naturality.Squares.Composites using (Σ-isContr)

------------------------------------------------------------------------
-- Words of length j over a point, in one interpretation.

module Words {Ob : Set} (H : Ob → Ob → Set) (m : (a b c : Ob) → H b c → H a b → H a c) where

  open Interp H m

  mutual
    Wd : (j : ℕᵉ) {Γ : Con} → ⟦ Γ ⟧C → Set
    Wd zero    γ = Σ Ob (λ a → Σ Ob (λ b → Σ Ob (λ c → Σ (H b c) (λ _ → H a b))))
    Wd (suc j) γ = Σ (Wd j γ) (λ w → Σ Ob (λ x → H x (⟦ fstW j ⟧o (ext j γ w))))

    ext : (j : ℕᵉ) {Γ : Con} (γ : ⟦ Γ ⟧C) → Wd j γ → ⟦ Γ ▷W j ⟧C
    ext zero    γ (a , b , c , g , f) = ((((γ , a) , b) , c) , g) , f
    ext (suc j) γ (w , x , h)         = (ext j γ w , x) , h

  -- The root of a word.
  root : (j : ℕᵉ) {Γ : Con} (γ : ⟦ Γ ⟧C) → Wd j γ → Ob
  root j γ w = ⟦ fstW j ⟧o (ext j γ w)

  ev : (j : ℕᵉ) {Γ : Con} (B : Ty (Γ ▷W j)) (γ : ⟦ Γ ⟧C) → ⟦ ΠW j B ⟧T γ → (w : Wd j γ) → ⟦ B ⟧T (ext j γ w)
  ev zero    B γ c (a , b , c' , g , f) = c a b c' g f
  ev (suc j) B γ c (w , x , h)          = ev j (Πo (Π (hom oz (oso (fstW j))) B)) γ c w x h

------------------------------------------------------------------------
-- Related words along a NatI instance.

module WordsN {Ob' Ob : Set} (ι : Ob' → Ob) (H' : Ob' → Ob' → Set) (H : Ob → Ob → Set)
              (m' : (a b c : Ob') → H' b c → H' a b → H' a c) (m : (a b c : Ob) → H b c → H a b → H a c)
              (S : (a b : Ob') → H' a b → H (ι a) (ι b) → Set)
              (Sm : (a b c : Ob') {g' : H' b c} {g : H (ι b) (ι c)} {f' : H' a b} {f : H (ι a) (ι b)}
                  → S b c g' g → S a b f' f → S a c (m' a b c g' f') (m (ι a) (ι b) (ι c) g f)) where

  open NatI ι H' H m' m S Sm
  module W₁ = Words H' m'
  module W₂ = Words H m

  mutual
    WdN : (j : ℕᵉ) {Γ : Con} {γ₁ : I₁.⟦ Γ ⟧C} {γ₂ : I₂.⟦ Γ ⟧C} → ⟦ Γ ⟧Cᴺ γ₁ γ₂ → W₁.Wd j γ₁ → W₂.Wd j γ₂ → Set
    WdN zero    γᴺ (a₁ , b₁ , c₁ , g₁ , f₁) (a₂ , b₂ , c₂ , g₂ , f₂) =
      Σ (ι a₁ ≡ a₂) (λ pa → Σ (ι b₁ ≡ b₂) (λ pb → Σ (ι c₁ ≡ c₂) (λ pc → Σ (homN pb pc g₁ g₂) (λ _ → homN pa pb f₁ f₂))))
    WdN (suc j) γᴺ (w₁ , x₁ , h₁) (w₂ , x₂ , h₂) =
      Σ (WdN j γᴺ w₁ w₂) (λ wᴺ → Σ (ι x₁ ≡ x₂) (λ p → homN p (⟦ fstW j ⟧oᴺ (extN j γᴺ wᴺ)) h₁ h₂))

    extN : (j : ℕᵉ) {Γ : Con} {γ₁ : I₁.⟦ Γ ⟧C} {γ₂ : I₂.⟦ Γ ⟧C} (γᴺ : ⟦ Γ ⟧Cᴺ γ₁ γ₂) {w₁ : W₁.Wd j γ₁} {w₂ : W₂.Wd j γ₂}
         → WdN j γᴺ w₁ w₂ → ⟦ Γ ▷W j ⟧Cᴺ (W₁.ext j γ₁ w₁) (W₂.ext j γ₂ w₂)
    extN zero    γᴺ (pa , pb , pc , gᴺ , fᴺ) = ((((γᴺ , pa) , pb) , pc) , gᴺ) , fᴺ
    extN (suc j) γᴺ {w₁ , x₁ , h₁} {w₂ , x₂ , h₂} (wᴺ , p , hᴺ) = (extN j γᴺ wᴺ , p) , hᴺ

  -- A relation at a cell, read at related words, and built from its
  -- readings.
  evN : (j : ℕᵉ) {Γ : Con} (B : Ty (Γ ▷W j)) {γ₁ : I₁.⟦ Γ ⟧C} {γ₂ : I₂.⟦ Γ ⟧C} (γᴺ : ⟦ Γ ⟧Cᴺ γ₁ γ₂)
        {c₁ : I₁.⟦ ΠW j B ⟧T γ₁} {c₂ : I₂.⟦ ΠW j B ⟧T γ₂} → ⟦ ΠW j B ⟧Tᴺ γᴺ c₁ c₂
      → (w₁ : W₁.Wd j γ₁) (w₂ : W₂.Wd j γ₂) (wᴺ : WdN j γᴺ w₁ w₂)
      → ⟦ B ⟧Tᴺ (extN j γᴺ wᴺ) (W₁.ev j B γ₁ c₁ w₁) (W₂.ev j B γ₂ c₂ w₂)
  evN zero    B γᴺ r (a₁ , b₁ , c₁ , g₁ , f₁) (a₂ , b₂ , c₂ , g₂ , f₂) (pa , pb , pc , gᴺ , fᴺ) =
    r a₁ a₂ pa b₁ b₂ pb c₁ c₂ pc g₁ g₂ gᴺ f₁ f₂ fᴺ
  evN (suc j) B γᴺ r (w₁ , x₁ , h₁) (w₂ , x₂ , h₂) (wᴺ , p , hᴺ) =
    evN j (Πo (Π (hom oz (oso (fstW j))) B)) γᴺ r w₁ w₂ wᴺ x₁ x₂ p h₁ h₂ hᴺ

  lamN : (j : ℕᵉ) {Γ : Con} (B : Ty (Γ ▷W j)) {γ₁ : I₁.⟦ Γ ⟧C} {γ₂ : I₂.⟦ Γ ⟧C} (γᴺ : ⟦ Γ ⟧Cᴺ γ₁ γ₂)
         (c₁ : I₁.⟦ ΠW j B ⟧T γ₁) (c₂ : I₂.⟦ ΠW j B ⟧T γ₂)
       → ((w₁ : W₁.Wd j γ₁) (w₂ : W₂.Wd j γ₂) (wᴺ : WdN j γᴺ w₁ w₂)
          → ⟦ B ⟧Tᴺ (extN j γᴺ wᴺ) (W₁.ev j B γ₁ c₁ w₁) (W₂.ev j B γ₂ c₂ w₂))
       → ⟦ ΠW j B ⟧Tᴺ γᴺ c₁ c₂
  lamN zero    B γᴺ c₁ c₂ F a₁ a₂ pa b₁ b₂ pb d₁ d₂ pc g₁ g₂ gᴺ f₁ f₂ fᴺ =
    F (a₁ , b₁ , d₁ , g₁ , f₁) (a₂ , b₂ , d₂ , g₂ , f₂) (pa , pb , pc , gᴺ , fᴺ)
  lamN (suc j) B γᴺ c₁ c₂ F =
    lamN j (Πo (Π (hom oz (oso (fstW j))) B)) γᴺ c₁ c₂
         (λ w₁ w₂ wᴺ x₁ x₂ p h₁ h₂ hᴺ → F (w₁ , x₁ , h₁) (w₂ , x₂ , h₂) (wᴺ , p , hᴺ))

------------------------------------------------------------------------
-- The division.

module Div {Ob₁ Ob₂ Ob₃ : Set} (ι₁ : Ob₁ → Ob₂) (ι₂ : Ob₂ → Ob₃)
       (H₁ : Ob₁ → Ob₁ → Set) (H₂ : Ob₂ → Ob₂ → Set) (H₃ : Ob₃ → Ob₃ → Set)
       (m₁ : (a b c : Ob₁) → H₁ b c → H₁ a b → H₁ a c) (m₂ : (a b c : Ob₂) → H₂ b c → H₂ a b → H₂ a c)
       (m₃ : (a b c : Ob₃) → H₃ b c → H₃ a b → H₃ a c)
       (S₁ : (a b : Ob₁) → H₁ a b → H₂ (ι₁ a) (ι₁ b) → Set)
       (Sm₁ : (a b c : Ob₁) {g' : H₁ b c} {g : H₂ (ι₁ b) (ι₁ c)} {f' : H₁ a b} {f : H₂ (ι₁ a) (ι₁ b)}
            → S₁ b c g' g → S₁ a b f' f → S₁ a c (m₁ a b c g' f') (m₂ (ι₁ a) (ι₁ b) (ι₁ c) g f))
       (S₂ : (a b : Ob₂) → H₂ a b → H₃ (ι₂ a) (ι₂ b) → Set)
       (Sm₂ : (a b c : Ob₂) {g' : H₂ b c} {g : H₃ (ι₂ b) (ι₂ c)} {f' : H₂ a b} {f : H₃ (ι₂ a) (ι₂ b)}
            → S₂ b c g' g → S₂ a b f' f → S₂ a c (m₂ a b c g' f') (m₃ (ι₂ a) (ι₂ b) (ι₂ c) g f))
       (S₁₃ : (a b : Ob₁) → H₁ a b → H₃ (ι₂ (ι₁ a)) (ι₂ (ι₁ b)) → Set)
       (Sm₁₃ : (a b c : Ob₁) {g' : H₁ b c} {g : H₃ (ι₂ (ι₁ b)) (ι₂ (ι₁ c))} {f' : H₁ a b} {f : H₃ (ι₂ (ι₁ a)) (ι₂ (ι₁ b))}
             → S₁₃ b c g' g → S₁₃ a b f' f → S₁₃ a c (m₁ a b c g' f') (m₃ (ι₂ (ι₁ a)) (ι₂ (ι₁ b)) (ι₂ (ι₁ c)) g f))
       (Tl : (a b : Ob₁) → Tri (S₁ a b) (S₂ (ι₁ a) (ι₁ b)) (S₁₃ a b))
       (Tlm : (a b c : Ob₁) {g₁ : H₁ b c} {g₂ : H₂ (ι₁ b) (ι₁ c)} {g₃ : H₃ (ι₂ (ι₁ b)) (ι₂ (ι₁ c))}
              {f₁ : H₁ a b} {f₂ : H₂ (ι₁ a) (ι₁ b)} {f₃ : H₃ (ι₂ (ι₁ a)) (ι₂ (ι₁ b))}
              {g₁₂ : S₁ b c g₁ g₂} {g₂₃ : S₂ (ι₁ b) (ι₁ c) g₂ g₃} {g₁₃ : S₁₃ b c g₁ g₃}
              {f₁₂ : S₁ a b f₁ f₂} {f₂₃ : S₂ (ι₁ a) (ι₁ b) f₂ f₃} {f₁₃ : S₁₃ a b f₁ f₃}
            → Tl b c g₁ g₂ g₃ g₁₂ g₂₃ g₁₃ → Tl a b f₁ f₂ f₃ f₁₂ f₂₃ f₁₃
            → Tl a c (m₁ a b c g₁ f₁) (m₂ (ι₁ a) (ι₁ b) (ι₁ c) g₂ f₂) (m₃ (ι₂ (ι₁ a)) (ι₂ (ι₁ b)) (ι₂ (ι₁ c)) g₃ f₃)
                    (Sm₁ a b c g₁₂ f₁₂) (Sm₂ (ι₁ a) (ι₁ b) (ι₁ c) g₂₃ f₂₃) (Sm₁₃ a b c g₁₃ f₁₃))
       -- composites of letter relations
       (TlC : (a b : Ob₁) → C13 (Tl a b))
       -- the 1→2 letter relation is a bijection
       (F21h : (a b : Ob₁) (u₂ : H₂ (ι₁ a) (ι₁ b)) → isContr (Σ (H₁ a b) (λ u₁ → S₁ a b u₁ u₂)))
       -- the image of ι₁: an embedding, closed under letters, decidable
       (emb : (x₂ : Ob₂) → isProp (Σ Ob₁ (λ x₁ → ι₁ x₁ ≡ x₂)))
       (clo : (x₂ y₂ : Ob₂) → H₂ x₂ y₂ → Σ Ob₁ (λ x₁ → ι₁ x₁ ≡ x₂) → Σ Ob₁ (λ y₁ → ι₁ y₁ ≡ y₂))
       (dec : (x₂ : Ob₂) → Dec (Σ Ob₁ (λ x₁ → ι₁ x₁ ≡ x₂))) where

  open NatTri ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm public
  module W₁ = Words H₁ m₁
  module W₂ = Words H₂ m₂
  module W₃ = Words H₃ m₃
  module V₁₂ = WordsN ι₁ H₁ H₂ m₁ m₂ S₁ Sm₁
  module V₂₃ = WordsN ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂
  module V₁₃ = WordsN (λ a → ι₂ (ι₁ a)) H₁ H₃ m₁ m₃ S₁₃ Sm₁₃

  Im : Ob₂ → Set
  Im x₂ = Σ Ob₁ (λ x₁ → ι₁ x₁ ≡ x₂)

  ----------------------------------------------------------------------
  -- Word triangles.

  mutual
    WdT : (j : ℕᵉ) {Γ : Con} {γ₁ : I₁.⟦ Γ ⟧C} {γ₂ : I₂.⟦ Γ ⟧C} {γ₃ : I₃.⟦ Γ ⟧C}
          {γ₁₂ : N₁₂.⟦ Γ ⟧Cᴺ γ₁ γ₂} {γ₂₃ : N₂₃.⟦ Γ ⟧Cᴺ γ₂ γ₃} {γ₁₃ : N₁₃.⟦ Γ ⟧Cᴺ γ₁ γ₃}
        → ⟦ Γ ⟧Cᵀ γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃
        → (w₁ : W₁.Wd j γ₁) (w₂ : W₂.Wd j γ₂) (w₃ : W₃.Wd j γ₃)
        → V₁₂.WdN j γ₁₂ w₁ w₂ → V₂₃.WdN j γ₂₃ w₂ w₃ → V₁₃.WdN j γ₁₃ w₁ w₃ → Set
    WdT zero γᵀ (a₁ , b₁ , c₁ , g₁ , f₁) (a₂ , b₂ , c₂ , g₂ , f₂) (a₃ , b₃ , c₃ , g₃ , f₃)
         (pa₁₂ , pb₁₂ , pc₁₂ , g₁₂ , f₁₂) (pa₂₃ , pb₂₃ , pc₂₃ , g₂₃ , f₂₃) (pa₁₃ , pb₁₃ , pc₁₃ , g₁₃ , f₁₃) =
      Σ (TriO pa₁₂ pa₂₃ pa₁₃) (λ paᵀ → Σ (TriO pb₁₂ pb₂₃ pb₁₃) (λ pbᵀ → Σ (TriO pc₁₂ pc₂₃ pc₁₃) (λ pcᵀ →
        Σ (homT pb₁₂ pb₂₃ pb₁₃ pbᵀ pc₁₂ pc₂₃ pc₁₃ pcᵀ g₁ g₂ g₃ g₁₂ g₂₃ g₁₃) (λ _ →
           homT pa₁₂ pa₂₃ pa₁₃ paᵀ pb₁₂ pb₂₃ pb₁₃ pbᵀ f₁ f₂ f₃ f₁₂ f₂₃ f₁₃))))
    WdT (suc j) {γ₁₂ = γ₁₂} {γ₂₃} {γ₁₃} γᵀ (w₁ , x₁ , h₁) (w₂ , x₂ , h₂) (w₃ , x₃ , h₃) (w₁₂ , p₁₂ , h₁₂) (w₂₃ , p₂₃ , h₂₃) (w₁₃ , p₁₃ , h₁₃) =
      Σ (WdT j γᵀ w₁ w₂ w₃ w₁₂ w₂₃ w₁₃) (λ wᵀ → Σ (TriO p₁₂ p₂₃ p₁₃) (λ pᵀ →
        homT p₁₂ p₂₃ p₁₃ pᵀ (N₁₂.⟦ fstW j ⟧oᴺ (V₁₂.extN j γ₁₂ w₁₂)) (N₂₃.⟦ fstW j ⟧oᴺ (V₂₃.extN j γ₂₃ w₂₃))
             (N₁₃.⟦ fstW j ⟧oᴺ (V₁₃.extN j γ₁₃ w₁₃)) (⟦ fstW j ⟧oᵀ (extT j γᵀ wᵀ)) h₁ h₂ h₃ h₁₂ h₂₃ h₁₃))

    extT : (j : ℕᵉ) {Γ : Con} {γ₁ : I₁.⟦ Γ ⟧C} {γ₂ : I₂.⟦ Γ ⟧C} {γ₃ : I₃.⟦ Γ ⟧C}
           {γ₁₂ : N₁₂.⟦ Γ ⟧Cᴺ γ₁ γ₂} {γ₂₃ : N₂₃.⟦ Γ ⟧Cᴺ γ₂ γ₃} {γ₁₃ : N₁₃.⟦ Γ ⟧Cᴺ γ₁ γ₃}
           (γᵀ : ⟦ Γ ⟧Cᵀ γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃)
           {w₁ : W₁.Wd j γ₁} {w₂ : W₂.Wd j γ₂} {w₃ : W₃.Wd j γ₃}
           {w₁₂ : V₁₂.WdN j γ₁₂ w₁ w₂} {w₂₃ : V₂₃.WdN j γ₂₃ w₂ w₃} {w₁₃ : V₁₃.WdN j γ₁₃ w₁ w₃}
         → WdT j γᵀ w₁ w₂ w₃ w₁₂ w₂₃ w₁₃
         → ⟦ Γ ▷W j ⟧Cᵀ (W₁.ext j γ₁ w₁) (W₂.ext j γ₂ w₂) (W₃.ext j γ₃ w₃)
                       (V₁₂.extN j γ₁₂ w₁₂) (V₂₃.extN j γ₂₃ w₂₃) (V₁₃.extN j γ₁₃ w₁₃)
    extT zero    γᵀ (paᵀ , pbᵀ , pcᵀ , gᵀ , fᵀ) = ((((γᵀ , paᵀ) , pbᵀ) , pcᵀ) , gᵀ) , fᵀ
    extT (suc j) γᵀ {w₁ , x₁ , h₁} {w₂ , x₂ , h₂} {w₃ , x₃ , h₃} {w₁₂ , p₁₂ , h₁₂} {w₂₃ , p₂₃ , h₂₃} {w₁₃ , p₁₃ , h₁₃}
         (wᵀ , pᵀ , hᵀ) = (extT j γᵀ wᵀ , pᵀ) , hᵀ

  -- A cell triangle, built from its readings at word triangles, with its
  -- 2→3 side built by V₂₃.lamN from its readings F₂₃ (in lockstep, so
  -- that the side is read back on the nose at every level).
  lamT : (j : ℕᵉ) {Γ : Con} (B : Ty (Γ ▷W j)) {γ₁ : I₁.⟦ Γ ⟧C} {γ₂ : I₂.⟦ Γ ⟧C} {γ₃ : I₃.⟦ Γ ⟧C}
         {γ₁₂ : N₁₂.⟦ Γ ⟧Cᴺ γ₁ γ₂} {γ₂₃ : N₂₃.⟦ Γ ⟧Cᴺ γ₂ γ₃} {γ₁₃ : N₁₃.⟦ Γ ⟧Cᴺ γ₁ γ₃}
         (γᵀ : ⟦ Γ ⟧Cᵀ γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃)
         (c₁ : I₁.⟦ ΠW j B ⟧T γ₁) (c₂ : I₂.⟦ ΠW j B ⟧T γ₂) (c₃ : I₃.⟦ ΠW j B ⟧T γ₃)
         (c₁₂ : N₁₂.⟦ ΠW j B ⟧Tᴺ γ₁₂ c₁ c₂) (c₁₃ : N₁₃.⟦ ΠW j B ⟧Tᴺ γ₁₃ c₁ c₃)
         (F₂₃ : (w₂ : W₂.Wd j γ₂) (w₃ : W₃.Wd j γ₃) (w₂₃ : V₂₃.WdN j γ₂₃ w₂ w₃)
              → N₂₃.⟦ B ⟧Tᴺ (V₂₃.extN j γ₂₃ w₂₃) (W₂.ev j B γ₂ c₂ w₂) (W₃.ev j B γ₃ c₃ w₃))
       → ((w₁ : W₁.Wd j γ₁) (w₂ : W₂.Wd j γ₂) (w₃ : W₃.Wd j γ₃)
          (w₁₂ : V₁₂.WdN j γ₁₂ w₁ w₂) (w₂₃ : V₂₃.WdN j γ₂₃ w₂ w₃) (w₁₃ : V₁₃.WdN j γ₁₃ w₁ w₃)
          (wᵀ : WdT j γᵀ w₁ w₂ w₃ w₁₂ w₂₃ w₁₃)
          → ⟦ B ⟧Tᵀ (extT j γᵀ wᵀ) (W₁.ev j B γ₁ c₁ w₁) (W₂.ev j B γ₂ c₂ w₂) (W₃.ev j B γ₃ c₃ w₃)
                    (V₁₂.evN j B γ₁₂ c₁₂ w₁ w₂ w₁₂) (F₂₃ w₂ w₃ w₂₃) (V₁₃.evN j B γ₁₃ c₁₃ w₁ w₃ w₁₃))
       → ⟦ ΠW j B ⟧Tᵀ γᵀ c₁ c₂ c₃ c₁₂ (V₂₃.lamN j B γ₂₃ c₂ c₃ F₂₃) c₁₃
  lamT zero B γᵀ c₁ c₂ c₃ c₁₂ c₁₃ F₂₃ G
       a₁ a₂ a₃ pa₁₂ pa₂₃ pa₁₃ paᵀ b₁ b₂ b₃ pb₁₂ pb₂₃ pb₁₃ pbᵀ d₁ d₂ d₃ pc₁₂ pc₂₃ pc₁₃ pcᵀ
       g₁ g₂ g₃ g₁₂ g₂₃ g₁₃ gᵀ f₁ f₂ f₃ f₁₂ f₂₃ f₁₃ fᵀ =
    G (a₁ , b₁ , d₁ , g₁ , f₁) (a₂ , b₂ , d₂ , g₂ , f₂) (a₃ , b₃ , d₃ , g₃ , f₃)
      (pa₁₂ , pb₁₂ , pc₁₂ , g₁₂ , f₁₂) (pa₂₃ , pb₂₃ , pc₂₃ , g₂₃ , f₂₃) (pa₁₃ , pb₁₃ , pc₁₃ , g₁₃ , f₁₃)
      (paᵀ , pbᵀ , pcᵀ , gᵀ , fᵀ)
  lamT (suc j) B γᵀ c₁ c₂ c₃ c₁₂ c₁₃ F₂₃ G =
    lamT j (Πo (Π (hom oz (oso (fstW j))) B)) γᵀ c₁ c₂ c₃ c₁₂ c₁₃
         (λ w₂ w₃ w₂₃ x₂ x₃ p h₂ h₃ hᴺ → F₂₃ (w₂ , x₂ , h₂) (w₃ , x₃ , h₃) (w₂₃ , p , hᴺ))
         (λ w₁ w₂ w₃ w₁₂ w₂₃ w₁₃ wᵀ x₁ x₂ x₃ p₁₂ p₂₃ p₁₃ pᵀ h₁ h₂ h₃ h₁₂ h₂₃ h₁₃ hᵀ →
            G (w₁ , x₁ , h₁) (w₂ , x₂ , h₂) (w₃ , x₃ , h₃) (w₁₂ , p₁₂ , h₁₂) (w₂₃ , p₂₃ , h₂₃) (w₁₃ , p₁₃ , h₁₃) (wᵀ , pᵀ , hᵀ))

  ----------------------------------------------------------------------
  -- Completions of 2-objects and 2-letters in the image.

  -- An object with its completion: a preimage, the 1→3 path, the triangle.
  ObjCp : {x₂ : Ob₂} {x₃ : Ob₃} → ι₂ x₂ ≡ x₃ → Set
  ObjCp {x₂} {x₃} p₂₃ = Σ (Im x₂) (λ q → Σ (ι₂ (ι₁ (fst q)) ≡ x₃) (λ p₁₃ → TriO (snd q) p₂₃ p₁₃))

  triC : {x₁ : Ob₁} {x₃ : Ob₃} (p₂₃ : ι₂ (ι₁ x₁) ≡ x₃) → isContr (Σ (ι₂ (ι₁ x₁) ≡ x₃) (λ p₁₃ → TriO refl p₂₃ p₁₃))
  triC refl = singl-contr refl

  objC : {x₂ : Ob₂} {x₃ : Ob₃} (p₂₃ : ι₂ x₂ ≡ x₃) → Im x₂ → isContr (ObjCp p₂₃)
  objC {x₂} p₂₃ q = Σ-isContr (q , emb x₂ q) (λ { (x₁ , refl) → triC p₂₃ })

  -- A letter with its completion, over completed objects.
  LetCp : {x₁ y₁ : Ob₁} {x₂ y₂ : Ob₂} {x₃ y₃ : Ob₃}
          (px₁₂ : ι₁ x₁ ≡ x₂) (px₂₃ : ι₂ x₂ ≡ x₃) (px₁₃ : ι₂ (ι₁ x₁) ≡ x₃) → TriO px₁₂ px₂₃ px₁₃
        → (py₁₂ : ι₁ y₁ ≡ y₂) (py₂₃ : ι₂ y₂ ≡ y₃) (py₁₃ : ι₂ (ι₁ y₁) ≡ y₃) → TriO py₁₂ py₂₃ py₁₃
        → (u₂ : H₂ x₂ y₂) (u₃ : H₃ x₃ y₃) → N₂₃.homN px₂₃ py₂₃ u₂ u₃ → Set
  LetCp {x₁} {y₁} px₁₂ px₂₃ px₁₃ pxᵀ py₁₂ py₂₃ py₁₃ pyᵀ u₂ u₃ u₂₃ =
    Σ (H₁ x₁ y₁) (λ u₁ → Σ (N₁₂.homN px₁₂ py₁₂ u₁ u₂) (λ u₁₂ → Σ (N₁₃.homN px₁₃ py₁₃ u₁ u₃) (λ u₁₃ →
      homT px₁₂ px₂₃ px₁₃ pxᵀ py₁₂ py₂₃ py₁₃ pyᵀ u₁ u₂ u₃ u₁₂ u₂₃ u₁₃)))

  letC : {x₁ y₁ : Ob₁} {x₂ y₂ : Ob₂} {x₃ y₃ : Ob₃}
         (px₁₂ : ι₁ x₁ ≡ x₂) (px₂₃ : ι₂ x₂ ≡ x₃) (px₁₃ : ι₂ (ι₁ x₁) ≡ x₃) (pxᵀ : TriO px₁₂ px₂₃ px₁₃)
         (py₁₂ : ι₁ y₁ ≡ y₂) (py₂₃ : ι₂ y₂ ≡ y₃) (py₁₃ : ι₂ (ι₁ y₁) ≡ y₃) (pyᵀ : TriO py₁₂ py₂₃ py₁₃)
         (u₂ : H₂ x₂ y₂) (u₃ : H₃ x₃ y₃) (u₂₃ : N₂₃.homN px₂₃ py₂₃ u₂ u₃)
       → isContr (LetCp px₁₂ px₂₃ px₁₃ pxᵀ py₁₂ py₂₃ py₁₃ pyᵀ u₂ u₃ u₂₃)
  letC {x₁} {y₁} refl refl _ refl refl refl _ refl u₂ u₃ u₂₃ =
    contr-≃ re (Σ-isContr (F21h x₁ y₁ u₂) (λ s → TlC x₁ y₁ (fst s) u₂ u₃ (snd s) u₂₃))
    where
      re : Σ (H₁ x₁ y₁) (λ u₁ → Σ (S₁ x₁ y₁ u₁ u₂) (λ u₁₂ → Σ (S₁₃ x₁ y₁ u₁ u₃) (λ u₁₃ → Tl x₁ y₁ u₁ u₂ u₃ u₁₂ u₂₃ u₁₃)))
         ≃ Σ (Σ (H₁ x₁ y₁) (λ u₁ → S₁ x₁ y₁ u₁ u₂)) (λ s → Σ (S₁₃ x₁ y₁ (fst s) u₃) (Tl x₁ y₁ (fst s) u₂ u₃ (snd s) u₂₃))
      re = (λ { (u₁ , u₁₂ , r) → (u₁ , u₁₂) , r }) , qinv→isEquiv (λ { ((u₁ , u₁₂) , r) → u₁ , u₁₂ , r }) (λ _ → refl) (λ _ → refl)

  ----------------------------------------------------------------------
  -- Completions of whole words: contractible at roots in the image.

  module _ {Γ : Con} {γ₁ : I₁.⟦ Γ ⟧C} {γ₂ : I₂.⟦ Γ ⟧C} {γ₃ : I₃.⟦ Γ ⟧C}
           {γ₁₂ : N₁₂.⟦ Γ ⟧Cᴺ γ₁ γ₂} {γ₂₃ : N₂₃.⟦ Γ ⟧Cᴺ γ₂ γ₃} {γ₁₃ : N₁₃.⟦ Γ ⟧Cᴺ γ₁ γ₃}
           (γᵀ : ⟦ Γ ⟧Cᵀ γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃) where

    Cpl : (j : ℕᵉ) (w₂ : W₂.Wd j γ₂) (w₃ : W₃.Wd j γ₃) → V₂₃.WdN j γ₂₃ w₂ w₃ → Set
    Cpl j w₂ w₃ w₂₃ =
      Σ (W₁.Wd j γ₁) (λ w₁ → Σ (V₁₂.WdN j γ₁₂ w₁ w₂) (λ w₁₂ → Σ (V₁₃.WdN j γ₁₃ w₁ w₃) (λ w₁₃ →
        WdT j γᵀ w₁ w₂ w₃ w₁₂ w₂₃ w₁₃)))

    -- At length zero: three objects, then two letters.
    re0 : (a₂ b₂ c₂ : Ob₂) (g₂ : H₂ b₂ c₂) (f₂ : H₂ a₂ b₂) (a₃ b₃ c₃ : Ob₃) (g₃ : H₃ b₃ c₃) (f₃ : H₃ a₃ b₃)
          (pa₂₃ : ι₂ a₂ ≡ a₃) (pb₂₃ : ι₂ b₂ ≡ b₃) (pc₂₃ : ι₂ c₂ ≡ c₃)
          (g₂₃ : N₂₃.homN pb₂₃ pc₂₃ g₂ g₃) (f₂₃ : N₂₃.homN pa₂₃ pb₂₃ f₂ f₃)
        → Cpl zero (a₂ , b₂ , c₂ , g₂ , f₂) (a₃ , b₃ , c₃ , g₃ , f₃) (pa₂₃ , pb₂₃ , pc₂₃ , g₂₃ , f₂₃)
        ≃ Σ (ObjCp pa₂₃) (λ A → Σ (ObjCp pb₂₃) (λ B' → Σ (ObjCp pc₂₃) (λ C →
            Σ (LetCp (snd (fst B')) pb₂₃ (fst (snd B')) (snd (snd B')) (snd (fst C)) pc₂₃ (fst (snd C)) (snd (snd C)) g₂ g₃ g₂₃) (λ _ →
               LetCp (snd (fst A)) pa₂₃ (fst (snd A)) (snd (snd A)) (snd (fst B')) pb₂₃ (fst (snd B')) (snd (snd B')) f₂ f₃ f₂₃))))
    re0 a₂ b₂ c₂ g₂ f₂ a₃ b₃ c₃ g₃ f₃ pa₂₃ pb₂₃ pc₂₃ g₂₃ f₂₃ =
        (λ { ((a₁ , b₁ , c₁ , g₁ , f₁) , (pa₁₂ , pb₁₂ , pc₁₂ , g₁₂ , f₁₂) , (pa₁₃ , pb₁₃ , pc₁₃ , g₁₃ , f₁₃) , (paᵀ , pbᵀ , pcᵀ , gᵀ , fᵀ)) →
               ((a₁ , pa₁₂) , pa₁₃ , paᵀ) , ((b₁ , pb₁₂) , pb₁₃ , pbᵀ) , ((c₁ , pc₁₂) , pc₁₃ , pcᵀ)
             , (g₁ , g₁₂ , g₁₃ , gᵀ) , (f₁ , f₁₂ , f₁₃ , fᵀ) })
      , qinv→isEquiv
          (λ { (((a₁ , pa₁₂) , pa₁₃ , paᵀ) , ((b₁ , pb₁₂) , pb₁₃ , pbᵀ) , ((c₁ , pc₁₂) , pc₁₃ , pcᵀ)
               , (g₁ , g₁₂ , g₁₃ , gᵀ) , (f₁ , f₁₂ , f₁₃ , fᵀ)) →
               (a₁ , b₁ , c₁ , g₁ , f₁) , (pa₁₂ , pb₁₂ , pc₁₂ , g₁₂ , f₁₂) , (pa₁₃ , pb₁₃ , pc₁₃ , g₁₃ , f₁₃) , (paᵀ , pbᵀ , pcᵀ , gᵀ , fᵀ) })
          (λ _ → refl) (λ _ → refl)

    -- One letter more.
    reS : (j : ℕᵉ) (w₂ : W₂.Wd j γ₂) (x₂ : Ob₂) (h₂ : H₂ x₂ (W₂.root j γ₂ w₂))
          (w₃ : W₃.Wd j γ₃) (x₃ : Ob₃) (h₃ : H₃ x₃ (W₃.root j γ₃ w₃))
          (w₂₃ : V₂₃.WdN j γ₂₃ w₂ w₃) (p₂₃ : ι₂ x₂ ≡ x₃) (h₂₃ : N₂₃.homN p₂₃ (N₂₃.⟦ fstW j ⟧oᴺ (V₂₃.extN j γ₂₃ w₂₃)) h₂ h₃)
        → Cpl (suc j) (w₂ , x₂ , h₂) (w₃ , x₃ , h₃) (w₂₃ , p₂₃ , h₂₃)
        ≃ Σ (Cpl j w₂ w₃ w₂₃) (λ cp → Σ (ObjCp p₂₃) (λ X →
            LetCp (snd (fst X)) p₂₃ (fst (snd X)) (snd (snd X))
                  (N₁₂.⟦ fstW j ⟧oᴺ (V₁₂.extN j γ₁₂ (fst (snd cp)))) (N₂₃.⟦ fstW j ⟧oᴺ (V₂₃.extN j γ₂₃ w₂₃))
                  (N₁₃.⟦ fstW j ⟧oᴺ (V₁₃.extN j γ₁₃ (fst (snd (snd cp))))) (⟦ fstW j ⟧oᵀ (extT j γᵀ (snd (snd (snd cp)))))
                  h₂ h₃ h₂₃))
    reS j w₂ x₂ h₂ w₃ x₃ h₃ w₂₃ p₂₃ h₂₃ =
        (λ { ((w₁ , x₁ , h₁) , (w₁₂ , p₁₂ , h₁₂) , (w₁₃ , p₁₃ , h₁₃) , (wᵀ , pᵀ , hᵀ)) →
               (w₁ , w₁₂ , w₁₃ , wᵀ) , ((x₁ , p₁₂) , p₁₃ , pᵀ) , (h₁ , h₁₂ , h₁₃ , hᵀ) })
      , qinv→isEquiv
          (λ { ((w₁ , w₁₂ , w₁₃ , wᵀ) , ((x₁ , p₁₂) , p₁₃ , pᵀ) , (h₁ , h₁₂ , h₁₃ , hᵀ)) →
               (w₁ , x₁ , h₁) , (w₁₂ , p₁₂ , h₁₂) , (w₁₃ , p₁₃ , h₁₃) , (wᵀ , pᵀ , hᵀ) })
          (λ _ → refl) (λ _ → refl)

    cplC : (j : ℕᵉ) (w₂ : W₂.Wd j γ₂) (w₃ : W₃.Wd j γ₃) (w₂₃ : V₂₃.WdN j γ₂₃ w₂ w₃)
         → Im (W₂.root j γ₂ w₂) → isContr (Cpl j w₂ w₃ w₂₃)
    cplC zero (a₂ , b₂ , c₂ , g₂ , f₂) (a₃ , b₃ , c₃ , g₃ , f₃) (pa₂₃ , pb₂₃ , pc₂₃ , g₂₃ , f₂₃) qa =
      contr-≃ (re0 a₂ b₂ c₂ g₂ f₂ a₃ b₃ c₃ g₃ f₃ pa₂₃ pb₂₃ pc₂₃ g₂₃ f₂₃)
        (Σ-isContr (objC pa₂₃ qa) λ A →
         Σ-isContr (objC pb₂₃ qb) λ B' →
         Σ-isContr (objC pc₂₃ qc) λ C →
         Σ-isContr (letC (snd (fst B')) pb₂₃ (fst (snd B')) (snd (snd B')) (snd (fst C)) pc₂₃ (fst (snd C)) (snd (snd C)) g₂ g₃ g₂₃) λ _ →
           letC (snd (fst A)) pa₂₃ (fst (snd A)) (snd (snd A)) (snd (fst B')) pb₂₃ (fst (snd B')) (snd (snd B')) f₂ f₃ f₂₃)
      where
        qb = clo a₂ b₂ f₂ qa
        qc = clo b₂ c₂ g₂ qb
    cplC (suc j) (w₂ , x₂ , h₂) (w₃ , x₃ , h₃) (w₂₃ , p₂₃ , h₂₃) qx =
      contr-≃ (reS j w₂ x₂ h₂ w₃ x₃ h₃ w₂₃ p₂₃ h₂₃)
        (Σ-isContr (cplC j w₂ w₃ w₂₃ (clo x₂ (W₂.root j γ₂ w₂) h₂ qx)) λ cp →
         Σ-isContr (objC p₂₃ qx) λ X →
           letC (snd (fst X)) p₂₃ (fst (snd X)) (snd (snd X))
                (N₁₂.⟦ fstW j ⟧oᴺ (V₁₂.extN j γ₁₂ (fst (snd cp)))) (N₂₃.⟦ fstW j ⟧oᴺ (V₂₃.extN j γ₂₃ w₂₃))
                (N₁₃.⟦ fstW j ⟧oᴺ (V₁₃.extN j γ₁₃ (fst (snd (snd cp))))) (⟦ fstW j ⟧oᵀ (extT j γᵀ (snd (snd (snd cp)))))
                h₂ h₃ h₂₃)

    --------------------------------------------------------------------
    -- The division at a cell.

    module AtCell (j : ℕᵉ) (B : Ty (Γ ▷W j))
                  -- quotients at the body, over every triangle of points
                  (DB : {δ₁ : I₁.⟦ Γ ▷W j ⟧C} {δ₂ : I₂.⟦ Γ ▷W j ⟧C} {δ₃ : I₃.⟦ Γ ▷W j ⟧C}
                        {δ₁₂ : N₁₂.⟦ Γ ▷W j ⟧Cᴺ δ₁ δ₂} {δ₂₃ : N₂₃.⟦ Γ ▷W j ⟧Cᴺ δ₂ δ₃} {δ₁₃ : N₁₃.⟦ Γ ▷W j ⟧Cᴺ δ₁ δ₃}
                        (δᵀ : ⟦ Γ ▷W j ⟧Cᵀ δ₁ δ₂ δ₃ δ₁₂ δ₂₃ δ₁₃) → D23 (⟦ B ⟧Tᵀ δᵀ))
                  (c₁ : I₁.⟦ ΠW j B ⟧T γ₁) (c₂ : I₂.⟦ ΠW j B ⟧T γ₂) (c₃ : I₃.⟦ ΠW j B ⟧T γ₃)
                  (c₁₂ : N₁₂.⟦ ΠW j B ⟧Tᴺ γ₁₂ c₁ c₂) (c₁₃ : N₁₃.⟦ ΠW j B ⟧Tᴺ γ₁₃ c₁ c₃)
                  -- the 2→3 relation at the words whose root is not in the image
                  (top : (w₂ : W₂.Wd j γ₂) (w₃ : W₃.Wd j γ₃) (w₂₃ : V₂₃.WdN j γ₂₃ w₂ w₃)
                       → (Im (W₂.root j γ₂ w₂) → ⊥)
                       → N₂₃.⟦ B ⟧Tᴺ (V₂₃.extN j γ₂₃ w₂₃) (W₂.ev j B γ₂ c₂ w₂) (W₃.ev j B γ₃ c₃ w₃)) where

      -- The leaf triangle at a completion, for a candidate 2→3 leaf.
      Q : (w₂ : W₂.Wd j γ₂) (w₃ : W₃.Wd j γ₃) (w₂₃ : V₂₃.WdN j γ₂₃ w₂ w₃)
        → N₂₃.⟦ B ⟧Tᴺ (V₂₃.extN j γ₂₃ w₂₃) (W₂.ev j B γ₂ c₂ w₂) (W₃.ev j B γ₃ c₃ w₃) → Cpl j w₂ w₃ w₂₃ → Set
      Q w₂ w₃ w₂₃ r (w₁ , w₁₂ , w₁₃ , wᵀ) =
        ⟦ B ⟧Tᵀ (extT j γᵀ wᵀ) (W₁.ev j B γ₁ c₁ w₁) (W₂.ev j B γ₂ c₂ w₂) (W₃.ev j B γ₃ c₃ w₃)
                (V₁₂.evN j B γ₁₂ c₁₂ w₁ w₂ w₁₂) r (V₁₃.evN j B γ₁₃ c₁₃ w₁ w₃ w₁₃)

      -- At a word whose root is in the image: the quotient, with its
      -- triangle at every completion.
      pt : (w₂ : W₂.Wd j γ₂) (w₃ : W₃.Wd j γ₃) (w₂₃ : V₂₃.WdN j γ₂₃ w₂ w₃) → Im (W₂.root j γ₂ w₂)
         → isContr (Σ (N₂₃.⟦ B ⟧Tᴺ (V₂₃.extN j γ₂₃ w₂₃) (W₂.ev j B γ₂ c₂ w₂) (W₃.ev j B γ₃ c₃ w₃))
                      (λ r → (cp : Cpl j w₂ w₃ w₂₃) → Q w₂ w₃ w₂₃ r cp))
      pt w₂ w₃ w₂₃ q =
        contr-≃ (Σ-fib (λ r → Π-contr {D = Q w₂ w₃ w₂₃ r} (cplC j w₂ w₃ w₂₃ q)))
          (DB (extT j γᵀ wᵀ) (W₁.ev j B γ₁ c₁ w₁) (W₂.ev j B γ₂ c₂ w₂) (W₃.ev j B γ₃ c₃ w₃)
              (V₁₂.evN j B γ₁₂ c₁₂ w₁ w₂ w₁₂) (V₁₃.evN j B γ₁₃ c₁₃ w₁ w₃ w₁₃))
        where
          w₁  = fst (fst (cplC j w₂ w₃ w₂₃ q))
          w₁₂ = fst (snd (fst (cplC j w₂ w₃ w₂₃ q)))
          w₁₃ = fst (snd (snd (fst (cplC j w₂ w₃ w₂₃ q))))
          wᵀ  = snd (snd (snd (fst (cplC j w₂ w₃ w₂₃ q))))

      -- The 2→3 leaf, split by root.
      pick : (w₂ : W₂.Wd j γ₂) (w₃ : W₃.Wd j γ₃) (w₂₃ : V₂₃.WdN j γ₂₃ w₂ w₃) → Dec (Im (W₂.root j γ₂ w₂))
           → N₂₃.⟦ B ⟧Tᴺ (V₂₃.extN j γ₂₃ w₂₃) (W₂.ev j B γ₂ c₂ w₂) (W₃.ev j B γ₃ c₃ w₃)
      pick w₂ w₃ w₂₃ (yes q) = fst (fst (pt w₂ w₃ w₂₃ q))
      pick w₂ w₃ w₂₃ (no nq) = top w₂ w₃ w₂₃ nq

      F₂₃ : (w₂ : W₂.Wd j γ₂) (w₃ : W₃.Wd j γ₃) (w₂₃ : V₂₃.WdN j γ₂₃ w₂ w₃)
          → N₂₃.⟦ B ⟧Tᴺ (V₂₃.extN j γ₂₃ w₂₃) (W₂.ev j B γ₂ c₂ w₂) (W₃.ev j B γ₃ c₃ w₃)
      F₂₃ w₂ w₃ w₂₃ = pick w₂ w₃ w₂₃ (dec (W₂.root j γ₂ w₂))

      c₂₃ : N₂₃.⟦ ΠW j B ⟧Tᴺ γ₂₃ c₂ c₃
      c₂₃ = V₂₃.lamN j B γ₂₃ c₂ c₃ F₂₃

      -- Its triangle at a 1-word: the root of the 2-word is in the image.
      triPick : (w₁ : W₁.Wd j γ₁) (w₂ : W₂.Wd j γ₂) (w₃ : W₃.Wd j γ₃)
                (w₁₂ : V₁₂.WdN j γ₁₂ w₁ w₂) (w₂₃ : V₂₃.WdN j γ₂₃ w₂ w₃) (w₁₃ : V₁₃.WdN j γ₁₃ w₁ w₃)
                (wᵀ : WdT j γᵀ w₁ w₂ w₃ w₁₂ w₂₃ w₁₃) (d : Dec (Im (W₂.root j γ₂ w₂)))
              → Q w₂ w₃ w₂₃ (pick w₂ w₃ w₂₃ d) (w₁ , w₁₂ , w₁₃ , wᵀ)
      triPick w₁ w₂ w₃ w₁₂ w₂₃ w₁₃ wᵀ (yes q) = snd (fst (pt w₂ w₃ w₂₃ q)) (w₁ , w₁₂ , w₁₃ , wᵀ)
      triPick w₁ w₂ w₃ w₁₂ w₂₃ w₁₃ wᵀ (no nq) =
        ⊥-elim (nq (W₁.root j γ₁ w₁ , N₁₂.⟦ fstW j ⟧oᴺ (V₁₂.extN j γ₁₂ w₁₂)))

      cᵀ : ⟦ ΠW j B ⟧Tᵀ γᵀ c₁ c₂ c₃ c₁₂ c₂₃ c₁₃
      cᵀ = lamT j B γᵀ c₁ c₂ c₃ c₁₂ c₁₃ F₂₃
             (λ w₁ w₂ w₃ w₁₂ w₂₃ w₁₃ wᵀ → triPick w₁ w₂ w₃ w₁₂ w₂₃ w₁₃ wᵀ (dec (W₂.root j γ₂ w₂)))

      divCell : Σ (N₂₃.⟦ ΠW j B ⟧Tᴺ γ₂₃ c₂ c₃) (λ r → ⟦ ΠW j B ⟧Tᵀ γᵀ c₁ c₂ c₃ c₁₂ r c₁₃)
      divCell = c₂₃ , cᵀ

------------------------------------------------------------------------
-- The image of fsuc on a category of elements (RestParts.Words.Res's ι, the
-- (R1) towers' inclusions): an embedding, decidable, and closed under
-- letters when nothing maps into fzero.  Div's emb, dec and clo there.

module FsucIm {n : ℕ} (W : Fin (suc n) → Set) where

  Ob Ob' : Set
  Ob  = Σ (Fin (suc n)) W
  Ob' = Σ (Fin n) (λ a → W (fsuc a))

  ι : Ob' → Ob
  ι o = fsuc (fst o) , snd o

  ImF : Ob → Set
  ImF y = Σ Ob' (λ o → ι o ≡ y)

  private
    predF : Fin n → Fin (suc n) → Fin n
    predF d fzero    = d
    predF d (fsuc i) = i

    fsuc-inj : {a b : Fin n} → _≡_ {A = Fin (suc n)} (fsuc a) (fsuc b) → a ≡ b
    fsuc-inj {a} q = ap (predF a) q

    Pre : Fin (suc n) → Set
    Pre x = Σ (Fin n) (λ b → fsuc b ≡ x)

    pre-isProp : (x : Fin (suc n)) → isProp (Pre x)
    pre-isProp x (b , e) (b' , e') = Σ-path (fsuc-inj (e ∙ sym e')) (Fin-isSet _ _ _ _)

    tr-sym : {x y : Fin (suc n)} (e : x ≡ y) (w : W y) → tr W e (tr W (sym e) w) ≡ w
    tr-sym refl w = refl

    toP : (y : Ob) → ImF y → Pre (fst y)
    toP y (o , q) = fst o , ap fst q

    fromP : (y : Ob) → Pre (fst y) → ImF y
    fromP (x , w) (b , e) = (b , tr W (sym e) w) , Σ-path e (tr-sym e w)

    ft : (y : Ob) (u : ImF y) → fromP y (toP y u) ≡ u
    ft .(fsuc b , w) ((b , w) , refl) = refl

  embF : (y : Ob) → isProp (ImF y)
  embF y u v = sym (ft y u) ∙ ap (fromP y) (pre-isProp (fst y) (toP y u) (toP y v)) ∙ ft y v

  decF : (y : Ob) → Dec (ImF y)
  decF (fzero , w)  = no (λ { (o , ()) })
  decF (fsuc a , w) = yes ((a , w) , refl)

  cloF : (H : Ob → Ob → Set) (noIn : (x d : Ob) → fst d ≡ fzero → H x d → ⊥)
         (x y : Ob) → H x y → ImF x → ImF y
  cloF H noIn x (fzero , w)  h _ = ⊥-elim (noIn x (fzero , w) refl h)
  cloF H noIn x (fsuc b , w) h _ = (b , w) , refl
