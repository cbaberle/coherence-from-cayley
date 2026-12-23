{-# OPTIONS --two-level --without-K #-}

------------------------------------------------------------------------
-- Applying a term to a word commutes with substitution.
--
-- appLN: appL m P₁ t₁ [ liftW m Q ] ≅ appL m P₂ t₂ whenever P₁ ∘ Q ≈s P₂
-- and t₁ [ Q ] ≅ t₂ (naturality and congruence at once), one binder at
-- a time (ON, LN), with the lifted substitutions composed along the way
-- (liftWF).  This compares the application of a cell in the body of the next
-- cell type (u in Translation.Tower) with the application of the
-- J-extension's function to the chain's word (appE in
-- Translation.CellExtension), in the base case.
------------------------------------------------------------------------

module Cayley.Correctness.Translation.ApplicationNaturality where

open import Agda.Primitive
open import Agda.Builtin.Equality
open import Cayley.Correctness.Syntax.Base
open Syntax
open import Cayley.Correctness.Syntax.Conversions
open import Cayley.Correctness.Translation.ConversionLemmas
open import Cayley.Correctness.Translation.Words
open import Cayley.Correctness.Translation.Application using (lo ; ll ; appL ; ↑o∘↑o ; ↑oC ; wk↑↑ ; unlamo≅ ; unlam≅)

-- Through an object binder.
module ON {X Z₁ Z₂ : Con} (L : Sub Z₁ X) (L' : Sub Z₂ Z₁) (M : Sub Z₂ X) (nL : L ∘ L' ≈s M) where

  nxt : (L ↑o) ∘ (L' ↑o) ≈s M ↑o
  nxt = ↑o∘↑o ∙s ↑oC nL

  lay : {C : Ty (X ▷o)} (t : Tm Z₁ (Πo C [ L ]T)) (t' : Tm Z₂ (Πo C [ M ]T))
      → t [ L' ]t ≅ t' → lo L t [ L' ↑o ]t ≅ lo M t'
  lay t t' h = ≈t→≅ unlamo[] ≅∙ unlamo≅ (tr≈ [∘] ([≈s] nxt)) (≅coe ≅∙ ≅[] ≅coe ≅∙ h ≅∙ ≅sym ≅coe)

-- Through a letter binder.
module LN {X Z₁ Z₂ : Con} {A : Ty X} (L : Sub Z₁ X) {A₁ : Ty Z₁} (e : A₁ ≈ A [ L ]T)
          (L' : Sub Z₂ Z₁) {A₂ : Ty Z₂} (e' : A₂ ≈ A₁ [ L' ]T)
          (M : Sub Z₂ X) (e'' : A₂ ≈ A [ M ]T) (nL : L ∘ L' ≈s M) where

  d : A [ L ]T [ L' ]T ≈ A [ M ]T
  d = tr≈ [∘] ([≈s] nL)

  Q' : (_↑ {A = A} L) ∘ (_↑ {A = A [ L ]T} L') ≈s (_↑ {A = A} M) ∘ cc d
  Q' = ≈sV (wk↑↑ ∙s ∘C nL refl≈s ∙s sym≈s (sym≈s ∘∘ ∙s ∘C wk∘↑ refl≈s ∙s ∘∘ ∙s ∘C refl≈s wk∘,))
           (≅sym ≅[∘] ≅∙ ≅[] ≅vz↑ ≅∙ ≅vz↑ ≅∙ ≅sym (≅sym ≅[∘] ≅∙ ≅[] ≅vz↑ ≅∙ ≅vzcc))

  E : {C : Ty (X ▷ A)} → C [ L ↑ ]T [ L' ↑ ]T ≈ C [ M ↑ ]T [ wk , coe ([]≈ d) vz ]T
  E = tr≈ [∘] (tr≈ ([≈s] Q') (sym≈ [∘]))

  e₂ : A₂ ≈ A [ L ]T [ L' ]T
  e₂ = tr≈ e' ([]≈ e)

  R₀ : cc e ∘ (_↑ {A = A₁} L' ∘ cc e') ≈s (_↑ {A = A [ L ]T} L') ∘ cc e₂
  R₀ = ≈sV (wkcc ∙s sym≈s ∘∘ ∙s ∘C wk∘↑ refl≈s ∙s ∘∘ ∙s ∘C refl≈s wk∘,
            ∙s sym≈s (sym≈s ∘∘ ∙s ∘C wk∘↑ refl≈s ∙s ∘∘ ∙s ∘C refl≈s wk∘,))
           (vzcc∘ ≅∙ ≅sym ≅[∘] ≅∙ ≅[] ≅vz↑ ≅∙ ≅vzcc ≅∙ ≅sym (≅sym ≅[∘] ≅∙ ≅[] ≅vz↑ ≅∙ ≅vzcc))

  nxt : (L ↑ ∘ cc e) ∘ (L' ↑ ∘ cc e') ≈s M ↑ ∘ cc e''
  nxt = ∘∘ ∙s ∘C refl≈s R₀ ∙s sym≈s ∘∘ ∙s ∘C Q' refl≈s ∙s ∘∘ ∙s ∘C refl≈s cc∘cc

  lay : {C : Ty (X ▷ A)} (t : Tm Z₁ (Π A C [ L ]T)) (t' : Tm Z₂ (Π A C [ M ]T))
      → t [ L' ]t ≅ t' → ll L e t [ L' ↑ ∘ cc e' ]t ≅ ll M e'' t'
  lay t t' h =
    ≅[] ≅coe ≅∙ ≅[∘] ≅∙ ≅[≈s] R₀ ≅∙ ≅sym ≅[∘] ≅∙ ≅[] (≈t→≅ unlam[])
    ≅∙ ≅[≈s] (sym≈s cc∘cc) ≅∙ ≅sym ≅[∘]
    ≅∙ ≅[] (unlam≅ d E (≅coe ≅∙ ≅[] ≅coe ≅∙ h ≅∙ ≅sym ≅coe))
    ≅∙ ≅sym ≅coe

------------------------------------------------------------------------
-- Along the word.

module _ {Γ Y₁ Y₂ : Con} where

  liftWF : (m : ℕᵉ) (P₁ : Sub Y₁ Γ) (Q : Sub Y₂ Y₁) (P₂ : Sub Y₂ Γ) → P₁ ∘ Q ≈s P₂
         → liftW m P₁ ∘ liftW m Q ≈s liftW m P₂
  liftWF zero P₁ Q P₂ nP = n₅
    where
      n₁ = ON.nxt P₁ Q P₂ nP
      n₂ = ON.nxt (P₁ ↑o) (Q ↑o) (P₂ ↑o) n₁
      n₃ = ON.nxt (P₁ ↑o ↑o) (Q ↑o ↑o) (P₂ ↑o ↑o) n₂
      n₄ = LN.nxt (P₁ ↑o ↑o ↑o) (sym≈ hom[]) (Q ↑o ↑o ↑o) (sym≈ hom[]) (P₂ ↑o ↑o ↑o) (sym≈ hom[]) n₃
      n₅ = LN.nxt ((P₁ ↑o ↑o ↑o) ↑ ∘ cc (sym≈ hom[])) (sym≈ hom[]) ((Q ↑o ↑o ↑o) ↑ ∘ cc (sym≈ hom[])) (sym≈ hom[])
                  ((P₂ ↑o ↑o ↑o) ↑ ∘ cc (sym≈ hom[])) (sym≈ hom[]) n₄
  liftWF (suc m) P₁ Q P₂ nP =
    LN.nxt (liftW m P₁ ↑o) (eW m P₁) (liftW m Q ↑o) (eW m Q) (liftW m P₂ ↑o) (eW m P₂)
           (ON.nxt (liftW m P₁) (liftW m Q) (liftW m P₂) (liftWF m P₁ Q P₂ nP))

  appLN : (m : ℕᵉ) {B : Ty (Γ ▷W m)} (P₁ : Sub Y₁ Γ) (t₁ : Tm Y₁ (ΠW m B [ P₁ ]T))
          (Q : Sub Y₂ Y₁) (P₂ : Sub Y₂ Γ) (t₂ : Tm Y₂ (ΠW m B [ P₂ ]T))
        → P₁ ∘ Q ≈s P₂ → t₁ [ Q ]t ≅ t₂ → appL m P₁ t₁ [ liftW m Q ]t ≅ appL m P₂ t₂
  appLN zero P₁ t₁ Q P₂ t₂ nP h = p₅
    where
      n₁ = ON.nxt P₁ Q P₂ nP
      n₂ = ON.nxt (P₁ ↑o) (Q ↑o) (P₂ ↑o) n₁
      n₃ = ON.nxt (P₁ ↑o ↑o) (Q ↑o ↑o) (P₂ ↑o ↑o) n₂
      n₄ = LN.nxt (P₁ ↑o ↑o ↑o) (sym≈ hom[]) (Q ↑o ↑o ↑o) (sym≈ hom[]) (P₂ ↑o ↑o ↑o) (sym≈ hom[]) n₃
      p₁ = ON.lay P₁ Q P₂ nP t₁ t₂ h
      p₂ = ON.lay (P₁ ↑o) (Q ↑o) (P₂ ↑o) n₁ _ _ p₁
      p₃ = ON.lay (P₁ ↑o ↑o) (Q ↑o ↑o) (P₂ ↑o ↑o) n₂ _ _ p₂
      p₄ = LN.lay (P₁ ↑o ↑o ↑o) (sym≈ hom[]) (Q ↑o ↑o ↑o) (sym≈ hom[]) (P₂ ↑o ↑o ↑o) (sym≈ hom[]) n₃ _ _ p₃
      p₅ = LN.lay ((P₁ ↑o ↑o ↑o) ↑ ∘ cc (sym≈ hom[])) (sym≈ hom[]) ((Q ↑o ↑o ↑o) ↑ ∘ cc (sym≈ hom[])) (sym≈ hom[])
                  ((P₂ ↑o ↑o ↑o) ↑ ∘ cc (sym≈ hom[])) (sym≈ hom[]) n₄ _ _ p₄
  appLN (suc m) P₁ t₁ Q P₂ t₂ nP h =
    LN.lay (liftW m P₁ ↑o) (eW m P₁) (liftW m Q ↑o) (eW m Q) (liftW m P₂ ↑o) (eW m P₂)
           (ON.nxt (liftW m P₁) (liftW m Q) (liftW m P₂) (liftWF m P₁ Q P₂ nP)) _ _
           (ON.lay (liftW m P₁) (liftW m Q) (liftW m P₂) (liftWF m P₁ Q P₂ nP) _ _ (appLN m P₁ t₁ Q P₂ t₂ nP h))
