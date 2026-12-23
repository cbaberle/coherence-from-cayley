{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- A triangle of related values is determined by its first vertex, if the
-- other two vertices with their edges, and the filler, are unique.
--
-- Letters.Uniqueness.Step01 uses this for the triangles of the type of
-- arrows.
--
--   contr-back, Σ-contr, Σ-contr-pre
--                 contractibility along equivalences and under Σ;
--   TriSec.first  for any three letter types V₀ V₁ V₂, edge relations
--                 E₀₁ E₀₂ E₁₂ and a triangle relation T, laid out as the
--                 level-3 sections of a tower at a 2-face (ΠTh's nesting,
--                 judgmentally), the projection to the first letter is an
--                 equivalence when (u₁ , e₀₁) and (u₂ , e₀₂) are unique
--                 over u₀ and (e₁₂ , t) is unique over the rest;
--   PkgE          coeE and coeC (Nerve.Coercions.Pkg) are equivalences
--                 (identities at reflexive arguments);
--   TriF.funT     HomT's homT inherits TriFun (the 12-edge and the
--                 filler are unique over the rest) from Tl, at any
--                 triangles of object paths (J).
------------------------------------------------------------------------

module Cayley.Comparison.Model.Nerve.FaceLemmas where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (_≡ᵉ_ ; reflᵉ ; _≡ᶠ_ ; reflᶠ)
open import Cayley.Comparison.Model.OuterTransport using (trᵉ)
open import Cayley.Comparison.Model.Uniqueness.Step02 using (Σ-equiv)
open import Cayley.Foundations.Equivalences using (Σ-contr-fib)
open import Cayley.Comparison.Naturality.Triangles.Generic using (Tri)
open import Cayley.Comparison.Naturality.Triangles.Letters using (module HomT)
open import Cayley.Comparison.Model.Nerve.Coercions using (module Pkg)

------------------------------------------------------------------------
-- Contractibility.

id-equiv : {A : Set} → isEquiv (λ (a : A) → a)
id-equiv = qinv→isEquiv (λ z → z) (λ _ → refl) (λ _ → refl)

contr-back : {A B : Set} (f : A → B) → isEquiv f → isContr B → isContr A
contr-back f ((g , η) , _) (b₀ , h) = g b₀ , λ a → ap g (h (f a)) ∙ η a

Σ-contr : {A : Set} {B : A → Set} → isContr A → ((a : A) → isContr (B a)) → isContr (Σ A B)
Σ-contr cA cB = contr-back fst (snd (Σ-contr-fib cB)) cA

Σ-contr-pre : {A B : Set} {P : B → Set} (f : A → B) → isEquiv f → isContr (Σ B P) → isContr (Σ A (λ a → P (f a)))
Σ-contr-pre {P = P} f e c = contr-back (λ z → f (fst z) , snd z) (Σ-equiv f (λ a p → p) e (λ a → id-equiv)) c

------------------------------------------------------------------------
-- Level-3 sections at a 2-face, generically.

module TriSec {V₀ V₁ V₂ : Set} (E₀₁ : V₀ → V₁ → Set) (E₀₂ : V₀ → V₂ → Set) (E₁₂ : V₁ → V₂ → Set)
              (T : (u₀ : V₀) (u₁ : V₁) (u₂ : V₂) → E₀₁ u₀ u₁ → E₀₂ u₀ u₂ → E₁₂ u₁ u₂ → Set) where

  Q₁ : Set
  Q₁ = Σ ⊤ (λ _ → V₀ × (V₁ × (V₂ × ⊤)))

  Q₂ : Set
  Q₂ = Σ Q₁ (λ q → (E₀₁ (fst (snd q)) (fst (snd (snd q))) × (E₀₂ (fst (snd q)) (fst (snd (snd (snd q)))) × ⊤))
                 × ((E₁₂ (fst (snd (snd q))) (fst (snd (snd (snd q)))) × ⊤) × (⊤ × ⊤)))

  Rest : V₀ → Set
  Rest u₀ = Σ (Σ V₁ (E₀₁ u₀)) (λ p₁ → Σ (Σ V₂ (E₀₂ u₀)) (λ p₂ →
              Σ (E₁₂ (fst p₁) (fst p₂)) (T u₀ (fst p₁) (fst p₂) (snd p₁) (snd p₂))))

  module _ (c₀₁ : (u₀ : V₀) → isContr (Σ V₁ (E₀₁ u₀))) (c₀₂ : (u₀ : V₀) → isContr (Σ V₂ (E₀₂ u₀)))
           (c₁₂ : (u₀ : V₀) (u₁ : V₁) (u₂ : V₂) (e₀₁ : E₀₁ u₀ u₁) (e₀₂ : E₀₂ u₀ u₂)
                → isContr (Σ (E₁₂ u₁ u₂) (T u₀ u₁ u₂ e₀₁ e₀₂))) where

    rest-contr : (u₀ : V₀) → isContr (Rest u₀)
    rest-contr u₀ = Σ-contr (c₀₁ u₀) (λ p₁ → Σ-contr (c₀₂ u₀) (λ p₂ → c₁₂ u₀ (fst p₁) (fst p₂) (snd p₁) (snd p₂)))

------------------------------------------------------------------------
-- coeE and coeC are equivalences.

module PkgE {I : SSet} (Xf : I → Set) (Hf : (i : I) → Xf i → Xf i → Set)
            (mf : (i : I) (a b c : Xf i) → Hf i b c → Hf i a b → Hf i a c) where
  open Pkg Xf Hf mf

  coeE-equiv : {i i' j j' : I} (e₀ : i' ≡ᵉ i) (e₁ : j' ≡ᵉ j) (ι : Xf i → Xf j) (S : Rel i j ι) (Sm : Clo i j ι S)
               {x₀ y₀ : Xf i'} {x₁ y₁ : Xf j'} {x₀' y₀' : Xf i} {x₁' y₁' : Xf j}
               (px₀ : trᵉ Xf e₀ x₀ ≡ᶠ x₀') (py₀ : trᵉ Xf e₀ y₀ ≡ᶠ y₀') (px₁ : trᵉ Xf e₁ x₁ ≡ᶠ x₁') (py₁ : trᵉ Xf e₁ y₁ ≡ᶠ y₁')
               (p : ι x₀' ≡ x₁') (q : ι y₀' ≡ y₁')
               {u₀ : Hf i' x₀ y₀} {u₁ : Hf j' x₁ y₁} {u₀' : Hf i x₀' y₀'} {u₁' : Hf j x₁' y₁'}
               (pu₀ : trH e₀ px₀ py₀ u₀ ≡ᶠ u₀') (pu₁ : trH e₁ px₁ py₁ u₁ ≡ᶠ u₁')
             → isEquiv (coeE e₀ e₁ ι S Sm px₀ py₀ px₁ py₁ p q pu₀ pu₁)
  coeE-equiv reflᵉ reflᵉ ι S Sm reflᶠ reflᶠ reflᶠ reflᶠ p q reflᶠ reflᶠ = id-equiv

------------------------------------------------------------------------
-- TriFun at any triangles of object paths.

module TriF {Ob₁ Ob₂ Ob₃ : Set} (ι₁ : Ob₁ → Ob₂) (ι₂ : Ob₂ → Ob₃)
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
                         (Sm₁ a b c g₁₂ f₁₂) (Sm₂ (ι₁ a) (ι₁ b) (ι₁ c) g₂₃ f₂₃) (Sm₁₃ a b c g₁₃ f₁₃)) where

  open HomT ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm

  -- TriFun for Tl: the 12-edge and the filler are unique over the rest.
  TFun : Set
  TFun = (a b : Ob₁) (u₁ : H₁ a b) (u₂ : H₂ (ι₁ a) (ι₁ b)) (u₃ : H₃ (ι₂ (ι₁ a)) (ι₂ (ι₁ b)))
         (s₁₂ : S₁ a b u₁ u₂) (s₁₃ : S₁₃ a b u₁ u₃)
       → isContr (Σ (S₂ (ι₁ a) (ι₁ b) u₂ u₃) (λ s₂₃ → Tl a b u₁ u₂ u₃ s₁₂ s₂₃ s₁₃))

  funT : TFun → {x₁ y₁ : Ob₁} {x₂ y₂ : Ob₂} {x₃ y₃ : Ob₃}
         (px₁₂ : ι₁ x₁ ≡ x₂) (px₂₃ : ι₂ x₂ ≡ x₃) (px₁₃ : ι₂ (ι₁ x₁) ≡ x₃) (tx : TriO px₁₂ px₂₃ px₁₃)
         (py₁₂ : ι₁ y₁ ≡ y₂) (py₂₃ : ι₂ y₂ ≡ y₃) (py₁₃ : ι₂ (ι₁ y₁) ≡ y₃) (ty : TriO py₁₂ py₂₃ py₁₃)
         (u₁ : H₁ x₁ y₁) (u₂ : H₂ x₂ y₂) (u₃ : H₃ x₃ y₃)
         (h₁₂ : N₁₂.homN px₁₂ py₁₂ u₁ u₂) (h₁₃ : N₁₃.homN px₁₃ py₁₃ u₁ u₃)
       → isContr (Σ (N₂₃.homN px₂₃ py₂₃ u₂ u₃) (λ h₂₃ → homT px₁₂ px₂₃ px₁₃ tx py₁₂ py₂₃ py₁₃ ty u₁ u₂ u₃ h₁₂ h₂₃ h₁₃))
  funT F {x₁} {y₁} refl refl _ refl refl refl _ refl u₁ u₂ u₃ h₁₂ h₁₃ = F x₁ y₁ u₁ u₂ u₃ h₁₂ h₁₃
