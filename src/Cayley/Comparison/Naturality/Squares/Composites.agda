{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- Naturality relations along two composable maps have a unique composite at
-- every cell type and cell context, if the relations of arrows compose and
-- divide uniquely and the first is functional.
--
-- The setting is that of the ternary relation (Triangles.Main).  The
-- hypotheses on arrows are unique composites and quotients (TlC, TlD, as in
-- Squares.IdentityTowers) and F1S: each arrow of the smallest graph has a
-- contractible type of related arrows in the middle one, as for the graph of
-- a map.
--
--   piC         two out of three for one ternary relation lifts to Π:
--               if the 1→2 relation on the domain is functional and the
--               domain has quotients (D23), composites at the codomain
--               give composites of functions (the completions of a 1→3
--               pair of arguments form a contractible type);
--   cΠo, cΠhom  its instances at the object binders (TriO, singletons)
--               and at the letter binders (homT, F1S, TlD);
--   cΠW         composites at every cell type ΠW n B over a body with
--               composites (Squares.IdentityTowers.twCD), by induction on n;
--   ctxC        composites at the cell contexts Γₖ i: for every γ₁₂ and γ₂₃,
--                 Σ (γ₁₃ : N₁₃ γ₁ γ₃). ⟦ Γₖ i ⟧Cᵀ γ₁₂ γ₂₃ γ₁₃
--               is contractible; so two NatI relations along ι₁ and ι₂
--               have a unique composite along ι₂ ∘ ι₁ with its triangle.
--
-- Quotients (D23) do not lift to Π in general: along a 1→2 map that is
-- not onto, the 2→3 relation is free at the arguments outside the
-- image.  A square of peels needs them only on the image, the words that do
-- not start at the top object (Squares.Division).
------------------------------------------------------------------------

module Cayley.Comparison.Naturality.Squares.Composites where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences using (Σ-fib ; Π-contr)
open import Cayley.Correctness.Syntax.Base using (module Syntax)
open Syntax
open import Cayley.Correctness.Translation.Words using (ℕᵉ ; zero ; suc ; _▷W_ ; fstW ; ΠW)
open import Cayley.Correctness.Translation.Tower using (Lvl ; module Lvl ; tower)
open import Cayley.Correctness.Translation.Levels using (Γₖ ; Aₖ)
import Cayley.Correctness.NormalForms.Main as NC
open import Cayley.Comparison.Naturality.RestParts.FiniteProducts using (Π-isContr)
open import Cayley.Comparison.Naturality.Triangles.Generic using (Tri)
open import Cayley.Comparison.Naturality.Squares.IdentityTowers using (contr-≃ ; C13 ; D23 ; module SqTw)

------------------------------------------------------------------------
-- Contractibility.

Σ-isContr : {A : Set} {B : A → Set} → isContr A → ((a : A) → isContr (B a)) → isContr (Σ A B)
Σ-isContr {A} {B} (a₀ , ka) kb = (a₀ , fst (kb a₀)) , k
  where
    k : (x : Σ A B) → (a₀ , fst (kb a₀)) ≡ x
    k (a , b) = J' (ka a) b
      where
        J' : {a' : A} (p : a₀ ≡ a') (b' : B a') → (a₀ , fst (kb a₀)) ≡ (a' , b')
        J' refl b' = ap (λ z → a₀ , z) (snd (kb a₀) b')

singl-contr' : {A : Set} (a : A) → isContr (Σ A (λ x → x ≡ a))
singl-contr' a = (a , refl) , λ { (x , refl) → refl }

------------------------------------------------------------------------
-- Composites lift to Π over a domain whose 1→2 relation is functional
-- and which has quotients.

module PiC {A₁ A₂ A₃ : Set} {RA₁₂ : A₁ → A₂ → Set} {RA₂₃ : A₂ → A₃ → Set} {RA₁₃ : A₁ → A₃ → Set} (TA : Tri RA₁₂ RA₂₃ RA₁₃)
           {G₁ : A₁ → Set} {G₂ : A₂ → Set} {G₃ : A₃ → Set}
           {RB₁₂ : (a₁ : A₁) (a₂ : A₂) → RA₁₂ a₁ a₂ → G₁ a₁ → G₂ a₂ → Set}
           {RB₂₃ : (a₂ : A₂) (a₃ : A₃) → RA₂₃ a₂ a₃ → G₂ a₂ → G₃ a₃ → Set}
           {RB₁₃ : (a₁ : A₁) (a₃ : A₃) → RA₁₃ a₁ a₃ → G₁ a₁ → G₃ a₃ → Set}
           (TB : (a₁ : A₁) (a₂ : A₂) (a₃ : A₃) (a₁₂ : RA₁₂ a₁ a₂) (a₂₃ : RA₂₃ a₂ a₃) (a₁₃ : RA₁₃ a₁ a₃) → TA a₁ a₂ a₃ a₁₂ a₂₃ a₁₃
               → Tri (RB₁₂ a₁ a₂ a₁₂) (RB₂₃ a₂ a₃ a₂₃) (RB₁₃ a₁ a₃ a₁₃)) where

  ΠR₁₂ : ((a : A₁) → G₁ a) → ((a : A₂) → G₂ a) → Set
  ΠR₁₂ f₁ f₂ = (a₁ : A₁) (a₂ : A₂) (a₁₂ : RA₁₂ a₁ a₂) → RB₁₂ a₁ a₂ a₁₂ (f₁ a₁) (f₂ a₂)

  ΠR₂₃ : ((a : A₂) → G₂ a) → ((a : A₃) → G₃ a) → Set
  ΠR₂₃ f₂ f₃ = (a₂ : A₂) (a₃ : A₃) (a₂₃ : RA₂₃ a₂ a₃) → RB₂₃ a₂ a₃ a₂₃ (f₂ a₂) (f₃ a₃)

  ΠR₁₃ : ((a : A₁) → G₁ a) → ((a : A₃) → G₃ a) → Set
  ΠR₁₃ f₁ f₃ = (a₁ : A₁) (a₃ : A₃) (a₁₃ : RA₁₃ a₁ a₃) → RB₁₃ a₁ a₃ a₁₃ (f₁ a₁) (f₃ a₃)

  ΠT : Tri ΠR₁₂ ΠR₂₃ ΠR₁₃
  ΠT f₁ f₂ f₃ f₁₂ f₂₃ f₁₃ =
    (a₁ : A₁) (a₂ : A₂) (a₃ : A₃) (a₁₂ : RA₁₂ a₁ a₂) (a₂₃ : RA₂₃ a₂ a₃) (a₁₃ : RA₁₃ a₁ a₃) (aᵀ : TA a₁ a₂ a₃ a₁₂ a₂₃ a₁₃)
    → TB a₁ a₂ a₃ a₁₂ a₂₃ a₁₃ aᵀ (f₁ a₁) (f₂ a₂) (f₃ a₃) (f₁₂ a₁ a₂ a₁₂) (f₂₃ a₂ a₃ a₂₃) (f₁₃ a₁ a₃ a₁₃)

  module _ (F12 : (a₁ : A₁) → isContr (Σ A₂ (RA₁₂ a₁))) (DA : D23 TA)
           (CB : (a₁ : A₁) (a₂ : A₂) (a₃ : A₃) (a₁₂ : RA₁₂ a₁ a₂) (a₂₃ : RA₂₃ a₂ a₃) (a₁₃ : RA₁₃ a₁ a₃)
                 (aᵀ : TA a₁ a₂ a₃ a₁₂ a₂₃ a₁₃) → C13 (TB a₁ a₂ a₃ a₁₂ a₂₃ a₁₃ aᵀ)) where

    -- The completions of a 1→3 pair of arguments.
    Cp : (a₁ : A₁) (a₃ : A₃) → RA₁₃ a₁ a₃ → Set
    Cp a₁ a₃ a₁₃ = Σ (Σ A₂ (RA₁₂ a₁)) (λ p → Σ (RA₂₃ (fst p) a₃) (λ a₂₃ → TA a₁ (fst p) a₃ (snd p) a₂₃ a₁₃))

    cpC : (a₁ : A₁) (a₃ : A₃) (a₁₃ : RA₁₃ a₁ a₃) → isContr (Cp a₁ a₃ a₁₃)
    cpC a₁ a₃ a₁₃ = Σ-isContr (F12 a₁) (λ p → DA a₁ (fst p) a₃ (snd p) a₁₃)

    module At (f₁ : (a : A₁) → G₁ a) (f₂ : (a : A₂) → G₂ a) (f₃ : (a : A₃) → G₃ a) (f₁₂ : ΠR₁₂ f₁ f₂) (f₂₃ : ΠR₂₃ f₂ f₃) where

      Q : (a₁ : A₁) (a₃ : A₃) (a₁₃ : RA₁₃ a₁ a₃) → RB₁₃ a₁ a₃ a₁₃ (f₁ a₁) (f₃ a₃) → Cp a₁ a₃ a₁₃ → Set
      Q a₁ a₃ a₁₃ b c =
        TB a₁ (fst (fst c)) a₃ (snd (fst c)) (fst (snd c)) a₁₃ (snd (snd c)) (f₁ a₁) (f₂ (fst (fst c))) (f₃ a₃)
           (f₁₂ a₁ (fst (fst c)) (snd (fst c))) (f₂₃ (fst (fst c)) a₃ (fst (snd c))) b

      -- Pointwise: a composite at (a₁, a₃, a₁₃) with its triangles at
      -- every completion is one at the centre.
      pt : (a₁ : A₁) (a₃ : A₃) (a₁₃ : RA₁₃ a₁ a₃)
         → isContr (Σ (RB₁₃ a₁ a₃ a₁₃ (f₁ a₁) (f₃ a₃)) (λ b → (c : Cp a₁ a₃ a₁₃) → Q a₁ a₃ a₁₃ b c))
      pt a₁ a₃ a₁₃ =
        contr-≃ (Σ-fib (λ b → Π-contr {D = Q a₁ a₃ a₁₃ b} (cpC a₁ a₃ a₁₃)))
          (CB a₁ (fst (fst c₀)) a₃ (snd (fst c₀)) (fst (snd c₀)) a₁₃ (snd (snd c₀))
              (f₁ a₁) (f₂ (fst (fst c₀))) (f₃ a₃) (f₁₂ a₁ (fst (fst c₀)) (snd (fst c₀))) (f₂₃ (fst (fst c₀)) a₃ (fst (snd c₀))))
        where c₀ = fst (cpC a₁ a₃ a₁₃)

      -- Σ of a Π is a Π of Σ's, with the arguments reordered.
      ac : Σ (ΠR₁₃ f₁ f₃) (ΠT f₁ f₂ f₃ f₁₂ f₂₃)
         ≃ ((a₁ : A₁) (a₃ : A₃) (a₁₃ : RA₁₃ a₁ a₃)
            → Σ (RB₁₃ a₁ a₃ a₁₃ (f₁ a₁) (f₃ a₃)) (λ b → (c : Cp a₁ a₃ a₁₃) → Q a₁ a₃ a₁₃ b c))
      ac = to , qinv→isEquiv from (λ _ → refl) (λ _ → refl)
        where
          to : Σ (ΠR₁₃ f₁ f₃) (ΠT f₁ f₂ f₃ f₁₂ f₂₃)
             → ((a₁ : A₁) (a₃ : A₃) (a₁₃ : RA₁₃ a₁ a₃)
                → Σ (RB₁₃ a₁ a₃ a₁₃ (f₁ a₁) (f₃ a₃)) (λ b → (c : Cp a₁ a₃ a₁₃) → Q a₁ a₃ a₁₃ b c))
          to (f₁₃ , φ) a₁ a₃ a₁₃ = f₁₃ a₁ a₃ a₁₃ , λ c → φ a₁ (fst (fst c)) a₃ (snd (fst c)) (fst (snd c)) a₁₃ (snd (snd c))
          from : ((a₁ : A₁) (a₃ : A₃) (a₁₃ : RA₁₃ a₁ a₃)
                  → Σ (RB₁₃ a₁ a₃ a₁₃ (f₁ a₁) (f₃ a₃)) (λ b → (c : Cp a₁ a₃ a₁₃) → Q a₁ a₃ a₁₃ b c))
               → Σ (ΠR₁₃ f₁ f₃) (ΠT f₁ f₂ f₃ f₁₂ f₂₃)
          from ψ = (λ a₁ a₃ a₁₃ → fst (ψ a₁ a₃ a₁₃))
                 , λ a₁ a₂ a₃ a₁₂ a₂₃ a₁₃ aᵀ → snd (ψ a₁ a₃ a₁₃) ((a₂ , a₁₂) , a₂₃ , aᵀ)

      comp : isContr (Σ (ΠR₁₃ f₁ f₃) (ΠT f₁ f₂ f₃ f₁₂ f₂₃))
      comp = contr-≃ ac (Π-isContr λ a₁ → Π-isContr λ a₃ → Π-isContr λ a₁₃ → pt a₁ a₃ a₁₃)

    piC : C13 ΠT
    piC f₁ f₂ f₃ f₁₂ f₂₃ = At.comp f₁ f₂ f₃ f₁₂ f₂₃

------------------------------------------------------------------------
-- The instances over NatTri's model.

module SqPi {Ob₁ Ob₂ Ob₃ : Set} (ι₁ : Ob₁ → Ob₂) (ι₂ : Ob₂ → Ob₃)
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
       -- two out of three at the letters, and the 1→2 letter relation functional
       (TlC : (a b : Ob₁) → C13 (Tl a b))
       (TlD : (a b : Ob₁) → D23 (Tl a b))
       (F1S : (a b : Ob₁) (u₁ : H₁ a b) → isContr (Σ (H₂ (ι₁ a) (ι₁ b)) (S₁ a b u₁))) where

  open SqTw ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm TlC TlD public

  -- The object binders.
  oF12 : (o₁ : Ob₁) → isContr (Σ Ob₂ (λ o₂ → ι₁ o₁ ≡ o₂))
  oF12 o₁ = singl-contr (ι₁ o₁)

  triE : {o₁ : Ob₁} {o₃ : Ob₃} (p₁₃ p₂₃ : ι₂ (ι₁ o₁) ≡ o₃) → TriO {o₁} {ι₁ o₁} {o₃} refl p₂₃ p₁₃ ≃ (p₂₃ ≡ p₁₃)
  triE p₁₃ refl = ≃-refl

  oD23 : D23 {R₁₂ = λ o₁ o₂ → ι₁ o₁ ≡ o₂} {R₂₃ = λ o₂ o₃ → ι₂ o₂ ≡ o₃} {R₁₃ = λ o₁ o₃ → ι₂ (ι₁ o₁) ≡ o₃}
             (λ o₁ o₂ o₃ p₁₂ p₂₃ p₁₃ → TriO p₁₂ p₂₃ p₁₃)
  oD23 o₁ _ o₃ refl p₁₃ = contr-≃ (Σ-fib (triE p₁₃)) (singl-contr' p₁₃)

  -- The letter binders.
  homF12 : {x₁ y₁ : Ob₁} {x₂ y₂ : Ob₂} (px : ι₁ x₁ ≡ x₂) (py : ι₁ y₁ ≡ y₂) (u₁ : H₁ x₁ y₁)
         → isContr (Σ (H₂ x₂ y₂) (N₁₂.homN px py u₁))
  homF12 refl refl u₁ = F1S _ _ u₁

  ----------------------------------------------------------------------
  -- Composites at Πo, at Π over a letter, at the cells, and at the cell
  -- contexts.

  cΠo : {Γ : Con} (B : Ty (Γ ▷o))
      → ({y₁ : I₁.⟦ Γ ▷o ⟧C} {y₂ : I₂.⟦ Γ ▷o ⟧C} {y₃ : I₃.⟦ Γ ▷o ⟧C}
         {y₁₂ : N₁₂.⟦ Γ ▷o ⟧Cᴺ y₁ y₂} {y₂₃ : N₂₃.⟦ Γ ▷o ⟧Cᴺ y₂ y₃} {y₁₃ : N₁₃.⟦ Γ ▷o ⟧Cᴺ y₁ y₃}
         (yᵀ : ⟦ Γ ▷o ⟧Cᵀ y₁ y₂ y₃ y₁₂ y₂₃ y₁₃) → C13 (⟦ B ⟧Tᵀ yᵀ))
      → {γ₁ : I₁.⟦ Γ ⟧C} {γ₂ : I₂.⟦ Γ ⟧C} {γ₃ : I₃.⟦ Γ ⟧C}
        {γ₁₂ : N₁₂.⟦ Γ ⟧Cᴺ γ₁ γ₂} {γ₂₃ : N₂₃.⟦ Γ ⟧Cᴺ γ₂ γ₃} {γ₁₃ : N₁₃.⟦ Γ ⟧Cᴺ γ₁ γ₃} (γᵀ : ⟦ Γ ⟧Cᵀ γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃)
      → C13 (⟦ Πo B ⟧Tᵀ γᵀ)
  cΠo {Γ} B cB {γ₁} {γ₂} {γ₃} {γ₁₂} {γ₂₃} {γ₁₃} γᵀ =
    PiC.piC {A₁ = Ob₁} {Ob₂} {Ob₃} {λ o₁ o₂ → ι₁ o₁ ≡ o₂} {λ o₂ o₃ → ι₂ o₂ ≡ o₃} {λ o₁ o₃ → ι₂ (ι₁ o₁) ≡ o₃}
            (λ o₁ o₂ o₃ p₁₂ p₂₃ p₁₃ → TriO p₁₂ p₂₃ p₁₃)
            {λ o → I₁.⟦ B ⟧T (γ₁ , o)} {λ o → I₂.⟦ B ⟧T (γ₂ , o)} {λ o → I₃.⟦ B ⟧T (γ₃ , o)}
            {λ o₁ o₂ p₁₂ → N₁₂.⟦ B ⟧Tᴺ {γ₁ , o₁} {γ₂ , o₂} (γ₁₂ , p₁₂)}
            {λ o₂ o₃ p₂₃ → N₂₃.⟦ B ⟧Tᴺ {γ₂ , o₂} {γ₃ , o₃} (γ₂₃ , p₂₃)}
            {λ o₁ o₃ p₁₃ → N₁₃.⟦ B ⟧Tᴺ {γ₁ , o₁} {γ₃ , o₃} (γ₁₃ , p₁₃)}
            (λ o₁ o₂ o₃ p₁₂ p₂₃ p₁₃ pᵀ → ⟦ B ⟧Tᵀ {γ₁ , o₁} {γ₂ , o₂} {γ₃ , o₃} {γ₁₂ , p₁₂} {γ₂₃ , p₂₃} {γ₁₃ , p₁₃} (γᵀ , pᵀ))
            oF12 oD23 (λ o₁ o₂ o₃ p₁₂ p₂₃ p₁₃ pᵀ → cB {γ₁ , o₁} {γ₂ , o₂} {γ₃ , o₃} {γ₁₂ , p₁₂} {γ₂₃ , p₂₃} {γ₁₃ , p₁₃} (γᵀ , pᵀ))

  cΠhom : {Γ : Con} (c d : Obj Γ) (B : Ty (Γ ▷ hom c d))
        → ({y₁ : I₁.⟦ Γ ▷ hom c d ⟧C} {y₂ : I₂.⟦ Γ ▷ hom c d ⟧C} {y₃ : I₃.⟦ Γ ▷ hom c d ⟧C}
           {y₁₂ : N₁₂.⟦ Γ ▷ hom c d ⟧Cᴺ y₁ y₂} {y₂₃ : N₂₃.⟦ Γ ▷ hom c d ⟧Cᴺ y₂ y₃} {y₁₃ : N₁₃.⟦ Γ ▷ hom c d ⟧Cᴺ y₁ y₃}
           (yᵀ : ⟦ Γ ▷ hom c d ⟧Cᵀ y₁ y₂ y₃ y₁₂ y₂₃ y₁₃) → C13 (⟦ B ⟧Tᵀ yᵀ))
        → {γ₁ : I₁.⟦ Γ ⟧C} {γ₂ : I₂.⟦ Γ ⟧C} {γ₃ : I₃.⟦ Γ ⟧C}
          {γ₁₂ : N₁₂.⟦ Γ ⟧Cᴺ γ₁ γ₂} {γ₂₃ : N₂₃.⟦ Γ ⟧Cᴺ γ₂ γ₃} {γ₁₃ : N₁₃.⟦ Γ ⟧Cᴺ γ₁ γ₃} (γᵀ : ⟦ Γ ⟧Cᵀ γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃)
        → C13 (⟦ Π (hom c d) B ⟧Tᵀ γᵀ)
  cΠhom {Γ} c d B cB {γ₁} {γ₂} {γ₃} {γ₁₂} {γ₂₃} {γ₁₃} γᵀ =
    PiC.piC (⟦ hom c d ⟧Tᵀ γᵀ)
            {λ u → I₁.⟦ B ⟧T (γ₁ , u)} {λ u → I₂.⟦ B ⟧T (γ₂ , u)} {λ u → I₃.⟦ B ⟧T (γ₃ , u)}
            {λ u₁ u₂ u₁₂ → N₁₂.⟦ B ⟧Tᴺ {γ₁ , u₁} {γ₂ , u₂} (γ₁₂ , u₁₂)}
            {λ u₂ u₃ u₂₃ → N₂₃.⟦ B ⟧Tᴺ {γ₂ , u₂} {γ₃ , u₃} (γ₂₃ , u₂₃)}
            {λ u₁ u₃ u₁₃ → N₁₃.⟦ B ⟧Tᴺ {γ₁ , u₁} {γ₃ , u₃} (γ₁₃ , u₁₃)}
            (λ u₁ u₂ u₃ u₁₂ u₂₃ u₁₃ uᵀ → ⟦ B ⟧Tᵀ {γ₁ , u₁} {γ₂ , u₂} {γ₃ , u₃} {γ₁₂ , u₁₂} {γ₂₃ , u₂₃} {γ₁₃ , u₁₃} (γᵀ , uᵀ))
            (homF12 (N₁₂.⟦ c ⟧oᴺ γ₁₂) (N₁₂.⟦ d ⟧oᴺ γ₁₂))
            (snd (homCD (N₁₂.⟦ c ⟧oᴺ γ₁₂) (N₂₃.⟦ c ⟧oᴺ γ₂₃) (N₁₃.⟦ c ⟧oᴺ γ₁₃) (⟦ c ⟧oᵀ γᵀ)
                        (N₁₂.⟦ d ⟧oᴺ γ₁₂) (N₂₃.⟦ d ⟧oᴺ γ₂₃) (N₁₃.⟦ d ⟧oᴺ γ₁₃) (⟦ d ⟧oᵀ γᵀ)))
            (λ u₁ u₂ u₃ u₁₂ u₂₃ u₁₃ uᵀ → cB {γ₁ , u₁} {γ₂ , u₂} {γ₃ , u₃} {γ₁₂ , u₁₂} {γ₂₃ , u₂₃} {γ₁₃ , u₁₃} (γᵀ , uᵀ))

  cΠW : {Γ : Con} (n : ℕᵉ) (B : Ty (Γ ▷W n))
      → ({y₁ : I₁.⟦ Γ ▷W n ⟧C} {y₂ : I₂.⟦ Γ ▷W n ⟧C} {y₃ : I₃.⟦ Γ ▷W n ⟧C}
         {y₁₂ : N₁₂.⟦ Γ ▷W n ⟧Cᴺ y₁ y₂} {y₂₃ : N₂₃.⟦ Γ ▷W n ⟧Cᴺ y₂ y₃} {y₁₃ : N₁₃.⟦ Γ ▷W n ⟧Cᴺ y₁ y₃}
         (yᵀ : ⟦ Γ ▷W n ⟧Cᵀ y₁ y₂ y₃ y₁₂ y₂₃ y₁₃) → C13 (⟦ B ⟧Tᵀ yᵀ))
      → {γ₁ : I₁.⟦ Γ ⟧C} {γ₂ : I₂.⟦ Γ ⟧C} {γ₃ : I₃.⟦ Γ ⟧C}
        {γ₁₂ : N₁₂.⟦ Γ ⟧Cᴺ γ₁ γ₂} {γ₂₃ : N₂₃.⟦ Γ ⟧Cᴺ γ₂ γ₃} {γ₁₃ : N₁₃.⟦ Γ ⟧Cᴺ γ₁ γ₃} (γᵀ : ⟦ Γ ⟧Cᵀ γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃)
      → C13 (⟦ ΠW n B ⟧Tᵀ γᵀ)
  cΠW zero B cB γᵀ =
    cΠo (Πo (Πo (Π (hom (oso oz) oz) (Π (hom (os (oso (oso oz))) (os (oso oz))) B))))
      (λ y₁ᵀ → cΠo (Πo (Π (hom (oso oz) oz) (Π (hom (os (oso (oso oz))) (os (oso oz))) B)))
        (λ y₂ᵀ → cΠo (Π (hom (oso oz) oz) (Π (hom (os (oso (oso oz))) (os (oso oz))) B))
          (λ y₃ᵀ → cΠhom (oso oz) oz (Π (hom (os (oso (oso oz))) (os (oso oz))) B)
            (λ y₄ᵀ → cΠhom (os (oso (oso oz))) (os (oso oz)) B cB y₄ᵀ) y₃ᵀ) y₂ᵀ) y₁ᵀ) γᵀ
  cΠW (suc n) B cB γᵀ =
    cΠW n (Πo (Π (hom oz (oso (fstW n))) B))
      (λ yᵀ → cΠo (Π (hom oz (oso (fstW n))) B) (λ y'ᵀ → cΠhom oz (oso (fstW n)) B cB y'ᵀ) yᵀ) γᵀ

  -- The cells of level i.
  cellC : (i : ℕᵉ) {γ₁ : I₁.⟦ Γₖ i ⟧C} {γ₂ : I₂.⟦ Γₖ i ⟧C} {γ₃ : I₃.⟦ Γₖ i ⟧C}
          {γ₁₂ : N₁₂.⟦ Γₖ i ⟧Cᴺ γ₁ γ₂} {γ₂₃ : N₂₃.⟦ Γₖ i ⟧Cᴺ γ₂ γ₃} {γ₁₃ : N₁₃.⟦ Γₖ i ⟧Cᴺ γ₁ γ₃} (γᵀ : ⟦ Γₖ i ⟧Cᵀ γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃)
        → C13 (⟦ Aₖ i ⟧Tᵀ γᵀ)
  cellC i γᵀ = cΠW (Lvl.m (tower i)) (Lvl.B (tower i)) (λ yᵀ → fst (twCD (NC.bodyTw i) yᵀ)) γᵀ

  -- The cell contexts.
  ctxC : (i : ℕᵉ) {γ₁ : I₁.⟦ Γₖ i ⟧C} {γ₂ : I₂.⟦ Γₖ i ⟧C} {γ₃ : I₃.⟦ Γₖ i ⟧C}
         (γ₁₂ : N₁₂.⟦ Γₖ i ⟧Cᴺ γ₁ γ₂) (γ₂₃ : N₂₃.⟦ Γₖ i ⟧Cᴺ γ₂ γ₃)
       → isContr (Σ (N₁₃.⟦ Γₖ i ⟧Cᴺ γ₁ γ₃) (⟦ Γₖ i ⟧Cᵀ γ₁ γ₂ γ₃ γ₁₂ γ₂₃))
  ctxC zero    γ₁₂ γ₂₃ = (tt , tt) , λ { (tt , tt) → refl }
  ctxC (suc i) {γ₁ , a₁} {γ₂ , a₂} {γ₃ , a₃} (γ₁₂ , a₁₂) (γ₂₃ , a₂₃) =
    contr-≃ re (Σ-isContr (ctxC i γ₁₂ γ₂₃) (λ p → cellC i (snd p) a₁ a₂ a₃ a₁₂ a₂₃))
    where
      re : Σ (N₁₃.⟦ Γₖ (suc i) ⟧Cᴺ (γ₁ , a₁) (γ₃ , a₃)) (⟦ Γₖ (suc i) ⟧Cᵀ (γ₁ , a₁) (γ₂ , a₂) (γ₃ , a₃) (γ₁₂ , a₁₂) (γ₂₃ , a₂₃))
         ≃ Σ (Σ (N₁₃.⟦ Γₖ i ⟧Cᴺ γ₁ γ₃) (⟦ Γₖ i ⟧Cᵀ γ₁ γ₂ γ₃ γ₁₂ γ₂₃))
             (λ p → Σ (N₁₃.⟦ Aₖ i ⟧Tᴺ (fst p) a₁ a₃) (⟦ Aₖ i ⟧Tᵀ (snd p) a₁ a₂ a₃ a₁₂ a₂₃))
      re = (λ { ((γ₁₃ , a₁₃) , (γᵀ , aᵀ)) → (γ₁₃ , γᵀ) , (a₁₃ , aᵀ) })
         , qinv→isEquiv (λ { ((γ₁₃ , γᵀ) , (a₁₃ , aᵀ)) → (γ₁₃ , a₁₃) , (γᵀ , aᵀ) }) (λ _ → refl) (λ _ → refl)
