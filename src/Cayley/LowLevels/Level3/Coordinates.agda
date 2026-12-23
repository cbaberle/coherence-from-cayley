{-# OPTIONS --without-K #-}

------------------------------------------------------------------------
-- Structures of levels 1, 2, and 3 in coordinates: a composition law, a
-- functoriality witness for its Cayley map, a hexagon filler, and a filler
-- of the multiplihedron.
--
--   C₁  : S 1 G ≃ Σ m. isFunctor (L m) m fc
--   C₂  : S 2 G ≃ Σ m. Σ φ. Hex' (L m) m fc φ (hA φ) refl
--   S₃c : S 3 G ≃ Σ m. Σ φ. Σ h. J₄ᶜ m φ h
--
-- The coordinates of s₂ are those that Level3.Clause1 reads off it (φ* and
-- T₁h in Level3.ClauseCompatibility), and the fibre over them is the
-- multiplihedron for the Cayley map (T₂ᶜ there).  Through hA and HexPent
-- (Level2.Correctness), (φ , h) is the same as an associator and a
-- pentagonator: C₂' and S₃c'.
------------------------------------------------------------------------

module Cayley.LowLevels.Level3.Coordinates (Ob : Set) where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences
open import Cayley.Collage.Base
open import Cayley.Recursion.Structures Ob
open import Cayley.LowLevels.Level1 Ob using (isFunctor ; Assoc ; Top₀E)
open import Cayley.LowLevels.Level2.CoreLemma Ob using (Hex')
import Cayley.LowLevels.Level2.Correctness as A2
import Cayley.LowLevels.Level3.TopEnd as LTo
import Cayley.LowLevels.Level3.BaseFibration as LO
import Cayley.LowLevels.Level3.Clause1 as LCl
import Cayley.LowLevels.Level3.Clause2 as LL
import Cayley.LowLevels.Level3.ClauseCompatibility as LB
open import Cayley.Foundations.SigmaSplitting using (≃-htpy)

module _ {G : Graph} where

  private
    fcG = famcomp (YonP G)
    rA  = LTo.reflA Ob (YonP G)

    Σ-assoc : {A : Set ℓ} {B : A → Set ℓ'} {C : Σ A B → Set ℓ''}
            → Σ (Σ A B) C ≃ Σ A (λ a → Σ (B a) (λ b → C (a , b)))
    Σ-assoc = (λ w → fst (fst w) , snd (fst w) , snd w)
            , qinv→isEquiv (λ v → (fst v , fst (snd v)) , snd (snd v)) (λ _ → refl) (λ _ → refl)

  -- The Cayley data of the three levels.
  CD₁ : Set
  CD₁ = Σ (Comp G) (λ m → isFunctor (L {G} m) m fcG)

  HexC : CD₁ → Set
  HexC c = Hex' (L {G} (fst c)) (fst c) fcG (snd c) (A2.hA Ob {G} (fst c) (snd c)) rA

  CD₂ : Set
  CD₂ = Σ (Comp G) (λ m → Σ (isFunctor (L {G} m) m fcG) (λ φ → HexC (m , φ)))

  -- Opaque, so that its instances are compared by their Cayley data (an
  -- instance of the transparent J₄ᶜ is compared with another by unfolding
  -- HexPent, unless the two are spelled identically).
  abstract
    J₄C : CD₂ → Set
    J₄C c = LB.J₄ᶜ Ob {G} (fst c) (fst (snd c)) (snd (snd c))

    J₄C-β : (c : CD₂) → J₄C c ≡ LB.J₄ᶜ Ob {G} (fst c) (fst (snd c)) (snd (snd c))
    J₄C-β c = refl

  -- Level-1 structures: a composition law and the functoriality of its
  -- Cayley map (equivalently an associator, by hAE).
  C₁ : S 1 G ≃ CD₁
  C₁ = Σ-fib (λ u → Top₀E (lower u) ● ≃-sym (LO.Θ₀ᵒ Ob (L {G} (lower u)) (lower u) fcG))
     ● ≃-sym (Σ-base liftE (λ u → isFunctor (L {G} (lower u)) (lower u) fcG))

  -- Level-2 structures: in addition, a hexagon for the Cayley map
  -- (equivalently a pentagonator, by HexPent).
  C₂₀ : S 2 G ≃ CD₂
  C₂₀ = Σ-fib (λ s → LCl.T₁h Ob {G} s)
      ● Σ-base C₁ HexC
      ● Σ-assoc

  -- The same, with its forward map spelled as Level3.ClauseCompatibility.T₂ᶜ
  -- spells its target, so that the fibres below are compared syntactically.
  C₂ : S 2 G ≃ CD₂
  C₂ = (λ s₂ → lower (fst (LL.s₁ Ob {G} s₂)) , LCl.φ* Ob {G} (LL.s₁ Ob {G} s₂)
            , fst (LCl.T₁h Ob {G} (LL.s₁ Ob {G} s₂)) (LL.t₁ Ob {G} s₂))
     , ≃-htpy C₂₀ (λ s₂ → refl)

  -- Level-3 structures: in addition, a multiplihedron for the Cayley map.
  S₃c : S 3 G ≃ Σ (Comp G) (λ m → Σ (isFunctor (L {G} m) m fcG) (λ φ → Σ (HexC (m , φ)) (λ h → J₄C (m , φ , h))))
  S₃c = Σ-fib (λ s₂ → LB.T₂ᶜ Ob {G} s₂
                     ● trE (λ X → X)
                           (sym (J₄C-β (lower (fst (LL.s₁ Ob {G} s₂)) , LCl.φ* Ob {G} (LL.s₁ Ob {G} s₂)
                                       , fst (LCl.T₁h Ob {G} (LL.s₁ Ob {G} s₂)) (LL.t₁ Ob {G} s₂)))))
      ● Σ-base C₂ J₄C
      ● Σ-assoc
      ● Σ-fib (λ m → Σ-assoc)

  ----------------------------------------------------------------------
  -- In terms of associators and pentagonators.

  -- The Cayley data of a composition law are an associator and a
  -- pentagonator.
  -- (Opaque: only its type is used, and its inverse would otherwise be
  -- unfolded when instances of K₃ are compared.)
  abstract
    AP : (m : Comp G) → Σ (isFunctor (L {G} m) m fcG) (λ φ → HexC (m , φ)) ≃ Σ (Assoc m) (A2.Pent Ob {G} m)
    AP m = Σ-fib (λ φ → A2.HexPent Ob {G} m φ) ● Σ-base (A2.hAE Ob {G} m) (A2.Pent Ob {G} m)

  C₂' : S 2 G ≃ Σ (Comp G) (λ m → Σ (Assoc m) (A2.Pent Ob {G} m))
  C₂' = C₂ ● Σ-fib AP

  -- The level-3 cell at an associator and a pentagonator: the
  -- multiplihedron for the Cayley map at the corresponding Cayley data.
  K₃ : (m : Comp G) (α : Assoc m) (π : A2.Pent Ob {G} m α) → Set
  K₃ m α π = J₄C (m , inv (AP m) (α , π))

  S₃c' : S 3 G ≃ Σ (Comp G) (λ m → Σ (Assoc m) (λ α → Σ (A2.Pent Ob {G} m α) (K₃ m α)))
  S₃c' = S₃c
       ● Σ-fib (λ m →
             ≃-sym Σ-assoc
           ● Σ-fib (λ w → trE (λ w' → J₄C (m , w')) (sym (inv-η (AP m) w)))
           ● Σ-base (AP m) (λ v → K₃ m (fst v) (snd v))
           ● Σ-assoc)
