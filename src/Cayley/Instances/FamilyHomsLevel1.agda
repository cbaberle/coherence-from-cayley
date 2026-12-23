{-# OPTIONS --without-K #-}

------------------------------------------------------------------------
-- Homomorphisms of level 1 into a graph of functions are functoriality paths
-- together with, for each composable triple, a square of paths in the
-- fibres.
--
-- This is the core lemma of Level2.CoreLemma along any map into a graph of
-- functions, not only the Cayley map, with the hexagon evaluated at points.
-- Instances.SemiSimplicialGroupoids and the comparison of semi-simplicial
-- types in degree 3 use it.
--
-- For any graph H, a level-1 structure s = (m , t) on H, and a map F of
-- graphs into a family category Fam P with its canonical structure:
--
--   HomS1E : Hom (S 1) F s (can₁ P)
--          ≃ Σ (φ : isFunctor F m fc). Hex' F m fc φ α (reflA P)
--
-- where α is the associator of s, and the canonical associator of the strict
-- target has been identified with refl (canonicalFam).  HexSq then evaluates
-- the hexagon at points: it becomes a square of paths in the fibres of P.
------------------------------------------------------------------------

module Cayley.Instances.FamilyHomsLevel1 (Ob : Set) where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences
open import Cayley.Recursion.Structures Ob
open import Cayley.Collage.HomSigma Ob
open import Cayley.LowLevels.Level1 Ob using (S₀ ; isFunctor ; Assoc)
open import Cayley.LowLevels.Level2.Explicit Ob using (Top₀Fam ; AssocFam ; oracle-unique)
open import Cayley.LowLevels.Level2.Base Ob using (ap₂)
open import Cayley.LowLevels.Level2.CoreLemma Ob using (Hex' ; ΘI ; CoreI)
open import Cayley.LowLevels.Level2.Correctness Ob using (AE ; AE-Φ' ; oracle₀ᴵ ; H2 ; H2-∙ ; H2-ap ; PathPathE)

cong∙ : {A : Set ℓ} {a b c : A} {p p' : a ≡ b} {q q' : b ≡ c}
      → p ≡ p' → q ≡ q' → p ∙ q ≡ p' ∙ q'
cong∙ refl refl = refl

------------------------------------------------------------------------
-- The canonical associator of a family category is refl.

module _ {Ob' : Set} (P : Ob → Ob' → Set) where

  private
    fc : Comp (Fam P)
    fc = famcomp P

  reflA : Assoc fc
  reflA a b c g f x h = refl

  canonicalFam : fst (AE {Fam P} (lift fc)) (ext 0 (canon 0) Ob' P) ≡ lift reflA
  canonicalFam =
      ap (fst (AE {Fam P} (lift fc)))
         (happly (happly (happly (oracle-unique (ext' 0 (canon' 0)) oracle₀ᴵ) Ob) Ob') P)
    ∙ AE-Φ' fc (λ a b c g f → refl)

------------------------------------------------------------------------
-- Level-1 hom data, as functoriality witnesses with hexagons.

module _ {H : Graph} {Ob' : Set} (P : Ob → Ob' → Set) (F : GMap H (Fam P))
         (u : S₀ H) (t : Top₀Fam H u) where

  private
    fc : Comp (Fam P)
    fc = famcomp P

    m : Comp H
    m = lower u

    α : Assoc m
    α = lower (fst (AE u) t)

    c₁ : Top₀Fam (Fam P) (lift fc)
    c₁ = ext 0 (canon 0) Ob' P

  HomS1E : Hom (S 1) F (u , t) (lift fc , c₁)
         ≃ Σ (isFunctor F m fc) (λ φ → Hex' F m fc φ α (reflA P))
  HomS1E =
      Hom-Σ Top₀Fam F {s = u} {t = t} {s' = lift fc} {t' = c₁}
    ● ≃-sym (Σ-base (ΘI F m fc) (λ k → HomD Top₀Fam F k t c₁))
    ● Σ-fib (λ φ →
          HomD-fib {S = S₀} {T = Top₀Fam} {T' = AssocFam} AE F {s = u} {s' = lift fc}
                   (fst (ΘI F m fc) φ) t c₁
        ● HomD-ends AssocFam F (fst (ΘI F m fc) φ) refl (canonicalFam P)
        ● CoreI F m fc φ α (reflA P))

------------------------------------------------------------------------
-- The hexagon, evaluated at points.

module _ {H : Graph} {Ob' : Set} {P : Ob → Ob' → Set} (F : GMap H (Fam P))
         (m : Comp H) (φ : isFunctor F m (famcomp P)) (α : Assoc m) where

  private
    fc : Comp (Fam P)
    fc = famcomp P

    ap₂-fcL : {X Y W : Ob} {Φ₁ Φ₂ : Fam P Y W} (Q : Φ₁ ≡ Φ₂) (Ψ : Fam P X Y) (z : Ob') (k : P X z)
            → H2 (ap₂ (fc X Y W) Q (refl {x = Ψ})) z k ≡ H2 Q z (Ψ z k)
    ap₂-fcL refl Ψ z k = refl

    ap₂-fcR : {X Y W : Ob} (Φ : Fam P Y W) {Ψ₁ Ψ₂ : Fam P X Y} (R : Ψ₁ ≡ Ψ₂) (z : Ob') (k : P X z)
            → H2 (ap₂ (fc X Y W) (refl {x = Φ}) R) z k ≡ ap (Φ z) (H2 R z k)
    ap₂-fcR Φ refl z k = refl

  -- The square at a point.
  PSq : Set
  PSq = (a b d x : Ob) (g : H b d) (f : H a b) (h : H x a) (z : Ob') (k : P x z)
      → H2 (φ x a d (m a b d g f) h) z k ∙ H2 (φ a b d g f) z (F x a h z k)
      ≡ ap (λ v → F x d v z k) (α a b d g f x h)
        ∙ (H2 (φ x b d g (m x a b f h)) z k ∙ ap (F b d g z) (H2 (φ x a b f h) z k))

  private
    cl : (a b d x : Ob) (g : H b d) (f : H a b) (h : H x a) (z : Ob') (k : P x z)
       → H2 ((φ x a d (m a b d g f) h ∙ ap₂ (fc x a d) (φ a b d g f ∙ ap₂ (fc a b d) (refl {x = F b d g}) (refl {x = F a b f})) (refl {x = F x a h}))
             ∙ reflA P a b d (F b d g) (F a b f) x (F x a h)) z k
       ≡ H2 (φ x a d (m a b d g f) h) z k ∙ H2 (φ a b d g f) z (F x a h z k)
    cl a b d x g f h z k =
        ap (λ Q → H2 Q z k)
           (∙-unitʳ (φ x a d (m a b d g f) h ∙ ap₂ (fc x a d) (φ a b d g f ∙ refl) (refl {x = F x a h})))
      ∙ H2-∙ (φ x a d (m a b d g f) h) (ap₂ (fc x a d) (φ a b d g f ∙ refl) (refl {x = F x a h})) z k
      ∙ cong∙ {p = H2 (φ x a d (m a b d g f) h) z k} refl
              ( ap₂-fcL (φ a b d g f ∙ refl) (F x a h) z k
              ∙ ap (λ Q → H2 Q z (F x a h z k)) (∙-unitʳ (φ a b d g f)))

    cr : (a b d x : Ob) (g : H b d) (f : H a b) (h : H x a) (z : Ob') (k : P x z)
       → H2 (ap (F x d) (α a b d g f x h)
             ∙ (φ x b d g (m x a b f h) ∙ ap₂ (fc x b d) (refl {x = F b d g}) (φ x a b f h ∙ ap₂ (fc x a b) (refl {x = F a b f}) (refl {x = F x a h}))))
            z k
       ≡ ap (λ v → F x d v z k) (α a b d g f x h)
         ∙ (H2 (φ x b d g (m x a b f h)) z k ∙ ap (F b d g z) (H2 (φ x a b f h) z k))
    cr a b d x g f h z k =
        H2-∙ (ap (F x d) (α a b d g f x h))
             (φ x b d g (m x a b f h) ∙ ap₂ (fc x b d) (refl {x = F b d g}) (φ x a b f h ∙ refl)) z k
      ∙ cong∙ (H2-ap (F x d) (α a b d g f x h) z k)
              ( H2-∙ (φ x b d g (m x a b f h)) (ap₂ (fc x b d) (refl {x = F b d g}) (φ x a b f h ∙ refl)) z k
              ∙ cong∙ {p = H2 (φ x b d g (m x a b f h)) z k} refl
                      ( ap₂-fcR (F b d g) (φ x a b f h ∙ refl) z k
                      ∙ ap (ap (F b d g z)) (ap (λ Q → H2 Q z k) (∙-unitʳ (φ x a b f h)))))

  HexSq : Hex' F m fc φ α (reflA P) ≃ PSq
  HexSq =
    Π-fib λ a → Π-fib λ b → Π-fib λ d → Π-fib λ x → Π-fib λ g → Π-fib λ f → Π-fib λ h →
        PathPathE
      ● Π-fib (λ z → Π-fib (λ k →
          pre∙ (sym (cl a b d x g f h z k)) ● post∙' (cr a b d x g f h z k)))
    where
      post∙' : {A : Set} {x y z : A} (r : y ≡ z) → (x ≡ y) ≃ (x ≡ z)
      post∙' refl = ≃-refl
