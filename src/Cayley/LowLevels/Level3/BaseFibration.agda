{-# OPTIONS --without-K #-}

------------------------------------------------------------------------
-- The explicit base at level 2 lies over the one at level 1, and its fibres
-- are the core lemma of level 2.
--
-- A structure of level 3 is read twice: its top cell through the base at
-- level 2, and the structure below it through the base at level 1 (Θ₀) and
-- the core lemma.  Defining the core lemma as the fibre makes the two
-- readings agree.
--
-- With Hom-Σ, the explicit base Θ₁ˣ becomes an equivalence
--
--   ΘΣ : Σ φ (Hex' F m n φ α α')
--          ≃ Σ (k : Hom S₀ F m n) (HomD AssocFam F k α α')
--
-- whose first component is Θ₀ (over: the S₀-part of inv SIPE₁ is inv SIP₀).
-- By Split, its fibres are equivalences
--
--   Core₁ φ : Hex' F m n φ α α' ≃ HomD AssocFam F (Θ₀ φ) α α'
--
-- and inv ΘΣ (k , d) is (inv Θ₀ k , CoreAssoc₀ k d), where CoreAssoc₀ is the
-- core lemma at level 2, in the form in which Level3.Clause1.T₁ uses it.
------------------------------------------------------------------------

module Cayley.LowLevels.Level3.BaseFibration (Ob : Set) where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences
open import Cayley.Collage.Base
open import Cayley.Recursion.Structures Ob
open import Cayley.Collage.HomSigma Ob
open import Cayley.LowLevels.Level1 Ob using (S₀ ; isFunctor ; Assoc ; graph-ua-idtoeqv)
open import Cayley.LowLevels.Level2.Explicit Ob using (AssocFam)
open import Cayley.LowLevels.Level2.AssociatorTransport Ob using (GEquiv ; gid)
open import Cayley.LowLevels.Level2.Base Ob using (sec ; nφ)
open import Cayley.LowLevels.Level2.CoreLemma Ob using (Hex')
open import Cayley.LowLevels.Level3.IdentityPrinciple1 Ob
open import Cayley.LowLevels.Level3.Base0 Ob
open import Cayley.LowLevels.Level3.Base1 Ob using (RHom₁ ; E₁)
open import Cayley.LowLevels.Level3.IdentityPrinciple2 Ob using (SIPE₁)
open import Cayley.LowLevels.Level3.CollageAssociators Ob using (Ξᵒ)
open import Cayley.LowLevels.Level3.Base2 Ob using (νx ; hx⊤ ; hx⊥)
open import Cayley.LowLevels.Level3.Base2Opaque Ob using (Θ₁ˣᵒ ; Θ₁ˣᵒ-β)
open import Cayley.Foundations.SigmaSplitting

------------------------------------------------------------------------
-- Generic transport lemmas.

trE-Σ-fst : {X : Set ℓ} (P : X → Set ℓ') (Q : (x : X) → P x → Set ℓ'') {x y : X} (p : x ≡ y)
            (w : Σ (P y) (Q y))
          → fst (inv (trE (λ x → Σ (P x) (Q x)) p) w) ≡ inv (trE P p) (fst w)
trE-Σ-fst P Q refl w = refl

trE-β : {X : Set ℓ} (P : X → Set ℓ') {x y : X} (p : x ≡ y) (u : P x) → fst (trE P p) u ≡ tr P p u
trE-β P refl u = refl

------------------------------------------------------------------------
-- The S₀-component of inv SIPE₁ is inv SIP₀.

SIPE₁-fst : {G H : Graph} (E : GEquiv G H) (m : Comp G) (α : Assoc m) (u : E₁ H)
            (w : RHom₁ (fE E) m (lower (fst u)) α (lower (snd u)))
          → fst (fst (endE AssocFam (graph-ua E) (lift m) (lift α) {s = fst u} {t = snd u})
                     (inv (SIPE₁ E m α u) w))
          ≡ inv (SIP₀ E m (fst u)) (fst w)
SIPE₁-fst E m α u w =
    ap fst (inv-ε (endE AssocFam (graph-ua E) (lift m) (lift α) {s = fst u} {t = snd u}) y)
  ∙ ap (inv (SIP₀ᴾ (graph-ua E) m (fst u)))
       (trE-Σ-fst (λ E' → isFunctor (fE E') m (lower (fst u)))
                  (λ E' φ → Hex' (fE E') m (lower (fst u)) φ α (lower (snd u)))
                  (graph-ua-idtoeqv E) w)
  where
    P = graph-ua E
    y = inv ( Σ-fib (λ q → SIP₁ᴾ P m (fst u) q α (lower (snd u)))
            ● Σ-base (SIP₀ᴾ P m (fst u)) (λ ψ → Hex' (fE (gid P)) m (lower (fst u)) ψ α (lower (snd u))))
            (inv (trE (λ E' → RHom₁ (fE E') m (lower (fst u)) α (lower (snd u))) (graph-ua-idtoeqv E)) w)

------------------------------------------------------------------------
-- An opaque copy of the explicit base at level 1 (its inverse is used
-- for the level-1 coordinates and must never be unfolded).

abstract
  Θ₀ᵒ : {H K : Graph} (F : GMap H K) (m : Comp H) (n : Comp K)
      → isFunctor F m n ≃ Hom S₀ F (lift m) (lift n)
  Θ₀ᵒ = Θ₀

  Θ₀ᵒ-β : {H K : Graph} (F : GMap H K) (m : Comp H) (n : Comp K) → Θ₀ᵒ F m n ≡ Θ₀ F m n
  Θ₀ᵒ-β F m n = refl

-- The right end point of a path.
rhs : {A : Set₁} {x y : A} → x ≡ y → A
rhs {y = y} _ = y

------------------------------------------------------------------------
-- The explicit base at level 2, split over the explicit base at level 1.

module _ {H K : Graph} (F : GMap H K) (m : Comp H) (n : Comp K) (α : Assoc m) (α' : Assoc n) where

  HD : Hom S₀ F (lift m) (lift n) → Set₁
  HD k = HomD AssocFam F k (lift α) (lift α')

  -- Hom-Σ at the end points of the explicit base.
  HΣ : Hom E₁ F (lift m , lift α) (lift n , lift α') ≃ Σ (Hom S₀ F (lift m) (lift n)) HD
  HΣ = Hom-Σ AssocFam F {s = lift m} {t = lift α} {s' = lift n} {t' = lift α'}

  -- The explicit base at level 2 is used through its opaque copy
  -- (Level3.Base2Opaque), so that its instances are compared by their arguments.
  ΘΣ : RHom₁ F m n α α' ≃ Σ (Hom S₀ F (lift m) (lift n)) HD
  ΘΣ = Θ₁ˣᵒ F m n α α' ● HΣ

  -- The first component of ΘΣ is Θ₀.  (Stated at the right-hand side of
  -- Θ₁ˣᵒ-β, read off with rhs, so that `over` below compares nothing.)
  over₀ : (w : RHom₁ F m n α α') → fst (fst HΣ (fst (rhs (Θ₁ˣᵒ-β F m n α α')) w)) ≡ fst (Θ₀ F m n) (fst w)
  over₀ (φ , h) =
    Σ-path refl
      (×-path (SIPE₁-fst (Eᵀ F) (lower (sec F (nφ F m n φ) ⊤ₚ))
                         (lower (fst (Ξᵒ F m n φ α α') (νx F m n φ α α' h) ⊤ₚ))
                         (lift m , lift α)
                         ((λ a b c g f → refl) , hx⊤ F m n φ α α' h))
              (SIPE₁-fst (Eᴮ F) (lower (sec F (nφ F m n φ) ⊥ₚ))
                         (lower (fst (Ξᵒ F m n φ α α') (νx F m n φ α α' h) ⊥ₚ))
                         (lift n , lift α')
                         ((λ a b c g f → refl) , hx⊥ F m n φ α α' h)))

  over : (w : RHom₁ F m n α α') → fst (fst ΘΣ w) ≡ fst (Θ₀ᵒ F m n) (fst w)
  over w =
      ap (λ e → fst (fst HΣ (fst e w))) (Θ₁ˣᵒ-β F m n α α')
    ∙ over₀ w
    ∙ ap (λ e → fst e (fst w)) (sym (Θ₀ᵒ-β F m n))

  private
    module SΣ = Split ΘΣ (Θ₀ᵒ F m n) over

  -- The level-2 core lemma, as the fibre of the explicit base.
  Core₁ : (φ : isFunctor F m n) → Hex' F m n φ α α' ≃ HD (fst (Θ₀ᵒ F m n) φ)
  Core₁ = SΣ.fibE

  -- The core lemma over an arbitrary hom, as clause 1 uses it.
  CoreAssoc₀ : (k : Hom S₀ F (lift m) (lift n)) → HD k ≃ Hex' F m n (inv (Θ₀ᵒ F m n) k) α α'
  CoreAssoc₀ k =
      (λ d → inv (Core₁ (inv (Θ₀ᵒ F m n) k)) (tr HD (sym (ε' (Θ₀ᵒ F m n) k)) d))
    , ≃-htpy (trE HD (sym (ε' (Θ₀ᵒ F m n) k)) ● ≃-sym (Core₁ (inv (Θ₀ᵒ F m n) k)))
             (λ d → ap (inv (Core₁ (inv (Θ₀ᵒ F m n) k))) (trE-β HD (sym (ε' (Θ₀ᵒ F m n) k)) d))

  -- The inverse of the explicit base, split.
  inv-ΘΣ : (k : Hom S₀ F (lift m) (lift n)) (d : HD k)
         → inv (ΘΣ) (k , d) ≡ (inv (Θ₀ᵒ F m n) k , fst (CoreAssoc₀ k) d)
  inv-ΘΣ k d = SΣ.inv-split k d

  ----------------------------------------------------------------------
  -- An opaque copy of the core lemma, for clause 1 (Level3.Clause1.T₁h).
  -- Instances of it are compared by their arguments: comparing two
  -- instances of CoreAssoc₀ whose implicit graphs are written
  -- differently (H or λ a b → H a b) unfolds the explicit base.

  abstract
    CoreAssoc₀ᵒ : (k : Hom S₀ F (lift m) (lift n)) → HD k ≃ Hex' F m n (inv (Θ₀ᵒ F m n) k) α α'
    CoreAssoc₀ᵒ k = CoreAssoc₀ k

    CoreAssoc₀ᵒ-β : (k : Hom S₀ F (lift m) (lift n)) → CoreAssoc₀ᵒ k ≡ CoreAssoc₀ k
    CoreAssoc₀ᵒ-β k = refl

  -- The inverse of the explicit base at level 2, split (the form that
  -- Level3.ClauseCompatibility uses).
  Θ₁ˣ-split : (k : Hom S₀ F (lift m) (lift n)) (d : HD k)
            → inv (Θ₁ˣᵒ F m n α α') (inv HΣ (k , d)) ≡ (inv (Θ₀ᵒ F m n) k , fst (CoreAssoc₀ᵒ k) d)
  Θ₁ˣ-split k d =
      inv-ΘΣ k d
    ∙ ap (λ e → inv (Θ₀ᵒ F m n) k , fst e d) (sym (CoreAssoc₀ᵒ-β k))
