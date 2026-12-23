{-# OPTIONS --without-K #-}

------------------------------------------------------------------------
-- A homomorphism between pentagonators has a normal form: data on the
-- codomain and on the fibres of the map, with one condition at each end.
--
-- We work over the explicit base Θ₁ˣ (φ , h), with a strict target: a family
-- of function types with its composition, the identity associator, and the
-- identity pentagonator.  The dependent homs of pentagonators from π are
-- reduced to normal data of the glue type of paths, together with the two
-- end conditions in pointwise form.
--
-- The ends are SIP₂ followed by the explicit level-2 ends (EndG); the
-- sections are normal data (Ξ₂); and the two ends are then solved pointwise
-- by A⊤ in Level3.TopEnd and A⊥ in Level3.BottomEnd.
--
-- A note on conversion.  Agda compares two terms that are not syntactically
-- equal by reducing both to weak head normal form.  Each importing module
-- has its own copies of the definitions of a parametrised module, so a type
-- stated here and the same type stated in another module need not be
-- syntactically equal.  Three things keep these comparisons cheap.  The
-- definitions of Level3.TopEnd and Level3.BottomEnd are referred to through
-- unapplied imports (LTo, LBo), that is, by their original names.  The one
-- generic step that crosses Level3.IdentityPrinciple2 (EndG) is stated over
-- variables.  And the one expensive judgmental equality, the identification
-- of the sections of Ξ₂ with Θ⊤ in Level3.TopEnd and Θ⊥ in Level3.BottomEnd,
-- is crossed by an opaque path proved once.  (The pastings CL and CR of
-- Level3.Multiplihedron are opaque for the same reason.)
------------------------------------------------------------------------

module Cayley.LowLevels.Level3.CoreLemma1 (Ob : Set) where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences
open import Cayley.Collage.Base
open import Cayley.Recursion.Structures Ob
open import Cayley.Collage.HomSigma Ob
open import Cayley.LowLevels.Level1 Ob using (isFunctor ; Assoc)
open import Cayley.Collage.Glue
open import Cayley.LowLevels.Level2.AssociatorTransport Ob using (GEquiv)
open import Cayley.LowLevels.Level2.Base Ob using (sec ; nφ)
open import Cayley.LowLevels.Level2.GlueAssociators Ob using (Y₃ ; Φ₃ ; module Sides)
open import Cayley.LowLevels.Level2.CoreLemma Ob using (Hex' ; N' ; c'₀ ; TopY)
open import Cayley.LowLevels.Level2.Correctness Ob using (Pent)
open import Cayley.LowLevels.Level3.IdentityPrinciple1 Ob using (fE)
open import Cayley.LowLevels.Level3.Base0 Ob using (Eᵀ ; Eᴮ)
open import Cayley.LowLevels.Level3.Base1 Ob using (RHom₁ ; E₁)
open import Cayley.LowLevels.Level3.IdentityPrinciple2 Ob using (PentFam ; SIPE₁ ; SIP₂)
open import Cayley.LowLevels.Level3.Multiplihedron Ob
open import Cayley.LowLevels.Level3.CollageAssociators Ob using (Ξᵒ)
open import Cayley.LowLevels.Level3.Pentagonators Ob
open import Cayley.LowLevels.Level3.Base2 Ob
open import Cayley.LowLevels.Level3.TopEnd Ob using (reflA ; reflP)
import Cayley.LowLevels.Level3.TopEnd as LTo
import Cayley.LowLevels.Level3.BottomEnd as LBo

-- inv-ε with its type in applied form (the composite form forces a
-- normalisation of the equivalence in conversion).
invε : {A : Set ℓ} {B : Set ℓ'} (e : A ≃ B) (y : B) → fst e (inv e y) ≡ y
invε e y = inv-ε e y

------------------------------------------------------------------------
-- An end: SIP₂, then the explicit level-2 end.  Over variables.

module _ {G H : Graph} (E : GEquiv G H) (m₀ : Comp G) (α₀ : Assoc m₀) (m₁ : Comp H) (α₁ : Assoc m₁)
         (e : tr E₁ (graph-ua E) (lift m₀ , lift α₀) ≡ (lift m₁ , lift α₁))
         (f₁ : isFunctor (fE E) m₀ m₁) (hx₁ : Hex' (fE E) m₀ m₁ f₁ α₀ α₁)
         (eβ : fst (SIPE₁ E m₀ α₀ (lift m₁ , lift α₁)) e ≡ (f₁ , hx₁))
         (π₀ : Pent m₀ α₀) (π₁ : Pent m₁ α₁) where

  EndG : (tr (PentFam H) e (trD PentFam (graph-ua E) (lift π₀)) ≡ lift π₁)
       ≃ J₄ (fE E) m₀ m₁ f₁ α₀ α₁ hx₁ π₀ π₁
  EndG = SIP₂ E m₀ α₀ (lift m₁ , lift α₁) e π₀ π₁
       ● trE (λ ρ → J₄ (fE E) m₀ m₁ (fst ρ) α₀ α₁ (snd ρ) π₀ π₁) eβ

------------------------------------------------------------------------

module _ {H : Graph} {Ob' : Set} (P : Ob → Ob' → Set) (F : GMap H (Fam P)) (m : Comp H)
         (φ : isFunctor F m (famcomp P)) (α : Assoc m)
         (hh : Hex' F m (famcomp P) φ α (reflA P)) (π : Pent m α) where

  private
    n = famcomp P
    α' = reflA P
    n' = nφ F m n φ

  ν : N' F m n φ α α'
  ν = νx F m n φ α α' hh

  d'h : (y : Y₃ F) (e : Φ₃ F y) → Sides.D' F n' y (c'₀ F m n φ α α' y) e
  d'h = snd ν

  tth : TopY F m n φ α α' (c'₀ F m n φ α α') d'h
  tth = tx F m n φ α α' hh

  μ⊤ : Comp (GIG F ⊤ₚ)
  μ⊤ = LTo.μ⊤ Ob P F m φ α d'h tth

  β⊤ : Assoc μ⊤
  β⊤ = LTo.β⊤ Ob P F m φ α d'h tth

  μ⊥ : Comp (GIG F ⊥ₚ)
  μ⊥ = LBo.μ⊥ Ob P F m φ α d'h

  β⊥ : Assoc μ⊥
  β⊥ = LBo.β⊥ Ob P F m φ α d'h

  σ₁ : (p : hProp) → E₁ (GIG F p)
  σ₁ p = sec F n' p , fst (Ξᵒ F m n φ α α') ν p

  u⊤ : E₁ H
  u⊤ = lift m , lift α

  u⊥ : E₁ (Fam P)
  u⊥ = lift n , lift α'

  r⊤ : RHom₁ (fE (Eᵀ F)) μ⊤ m β⊤ α
  r⊤ = (λ a b c g f → refl) , hx⊤ F m n φ α α' hh

  r⊥ : RHom₁ (fE (Eᴮ F)) μ⊥ n β⊥ α'
  r⊥ = (λ a b c g f → refl) , hx⊥ F m n φ α α' hh

  -- The end paths of the explicit hom: opaque, since unfolding them in
  -- conversion goes through the inverse of SIPE₁.
  abstract
    e⊤ : tr E₁ (graph-ua (Eᵀ F)) (lift μ⊤ , lift β⊤) ≡ u⊤
    e⊤ = inv (SIPE₁ (Eᵀ F) μ⊤ β⊤ u⊤) r⊤

    e⊤-β : e⊤ ≡ inv (SIPE₁ (Eᵀ F) μ⊤ β⊤ u⊤) r⊤
    e⊤-β = refl

    e⊥ : tr E₁ (graph-ua (Eᴮ F)) (lift μ⊥ , lift β⊥) ≡ u⊥
    e⊥ = inv (SIPE₁ (Eᴮ F) μ⊥ β⊥ u⊥) r⊥

    e⊥-β : e⊥ ≡ inv (SIPE₁ (Eᴮ F) μ⊥ β⊥ u⊥) r⊥
    e⊥-β = refl

  -- The explicit hom (Θ₁ˣ-β).
  kˣ : Hom E₁ F (lift m , lift α) (lift n , lift α')
  kˣ = σ₁ , e⊤ , e⊥

  pth⊤ : fst (SIPE₁ (Eᵀ F) μ⊤ β⊤ u⊤) e⊤ ≡ r⊤
  pth⊤ = ap (fst (SIPE₁ (Eᵀ F) μ⊤ β⊤ u⊤)) e⊤-β ∙ invε (SIPE₁ (Eᵀ F) μ⊤ β⊤ u⊤) r⊤

  pth⊥ : fst (SIPE₁ (Eᴮ F) μ⊥ β⊥ u⊥) e⊥ ≡ r⊥
  pth⊥ = ap (fst (SIPE₁ (Eᴮ F) μ⊥ β⊥ u⊥)) e⊥-β ∙ invε (SIPE₁ (Eᴮ F) μ⊥ β⊥ u⊥) r⊥

  J₄⊤ : Pent μ⊤ β⊤ → Set
  J₄⊤ π₂ = J₄ (fE (Eᵀ F)) μ⊤ m (λ a b c g f → refl) β⊤ α (hx⊤ F m n φ α α' hh) π₂ π

  J₄⊥ : Pent μ⊥ β⊥ → Set
  J₄⊥ π₂ = J₄ (fE (Eᴮ F)) μ⊥ n (λ a b c g f → refl) β⊥ α' (hx⊥ F m n φ α α' hh) π₂ (reflP P)

  ----------------------------------------------------------------------
  -- The ends.

  End⊤ : (τ : PentFam (GIG F ⊤ₚ) (σ₁ ⊤ₚ))
       → (tr (PentFam H) e⊤ (trD PentFam (GIG-⊤ F) τ) ≡ lift π) ≃ J₄⊤ (lower τ)
  End⊤ τ = EndG (Eᵀ F) μ⊤ β⊤ m α e⊤ (λ a b c g f → refl) (hx⊤ F m n φ α α' hh) pth⊤ (lower τ) π

  End⊥ : (τ : PentFam (GIG F ⊥ₚ) (σ₁ ⊥ₚ))
       → (tr (PentFam (Fam P)) e⊥ (trD PentFam (GIG-⊥ F) τ) ≡ lift (reflP P)) ≃ J₄⊥ (lower τ)
  End⊥ τ = EndG (Eᴮ F) μ⊥ β⊥ n α' e⊥ (λ a b c g f → refl) (hx⊥ F m n φ α α' hh) pth⊥ (lower τ) (reflP P)

  ----------------------------------------------------------------------
  -- Sections of pentagonators are normal data.

  ν₂ : N' F m n φ α α'
  ν₂ = LTo.ν Ob P F m φ α d'h tth

  module Q = P2 F m n φ α α' ν₂

  N₂ : Set
  N₂ = GlueSHP.N (Φ₄ F m n φ α α') Q.C' Q.D'

  Ξ₂ : N₂ ≃ ((p : hProp) → PentFam (GIG F p) (σ₁ p))
  Ξ₂ = GlueSHP.GlueE (Φ₄ F m n φ α α') Q.C' Q.D'
     ● ≃-sym (Π-fib (λ p → Ψ₂ F m n φ α α' ν₂ p))
     ● Π-fib (λ p → liftE)

  CoreA : HomD PentFam F kˣ (lift π) (lift (reflP P))
        ≃ Σ N₂ (λ ν'' → J₄⊤ (lower (fst Ξ₂ ν'' ⊤ₚ)) × J₄⊥ (lower (fst Ξ₂ ν'' ⊥ₚ)))
  CoreA =
      Σ-fib (λ τ → ×-equiv (End⊤ (τ ⊤ₚ)) (End⊥ (τ ⊥ₚ)))
    ● ≃-sym (Σ-base Ξ₂ (λ τ → J₄⊤ (lower (τ ⊤ₚ)) × J₄⊥ (lower (τ ⊥ₚ))))

  ----------------------------------------------------------------------
  -- The sections of Ξ₂ at the two ends are Level3.TopEnd.Θ⊤ and
  -- Level3.BottomEnd.Θ⊥ (an expensive judgmental equality, crossed once by an
  -- opaque path).

  Θ⊤ₒ : N₂ → Pent μ⊤ β⊤
  Θ⊤ₒ ν'' = LTo.Θ⊤ Ob P F m φ α d'h tth ν''

  Θ⊥ₒ : N₂ → Pent μ⊥ β⊥
  Θ⊥ₒ ν'' = LBo.Θ⊥ Ob P F m φ α d'h ν''

  abstract
    Θ⊤-β : (ν'' : N₂) → _≡_ {A = Pent μ⊤ β⊤} (lower (fst Ξ₂ ν'' ⊤ₚ)) (Θ⊤ₒ ν'')
    Θ⊤-β ν'' = refl

    Θ⊥-β : (ν'' : N₂) → _≡_ {A = Pent μ⊥ β⊥} (lower (fst Ξ₂ ν'' ⊥ₚ)) (Θ⊥ₒ ν'')
    Θ⊥-β ν'' = refl

  CoreB : Σ N₂ (λ ν'' → J₄⊤ (lower (fst Ξ₂ ν'' ⊤ₚ)) × J₄⊥ (lower (fst Ξ₂ ν'' ⊥ₚ)))
        ≃ Σ N₂ (λ ν'' → J₄⊤ (Θ⊤ₒ ν'') × J₄⊥ (Θ⊥ₒ ν''))
  CoreB = Σ-fib (λ ν'' → ×-equiv (trE J₄⊤ (Θ⊤-β ν'')) (trE J₄⊥ (Θ⊥-β ν'')))

  ----------------------------------------------------------------------
  -- The two ends, pointwise (Level3.TopEnd.A⊤, Level3.BottomEnd.A⊥).

  hxE⊤ : (a b d x : Ob) (g : GI (F b d) ⊤ₚ) (f : GI (F a b) ⊤ₚ) (h : GI (F x a) ⊤ₚ)
       → hx⊤ F m n φ α α' hh a b d x g f h
       ≡ sym (∙-unitʳ (ap (LTo.to Ob P F m φ α d'h tth) (β⊤ a b d g f x h))
              ∙ LTo.Eᵗ Ob P F m φ α d'h tth a b d g f x h)
  hxE⊤ a b d x g f h = refl

  hxE⊥ : (a b d x : Ob) (g : GI (F b d) ⊥ₚ) (f : GI (F a b) ⊥ₚ) (h : GI (F x a) ⊥ₚ)
       → hx⊥ F m n φ α α' hh a b d x g f h
       ≡ sym (∙-unitʳ (ap (LBo.bt Ob P F m φ α d'h) (β⊥ a b d g f x h))
              ∙ LBo.Eᵇ Ob P F m φ α d'h a b d g f x h)
  hxE⊥ a b d x g f h = refl

  A⊤ₚ : (ν'' : N₂) → J₄⊤ (Θ⊤ₒ ν'') ≃ _
  A⊤ₚ ν'' =
    Π-fib (λ a → Π-fib (λ b → Π-fib (λ d → Π-fib (λ x → Π-fib (λ g → Π-fib (λ f → Π-fib (λ h →
    Π-fib (λ z → Π-fib (λ k →
      LTo.A⊤ Ob P F m φ α d'h tth (hx⊤ F m n φ α α' hh) hxE⊤ ν'' π a b d x g f h z k)))))))))

  A⊥ₚ : (ν'' : N₂) → J₄⊥ (Θ⊥ₒ ν'') ≃ _
  A⊥ₚ ν'' =
    Π-fib (λ a → Π-fib (λ b → Π-fib (λ d → Π-fib (λ x → Π-fib (λ g → Π-fib (λ f → Π-fib (λ h →
    Π-fib (λ z → Π-fib (λ k →
      LBo.A⊥ Ob P F m φ α d'h (hx⊥ F m n φ α α' hh) hxE⊥ ν'' a b d x g f h z k)))))))))
