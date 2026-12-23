{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- The base case of the induction: at level 0, structures are composition
-- laws, homomorphisms are functoriality witnesses, and top cells are
-- associators.
--
--   (1) e₀ = ≃-refl (S 0 G is Lift₁ (Comp G) = E 0 G), and T₀: top cells
--       over a composition are functoriality witnesses of the Cayley map,
--       through the explicit base, evaluated pointwise to associators
--       (hAE).  The cell type CellT 0 is Assoc by computation.
--   (2) Θb is Θ₀ˢ, up to a trivial component, where Θ₀ˢ is the chain Θ₀'
--       of Level3.Base0 closed by SIP 0 of Evaluation.ExplicitTower: so
--       its ends are inv SIP 0 of the strict functoriality of the two
--       collage projections, and its section is sec (nφ φ), by refl.  The
--       interface uses the opaque copy Θbᵒ, with its section and its ends
--       proved inside the abstract block.
--   (3) The strict point is tt, the canonical composition on Fam Q is
--       famcomp Q by refl, and the strict cell is refl; its Ω lift at
--       every base world y : Ob' is apAssoc of Evaluation.ApComposition, on
--       every Fam Q.
--   (4) The data of the evaluation lemma (lf₀): the source associator T₀ t
--       is that of the reading of t through the inverse of Θbᵒ, by
--       restrict-id.
--
-- Conversion checking: the last field compares the reading with the source
-- associator of T₀, both through the inverse of Θbᵒ, so the two are spelled
-- identically, and the path between them is bound without a signature.  With
-- the transparent base, or with local names for its arguments, the module
-- does not check in reasonable memory.
--
-- The base is defined at every type of objects (base in Induction.Assembly).
------------------------------------------------------------------------

open import Cayley.Correctness.NormalForms.Interface using (NFI ; module NFI)

module Cayley.Correctness.Induction.BaseCase (Ob : Set) (nfi : NFI) where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences
open import Cayley.Collage.Base
open import Cayley.Recursion.Structures Ob
open import Cayley.LowLevels.Level1 Ob using (S₀ ; isFunctor ; Top₀E)
open import Cayley.LowLevels.Level3.IdentityPrinciple1 Ob using (fE)
open import Cayley.LowLevels.Level3.Base0 Ob using (Θ₀' ; RelEnds ; Eᵀ ; Eᴮ)
open import Cayley.LowLevels.Level2.Correctness Ob using (hAE)
open import Cayley.Correctness.Syntax.Base using (reflᶠ ; module Interp)
open import Cayley.Correctness.Translation.Words using (zero)
open import Cayley.Correctness.Evaluation.StrictLifts using (module OmegaF)
open import Cayley.Correctness.Evaluation.ApComposition using (apAssoc)
open import Cayley.Correctness.Evaluation.ExplicitTower Ob
open import Cayley.Correctness.Induction.Interface Ob nfi
open NFI nfi

------------------------------------------------------------------------
-- Generic lemmas.

-- Restriction along the identity is the identity.
restrict-id : {S : Graph → Set₁} {H K : Graph} {F : GMap H K} {s : S H} {t : S K}
              (h : Hom S F s t) → restrict {S = S} {S' = S} (λ x → x) {F = F} {s = s} {t = t} h ≡ h
restrict-id {S = S} (σ , e⊤ , e⊥) = ap (λ z → σ , z) (×-path (lem (σ ⊤ₚ) e⊤) (lem (σ ⊥ₚ) e⊥))
  where
    lem : {G G' : Graph} {P : G ≡ G'} (x : S G) {s₀ : S G'} (e : tr S P x ≡ s₀)
        → tr-nat S S (λ z → z) P x ∙ ap (λ z → z) e ≡ e
    lem {P = refl} x refl = refl

------------------------------------------------------------------------
-- (1) Correctness at level 0.

e₀ : {G : Graph} → S ⌈ zero ⌉ G ≃ E zero G
e₀ = ≃-refl

-- Restriction along e₀, spelled as Induction.Interface.reading spells it.
restrict-id₀ : {H K : Graph} {F : GMap H K} {s : S ⌈ zero ⌉ H} {t : S ⌈ zero ⌉ K} (h : Hom (S ⌈ zero ⌉) F s t)
             → restrict {S = S ⌈ zero ⌉} {S' = E zero} (λ {G'} → fst (e₀ {G'})) {F = F} {s = s} {t = t} h ≡ h
restrict-id₀ h = restrict-id h

e-m₀ : {G : Graph} (s : S ⌈ zero ⌉ G) → mOf zero (fst e₀ s) ≡ mul (Stage∞ ⌈ zero ⌉) s
e-m₀ s = refl

-- (T₀ is below, after the explicit base it is read through.)

------------------------------------------------------------------------
-- (2) The explicit base at level 0.

Σ⊤ : {H K : Graph} (F : GMap H K) (u : E zero H) (v : E zero K) → RHom zero F u v ≃ isFunctor F (lower u) (lower v)
Σ⊤ F u v = fst , qinv→isEquiv (λ φ → φ , tt) (λ _ → refl) (λ _ → refl)

-- Level3.Base0's chain (Θ₀', whose ends are the strict functoriality of the
-- two collage projections), closed by SIP 0 instead of
-- Level3.IdentityPrinciple1.SIP₀, so that the ends are inv SIP 0 of the
-- strict data by definition.
module _ {H K : Graph} (F : GMap H K) (m : Comp H) (n : Comp K) where

  D7ˢ : Σ ((p : hProp) → S₀ (GIG F p)) (RelEnds F m n) ≃ Hom S₀ F (lift m) (lift n)
  D7ˢ = Σ-fib (λ σ → ×-equiv (≃-sym (SIP zero (Eᵀ F) (σ ⊤ₚ) (lift m) ● Σ⊤ (fE (Eᵀ F)) (σ ⊤ₚ) (lift m)))
                             (≃-sym (SIP zero (Eᴮ F) (σ ⊥ₚ) (lift n) ● Σ⊤ (fE (Eᴮ F)) (σ ⊥ₚ) (lift n))))

  Θ₀ˢ : isFunctor F m n ≃ Hom S₀ F (lift m) (lift n)
  Θ₀ˢ = Θ₀' F m n ● D7ˢ

Θb : {H K : Graph} (F : GMap H K) (u : E zero H) (v : E zero K) → RHom zero F u v ≃ Hom (E zero) F u v
Θb F u v = Σ⊤ F u v ● Θ₀ˢ F (lower u) (lower v)

-- An opaque copy, with its normal-form section and its ends: instances
-- are compared by their arguments, never unfolded; T₀ and the bridge read top cells
-- through it.  Inside the abstract block Θbᵒ is Θb, whose section is
-- sec (nφ φ) and whose ends are inv SIP 0 of the strict data, both by
-- refl.  (Through a β-lemma and path induction the refl case is slow:
-- the transported normal-form evidence is compared by unfolding.)
abstract
  Θbᵒ : {H K : Graph} (F : GMap H K) (u : E zero H) (v : E zero K) → RHom zero F u v ≃ Hom (E zero) F u v
  Θbᵒ = Θb

  Θ-σ₀ : {H K : Graph} (F : GMap H K) (u : E zero H) (v : E zero K) (ρ : RHom zero F u v) (p : hProp)
       → NFsec zero F u v ρ p (fst (fst (Θbᵒ F u v) ρ) p)
  Θ-σ₀ F u v ρ p = tt , refl , NFC₀ F (lower u) (lower v) (fst ρ) p (λ _ → tt , tt)

  Θ-ends₀ : {H K : Graph} (F : GMap H K) (u : E zero H) (v : E zero K) (ρ : RHom zero F u v)
          → Ends zero F u v ρ (fst (Θbᵒ F u v) ρ) (Θ-σ₀ F u v ρ)
  Θ-ends₀ F u v ρ = refl , refl

-- Top cells over a composition: through the explicit base (the
-- hom-operator part at level 0), then evaluated pointwise (hAE, the
-- evaluation part at level 0).
-- The base is spelled as Induction.Interface.reading spells it, so that the bridge
-- compares nothing.
T₀ : {G : Graph} (s : S ⌈ zero ⌉ G) → Top (Stage∞ ⌈ zero ⌉) s ≃ CellT zero (fst e₀ s)
T₀ {G} s =
    Top₀E (lower s)
  ● ≃-sym (Θbᵒ (L (mul (Stage∞ ⌈ zero ⌉) s)) (fst e₀ s) (fst e₀ (can (Stage∞ ⌈ zero ⌉) Ob (YonP G))))
  ● Σ⊤ (L (mul (Stage∞ ⌈ zero ⌉) s)) (fst e₀ s) (fst e₀ (can (Stage∞ ⌈ zero ⌉) Ob (YonP G)))
  ● hAE (lower s)

------------------------------------------------------------------------
-- (3) Strict targets at level 0.

strictΓ₀ : (Ob' : Set) (Q : Ob → Ob' → Set) → Ctx zero (Fam Q) (famcomp Q)
strictΓ₀ Ob' Q = tt

canonS₀ : (Ob' : Set) (Q : Ob → Ob' → Set)
        → prj zero (fst e₀ (can (Stage∞ ⌈ zero ⌉) Ob' Q)) ≡ (famcomp Q , strictΓ₀ Ob' Q)
canonS₀ Ob' Q = refl

strictCell₀ : (Ob' : Set) (Q : Ob → Ob' → Set) → Interp.⟦_⟧T (Fam Q) (famcomp Q) (Aₖ zero) (strictΓ₀ Ob' Q)
strictCell₀ Ob' Q a b c g f x h = refl

strictω₀ : (Ob' : Set) (Q : Ob → Ob' → Set) (y : Ob') → OmegaF.ΩC Q y (Γₖ zero) (strictΓ₀ Ob' Q)
strictω₀ Ob' Q y = tt

strictč₀ : (Ob' : Set) (Q : Ob → Ob' → Set) (y : Ob') → OmegaF.ΩT Q y (Aₖ zero) (strictω₀ Ob' Q y) (strictCell₀ Ob' Q)
strictč₀ Ob' Q y a â b b̂ c ĉ g ǧ f f̌ x x̂ h ȟ = apAssoc (g y) (f y) ȟ f̌ ǧ

------------------------------------------------------------------------
-- The bridge at level 0: the evaluation lemma's data at L₃ is
-- Evaluation.NextLevel.base.

lf₀ : {G : Graph} (s : S ⌈ zero ⌉ G) (t : Top (Stage∞ ⌈ zero ⌉) s)
    → LFamOver zero (mOf zero (fst e₀ s)) (γOf zero (fst e₀ s)) (fst (T₀ s) t)
               (strictΓ₀ Ob (YonP G)) (strictω₀ Ob (YonP G)) (reading zero e₀ e-m₀ Θbᵒ strictΓ₀ canonS₀ s t)
lf₀ {G} s t = lfo (fst (reading zero e₀ e-m₀ Θbᵒ strictΓ₀ canonS₀ s t)) tt refl (λ y → reflᶠ) (λ y → src , refl)
  where
    -- The base is spelled as T₀ and Induction.Interface.reading spell it (not
    -- through local names, which would be compared by unfolding), and the
    -- path is bound without a signature, so that its type is inferred first:
    -- both ends are then compared without unfolding the explicit base.
    src = ap (λ h → fst (hAE (lower s))
                        (fst (Σ⊤ (L (mul (Stage∞ ⌈ zero ⌉) s)) (fst e₀ s) (fst e₀ (can (Stage∞ ⌈ zero ⌉) Ob (YonP G))))
                             (inv (Θbᵒ (L (mul (Stage∞ ⌈ zero ⌉) s)) (fst e₀ s) (fst e₀ (can (Stage∞ ⌈ zero ⌉) Ob (YonP G))))
                                  h)))
             (sym (restrict-id₀ (fst t)))

------------------------------------------------------------------------
-- The base case.

base : P zero
base = record
  { e          = e₀
  ; e-m        = e-m₀
  ; T          = T₀
  ; Θ          = Θbᵒ
  ; Θ-σ        = Θ-σ₀
  ; Θ-ends     = Θ-ends₀
  ; strictΓ    = strictΓ₀
  ; canonS     = canonS₀
  ; strictCell = strictCell₀
  ; strictω    = strictω₀
  ; strictč    = strictč₀
  ; lf         = lf₀
  }
