{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- What the induction for the correctness theorem carries from each level to
-- the next, at a fixed type of objects.
--
-- The interface P k has four parts: correctness at level k, an explicit
-- equivalence between relational data and homomorphisms, the identification
-- of the canonical cells of strict targets, and the data to which the
-- evaluation lemma applies.  A fifth statement, the structure identity
-- principle, is a theorem at every level (Evaluation.ExplicitTower) and so
-- need not be carried.
--
-- P k is indexed by the outer natural k: structures S ⌈ k ⌉ (cells
-- c₃ … c_{k+2}, the signature context Γₖ k), whose top cells are K_{k+3}
-- (the cell type Aₖ k).  Its fields are:
--
--   (1) correctness, fibrewise over all graphs (collages included):
--       e : S ⌈ k ⌉ G ≃ E k G (with e-m, the composition coordinate), and
--       T : Top (Stage∞ ⌈ k ⌉) s ≃ ⟦ Aₖ k ⟧ (e s).  At k + 1 the step
--       sets e := eNext e T (Evaluation.ExplicitTower).
--   (2) the explicit base Θ : RHom k F u v ≃ Hom (E k) F u v, with
--       Θ-σ, its section at p is a normal form: a point of Γₖ k at the
--       collage with the composition μ of Level2.Base, in normal form
--       (NFC in NormalForms.Interface) over the target point and the
--       relational data, at the end of a path from prj of the section
--       (NFsec); and
--       Θ-ends, its end paths are inv SIP k of the strict relational
--       data of the two collage projections (Ends).
--       At k + 1 the step sets Θ := Θnext Θ core, which lies over Θ.
--   (3) strict targets, for every (Ob' , Q): the coordinates of the
--       canonical structure on Fam Q are the strict point strictΓ
--       (canonS), with the next strict cell strictCell, from which the
--       explicit oracle for this stage is built, for every type of objects
--       (oracleᵖ in Induction.Assembly; the uniqueness of oracles
--       identifies it with the canonical one, and canonS at k + 1
--       follows).  The strict point and cell carry their Cayley lifts Ω
--       (strictω, strictč, through OmegaF Q y of Evaluation.StrictLifts at
--       every base world y : Ob'), so that the next strict cell is the
--       centre of strictCellF in Evaluation.StrictUniqueness on every
--       Fam Q.  At Yon H = Fam (YonP H) these are the strict inputs of the
--       evaluation lemma (Evaluation.NextLevel).
--
--   (4) lf, at every structure and top cell, the data of the evaluation
--       lemma (LFam in Evaluation.NextLevel, at the tower's level k) whose
--       relational point is the relational reading of the top cell's hom
--       datum through Θ (reading, transported to the strict coordinates
--       along e-m and canonS), and whose source cell is T's.  The step at
--       k applies the evaluation lemma at lf, to get T at k + 1, and
--       builds lf at k + 1 (Level3.ClauseCompatibility at every level).
--
-- Only the types are defined here.  P is an outer record, because the data
-- of the evaluation lemma contain outer equations.
------------------------------------------------------------------------

open import Cayley.Correctness.NormalForms.Interface using (NFI ; module NFI)

module Cayley.Correctness.Induction.Interface (Ob : Set) (nfi : NFI) where

open import Cayley.Foundations.Prelude
open import Cayley.Collage.Base
open import Cayley.Recursion.Structures Ob
open import Cayley.LowLevels.Level1 Ob using (isFunctor)
open import Cayley.LowLevels.Level3.IdentityPrinciple1 Ob using (fE)
open import Cayley.LowLevels.Level3.Base0 Ob using (Eᵀ ; Eᴮ)
open import Cayley.Correctness.Syntax.Base using (_≡ᶠ_ ; symᶠ ; module Interp)
open import Cayley.Correctness.Translation.Words using (ℕᵉ)
import Cayley.Correctness.Translation.Tower as SL
open import Cayley.Correctness.Translation.Translation using (𝒞p)
open import Cayley.Correctness.Syntax.RelationalModel using (module RelModel)
open import Cayley.Correctness.Evaluation.StrictLifts using (module Omega ; module OmegaF)
open import Cayley.Correctness.Evaluation.EvaluationRelation using (EvC ; coeCᴿ)
open import Cayley.Correctness.Evaluation.NextLevel using (LFam ; lfam)
open import Cayley.Correctness.Evaluation.ExplicitTower Ob
open import Cayley.Correctness.NormalForms.Interface using ()
open NFI nfi

------------------------------------------------------------------------
-- (2): the normal-form section and the strict data at the ends.

-- At p, the section w of a hom over relational data ρ is a normal form:
-- prj w is a point of Γₖ k at the collage with ΘInv's composition, in
-- normal form over the target point and ρ.
NFsec : (k : ℕᵉ) {H K : Graph} (F : GMap H K) (u : E k H) (v : E k K)
        (ρ : RHom k F u v) (p : hProp) → E k (GIG F p) → Set
NFsec k F u v ρ p w =
  Σ (Ctx k (GIG F p) (μ F (mOf k u) (mOf k v) (fst ρ) p)) (λ γp →
      (prj k w ≡ (μ F (mOf k u) (mOf k v) (fst ρ) p , γp))
    × NFC k F (mOf k u) (mOf k v) (fst ρ) p γp (γOf k v) (λ _ → γOf k u , snd ρ))

-- The strict relational data of the two collage projections out of a
-- normal-form point.
str⊤ : (k : ℕᵉ) {H K : Graph} (F : GMap H K) (u : E k H) (v : E k K) (ρ : RHom k F u v)
       (w : E k (GIG F ⊤ₚ)) → NFsec k F u v ρ ⊤ₚ w → RHom k (fE (Eᵀ F)) w u
str⊤ k F u v ρ w nf =
  tr (λ x → RelPair k (fE (Eᵀ F)) x (prj k u)) (sym (fst (snd nf)))
     ((λ a b c g f → refl) , pr⊤ k F (mOf k u) (mOf k v) (fst ρ) (snd (snd nf)))

str⊥ : (k : ℕᵉ) {H K : Graph} (F : GMap H K) (u : E k H) (v : E k K) (ρ : RHom k F u v)
       (w : E k (GIG F ⊥ₚ)) → NFsec k F u v ρ ⊥ₚ w → RHom k (fE (Eᴮ F)) w v
str⊥ k F u v ρ w nf =
  tr (λ x → RelPair k (fE (Eᴮ F)) x (prj k v)) (sym (fst (snd nf)))
     ((λ a b c g f → refl) , pr⊥ k F (mOf k u) (mOf k v) (fst ρ) (snd (snd nf)))

-- The ends of a hom with normal-form sections are inv SIP of the strict
-- data.
Ends : (k : ℕᵉ) {H K : Graph} (F : GMap H K) (u : E k H) (v : E k K) (ρ : RHom k F u v)
       (h : Hom (E k) F u v) → ((p : hProp) → NFsec k F u v ρ p (fst h p)) → Set₁
Ends k F u v ρ h nf =
    (fst (snd h) ≡ inv (SIP k (Eᵀ F) (fst h ⊤ₚ) u) (str⊤ k F u v ρ (fst h ⊤ₚ) (nf ⊤ₚ)))
  × (snd (snd h) ≡ inv (SIP k (Eᴮ F) (fst h ⊥ₚ) v) (str⊥ k F u v ρ (fst h ⊥ₚ) (nf ⊥ₚ)))

------------------------------------------------------------------------
-- The bridge: the evaluation lemma's data over the relational reading of a
-- structure.

-- The evaluation lemma's data at tower k (Evaluation.NextLevel.LFam) with its
-- source point, source cell, strict point and Ω points given, and its
-- relational data identified with rd.
record LFamOver (k : ℕᵉ) {G : Graph} (m₁ : Comp G) (γ₁ : Ctx k G m₁)
                (a₁ : Interp.⟦_⟧T G m₁ (Aₖ k) γ₁)
                (γ₂ : Ctx k (Yon G) (famcomp (YonP G)))
                (ω : (y : Ob) → Omega.ΩC G y (Γₖ k) γ₂)
                (rd : RelPair k (L m₁) (m₁ , γ₁) (famcomp (YonP G) , γ₂)) : SSet where
  constructor lfo
  field
    φℓ     : isFunctor (L m₁) m₁ (famcomp (YonP G))
    γᵣ     : RelModel.⟦_⟧Cᴿ G (Yon G) m₁ (famcomp (YonP G)) (L m₁) φℓ (Γₖ k) γ₁ γ₂
    bridge : _≡_ {A = RelPair k (L m₁) (m₁ , γ₁) (famcomp (YonP G) , γ₂)} (φℓ , γᵣ) rd
    Eℓ     : (y : Ob) → Interp.⟦_⟧S G m₁ (𝒞p (Γₖ k))
                          (Interp.⟦_⟧S G m₁ (SL.Lvl.θ (SL.tower k)) ((γ₁ , a₁) , y)) ≡ᶠ γ₁
    eℓ     : (y : Ob) → EvC G m₁ φℓ y (Γₖ k) (Interp.⟦_⟧S G m₁ (SL.Lvl.θ (SL.tower k)) ((γ₁ , a₁) , y)) γ₂
                            (coeCᴿ G m₁ φℓ y (symᶠ (Eℓ y)) γᵣ) (ω y)

toLFam : (k : ℕᵉ) {G : Graph} {m₁ : Comp G} {γ₁ : Ctx k G m₁} {a₁ : Interp.⟦_⟧T G m₁ (Aₖ k) γ₁}
         {γ₂ : Ctx k (Yon G) (famcomp (YonP G))} {ω : (y : Ob) → Omega.ΩC G y (Γₖ k) γ₂}
         {rd : RelPair k (L m₁) (m₁ , γ₁) (famcomp (YonP G) , γ₂)}
         (x : LFamOver k m₁ γ₁ a₁ γ₂ ω rd) → LFam G m₁ (LFamOver.φℓ x) (SL.tower k)
toLFam k {γ₁ = γ₁} {a₁} {γ₂} {ω} x = lfam γ₁ a₁ γ₂ (LFamOver.γᵣ x) (LFamOver.Eℓ x) ω (LFamOver.eℓ x)

-- The relational reading of a top cell's hom datum: through the inverse
-- of the explicit base, then along the composition coordinate (e-m) and
-- the strict coordinates of the target (canonS).
reading : (k : ℕᵉ) (e : {G : Graph} → S ⌈ k ⌉ G ≃ E k G)
          (e-m : {G : Graph} (s : S ⌈ k ⌉ G) → mOf k (fst e s) ≡ mul (Stage∞ ⌈ k ⌉) s)
          (Θ : {H K : Graph} (F : GMap H K) (u : E k H) (v : E k K) → RHom k F u v ≃ Hom (E k) F u v)
          (strictΓ : (Ob' : Set) (Q : Ob → Ob' → Set) → Ctx k (Fam Q) (famcomp Q))
          (canonS : (Ob' : Set) (Q : Ob → Ob' → Set)
                 → prj k (fst e (can (Stage∞ ⌈ k ⌉) Ob' Q)) ≡ (famcomp Q , strictΓ Ob' Q))
          {G : Graph} (s : S ⌈ k ⌉ G) (t : Top (Stage∞ ⌈ k ⌉) s)
        → RelPair k (L (mOf k (fst e s))) (prj k (fst e s)) (famcomp (YonP G) , strictΓ Ob (YonP G))
reading k e e-m Θ strictΓ canonS {G} s t =
  tr (λ x → RelPair k (L (mOf k (fst e s))) (prj k (fst e s)) x) (canonS Ob (YonP G))
     (tr (λ m → RelPair k (L m) (prj k (fst e s)) (prj k (fst e (can (Stage∞ ⌈ k ⌉) Ob (YonP G)))))
         (sym (e-m s))
         (inv (Θ (L (mul (Stage∞ ⌈ k ⌉) s)) (fst e s) (fst e (can (Stage∞ ⌈ k ⌉) Ob (YonP G))))
              (restrict (λ {G'} → fst (e {G'})) (fst t))))

------------------------------------------------------------------------
-- The interface.

record P (k : ℕᵉ) : SSet₂ where
  field
    -- (1) Correctness, fibrewise.
    e   : {G : Graph} → S ⌈ k ⌉ G ≃ E k G
    e-m : {G : Graph} (s : S ⌈ k ⌉ G) → mOf k (fst e s) ≡ mul (Stage∞ ⌈ k ⌉) s
    T   : {G : Graph} (s : S ⌈ k ⌉ G) → Top (Stage∞ ⌈ k ⌉) s ≃ CellT k (fst e s)

    -- (2) The explicit base, with its normal-form section and its ends.
    Θ      : {H K : Graph} (F : GMap H K) (u : E k H) (v : E k K) → RHom k F u v ≃ Hom (E k) F u v
    Θ-σ    : {H K : Graph} (F : GMap H K) (u : E k H) (v : E k K) (ρ : RHom k F u v) (p : hProp)
           → NFsec k F u v ρ p (fst (fst (Θ F u v) ρ) p)
    Θ-ends : {H K : Graph} (F : GMap H K) (u : E k H) (v : E k K) (ρ : RHom k F u v)
           → Ends k F u v ρ (fst (Θ F u v) ρ) (Θ-σ F u v ρ)

    -- (3) Strict targets, for every (Ob' , Q), with their Cayley lifts at
    -- every base world y : Ob'.
    strictΓ    : (Ob' : Set) (Q : Ob → Ob' → Set) → Ctx k (Fam Q) (famcomp Q)
    canonS     : (Ob' : Set) (Q : Ob → Ob' → Set)
               → prj k (fst e (can (Stage∞ ⌈ k ⌉) Ob' Q)) ≡ (famcomp Q , strictΓ Ob' Q)
    strictCell : (Ob' : Set) (Q : Ob → Ob' → Set) → Interp.⟦_⟧T (Fam Q) (famcomp Q) (Aₖ k) (strictΓ Ob' Q)
    strictω    : (Ob' : Set) (Q : Ob → Ob' → Set) (y : Ob') → OmegaF.ΩC Q y (Γₖ k) (strictΓ Ob' Q)
    strictč    : (Ob' : Set) (Q : Ob → Ob' → Set) (y : Ob')
               → OmegaF.ΩT Q y (Aₖ k) (strictω Ob' Q y) (strictCell Ob' Q)

    -- The bridge: the evaluation lemma's data over the relational reading.
    lf : {G : Graph} (s : S ⌈ k ⌉ G) (t : Top (Stage∞ ⌈ k ⌉) s)
       → LFamOver k (mOf k (fst e s)) (γOf k (fst e s)) (fst (T s) t)
                  (strictΓ Ob (YonP G)) (strictω Ob (YonP G)) (reading k e e-m Θ strictΓ canonS s t)

  -- The correctness statement at level k: S ⌈ k ⌉ G ≃ 𝔸 k G.
  correctₖ : {G : Graph} → S ⌈ k ⌉ G ≃ 𝔸 k G
  correctₖ = e ● eΣ k
