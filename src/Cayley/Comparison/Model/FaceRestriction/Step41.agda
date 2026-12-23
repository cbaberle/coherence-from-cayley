{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- Restriction to a face commutes with the inverse of λ-abstraction.
--
-- The clause for λ itself is derived from this one in Step79.
--
-- Over abstract Γ, A, B and any face τ, with ι := ι▷ Γ A,
-- RB := RτD (Γ ▷ A) B and B′ := RB [ι], for any conversion e with the
-- ends of the Π clause (FaceRestriction.Step40's ΠR₃, written in these
-- names):
--
--   runlam e t   (RτS (unlam t)) [ι] ≈t unlam (coe e (RτS t))   (Teq)
--
-- One c-same per label (as Conversions.Step27.unlamSub), both sides read as
-- coercions of W := appD (t's label at τ ⊙ σ) (ρD q) a:
--   left   tx's label, RτS's label, a bridge from ι▷'s skeleton to
--          (s , ρD q) (c-apd at reflᶠ), and unlam's label at τ ⊙ σ;
--   right  unlam's label; c-dap4 to the converted boundary of RτS t
--          and the label moved back along ΠD-Rτ (the Π clause's label
--          path; cvS-irr and coeT-dsk for the boundary); appD-Rτ
--          (FaceRestriction.Step37 at level 2, FaceRestriction.Step38 at
--          level 3) with c-appΠ′ over the boundary lemma ΠR-φ for the
--          codomains; c-dap4 along ρD-dsk.
--
-- Spelling.  At K = 3, two spellings of one argument of dsk, coeT, tx,
-- unlam or φ are compared by unfolding the proofs those carry: a type
-- B′ against rx N3 ι RB inside a label took 19 GB, a definition for a
-- section against its body inside φ over a minute, level 2 of the clause
-- taken from a K = 2 lemma (whose terms are not the projections of the
-- K = 3 ones) 64 s, and RτD₃ (Γ ▷ A) B in place of FaceRestriction.Step40's
-- own E3.RB 62 s.  So:
--   * every link is stated once over abstract data in the spelling of
--     the K = 3 terms and their projections (tx-lab³, unlamLp³, …);
--   * the clause is stated with its two sides written out (no
--     abbreviation: an INLINE pragma does not inline when checking),
--     B′ as rx N3 ι RB with FaceRestriction.Step40's ι and RB, the
--     restricted section through RSB (RτS₃ at the type E3.RB);
--   * each level's labels are proved over the K = 3 data (lab₁, lab₂,
--     lab₃), so that runlam's components are the lower ones on the nose;
--   * the core of levels 2 and 3 (module Atₖ) is over abstract sections
--     X and S′ with their label facts as parameters.
------------------------------------------------------------------------

module Cayley.Comparison.Model.FaceRestriction.Step41 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; _≡ᶠ_ ; reflᶠ ; symᶠ ; apᶠ ; coeᶠ ; Thᵉ ; _⊙ᵉ_)
open import Cayley.Comparison.Model.OuterTransport using (_∙ᶠ_)
open import Cayley.Comparison.Model.OuterSigma using (_,ᵉ_ ; fstᵉ ; sndᵉ)
open import Cayley.Comparison.Model.Contexts using (LvlR ; CTw ; CS ; DTw ; DSk)
open import Cayley.Comparison.Model.Terms using (ext ; DSec ; dsk)
open import Cayley.Comparison.Model.Reindexing using (CoeOf ; cmk ; c-co ; c-∘ ; c-inv ; c-same ; CMap ; rx ; cmS ; LvlM)
open import Cayley.Comparison.Model.Substitution using (tx)
open import Cayley.Comparison.Model.Pi using (ΠT ; ΠF ; ΠD ; appD)
open import Cayley.Comparison.Model.Lambda using (unlam ; unlamLp)
open import Cayley.Comparison.Model.Conversions.Base using (Cv ; cvS ; coeT ; coeT-dsk)
open import Cayley.Comparison.Model.Conversions.Relations using (Teq)
open import Cayley.Comparison.Model.Conversions.Step03 using (cvS-irr)
open import Cayley.Comparison.Model.Conversions.Step24 using (ΠFam ; c-appΠ')
open import Cayley.Comparison.Model.Conversions.Step25 using (ΠCod)
open import Cayley.Comparison.Model.Conversions.Step27 using (c-dap4)
open import Cayley.Comparison.Model.FaceRestriction.Restriction using (module Restr)
open import Cayley.Comparison.Model.FaceRestriction.Step03 using (N1 ; N2 ; N3 ; module RI)
open import Cayley.Comparison.Model.FaceRestriction.Step11 using (module IX)
open import Cayley.Comparison.Model.FaceRestriction.Step37 using (module VD)
open import Cayley.Comparison.Model.FaceRestriction.Step39 using (module VP)
open import Cayley.Comparison.Model.FaceRestriction.Step40 using (module VQ)
open import Cayley.Comparison.Model.FaceRestriction.Step06 using (module RS)
open import Cayley.Comparison.Model.FaceRestriction.Step22 using (module RT)
open import Cayley.Comparison.Model.FaceRestriction.Step38 using (module TZ)

------------------------------------------------------------------------
-- A dependent function at a moved point.

c-apd : {C : Set} {Y : C → Set} {F : (c : C) → Y c → Set} (f : (c : C) (y : Y c) → F c y)
        {c c' : C} (p : c ≡ᶠ c') {y : Y c} {y' : Y c'} (py : coeᶠ (apᶠ Y p) y ≡ᶠ y') → CoeOf (f c' y') (f c y)
c-apd f reflᶠ reflᶠ = cmk reflᶠ reflᶠ

------------------------------------------------------------------------
-- The links, over abstract K = 3 data, at each level in the spelling of
-- the projections (level 3: the terms; 2: fstᵉ; 1: fstᵉ ∘ fstᵉ).

-- tx's label.
tx-lab³ : {d : ℕᵉ} {Δ Γ : CTw N3 d} (f : CMap N3 Δ Γ) (A : DTw N3 Γ) (t : DSec N3 Γ A)
          (σ : Thᵉ N3 (suc d)) (s : CS N2 (fstᵉ Δ) σ) (x : LvlR.CL (sndᵉ Δ) σ s)
        → CoeOf (sndᵉ (tx N3 {Δ = Δ} {Γ = Γ} f A t) σ s x) (sndᵉ t σ (cmS N2 (fstᵉ f) σ s) (LvlM.mL (sndᵉ f) σ s x))
tx-lab³ f A t σ s x = c-co _ _

tx-lab² : {d : ℕᵉ} {Δ Γ : CTw N3 d} (f : CMap N3 Δ Γ) (A : DTw N3 Γ) (t : DSec N3 Γ A)
          (σ : Thᵉ N2 (suc d)) (s : CS N1 (fstᵉ (fstᵉ Δ)) σ) (x : LvlR.CL (sndᵉ (fstᵉ Δ)) σ s)
        → CoeOf (sndᵉ (fstᵉ (tx N3 {Δ = Δ} {Γ = Γ} f A t)) σ s x)
                (sndᵉ (fstᵉ t) σ (cmS N1 (fstᵉ (fstᵉ f)) σ s) (LvlM.mL (sndᵉ (fstᵉ f)) σ s x))
tx-lab² f A t σ s x = c-co _ _

tx-lab¹ : {d : ℕᵉ} {Δ Γ : CTw N3 d} (f : CMap N3 Δ Γ) (A : DTw N3 Γ) (t : DSec N3 Γ A)
          (σ : Thᵉ N1 (suc d)) (s : ⊤) (x : LvlR.CL (sndᵉ (fstᵉ (fstᵉ Δ))) σ s)
        → CoeOf (sndᵉ (fstᵉ (fstᵉ (tx N3 {Δ = Δ} {Γ = Γ} f A t))) σ s x)
                (sndᵉ (fstᵉ (fstᵉ t)) σ tt (LvlM.mL (sndᵉ (fstᵉ (fstᵉ f))) σ s x))
tx-lab¹ f A t σ s x = c-co _ _

-- coeT's label.
coeT-lab³ : {d : ℕᵉ} {Γ : CTw N3 d} {A B : DTw N3 Γ} (e : Cv N3 Γ A B) (t : DSec N3 Γ A)
            (σ : Thᵉ N3 (suc d)) (s : CS N2 (fstᵉ Γ) σ) (x : LvlR.CL (sndᵉ Γ) σ s)
          → CoeOf (sndᵉ (coeT N3 {Γ = Γ} {A} {B} e t) σ s x) (sndᵉ t σ s x)
coeT-lab³ e t σ s x = c-∘ (c-co _ _) (c-co _ _)

coeT-lab² : {d : ℕᵉ} {Γ : CTw N3 d} {A B : DTw N3 Γ} (e : Cv N3 Γ A B) (t : DSec N3 Γ A)
            (σ : Thᵉ N2 (suc d)) (s : CS N1 (fstᵉ (fstᵉ Γ)) σ) (x : LvlR.CL (sndᵉ (fstᵉ Γ)) σ s)
          → CoeOf (sndᵉ (fstᵉ (coeT N3 {Γ = Γ} {A} {B} e t)) σ s x) (sndᵉ (fstᵉ t) σ s x)
coeT-lab² e t σ s x = c-∘ (c-co _ _) (c-co _ _)

coeT-lab¹ : {d : ℕᵉ} {Γ : CTw N3 d} {A B : DTw N3 Γ} (e : Cv N3 Γ A B) (t : DSec N3 Γ A)
            (σ : Thᵉ N1 (suc d)) (s : ⊤) (x : LvlR.CL (sndᵉ (fstᵉ (fstᵉ Γ))) σ s)
          → CoeOf (sndᵉ (fstᵉ (fstᵉ (coeT N3 {Γ = Γ} {A} {B} e t))) σ s x) (sndᵉ (fstᵉ (fstᵉ t)) σ s x)
coeT-lab¹ e t σ s x = c-∘ (c-co _ _) (c-co _ _)

-- unlam's label, with the closure and the label as pairs.
unlamLp³ : {d : ℕᵉ} (Γ : CTw N3 d) (A : DTw N3 Γ) (B : DTw N3 (ext N3 Γ A)) (t : DSec N3 Γ (ΠT N3 Γ A B))
           (σ : Thᵉ N3 (suc d)) (s : CS N2 (fstᵉ Γ) σ) (q : DSk N2 (fstᵉ Γ) (fstᵉ A) σ s)
           (x : LvlR.CL (sndᵉ Γ) σ s) (a : sndᵉ A σ s x q)
         → CoeOf (sndᵉ (unlam N3 Γ A B t) σ (s , q) (x , a))
                 (appD N2 (fstᵉ Γ) (fstᵉ A) σ s {ΠFam N2 Γ A B σ s x (dsk N2 (fstᵉ Γ) (fstᵉ (ΠT N3 Γ A B)) (fstᵉ t) σ s)}
                       (sndᵉ t σ s x) q a)
unlamLp³ Γ A B t σ s q x a = unlamLp N2 Γ A B t σ s q x a

unlamLp² : {d : ℕᵉ} (Γ : CTw N3 d) (A : DTw N3 Γ) (B : DTw N3 (ext N3 Γ A)) (t : DSec N3 Γ (ΠT N3 Γ A B))
           (σ : Thᵉ N2 (suc d)) (s : CS N1 (fstᵉ (fstᵉ Γ)) σ) (q : DSk N1 (fstᵉ (fstᵉ Γ)) (fstᵉ (fstᵉ A)) σ s)
           (x : LvlR.CL (sndᵉ (fstᵉ Γ)) σ s) (a : sndᵉ (fstᵉ A) σ s x q)
         → CoeOf (sndᵉ (fstᵉ (unlam N3 Γ A B t)) σ (s , q) (x , a))
                 (appD N1 (fstᵉ (fstᵉ Γ)) (fstᵉ (fstᵉ A)) σ s
                       {ΠFam N1 (fstᵉ Γ) (fstᵉ A) (fstᵉ B) σ s x (dsk N1 (fstᵉ (fstᵉ Γ)) (fstᵉ (fstᵉ (ΠT N3 Γ A B))) (fstᵉ (fstᵉ t)) σ s)}
                       (sndᵉ (fstᵉ t) σ s x) q a)
unlamLp² Γ A B t σ s q x a = unlamLp N1 (fstᵉ Γ) (fstᵉ A) (fstᵉ B) (fstᵉ t) σ s q x a

unlamLp¹ : {d : ℕᵉ} (Γ : CTw N3 d) (A : DTw N3 Γ) (B : DTw N3 (ext N3 Γ A)) (t : DSec N3 Γ (ΠT N3 Γ A B))
           (σ : Thᵉ N1 (suc d)) (x : LvlR.CL (sndᵉ (fstᵉ (fstᵉ Γ))) σ tt) (a : sndᵉ (fstᵉ (fstᵉ A)) σ tt x tt)
         → CoeOf (sndᵉ (fstᵉ (fstᵉ (unlam N3 Γ A B t))) σ tt (x , a)) (sndᵉ (fstᵉ (fstᵉ t)) σ tt x a)
unlamLp¹ Γ A B t σ x a = unlamLp zero (fstᵉ (fstᵉ Γ)) (fstᵉ (fstᵉ A)) (fstᵉ (fstᵉ B)) (fstᵉ (fstᵉ t)) σ tt tt x a

module UL {d d' : ℕᵉ} (τ : Thᵉ (suc d') (suc d)) where
  open Restr τ
  open RI τ
  open IX τ
  open VD τ
  open VP τ
  open VQ τ
  open RS τ
  open RT τ
  open TZ τ

  -- RτS's label at level 2, over abstract K = 3 data.
  RτS-lab² : (Γ : CTw N3 d) (A : DTw N3 Γ) (t : DSec N3 Γ A) (σ : Thᵉ N2 (suc d')) (s : CS N1 (Rτ₁ (fstᵉ (fstᵉ Γ))) σ)
             (x : LvlR.CL (sndᵉ (fstᵉ (Rτ₃ Γ))) σ s)
           → CoeOf (sndᵉ (fstᵉ (RτS₃ Γ A t)) σ s x) (sndᵉ (fstᵉ t) (τ ⊙ᵉ σ) s x)
  RτS-lab² Γ A t σ s x = RτS₂-lab (fstᵉ Γ) (fstᵉ A) (fstᵉ t) σ s x

  module U3 (Γ : CTw N3 d) (A : DTw N3 Γ) (B : DTw N3 (ext N3 Γ A)) where
    module E3 = R3 Γ A B
    module E2 = R2 (fstᵉ Γ) (fstᵉ A) (fstᵉ B)
    module E1 = Q1 (fstᵉ (fstᵉ Γ)) (fstᵉ (fstᵉ A)) (fstᵉ (fstᵉ B))

    -- The restricted unlam t, at the type ι▷'s reindexing reads (E3.RB:
    -- FaceRestriction.Step40's own spelling of B′ is rx N3 E3.ι E3.RB, and a
    -- B′ written with RτD₃ in place of E3.RB costs 62 s against it).
    RSB : DSec N3 (ext N3 Γ A) B → DSec N3 (Rτ₃ (ext N3 Γ A)) E3.RB
    RSB t' = RτS₃ (ext N3 Γ A) B t'

    cXlem³ : (t' : DSec N3 (ext N3 Γ A) B) (σ : Thᵉ N3 (suc d')) (c : CS N2 (fstᵉ (Rτ₃ (ext N3 Γ A))) σ)
             (y : LvlR.CL (sndᵉ (Rτ₃ (ext N3 Γ A))) σ c)
           → CoeOf (sndᵉ (RSB t') σ c y) (sndᵉ t' (τ ⊙ᵉ σ) c y)
    cXlem³ t' σ c y = RτS₃-lab (ext N3 Γ A) B t' σ c y

    cXlem² : (t' : DSec N3 (ext N3 Γ A) B) (σ : Thᵉ N2 (suc d')) (c : CS N1 (fstᵉ (fstᵉ (Rτ₃ (ext N3 Γ A)))) σ)
             (y : LvlR.CL (sndᵉ (fstᵉ (Rτ₃ (ext N3 Γ A)))) σ c)
           → CoeOf (sndᵉ (fstᵉ (RSB t')) σ c y) (sndᵉ (fstᵉ t') (τ ⊙ᵉ σ) c y)
    cXlem² t' σ c y = RτS-lab² (ext N3 Γ A) B t' σ c y

    --------------------------------------------------------------------
    -- Level 1: every label is on the nose up to coercions.

    lab₁ : (e : Cv N3 (Rτ₃ Γ) (RτD₃ Γ (ΠT N3 Γ A B)) (ΠT N3 (Rτ₃ Γ) (RτD₃ Γ A) (rx N3 E3.ι E3.RB))) (t : DSec N3 Γ (ΠT N3 Γ A B)) (σ : Thᵉ N1 (suc d')) (c : ⊤)
           (y : LvlR.CL (sndᵉ (fstᵉ (fstᵉ (ext N3 (Rτ₃ Γ) (RτD₃ Γ A))))) σ c)
         → CoeOf (sndᵉ (fstᵉ (fstᵉ (unlam N3 (Rτ₃ Γ) (RτD₃ Γ A) (rx N3 E3.ι E3.RB) (coeT N3 {Γ = Rτ₃ Γ} {RτD₃ Γ (ΠT N3 Γ A B)} {ΠT N3 (Rτ₃ Γ) (RτD₃ Γ A) (rx N3 E3.ι E3.RB)} e (RτS₃ Γ (ΠT N3 Γ A B) t))))) σ c y) (sndᵉ (fstᵉ (fstᵉ (tx N3 {Δ = ext N3 (Rτ₃ Γ) (RτD₃ Γ A)} {Γ = Rτ₃ (ext N3 Γ A)} E3.ι E3.RB (RSB (unlam N3 Γ A B t))))) σ c y)
    lab₁ e t σ c (x , a) =
      c-∘ (c-∘ (unlamLp¹ (Rτ₃ Γ) (RτD₃ Γ A) (rx N3 E3.ι E3.RB) (coeT N3 {Γ = (Rτ₃ Γ)} {RτD₃ Γ (ΠT N3 Γ A B)} {(ΠT N3 (Rτ₃ Γ) (RτD₃ Γ A) (rx N3 E3.ι E3.RB))} e (RτS₃ Γ (ΠT N3 Γ A B) t)) σ x a)
               (c-appΠ' {D = sndᵉ (fstᵉ (fstᵉ (RτD₃ Γ A))) σ tt x tt} (λ _ → reflᶠ)
                        (c-∘ (coeT-lab¹ {Γ = (Rτ₃ Γ)} {RτD₃ Γ (ΠT N3 Γ A B)} {(ΠT N3 (Rτ₃ Γ) (RτD₃ Γ A) (rx N3 E3.ι E3.RB))} e (RτS₃ Γ (ΠT N3 Γ A B) t) σ tt x) (cmk reflᶠ reflᶠ))
                        a))
          (c-inv (c-∘ (tx-lab¹ {Δ = (ext N3 (Rτ₃ Γ) (RτD₃ Γ A))} {Γ = Rτ₃ (ext N3 Γ A)} E3.ι E3.RB (RSB (unlam N3 Γ A B t)) σ c (x , a))
                      (c-∘ (cmk reflᶠ reflᶠ) (unlamLp¹ Γ A B t (τ ⊙ᵉ σ) x a))))

    runlam₁ : (e : Cv N3 (Rτ₃ Γ) (RτD₃ Γ (ΠT N3 Γ A B)) (ΠT N3 (Rτ₃ Γ) (RτD₃ Γ A) (rx N3 E3.ι E3.RB))) (t : DSec N3 Γ (ΠT N3 Γ A B))
            → Teq N1 {Γ = fstᵉ (fstᵉ (ext N3 (Rτ₃ Γ) (RτD₃ Γ A)))} {fstᵉ (fstᵉ (rx N3 E3.ι E3.RB))} (fstᵉ (fstᵉ (tx N3 {Δ = ext N3 (Rτ₃ Γ) (RτD₃ Γ A)} {Γ = Rτ₃ (ext N3 Γ A)} E3.ι E3.RB (RSB (unlam N3 Γ A B t))))) (fstᵉ (fstᵉ (unlam N3 (Rτ₃ Γ) (RτD₃ Γ A) (rx N3 E3.ι E3.RB) (coeT N3 {Γ = Rτ₃ Γ} {RτD₃ Γ (ΠT N3 Γ A B)} {ΠT N3 (Rτ₃ Γ) (RτD₃ Γ A) (rx N3 E3.ι E3.RB)} e (RτS₃ Γ (ΠT N3 Γ A B) t)))))
    runlam₁ e t = record {} ,ᵉ (λ σ c y → c-same (c-co _ _) (lab₁ e t σ c y))

    --------------------------------------------------------------------
    -- Level 2.

    module At₂ (t : DSec N3 Γ (ΠT N3 Γ A B)) (σ : Thᵉ N2 (suc d'))
               (s₀ : CS N1 (Rτ₁ (fstᵉ (fstᵉ Γ))) σ) (q : DSk N1 (Rτ₁ (fstᵉ (fstᵉ Γ))) (RτD₁ (fstᵉ (fstᵉ Γ)) (fstᵉ (fstᵉ A))) σ s₀)
               (x : LvlR.CL (sndᵉ (fstᵉ (Rτ₃ Γ))) σ s₀) (a : sndᵉ (fstᵉ (RτD₃ Γ A)) σ s₀ x q)
               (X : DSec N3 (Rτ₃ (ext N3 Γ A)) E3.RB)
               (cX : CoeOf (sndᵉ (fstᵉ X) σ (cmS N1 (fstᵉ (fstᵉ E3.ι)) σ (s₀ , q)) (LvlM.mL (sndᵉ (fstᵉ E3.ι)) σ (s₀ , q) (x , a)))
                           (sndᵉ (fstᵉ (unlam N3 Γ A B t)) (τ ⊙ᵉ σ) (cmS N1 (fstᵉ (fstᵉ E3.ι)) σ (s₀ , q))
                                 (LvlM.mL (sndᵉ (fstᵉ E3.ι)) σ (s₀ , q) (x , a))))
               (S' : DSec N3 (Rτ₃ Γ) (ΠT N3 (Rτ₃ Γ) (RτD₃ Γ A) (rx N3 E3.ι E3.RB)))
               (cS : CoeOf (sndᵉ (fstᵉ S') σ s₀ x) (sndᵉ (fstᵉ t) (τ ⊙ᵉ σ) s₀ x))
               (pS : cvS N1 {Γ = fstᵉ (fstᵉ (Rτ₃ Γ))} {fstᵉ (fstᵉ (RτD₃ Γ (ΠT N3 Γ A B)))} {fstᵉ (fstᵉ (ΠT N3 (Rτ₃ Γ) (RτD₃ Γ A) (rx N3 E3.ι E3.RB)))} E1.ΠR₁ σ s₀
                         (dsk N1 (fstᵉ (fstᵉ (Rτ₃ Γ))) (fstᵉ (fstᵉ (RτD₃ Γ (ΠT N3 Γ A B)))) (fstᵉ (fstᵉ (RτS₃ Γ (ΠT N3 Γ A B) t))) σ s₀)
                     ≡ᶠ dsk N1 (fstᵉ (fstᵉ (Rτ₃ Γ))) (fstᵉ (fstᵉ (ΠT N3 (Rτ₃ Γ) (RτD₃ Γ A) (rx N3 E3.ι E3.RB)))) (fstᵉ (fstᵉ S')) σ s₀) where
      ρq : DSk N1 (fstᵉ (fstᵉ Γ)) (fstᵉ (fstᵉ A)) (τ ⊙ᵉ σ) s₀
      ρq = D1.ρD₁ (fstᵉ (fstᵉ Γ)) (fstᵉ (fstᵉ A)) σ s₀ q
      u₁ : DSk N1 (fstᵉ (fstᵉ (Rτ₃ Γ))) (fstᵉ (fstᵉ (RτD₃ Γ (ΠT N3 Γ A B)))) σ s₀
      u₁ = dsk N1 (fstᵉ (fstᵉ (Rτ₃ Γ))) (fstᵉ (fstᵉ (RτD₃ Γ (ΠT N3 Γ A B)))) (fstᵉ (fstᵉ (RτS₃ Γ (ΠT N3 Γ A B) t))) σ s₀
      u* : DSk N1 (fstᵉ (fstᵉ (Rτ₃ Γ))) (fstᵉ (fstᵉ (ΠT N3 (Rτ₃ Γ) (RτD₃ Γ A) (rx N3 E3.ι E3.RB)))) σ s₀
      u* = cvS N1 {Γ = fstᵉ (fstᵉ (Rτ₃ Γ))} {fstᵉ (fstᵉ (RτD₃ Γ (ΠT N3 Γ A B)))} {fstᵉ (fstᵉ (ΠT N3 (Rτ₃ Γ) (RτD₃ Γ A) (rx N3 E3.ι E3.RB)))} E1.ΠR₁ σ s₀ u₁
      ρu : DSk N1 (fstᵉ (fstᵉ Γ)) (fstᵉ (fstᵉ (ΠT N3 Γ A B))) (τ ⊙ᵉ σ) s₀
      ρu = D1.ρD₁ (fstᵉ (fstᵉ Γ)) (fstᵉ (fstᵉ (ΠT N3 Γ A B))) σ s₀ u₁
      -- The common point.
      W : ΠCod N1 (fstᵉ Γ) (fstᵉ A) (fstᵉ B) (τ ⊙ᵉ σ) s₀ x (dsk N1 (fstᵉ (fstᵉ Γ)) (fstᵉ (fstᵉ (ΠT N3 Γ A B))) (fstᵉ (fstᵉ t)) (τ ⊙ᵉ σ) s₀) ρq a
      W = appD N1 (fstᵉ (fstᵉ Γ)) (fstᵉ (fstᵉ A)) (τ ⊙ᵉ σ) s₀
               {ΠFam N1 (fstᵉ Γ) (fstᵉ A) (fstᵉ B) (τ ⊙ᵉ σ) s₀ x (dsk N1 (fstᵉ (fstᵉ Γ)) (fstᵉ (fstᵉ (ΠT N3 Γ A B))) (fstᵉ (fstᵉ t)) (τ ⊙ᵉ σ) s₀)}
               (sndᵉ (fstᵉ t) (τ ⊙ᵉ σ) s₀ x) ρq a
      Lc : CoeOf (sndᵉ (fstᵉ (tx N3 {Δ = (ext N3 (Rτ₃ Γ) (RτD₃ Γ A))} {Γ = Rτ₃ (ext N3 Γ A)} E3.ι E3.RB X)) σ (s₀ , q) (x , a)) W
      Lc = c-∘ (tx-lab² {Δ = (ext N3 (Rτ₃ Γ) (RτD₃ Γ A))} {Γ = Rτ₃ (ext N3 Γ A)} E3.ι E3.RB X σ (s₀ , q) (x , a))
               (c-∘ cX
                    (c-∘ (c-inv (c-apd {C = CS N1 (fstᵉ (fstᵉ (ext N3 Γ A))) (τ ⊙ᵉ σ)} {Y = LvlR.CL (sndᵉ (fstᵉ (ext N3 Γ A))) (τ ⊙ᵉ σ)}
                                       (λ c y → sndᵉ (fstᵉ (unlam N3 Γ A B t)) (τ ⊙ᵉ σ) c y)
                                       {cmS N1 (fstᵉ (fstᵉ E3.ι)) σ (s₀ , q)} {s₀ , ρq} reflᶠ
                                       {LvlM.mL (sndᵉ (fstᵉ E3.ι)) σ (s₀ , q) (x , a)} {x , a} reflᶠ))
                         (unlamLp² Γ A B t (τ ⊙ᵉ σ) s₀ ρq x a)))
      R1 : CoeOf (sndᵉ (fstᵉ (unlam N3 (Rτ₃ Γ) (RτD₃ Γ A) (rx N3 E3.ι E3.RB) S')) σ (s₀ , q) (x , a))
                 (appD N1 (fstᵉ (fstᵉ (Rτ₃ Γ))) (fstᵉ (fstᵉ (RτD₃ Γ A))) σ s₀
                       {ΠFam N1 (fstᵉ (Rτ₃ Γ)) (fstᵉ (RτD₃ Γ A)) (fstᵉ (rx N3 E3.ι E3.RB)) σ s₀ x (dsk N1 (fstᵉ (fstᵉ (Rτ₃ Γ))) (fstᵉ (fstᵉ (ΠT N3 (Rτ₃ Γ) (RτD₃ Γ A) (rx N3 E3.ι E3.RB)))) (fstᵉ (fstᵉ S')) σ s₀)}
                       (sndᵉ (fstᵉ S') σ s₀ x) q a)
      R1 = unlamLp² (Rτ₃ Γ) (RτD₃ Γ A) (rx N3 E3.ι E3.RB) S' σ s₀ q x a
      Tf' : DSk N1 (Rτ₁ (fstᵉ (fstᵉ Γ))) (RτD₁ (fstᵉ (fstᵉ Γ)) (fstᵉ (fstᵉ A))) σ s₀ → Set
      Tf' = ΠFam N1 (fstᵉ (Rτ₃ Γ)) (fstᵉ (RτD₃ Γ A)) (fstᵉ (rx N3 E3.ι E3.RB)) σ s₀ x u*
      Tf : DSk N1 (fstᵉ (fstᵉ Γ)) (fstᵉ (fstᵉ A)) (τ ⊙ᵉ σ) s₀ → Set
      Tf = ΠFam N1 (fstᵉ Γ) (fstᵉ A) (fstᵉ B) (τ ⊙ᵉ σ) s₀ x ρu
      Hh : (r : DSk N1 (Rτ₁ (fstᵉ (fstᵉ Γ))) (RτD₁ (fstᵉ (fstᵉ Γ)) (fstᵉ (fstᵉ A))) σ s₀)
         → Tf' r ≡ᶠ Tf (D1.ρD₁ (fstᵉ (fstᵉ Γ)) (fstᵉ (fstᵉ A)) σ s₀ r)
      Hh = E2.H σ s₀ x u₁
      PDR : ΠD N1 (Rτ₁ (fstᵉ (fstᵉ Γ))) (RτD₁ (fstᵉ (fstᵉ Γ)) (fstᵉ (fstᵉ A))) σ s₀ Tf'
            ≡ᶠ ΠD N1 (fstᵉ (fstᵉ Γ)) (fstᵉ (fstᵉ A)) (τ ⊙ᵉ σ) s₀ Tf
      PDR = P1.ΠD-Rτ (fstᵉ (fstᵉ Γ)) (fstᵉ (fstᵉ A)) σ s₀ {Tf'} {Tf} Hh
      pρ : ρu ≡ᶠ dsk N1 (fstᵉ (fstᵉ Γ)) (fstᵉ (fstᵉ (ΠT N3 Γ A B))) (fstᵉ (fstᵉ t)) (τ ⊙ᵉ σ) s₀
      pρ = ρD-dsk₁ (fstᵉ (fstᵉ Γ)) (fstᵉ (fstᵉ (ΠT N3 Γ A B))) (fstᵉ (fstᵉ t)) σ s₀
      G* : ΠF N1 (fstᵉ Γ) (fstᵉ A) (fstᵉ B) (τ ⊙ᵉ σ) s₀ x ρu
      G* = coeᶠ (apᶠ (ΠF N1 (fstᵉ Γ) (fstᵉ A) (fstᵉ B) (τ ⊙ᵉ σ) s₀ x) (symᶠ pρ)) (sndᵉ (fstᵉ t) (τ ⊙ᵉ σ) s₀ x)
      G** : ΠD N1 (Rτ₁ (fstᵉ (fstᵉ Γ))) (RτD₁ (fstᵉ (fstᵉ Γ)) (fstᵉ (fstᵉ A))) σ s₀ Tf'
      G** = coeᶠ (symᶠ PDR) G*
      cG** : CoeOf G** (sndᵉ (fstᵉ t) (τ ⊙ᵉ σ) s₀ x)
      cG** = c-∘ (c-co (symᶠ PDR) G*) (c-co (apᶠ (ΠF N1 (fstᵉ Γ) (fstᵉ A) (fstᵉ B) (τ ⊙ᵉ σ) s₀ x) (symᶠ pρ)) (sndᵉ (fstᵉ t) (τ ⊙ᵉ σ) s₀ x))
      R2 : CoeOf (appD N1 (fstᵉ (fstᵉ (Rτ₃ Γ))) (fstᵉ (fstᵉ (RτD₃ Γ A))) σ s₀
                       {ΠFam N1 (fstᵉ (Rτ₃ Γ)) (fstᵉ (RτD₃ Γ A)) (fstᵉ (rx N3 E3.ι E3.RB)) σ s₀ x (dsk N1 (fstᵉ (fstᵉ (Rτ₃ Γ))) (fstᵉ (fstᵉ (ΠT N3 (Rτ₃ Γ) (RτD₃ Γ A) (rx N3 E3.ι E3.RB)))) (fstᵉ (fstᵉ S')) σ s₀)}
                       (sndᵉ (fstᵉ S') σ s₀ x) q a)
                 (appD N1 (fstᵉ (fstᵉ (Rτ₃ Γ))) (fstᵉ (fstᵉ (RτD₃ Γ A))) σ s₀ {ΠFam N1 (fstᵉ (Rτ₃ Γ)) (fstᵉ (RτD₃ Γ A)) (fstᵉ (rx N3 E3.ι E3.RB)) σ s₀ x u*} G** q a)
      R2 = c-dap4 {U = DSk N1 (fstᵉ (fstᵉ (Rτ₃ Γ))) (fstᵉ (fstᵉ (ΠT N3 (Rτ₃ Γ) (RτD₃ Γ A) (rx N3 E3.ι E3.RB)))) σ s₀} {Q = DSk N1 (fstᵉ (fstᵉ (Rτ₃ Γ))) (fstᵉ (fstᵉ (RτD₃ Γ A))) σ s₀}
                  {Fm = ΠF N1 (fstᵉ (Rτ₃ Γ)) (fstᵉ (RτD₃ Γ A)) (fstᵉ (rx N3 E3.ι E3.RB)) σ s₀ x} {Al = sndᵉ (fstᵉ (RτD₃ Γ A)) σ s₀ x}
                  {R = λ u g q' a' → ΠCod N1 (fstᵉ (Rτ₃ Γ)) (fstᵉ (RτD₃ Γ A)) (fstᵉ (rx N3 E3.ι E3.RB)) σ s₀ x u q' a'}
                  (λ u g q' a' → appD N1 (fstᵉ (fstᵉ (Rτ₃ Γ))) (fstᵉ (fstᵉ (RτD₃ Γ A))) σ s₀ {ΠFam N1 (fstᵉ (Rτ₃ Γ)) (fstᵉ (RτD₃ Γ A)) (fstᵉ (rx N3 E3.ι E3.RB)) σ s₀ x u} g q' a')
                  pS (c-∘ cS (c-inv cG**)) reflᶠ (cmk reflᶠ reflᶠ)
      R3a : CoeOf (appD N1 (fstᵉ (fstᵉ Γ)) (fstᵉ (fstᵉ A)) (τ ⊙ᵉ σ) s₀ {Tf} (coeᶠ PDR G**) ρq)
                  (appD N1 (Rτ₁ (fstᵉ (fstᵉ Γ))) (RτD₁ (fstᵉ (fstᵉ Γ)) (fstᵉ (fstᵉ A))) σ s₀ {Tf'} G** q)
      R3a = P1.appD-Rτ (fstᵉ (fstᵉ Γ)) (fstᵉ (fstᵉ A)) σ s₀ {Tf'} {Tf} Hh G** q
      hc : (a' : sndᵉ (fstᵉ (RτD₃ Γ A)) σ s₀ x q)
         → ΠCod N1 (fstᵉ Γ) (fstᵉ A) (fstᵉ B) (τ ⊙ᵉ σ) s₀ x ρu ρq a' ≡ᶠ ΠCod N1 (fstᵉ (Rτ₃ Γ)) (fstᵉ (RτD₃ Γ A)) (fstᵉ (rx N3 E3.ι E3.RB)) σ s₀ x u* q a'
      hc a' = symᶠ (apᶠ (sndᵉ (fstᵉ B) (τ ⊙ᵉ σ) (s₀ , ρq) (x , a')) (E1.ΠR-φ σ s₀ u₁ q))
      R3 : CoeOf (appD N1 (Rτ₁ (fstᵉ (fstᵉ Γ))) (RτD₁ (fstᵉ (fstᵉ Γ)) (fstᵉ (fstᵉ A))) σ s₀ {Tf'} G** q a)
                 (appD N1 (fstᵉ (fstᵉ Γ)) (fstᵉ (fstᵉ A)) (τ ⊙ᵉ σ) s₀ {Tf} (coeᶠ PDR G**) ρq a)
      R3 = c-appΠ' {D = sndᵉ (fstᵉ (RτD₃ Γ A)) σ s₀ x q} {C₁ = ΠCod N1 (fstᵉ (Rτ₃ Γ)) (fstᵉ (RτD₃ Γ A)) (fstᵉ (rx N3 E3.ι E3.RB)) σ s₀ x u* q}
                   {C₂ = ΠCod N1 (fstᵉ Γ) (fstᵉ A) (fstᵉ B) (τ ⊙ᵉ σ) s₀ x ρu ρq}
                   {G₁ = appD N1 (Rτ₁ (fstᵉ (fstᵉ Γ))) (RτD₁ (fstᵉ (fstᵉ Γ)) (fstᵉ (fstᵉ A))) σ s₀ {Tf'} G** q}
                   {G₂ = appD N1 (fstᵉ (fstᵉ Γ)) (fstᵉ (fstᵉ A)) (τ ⊙ᵉ σ) s₀ {Tf} (coeᶠ PDR G**) ρq}
                   hc (c-inv R3a) a
      R4 : CoeOf W (appD N1 (fstᵉ (fstᵉ Γ)) (fstᵉ (fstᵉ A)) (τ ⊙ᵉ σ) s₀ {Tf} (coeᶠ PDR G**) ρq a)
      R4 = c-dap4 {U = DSk N1 (fstᵉ (fstᵉ Γ)) (fstᵉ (fstᵉ (ΠT N3 Γ A B))) (τ ⊙ᵉ σ) s₀} {Q = DSk N1 (fstᵉ (fstᵉ Γ)) (fstᵉ (fstᵉ A)) (τ ⊙ᵉ σ) s₀}
                  {Fm = ΠF N1 (fstᵉ Γ) (fstᵉ A) (fstᵉ B) (τ ⊙ᵉ σ) s₀ x} {Al = sndᵉ (fstᵉ A) (τ ⊙ᵉ σ) s₀ x}
                  {R = λ u g q' a' → ΠCod N1 (fstᵉ Γ) (fstᵉ A) (fstᵉ B) (τ ⊙ᵉ σ) s₀ x u q' a'}
                  (λ u g q' a' → appD N1 (fstᵉ (fstᵉ Γ)) (fstᵉ (fstᵉ A)) (τ ⊙ᵉ σ) s₀ {ΠFam N1 (fstᵉ Γ) (fstᵉ A) (fstᵉ B) (τ ⊙ᵉ σ) s₀ x u} g q' a')
                  pρ (c-inv (c-∘ (c-co PDR G**) cG**)) reflᶠ (cmk reflᶠ reflᶠ)
      Rc : CoeOf (sndᵉ (fstᵉ (unlam N3 (Rτ₃ Γ) (RτD₃ Γ A) (rx N3 E3.ι E3.RB) S')) σ (s₀ , q) (x , a)) W
      Rc = c-∘ R1 (c-∘ R2 (c-∘ R3 (c-inv R4)))

    lab₂ : (e : Cv N3 (Rτ₃ Γ) (RτD₃ Γ (ΠT N3 Γ A B)) (ΠT N3 (Rτ₃ Γ) (RτD₃ Γ A) (rx N3 E3.ι E3.RB))) (t : DSec N3 Γ (ΠT N3 Γ A B)) (σ : Thᵉ N2 (suc d'))
           (c : CS N1 (fstᵉ (fstᵉ (ext N3 (Rτ₃ Γ) (RτD₃ Γ A)))) σ) (y : LvlR.CL (sndᵉ (fstᵉ (ext N3 (Rτ₃ Γ) (RτD₃ Γ A)))) σ c)
         → CoeOf (sndᵉ (fstᵉ (unlam N3 (Rτ₃ Γ) (RτD₃ Γ A) (rx N3 E3.ι E3.RB) (coeT N3 {Γ = Rτ₃ Γ} {RτD₃ Γ (ΠT N3 Γ A B)} {ΠT N3 (Rτ₃ Γ) (RτD₃ Γ A) (rx N3 E3.ι E3.RB)} e (RτS₃ Γ (ΠT N3 Γ A B) t)))) σ c y) (sndᵉ (fstᵉ (tx N3 {Δ = ext N3 (Rτ₃ Γ) (RτD₃ Γ A)} {Γ = Rτ₃ (ext N3 Γ A)} E3.ι E3.RB (RSB (unlam N3 Γ A B t)))) σ c y)
    lab₂ e t σ (s₀ , q) (x , a) = c-∘ P.Rc (c-inv P.Lc)
      where
        module P = At₂ t σ s₀ q x a (RSB (unlam N3 Γ A B t))
                       (cXlem² (unlam N3 Γ A B t) σ (cmS N1 (fstᵉ (fstᵉ E3.ι)) σ (s₀ , q))
                                 (LvlM.mL (sndᵉ (fstᵉ E3.ι)) σ (s₀ , q) (x , a)))
                       (coeT N3 {Γ = (Rτ₃ Γ)} {RτD₃ Γ (ΠT N3 Γ A B)} {(ΠT N3 (Rτ₃ Γ) (RτD₃ Γ A) (rx N3 E3.ι E3.RB))} e (RτS₃ Γ (ΠT N3 Γ A B) t))
                       (c-∘ (coeT-lab² {Γ = (Rτ₃ Γ)} {RτD₃ Γ (ΠT N3 Γ A B)} {(ΠT N3 (Rτ₃ Γ) (RτD₃ Γ A) (rx N3 E3.ι E3.RB))} e (RτS₃ Γ (ΠT N3 Γ A B) t) σ s₀ x) (RτS-lab² Γ (ΠT N3 Γ A B) t σ s₀ x))
                       (cvS-irr N1 {Γ = fstᵉ (fstᵉ (Rτ₃ Γ))} {fstᵉ (fstᵉ (RτD₃ Γ (ΠT N3 Γ A B)))} {fstᵉ (fstᵉ (ΠT N3 (Rτ₃ Γ) (RτD₃ Γ A) (rx N3 E3.ι E3.RB)))} E1.ΠR₁ (fstᵉ (fstᵉ e)) σ s₀
                                (dsk N1 (fstᵉ (fstᵉ (Rτ₃ Γ))) (fstᵉ (fstᵉ (RτD₃ Γ (ΠT N3 Γ A B)))) (fstᵉ (fstᵉ (RτS₃ Γ (ΠT N3 Γ A B) t))) σ s₀)
                        ∙ᶠ coeT-dsk N1 {Γ = fstᵉ (fstᵉ (Rτ₃ Γ))} {fstᵉ (fstᵉ (RτD₃ Γ (ΠT N3 Γ A B)))} {fstᵉ (fstᵉ (ΠT N3 (Rτ₃ Γ) (RτD₃ Γ A) (rx N3 E3.ι E3.RB)))}
                                    (fstᵉ (fstᵉ e)) (fstᵉ (fstᵉ (RτS₃ Γ (ΠT N3 Γ A B) t))) σ s₀)

    runlam₂ : (e : Cv N3 (Rτ₃ Γ) (RτD₃ Γ (ΠT N3 Γ A B)) (ΠT N3 (Rτ₃ Γ) (RτD₃ Γ A) (rx N3 E3.ι E3.RB))) (t : DSec N3 Γ (ΠT N3 Γ A B))
            → Teq N2 {Γ = fstᵉ (ext N3 (Rτ₃ Γ) (RτD₃ Γ A))} {fstᵉ (rx N3 E3.ι E3.RB)} (fstᵉ (tx N3 {Δ = ext N3 (Rτ₃ Γ) (RτD₃ Γ A)} {Γ = Rτ₃ (ext N3 Γ A)} E3.ι E3.RB (RSB (unlam N3 Γ A B t)))) (fstᵉ (unlam N3 (Rτ₃ Γ) (RτD₃ Γ A) (rx N3 E3.ι E3.RB) (coeT N3 {Γ = Rτ₃ Γ} {RτD₃ Γ (ΠT N3 Γ A B)} {ΠT N3 (Rτ₃ Γ) (RτD₃ Γ A) (rx N3 E3.ι E3.RB)} e (RτS₃ Γ (ΠT N3 Γ A B) t))))
    runlam₂ e t = runlam₁ e t ,ᵉ (λ σ c y → c-same (c-co _ _) (lab₂ e t σ c y))

    --------------------------------------------------------------------
    -- Level 3.

    module At₃ (t : DSec N3 Γ (ΠT N3 Γ A B)) (σ : Thᵉ N3 (suc d'))
               (s₀ : CS N2 (Rτ₂ (fstᵉ Γ)) σ) (q : DSk N2 (Rτ₂ (fstᵉ Γ)) (RτD₂ (fstᵉ Γ) (fstᵉ A)) σ s₀)
               (x : LvlR.CL (sndᵉ (Rτ₃ Γ)) σ s₀) (a : sndᵉ (RτD₃ Γ A) σ s₀ x q)
               (X : DSec N3 (Rτ₃ (ext N3 Γ A)) E3.RB)
               (cX : CoeOf (sndᵉ X σ (cmS N2 (fstᵉ E3.ι) σ (s₀ , q)) (LvlM.mL (sndᵉ E3.ι) σ (s₀ , q) (x , a)))
                           (sndᵉ (unlam N3 Γ A B t) (τ ⊙ᵉ σ) (cmS N2 (fstᵉ E3.ι) σ (s₀ , q)) (LvlM.mL (sndᵉ E3.ι) σ (s₀ , q) (x , a))))
               (S' : DSec N3 (Rτ₃ Γ) (ΠT N3 (Rτ₃ Γ) (RτD₃ Γ A) (rx N3 E3.ι E3.RB)))
               (cS : CoeOf (sndᵉ S' σ s₀ x) (sndᵉ t (τ ⊙ᵉ σ) s₀ x))
               (pS : cvS N2 {Γ = fstᵉ (Rτ₃ Γ)} {fstᵉ (RτD₃ Γ (ΠT N3 Γ A B))} {fstᵉ (ΠT N3 (Rτ₃ Γ) (RτD₃ Γ A) (rx N3 E3.ι E3.RB))} E2.ΠR₂ σ s₀
                         (dsk N2 (fstᵉ (Rτ₃ Γ)) (fstᵉ (RτD₃ Γ (ΠT N3 Γ A B))) (fstᵉ (RτS₃ Γ (ΠT N3 Γ A B) t)) σ s₀)
                     ≡ᶠ dsk N2 (fstᵉ (Rτ₃ Γ)) (fstᵉ (ΠT N3 (Rτ₃ Γ) (RτD₃ Γ A) (rx N3 E3.ι E3.RB))) (fstᵉ S') σ s₀) where
      ρq : DSk N2 (fstᵉ Γ) (fstᵉ A) (τ ⊙ᵉ σ) s₀
      ρq = D2.ρD₂ (fstᵉ Γ) (fstᵉ A) σ s₀ q
      u₁ : DSk N2 (fstᵉ (Rτ₃ Γ)) (fstᵉ (RτD₃ Γ (ΠT N3 Γ A B))) σ s₀
      u₁ = dsk N2 (fstᵉ (Rτ₃ Γ)) (fstᵉ (RτD₃ Γ (ΠT N3 Γ A B))) (fstᵉ (RτS₃ Γ (ΠT N3 Γ A B) t)) σ s₀
      u* : DSk N2 (fstᵉ (Rτ₃ Γ)) (fstᵉ (ΠT N3 (Rτ₃ Γ) (RτD₃ Γ A) (rx N3 E3.ι E3.RB))) σ s₀
      u* = cvS N2 {Γ = fstᵉ (Rτ₃ Γ)} {fstᵉ (RτD₃ Γ (ΠT N3 Γ A B))} {fstᵉ (ΠT N3 (Rτ₃ Γ) (RτD₃ Γ A) (rx N3 E3.ι E3.RB))} E2.ΠR₂ σ s₀ u₁
      ρu : DSk N2 (fstᵉ Γ) (fstᵉ (ΠT N3 Γ A B)) (τ ⊙ᵉ σ) s₀
      ρu = D2.ρD₂ (fstᵉ Γ) (fstᵉ (ΠT N3 Γ A B)) σ s₀ u₁
      -- The common point.
      W : ΠCod N2 Γ A B (τ ⊙ᵉ σ) s₀ x (dsk N2 (fstᵉ Γ) (fstᵉ (ΠT N3 Γ A B)) (fstᵉ t) (τ ⊙ᵉ σ) s₀) ρq a
      W = appD N2 (fstᵉ Γ) (fstᵉ A) (τ ⊙ᵉ σ) s₀ {ΠFam N2 Γ A B (τ ⊙ᵉ σ) s₀ x (dsk N2 (fstᵉ Γ) (fstᵉ (ΠT N3 Γ A B)) (fstᵉ t) (τ ⊙ᵉ σ) s₀)}
               (sndᵉ t (τ ⊙ᵉ σ) s₀ x) ρq a
      Lc : CoeOf (sndᵉ (tx N3 {Δ = (ext N3 (Rτ₃ Γ) (RτD₃ Γ A))} {Γ = Rτ₃ (ext N3 Γ A)} E3.ι E3.RB X) σ (s₀ , q) (x , a)) W
      Lc = c-∘ (tx-lab³ {Δ = (ext N3 (Rτ₃ Γ) (RτD₃ Γ A))} {Γ = Rτ₃ (ext N3 Γ A)} E3.ι E3.RB X σ (s₀ , q) (x , a))
               (c-∘ cX
                    (c-∘ (c-inv (c-apd {C = CS N2 (fstᵉ (ext N3 Γ A)) (τ ⊙ᵉ σ)} {Y = LvlR.CL (sndᵉ (ext N3 Γ A)) (τ ⊙ᵉ σ)}
                                       (λ c y → sndᵉ (unlam N3 Γ A B t) (τ ⊙ᵉ σ) c y)
                                       {cmS N2 (fstᵉ E3.ι) σ (s₀ , q)} {s₀ , ρq} reflᶠ
                                       {LvlM.mL (sndᵉ E3.ι) σ (s₀ , q) (x , a)} {x , a} reflᶠ))
                         (unlamLp³ Γ A B t (τ ⊙ᵉ σ) s₀ ρq x a)))
      R1 : CoeOf (sndᵉ (unlam N3 (Rτ₃ Γ) (RτD₃ Γ A) (rx N3 E3.ι E3.RB) S') σ (s₀ , q) (x , a))
                 (appD N2 (fstᵉ (Rτ₃ Γ)) (fstᵉ (RτD₃ Γ A)) σ s₀ {ΠFam N2 (Rτ₃ Γ) (RτD₃ Γ A) (rx N3 E3.ι E3.RB) σ s₀ x (dsk N2 (fstᵉ (Rτ₃ Γ)) (fstᵉ (ΠT N3 (Rτ₃ Γ) (RτD₃ Γ A) (rx N3 E3.ι E3.RB))) (fstᵉ S') σ s₀)}
                       (sndᵉ S' σ s₀ x) q a)
      R1 = unlamLp³ (Rτ₃ Γ) (RτD₃ Γ A) (rx N3 E3.ι E3.RB) S' σ s₀ q x a
      Tf' : DSk N2 (Rτ₂ (fstᵉ Γ)) (RτD₂ (fstᵉ Γ) (fstᵉ A)) σ s₀ → Set
      Tf' = ΠFam N2 (Rτ₃ Γ) (RτD₃ Γ A) (rx N3 E3.ι E3.RB) σ s₀ x u*
      Tf : DSk N2 (fstᵉ Γ) (fstᵉ A) (τ ⊙ᵉ σ) s₀ → Set
      Tf = ΠFam N2 Γ A B (τ ⊙ᵉ σ) s₀ x ρu
      Hh : (r : DSk N2 (Rτ₂ (fstᵉ Γ)) (RτD₂ (fstᵉ Γ) (fstᵉ A)) σ s₀) → Tf' r ≡ᶠ Tf (D2.ρD₂ (fstᵉ Γ) (fstᵉ A) σ s₀ r)
      Hh = E3.H σ s₀ x u₁
      PDR : ΠD N2 (Rτ₂ (fstᵉ Γ)) (RτD₂ (fstᵉ Γ) (fstᵉ A)) σ s₀ Tf' ≡ᶠ ΠD N2 (fstᵉ Γ) (fstᵉ A) (τ ⊙ᵉ σ) s₀ Tf
      PDR = P2.ΠD-Rτ (fstᵉ Γ) (fstᵉ A) σ s₀ {Tf'} {Tf} Hh
      pρ : ρu ≡ᶠ dsk N2 (fstᵉ Γ) (fstᵉ (ΠT N3 Γ A B)) (fstᵉ t) (τ ⊙ᵉ σ) s₀
      pρ = ρD-dsk₂ (fstᵉ Γ) (fstᵉ (ΠT N3 Γ A B)) (fstᵉ t) σ s₀
      G* : ΠF N2 Γ A B (τ ⊙ᵉ σ) s₀ x ρu
      G* = coeᶠ (apᶠ (ΠF N2 Γ A B (τ ⊙ᵉ σ) s₀ x) (symᶠ pρ)) (sndᵉ t (τ ⊙ᵉ σ) s₀ x)
      G** : ΠD N2 (Rτ₂ (fstᵉ Γ)) (RτD₂ (fstᵉ Γ) (fstᵉ A)) σ s₀ Tf'
      G** = coeᶠ (symᶠ PDR) G*
      cG** : CoeOf G** (sndᵉ t (τ ⊙ᵉ σ) s₀ x)
      cG** = c-∘ (c-co (symᶠ PDR) G*) (c-co (apᶠ (ΠF N2 Γ A B (τ ⊙ᵉ σ) s₀ x) (symᶠ pρ)) (sndᵉ t (τ ⊙ᵉ σ) s₀ x))
      R2 : CoeOf (appD N2 (fstᵉ (Rτ₃ Γ)) (fstᵉ (RτD₃ Γ A)) σ s₀ {ΠFam N2 (Rτ₃ Γ) (RτD₃ Γ A) (rx N3 E3.ι E3.RB) σ s₀ x (dsk N2 (fstᵉ (Rτ₃ Γ)) (fstᵉ (ΠT N3 (Rτ₃ Γ) (RτD₃ Γ A) (rx N3 E3.ι E3.RB))) (fstᵉ S') σ s₀)}
                       (sndᵉ S' σ s₀ x) q a)
                 (appD N2 (fstᵉ (Rτ₃ Γ)) (fstᵉ (RτD₃ Γ A)) σ s₀ {ΠFam N2 (Rτ₃ Γ) (RτD₃ Γ A) (rx N3 E3.ι E3.RB) σ s₀ x u*} G** q a)
      R2 = c-dap4 {U = DSk N2 (fstᵉ (Rτ₃ Γ)) (fstᵉ (ΠT N3 (Rτ₃ Γ) (RτD₃ Γ A) (rx N3 E3.ι E3.RB))) σ s₀} {Q = DSk N2 (fstᵉ (Rτ₃ Γ)) (fstᵉ (RτD₃ Γ A)) σ s₀}
                  {Fm = ΠF N2 (Rτ₃ Γ) (RτD₃ Γ A) (rx N3 E3.ι E3.RB) σ s₀ x} {Al = sndᵉ (RτD₃ Γ A) σ s₀ x}
                  {R = λ u g q' a' → ΠCod N2 (Rτ₃ Γ) (RτD₃ Γ A) (rx N3 E3.ι E3.RB) σ s₀ x u q' a'}
                  (λ u g q' a' → appD N2 (fstᵉ (Rτ₃ Γ)) (fstᵉ (RτD₃ Γ A)) σ s₀ {ΠFam N2 (Rτ₃ Γ) (RτD₃ Γ A) (rx N3 E3.ι E3.RB) σ s₀ x u} g q' a')
                  pS (c-∘ cS (c-inv cG**)) reflᶠ (cmk reflᶠ reflᶠ)
      R3a : CoeOf (appD N2 (fstᵉ Γ) (fstᵉ A) (τ ⊙ᵉ σ) s₀ {Tf} (coeᶠ PDR G**) ρq)
                  (appD N2 (Rτ₂ (fstᵉ Γ)) (RτD₂ (fstᵉ Γ) (fstᵉ A)) σ s₀ {Tf'} G** q)
      R3a = P2X.appD-Rτ₂ (fstᵉ Γ) (fstᵉ A) σ s₀ {Tf'} {Tf} Hh G** q
      hc : (a' : sndᵉ (RτD₃ Γ A) σ s₀ x q) → ΠCod N2 Γ A B (τ ⊙ᵉ σ) s₀ x ρu ρq a' ≡ᶠ ΠCod N2 (Rτ₃ Γ) (RτD₃ Γ A) (rx N3 E3.ι E3.RB) σ s₀ x u* q a'
      hc a' = symᶠ (apᶠ (sndᵉ B (τ ⊙ᵉ σ) (s₀ , ρq) (x , a')) (E2.ΠR-φ σ s₀ u₁ q))
      R3 : CoeOf (appD N2 (Rτ₂ (fstᵉ Γ)) (RτD₂ (fstᵉ Γ) (fstᵉ A)) σ s₀ {Tf'} G** q a)
                 (appD N2 (fstᵉ Γ) (fstᵉ A) (τ ⊙ᵉ σ) s₀ {Tf} (coeᶠ PDR G**) ρq a)
      R3 = c-appΠ' {D = sndᵉ (RτD₃ Γ A) σ s₀ x q} {C₁ = ΠCod N2 (Rτ₃ Γ) (RτD₃ Γ A) (rx N3 E3.ι E3.RB) σ s₀ x u* q} {C₂ = ΠCod N2 Γ A B (τ ⊙ᵉ σ) s₀ x ρu ρq}
                   {G₁ = appD N2 (Rτ₂ (fstᵉ Γ)) (RτD₂ (fstᵉ Γ) (fstᵉ A)) σ s₀ {Tf'} G** q}
                   {G₂ = appD N2 (fstᵉ Γ) (fstᵉ A) (τ ⊙ᵉ σ) s₀ {Tf} (coeᶠ PDR G**) ρq}
                   hc (c-inv R3a) a
      R4 : CoeOf W (appD N2 (fstᵉ Γ) (fstᵉ A) (τ ⊙ᵉ σ) s₀ {Tf} (coeᶠ PDR G**) ρq a)
      R4 = c-dap4 {U = DSk N2 (fstᵉ Γ) (fstᵉ (ΠT N3 Γ A B)) (τ ⊙ᵉ σ) s₀} {Q = DSk N2 (fstᵉ Γ) (fstᵉ A) (τ ⊙ᵉ σ) s₀}
                  {Fm = ΠF N2 Γ A B (τ ⊙ᵉ σ) s₀ x} {Al = sndᵉ A (τ ⊙ᵉ σ) s₀ x}
                  {R = λ u g q' a' → ΠCod N2 Γ A B (τ ⊙ᵉ σ) s₀ x u q' a'}
                  (λ u g q' a' → appD N2 (fstᵉ Γ) (fstᵉ A) (τ ⊙ᵉ σ) s₀ {ΠFam N2 Γ A B (τ ⊙ᵉ σ) s₀ x u} g q' a')
                  pρ (c-inv (c-∘ (c-co PDR G**) cG**)) reflᶠ (cmk reflᶠ reflᶠ)
      Rc : CoeOf (sndᵉ (unlam N3 (Rτ₃ Γ) (RτD₃ Γ A) (rx N3 E3.ι E3.RB) S') σ (s₀ , q) (x , a)) W
      Rc = c-∘ R1 (c-∘ R2 (c-∘ R3 (c-inv R4)))

    lab₃ : (e : Cv N3 (Rτ₃ Γ) (RτD₃ Γ (ΠT N3 Γ A B)) (ΠT N3 (Rτ₃ Γ) (RτD₃ Γ A) (rx N3 E3.ι E3.RB))) (t : DSec N3 Γ (ΠT N3 Γ A B)) (σ : Thᵉ N3 (suc d'))
           (c : CS N2 (fstᵉ (ext N3 (Rτ₃ Γ) (RτD₃ Γ A))) σ) (y : LvlR.CL (sndᵉ (ext N3 (Rτ₃ Γ) (RτD₃ Γ A))) σ c)
         → CoeOf (sndᵉ (unlam N3 (Rτ₃ Γ) (RτD₃ Γ A) (rx N3 E3.ι E3.RB) (coeT N3 {Γ = Rτ₃ Γ} {RτD₃ Γ (ΠT N3 Γ A B)} {ΠT N3 (Rτ₃ Γ) (RτD₃ Γ A) (rx N3 E3.ι E3.RB)} e (RτS₃ Γ (ΠT N3 Γ A B) t))) σ c y) (sndᵉ (tx N3 {Δ = ext N3 (Rτ₃ Γ) (RτD₃ Γ A)} {Γ = Rτ₃ (ext N3 Γ A)} E3.ι E3.RB (RSB (unlam N3 Γ A B t))) σ c y)
    lab₃ e t σ (s₀ , q) (x , a) = c-∘ P.Rc (c-inv P.Lc)
      where
        module P = At₃ t σ s₀ q x a (RSB (unlam N3 Γ A B t))
                       (cXlem³ (unlam N3 Γ A B t) σ (cmS N2 (fstᵉ E3.ι) σ (s₀ , q))
                                 (LvlM.mL (sndᵉ E3.ι) σ (s₀ , q) (x , a)))
                       (coeT N3 {Γ = (Rτ₃ Γ)} {RτD₃ Γ (ΠT N3 Γ A B)} {(ΠT N3 (Rτ₃ Γ) (RτD₃ Γ A) (rx N3 E3.ι E3.RB))} e (RτS₃ Γ (ΠT N3 Γ A B) t))
                       (c-∘ (coeT-lab³ {Γ = (Rτ₃ Γ)} {RτD₃ Γ (ΠT N3 Γ A B)} {(ΠT N3 (Rτ₃ Γ) (RτD₃ Γ A) (rx N3 E3.ι E3.RB))} e (RτS₃ Γ (ΠT N3 Γ A B) t) σ s₀ x) (RτS₃-lab Γ (ΠT N3 Γ A B) t σ s₀ x))
                       (cvS-irr N2 {Γ = fstᵉ (Rτ₃ Γ)} {fstᵉ (RτD₃ Γ (ΠT N3 Γ A B))} {fstᵉ (ΠT N3 (Rτ₃ Γ) (RτD₃ Γ A) (rx N3 E3.ι E3.RB))} E2.ΠR₂ (fstᵉ e) σ s₀
                                (dsk N2 (fstᵉ (Rτ₃ Γ)) (fstᵉ (RτD₃ Γ (ΠT N3 Γ A B))) (fstᵉ (RτS₃ Γ (ΠT N3 Γ A B) t)) σ s₀)
                        ∙ᶠ coeT-dsk N2 {Γ = fstᵉ (Rτ₃ Γ)} {fstᵉ (RτD₃ Γ (ΠT N3 Γ A B))} {fstᵉ (ΠT N3 (Rτ₃ Γ) (RτD₃ Γ A) (rx N3 E3.ι E3.RB))} (fstᵉ e) (fstᵉ (RτS₃ Γ (ΠT N3 Γ A B) t)) σ s₀)

    -- The unlam clause.
    runlam : (e : Cv N3 (Rτ₃ Γ) (RτD₃ Γ (ΠT N3 Γ A B)) (ΠT N3 (Rτ₃ Γ) (RτD₃ Γ A) (rx N3 E3.ι E3.RB))) (t : DSec N3 Γ (ΠT N3 Γ A B)) → Teq N3 {Γ = (ext N3 (Rτ₃ Γ) (RτD₃ Γ A))} {(rx N3 E3.ι E3.RB)} (tx N3 {Δ = ext N3 (Rτ₃ Γ) (RτD₃ Γ A)} {Γ = Rτ₃ (ext N3 Γ A)} E3.ι E3.RB (RSB (unlam N3 Γ A B t))) (unlam N3 (Rτ₃ Γ) (RτD₃ Γ A) (rx N3 E3.ι E3.RB) (coeT N3 {Γ = Rτ₃ Γ} {RτD₃ Γ (ΠT N3 Γ A B)} {ΠT N3 (Rτ₃ Γ) (RτD₃ Γ A) (rx N3 E3.ι E3.RB)} e (RτS₃ Γ (ΠT N3 Γ A B) t)))
    runlam e t = runlam₂ e t ,ᵉ (λ σ c y → c-same (c-co _ _) (lab₃ e t σ c y))
