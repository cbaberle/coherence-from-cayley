{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- Restriction of a term to a face commutes with coercion along a conversion
-- of types.
--
-- For a face τ : Δ^{d'} → Δ^d, over abstract Γ, A, B, t and any τ:
--
--   RτCvₖ e        a conversion e : A ≈ B (Cv) restricts to a conversion
--                  RτD A ≈ RτD B over Rτ Γ.  Level 1 is e's label
--                  equality at τ ⊙ σ on the nose; above, e's label
--                  equality at τ ⊙ σ over ρD q, then ρcvₖ: the two
--                  boundaries cvS e (ρD q) and ρD (cvS (RτCv e) q) are
--                  both levelwise coercions of q across the arities
--                  (dco-cvS, dcoX-ρD), so equal by dcoX-same;
--   rcoeₖ e e′ t   RτS (coe e t) ≈t coe e′ (RτS t) for every conversion
--                  e′ : RτD A ≈ RτD B over Rτ Γ (Teq): every label on
--                  either side is a coercion of t's label at τ ⊙ σ, so
--                  each level is one c-same (coeT-lab, RτSₖ-lab, stated
--                  once over abstract data).
--
-- coe's clause needs no comparison map: coeT keeps the context, and the
-- restricted conversion of a syntactic e can be any one (coeT-irr), so
-- rcoe is stated for every e′.
------------------------------------------------------------------------

module Cayley.Comparison.Model.FaceRestriction.Step23 where

open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; _≡ᶠ_ ; reflᶠ ; apᶠ ; Thᵉ ; _⊙ᵉ_)
open import Cayley.Comparison.Model.OuterTransport using (_∙ᶠ_)
open import Cayley.Comparison.Model.OuterSigma using (ttᵉ ; _,ᵉ_ ; fstᵉ ; sndᵉ)
open import Cayley.Comparison.Model.Contexts using (LvlR ; CTw ; CS ; DTw ; DSk)
open import Cayley.Comparison.Model.Terms using (DSec)
open import Cayley.Comparison.Model.Reindexing using (CoeOf ; cmk ; c-co ; c-∘ ; c-same)
open import Cayley.Comparison.Model.Conversions.Base using (Cv ; cvS ; coeT)
open import Cayley.Comparison.Model.Conversions.Relations using (Teq)
open import Cayley.Comparison.Model.Conversions.Step09 using (dco-cvS)
open import Cayley.Comparison.Model.FaceRestriction.Restriction using (module Restr)
open import Cayley.Comparison.Model.FaceRestriction.Step03 using (N1 ; N2 ; N3)
open import Cayley.Comparison.Model.FaceRestriction.Step05 using (dco→X ; dcoX-∘ ; dcoX-same)
open import Cayley.Comparison.Model.FaceRestriction.Step06 using (module RS)
open import Cayley.Comparison.Model.FaceRestriction.Step22 using (coeT-lab ; module RT)

module RC {d d' : ℕᵉ} (τ : Thᵉ (suc d') (suc d)) where
  open Restr τ
  open RS τ
  open RT τ using (RτS₂-lab ; RτS₃-lab)

  ----------------------------------------------------------------------
  -- Restriction of conversions.

  RτCv₁ : (Γ : CTw N1 d) {A B : DTw N1 Γ} → Cv N1 Γ A B → Cv N1 (Rτ₁ Γ) (RτD₁ Γ A) (RτD₁ Γ B)
  RτCv₁ Γ e = ttᵉ ,ᵉ (λ σ s x q → sndᵉ e (τ ⊙ᵉ σ) s x q)

  -- The two boundaries at level 1.
  ρcv₁ : (Γ : CTw N1 d) {A B : DTw N1 Γ} (e : Cv N1 Γ A B) {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d')) (s : CS N1 (Rτ₁ Γ) σ)
         (q : DSk N1 (Rτ₁ Γ) (RτD₁ Γ A) σ s)
       → cvS N1 {Γ = Γ} {A} {B} e (τ ⊙ᵉ σ) s (D1.ρD₁ Γ A σ s q)
         ≡ᶠ D1.ρD₁ Γ B σ s (cvS N1 {Γ = Rτ₁ Γ} {RτD₁ Γ A} {RτD₁ Γ B} (RτCv₁ Γ {A} {B} e) σ s q)
  ρcv₁ Γ {A} {B} e {m} σ s q =
    dcoX-same N1 {Γ = Γ} {Rτ₁ Γ} {B} {RτD₁ Γ A} {m} {τ ⊙ᵉ σ} {σ} {s} {s} u v q
      (dcoX-∘ N1 {Γ = Γ} {Γ} {Rτ₁ Γ} {B} {A} {RτD₁ Γ A} {m} {τ ⊙ᵉ σ} {τ ⊙ᵉ σ} {σ} {s} {s} {s} {u} {D1.ρD₁ Γ A σ s q} {q}
              (dco→X N1 {Γ = Γ} {Γ} {B} {A} {m} {τ ⊙ᵉ σ} {s} {s}
                     (dco-cvS N1 {Γ = Γ} {A} {B} e (τ ⊙ᵉ σ) s (D1.ρD₁ Γ A σ s q)))
              (dcoX-ρD₁ Γ A σ s q))
      (dcoX-∘ N1 {Γ = Γ} {Rτ₁ Γ} {Rτ₁ Γ} {B} {RτD₁ Γ B} {RτD₁ Γ A} {m} {τ ⊙ᵉ σ} {σ} {σ} {s} {s} {s} {v} {w} {q}
              (dcoX-ρD₁ Γ B σ s w)
              (dco→X N1 {Γ = Rτ₁ Γ} {Rτ₁ Γ} {RτD₁ Γ B} {RτD₁ Γ A} {m} {σ} {s} {s}
                     (dco-cvS N1 {Γ = Rτ₁ Γ} {RτD₁ Γ A} {RτD₁ Γ B} (RτCv₁ Γ {A} {B} e) σ s q)))
    where
      w = cvS N1 {Γ = Rτ₁ Γ} {RτD₁ Γ A} {RτD₁ Γ B} (RτCv₁ Γ {A} {B} e) σ s q
      u = cvS N1 {Γ = Γ} {A} {B} e (τ ⊙ᵉ σ) s (D1.ρD₁ Γ A σ s q)
      v = D1.ρD₁ Γ B σ s w

  RτCv₂ : (Γ : CTw N2 d) {A B : DTw N2 Γ} → Cv N2 Γ A B → Cv N2 (Rτ₂ Γ) (RτD₂ Γ A) (RτD₂ Γ B)
  RτCv₂ Γ {A} {B} e = RτCv₁ (fstᵉ Γ) {fstᵉ A} {fstᵉ B} (fstᵉ e) ,ᵉ
    (λ σ s x q → sndᵉ e (τ ⊙ᵉ σ) s x (D1.ρD₁ (fstᵉ Γ) (fstᵉ A) σ s q)
                 ∙ᶠ apᶠ (sndᵉ B (τ ⊙ᵉ σ) s x) (ρcv₁ (fstᵉ Γ) {fstᵉ A} {fstᵉ B} (fstᵉ e) σ s q))

  -- The two boundaries at level 2.
  ρcv₂ : (Γ : CTw N2 d) {A B : DTw N2 Γ} (e : Cv N2 Γ A B) {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d')) (s : CS N2 (Rτ₂ Γ) σ)
         (q : DSk N2 (Rτ₂ Γ) (RτD₂ Γ A) σ s)
       → cvS N2 {Γ = Γ} {A} {B} e (τ ⊙ᵉ σ) s (D2.ρD₂ Γ A σ s q)
         ≡ᶠ D2.ρD₂ Γ B σ s (cvS N2 {Γ = Rτ₂ Γ} {RτD₂ Γ A} {RτD₂ Γ B} (RτCv₂ Γ {A} {B} e) σ s q)
  ρcv₂ Γ {A} {B} e {m} σ s q =
    dcoX-same N2 {Γ = Γ} {Rτ₂ Γ} {B} {RτD₂ Γ A} {m} {τ ⊙ᵉ σ} {σ} {s} {s} u v q
      (dcoX-∘ N2 {Γ = Γ} {Γ} {Rτ₂ Γ} {B} {A} {RτD₂ Γ A} {m} {τ ⊙ᵉ σ} {τ ⊙ᵉ σ} {σ} {s} {s} {s} {u} {D2.ρD₂ Γ A σ s q} {q}
              (dco→X N2 {Γ = Γ} {Γ} {B} {A} {m} {τ ⊙ᵉ σ} {s} {s}
                     (dco-cvS N2 {Γ = Γ} {A} {B} e (τ ⊙ᵉ σ) s (D2.ρD₂ Γ A σ s q)))
              (dcoX-ρD₂ Γ A σ s q))
      (dcoX-∘ N2 {Γ = Γ} {Rτ₂ Γ} {Rτ₂ Γ} {B} {RτD₂ Γ B} {RτD₂ Γ A} {m} {τ ⊙ᵉ σ} {σ} {σ} {s} {s} {s} {v} {w} {q}
              (dcoX-ρD₂ Γ B σ s w)
              (dco→X N2 {Γ = Rτ₂ Γ} {Rτ₂ Γ} {RτD₂ Γ B} {RτD₂ Γ A} {m} {σ} {s} {s}
                     (dco-cvS N2 {Γ = Rτ₂ Γ} {RτD₂ Γ A} {RτD₂ Γ B} (RτCv₂ Γ {A} {B} e) σ s q)))
    where
      w = cvS N2 {Γ = Rτ₂ Γ} {RτD₂ Γ A} {RτD₂ Γ B} (RτCv₂ Γ {A} {B} e) σ s q
      u = cvS N2 {Γ = Γ} {A} {B} e (τ ⊙ᵉ σ) s (D2.ρD₂ Γ A σ s q)
      v = D2.ρD₂ Γ B σ s w

  RτCv₃ : (Γ : CTw N3 d) {A B : DTw N3 Γ} → Cv N3 Γ A B → Cv N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτD₃ Γ B)
  RτCv₃ Γ {A} {B} e = RτCv₂ (fstᵉ Γ) {fstᵉ A} {fstᵉ B} (fstᵉ e) ,ᵉ
    (λ σ s x q → sndᵉ e (τ ⊙ᵉ σ) s x (D2.ρD₂ (fstᵉ Γ) (fstᵉ A) σ s q)
                 ∙ᶠ apᶠ (sndᵉ B (τ ⊙ᵉ σ) s x) (ρcv₂ (fstᵉ Γ) {fstᵉ A} {fstᵉ B} (fstᵉ e) σ s q))

  ----------------------------------------------------------------------
  -- Restriction of terms against coercion, along any restricted
  -- conversion.

  RτS₁-lab : (Γ : CTw N1 d) (A : DTw N1 Γ) (t : DSec N1 Γ A) (σ : Thᵉ N1 (suc d')) (s : CS zero (fstᵉ (Rτ₁ Γ)) σ)
             (x : LvlR.CL (sndᵉ (Rτ₁ Γ)) σ s)
           → CoeOf (sndᵉ (RτS₁ Γ A t) σ s x) (sndᵉ t (τ ⊙ᵉ σ) s x)
  RτS₁-lab Γ A t σ s x = cmk reflᶠ reflᶠ

  rcoe₁ : (Γ : CTw N1 d) {A B : DTw N1 Γ} (e : Cv N1 Γ A B) (e' : Cv N1 (Rτ₁ Γ) (RτD₁ Γ A) (RτD₁ Γ B)) (t : DSec N1 Γ A)
        → Teq N1 {d'} {Rτ₁ Γ} {RτD₁ Γ B} (RτS₁ Γ B (coeT N1 {Γ = Γ} {A} {B} e t))
                                         (coeT N1 {Γ = Rτ₁ Γ} {RτD₁ Γ A} {RτD₁ Γ B} e' (RτS₁ Γ A t))
  rcoe₁ Γ {A} {B} e e' t = record {} ,ᵉ
    (λ σ s x → c-same (c-∘ (c-co _ _)
                      (c-∘ (RτS₁-lab Γ B (coeT N1 {Γ = Γ} {A} {B} e t) σ s x)
                           (coeT-lab zero {Γ = Γ} {A} {B} e t (τ ⊙ᵉ σ) s x)))
                      (c-∘ (coeT-lab zero {Γ = Rτ₁ Γ} {RτD₁ Γ A} {RτD₁ Γ B} e' (RτS₁ Γ A t) σ s x)
                           (RτS₁-lab Γ A t σ s x)))

  rcoe₂ : (Γ : CTw N2 d) {A B : DTw N2 Γ} (e : Cv N2 Γ A B) (e' : Cv N2 (Rτ₂ Γ) (RτD₂ Γ A) (RτD₂ Γ B)) (t : DSec N2 Γ A)
        → Teq N2 {d'} {Rτ₂ Γ} {RτD₂ Γ B} (RτS₂ Γ B (coeT N2 {Γ = Γ} {A} {B} e t))
                                         (coeT N2 {Γ = Rτ₂ Γ} {RτD₂ Γ A} {RτD₂ Γ B} e' (RτS₂ Γ A t))
  rcoe₂ Γ {A} {B} e e' t = rcoe₁ (fstᵉ Γ) {fstᵉ A} {fstᵉ B} (fstᵉ e) (fstᵉ e') (fstᵉ t) ,ᵉ
    (λ σ s x → c-same (c-∘ (c-co _ _)
                      (c-∘ (RτS₂-lab Γ B (coeT N2 {Γ = Γ} {A} {B} e t) σ s x)
                           (coeT-lab N1 {Γ = Γ} {A} {B} e t (τ ⊙ᵉ σ) s x)))
                      (c-∘ (coeT-lab N1 {Γ = Rτ₂ Γ} {RτD₂ Γ A} {RτD₂ Γ B} e' (RτS₂ Γ A t) σ s x)
                           (RτS₂-lab Γ A t σ s x)))

  rcoe₃ : (Γ : CTw N3 d) {A B : DTw N3 Γ} (e : Cv N3 Γ A B) (e' : Cv N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτD₃ Γ B)) (t : DSec N3 Γ A)
        → Teq N3 {d'} {Rτ₃ Γ} {RτD₃ Γ B} (RτS₃ Γ B (coeT N3 {Γ = Γ} {A} {B} e t))
                                         (coeT N3 {Γ = Rτ₃ Γ} {RτD₃ Γ A} {RτD₃ Γ B} e' (RτS₃ Γ A t))
  rcoe₃ Γ {A} {B} e e' t = rcoe₂ (fstᵉ Γ) {fstᵉ A} {fstᵉ B} (fstᵉ e) (fstᵉ e') (fstᵉ t) ,ᵉ
    (λ σ s x → c-same (c-∘ (c-co _ _)
                      (c-∘ (RτS₃-lab Γ B (coeT N3 {Γ = Γ} {A} {B} e t) σ s x)
                           (coeT-lab N2 {Γ = Γ} {A} {B} e t (τ ⊙ᵉ σ) s x)))
                      (c-∘ (coeT-lab N2 {Γ = Rτ₃ Γ} {RτD₃ Γ A} {RτD₃ Γ B} e' (RτS₃ Γ A t) σ s x)
                           (RτS₃-lab Γ A t σ s x)))
