{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- The context map of a conversion, composed with an extension by a term and
-- with the context map of a converse conversion.
--
-- No face is involved.
--
--   χcPm f e ht    χc e ∘ ⟨f , t⟩ ≈s ⟨f , t′⟩ for e : Cv A B and
--                  coe ([]≈ e) t ≈t t′ (Conversions.Step22's smχ at any f,
--                  not only id): seqΣ; the second skeleton components by
--                  rxCv-φ, coeT-dsk and teq-dsk; the labels by the by-cases
--                  witnesses wkχpmLc, sndχpmLc;
--   χmPm f e ht    the same with χm (Conversions.Step25), through χmc;
--   χcχc e e′      χc e′ ∘ χc e ≈s id for e : Cv A B, e′ : Cv B A:
--                  seqΣ; cvS-inv on skeleta, two coercions on labels.
------------------------------------------------------------------------

module Cayley.Comparison.Model.FaceRestriction.Step30 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; reflᶠ ; symᶠ ; apᶠ ; Thᵉ)
open import Cayley.Comparison.Model.OuterTransport using (_∙ᶠ_)
open import Cayley.Comparison.Model.OuterSigma using (fstᵉ ; sndᵉ)
open import Cayley.Comparison.Model.Contexts using (CTw ; CS ; DTw ; module LvlR)
open import Cayley.Comparison.Model.Terms using (ext ; DSec ; dsk)
open import Cayley.Comparison.Model.Reindexing using (CoeOf ; cmk ; c-co ; c-∘ ; c-eq ; c-inv ; LvlM ; CMap ; cmS ; rx ; φ)
open import Cayley.Comparison.Model.SectionMaps using (pm)
open import Cayley.Comparison.Model.Substitution using (wkL)
open import Cayley.Comparison.Model.MapComposition using (idm ; cm∘ ; ∘L)
open import Cayley.Comparison.Model.Conversions.Base using (Cv ; coeT-dsk)
open import Cayley.Comparison.Model.Conversions.Relations using (Seq ; TeqH ; teq-dsk)
open import Cayley.Comparison.Model.Conversions.Step01 using (seq-refl ; seq-trans)
open import Cayley.Comparison.Model.Conversions.Step02 using (rxCv ; rxCv-φ ; wkpmLc)
open import Cayley.Comparison.Model.Conversions.Step03 using (sndΣ ; sndpmLc ; wkidLc ; sndidLc ; seqΣ ; cvS-inv ; ∘C)
open import Cayley.Comparison.Model.Conversions.Step04 using (coeTc)
open import Cayley.Comparison.Model.Conversions.Step25 using (χm)
open import Cayley.Comparison.Model.Conversions.Step22 using (χc)
open import Cayley.Comparison.Model.Conversions.Step35 using (χmc)

------------------------------------------------------------------------
-- χc e ∘ ⟨f , t⟩.

wkχpmLc : (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw (suc k) d} {A B : DTw (suc k) Γ} (e : Cv (suc k) Γ A B) (f : CMap (suc k) Δ Γ)
          (t : DSec (suc k) Δ (rx (suc k) f A)) (σ : Thᵉ (suc k) (suc d)) (s : CS k (fstᵉ Δ) σ) (x : LvlR.CL (sndᵉ Δ) σ s)
        → CoeOf (wkL k Γ B σ (cmS k (cm∘ k (χc k {Γ = fstᵉ Γ} {fstᵉ A} {fstᵉ B} (fstᵉ e)) (pm k (fstᵉ f) (fstᵉ A) (fstᵉ t))) σ s)
                     (∘L k (χc (suc k) {Γ = Γ} {A} {B} e) (pm (suc k) f A t) σ s x))
                (LvlM.mL (sndᵉ f) σ s x)
wkχpmLc zero    e f t σ s x = cmk reflᶠ reflᶠ
wkχpmLc (suc k) e f t σ s x = cmk reflᶠ reflᶠ

sndχpmLc : (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw (suc k) d} {A B : DTw (suc k) Γ} (e : Cv (suc k) Γ A B) (f : CMap (suc k) Δ Γ)
           (t : DSec (suc k) Δ (rx (suc k) f A)) (σ : Thᵉ (suc k) (suc d)) (s : CS k (fstᵉ Δ) σ) (x : LvlR.CL (sndᵉ Δ) σ s)
         → CoeOf (sndΣ k Γ B σ (cmS k (cm∘ k (χc k {Γ = fstᵉ Γ} {fstᵉ A} {fstᵉ B} (fstᵉ e)) (pm k (fstᵉ f) (fstᵉ A) (fstᵉ t))) σ s)
                       (∘L k (χc (suc k) {Γ = Γ} {A} {B} e) (pm (suc k) f A t) σ s x))
                 (sndᵉ t σ s x)
sndχpmLc zero    e f t σ s x = c-co _ _
sndχpmLc (suc k) e f t σ s x = c-co _ _

χcPm : (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw k d} (f : CMap k Δ Γ) {A B : DTw k Γ} (e : Cv k Γ A B)
       {t : DSec k Δ (rx k f A)} {t' : DSec k Δ (rx k f B)}
     → TeqH k {Γ = Δ} {rx k f A} {rx k f B} (rxCv k f {A} {B} e) t t'
     → Seq k (cm∘ k (χc k {Γ = Γ} {A} {B} e) (pm k f A t)) (pm k f B t')
χcPm zero    f e ht = record {}
χcPm (suc k) {Δ = Δ} {Γ} f {A} {B} e {t} {t'} ht =
  seqΣ k (cm∘ (suc k) (χc (suc k) {Γ = Γ} {A} {B} e) (pm (suc k) f A t)) (pm (suc k) f B t')
    (χcPm k (fstᵉ f) {fstᵉ A} {fstᵉ B} (fstᵉ e) {fstᵉ t} {fstᵉ t'} (fstᵉ ht))
    (λ σ s → reflᶠ)
    (λ σ s → c-eq (symᶠ (rxCv-φ (suc k) f {A} {B} e σ s (dsk (suc k) Δ (rx (suc k) f A) t σ s)
                         ∙ᶠ apᶠ (φ (suc k) f B σ s)
                                (coeT-dsk (suc k) {Γ = Δ} {rx (suc k) f A} {rx (suc k) f B} E t σ s
                                 ∙ᶠ teq-dsk (suc k) {Γ = Δ} {rx (suc k) f B} ht σ s)))
                  (cmk reflᶠ reflᶠ))
    (λ σ s x → c-∘ (wkpmLc k f B t' σ s x) (c-inv (wkχpmLc k e f t σ s x)))
    (λ σ s x → c-∘ (sndpmLc k f B t' σ s x)
                   (c-∘ (c-eq (symᶠ (sndᵉ ht σ s x)) (c-co _ _))
                        (c-∘ (coeTc k {Γ = Δ} {rx (suc k) f A} {rx (suc k) f B} E t σ s x) (c-inv (sndχpmLc k e f t σ s x)))))
  where
    E = rxCv (suc k) f {A} {B} e

χmPm : (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw k d} (f : CMap k Δ Γ) {A B : DTw k Γ} (e : Cv k Γ A B)
       {t : DSec k Δ (rx k f A)} {t' : DSec k Δ (rx k f B)}
     → TeqH k {Γ = Δ} {rx k f A} {rx k f B} (rxCv k f {A} {B} e) t t'
     → Seq k (cm∘ k (χm k {Γ = Γ} {A} {B} e) (pm k f A t)) (pm k f B t')
χmPm k {Δ = Δ} {Γ} f {A} {B} e {t} {t'} ht =
  seq-trans k {Δ = Δ} {ext k Γ B} {cm∘ k (χm k {Γ = Γ} {A} {B} e) (pm k f A t)} {cm∘ k (χc k {Γ = Γ} {A} {B} e) (pm k f A t)}
              {pm k f B t'}
    (∘C k {Θ = Δ} {ext k Γ A} {ext k Γ B} {χm k {Γ = Γ} {A} {B} e} {χc k {Γ = Γ} {A} {B} e} {pm k f A t} {pm k f A t}
        (χmc k {Γ = Γ} {A} {B} e) (seq-refl k {Δ = Δ} {ext k Γ A} (pm k f A t)))
    (χcPm k f {A} {B} e {t} {t'} ht)

------------------------------------------------------------------------
-- χc e′ ∘ χc e ≈s id.

wkχχLc : (k : ℕᵉ) {d : ℕᵉ} {Γ : CTw (suc k) d} {A B : DTw (suc k) Γ} (e : Cv (suc k) Γ A B) (e' : Cv (suc k) Γ B A)
         (σ : Thᵉ (suc k) (suc d)) (c : CS k (ext k (fstᵉ Γ) (fstᵉ A)) σ) (y : LvlR.CL (sndᵉ (ext (suc k) Γ A)) σ c)
       → CoeOf (wkL k Γ A σ (cmS k (cm∘ k (χc k {Γ = fstᵉ Γ} {fstᵉ B} {fstᵉ A} (fstᵉ e')) (χc k {Γ = fstᵉ Γ} {fstᵉ A} {fstᵉ B} (fstᵉ e))) σ c)
                    (∘L k (χc (suc k) {Γ = Γ} {B} {A} e') (χc (suc k) {Γ = Γ} {A} {B} e) σ c y))
               (wkL k Γ A σ c y)
wkχχLc zero    e e' σ c y = cmk reflᶠ reflᶠ
wkχχLc (suc k) e e' σ c y = cmk reflᶠ reflᶠ

sndχχLc : (k : ℕᵉ) {d : ℕᵉ} {Γ : CTw (suc k) d} {A B : DTw (suc k) Γ} (e : Cv (suc k) Γ A B) (e' : Cv (suc k) Γ B A)
          (σ : Thᵉ (suc k) (suc d)) (c : CS k (ext k (fstᵉ Γ) (fstᵉ A)) σ) (y : LvlR.CL (sndᵉ (ext (suc k) Γ A)) σ c)
        → CoeOf (sndΣ k Γ A σ (cmS k (cm∘ k (χc k {Γ = fstᵉ Γ} {fstᵉ B} {fstᵉ A} (fstᵉ e')) (χc k {Γ = fstᵉ Γ} {fstᵉ A} {fstᵉ B} (fstᵉ e))) σ c)
                      (∘L k (χc (suc k) {Γ = Γ} {B} {A} e') (χc (suc k) {Γ = Γ} {A} {B} e) σ c y))
                (sndΣ k Γ A σ c y)
sndχχLc zero    e e' σ c y = c-∘ (c-co _ _) (c-co _ _)
sndχχLc (suc k) e e' σ c y = c-∘ (c-co _ _) (c-co _ _)

χcχc : (k : ℕᵉ) {d : ℕᵉ} {Γ : CTw k d} {A B : DTw k Γ} (e : Cv k Γ A B) (e' : Cv k Γ B A)
     → Seq k (cm∘ k (χc k {Γ = Γ} {B} {A} e') (χc k {Γ = Γ} {A} {B} e)) (idm k (ext k Γ A))
χcχc zero    e e' = record {}
χcχc (suc k) {Γ = Γ} {A} {B} e e' =
  seqΣ k (cm∘ (suc k) (χc (suc k) {Γ = Γ} {B} {A} e') (χc (suc k) {Γ = Γ} {A} {B} e)) (idm (suc k) (ext (suc k) Γ A))
    (χcχc k {Γ = fstᵉ Γ} {fstᵉ A} {fstᵉ B} (fstᵉ e) (fstᵉ e'))
    (λ σ sq → reflᶠ)
    (λ σ sq → c-eq (symᶠ (cvS-inv (suc k) {Γ = Γ} {A} {B} e e' σ (fst sq) (snd sq))) (cmk reflᶠ reflᶠ))
    (λ σ c y → c-∘ (wkidLc k Γ A σ c y) (c-inv (wkχχLc k e e' σ c y)))
    (λ σ c y → c-∘ (sndidLc k Γ A σ c y) (c-inv (sndχχLc k e e' σ c y)))
