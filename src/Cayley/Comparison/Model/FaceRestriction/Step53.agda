{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- For a coercion along a conversion, the term over the face is the
-- restricted term, if the coerced term is.
--
-- For a face τ, a comparison ι : Γ' → Rτ Γ, type conversions
-- eA : A' ≈ (RτD A)[ι] and eB : B' ≈ (RτD B)[ι], and any conversions e' : A'
-- ≈ B' (the face's) and e : A ≈ B (the original's), which are independent
-- arguments (the recursion needs no conversion clause):
--
--   mcoeT       for ht : coe eA t' ≈t (RτS t)[ι],
--               coe eB (coe e' t') ≈t (RτS (coe e t))[ι]:
--               coe-coe′ (the two coercions on the left are one, along
--               E₃ := eA · (RτCv e)[ι]), then hTr of ht with
--               FaceRestriction.Step23's rcoe₃ (at e′ := RτCv₃ e, flipped)
--               under [ι] (hTx).
--
-- Stated at a named Π-type (McoeTy), for the assembly (no anonymous module
-- telescope).
------------------------------------------------------------------------

module Cayley.Comparison.Model.FaceRestriction.Step53 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; suc ; Thᵉ)
open import Cayley.Comparison.Model.Contexts using (CTw ; DTw)
open import Cayley.Comparison.Model.Terms using (DSec)
open import Cayley.Comparison.Model.Reindexing using (CMap ; rx)
open import Cayley.Comparison.Model.Substitution using (tx)
open import Cayley.Comparison.Model.Conversions.Base using (Cv ; coeT ; cv-trans)
open import Cayley.Comparison.Model.Conversions.Relations using (TeqH ; teq-sym ; teq-trans)
open import Cayley.Comparison.Model.Conversions.Step02 using (rxCv)
open import Cayley.Comparison.Model.Conversions.Step05 using (coe-coe′)
open import Cayley.Comparison.Model.FaceRestriction.Restriction using (module Restr)
open import Cayley.Comparison.Model.FaceRestriction.Step03 using (N3)
open import Cayley.Comparison.Model.FaceRestriction.Step06 using (module RS)
open import Cayley.Comparison.Model.FaceRestriction.Step23 using (module RC)
open import Cayley.Comparison.Model.FaceRestriction.Step51 using (hTr ; hTx)

module CoeG {d d' : ℕᵉ} (τ : Thᵉ (suc d') (suc d)) where
  open Restr τ using (Rτ₃ ; RτD₃)
  open RS τ using (RτS₃)
  open RC τ using (RτCv₃ ; rcoe₃)

  McoeTy : SSet₁
  McoeTy = {Γ' : CTw N3 d'} {Γ : CTw N3 d} (ι : CMap N3 Γ' (Rτ₃ Γ))
           {A' : DTw N3 Γ'} {A : DTw N3 Γ} (eA : Cv N3 Γ' A' (rx N3 ι (RτD₃ Γ A)))
           {B' : DTw N3 Γ'} {B : DTw N3 Γ} (eB : Cv N3 Γ' B' (rx N3 ι (RτD₃ Γ B)))
           (e' : Cv N3 Γ' A' B') (e : Cv N3 Γ A B) {t' : DSec N3 Γ' A'} {t : DSec N3 Γ A}
         → TeqH N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA t' (tx N3 ι (RτD₃ Γ A) (RτS₃ Γ A t))
         → TeqH N3 {Γ = Γ'} {B'} {rx N3 ι (RτD₃ Γ B)} eB (coeT N3 {Γ = Γ'} {A'} {B'} e' t')
                (tx N3 ι (RτD₃ Γ B) (RτS₃ Γ B (coeT N3 {Γ = Γ} {A} {B} e t)))

  abstract
   mcoeT : McoeTy
   mcoeT {Γ'} {Γ} ι {A'} {A} eA {B'} {B} eB e' e {t'} {t} ht =
     teq-trans N3 {Γ = Γ'} {rx N3 ι (RτD₃ Γ B)}
       {coeT N3 {Γ = Γ'} {B'} {rx N3 ι (RτD₃ Γ B)} eB (coeT N3 {Γ = Γ'} {A'} {B'} e' t')}
       {coeT N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ B)} E₃ t'}
       {tx N3 ι (RτD₃ Γ B) (RτS₃ Γ B (coeT N3 {Γ = Γ} {A} {B} e t))}
       (coe-coe′ N3 {Γ = Γ'} {A'} {B'} {rx N3 ι (RτD₃ Γ B)} e' eB E₃ t')
       (hTr N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} {rx N3 ι (RτD₃ Γ B)} eA E₁ E₃
            {t'} {tx N3 ι (RτD₃ Γ A) (RτS₃ Γ A t)} {tx N3 ι (RτD₃ Γ B) (RτS₃ Γ B (coeT N3 {Γ = Γ} {A} {B} e t))}
            ht
            (hTx N3 {Δ = Γ'} {Γ = Rτ₃ Γ} ι {RτD₃ Γ A} {RτD₃ Γ B} R E₁
                 {RτS₃ Γ A t} {RτS₃ Γ B (coeT N3 {Γ = Γ} {A} {B} e t)}
                 (teq-sym N3 {Γ = Rτ₃ Γ} {RτD₃ Γ B} {RτS₃ Γ B (coeT N3 {Γ = Γ} {A} {B} e t)}
                          {coeT N3 {Γ = Rτ₃ Γ} {RτD₃ Γ A} {RτD₃ Γ B} R (RτS₃ Γ A t)}
                          (rcoe₃ Γ {A} {B} e R t))))
     where
       R : Cv N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτD₃ Γ B)
       R = RτCv₃ Γ {A} {B} e
       E₁ : Cv N3 Γ' (rx N3 ι (RτD₃ Γ A)) (rx N3 ι (RτD₃ Γ B))
       E₁ = rxCv N3 ι {RτD₃ Γ A} {RτD₃ Γ B} R
       E₃ : Cv N3 Γ' A' (rx N3 ι (RτD₃ Γ B))
       E₃ = cv-trans N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} {rx N3 ι (RτD₃ Γ B)} eA E₁
