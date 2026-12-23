{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- For identities, composites, weakenings, the map to the empty context, and
-- weakened objects, the datum over the face is the restricted one, if its
-- parts are.
--
-- Each clause is a square ιΓ ∘ σ' ≈s Rτm σ ∘ ιΔ:
--
--   sidG   identity (rmid₃);
--   sεG    the terminal map (rm!₃, εη);
--   s∘G    composition (rm∘₃ and the two squares);
--   swkG   weakening, against x▷ ι eA (FaceRestriction.Step19's rwk, wkUp,
--          wkPm);
--   oosG   a weakened object (the object square, swkG, rm∘₃).
--
-- Chains use the endpoint-explicit combinators below (stated at a
-- variable level, every implicit given), so that no Seq lemma infers an
-- implicit at K = 3.
------------------------------------------------------------------------

module Cayley.Comparison.Model.FaceRestriction.Step47 where

open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; suc ; Thᵉ)
open import Cayley.Comparison.Model.Contexts using (CTw ; DTw)
open import Cayley.Comparison.Model.Terms using (ext)
open import Cayley.Comparison.Model.Reindexing using (CMap ; rx ; !m)
open import Cayley.Comparison.Model.Substitution using (wkm ; vz)
open import Cayley.Comparison.Model.MapComposition using (idm ; cm∘ ; upm)
open import Cayley.Comparison.Model.Conversions.Base using (Cv ; coeT)
open import Cayley.Comparison.Model.Conversions.Relations using (Seq)
open import Cayley.Comparison.Model.Conversions.Step01 using (seq-refl ; seq-sym ; seq-trans ; id∘ ; ∘id ; ∘assoc)
open import Cayley.Comparison.Model.Conversions.Step02 using (rxCv ; wkPm)
open import Cayley.Comparison.Model.Conversions.Step03 using (∘C ; εη)
open import Cayley.Comparison.Model.Conversions.Step25 using (χm)
open import Cayley.Comparison.Model.FaceRestriction.Restriction using (module Restr)
open import Cayley.Comparison.Model.FaceRestriction.Step03 using (N3)
open import Cayley.Comparison.Model.FaceRestriction.Step11 using (module IX)
open import Cayley.Comparison.Model.FaceRestriction.Step19 using (module RZ)
open import Cayley.Comparison.Model.FaceRestriction.Step36 using (module RM)
open import Cayley.Comparison.Model.FaceRestriction.Step04 using (module RP)
open import Cayley.Comparison.Model.FaceRestriction.Step24 using (wkUp)

------------------------------------------------------------------------
-- Endpoint-explicit combinators.

module _ (k : ℕᵉ) {d : ℕᵉ} where

  tr : {Δ Γ : CTw k d} (f g h : CMap k Δ Γ) → Seq k f g → Seq k g h → Seq k f h
  tr {Δ} {Γ} f g h p q = seq-trans k {Δ = Δ} {Γ = Γ} {f} {g} {h} p q

  sy : {Δ Γ : CTw k d} (f g : CMap k Δ Γ) → Seq k f g → Seq k g f
  sy {Δ} {Γ} f g p = seq-sym k {Δ = Δ} {Γ = Γ} {f} {g} p

  -- (f ∘ g) ∘ h ≈s f ∘ (g ∘ h) and back.
  aR : {Ξ Θ Δ Γ : CTw k d} (f : CMap k Δ Γ) (g : CMap k Θ Δ) (h : CMap k Ξ Θ)
     → Seq k (cm∘ k (cm∘ k f g) h) (cm∘ k f (cm∘ k g h))
  aR {Ξ} {Θ} {Δ} {Γ} f g h = ∘assoc k {Ξ = Ξ} {Θ = Θ} {Δ = Δ} {Γ = Γ} f g h
  aL : {Ξ Θ Δ Γ : CTw k d} (f : CMap k Δ Γ) (g : CMap k Θ Δ) (h : CMap k Ξ Θ)
     → Seq k (cm∘ k f (cm∘ k g h)) (cm∘ k (cm∘ k f g) h)
  aL {Ξ} {Θ} {Δ} {Γ} f g h =
    seq-sym k {Δ = Ξ} {Γ = Γ} {cm∘ k (cm∘ k f g) h} {cm∘ k f (cm∘ k g h)} (∘assoc k {Ξ = Ξ} {Θ = Θ} {Δ = Δ} {Γ = Γ} f g h)

  -- Whiskering.
  wL : {Θ Δ Γ : CTw k d} (f f' : CMap k Δ Γ) (g : CMap k Θ Δ) → Seq k f f' → Seq k (cm∘ k f g) (cm∘ k f' g)
  wL {Θ} {Δ} {Γ} f f' g p = ∘C k {Θ = Θ} {Δ = Δ} {Γ = Γ} {f} {f'} {g} {g} p (seq-refl k {Δ = Θ} {Γ = Δ} g)
  wR : {Θ Δ Γ : CTw k d} (f : CMap k Δ Γ) (g g' : CMap k Θ Δ) → Seq k g g' → Seq k (cm∘ k f g) (cm∘ k f g')
  wR {Θ} {Δ} {Γ} f g g' p = ∘C k {Θ = Θ} {Δ = Δ} {Γ = Γ} {f} {f} {g} {g'} (seq-refl k {Δ = Δ} {Γ = Γ} f) p

------------------------------------------------------------------------
-- The clauses.

module SubG {d d' : ℕᵉ} (τ : Thᵉ (suc d') (suc d)) where
  open Restr τ using (Rτ₃ ; Rτm₃ ; RτD₃)
  open IX τ using (ι▷)
  open RZ τ using (rwk)
  open RM τ using (rm∘₃ ; rmid₃)
  open RP τ using (ιε₃ ; rm!₃)

  sidG : {Γ' : CTw N3 d'} {Γ : CTw N3 d} (ι : CMap N3 Γ' (Rτ₃ Γ))
       → Seq N3 (cm∘ N3 ι (idm N3 Γ')) (cm∘ N3 (Rτm₃ (idm N3 Γ)) ι)
  sidG {Γ'} {Γ} ι =
    tr N3 (cm∘ N3 ι (idm N3 Γ')) ι (cm∘ N3 (Rτm₃ (idm N3 Γ)) ι) (∘id N3 {Δ = Γ'} {Γ = Rτ₃ Γ} ι)
      (tr N3 ι (cm∘ N3 (idm N3 (Rτ₃ Γ)) ι) (cm∘ N3 (Rτm₃ (idm N3 Γ)) ι)
         (sy N3 (cm∘ N3 (idm N3 (Rτ₃ Γ)) ι) ι (id∘ N3 {Δ = Γ'} {Γ = Rτ₃ Γ} ι))
         (wL N3 (idm N3 (Rτ₃ Γ)) (Rτm₃ (idm N3 Γ)) ι (sy N3 (Rτm₃ (idm N3 Γ)) (idm N3 (Rτ₃ Γ)) (rmid₃ Γ))))

  sεG : {Δ' : CTw N3 d'} {Δ : CTw N3 d} (ι : CMap N3 Δ' (Rτ₃ Δ))
      → Seq N3 (cm∘ N3 ιε₃ (!m N3 Δ')) (cm∘ N3 (Rτm₃ (!m N3 Δ)) ι)
  sεG {Δ'} {Δ} ι =
    tr N3 (cm∘ N3 ιε₃ (!m N3 Δ')) (cm∘ N3 ιε₃ (cm∘ N3 (!m N3 (Rτ₃ Δ)) ι)) (cm∘ N3 (Rτm₃ (!m N3 Δ)) ι)
      (wR N3 ιε₃ (!m N3 Δ') (cm∘ N3 (!m N3 (Rτ₃ Δ)) ι) (sy N3 (cm∘ N3 (!m N3 (Rτ₃ Δ)) ι) (!m N3 Δ') (εη N3 {Δ = Δ'} (cm∘ N3 (!m N3 (Rτ₃ Δ)) ι))))
      (tr N3 (cm∘ N3 ιε₃ (cm∘ N3 (!m N3 (Rτ₃ Δ)) ι)) (cm∘ N3 (cm∘ N3 ιε₃ (!m N3 (Rτ₃ Δ))) ι) (cm∘ N3 (Rτm₃ (!m N3 Δ)) ι)
         (aL N3 ιε₃ (!m N3 (Rτ₃ Δ)) ι)
         (wL N3 (cm∘ N3 ιε₃ (!m N3 (Rτ₃ Δ))) (Rτm₃ (!m N3 Δ)) ι (rm!₃ Δ)))

  s∘G : {Γ' Δ' Θ' : CTw N3 d'} {Γ Δ Θ : CTw N3 d} (ιΓ : CMap N3 Γ' (Rτ₃ Γ)) (ιΔ : CMap N3 Δ' (Rτ₃ Δ)) (ιΘ : CMap N3 Θ' (Rτ₃ Θ))
        {σ' : CMap N3 Δ' Γ'} {σ : CMap N3 Δ Γ} (hσ : Seq N3 (cm∘ N3 ιΓ σ') (cm∘ N3 (Rτm₃ σ) ιΔ))
        {ρ' : CMap N3 Θ' Δ'} {ρ : CMap N3 Θ Δ} (hρ : Seq N3 (cm∘ N3 ιΔ ρ') (cm∘ N3 (Rτm₃ ρ) ιΘ))
      → Seq N3 (cm∘ N3 ιΓ (cm∘ N3 σ' ρ')) (cm∘ N3 (Rτm₃ (cm∘ N3 σ ρ)) ιΘ)
  s∘G ιΓ ιΔ ιΘ {σ'} {σ} hσ {ρ'} {ρ} hρ =
    tr N3 (cm∘ N3 ιΓ (cm∘ N3 σ' ρ')) (cm∘ N3 (cm∘ N3 ιΓ σ') ρ') (cm∘ N3 (Rτm₃ (cm∘ N3 σ ρ)) ιΘ) (aL N3 ιΓ σ' ρ')
    (tr N3 (cm∘ N3 (cm∘ N3 ιΓ σ') ρ') (cm∘ N3 (cm∘ N3 (Rτm₃ σ) ιΔ) ρ') (cm∘ N3 (Rτm₃ (cm∘ N3 σ ρ)) ιΘ) (wL N3 (cm∘ N3 ιΓ σ') (cm∘ N3 (Rτm₃ σ) ιΔ) ρ' hσ)
    (tr N3 (cm∘ N3 (cm∘ N3 (Rτm₃ σ) ιΔ) ρ') (cm∘ N3 (Rτm₃ σ) (cm∘ N3 ιΔ ρ')) (cm∘ N3 (Rτm₃ (cm∘ N3 σ ρ)) ιΘ)
        (aR N3 (Rτm₃ σ) ιΔ ρ')
    (tr N3 (cm∘ N3 (Rτm₃ σ) (cm∘ N3 ιΔ ρ')) (cm∘ N3 (Rτm₃ σ) (cm∘ N3 (Rτm₃ ρ) ιΘ)) (cm∘ N3 (Rτm₃ (cm∘ N3 σ ρ)) ιΘ)
        (wR N3 (Rτm₃ σ) (cm∘ N3 ιΔ ρ') (cm∘ N3 (Rτm₃ ρ) ιΘ) hρ)
    (tr N3 (cm∘ N3 (Rτm₃ σ) (cm∘ N3 (Rτm₃ ρ) ιΘ)) (cm∘ N3 (cm∘ N3 (Rτm₃ σ) (Rτm₃ ρ)) ιΘ) (cm∘ N3 (Rτm₃ (cm∘ N3 σ ρ)) ιΘ)
        (aL N3 (Rτm₃ σ) (Rτm₃ ρ) ιΘ)
        (wL N3 (cm∘ N3 (Rτm₃ σ) (Rτm₃ ρ)) (Rτm₃ (cm∘ N3 σ ρ)) ιΘ (sy N3 (Rτm₃ (cm∘ N3 σ ρ)) (cm∘ N3 (Rτm₃ σ) (Rτm₃ ρ)) (rm∘₃ σ ρ)))))))

  -- Weakening, against x▷ ι eA = ι▷ Γ A ∘ (upm ι (RτD A) ∘ χm eA).
  module _ {Γ' : CTw N3 d'} {Γ : CTw N3 d} (ι : CMap N3 Γ' (Rτ₃ Γ)) {A' : DTw N3 Γ'} {A : DTw N3 Γ}
           (eA : Cv N3 Γ' A' (rx N3 ι (RτD₃ Γ A))) where

    -- wkm ∘ χm eA ≈s wkm.
    wkχm : Seq N3 (cm∘ N3 (wkm N3 Γ' (rx N3 ι (RτD₃ Γ A))) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA)) (wkm N3 Γ' A')
    wkχm = wkPm N3 (wkm N3 Γ' A') (rx N3 ι (RτD₃ Γ A))
                (coeT N3 {Γ = ext N3 Γ' A'} {rx N3 (wkm N3 Γ' A') A'} {rx N3 (wkm N3 Γ' A') (rx N3 ι (RτD₃ Γ A))}
                      (rxCv N3 (wkm N3 Γ' A') {A'} {rx N3 ι (RτD₃ Γ A)} eA) (vz N3 Γ' A'))

    swk⁻ : Seq N3 (cm∘ N3 (Rτm₃ (wkm N3 Γ A)) ((cm∘ N3 (ι▷ Γ A) ((cm∘ N3 (upm N3 ι (RτD₃ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA)))))) (cm∘ N3 (ι) (wkm N3 Γ' A'))
    swk⁻ =
      tr N3 (cm∘ N3 (Rτm₃ (wkm N3 Γ A)) ((cm∘ N3 (ι▷ Γ A) ((cm∘ N3 (upm N3 ι (RτD₃ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA)))))) (cm∘ N3 ((cm∘ N3 (Rτm₃ (wkm N3 Γ A)) (ι▷ Γ A))) ((cm∘ N3 (upm N3 ι (RτD₃ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA)))) (cm∘ N3 (ι) (wkm N3 Γ' A')) (aL N3 (Rτm₃ (wkm N3 Γ A)) (ι▷ Γ A) (cm∘ N3 (upm N3 ι (RτD₃ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA)))
      (tr N3 (cm∘ N3 ((cm∘ N3 (Rτm₃ (wkm N3 Γ A)) (ι▷ Γ A))) ((cm∘ N3 (upm N3 ι (RτD₃ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA)))) (cm∘ N3 (wkm N3 (Rτ₃ Γ) (RτD₃ Γ A)) ((cm∘ N3 (upm N3 ι (RτD₃ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA)))) (cm∘ N3 (ι) (wkm N3 Γ' A')) (wL N3 (cm∘ N3 (Rτm₃ (wkm N3 Γ A)) (ι▷ Γ A)) (wkm N3 (Rτ₃ Γ) (RτD₃ Γ A)) (cm∘ N3 (upm N3 ι (RτD₃ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA)) (rwk Γ A))
      (tr N3 (cm∘ N3 (wkm N3 (Rτ₃ Γ) (RτD₃ Γ A)) ((cm∘ N3 (upm N3 ι (RτD₃ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA)))) (cm∘ N3 ((cm∘ N3 (wkm N3 (Rτ₃ Γ) (RτD₃ Γ A)) (upm N3 ι (RτD₃ Γ A)))) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA)) (cm∘ N3 (ι) (wkm N3 Γ' A')) (aL N3 (wkm N3 (Rτ₃ Γ) (RτD₃ Γ A)) (upm N3 ι (RτD₃ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA))
      (tr N3 (cm∘ N3 ((cm∘ N3 (wkm N3 (Rτ₃ Γ) (RτD₃ Γ A)) (upm N3 ι (RτD₃ Γ A)))) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA)) (cm∘ N3 ((cm∘ N3 (ι) (wkm N3 Γ' (rx N3 ι (RτD₃ Γ A))))) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA)) (cm∘ N3 (ι) (wkm N3 Γ' A')) (wL N3 (cm∘ N3 (wkm N3 (Rτ₃ Γ) (RτD₃ Γ A)) (upm N3 ι (RτD₃ Γ A))) (cm∘ N3 (ι) (wkm N3 Γ' (rx N3 ι (RτD₃ Γ A)))) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA) (wkUp N3 ι (RτD₃ Γ A)))
      (tr N3 (cm∘ N3 ((cm∘ N3 (ι) (wkm N3 Γ' (rx N3 ι (RτD₃ Γ A))))) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA)) (cm∘ N3 (ι) ((cm∘ N3 (wkm N3 Γ' (rx N3 ι (RτD₃ Γ A))) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA)))) (cm∘ N3 (ι) (wkm N3 Γ' A')) (aR N3 ι (wkm N3 Γ' (rx N3 ι (RτD₃ Γ A))) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA))
          (wR N3 ι (cm∘ N3 (wkm N3 Γ' (rx N3 ι (RτD₃ Γ A))) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA)) (wkm N3 Γ' A') wkχm)))))

    swkG : Seq N3 (cm∘ N3 (ι) (wkm N3 Γ' A')) (cm∘ N3 (Rτm₃ (wkm N3 Γ A)) ((cm∘ N3 (ι▷ Γ A) ((cm∘ N3 (upm N3 ι (RτD₃ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA))))))
    swkG = sy N3 (cm∘ N3 (Rτm₃ (wkm N3 Γ A)) ((cm∘ N3 (ι▷ Γ A) ((cm∘ N3 (upm N3 ι (RτD₃ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA)))))) (cm∘ N3 (ι) (wkm N3 Γ' A')) swk⁻

    -- A weakened object.
    module _ {𝕆' : CTw N3 d'} {𝕆 : CTw N3 d} (ι𝕆 : CMap N3 𝕆' (Rτ₃ 𝕆))
             {x' : CMap N3 Γ' 𝕆'} {x : CMap N3 Γ 𝕆} (hx : Seq N3 (cm∘ N3 ι𝕆 x') (cm∘ N3 (Rτm₃ x) ι)) where

      oosG : Seq N3 (cm∘ N3 (ι𝕆) ((cm∘ N3 (x') (wkm N3 Γ' A')))) (cm∘ N3 (Rτm₃ (cm∘ N3 x (wkm N3 Γ A))) ((cm∘ N3 (ι▷ Γ A) ((cm∘ N3 (upm N3 ι (RτD₃ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA))))))
      oosG =
        tr N3 (cm∘ N3 (ι𝕆) ((cm∘ N3 (x') (wkm N3 Γ' A')))) (cm∘ N3 ((cm∘ N3 (ι𝕆) (x'))) (wkm N3 Γ' A')) (cm∘ N3 (Rτm₃ (cm∘ N3 x (wkm N3 Γ A))) ((cm∘ N3 (ι▷ Γ A) ((cm∘ N3 (upm N3 ι (RτD₃ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA)))))) (aL N3 ι𝕆 x' (wkm N3 Γ' A'))
        (tr N3 (cm∘ N3 ((cm∘ N3 (ι𝕆) (x'))) (wkm N3 Γ' A')) (cm∘ N3 ((cm∘ N3 (Rτm₃ x) (ι))) (wkm N3 Γ' A')) (cm∘ N3 (Rτm₃ (cm∘ N3 x (wkm N3 Γ A))) ((cm∘ N3 (ι▷ Γ A) ((cm∘ N3 (upm N3 ι (RτD₃ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA)))))) (wL N3 (cm∘ N3 ι𝕆 x') (cm∘ N3 (Rτm₃ x) ι) (wkm N3 Γ' A') hx)
        (tr N3 (cm∘ N3 ((cm∘ N3 (Rτm₃ x) (ι))) (wkm N3 Γ' A')) (cm∘ N3 (Rτm₃ x) ((cm∘ N3 (ι) (wkm N3 Γ' A')))) (cm∘ N3 (Rτm₃ (cm∘ N3 x (wkm N3 Γ A))) ((cm∘ N3 (ι▷ Γ A) ((cm∘ N3 (upm N3 ι (RτD₃ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA)))))) (aR N3 (Rτm₃ x) ι (wkm N3 Γ' A'))
        (tr N3 (cm∘ N3 (Rτm₃ x) ((cm∘ N3 (ι) (wkm N3 Γ' A')))) (cm∘ N3 (Rτm₃ x) ((cm∘ N3 (Rτm₃ (wkm N3 Γ A)) ((cm∘ N3 (ι▷ Γ A) ((cm∘ N3 (upm N3 ι (RτD₃ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA)))))))) (cm∘ N3 (Rτm₃ (cm∘ N3 x (wkm N3 Γ A))) ((cm∘ N3 (ι▷ Γ A) ((cm∘ N3 (upm N3 ι (RτD₃ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA)))))) (wR N3 (Rτm₃ x) (cm∘ N3 (ι) (wkm N3 Γ' A')) (cm∘ N3 (Rτm₃ (wkm N3 Γ A)) ((cm∘ N3 (ι▷ Γ A) ((cm∘ N3 (upm N3 ι (RτD₃ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA)))))) swkG)
        (tr N3 (cm∘ N3 (Rτm₃ x) ((cm∘ N3 (Rτm₃ (wkm N3 Γ A)) ((cm∘ N3 (ι▷ Γ A) ((cm∘ N3 (upm N3 ι (RτD₃ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA)))))))) (cm∘ N3 ((cm∘ N3 (Rτm₃ x) (Rτm₃ (wkm N3 Γ A)))) ((cm∘ N3 (ι▷ Γ A) ((cm∘ N3 (upm N3 ι (RτD₃ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA)))))) (cm∘ N3 (Rτm₃ (cm∘ N3 x (wkm N3 Γ A))) ((cm∘ N3 (ι▷ Γ A) ((cm∘ N3 (upm N3 ι (RτD₃ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA)))))) (aL N3 (Rτm₃ x) (Rτm₃ (wkm N3 Γ A)) (cm∘ N3 (ι▷ Γ A) ((cm∘ N3 (upm N3 ι (RτD₃ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA)))))
            (wL N3 (cm∘ N3 (Rτm₃ x) (Rτm₃ (wkm N3 Γ A))) (Rτm₃ (cm∘ N3 x (wkm N3 Γ A))) (cm∘ N3 (ι▷ Γ A) ((cm∘ N3 (upm N3 ι (RτD₃ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA)))) (sy N3 (Rτm₃ (cm∘ N3 x (wkm N3 Γ A))) (cm∘ N3 (Rτm₃ x) (Rτm₃ (wkm N3 Γ A))) (rm∘₃ x (wkm N3 Γ A))))))))
