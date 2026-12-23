{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- At a triangle, the label of a J-term over the face is the label of the
-- original J-term.
--
-- FaceRestriction.Step71.JTG at the restricted data (Rτ₃ Γ, RτD₃ A, RτS₃ a,
-- C′, d′) at σ against the original data at τ ⊙ σ, with
-- FaceRestriction.Step70.L2A's vertex and edge data, HC2 at σ for the
-- triangle motive, SX2 for the base, RτS₃-lab for a's label, and A's
-- triangle labels by dcoX-same against ρD₂ (PyX):
--
--   lab2 : CoeOf (Jlab 2 (Rτ₃ Γ) … C′ d′ σ c x)
--                (Jlab 2 Γ A a C d (τ ⊙ σ) ((s , q*) , r*) ((γ , y*) , p*))
--
-- at any closure and label related to (c , x) levelwise (DCoX) and by
-- coercions.
------------------------------------------------------------------------

module Cayley.Comparison.Model.FaceRestriction.Step72 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; _≡ᶠ_ ; apᶠ ; Thᵉ ; _⊙ᵉ_)
open import Cayley.Comparison.Model.OuterSigma using (fstᵉ ; sndᵉ)
open import Cayley.Comparison.Model.Contexts using (LvlR ; CTw ; CS ; DTw ; DSk)
open import Cayley.Comparison.Model.Terms using (ext ; DSec)
open import Cayley.Comparison.Model.Reindexing using (CoeOf ; c-inv ; rx)
open import Cayley.Comparison.Model.BasedPaths using (P ; Plab)
open import Cayley.Comparison.Model.Reflexivity using (reflV)
open import Cayley.Comparison.Model.J using (Jlab)
open import Cayley.Comparison.Model.JTriangles using (v₀ ; v₁ ; v₂)
open import Cayley.Comparison.Model.Conversions.Step14 using (DppN)
open import Cayley.Comparison.Model.FaceRestriction.Restriction using (module Restr)
open import Cayley.Comparison.Model.FaceRestriction.Step03 using (N2 ; N3)
open import Cayley.Comparison.Model.FaceRestriction.Step05 using (DCoX ; dcoX-same)
open import Cayley.Comparison.Model.FaceRestriction.Step06 using (module RS)
open import Cayley.Comparison.Model.FaceRestriction.Step22 using (module RT)
open import Cayley.Comparison.Model.FaceRestriction.Step69 using (module RJ1)
open import Cayley.Comparison.Model.FaceRestriction.Step70 using (module RJ2)
open import Cayley.Comparison.Model.FaceRestriction.Step71 using (module JTG)

module RJ4 {d d' : ℕᵉ} (τ : Thᵉ (suc d') (suc d)) where
  open Restr τ
  open RS τ
  open RT τ using (RτS₃-lab)
  open RJ1 τ
  open RJ2 τ

  lab2 : (Γ : CTw N3 d) (A : DTw N3 Γ) (a : DSec N3 Γ A) (C : DTw N3 (DppN N3 Γ A a))
         (d₁ : DSec N3 Γ (rx N3 (reflV N3 Γ A a) C))
         (C' : DTw N3 (DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)))
         (d₁' : DSec N3 (Rτ₃ Γ) (rx N3 (reflV N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)) C'))
         (hC₀ : HC0P (fstᵉ (fstᵉ Γ)) (fstᵉ (fstᵉ A)) (fstᵉ (fstᵉ a)) (fstᵉ (fstᵉ C)) (fstᵉ (fstᵉ C')))
         (hC₁ : HC1P (fstᵉ Γ) (fstᵉ A) (fstᵉ a) (fstᵉ C) (fstᵉ C'))
         (hC₂ : HC2 Γ A a C C')
         (hd₀ : SX0P (fstᵉ (fstᵉ Γ)) (fstᵉ (fstᵉ (rx N3 (reflV N3 Γ A a) C)))
                     (fstᵉ (fstᵉ (rx N3 (reflV N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)) C')))
                     (fstᵉ (fstᵉ d₁)) (fstᵉ (fstᵉ d₁')))
         (hd₁ : SX1P (fstᵉ Γ) (fstᵉ (rx N3 (reflV N3 Γ A a) C))
                     (fstᵉ (rx N3 (reflV N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)) C'))
                     (fstᵉ d₁) (fstᵉ d₁'))
         (hd₂ : SX2 Γ (rx N3 (reflV N3 Γ A a) C) (rx N3 (reflV N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)) C') d₁ d₁')
         (σ : Thᵉ N3 (suc d'))
         (c : CS N2 (fstᵉ (DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a))) σ)
         (x : LvlR.CL (sndᵉ (DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a))) σ c)
         (q* : DSk N2 (fstᵉ Γ) (fstᵉ A) (τ ⊙ᵉ σ) (fst (fst c)))
         (r* : DSk N2 (ext N2 (fstᵉ Γ) (fstᵉ A)) (P N2 (fstᵉ Γ) (fstᵉ A) (fstᵉ a)) (τ ⊙ᵉ σ) (fst (fst c) , q*))
         (y* : sndᵉ A (τ ⊙ᵉ σ) (fst (fst c)) (fst (fst x)) q*)
         (p* : Plab N2 Γ A a (τ ⊙ᵉ σ) (fst (fst c) , q*) (fst (fst x) , y*) r*)
       → DCoX N2 {Γ = fstᵉ Γ} {Rτ₂ (fstᵉ Γ)} {fstᵉ A} {RτD₂ (fstᵉ Γ) (fstᵉ A)} {N2} {τ ⊙ᵉ σ} {σ}
              {fst (fst c)} {fst (fst c)} q* (snd (fst c))
       → DCoX N2 {Γ = ext N2 (fstᵉ Γ) (fstᵉ A)} {ext N2 (Rτ₂ (fstᵉ Γ)) (RτD₂ (fstᵉ Γ) (fstᵉ A))}
              {P N2 (fstᵉ Γ) (fstᵉ A) (fstᵉ a)} {P N2 (Rτ₂ (fstᵉ Γ)) (RτD₂ (fstᵉ Γ) (fstᵉ A)) (RτS₂ (fstᵉ Γ) (fstᵉ A) (fstᵉ a))}
              {N2} {τ ⊙ᵉ σ} {σ} {fst (fst c) , q*} {fst c} r* (snd c)
       → CoeOf y* (snd (fst x)) → CoeOf p* (snd x)
       → CoeOf (Jlab (suc (suc zero)) (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a) C' d₁' σ c x)
               (Jlab (suc (suc zero)) Γ A a C d₁ (τ ⊙ᵉ σ) ((fst (fst c) , q*) , r*) ((fst (fst x) , y*) , p*))
  lab2 Γ A a C d₁ C' d₁' hC₀ hC₁ hC₂ hd₀ hd₁ hd₂ σ c x q* r* y* p* dq dr hy hp =
    G.H.lab-res (L.ha v₀) (L.ha v₁) (L.ha v₂) L.hA01 L.hA12 L.hA02 L.ca01 L.ca12 L.ca02
                (L.hCv v₀) (L.hCv v₁) (L.hCv v₂) L.hE01 L.hE12 L.hE02
                (L.dmv v₀) (L.dmv v₁) (L.dmv v₂) L.d01 L.d12 L.d02
                PyX (c-inv (RτS₃-lab Γ A a σ s γ))
                (λ q r k y p q' r' k' y' p' → hC₂ σ s q r k γ y p q' r' k' y' p')
                (hd₂ σ s γ) dq dr hy hp
    where
      module L = L2A Γ A a C d₁ C' d₁' hC₀ hC₁ hd₀ hd₁ σ c x q* r* y* p*
      s = fst (fst c)
      γ = fst (fst x)
      module G = JTG (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a) C' d₁' Γ A a C d₁ σ (τ ⊙ᵉ σ) c x
                     ((fst (fst c) , q*) , r*) ((fst (fst x) , y*) , p*)
      PyX : (u' : DSk N2 (Rτ₂ (fstᵉ Γ)) (RτD₂ (fstᵉ Γ) (fstᵉ A)) σ s) (u : DSk N2 (fstᵉ Γ) (fstᵉ A) (τ ⊙ᵉ σ) s)
          → DCoX N2 {Γ = fstᵉ Γ} {Rτ₂ (fstᵉ Γ)} {fstᵉ A} {RτD₂ (fstᵉ Γ) (fstᵉ A)} {N2} {τ ⊙ᵉ σ} {σ} {s} {s} u u'
          → sndᵉ (RτD₃ Γ A) σ s γ u' ≡ᶠ sndᵉ A (τ ⊙ᵉ σ) s γ u
      PyX u' u h = apᶠ (sndᵉ A (τ ⊙ᵉ σ) s γ)
                       (dcoX-same N2 (D2.ρD₂ (fstᵉ Γ) (fstᵉ A) σ s u') u u' (dcoX-ρD₂ (fstᵉ Γ) (fstᵉ A) σ s u') h)
