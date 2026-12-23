{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- Restriction to a face commutes with the type of paths from a given term.
--
-- Over abstract Γ, A, a and any face τ, restriction commutes with IdV up
-- to the simplicial model's Cv, along the comparison ι▷
-- (FaceRestriction.Step11):
--
--   rIdV Γ A a : Cv (Rτ Γ ▷ RτD A) (RτD (IdV A a) [ι▷]) (IdV (RτD A)
--   (RτS a))
--
-- (Conversions.Step20.IdV↑'s shape, with ι▷ for f ↑).  IdV's labels at K ≤ 3
-- are the hybrid layers (Model.IdentityLayers):
--   level 0  a's label ≡ y, the same type on both sides (reflᶠ);
--   level 1  PathOver2, by FaceRestriction.Step05.PF1s-relX;
--   level 2  PO3 (opaque), by FaceRestriction.Step05.PF2s-relX.
-- The hypotheses are levelwise coercions across the arities: the
-- skeleta of the left side are ρD of φ (ι▷) of q, those of the right side
-- cvS of q (dco-φ, dco-cvS, dcoX-ρD); A's labels agree at related
-- skeleta by dcoX-same; at level 2 A's edge labels at the restricted
-- closures agree after the move along ⊙ᵉ-assoc (trLab, by J on the
-- path of faces); a's boundary is dsk-RτS.
------------------------------------------------------------------------

module Cayley.Comparison.Model.FaceRestriction.Step43 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; _≡ᵉ_ ; reflᵉ ; _≡ᶠ_ ; reflᶠ ; symᶠ ; apᶠ ; Thᵉ ; _⊙ᵉ_ ; ⊙ᵉ-assoc)
open import Cayley.Comparison.Model.OuterTransport using (trᵉ)
open import Cayley.Comparison.Model.OuterSigma using (ttᵉ ; _,ᵉ_ ; fstᵉ ; sndᵉ)
open import Cayley.Comparison.Model.Contexts using (LvlR ; CTw ; CS ; res ; DTw ; DSk)
open import Cayley.Comparison.Model.Terms using (ext ; DSec)
open import Cayley.Comparison.Model.Reindexing using (cmk ; c-co ; cmS ; rx ; φ)
open import Cayley.Comparison.Model.BasedPaths using (P)
open import Cayley.Comparison.Model.Conversions.Base using (Cv ; cvS)
open import Cayley.Comparison.Model.Conversions.Step09 using (dco-refl ; dco-φ ; dco-cvS)
open import Cayley.Comparison.Model.FaceRestriction.Restriction using (module Restr)
open import Cayley.Comparison.Model.FaceRestriction.Step03 using (N1 ; N2 ; N3 ; module RI)
open import Cayley.Comparison.Model.FaceRestriction.Step11 using (module IX)
open import Cayley.Comparison.Model.FaceRestriction.Step05 using (DCoX ; dco→X ; dcoX-inv ; dcoX-∘ ; dcoX-same ; PF1s-relX ; PF2s-relX)
open import Cayley.Comparison.Model.FaceRestriction.Step06 using (module RS)

module RV {d d' : ℕᵉ} (τ : Thᵉ (suc d') (suc d)) where
  open Restr τ
  open RI τ
  open IX τ
  open RS τ

  -- A's labels at a face and at a moved face, at related skeleta.
  trLab : (Γ : CTw N2 d) (A : DTw N2 Γ) {i j : Thᵉ N2 (suc d)} (a : i ≡ᵉ j) {c : CS N1 (fstᵉ Γ) i}
          (l : LvlR.CL (sndᵉ Γ) i c) (u : DSk N1 (fstᵉ Γ) (fstᵉ A) i c)
          (v : DSk N1 (fstᵉ Γ) (fstᵉ A) j (trᵉ (λ i' → CS N1 (fstᵉ Γ) i') a c))
        → DCoX N1 {Γ = fstᵉ Γ} {fstᵉ Γ} {fstᵉ A} {fstᵉ A} {suc zero} {j} {i} {trᵉ (λ i' → CS N1 (fstᵉ Γ) i') a c} {c} v u
        → sndᵉ A i c l u ≡ᶠ sndᵉ A j (trᵉ (λ i' → CS N1 (fstᵉ Γ) i') a c) (Ls.hLB (sndᵉ Γ) a l) v
  trLab Γ A reflᵉ {c} l u v h =
    apᶠ (sndᵉ A _ c l) (dcoX-same N1 u v v (dcoX-inv N1 h) (dco→X N1 (dco-refl N1 v)))

  ----------------------------------------------------------------------
  -- K = 1: the vertex layer, on the nose.

  rIdV₁ : (Γ : CTw N1 d) (A : DTw N1 Γ) (a : DSec N1 Γ A)
        → Cv N1 (ext N1 (Rτ₁ Γ) (RτD₁ Γ A)) (rx N1 (I1.ι▷₁ Γ A) (RτD₁ (ext N1 Γ A) (P N1 Γ A a)))
             (P N1 (Rτ₁ Γ) (RτD₁ Γ A) (RτS₁ Γ A a))
  rIdV₁ Γ A a = ttᵉ ,ᵉ (λ σ s x q → reflᶠ)

  ----------------------------------------------------------------------
  -- K = 2: the edge layer.

  rIdV₂ : (Γ : CTw N2 d) (A : DTw N2 Γ) (a : DSec N2 Γ A)
        → Cv N2 (ext N2 (Rτ₂ Γ) (RτD₂ Γ A)) (rx N2 (I2.ι▷₂ Γ A) (RτD₂ (ext N2 Γ A) (P N2 Γ A a)))
             (P N2 (Rτ₂ Γ) (RτD₂ Γ A) (RτS₂ Γ A a))
  rIdV₂ Γ A a = e₁ ,ᵉ lab
    where
      Γ₀ = fstᵉ Γ
      A₀ = fstᵉ A
      a₀ = fstᵉ a
      e₁ = rIdV₁ Γ₀ A₀ a₀
      ι₁ = I1.ι▷₁ Γ₀ A₀
      Y₁ = RτD₁ (ext N1 Γ₀ A₀) (P N1 Γ₀ A₀ a₀)
      lab : (σ : Thᵉ N2 (suc d')) (s : CS N1 (ext N1 (Rτ₁ Γ₀) (RτD₁ Γ₀ A₀)) σ)
            (x : LvlR.CL (sndᵉ (ext N2 (Rτ₂ Γ) (RτD₂ Γ A))) σ s)
            (q : DSk N1 (ext N1 (Rτ₁ Γ₀) (RτD₁ Γ₀ A₀)) (rx N1 ι₁ Y₁) σ s)
          → sndᵉ (rx N2 (I2.ι▷₂ Γ A) (RτD₂ (ext N2 Γ A) (P N2 Γ A a))) σ s x q
            ≡ᶠ sndᵉ (P N2 (Rτ₂ Γ) (RτD₂ Γ A) (RτS₂ Γ A a)) σ s x (cvS N1 {d'} {ext N1 (Rτ₁ Γ₀) (RτD₁ Γ₀ A₀)} {rx N1 ι₁ Y₁} {P N1 (Rτ₁ Γ₀) (RτD₁ Γ₀ A₀) (RτS₁ Γ₀ A₀ a₀)} e₁ σ s q)
      lab σ s x q =
        PF1s-relX {Γ₁ = Γ} {Rτ₂ Γ} {A} {RτD₂ Γ A} {a} {RτS₂ Γ A a} {τ ⊙ᵉ σ} {σ} {fst s} {fst s}
                  {D1.ρD₁ Γ₀ A₀ σ (fst s) (snd s)} {snd s} {fst x} {fst x} {snd x} {snd x}
                  {D1.ρD₁ (ext N1 Γ₀ A₀) (P N1 Γ₀ A₀ a₀) σ (cmS N1 ι₁ σ s) (φ N1 ι₁ Y₁ σ s q)} {cvS N1 {d'} {ext N1 (Rτ₁ Γ₀) (RτD₁ Γ₀ A₀)} {rx N1 ι₁ Y₁} {P N1 (Rτ₁ Γ₀) (RτD₁ Γ₀ A₀) (RτS₁ Γ₀ A₀ a₀)} e₁ σ s q}
                  (λ u v h → apᶠ (sndᵉ A (τ ⊙ᵉ σ) (fst s) (fst x))
                                 (dcoX-same N1 u (D1.ρD₁ Γ₀ A₀ σ (fst s) v) v (dcoX-inv N1 h) (dcoX-ρD₁ Γ₀ A₀ σ (fst s) v)))
                  (dcoX-inv N1 (dcoX-ρD₁ Γ₀ A₀ σ (fst s) (snd s)))
                  (dcoX-∘ N1 (dco→X N1 (dco-cvS N1 {d'} {ext N1 (Rτ₁ Γ₀) (RτD₁ Γ₀ A₀)} {rx N1 ι₁ Y₁} {P N1 (Rτ₁ Γ₀) (RτD₁ Γ₀ A₀) (RτS₁ Γ₀ A₀ a₀)} e₁ σ s q))
                         (dcoX-∘ N1 (dcoX-inv N1 (dco→X N1 (dco-φ N1 ι₁ Y₁ σ s q)))
                                    (dcoX-inv N1 (dcoX-ρD₁ (ext N1 Γ₀ A₀) (P N1 Γ₀ A₀ a₀) σ (cmS N1 ι₁ σ s) (φ N1 ι₁ Y₁ σ s q)))))
                  (dsk-RτS₁ Γ₀ A₀ a₀ σ (fst s))
                  (c-co (apᶠ (sndᵉ A (τ ⊙ᵉ σ) (fst s) (fst x)) (symᶠ (ρD-dsk₁ Γ₀ A₀ a₀ σ (fst s))))
                        (sndᵉ a (τ ⊙ᵉ σ) (fst s) (fst x)))
                  (cmk reflᶠ reflᶠ)

  ----------------------------------------------------------------------
  -- K = 3: the triangle layer.

  rIdV₃ : (Γ : CTw N3 d) (A : DTw N3 Γ) (a : DSec N3 Γ A)
        → Cv N3 (ext N3 (Rτ₃ Γ) (RτD₃ Γ A)) (rx N3 (I3.ι▷₃ Γ A) (RτD₃ (ext N3 Γ A) (P N3 Γ A a)))
             (P N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a))
  rIdV₃ Γ A a = e₂ ,ᵉ lab
    where
      Γ₀ = fstᵉ Γ
      A₀ = fstᵉ A
      a₀ = fstᵉ a
      Γ₁ = fstᵉ Γ₀
      A₁ = fstᵉ A₀
      e₂ = rIdV₂ Γ₀ A₀ a₀
      ι₂ = I2.ι▷₂ Γ₀ A₀
      Y₂ = RτD₂ (ext N2 Γ₀ A₀) (P N2 Γ₀ A₀ a₀)
      lab : (σ : Thᵉ N3 (suc d')) (s : CS N2 (ext N2 (Rτ₂ Γ₀) (RτD₂ Γ₀ A₀)) σ)
            (x : LvlR.CL (sndᵉ (ext N3 (Rτ₃ Γ) (RτD₃ Γ A))) σ s)
            (q : DSk N2 (ext N2 (Rτ₂ Γ₀) (RτD₂ Γ₀ A₀)) (rx N2 ι₂ Y₂) σ s)
          → sndᵉ (rx N3 (I3.ι▷₃ Γ A) (RτD₃ (ext N3 Γ A) (P N3 Γ A a))) σ s x q
            ≡ᶠ sndᵉ (P N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)) σ s x (cvS N2 {d'} {ext N2 (Rτ₂ Γ₀) (RτD₂ Γ₀ A₀)} {rx N2 ι₂ Y₂} {P N2 (Rτ₂ Γ₀) (RτD₂ Γ₀ A₀) (RτS₂ Γ₀ A₀ a₀)} e₂ σ s q)
      lab σ s x q =
        PF2s-relX {Γ₁ = Γ} {Rτ₃ Γ} {A} {RτD₃ Γ A} {a} {RτS₃ Γ A a} {τ ⊙ᵉ σ} {σ} {fst s} {fst s}
                  {D2.ρD₂ Γ₀ A₀ σ (fst s) (snd s)} {snd s} {fst x} {fst x} {snd x} {snd x}
                  {D2.ρD₂ (ext N2 Γ₀ A₀) (P N2 Γ₀ A₀ a₀) σ (cmS N2 ι₂ σ s) (φ N2 ι₂ Y₂ σ s q)} {cvS N2 {d'} {ext N2 (Rτ₂ Γ₀) (RτD₂ Γ₀ A₀)} {rx N2 ι₂ Y₂} {P N2 (Rτ₂ Γ₀) (RτD₂ Γ₀ A₀) (RτS₂ Γ₀ A₀ a₀)} e₂ σ s q}
                  (λ u v h → apᶠ (sndᵉ A (τ ⊙ᵉ σ) (fst s) (fst x))
                                 (dcoX-same N2 u (D2.ρD₂ Γ₀ A₀ σ (fst s) v) v (dcoX-inv N2 h) (dcoX-ρD₂ Γ₀ A₀ σ (fst s) v)))
                  (λ υ u v h → trLab Γ₀ A₀ (⊙ᵉ-assoc τ σ υ) (LvlR.lab (sndᵉ Γ₀) (τ ⊙ᵉ σ) (fst s) υ) u
                                     (D1.ρD₁ Γ₁ A₁ (σ ⊙ᵉ υ) (res N1 (Rτ₁ Γ₁) σ υ (LvlR.dec (sndᵉ Γ₀) (τ ⊙ᵉ σ) (fst s))) v)
                                     (dcoX-∘ N1 (dcoX-ρD₁ Γ₁ A₁ (σ ⊙ᵉ υ) (res N1 (Rτ₁ Γ₁) σ υ (LvlR.dec (sndᵉ Γ₀) (τ ⊙ᵉ σ) (fst s))) v) h))
                  (dcoX-inv N2 (dcoX-ρD₂ Γ₀ A₀ σ (fst s) (snd s)))
                  (dcoX-∘ N2 (dco→X N2 (dco-cvS N2 {d'} {ext N2 (Rτ₂ Γ₀) (RτD₂ Γ₀ A₀)} {rx N2 ι₂ Y₂} {P N2 (Rτ₂ Γ₀) (RτD₂ Γ₀ A₀) (RτS₂ Γ₀ A₀ a₀)} e₂ σ s q))
                         (dcoX-∘ N2 (dcoX-inv N2 (dco→X N2 (dco-φ N2 ι₂ Y₂ σ s q)))
                                    (dcoX-inv N2 (dcoX-ρD₂ (ext N2 Γ₀ A₀) (P N2 Γ₀ A₀ a₀) σ (cmS N2 ι₂ σ s) (φ N2 ι₂ Y₂ σ s q)))))
                  (dsk-RτS₂ Γ₀ A₀ a₀ σ (fst s))
                  (c-co (apᶠ (sndᵉ A (τ ⊙ᵉ σ) (fst s) (fst x)) (symᶠ (ρD-dsk₂ Γ₀ A₀ a₀ σ (fst s))))
                        (sndᵉ a (τ ⊙ᵉ σ) (fst s) (fst x)))
                  (cmk reflᶠ reflᶠ)

  rIdV : (Γ : CTw N3 d) (A : DTw N3 Γ) (a : DSec N3 Γ A)
       → Cv N3 (ext N3 (Rτ₃ Γ) (RτD₃ Γ A)) (rx N3 (ι▷ Γ A) (RτD₃ (ext N3 Γ A) (P N3 Γ A a))) (P N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS Γ A a))
  rIdV = rIdV₃
