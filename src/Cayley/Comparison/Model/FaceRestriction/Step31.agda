{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- The comparison map for the extension of a restricted context by an object.
--
-- On the face the object type is any O′ with a conversion
-- eO : O′ ≈ (RτD O)[ιε].  Then
--
--   dcO Γ          O′ [!] ≈ RτD (O [!]) over Rτ Γ: eO reindexed (rxCv),
--                  then (RτD O)[ιε][!] ≈ (RτD O)[ιε ∘ !] (compT),
--                  ≈ (RτD O)[Rτm !] (rxEq along
--                  FaceRestriction.Step04.rm!₃), and ≈ RτD (O [!])
--                  (FaceRestriction.Step21.rrx₃);
--   ιo Γ           the comparison for object extension,
--                  Rτ Γ ▷o′ → Rτ (Γ ▷o): ι▷ Γ (O [!]) after the context
--                  map χm (dcO Γ) of the conversion (Conversions.Step25).
--
-- Every cv-trans, cv-sym, rxEq, compT and χm gets its implicit towers
-- and maps: inferred from Cv N3 / Seq N3 (which reduce to Σᵉ's) they
-- made the four-step dcO take over a minute; given, the module checks in
-- seconds.
------------------------------------------------------------------------

module Cayley.Comparison.Model.FaceRestriction.Step31 where

open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; suc ; Thᵉ)
open import Cayley.Comparison.Model.Contexts using (CTw ; DTw)
open import Cayley.Comparison.Model.Terms using (ε ; ext)
open import Cayley.Comparison.Model.Reindexing using (CMap ; rx ; !m)
open import Cayley.Comparison.Model.MapComposition using (cm∘)
open import Cayley.Comparison.Model.ObjectBinders using (module Graph)
open import Cayley.Comparison.Model.Conversions.Relations using (rxEq)
open import Cayley.Comparison.Model.Conversions.Base using (Cv ; cv-sym ; cv-trans)
open import Cayley.Comparison.Model.Conversions.Step01 using (compT)
open import Cayley.Comparison.Model.Conversions.Step02 using (rxCv)
open import Cayley.Comparison.Model.Conversions.Step25 using (χm)
open import Cayley.Comparison.Model.FaceRestriction.Restriction using (module Restr)
open import Cayley.Comparison.Model.FaceRestriction.Step03 using (N3)
open import Cayley.Comparison.Model.FaceRestriction.Step11 using (module IX)
open import Cayley.Comparison.Model.FaceRestriction.Step21 using (module RX3)
open import Cayley.Comparison.Model.FaceRestriction.Step04 using (module RP)

module VO {d d' : ℕᵉ} (τ : Thᵉ (suc d') (suc d)) (O : DTw N3 (ε N3 {d})) where
  open Restr τ
  open IX τ using (ι▷)
  open RX3 τ using (rrx₃)
  open RP τ using (ιε₃ ; rm!₃)
  open Graph {N3} {d} O using (_▷o)
  private
    module F (O' : DTw N3 (ε N3 {d'})) = Graph {N3} {d'} O'

  module _ (O' : DTw N3 (ε N3 {d'})) (eO : Cv N3 (ε N3 {d'}) O' (rx N3 ιε₃ (RτD₃ (ε N3) O))) where

    AO : (Γ : CTw N3 d) → DTw N3 Γ
    AO Γ = rx N3 (!m N3 Γ) O

    -- The four steps of dcO, with their types stated.
    O₁ : DTw N3 (Rτ₃ (ε N3 {d}))
    O₁ = RτD₃ (ε N3) O

    c1 : (Γ : CTw N3 d) → Cv N3 (Rτ₃ Γ) (rx N3 (!m N3 (Rτ₃ Γ)) O') (rx N3 (!m N3 (Rτ₃ Γ)) (rx N3 ιε₃ O₁))
    c1 Γ = rxCv N3 (!m N3 (Rτ₃ Γ)) {O'} {rx N3 ιε₃ O₁} eO

    c2 : (Γ : CTw N3 d) → Cv N3 (Rτ₃ Γ) (rx N3 (!m N3 (Rτ₃ Γ)) (rx N3 ιε₃ O₁)) (rx N3 (cm∘ N3 ιε₃ (!m N3 (Rτ₃ Γ))) O₁)
    c2 Γ = cv-sym N3 {Γ = Rτ₃ Γ} {rx N3 (cm∘ N3 ιε₃ (!m N3 (Rτ₃ Γ))) O₁} {rx N3 (!m N3 (Rτ₃ Γ)) (rx N3 ιε₃ O₁)}
                  (compT N3 ιε₃ (!m N3 (Rτ₃ Γ)) O₁)

    c3 : (Γ : CTw N3 d) → Cv N3 (Rτ₃ Γ) (rx N3 (cm∘ N3 ιε₃ (!m N3 (Rτ₃ Γ))) O₁) (rx N3 (Rτm₃ (!m N3 Γ)) O₁)
    c3 Γ = rxEq N3 {Δ = Rτ₃ Γ} {Γ = Rτ₃ (ε N3)} {f = cm∘ N3 ιε₃ (!m N3 (Rτ₃ Γ))} {g = Rτm₃ (!m N3 Γ)} (rm!₃ Γ) O₁

    c4 : (Γ : CTw N3 d) → Cv N3 (Rτ₃ Γ) (rx N3 (Rτm₃ (!m N3 Γ)) O₁) (RτD₃ Γ (AO Γ))
    c4 Γ = cv-sym N3 {Γ = Rτ₃ Γ} {RτD₃ Γ (AO Γ)} {rx N3 (Rτm₃ (!m N3 Γ)) O₁} (rrx₃ (!m N3 Γ) O)

    dcO : (Γ : CTw N3 d) → Cv N3 (Rτ₃ Γ) (rx N3 (!m N3 (Rτ₃ Γ)) O') (RτD₃ Γ (AO Γ))
    dcO Γ =
      cv-trans N3 {Γ = Rτ₃ Γ} {rx N3 (!m N3 (Rτ₃ Γ)) O'} {rx N3 (!m N3 (Rτ₃ Γ)) (rx N3 ιε₃ O₁)} {RτD₃ Γ (AO Γ)} (c1 Γ)
      (cv-trans N3 {Γ = Rτ₃ Γ} {rx N3 (!m N3 (Rτ₃ Γ)) (rx N3 ιε₃ O₁)} {rx N3 (cm∘ N3 ιε₃ (!m N3 (Rτ₃ Γ))) O₁} {RτD₃ Γ (AO Γ)} (c2 Γ)
      (cv-trans N3 {Γ = Rτ₃ Γ} {rx N3 (cm∘ N3 ιε₃ (!m N3 (Rτ₃ Γ))) O₁} {rx N3 (Rτm₃ (!m N3 Γ)) O₁} {RτD₃ Γ (AO Γ)} (c3 Γ) (c4 Γ)))

    ιo : (Γ : CTw N3 d) → CMap N3 (F._▷o O' (Rτ₃ Γ)) (Rτ₃ (Γ ▷o))
    ιo Γ = cm∘ N3 {Θ = F._▷o O' (Rτ₃ Γ)} {Δ = ext N3 (Rτ₃ Γ) (RτD₃ Γ (AO Γ))} {Γ = Rτ₃ (Γ ▷o)}
               (ι▷ Γ (AO Γ)) (χm N3 {Γ = Rτ₃ Γ} {rx N3 (!m N3 (Rτ₃ Γ)) O'} {RτD₃ Γ (AO Γ)} (dcO Γ))
