{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- For the type of paths from a given term, the type over the face is the
-- restricted type, if the underlying type and the term are.
--
-- For ι : Γ′ → Rτ Γ, eA : A′ ≈ (RτD A)[ι], and a′ related to a
-- (coe eA a′ ≈t (RτS a)[ι]):
--
--   tIdVG : IdV A′ a′ ≈ (RτD (IdV A a)) [x▷ ι eA]
--
-- over Γ′ ▷ A′, with x▷ ι eA = ι▷ Γ A ∘ (upm ι (RτD A) ∘ χm eA) spelled
-- out (FaceRestriction.Step45).  Chain, each link with its ends given:
--
--   IdV A′ a′ ≈ (IdV (RτD A)[ι] (RτS a)[ι]) [χm eA]
--                                   by Conversions.Step35.IdVCm
--             ≈ (IdV (RτD A) (RτS a)) [ι ↑] [χm eA]
--                                   by Conversions.Step20.IdV↑
--             ≈ (IdV (RτD A) (RτS a)) [ι ↑ ∘ χm eA]
--                                   by compT
--             ≈ (RτD (IdV A a)) [ι▷] [ι ↑ ∘ χm eA]
--                                   by FaceRestriction.Step43.rIdV
--             ≈ (RτD (IdV A a)) [x▷ ι eA]
--                                   by compT.
------------------------------------------------------------------------

module Cayley.Comparison.Model.FaceRestriction.Step78 where

open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; suc ; Thᵉ)
open import Cayley.Comparison.Model.Contexts using (CTw ; DTw)
open import Cayley.Comparison.Model.Terms using (ext ; DSec)
open import Cayley.Comparison.Model.Reindexing using (CMap ; rx)
open import Cayley.Comparison.Model.Substitution using (tx)
open import Cayley.Comparison.Model.MapComposition using (cm∘ ; upm)
open import Cayley.Comparison.Model.BasedPaths using (P)
open import Cayley.Comparison.Model.Conversions.Base using (Cv ; cv-sym ; cv-trans)
open import Cayley.Comparison.Model.Conversions.Relations using (TeqH)
open import Cayley.Comparison.Model.Conversions.Step01 using (compT)
open import Cayley.Comparison.Model.Conversions.Step02 using (rxCv)
open import Cayley.Comparison.Model.Conversions.Step25 using (χm)
open import Cayley.Comparison.Model.Conversions.Step20 using (IdV↑)
open import Cayley.Comparison.Model.Conversions.Step35 using (IdVCm)
open import Cayley.Comparison.Model.FaceRestriction.Restriction using (module Restr)
open import Cayley.Comparison.Model.FaceRestriction.Step03 using (N3)
open import Cayley.Comparison.Model.FaceRestriction.Step11 using (module IX)
open import Cayley.Comparison.Model.FaceRestriction.Step06 using (module RS)
open import Cayley.Comparison.Model.FaceRestriction.Step43 using (module RV)

module IdVG {d d' : ℕᵉ} (τ : Thᵉ (suc d') (suc d)) where
  open Restr τ using (Rτ₃ ; RτD₃)
  open IX τ using (ι▷)
  open RS τ using (RτS₃)
  open RV τ using (rIdV)

  module _ {Γ' : CTw N3 d'} {Γ : CTw N3 d} (ι : CMap N3 Γ' (Rτ₃ Γ)) {A' : DTw N3 Γ'} {A : DTw N3 Γ}
           (eA : Cv N3 Γ' A' (rx N3 ι (RτD₃ Γ A)))
           {a' : DSec N3 Γ' A'} {a : DSec N3 Γ A}
           (ha : TeqH N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA a' (tx N3 ι (RτD₃ Γ A) (RτS₃ Γ A a))) where

    v1 : Cv N3 (ext N3 Γ' A') (P N3 Γ' A' a')
            (rx N3 (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA)
                (P N3 Γ' (rx N3 ι (RτD₃ Γ A)) (tx N3 ι (RτD₃ Γ A) (RτS₃ Γ A a))))
    v1 = IdVCm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA a' (tx N3 ι (RτD₃ Γ A) (RτS₃ Γ A a)) ha

    v2 : Cv N3 (ext N3 Γ' A')
            (rx N3 (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA)
                (P N3 Γ' (rx N3 ι (RτD₃ Γ A)) (tx N3 ι (RτD₃ Γ A) (RτS₃ Γ A a))))
            (rx N3 (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA)
                (rx N3 (upm N3 ι (RτD₃ Γ A)) (P N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a))))
    v2 = rxCv N3 (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA)
              {P N3 Γ' (rx N3 ι (RτD₃ Γ A)) (tx N3 ι (RτD₃ Γ A) (RτS₃ Γ A a))}
              {rx N3 (upm N3 ι (RτD₃ Γ A)) (P N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a))}
              (cv-sym N3 {Γ = ext N3 Γ' (rx N3 ι (RτD₃ Γ A))}
                      {rx N3 (upm N3 ι (RτD₃ Γ A)) (P N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a))}
                      {P N3 Γ' (rx N3 ι (RτD₃ Γ A)) (tx N3 ι (RτD₃ Γ A) (RτS₃ Γ A a))}
                      (IdV↑ N3 ι (RτD₃ Γ A) (RτS₃ Γ A a)))

    v3 : Cv N3 (ext N3 Γ' A')
            (rx N3 (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA)
                (rx N3 (upm N3 ι (RτD₃ Γ A)) (P N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a))))
            (rx N3 (cm∘ N3 (upm N3 ι (RτD₃ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA))
                (P N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)))
    v3 = cv-sym N3 {Γ = ext N3 Γ' A'}
                {rx N3 (cm∘ N3 (upm N3 ι (RτD₃ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA))
                    (P N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a))}
                {rx N3 (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA)
                    (rx N3 (upm N3 ι (RτD₃ Γ A)) (P N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)))}
                (compT N3 (upm N3 ι (RτD₃ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA)
                       (P N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)))

    v4 : Cv N3 (ext N3 Γ' A')
            (rx N3 (cm∘ N3 (upm N3 ι (RτD₃ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA))
                (P N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)))
            (rx N3 (cm∘ N3 (upm N3 ι (RτD₃ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA))
                (rx N3 (ι▷ Γ A) (RτD₃ (ext N3 Γ A) (P N3 Γ A a))))
    v4 = rxCv N3 (cm∘ N3 (upm N3 ι (RτD₃ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA))
              {P N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)} {rx N3 (ι▷ Γ A) (RτD₃ (ext N3 Γ A) (P N3 Γ A a))}
              (cv-sym N3 {Γ = ext N3 (Rτ₃ Γ) (RτD₃ Γ A)}
                      {rx N3 (ι▷ Γ A) (RτD₃ (ext N3 Γ A) (P N3 Γ A a))} {P N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)}
                      (rIdV Γ A a))

    v5 : Cv N3 (ext N3 Γ' A')
            (rx N3 (cm∘ N3 (upm N3 ι (RτD₃ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA))
                (rx N3 (ι▷ Γ A) (RτD₃ (ext N3 Γ A) (P N3 Γ A a))))
            (rx N3 (cm∘ N3 (ι▷ Γ A) (cm∘ N3 (upm N3 ι (RτD₃ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA)))
                (RτD₃ (ext N3 Γ A) (P N3 Γ A a)))
    v5 = cv-sym N3 {Γ = ext N3 Γ' A'}
                {rx N3 (cm∘ N3 (ι▷ Γ A) (cm∘ N3 (upm N3 ι (RτD₃ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA)))
                    (RτD₃ (ext N3 Γ A) (P N3 Γ A a))}
                {rx N3 (cm∘ N3 (upm N3 ι (RτD₃ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA))
                    (rx N3 (ι▷ Γ A) (RτD₃ (ext N3 Γ A) (P N3 Γ A a)))}
                (compT N3 (ι▷ Γ A) (cm∘ N3 (upm N3 ι (RτD₃ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA))
                       (RτD₃ (ext N3 Γ A) (P N3 Γ A a)))

    v45 : Cv N3 (ext N3 Γ' A')
             (rx N3 (cm∘ N3 (upm N3 ι (RτD₃ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA))
                 (P N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)))
             (rx N3 (cm∘ N3 (ι▷ Γ A) (cm∘ N3 (upm N3 ι (RτD₃ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA)))
                 (RτD₃ (ext N3 Γ A) (P N3 Γ A a)))
    v45 = cv-trans N3 {Γ = ext N3 Γ' A'}
            {rx N3 (cm∘ N3 (upm N3 ι (RτD₃ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA))
                (P N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a))}
            {rx N3 (cm∘ N3 (upm N3 ι (RτD₃ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA))
                (rx N3 (ι▷ Γ A) (RτD₃ (ext N3 Γ A) (P N3 Γ A a)))}
            {rx N3 (cm∘ N3 (ι▷ Γ A) (cm∘ N3 (upm N3 ι (RτD₃ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA)))
                (RτD₃ (ext N3 Γ A) (P N3 Γ A a))}
            v4 v5

    v345 : Cv N3 (ext N3 Γ' A')
              (rx N3 (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA)
                  (rx N3 (upm N3 ι (RτD₃ Γ A)) (P N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a))))
              (rx N3 (cm∘ N3 (ι▷ Γ A) (cm∘ N3 (upm N3 ι (RτD₃ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA)))
                  (RτD₃ (ext N3 Γ A) (P N3 Γ A a)))
    v345 = cv-trans N3 {Γ = ext N3 Γ' A'}
             {rx N3 (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA)
                 (rx N3 (upm N3 ι (RτD₃ Γ A)) (P N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)))}
             {rx N3 (cm∘ N3 (upm N3 ι (RτD₃ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA))
                 (P N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a))}
             {rx N3 (cm∘ N3 (ι▷ Γ A) (cm∘ N3 (upm N3 ι (RτD₃ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA)))
                 (RτD₃ (ext N3 Γ A) (P N3 Γ A a))}
             v3 v45

    v2345 : Cv N3 (ext N3 Γ' A')
               (rx N3 (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA)
                   (P N3 Γ' (rx N3 ι (RτD₃ Γ A)) (tx N3 ι (RτD₃ Γ A) (RτS₃ Γ A a))))
               (rx N3 (cm∘ N3 (ι▷ Γ A) (cm∘ N3 (upm N3 ι (RτD₃ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA)))
                   (RτD₃ (ext N3 Γ A) (P N3 Γ A a)))
    v2345 = cv-trans N3 {Γ = ext N3 Γ' A'}
              {rx N3 (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA)
                  (P N3 Γ' (rx N3 ι (RτD₃ Γ A)) (tx N3 ι (RτD₃ Γ A) (RτS₃ Γ A a)))}
              {rx N3 (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA)
                  (rx N3 (upm N3 ι (RτD₃ Γ A)) (P N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)))}
              {rx N3 (cm∘ N3 (ι▷ Γ A) (cm∘ N3 (upm N3 ι (RτD₃ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA)))
                  (RτD₃ (ext N3 Γ A) (P N3 Γ A a))}
              v2 v345

    -- The IdV clause.
    tIdVG : Cv N3 (ext N3 Γ' A') (P N3 Γ' A' a')
               (rx N3 (cm∘ N3 (ι▷ Γ A) (cm∘ N3 (upm N3 ι (RτD₃ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA)))
                   (RτD₃ (ext N3 Γ A) (P N3 Γ A a)))
    tIdVG = cv-trans N3 {Γ = ext N3 Γ' A'} {P N3 Γ' A' a'}
              {rx N3 (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA)
                  (P N3 Γ' (rx N3 ι (RτD₃ Γ A)) (tx N3 ι (RτD₃ Γ A) (RτS₃ Γ A a)))}
              {rx N3 (cm∘ N3 (ι▷ Γ A) (cm∘ N3 (upm N3 ι (RτD₃ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA)))
                  (RτD₃ (ext N3 Γ A) (P N3 Γ A a))}
              v1 v2345
