{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- For Π, identity types, and substitution into types, the type over the face
-- is the restricted type, if this holds for the types it is built from.
--
-- The comparison ι of the base contexts is arbitrary here; Step21, Step40,
-- and Step44 are the case where it is the identity.
--
--   t[]G   eA : A' ≈ (RτD A)[ιΓ], hσ : ιΓ ∘ σ' ≈s Rτm σ ∘ ιΔ
--          ⊢ A' [σ'] ≈ (RτD (A [σ]))[ιΔ]
--          (rxCv, compT, rxEq, FaceRestriction.Step21's rrx₃);
--   tΠG    eA, eB : B' ≈ (RτD B)[x▷ ι eA] ⊢ Π A' B' ≈ (RτD (Π A B))[ι]
--          (FaceRestriction.Step40's ΠR₃, ΠSub, ΠC, compT);
--   tIdG   eA, s', t' related to s, t ⊢ Id A' s' t' ≈ (RτD (Id A s t))[ι]
--          (FaceRestriction.Step44's rId, IdSub, IdCv).
--
-- x▷ ι eA is spelled out everywhere (ι▷ Γ A ∘ (upm ι (RτD A) ∘ χm eA),
-- FaceRestriction.Step45), as are all composites in stated types.
------------------------------------------------------------------------

module Cayley.Comparison.Model.FaceRestriction.Step46 where

open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; suc ; Thᵉ)
open import Cayley.Comparison.Model.Contexts using (CTw ; DTw)
open import Cayley.Comparison.Model.Terms using (ext ; DSec)
open import Cayley.Comparison.Model.Reindexing using (CMap ; rx)
open import Cayley.Comparison.Model.Substitution using (tx)
open import Cayley.Comparison.Model.MapComposition using (cm∘ ; upm)
open import Cayley.Comparison.Model.Pi using (ΠT)
open import Cayley.Comparison.Model.IdentityTypes using (IdT)
open import Cayley.Comparison.Model.Conversions.Base using (Cv ; cv-sym ; cv-trans)
open import Cayley.Comparison.Model.Conversions.Relations using (Seq ; TeqH ; rxEq)
open import Cayley.Comparison.Model.Conversions.Step01 using (compT)
open import Cayley.Comparison.Model.Conversions.Step02 using (rxCv)
open import Cayley.Comparison.Model.Conversions.Step25 using (χm ; ΠC)
open import Cayley.Comparison.Model.Conversions.Step24 using (ΠSub)
open import Cayley.Comparison.Model.Conversions.Step21 using (IdSub)
open import Cayley.Comparison.Model.Conversions.Step23 using (IdCv)
open import Cayley.Comparison.Model.FaceRestriction.Restriction using (module Restr)
open import Cayley.Comparison.Model.FaceRestriction.Step03 using (N3)
open import Cayley.Comparison.Model.FaceRestriction.Step11 using (module IX)
open import Cayley.Comparison.Model.FaceRestriction.Step21 using (module RX3)
open import Cayley.Comparison.Model.FaceRestriction.Step40 using (module VQ)
open import Cayley.Comparison.Model.FaceRestriction.Step06 using (module RS)
open import Cayley.Comparison.Model.FaceRestriction.Step44 using (module RQ)

module TyG {d d' : ℕᵉ} (τ : Thᵉ (suc d') (suc d)) where
  open Restr τ using (Rτ₃ ; Rτm₃ ; RτD₃)
  open IX τ using (ι▷)
  open RX3 τ using (rrx₃)
  open RS τ using (RτS₃)
  open RQ τ using (rId)

  ----------------------------------------------------------------------
  -- Reindexing.

  module _ {Γ' Δ' : CTw N3 d'} {Γ Δ : CTw N3 d} (ιΓ : CMap N3 Γ' (Rτ₃ Γ)) (ιΔ : CMap N3 Δ' (Rτ₃ Δ))
           {A' : DTw N3 Γ'} {A : DTw N3 Γ} (eA : Cv N3 Γ' A' (rx N3 ιΓ (RτD₃ Γ A)))
           {σ' : CMap N3 Δ' Γ'} {σ : CMap N3 Δ Γ} (hσ : Seq N3 (cm∘ N3 ιΓ σ') (cm∘ N3 (Rτm₃ σ) ιΔ)) where

    rc1 : Cv N3 Δ' (rx N3 σ' A') (rx N3 σ' (rx N3 ιΓ (RτD₃ Γ A)))
    rc1 = rxCv N3 σ' {A'} {rx N3 ιΓ (RτD₃ Γ A)} eA
    rc2 : Cv N3 Δ' (rx N3 σ' (rx N3 ιΓ (RτD₃ Γ A))) (rx N3 (cm∘ N3 ιΓ σ') (RτD₃ Γ A))
    rc2 = cv-sym N3 {Γ = Δ'} {rx N3 (cm∘ N3 ιΓ σ') (RτD₃ Γ A)} {rx N3 σ' (rx N3 ιΓ (RτD₃ Γ A))} (compT N3 ιΓ σ' (RτD₃ Γ A))
    rc3 : Cv N3 Δ' (rx N3 (cm∘ N3 ιΓ σ') (RτD₃ Γ A)) (rx N3 (cm∘ N3 (Rτm₃ σ) ιΔ) (RτD₃ Γ A))
    rc3 = rxEq N3 {Δ = Δ'} {Γ = Rτ₃ Γ} {f = cm∘ N3 ιΓ σ'} {g = cm∘ N3 (Rτm₃ σ) ιΔ} hσ (RτD₃ Γ A)
    rc4 : Cv N3 Δ' (rx N3 (cm∘ N3 (Rτm₃ σ) ιΔ) (RτD₃ Γ A)) (rx N3 ιΔ (rx N3 (Rτm₃ σ) (RτD₃ Γ A)))
    rc4 = compT N3 (Rτm₃ σ) ιΔ (RτD₃ Γ A)
    rc5 : Cv N3 Δ' (rx N3 ιΔ (rx N3 (Rτm₃ σ) (RτD₃ Γ A))) (rx N3 ιΔ (RτD₃ Δ (rx N3 σ A)))
    rc5 = rxCv N3 ιΔ {rx N3 (Rτm₃ σ) (RτD₃ Γ A)} {RτD₃ Δ (rx N3 σ A)}
               (cv-sym N3 {Γ = Rτ₃ Δ} {RτD₃ Δ (rx N3 σ A)} {rx N3 (Rτm₃ σ) (RτD₃ Γ A)} (rrx₃ σ A))
    rc45 : Cv N3 Δ' (rx N3 (cm∘ N3 (Rτm₃ σ) ιΔ) (RτD₃ Γ A)) (rx N3 ιΔ (RτD₃ Δ (rx N3 σ A)))
    rc45 = cv-trans N3 {Γ = Δ'} {rx N3 (cm∘ N3 (Rτm₃ σ) ιΔ) (RτD₃ Γ A)} {rx N3 ιΔ (rx N3 (Rτm₃ σ) (RτD₃ Γ A))}
                    {rx N3 ιΔ (RτD₃ Δ (rx N3 σ A))} rc4 rc5
    rc345 : Cv N3 Δ' (rx N3 (cm∘ N3 ιΓ σ') (RτD₃ Γ A)) (rx N3 ιΔ (RτD₃ Δ (rx N3 σ A)))
    rc345 = cv-trans N3 {Γ = Δ'} {rx N3 (cm∘ N3 ιΓ σ') (RτD₃ Γ A)} {rx N3 (cm∘ N3 (Rτm₃ σ) ιΔ) (RτD₃ Γ A)}
                     {rx N3 ιΔ (RτD₃ Δ (rx N3 σ A))} rc3 rc45
    rc2345 : Cv N3 Δ' (rx N3 σ' (rx N3 ιΓ (RτD₃ Γ A))) (rx N3 ιΔ (RτD₃ Δ (rx N3 σ A)))
    rc2345 = cv-trans N3 {Γ = Δ'} {rx N3 σ' (rx N3 ιΓ (RτD₃ Γ A))} {rx N3 (cm∘ N3 ιΓ σ') (RτD₃ Γ A)}
                      {rx N3 ιΔ (RτD₃ Δ (rx N3 σ A))} rc2 rc345

    t[]G : Cv N3 Δ' (rx N3 σ' A') (rx N3 ιΔ (RτD₃ Δ (rx N3 σ A)))
    t[]G = cv-trans N3 {Γ = Δ'} {rx N3 σ' A'} {rx N3 σ' (rx N3 ιΓ (RτD₃ Γ A))} {rx N3 ιΔ (RτD₃ Δ (rx N3 σ A))} rc1 rc2345

  ----------------------------------------------------------------------
  -- Π.

  module _ {Γ' : CTw N3 d'} {Γ : CTw N3 d} (ι : CMap N3 Γ' (Rτ₃ Γ))
           {A' : DTw N3 Γ'} {A : DTw N3 Γ} (eA : Cv N3 Γ' A' (rx N3 ι (RτD₃ Γ A)))
           {B' : DTw N3 (ext N3 Γ' A')} {B : DTw N3 (ext N3 Γ A)}
           (eB : Cv N3 (ext N3 Γ' A') B'
                    (rx N3 (cm∘ N3 (ι▷ Γ A) (cm∘ N3 (upm N3 ι (RτD₃ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA)))
                        (RτD₃ (ext N3 Γ A) B))) where

    pc1 : Cv N3 Γ' (rx N3 ι (RτD₃ Γ (ΠT N3 Γ A B)))
                   (rx N3 ι (ΠT N3 (Rτ₃ Γ) (RτD₃ Γ A) (rx N3 (ι▷ Γ A) (RτD₃ (ext N3 Γ A) B))))
    pc1 = rxCv N3 ι {RτD₃ Γ (ΠT N3 Γ A B)} {ΠT N3 (Rτ₃ Γ) (RτD₃ Γ A) (rx N3 (ι▷ Γ A) (RτD₃ (ext N3 Γ A) B))}
               (VQ.R3.ΠR₃ τ Γ A B)
    pc2 : Cv N3 Γ' (rx N3 ι (ΠT N3 (Rτ₃ Γ) (RτD₃ Γ A) (rx N3 (ι▷ Γ A) (RτD₃ (ext N3 Γ A) B))))
                   (ΠT N3 Γ' (rx N3 ι (RτD₃ Γ A)) (rx N3 (upm N3 ι (RτD₃ Γ A)) (rx N3 (ι▷ Γ A) (RτD₃ (ext N3 Γ A) B))))
    pc2 = ΠSub N3 ι (RτD₃ Γ A) (rx N3 (ι▷ Γ A) (RτD₃ (ext N3 Γ A) B))
    pc12 : Cv N3 Γ' (rx N3 ι (RτD₃ Γ (ΠT N3 Γ A B)))
                    (ΠT N3 Γ' (rx N3 ι (RτD₃ Γ A)) (rx N3 (upm N3 ι (RτD₃ Γ A)) (rx N3 (ι▷ Γ A) (RτD₃ (ext N3 Γ A) B))))
    pc12 = cv-trans N3 {Γ = Γ'} {rx N3 ι (RτD₃ Γ (ΠT N3 Γ A B))}
                    {rx N3 ι (ΠT N3 (Rτ₃ Γ) (RτD₃ Γ A) (rx N3 (ι▷ Γ A) (RτD₃ (ext N3 Γ A) B)))}
                    {ΠT N3 Γ' (rx N3 ι (RτD₃ Γ A)) (rx N3 (upm N3 ι (RτD₃ Γ A)) (rx N3 (ι▷ Γ A) (RτD₃ (ext N3 Γ A) B)))} pc1 pc2

    pb1 : Cv N3 (ext N3 Γ' A')
             (rx N3 (cm∘ N3 (ι▷ Γ A) (cm∘ N3 (upm N3 ι (RτD₃ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA)))
                 (RτD₃ (ext N3 Γ A) B))
             (rx N3 (cm∘ N3 (upm N3 ι (RτD₃ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA))
                 (rx N3 (ι▷ Γ A) (RτD₃ (ext N3 Γ A) B)))
    pb1 = compT N3 (ι▷ Γ A) (cm∘ N3 (upm N3 ι (RτD₃ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA))
                (RτD₃ (ext N3 Γ A) B)
    pb2 : Cv N3 (ext N3 Γ' A')
             (rx N3 (cm∘ N3 (upm N3 ι (RτD₃ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA))
                 (rx N3 (ι▷ Γ A) (RτD₃ (ext N3 Γ A) B)))
             (rx N3 (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA)
                 (rx N3 (upm N3 ι (RτD₃ Γ A)) (rx N3 (ι▷ Γ A) (RτD₃ (ext N3 Γ A) B))))
    pb2 = compT N3 (upm N3 ι (RτD₃ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA)
                (rx N3 (ι▷ Γ A) (RτD₃ (ext N3 Γ A) B))
    pb12 : Cv N3 (ext N3 Γ' A')
              (rx N3 (cm∘ N3 (ι▷ Γ A) (cm∘ N3 (upm N3 ι (RτD₃ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA)))
                  (RτD₃ (ext N3 Γ A) B))
              (rx N3 (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA)
                  (rx N3 (upm N3 ι (RτD₃ Γ A)) (rx N3 (ι▷ Γ A) (RτD₃ (ext N3 Γ A) B))))
    pb12 = cv-trans N3 {Γ = ext N3 Γ' A'}
             {rx N3 (cm∘ N3 (ι▷ Γ A) (cm∘ N3 (upm N3 ι (RτD₃ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA)))
                 (RτD₃ (ext N3 Γ A) B)}
             {rx N3 (cm∘ N3 (upm N3 ι (RτD₃ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA))
                 (rx N3 (ι▷ Γ A) (RτD₃ (ext N3 Γ A) B))}
             {rx N3 (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA)
                 (rx N3 (upm N3 ι (RτD₃ Γ A)) (rx N3 (ι▷ Γ A) (RτD₃ (ext N3 Γ A) B)))} pb1 pb2
    eB' : Cv N3 (ext N3 Γ' A') B'
             (rx N3 (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA)
                 (rx N3 (upm N3 ι (RτD₃ Γ A)) (rx N3 (ι▷ Γ A) (RτD₃ (ext N3 Γ A) B))))
    eB' = cv-trans N3 {Γ = ext N3 Γ' A'} {B'}
            {rx N3 (cm∘ N3 (ι▷ Γ A) (cm∘ N3 (upm N3 ι (RτD₃ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA)))
                (RτD₃ (ext N3 Γ A) B)}
            {rx N3 (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA)
                (rx N3 (upm N3 ι (RτD₃ Γ A)) (rx N3 (ι▷ Γ A) (RτD₃ (ext N3 Γ A) B)))} eB pb12
    pq : Cv N3 Γ' (ΠT N3 Γ' A' B')
                  (ΠT N3 Γ' (rx N3 ι (RτD₃ Γ A)) (rx N3 (upm N3 ι (RτD₃ Γ A)) (rx N3 (ι▷ Γ A) (RτD₃ (ext N3 Γ A) B))))
    pq = ΠC N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} B'
            (rx N3 (upm N3 ι (RτD₃ Γ A)) (rx N3 (ι▷ Γ A) (RτD₃ (ext N3 Γ A) B))) eA eB'

    tΠG : Cv N3 Γ' (ΠT N3 Γ' A' B') (rx N3 ι (RτD₃ Γ (ΠT N3 Γ A B)))
    tΠG = cv-trans N3 {Γ = Γ'} {ΠT N3 Γ' A' B'}
            {ΠT N3 Γ' (rx N3 ι (RτD₃ Γ A)) (rx N3 (upm N3 ι (RτD₃ Γ A)) (rx N3 (ι▷ Γ A) (RτD₃ (ext N3 Γ A) B)))}
            {rx N3 ι (RτD₃ Γ (ΠT N3 Γ A B))} pq
            (cv-sym N3 {Γ = Γ'} {rx N3 ι (RτD₃ Γ (ΠT N3 Γ A B))}
               {ΠT N3 Γ' (rx N3 ι (RτD₃ Γ A)) (rx N3 (upm N3 ι (RτD₃ Γ A)) (rx N3 (ι▷ Γ A) (RτD₃ (ext N3 Γ A) B)))} pc12)

  ----------------------------------------------------------------------
  -- Id.

  module _ {Γ' : CTw N3 d'} {Γ : CTw N3 d} (ι : CMap N3 Γ' (Rτ₃ Γ))
           {A' : DTw N3 Γ'} {A : DTw N3 Γ} (eA : Cv N3 Γ' A' (rx N3 ι (RτD₃ Γ A)))
           {s' : DSec N3 Γ' A'} {s : DSec N3 Γ A}
           (hs : TeqH N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA s' (tx N3 ι (RτD₃ Γ A) (RτS₃ Γ A s)))
           {t' : DSec N3 Γ' A'} {t : DSec N3 Γ A}
           (ht : TeqH N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA t' (tx N3 ι (RτD₃ Γ A) (RτS₃ Γ A t))) where

    ic1 : Cv N3 Γ' (rx N3 ι (RτD₃ Γ (IdT N3 Γ A s t)))
                   (rx N3 ι (IdT N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A s) (RτS₃ Γ A t)))
    ic1 = rxCv N3 ι {RτD₃ Γ (IdT N3 Γ A s t)} {IdT N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A s) (RτS₃ Γ A t)} (rId Γ A s t)
    ic2 : Cv N3 Γ' (rx N3 ι (IdT N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A s) (RτS₃ Γ A t)))
                   (IdT N3 Γ' (rx N3 ι (RτD₃ Γ A)) (tx N3 ι (RτD₃ Γ A) (RτS₃ Γ A s)) (tx N3 ι (RτD₃ Γ A) (RτS₃ Γ A t)))
    ic2 = IdSub N3 ι (RτD₃ Γ A) (RτS₃ Γ A s) (RτS₃ Γ A t)
    ic12 : Cv N3 Γ' (rx N3 ι (RτD₃ Γ (IdT N3 Γ A s t)))
                    (IdT N3 Γ' (rx N3 ι (RτD₃ Γ A)) (tx N3 ι (RτD₃ Γ A) (RτS₃ Γ A s)) (tx N3 ι (RτD₃ Γ A) (RτS₃ Γ A t)))
    ic12 = cv-trans N3 {Γ = Γ'} {rx N3 ι (RτD₃ Γ (IdT N3 Γ A s t))}
                    {rx N3 ι (IdT N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A s) (RτS₃ Γ A t))}
                    {IdT N3 Γ' (rx N3 ι (RτD₃ Γ A)) (tx N3 ι (RτD₃ Γ A) (RτS₃ Γ A s)) (tx N3 ι (RτD₃ Γ A) (RτS₃ Γ A t))} ic1 ic2
    ic3 : Cv N3 Γ' (IdT N3 Γ' A' s' t')
                   (IdT N3 Γ' (rx N3 ι (RτD₃ Γ A)) (tx N3 ι (RτD₃ Γ A) (RτS₃ Γ A s)) (tx N3 ι (RτD₃ Γ A) (RτS₃ Γ A t)))
    ic3 = IdCv N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA {s'} {t'}
               {tx N3 ι (RτD₃ Γ A) (RτS₃ Γ A s)} {tx N3 ι (RτD₃ Γ A) (RτS₃ Γ A t)} hs ht

    tIdG : Cv N3 Γ' (IdT N3 Γ' A' s' t') (rx N3 ι (RτD₃ Γ (IdT N3 Γ A s t)))
    tIdG = cv-trans N3 {Γ = Γ'} {IdT N3 Γ' A' s' t'}
             {IdT N3 Γ' (rx N3 ι (RτD₃ Γ A)) (tx N3 ι (RτD₃ Γ A) (RτS₃ Γ A s)) (tx N3 ι (RτD₃ Γ A) (RτS₃ Γ A t))}
             {rx N3 ι (RτD₃ Γ (IdT N3 Γ A s t))} ic3
             (cv-sym N3 {Γ = Γ'} {rx N3 ι (RτD₃ Γ (IdT N3 Γ A s t))}
                {IdT N3 Γ' (rx N3 ι (RτD₃ Γ A)) (tx N3 ι (RτD₃ Γ A) (RτS₃ Γ A s)) (tx N3 ι (RτD₃ Γ A) (RτS₃ Γ A t))} ic12)
