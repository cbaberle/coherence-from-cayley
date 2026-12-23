{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- At the triangle {0,2,3} of a chain of three maps, the restricted object
-- and arrow types are those of the triangle's own model.
--
-- The data of the two agree face by face, by cases, except at the edge
-- {0,3}, where the naturality relation is moved along the composite equation
-- cmp. CF.At.rOc and CH.rOc, CH.eO compare the object types, CH.rHc and
-- CH.rH-Md the arrow types, as in FaceRestriction.Step13 and Step14 for
-- {1,2,3}.
------------------------------------------------------------------------

module Cayley.Comparison.Model.FaceRestriction.Faces.Table023 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (suc ; reflᶠ ; Thᵉ ; done ; keep ; skip ; _⊙ᵉ_)
open import Cayley.Comparison.Model.Contexts using (DTw)
open import Cayley.Comparison.Model.Terms using (ε)
open import Cayley.Comparison.Model.Reindexing using (CMap ; rx)
open import Cayley.Comparison.Model.Conversions.Base using (Cv ; cv-sym)
open import Cayley.Comparison.Model.Uniqueness.Statement using (ν₀)
open import Cayley.Comparison.Model.Nerve.Base using (ν₁' ; module Nerve ; module Mv)
open import Cayley.Comparison.Model.Nerve.Chains using (Chain ; g ; gc)
open import Cayley.Comparison.Naturality.Triangles.Generic using (Tri)
open import Cayley.Comparison.Model.Nerve.Coercions using (TlmTy ; module Pkg)
open import Cayley.Comparison.Model.Letters.Base using (ₑ1 ; ₑ2 ; ₑ3 ; e01 ; e12 ; e02 ; module Lt)
open import Cayley.Comparison.Model.Triangle.Model using (module Md)
open import Cayley.Comparison.Model.FaceRestriction.Restriction using (module Restr)
open import Cayley.Comparison.Model.FaceRestriction.Step03 using (N3)
open import Cayley.Comparison.Model.FaceRestriction.Step04 using (module RP)
open import Cayley.Comparison.Model.FaceRestriction.Step07 using (module RN)
open import Cayley.Comparison.Model.FaceRestriction.Step10 using (module RHL)
open import Cayley.Comparison.Model.FaceRestriction.Step12 using (module CX)
open import Cayley.Comparison.Model.FaceRestriction.Step14 using (pkN-sc)

-- The closed 2-face {0,2,3} of Δ³.
s023 : Thᵉ ₑ3 (suc ₑ3)
s023 = keep (skip (keep (keep done)))

module CF (X : Thᵉ ₑ1 (suc ₑ3) → Set) (c : Chain ₑ3 X) (cmp : Mv.CmpTy X (g ₑ3 X c)) where

  Ob₁ Ob₂ Ob₃ : Set
  Ob₁ = X (keep (skip (skip (skip done))))
  Ob₂ = X (skip (skip (keep (skip done))))
  Ob₃ = X (skip (skip (skip (keep done))))

  ι₁ : Ob₁ → Ob₂
  ι₁ = g ₑ3 X c (s023 ⊙ᵉ keep (keep (skip done))) ν₁'

  ι₂ : Ob₂ → Ob₃
  ι₂ = g ₑ3 X c (s023 ⊙ᵉ skip (keep (keep done))) ν₁'

  module At (H₁ : Ob₁ → Ob₁ → Set) (H₂ : Ob₂ → Ob₂ → Set) (H₃ : Ob₃ → Ob₃ → Set)
            (m₁ : (a b c : Ob₁) → H₁ b c → H₁ a b → H₁ a c) (m₂ : (a b c : Ob₂) → H₂ b c → H₂ a b → H₂ a c)
            (m₃ : (a b c : Ob₃) → H₃ b c → H₃ a b → H₃ a c)
            (S₁ : (a b : Ob₁) → H₁ a b → H₂ (ι₁ a) (ι₁ b) → Set)
            (Sm₁ : (a b c : Ob₁) {g' : H₁ b c} {g : H₂ (ι₁ b) (ι₁ c)} {f' : H₁ a b} {f : H₂ (ι₁ a) (ι₁ b)}
                 → S₁ b c g' g → S₁ a b f' f → S₁ a c (m₁ a b c g' f') (m₂ (ι₁ a) (ι₁ b) (ι₁ c) g f))
            (S₂ : (a b : Ob₂) → H₂ a b → H₃ (ι₂ a) (ι₂ b) → Set)
            (Sm₂ : (a b c : Ob₂) {g' : H₂ b c} {g : H₃ (ι₂ b) (ι₂ c)} {f' : H₂ a b} {f : H₃ (ι₂ a) (ι₂ b)}
                 → S₂ b c g' g → S₂ a b f' f → S₂ a c (m₂ a b c g' f') (m₃ (ι₂ a) (ι₂ b) (ι₂ c) g f))
            (S₁₃ : (a b : Ob₁) → H₁ a b → H₃ (ι₂ (ι₁ a)) (ι₂ (ι₁ b)) → Set)
            (Sm₁₃ : (a b c : Ob₁) {g' : H₁ b c} {g : H₃ (ι₂ (ι₁ b)) (ι₂ (ι₁ c))} {f' : H₁ a b} {f : H₃ (ι₂ (ι₁ a)) (ι₂ (ι₁ b))}
                  → S₁₃ b c g' g → S₁₃ a b f' f → S₁₃ a c (m₁ a b c g' f') (m₃ (ι₂ (ι₁ a)) (ι₂ (ι₁ b)) (ι₂ (ι₁ c)) g f))
            (Tl : (a b : Ob₁) → Tri (S₁ a b) (S₂ (ι₁ a) (ι₁ b)) (S₁₃ a b))
            (Tlm : TlmTy ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl) where

    module M = Md ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm
    module R = RN s023 X (g ₑ3 X c) (gc ₑ3 X c) cmp M.X (g ₑ2 M.X M.ch) (gc ₑ2 M.X M.ch) M.cmp
    open RP s023 using (ιε₃)
    open Restr s023 using (RτD₃)

    hV : R.HypV
    hV (keep (skip (skip done))) = reflᶠ
    hV (skip (keep (skip done))) = reflᶠ
    hV (skip (skip (keep done))) = reflᶠ
    hV (skip (skip (skip ())))

    hE : R.HypE
    hE (keep (keep (skip done))) = reflᶠ
    hE (keep (skip (keep done))) = reflᶠ
    hE (skip (keep (keep done))) = reflᶠ
    hE (keep (skip (skip ())))
    hE (skip (keep (skip ())))
    hE (skip (skip (keep ())))
    hE (skip (skip (skip ())))

    hT : R.HypT
    hT (keep (keep (keep done))) = reflᶠ
    hT (keep (keep (skip ())))
    hT (keep (skip (keep ())))
    hT (skip (keep (keep ())))
    hT (skip (skip (skip ())))
    hT (keep (skip (skip ())))
    hT (skip (keep (skip ())))
    hT (skip (skip (keep ())))

    rOc : Cv N3 (ε N3 {ₑ2}) (rx N3 ιε₃ (RτD₃ (ε N3) (Nerve.O X (g ₑ3 X c) (gc ₑ3 X c) cmp N3))) M.O₃
    rOc = R.rO hV hE hT

module CH (X : Thᵉ ₑ1 (suc ₑ3) → Set) (c : Chain ₑ3 X) (cmp : Mv.CmpTy X (g ₑ3 X c))
          (Hv : (v : Thᵉ ₑ1 (suc ₑ3)) → X v → X v → Set)
          (mv : (v : Thᵉ ₑ1 (suc ₑ3)) (a b c : X v) → Hv v b c → Hv v a b → Hv v a c)
          (S : (σ : Thᵉ ₑ2 (suc ₑ3)) → Pkg.Rel X Hv mv (σ ⊙ᵉ ν₀ ₑ1) (σ ⊙ᵉ ν₁') (g ₑ3 X c σ ν₁'))
          (Sm : (σ : Thᵉ ₑ2 (suc ₑ3)) → Pkg.Clo X Hv mv (σ ⊙ᵉ ν₀ ₑ1) (σ ⊙ᵉ ν₁') (g ₑ3 X c σ ν₁') (S σ))
          (Tl : Lt.Lt1.TlTy X (g ₑ3 X c) (gc ₑ3 X c) Hv mv S Sm cmp)
          (Tlm : Lt.Lt1.TlmTyσ X (g ₑ3 X c) (gc ₑ3 X c) Hv mv S Sm cmp Tl)
          (Hi : Lt.HiTy X (g ₑ3 X c) (gc ₑ3 X c) Hv mv S Sm cmp) where

  module L = Lt X (g ₑ3 X c) (gc ₑ3 X c) Hv mv S Sm cmp
  open CF X c cmp using (Ob₁ ; Ob₂ ; Ob₃ ; ι₁ ; ι₂ ; module At)

  u₁ u₂ u₃ : Thᵉ ₑ1 (suc ₑ3)
  u₁ = keep (skip (skip (skip done)))
  u₂ = skip (skip (keep (skip done)))
  u₃ = skip (skip (skip (keep done)))

  ----------------------------------------------------------------------
  -- The face's data, as Md takes it.  Md is applied by qualified name
  -- only: as a module (or through FaceRestriction.Step13.CF.At) it copies IntM's
  -- interpretation (34 s, 10.5 GB).

  S₁' : (a b : Ob₁) → Hv u₁ a b → Hv u₂ (ι₁ a) (ι₁ b) → Set
  S₁' = S (s023 ⊙ᵉ e01)

  Sm₁' : Pkg.Clo X Hv mv u₁ u₂ ι₁ S₁'
  Sm₁' = Sm (s023 ⊙ᵉ e01)

  S₂' : (a b : Ob₂) → Hv u₂ a b → Hv u₃ (ι₂ a) (ι₂ b) → Set
  S₂' = S (s023 ⊙ᵉ e12)

  Sm₂' : Pkg.Clo X Hv mv u₂ u₃ ι₂ S₂'
  Sm₂' = Sm (s023 ⊙ᵉ e12)

  S₁₃' : (a b : Ob₁) → Hv u₁ a b → Hv u₃ (ι₂ (ι₁ a)) (ι₂ (ι₁ b)) → Set
  S₁₃' = L.Lt1.S₁₃ s023

  Sm₁₃' : Pkg.Clo X Hv mv u₁ u₃ (λ a → ι₂ (ι₁ a)) S₁₃'
  Sm₁₃' = L.Lt1.Sm₁₃ s023

  Tl' : (a b : Ob₁) → Tri (S₁' a b) (S₂' (ι₁ a) (ι₁ b)) (S₁₃' a b)
  Tl' = Tl s023

  Tlm' : TlmTy ι₁ ι₂ (Hv u₁) (Hv u₂) (Hv u₃) (mv u₁) (mv u₂) (mv u₃) S₁' Sm₁' S₂' Sm₂' S₁₃' Sm₁₃' Tl'
  Tlm' = Tlm s023

  -- Md's components.
  MX : Thᵉ ₑ1 ₑ3 → Set
  MX = Md.X ι₁ ι₂ (Hv u₁) (Hv u₂) (Hv u₃) (mv u₁) (mv u₂) (mv u₃) S₁' Sm₁' S₂' Sm₂' S₁₃' Sm₁₃' Tl' Tlm'

  Mch : Chain ₑ2 MX
  Mch = Md.ch ι₁ ι₂ (Hv u₁) (Hv u₂) (Hv u₃) (mv u₁) (mv u₂) (mv u₃) S₁' Sm₁' S₂' Sm₂' S₁₃' Sm₁₃' Tl' Tlm'

  MHv : (v : Thᵉ ₑ1 ₑ3) → MX v → MX v → Set
  MHv = Md.Hv ι₁ ι₂ (Hv u₁) (Hv u₂) (Hv u₃) (mv u₁) (mv u₂) (mv u₃) S₁' Sm₁' S₂' Sm₂' S₁₃' Sm₁₃' Tl' Tlm'

  Mmv : (v : Thᵉ ₑ1 ₑ3) (a b c : MX v) → MHv v b c → MHv v a b → MHv v a c
  Mmv = Md.mv ι₁ ι₂ (Hv u₁) (Hv u₂) (Hv u₃) (mv u₁) (mv u₂) (mv u₃) S₁' Sm₁' S₂' Sm₂' S₁₃' Sm₁₃' Tl' Tlm'

  MSe : (σ : Thᵉ ₑ2 ₑ3) → Pkg.Rel MX MHv Mmv (σ ⊙ᵉ ν₀ ₑ1) (σ ⊙ᵉ ν₁') (g ₑ2 MX Mch σ ν₁')
  MSe = Md.Se ι₁ ι₂ (Hv u₁) (Hv u₂) (Hv u₃) (mv u₁) (mv u₂) (mv u₃) S₁' Sm₁' S₂' Sm₂' S₁₃' Sm₁₃' Tl' Tlm'

  MSme : (σ : Thᵉ ₑ2 ₑ3) → Pkg.Clo MX MHv Mmv (σ ⊙ᵉ ν₀ ₑ1) (σ ⊙ᵉ ν₁') (g ₑ2 MX Mch σ ν₁') (MSe σ)
  MSme = Md.Sme ι₁ ι₂ (Hv u₁) (Hv u₂) (Hv u₃) (mv u₁) (mv u₂) (mv u₃) S₁' Sm₁' S₂' Sm₂' S₁₃' Sm₁₃' Tl' Tlm'

  Mcmp : Mv.CmpTy MX (g ₑ2 MX Mch)
  Mcmp = Md.cmp ι₁ ι₂ (Hv u₁) (Hv u₂) (Hv u₃) (mv u₁) (mv u₂) (mv u₃) S₁' Sm₁' S₂' Sm₂' S₁₃' Sm₁₃' Tl' Tlm'

  MTle : Lt.Lt1.TlTy MX (g ₑ2 MX Mch) (gc ₑ2 MX Mch) MHv Mmv MSe MSme Mcmp
  MTle = Md.Tle ι₁ ι₂ (Hv u₁) (Hv u₂) (Hv u₃) (mv u₁) (mv u₂) (mv u₃) S₁' Sm₁' S₂' Sm₂' S₁₃' Sm₁₃' Tl' Tlm'

  MTlme : Lt.Lt1.TlmTyσ MX (g ₑ2 MX Mch) (gc ₑ2 MX Mch) MHv Mmv MSe MSme Mcmp MTle
  MTlme = Md.Tlme ι₁ ι₂ (Hv u₁) (Hv u₂) (Hv u₃) (mv u₁) (mv u₂) (mv u₃) S₁' Sm₁' S₂' Sm₂' S₁₃' Sm₁₃' Tl' Tlm'

  MO₃ : DTw N3 (ε N3 {ₑ2})
  MO₃ = Md.O₃ ι₁ ι₂ (Hv u₁) (Hv u₂) (Hv u₃) (mv u₁) (mv u₂) (mv u₃) S₁' Sm₁' S₂' Sm₂' S₁₃' Sm₁₃' Tl' Tlm'

  MH₃w : DTw N3 (Lt.ℍ MX (g ₑ2 MX Mch) (gc ₑ2 MX Mch) MHv Mmv MSe MSme Mcmp N3)
  MH₃w = Md.H₃w ι₁ ι₂ (Hv u₁) (Hv u₂) (Hv u₃) (mv u₁) (mv u₂) (mv u₃) S₁' Sm₁' S₂' Sm₂' S₁₃' Sm₁₃' Tl' Tlm'

  O : DTw N3 (ε N3 {ₑ3})
  O = Nerve.O X (g ₑ3 X c) (gc ₑ3 X c) cmp N3

  rOc : Cv N3 (ε N3 {ₑ2}) (rx N3 (RP.ιε₃ s023) (Restr.RτD₃ s023 (ε N3) O)) MO₃
  rOc = At.rOc (Hv u₁) (Hv u₂) (Hv u₃) (mv u₁) (mv u₂) (mv u₃) S₁' Sm₁' S₂' Sm₂' S₁₃' Sm₁₃' Tl' Tlm'

  ----------------------------------------------------------------------
  -- The comparison map, at the object conversion of FaceRestriction.Step13.

  -- Md's object tower in Lt's spelling (the nerve of Md's chain).
  O₂ : DTw N3 (ε N3 {ₑ2})
  O₂ = Nerve.O MX (g ₑ2 MX Mch) (gc ₑ2 MX Mch) Mcmp N3

  eO : Cv N3 (ε N3 {ₑ2}) O₂ (rx N3 (RP.ιε₃ s023) (Restr.RτD₃ s023 (ε N3) O))
  eO = cv-sym N3 {Γ = ε N3} {rx N3 (RP.ιε₃ s023) (Restr.RτD₃ s023 (ε N3) O)} {O₂} rOc

  module C = CX s023 O O₂ eO

  module Q = RHL s023 X (g ₑ3 X c) (gc ₑ3 X c) Hv mv S Sm cmp Tl Tlm Hi
                MX (g ₑ2 MX Mch) (gc ₑ2 MX Mch) MHv Mmv MSe MSme Mcmp MTle MTlme (λ _ _ _ _ _ _ → ⊤)

  χ : CMap N3 Q.ℍ₂ (Restr.Rτ₃ s023 Q.ℍ₁)
  χ = C.χ

  ----------------------------------------------------------------------
  -- The raw data, by cases.

  hV : Q.HypV
  hV (keep (skip (skip done))) = reflᶠ
  hV (skip (keep (skip done))) = reflᶠ
  hV (skip (skip (keep done))) = reflᶠ
  hV (skip (skip (skip ())))

  hE : Q.HypE
  hE (keep (keep (skip done))) = reflᶠ
  hE (keep (skip (keep done))) = pkN-sc X Hv mv (cmp s023) (S (s023 ⊙ᵉ e02)) (Sm (s023 ⊙ᵉ e02))
  hE (skip (keep (keep done))) = reflᶠ
  hE (keep (skip (skip ())))
  hE (skip (keep (skip ())))
  hE (skip (skip (keep ())))
  hE (skip (skip (skip ())))

  hT : Q.HypT
  hT (keep (keep (keep done))) = reflᶠ
  hT (keep (keep (skip ())))
  hT (keep (skip (keep ())))
  hT (skip (keep (keep ())))
  hT (skip (skip (skip ())))
  hT (keep (skip (skip ())))
  hT (skip (keep (skip ())))
  hT (skip (skip (keep ())))

  ----------------------------------------------------------------------
  -- The letter tower on the face.

  rHc : Cv N3 Q.ℍ₂ (rx N3 χ (Restr.RτD₃ s023 Q.ℍ₁ Q.T₁.H3)) Q.T₂.H3
  rHc = Q.rH χ hV hE hT C.χS1 C.χS2 C.χL0 C.χL1 C.χL2

  -- The same, against FL₂'s Md.H₃w itself.
  rH-Md : Cv N3 (Lt.ℍ MX (g ₑ2 MX Mch) (gc ₑ2 MX Mch) MHv Mmv MSe MSme Mcmp N3)
                (rx N3 χ (Restr.RτD₃ s023 (L.ℍ N3) (L.Lt1.Lt2.H3 Tl Tlm Hi))) MH₃w
  rH-Md = rHc
