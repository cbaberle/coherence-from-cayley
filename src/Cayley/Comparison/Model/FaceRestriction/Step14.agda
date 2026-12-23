{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- The arrow type of a chain of three maps, restricted to the triangle
-- {1,2,3}, is the arrow type of that triangle's own model.
--
-- For any chain c of length 3 with any composite equation cmp, and any
-- letter data over it (Hv, mv, S, Sm, Tl, Tlm, Hi: Letters.Base.Lt, Lt2),
-- the d = 2 model Md (Triangle.Model) at the face's own data (ι₁, ι₂ the
-- chain's maps at {1,2}, {2,3}; H, m at the vertices {1}, {2}, {3}; S₁, S₂
-- the packages at {1,2}, {2,3}; S₁₃ the face's composite package Lt1.S₁₃
-- s123; Tl, Tlm at s123):
--
--   rHc, rH-Md : Cv ℍ₂ (RτD H [χ]) (Md.H₃w)
--
-- with χ := FaceRestriction.Step12.CX.χ at the object conversion cv-sym rOc
-- (FaceRestriction.Step13).  FaceRestriction.Step10.RHL.rH's hypotheses: the
-- packed raw data (hV, hE, hT) by cases on σ and reflᶠ, except the edge
-- {1,3}, whose package Md takes moved along cmp (pkN-sc, J on cmp s123); χ's
-- by FaceRestriction.Step12.  The chain's own letter tower
-- (Graphs.Main.GCR.HN 0 = Strict.HigherLevels's H3' = Lt2's H3 at Hi := jext
-- F₀) is the instance at its own Hv, mv, S, Sm, Tl, Tlm.  Md is applied by
-- qualified name only, and its object tower is passed to
-- FaceRestriction.Step12 in Lt's spelling (the nerve of Md's chain): as a
-- module Md copies IntM (34 s, 10.5 GB); in Md's own spelling (Md.O₃) rHc
-- took 35 s against 16 s.
------------------------------------------------------------------------

module Cayley.Comparison.Model.FaceRestriction.Step14 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (suc ; _≡ᶠ_ ; reflᶠ ; Thᵉ ; done ; keep ; skip ; _⊙ᵉ_)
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
open import Cayley.Comparison.Model.FaceRestriction.Step13 using (s123 ; module CF)
open import Cayley.Comparison.Model.FaceRestriction.Step01 using (PkN)
open import Cayley.Comparison.Model.FaceRestriction.Step10 using (module RHL)
open import Cayley.Comparison.Model.FaceRestriction.Step12 using (module CX)

-- A package moved along an outer equality of its map, packed.
module _ {I : SSet} (Xf : I → Set) (Hf : (i : I) → Xf i → Xf i → Set)
         (mf : (i : I) (a b c : Xf i) → Hf i b c → Hf i a b → Hf i a c) where
  private
    module P = Pkg Xf Hf mf

  pkN-sc : {i j : I} {ι ι' : Xf i → Xf j} (E : ι ≡ᶠ ι') (S : P.Rel i j ι) (Sm : P.Clo i j ι S)
         → _≡ᶠ_ {A = PkN} (Xf i , (Xf j , (ι , (Hf i , (Hf j , (mf i , (mf j , (S , Sm))))))))
                          (Xf i , (Xf j , (ι' , (Hf i , (Hf j , (mf i , (mf j , (P.trSc E S , P.trSmc E S Sm))))))))
  pkN-sc reflᶠ S Sm = reflᶠ

module CH (X : Thᵉ ₑ1 (suc ₑ3) → Set) (c : Chain ₑ3 X) (cmp : Mv.CmpTy X (g ₑ3 X c))
          (Hv : (v : Thᵉ ₑ1 (suc ₑ3)) → X v → X v → Set)
          (mv : (v : Thᵉ ₑ1 (suc ₑ3)) (a b c : X v) → Hv v b c → Hv v a b → Hv v a c)
          (S : (σ : Thᵉ ₑ2 (suc ₑ3)) → Pkg.Rel X Hv mv (σ ⊙ᵉ ν₀ ₑ1) (σ ⊙ᵉ ν₁') (g ₑ3 X c σ ν₁'))
          (Sm : (σ : Thᵉ ₑ2 (suc ₑ3)) → Pkg.Clo X Hv mv (σ ⊙ᵉ ν₀ ₑ1) (σ ⊙ᵉ ν₁') (g ₑ3 X c σ ν₁') (S σ))
          (Tl : Lt.Lt1.TlTy X (g ₑ3 X c) (gc ₑ3 X c) Hv mv S Sm cmp)
          (Tlm : Lt.Lt1.TlmTyσ X (g ₑ3 X c) (gc ₑ3 X c) Hv mv S Sm cmp Tl)
          (Hi : Lt.HiTy X (g ₑ3 X c) (gc ₑ3 X c) Hv mv S Sm cmp) where

  module L = Lt X (g ₑ3 X c) (gc ₑ3 X c) Hv mv S Sm cmp
  open CF X c cmp using (Ob₁ ; Ob₂ ; ι₁ ; ι₂ ; module At)

  u₁ u₂ u₃ : Thᵉ ₑ1 (suc ₑ3)
  u₁ = skip (keep (skip (skip done)))
  u₂ = skip (skip (keep (skip done)))
  u₃ = skip (skip (skip (keep done)))

  ----------------------------------------------------------------------
  -- The face's data, as Md takes it.  Md is applied by qualified name
  -- only: as a module (or through FaceRestriction.Step13.CF.At) it copies IntM's
  -- interpretation (34 s, 10.5 GB).

  S₁' : (a b : Ob₁) → Hv u₁ a b → Hv u₂ (ι₁ a) (ι₁ b) → Set
  S₁' = S (s123 ⊙ᵉ e01)

  Sm₁' : Pkg.Clo X Hv mv u₁ u₂ ι₁ S₁'
  Sm₁' = Sm (s123 ⊙ᵉ e01)

  S₂' : (a b : Ob₂) → Hv u₂ a b → Hv u₃ (ι₂ a) (ι₂ b) → Set
  S₂' = S (s123 ⊙ᵉ e12)

  Sm₂' : Pkg.Clo X Hv mv u₂ u₃ ι₂ S₂'
  Sm₂' = Sm (s123 ⊙ᵉ e12)

  S₁₃' : (a b : Ob₁) → Hv u₁ a b → Hv u₃ (ι₂ (ι₁ a)) (ι₂ (ι₁ b)) → Set
  S₁₃' = L.Lt1.S₁₃ s123

  Sm₁₃' : Pkg.Clo X Hv mv u₁ u₃ (λ a → ι₂ (ι₁ a)) S₁₃'
  Sm₁₃' = L.Lt1.Sm₁₃ s123

  Tl' : (a b : Ob₁) → Tri (S₁' a b) (S₂' (ι₁ a) (ι₁ b)) (S₁₃' a b)
  Tl' = Tl s123

  Tlm' : TlmTy ι₁ ι₂ (Hv u₁) (Hv u₂) (Hv u₃) (mv u₁) (mv u₂) (mv u₃) S₁' Sm₁' S₂' Sm₂' S₁₃' Sm₁₃' Tl'
  Tlm' = Tlm s123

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

  rOc : Cv N3 (ε N3 {ₑ2}) (rx N3 (RP.ιε₃ s123) (Restr.RτD₃ s123 (ε N3) O)) MO₃
  rOc = At.rOc (Hv u₁) (Hv u₂) (Hv u₃) (mv u₁) (mv u₂) (mv u₃) S₁' Sm₁' S₂' Sm₂' S₁₃' Sm₁₃' Tl' Tlm'

  ----------------------------------------------------------------------
  -- The comparison map, at the object conversion of FaceRestriction.Step13.

  -- Md's object tower in Lt's spelling (the nerve of Md's chain).
  O₂ : DTw N3 (ε N3 {ₑ2})
  O₂ = Nerve.O MX (g ₑ2 MX Mch) (gc ₑ2 MX Mch) Mcmp N3

  eO : Cv N3 (ε N3 {ₑ2}) O₂ (rx N3 (RP.ιε₃ s123) (Restr.RτD₃ s123 (ε N3) O))
  eO = cv-sym N3 {Γ = ε N3} {rx N3 (RP.ιε₃ s123) (Restr.RτD₃ s123 (ε N3) O)} {O₂} rOc

  module C = CX s123 O O₂ eO

  module Q = RHL s123 X (g ₑ3 X c) (gc ₑ3 X c) Hv mv S Sm cmp Tl Tlm Hi
                MX (g ₑ2 MX Mch) (gc ₑ2 MX Mch) MHv Mmv MSe MSme Mcmp MTle MTlme (λ _ _ _ _ _ _ → ⊤)

  χ : CMap N3 Q.ℍ₂ (Restr.Rτ₃ s123 Q.ℍ₁)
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
  hE (keep (skip (keep done))) = pkN-sc X Hv mv (cmp s123) (S (s123 ⊙ᵉ e02)) (Sm (s123 ⊙ᵉ e02))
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

  rHc : Cv N3 Q.ℍ₂ (rx N3 χ (Restr.RτD₃ s123 Q.ℍ₁ Q.T₁.H3)) Q.T₂.H3
  rHc = Q.rH χ hV hE hT C.χS1 C.χS2 C.χL0 C.χL1 C.χL2

  -- The same, against FL₂'s Md.H₃w itself.
  rH-Md : Cv N3 (Lt.ℍ MX (g ₑ2 MX Mch) (gc ₑ2 MX Mch) MHv Mmv MSe MSme Mcmp N3)
                (rx N3 χ (Restr.RτD₃ s123 (L.ℍ N3) (L.Lt1.Lt2.H3 Tl Tlm Hi))) MH₃w
  rH-Md = rHc
