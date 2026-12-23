{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- The compositions of two arrow types agree at related arguments if their
-- data do, at vertices, edges, and triangles.
--
-- Over two arbitrary letter-tower data sets (Letters.Base.Lt, Lt2; as
-- FaceRestriction.Step08.HP), at arities d₁ d₂ and faces σ₁ σ₂ of one
-- dimension, the three label formers of Composition.Main.C3S.mc₂ (the
-- composition section at level 3):
--
--   mv3-rel        level 1, LtC.mv3 (the vertex composition): the packed
--                  vertex data (PkVm, with the composition), the three
--                  objects and the two letters coercions (mv-c);
--   cmp3-rel       level 2, LtC.cmp3 (NatI's compN at the edge's
--                  package): the packed edge data (HP's PkE), the three
--                  objects' O-skeleta (DCoX) and labels, the two letters'
--                  H-skeleta (DCoX) and the letters (compN-c);
--   lcomp2-rel     level 3, C3.lcomp2 (HomT's compT, moved by triCoe):
--                  the packed triangle data (HP's PkT), the objects'
--                  O-skeleta and TriO labels, the letters' H-skeleta (the
--                  vertex letters, and the edge labels read by coeE /
--                  coeC as in FaceRestriction.Step08.HLab2-rel) and the
--                  letters
--                  (compT-c, c-triCoe).
-- The level-3 label of mc₂ is lab2 = coe (lcomp2 …) along the opaque
-- transfer; any two transfers agree (outer K), so the transfer never
-- enters: c-co on each side.
-- Nothing is unfolded.
------------------------------------------------------------------------

module Cayley.Comparison.Model.FaceRestriction.Step09 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; suc ; _≡ᶠ_ ; Thᵉ ; done ; keep ; skip ; _⊙ᵉ_ ; ⊙ᵉ-assoc)
open import Cayley.Comparison.Model.OuterTransport using (symᵉ ; trᵉ)
open import Cayley.Comparison.Model.OuterSigma using (fstᵉ ; sndᵉ)
open import Cayley.Comparison.Model.Contexts using (DSk ; LvlR)
open import Cayley.Comparison.Model.Terms using (ε ; ext)
open import Cayley.Comparison.Model.SectionMaps using (prod)
open import Cayley.Comparison.Model.Reindexing using (CoeOf ; c-∘ ; c-inv)
open import Cayley.Comparison.Model.Uniqueness.Statement using (ν₀)
open import Cayley.Comparison.Model.Nerve.Base using (ν₁' ; module Mv)
open import Cayley.Comparison.Model.Nerve.Coercions using (module Pkg)
open import Cayley.Comparison.Model.Letters.Base using (ₑ1 ; ₑ2 ; ₑ3 ; e01 ; e12 ; e02 ; module Lt)
open import Cayley.Comparison.Model.Letters.Composition.Section using (module LtC)
open import Cayley.Comparison.Model.Letters.Composition.Step05 using (module C3)
open import Cayley.Comparison.Model.FaceRestriction.Step05 using (DCoX)
open import Cayley.Comparison.Model.FaceRestriction.Step07 using (trp-c ; trpc-c)
open import Cayley.Comparison.Model.FaceRestriction.Step01 using (coeE-co ; coeC-co)
open import Cayley.Comparison.Model.FaceRestriction.Step08 using (module HP)
open import Cayley.Comparison.Model.FaceRestriction.Step02

private
  v0 v1 v2 : Thᵉ ₑ1 ₑ3
  v0 = keep (skip (skip done))
  v1 = skip (keep (skip done))
  v2 = skip (skip (keep done))

  ν₀₁ ν₁₁ : Thᵉ ₑ1 ₑ2
  ν₀₁ = keep (skip done)
  ν₁₁ = skip (keep done)

module SP {d₁ d₂ : ℕᵉ}
  (X₁ : Thᵉ ₑ1 (suc d₁) → Set)
  (g₁ : {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d₁)) (v : Thᵉ ₑ1 (suc m)) → X₁ (σ ⊙ᵉ ν₀ m) → X₁ (σ ⊙ᵉ v))
  (gc₁ : {m l : ℕᵉ} (σ : Thᵉ (suc m) (suc d₁)) (τ : Thᵉ (suc l) (suc m)) (v : Thᵉ ₑ1 (suc l)) (x : X₁ (σ ⊙ᵉ ν₀ m))
       → trᵉ X₁ (symᵉ (⊙ᵉ-assoc σ τ v)) (g₁ σ (τ ⊙ᵉ v) x)
         ≡ᶠ g₁ (σ ⊙ᵉ τ) v (trᵉ X₁ (symᵉ (⊙ᵉ-assoc σ τ (ν₀ l))) (g₁ σ (τ ⊙ᵉ ν₀ l) x)))
  (Hv₁ : (v : Thᵉ ₑ1 (suc d₁)) → X₁ v → X₁ v → Set)
  (mv₁ : (v : Thᵉ ₑ1 (suc d₁)) (a b c : X₁ v) → Hv₁ v b c → Hv₁ v a b → Hv₁ v a c)
  (S₁ : (σ : Thᵉ ₑ2 (suc d₁)) → Pkg.Rel X₁ Hv₁ mv₁ (σ ⊙ᵉ ν₀ ₑ1) (σ ⊙ᵉ ν₁') (g₁ σ ν₁'))
  (Sm₁ : (σ : Thᵉ ₑ2 (suc d₁)) → Pkg.Clo X₁ Hv₁ mv₁ (σ ⊙ᵉ ν₀ ₑ1) (σ ⊙ᵉ ν₁') (g₁ σ ν₁') (S₁ σ))
  (cmp₁ : Mv.CmpTy X₁ g₁)
  (Tl₁ : Lt.Lt1.TlTy X₁ g₁ gc₁ Hv₁ mv₁ S₁ Sm₁ cmp₁)
  (Tlm₁ : Lt.Lt1.TlmTyσ X₁ g₁ gc₁ Hv₁ mv₁ S₁ Sm₁ cmp₁ Tl₁)
  (Hi₁ : Lt.HiTy X₁ g₁ gc₁ Hv₁ mv₁ S₁ Sm₁ cmp₁)
  (X₂ : Thᵉ ₑ1 (suc d₂) → Set)
  (g₂ : {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d₂)) (v : Thᵉ ₑ1 (suc m)) → X₂ (σ ⊙ᵉ ν₀ m) → X₂ (σ ⊙ᵉ v))
  (gc₂ : {m l : ℕᵉ} (σ : Thᵉ (suc m) (suc d₂)) (τ : Thᵉ (suc l) (suc m)) (v : Thᵉ ₑ1 (suc l)) (x : X₂ (σ ⊙ᵉ ν₀ m))
       → trᵉ X₂ (symᵉ (⊙ᵉ-assoc σ τ v)) (g₂ σ (τ ⊙ᵉ v) x)
         ≡ᶠ g₂ (σ ⊙ᵉ τ) v (trᵉ X₂ (symᵉ (⊙ᵉ-assoc σ τ (ν₀ l))) (g₂ σ (τ ⊙ᵉ ν₀ l) x)))
  (Hv₂ : (v : Thᵉ ₑ1 (suc d₂)) → X₂ v → X₂ v → Set)
  (mv₂ : (v : Thᵉ ₑ1 (suc d₂)) (a b c : X₂ v) → Hv₂ v b c → Hv₂ v a b → Hv₂ v a c)
  (S₂ : (σ : Thᵉ ₑ2 (suc d₂)) → Pkg.Rel X₂ Hv₂ mv₂ (σ ⊙ᵉ ν₀ ₑ1) (σ ⊙ᵉ ν₁') (g₂ σ ν₁'))
  (Sm₂ : (σ : Thᵉ ₑ2 (suc d₂)) → Pkg.Clo X₂ Hv₂ mv₂ (σ ⊙ᵉ ν₀ ₑ1) (σ ⊙ᵉ ν₁') (g₂ σ ν₁') (S₂ σ))
  (cmp₂ : Mv.CmpTy X₂ g₂)
  (Tl₂ : Lt.Lt1.TlTy X₂ g₂ gc₂ Hv₂ mv₂ S₂ Sm₂ cmp₂)
  (Tlm₂ : Lt.Lt1.TlmTyσ X₂ g₂ gc₂ Hv₂ mv₂ S₂ Sm₂ cmp₂ Tl₂)
  (Hi₂ : Lt.HiTy X₂ g₂ gc₂ Hv₂ mv₂ S₂ Sm₂ cmp₂) where

  open HP X₁ g₁ gc₁ Hv₁ mv₁ S₁ Sm₁ cmp₁ Tl₁ Tlm₁ Hi₁ X₂ g₂ gc₂ Hv₂ mv₂ S₂ Sm₂ cmp₂ Tl₂ Tlm₂ Hi₂
    using (module T₁ ; module T₂ ; module N₁ ; module N₂ ; PkE₁ ; PkE₂ ; PkT₁ ; PkT₂)

  ----------------------------------------------------------------------
  -- Level 1: the vertex composition.

  PkVm₁ : Thᵉ ₑ1 (suc d₁) → PkVm
  PkVm₁ σ = X₁ σ , (Hv₁ σ , mv₁ σ)

  PkVm₂ : Thᵉ ₑ1 (suc d₂) → PkVm
  PkVm₂ σ = X₂ σ , (Hv₂ σ , mv₂ σ)

  mv3-rel :
      (σ₁ : Thᵉ ₑ1 (suc d₁)) (σ₂ : Thᵉ ₑ1 (suc d₂)) → PkVm₁ σ₁ ≡ᶠ PkVm₂ σ₂ →
      (la₁ lb₁ lc₁ : LvlR.CL (sndᵉ (ext ₑ1 (ε ₑ1) (fstᵉ (fstᵉ (N₁.O ₑ3))))) σ₁ tt)
      (la₂ lb₂ lc₂ : LvlR.CL (sndᵉ (ext ₑ1 (ε ₑ1) (fstᵉ (fstᵉ (N₂.O ₑ3))))) σ₂ tt)
      (u₁ : sndᵉ (fstᵉ (fstᵉ (T₁.H ₑ3))) σ₁ tt (lb₁ , lc₁) tt) (w₁ : sndᵉ (fstᵉ (fstᵉ (T₁.H ₑ3))) σ₁ tt (la₁ , lb₁) tt)
      (u₂ : sndᵉ (fstᵉ (fstᵉ (T₂.H ₑ3))) σ₂ tt (lb₂ , lc₂) tt) (w₂ : sndᵉ (fstᵉ (fstᵉ (T₂.H ₑ3))) σ₂ tt (la₂ , lb₂) tt)
    → CoeOf (snd la₂) (snd la₁) → CoeOf (snd lb₂) (snd lb₁) → CoeOf (snd lc₂) (snd lc₁)
    → CoeOf u₂ u₁ → CoeOf w₂ w₁
    → CoeOf (LtC.mv3 X₂ g₂ gc₂ Hv₂ mv₂ S₂ Sm₂ cmp₂ Tl₂ Tlm₂ Hi₂ σ₂ la₂ lb₂ lc₂ u₂ w₂)
            (LtC.mv3 X₁ g₁ gc₁ Hv₁ mv₁ S₁ Sm₁ cmp₁ Tl₁ Tlm₁ Hi₁ σ₁ la₁ lb₁ lc₁ u₁ w₁)
  mv3-rel σ₁ σ₂ hV la₁ lb₁ lc₁ la₂ lb₂ lc₂ u₁ w₁ u₂ w₂ ha hb hc hu hw = mv-c hV ha hb hc hu hw

  ----------------------------------------------------------------------
  -- Level 2: NatI's compN at the edge's package.

  cmp3-rel :
      (σ₁ : Thᵉ ₑ2 (suc d₁)) (σ₂ : Thᵉ ₑ2 (suc d₂)) → PkE₁ σ₁ ≡ᶠ PkE₂ σ₂ →
      (Ca₁ Cb₁ Cc₁ : LvlR.CS' (sndᵉ (ext ₑ1 (ε ₑ1) (fstᵉ (fstᵉ (N₁.O ₑ3))))) σ₁)
      (Ca₂ Cb₂ Cc₂ : LvlR.CS' (sndᵉ (ext ₑ1 (ε ₑ1) (fstᵉ (fstᵉ (N₂.O ₑ3))))) σ₂)
      (La₁ : LvlR.CL (sndᵉ (ext ₑ2 (ε ₑ2) (fstᵉ (N₁.O ₑ3)))) σ₁ Ca₁) (Lb₁ : LvlR.CL (sndᵉ (ext ₑ2 (ε ₑ2) (fstᵉ (N₁.O ₑ3)))) σ₁ Cb₁)
      (Lc₁ : LvlR.CL (sndᵉ (ext ₑ2 (ε ₑ2) (fstᵉ (N₁.O ₑ3)))) σ₁ Cc₁)
      (La₂ : LvlR.CL (sndᵉ (ext ₑ2 (ε ₑ2) (fstᵉ (N₂.O ₑ3)))) σ₂ Ca₂) (Lb₂ : LvlR.CL (sndᵉ (ext ₑ2 (ε ₑ2) (fstᵉ (N₂.O ₑ3)))) σ₂ Cb₂)
      (Lc₂ : LvlR.CL (sndᵉ (ext ₑ2 (ε ₑ2) (fstᵉ (N₂.O ₑ3)))) σ₂ Cc₂)
      (R₂₃₁ : DSk ₑ1 (prod ₑ1 (ext ₑ1 (ε ₑ1) (fstᵉ (fstᵉ (N₁.O ₑ3)))) (ext ₑ1 (ε ₑ1) (fstᵉ (fstᵉ (N₁.O ₑ3))))) (fstᵉ (fstᵉ (T₁.H ₑ3))) σ₁ (Cb₁ , Cc₁))
      (R₁₂₁ : DSk ₑ1 (prod ₑ1 (ext ₑ1 (ε ₑ1) (fstᵉ (fstᵉ (N₁.O ₑ3)))) (ext ₑ1 (ε ₑ1) (fstᵉ (fstᵉ (N₁.O ₑ3))))) (fstᵉ (fstᵉ (T₁.H ₑ3))) σ₁ (Ca₁ , Cb₁))
      (R₂₃₂ : DSk ₑ1 (prod ₑ1 (ext ₑ1 (ε ₑ1) (fstᵉ (fstᵉ (N₂.O ₑ3)))) (ext ₑ1 (ε ₑ1) (fstᵉ (fstᵉ (N₂.O ₑ3))))) (fstᵉ (fstᵉ (T₂.H ₑ3))) σ₂ (Cb₂ , Cc₂))
      (R₁₂₂ : DSk ₑ1 (prod ₑ1 (ext ₑ1 (ε ₑ1) (fstᵉ (fstᵉ (N₂.O ₑ3)))) (ext ₑ1 (ε ₑ1) (fstᵉ (fstᵉ (N₂.O ₑ3))))) (fstᵉ (fstᵉ (T₂.H ₑ3))) σ₂ (Ca₂ , Cb₂))
      (u₁ : sndᵉ (fstᵉ (T₁.H ₑ3)) σ₁ (Cb₁ , Cc₁) (Lb₁ , Lc₁) R₂₃₁) (w₁ : sndᵉ (fstᵉ (T₁.H ₑ3)) σ₁ (Ca₁ , Cb₁) (La₁ , Lb₁) R₁₂₁)
      (u₂ : sndᵉ (fstᵉ (T₂.H ₑ3)) σ₂ (Cb₂ , Cc₂) (Lb₂ , Lc₂) R₂₃₂) (w₂ : sndᵉ (fstᵉ (T₂.H ₑ3)) σ₂ (Ca₂ , Cb₂) (La₂ , Lb₂) R₁₂₂)
    → DCoX ₑ1 {Γ = ε ₑ1} {ε ₑ1} {fstᵉ (fstᵉ (N₂.O ₑ3))} {fstᵉ (fstᵉ (N₁.O ₑ3))} {ₑ1} {σ₂} {σ₁} {fst Ca₂} {fst Ca₁} (snd Ca₂) (snd Ca₁)
    → DCoX ₑ1 {Γ = ε ₑ1} {ε ₑ1} {fstᵉ (fstᵉ (N₂.O ₑ3))} {fstᵉ (fstᵉ (N₁.O ₑ3))} {ₑ1} {σ₂} {σ₁} {fst Cb₂} {fst Cb₁} (snd Cb₂) (snd Cb₁)
    → DCoX ₑ1 {Γ = ε ₑ1} {ε ₑ1} {fstᵉ (fstᵉ (N₂.O ₑ3))} {fstᵉ (fstᵉ (N₁.O ₑ3))} {ₑ1} {σ₂} {σ₁} {fst Cc₂} {fst Cc₁} (snd Cc₂) (snd Cc₁)
    → CoeOf (snd La₂) (snd La₁) → CoeOf (snd Lb₂) (snd Lb₁) → CoeOf (snd Lc₂) (snd Lc₁)
    → DCoX ₑ1 {Γ = prod ₑ1 (ext ₑ1 (ε ₑ1) (fstᵉ (fstᵉ (N₂.O ₑ3)))) (ext ₑ1 (ε ₑ1) (fstᵉ (fstᵉ (N₂.O ₑ3))))}
              {prod ₑ1 (ext ₑ1 (ε ₑ1) (fstᵉ (fstᵉ (N₁.O ₑ3)))) (ext ₑ1 (ε ₑ1) (fstᵉ (fstᵉ (N₁.O ₑ3))))}
              {fstᵉ (fstᵉ (T₂.H ₑ3))} {fstᵉ (fstᵉ (T₁.H ₑ3))} {ₑ1} {σ₂} {σ₁} {Cb₂ , Cc₂} {Cb₁ , Cc₁} R₂₃₂ R₂₃₁
    → DCoX ₑ1 {Γ = prod ₑ1 (ext ₑ1 (ε ₑ1) (fstᵉ (fstᵉ (N₂.O ₑ3)))) (ext ₑ1 (ε ₑ1) (fstᵉ (fstᵉ (N₂.O ₑ3))))}
              {prod ₑ1 (ext ₑ1 (ε ₑ1) (fstᵉ (fstᵉ (N₁.O ₑ3)))) (ext ₑ1 (ε ₑ1) (fstᵉ (fstᵉ (N₁.O ₑ3))))}
              {fstᵉ (fstᵉ (T₂.H ₑ3))} {fstᵉ (fstᵉ (T₁.H ₑ3))} {ₑ1} {σ₂} {σ₁} {Ca₂ , Cb₂} {Ca₁ , Cb₁} R₁₂₂ R₁₂₁
    → CoeOf u₂ u₁ → CoeOf w₂ w₁
    → CoeOf (LtC.cmp3 X₂ g₂ gc₂ Hv₂ mv₂ S₂ Sm₂ cmp₂ Tl₂ Tlm₂ Hi₂ σ₂ Ca₂ Cb₂ Cc₂ La₂ Lb₂ Lc₂ R₂₃₂ R₁₂₂ u₂ w₂)
            (LtC.cmp3 X₁ g₁ gc₁ Hv₁ mv₁ S₁ Sm₁ cmp₁ Tl₁ Tlm₁ Hi₁ σ₁ Ca₁ Cb₁ Cc₁ La₁ Lb₁ Lc₁ R₂₃₁ R₁₂₁ u₁ w₁)
  cmp3-rel σ₁ σ₂ hE Ca₁ Cb₁ Cc₁ Ca₂ Cb₂ Cc₂ La₁ Lb₁ Lc₁ La₂ Lb₂ Lc₂ R₂₃₁ R₁₂₁ R₂₃₂ R₁₂₂ u₁ w₁ u₂ w₂
           hA hB hC ha hb hc hs ht hu hw =
    compN-c hE (sndᵉ hA ν₀₁) (sndᵉ hB ν₀₁) (sndᵉ hC ν₀₁) (sndᵉ hA ν₁₁) (sndᵉ hB ν₁₁) (sndᵉ hC ν₁₁)
            ha hb hc (sndᵉ hs ν₀₁) (sndᵉ hs ν₁₁) (sndᵉ ht ν₀₁) (sndᵉ ht ν₁₁) hu hw

  ----------------------------------------------------------------------
  -- Level 3: HomT's compT, moved by triCoe.

  lcomp2-rel :
      (σ₁ : Thᵉ ₑ3 (suc d₁)) (σ₂ : Thᵉ ₑ3 (suc d₂)) → PkT₁ σ₁ ≡ᶠ PkT₂ σ₂ →
      (Ca₁ Cb₁ Cc₁ : LvlR.CS' (sndᵉ (ext ₑ2 (ε ₑ2) (fstᵉ (N₁.O ₑ3)))) σ₁)
      (Ca₂ Cb₂ Cc₂ : LvlR.CS' (sndᵉ (ext ₑ2 (ε ₑ2) (fstᵉ (N₂.O ₑ3)))) σ₂)
      (La₁ : LvlR.CL (sndᵉ (ext ₑ3 (ε ₑ3) (N₁.O ₑ3))) σ₁ Ca₁) (Lb₁ : LvlR.CL (sndᵉ (ext ₑ3 (ε ₑ3) (N₁.O ₑ3))) σ₁ Cb₁)
      (Lc₁ : LvlR.CL (sndᵉ (ext ₑ3 (ε ₑ3) (N₁.O ₑ3))) σ₁ Cc₁)
      (La₂ : LvlR.CL (sndᵉ (ext ₑ3 (ε ₑ3) (N₂.O ₑ3))) σ₂ Ca₂) (Lb₂ : LvlR.CL (sndᵉ (ext ₑ3 (ε ₑ3) (N₂.O ₑ3))) σ₂ Cb₂)
      (Lc₂ : LvlR.CL (sndᵉ (ext ₑ3 (ε ₑ3) (N₂.O ₑ3))) σ₂ Cc₂)
      (R₂₃₁ : DSk ₑ2 (prod ₑ2 (ext ₑ2 (ε ₑ2) (fstᵉ (N₁.O ₑ3))) (ext ₑ2 (ε ₑ2) (fstᵉ (N₁.O ₑ3)))) (fstᵉ (T₁.H ₑ3)) σ₁ (Cb₁ , Cc₁))
      (R₁₂₁ : DSk ₑ2 (prod ₑ2 (ext ₑ2 (ε ₑ2) (fstᵉ (N₁.O ₑ3))) (ext ₑ2 (ε ₑ2) (fstᵉ (N₁.O ₑ3)))) (fstᵉ (T₁.H ₑ3)) σ₁ (Ca₁ , Cb₁))
      (R₂₃₂ : DSk ₑ2 (prod ₑ2 (ext ₑ2 (ε ₑ2) (fstᵉ (N₂.O ₑ3))) (ext ₑ2 (ε ₑ2) (fstᵉ (N₂.O ₑ3)))) (fstᵉ (T₂.H ₑ3)) σ₂ (Cb₂ , Cc₂))
      (R₁₂₂ : DSk ₑ2 (prod ₑ2 (ext ₑ2 (ε ₑ2) (fstᵉ (N₂.O ₑ3))) (ext ₑ2 (ε ₑ2) (fstᵉ (N₂.O ₑ3)))) (fstᵉ (T₂.H ₑ3)) σ₂ (Ca₂ , Cb₂))
      (u₁ : sndᵉ (T₁.H ₑ3) σ₁ (Cb₁ , Cc₁) (Lb₁ , Lc₁) R₂₃₁) (w₁ : sndᵉ (T₁.H ₑ3) σ₁ (Ca₁ , Cb₁) (La₁ , Lb₁) R₁₂₁)
      (u₂ : sndᵉ (T₂.H ₑ3) σ₂ (Cb₂ , Cc₂) (Lb₂ , Lc₂) R₂₃₂) (w₂ : sndᵉ (T₂.H ₑ3) σ₂ (Ca₂ , Cb₂) (La₂ , Lb₂) R₁₂₂)
    → DCoX ₑ2 {Γ = ε ₑ2} {ε ₑ2} {fstᵉ (N₂.O ₑ3)} {fstᵉ (N₁.O ₑ3)} {ₑ2} {σ₂} {σ₁} {fst Ca₂} {fst Ca₁} (snd Ca₂) (snd Ca₁)
    → DCoX ₑ2 {Γ = ε ₑ2} {ε ₑ2} {fstᵉ (N₂.O ₑ3)} {fstᵉ (N₁.O ₑ3)} {ₑ2} {σ₂} {σ₁} {fst Cb₂} {fst Cb₁} (snd Cb₂) (snd Cb₁)
    → DCoX ₑ2 {Γ = ε ₑ2} {ε ₑ2} {fstᵉ (N₂.O ₑ3)} {fstᵉ (N₁.O ₑ3)} {ₑ2} {σ₂} {σ₁} {fst Cc₂} {fst Cc₁} (snd Cc₂) (snd Cc₁)
    → CoeOf (snd La₂) (snd La₁) → CoeOf (snd Lb₂) (snd Lb₁) → CoeOf (snd Lc₂) (snd Lc₁)
    → DCoX ₑ2 {Γ = prod ₑ2 (ext ₑ2 (ε ₑ2) (fstᵉ (N₂.O ₑ3))) (ext ₑ2 (ε ₑ2) (fstᵉ (N₂.O ₑ3)))}
              {prod ₑ2 (ext ₑ2 (ε ₑ2) (fstᵉ (N₁.O ₑ3))) (ext ₑ2 (ε ₑ2) (fstᵉ (N₁.O ₑ3)))}
              {fstᵉ (T₂.H ₑ3)} {fstᵉ (T₁.H ₑ3)} {ₑ2} {σ₂} {σ₁} {Cb₂ , Cc₂} {Cb₁ , Cc₁} R₂₃₂ R₂₃₁
    → DCoX ₑ2 {Γ = prod ₑ2 (ext ₑ2 (ε ₑ2) (fstᵉ (N₂.O ₑ3))) (ext ₑ2 (ε ₑ2) (fstᵉ (N₂.O ₑ3)))}
              {prod ₑ2 (ext ₑ2 (ε ₑ2) (fstᵉ (N₁.O ₑ3))) (ext ₑ2 (ε ₑ2) (fstᵉ (N₁.O ₑ3)))}
              {fstᵉ (T₂.H ₑ3)} {fstᵉ (T₁.H ₑ3)} {ₑ2} {σ₂} {σ₁} {Ca₂ , Cb₂} {Ca₁ , Cb₁} R₁₂₂ R₁₂₁
    → CoeOf u₂ u₁ → CoeOf w₂ w₁
    → CoeOf (C3.lcomp2 X₂ g₂ gc₂ Hv₂ mv₂ S₂ Sm₂ cmp₂ Tl₂ Tlm₂ Hi₂ σ₂ Ca₂ Cb₂ Cc₂ La₂ Lb₂ Lc₂ R₂₃₂ R₁₂₂ u₂ w₂)
            (C3.lcomp2 X₁ g₁ gc₁ Hv₁ mv₁ S₁ Sm₁ cmp₁ Tl₁ Tlm₁ Hi₁ σ₁ Ca₁ Cb₁ Cc₁ La₁ Lb₁ Lc₁ R₂₃₁ R₁₂₁ u₁ w₁)
  lcomp2-rel σ₁ σ₂ hT Ca₁ Cb₁ Cc₁ Ca₂ Cb₂ Cc₂ La₁ Lb₁ Lc₁ La₂ Lb₂ Lc₂ R₂₃₁ R₁₂₁ R₂₃₂ R₁₂₂ u₁ w₁ u₂ w₂
             hA hB hC ha hb hc hs ht hu hw =
    c-∘ (c-triCoe _ _ _ _ _)
   (c-∘ (compT-c hT
          (sndᵉ (fstᵉ hA) v0) (sndᵉ (fstᵉ hA) v1) (sndᵉ (fstᵉ hA) v2)
          (sndᵉ (fstᵉ hB) v0) (sndᵉ (fstᵉ hB) v1) (sndᵉ (fstᵉ hB) v2)
          (sndᵉ (fstᵉ hC) v0) (sndᵉ (fstᵉ hC) v1) (sndᵉ (fstᵉ hC) v2)
          (trp-c X₁ X₂ _ _ _ _ _ _ _ _ _ _ _ _ (sndᵉ hA e01))
          (trp-c X₁ X₂ _ _ _ _ _ _ _ _ _ _ _ _ (sndᵉ hA e12))
          (trpc-c X₁ X₂ (cmp₁ σ₁) (cmp₂ σ₂) _ _ (trp-c X₁ X₂ _ _ _ _ _ _ _ _ _ _ _ _ (sndᵉ hA e02)))
          ha
          (trp-c X₁ X₂ _ _ _ _ _ _ _ _ _ _ _ _ (sndᵉ hB e01))
          (trp-c X₁ X₂ _ _ _ _ _ _ _ _ _ _ _ _ (sndᵉ hB e12))
          (trpc-c X₁ X₂ (cmp₁ σ₁) (cmp₂ σ₂) _ _ (trp-c X₁ X₂ _ _ _ _ _ _ _ _ _ _ _ _ (sndᵉ hB e02)))
          hb
          (trp-c X₁ X₂ _ _ _ _ _ _ _ _ _ _ _ _ (sndᵉ hC e01))
          (trp-c X₁ X₂ _ _ _ _ _ _ _ _ _ _ _ _ (sndᵉ hC e12))
          (trpc-c X₁ X₂ (cmp₁ σ₁) (cmp₂ σ₂) _ _ (trp-c X₁ X₂ _ _ _ _ _ _ _ _ _ _ _ _ (sndᵉ hC e02)))
          hc
          (sndᵉ (fstᵉ hs) v0) (sndᵉ (fstᵉ hs) v1) (sndᵉ (fstᵉ hs) v2)
          (sndᵉ (fstᵉ ht) v0) (sndᵉ (fstᵉ ht) v1) (sndᵉ (fstᵉ ht) v2)
          (c-∘ (coeE-co X₂ Hv₂ mv₂ (fst (fst (snd R₂₃₂)))) (c-∘ (sndᵉ hs e01) (c-inv (coeE-co X₁ Hv₁ mv₁ (fst (fst (snd R₂₃₁)))))))
          (c-∘ (coeE-co X₂ Hv₂ mv₂ (fst (fst (snd (snd R₂₃₂))))) (c-∘ (sndᵉ hs e12) (c-inv (coeE-co X₁ Hv₁ mv₁ (fst (fst (snd (snd R₂₃₁))))))))
          (c-∘ (coeC-co X₂ Hv₂ mv₂ _) (c-∘ (coeE-co X₂ Hv₂ mv₂ (fst (snd (fst (snd R₂₃₂)))))
            (c-∘ (sndᵉ hs e02) (c-inv (c-∘ (coeC-co X₁ Hv₁ mv₁ _) (coeE-co X₁ Hv₁ mv₁ (fst (snd (fst (snd R₂₃₁))))))))))
          (c-∘ (coeE-co X₂ Hv₂ mv₂ (fst (fst (snd R₁₂₂)))) (c-∘ (sndᵉ ht e01) (c-inv (coeE-co X₁ Hv₁ mv₁ (fst (fst (snd R₁₂₁)))))))
          (c-∘ (coeE-co X₂ Hv₂ mv₂ (fst (fst (snd (snd R₁₂₂))))) (c-∘ (sndᵉ ht e12) (c-inv (coeE-co X₁ Hv₁ mv₁ (fst (fst (snd (snd R₁₂₁))))))))
          (c-∘ (coeC-co X₂ Hv₂ mv₂ _) (c-∘ (coeE-co X₂ Hv₂ mv₂ (fst (snd (fst (snd R₁₂₂)))))
            (c-∘ (sndᵉ ht e02) (c-inv (c-∘ (coeC-co X₁ Hv₁ mv₁ _) (coeE-co X₁ Hv₁ mv₁ (fst (snd (fst (snd R₁₂₁))))))))))
          hu hw)
        (c-inv (c-triCoe _ _ _ _ _)))
