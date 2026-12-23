{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- The labels of two arrow types agree at related points if their data do, at
-- vertices, edges, and triangles.
--
-- Over two arbitrary instances of Letters.Base.Lt (with Lt2's Tl, Tlm,
-- Hi), at arities d₁ and d₂, and any 2-faces σ₁, σ₂ (or edges, vertices):
--
--   PkV₁, PkE₁, PkT₁   the raw data of side 1 at a face, packed as
--                      FaceRestriction.Step01's PkV, PkN, PkT (likewise side
--                      2);
--   HLab0-rel          Hv at related objects (hv-c);
--   HLab1-rel          NatI's homN (L1) at related closures: the objects
--                      from the closures' O-skeleta (DCoX), the object
--                      paths from the context labels, the letters from
--                      the H-skeleta (homN-c);
--   HLab2-rel          HomT's homT (L2): the six objects and the edge
--                      paths P01, P12, P02 from the O-skeleta (trp-c,
--                      trpc-c, as FaceRestriction.Step07.NP.Lab2-rel), the
--                      TriO labels from the context labels, the letters and
--                      the edge relations from the H-skeleta
--                      (coeE-co, coeC-co), then homT-c.
-- Nothing is unfolded: every argument is a coercion of the other side's.
------------------------------------------------------------------------

module Cayley.Comparison.Model.FaceRestriction.Step08 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; suc ; _≡ᶠ_ ; Thᵉ ; done ; keep ; skip ; _⊙ᵉ_ ; ⊙ᵉ-assoc)
open import Cayley.Comparison.Model.OuterTransport using (symᵉ ; trᵉ)
open import Cayley.Comparison.Model.OuterSigma using (fstᵉ ; sndᵉ)
open import Cayley.Comparison.Model.Contexts using (CS ; DSk ; LvlR)
open import Cayley.Comparison.Model.Terms using (ε)
open import Cayley.Comparison.Model.Reindexing using (CoeOf ; c-∘ ; c-inv)
open import Cayley.Comparison.Model.Uniqueness.Statement using (ν₀)
open import Cayley.Comparison.Model.Nerve.Base using (ν₁' ; module Nerve ; module Mv)
open import Cayley.Comparison.Model.Nerve.Coercions using (module Pkg)
open import Cayley.Comparison.Model.Letters.Base using (ₑ1 ; ₑ2 ; ₑ3 ; e01 ; e12 ; e02 ; module Lt)
open import Cayley.Comparison.Model.FaceRestriction.Step05 using (DCoX)
open import Cayley.Comparison.Model.FaceRestriction.Step07 using (trp-c ; trpc-c)
open import Cayley.Comparison.Model.FaceRestriction.Step01

private
  v0 v1 v2 : Thᵉ ₑ1 ₑ3
  v0 = keep (skip (skip done))
  v1 = skip (keep (skip done))
  v2 = skip (skip (keep done))

  w₀ w₁ : Thᵉ ₑ1 ₑ2
  w₀ = keep (skip done)
  w₁ = skip (keep done)

module HP {d₁ d₂ : ℕᵉ}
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

  module L₁ = Lt X₁ g₁ gc₁ Hv₁ mv₁ S₁ Sm₁ cmp₁
  module L₂ = Lt X₂ g₂ gc₂ Hv₂ mv₂ S₂ Sm₂ cmp₂
  module T₁ = L₁.Lt1.Lt2 Tl₁ Tlm₁ Hi₁
  module T₂ = L₂.Lt1.Lt2 Tl₂ Tlm₂ Hi₂
  module N₁ = Nerve X₁ g₁ gc₁ cmp₁
  module N₂ = Nerve X₂ g₂ gc₂ cmp₂

  ----------------------------------------------------------------------
  -- Packed raw data.

  PkV₁ : Thᵉ ₑ1 (suc d₁) → PkV
  PkV₁ σ = X₁ σ , Hv₁ σ

  PkV₂ : Thᵉ ₑ1 (suc d₂) → PkV
  PkV₂ σ = X₂ σ , Hv₂ σ

  PkE₁ : Thᵉ ₑ2 (suc d₁) → PkN
  PkE₁ σ = X₁ (σ ⊙ᵉ ν₀ ₑ1) , (X₁ (σ ⊙ᵉ ν₁') , (g₁ σ ν₁' , (Hv₁ (σ ⊙ᵉ ν₀ ₑ1) , (Hv₁ (σ ⊙ᵉ ν₁') ,
           (mv₁ (σ ⊙ᵉ ν₀ ₑ1) , (mv₁ (σ ⊙ᵉ ν₁') , (S₁ σ , Sm₁ σ)))))))

  PkE₂ : Thᵉ ₑ2 (suc d₂) → PkN
  PkE₂ σ = X₂ (σ ⊙ᵉ ν₀ ₑ1) , (X₂ (σ ⊙ᵉ ν₁') , (g₂ σ ν₁' , (Hv₂ (σ ⊙ᵉ ν₀ ₑ1) , (Hv₂ (σ ⊙ᵉ ν₁') ,
           (mv₂ (σ ⊙ᵉ ν₀ ₑ1) , (mv₂ (σ ⊙ᵉ ν₁') , (S₂ σ , Sm₂ σ)))))))

  PkT₁ : Thᵉ ₑ3 (suc d₁) → PkT
  PkT₁ σ = X₁ (σ ⊙ᵉ (e01 ⊙ᵉ ν₀ ₑ1)) , (X₁ (σ ⊙ᵉ (e01 ⊙ᵉ ν₁')) , (X₁ (σ ⊙ᵉ (e12 ⊙ᵉ ν₁')) ,
           (L₁.ισ σ e01 , (L₁.ισ σ e12 ,
           (Hv₁ (σ ⊙ᵉ (e01 ⊙ᵉ ν₀ ₑ1)) , (Hv₁ (σ ⊙ᵉ (e01 ⊙ᵉ ν₁')) , (Hv₁ (σ ⊙ᵉ (e12 ⊙ᵉ ν₁')) ,
           (mv₁ (σ ⊙ᵉ (e01 ⊙ᵉ ν₀ ₑ1)) , (mv₁ (σ ⊙ᵉ (e01 ⊙ᵉ ν₁')) , (mv₁ (σ ⊙ᵉ (e12 ⊙ᵉ ν₁')) ,
           (L₁.Sσ σ e01 , (L₁.Smσ σ e01 , (L₁.Sσ σ e12 , (L₁.Smσ σ e12 , (L₁.Lt1.S₁₃ σ , (L₁.Lt1.Sm₁₃ σ ,
           (Tl₁ σ , Tlm₁ σ)))))))))))))))))

  PkT₂ : Thᵉ ₑ3 (suc d₂) → PkT
  PkT₂ σ = X₂ (σ ⊙ᵉ (e01 ⊙ᵉ ν₀ ₑ1)) , (X₂ (σ ⊙ᵉ (e01 ⊙ᵉ ν₁')) , (X₂ (σ ⊙ᵉ (e12 ⊙ᵉ ν₁')) ,
           (L₂.ισ σ e01 , (L₂.ισ σ e12 ,
           (Hv₂ (σ ⊙ᵉ (e01 ⊙ᵉ ν₀ ₑ1)) , (Hv₂ (σ ⊙ᵉ (e01 ⊙ᵉ ν₁')) , (Hv₂ (σ ⊙ᵉ (e12 ⊙ᵉ ν₁')) ,
           (mv₂ (σ ⊙ᵉ (e01 ⊙ᵉ ν₀ ₑ1)) , (mv₂ (σ ⊙ᵉ (e01 ⊙ᵉ ν₁')) , (mv₂ (σ ⊙ᵉ (e12 ⊙ᵉ ν₁')) ,
           (L₂.Sσ σ e01 , (L₂.Smσ σ e01 , (L₂.Sσ σ e12 , (L₂.Smσ σ e12 , (L₂.Lt1.S₁₃ σ , (L₂.Lt1.Sm₁₃ σ ,
           (Tl₂ σ , Tlm₂ σ)))))))))))))))))

  ----------------------------------------------------------------------
  -- Levels 0 and 1.

  HLab0-rel : (σ₁ : Thᵉ ₑ1 (suc d₁)) (σ₂ : Thᵉ ₑ1 (suc d₂))
              (l₁ : LvlR.CL (sndᵉ (L₁.ℍ ₑ1)) σ₁ tt) (l₂ : LvlR.CL (sndᵉ (L₂.ℍ ₑ1)) σ₂ tt)
            → PkV₁ σ₁ ≡ᶠ PkV₂ σ₂
            → CoeOf (snd (fst l₂)) (snd (fst l₁)) → CoeOf (snd (snd l₂)) (snd (snd l₁))
            → L₁.L0 σ₁ tt l₁ tt ≡ᶠ L₂.L0 σ₂ tt l₂ tt
  HLab0-rel σ₁ σ₂ l₁ l₂ hV ha hb = hv-c hV ha hb

  HLab1-rel : (σ₁ : Thᵉ ₑ2 (suc d₁)) (σ₂ : Thᵉ ₑ2 (suc d₂))
              (c₁ : CS ₑ1 (L₁.ℍ ₑ1) σ₁) (c₂ : CS ₑ1 (L₂.ℍ ₑ1) σ₂)
              (l₁ : LvlR.CL (sndᵉ (L₁.ℍ ₑ2)) σ₁ c₁) (l₂ : LvlR.CL (sndᵉ (L₂.ℍ ₑ2)) σ₂ c₂)
              (r₁ : DSk ₑ1 (L₁.ℍ ₑ1) L₁.H1 σ₁ c₁) (r₂ : DSk ₑ1 (L₂.ℍ ₑ1) L₂.H1 σ₂ c₂)
            → PkE₁ σ₁ ≡ᶠ PkE₂ σ₂
            → DCoX ₑ1 {Γ = ε ₑ1} {ε ₑ1} {N₂.O ₑ1} {N₁.O ₑ1} {ₑ1} {σ₂} {σ₁} {fst (fst c₂)} {fst (fst c₁)}
                   (snd (fst c₂)) (snd (fst c₁))
            → DCoX ₑ1 {Γ = ε ₑ1} {ε ₑ1} {N₂.O ₑ1} {N₁.O ₑ1} {ₑ1} {σ₂} {σ₁} {fst (snd c₂)} {fst (snd c₁)}
                   (snd (snd c₂)) (snd (snd c₁))
            → CoeOf (snd (fst l₂)) (snd (fst l₁)) → CoeOf (snd (snd l₂)) (snd (snd l₁))
            → DCoX ₑ1 {Γ = L₂.ℍ ₑ1} {L₁.ℍ ₑ1} {L₂.H1} {L₁.H1} {ₑ1} {σ₂} {σ₁} {c₂} {c₁} r₂ r₁
            → L₁.L1 σ₁ c₁ l₁ r₁ ≡ᶠ L₂.L1 σ₂ c₂ l₂ r₂
  HLab1-rel σ₁ σ₂ c₁ c₂ l₁ l₂ r₁ r₂ hE hA hB ha hb hr =
    homN-c hE (sndᵉ hA w₀) (sndᵉ hB w₀) (sndᵉ hA w₁) (sndᵉ hB w₁) ha hb (sndᵉ hr w₀) (sndᵉ hr w₁)

  ----------------------------------------------------------------------
  -- Level 2.

  HLab2-rel : (σ₁ : Thᵉ ₑ3 (suc d₁)) (σ₂ : Thᵉ ₑ3 (suc d₂))
              (c₁ : CS ₑ2 (L₁.ℍ ₑ2) σ₁) (c₂ : CS ₑ2 (L₂.ℍ ₑ2) σ₂)
              (l₁ : LvlR.CL (sndᵉ (L₁.ℍ ₑ3)) σ₁ c₁) (l₂ : LvlR.CL (sndᵉ (L₂.ℍ ₑ3)) σ₂ c₂)
              (r₁ : DSk ₑ2 (L₁.ℍ ₑ2) L₁.H2 σ₁ c₁) (r₂ : DSk ₑ2 (L₂.ℍ ₑ2) L₂.H2 σ₂ c₂)
            → PkT₁ σ₁ ≡ᶠ PkT₂ σ₂
            → DCoX ₑ2 {Γ = ε ₑ2} {ε ₑ2} {N₂.O ₑ2} {N₁.O ₑ2} {ₑ2} {σ₂} {σ₁} {fst (fst c₂)} {fst (fst c₁)}
                   (snd (fst c₂)) (snd (fst c₁))
            → DCoX ₑ2 {Γ = ε ₑ2} {ε ₑ2} {N₂.O ₑ2} {N₁.O ₑ2} {ₑ2} {σ₂} {σ₁} {fst (snd c₂)} {fst (snd c₁)}
                   (snd (snd c₂)) (snd (snd c₁))
            → CoeOf (snd (fst l₂)) (snd (fst l₁)) → CoeOf (snd (snd l₂)) (snd (snd l₁))
            → DCoX ₑ2 {Γ = L₂.ℍ ₑ2} {L₁.ℍ ₑ2} {L₂.H2} {L₁.H2} {ₑ2} {σ₂} {σ₁} {c₂} {c₁} r₂ r₁
            → T₁.L2 σ₁ c₁ l₁ r₁ ≡ᶠ T₂.L2 σ₂ c₂ l₂ r₂
  HLab2-rel σ₁ σ₂ c₁ c₂ l₁ l₂ r₁ r₂ hT hA hB ha hb hr =
    homT-c hT
      (sndᵉ (fstᵉ hA) v0) (sndᵉ (fstᵉ hB) v0) (sndᵉ (fstᵉ hA) v1) (sndᵉ (fstᵉ hB) v1)
      (sndᵉ (fstᵉ hA) v2) (sndᵉ (fstᵉ hB) v2)
      (trp-c X₁ X₂ _ _ _ _ _ _ _ _ _ _ _ _ (sndᵉ hA e01))
      (trp-c X₁ X₂ _ _ _ _ _ _ _ _ _ _ _ _ (sndᵉ hA e12))
      (trpc-c X₁ X₂ (cmp₁ σ₁) (cmp₂ σ₂) _ _ (trp-c X₁ X₂ _ _ _ _ _ _ _ _ _ _ _ _ (sndᵉ hA e02)))
      ha
      (trp-c X₁ X₂ _ _ _ _ _ _ _ _ _ _ _ _ (sndᵉ hB e01))
      (trp-c X₁ X₂ _ _ _ _ _ _ _ _ _ _ _ _ (sndᵉ hB e12))
      (trpc-c X₁ X₂ (cmp₁ σ₁) (cmp₂ σ₂) _ _ (trp-c X₁ X₂ _ _ _ _ _ _ _ _ _ _ _ _ (sndᵉ hB e02)))
      hb
      (sndᵉ (fstᵉ hr) v0) (sndᵉ (fstᵉ hr) v1) (sndᵉ (fstᵉ hr) v2)
      (c-∘ (coeE-co X₂ Hv₂ mv₂ (fst (fst (snd r₂)))) (c-∘ (sndᵉ hr e01) (c-inv (coeE-co X₁ Hv₁ mv₁ (fst (fst (snd r₁)))))))
      (c-∘ (coeE-co X₂ Hv₂ mv₂ (fst (fst (snd (snd r₂))))) (c-∘ (sndᵉ hr e12) (c-inv (coeE-co X₁ Hv₁ mv₁ (fst (fst (snd (snd r₁))))))))
      (c-∘ (coeC-co X₂ Hv₂ mv₂ _) (c-∘ (coeE-co X₂ Hv₂ mv₂ (fst (snd (fst (snd r₂)))))
        (c-∘ (sndᵉ hr e02) (c-inv (c-∘ (coeC-co X₁ Hv₁ mv₁ _) (coeE-co X₁ Hv₁ mv₁ (fst (snd (fst (snd r₁))))))))))
