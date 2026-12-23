{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- At a triangle, an arrow's last edge and its filler are together unique
-- given the other two edges, if the given ternary relation has this
-- property.
--
-- Step05 uses this to determine an arrow over a triangle by its first
-- letter.
--
-- Hypotheses, besides Letters.Edges's FunS (every edge relation is a graph):
--   TriFun Tl     at every 2-face σ, over σ's own package (Letters.Base's
--                 Sσ, S₁₃, Tl σ): for all a, b, u₀, u₁, u₂, s₁₂ and s₁₃,
--                   Σ s₂₃. Tl σ a b u₀ u₁ u₂ s₁₂ s₂₃ s₁₃
--                 is contractible.
--
-- At a 2-face ρ over any closure c and lower part q₁, the triangle label
-- L2 is HomT's homT at the moved edge letters h01f, h12f, h02f (coeE,
-- coeC of the raw edge labels; on the nose), so
--   trifun        Σ over the raw 12-edge label of L2 is contractible:
--                 h12f is an equivalence (Nerve.FaceLemmas.PkgE), then
--                 TriF.funT (J on the object paths; homT at refl is Tl).
------------------------------------------------------------------------

module Cayley.Comparison.Model.Letters.Uniqueness.Step01 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; suc ; _≡ᶠ_ ; symᶠ ; Thᵉ ; done ; keep ; skip ; _⊙ᵉ_ ; ⊙ᵉ-assoc)
open import Cayley.Comparison.Model.OuterTransport using (symᵉ ; trᵉ)
open import Cayley.Comparison.Model.OuterSigma using (sndᵉ)
open import Cayley.Comparison.Model.Contexts
open import Cayley.Comparison.Model.Uniqueness.Statement using (ν₀)
open import Cayley.Comparison.Model.Nerve.Base using (ν₁' ; trG-cst ; module Mv)
open import Cayley.Comparison.Model.Nerve.Coercions using (module Pkg ; trG-H)
open import Cayley.Comparison.Model.Letters.Base
open import Cayley.Comparison.Model.Letters.Edges using (module E)
open import Cayley.Comparison.Model.Nerve.FaceLemmas

kS : Thᵉ ₑ1 ₑ2
kS = keep (skip done)

module F2 {d : ℕᵉ} (X : Thᵉ ₑ1 (suc d) → Set)
          (g : {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (v : Thᵉ ₑ1 (suc m)) → X (σ ⊙ᵉ ν₀ m) → X (σ ⊙ᵉ v))
          (gc : {m l : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (τ : Thᵉ (suc l) (suc m)) (v : Thᵉ ₑ1 (suc l))
                (x : X (σ ⊙ᵉ ν₀ m))
              → trᵉ X (symᵉ (⊙ᵉ-assoc σ τ v)) (g σ (τ ⊙ᵉ v) x)
                ≡ᶠ g (σ ⊙ᵉ τ) v (trᵉ X (symᵉ (⊙ᵉ-assoc σ τ (ν₀ l))) (g σ (τ ⊙ᵉ ν₀ l) x)))
          (Hv : (v : Thᵉ ₑ1 (suc d)) → X v → X v → Set)
          (mv : (v : Thᵉ ₑ1 (suc d)) (a b c : X v) → Hv v b c → Hv v a b → Hv v a c)
          (S : (σ : Thᵉ ₑ2 (suc d)) → Pkg.Rel X Hv mv (σ ⊙ᵉ ν₀ ₑ1) (σ ⊙ᵉ ν₁') (g σ ν₁'))
          (Sm : (σ : Thᵉ ₑ2 (suc d)) → Pkg.Clo X Hv mv (σ ⊙ᵉ ν₀ ₑ1) (σ ⊙ᵉ ν₁') (g σ ν₁') (S σ))
          (cmp : Mv.CmpTy X g) where

  open Lt X g gc Hv mv S Sm cmp
  open E X g gc Hv mv S Sm cmp using (FunS)
  module PE = PkgE X Hv mv

  module _ where
    open Lt1

    -- TriFun, over each 2-face's own package.
    TriFun : TlTy → SSet
    TriFun Tl = (σ : Thᵉ ₑ3 (suc d)) (a b : X (σ ⊙ᵉ (e01 ⊙ᵉ ν₀ ₑ1)))
                (u₀ : Hv (σ ⊙ᵉ (e01 ⊙ᵉ ν₀ ₑ1)) a b) (u₁ : Hv (σ ⊙ᵉ (e01 ⊙ᵉ ν₁')) (ισ σ e01 a) (ισ σ e01 b))
                (u₂ : Hv (σ ⊙ᵉ (e12 ⊙ᵉ ν₁')) (ι₁₃ σ a) (ι₁₃ σ b))
                (s₁₂ : Sσ σ e01 a b u₀ u₁) (s₁₃ : S₁₃ σ a b u₀ u₂)
              → isContr (Σ (Sσ σ e12 (ισ σ e01 a) (ισ σ e01 b) u₁ u₂) (λ s₂₃ → Tl σ a b u₀ u₁ u₂ s₁₂ s₂₃ s₁₃))

    module _ (Tl : TlTy) (Tlm : TlmTyσ Tl) (Hi : HiTy) (funS : FunS) (triF : TriFun Tl) where
      open Lt2 Tl Tlm Hi

      module TFm (ρ : Thᵉ ₑ3 (suc d)) =
        TriF (ισ ρ e01) (ισ ρ e12) (Hv _) (Hv _) (Hv _) (mv _) (mv _) (mv _)
             (Sσ ρ e01) (Smσ ρ e01) (Sσ ρ e12) (Smσ ρ e12) (S₁₃ ρ) (Sm₁₃ ρ) (Tl ρ) (Tlm ρ)

      ----------------------------------------------------------------
      -- At a 2-face ρ over a closure c and a lower part q₁: the raw edge
      -- labels, moved to ρ's package (as in L2).

      module At (ρ : Thᵉ ₑ3 (suc d)) (c : CS ₑ2 (ℍ ₑ2) ρ) (l : LvlR.CL (sndᵉ (ℍ ₑ3)) ρ c)
                (q₁ : DSk ₑ1 (ℍ ₑ1) H1 ρ (LvlR.dec (sndᵉ (ℍ ₑ2)) ρ c)) where

        sa = fst (fst c)
        qa = snd (fst c)
        sb = fst (snd c)
        qb = snd (snd c)
        u₀ = fst (snd q₁)
        u₁ = fst (snd (snd q₁))
        u₂ = fst (snd (snd (snd q₁)))

        Raw : Thᵉ ₑ2 ₑ3 → Set
        Raw e = L1 (ρ ⊙ᵉ e) (res ₑ1 (ℍ ₑ1) ρ e (LvlR.dec (sndᵉ (ℍ ₑ2)) ρ c)) (LvlR.lab (sndᵉ (ℍ ₑ2)) ρ c e)
                   (dres ₑ1 (ℍ ₑ1) H1 ρ e (LvlR.dec (sndᵉ (ℍ ₑ2)) ρ c) q₁)

        h01f : Raw e01 → HT.N₁₂.homN ρ (P01 ρ sa qa) (P01 ρ sb qb) u₀ u₁
        h01f r = P.coeE (a₀ ρ e01) (a₁ ρ e01) (g (ρ ⊙ᵉ e01) ν₁') (S (ρ ⊙ᵉ e01)) (Sm (ρ ⊙ᵉ e01))
                        (symᶠ (trG-cst X _ _ _ _ _)) (symᶠ (trG-cst X _ _ _ _ _)) (symᶠ (trG-cst X _ _ _ _ _)) (symᶠ (trG-cst X _ _ _ _ _))
                        _ _ (symᶠ (trG-H X Hv mv _ _ _ _ _ _ _)) (symᶠ (trG-H X Hv mv _ _ _ _ _ _ _)) r

        h12f : Raw e12 → HT.N₂₃.homN ρ (P12 ρ sa qa) (P12 ρ sb qb) u₁ u₂
        h12f r = P.coeE (a₀ ρ e12) (a₁ ρ e12) (g (ρ ⊙ᵉ e12) ν₁') (S (ρ ⊙ᵉ e12)) (Sm (ρ ⊙ᵉ e12))
                        (symᶠ (trG-cst X _ _ _ _ _)) (symᶠ (trG-cst X _ _ _ _ _)) (symᶠ (trG-cst X _ _ _ _ _)) (symᶠ (trG-cst X _ _ _ _ _))
                        _ _ (symᶠ (trG-H X Hv mv _ _ _ _ _ _ _)) (symᶠ (trG-H X Hv mv _ _ _ _ _ _ _)) r

        h02f : Raw e02 → HT.N₁₃.homN ρ (P02 ρ sa qa) (P02 ρ sb qb) u₀ u₂
        h02f r = P.coeC (cmp ρ) (Sσ ρ e02) (Smσ ρ e02) _ _
                   (P.coeE (a₀ ρ e02) (a₁ ρ e02) (g (ρ ⊙ᵉ e02) ν₁') (S (ρ ⊙ᵉ e02)) (Sm (ρ ⊙ᵉ e02))
                           (symᶠ (trG-cst X _ _ _ _ _)) (symᶠ (trG-cst X _ _ _ _ _)) (symᶠ (trG-cst X _ _ _ _ _)) (symᶠ (trG-cst X _ _ _ _ _))
                           _ _ (symᶠ (trG-H X Hv mv _ _ _ _ _ _ _)) (symᶠ (trG-H X Hv mv _ _ _ _ _ _ _)) r)

        h12f-equiv : isEquiv h12f
        h12f-equiv = PE.coeE-equiv (a₀ ρ e12) (a₁ ρ e12) (g (ρ ⊙ᵉ e12) ν₁') (S (ρ ⊙ᵉ e12)) (Sm (ρ ⊙ᵉ e12)) _ _ _ _ _ _ _ _

        -- L2 with the moved 12-edge letter as a variable.
        Lh : Raw e01 → Raw e02 → HT.N₂₃.homN ρ (P12 ρ sa qa) (P12 ρ sb qb) u₁ u₂ → Set
        Lh r01 r02 h = HT.homT ρ (P01 ρ sa qa) (P12 ρ sa qa) (P02 ρ sa qa) (conv ρ sa qa (snd (fst l)))
                                 (P01 ρ sb qb) (P12 ρ sb qb) (P02 ρ sb qb) (conv ρ sb qb (snd (snd l)))
                                 u₀ u₁ u₂ (h01f r01) h (h02f r02)

        -- TriFun for the triangle label: the 12-edge with the filler.
        trifun : (r01 : Raw e01) (r02 : Raw e02) → isContr (Σ (HT.N₂₃.homN ρ (P12 ρ sa qa) (P12 ρ sb qb) u₁ u₂) (Lh r01 r02))
        trifun r01 r02 = TFm.funT ρ (triF ρ) _ _ _ _ _ _ _ _ _ _ _ _ _
