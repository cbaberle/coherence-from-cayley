{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- An arrow over a triangle, with its boundary, is determined by its letter
-- at the first vertex, if the given relations at edges and triangles are
-- functional.
--
-- Edges are Letters.Edges.first-equiv, and faces of dimension at least 3 are
-- treated in Graphs.Step04, for labels in fibre form.
--
--   TriSecΣ   the (boundary, label) data of a triangle as a Σ-type, and its
--             projection to the first letter;
--   FTy       the type of label data above dimension 2, given at canonical
--             object closures (Letters.Base.jext extends them by J);
--   fc0T      FC0Σ (Uniqueness.Step04) of H at a 2-face: (u₁, e₀₁) and
--             (u₂, e₀₂) are unique by FunS, and (e₁₂, t) by TriFun
--             (Uniqueness.Step01.At.trifun).
------------------------------------------------------------------------

module Cayley.Comparison.Model.Letters.Uniqueness.Step05 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; _≡ᶠ_ ; Thᵉ ; _⊙ᵉ_ ; ⊙ᵉ-assoc)
open import Cayley.Comparison.Model.OuterTransport using (symᵉ ; trᵉ)
open import Cayley.Comparison.Model.OuterSigma using (ttᵉ ; sndᵉ)
open import Cayley.Comparison.Model.Contexts
open import Cayley.Comparison.Model.Uniqueness.Statement using (ν₀)
open import Cayley.Comparison.Model.Uniqueness.Step02 using (equiv-∘)
open import Cayley.Comparison.Model.Uniqueness.Step05 using (dlab-equiv)
open import Cayley.Foundations.Equivalences using (Σ-contr-fib)
open import Cayley.Comparison.Model.Nerve.Base using (ν₁' ; module Nerve ; module Mv)
open import Cayley.Comparison.Model.Nerve.Coercions using (module Pkg)
open import Cayley.Comparison.Model.Letters.Base
open import Cayley.Comparison.Model.Letters.Edges using (module E)
open import Cayley.Comparison.Model.Nerve.FaceLemmas using (Σ-contr-pre ; module TriSec)
open import Cayley.Comparison.Model.Letters.Uniqueness.Step01 using (kS ; module F2)
open import Cayley.Comparison.Model.Letters.Uniqueness.Step04

------------------------------------------------------------------------
-- (boundary , label) at a 2-face, generically (Nerve.FaceLemmas.TriSec with
-- the top label unwrapped).

module TriSecΣ {V₀ V₁ V₂ : Set} (E₀₁ : V₀ → V₁ → Set) (E₀₂ : V₀ → V₂ → Set) (E₁₂ : V₁ → V₂ → Set)
               (T : (u₀ : V₀) (u₁ : V₁) (u₂ : V₂) → E₀₁ u₀ u₁ → E₀₂ u₀ u₂ → E₁₂ u₁ u₂ → Set) where

  WΣ : Set
  WΣ = Σ (TriSec.Q₂ E₀₁ E₀₂ E₁₂ T)
         (λ q → T (fst (snd (fst q))) (fst (snd (snd (fst q)))) (fst (snd (snd (snd (fst q)))))
                  (fst (fst (snd q))) (fst (snd (fst (snd q)))) (fst (fst (snd (snd q)))))

  ΨΣ : WΣ → Σ V₀ (TriSec.Rest E₀₁ E₀₂ E₁₂ T)
  ΨΣ w = fst (snd (fst (fst w)))
       , ((fst (snd (snd (fst (fst w)))) , fst (fst (snd (fst w))))
       , ((fst (snd (snd (snd (fst (fst w))))) , fst (snd (fst (snd (fst w)))))
       , (fst (fst (snd (snd (fst w)))) , snd w)))

  ΨΣ⁻¹ : Σ V₀ (TriSec.Rest E₀₁ E₀₂ E₁₂ T) → WΣ
  ΨΣ⁻¹ z = ( (tt , (fst z , (fst (fst (snd z)) , (fst (fst (snd (snd z))) , tt))))
           , ((snd (fst (snd z)) , (snd (fst (snd (snd z))) , tt)) , ((fst (snd (snd (snd z))) , tt) , (tt , tt))))
         , snd (snd (snd (snd z)))

  first : (c₀₁ : (u₀ : V₀) → isContr (Σ V₁ (E₀₁ u₀))) (c₀₂ : (u₀ : V₀) → isContr (Σ V₂ (E₀₂ u₀)))
          (c₁₂ : (u₀ : V₀) (u₁ : V₁) (u₂ : V₂) (e₀₁ : E₀₁ u₀ u₁) (e₀₂ : E₀₂ u₀ u₂)
               → isContr (Σ (E₁₂ u₁ u₂) (T u₀ u₁ u₂ e₀₁ e₀₂)))
        → isEquiv (λ (w : WΣ) → fst (snd (fst (fst w))))
  first c₀₁ c₀₂ c₁₂ =
    equiv-∘ ΨΣ fst (qinv→isEquiv ΨΣ⁻¹ (λ _ → refl) (λ _ → refl))
            (snd (Σ-contr-fib (TriSec.rest-contr E₀₁ E₀₂ E₁₂ T c₀₁ c₀₂ c₁₂)))

------------------------------------------------------------------------
-- The letter tower.

module K1 {d : ℕᵉ} (X : Thᵉ ₑ1 (suc d) → Set)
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

  open Nerve X g gc cmp
  open Lt X g gc Hv mv S Sm cmp

  -- The type of jext's data.
  FTy : SSet₁
  FTy = (j : ℕᵉ) (Y : DTw (suc (suc (suc j))) (ℍ (suc (suc (suc j))))) (σ : Thᵉ (suc (suc (suc (suc j)))) (suc d))
        (a b : X (σ ⊙ᵉ ν₀ (suc (suc (suc j)))))
      → DSk (suc (suc (suc j))) (ℍ (suc (suc (suc j)))) Y σ
            ((tt , φ (suc (suc (suc j))) σ tt a) , (tt , φ (suc (suc (suc j))) σ tt b)) → Set

  module _ where
    open Lt1

    module _ (Tl : TlTy) (Tlm : TlmTyσ Tl) (F : FTy) (funS : E.FunS X g gc Hv mv S Sm cmp)
             (triF : F2.TriFun X g gc Hv mv S Sm cmp Tl) where
      open Lt2 Tl Tlm (jext F)

      ----------------------------------------------------------------
      -- FC0Σ at 2-faces.

      fc0T : (σ : Thᵉ ₑ3 (suc d)) (s₂ : CS ₑ2 (ℍ ₑ2) σ) (l : LvlR.CL (sndᵉ (ℍ ₑ3)) σ s₂)
           → FC0Σ (suc zero) (ℍ ₑ3) H3 σ s₂ l
      fc0T σ s₂ l = TriSecΣ.first E01 E02 E12 T c01 c02 c12
        where
          s₁ = LvlR.dec (sndᵉ (ℍ ₑ2)) σ s₂
          V : Thᵉ ₑ1 ₑ3 → Set
          V υ = L0 (σ ⊙ᵉ υ) (res zero (ℍ zero) σ υ (LvlR.dec (sndᵉ (ℍ ₑ1)) σ s₁)) (LvlR.lab (sndᵉ (ℍ ₑ1)) σ s₁ υ) tt
          Dv : (e : Thᵉ ₑ2 ₑ3) (υ : Thᵉ ₑ1 ₑ2) → V (e ⊙ᵉ υ) → _
          Dv e υ = dlab zero (ℍ ₑ1) ttᵉ L0 σ e υ s₁ tt
          Ed : (e : Thᵉ ₑ2 ₑ3) → V (e ⊙ᵉ kS) → V (e ⊙ᵉ ν₁') → Set
          Ed e a b = L1 (σ ⊙ᵉ e) (res ₑ1 (ℍ ₑ1) σ e s₁) (LvlR.lab (sndᵉ (ℍ ₑ2)) σ s₂ e)
                        (dq₁ zero (ℍ ₑ1) ttᵉ σ e s₁ tt , (Dv e kS a , (Dv e ν₁' b , tt)))
          E01 = Ed e01
          E02 = Ed e02
          E12 = Ed e12
          q₁ : V (e01 ⊙ᵉ kS) → V (e01 ⊙ᵉ ν₁') → V (e12 ⊙ᵉ ν₁') → DSk ₑ1 (ℍ ₑ1) H1 σ s₁
          q₁ u₀ u₁ u₂ = tt , (u₀ , (u₁ , (u₂ , tt)))
          T : (u₀ : V (e01 ⊙ᵉ kS)) (u₁ : V (e01 ⊙ᵉ ν₁')) (u₂ : V (e12 ⊙ᵉ ν₁'))
            → E01 u₀ u₁ → E02 u₀ u₂ → E12 u₁ u₂ → Set
          T u₀ u₁ u₂ r01 r02 r12 = L2 σ s₂ l (q₁ u₀ u₁ u₂ , ((r01 , (r02 , tt)) , ((r12 , tt) , (tt , tt))))
          c01 : (u₀ : V (e01 ⊙ᵉ kS)) → isContr (Σ (V (e01 ⊙ᵉ ν₁')) (E01 u₀))
          c01 u₀ = Σ-contr-pre (Dv e01 ν₁') (dlab-equiv zero (ℍ ₑ1) ttᵉ L0 σ e01 ν₁' s₁ tt)
                               (E.funN X g gc Hv mv S Sm cmp funS (σ ⊙ᵉ e01) _ _ (Dv e01 kS u₀))
          c02 : (u₀ : V (e01 ⊙ᵉ kS)) → isContr (Σ (V (e12 ⊙ᵉ ν₁')) (E02 u₀))
          c02 u₀ = Σ-contr-pre (Dv e02 ν₁') (dlab-equiv zero (ℍ ₑ1) ttᵉ L0 σ e02 ν₁' s₁ tt)
                               (E.funN X g gc Hv mv S Sm cmp funS (σ ⊙ᵉ e02) _ _ (Dv e02 kS u₀))
          c12 : (u₀ : V (e01 ⊙ᵉ kS)) (u₁ : V (e01 ⊙ᵉ ν₁')) (u₂ : V (e12 ⊙ᵉ ν₁')) (r01 : E01 u₀ u₁) (r02 : E02 u₀ u₂)
              → isContr (Σ (E12 u₁ u₂) (T u₀ u₁ u₂ r01 r02))
          c12 u₀ u₁ u₂ r01 r02 =
            Σ-contr-pre {P = F2.At.Lh X g gc Hv mv S Sm cmp Tl Tlm (jext F) funS triF σ s₂ l (q₁ u₀ u₁ u₂) r01 r02}
                        (F2.At.h12f X g gc Hv mv S Sm cmp Tl Tlm (jext F) funS triF σ s₂ l (q₁ u₀ u₁ u₂))
                        (F2.At.h12f-equiv X g gc Hv mv S Sm cmp Tl Tlm (jext F) funS triF σ s₂ l (q₁ u₀ u₁ u₂))
                        (F2.At.trifun X g gc Hv mv S Sm cmp Tl Tlm (jext F) funS triF σ s₂ l (q₁ u₀ u₁ u₂) r01 r02)
