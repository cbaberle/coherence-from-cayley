{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- Composition of arrows over a chain of three maps, at every level of the
-- arrow type.
--
-- At d = 3, the case of the cube's three chains, a level-(4 + j) label sits
-- at a face of dimension 3 + j, so only level 4 has labels above level 3 (at
-- the 3-face).  Over Strict.HigherLevels's data at d = 3 and
-- Transfer.Step01's inputs at the 3-face (B, Cl, T):
--
--   HT K       the tower: Letters.Base's H at Hi := jext F₀ for K ≤ 2, and
--              Strict.HigherLevels's HN j at K = 3 + j (HN 0 is that H at
--              level 3);
--   mcN K      the composition section: levels 1 and 2 from
--              Composition.Section's compositions, level 3
--              Composition.Main's mc₂ at Hi := jext F₀; level 4 Hi3's mc₄;
--              level 5 + j the section below, respelled (Hi3.respell), with
--              the empty family of labels (no thinning 5 + j → 4);
--   atId, atIdS
--              data at every 3-face from data at idF (the only 3-face at
--              d = 3): B, Cl and T need only their values at σ = id.
------------------------------------------------------------------------

module Cayley.Comparison.Model.Letters.Transfer.Step02 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; _≡ᶠ_ ; Thᵉ ; done ; keep ; skip ; _⊙ᵉ_ ; ⊙ᵉ-assoc)
open import Cayley.Comparison.Model.OuterTransport using (symᵉ ; trᵉ)
open import Cayley.Comparison.Model.OuterSigma using (ttᵉ ; _,ᵉ_)
open import Cayley.Comparison.Model.Contexts
open import Cayley.Comparison.Model.Uniqueness.Statement using (ν₀)
open import Cayley.Comparison.Model.Nerve.Base using (ν₁' ; module Nerve ; module Mv)
open import Cayley.Comparison.Model.Nerve.Coercions using (module Pkg)
open import Cayley.Comparison.Model.Letters.Base
open import Cayley.Comparison.Model.Letters.Strict.HigherLevels
open import Cayley.Comparison.Model.Interpretation.Base using (module IntM)
open import Cayley.Comparison.Model.Interpretation.Composition using (module CompM)
open import Cayley.Comparison.Model.Letters.Composition.Section using (module LtC)
open import Cayley.Comparison.Model.Letters.Composition.Step01 using (module C1)
open import Cayley.Comparison.Model.Letters.Composition.Main using (module C3S)
open import Cayley.Comparison.Model.Letters.Transfer.Step01 using (respell ; module Hi3)

-- No thinning [5 + j] → [4].
th0 : {k : ℕᵉ} {A : Set} → Thᵉ (suc k) zero → A
th0 ()

th1 : {k : ℕᵉ} {A : Set} → Thᵉ (suc (suc k)) (suc zero) → A
th1 (keep t) = th0 t
th1 (skip t) = th0 t

th2 : {k : ℕᵉ} {A : Set} → Thᵉ (suc (suc (suc k))) (suc (suc zero)) → A
th2     (keep t) = th1 t
th2 {k} (skip t) = th1 {suc k} t

th3 : {k : ℕᵉ} {A : Set} → Thᵉ (suc (suc (suc (suc k)))) (suc (suc (suc zero))) → A
th3     (keep t) = th2 t
th3 {k} (skip t) = th2 {suc k} t

th4 : {k : ℕᵉ} {A : Set} → Thᵉ (suc (suc (suc (suc (suc k))))) (suc (suc (suc (suc zero)))) → A
th4     (keep t) = th3 t
th4 {k} (skip t) = th3 {suc k} t

-- The same into outer types.
thS0 : {k : ℕᵉ} {A : SSet} → Thᵉ (suc k) zero → A
thS0 ()

thS1 : {k : ℕᵉ} {A : SSet} → Thᵉ (suc (suc k)) (suc zero) → A
thS1 (keep t) = thS0 t
thS1 (skip t) = thS0 t

thS2 : {k : ℕᵉ} {A : SSet} → Thᵉ (suc (suc (suc k))) (suc (suc zero)) → A
thS2     (keep t) = thS1 t
thS2 {k} (skip t) = thS1 {suc k} t

thS3 : {k : ℕᵉ} {A : SSet} → Thᵉ (suc (suc (suc (suc k)))) (suc (suc (suc zero))) → A
thS3     (keep t) = thS2 t
thS3 {k} (skip t) = thS2 {suc k} t

-- At d = 3 the only 3-face is the identity: data at every 3-face from
-- data at idF (B3Ty, Cl3Ty and Tr3Ty from their values at σ = id).
idF : Thᵉ ₑ4 (suc ₑ3)
idF = keep (keep (keep (keep done)))

atId : {P : Thᵉ ₑ4 (suc ₑ3) → Set} → P idF → (ρ : Thᵉ ₑ4 (suc ₑ3)) → P ρ
atId p (keep (keep (keep (keep done)))) = p
atId p (keep (keep (keep (skip t))))    = th0 t
atId p (keep (keep (skip t)))           = th1 t
atId p (keep (skip t))                  = th2 t
atId p (skip t)                         = th3 t

atIdS : {P : Thᵉ ₑ4 (suc ₑ3) → SSet} → P idF → (ρ : Thᵉ ₑ4 (suc ₑ3)) → P ρ
atIdS p (keep (keep (keep (keep done)))) = p
atIdS p (keep (keep (keep (skip t))))    = thS0 t
atIdS p (keep (keep (skip t)))           = thS1 t
atIdS p (keep (skip t))                  = thS2 t
atIdS p (skip t)                         = thS3 t

module Sec3 (X : Thᵉ ₑ1 (suc ₑ3) → Set)
          (g : {m : ℕᵉ} (σ : Thᵉ (suc m) (suc ₑ3)) (v : Thᵉ ₑ1 (suc m)) → X (σ ⊙ᵉ ν₀ m) → X (σ ⊙ᵉ v))
          (gc : {m l : ℕᵉ} (σ : Thᵉ (suc m) (suc ₑ3)) (τ : Thᵉ (suc l) (suc m)) (v : Thᵉ ₑ1 (suc l))
                (x : X (σ ⊙ᵉ ν₀ m))
              → trᵉ X (symᵉ (⊙ᵉ-assoc σ τ v)) (g σ (τ ⊙ᵉ v) x)
                ≡ᶠ g (σ ⊙ᵉ τ) v (trᵉ X (symᵉ (⊙ᵉ-assoc σ τ (ν₀ l))) (g σ (τ ⊙ᵉ ν₀ l) x)))
          (Hv : (v : Thᵉ ₑ1 (suc ₑ3)) → X v → X v → Set)
          (mv : (v : Thᵉ ₑ1 (suc ₑ3)) (a b c : X v) → Hv v b c → Hv v a b → Hv v a c)
          (S : (σ : Thᵉ ₑ2 (suc ₑ3)) → Pkg.Rel X Hv mv (σ ⊙ᵉ ν₀ ₑ1) (σ ⊙ᵉ ν₁') (g σ ν₁'))
          (Sm : (σ : Thᵉ ₑ2 (suc ₑ3)) → Pkg.Clo X Hv mv (σ ⊙ᵉ ν₀ ₑ1) (σ ⊙ᵉ ν₁') (g σ ν₁') (S σ))
          (cmp : Mv.CmpTy X g)
          (Tl : Lt.Lt1.TlTy X g gc Hv mv S Sm cmp) (Tlm : Lt.Lt1.TlmTyσ X g gc Hv mv S Sm cmp Tl)
          (G : {m : ℕᵉ} (σ : Thᵉ (suc m) (suc ₑ3)) (v : Thᵉ ₑ1 (suc m)) {a b : X (σ ⊙ᵉ ν₀ m)}
             → Hv (σ ⊙ᵉ ν₀ m) a b → Hv (σ ⊙ᵉ v) (g σ v a) (g σ v b))
          (gc' : GcTy X Hv g G)
          (ψ₃ : N.Ψ3Ty X g gc Hv mv S Sm cmp Tl Tlm G gc') (nat₃ : N.Nat3Ty X g gc Hv mv S Sm cmp Tl Tlm G gc' ψ₃)
            (B : Hi3.B3Ty X g gc Hv mv S Sm cmp Tl Tlm G gc' ψ₃ nat₃)
            (Cl : Hi3.Cl3Ty X g gc Hv mv S Sm cmp Tl Tlm G gc' ψ₃ nat₃ B)
            (T : Hi3.Tr3Ty X g gc Hv mv S Sm cmp Tl Tlm G gc' ψ₃ nat₃ B) where

  open Nerve X g gc cmp
  open Lt X g gc Hv mv S Sm cmp
  open N X g gc Hv mv S Sm cmp Tl Tlm G gc'
  open Up ψ₃ nat₃

  HT : (K : ℕᵉ) → DTw K (ℍ K)
  HT zero                = ttᵉ
  HT (suc zero)          = Lt.Lt1.Lt2.H X g gc Hv mv S Sm cmp Tl Tlm (jext F₀) (suc zero)
  HT (suc (suc zero))    = Lt.Lt1.Lt2.H X g gc Hv mv S Sm cmp Tl Tlm (jext F₀) (suc (suc zero))
  HT (suc (suc (suc j))) = HN j

  mcN : (K : ℕᵉ) → IntM.Tmᴹ (O K) (HT K) (CompM.G (O K) (HT K)) (CompM.Hac (O K) (HT K))
  mcN zero                         = record {}
  mcN (suc zero)                   = record {} ,ᵉ λ v s x → mv v _ _ _ (snd (fst x)) (snd x)
  mcN (suc (suc zero))             = C1.mc₁ (O (suc (suc zero))) (HT (suc (suc zero)))
                                            (LtC.mv2 X g gc Hv mv S Sm cmp Tl Tlm (jext F₀)) (LtC.cmp2 X g gc Hv mv S Sm cmp Tl Tlm (jext F₀))
  mcN (suc (suc (suc zero)))       = C3S.mc₂ X g gc Hv mv S Sm cmp Tl Tlm (jext F₀)
  mcN (suc (suc (suc (suc zero)))) = Hi3.mc₄ X g gc Hv mv S Sm cmp Tl Tlm G gc' ψ₃ nat₃ B Cl T
  mcN (suc (suc (suc (suc (suc j))))) =
    respell (suc (suc (suc (suc j)))) (O (suc (suc (suc (suc (suc j)))))) (HN (suc (suc j))) (mcN (suc (suc (suc (suc j)))))
    ,ᵉ λ σ s x → th4 σ
