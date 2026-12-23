{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- An arrow type restricted to a face is the arrow type of any data that
-- agree with the restricted data, face by face.
--
-- The two live over different contexts of pairs of objects; the map χ
-- compares these, and Step12 constructs it.
--
-- Over two arbitrary letter towers (Letters.Base.Lt, Lt2) H₁ at arity d
-- and H₂ at arity d', a face τ : Δ^{d'} → Δ^d, and any context map
-- χ : ℍ₂ → Rτ ℍ₁ (ℍ = 𝕆 × 𝕆, 𝕆 = ε ▷ O):
--
--   rH : Cv ℍ₂ (RτD H₁ [χ]) H₂
--
-- given
--   hV, hE, hT     the raw data at τ ⊙ σ and σ, packed
--                  (FaceRestriction.Step08's PkV, PkE, PkT;
--                  FaceRestriction.Step01), at every face σ of
--                  dimension ≤ 2;
--   hS1, hS2       χ on closures: the O-skeleton of each factor of s is
--                  a levelwise coercion (DCoX) of that of χ s, levels 1, 2;
--   hL0–hL2        χ on labels: the object label of each factor of x is
--                  a coercion of that of χ x, levels 0–2.
-- The labels are compared by FaceRestriction.Step08's HLab0–2-rel, with the
-- H-skeleta related as in FaceRestriction.Step07.RN.rO (dco-cvS, dco-φ,
-- dcoX-ρD).  FaceRestriction.Step12 builds χ from the object conversion and
-- proves hS1–hL2 for it.  Levels 1 and 2 pass every argument in the goal's
-- own spelling (fstᵉ of the level-3 towers and maps): spelled as L.ℍ 2,
-- L.H2, χ₂, the check compares ρD₂ terms by normalising them (rH alone:
-- 38 s, against 8 s).
------------------------------------------------------------------------

module Cayley.Comparison.Model.FaceRestriction.Step10 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; suc ; _≡ᶠ_ ; Thᵉ ; _⊙ᵉ_ ; ⊙ᵉ-assoc)
open import Cayley.Comparison.Model.OuterTransport using (symᵉ ; trᵉ)
open import Cayley.Comparison.Model.OuterSigma using (Σᵉ ; ttᵉ ; _,ᵉ_ ; fstᵉ ; sndᵉ)
open import Cayley.Comparison.Model.Contexts using (CTw ; CS ; LvlR)
open import Cayley.Comparison.Model.Terms using (ε)
open import Cayley.Comparison.Model.Reindexing using (CoeOf ; CMap ; cmS ; LvlM ; rx ; φ)
open import Cayley.Comparison.Model.Conversions.Base using (Cv ; cvS)
open import Cayley.Comparison.Model.Conversions.Step09 using (dco-φ ; dco-cvS)
open import Cayley.Comparison.Model.Uniqueness.Statement using (ν₀)
open import Cayley.Comparison.Model.Nerve.Base using (ν₁' ; module Mv)
open import Cayley.Comparison.Model.Nerve.Coercions using (module Pkg)
open import Cayley.Comparison.Model.Letters.Base using (ₑ1 ; ₑ2 ; ₑ3 ; module Lt)
open import Cayley.Comparison.Model.FaceRestriction.Restriction using (module Restr)
open import Cayley.Comparison.Model.FaceRestriction.Step03 using (N1 ; N2 ; N3)
open import Cayley.Comparison.Model.FaceRestriction.Step05 using (DCoX ; dco→X ; dcoX-inv ; dcoX-∘)
open import Cayley.Comparison.Model.FaceRestriction.Step06 using (module RS)
open import Cayley.Comparison.Model.FaceRestriction.Step08 using (module HP)

module RHL {d d' : ℕᵉ} (τ : Thᵉ (suc d') (suc d))
  (X₁ : Thᵉ ₑ1 (suc d) → Set)
  (g₁ : {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (v : Thᵉ ₑ1 (suc m)) → X₁ (σ ⊙ᵉ ν₀ m) → X₁ (σ ⊙ᵉ v))
  (gc₁ : {m l : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (τ' : Thᵉ (suc l) (suc m)) (v : Thᵉ ₑ1 (suc l)) (x : X₁ (σ ⊙ᵉ ν₀ m))
       → trᵉ X₁ (symᵉ (⊙ᵉ-assoc σ τ' v)) (g₁ σ (τ' ⊙ᵉ v) x)
         ≡ᶠ g₁ (σ ⊙ᵉ τ') v (trᵉ X₁ (symᵉ (⊙ᵉ-assoc σ τ' (ν₀ l))) (g₁ σ (τ' ⊙ᵉ ν₀ l) x)))
  (Hv₁ : (v : Thᵉ ₑ1 (suc d)) → X₁ v → X₁ v → Set)
  (mv₁ : (v : Thᵉ ₑ1 (suc d)) (a b c : X₁ v) → Hv₁ v b c → Hv₁ v a b → Hv₁ v a c)
  (S₁ : (σ : Thᵉ ₑ2 (suc d)) → Pkg.Rel X₁ Hv₁ mv₁ (σ ⊙ᵉ ν₀ ₑ1) (σ ⊙ᵉ ν₁') (g₁ σ ν₁'))
  (Sm₁ : (σ : Thᵉ ₑ2 (suc d)) → Pkg.Clo X₁ Hv₁ mv₁ (σ ⊙ᵉ ν₀ ₑ1) (σ ⊙ᵉ ν₁') (g₁ σ ν₁') (S₁ σ))
  (cmp₁ : Mv.CmpTy X₁ g₁)
  (Tl₁ : Lt.Lt1.TlTy X₁ g₁ gc₁ Hv₁ mv₁ S₁ Sm₁ cmp₁)
  (Tlm₁ : Lt.Lt1.TlmTyσ X₁ g₁ gc₁ Hv₁ mv₁ S₁ Sm₁ cmp₁ Tl₁)
  (Hi₁ : Lt.HiTy X₁ g₁ gc₁ Hv₁ mv₁ S₁ Sm₁ cmp₁)
  (X₂ : Thᵉ ₑ1 (suc d') → Set)
  (g₂ : {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d')) (v : Thᵉ ₑ1 (suc m)) → X₂ (σ ⊙ᵉ ν₀ m) → X₂ (σ ⊙ᵉ v))
  (gc₂ : {m l : ℕᵉ} (σ : Thᵉ (suc m) (suc d')) (τ' : Thᵉ (suc l) (suc m)) (v : Thᵉ ₑ1 (suc l)) (x : X₂ (σ ⊙ᵉ ν₀ m))
       → trᵉ X₂ (symᵉ (⊙ᵉ-assoc σ τ' v)) (g₂ σ (τ' ⊙ᵉ v) x)
         ≡ᶠ g₂ (σ ⊙ᵉ τ') v (trᵉ X₂ (symᵉ (⊙ᵉ-assoc σ τ' (ν₀ l))) (g₂ σ (τ' ⊙ᵉ ν₀ l) x)))
  (Hv₂ : (v : Thᵉ ₑ1 (suc d')) → X₂ v → X₂ v → Set)
  (mv₂ : (v : Thᵉ ₑ1 (suc d')) (a b c : X₂ v) → Hv₂ v b c → Hv₂ v a b → Hv₂ v a c)
  (S₂ : (σ : Thᵉ ₑ2 (suc d')) → Pkg.Rel X₂ Hv₂ mv₂ (σ ⊙ᵉ ν₀ ₑ1) (σ ⊙ᵉ ν₁') (g₂ σ ν₁'))
  (Sm₂ : (σ : Thᵉ ₑ2 (suc d')) → Pkg.Clo X₂ Hv₂ mv₂ (σ ⊙ᵉ ν₀ ₑ1) (σ ⊙ᵉ ν₁') (g₂ σ ν₁') (S₂ σ))
  (cmp₂ : Mv.CmpTy X₂ g₂)
  (Tl₂ : Lt.Lt1.TlTy X₂ g₂ gc₂ Hv₂ mv₂ S₂ Sm₂ cmp₂)
  (Tlm₂ : Lt.Lt1.TlmTyσ X₂ g₂ gc₂ Hv₂ mv₂ S₂ Sm₂ cmp₂ Tl₂)
  (Hi₂ : Lt.HiTy X₂ g₂ gc₂ Hv₂ mv₂ S₂ Sm₂ cmp₂) where

  open HP X₁ g₁ gc₁ Hv₁ mv₁ S₁ Sm₁ cmp₁ Tl₁ Tlm₁ Hi₁ X₂ g₂ gc₂ Hv₂ mv₂ S₂ Sm₂ cmp₂ Tl₂ Tlm₂ Hi₂ public
  open Restr τ
  open RS τ using (dcoX-ρD₁ ; dcoX-ρD₂)

  ℍ₁ : CTw N3 d
  ℍ₁ = L₁.ℍ N3

  ℍ₂ : CTw N3 d'
  ℍ₂ = L₂.ℍ N3

  HypV : SSet₁
  HypV = (σ : Thᵉ ₑ1 (suc d')) → PkV₁ (τ ⊙ᵉ σ) ≡ᶠ PkV₂ σ

  HypE : SSet₁
  HypE = (σ : Thᵉ ₑ2 (suc d')) → PkE₁ (τ ⊙ᵉ σ) ≡ᶠ PkE₂ σ

  HypT : SSet₁
  HypT = (σ : Thᵉ ₑ3 (suc d')) → PkT₁ (τ ⊙ᵉ σ) ≡ᶠ PkT₂ σ

  module _ (χ : CMap N3 ℍ₂ (Rτ₃ ℍ₁)) where

    χ₁ : CMap N1 (L₂.ℍ N1) (Rτ₁ (L₁.ℍ N1))
    χ₁ = fstᵉ (fstᵉ χ)

    χ₂ : CMap N2 (L₂.ℍ N2) (Rτ₂ (L₁.ℍ N2))
    χ₂ = fstᵉ χ

    -- χ on closures and on labels, factorwise.
    HypS1 : SSet₁
    HypS1 = (σ : Thᵉ ₑ2 (suc d')) (s : CS ₑ1 (L₂.ℍ ₑ1) σ)
          → Σᵉ (DCoX ₑ1 {Γ = ε ₑ1} {ε ₑ1} {N₂.O ₑ1} {N₁.O ₑ1} {ₑ1} {σ} {τ ⊙ᵉ σ} {fst (fst s)} {fst (fst (cmS ₑ1 χ₁ σ s))}
                       (snd (fst s)) (snd (fst (cmS ₑ1 χ₁ σ s))))
               (λ _ → DCoX ₑ1 {Γ = ε ₑ1} {ε ₑ1} {N₂.O ₑ1} {N₁.O ₑ1} {ₑ1} {σ} {τ ⊙ᵉ σ} {fst (snd s)} {fst (snd (cmS ₑ1 χ₁ σ s))}
                              (snd (snd s)) (snd (snd (cmS ₑ1 χ₁ σ s))))

    HypS2 : SSet₁
    HypS2 = (σ : Thᵉ ₑ3 (suc d')) (s : CS ₑ2 (L₂.ℍ ₑ2) σ)
          → Σᵉ (DCoX ₑ2 {Γ = ε ₑ2} {ε ₑ2} {N₂.O ₑ2} {N₁.O ₑ2} {ₑ2} {σ} {τ ⊙ᵉ σ} {fst (fst s)} {fst (fst (cmS ₑ2 χ₂ σ s))}
                       (snd (fst s)) (snd (fst (cmS ₑ2 χ₂ σ s))))
               (λ _ → DCoX ₑ2 {Γ = ε ₑ2} {ε ₑ2} {N₂.O ₑ2} {N₁.O ₑ2} {ₑ2} {σ} {τ ⊙ᵉ σ} {fst (snd s)} {fst (snd (cmS ₑ2 χ₂ σ s))}
                              (snd (snd s)) (snd (snd (cmS ₑ2 χ₂ σ s))))

    HypL0 : SSet₁
    HypL0 = (σ : Thᵉ ₑ1 (suc d')) (x : LvlR.CL (sndᵉ (L₂.ℍ ₑ1)) σ tt)
          → Σᵉ (CoeOf (snd (fst x)) (snd (fst (LvlM.mL (sndᵉ χ₁) σ tt x))))
               (λ _ → CoeOf (snd (snd x)) (snd (snd (LvlM.mL (sndᵉ χ₁) σ tt x))))

    HypL1 : SSet₁
    HypL1 = (σ : Thᵉ ₑ2 (suc d')) (s : CS ₑ1 (L₂.ℍ ₑ1) σ) (x : LvlR.CL (sndᵉ (L₂.ℍ ₑ2)) σ s)
          → Σᵉ (CoeOf (snd (fst x)) (snd (fst (LvlM.mL (sndᵉ χ₂) σ s x))))
               (λ _ → CoeOf (snd (snd x)) (snd (snd (LvlM.mL (sndᵉ χ₂) σ s x))))

    HypL2 : SSet₁
    HypL2 = (σ : Thᵉ ₑ3 (suc d')) (s : CS ₑ2 (L₂.ℍ ₑ2) σ) (x : LvlR.CL (sndᵉ (L₂.ℍ ₑ3)) σ s)
          → Σᵉ (CoeOf (snd (fst x)) (snd (fst (LvlM.mL (sndᵉ χ) σ s x))))
               (λ _ → CoeOf (snd (snd x)) (snd (snd (LvlM.mL (sndᵉ χ) σ s x))))

    module _ (hV : HypV) (hE : HypE) (hT : HypT) (hS1 : HypS1) (hS2 : HypS2)
             (hL0 : HypL0) (hL1 : HypL1) (hL2 : HypL2) where

      rH₁ : Cv N1 (L₂.ℍ N1) (rx N1 χ₁ (RτD₁ (L₁.ℍ N1) L₁.H1)) L₂.H1
      rH₁ = ttᵉ ,ᵉ (λ σ s x q →
        HLab0-rel (τ ⊙ᵉ σ) σ (LvlM.mL (sndᵉ χ₁) σ tt x) x (hV σ) (fstᵉ (hL0 σ x)) (sndᵉ (hL0 σ x)))

      rH₂ : Cv N2 (fstᵉ ℍ₂) (fstᵉ (rx N3 χ (RτD₃ ℍ₁ T₁.H3))) (fstᵉ T₂.H3)
      rH₂ = rH₁ ,ᵉ (λ σ s x q →
        HLab1-rel (τ ⊙ᵉ σ) σ (cmS N1 (fstᵉ (fstᵉ χ)) σ s) s (LvlM.mL (sndᵉ (fstᵉ χ)) σ s x) x
                  (D1.ρD₁ (fstᵉ (fstᵉ ℍ₁)) (fstᵉ (fstᵉ T₁.H3)) σ (cmS N1 (fstᵉ (fstᵉ χ)) σ s)
                          (φ N1 (fstᵉ (fstᵉ χ)) (fstᵉ (fstᵉ (RτD₃ ℍ₁ T₁.H3))) σ s q))
                  (cvS N1 {d'} {fstᵉ (fstᵉ ℍ₂)} {fstᵉ (fstᵉ (rx N3 χ (RτD₃ ℍ₁ T₁.H3)))} {fstᵉ (fstᵉ T₂.H3)} rH₁ σ s q)
                  (hE σ) (fstᵉ (hS1 σ s)) (sndᵉ (hS1 σ s)) (fstᵉ (hL1 σ s x)) (sndᵉ (hL1 σ s x))
                  (dcoX-∘ N1 (dco→X N1 (dco-cvS N1 {d'} {fstᵉ (fstᵉ ℍ₂)} {fstᵉ (fstᵉ (rx N3 χ (RτD₃ ℍ₁ T₁.H3)))}
                                                {fstᵉ (fstᵉ T₂.H3)} rH₁ σ s q))
                        (dcoX-∘ N1 (dcoX-inv N1 (dco→X N1 (dco-φ N1 (fstᵉ (fstᵉ χ)) (fstᵉ (fstᵉ (RτD₃ ℍ₁ T₁.H3))) σ s q)))
                                   (dcoX-inv N1 (dcoX-ρD₁ (fstᵉ (fstᵉ ℍ₁)) (fstᵉ (fstᵉ T₁.H3)) σ (cmS N1 (fstᵉ (fstᵉ χ)) σ s)
                                                          (φ N1 (fstᵉ (fstᵉ χ)) (fstᵉ (fstᵉ (RτD₃ ℍ₁ T₁.H3))) σ s q))))))

      rH : Cv N3 ℍ₂ (rx N3 χ (RτD₃ ℍ₁ T₁.H3)) T₂.H3
      rH = rH₂ ,ᵉ (λ σ s x q →
        HLab2-rel (τ ⊙ᵉ σ) σ (cmS N2 (fstᵉ χ) σ s) s (LvlM.mL (sndᵉ χ) σ s x) x
                  (D2.ρD₂ (fstᵉ ℍ₁) (fstᵉ T₁.H3) σ (cmS N2 (fstᵉ χ) σ s) (φ N2 (fstᵉ χ) (fstᵉ (RτD₃ ℍ₁ T₁.H3)) σ s q))
                  (cvS N2 {d'} {fstᵉ ℍ₂} {fstᵉ (rx N3 χ (RτD₃ ℍ₁ T₁.H3))} {fstᵉ T₂.H3} rH₂ σ s q)
                  (hT σ) (fstᵉ (hS2 σ s)) (sndᵉ (hS2 σ s)) (fstᵉ (hL2 σ s x)) (sndᵉ (hL2 σ s x))
                  (dcoX-∘ N2 (dco→X N2 (dco-cvS N2 {d'} {fstᵉ ℍ₂} {fstᵉ (rx N3 χ (RτD₃ ℍ₁ T₁.H3))} {fstᵉ T₂.H3} rH₂ σ s q))
                        (dcoX-∘ N2 (dcoX-inv N2 (dco→X N2 (dco-φ N2 (fstᵉ χ) (fstᵉ (RτD₃ ℍ₁ T₁.H3)) σ s q)))
                                   (dcoX-inv N2 (dcoX-ρD₂ (fstᵉ ℍ₁) (fstᵉ T₁.H3) σ (cmS N2 (fstᵉ χ) σ s)
                                                          (φ N2 (fstᵉ χ) (fstᵉ (RτD₃ ℍ₁ T₁.H3)) σ s q))))))
