{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- The comparison map from pairs of objects over a face to restricted pairs
-- of objects, and its action on points.
--
--   ×m             the product of two maps of context towers,
--                  prod Δ₁ Δ₂ → prod Γ₁ Γ₂, levelwise and judgmentally
--                  (skeleta and labels pairs), uniformly in the level
--                  (as Model.SectionMaps's pairing pr);
--   CX.χ𝕆          for any face τ, object towers O₁ (arity d), O₂ (arity
--                  d') and a conversion eO : O₂ ≈ (RτD O₁)[ιε], the map
--                  ε ▷ O₂ → Rτ (ε ▷ O₁): ι▷ ∘ upm ιε ∘ χc eO
--                  (FaceRestriction.Step11, Model.MapComposition,
--                  Conversions.Step22; χc is the conversion's context map
--                  with judgmental components, ≈s to Conversions.Step25's χm
--                  by Conversions.Step35.χmc); up to ∘assoc this is
--                  FaceRestriction.Step25's ι𝕆 ∘ χc eO;
--   CX.χ           ℍ₂ → Rτ ℍ₁ (ℍ = 𝕆 × 𝕆): ι× ∘ (χ𝕆 ×m χ𝕆);
--   CX.χS1, χS2    the O-skeleton of each factor of a closure s is a
--                  levelwise coercion of that of χ s (dcoX-ρD after
--                  dco-φ after dco-cvS), levels 1 and 2;
--   CX.χL0–χL2     the object label of each factor of x is a coercion
--                  of that of χ x (χc's label is coe along eO), levels 0–2.
-- These are FaceRestriction.Step10.RHL's hypotheses on χ.
------------------------------------------------------------------------

module Cayley.Comparison.Model.FaceRestriction.Step12 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; reflᵉ ; _≡ᶠ_ ; reflᶠ ; symᶠ ; Thᵉ ; _⊙ᵉ_)
open import Cayley.Comparison.Model.OuterTransport using (trF ; _∙ᶠ_)
open import Cayley.Comparison.Model.OuterSigma using (Σᵉ ; _,ᵉ_ ; fstᵉ ; sndᵉ)
open import Cayley.Comparison.Model.Contexts using (CTw ; CS ; res ; DTw ; LvlR)
open import Cayley.Comparison.Model.Terms using (ε ; ext)
open import Cayley.Comparison.Model.OuterPairs using (ap₂ᶠ')
open import Cayley.Comparison.Model.Reindexing using (CoeOf ; c-co ; c-inv ; CMap ; cmS ; LvlM ; rx ; φ)
open import Cayley.Comparison.Model.SectionMaps using (prod ; prL ; pc ; prLab ; trF-×)
open import Cayley.Comparison.Model.MapComposition using (cm∘ ; upm)
open import Cayley.Comparison.Model.Conversions.Base using (Cv ; cvS)
open import Cayley.Comparison.Model.Conversions.Step09 using (dco-φ ; dco-cvS)
open import Cayley.Comparison.Model.Conversions.Step22 using (χc)
open import Cayley.Comparison.Model.FaceRestriction.Restriction using (module Restr)
open import Cayley.Comparison.Model.FaceRestriction.Step03 using (N1 ; N2 ; N3)
open import Cayley.Comparison.Model.FaceRestriction.Step11 using (module IX)
open import Cayley.Comparison.Model.FaceRestriction.Step04 using (module RP)
open import Cayley.Comparison.Model.FaceRestriction.Step05 using (DCoX ; dco→X ; dcoX-inv ; dcoX-∘)
open import Cayley.Comparison.Model.FaceRestriction.Step06 using (module RS)

private
  ₑ1 ₑ2 ₑ3 : ℕᵉ
  ₑ1 = suc zero
  ₑ2 = suc ₑ1
  ₑ3 = suc ₑ2

------------------------------------------------------------------------
-- The product of two maps.

mutual
  ×m : (k : ℕᵉ) {d : ℕᵉ} {Δ₁ Δ₂ Γ₁ Γ₂ : CTw k d} → CMap k Δ₁ Γ₁ → CMap k Δ₂ Γ₂ → CMap k (prod k Δ₁ Δ₂) (prod k Γ₁ Γ₂)
  ×-S : (k : ℕᵉ) {d : ℕᵉ} {Δ₁ Δ₂ Γ₁ Γ₂ : CTw k d} (f : CMap k Δ₁ Γ₁) (g : CMap k Δ₂ Γ₂) {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d))
        (a : CS k Δ₁ σ) (b : CS k Δ₂ σ)
      → cmS k (×m k f g) σ (pc k Δ₁ Δ₂ σ a b) ≡ᶠ pc k Γ₁ Γ₂ σ (cmS k f σ a) (cmS k g σ b)
  ×ML : (k : ℕᵉ) {d : ℕᵉ} {Δ₁ Δ₂ Γ₁ Γ₂ : CTw (suc k) d} (f : CMap (suc k) Δ₁ Γ₁) (g : CMap (suc k) Δ₂ Γ₂)
        (σ : Thᵉ (suc k) (suc d)) (s : CS k (prod k (fstᵉ Δ₁) (fstᵉ Δ₂)) σ)
      → LvlR.CL (prL k Δ₁ Δ₂) σ s → LvlR.CL (prL k Γ₁ Γ₂) σ (cmS k (×m k (fstᵉ f) (fstᵉ g)) σ s)
  ×MLL : (k : ℕᵉ) {d : ℕᵉ} {Δ₁ Δ₂ Γ₁ Γ₂ : CTw (suc k) d} (f : CMap (suc k) Δ₁ Γ₁) (g : CMap (suc k) Δ₂ Γ₂)
         {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (s : LvlR.CS' (prL k Δ₁ Δ₂) σ) (τ : Thᵉ (suc k) (suc m))
         (p : cmS k (×m k (fstᵉ f) (fstᵉ g)) (σ ⊙ᵉ τ) (res k (prod k (fstᵉ Δ₁) (fstᵉ Δ₂)) σ τ (LvlR.dec (prL k Δ₁ Δ₂) σ s))
              ≡ᶠ res k (prod k (fstᵉ Γ₁) (fstᵉ Γ₂)) σ τ
                     (pc k (fstᵉ Γ₁) (fstᵉ Γ₂) σ (LvlR.dec (sndᵉ Γ₁) σ (LvlM.mS (sndᵉ f) σ (fst s)))
                         (LvlR.dec (sndᵉ Γ₂) σ (LvlM.mS (sndᵉ g) σ (snd s)))))
       → trF {S = λ i → CS k (prod k (fstᵉ Γ₁) (fstᵉ Γ₂)) i} (λ i c → LvlR.CL (prL k Γ₁ Γ₂) i c) reflᵉ p
             (×ML k f g (σ ⊙ᵉ τ) (res k (prod k (fstᵉ Δ₁) (fstᵉ Δ₂)) σ τ (LvlR.dec (prL k Δ₁ Δ₂) σ s))
                  (prLab k Δ₁ Δ₂ σ s τ))
         ≡ᶠ prLab k Γ₁ Γ₂ σ (LvlM.mS (sndᵉ f) σ (fst s) , LvlM.mS (sndᵉ g) σ (snd s)) τ

  ×m zero    f g = record {}
  ×m (suc k) {d} {Δ₁} {Δ₂} {Γ₁} {Γ₂} f g = ×m k (fstᵉ f) (fstᵉ g) ,ᵉ record
    { mS     = λ σ s → LvlM.mS (sndᵉ f) σ (fst s) , LvlM.mS (sndᵉ g) σ (snd s)
    ; mS-res = λ σ τ s → ap₂ᶠ' _,_ (LvlM.mS-res (sndᵉ f) σ τ (fst s)) (LvlM.mS-res (sndᵉ g) σ τ (snd s))
    ; mS-dec = λ σ s → ap₂ᶠ' (pc k (fstᵉ Γ₁) (fstᵉ Γ₂) σ) (LvlM.mS-dec (sndᵉ f) σ (fst s)) (LvlM.mS-dec (sndᵉ g) σ (snd s))
                       ∙ᶠ symᶠ (×-S k (fstᵉ f) (fstᵉ g) σ (LvlR.dec (sndᵉ Δ₁) σ (fst s)) (LvlR.dec (sndᵉ Δ₂) σ (snd s)))
    ; mL     = ×ML k f g
    ; mL-lab = ×MLL k f g }

  ×-S zero    f g σ a b = reflᶠ
  ×-S (suc k) f g σ a b = reflᶠ

  ×ML zero    f g σ s x = LvlM.mL (sndᵉ f) σ tt (fst x) , LvlM.mL (sndᵉ g) σ tt (snd x)
  ×ML (suc k) f g σ s x = LvlM.mL (sndᵉ f) σ (fst s) (fst x) , LvlM.mL (sndᵉ g) σ (snd s) (snd x)

  ×MLL zero {d} {Δ₁} {Δ₂} {Γ₁} {Γ₂} f g σ s τ p =
       trF-× {S = λ i → ⊤} (λ i c → tt) (λ i c → tt) (λ i c → LvlR.CL (sndᵉ Γ₁) i c) (λ i c → LvlR.CL (sndᵉ Γ₂) i c) reflᵉ p
             (LvlM.mL (sndᵉ f) (σ ⊙ᵉ τ) tt (LvlR.lab (sndᵉ Δ₁) σ (fst s) τ))
             (LvlM.mL (sndᵉ g) (σ ⊙ᵉ τ) tt (LvlR.lab (sndᵉ Δ₂) σ (snd s) τ))
    ∙ᶠ ap₂ᶠ' _,_ (LvlM.mL-lab (sndᵉ f) σ (fst s) τ _) (LvlM.mL-lab (sndᵉ g) σ (snd s) τ _)
  ×MLL (suc k) {d} {Δ₁} {Δ₂} {Γ₁} {Γ₂} f g σ s τ p =
       trF-× {S = λ i → CS (suc k) (prod (suc k) (fstᵉ Γ₁) (fstᵉ Γ₂)) i} (λ i c → fst c) (λ i c → snd c)
             (λ i c → LvlR.CL (sndᵉ Γ₁) i c) (λ i c → LvlR.CL (sndᵉ Γ₂) i c) reflᵉ p
             (LvlM.mL (sndᵉ f) (σ ⊙ᵉ τ) _ (LvlR.lab (sndᵉ Δ₁) σ (fst s) τ))
             (LvlM.mL (sndᵉ g) (σ ⊙ᵉ τ) _ (LvlR.lab (sndᵉ Δ₂) σ (snd s) τ))
    ∙ᶠ ap₂ᶠ' _,_ (LvlM.mL-lab (sndᵉ f) σ (fst s) τ _) (LvlM.mL-lab (sndᵉ g) σ (snd s) τ _)

------------------------------------------------------------------------
-- The comparison map of the hom contexts.

module CX {d d' : ℕᵉ} (τ : Thᵉ (suc d') (suc d)) (O₁ : DTw N3 (ε N3 {d})) (O₂ : DTw N3 (ε N3 {d'}))
          (eO : Cv N3 (ε N3 {d'}) O₂ (rx N3 (RP.ιε₃ τ) (Restr.RτD₃ τ (ε N3) O₁))) where
  open Restr τ
  open RP τ using (ιε₁ ; ιε₂ ; ιε₃ ; ι×₃)
  open IX τ using (ι▷)

  𝕆₁ : CTw N3 d
  𝕆₁ = ext N3 (ε N3) O₁

  𝕆₂ : CTw N3 d'
  𝕆₂ = ext N3 (ε N3) O₂

  ℍ₁ : CTw N3 d
  ℍ₁ = prod N3 𝕆₁ 𝕆₁

  ℍ₂ : CTw N3 d'
  ℍ₂ = prod N3 𝕆₂ 𝕆₂

  Oτ : DTw N3 (ε N3 {d'})
  Oτ = rx N3 ιε₃ (RτD₃ (ε N3) O₁)

  χ𝕆 : CMap N3 𝕆₂ (Rτ₃ 𝕆₁)
  χ𝕆 = cm∘ N3 {Θ = 𝕆₂} {Δ = ext N3 (Rτ₃ (ε N3)) (RτD₃ (ε N3) O₁)} {Γ = Rτ₃ 𝕆₁} (ι▷ (ε N3) O₁)
         (cm∘ N3 {Θ = 𝕆₂} {Δ = ext N3 (ε N3) Oτ} {Γ = ext N3 (Rτ₃ (ε N3)) (RτD₃ (ε N3) O₁)}
              (upm N3 ιε₃ (RτD₃ (ε N3) O₁)) (χc N3 {Γ = ε N3} {O₂} {Oτ} eO))

  χ : CMap N3 ℍ₂ (Rτ₃ ℍ₁)
  χ = cm∘ N3 {Θ = ℍ₂} {Δ = prod N3 (Rτ₃ 𝕆₁) (Rτ₃ 𝕆₁)} {Γ = Rτ₃ ℍ₁} (ι×₃ 𝕆₁ 𝕆₁)
          (×m N3 {Δ₁ = 𝕆₂} {𝕆₂} {Rτ₃ 𝕆₁} {Rτ₃ 𝕆₁} χ𝕆 χ𝕆)

  ----------------------------------------------------------------------
  -- One factor, on closures.

  χ𝕆S1 : (σ : Thᵉ ₑ2 (suc d')) (s : CS ₑ1 (fstᵉ (fstᵉ 𝕆₂)) σ)
       → DCoX ₑ1 {Γ = ε ₑ1} {ε ₑ1} {fstᵉ (fstᵉ O₂)} {fstᵉ (fstᵉ O₁)} {ₑ1} {σ} {τ ⊙ᵉ σ} {fst s}
              {fst (cmS ₑ1 (fstᵉ (fstᵉ χ𝕆)) σ s)} (snd s) (snd (cmS ₑ1 (fstᵉ (fstᵉ χ𝕆)) σ s))
  χ𝕆S1 σ s =
    dcoX-inv N1
      (dcoX-∘ N1 (RS.dcoX-ρD₁ τ (ε N1) (fstᵉ (fstᵉ O₁)) σ tt
                    (φ N1 ιε₁ (RτD₁ (ε N1) (fstᵉ (fstᵉ O₁))) σ (fst s)
                       (cvS N1 {d'} {ε N1} {fstᵉ (fstᵉ O₂)} {rx N1 ιε₁ (RτD₁ (ε N1) (fstᵉ (fstᵉ O₁)))} (fstᵉ (fstᵉ eO)) σ (fst s) (snd s))))
        (dcoX-∘ N1 (dco→X N1 (dco-φ N1 ιε₁ (RτD₁ (ε N1) (fstᵉ (fstᵉ O₁))) σ (fst s)
                                (cvS N1 {d'} {ε N1} {fstᵉ (fstᵉ O₂)} {rx N1 ιε₁ (RτD₁ (ε N1) (fstᵉ (fstᵉ O₁)))} (fstᵉ (fstᵉ eO)) σ (fst s) (snd s))))
                   (dco→X N1 (dco-cvS N1 {d'} {ε N1} {fstᵉ (fstᵉ O₂)} {rx N1 ιε₁ (RτD₁ (ε N1) (fstᵉ (fstᵉ O₁)))}
                                       (fstᵉ (fstᵉ eO)) σ (fst s) (snd s)))))

  χ𝕆S2 : (σ : Thᵉ ₑ3 (suc d')) (s : CS ₑ2 (fstᵉ 𝕆₂) σ)
       → DCoX ₑ2 {Γ = ε ₑ2} {ε ₑ2} {fstᵉ O₂} {fstᵉ O₁} {ₑ2} {σ} {τ ⊙ᵉ σ} {fst s}
              {fst (cmS ₑ2 (fstᵉ χ𝕆) σ s)} (snd s) (snd (cmS ₑ2 (fstᵉ χ𝕆) σ s))
  χ𝕆S2 σ s =
    dcoX-inv N2
      (dcoX-∘ N2 (RS.dcoX-ρD₂ τ (ε N2) (fstᵉ O₁) σ tt
                    (φ N2 ιε₂ (RτD₂ (ε N2) (fstᵉ O₁)) σ (fst s)
                       (cvS N2 {d'} {ε N2} {fstᵉ O₂} {rx N2 ιε₂ (RτD₂ (ε N2) (fstᵉ O₁))} (fstᵉ eO) σ (fst s) (snd s))))
        (dcoX-∘ N2 (dco→X N2 (dco-φ N2 ιε₂ (RτD₂ (ε N2) (fstᵉ O₁)) σ (fst s)
                                (cvS N2 {d'} {ε N2} {fstᵉ O₂} {rx N2 ιε₂ (RτD₂ (ε N2) (fstᵉ O₁))} (fstᵉ eO) σ (fst s) (snd s))))
                   (dco→X N2 (dco-cvS N2 {d'} {ε N2} {fstᵉ O₂} {rx N2 ιε₂ (RτD₂ (ε N2) (fstᵉ O₁))}
                                       (fstᵉ eO) σ (fst s) (snd s)))))

  ----------------------------------------------------------------------
  -- One factor, on labels: χc's label is a coercion along eO.

  χ𝕆L0 : (σ : Thᵉ ₑ1 (suc d')) (y : LvlR.CL (sndᵉ (fstᵉ (fstᵉ 𝕆₂))) σ tt)
       → CoeOf (snd y) (snd (LvlM.mL (sndᵉ (fstᵉ (fstᵉ χ𝕆))) σ tt y))
  χ𝕆L0 σ y = c-inv (c-co _ _)

  χ𝕆L1 : (σ : Thᵉ ₑ2 (suc d')) (c : CS ₑ1 (fstᵉ (fstᵉ 𝕆₂)) σ) (y : LvlR.CL (sndᵉ (fstᵉ 𝕆₂)) σ c)
       → CoeOf (snd y) (snd (LvlM.mL (sndᵉ (fstᵉ χ𝕆)) σ c y))
  χ𝕆L1 σ c y = c-inv (c-co _ _)

  χ𝕆L2 : (σ : Thᵉ ₑ3 (suc d')) (c : CS ₑ2 (fstᵉ 𝕆₂) σ) (y : LvlR.CL (sndᵉ 𝕆₂) σ c)
       → CoeOf (snd y) (snd (LvlM.mL (sndᵉ χ𝕆) σ c y))
  χ𝕆L2 σ c y = c-inv (c-co _ _)

  ----------------------------------------------------------------------
  -- Both factors (FaceRestriction.Step10.RHL's HypS1, HypS2, HypL0–HypL2).

  χS1 : (σ : Thᵉ ₑ2 (suc d')) (s : CS ₑ1 (fstᵉ (fstᵉ ℍ₂)) σ)
      → Σᵉ (DCoX ₑ1 {Γ = ε ₑ1} {ε ₑ1} {fstᵉ (fstᵉ O₂)} {fstᵉ (fstᵉ O₁)} {ₑ1} {σ} {τ ⊙ᵉ σ} {fst (fst s)}
                  {fst (fst (cmS ₑ1 (fstᵉ (fstᵉ χ)) σ s))} (snd (fst s)) (snd (fst (cmS ₑ1 (fstᵉ (fstᵉ χ)) σ s))))
           (λ _ → DCoX ₑ1 {Γ = ε ₑ1} {ε ₑ1} {fstᵉ (fstᵉ O₂)} {fstᵉ (fstᵉ O₁)} {ₑ1} {σ} {τ ⊙ᵉ σ} {fst (snd s)}
                         {fst (snd (cmS ₑ1 (fstᵉ (fstᵉ χ)) σ s))} (snd (snd s)) (snd (snd (cmS ₑ1 (fstᵉ (fstᵉ χ)) σ s))))
  χS1 σ s = χ𝕆S1 σ (fst s) ,ᵉ χ𝕆S1 σ (snd s)

  χS2 : (σ : Thᵉ ₑ3 (suc d')) (s : CS ₑ2 (fstᵉ ℍ₂) σ)
      → Σᵉ (DCoX ₑ2 {Γ = ε ₑ2} {ε ₑ2} {fstᵉ O₂} {fstᵉ O₁} {ₑ2} {σ} {τ ⊙ᵉ σ} {fst (fst s)}
                  {fst (fst (cmS ₑ2 (fstᵉ χ) σ s))} (snd (fst s)) (snd (fst (cmS ₑ2 (fstᵉ χ) σ s))))
           (λ _ → DCoX ₑ2 {Γ = ε ₑ2} {ε ₑ2} {fstᵉ O₂} {fstᵉ O₁} {ₑ2} {σ} {τ ⊙ᵉ σ} {fst (snd s)}
                         {fst (snd (cmS ₑ2 (fstᵉ χ) σ s))} (snd (snd s)) (snd (snd (cmS ₑ2 (fstᵉ χ) σ s))))
  χS2 σ s = χ𝕆S2 σ (fst s) ,ᵉ χ𝕆S2 σ (snd s)

  χL0 : (σ : Thᵉ ₑ1 (suc d')) (x : LvlR.CL (sndᵉ (fstᵉ (fstᵉ ℍ₂))) σ tt)
      → Σᵉ (CoeOf (snd (fst x)) (snd (fst (LvlM.mL (sndᵉ (fstᵉ (fstᵉ χ))) σ tt x))))
           (λ _ → CoeOf (snd (snd x)) (snd (snd (LvlM.mL (sndᵉ (fstᵉ (fstᵉ χ))) σ tt x))))
  χL0 σ x = χ𝕆L0 σ (fst x) ,ᵉ χ𝕆L0 σ (snd x)

  χL1 : (σ : Thᵉ ₑ2 (suc d')) (s : CS ₑ1 (fstᵉ (fstᵉ ℍ₂)) σ) (x : LvlR.CL (sndᵉ (fstᵉ ℍ₂)) σ s)
      → Σᵉ (CoeOf (snd (fst x)) (snd (fst (LvlM.mL (sndᵉ (fstᵉ χ)) σ s x))))
           (λ _ → CoeOf (snd (snd x)) (snd (snd (LvlM.mL (sndᵉ (fstᵉ χ)) σ s x))))
  χL1 σ s x = χ𝕆L1 σ (fst s) (fst x) ,ᵉ χ𝕆L1 σ (snd s) (snd x)

  χL2 : (σ : Thᵉ ₑ3 (suc d')) (s : CS ₑ2 (fstᵉ ℍ₂) σ) (x : LvlR.CL (sndᵉ ℍ₂) σ s)
      → Σᵉ (CoeOf (snd (fst x)) (snd (fst (LvlM.mL (sndᵉ χ) σ s x))))
           (λ _ → CoeOf (snd (snd x)) (snd (snd (LvlM.mL (sndᵉ χ) σ s x))))
  χL2 σ s x = χ𝕆L2 σ (fst s) (fst x) ,ᵉ χ𝕆L2 σ (snd s) (snd x)
