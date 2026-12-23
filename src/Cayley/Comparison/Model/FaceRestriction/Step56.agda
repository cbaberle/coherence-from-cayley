{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- How the comparison for an extended context acts on the new component of a
-- point, at each of the three levels.
--
-- For ι : Γ′ → Rτ Γ and e : A′ ≈ (RτD A)[ι], the step
-- x▷ = ι▷ Γ A ∘ (ι↑ ∘ χm e) (FaceRestriction.Step45, as
-- FaceRestriction.Step54 spells it, with IX.ι▷ τ, Restr.RτD₃ τ, N3 written
-- as CompG's elaborated terms have them):
--
--   stepS₂, stepS₁   the new skeleton component of a closure c against
--                    that of x▷ c (DCoX across the face): χm through
--                    Conversions.Step35.χmc (χm ≈s χc, whose skeleton is cvS
--                    on the nose; read along seq-S by dco-sndP), then dco-φ
--                    (ι↑) and RS's dcoX-ρD (ι▷);
--   stepL₃, stepL₂, stepL₁
--                    the same for the new label: χm against χc through
--                    χmc's label path (c-snd of LvlEq.mLp after trF), ι↑
--                    and ι▷ by lemmas over an abstract inner map g
--                    (up∘L, ι▷∘L): stated over the composite cm∘ outer g, so
--                    that every link meets its neighbour in the spelling the
--                    composite's labels reduce to (with the inner map
--                    spelled out, comparing the two label types normalised
--                    the χm skeleton: 15-27 s, 6-9 GB per level);
--   stepPS₂, stepPS₁, stepPL₃, stepPL₂, stepPL₁
--                    the same against any closure P (closure with labels u)
--                    joined to the image by an outer path, at any name v of
--                    the step (v ≡ᵉ x▷): the instance passes CompG's named
--                    comparison maps and reflᶠ paths, and never compares a
--                    reduct of its own with these lemmas' (closure-level and
--                    label-type junctions across two spellings of one map
--                    cost 3-150 s, or over 20 GB).
------------------------------------------------------------------------

module Cayley.Comparison.Model.FaceRestriction.Step56 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; suc ; Thᵉ ; _⊙ᵉ_ ; _≡ᶠ_ ; reflᶠ ; _≡ᵉ_ ; reflᵉ)
open import Cayley.Comparison.Model.OuterTransport using (trF)
open import Cayley.Comparison.Model.OuterSigma using (fstᵉ ; sndᵉ)
open import Cayley.Comparison.Model.Contexts using (CTw ; CS ; DTw ; DSk ; LvlR)
open import Cayley.Comparison.Model.Terms using (ext)
open import Cayley.Comparison.Model.Reindexing using (CoeOf ; cmk ; c-co ; c-∘ ; c-inv ; CMap ; rx ; cmS ; LvlM ; φ)
open import Cayley.Comparison.Model.MapComposition using (cm∘ ; upm)
open import Cayley.Comparison.Model.Conversions.Base using (Cv)
open import Cayley.Comparison.Model.Conversions.Step25 using (χm)
open import Cayley.Comparison.Model.Conversions.Step22 using (χc)
open import Cayley.Comparison.Model.Conversions.Step35 using (χmc ; c-snd)
open import Cayley.Comparison.Model.Conversions.Relations using (seq-S ; LvlEq)
open import Cayley.Comparison.Model.Conversions.Step09 using (DCo ; dco-φ ; dco-cvS ; dco-inv)
open import Cayley.Comparison.Model.FaceRestriction.Restriction using (module Restr)
open import Cayley.Comparison.Model.FaceRestriction.Step03 using (N1 ; N2 ; N3)
open import Cayley.Comparison.Model.FaceRestriction.Step11 using (module IX)
open import Cayley.Comparison.Model.FaceRestriction.Step05 using (DCoX ; dco→X ; dcoX-inv ; dcoX-∘)
open import Cayley.Comparison.Model.FaceRestriction.Step06 using (module RS)
open import Cayley.Comparison.Model.FaceRestriction.Step16 using (dco-sndP)

module ST {d d' : ℕᵉ} (τ : Thᵉ (suc d') (suc d)) where

  ----------------------------------------------------------------------
  -- Skeleta.

  χmS₂ : {Γ' : CTw N3 d'} {A' B' : DTw N3 Γ'} (e : Cv N3 Γ' A' B') {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d')) (c : CS N2 (fstᵉ (ext N3 Γ' A')) σ)
       → DCo N2 {Γ = fstᵉ Γ'} {fstᵉ Γ'} {fstᵉ B'} {fstᵉ A'} {m} {σ} {fst (cmS N2 (fstᵉ (χm N3 {Γ = Γ'} {A'} {B'} e)) σ c)} {fst c}
             (snd (cmS N2 (fstᵉ (χm N3 {Γ = Γ'} {A'} {B'} e)) σ c)) (snd c)
  χmS₂ {Γ'} {A'} {B'} e {m} σ c =
    dco-sndP N2 {Γ = fstᵉ Γ'} {fstᵉ Γ'} {fstᵉ B'} {fstᵉ A'} {m} {σ} {fst c}
             {cmS N2 (fstᵉ (χm N3 {Γ = Γ'} {A'} {B'} e)) σ c} {cmS N2 (fstᵉ (χc N3 {Γ = Γ'} {A'} {B'} e)) σ c} (snd c)
             (seq-S N2 (fstᵉ (χmc N3 {Γ = Γ'} {A'} {B'} e)) σ c)
             (dco-cvS N2 {Γ = fstᵉ Γ'} {fstᵉ A'} {fstᵉ B'} (fstᵉ e) σ (fst c) (snd c))

  χmS₁ : {Γ' : CTw N3 d'} {A' B' : DTw N3 Γ'} (e : Cv N3 Γ' A' B') {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d')) (c : CS N1 (fstᵉ (fstᵉ (ext N3 Γ' A'))) σ)
       → DCo N1 {Γ = fstᵉ (fstᵉ Γ')} {fstᵉ (fstᵉ Γ')} {fstᵉ (fstᵉ B')} {fstᵉ (fstᵉ A')} {m} {σ} {fst (cmS N1 (fstᵉ (fstᵉ (χm N3 {Γ = Γ'} {A'} {B'} e))) σ c)} {fst c}
             (snd (cmS N1 (fstᵉ (fstᵉ (χm N3 {Γ = Γ'} {A'} {B'} e))) σ c)) (snd c)
  χmS₁ {Γ'} {A'} {B'} e {m} σ c =
    dco-sndP N1 {Γ = fstᵉ (fstᵉ Γ')} {fstᵉ (fstᵉ Γ')} {fstᵉ (fstᵉ B')} {fstᵉ (fstᵉ A')} {m} {σ} {fst c}
             {cmS N1 (fstᵉ (fstᵉ (χm N3 {Γ = Γ'} {A'} {B'} e))) σ c} {cmS N1 (fstᵉ (fstᵉ (χc N3 {Γ = Γ'} {A'} {B'} e))) σ c} (snd c)
             (seq-S N1 (fstᵉ (fstᵉ (χmc N3 {Γ = Γ'} {A'} {B'} e))) σ c)
             (dco-cvS N1 {Γ = fstᵉ (fstᵉ Γ')} {fstᵉ (fstᵉ A')} {fstᵉ (fstᵉ B')} (fstᵉ (fstᵉ e)) σ (fst c) (snd c))

  ----------------------------------------------------------------------
  -- The step on skeleta, levels 2 and 1.

  stepS₂ : {Γ' : CTw N3 d'} {Γ : CTw N3 d} (ι : CMap N3 Γ' (Restr.Rτ₃ τ Γ)) {A' : DTw N3 Γ'} {A : DTw N3 Γ}
           (e : Cv N3 Γ' A' (rx N3 ι (Restr.RτD₃ τ Γ A))) {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d')) (c : CS N2 (fstᵉ (ext N3 Γ' A')) σ)
         → DCoX N2 {Γ = (fstᵉ Γ')} {(fstᵉ Γ)} {(fstᵉ A')} {(fstᵉ A)} {m} {σ} {τ ⊙ᵉ σ} {fst c}
                {fst (cmS N2 (fstᵉ (cm∘ N3 (IX.ι▷ τ Γ A) (cm∘ N3 (upm N3 ι (Restr.RτD₃ τ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (Restr.RτD₃ τ Γ A)} e)))) σ c)} (snd c) (snd (cmS N2 (fstᵉ (cm∘ N3 (IX.ι▷ τ Γ A) (cm∘ N3 (upm N3 ι (Restr.RτD₃ τ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (Restr.RτD₃ τ Γ A)} e)))) σ c))
  stepS₂ {Γ'} {Γ} ι {A'} {A} e {m} σ c =
    dcoX-∘ N2 (dco→X N2 (dco-inv N2 (snd (cmS N2 (fstᵉ (χm N3 {Γ = Γ'} {A'} {rx N3 ι (Restr.RτD₃ τ Γ A)} e)) σ c)) (snd c) (χmS₂ {Γ'} {A'} {rx N3 ι (Restr.RτD₃ τ Γ A)} e σ c)))
   (dcoX-∘ N2 (dco→X N2 (dco-inv N2 (φ N2 (fstᵉ ι) (fstᵉ (Restr.RτD₃ τ Γ A)) σ (fst (cmS N2 (fstᵉ (χm N3 {Γ = Γ'} {A'} {rx N3 ι (Restr.RτD₃ τ Γ A)} e)) σ c)) (snd (cmS N2 (fstᵉ (χm N3 {Γ = Γ'} {A'} {rx N3 ι (Restr.RτD₃ τ Γ A)} e)) σ c))) (snd (cmS N2 (fstᵉ (χm N3 {Γ = Γ'} {A'} {rx N3 ι (Restr.RτD₃ τ Γ A)} e)) σ c))
                                     (dco-φ N2 (fstᵉ ι) (fstᵉ (Restr.RτD₃ τ Γ A)) σ (fst (cmS N2 (fstᵉ (χm N3 {Γ = Γ'} {A'} {rx N3 ι (Restr.RτD₃ τ Γ A)} e)) σ c)) (snd (cmS N2 (fstᵉ (χm N3 {Γ = Γ'} {A'} {rx N3 ι (Restr.RτD₃ τ Γ A)} e)) σ c)))))
              (dcoX-inv N2 (RS.dcoX-ρD₂ τ (fstᵉ Γ) (fstᵉ A) σ (cmS N2 (fstᵉ ι) σ (fst (cmS N2 (fstᵉ (χm N3 {Γ = Γ'} {A'} {rx N3 ι (Restr.RτD₃ τ Γ A)} e)) σ c)))
                                     (φ N2 (fstᵉ ι) (fstᵉ (Restr.RτD₃ τ Γ A)) σ (fst (cmS N2 (fstᵉ (χm N3 {Γ = Γ'} {A'} {rx N3 ι (Restr.RτD₃ τ Γ A)} e)) σ c)) (snd (cmS N2 (fstᵉ (χm N3 {Γ = Γ'} {A'} {rx N3 ι (Restr.RτD₃ τ Γ A)} e)) σ c))))))

  stepS₁ : {Γ' : CTw N3 d'} {Γ : CTw N3 d} (ι : CMap N3 Γ' (Restr.Rτ₃ τ Γ)) {A' : DTw N3 Γ'} {A : DTw N3 Γ}
           (e : Cv N3 Γ' A' (rx N3 ι (Restr.RτD₃ τ Γ A))) {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d')) (c : CS N1 (fstᵉ (fstᵉ (ext N3 Γ' A'))) σ)
         → DCoX N1 {Γ = (fstᵉ (fstᵉ Γ'))} {(fstᵉ (fstᵉ Γ))} {(fstᵉ (fstᵉ A'))} {(fstᵉ (fstᵉ A))} {m} {σ} {τ ⊙ᵉ σ} {fst c}
                {fst (cmS N1 (fstᵉ (fstᵉ (cm∘ N3 (IX.ι▷ τ Γ A) (cm∘ N3 (upm N3 ι (Restr.RτD₃ τ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (Restr.RτD₃ τ Γ A)} e))))) σ c)} (snd c) (snd (cmS N1 (fstᵉ (fstᵉ (cm∘ N3 (IX.ι▷ τ Γ A) (cm∘ N3 (upm N3 ι (Restr.RτD₃ τ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (Restr.RτD₃ τ Γ A)} e))))) σ c))
  stepS₁ {Γ'} {Γ} ι {A'} {A} e {m} σ c =
    dcoX-∘ N1 (dco→X N1 (dco-inv N1 (snd (cmS N1 (fstᵉ (fstᵉ (χm N3 {Γ = Γ'} {A'} {rx N3 ι (Restr.RτD₃ τ Γ A)} e))) σ c)) (snd c) (χmS₁ {Γ'} {A'} {rx N3 ι (Restr.RτD₃ τ Γ A)} e σ c)))
   (dcoX-∘ N1 (dco→X N1 (dco-inv N1 (φ N1 (fstᵉ (fstᵉ ι)) (fstᵉ (fstᵉ (Restr.RτD₃ τ Γ A))) σ (fst (cmS N1 (fstᵉ (fstᵉ (χm N3 {Γ = Γ'} {A'} {rx N3 ι (Restr.RτD₃ τ Γ A)} e))) σ c)) (snd (cmS N1 (fstᵉ (fstᵉ (χm N3 {Γ = Γ'} {A'} {rx N3 ι (Restr.RτD₃ τ Γ A)} e))) σ c))) (snd (cmS N1 (fstᵉ (fstᵉ (χm N3 {Γ = Γ'} {A'} {rx N3 ι (Restr.RτD₃ τ Γ A)} e))) σ c))
                                     (dco-φ N1 (fstᵉ (fstᵉ ι)) (fstᵉ (fstᵉ (Restr.RτD₃ τ Γ A))) σ (fst (cmS N1 (fstᵉ (fstᵉ (χm N3 {Γ = Γ'} {A'} {rx N3 ι (Restr.RτD₃ τ Γ A)} e))) σ c)) (snd (cmS N1 (fstᵉ (fstᵉ (χm N3 {Γ = Γ'} {A'} {rx N3 ι (Restr.RτD₃ τ Γ A)} e))) σ c)))))
              (dcoX-inv N1 (RS.dcoX-ρD₁ τ (fstᵉ (fstᵉ Γ)) (fstᵉ (fstᵉ A)) σ (cmS N1 (fstᵉ (fstᵉ ι)) σ (fst (cmS N1 (fstᵉ (fstᵉ (χm N3 {Γ = Γ'} {A'} {rx N3 ι (Restr.RτD₃ τ Γ A)} e))) σ c)))
                                     (φ N1 (fstᵉ (fstᵉ ι)) (fstᵉ (fstᵉ (Restr.RτD₃ τ Γ A))) σ (fst (cmS N1 (fstᵉ (fstᵉ (χm N3 {Γ = Γ'} {A'} {rx N3 ι (Restr.RτD₃ τ Γ A)} e))) σ c)) (snd (cmS N1 (fstᵉ (fstᵉ (χm N3 {Γ = Γ'} {A'} {rx N3 ι (Restr.RτD₃ τ Γ A)} e))) σ c))))))

  ----------------------------------------------------------------------
  -- The step on labels, level 3.

  trFsnd₃ : {Γ' : CTw N3 d'} {B' : DTw N3 Γ'} {σ : Thᵉ N3 (suc d')} {c c' : CS N2 (fstᵉ (ext N3 Γ' B')) σ}
            (p : c ≡ᶠ c') (z : LvlR.CL (sndᵉ (ext N3 Γ' B')) σ c)
          → CoeOf (snd (trF {S = (λ i → CS N2 (fstᵉ (ext N3 Γ' B')) i)} (λ i c₀ → LvlR.CL (sndᵉ (ext N3 Γ' B')) i c₀) reflᵉ p z)) (snd z)
  trFsnd₃ reflᶠ z = cmk reflᶠ reflᶠ

  module MX₃ {Γ' : CTw N3 d'} {A' B' : DTw N3 Γ'} (e : Cv N3 Γ' A' B') (σ : Thᵉ N3 (suc d')) (c : CS N2 (fstᵉ (ext N3 Γ' A')) σ)
            (y : LvlR.CL (sndᵉ (ext N3 Γ' A')) σ c) where
    M1 : _
    M1 = c-snd (LvlEq.mLp (sndᵉ (χmc N3 {Γ = Γ'} {A'} {B'} e)) σ c y)
    M2 : _
    M2 = trFsnd₃ {Γ' = Γ'} {B'} {σ} (seq-S N2 (fstᵉ (χmc N3 {Γ = Γ'} {A'} {B'} e)) σ c) (LvlM.mL (sndᵉ (χm N3 {Γ = Γ'} {A'} {B'} e)) σ c y)
    M3 : _
    M3 = c-∘ M1 M2

  χmL₃ : {Γ' : CTw N3 d'} {A' B' : DTw N3 Γ'} (e : Cv N3 Γ' A' B') (σ : Thᵉ N3 (suc d')) (c : CS N2 (fstᵉ (ext N3 Γ' A')) σ) (y : LvlR.CL (sndᵉ (ext N3 Γ' A')) σ c)
       → CoeOf (snd (LvlM.mL (sndᵉ (χc N3 {Γ = Γ'} {A'} {B'} e)) σ c y)) (snd (LvlM.mL (sndᵉ (χm N3 {Γ = Γ'} {A'} {B'} e)) σ c y))
  χmL₃ {Γ'} {A'} {B'} e σ c y = MX₃.M3 {Γ'} {A'} {B'} e σ c y

  χcLc₃ : {Γ' : CTw N3 d'} {A' B' : DTw N3 Γ'} (e : Cv N3 Γ' A' B') (σ : Thᵉ N3 (suc d')) (c : CS N2 (fstᵉ (ext N3 Γ' A')) σ) (y : LvlR.CL (sndᵉ (ext N3 Γ' A')) σ c)
        → CoeOf (snd (LvlM.mL (sndᵉ (χc N3 {Γ = Γ'} {A'} {B'} e)) σ c y)) (snd y)
  χcLc₃ e σ c y = c-co _ _

  ι▷∘L₃ : (Γ : CTw N3 d) (A : DTw N3 Γ) {Δ : CTw N3 d'} (g : CMap N3 Δ (ext N3 (Restr.Rτ₃ τ Γ) (Restr.RτD₃ τ Γ A)))
          (σ : Thᵉ N3 (suc d')) (c : CS N2 (fstᵉ Δ) σ) (y : LvlR.CL (sndᵉ Δ) σ c)
        → CoeOf (snd (LvlM.mL (sndᵉ (cm∘ N3 (IX.ι▷ τ Γ A) g)) σ c y)) (snd (LvlM.mL (sndᵉ g) σ c y))
  ι▷∘L₃ Γ A g σ c y = cmk reflᶠ reflᶠ

  up∘L₃ : {Γ' Γ₁ : CTw N3 d'} (ι : CMap N3 Γ' Γ₁) (B : DTw N3 Γ₁) {Δ : CTw N3 d'} (g : CMap N3 Δ (ext N3 Γ' (rx N3 ι B)))
          (σ : Thᵉ N3 (suc d')) (c : CS N2 (fstᵉ Δ) σ) (y : LvlR.CL (sndᵉ Δ) σ c)
        → CoeOf (snd (LvlM.mL (sndᵉ (cm∘ N3 (upm N3 ι B) g)) σ c y)) (snd (LvlM.mL (sndᵉ g) σ c y))
  up∘L₃ ι B g σ c y = cmk reflᶠ reflᶠ

  module ML₃ {Γ' : CTw N3 d'} {Γ : CTw N3 d} (ι : CMap N3 Γ' (Restr.Rτ₃ τ Γ)) {A' : DTw N3 Γ'} {A : DTw N3 Γ}
           (e : Cv N3 Γ' A' (rx N3 ι (Restr.RτD₃ τ Γ A))) (σ : Thᵉ N3 (suc d')) (c : CS N2 (fstᵉ (ext N3 Γ' A')) σ) (y : LvlR.CL (sndᵉ (ext N3 Γ' A')) σ c) where
    L0 : _
    L0 = ι▷∘L₃ Γ A (cm∘ N3 (upm N3 ι (Restr.RτD₃ τ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (Restr.RτD₃ τ Γ A)} e)) σ c y
    L1 : _
    L1 = up∘L₃ ι (Restr.RτD₃ τ Γ A) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (Restr.RτD₃ τ Γ A)} e) σ c y
    L2 : _
    L2 = c-inv (χmL₃ {Γ'} {A'} {rx N3 ι (Restr.RτD₃ τ Γ A)} e σ c y)
    L3 : _
    L3 = χcLc₃ {Γ'} {A'} {rx N3 ι (Restr.RτD₃ τ Γ A)} e σ c y
    L01 : _
    L01 = c-∘ L0 L1
    L23 : _
    L23 = c-∘ L2 L3
    L4 : _
    L4 = c-∘ L01 L23

  stepL₃ : {Γ' : CTw N3 d'} {Γ : CTw N3 d} (ι : CMap N3 Γ' (Restr.Rτ₃ τ Γ)) {A' : DTw N3 Γ'} {A : DTw N3 Γ}
           (e : Cv N3 Γ' A' (rx N3 ι (Restr.RτD₃ τ Γ A))) (σ : Thᵉ N3 (suc d')) (c : CS N2 (fstᵉ (ext N3 Γ' A')) σ) (y : LvlR.CL (sndᵉ (ext N3 Γ' A')) σ c)
         → CoeOf (snd y) (snd (LvlM.mL (sndᵉ (cm∘ N3 (IX.ι▷ τ Γ A) (cm∘ N3 (upm N3 ι (Restr.RτD₃ τ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (Restr.RτD₃ τ Γ A)} e)))) σ c y))
  stepL₃ {Γ'} {Γ} ι {A'} {A} e σ c y = c-inv (ML₃.L4 {Γ'} {Γ} ι {A'} {A} e σ c y)

  ----------------------------------------------------------------------
  -- The step on labels, level 2.

  trFsnd₂ : {Γ' : CTw N3 d'} {B' : DTw N3 Γ'} {σ : Thᵉ N2 (suc d')} {c c' : CS N1 (fstᵉ (fstᵉ (ext N3 Γ' B'))) σ}
            (p : c ≡ᶠ c') (z : LvlR.CL (sndᵉ (fstᵉ (ext N3 Γ' B'))) σ c)
          → CoeOf (snd (trF {S = (λ i → CS N1 (fstᵉ (fstᵉ (ext N3 Γ' B'))) i)} (λ i c₀ → LvlR.CL (sndᵉ (fstᵉ (ext N3 Γ' B'))) i c₀) reflᵉ p z)) (snd z)
  trFsnd₂ reflᶠ z = cmk reflᶠ reflᶠ

  module MX₂ {Γ' : CTw N3 d'} {A' B' : DTw N3 Γ'} (e : Cv N3 Γ' A' B') (σ : Thᵉ N2 (suc d')) (c : CS N1 (fstᵉ (fstᵉ (ext N3 Γ' A'))) σ)
            (y : LvlR.CL (sndᵉ (fstᵉ (ext N3 Γ' A'))) σ c) where
    M1 : _
    M1 = c-snd (LvlEq.mLp (sndᵉ (fstᵉ (χmc N3 {Γ = Γ'} {A'} {B'} e))) σ c y)
    M2 : _
    M2 = trFsnd₂ {Γ' = Γ'} {B'} {σ} (seq-S N1 (fstᵉ (fstᵉ (χmc N3 {Γ = Γ'} {A'} {B'} e))) σ c) (LvlM.mL (sndᵉ (fstᵉ (χm N3 {Γ = Γ'} {A'} {B'} e))) σ c y)
    M3 : _
    M3 = c-∘ M1 M2

  χmL₂ : {Γ' : CTw N3 d'} {A' B' : DTw N3 Γ'} (e : Cv N3 Γ' A' B') (σ : Thᵉ N2 (suc d')) (c : CS N1 (fstᵉ (fstᵉ (ext N3 Γ' A'))) σ) (y : LvlR.CL (sndᵉ (fstᵉ (ext N3 Γ' A'))) σ c)
       → CoeOf (snd (LvlM.mL (sndᵉ (fstᵉ (χc N3 {Γ = Γ'} {A'} {B'} e))) σ c y)) (snd (LvlM.mL (sndᵉ (fstᵉ (χm N3 {Γ = Γ'} {A'} {B'} e))) σ c y))
  χmL₂ {Γ'} {A'} {B'} e σ c y = MX₂.M3 {Γ'} {A'} {B'} e σ c y

  χcLc₂ : {Γ' : CTw N3 d'} {A' B' : DTw N3 Γ'} (e : Cv N3 Γ' A' B') (σ : Thᵉ N2 (suc d')) (c : CS N1 (fstᵉ (fstᵉ (ext N3 Γ' A'))) σ) (y : LvlR.CL (sndᵉ (fstᵉ (ext N3 Γ' A'))) σ c)
        → CoeOf (snd (LvlM.mL (sndᵉ (fstᵉ (χc N3 {Γ = Γ'} {A'} {B'} e))) σ c y)) (snd y)
  χcLc₂ e σ c y = c-co _ _

  ι▷∘L₂ : (Γ : CTw N3 d) (A : DTw N3 Γ) {Δ : CTw N3 d'} (g : CMap N3 Δ (ext N3 (Restr.Rτ₃ τ Γ) (Restr.RτD₃ τ Γ A)))
          (σ : Thᵉ N2 (suc d')) (c : CS N1 (fstᵉ (fstᵉ Δ)) σ) (y : LvlR.CL (sndᵉ (fstᵉ Δ)) σ c)
        → CoeOf (snd (LvlM.mL (sndᵉ (fstᵉ (cm∘ N3 (IX.ι▷ τ Γ A) g))) σ c y)) (snd (LvlM.mL (sndᵉ (fstᵉ g)) σ c y))
  ι▷∘L₂ Γ A g σ c y = cmk reflᶠ reflᶠ

  up∘L₂ : {Γ' Γ₁ : CTw N3 d'} (ι : CMap N3 Γ' Γ₁) (B : DTw N3 Γ₁) {Δ : CTw N3 d'} (g : CMap N3 Δ (ext N3 Γ' (rx N3 ι B)))
          (σ : Thᵉ N2 (suc d')) (c : CS N1 (fstᵉ (fstᵉ Δ)) σ) (y : LvlR.CL (sndᵉ (fstᵉ Δ)) σ c)
        → CoeOf (snd (LvlM.mL (sndᵉ (fstᵉ (cm∘ N3 (upm N3 ι B) g))) σ c y)) (snd (LvlM.mL (sndᵉ (fstᵉ g)) σ c y))
  up∘L₂ ι B g σ c y = cmk reflᶠ reflᶠ

  module ML₂ {Γ' : CTw N3 d'} {Γ : CTw N3 d} (ι : CMap N3 Γ' (Restr.Rτ₃ τ Γ)) {A' : DTw N3 Γ'} {A : DTw N3 Γ}
           (e : Cv N3 Γ' A' (rx N3 ι (Restr.RτD₃ τ Γ A))) (σ : Thᵉ N2 (suc d')) (c : CS N1 (fstᵉ (fstᵉ (ext N3 Γ' A'))) σ) (y : LvlR.CL (sndᵉ (fstᵉ (ext N3 Γ' A'))) σ c) where
    L0 : _
    L0 = ι▷∘L₂ Γ A (cm∘ N3 (upm N3 ι (Restr.RτD₃ τ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (Restr.RτD₃ τ Γ A)} e)) σ c y
    L1 : _
    L1 = up∘L₂ ι (Restr.RτD₃ τ Γ A) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (Restr.RτD₃ τ Γ A)} e) σ c y
    L2 : _
    L2 = c-inv (χmL₂ {Γ'} {A'} {rx N3 ι (Restr.RτD₃ τ Γ A)} e σ c y)
    L3 : _
    L3 = χcLc₂ {Γ'} {A'} {rx N3 ι (Restr.RτD₃ τ Γ A)} e σ c y
    L01 : _
    L01 = c-∘ L0 L1
    L23 : _
    L23 = c-∘ L2 L3
    L4 : _
    L4 = c-∘ L01 L23

  stepL₂ : {Γ' : CTw N3 d'} {Γ : CTw N3 d} (ι : CMap N3 Γ' (Restr.Rτ₃ τ Γ)) {A' : DTw N3 Γ'} {A : DTw N3 Γ}
           (e : Cv N3 Γ' A' (rx N3 ι (Restr.RτD₃ τ Γ A))) (σ : Thᵉ N2 (suc d')) (c : CS N1 (fstᵉ (fstᵉ (ext N3 Γ' A'))) σ) (y : LvlR.CL (sndᵉ (fstᵉ (ext N3 Γ' A'))) σ c)
         → CoeOf (snd y) (snd (LvlM.mL (sndᵉ (fstᵉ (cm∘ N3 (IX.ι▷ τ Γ A) (cm∘ N3 (upm N3 ι (Restr.RτD₃ τ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (Restr.RτD₃ τ Γ A)} e))))) σ c y))
  stepL₂ {Γ'} {Γ} ι {A'} {A} e σ c y = c-inv (ML₂.L4 {Γ'} {Γ} ι {A'} {A} e σ c y)

  ----------------------------------------------------------------------
  -- The step on labels, level 1.

  module MX₁ {Γ' : CTw N3 d'} {A' B' : DTw N3 Γ'} (e : Cv N3 Γ' A' B') (σ : Thᵉ N1 (suc d')) (c : ⊤)
            (y : LvlR.CL (sndᵉ (fstᵉ (fstᵉ (ext N3 Γ' A')))) σ c) where
    M1 : _
    M1 = c-snd (LvlEq.mLp (sndᵉ (fstᵉ (fstᵉ (χmc N3 {Γ = Γ'} {A'} {B'} e)))) σ c y)
    M3 : _
    M3 = M1

  χmL₁ : {Γ' : CTw N3 d'} {A' B' : DTw N3 Γ'} (e : Cv N3 Γ' A' B') (σ : Thᵉ N1 (suc d')) (c : ⊤) (y : LvlR.CL (sndᵉ (fstᵉ (fstᵉ (ext N3 Γ' A')))) σ c)
       → CoeOf (snd (LvlM.mL (sndᵉ (fstᵉ (fstᵉ (χc N3 {Γ = Γ'} {A'} {B'} e)))) σ c y)) (snd (LvlM.mL (sndᵉ (fstᵉ (fstᵉ (χm N3 {Γ = Γ'} {A'} {B'} e)))) σ c y))
  χmL₁ {Γ'} {A'} {B'} e σ c y = MX₁.M3 {Γ'} {A'} {B'} e σ c y

  χcLc₁ : {Γ' : CTw N3 d'} {A' B' : DTw N3 Γ'} (e : Cv N3 Γ' A' B') (σ : Thᵉ N1 (suc d')) (c : ⊤) (y : LvlR.CL (sndᵉ (fstᵉ (fstᵉ (ext N3 Γ' A')))) σ c)
        → CoeOf (snd (LvlM.mL (sndᵉ (fstᵉ (fstᵉ (χc N3 {Γ = Γ'} {A'} {B'} e)))) σ c y)) (snd y)
  χcLc₁ e σ c y = c-co _ _

  ι▷∘L₁ : (Γ : CTw N3 d) (A : DTw N3 Γ) {Δ : CTw N3 d'} (g : CMap N3 Δ (ext N3 (Restr.Rτ₃ τ Γ) (Restr.RτD₃ τ Γ A)))
          (σ : Thᵉ N1 (suc d')) (c : ⊤) (y : LvlR.CL (sndᵉ (fstᵉ (fstᵉ Δ))) σ c)
        → CoeOf (snd (LvlM.mL (sndᵉ (fstᵉ (fstᵉ (cm∘ N3 (IX.ι▷ τ Γ A) g)))) σ c y)) (snd (LvlM.mL (sndᵉ (fstᵉ (fstᵉ g))) σ c y))
  ι▷∘L₁ Γ A g σ c y = cmk reflᶠ reflᶠ

  up∘L₁ : {Γ' Γ₁ : CTw N3 d'} (ι : CMap N3 Γ' Γ₁) (B : DTw N3 Γ₁) {Δ : CTw N3 d'} (g : CMap N3 Δ (ext N3 Γ' (rx N3 ι B)))
          (σ : Thᵉ N1 (suc d')) (c : ⊤) (y : LvlR.CL (sndᵉ (fstᵉ (fstᵉ Δ))) σ c)
        → CoeOf (snd (LvlM.mL (sndᵉ (fstᵉ (fstᵉ (cm∘ N3 (upm N3 ι B) g)))) σ c y)) (snd (LvlM.mL (sndᵉ (fstᵉ (fstᵉ g))) σ c y))
  up∘L₁ ι B g σ c y = cmk reflᶠ reflᶠ

  module ML₁ {Γ' : CTw N3 d'} {Γ : CTw N3 d} (ι : CMap N3 Γ' (Restr.Rτ₃ τ Γ)) {A' : DTw N3 Γ'} {A : DTw N3 Γ}
           (e : Cv N3 Γ' A' (rx N3 ι (Restr.RτD₃ τ Γ A))) (σ : Thᵉ N1 (suc d')) (c : ⊤) (y : LvlR.CL (sndᵉ (fstᵉ (fstᵉ (ext N3 Γ' A')))) σ c) where
    L0 : _
    L0 = ι▷∘L₁ Γ A (cm∘ N3 (upm N3 ι (Restr.RτD₃ τ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (Restr.RτD₃ τ Γ A)} e)) σ c y
    L1 : _
    L1 = up∘L₁ ι (Restr.RτD₃ τ Γ A) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (Restr.RτD₃ τ Γ A)} e) σ c y
    L2 : _
    L2 = c-inv (χmL₁ {Γ'} {A'} {rx N3 ι (Restr.RτD₃ τ Γ A)} e σ c y)
    L3 : _
    L3 = χcLc₁ {Γ'} {A'} {rx N3 ι (Restr.RτD₃ τ Γ A)} e σ c y
    L01 : _
    L01 = c-∘ L0 L1
    L23 : _
    L23 = c-∘ L2 L3
    L4 : _
    L4 = c-∘ L01 L23

  stepL₁ : {Γ' : CTw N3 d'} {Γ : CTw N3 d} (ι : CMap N3 Γ' (Restr.Rτ₃ τ Γ)) {A' : DTw N3 Γ'} {A : DTw N3 Γ}
           (e : Cv N3 Γ' A' (rx N3 ι (Restr.RτD₃ τ Γ A))) (σ : Thᵉ N1 (suc d')) (c : ⊤) (y : LvlR.CL (sndᵉ (fstᵉ (fstᵉ (ext N3 Γ' A')))) σ c)
         → CoeOf (snd y) (snd (LvlM.mL (sndᵉ (fstᵉ (fstᵉ (cm∘ N3 (IX.ι▷ τ Γ A) (cm∘ N3 (upm N3 ι (Restr.RτD₃ τ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (Restr.RτD₃ τ Γ A)} e)))))) σ c y))
  stepL₁ {Γ'} {Γ} ι {A'} {A} e σ c y = c-inv (ML₁.L4 {Γ'} {Γ} ι {A'} {A} e σ c y)

  ----------------------------------------------------------------------
  -- The steps against any closure (with labels) joined to the image by
  -- an outer path, at any name v of the step (v ≡ᵉ the step).

  stepPS₂ : {Γ' : CTw N3 d'} {Γ : CTw N3 d} (ι : CMap N3 Γ' (Restr.Rτ₃ τ Γ)) {A' : DTw N3 Γ'} {A : DTw N3 Γ}
           (e : Cv N3 Γ' A' (rx N3 ι (Restr.RτD₃ τ Γ A))) {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d')) (c : CS N2 (fstᵉ (ext N3 Γ' A')) σ)
           {P : Σ (CS N2 (fstᵉ Γ) (τ ⊙ᵉ σ)) (DSk N2 (fstᵉ Γ) (fstᵉ A) (τ ⊙ᵉ σ))}
           (v : CMap N3 (ext N3 Γ' A') (Restr.Rτ₃ τ (ext N3 Γ A))) → v ≡ᵉ (cm∘ N3 (IX.ι▷ τ Γ A) (cm∘ N3 (upm N3 ι (Restr.RτD₃ τ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (Restr.RτD₃ τ Γ A)} e))) → P ≡ᶠ cmS N2 (fstᵉ v) σ c
         → DCoX N2 {Γ = (fstᵉ Γ')} {(fstᵉ Γ)} {(fstᵉ A')} {(fstᵉ A)} {m} {σ} {τ ⊙ᵉ σ} {fst c} {fst P} (snd c) (snd P)
  stepPS₂ {Γ'} {Γ} ι {A'} {A} e σ c .(cm∘ N3 (IX.ι▷ τ Γ A) (cm∘ N3 (upm N3 ι (Restr.RτD₃ τ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (Restr.RτD₃ τ Γ A)} e))) reflᵉ reflᶠ = stepS₂ {Γ'} {Γ} ι {A'} {A} e σ c

  stepPS₁ : {Γ' : CTw N3 d'} {Γ : CTw N3 d} (ι : CMap N3 Γ' (Restr.Rτ₃ τ Γ)) {A' : DTw N3 Γ'} {A : DTw N3 Γ}
           (e : Cv N3 Γ' A' (rx N3 ι (Restr.RτD₃ τ Γ A))) {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d')) (c : CS N1 (fstᵉ (fstᵉ (ext N3 Γ' A'))) σ)
           {P : Σ (CS N1 (fstᵉ (fstᵉ Γ)) (τ ⊙ᵉ σ)) (DSk N1 (fstᵉ (fstᵉ Γ)) (fstᵉ (fstᵉ A)) (τ ⊙ᵉ σ))}
           (v : CMap N3 (ext N3 Γ' A') (Restr.Rτ₃ τ (ext N3 Γ A))) → v ≡ᵉ (cm∘ N3 (IX.ι▷ τ Γ A) (cm∘ N3 (upm N3 ι (Restr.RτD₃ τ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (Restr.RτD₃ τ Γ A)} e))) → P ≡ᶠ cmS N1 (fstᵉ (fstᵉ v)) σ c
         → DCoX N1 {Γ = (fstᵉ (fstᵉ Γ'))} {(fstᵉ (fstᵉ Γ))} {(fstᵉ (fstᵉ A'))} {(fstᵉ (fstᵉ A))} {m} {σ} {τ ⊙ᵉ σ} {fst c} {fst P} (snd c) (snd P)
  stepPS₁ {Γ'} {Γ} ι {A'} {A} e σ c .(cm∘ N3 (IX.ι▷ τ Γ A) (cm∘ N3 (upm N3 ι (Restr.RτD₃ τ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (Restr.RτD₃ τ Γ A)} e))) reflᵉ reflᶠ = stepS₁ {Γ'} {Γ} ι {A'} {A} e σ c

  stepPL₃ : {Γ' : CTw N3 d'} {Γ : CTw N3 d} (ι : CMap N3 Γ' (Restr.Rτ₃ τ Γ)) {A' : DTw N3 Γ'} {A : DTw N3 Γ}
           (e : Cv N3 Γ' A' (rx N3 ι (Restr.RτD₃ τ Γ A))) (σ : Thᵉ N3 (suc d')) (c : CS N2 (fstᵉ (ext N3 Γ' A')) σ) (y : LvlR.CL (sndᵉ (ext N3 Γ' A')) σ c) {u : Σ (CS N2 (fstᵉ (ext N3 Γ A)) (τ ⊙ᵉ σ)) (λ c' → LvlR.CL (sndᵉ (ext N3 Γ A)) (τ ⊙ᵉ σ) c')}
           (v : CMap N3 (ext N3 Γ' A') (Restr.Rτ₃ τ (ext N3 Γ A))) → v ≡ᵉ (cm∘ N3 (IX.ι▷ τ Γ A) (cm∘ N3 (upm N3 ι (Restr.RτD₃ τ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (Restr.RτD₃ τ Γ A)} e))) → u ≡ᶠ (cmS N2 (fstᵉ v) σ c , LvlM.mL (sndᵉ v) σ c y)
         → CoeOf (snd y) (snd (snd u))
  stepPL₃ {Γ'} {Γ} ι {A'} {A} e σ c y .(cm∘ N3 (IX.ι▷ τ Γ A) (cm∘ N3 (upm N3 ι (Restr.RτD₃ τ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (Restr.RτD₃ τ Γ A)} e))) reflᵉ reflᶠ = stepL₃ {Γ'} {Γ} ι {A'} {A} e σ c y

  stepPL₂ : {Γ' : CTw N3 d'} {Γ : CTw N3 d} (ι : CMap N3 Γ' (Restr.Rτ₃ τ Γ)) {A' : DTw N3 Γ'} {A : DTw N3 Γ}
           (e : Cv N3 Γ' A' (rx N3 ι (Restr.RτD₃ τ Γ A))) (σ : Thᵉ N2 (suc d')) (c : CS N1 (fstᵉ (fstᵉ (ext N3 Γ' A'))) σ) (y : LvlR.CL (sndᵉ (fstᵉ (ext N3 Γ' A'))) σ c) {u : Σ (CS N1 (fstᵉ (fstᵉ (ext N3 Γ A))) (τ ⊙ᵉ σ)) (λ c' → LvlR.CL (sndᵉ (fstᵉ (ext N3 Γ A))) (τ ⊙ᵉ σ) c')}
           (v : CMap N3 (ext N3 Γ' A') (Restr.Rτ₃ τ (ext N3 Γ A))) → v ≡ᵉ (cm∘ N3 (IX.ι▷ τ Γ A) (cm∘ N3 (upm N3 ι (Restr.RτD₃ τ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (Restr.RτD₃ τ Γ A)} e))) → u ≡ᶠ (cmS N1 (fstᵉ (fstᵉ v)) σ c , LvlM.mL (sndᵉ (fstᵉ v)) σ c y)
         → CoeOf (snd y) (snd (snd u))
  stepPL₂ {Γ'} {Γ} ι {A'} {A} e σ c y .(cm∘ N3 (IX.ι▷ τ Γ A) (cm∘ N3 (upm N3 ι (Restr.RτD₃ τ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (Restr.RτD₃ τ Γ A)} e))) reflᵉ reflᶠ = stepL₂ {Γ'} {Γ} ι {A'} {A} e σ c y

  stepPL₁ : {Γ' : CTw N3 d'} {Γ : CTw N3 d} (ι : CMap N3 Γ' (Restr.Rτ₃ τ Γ)) {A' : DTw N3 Γ'} {A : DTw N3 Γ}
           (e : Cv N3 Γ' A' (rx N3 ι (Restr.RτD₃ τ Γ A))) (σ : Thᵉ N1 (suc d')) (c : ⊤) (y : LvlR.CL (sndᵉ (fstᵉ (fstᵉ (ext N3 Γ' A')))) σ c) {u : LvlR.CL (sndᵉ (fstᵉ (fstᵉ (ext N3 Γ A)))) (τ ⊙ᵉ σ) tt}
           (v : CMap N3 (ext N3 Γ' A') (Restr.Rτ₃ τ (ext N3 Γ A))) → v ≡ᵉ (cm∘ N3 (IX.ι▷ τ Γ A) (cm∘ N3 (upm N3 ι (Restr.RτD₃ τ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (Restr.RτD₃ τ Γ A)} e))) → u ≡ᶠ LvlM.mL (sndᵉ (fstᵉ (fstᵉ v))) σ c y
         → CoeOf (snd y) (snd u)
  stepPL₁ {Γ'} {Γ} ι {A'} {A} e σ c y .(cm∘ N3 (IX.ι▷ τ Γ A) (cm∘ N3 (upm N3 ι (Restr.RτD₃ τ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (Restr.RτD₃ τ Γ A)} e))) reflᵉ reflᶠ = stepL₁ {Γ'} {Γ} ι {A'} {A} e σ c y
