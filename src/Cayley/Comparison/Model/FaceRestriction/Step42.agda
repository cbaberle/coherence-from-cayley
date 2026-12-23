{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- Restriction to a face commutes with variables and with reflexivity.
--
-- Over abstract data and any face τ, with ι := ι▷ Γ A, for any
-- conversion e with the ends of the type clause (written in the
-- spelling of the terms, as in FaceRestriction.Step41):
--
--   rvz e        coe e ((RτS vz) [ι]) ≈t vz                (Teq; TeqH
--                along e: e has the ends of rrx₃ wk, compT and rwk);
--   rrfl e a     coe e (RτS (rfl a)) ≈t rfl (RτS a)         (TeqH along
--                e, e.g. FaceRestriction.Step44's rId Γ A a a);
--   Along.evz    the conversion e for rvz: rrx₃ wk under [ι], compT, and
--                rwk.
--
-- vz and rfl: one c-same per label at each level, both sides coercions
-- of the A-label a (vz) or of refl at a's label at τ ⊙ σ (rfl; the
-- restricted side by c-refl over RτS's label).  As in
-- FaceRestriction.Step41, each link is stated once over abstract K = 3 data
-- in the spelling of the projections, and each level's labels are proved
-- over the K = 3 data.
------------------------------------------------------------------------

module Cayley.Comparison.Model.FaceRestriction.Step42 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; suc ; reflᶠ ; Thᵉ ; _⊙ᵉ_)
open import Cayley.Comparison.Model.OuterSigma using (_,ᵉ_ ; fstᵉ ; sndᵉ)
open import Cayley.Comparison.Model.Contexts using (LvlR ; CTw ; CS ; DTw ; DSk)
open import Cayley.Comparison.Model.Terms using (ext ; DSec)
open import Cayley.Comparison.Model.Reindexing using (CoeOf ; cmk ; c-co ; c-∘ ; c-inv ; c-same ; rx ; cmS ; LvlM)
open import Cayley.Comparison.Model.Substitution using (tx ; wkm ; vz)
open import Cayley.Comparison.Model.IdentityTypes using (IdT)
open import Cayley.Comparison.Model.Reflexivity using (reflT)
open import Cayley.Comparison.Model.Conversions.Base using (Cv ; coeT ; cv-sym ; cv-trans)
open import Cayley.Comparison.Model.Conversions.Step01 using (compT)
open import Cayley.Comparison.Model.Conversions.Step02 using (rxCv)
open import Cayley.Comparison.Model.MapComposition using (cm∘)
open import Cayley.Comparison.Model.Conversions.Relations using (Teq ; rxEq)
open import Cayley.Comparison.Model.FaceRestriction.Restriction using (module Restr)
open import Cayley.Comparison.Model.FaceRestriction.Step03 using (N1 ; N2 ; N3 ; module RI)
open import Cayley.Comparison.Model.FaceRestriction.Step11 using (module IX)
open import Cayley.Comparison.Model.FaceRestriction.Step06 using (module RS)
open import Cayley.Comparison.Model.FaceRestriction.Step22 using (module RT)
open import Cayley.Comparison.Model.FaceRestriction.Step21 using (module RX3)
open import Cayley.Comparison.Model.FaceRestriction.Step19 using (module RZ)
open import Cayley.Comparison.Model.FaceRestriction.Step38 using (c-refl ; module TZ)
open import Cayley.Comparison.Model.FaceRestriction.Step41 using (c-apd ; tx-lab³ ; tx-lab² ; tx-lab¹ ; coeT-lab³ ; coeT-lab² ; coeT-lab¹ ; module UL)

------------------------------------------------------------------------
-- The links, over abstract K = 3 data.

-- vz's label is a coercion of the A-label.
vzLab³ : {d : ℕᵉ} (Γ : CTw N3 d) (A : DTw N3 Γ) (σ : Thᵉ N3 (suc d)) (s : CS N2 (fstᵉ Γ) σ) (q : DSk N2 (fstᵉ Γ) (fstᵉ A) σ s)
         (x : LvlR.CL (sndᵉ Γ) σ s) (a : sndᵉ A σ s x q)
       → CoeOf (sndᵉ (vz N3 Γ A) σ (s , q) (x , a)) a
vzLab³ Γ A σ s q x a = c-co _ _

vzLab² : {d : ℕᵉ} (Γ : CTw N3 d) (A : DTw N3 Γ) (σ : Thᵉ N2 (suc d)) (s : CS N1 (fstᵉ (fstᵉ Γ)) σ)
         (q : DSk N1 (fstᵉ (fstᵉ Γ)) (fstᵉ (fstᵉ A)) σ s) (x : LvlR.CL (sndᵉ (fstᵉ Γ)) σ s) (a : sndᵉ (fstᵉ A) σ s x q)
       → CoeOf (sndᵉ (fstᵉ (vz N3 Γ A)) σ (s , q) (x , a)) a
vzLab² Γ A σ s q x a = c-co _ _

vzLab¹ : {d : ℕᵉ} (Γ : CTw N3 d) (A : DTw N3 Γ) (σ : Thᵉ N1 (suc d)) (x : LvlR.CL (sndᵉ (fstᵉ (fstᵉ Γ))) σ tt)
         (a : sndᵉ (fstᵉ (fstᵉ A)) σ tt x tt)
       → CoeOf (sndᵉ (fstᵉ (fstᵉ (vz N3 Γ A))) σ tt (x , a)) a
vzLab¹ Γ A σ x a = cmk reflᶠ reflᶠ

-- rfl's label is a coercion of refl at the label.
reflLab³ : {d : ℕᵉ} (Γ : CTw N3 d) (A : DTw N3 Γ) (a : DSec N3 Γ A) (σ : Thᵉ N3 (suc d)) (s : CS N2 (fstᵉ Γ) σ)
           (x : LvlR.CL (sndᵉ Γ) σ s)
         → CoeOf (sndᵉ (reflT N3 Γ A a) σ s x) (refl {x = sndᵉ a σ s x})
reflLab³ Γ A a σ s x = c-co _ _

reflLab² : {d : ℕᵉ} (Γ : CTw N3 d) (A : DTw N3 Γ) (a : DSec N3 Γ A) (σ : Thᵉ N2 (suc d)) (s : CS N1 (fstᵉ (fstᵉ Γ)) σ)
           (x : LvlR.CL (sndᵉ (fstᵉ Γ)) σ s)
         → CoeOf (sndᵉ (fstᵉ (reflT N3 Γ A a)) σ s x) (refl {x = sndᵉ (fstᵉ a) σ s x})
reflLab² Γ A a σ s x = c-co _ _

reflLab¹ : {d : ℕᵉ} (Γ : CTw N3 d) (A : DTw N3 Γ) (a : DSec N3 Γ A) (σ : Thᵉ N1 (suc d)) (x : LvlR.CL (sndᵉ (fstᵉ (fstᵉ Γ))) σ tt)
         → CoeOf (sndᵉ (fstᵉ (fstᵉ (reflT N3 Γ A a))) σ tt x) (refl {x = sndᵉ (fstᵉ (fstᵉ a)) σ tt x})
reflLab¹ Γ A a σ x = c-co _ _

module UM {d d' : ℕᵉ} (τ : Thᵉ (suc d') (suc d)) where
  open Restr τ
  open RI τ
  open IX τ
  open RS τ
  open RT τ
  open TZ τ
  open UL τ
  open RX3 τ using (rrx₃)
  open RZ τ using (rwk)

  ----------------------------------------------------------------------
  -- vz.

  module VZ (Γ : CTw N3 d) (A : DTw N3 Γ) where

    lab₁ : (e : Cv N3 (ext N3 (Rτ₃ Γ) (RτD₃ Γ A)) (rx N3 (ι▷ Γ A) (RτD₃ (ext N3 Γ A) (rx N3 (wkm N3 Γ A) A))) (rx N3 (wkm N3 (Rτ₃ Γ) (RτD₃ Γ A)) (RτD₃ Γ A)))
           (σ : Thᵉ N1 (suc d')) (c : ⊤) (y : LvlR.CL (sndᵉ (fstᵉ (fstᵉ (ext N3 (Rτ₃ Γ) (RτD₃ Γ A))))) σ c)
         → CoeOf (sndᵉ (fstᵉ (fstᵉ (vz N3 (Rτ₃ Γ) (RτD₃ Γ A)))) σ c y) (sndᵉ (fstᵉ (fstᵉ (coeT N3 {Γ = ext N3 (Rτ₃ Γ) (RτD₃ Γ A)} {rx N3 (ι▷ Γ A) (RτD₃ (ext N3 Γ A) (rx N3 (wkm N3 Γ A) A))} {rx N3 (wkm N3 (Rτ₃ Γ) (RτD₃ Γ A)) (RτD₃ Γ A)} e (tx N3 {Δ = ext N3 (Rτ₃ Γ) (RτD₃ Γ A)} {Γ = Rτ₃ (ext N3 Γ A)} (ι▷ Γ A) (RτD₃ (ext N3 Γ A) (rx N3 (wkm N3 Γ A) A)) (RτS₃ (ext N3 Γ A) (rx N3 (wkm N3 Γ A) A) (vz N3 Γ A)))))) σ c y)
    lab₁ e σ c (x , a) =
      c-∘ (vzLab¹ (Rτ₃ Γ) (RτD₃ Γ A) σ x a)
          (c-inv (c-∘ (coeT-lab¹ {Γ = ext N3 (Rτ₃ Γ) (RτD₃ Γ A)} {rx N3 (ι▷ Γ A) (RτD₃ (ext N3 Γ A) (rx N3 (wkm N3 Γ A) A))} {rx N3 (wkm N3 (Rτ₃ Γ) (RτD₃ Γ A)) (RτD₃ Γ A)} e (tx N3 {Δ = ext N3 (Rτ₃ Γ) (RτD₃ Γ A)} {Γ = Rτ₃ (ext N3 Γ A)} (ι▷ Γ A) (RτD₃ (ext N3 Γ A) (rx N3 (wkm N3 Γ A) A)) (RτS₃ (ext N3 Γ A) (rx N3 (wkm N3 Γ A) A) (vz N3 Γ A))) σ c (x , a))
                 (c-∘ (tx-lab¹ {Δ = ext N3 (Rτ₃ Γ) (RτD₃ Γ A)} {Γ = Rτ₃ (ext N3 Γ A)} (ι▷ Γ A) (RτD₃ (ext N3 Γ A) (rx N3 (wkm N3 Γ A) A)) (RτS₃ (ext N3 Γ A) (rx N3 (wkm N3 Γ A) A) (vz N3 Γ A)) σ c (x , a))
                      (c-∘ (cmk reflᶠ reflᶠ) (vzLab¹ Γ A (τ ⊙ᵉ σ) x a)))))

    lab₂ : (e : Cv N3 (ext N3 (Rτ₃ Γ) (RτD₃ Γ A)) (rx N3 (ι▷ Γ A) (RτD₃ (ext N3 Γ A) (rx N3 (wkm N3 Γ A) A))) (rx N3 (wkm N3 (Rτ₃ Γ) (RτD₃ Γ A)) (RτD₃ Γ A)))
           (σ : Thᵉ N2 (suc d')) (c : CS N1 (fstᵉ (fstᵉ (ext N3 (Rτ₃ Γ) (RτD₃ Γ A)))) σ) (y : LvlR.CL (sndᵉ (fstᵉ (ext N3 (Rτ₃ Γ) (RτD₃ Γ A)))) σ c)
         → CoeOf (sndᵉ (fstᵉ (vz N3 (Rτ₃ Γ) (RτD₃ Γ A))) σ c y) (sndᵉ (fstᵉ (coeT N3 {Γ = ext N3 (Rτ₃ Γ) (RτD₃ Γ A)} {rx N3 (ι▷ Γ A) (RτD₃ (ext N3 Γ A) (rx N3 (wkm N3 Γ A) A))} {rx N3 (wkm N3 (Rτ₃ Γ) (RτD₃ Γ A)) (RτD₃ Γ A)} e (tx N3 {Δ = ext N3 (Rτ₃ Γ) (RτD₃ Γ A)} {Γ = Rτ₃ (ext N3 Γ A)} (ι▷ Γ A) (RτD₃ (ext N3 Γ A) (rx N3 (wkm N3 Γ A) A)) (RτS₃ (ext N3 Γ A) (rx N3 (wkm N3 Γ A) A) (vz N3 Γ A))))) σ c y)
    lab₂ e σ (s₀ , q) (x , a) =
      c-∘ (vzLab² (Rτ₃ Γ) (RτD₃ Γ A) σ s₀ q x a)
          (c-inv (c-∘ (coeT-lab² {Γ = ext N3 (Rτ₃ Γ) (RτD₃ Γ A)} {rx N3 (ι▷ Γ A) (RτD₃ (ext N3 Γ A) (rx N3 (wkm N3 Γ A) A))} {rx N3 (wkm N3 (Rτ₃ Γ) (RτD₃ Γ A)) (RτD₃ Γ A)} e (tx N3 {Δ = ext N3 (Rτ₃ Γ) (RτD₃ Γ A)} {Γ = Rτ₃ (ext N3 Γ A)} (ι▷ Γ A) (RτD₃ (ext N3 Γ A) (rx N3 (wkm N3 Γ A) A)) (RτS₃ (ext N3 Γ A) (rx N3 (wkm N3 Γ A) A) (vz N3 Γ A))) σ (s₀ , q) (x , a))
                 (c-∘ (tx-lab² {Δ = ext N3 (Rτ₃ Γ) (RτD₃ Γ A)} {Γ = Rτ₃ (ext N3 Γ A)} (ι▷ Γ A) (RτD₃ (ext N3 Γ A) (rx N3 (wkm N3 Γ A) A)) (RτS₃ (ext N3 Γ A) (rx N3 (wkm N3 Γ A) A) (vz N3 Γ A)) σ (s₀ , q) (x , a))
                 (c-∘ (RτS-lab² (ext N3 Γ A) (rx N3 (wkm N3 Γ A) A) (vz N3 Γ A) σ (cmS N1 (fstᵉ (fstᵉ (ι▷ Γ A))) σ (s₀ , q))
                                (LvlM.mL (sndᵉ (fstᵉ (ι▷ Γ A))) σ (s₀ , q) (x , a)))
                 (c-∘ (c-inv (c-apd {C = CS N1 (fstᵉ (fstᵉ (ext N3 Γ A))) (τ ⊙ᵉ σ)} {Y = LvlR.CL (sndᵉ (fstᵉ (ext N3 Γ A))) (τ ⊙ᵉ σ)}
                                    (λ c y → sndᵉ (fstᵉ (vz N3 Γ A)) (τ ⊙ᵉ σ) c y)
                                    {cmS N1 (fstᵉ (fstᵉ (ι▷ Γ A))) σ (s₀ , q)} {s₀ , D1.ρD₁ (fstᵉ (fstᵉ Γ)) (fstᵉ (fstᵉ A)) σ s₀ q} reflᶠ
                                    {LvlM.mL (sndᵉ (fstᵉ (ι▷ Γ A))) σ (s₀ , q) (x , a)} {x , a} reflᶠ))
                      (vzLab² Γ A (τ ⊙ᵉ σ) s₀ (D1.ρD₁ (fstᵉ (fstᵉ Γ)) (fstᵉ (fstᵉ A)) σ s₀ q) x a))))))

    lab₃ : (e : Cv N3 (ext N3 (Rτ₃ Γ) (RτD₃ Γ A)) (rx N3 (ι▷ Γ A) (RτD₃ (ext N3 Γ A) (rx N3 (wkm N3 Γ A) A))) (rx N3 (wkm N3 (Rτ₃ Γ) (RτD₃ Γ A)) (RτD₃ Γ A)))
           (σ : Thᵉ N3 (suc d')) (c : CS N2 (fstᵉ (ext N3 (Rτ₃ Γ) (RτD₃ Γ A))) σ) (y : LvlR.CL (sndᵉ (ext N3 (Rτ₃ Γ) (RτD₃ Γ A))) σ c)
         → CoeOf (sndᵉ (vz N3 (Rτ₃ Γ) (RτD₃ Γ A)) σ c y) (sndᵉ (coeT N3 {Γ = ext N3 (Rτ₃ Γ) (RτD₃ Γ A)} {rx N3 (ι▷ Γ A) (RτD₃ (ext N3 Γ A) (rx N3 (wkm N3 Γ A) A))} {rx N3 (wkm N3 (Rτ₃ Γ) (RτD₃ Γ A)) (RτD₃ Γ A)} e (tx N3 {Δ = ext N3 (Rτ₃ Γ) (RτD₃ Γ A)} {Γ = Rτ₃ (ext N3 Γ A)} (ι▷ Γ A) (RτD₃ (ext N3 Γ A) (rx N3 (wkm N3 Γ A) A)) (RτS₃ (ext N3 Γ A) (rx N3 (wkm N3 Γ A) A) (vz N3 Γ A)))) σ c y)
    lab₃ e σ (s₀ , q) (x , a) =
      c-∘ (vzLab³ (Rτ₃ Γ) (RτD₃ Γ A) σ s₀ q x a)
          (c-inv (c-∘ (coeT-lab³ {Γ = ext N3 (Rτ₃ Γ) (RτD₃ Γ A)} {rx N3 (ι▷ Γ A) (RτD₃ (ext N3 Γ A) (rx N3 (wkm N3 Γ A) A))} {rx N3 (wkm N3 (Rτ₃ Γ) (RτD₃ Γ A)) (RτD₃ Γ A)} e (tx N3 {Δ = ext N3 (Rτ₃ Γ) (RτD₃ Γ A)} {Γ = Rτ₃ (ext N3 Γ A)} (ι▷ Γ A) (RτD₃ (ext N3 Γ A) (rx N3 (wkm N3 Γ A) A)) (RτS₃ (ext N3 Γ A) (rx N3 (wkm N3 Γ A) A) (vz N3 Γ A))) σ (s₀ , q) (x , a))
                 (c-∘ (tx-lab³ {Δ = ext N3 (Rτ₃ Γ) (RτD₃ Γ A)} {Γ = Rτ₃ (ext N3 Γ A)} (ι▷ Γ A) (RτD₃ (ext N3 Γ A) (rx N3 (wkm N3 Γ A) A)) (RτS₃ (ext N3 Γ A) (rx N3 (wkm N3 Γ A) A) (vz N3 Γ A)) σ (s₀ , q) (x , a))
                 (c-∘ (RτS₃-lab (ext N3 Γ A) (rx N3 (wkm N3 Γ A) A) (vz N3 Γ A) σ (cmS N2 (fstᵉ (ι▷ Γ A)) σ (s₀ , q))
                                (LvlM.mL (sndᵉ (ι▷ Γ A)) σ (s₀ , q) (x , a)))
                 (c-∘ (c-inv (c-apd {C = CS N2 (fstᵉ (ext N3 Γ A)) (τ ⊙ᵉ σ)} {Y = LvlR.CL (sndᵉ (ext N3 Γ A)) (τ ⊙ᵉ σ)}
                                    (λ c y → sndᵉ (vz N3 Γ A) (τ ⊙ᵉ σ) c y)
                                    {cmS N2 (fstᵉ (ι▷ Γ A)) σ (s₀ , q)} {s₀ , D2.ρD₂ (fstᵉ Γ) (fstᵉ A) σ s₀ q} reflᶠ
                                    {LvlM.mL (sndᵉ (ι▷ Γ A)) σ (s₀ , q) (x , a)} {x , a} reflᶠ))
                      (vzLab³ Γ A (τ ⊙ᵉ σ) s₀ (D2.ρD₂ (fstᵉ Γ) (fstᵉ A) σ s₀ q) x a))))))

    -- The vz clause.
    rvz : (e : Cv N3 (ext N3 (Rτ₃ Γ) (RτD₃ Γ A)) (rx N3 (ι▷ Γ A) (RτD₃ (ext N3 Γ A) (rx N3 (wkm N3 Γ A) A))) (rx N3 (wkm N3 (Rτ₃ Γ) (RτD₃ Γ A)) (RτD₃ Γ A)))
        → Teq N3 {Γ = ext N3 (Rτ₃ Γ) (RτD₃ Γ A)} {rx N3 (wkm N3 (Rτ₃ Γ) (RτD₃ Γ A)) (RτD₃ Γ A)} (coeT N3 {Γ = ext N3 (Rτ₃ Γ) (RτD₃ Γ A)} {rx N3 (ι▷ Γ A) (RτD₃ (ext N3 Γ A) (rx N3 (wkm N3 Γ A) A))} {rx N3 (wkm N3 (Rτ₃ Γ) (RτD₃ Γ A)) (RτD₃ Γ A)} e (tx N3 {Δ = ext N3 (Rτ₃ Γ) (RτD₃ Γ A)} {Γ = Rτ₃ (ext N3 Γ A)} (ι▷ Γ A) (RτD₃ (ext N3 Γ A) (rx N3 (wkm N3 Γ A) A)) (RτS₃ (ext N3 Γ A) (rx N3 (wkm N3 Γ A) A) (vz N3 Γ A)))) (vz N3 (Rτ₃ Γ) (RτD₃ Γ A))
    rvz e = ((record {} ,ᵉ (λ σ c y → c-same (c-co _ _) (lab₁ e σ c y)))
             ,ᵉ (λ σ c y → c-same (c-co _ _) (lab₂ e σ c y)))
            ,ᵉ (λ σ c y → c-same (c-co _ _) (lab₃ e σ c y))

  ----------------------------------------------------------------------
  -- rfl.

  module RF (Γ : CTw N3 d) (A : DTw N3 Γ) (a : DSec N3 Γ A) where

    lab₁ : (e : Cv N3 (Rτ₃ Γ) (RτD₃ Γ (IdT N3 Γ A a a)) (IdT N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a) (RτS₃ Γ A a))) (σ : Thᵉ N1 (suc d')) (c : ⊤) (x : LvlR.CL (sndᵉ (fstᵉ (fstᵉ (Rτ₃ Γ)))) σ c)
         → CoeOf (sndᵉ (fstᵉ (fstᵉ (reflT N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)))) σ c x) (sndᵉ (fstᵉ (fstᵉ (coeT N3 {Γ = Rτ₃ Γ} {RτD₃ Γ (IdT N3 Γ A a a)} {IdT N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a) (RτS₃ Γ A a)} e (RτS₃ Γ (IdT N3 Γ A a a) (reflT N3 Γ A a))))) σ c x)
    lab₁ e σ c x =
      c-∘ (c-∘ (reflLab¹ (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a) σ x) (c-refl (cmk reflᶠ reflᶠ)))
          (c-inv (c-∘ (coeT-lab¹ {Γ = Rτ₃ Γ} {RτD₃ Γ (IdT N3 Γ A a a)} {IdT N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a) (RτS₃ Γ A a)} e (RτS₃ Γ (IdT N3 Γ A a a) (reflT N3 Γ A a)) σ c x)
                      (c-∘ (cmk reflᶠ reflᶠ) (reflLab¹ Γ A a (τ ⊙ᵉ σ) x))))

    lab₂ : (e : Cv N3 (Rτ₃ Γ) (RτD₃ Γ (IdT N3 Γ A a a)) (IdT N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a) (RτS₃ Γ A a))) (σ : Thᵉ N2 (suc d')) (s : CS N1 (fstᵉ (fstᵉ (Rτ₃ Γ))) σ) (x : LvlR.CL (sndᵉ (fstᵉ (Rτ₃ Γ))) σ s)
         → CoeOf (sndᵉ (fstᵉ (reflT N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a))) σ s x) (sndᵉ (fstᵉ (coeT N3 {Γ = Rτ₃ Γ} {RτD₃ Γ (IdT N3 Γ A a a)} {IdT N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a) (RτS₃ Γ A a)} e (RτS₃ Γ (IdT N3 Γ A a a) (reflT N3 Γ A a)))) σ s x)
    lab₂ e σ s x =
      c-∘ (c-∘ (reflLab² (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a) σ s x) (c-refl (RτS-lab² Γ A a σ s x)))
          (c-inv (c-∘ (coeT-lab² {Γ = Rτ₃ Γ} {RτD₃ Γ (IdT N3 Γ A a a)} {IdT N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a) (RτS₃ Γ A a)} e (RτS₃ Γ (IdT N3 Γ A a a) (reflT N3 Γ A a)) σ s x)
                      (c-∘ (RτS-lab² Γ (IdT N3 Γ A a a) (reflT N3 Γ A a) σ s x) (reflLab² Γ A a (τ ⊙ᵉ σ) s x))))

    lab₃ : (e : Cv N3 (Rτ₃ Γ) (RτD₃ Γ (IdT N3 Γ A a a)) (IdT N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a) (RτS₃ Γ A a))) (σ : Thᵉ N3 (suc d')) (s : CS N2 (fstᵉ (Rτ₃ Γ)) σ) (x : LvlR.CL (sndᵉ (Rτ₃ Γ)) σ s)
         → CoeOf (sndᵉ (reflT N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)) σ s x) (sndᵉ (coeT N3 {Γ = Rτ₃ Γ} {RτD₃ Γ (IdT N3 Γ A a a)} {IdT N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a) (RτS₃ Γ A a)} e (RτS₃ Γ (IdT N3 Γ A a a) (reflT N3 Γ A a))) σ s x)
    lab₃ e σ s x =
      c-∘ (c-∘ (reflLab³ (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a) σ s x) (c-refl (RτS₃-lab Γ A a σ s x)))
          (c-inv (c-∘ (coeT-lab³ {Γ = Rτ₃ Γ} {RτD₃ Γ (IdT N3 Γ A a a)} {IdT N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a) (RτS₃ Γ A a)} e (RτS₃ Γ (IdT N3 Γ A a a) (reflT N3 Γ A a)) σ s x)
                      (c-∘ (RτS₃-lab Γ (IdT N3 Γ A a a) (reflT N3 Γ A a) σ s x) (reflLab³ Γ A a (τ ⊙ᵉ σ) s x))))

    -- The rfl clause.
    rrfl : (e : Cv N3 (Rτ₃ Γ) (RτD₃ Γ (IdT N3 Γ A a a)) (IdT N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a) (RτS₃ Γ A a))) → Teq N3 {Γ = Rτ₃ Γ} {IdT N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a) (RτS₃ Γ A a)} (coeT N3 {Γ = Rτ₃ Γ} {RτD₃ Γ (IdT N3 Γ A a a)} {IdT N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a) (RτS₃ Γ A a)} e (RτS₃ Γ (IdT N3 Γ A a a) (reflT N3 Γ A a))) (reflT N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a))
    rrfl e = ((record {} ,ᵉ (λ σ c x → c-same (c-co _ _) (lab₁ e σ c x)))
              ,ᵉ (λ σ s x → c-same (c-co _ _) (lab₂ e σ s x)))
             ,ᵉ (λ σ s x → c-same (c-co _ _) (lab₃ e σ s x))

  ----------------------------------------------------------------------
  -- The clauses along the type clauses (FaceRestriction.Step40's ΠR₃,
  -- FaceRestriction.Step44's rId, and for vz rrx₃ wk under ι▷, compT and
  -- rwk).

  module Along (Γ : CTw N3 d) (A : DTw N3 Γ) where
    -- The type clause of vz.
    evz : Cv N3 (ext N3 (Rτ₃ Γ) (RτD₃ Γ A)) (rx N3 (ι▷ Γ A) (RτD₃ (ext N3 Γ A) (rx N3 (wkm N3 Γ A) A))) (rx N3 (wkm N3 (Rτ₃ Γ) (RτD₃ Γ A)) (RτD₃ Γ A))
    evz = cv-trans N3 {Γ = ext N3 (Rτ₃ Γ) (RτD₃ Γ A)} {rx N3 (ι▷ Γ A) (RτD₃ (ext N3 Γ A) (rx N3 (wkm N3 Γ A) A))} {rx N3 (ι▷ Γ A) (rx N3 (Rτm₃ (wkm N3 Γ A)) (RτD₃ Γ A))} {rx N3 (wkm N3 (Rτ₃ Γ) (RτD₃ Γ A)) (RτD₃ Γ A)}
            (rxCv N3 (ι▷ Γ A) {RτD₃ (ext N3 Γ A) (rx N3 (wkm N3 Γ A) A)} {rx N3 (Rτm₃ (wkm N3 Γ A)) (RτD₃ Γ A)} (rrx₃ {ext N3 Γ A} {Γ} (wkm N3 Γ A) A))
            (cv-trans N3 {Γ = ext N3 (Rτ₃ Γ) (RτD₃ Γ A)} {rx N3 (ι▷ Γ A) (rx N3 (Rτm₃ (wkm N3 Γ A)) (RτD₃ Γ A))} {rx N3 (cm∘ N3 (Rτm₃ (wkm N3 Γ A)) (ι▷ Γ A)) (RτD₃ Γ A)} {rx N3 (wkm N3 (Rτ₃ Γ) (RτD₃ Γ A)) (RτD₃ Γ A)}
              (cv-sym N3 {Γ = ext N3 (Rτ₃ Γ) (RτD₃ Γ A)} {rx N3 (cm∘ N3 (Rτm₃ (wkm N3 Γ A)) (ι▷ Γ A)) (RτD₃ Γ A)} {rx N3 (ι▷ Γ A) (rx N3 (Rτm₃ (wkm N3 Γ A)) (RτD₃ Γ A))} (compT N3 (Rτm₃ (wkm N3 Γ A)) (ι▷ Γ A) (RτD₃ Γ A)))
              (rxEq N3 {Δ = ext N3 (Rτ₃ Γ) (RτD₃ Γ A)} {Γ = Rτ₃ Γ} {cm∘ N3 (Rτm₃ (wkm N3 Γ A)) (ι▷ Γ A)} {wkm N3 (Rτ₃ Γ) (RτD₃ Γ A)} (rwk Γ A) (RτD₃ Γ A)))
