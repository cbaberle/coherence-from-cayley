{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- The label of a composite at a triangle: lemmas that strip coercions and
-- substitutions from it, over arbitrary towers, maps, and terms.
--
-- A level-1 boundary over a triangle (σ : Δ² → Δ^d) is
-- (tt , (z₀ , (z₁ , (z₂ , tt)))), its type non-dependent; a level-2
-- boundary is (q , ((r₀₁ , (r₀₂ , tt)) , ((r₁₂ , tt) , (tt , tt)))),
-- q a level-1 boundary and the edge letters' types depending on q.  So
-- level-2 boundaries are related componentwise: q by ≅ᶠ, and each edge
-- letter by ≅ᶠ; the congruence cmp2Cong matches q first, which makes the
-- edge letters' types equal.
--
--   dskV3≅, φ≅T, dskcoe≅T
--                 level-1 boundaries over a triangle: componentwise ≅;
--                 φ moves each vertex letter by φL; the boundary of a
--                 coerced level-1 term is ≅ the term's own;
--   φV₂≅, φE01₂≅ …, dskcoeV₂≅, dskcoeE01₂≅ …
--                 the same for the lower part and the three edge letters
--                 of a level-2 boundary (φ₁ is a coercion of φ at level
--                 1; dsk keeps dres-dsk's coercion at each edge);
--   lab2≅         the label of Composition.Step02's section L2.mc₂ is ≅ the
--                 level-2 composition input at its arguments (one coeᶠ,
--                 along the transfer E: E abstract here, the opaque
--                 Composition.Main.tr2ᵒ at the instance);
--   cmpCong₁      a level-1 composition input (C1.LComp1) respects ≅ in
--                 all its arguments, over any objects;
--   cmp2Cong      a level-2 composition input (C2.LComp2) likewise, the
--                 boundaries componentwise;
--   mLcong        a map's label at related skeleta and labels: the way to
--                 compare two readings of a projection's label (comparing
--                 the whole labels whnfs them deep into the nerve).
------------------------------------------------------------------------

module Cayley.Comparison.Model.Letters.TriangleComposition.Step03 where

open import Agda.Builtin.Sigma
open import Agda.Builtin.Unit
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; _≡ᵉ_ ; reflᵉ ; _≡ᶠ_ ; reflᶠ ; Thᵉ ; done ; keep ; skip)
open import Cayley.Comparison.Model.OuterSigma using (fstᵉ ; sndᵉ)
open import Cayley.Comparison.Model.Contexts using (CTw ; DTw ; CS ; DSk ; module LvlR)
open import Cayley.Comparison.Model.Terms using (DSec ; dsk ; ext ; ε)
open import Cayley.Comparison.Model.Reindexing using (CMap ; rx ; φ ; φ-nat ; module RxStep ; module LvlM)
open import Cayley.Comparison.Model.Conversions.Base using (Cv ; coeT)
open import Cayley.Comparison.Model.SectionMaps using (prod)
open import Cayley.Comparison.Model.Interpretation.Composition using (module CompM)
open import Cayley.Comparison.Model.Nerve.Base using (module NvIx)
open NvIx
open import Cayley.Comparison.Model.Letters.Composition.Step01 using (module C1)
open import Cayley.Comparison.Model.Letters.Composition.Step02 using (module C2)
open import Cayley.Comparison.Model.Triangle.Generic using (_≅ᶠ_ ; hᶠ ; ≅refl ; ≅sym ; ≅tr ; coe≅ ; co≅)

------------------------------------------------------------------------
-- Level-1 boundaries over a triangle.

u0 u1 u2 : Thᵉ ₑ1 ₑ3
u0 = keep (skip (skip done))
u1 = skip (keep (skip done))
u2 = skip (skip (keep done))

dskV3≅ : {T₀ T₀' T₁ T₁' T₂ T₂' : Set} {q q' : ⊤} {r₀ : T₀} {r₀' : T₀'} {r₁ : T₁} {r₁' : T₁'} {r₂ : T₂} {r₂' : T₂'}
       → r₀ ≅ᶠ r₀' → r₁ ≅ᶠ r₁' → r₂ ≅ᶠ r₂'
       → _≅ᶠ_ {Σ ⊤ (λ _ → Σ T₀ (λ _ → Σ T₁ (λ _ → Σ T₂ (λ _ → ⊤))))} {Σ ⊤ (λ _ → Σ T₀' (λ _ → Σ T₁' (λ _ → Σ T₂' (λ _ → ⊤))))}
              (q , (r₀ , (r₁ , (r₂ , tt)))) (q' , (r₀' , (r₁' , (r₂' , tt))))
dskV3≅ (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) = hᶠ reflᶠ reflᶠ

φ≅T : {d : ℕᵉ} {Δ Γ : CTw ₑ1 d} (f : CMap ₑ1 Δ Γ) (A : DTw ₑ1 Γ)
      (σ : Thᵉ ₑ3 (suc d)) (s : CS ₑ1 Δ σ) (q : DSk ₑ1 Δ (rx ₑ1 f A) σ s)
    → φ ₑ1 f A σ s q ≅ᶠ q
φ≅T f A σ s (q , (z₀ , (z₁ , (z₂ , _)))) =
  dskV3≅ (≅sym (co≅ (RxStep.φL-c zero (rx zero) (φ zero) (φ-nat zero) f A σ s q u0 z₀)))
         (≅sym (co≅ (RxStep.φL-c zero (rx zero) (φ zero) (φ-nat zero) f A σ s q u1 z₁)))
         (≅sym (co≅ (RxStep.φL-c zero (rx zero) (φ zero) (φ-nat zero) f A σ s q u2 z₂)))

dskcoe≅T : {d : ℕᵉ} {Γ : CTw ₑ1 d} {A B : DTw ₑ1 Γ} (e : Cv ₑ1 Γ A B) (t : DSec ₑ1 Γ A)
           (T : DSec ₑ1 Γ B) → T ≡ᵉ coeT ₑ1 {Γ = Γ} {A} {B} e t
         → (σ : Thᵉ ₑ3 (suc d)) (s : CS ₑ1 Γ σ)
         → dsk ₑ1 Γ B T σ s ≅ᶠ dsk ₑ1 Γ A t σ s
dskcoe≅T e t _ reflᵉ σ s = dskV3≅ (≅sym (coe≅ _ _)) (≅sym (coe≅ _ _)) (≅sym (coe≅ _ _))

------------------------------------------------------------------------
-- Level-2 boundaries over a triangle: the lower part and the three
-- edge letters.

φV₂≅ : {d : ℕᵉ} {Δ Γ : CTw ₑ2 d} (f : CMap ₑ2 Δ Γ) (A : DTw ₑ2 Γ)
       (σ : Thᵉ ₑ3 (suc d)) (s : CS ₑ2 Δ σ) (R : DSk ₑ2 Δ (rx ₑ2 f A) σ s)
     → fst (φ ₑ2 f A σ s R) ≅ᶠ fst R
φV₂≅ {Δ = Δ} f A σ s R =
  ≅tr (≅sym (coe≅ _ _)) (φ≅T (fstᵉ f) (fstᵉ A) σ (LvlR.dec (sndᵉ Δ) σ s) (fst R))

φE01₂≅ : {d : ℕᵉ} {Δ Γ : CTw ₑ2 d} (f : CMap ₑ2 Δ Γ) (A : DTw ₑ2 Γ)
         (σ : Thᵉ ₑ3 (suc d)) (s : CS ₑ2 Δ σ) (R : DSk ₑ2 Δ (rx ₑ2 f A) σ s)
       → fst (fst (snd (φ ₑ2 f A σ s R))) ≅ᶠ fst (fst (snd R))
φE01₂≅ f A σ s R = ≅sym (co≅ (RxStep.φL-c ₑ1 (rx ₑ1) (φ ₑ1) (φ-nat ₑ1) f A σ s (fst R) e01 (fst (fst (snd R)))))

φE02₂≅ : {d : ℕᵉ} {Δ Γ : CTw ₑ2 d} (f : CMap ₑ2 Δ Γ) (A : DTw ₑ2 Γ)
         (σ : Thᵉ ₑ3 (suc d)) (s : CS ₑ2 Δ σ) (R : DSk ₑ2 Δ (rx ₑ2 f A) σ s)
       → fst (snd (fst (snd (φ ₑ2 f A σ s R)))) ≅ᶠ fst (snd (fst (snd R)))
φE02₂≅ f A σ s R = ≅sym (co≅ (RxStep.φL-c ₑ1 (rx ₑ1) (φ ₑ1) (φ-nat ₑ1) f A σ s (fst R) e02 (fst (snd (fst (snd R))))))

φE12₂≅ : {d : ℕᵉ} {Δ Γ : CTw ₑ2 d} (f : CMap ₑ2 Δ Γ) (A : DTw ₑ2 Γ)
         (σ : Thᵉ ₑ3 (suc d)) (s : CS ₑ2 Δ σ) (R : DSk ₑ2 Δ (rx ₑ2 f A) σ s)
       → fst (fst (snd (snd (φ ₑ2 f A σ s R)))) ≅ᶠ fst (fst (snd (snd R)))
φE12₂≅ f A σ s R = ≅sym (co≅ (RxStep.φL-c ₑ1 (rx ₑ1) (φ ₑ1) (φ-nat ₑ1) f A σ s (fst R) e12 (fst (fst (snd (snd R))))))

-- The boundary of a coerced level-2 term: lower part and edge letters.

dskcoeV₂≅ : {d : ℕᵉ} {Γ : CTw ₑ2 d} {A B : DTw ₑ2 Γ} (e : Cv ₑ2 Γ A B) (t : DSec ₑ2 Γ A)
            (T : DSec ₑ2 Γ B) → T ≡ᵉ coeT ₑ2 {Γ = Γ} {A} {B} e t
          → (σ : Thᵉ ₑ3 (suc d)) (s : CS ₑ2 Γ σ)
          → fst (dsk ₑ2 Γ B T σ s) ≅ᶠ fst (dsk ₑ2 Γ A t σ s)
dskcoeV₂≅ {Γ = Γ} {A} {B} e t _ reflᵉ σ s =
  dskcoe≅T {Γ = fstᵉ Γ} {fstᵉ A} {fstᵉ B} (fstᵉ e) (fstᵉ t) (coeT ₑ1 (fstᵉ e) (fstᵉ t)) reflᵉ σ (LvlR.dec (sndᵉ Γ) σ s)

dskcoeE01₂≅ : {d : ℕᵉ} {Γ : CTw ₑ2 d} {A B : DTw ₑ2 Γ} (e : Cv ₑ2 Γ A B) (t : DSec ₑ2 Γ A)
              (T : DSec ₑ2 Γ B) → T ≡ᵉ coeT ₑ2 {Γ = Γ} {A} {B} e t
            → (σ : Thᵉ ₑ3 (suc d)) (s : CS ₑ2 Γ σ)
            → fst (fst (snd (dsk ₑ2 Γ B T σ s))) ≅ᶠ fst (fst (snd (dsk ₑ2 Γ A t σ s)))
dskcoeE01₂≅ e t _ reflᵉ σ s =
  ≅tr (≅sym (coe≅ _ _)) (≅tr (≅sym (coe≅ _ _)) (≅tr (≅sym (coe≅ _ _)) (coe≅ _ _)))

dskcoeE02₂≅ : {d : ℕᵉ} {Γ : CTw ₑ2 d} {A B : DTw ₑ2 Γ} (e : Cv ₑ2 Γ A B) (t : DSec ₑ2 Γ A)
              (T : DSec ₑ2 Γ B) → T ≡ᵉ coeT ₑ2 {Γ = Γ} {A} {B} e t
            → (σ : Thᵉ ₑ3 (suc d)) (s : CS ₑ2 Γ σ)
            → fst (snd (fst (snd (dsk ₑ2 Γ B T σ s)))) ≅ᶠ fst (snd (fst (snd (dsk ₑ2 Γ A t σ s))))
dskcoeE02₂≅ e t _ reflᵉ σ s =
  ≅tr (≅sym (coe≅ _ _)) (≅tr (≅sym (coe≅ _ _)) (≅tr (≅sym (coe≅ _ _)) (coe≅ _ _)))

dskcoeE12₂≅ : {d : ℕᵉ} {Γ : CTw ₑ2 d} {A B : DTw ₑ2 Γ} (e : Cv ₑ2 Γ A B) (t : DSec ₑ2 Γ A)
              (T : DSec ₑ2 Γ B) → T ≡ᵉ coeT ₑ2 {Γ = Γ} {A} {B} e t
            → (σ : Thᵉ ₑ3 (suc d)) (s : CS ₑ2 Γ σ)
            → fst (fst (snd (snd (dsk ₑ2 Γ B T σ s)))) ≅ᶠ fst (fst (snd (snd (dsk ₑ2 Γ A t σ s))))
dskcoeE12₂≅ e t _ reflᵉ σ s =
  ≅tr (≅sym (coe≅ _ _)) (≅tr (≅sym (coe≅ _ _)) (≅tr (≅sym (coe≅ _ _)) (coe≅ _ _)))

------------------------------------------------------------------------
-- A level-1 composition input respects ≅ in all its arguments.

module LC1 {d : ℕᵉ} (O₂ : DTw ₑ2 (ε ₑ2 {d}))
           (H₂ : DTw ₑ2 (prod ₑ2 (ext ₑ2 (ε ₑ2) O₂) (ext ₑ2 (ε ₑ2) O₂)))
           (mv' : (v : Thᵉ ₑ1 (suc d)) (la lb lc : LvlR.CL (sndᵉ (ext ₑ1 (ε ₑ1) (fstᵉ O₂))) v tt)
                → sndᵉ (fstᵉ H₂) v tt (lb , lc) tt → sndᵉ (fstᵉ H₂) v tt (la , lb) tt → sndᵉ (fstᵉ H₂) v tt (la , lc) tt) where

  CS1 : Thᵉ ₑ2 (suc d) → Set
  CS1 σ = LvlR.CS' (sndᵉ (ext ₑ1 (ε ₑ1) (fstᵉ O₂))) σ

  CL1 : (σ : Thᵉ ₑ2 (suc d)) → CS1 σ → Set
  CL1 σ C = LvlR.CL (sndᵉ (ext ₑ2 (ε ₑ2) O₂)) σ C

  BD1 : (σ : Thᵉ ₑ2 (suc d)) → CS1 σ → CS1 σ → Set
  BD1 σ C C' = DSk ₑ1 (prod ₑ1 (ext ₑ1 (ε ₑ1) (fstᵉ O₂)) (ext ₑ1 (ε ₑ1) (fstᵉ O₂))) (fstᵉ H₂) σ (C , C')

  cmpCong₁ : (f : C1.LComp1 O₂ H₂ mv') (σ : Thᵉ ₑ2 (suc d)) {Ca Ca' Cb Cb' Cc Cc' : CS1 σ}
           → Ca ≡ᶠ Ca' → Cb ≡ᶠ Cb' → Cc ≡ᶠ Cc'
           → {La : CL1 σ Ca} {La' : CL1 σ Ca'} → La ≅ᶠ La'
           → {Lb : CL1 σ Cb} {Lb' : CL1 σ Cb'} → Lb ≅ᶠ Lb'
           → {Lc : CL1 σ Cc} {Lc' : CL1 σ Cc'} → Lc ≅ᶠ Lc'
           → {R₂₃ : BD1 σ Cb Cc} {R₂₃' : BD1 σ Cb' Cc'} → R₂₃ ≅ᶠ R₂₃'
           → {R₁₂ : BD1 σ Ca Cb} {R₁₂' : BD1 σ Ca' Cb'} → R₁₂ ≅ᶠ R₁₂'
           → {u : sndᵉ H₂ σ (Cb , Cc) (Lb , Lc) R₂₃} {u' : sndᵉ H₂ σ (Cb' , Cc') (Lb' , Lc') R₂₃'} → u ≅ᶠ u'
           → {v : sndᵉ H₂ σ (Ca , Cb) (La , Lb) R₁₂} {v' : sndᵉ H₂ σ (Ca' , Cb') (La' , Lb') R₁₂'} → v ≅ᶠ v'
           → f σ Ca Cb Cc La Lb Lc R₂₃ R₁₂ u v ≅ᶠ f σ Ca' Cb' Cc' La' Lb' Lc' R₂₃' R₁₂' u' v'
  cmpCong₁ f σ reflᶠ reflᶠ reflᶠ (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ)
           (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) = ≅refl

------------------------------------------------------------------------
-- The label of the level-3 section, and a level-2 composition input
-- respects ≅ in all its arguments (boundaries componentwise).

module LC2 {d : ℕᵉ} (O₃ : DTw ₑ3 (ε ₑ3 {d}))
           (H₃ : DTw ₑ3 (prod ₑ3 (ext ₑ3 (ε ₑ3) O₃) (ext ₑ3 (ε ₑ3) O₃)))
           (mv' : (v : Thᵉ ₑ1 (suc d)) (la lb lc : LvlR.CL (sndᵉ (ext ₑ1 (ε ₑ1) (fstᵉ (fstᵉ O₃)))) v tt)
                → sndᵉ (fstᵉ (fstᵉ H₃)) v tt (lb , lc) tt → sndᵉ (fstᵉ (fstᵉ H₃)) v tt (la , lb) tt
                → sndᵉ (fstᵉ (fstᵉ H₃)) v tt (la , lc) tt)
           (cmp : C1.LComp1 (fstᵉ O₃) (fstᵉ H₃) mv') where

  lab2≅ : (cmp2 : C2.LComp2 O₃ H₃ mv' cmp) (E : C2.Tr2Ty O₃ H₃ mv' cmp)
          (σ : Thᵉ ₑ3 (suc d)) (s : CS ₑ2 (fstᵉ (CompM.G O₃ H₃)) σ) (x : LvlR.CL (sndᵉ (CompM.G O₃ H₃)) σ s)
        → sndᵉ (C2.L2.mc₂ O₃ H₃ mv' cmp cmp2 E) σ s x ≅ᶠ cmp2 σ _ _ _ _ _ _ _ _ (snd (fst x)) (snd x)
  lab2≅ cmp2 E σ s x = ≅sym (coe≅ _ _)

  CS2 : Thᵉ ₑ3 (suc d) → Set
  CS2 σ = LvlR.CS' (sndᵉ (ext ₑ2 (ε ₑ2) (fstᵉ O₃))) σ

  CL2 : (σ : Thᵉ ₑ3 (suc d)) → CS2 σ → Set
  CL2 σ C = LvlR.CL (sndᵉ (ext ₑ3 (ε ₑ3) O₃)) σ C

  BD2 : (σ : Thᵉ ₑ3 (suc d)) → CS2 σ → CS2 σ → Set
  BD2 σ C C' = DSk ₑ2 (prod ₑ2 (ext ₑ2 (ε ₑ2) (fstᵉ O₃)) (ext ₑ2 (ε ₑ2) (fstᵉ O₃))) (fstᵉ H₃) σ (C , C')

  cmp2Cong : (f : C2.LComp2 O₃ H₃ mv' cmp) (σ : Thᵉ ₑ3 (suc d)) {Ca Ca' Cb Cb' Cc Cc' : CS2 σ}
           → Ca ≡ᶠ Ca' → Cb ≡ᶠ Cb' → Cc ≡ᶠ Cc'
           → {La : CL2 σ Ca} {La' : CL2 σ Ca'} → La ≅ᶠ La'
           → {Lb : CL2 σ Cb} {Lb' : CL2 σ Cb'} → Lb ≅ᶠ Lb'
           → {Lc : CL2 σ Cc} {Lc' : CL2 σ Cc'} → Lc ≅ᶠ Lc'
           → {R₂₃ : BD2 σ Cb Cc} {R₂₃' : BD2 σ Cb' Cc'}
           → fst R₂₃ ≅ᶠ fst R₂₃' → fst (fst (snd R₂₃)) ≅ᶠ fst (fst (snd R₂₃'))
           → fst (snd (fst (snd R₂₃))) ≅ᶠ fst (snd (fst (snd R₂₃'))) → fst (fst (snd (snd R₂₃))) ≅ᶠ fst (fst (snd (snd R₂₃')))
           → {R₁₂ : BD2 σ Ca Cb} {R₁₂' : BD2 σ Ca' Cb'}
           → fst R₁₂ ≅ᶠ fst R₁₂' → fst (fst (snd R₁₂)) ≅ᶠ fst (fst (snd R₁₂'))
           → fst (snd (fst (snd R₁₂))) ≅ᶠ fst (snd (fst (snd R₁₂'))) → fst (fst (snd (snd R₁₂))) ≅ᶠ fst (fst (snd (snd R₁₂')))
           → {u : sndᵉ H₃ σ (Cb , Cc) (Lb , Lc) R₂₃} {u' : sndᵉ H₃ σ (Cb' , Cc') (Lb' , Lc') R₂₃'} → u ≅ᶠ u'
           → {v : sndᵉ H₃ σ (Ca , Cb) (La , Lb) R₁₂} {v' : sndᵉ H₃ σ (Ca' , Cb') (La' , Lb') R₁₂'} → v ≅ᶠ v'
           → f σ Ca Cb Cc La Lb Lc R₂₃ R₁₂ u v ≅ᶠ f σ Ca' Cb' Cc' La' Lb' Lc' R₂₃' R₁₂' u' v'
  cmp2Cong f σ reflᶠ reflᶠ reflᶠ (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ)
           {R₂₃ = q , ((r₀₁ , (r₀₂ , _)) , ((r₁₂ , _) , _))} {R₂₃' = q' , ((r₀₁' , (r₀₂' , _)) , ((r₁₂' , _) , _))}
           (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ)
           {R₁₂ = p , ((s₀₁ , (s₀₂ , _)) , ((s₁₂ , _) , _))} {R₁₂' = p' , ((s₀₁' , (s₀₂' , _)) , ((s₁₂' , _) , _))}
           (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ)
           (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) = ≅refl

------------------------------------------------------------------------
-- A map's label at related skeleta and labels.

mLcong : (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw (suc k) d} (f : CMap (suc k) Δ Γ) (σ : Thᵉ (suc k) (suc d))
         {s s' : CS k (fstᵉ Δ) σ} → s ≡ᶠ s' → {y : LvlR.CL (sndᵉ Δ) σ s} {y' : LvlR.CL (sndᵉ Δ) σ s'} → y ≅ᶠ y'
       → LvlM.mL (sndᵉ f) σ s y ≅ᶠ LvlM.mL (sndᵉ f) σ s' y'
mLcong k f σ reflᶠ (hᶠ reflᶠ reflᶠ) = ≅refl
