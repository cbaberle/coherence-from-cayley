{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- At any graph chain, the condition N3 holds in the form that the coherence
-- step takes, as soon as it holds for κ split into lower data and cells.
--
-- Step14 gives the split form.  Both chains use this module.
--
--   unspl   a path of lower data one level up is the pack of its split
--           (pack after Step13.spl is the identity by η);
--   core    a path split along q is q, then the pack of the split path;
--   SpT     the split form of N3, by name (J on h, opaque): the composite
--           κ⁺ : canLow Z ≡ fst u1, split at the canonical side
--           (Step13.canSp), is the Σ-path of κs and κ′s;
--   N3of    CoherenceState.Step12's N3T at Ω, from SpT and
--           Ω ≡ ap canLow e1 ∙ (κ⁺ ∙ sym (ap fst N2)), for κs, κ′s equal to
--           ω, κ′ (eω, eκ): J on h, e1, P, eω and eκ; then core at
--           ap fst canExtᴴ, and CoherenceState.Step03's ωNext-Σ.  N2 is used
--           only through ap fst N2.
------------------------------------------------------------------------

module Cayley.Comparison.Cube.Horns.Step27 where

open import Cayley.Foundations.Prelude hiding (id ; _∘_)
open import Cayley.Comparison.DependentSide.Tower using (Thᵉ ; suc ; _⊙ᵉ_ ; _≡ᵉ_ ; reflᵉ)
open import Cayley.Comparison.Model.Nerve.Base using (module Mv)
open import Cayley.Comparison.Model.Nerve.Chains using (Chain ; g ; gc)
open import Cayley.Comparison.Model.Letters.Base using (ₑ1 ; ₑ3)
open import Cayley.Comparison.Model.Letters.Strict.Main using (LChain)
open import Cayley.Comparison.Model.Letters.Graphs.Chains using (LMu)
open import Cayley.Comparison.Model.Letters.Graphs.Step03 using (module GCY0)
open import Cayley.Comparison.Model.Contexts using (CS)
open import Cayley.Comparison.Model.Terms using (DSec)
open import Cayley.Comparison.Model.Interpretation.Composition using (module CompM)
open import Cayley.Comparison.Model.Interpretation.Base using (module IntM)
open import Cayley.Comparison.Model.Letters.Composition.Main using (module C3S)
open import Cayley.Comparison.Model.FaceRestriction.Recursion using (N4)
open import Cayley.Comparison.Model.FaceRestriction.Faces.Table023 using (s023)
open import Cayley.Comparison.Model.FaceRestriction.Step62 using () renaming (mc₃ to mc₃ˢ)
open import Cayley.Comparison.Model.FaceRestriction.Faces.Kit023 using (module C023)
open import Cayley.Comparison.Model.Triangle.Model using (σ₂)
open import Cayley.Correctness.Syntax.Base using (module Syntax)
open import Cayley.Comparison.Cube.Readings.Step03 using (module GI)
import Cayley.Comparison.Cube.Readings.Step18 as TS2
import Cayley.Comparison.Cube.CoherenceState.Step04 as TT1
import Cayley.Comparison.Cube.CoherenceState.Step11 as TW1
import Cayley.Comparison.Cube.CoherenceState.Step12 as X2
import Cayley.Comparison.Cube.Horns.Step13 as GL2

∙-ass : {A : Set} {x y z u : A} (p : x ≡ y) (q : y ≡ z) (r : z ≡ u) → (p ∙ q) ∙ r ≡ p ∙ (q ∙ r)
∙-ass refl q r = refl

module FY (X : Thᵉ ₑ1 (suc ₑ3) → Set) (c : Chain ₑ3 X)
          (Hv : (v : Thᵉ ₑ1 (suc ₑ3)) → X v → X v → Set)
          (mv : (v : Thᵉ ₑ1 (suc ₑ3)) (a b c : X v) → Hv v b c → Hv v a b → Hv v a c)
          (lc : LChain ₑ3 X Hv c) (lm : LMu ₑ3 X Hv mv c lc)
          (cmp : Mv.CmpTy X (g ₑ3 X c)) (lcmp : GCY0.LcTy ₑ3 X c Hv mv lc lm cmp) where

  open Syntax using (Con ; Ty ; _▷_)
  open GI X c Hv mv lc lm cmp lcmp using (S ; Sm ; Tl ; Tlm ; Hi₀ ; O ; H ; L₄)

  module AtN (mc₄ : DSec N4 (CompM.G O H) (CompM.Hac O H)) (JNᴹ : IntM.JNTy O H)
             (nose : mc₃ˢ (C023.O₄ X c cmp Hv mv S Sm Tl Tlm Hi₀) (C023.K4.H₄ X c cmp Hv mv S Sm Tl Tlm Hi₀ L₄) mc₄ ≡ᵉ C3S.mc₂ X (g ₑ3 X c) (gc ₑ3 X c) Hv mv S Sm cmp Tl Tlm Hi₀) where

    -- a path of lower data one level up is the pack of its split (by η)
    unspl : (Γ : Con) (A : Ty Γ) {u u' : TT1.FY.G.BC X c Hv mv lc lm cmp lcmp (TT1.FY.Cxf X c Hv mv lc lm cmp lcmp (Γ ▷ A))} (κ : u ≡ u')
          → ap (λ wv → TT1.FY.G.pack X c Hv mv lc lm cmp lcmp (TT1.FY.Tyf X c Hv mv lc lm cmp lcmp A) (fst wv) (snd wv)) (ap (GL2.FY.AtN.spl X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ A) κ) ≡ κ
    unspl Γ A refl = refl

    -- a path from q's source, split along q, determines the path
    core : (Γ : Con) (A : Ty Γ) (wv wv' : Σ (TT1.FY.G.BC X c Hv mv lc lm cmp lcmp (TT1.FY.Cxf X c Hv mv lc lm cmp lcmp Γ)) (TT1.FY.G.BA X c Hv mv lc lm cmp lcmp (TT1.FY.Tyf X c Hv mv lc lm cmp lcmp A))) {u : TT1.FY.G.BC X c Hv mv lc lm cmp lcmp (TT1.FY.Cxf X c Hv mv lc lm cmp lcmp (Γ ▷ A))}
           (q : u ≡ TT1.FY.G.pack X c Hv mv lc lm cmp lcmp (TT1.FY.Tyf X c Hv mv lc lm cmp lcmp A) (fst wv) (snd wv)) (κ : u ≡ TT1.FY.G.pack X c Hv mv lc lm cmp lcmp (TT1.FY.Tyf X c Hv mv lc lm cmp lcmp A) (fst wv') (snd wv')) (S : wv ≡ wv')
         → sym (GL2.FY.AtN.spl-of X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ A wv q) ∙ (ap (GL2.FY.AtN.spl X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ A) κ ∙ refl) ≡ S → κ ≡ q ∙ ap (λ wv → TT1.FY.G.pack X c Hv mv lc lm cmp lcmp (TT1.FY.Tyf X c Hv mv lc lm cmp lcmp A) (fst wv) (snd wv)) S
    core Γ A wv wv' refl κ S s = sym (unspl Γ A κ) ∙ ap (ap (λ wv → TT1.FY.G.pack X c Hv mv lc lm cmp lcmp (TT1.FY.Tyf X c Hv mv lc lm cmp lcmp A) (fst wv) (snd wv))) (sym (∙-unitʳ _) ∙ s)

    opaque
      unfolding X2.FY.AtN.N3T

      -- Chain1.Step03.Cell.N3split₁'s form (J on h): the composite one level up,
      -- split at the canonical side, is the Σ-path of κs and κ′s
      SpT : (Γ : Con) (A : Ty Γ) (Γ″ : Con) (h : Γ″ ≡ᵉ (Γ ▷ A)) (Z Xc : CS N4 (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ Γ″) (s023 ⊙ᵉ σ₂)) (e1 : Xc ≡ Z) (x₀ : CS N4 (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ Γ) (s023 ⊙ᵉ σ₂)) (P : x₀ ≡ fst (TW1.FY.AtN.Zᴴ X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ A Γ″ h Z))
              (w₁ : TT1.FY.G.BC X c Hv mv lc lm cmp lcmp (TT1.FY.Cxf X c Hv mv lc lm cmp lcmp Γ)) (y₁ : TT1.FY.G.YC X c Hv mv lc lm cmp lcmp (TT1.FY.Cxf X c Hv mv lc lm cmp lcmp Γ) w₁) (v₁ : TT1.FY.G.BA X c Hv mv lc lm cmp lcmp (TT1.FY.Tyf X c Hv mv lc lm cmp lcmp A) w₁)
              (ω : (TT1.FY.AtN.canLowᶠ X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ x₀) ≡ w₁) (ch : TT1.FY.AtN.Cohᶠ X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ x₀ ω y₁)
              (κ′ : TT1.FY.AtN.KT′ᶠ X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ A x₀ (fst (TW1.FY.AtN.Zᴴ X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ A Γ″ h Z)) P (fst (fst (snd (TW1.FY.AtN.Zᴴ X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ A Γ″ h Z)))) ω v₁)
            (κs : (TT1.FY.AtN.canLowᶠ X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ x₀) ≡ w₁) (κ′s : TT1.FY.AtN.KT′ᶠ X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ A x₀ (fst (TW1.FY.AtN.Zᴴ X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ A Γ″ h Z)) P (fst (fst (snd (TW1.FY.AtN.Zᴴ X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ A Γ″ h Z)))) κs v₁)
            (κ⁺ : TT1.FY.AtN.canLowᶠ X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ″ Z ≡ fst (X2.FY.AtN.u1 X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ A Γ″ h Z Xc e1 x₀ P w₁ y₁ v₁ ω ch κ′)) → Set
      SpT Γ A .(Γ ▷ A) reflᵉ Z Xc e1 x₀ P w₁ y₁ v₁ ω ch κ′ κs κ′s κ⁺ =
        sym (GL2.FY.AtN.canSp X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ A Z P) ∙ (ap (GL2.FY.AtN.spl X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ A) κ⁺ ∙ refl)
        ≡ Σ-path {B = (TT1.FY.G.BA X c Hv mv lc lm cmp lcmp (TT1.FY.Tyf X c Hv mv lc lm cmp lcmp A))} {u = TT1.FY.AtN.canLowᶠ X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ x₀ , (TT1.FY.AtN.cellAt X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ A P (TT1.FY.G.cellB X c Hv mv lc lm cmp lcmp {A = (TT1.FY.Tyf X c Hv mv lc lm cmp lcmp A)} (TS2.FY.AtN.bdyL X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ A (fst Z) (fst (fst (snd Z))))))} {v = w₁ , v₁} κs κ′s

      -- N3's type from the split composite
      N3of : (Γ : Con) (A : Ty Γ) (Γ″ : Con) (h : Γ″ ≡ᵉ (Γ ▷ A)) (Z Xc : CS N4 (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ Γ″) (s023 ⊙ᵉ σ₂)) (e1 : Xc ≡ Z) (x₀ : CS N4 (IntM.Interp.⟦_⟧C {N4} {ₑ3} O H (CompM.FromSection.comp O H mc₄) (CompM.FromSection.compC O H mc₄) (CompM.FromSection.compN O H mc₄) JNᴹ Γ) (s023 ⊙ᵉ σ₂)) (P : x₀ ≡ fst (TW1.FY.AtN.Zᴴ X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ A Γ″ h Z))
              (w₁ : TT1.FY.G.BC X c Hv mv lc lm cmp lcmp (TT1.FY.Cxf X c Hv mv lc lm cmp lcmp Γ)) (y₁ : TT1.FY.G.YC X c Hv mv lc lm cmp lcmp (TT1.FY.Cxf X c Hv mv lc lm cmp lcmp Γ) w₁) (v₁ : TT1.FY.G.BA X c Hv mv lc lm cmp lcmp (TT1.FY.Tyf X c Hv mv lc lm cmp lcmp A) w₁)
              (ω : (TT1.FY.AtN.canLowᶠ X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ x₀) ≡ w₁) (ch : TT1.FY.AtN.Cohᶠ X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ x₀ ω y₁)
              (κ′ : TT1.FY.AtN.KT′ᶠ X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ A x₀ (fst (TW1.FY.AtN.Zᴴ X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ A Γ″ h Z)) P (fst (fst (snd (TW1.FY.AtN.Zᴴ X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ A Γ″ h Z)))) ω v₁)
             (U₁ : Σ (TT1.FY.G.BC X c Hv mv lc lm cmp lcmp (TT1.FY.Cxf X c Hv mv lc lm cmp lcmp Γ″)) (TT1.FY.G.YC X c Hv mv lc lm cmp lcmp (TT1.FY.Cxf X c Hv mv lc lm cmp lcmp Γ″))) (N2 : X2.FY.AtN.N2Ty X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ A Γ″ h Z Xc e1 x₀ P w₁ y₁ v₁ ω ch κ′ U₁)
             (Ω : (TT1.FY.AtN.canLowᶠ X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ″ Xc) ≡ fst U₁)
             (κs : (TT1.FY.AtN.canLowᶠ X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ x₀) ≡ w₁) (κ′s : TT1.FY.AtN.KT′ᶠ X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ A x₀ (fst (TW1.FY.AtN.Zᴴ X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ A Γ″ h Z)) P (fst (fst (snd (TW1.FY.AtN.Zᴴ X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ A Γ″ h Z)))) κs v₁)
             (eω : κs ≡ ω) (eκ : tr (λ o → TT1.FY.AtN.KT′ᶠ X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ A x₀ (fst (TW1.FY.AtN.Zᴴ X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ A Γ″ h Z)) P (fst (fst (snd (TW1.FY.AtN.Zᴴ X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ A Γ″ h Z)))) o v₁) eω κ′s ≡ κ′)
             (κ⁺ : TT1.FY.AtN.canLowᶠ X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ″ Z ≡ fst (X2.FY.AtN.u1 X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ A Γ″ h Z Xc e1 x₀ P w₁ y₁ v₁ ω ch κ′)) → SpT Γ A Γ″ h Z Xc e1 x₀ P w₁ y₁ v₁ ω ch κ′ κs κ′s κ⁺
           → Ω ≡ ap (TT1.FY.AtN.canLowᶠ X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ″) e1 ∙ (κ⁺ ∙ sym (ap fst N2))
           → X2.FY.AtN.N3T X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ A Γ″ h Z Xc e1 x₀ P w₁ y₁ v₁ ω ch κ′ U₁ N2 Ω
      N3of Γ A .(Γ ▷ A) reflᵉ Z .Z refl .(fst Z) refl w₁ y₁ v₁ .κs ch .κ′s U₁ N2 Ω κs κ′s refl refl κ⁺ sp sJ =
        sJ
        ∙ ap (λ k → k ∙ sym (ap fst N2))
             (core Γ A (GL2.FY.AtN.canΣ X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ A Z) (w₁ , v₁) (ap fst (TW1.FY.AtN.canExtᴴ X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ A (Γ ▷ A) reflᵉ Z)) κ⁺ (Σ-path κs κ′s) sp
              ∙ ap (λ s → ap fst (TW1.FY.AtN.canExtᴴ X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ A (Γ ▷ A) reflᵉ Z) ∙ s) (sym (TT1.FY.G.ωNext-Σ X c Hv mv lc lm cmp lcmp (TT1.FY.Tyf X c Hv mv lc lm cmp lcmp A) κs κ′s)))
        ∙ ∙-ass (ap fst (TW1.FY.AtN.canExtᴴ X c Hv mv lc lm cmp lcmp mc₄ JNᴹ nose Γ A (Γ ▷ A) reflᵉ Z)) _ _
