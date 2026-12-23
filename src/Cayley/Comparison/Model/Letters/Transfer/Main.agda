{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- At a 3-face, the boundary of a composite is the composite of the
-- boundaries, in the spelling that the composition above level 3 asks for.
--
-- Step14 proves this over towers truncated at level 3; Step01 needs it for
-- the truncation of a statement at level 4.  The two are convertible, but
-- not at an affordable cost, so the module moves from one to the other in
-- stages.
--
-- Transfer.Step14.tr3C states the transfer with CompM at (fstᵉ O₄, fstᵉ H₄);
-- L4's Tr3Ty with the projections of CompM at (O₄, H₄).  The two are
-- convertible, but at the concrete level the conversion unfolds both
-- (past 240 s even with the section abstract); at a variable level it is
-- free (Letters.Transfer.Step01.respell).  So the move goes through
-- Transfer.Step12's TLd (L4's statement over leaf data, with a path at each
-- step that L4 types by conversion):
--
--   VC        at a variable level, CompM's own leaves at (O, H) satisfy
--             TLd's equations by reflexivity (ewk, eΓ, ew2, eY), stated
--             once so that no concrete level checks them: with literal
--             reflᵉ/reflˢ at ₑ3, convC0 ran past 100 s;
--   MV.mvL    at a variable level, under any family over TLd's leaf data:
--             CompM's leaves at (fstᵉ O, fstᵉ H) with VC's paths and a
--             section m, to the projections of CompM's leaves at (O, H)
--             with Transfer.Step12.V's paths and respell m (by conversion,
--             in about a second);
--   Fin.TLC, convC0
--             TLd's statement at C2's leaves is Transfer.Step14.TrCm, by
--             conversion, with the section and B abstract;
--   Fin.t3mB  for any m and B, TrCm m B at every 3-face gives L4's Tr3Ty
--             at respell m and B: convC0, mvL at ₑ3, and
--             Transfer.Step12.convL0;
--   Fin.castT, Fin.t3
--             L4.Tr3Ty O₄ H₄ mc₃ Bc with no hypotheses: t3mB at mc₂, Bc and
--             tr3C, the section moved to T3E's name under an abstract
--             family.
--
-- The section and the boundary composite stay abstract in every
-- conversion between spellings; they enter by instantiation only.
------------------------------------------------------------------------

module Cayley.Comparison.Model.Letters.Transfer.Main where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; _≡ᵉ_ ; reflᵉ ; Thᵉ)
open import Cayley.Comparison.Model.OuterSigma using (fstᵉ ; sndᵉ)
open import Cayley.Comparison.Model.Contexts
open import Cayley.Comparison.Model.Terms using (ε ; ext ; DSec)
open import Cayley.Comparison.Model.SectionMaps using (prod ; pr)
open import Cayley.Comparison.Model.Reindexing using (rx ; CMap)
open import Cayley.Comparison.Model.Substitution using (wkm)
open import Cayley.Comparison.Model.MapComposition using (cm∘)
open import Cayley.Comparison.Model.Clauses using (module Model)
open import Cayley.Comparison.Model.Interpretation.Composition using (module CompM)
open import Cayley.Comparison.Model.Letters.Composition.Step01 using (module C1)
open import Cayley.Comparison.Model.Letters.Composition.Step02 using (module C2)
open import Cayley.Comparison.Model.Letters.Base using (ₑ3)
open import Cayley.Comparison.Model.Letters.Strict.HigherLevels using (ₑ4)
open import Cayley.Comparison.Model.Letters.Transfer.Step01 using (respell ; module L4)
open import Cayley.Comparison.Model.Letters.Transfer.Step08 using (module T3E)
open import Cayley.Comparison.Model.Letters.Transfer.Step10 using (_≡ˢ_ ; reflˢ ; trS)
open import Cayley.Comparison.Model.Letters.Transfer.Step12 using (module V ; module TL)
import Cayley.Comparison.Model.Letters.Transfer.Step13 as TR0
import Cayley.Comparison.Model.Letters.Transfer.Step14 as TR1

------------------------------------------------------------------------
-- At a variable level: CompM's own leaves at (O, H) satisfy TLd's
-- equations by reflexivity (stated here once, so that no concrete level
-- ever checks them).

module VC (k : ℕᵉ) {d : ℕᵉ} (O : DTw k (ε k {d})) (H : DTw k (prod k (ext k (ε k) O) (ext k (ε k) O))) where

  ewk : Model.wkᴹ O H {CompM.Θ₃ O H} {CompM.Hbc O H} ≡ᵉ wkm k (CompM.Θ₃ O H) (rx k (pr k (CompM.x₂ O H) (CompM.x₃ O H)) H)
  ewk = reflᵉ

  eΓ : CompM.G O H ≡ˢ ext k (ext k (CompM.Θ₃ O H) (rx k (pr k (CompM.x₂ O H) (CompM.x₃ O H)) H))
                             (rx k (Model.wkᴹ O H {CompM.Θ₃ O H} {CompM.Hbc O H}) (rx k (pr k (CompM.x₁ O H) (CompM.x₂ O H)) H))
  eΓ = reflˢ

  ew2 : trS (λ Γ → CMap k Γ (CompM.Θ₃ O H)) eΓ (CompM.w2 O H)
        ≡ᵉ cm∘ k (Model.wkᴹ O H {CompM.Θ₃ O H} {CompM.Hbc O H})
                 (wkm k (ext k (CompM.Θ₃ O H) (rx k (pr k (CompM.x₂ O H) (CompM.x₃ O H)) H))
                        (rx k (Model.wkᴹ O H {CompM.Θ₃ O H} {CompM.Hbc O H}) (rx k (pr k (CompM.x₁ O H) (CompM.x₂ O H)) H)))
  ew2 = reflᵉ

  eY : CompM.Hac O H ≡ˢ rx k (CompM.w2 O H) (rx k (pr k (CompM.x₁ O H) (CompM.x₃ O H)) H)
  eY = reflˢ

------------------------------------------------------------------------
-- At a variable level: from CompM's own leaves at (fstᵉ O, fstᵉ H),
-- with reflexive paths, to the projections of CompM's leaves at (O, H),
-- with Transfer.Step12.V's paths, under any family.

module MV (k : ℕᵉ) {d : ℕᵉ} (O : DTw (suc k) (ε (suc k) {d})) (H : DTw (suc k) (prod (suc k) (ext (suc k) (ε (suc k)) O) (ext (suc k) (ε (suc k)) O))) where

  mvL : (m : DSec k (CompM.G (fstᵉ O) (fstᵉ H)) (CompM.Hac (fstᵉ O) (fstᵉ H)))
        (P : (Θ : CTw k d) (x₁ x₂ x₃ : CMap k Θ (ext k (ε k) (fstᵉ O)))
             (p₁₂ : CMap k Θ (prod k (ext k (ε k) (fstᵉ O)) (ext k (ε k) (fstᵉ O)))) (ep₁₂ : p₁₂ ≡ᵉ pr k x₁ x₂)
             (p₂₃ : CMap k Θ (prod k (ext k (ε k) (fstᵉ O)) (ext k (ε k) (fstᵉ O)))) (ep₂₃ : p₂₃ ≡ᵉ pr k x₂ x₃)
             (p₁₃ : CMap k Θ (prod k (ext k (ε k) (fstᵉ O)) (ext k (ε k) (fstᵉ O)))) (ep₁₃ : p₁₃ ≡ᵉ pr k x₁ x₃)
             (wk : CMap k (ext k Θ (rx k p₂₃ (fstᵉ H))) Θ) (ewk : wk ≡ᵉ wkm k Θ (rx k p₂₃ (fstᵉ H)))
             (H12 : DTw k Θ) (e12 : H12 ≡ˢ rx k p₁₂ (fstᵉ H))
             (H13 : DTw k Θ) (e13 : H13 ≡ˢ rx k p₁₃ (fstᵉ H))
             (Γ₃ : CTw k d) (eΓ : Γ₃ ≡ˢ ext k (ext k Θ (rx k p₂₃ (fstᵉ H))) (rx k wk H12))
             (w2 : CMap k Γ₃ Θ) (ew2 : trS (λ Γ → CMap k Γ Θ) eΓ w2 ≡ᵉ cm∘ k wk (wkm k (ext k Θ (rx k p₂₃ (fstᵉ H))) (rx k wk H12)))
             (Y₃ : DTw k Γ₃) (eY : Y₃ ≡ˢ rx k w2 H13) (mm : DSec k Γ₃ Y₃) → SSet)
      → P (CompM.Θ₃ (fstᵉ O) (fstᵉ H)) (CompM.x₁ (fstᵉ O) (fstᵉ H)) (CompM.x₂ (fstᵉ O) (fstᵉ H)) (CompM.x₃ (fstᵉ O) (fstᵉ H))
          (pr k (CompM.x₁ (fstᵉ O) (fstᵉ H)) (CompM.x₂ (fstᵉ O) (fstᵉ H))) reflᵉ
          (pr k (CompM.x₂ (fstᵉ O) (fstᵉ H)) (CompM.x₃ (fstᵉ O) (fstᵉ H))) reflᵉ
          (pr k (CompM.x₁ (fstᵉ O) (fstᵉ H)) (CompM.x₃ (fstᵉ O) (fstᵉ H))) reflᵉ
          (Model.wkᴹ (fstᵉ O) (fstᵉ H) {CompM.Θ₃ (fstᵉ O) (fstᵉ H)} {CompM.Hbc (fstᵉ O) (fstᵉ H)}) (VC.ewk k (fstᵉ O) (fstᵉ H))
          (rx k (pr k (CompM.x₁ (fstᵉ O) (fstᵉ H)) (CompM.x₂ (fstᵉ O) (fstᵉ H))) (fstᵉ H)) reflˢ
          (rx k (pr k (CompM.x₁ (fstᵉ O) (fstᵉ H)) (CompM.x₃ (fstᵉ O) (fstᵉ H))) (fstᵉ H)) reflˢ
          (CompM.G (fstᵉ O) (fstᵉ H)) (VC.eΓ k (fstᵉ O) (fstᵉ H))
          (CompM.w2 (fstᵉ O) (fstᵉ H)) (VC.ew2 k (fstᵉ O) (fstᵉ H))
          (CompM.Hac (fstᵉ O) (fstᵉ H)) (VC.eY k (fstᵉ O) (fstᵉ H))
          m
      → P (fstᵉ (CompM.Θ₃ O H)) (fstᵉ (CompM.x₁ O H)) (fstᵉ (CompM.x₂ O H)) (fstᵉ (CompM.x₃ O H))
          (fstᵉ (pr (suc k) (CompM.x₁ O H) (CompM.x₂ O H))) (V.ep₁₂ k O H)
          (fstᵉ (pr (suc k) (CompM.x₂ O H) (CompM.x₃ O H))) (V.ep₂₃ k O H)
          (fstᵉ (pr (suc k) (CompM.x₁ O H) (CompM.x₃ O H))) (V.ep₁₃ k O H)
          (fstᵉ (Model.wkᴹ O H {CompM.Θ₃ O H} {CompM.Hbc O H})) (V.ewk k O H)
          (fstᵉ (rx (suc k) (pr (suc k) (CompM.x₁ O H) (CompM.x₂ O H)) H)) (V.e12 k O H)
          (fstᵉ (rx (suc k) (pr (suc k) (CompM.x₁ O H) (CompM.x₃ O H)) H)) (V.e13 k O H)
          (fstᵉ (CompM.G O H)) (V.eΓ k O H)
          (fstᵉ (CompM.w2 O H)) (V.ew2 k O H)
          (fstᵉ (CompM.Hac O H)) (V.eY k O H)
          (respell k O H m)
  mvL m P z = z

------------------------------------------------------------------------
-- Over T3E's parameters: C2's spelling → TLd at C2's leaves → TLd at
-- L4's leaves → L4's statement.

module Fin {d : ℕᵉ} (O₄ : DTw ₑ4 (ε ₑ4 {d}))
           (H₄ : DTw ₑ4 (prod ₑ4 (ext ₑ4 (ε ₑ4) O₄) (ext ₑ4 (ε ₑ4) O₄)))
           (mv' : (v : Thᵉ (suc zero) (suc d)) (la lb lc : LvlR.CL (sndᵉ (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ (fstᵉ O₄))))) v tt)
                → sndᵉ (fstᵉ (fstᵉ (fstᵉ H₄))) v tt (lb , lc) tt → sndᵉ (fstᵉ (fstᵉ (fstᵉ H₄))) v tt (la , lb) tt → sndᵉ (fstᵉ (fstᵉ (fstᵉ H₄))) v tt (la , lc) tt)
           (cmp : C1.LComp1 (fstᵉ (fstᵉ O₄)) (fstᵉ (fstᵉ H₄)) mv')
           (cmp2 : C2.LComp2 (fstᵉ O₄) (fstᵉ H₄) mv' cmp)
           (E : C2.Tr2Ty (fstᵉ O₄) (fstᵉ H₄) mv' cmp) where

  open T3E O₄ H₄ mv' cmp cmp2 E using (mc₃ ; Bc)
  open TR0.TRC O₄ H₄ mv' cmp cmp2 E using (mc₂)
  open TR1.TR1C O₄ H₄ mv' cmp cmp2 E using (B3Ty ; TrCm ; tr3C)
  open TL O₄ H₄ mv' cmp cmp2 E using (module TLd ; convL0)

  -- TLd's statement at C2's leaves (section and boundary composite abstract)
  TLC : DSec ₑ3 (CompM.G (fstᵉ O₄) (fstᵉ H₄)) (CompM.Hac (fstᵉ O₄) (fstᵉ H₄)) → B3Ty → Thᵉ ₑ4 (suc d) → SSet
  TLC m B σ = TLd.TrLAt B (CompM.Θ₃ (fstᵉ O₄) (fstᵉ H₄)) (CompM.x₁ (fstᵉ O₄) (fstᵉ H₄)) (CompM.x₂ (fstᵉ O₄) (fstᵉ H₄)) (CompM.x₃ (fstᵉ O₄) (fstᵉ H₄))
                     (pr ₑ3 (CompM.x₁ (fstᵉ O₄) (fstᵉ H₄)) (CompM.x₂ (fstᵉ O₄) (fstᵉ H₄))) reflᵉ
                     (pr ₑ3 (CompM.x₂ (fstᵉ O₄) (fstᵉ H₄)) (CompM.x₃ (fstᵉ O₄) (fstᵉ H₄))) reflᵉ
                     (pr ₑ3 (CompM.x₁ (fstᵉ O₄) (fstᵉ H₄)) (CompM.x₃ (fstᵉ O₄) (fstᵉ H₄))) reflᵉ
                     (Model.wkᴹ (fstᵉ O₄) (fstᵉ H₄) {CompM.Θ₃ (fstᵉ O₄) (fstᵉ H₄)} {CompM.Hbc (fstᵉ O₄) (fstᵉ H₄)}) (VC.ewk ₑ3 (fstᵉ O₄) (fstᵉ H₄))
                     (rx ₑ3 (pr ₑ3 (CompM.x₁ (fstᵉ O₄) (fstᵉ H₄)) (CompM.x₂ (fstᵉ O₄) (fstᵉ H₄))) (fstᵉ H₄)) reflˢ
                     (rx ₑ3 (pr ₑ3 (CompM.x₁ (fstᵉ O₄) (fstᵉ H₄)) (CompM.x₃ (fstᵉ O₄) (fstᵉ H₄))) (fstᵉ H₄)) reflˢ
                     (CompM.G (fstᵉ O₄) (fstᵉ H₄)) (VC.eΓ ₑ3 (fstᵉ O₄) (fstᵉ H₄))
                     (CompM.w2 (fstᵉ O₄) (fstᵉ H₄)) (VC.ew2 ₑ3 (fstᵉ O₄) (fstᵉ H₄))
                     (CompM.Hac (fstᵉ O₄) (fstᵉ H₄)) (VC.eY ₑ3 (fstᵉ O₄) (fstᵉ H₄))
                     m σ

  convC0 : (m : DSec ₑ3 (CompM.G (fstᵉ O₄) (fstᵉ H₄)) (CompM.Hac (fstᵉ O₄) (fstᵉ H₄))) (B : B3Ty) (σ : Thᵉ ₑ4 (suc d))
         → TrCm m B σ → TLC m B σ
  convC0 m B σ h = h

  -- any section, any boundary composite: C2's spelling to L4's
  t3mB : (m : DSec ₑ3 (CompM.G (fstᵉ O₄) (fstᵉ H₄)) (CompM.Hac (fstᵉ O₄) (fstᵉ H₄))) (B : B3Ty)
       → ((σ : Thᵉ ₑ4 (suc d)) → TrCm m B σ) → L4.Tr3Ty O₄ H₄ (respell ₑ3 O₄ H₄ m) B
  t3mB m B h σ =
    convL0 (respell ₑ3 O₄ H₄ m) B σ
      (MV.mvL ₑ3 O₄ H₄ m (λ Θ x₁ x₂ x₃ p₁₂ ep₁₂ p₂₃ ep₂₃ p₁₃ ep₁₃ wk ewk H12 e12 H13 e13 Γ₃ eΓ w2 ew2 Y₃ eY mm →
                            TLd.TrLAt B Θ x₁ x₂ x₃ p₁₂ ep₁₂ p₂₃ ep₂₃ p₁₃ ep₁₃ wk ewk H12 e12 H13 e13 Γ₃ eΓ w2 ew2 Y₃ eY mm σ)
              (convC0 m B σ (h σ)))

  -- the section between its two names, under an abstract family
  castT : (P : DSec ₑ3 (fstᵉ (CompM.G O₄ H₄)) (fstᵉ (CompM.Hac O₄ H₄)) → SSet) → P (respell ₑ3 O₄ H₄ mc₂) → P mc₃
  castT P z = z

  -- the level-4 transfer, unconditionally
  t3 : L4.Tr3Ty O₄ H₄ mc₃ Bc
  t3 = castT (λ m → L4.Tr3Ty O₄ H₄ m Bc) (t3mB mc₂ Bc tr3C)
