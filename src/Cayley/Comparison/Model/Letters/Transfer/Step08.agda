{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- At a 3-face, the edges of a boundary that is substituted into once or
-- twice, as points of the total space of edge labels.
--
-- In that total space every coercion is a path, so that edges with different
-- coercions can be compared.  Step13 uses this for the vertices and edges of
-- the transfer.
--
-- Over abstract towers O₄, H₄ and the compositions mv' (vertices), cmp
-- (C1.LComp1, edges), cmp2 (C2.LComp2, triangles) and a level-2
-- transfer E (C2.Tr2Ty), with
--
--   mc₃      the section at level 3, C2's L2.mc₂ at cmp2 and E, in
--            level 4's spelling (Letters.Transfer.Step01.respell);
--   Bc       the boundary composite at the 3-faces, C3B.bcomp3;
--
-- at a 3-face σ and the generic pair s:
--
--   BPt4, E1₄, E12₄
--            Composition.Step03's BPt, E1, E12 at a 3-face (σ : Th 4, six
--            edges);
--   BPtC, BPhiC
--            the edge point, and the edge point of a reindexing, are
--            invariant under coercion along a path of indices;
--   E1₃₂, E12₃₂
--            the edges of a level-3 reindexing (one, resp. two maps):
--            its level-2 part is the level-2 reindexing coerced along
--            LvlM.mS-dec (RxStep.φ₁), and BPtC, BPhiC remove the
--            coercions;
--   BrE₁Ty   the statement that mc₃'s edge label is cmp of its inputs, in
--            the spelling of CompM at (O₄, H₄).
--
-- The values of mc₃ are C2's, in the spelling of CompM at (fstᵉ O₄,
-- fstᵉ H₄); everything else is in the spelling of CompM at (O₄, H₄).
-- The two meet only as terms (a section's value against E2tot's
-- composite), never as types: comparing the two spellings of the
-- generic pair's context as types (CS 2 at fstᵉ (fstᵉ (CompM.G O₄ H₄))
-- against fstᵉ (CompM.G (fstᵉ O₄) (fstᵉ H₄))) exceeds 16 GB.
------------------------------------------------------------------------

module Cayley.Comparison.Model.Letters.Transfer.Step08 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; _≡ᶠ_ ; reflᶠ ; symᶠ ; apᶠ ; coeᶠ ; Thᵉ ; _⊙ᵉ_ ; ix ; ix-tab)
open import Cayley.Comparison.Model.OuterTransport using (_∙ᶠ_)
open import Cayley.Comparison.Model.OuterSigma using (fstᵉ ; sndᵉ)
open import Cayley.Comparison.Model.Contexts
open import Cayley.Comparison.Model.Terms using (ε ; ext ; DSec)
open import Cayley.Comparison.Model.SectionMaps using (prod)
open import Cayley.Comparison.Model.Interpretation.Composition using (module CompM)
open import Cayley.Comparison.Model.Reindexing using (module RxStep ; rx ; φ ; φ-nat ; cmS ; LvlM ; CMap)
open import Cayley.Comparison.Model.Letters.Composition.Step01 using (module C1)
open import Cayley.Comparison.Model.Letters.Composition.Step02
open import Cayley.Comparison.Model.Letters.Composition.Step03 using (module C2T)
open import Cayley.Comparison.Model.Letters.Base using (ₑ3)
open import Cayley.Comparison.Model.Letters.Strict.HigherLevels using (ₑ4)
open import Cayley.Comparison.Model.Letters.Transfer.Step01 using (respell)
open import Cayley.Comparison.Model.Letters.Transfer.Step04 using (module C3B)

-- A path of the tuples of the six edges of the 3-simplex (01, 02, 03,
-- 12, 13, 23: ΠTh 2 4 at fixed dimensions).
pc6 : {A₀₁ A₀₂ A₀₃ A₁₂ A₁₃ A₂₃ : Set} {x₀₁ y₀₁ : A₀₁} {x₀₂ y₀₂ : A₀₂} {x₀₃ y₀₃ : A₀₃} {x₁₂ y₁₂ : A₁₂} {x₁₃ y₁₃ : A₁₃} {x₂₃ y₂₃ : A₂₃}
    → x₀₁ ≡ᶠ y₀₁ → x₀₂ ≡ᶠ y₀₂ → x₀₃ ≡ᶠ y₀₃ → x₁₂ ≡ᶠ y₁₂ → x₁₃ ≡ᶠ y₁₃ → x₂₃ ≡ᶠ y₂₃
    → _≡ᶠ_ {A = (A₀₁ × (A₀₂ × (A₀₃ × ⊤))) × ((A₁₂ × (A₁₃ × ⊤)) × ((A₂₃ × ⊤) × (⊤ × ⊤)))}
           ((x₀₁ , (x₀₂ , (x₀₃ , tt))) , ((x₁₂ , (x₁₃ , tt)) , ((x₂₃ , tt) , (tt , tt))))
           ((y₀₁ , (y₀₂ , (y₀₃ , tt))) , ((y₁₂ , (y₁₃ , tt)) , ((y₂₃ , tt) , (tt , tt))))
pc6 reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ = reflᶠ

module T3E {d : ℕᵉ} (O₄ : DTw ₑ4 (ε ₑ4 {d}))
           (H₄ : DTw ₑ4 (prod ₑ4 (ext ₑ4 (ε ₑ4) O₄) (ext ₑ4 (ε ₑ4) O₄)))
           (mv' : (v : Thᵉ (suc zero) (suc d)) (la lb lc : LvlR.CL (sndᵉ (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ (fstᵉ O₄))))) v tt)
                → sndᵉ (fstᵉ (fstᵉ (fstᵉ H₄))) v tt (lb , lc) tt → sndᵉ (fstᵉ (fstᵉ (fstᵉ H₄))) v tt (la , lb) tt → sndᵉ (fstᵉ (fstᵉ (fstᵉ H₄))) v tt (la , lc) tt)
           (cmp : C1.LComp1 (fstᵉ (fstᵉ O₄)) (fstᵉ (fstᵉ H₄)) mv')
           (cmp2 : C2.LComp2 (fstᵉ O₄) (fstᵉ H₄) mv' cmp)
           (E : C2.Tr2Ty (fstᵉ O₄) (fstᵉ H₄) mv' cmp) where

  open C2 (fstᵉ O₄) (fstᵉ H₄) mv' cmp using (TotY)
  open C2T (fstᵉ O₄) (fstᵉ H₄) mv' cmp using (ap4)
  open C3B (fstᵉ O₄) (fstᵉ H₄) mv' cmp cmp2 using (BE4 ; bcomp3)

  -- The section at level 3, in level 4's spelling.
  mc₃ : DSec ₑ3 (fstᵉ (CompM.G O₄ H₄)) (fstᵉ (CompM.Hac O₄ H₄))
  mc₃ = respell ₑ3 O₄ H₄ (C2.L2.mc₂ (fstᵉ O₄) (fstᵉ H₄) mv' cmp cmp2 E)

  -- The boundary composite at the 3-faces, in L4's spelling.
  Bc : (σ : Thᵉ ₑ4 (suc d)) (Ca Cb Cc : LvlR.CS' (sndᵉ (ext ₑ3 (ε ₑ3) (fstᵉ O₄))) σ)
     → DSk ₑ3 (prod ₑ3 (ext ₑ3 (ε ₑ3) (fstᵉ O₄)) (ext ₑ3 (ε ₑ3) (fstᵉ O₄))) (fstᵉ H₄) σ (Cb , Cc)
     → DSk ₑ3 (prod ₑ3 (ext ₑ3 (ε ₑ3) (fstᵉ O₄)) (ext ₑ3 (ε ₑ3) (fstᵉ O₄))) (fstᵉ H₄) σ (Ca , Cb)
     → DSk ₑ3 (prod ₑ3 (ext ₑ3 (ε ₑ3) (fstᵉ O₄)) (ext ₑ3 (ε ₑ3) (fstᵉ O₄))) (fstᵉ H₄) σ (Ca , Cc)
  Bc σ Ca Cb Cc r₂ r₁ = bcomp3 σ Ca Cb Cc r₂ r₁

  -- (Composition.Step03's BPt, E1, E12 at a 3-face)

  -- the point of TotY at the edge τ of a level-2 boundary over (Ca , Cb), in
  -- bcomp2's spelling
  BPt4 : (σ : Thᵉ (suc (suc (suc (suc zero)))) (suc d)) (Ca Cb : LvlR.CS' (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ (fstᵉ O₄)))) σ) (R : DSk (suc (suc zero)) (prod (suc (suc zero)) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ (fstᵉ O₄))) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ (fstᵉ O₄)))) (fstᵉ (fstᵉ H₄)) σ (Ca , Cb)) (τ : Thᵉ (suc (suc zero)) (suc (suc (suc (suc zero))))) → TotY (σ ⊙ᵉ τ)
  BPt4 σ Ca Cb R τ =
      res (suc zero) (prod (suc zero) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ (fstᵉ O₄)))) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ (fstᵉ O₄))))) σ τ (LvlR.dec (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ (fstᵉ O₄)))) σ Ca , LvlR.dec (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ (fstᵉ O₄)))) σ Cb)
    , LvlR.lab (sndᵉ (prod (suc (suc zero)) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ (fstᵉ O₄))) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ (fstᵉ O₄))))) σ (Ca , Cb) τ
    , dres (suc zero) (prod (suc zero) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ (fstᵉ O₄)))) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ (fstᵉ O₄))))) (fstᵉ (fstᵉ (fstᵉ H₄))) σ τ (LvlR.dec (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ (fstᵉ O₄)))) σ Ca , LvlR.dec (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ (fstᵉ O₄)))) σ Cb) (fst R)
    , ix {(suc (suc zero))} {(suc (suc (suc (suc zero))))} {BE4 σ Ca Cb (fst R)} (snd R) τ

  -- the edge of one reindexing
  module E1₄ {Δ : CTw (suc (suc zero)) d} (f : CMap (suc (suc zero)) Δ (prod (suc (suc zero)) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ (fstᵉ O₄))) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ (fstᵉ O₄))))) {σ : Thᵉ (suc (suc (suc (suc zero)))) (suc d)} (c : CS (suc (suc zero)) Δ σ) (q : DSk (suc (suc zero)) Δ (rx (suc (suc zero)) f (fstᵉ (fstᵉ H₄))) σ c) where
    SPt : (τ : Thᵉ (suc (suc zero)) (suc (suc (suc (suc zero))))) → TotY (σ ⊙ᵉ τ)
    SPt τ =
        cmS (suc zero) (fstᵉ f) (σ ⊙ᵉ τ) (res (suc zero) (fstᵉ Δ) σ τ (LvlR.dec (sndᵉ Δ) σ c))
      , LvlM.mL (sndᵉ f) (σ ⊙ᵉ τ) (res (suc zero) (fstᵉ Δ) σ τ (LvlR.dec (sndᵉ Δ) σ c)) (LvlR.lab (sndᵉ Δ) σ c τ)
      , φ (suc zero) (fstᵉ f) (fstᵉ (fstᵉ (fstᵉ H₄))) (σ ⊙ᵉ τ) (res (suc zero) (fstᵉ Δ) σ τ (LvlR.dec (sndᵉ Δ) σ c))
          (dres (suc zero) (fstᵉ Δ) (rx (suc zero) (fstᵉ f) (fstᵉ (fstᵉ (fstᵉ H₄)))) σ τ (LvlR.dec (sndᵉ Δ) σ c) (fst q))
      , ix {(suc (suc zero))} {(suc (suc (suc (suc zero))))} {λ τ' → sndᵉ (rx (suc (suc zero)) f (fstᵉ (fstᵉ H₄))) (σ ⊙ᵉ τ') (res (suc zero) (fstᵉ Δ) σ τ' (LvlR.dec (sndᵉ Δ) σ c)) (LvlR.lab (sndᵉ Δ) σ c τ') (dres (suc zero) (fstᵉ Δ) (rx (suc zero) (fstᵉ f) (fstᵉ (fstᵉ (fstᵉ H₄)))) σ τ' (LvlR.dec (sndᵉ Δ) σ c) (fst q))} (snd q) τ

    edge : (R : DSk (suc (suc zero)) (prod (suc (suc zero)) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ (fstᵉ O₄))) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ (fstᵉ O₄)))) (fstᵉ (fstᵉ H₄)) σ (cmS (suc (suc zero)) f σ c)) → φ (suc (suc zero)) f (fstᵉ (fstᵉ H₄)) σ c q ≡ᶠ R → (τ : Thᵉ (suc (suc zero)) (suc (suc (suc (suc zero)))))
         → SPt τ ≡ᶠ BPt4 σ (fst (cmS (suc (suc zero)) f σ c)) (snd (cmS (suc (suc zero)) f σ c)) R τ
    edge .(φ (suc (suc zero)) f (fstᵉ (fstᵉ H₄)) σ c q) reflᶠ τ =
         tg {G = sndᵉ (fstᵉ (fstᵉ H₄))} (RxStep.pp (suc zero) (rx (suc zero)) (φ (suc zero)) (φ-nat (suc zero)) f (fstᵉ (fstᵉ H₄)) σ c τ) (LvlM.mL-lab (sndᵉ f) σ c τ (RxStep.pp (suc zero) (rx (suc zero)) (φ (suc zero)) (φ-nat (suc zero)) f (fstᵉ (fstᵉ H₄)) σ c τ))
            (RxStep.pq (suc zero) (rx (suc zero)) (φ (suc zero)) (φ-nat (suc zero)) f (fstᵉ (fstᵉ H₄)) σ c (fst q) τ) (ix {(suc (suc zero))} {(suc (suc (suc (suc zero))))} {λ τ' → sndᵉ (rx (suc (suc zero)) f (fstᵉ (fstᵉ H₄))) (σ ⊙ᵉ τ') (res (suc zero) (fstᵉ Δ) σ τ' (LvlR.dec (sndᵉ Δ) σ c)) (LvlR.lab (sndᵉ Δ) σ c τ') (dres (suc zero) (fstᵉ Δ) (rx (suc zero) (fstᵉ f) (fstᵉ (fstᵉ (fstᵉ H₄)))) σ τ' (LvlR.dec (sndᵉ Δ) σ c) (fst q))} (snd q) τ)
      ∙ᶠ ap4 (symᶠ (ix-tab (λ τ' → RxStep.φL (suc zero) (rx (suc zero)) (φ (suc zero)) (φ-nat (suc zero)) f (fstᵉ (fstᵉ H₄)) σ c (fst q) τ' (ix {(suc (suc zero))} {(suc (suc (suc (suc zero))))} {λ τ' → sndᵉ (rx (suc (suc zero)) f (fstᵉ (fstᵉ H₄))) (σ ⊙ᵉ τ') (res (suc zero) (fstᵉ Δ) σ τ' (LvlR.dec (sndᵉ Δ) σ c)) (LvlR.lab (sndᵉ Δ) σ c τ') (dres (suc zero) (fstᵉ Δ) (rx (suc zero) (fstᵉ f) (fstᵉ (fstᵉ (fstᵉ H₄)))) σ τ' (LvlR.dec (sndᵉ Δ) σ c) (fst q))} (snd q) τ')) τ))

  -- the edge of two reindexings, along g then f
  module E12₄ {Δ Θ : CTw (suc (suc zero)) d} (f : CMap (suc (suc zero)) Θ (prod (suc (suc zero)) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ (fstᵉ O₄))) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ (fstᵉ O₄))))) (g : CMap (suc (suc zero)) Δ Θ) {σ : Thᵉ (suc (suc (suc (suc zero)))) (suc d)} (c : CS (suc (suc zero)) Δ σ)
             (q : DSk (suc (suc zero)) Δ (rx (suc (suc zero)) g (rx (suc (suc zero)) f (fstᵉ (fstᵉ H₄)))) σ c) where
    SPt : (τ : Thᵉ (suc (suc zero)) (suc (suc (suc (suc zero))))) → TotY (σ ⊙ᵉ τ)
    SPt τ =
        cmS (suc zero) (fstᵉ f) (σ ⊙ᵉ τ) (cmS (suc zero) (fstᵉ g) (σ ⊙ᵉ τ) (res (suc zero) (fstᵉ Δ) σ τ (LvlR.dec (sndᵉ Δ) σ c)))
      , LvlM.mL (sndᵉ f) (σ ⊙ᵉ τ) (cmS (suc zero) (fstᵉ g) (σ ⊙ᵉ τ) (res (suc zero) (fstᵉ Δ) σ τ (LvlR.dec (sndᵉ Δ) σ c)))
          (LvlM.mL (sndᵉ g) (σ ⊙ᵉ τ) (res (suc zero) (fstᵉ Δ) σ τ (LvlR.dec (sndᵉ Δ) σ c)) (LvlR.lab (sndᵉ Δ) σ c τ))
      , φ (suc zero) (fstᵉ f) (fstᵉ (fstᵉ (fstᵉ H₄))) (σ ⊙ᵉ τ) (cmS (suc zero) (fstᵉ g) (σ ⊙ᵉ τ) (res (suc zero) (fstᵉ Δ) σ τ (LvlR.dec (sndᵉ Δ) σ c)))
          (φ (suc zero) (fstᵉ g) (rx (suc zero) (fstᵉ f) (fstᵉ (fstᵉ (fstᵉ H₄)))) (σ ⊙ᵉ τ) (res (suc zero) (fstᵉ Δ) σ τ (LvlR.dec (sndᵉ Δ) σ c))
             (dres (suc zero) (fstᵉ Δ) (rx (suc zero) (fstᵉ g) (rx (suc zero) (fstᵉ f) (fstᵉ (fstᵉ (fstᵉ H₄))))) σ τ (LvlR.dec (sndᵉ Δ) σ c) (fst q)))
      , ix {(suc (suc zero))} {(suc (suc (suc (suc zero))))} {λ τ' → sndᵉ (rx (suc (suc zero)) g (rx (suc (suc zero)) f (fstᵉ (fstᵉ H₄)))) (σ ⊙ᵉ τ') (res (suc zero) (fstᵉ Δ) σ τ' (LvlR.dec (sndᵉ Δ) σ c)) (LvlR.lab (sndᵉ Δ) σ c τ') (dres (suc zero) (fstᵉ Δ) (rx (suc zero) (fstᵉ g) (rx (suc zero) (fstᵉ f) (fstᵉ (fstᵉ (fstᵉ H₄))))) σ τ' (LvlR.dec (sndᵉ Δ) σ c) (fst q))} (snd q) τ

    edge : (R : DSk (suc (suc zero)) (prod (suc (suc zero)) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ (fstᵉ O₄))) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ (fstᵉ O₄)))) (fstᵉ (fstᵉ H₄)) σ (cmS (suc (suc zero)) f σ (cmS (suc (suc zero)) g σ c)))
         → φ (suc (suc zero)) f (fstᵉ (fstᵉ H₄)) σ (cmS (suc (suc zero)) g σ c) (φ (suc (suc zero)) g (rx (suc (suc zero)) f (fstᵉ (fstᵉ H₄))) σ c q) ≡ᶠ R → (τ : Thᵉ (suc (suc zero)) (suc (suc (suc (suc zero)))))
         → SPt τ ≡ᶠ BPt4 σ (fst (cmS (suc (suc zero)) f σ (cmS (suc (suc zero)) g σ c))) (snd (cmS (suc (suc zero)) f σ (cmS (suc (suc zero)) g σ c))) R τ
    edge R β τ =
         tgm {F = sndᵉ (fstᵉ (fstᵉ H₄))} {fS = λ i c → cmS (suc zero) (fstᵉ f) i c} {fT = λ i c y → LvlM.mL (sndᵉ f) i c y}
             {fU = λ i c r → φ (suc zero) (fstᵉ f) (fstᵉ (fstᵉ (fstᵉ H₄))) i c r}
             (RxStep.pp (suc zero) (rx (suc zero)) (φ (suc zero)) (φ-nat (suc zero)) g (rx (suc (suc zero)) f (fstᵉ (fstᵉ H₄))) σ c τ) (LvlM.mL-lab (sndᵉ g) σ c τ (RxStep.pp (suc zero) (rx (suc zero)) (φ (suc zero)) (φ-nat (suc zero)) g (rx (suc (suc zero)) f (fstᵉ (fstᵉ H₄))) σ c τ))
             (RxStep.pq (suc zero) (rx (suc zero)) (φ (suc zero)) (φ-nat (suc zero)) g (rx (suc (suc zero)) f (fstᵉ (fstᵉ H₄))) σ c (fst q) τ) (ix {(suc (suc zero))} {(suc (suc (suc (suc zero))))} {λ τ' → sndᵉ (rx (suc (suc zero)) g (rx (suc (suc zero)) f (fstᵉ (fstᵉ H₄)))) (σ ⊙ᵉ τ') (res (suc zero) (fstᵉ Δ) σ τ' (LvlR.dec (sndᵉ Δ) σ c)) (LvlR.lab (sndᵉ Δ) σ c τ') (dres (suc zero) (fstᵉ Δ) (rx (suc zero) (fstᵉ g) (rx (suc zero) (fstᵉ f) (fstᵉ (fstᵉ (fstᵉ H₄))))) σ τ' (LvlR.dec (sndᵉ Δ) σ c) (fst q))} (snd q) τ)
      ∙ᶠ ap4 (symᶠ (ix-tab (λ τ' → RxStep.φL (suc zero) (rx (suc zero)) (φ (suc zero)) (φ-nat (suc zero)) g (rx (suc (suc zero)) f (fstᵉ (fstᵉ H₄))) σ c (fst q) τ' (ix {(suc (suc zero))} {(suc (suc (suc (suc zero))))} {λ τ' → sndᵉ (rx (suc (suc zero)) g (rx (suc (suc zero)) f (fstᵉ (fstᵉ H₄)))) (σ ⊙ᵉ τ') (res (suc zero) (fstᵉ Δ) σ τ' (LvlR.dec (sndᵉ Δ) σ c)) (LvlR.lab (sndᵉ Δ) σ c τ') (dres (suc zero) (fstᵉ Δ) (rx (suc zero) (fstᵉ g) (rx (suc zero) (fstᵉ f) (fstᵉ (fstᵉ (fstᵉ H₄))))) σ τ' (LvlR.dec (sndᵉ Δ) σ c) (fst q))} (snd q) τ')) τ))
      ∙ᶠ E1₄.edge f (cmS (suc (suc zero)) g σ c) (φ (suc (suc zero)) g (rx (suc (suc zero)) f (fstᵉ (fstᵉ H₄))) σ c q) R β τ

  ----------------------------------------------------------------------
  -- Coercions along paths of indices.

  BPtC : (σ : Thᵉ (suc (suc (suc (suc zero)))) (suc d)) {c c' : CS (suc (suc zero)) (prod (suc (suc zero)) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ (fstᵉ O₄))) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ (fstᵉ O₄)))) σ} (P : c ≡ᶠ c') (R : DSk (suc (suc zero)) (prod (suc (suc zero)) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ (fstᵉ O₄))) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ (fstᵉ O₄)))) (fstᵉ (fstᵉ H₄)) σ c) (τ : Thᵉ (suc (suc zero)) (suc (suc (suc (suc zero)))))
       → BPt4 σ (fst c') (snd c') (coeᶠ (apᶠ (DSk (suc (suc zero)) (prod (suc (suc zero)) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ (fstᵉ O₄))) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ (fstᵉ O₄)))) (fstᵉ (fstᵉ H₄)) σ) P) R) τ ≡ᶠ BPt4 σ (fst c) (snd c) R τ
  BPtC σ reflᶠ R τ = reflᶠ

  BPhiC : {Θ : CTw (suc (suc zero)) d} (f : CMap (suc (suc zero)) Θ (prod (suc (suc zero)) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ (fstᵉ O₄))) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ (fstᵉ O₄))))) (σ : Thᵉ (suc (suc (suc (suc zero)))) (suc d)) {c c' : CS (suc (suc zero)) Θ σ} (P : c ≡ᶠ c')
          (x : DSk (suc (suc zero)) Θ (rx (suc (suc zero)) f (fstᵉ (fstᵉ H₄))) σ c) (τ : Thᵉ (suc (suc zero)) (suc (suc (suc (suc zero)))))
        → BPt4 σ (fst (cmS (suc (suc zero)) f σ c')) (snd (cmS (suc (suc zero)) f σ c')) (φ (suc (suc zero)) f (fstᵉ (fstᵉ H₄)) σ c' (coeᶠ (apᶠ (DSk (suc (suc zero)) Θ (rx (suc (suc zero)) f (fstᵉ (fstᵉ H₄))) σ) P) x)) τ
          ≡ᶠ BPt4 σ (fst (cmS (suc (suc zero)) f σ c)) (snd (cmS (suc (suc zero)) f σ c)) (φ (suc (suc zero)) f (fstᵉ (fstᵉ H₄)) σ c x) τ
  BPhiC f σ reflᶠ x τ = reflᶠ

  ----------------------------------------------------------------------
  -- The edges of level-3 reindexings.

  module E1₃₂ {Δ : CTw (suc (suc (suc zero))) d} (f : CMap (suc (suc (suc zero))) Δ (prod (suc (suc (suc zero))) (ext (suc (suc (suc zero))) (ε (suc (suc (suc zero)))) (fstᵉ O₄)) (ext (suc (suc (suc zero))) (ε (suc (suc (suc zero)))) (fstᵉ O₄)))) {σ : Thᵉ (suc (suc (suc (suc zero)))) (suc d)} (c : CS (suc (suc (suc zero))) Δ σ) (q : DSk (suc (suc (suc zero))) Δ (rx (suc (suc (suc zero))) f (fstᵉ H₄)) σ c) where
    edge : (R : DSk (suc (suc (suc zero))) (prod (suc (suc (suc zero))) (ext (suc (suc (suc zero))) (ε (suc (suc (suc zero)))) (fstᵉ O₄)) (ext (suc (suc (suc zero))) (ε (suc (suc (suc zero)))) (fstᵉ O₄))) (fstᵉ H₄) σ (cmS (suc (suc (suc zero))) f σ c)) → φ (suc (suc (suc zero))) f (fstᵉ H₄) σ c q ≡ᶠ R → (τ : Thᵉ (suc (suc zero)) (suc (suc (suc (suc zero)))))
         → E1₄.SPt (fstᵉ f) (LvlR.dec (sndᵉ Δ) σ c) (fst q) τ
           ≡ᶠ BPt4 σ (LvlR.dec (sndᵉ (ext (suc (suc (suc zero))) (ε (suc (suc (suc zero)))) (fstᵉ O₄))) σ (fst (cmS (suc (suc (suc zero))) f σ c))) (LvlR.dec (sndᵉ (ext (suc (suc (suc zero))) (ε (suc (suc (suc zero)))) (fstᵉ O₄))) σ (snd (cmS (suc (suc (suc zero))) f σ c))) (fst R) τ
    edge .(φ (suc (suc (suc zero))) f (fstᵉ H₄) σ c q) reflᶠ τ =
         E1₄.edge (fstᵉ f) (LvlR.dec (sndᵉ Δ) σ c) (fst q) _ reflᶠ τ
      ∙ᶠ symᶠ (BPtC σ (symᶠ (LvlM.mS-dec (sndᵉ f) σ c)) (φ (suc (suc zero)) (fstᵉ f) (fstᵉ (fstᵉ H₄)) σ (LvlR.dec (sndᵉ Δ) σ c) (fst q)) τ)

  module E12₃₂ {Δ Θ : CTw (suc (suc (suc zero))) d} (f : CMap (suc (suc (suc zero))) Θ (prod (suc (suc (suc zero))) (ext (suc (suc (suc zero))) (ε (suc (suc (suc zero)))) (fstᵉ O₄)) (ext (suc (suc (suc zero))) (ε (suc (suc (suc zero)))) (fstᵉ O₄)))) (g : CMap (suc (suc (suc zero))) Δ Θ) {σ : Thᵉ (suc (suc (suc (suc zero)))) (suc d)} (c : CS (suc (suc (suc zero))) Δ σ)
               (q : DSk (suc (suc (suc zero))) Δ (rx (suc (suc (suc zero))) g (rx (suc (suc (suc zero))) f (fstᵉ H₄))) σ c) where
    edge : (R : DSk (suc (suc (suc zero))) (prod (suc (suc (suc zero))) (ext (suc (suc (suc zero))) (ε (suc (suc (suc zero)))) (fstᵉ O₄)) (ext (suc (suc (suc zero))) (ε (suc (suc (suc zero)))) (fstᵉ O₄))) (fstᵉ H₄) σ (cmS (suc (suc (suc zero))) f σ (cmS (suc (suc (suc zero))) g σ c)))
         → φ (suc (suc (suc zero))) f (fstᵉ H₄) σ (cmS (suc (suc (suc zero))) g σ c) (φ (suc (suc (suc zero))) g (rx (suc (suc (suc zero))) f (fstᵉ H₄)) σ c q) ≡ᶠ R → (τ : Thᵉ (suc (suc zero)) (suc (suc (suc (suc zero)))))
         → E12₄.SPt (fstᵉ f) (fstᵉ g) (LvlR.dec (sndᵉ Δ) σ c) (fst q) τ
           ≡ᶠ BPt4 σ (LvlR.dec (sndᵉ (ext (suc (suc (suc zero))) (ε (suc (suc (suc zero)))) (fstᵉ O₄))) σ (fst (cmS (suc (suc (suc zero))) f σ (cmS (suc (suc (suc zero))) g σ c)))) (LvlR.dec (sndᵉ (ext (suc (suc (suc zero))) (ε (suc (suc (suc zero)))) (fstᵉ O₄))) σ (snd (cmS (suc (suc (suc zero))) f σ (cmS (suc (suc (suc zero))) g σ c)))) (fst R) τ
    edge .(φ (suc (suc (suc zero))) f (fstᵉ H₄) σ (cmS (suc (suc (suc zero))) g σ c) (φ (suc (suc (suc zero))) g (rx (suc (suc (suc zero))) f (fstᵉ H₄)) σ c q)) reflᶠ τ =
         E12₄.edge (fstᵉ f) (fstᵉ g) (LvlR.dec (sndᵉ Δ) σ c) (fst q) _ reflᶠ τ
      ∙ᶠ symᶠ (BPhiC (fstᵉ f) σ (symᶠ (LvlM.mS-dec (sndᵉ g) σ c)) (φ (suc (suc zero)) (fstᵉ g) (rx (suc (suc zero)) (fstᵉ f) (fstᵉ (fstᵉ H₄))) σ (LvlR.dec (sndᵉ Δ) σ c) (fst q)) τ)
      ∙ᶠ symᶠ (BPtC σ (symᶠ (LvlM.mS-dec (sndᵉ f) σ (cmS (suc (suc (suc zero))) g σ c))) (φ (suc (suc zero)) (fstᵉ f) (fstᵉ (fstᵉ H₄)) σ (LvlR.dec (sndᵉ Θ) σ (cmS (suc (suc (suc zero))) g σ c)) (fst (φ (suc (suc (suc zero))) g (rx (suc (suc (suc zero))) f (fstᵉ H₄)) σ c q))) τ)

  ----------------------------------------------------------------------
  -- At a 3-face σ and the generic pair s.

  -- The bridge at the edges: mc₃'s edge label (C1u's, spelled at
  -- (fstᵉ O₄, fstᵉ H₄)) is cmp of its inputs spelled at (O₄, H₄).
  -- It holds on the nose, but checking reflᶠ for it exceeds 13 GB in
  -- 170 s; so it is an input here.
  BrE₁Ty : SSet
  BrE₁Ty = (σ' : Thᵉ (suc (suc zero)) (suc d)) (s' : CS (suc zero) (fstᵉ (fstᵉ (fstᵉ (CompM.G O₄ H₄)))) σ') (x' : LvlR.CL (sndᵉ (fstᵉ (fstᵉ (CompM.G O₄ H₄)))) σ' s')
         → sndᵉ (fstᵉ mc₃) σ' s' x' ≡ᶠ cmp σ' _ _ _ _ _ _ _ _ (snd (fst x')) (snd x')

  module AtE (hE₁ : BrE₁Ty) (σ : Thᵉ (suc (suc (suc (suc zero)))) (suc d)) (s : CS (suc (suc (suc zero))) (fstᵉ (CompM.G O₄ H₄)) σ) where
