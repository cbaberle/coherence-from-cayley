{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- The transfer at triangles: the boundary of the composite of a generic pair
-- is the composite of the two boundaries.
--
-- Over C2's parameters (O₃, H₃, mv', cmp):
--
--   BPt        the point of TotY at an edge of a level-2 boundary, in
--              bcomp2's spelling;
--   E1, E12    the edge τ of one reindexing φ(f), resp. of two, φ(f)
--              after φ(g), as a path in TotY from the reindexed edge of
--              the source boundary to BPt of any boundary R with a
--              path φ(…) ≡ᶠ R (pp, mL-lab, pq by tg/tgm, then ix-tab);
--   E2tot      an edge of the composite: cmp at coerced inputs, coerced
--              along DB, is any label Z joined to cmp of the sources by
--              a path in TotY (G2Tot, tc, TK);
--   At.HZ      the output's chain: the section's value at the restricted
--              generic point, dsk's coercion (tcu along dres-dsk), then
--              E12 along w2 and pr x₁ x₃;
--   At.gen     the transfer for any boundaries R₂₃, R₁₂, Ro equal to the
--              three reindexings, given the vertex identity
--              bcompV (fst R₂₃) (fst R₁₂) ≡ᶠ fst Ro: the vertex part by
--              that path, the three edges by E2tot;
--   tr2        Tr2Ty: gen at R23, R12, Rout, all four paths reflᶠ.
--
-- Why gen: comparing anything that contains a projection of the named
-- boundaries (fst (R12 σ s), ix (snd (R12 σ s)) τ) with a differently
-- spelled term unfolds the double reindexing and exceeds 17 GB.  Over
-- variable boundaries every edge comparison is between neutral terms;
-- the four instantiating paths compare whole boundaries (cheap), and the
-- vertex identity is cheap only with bcompV on the left.
------------------------------------------------------------------------

module Cayley.Comparison.Model.Letters.Composition.Step03 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; _≡ᶠ_ ; reflᶠ ; symᶠ ; apᶠ ; coeᶠ ; Thᵉ ; done ; keep ; skip ; _⊙ᵉ_ ; ix ; ix-tab)
open import Cayley.Comparison.Model.OuterTransport using (_∙ᶠ_)
open import Cayley.Comparison.Model.OuterSigma using (fstᵉ ; sndᵉ)
open import Cayley.Comparison.Model.Contexts
open import Cayley.Comparison.Model.Terms using (ε ; ext ; dsk ; dres-dsk)
open import Cayley.Comparison.Model.SectionMaps using (prod ; pr)
open import Cayley.Comparison.Model.Interpretation.Composition using (module CompM)
open import Cayley.Comparison.Model.Reindexing using (module RxStep ; rx ; φ ; φ-nat ; cmS ; LvlM ; CMap)
open import Cayley.Comparison.Model.Clauses using (module Model)
open import Cayley.Comparison.Model.Letters.Composition.Step01 using (module C1 ; module C1u)
open import Cayley.Comparison.Model.Letters.Composition.Step02

module C2T {d : ℕᵉ} (O₃ : DTw (suc (suc (suc zero))) (ε (suc (suc (suc zero))) {d}))
          (H₃ : DTw (suc (suc (suc zero))) (prod (suc (suc (suc zero))) (ext (suc (suc (suc zero))) (ε (suc (suc (suc zero)))) O₃) (ext (suc (suc (suc zero))) (ε (suc (suc (suc zero)))) O₃)))
          (mv' : (v : Thᵉ (suc zero) (suc d))
                 (la lb lc : LvlR.CL (sndᵉ (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃)))) v tt)
               → sndᵉ (fstᵉ (fstᵉ H₃)) v tt (lb , lc) tt → sndᵉ (fstᵉ (fstᵉ H₃)) v tt (la , lb) tt
               → sndᵉ (fstᵉ (fstᵉ H₃)) v tt (la , lc) tt)
          (cmp : C1.LComp1 (fstᵉ O₃) (fstᵉ H₃) mv') where
  open C2 O₃ H₃ mv' cmp

  -- change of the fourth component of a point of TotY
  ap4 : {σ' : Thᵉ (suc (suc zero)) (suc d)} {c : CS (suc zero) (prod (suc zero) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃))) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃)))) σ'} {y : LvlR.CL (sndᵉ (prod (suc (suc zero)) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃)) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃)))) σ' c} {r : DSk (suc zero) (prod (suc zero) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃))) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃)))) (fstᵉ (fstᵉ H₃)) σ' c}
        {g g' : sndᵉ (fstᵉ H₃) σ' c y r} → g ≡ᶠ g' → _≡ᶠ_ {A = TotY σ'} (c , y , r , g) (c , y , r , g')
  ap4 reflᶠ = reflᶠ

  -- the point of TotY at the edge τ of a level-2 boundary over (Ca , Cb), in
  -- bcomp2's spelling
  BPt : (σ : Thᵉ (suc (suc (suc zero))) (suc d)) (Ca Cb : LvlR.CS' (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) σ) (R : DSk (suc (suc zero)) (prod (suc (suc zero)) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃)) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) (fstᵉ H₃) σ (Ca , Cb)) (τ : Thᵉ (suc (suc zero)) (suc (suc (suc zero)))) → TotY (σ ⊙ᵉ τ)
  BPt σ Ca Cb R τ =
      res (suc zero) (prod (suc zero) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃))) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃)))) σ τ (LvlR.dec (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) σ Ca , LvlR.dec (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) σ Cb)
    , LvlR.lab (sndᵉ (prod (suc (suc zero)) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃)) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃)))) σ (Ca , Cb) τ
    , dres (suc zero) (prod (suc zero) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃))) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃)))) (fstᵉ (fstᵉ H₃)) σ τ (LvlR.dec (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) σ Ca , LvlR.dec (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) σ Cb) (fst R)
    , ix {(suc (suc zero))} {(suc (suc (suc zero)))} {BE σ Ca Cb (fst R)} (snd R) τ

  -- the edge of one reindexing
  module E1 {Δ : CTw (suc (suc zero)) d} (f : CMap (suc (suc zero)) Δ (prod (suc (suc zero)) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃)) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃)))) {σ : Thᵉ (suc (suc (suc zero))) (suc d)} (c : CS (suc (suc zero)) Δ σ) (q : DSk (suc (suc zero)) Δ (rx (suc (suc zero)) f (fstᵉ H₃)) σ c) where
    SPt : (τ : Thᵉ (suc (suc zero)) (suc (suc (suc zero)))) → TotY (σ ⊙ᵉ τ)
    SPt τ =
        cmS (suc zero) (fstᵉ f) (σ ⊙ᵉ τ) (res (suc zero) (fstᵉ Δ) σ τ (LvlR.dec (sndᵉ Δ) σ c))
      , LvlM.mL (sndᵉ f) (σ ⊙ᵉ τ) (res (suc zero) (fstᵉ Δ) σ τ (LvlR.dec (sndᵉ Δ) σ c)) (LvlR.lab (sndᵉ Δ) σ c τ)
      , φ (suc zero) (fstᵉ f) (fstᵉ (fstᵉ H₃)) (σ ⊙ᵉ τ) (res (suc zero) (fstᵉ Δ) σ τ (LvlR.dec (sndᵉ Δ) σ c))
          (dres (suc zero) (fstᵉ Δ) (rx (suc zero) (fstᵉ f) (fstᵉ (fstᵉ H₃))) σ τ (LvlR.dec (sndᵉ Δ) σ c) (fst q))
      , ix {(suc (suc zero))} {(suc (suc (suc zero)))} {λ τ' → sndᵉ (rx (suc (suc zero)) f (fstᵉ H₃)) (σ ⊙ᵉ τ') (res (suc zero) (fstᵉ Δ) σ τ' (LvlR.dec (sndᵉ Δ) σ c)) (LvlR.lab (sndᵉ Δ) σ c τ') (dres (suc zero) (fstᵉ Δ) (rx (suc zero) (fstᵉ f) (fstᵉ (fstᵉ H₃))) σ τ' (LvlR.dec (sndᵉ Δ) σ c) (fst q))} (snd q) τ

    edge : (R : DSk (suc (suc zero)) (prod (suc (suc zero)) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃)) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) (fstᵉ H₃) σ (cmS (suc (suc zero)) f σ c)) → φ (suc (suc zero)) f (fstᵉ H₃) σ c q ≡ᶠ R → (τ : Thᵉ (suc (suc zero)) (suc (suc (suc zero))))
         → SPt τ ≡ᶠ BPt σ (fst (cmS (suc (suc zero)) f σ c)) (snd (cmS (suc (suc zero)) f σ c)) R τ
    edge .(φ (suc (suc zero)) f (fstᵉ H₃) σ c q) reflᶠ τ =
         tg {G = sndᵉ (fstᵉ H₃)} (RxStep.pp (suc zero) (rx (suc zero)) (φ (suc zero)) (φ-nat (suc zero)) f (fstᵉ H₃) σ c τ) (LvlM.mL-lab (sndᵉ f) σ c τ (RxStep.pp (suc zero) (rx (suc zero)) (φ (suc zero)) (φ-nat (suc zero)) f (fstᵉ H₃) σ c τ))
            (RxStep.pq (suc zero) (rx (suc zero)) (φ (suc zero)) (φ-nat (suc zero)) f (fstᵉ H₃) σ c (fst q) τ) (ix {(suc (suc zero))} {(suc (suc (suc zero)))} {λ τ' → sndᵉ (rx (suc (suc zero)) f (fstᵉ H₃)) (σ ⊙ᵉ τ') (res (suc zero) (fstᵉ Δ) σ τ' (LvlR.dec (sndᵉ Δ) σ c)) (LvlR.lab (sndᵉ Δ) σ c τ') (dres (suc zero) (fstᵉ Δ) (rx (suc zero) (fstᵉ f) (fstᵉ (fstᵉ H₃))) σ τ' (LvlR.dec (sndᵉ Δ) σ c) (fst q))} (snd q) τ)
      ∙ᶠ ap4 (symᶠ (ix-tab (λ τ' → RxStep.φL (suc zero) (rx (suc zero)) (φ (suc zero)) (φ-nat (suc zero)) f (fstᵉ H₃) σ c (fst q) τ' (ix {(suc (suc zero))} {(suc (suc (suc zero)))} {λ τ' → sndᵉ (rx (suc (suc zero)) f (fstᵉ H₃)) (σ ⊙ᵉ τ') (res (suc zero) (fstᵉ Δ) σ τ' (LvlR.dec (sndᵉ Δ) σ c)) (LvlR.lab (sndᵉ Δ) σ c τ') (dres (suc zero) (fstᵉ Δ) (rx (suc zero) (fstᵉ f) (fstᵉ (fstᵉ H₃))) σ τ' (LvlR.dec (sndᵉ Δ) σ c) (fst q))} (snd q) τ')) τ))

  -- the edge of two reindexings, along g then f
  module E12 {Δ Θ : CTw (suc (suc zero)) d} (f : CMap (suc (suc zero)) Θ (prod (suc (suc zero)) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃)) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃)))) (g : CMap (suc (suc zero)) Δ Θ) {σ : Thᵉ (suc (suc (suc zero))) (suc d)} (c : CS (suc (suc zero)) Δ σ)
             (q : DSk (suc (suc zero)) Δ (rx (suc (suc zero)) g (rx (suc (suc zero)) f (fstᵉ H₃))) σ c) where
    SPt : (τ : Thᵉ (suc (suc zero)) (suc (suc (suc zero)))) → TotY (σ ⊙ᵉ τ)
    SPt τ =
        cmS (suc zero) (fstᵉ f) (σ ⊙ᵉ τ) (cmS (suc zero) (fstᵉ g) (σ ⊙ᵉ τ) (res (suc zero) (fstᵉ Δ) σ τ (LvlR.dec (sndᵉ Δ) σ c)))
      , LvlM.mL (sndᵉ f) (σ ⊙ᵉ τ) (cmS (suc zero) (fstᵉ g) (σ ⊙ᵉ τ) (res (suc zero) (fstᵉ Δ) σ τ (LvlR.dec (sndᵉ Δ) σ c)))
          (LvlM.mL (sndᵉ g) (σ ⊙ᵉ τ) (res (suc zero) (fstᵉ Δ) σ τ (LvlR.dec (sndᵉ Δ) σ c)) (LvlR.lab (sndᵉ Δ) σ c τ))
      , φ (suc zero) (fstᵉ f) (fstᵉ (fstᵉ H₃)) (σ ⊙ᵉ τ) (cmS (suc zero) (fstᵉ g) (σ ⊙ᵉ τ) (res (suc zero) (fstᵉ Δ) σ τ (LvlR.dec (sndᵉ Δ) σ c)))
          (φ (suc zero) (fstᵉ g) (rx (suc zero) (fstᵉ f) (fstᵉ (fstᵉ H₃))) (σ ⊙ᵉ τ) (res (suc zero) (fstᵉ Δ) σ τ (LvlR.dec (sndᵉ Δ) σ c))
             (dres (suc zero) (fstᵉ Δ) (rx (suc zero) (fstᵉ g) (rx (suc zero) (fstᵉ f) (fstᵉ (fstᵉ H₃)))) σ τ (LvlR.dec (sndᵉ Δ) σ c) (fst q)))
      , ix {(suc (suc zero))} {(suc (suc (suc zero)))} {λ τ' → sndᵉ (rx (suc (suc zero)) g (rx (suc (suc zero)) f (fstᵉ H₃))) (σ ⊙ᵉ τ') (res (suc zero) (fstᵉ Δ) σ τ' (LvlR.dec (sndᵉ Δ) σ c)) (LvlR.lab (sndᵉ Δ) σ c τ') (dres (suc zero) (fstᵉ Δ) (rx (suc zero) (fstᵉ g) (rx (suc zero) (fstᵉ f) (fstᵉ (fstᵉ H₃)))) σ τ' (LvlR.dec (sndᵉ Δ) σ c) (fst q))} (snd q) τ

    edge : (R : DSk (suc (suc zero)) (prod (suc (suc zero)) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃)) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) (fstᵉ H₃) σ (cmS (suc (suc zero)) f σ (cmS (suc (suc zero)) g σ c)))
         → φ (suc (suc zero)) f (fstᵉ H₃) σ (cmS (suc (suc zero)) g σ c) (φ (suc (suc zero)) g (rx (suc (suc zero)) f (fstᵉ H₃)) σ c q) ≡ᶠ R → (τ : Thᵉ (suc (suc zero)) (suc (suc (suc zero))))
         → SPt τ ≡ᶠ BPt σ (fst (cmS (suc (suc zero)) f σ (cmS (suc (suc zero)) g σ c))) (snd (cmS (suc (suc zero)) f σ (cmS (suc (suc zero)) g σ c))) R τ
    edge R β τ =
         tgm {F = sndᵉ (fstᵉ H₃)} {fS = λ i c → cmS (suc zero) (fstᵉ f) i c} {fT = λ i c y → LvlM.mL (sndᵉ f) i c y}
             {fU = λ i c r → φ (suc zero) (fstᵉ f) (fstᵉ (fstᵉ H₃)) i c r}
             (RxStep.pp (suc zero) (rx (suc zero)) (φ (suc zero)) (φ-nat (suc zero)) g (rx (suc (suc zero)) f (fstᵉ H₃)) σ c τ) (LvlM.mL-lab (sndᵉ g) σ c τ (RxStep.pp (suc zero) (rx (suc zero)) (φ (suc zero)) (φ-nat (suc zero)) g (rx (suc (suc zero)) f (fstᵉ H₃)) σ c τ))
             (RxStep.pq (suc zero) (rx (suc zero)) (φ (suc zero)) (φ-nat (suc zero)) g (rx (suc (suc zero)) f (fstᵉ H₃)) σ c (fst q) τ) (ix {(suc (suc zero))} {(suc (suc (suc zero)))} {λ τ' → sndᵉ (rx (suc (suc zero)) g (rx (suc (suc zero)) f (fstᵉ H₃))) (σ ⊙ᵉ τ') (res (suc zero) (fstᵉ Δ) σ τ' (LvlR.dec (sndᵉ Δ) σ c)) (LvlR.lab (sndᵉ Δ) σ c τ') (dres (suc zero) (fstᵉ Δ) (rx (suc zero) (fstᵉ g) (rx (suc zero) (fstᵉ f) (fstᵉ (fstᵉ H₃)))) σ τ' (LvlR.dec (sndᵉ Δ) σ c) (fst q))} (snd q) τ)
      ∙ᶠ ap4 (symᶠ (ix-tab (λ τ' → RxStep.φL (suc zero) (rx (suc zero)) (φ (suc zero)) (φ-nat (suc zero)) g (rx (suc (suc zero)) f (fstᵉ H₃)) σ c (fst q) τ' (ix {(suc (suc zero))} {(suc (suc (suc zero)))} {λ τ' → sndᵉ (rx (suc (suc zero)) g (rx (suc (suc zero)) f (fstᵉ H₃))) (σ ⊙ᵉ τ') (res (suc zero) (fstᵉ Δ) σ τ' (LvlR.dec (sndᵉ Δ) σ c)) (LvlR.lab (sndᵉ Δ) σ c τ') (dres (suc zero) (fstᵉ Δ) (rx (suc zero) (fstᵉ g) (rx (suc zero) (fstᵉ f) (fstᵉ (fstᵉ H₃)))) σ τ' (LvlR.dec (sndᵉ Δ) σ c) (fst q))} (snd q) τ')) τ))
      ∙ᶠ E1.edge f (cmS (suc (suc zero)) g σ c) (φ (suc (suc zero)) g (rx (suc (suc zero)) f (fstᵉ H₃)) σ c q) R β τ

  -- an edge of the composite from total-space paths of its inputs and output
  E2tot : {σ' : Thᵉ (suc (suc zero)) (suc d)}
          {Ca Cb Cc Ca' Cb' Cc' : LvlR.CS' (sndᵉ (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃)))) σ'}
          {La : LvlR.CL (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) σ' Ca} {Lb : LvlR.CL (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) σ' Cb} {Lc : LvlR.CL (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) σ' Cc}
          {La' : LvlR.CL (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) σ' Ca'} {Lb' : LvlR.CL (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) σ' Cb'} {Lc' : LvlR.CL (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) σ' Cc'}
          {R₂₃ : DSk (suc zero) (prod (suc zero) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃))) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃)))) (fstᵉ (fstᵉ H₃)) σ' (Cb , Cc)} {R₁₂ : DSk (suc zero) (prod (suc zero) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃))) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃)))) (fstᵉ (fstᵉ H₃)) σ' (Ca , Cb)}
          {R₂₃' : DSk (suc zero) (prod (suc zero) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃))) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃)))) (fstᵉ (fstᵉ H₃)) σ' (Cb' , Cc')} {R₁₂' : DSk (suc zero) (prod (suc zero) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃))) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃)))) (fstᵉ (fstᵉ H₃)) σ' (Ca' , Cb')}
          {X : sndᵉ (fstᵉ H₃) σ' (Cb , Cc) (Lb , Lc) R₂₃} {Y : sndᵉ (fstᵉ H₃) σ' (Ca , Cb) (La , Lb) R₁₂}
          {X' : sndᵉ (fstᵉ H₃) σ' (Cb' , Cc') (Lb' , Lc') R₂₃'} {Y' : sndᵉ (fstᵉ H₃) σ' (Ca' , Cb') (La' , Lb') R₁₂'}
        → _≡ᶠ_ {A = TotY σ'} ((Cb , Cc) , (Lb , Lc) , R₂₃ , X) ((Cb' , Cc') , (Lb' , Lc') , R₂₃' , X')
        → _≡ᶠ_ {A = TotY σ'} ((Ca , Cb) , (La , Lb) , R₁₂ , Y) ((Ca' , Cb') , (La' , Lb') , R₁₂' , Y')
        → {Ro : DSk (suc zero) (prod (suc zero) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃))) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃)))) (fstᵉ (fstᵉ H₃)) σ' (Ca' , Cc')} (D : C1.bcomp (fstᵉ O₃) (fstᵉ H₃) mv' σ' Ca' Cb' Cc' R₂₃' R₁₂' ≡ᶠ Ro)
        → {Z : sndᵉ (fstᵉ H₃) σ' (Ca' , Cc') (La' , Lc') Ro}
        → _≡ᶠ_ {A = TotY σ'} ((Ca , Cc) , (La , Lc) , C1.bcomp (fstᵉ O₃) (fstᵉ H₃) mv' σ' Ca Cb Cc R₂₃ R₁₂ , cmp σ' Ca Cb Cc La Lb Lc R₂₃ R₁₂ X Y)
                             ((Ca' , Cc') , (La' , Lc') , Ro , Z)
        → coeᶠ (apᶠ (sndᵉ (fstᵉ H₃) σ' (Ca' , Cc') (La' , Lc')) D) (cmp σ' Ca' Cb' Cc' La' Lb' Lc' R₂₃' R₁₂' X' Y') ≡ᶠ Z
  E2tot H₁ H₂ D HZ = TK (symᶠ (G2Tot H₁ H₂ ∙ᶠ tc {F = sndᵉ (fstᵉ H₃) _} D _) ∙ᶠ HZ)

  pc3 : {A₁ A₂ A₃ : Set} {x₁ y₁ : A₁} {x₂ y₂ : A₂} {x₃ y₃ : A₃} → x₁ ≡ᶠ y₁ → x₂ ≡ᶠ y₂ → x₃ ≡ᶠ y₃
      → _≡ᶠ_ {A = (A₁ × (A₂ × ⊤)) × ((A₃ × ⊤) × (⊤ × ⊤))} ((x₁ , (x₂ , tt)) , ((x₃ , tt) , (tt , tt))) ((y₁ , (y₂ , tt)) , ((y₃ , tt) , (tt , tt)))
  pc3 reflᶠ reflᶠ reflᶠ = reflᶠ

  module At (σ : Thᵉ (suc (suc (suc zero))) (suc d)) (s : CS (suc (suc zero)) (fstᵉ (CompM.G O₃ H₃)) σ) where

    -- the edge of the output's boundary at the restricted generic point
    -- (dsk's clause)
    dE : (τ : Thᵉ (suc (suc zero)) (suc (suc (suc zero)))) → sndᵉ (fstᵉ (CompM.Hac O₃ H₃)) (σ ⊙ᵉ τ) (res (suc zero) (fstᵉ (fstᵉ (CompM.G O₃ H₃))) σ τ (LvlR.dec (sndᵉ (fstᵉ (CompM.G O₃ H₃))) σ s)) (LvlR.lab (sndᵉ (fstᵉ (CompM.G O₃ H₃))) σ s τ)
                                (dres (suc zero) (fstᵉ (fstᵉ (CompM.G O₃ H₃))) (fstᵉ (fstᵉ (CompM.Hac O₃ H₃))) σ τ (LvlR.dec (sndᵉ (fstᵉ (CompM.G O₃ H₃))) σ s) (dsk (suc zero) (fstᵉ (fstᵉ (CompM.G O₃ H₃))) (fstᵉ (fstᵉ (CompM.Hac O₃ H₃))) (fstᵉ (C1u.mc₁u O₃ H₃ mv' cmp)) σ (LvlR.dec (sndᵉ (fstᵉ (CompM.G O₃ H₃))) σ s)))
    dE τ = coeᶠ (apᶠ (sndᵉ (fstᵉ (CompM.Hac O₃ H₃)) (σ ⊙ᵉ τ) (res (suc zero) (fstᵉ (fstᵉ (CompM.G O₃ H₃))) σ τ (LvlR.dec (sndᵉ (fstᵉ (CompM.G O₃ H₃))) σ s)) (LvlR.lab (sndᵉ (fstᵉ (CompM.G O₃ H₃))) σ s τ))
                     (symᶠ (dres-dsk (suc zero) (fstᵉ (fstᵉ (CompM.G O₃ H₃))) (fstᵉ (fstᵉ (CompM.Hac O₃ H₃))) (fstᵉ (C1u.mc₁u O₃ H₃ mv' cmp)) σ τ (LvlR.dec (sndᵉ (fstᵉ (CompM.G O₃ H₃))) σ s))))
                (sndᵉ (C1u.mc₁u O₃ H₃ mv' cmp) (σ ⊙ᵉ τ) (res (suc zero) (fstᵉ (fstᵉ (CompM.G O₃ H₃))) σ τ (LvlR.dec (sndᵉ (fstᵉ (CompM.G O₃ H₃))) σ s)) (LvlR.lab (sndᵉ (fstᵉ (CompM.G O₃ H₃))) σ s τ))

    -- the output's chain at τ: the section's value, dsk's coercion, then E12
    -- along w2 and pr x₁ x₃
    HZ : (Ro : DSk (suc (suc zero)) (prod (suc (suc zero)) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃)) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) (fstᵉ H₃) σ ((fst (cmS (suc (suc zero)) (fstᵉ (pr (suc (suc (suc zero))) (CompM.x₁ O₃ H₃) (CompM.x₂ O₃ H₃))) σ (cmS (suc (suc zero)) (fstᵉ (Model.wkᴹ O₃ H₃ {CompM.Θ₃ O₃ H₃} {CompM.Hbc O₃ H₃})) σ (fst s)))) , (snd (cmS (suc (suc zero)) (fstᵉ (pr (suc (suc (suc zero))) (CompM.x₂ O₃ H₃) (CompM.x₃ O₃ H₃))) σ (fst (fst s))))))
         (βo : φ (suc (suc zero)) (fstᵉ (pr (suc (suc (suc zero))) (CompM.x₁ O₃ H₃) (CompM.x₃ O₃ H₃))) (fstᵉ H₃) σ (cmS (suc (suc zero)) (fstᵉ (CompM.w2 O₃ H₃)) σ s) (φ (suc (suc zero)) (fstᵉ (CompM.w2 O₃ H₃)) (rx (suc (suc zero)) (fstᵉ (pr (suc (suc (suc zero))) (CompM.x₁ O₃ H₃) (CompM.x₃ O₃ H₃))) (fstᵉ H₃)) σ s (dsk (suc (suc zero)) (fstᵉ (CompM.G O₃ H₃)) (fstᵉ (CompM.Hac O₃ H₃)) (C1u.mc₁u O₃ H₃ mv' cmp) σ s)) ≡ᶠ Ro)
         (τ : Thᵉ (suc (suc zero)) (suc (suc (suc zero)))) → _
    HZ Ro βo τ =
         tcu {F = sndᵉ (fstᵉ H₃) (σ ⊙ᵉ τ)}
             {fU = λ r → φ (suc zero) (fstᵉ (fstᵉ (pr (suc (suc (suc zero))) (CompM.x₁ O₃ H₃) (CompM.x₃ O₃ H₃)))) (fstᵉ (fstᵉ H₃)) (σ ⊙ᵉ τ) (cmS (suc zero) (fstᵉ (fstᵉ (CompM.w2 O₃ H₃))) (σ ⊙ᵉ τ) (res (suc zero) (fstᵉ (fstᵉ (CompM.G O₃ H₃))) σ τ (LvlR.dec (sndᵉ (fstᵉ (CompM.G O₃ H₃))) σ s)))
                           (φ (suc zero) (fstᵉ (fstᵉ (CompM.w2 O₃ H₃))) (rx (suc zero) (fstᵉ (fstᵉ (pr (suc (suc (suc zero))) (CompM.x₁ O₃ H₃) (CompM.x₃ O₃ H₃)))) (fstᵉ (fstᵉ H₃))) (σ ⊙ᵉ τ) (res (suc zero) (fstᵉ (fstᵉ (CompM.G O₃ H₃))) σ τ (LvlR.dec (sndᵉ (fstᵉ (CompM.G O₃ H₃))) σ s)) r)}
             (symᶠ (dres-dsk (suc zero) (fstᵉ (fstᵉ (CompM.G O₃ H₃))) (fstᵉ (fstᵉ (CompM.Hac O₃ H₃))) (fstᵉ (C1u.mc₁u O₃ H₃ mv' cmp)) σ τ (LvlR.dec (sndᵉ (fstᵉ (CompM.G O₃ H₃))) σ s)))
             (sndᵉ (C1u.mc₁u O₃ H₃ mv' cmp) (σ ⊙ᵉ τ) (res (suc zero) (fstᵉ (fstᵉ (CompM.G O₃ H₃))) σ τ (LvlR.dec (sndᵉ (fstᵉ (CompM.G O₃ H₃))) σ s)) (LvlR.lab (sndᵉ (fstᵉ (CompM.G O₃ H₃))) σ s τ))
      ∙ᶠ ap4 (symᶠ (ix-tab dE τ))
      ∙ᶠ E12.edge (fstᵉ (pr (suc (suc (suc zero))) (CompM.x₁ O₃ H₃) (CompM.x₃ O₃ H₃))) (fstᵉ (CompM.w2 O₃ H₃)) s (dsk (suc (suc zero)) (fstᵉ (CompM.G O₃ H₃)) (fstᵉ (CompM.Hac O₃ H₃)) (C1u.mc₁u O₃ H₃ mv' cmp) σ s) Ro βo τ

    gen : (R₂₃ : DSk (suc (suc zero)) (prod (suc (suc zero)) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃)) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) (fstᵉ H₃) σ ((fst (cmS (suc (suc zero)) (fstᵉ (pr (suc (suc (suc zero))) (CompM.x₂ O₃ H₃) (CompM.x₃ O₃ H₃))) σ (fst (fst s)))) , (snd (cmS (suc (suc zero)) (fstᵉ (pr (suc (suc (suc zero))) (CompM.x₂ O₃ H₃) (CompM.x₃ O₃ H₃))) σ (fst (fst s)))))) (R₁₂ : DSk (suc (suc zero)) (prod (suc (suc zero)) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃)) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) (fstᵉ H₃) σ ((fst (cmS (suc (suc zero)) (fstᵉ (pr (suc (suc (suc zero))) (CompM.x₁ O₃ H₃) (CompM.x₂ O₃ H₃))) σ (cmS (suc (suc zero)) (fstᵉ (Model.wkᴹ O₃ H₃ {CompM.Θ₃ O₃ H₃} {CompM.Hbc O₃ H₃})) σ (fst s)))) , (fst (cmS (suc (suc zero)) (fstᵉ (pr (suc (suc (suc zero))) (CompM.x₂ O₃ H₃) (CompM.x₃ O₃ H₃))) σ (fst (fst s))))))
          (Ro : DSk (suc (suc zero)) (prod (suc (suc zero)) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃)) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) (fstᵉ H₃) σ ((fst (cmS (suc (suc zero)) (fstᵉ (pr (suc (suc (suc zero))) (CompM.x₁ O₃ H₃) (CompM.x₂ O₃ H₃))) σ (cmS (suc (suc zero)) (fstᵉ (Model.wkᴹ O₃ H₃ {CompM.Θ₃ O₃ H₃} {CompM.Hbc O₃ H₃})) σ (fst s)))) , (snd (cmS (suc (suc zero)) (fstᵉ (pr (suc (suc (suc zero))) (CompM.x₂ O₃ H₃) (CompM.x₃ O₃ H₃))) σ (fst (fst s))))))
        → (φ (suc (suc zero)) (fstᵉ (pr (suc (suc (suc zero))) (CompM.x₂ O₃ H₃) (CompM.x₃ O₃ H₃))) (fstᵉ H₃) σ (fst (fst s)) (snd (fst s))) ≡ᶠ R₂₃ → (φ (suc (suc zero)) (fstᵉ (pr (suc (suc (suc zero))) (CompM.x₁ O₃ H₃) (CompM.x₂ O₃ H₃))) (fstᵉ H₃) σ (cmS (suc (suc zero)) (fstᵉ (Model.wkᴹ O₃ H₃ {CompM.Θ₃ O₃ H₃} {CompM.Hbc O₃ H₃})) σ (fst s)) (φ (suc (suc zero)) (fstᵉ (Model.wkᴹ O₃ H₃ {CompM.Θ₃ O₃ H₃} {CompM.Hbc O₃ H₃})) (rx (suc (suc zero)) (fstᵉ (pr (suc (suc (suc zero))) (CompM.x₁ O₃ H₃) (CompM.x₂ O₃ H₃))) (fstᵉ H₃)) σ (fst s) (snd s))) ≡ᶠ R₁₂ → (φ (suc (suc zero)) (fstᵉ (pr (suc (suc (suc zero))) (CompM.x₁ O₃ H₃) (CompM.x₃ O₃ H₃))) (fstᵉ H₃) σ (cmS (suc (suc zero)) (fstᵉ (CompM.w2 O₃ H₃)) σ s) (φ (suc (suc zero)) (fstᵉ (CompM.w2 O₃ H₃)) (rx (suc (suc zero)) (fstᵉ (pr (suc (suc (suc zero))) (CompM.x₁ O₃ H₃) (CompM.x₃ O₃ H₃))) (fstᵉ H₃)) σ s (dsk (suc (suc zero)) (fstᵉ (CompM.G O₃ H₃)) (fstᵉ (CompM.Hac O₃ H₃)) (C1u.mc₁u O₃ H₃ mv' cmp) σ s))) ≡ᶠ Ro
        → bcompV σ (LvlR.dec (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) σ (fst (cmS (suc (suc zero)) (fstᵉ (pr (suc (suc (suc zero))) (CompM.x₁ O₃ H₃) (CompM.x₂ O₃ H₃))) σ (cmS (suc (suc zero)) (fstᵉ (Model.wkᴹ O₃ H₃ {CompM.Θ₃ O₃ H₃} {CompM.Hbc O₃ H₃})) σ (fst s))))) (LvlR.dec (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) σ (fst (cmS (suc (suc zero)) (fstᵉ (pr (suc (suc (suc zero))) (CompM.x₂ O₃ H₃) (CompM.x₃ O₃ H₃))) σ (fst (fst s))))) (LvlR.dec (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) σ (snd (cmS (suc (suc zero)) (fstᵉ (pr (suc (suc (suc zero))) (CompM.x₂ O₃ H₃) (CompM.x₃ O₃ H₃))) σ (fst (fst s))))) (fst R₂₃) (fst R₁₂) ≡ᶠ fst Ro
        → Ro ≡ᶠ bcomp2 σ (fst (cmS (suc (suc zero)) (fstᵉ (pr (suc (suc (suc zero))) (CompM.x₁ O₃ H₃) (CompM.x₂ O₃ H₃))) σ (cmS (suc (suc zero)) (fstᵉ (Model.wkᴹ O₃ H₃ {CompM.Θ₃ O₃ H₃} {CompM.Hbc O₃ H₃})) σ (fst s)))) (fst (cmS (suc (suc zero)) (fstᵉ (pr (suc (suc (suc zero))) (CompM.x₂ O₃ H₃) (CompM.x₃ O₃ H₃))) σ (fst (fst s)))) (snd (cmS (suc (suc zero)) (fstᵉ (pr (suc (suc (suc zero))) (CompM.x₂ O₃ H₃) (CompM.x₃ O₃ H₃))) σ (fst (fst s)))) R₂₃ R₁₂
    gen R₂₃ R₁₂ (_ , ro₁) β₂₃ β₁₂ βo reflᶠ = symᶠ (apsnd (pc3 (e (keep (keep (skip done)))) (e (keep (skip (keep done)))) (e (skip (keep (keep done))))))
      where
        e : (τ : Thᵉ (suc (suc zero)) (suc (suc (suc zero)))) → _
        e τ = E2tot (E1.edge (fstᵉ (pr (suc (suc (suc zero))) (CompM.x₂ O₃ H₃) (CompM.x₃ O₃ H₃))) (fst (fst s)) (snd (fst s)) R₂₃ β₂₃ τ)
                    (E12.edge (fstᵉ (pr (suc (suc (suc zero))) (CompM.x₁ O₃ H₃) (CompM.x₂ O₃ H₃))) (fstᵉ (Model.wkᴹ O₃ H₃ {CompM.Θ₃ O₃ H₃} {CompM.Hbc O₃ H₃})) (fst s) (snd s) R₁₂ β₁₂ τ)
                    (symᶠ (DB σ (LvlR.dec (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) σ (fst (cmS (suc (suc zero)) (fstᵉ (pr (suc (suc (suc zero))) (CompM.x₁ O₃ H₃) (CompM.x₂ O₃ H₃))) σ (cmS (suc (suc zero)) (fstᵉ (Model.wkᴹ O₃ H₃ {CompM.Θ₃ O₃ H₃} {CompM.Hbc O₃ H₃})) σ (fst s))))) (LvlR.dec (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) σ (fst (cmS (suc (suc zero)) (fstᵉ (pr (suc (suc (suc zero))) (CompM.x₂ O₃ H₃) (CompM.x₃ O₃ H₃))) σ (fst (fst s))))) (LvlR.dec (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) σ (snd (cmS (suc (suc zero)) (fstᵉ (pr (suc (suc (suc zero))) (CompM.x₂ O₃ H₃) (CompM.x₃ O₃ H₃))) σ (fst (fst s))))) (fst R₂₃) (fst R₁₂) τ))
                    (HZ _ βo τ)

  tr2 : Tr2Ty
  tr2 σ s = At.gen σ s (R23 σ s) (R12 σ s) (Rout σ s) reflᶠ reflᶠ reflᶠ reflᶠ
