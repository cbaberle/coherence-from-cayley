{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- At a 3-face, the triangles of a boundary that is substituted into once or
-- twice, and those of a composite, as points of the total space of triangle
-- labels.
--
-- This is Step08 one dimension up; Step14 uses it for the triangles of the
-- transfer.
--
-- Over Letters.Transfer.Step08's parameters:
--
--   TotY3, G3Tot, ap4₃, BPt3, E1₃, E12₃, E3tot
--            C2's and Composition.Step03's total-space lemmas one level up:
--            the triangle point of a level-3 boundary at a 3-face, the
--            triangles of one and two level-3 reindexings (RxStep at k = 2),
--            and a triangle of the composite (cmp2 coerced along C3B.DB₂)
--            from total-space paths;
--   tcI      a coercion as a path in a total space, with the path and
--            the label implicit (for the triangle statement of
--            Transfer.Step14).
------------------------------------------------------------------------

module Cayley.Comparison.Model.Letters.Transfer.Step09 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; _≡ᶠ_ ; reflᶠ ; symᶠ ; apᶠ ; coeᶠ ; Thᵉ ; _⊙ᵉ_ ; ix ; ix-tab)
open import Cayley.Comparison.Model.OuterTransport using (_∙ᶠ_)
open import Cayley.Comparison.Model.OuterSigma using (fstᵉ ; sndᵉ)
open import Cayley.Comparison.Model.Contexts
open import Cayley.Comparison.Model.Terms using (ε ; ext)
open import Cayley.Comparison.Model.SectionMaps using (prod)
open import Cayley.Comparison.Model.Reindexing using (module RxStep ; rx ; φ ; φ-nat ; cmS ; LvlM ; CMap)
open import Cayley.Comparison.Model.Letters.Composition.Step01 using (module C1)
open import Cayley.Comparison.Model.Letters.Composition.Step02
open import Cayley.Comparison.Model.Letters.Strict.HigherLevels using (ₑ4)
open import Cayley.Comparison.Model.Letters.Transfer.Step04 using (module C3B)

-- A path of the tuples of the four triangles of the 3-simplex (012,
-- 013, 023, 123: ΠTh 3 4 at fixed dimensions).
pc4 : {A₀ A₁ A₂ A₃ : Set} {x₀ y₀ : A₀} {x₁ y₁ : A₁} {x₂ y₂ : A₂} {x₃ y₃ : A₃}
    → x₀ ≡ᶠ y₀ → x₁ ≡ᶠ y₁ → x₂ ≡ᶠ y₂ → x₃ ≡ᶠ y₃
    → _≡ᶠ_ {A = ((A₀ × (A₁ × ⊤)) × ((A₂ × ⊤) × (⊤ × ⊤))) × (((A₃ × ⊤) × (⊤ × ⊤)) × ((⊤ × ⊤) × (⊤ × ⊤)))}
           (((x₀ , (x₁ , tt)) , ((x₂ , tt) , (tt , tt))) , (((x₃ , tt) , (tt , tt)) , ((tt , tt) , (tt , tt))))
           (((y₀ , (y₁ , tt)) , ((y₂ , tt) , (tt , tt))) , (((y₃ , tt) , (tt , tt)) , ((tt , tt) , (tt , tt))))
pc4 reflᶠ reflᶠ reflᶠ reflᶠ = reflᶠ

-- A coercion as a path in a total space, read off the coerced label.
tcI : {C : Set} {T U : C → Set} {F : (c : C) → T c → U c → Set} {c : C} {x : T c}
      {v v' : U c} {e : v' ≡ᶠ v} {g : F c x v}
    → _≡ᶠ_ {A = Σ C (λ c → Σ (T c) (λ y → Σ (U c) (λ r → F c y r)))} (c , x , v , g) (c , x , v' , coeᶠ (apᶠ (F c x) (symᶠ e)) g)
tcI {e = reflᶠ} = reflᶠ

module T3T {d : ℕᵉ} (O₄ : DTw ₑ4 (ε ₑ4 {d}))
           (H₄ : DTw ₑ4 (prod ₑ4 (ext ₑ4 (ε ₑ4) O₄) (ext ₑ4 (ε ₑ4) O₄)))
           (mv' : (v : Thᵉ (suc zero) (suc d)) (la lb lc : LvlR.CL (sndᵉ (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ (fstᵉ O₄))))) v tt)
                → sndᵉ (fstᵉ (fstᵉ (fstᵉ H₄))) v tt (lb , lc) tt → sndᵉ (fstᵉ (fstᵉ (fstᵉ H₄))) v tt (la , lb) tt → sndᵉ (fstᵉ (fstᵉ (fstᵉ H₄))) v tt (la , lc) tt)
           (cmp : C1.LComp1 (fstᵉ (fstᵉ O₄)) (fstᵉ (fstᵉ H₄)) mv')
           (cmp2 : C2.LComp2 (fstᵉ O₄) (fstᵉ H₄) mv' cmp)
           (E : C2.Tr2Ty (fstᵉ O₄) (fstᵉ H₄) mv' cmp) where

  open C3B (fstᵉ O₄) (fstᵉ H₄) mv' cmp cmp2 using (BT4)

  -- (Composition.Step02's TotY, G2Tot and Composition.Step03's ap4, BPt, E1,
  -- E12, E2tot one level up)

  -- cmp on total spaces
  TotY3 : Thᵉ (suc (suc (suc zero))) (suc d) → Set
  TotY3 σ' = Σ (CS (suc (suc zero)) (prod (suc (suc zero)) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ (fstᵉ O₄))) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ (fstᵉ O₄)))) σ') (λ c → Σ (LvlR.CL (sndᵉ (prod (suc (suc (suc zero))) (ext (suc (suc (suc zero))) (ε (suc (suc (suc zero)))) (fstᵉ O₄)) (ext (suc (suc (suc zero))) (ε (suc (suc (suc zero)))) (fstᵉ O₄)))) σ' c)
              (λ y → Σ (DSk (suc (suc zero)) (prod (suc (suc zero)) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ (fstᵉ O₄))) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ (fstᵉ O₄)))) (fstᵉ (fstᵉ H₄)) σ' c) (λ r → sndᵉ (fstᵉ H₄) σ' c y r)))

  G3Tot : {σ' : Thᵉ (suc (suc (suc zero))) (suc d)} {Ca Cb Cc Ca' Cb' Cc' : LvlR.CS' (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ (fstᵉ O₄)))) σ'}
          {La : LvlR.CL (sndᵉ (ext (suc (suc (suc zero))) (ε (suc (suc (suc zero)))) (fstᵉ O₄))) σ' Ca} {Lb : LvlR.CL (sndᵉ (ext (suc (suc (suc zero))) (ε (suc (suc (suc zero)))) (fstᵉ O₄))) σ' Cb} {Lc : LvlR.CL (sndᵉ (ext (suc (suc (suc zero))) (ε (suc (suc (suc zero)))) (fstᵉ O₄))) σ' Cc}
          {La' : LvlR.CL (sndᵉ (ext (suc (suc (suc zero))) (ε (suc (suc (suc zero)))) (fstᵉ O₄))) σ' Ca'} {Lb' : LvlR.CL (sndᵉ (ext (suc (suc (suc zero))) (ε (suc (suc (suc zero)))) (fstᵉ O₄))) σ' Cb'} {Lc' : LvlR.CL (sndᵉ (ext (suc (suc (suc zero))) (ε (suc (suc (suc zero)))) (fstᵉ O₄))) σ' Cc'}
          {R₂₃ : DSk (suc (suc zero)) (prod (suc (suc zero)) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ (fstᵉ O₄))) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ (fstᵉ O₄)))) (fstᵉ (fstᵉ H₄)) σ' (Cb , Cc)} {R₁₂ : DSk (suc (suc zero)) (prod (suc (suc zero)) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ (fstᵉ O₄))) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ (fstᵉ O₄)))) (fstᵉ (fstᵉ H₄)) σ' (Ca , Cb)}
          {R₂₃' : DSk (suc (suc zero)) (prod (suc (suc zero)) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ (fstᵉ O₄))) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ (fstᵉ O₄)))) (fstᵉ (fstᵉ H₄)) σ' (Cb' , Cc')} {R₁₂' : DSk (suc (suc zero)) (prod (suc (suc zero)) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ (fstᵉ O₄))) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ (fstᵉ O₄)))) (fstᵉ (fstᵉ H₄)) σ' (Ca' , Cb')}
          {u : sndᵉ (fstᵉ H₄) σ' (Cb , Cc) (Lb , Lc) R₂₃} {w : sndᵉ (fstᵉ H₄) σ' (Ca , Cb) (La , Lb) R₁₂}
          {u' : sndᵉ (fstᵉ H₄) σ' (Cb' , Cc') (Lb' , Lc') R₂₃'} {w' : sndᵉ (fstᵉ H₄) σ' (Ca' , Cb') (La' , Lb') R₁₂'}
        → _≡ᶠ_ {A = TotY3 σ'} ((Cb , Cc) , (Lb , Lc) , R₂₃ , u) ((Cb' , Cc') , (Lb' , Lc') , R₂₃' , u')
        → _≡ᶠ_ {A = TotY3 σ'} ((Ca , Cb) , (La , Lb) , R₁₂ , w) ((Ca' , Cb') , (La' , Lb') , R₁₂' , w')
        → _≡ᶠ_ {A = TotY3 σ'} ((Ca , Cc) , (La , Lc) , C2.bcomp2 (fstᵉ O₄) (fstᵉ H₄) mv' cmp σ' Ca Cb Cc R₂₃ R₁₂ , cmp2 σ' Ca Cb Cc La Lb Lc R₂₃ R₁₂ u w)
                             ((Ca' , Cc') , (La' , Lc') , C2.bcomp2 (fstᵉ O₄) (fstᵉ H₄) mv' cmp σ' Ca' Cb' Cc' R₂₃' R₁₂' , cmp2 σ' Ca' Cb' Cc' La' Lb' Lc' R₂₃' R₁₂' u' w')
  G3Tot reflᶠ reflᶠ = reflᶠ

  -- change of the fourth component of a point of TotY3
  ap4₃ : {σ' : Thᵉ (suc (suc (suc zero))) (suc d)} {c : CS (suc (suc zero)) (prod (suc (suc zero)) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ (fstᵉ O₄))) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ (fstᵉ O₄)))) σ'} {y : LvlR.CL (sndᵉ (prod (suc (suc (suc zero))) (ext (suc (suc (suc zero))) (ε (suc (suc (suc zero)))) (fstᵉ O₄)) (ext (suc (suc (suc zero))) (ε (suc (suc (suc zero)))) (fstᵉ O₄)))) σ' c} {r : DSk (suc (suc zero)) (prod (suc (suc zero)) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ (fstᵉ O₄))) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ (fstᵉ O₄)))) (fstᵉ (fstᵉ H₄)) σ' c}
        {g g' : sndᵉ (fstᵉ H₄) σ' c y r} → g ≡ᶠ g' → _≡ᶠ_ {A = TotY3 σ'} (c , y , r , g) (c , y , r , g')
  ap4₃ reflᶠ = reflᶠ

  -- the point of TotY3 at the edge τ of a level-2 boundary over (Ca , Cb), in
  -- bcomp2's spelling
  BPt3 : (σ : Thᵉ (suc (suc (suc (suc zero)))) (suc d)) (Ca Cb : LvlR.CS' (sndᵉ (ext (suc (suc (suc zero))) (ε (suc (suc (suc zero)))) (fstᵉ O₄))) σ) (R : DSk (suc (suc (suc zero))) (prod (suc (suc (suc zero))) (ext (suc (suc (suc zero))) (ε (suc (suc (suc zero)))) (fstᵉ O₄)) (ext (suc (suc (suc zero))) (ε (suc (suc (suc zero)))) (fstᵉ O₄))) (fstᵉ H₄) σ (Ca , Cb)) (τ : Thᵉ (suc (suc (suc zero))) (suc (suc (suc (suc zero))))) → TotY3 (σ ⊙ᵉ τ)
  BPt3 σ Ca Cb R τ =
      res (suc (suc zero)) (prod (suc (suc zero)) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ (fstᵉ O₄))) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ (fstᵉ O₄)))) σ τ (LvlR.dec (sndᵉ (ext (suc (suc (suc zero))) (ε (suc (suc (suc zero)))) (fstᵉ O₄))) σ Ca , LvlR.dec (sndᵉ (ext (suc (suc (suc zero))) (ε (suc (suc (suc zero)))) (fstᵉ O₄))) σ Cb)
    , LvlR.lab (sndᵉ (prod (suc (suc (suc zero))) (ext (suc (suc (suc zero))) (ε (suc (suc (suc zero)))) (fstᵉ O₄)) (ext (suc (suc (suc zero))) (ε (suc (suc (suc zero)))) (fstᵉ O₄)))) σ (Ca , Cb) τ
    , dres (suc (suc zero)) (prod (suc (suc zero)) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ (fstᵉ O₄))) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ (fstᵉ O₄)))) (fstᵉ (fstᵉ H₄)) σ τ (LvlR.dec (sndᵉ (ext (suc (suc (suc zero))) (ε (suc (suc (suc zero)))) (fstᵉ O₄))) σ Ca , LvlR.dec (sndᵉ (ext (suc (suc (suc zero))) (ε (suc (suc (suc zero)))) (fstᵉ O₄))) σ Cb) (fst R)
    , ix {(suc (suc (suc zero)))} {(suc (suc (suc (suc zero))))} {BT4 σ Ca Cb (fst R)} (snd R) τ

  -- the edge of one reindexing
  module E1₃ {Δ : CTw (suc (suc (suc zero))) d} (f : CMap (suc (suc (suc zero))) Δ (prod (suc (suc (suc zero))) (ext (suc (suc (suc zero))) (ε (suc (suc (suc zero)))) (fstᵉ O₄)) (ext (suc (suc (suc zero))) (ε (suc (suc (suc zero)))) (fstᵉ O₄)))) {σ : Thᵉ (suc (suc (suc (suc zero)))) (suc d)} (c : CS (suc (suc (suc zero))) Δ σ) (q : DSk (suc (suc (suc zero))) Δ (rx (suc (suc (suc zero))) f (fstᵉ H₄)) σ c) where
    SPt : (τ : Thᵉ (suc (suc (suc zero))) (suc (suc (suc (suc zero))))) → TotY3 (σ ⊙ᵉ τ)
    SPt τ =
        cmS (suc (suc zero)) (fstᵉ f) (σ ⊙ᵉ τ) (res (suc (suc zero)) (fstᵉ Δ) σ τ (LvlR.dec (sndᵉ Δ) σ c))
      , LvlM.mL (sndᵉ f) (σ ⊙ᵉ τ) (res (suc (suc zero)) (fstᵉ Δ) σ τ (LvlR.dec (sndᵉ Δ) σ c)) (LvlR.lab (sndᵉ Δ) σ c τ)
      , φ (suc (suc zero)) (fstᵉ f) (fstᵉ (fstᵉ H₄)) (σ ⊙ᵉ τ) (res (suc (suc zero)) (fstᵉ Δ) σ τ (LvlR.dec (sndᵉ Δ) σ c))
          (dres (suc (suc zero)) (fstᵉ Δ) (rx (suc (suc zero)) (fstᵉ f) (fstᵉ (fstᵉ H₄))) σ τ (LvlR.dec (sndᵉ Δ) σ c) (fst q))
      , ix {(suc (suc (suc zero)))} {(suc (suc (suc (suc zero))))} {λ τ' → sndᵉ (rx (suc (suc (suc zero))) f (fstᵉ H₄)) (σ ⊙ᵉ τ') (res (suc (suc zero)) (fstᵉ Δ) σ τ' (LvlR.dec (sndᵉ Δ) σ c)) (LvlR.lab (sndᵉ Δ) σ c τ') (dres (suc (suc zero)) (fstᵉ Δ) (rx (suc (suc zero)) (fstᵉ f) (fstᵉ (fstᵉ H₄))) σ τ' (LvlR.dec (sndᵉ Δ) σ c) (fst q))} (snd q) τ

    edge : (R : DSk (suc (suc (suc zero))) (prod (suc (suc (suc zero))) (ext (suc (suc (suc zero))) (ε (suc (suc (suc zero)))) (fstᵉ O₄)) (ext (suc (suc (suc zero))) (ε (suc (suc (suc zero)))) (fstᵉ O₄))) (fstᵉ H₄) σ (cmS (suc (suc (suc zero))) f σ c)) → φ (suc (suc (suc zero))) f (fstᵉ H₄) σ c q ≡ᶠ R → (τ : Thᵉ (suc (suc (suc zero))) (suc (suc (suc (suc zero)))))
         → SPt τ ≡ᶠ BPt3 σ (fst (cmS (suc (suc (suc zero))) f σ c)) (snd (cmS (suc (suc (suc zero))) f σ c)) R τ
    edge .(φ (suc (suc (suc zero))) f (fstᵉ H₄) σ c q) reflᶠ τ =
         tg {G = sndᵉ (fstᵉ H₄)} (RxStep.pp (suc (suc zero)) (rx (suc (suc zero))) (φ (suc (suc zero))) (φ-nat (suc (suc zero))) f (fstᵉ H₄) σ c τ) (LvlM.mL-lab (sndᵉ f) σ c τ (RxStep.pp (suc (suc zero)) (rx (suc (suc zero))) (φ (suc (suc zero))) (φ-nat (suc (suc zero))) f (fstᵉ H₄) σ c τ))
            (RxStep.pq (suc (suc zero)) (rx (suc (suc zero))) (φ (suc (suc zero))) (φ-nat (suc (suc zero))) f (fstᵉ H₄) σ c (fst q) τ) (ix {(suc (suc (suc zero)))} {(suc (suc (suc (suc zero))))} {λ τ' → sndᵉ (rx (suc (suc (suc zero))) f (fstᵉ H₄)) (σ ⊙ᵉ τ') (res (suc (suc zero)) (fstᵉ Δ) σ τ' (LvlR.dec (sndᵉ Δ) σ c)) (LvlR.lab (sndᵉ Δ) σ c τ') (dres (suc (suc zero)) (fstᵉ Δ) (rx (suc (suc zero)) (fstᵉ f) (fstᵉ (fstᵉ H₄))) σ τ' (LvlR.dec (sndᵉ Δ) σ c) (fst q))} (snd q) τ)
      ∙ᶠ ap4₃ (symᶠ (ix-tab (λ τ' → RxStep.φL (suc (suc zero)) (rx (suc (suc zero))) (φ (suc (suc zero))) (φ-nat (suc (suc zero))) f (fstᵉ H₄) σ c (fst q) τ' (ix {(suc (suc (suc zero)))} {(suc (suc (suc (suc zero))))} {λ τ' → sndᵉ (rx (suc (suc (suc zero))) f (fstᵉ H₄)) (σ ⊙ᵉ τ') (res (suc (suc zero)) (fstᵉ Δ) σ τ' (LvlR.dec (sndᵉ Δ) σ c)) (LvlR.lab (sndᵉ Δ) σ c τ') (dres (suc (suc zero)) (fstᵉ Δ) (rx (suc (suc zero)) (fstᵉ f) (fstᵉ (fstᵉ H₄))) σ τ' (LvlR.dec (sndᵉ Δ) σ c) (fst q))} (snd q) τ')) τ))

  -- the edge of two reindexings, along g then f
  module E12₃ {Δ Θ : CTw (suc (suc (suc zero))) d} (f : CMap (suc (suc (suc zero))) Θ (prod (suc (suc (suc zero))) (ext (suc (suc (suc zero))) (ε (suc (suc (suc zero)))) (fstᵉ O₄)) (ext (suc (suc (suc zero))) (ε (suc (suc (suc zero)))) (fstᵉ O₄)))) (g : CMap (suc (suc (suc zero))) Δ Θ) {σ : Thᵉ (suc (suc (suc (suc zero)))) (suc d)} (c : CS (suc (suc (suc zero))) Δ σ)
             (q : DSk (suc (suc (suc zero))) Δ (rx (suc (suc (suc zero))) g (rx (suc (suc (suc zero))) f (fstᵉ H₄))) σ c) where
    SPt : (τ : Thᵉ (suc (suc (suc zero))) (suc (suc (suc (suc zero))))) → TotY3 (σ ⊙ᵉ τ)
    SPt τ =
        cmS (suc (suc zero)) (fstᵉ f) (σ ⊙ᵉ τ) (cmS (suc (suc zero)) (fstᵉ g) (σ ⊙ᵉ τ) (res (suc (suc zero)) (fstᵉ Δ) σ τ (LvlR.dec (sndᵉ Δ) σ c)))
      , LvlM.mL (sndᵉ f) (σ ⊙ᵉ τ) (cmS (suc (suc zero)) (fstᵉ g) (σ ⊙ᵉ τ) (res (suc (suc zero)) (fstᵉ Δ) σ τ (LvlR.dec (sndᵉ Δ) σ c)))
          (LvlM.mL (sndᵉ g) (σ ⊙ᵉ τ) (res (suc (suc zero)) (fstᵉ Δ) σ τ (LvlR.dec (sndᵉ Δ) σ c)) (LvlR.lab (sndᵉ Δ) σ c τ))
      , φ (suc (suc zero)) (fstᵉ f) (fstᵉ (fstᵉ H₄)) (σ ⊙ᵉ τ) (cmS (suc (suc zero)) (fstᵉ g) (σ ⊙ᵉ τ) (res (suc (suc zero)) (fstᵉ Δ) σ τ (LvlR.dec (sndᵉ Δ) σ c)))
          (φ (suc (suc zero)) (fstᵉ g) (rx (suc (suc zero)) (fstᵉ f) (fstᵉ (fstᵉ H₄))) (σ ⊙ᵉ τ) (res (suc (suc zero)) (fstᵉ Δ) σ τ (LvlR.dec (sndᵉ Δ) σ c))
             (dres (suc (suc zero)) (fstᵉ Δ) (rx (suc (suc zero)) (fstᵉ g) (rx (suc (suc zero)) (fstᵉ f) (fstᵉ (fstᵉ H₄)))) σ τ (LvlR.dec (sndᵉ Δ) σ c) (fst q)))
      , ix {(suc (suc (suc zero)))} {(suc (suc (suc (suc zero))))} {λ τ' → sndᵉ (rx (suc (suc (suc zero))) g (rx (suc (suc (suc zero))) f (fstᵉ H₄))) (σ ⊙ᵉ τ') (res (suc (suc zero)) (fstᵉ Δ) σ τ' (LvlR.dec (sndᵉ Δ) σ c)) (LvlR.lab (sndᵉ Δ) σ c τ') (dres (suc (suc zero)) (fstᵉ Δ) (rx (suc (suc zero)) (fstᵉ g) (rx (suc (suc zero)) (fstᵉ f) (fstᵉ (fstᵉ H₄)))) σ τ' (LvlR.dec (sndᵉ Δ) σ c) (fst q))} (snd q) τ

    edge : (R : DSk (suc (suc (suc zero))) (prod (suc (suc (suc zero))) (ext (suc (suc (suc zero))) (ε (suc (suc (suc zero)))) (fstᵉ O₄)) (ext (suc (suc (suc zero))) (ε (suc (suc (suc zero)))) (fstᵉ O₄))) (fstᵉ H₄) σ (cmS (suc (suc (suc zero))) f σ (cmS (suc (suc (suc zero))) g σ c)))
         → φ (suc (suc (suc zero))) f (fstᵉ H₄) σ (cmS (suc (suc (suc zero))) g σ c) (φ (suc (suc (suc zero))) g (rx (suc (suc (suc zero))) f (fstᵉ H₄)) σ c q) ≡ᶠ R → (τ : Thᵉ (suc (suc (suc zero))) (suc (suc (suc (suc zero)))))
         → SPt τ ≡ᶠ BPt3 σ (fst (cmS (suc (suc (suc zero))) f σ (cmS (suc (suc (suc zero))) g σ c))) (snd (cmS (suc (suc (suc zero))) f σ (cmS (suc (suc (suc zero))) g σ c))) R τ
    edge R β τ =
         tgm {F = sndᵉ (fstᵉ H₄)} {fS = λ i c → cmS (suc (suc zero)) (fstᵉ f) i c} {fT = λ i c y → LvlM.mL (sndᵉ f) i c y}
             {fU = λ i c r → φ (suc (suc zero)) (fstᵉ f) (fstᵉ (fstᵉ H₄)) i c r}
             (RxStep.pp (suc (suc zero)) (rx (suc (suc zero))) (φ (suc (suc zero))) (φ-nat (suc (suc zero))) g (rx (suc (suc (suc zero))) f (fstᵉ H₄)) σ c τ) (LvlM.mL-lab (sndᵉ g) σ c τ (RxStep.pp (suc (suc zero)) (rx (suc (suc zero))) (φ (suc (suc zero))) (φ-nat (suc (suc zero))) g (rx (suc (suc (suc zero))) f (fstᵉ H₄)) σ c τ))
             (RxStep.pq (suc (suc zero)) (rx (suc (suc zero))) (φ (suc (suc zero))) (φ-nat (suc (suc zero))) g (rx (suc (suc (suc zero))) f (fstᵉ H₄)) σ c (fst q) τ) (ix {(suc (suc (suc zero)))} {(suc (suc (suc (suc zero))))} {λ τ' → sndᵉ (rx (suc (suc (suc zero))) g (rx (suc (suc (suc zero))) f (fstᵉ H₄))) (σ ⊙ᵉ τ') (res (suc (suc zero)) (fstᵉ Δ) σ τ' (LvlR.dec (sndᵉ Δ) σ c)) (LvlR.lab (sndᵉ Δ) σ c τ') (dres (suc (suc zero)) (fstᵉ Δ) (rx (suc (suc zero)) (fstᵉ g) (rx (suc (suc zero)) (fstᵉ f) (fstᵉ (fstᵉ H₄)))) σ τ' (LvlR.dec (sndᵉ Δ) σ c) (fst q))} (snd q) τ)
      ∙ᶠ ap4₃ (symᶠ (ix-tab (λ τ' → RxStep.φL (suc (suc zero)) (rx (suc (suc zero))) (φ (suc (suc zero))) (φ-nat (suc (suc zero))) g (rx (suc (suc (suc zero))) f (fstᵉ H₄)) σ c (fst q) τ' (ix {(suc (suc (suc zero)))} {(suc (suc (suc (suc zero))))} {λ τ' → sndᵉ (rx (suc (suc (suc zero))) g (rx (suc (suc (suc zero))) f (fstᵉ H₄))) (σ ⊙ᵉ τ') (res (suc (suc zero)) (fstᵉ Δ) σ τ' (LvlR.dec (sndᵉ Δ) σ c)) (LvlR.lab (sndᵉ Δ) σ c τ') (dres (suc (suc zero)) (fstᵉ Δ) (rx (suc (suc zero)) (fstᵉ g) (rx (suc (suc zero)) (fstᵉ f) (fstᵉ (fstᵉ H₄)))) σ τ' (LvlR.dec (sndᵉ Δ) σ c) (fst q))} (snd q) τ')) τ))
      ∙ᶠ E1₃.edge f (cmS (suc (suc (suc zero))) g σ c) (φ (suc (suc (suc zero))) g (rx (suc (suc (suc zero))) f (fstᵉ H₄)) σ c q) R β τ

  -- an edge of the composite from total-space paths of its inputs and output
  E3tot : {σ' : Thᵉ (suc (suc (suc zero))) (suc d)}
          {Ca Cb Cc Ca' Cb' Cc' : LvlR.CS' (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ (fstᵉ O₄)))) σ'}
          {La : LvlR.CL (sndᵉ (ext (suc (suc (suc zero))) (ε (suc (suc (suc zero)))) (fstᵉ O₄))) σ' Ca} {Lb : LvlR.CL (sndᵉ (ext (suc (suc (suc zero))) (ε (suc (suc (suc zero)))) (fstᵉ O₄))) σ' Cb} {Lc : LvlR.CL (sndᵉ (ext (suc (suc (suc zero))) (ε (suc (suc (suc zero)))) (fstᵉ O₄))) σ' Cc}
          {La' : LvlR.CL (sndᵉ (ext (suc (suc (suc zero))) (ε (suc (suc (suc zero)))) (fstᵉ O₄))) σ' Ca'} {Lb' : LvlR.CL (sndᵉ (ext (suc (suc (suc zero))) (ε (suc (suc (suc zero)))) (fstᵉ O₄))) σ' Cb'} {Lc' : LvlR.CL (sndᵉ (ext (suc (suc (suc zero))) (ε (suc (suc (suc zero)))) (fstᵉ O₄))) σ' Cc'}
          {R₂₃ : DSk (suc (suc zero)) (prod (suc (suc zero)) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ (fstᵉ O₄))) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ (fstᵉ O₄)))) (fstᵉ (fstᵉ H₄)) σ' (Cb , Cc)} {R₁₂ : DSk (suc (suc zero)) (prod (suc (suc zero)) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ (fstᵉ O₄))) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ (fstᵉ O₄)))) (fstᵉ (fstᵉ H₄)) σ' (Ca , Cb)}
          {R₂₃' : DSk (suc (suc zero)) (prod (suc (suc zero)) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ (fstᵉ O₄))) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ (fstᵉ O₄)))) (fstᵉ (fstᵉ H₄)) σ' (Cb' , Cc')} {R₁₂' : DSk (suc (suc zero)) (prod (suc (suc zero)) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ (fstᵉ O₄))) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ (fstᵉ O₄)))) (fstᵉ (fstᵉ H₄)) σ' (Ca' , Cb')}
          {X : sndᵉ (fstᵉ H₄) σ' (Cb , Cc) (Lb , Lc) R₂₃} {Y : sndᵉ (fstᵉ H₄) σ' (Ca , Cb) (La , Lb) R₁₂}
          {X' : sndᵉ (fstᵉ H₄) σ' (Cb' , Cc') (Lb' , Lc') R₂₃'} {Y' : sndᵉ (fstᵉ H₄) σ' (Ca' , Cb') (La' , Lb') R₁₂'}
        → _≡ᶠ_ {A = TotY3 σ'} ((Cb , Cc) , (Lb , Lc) , R₂₃ , X) ((Cb' , Cc') , (Lb' , Lc') , R₂₃' , X')
        → _≡ᶠ_ {A = TotY3 σ'} ((Ca , Cb) , (La , Lb) , R₁₂ , Y) ((Ca' , Cb') , (La' , Lb') , R₁₂' , Y')
        → {Ro : DSk (suc (suc zero)) (prod (suc (suc zero)) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ (fstᵉ O₄))) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ (fstᵉ O₄)))) (fstᵉ (fstᵉ H₄)) σ' (Ca' , Cc')} (D : C2.bcomp2 (fstᵉ O₄) (fstᵉ H₄) mv' cmp σ' Ca' Cb' Cc' R₂₃' R₁₂' ≡ᶠ Ro)
        → {Z : sndᵉ (fstᵉ H₄) σ' (Ca' , Cc') (La' , Lc') Ro}
        → _≡ᶠ_ {A = TotY3 σ'} ((Ca , Cc) , (La , Lc) , C2.bcomp2 (fstᵉ O₄) (fstᵉ H₄) mv' cmp σ' Ca Cb Cc R₂₃ R₁₂ , cmp2 σ' Ca Cb Cc La Lb Lc R₂₃ R₁₂ X Y)
                             ((Ca' , Cc') , (La' , Lc') , Ro , Z)
        → coeᶠ (apᶠ (sndᵉ (fstᵉ H₄) σ' (Ca' , Cc') (La' , Lc')) D) (cmp2 σ' Ca' Cb' Cc' La' Lb' Lc' R₂₃' R₁₂' X' Y') ≡ᶠ Z
  E3tot H₁ H₂ D HZ3 = TK (symᶠ (G3Tot H₁ H₂ ∙ᶠ tc {F = sndᵉ (fstᵉ H₄) _} D _) ∙ᶠ HZ3)

  ----------------------------------------------------------------------
  -- At a 3-face σ and the generic pair s.

    -- (Composition.Step03's At.dE, At.HZ one level up)
