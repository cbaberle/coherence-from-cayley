{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- How the boundaries of two composable arrows compose at a 3-face: at the
-- vertices, then at the edges, then at the triangles.
--
-- The hard point is that restriction to a smaller face must commute with
-- composition at each stage before the next one can be stated.
--
-- Over O₃, H₃, mv' (vertex composition), cmp (C1.LComp1: edge
-- composition) and cmp2 (C2.LComp2: triangle composition):
--
--   bcompV4   the vertexwise composite of two level-1 boundaries at a
--             3-face (C2.bcompV one dimension up);
--   DB₁       dres of bcompV4 along an edge is C1.bcomp of the
--             restrictions (trG-mv at its two vertices; six edges);
--   DBv       the same along a triangle, against C2.bcompV (three
--             vertices; four triangles);
--   bcomp2'   the level-2 boundary composite at a 3-face: vertices
--             bcompV4, edges cmp coerced along DB₁;
--   trG-cmp   naturality of a composition of labels along trG (the
--             reindexing of dlab), with coercions before and after, by J
--             (and outer K on the leftover loops);
--   coe-bV    coercion along paths of object data commutes with
--             C2.bcompV, by J;
--   ΣTab23    a path of level-2 boundaries at a triangle from a path of
--             their vertex parts and the three edge labels over it;
--   DB₂       dres of bcomp2' along a triangle is C2.bcomp2 of the
--             restrictions: the vertex part by DBv and coe-bV along
--             dec-res, the edges by trG-cmp;
--   bcomp3    the level-3 boundary composite at a 3-face: bcomp2' below,
--             the triangles cmp2 coerced along DB₂.
--
-- Every path between labels is proved over variable boundaries; outer K
-- makes the choice of paths irrelevant.
------------------------------------------------------------------------

module Cayley.Comparison.Model.Letters.Transfer.Step04 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; _≡ᵉ_ ; reflᵉ ; _≡ᶠ_ ; reflᶠ ; symᶠ ; apᶠ ; coeᶠ ; Thᵉ ; done ; keep ; skip ; _⊙ᵉ_ ; ix ; tab ; ΠTh)
open import Cayley.Comparison.Model.OuterTransport using (trᵉ ; trF ; trG ; _∙ᶠ_)
open import Cayley.Comparison.Model.OuterSigma using (fstᵉ ; sndᵉ)
open import Cayley.Comparison.Model.Contexts
open import Cayley.Comparison.Model.Terms using (ε ; ext)
open import Cayley.Comparison.Model.SectionMaps using (prod)
open import Cayley.Comparison.Model.Letters.Composition.Step01 using (module C1)
open import Cayley.Comparison.Model.Letters.Composition.Step02 using (module C2 ; trG-mv ; pr3 ; tabc23 ; apsnd)

------------------------------------------------------------------------
-- Generic lemmas.

pr3v : {P₁ P₂ P₃ : Set} {a a' : P₁} {b b' : P₂} {c c' : P₃} → a ≡ᶠ a' → b ≡ᶠ b' → c ≡ᶠ c'
     → _≡ᶠ_ {A = Σ ⊤ (λ _ → P₁ × (P₂ × (P₃ × ⊤)))} (tt , (a , (b , (c , tt)))) (tt , (a' , (b' , (c' , tt))))
pr3v reflᶠ reflᶠ reflᶠ = reflᶠ

-- trG along reflexivity, with the boundary path and a closing loop.
trG-K : {I : SSet} {A : I → Set} {L : (i : I) → A i → Set} {Bd : (i : I) → A i × A i → Set}
        (Y : (i : I) (s : A i × A i) → L i (fst s) × L i (snd s) → Bd i s → Set)
        {i : I} {s : A i × A i} {l : L i (fst s) × L i (snd s)} {B₀ R' : Bd i s}
        (pR : B₀ ≡ᶠ R') (q : R' ≡ᶠ B₀) (g : Y i s l B₀)
      → trG {S = λ i → A i × A i} {T = λ i s → L i (fst s) × L i (snd s)} {U = Bd} Y reflᵉ reflᶠ reflᶠ pR g
        ≡ᶠ coeᶠ (apᶠ (Y i s l) (symᶠ q)) g
trG-K Y reflᶠ reflᶠ g = reflᶠ

-- A composition of labels commutes with trG, up to the coercions.
trG-cmp : {I : SSet} {A : I → Set} {L : (i : I) → A i → Set} {Bd : (i : I) → A i × A i → Set}
          (Y : (i : I) (s : A i × A i) → L i (fst s) × L i (snd s) → Bd i s → Set)
          (bc : (i : I) (a b c : A i) → Bd i (b , c) → Bd i (a , b) → Bd i (a , c))
          (cm : (i : I) (a b c : A i) (la : L i a) (lb : L i b) (lc : L i c) (r₂ : Bd i (b , c)) (r₁ : Bd i (a , b))
              → Y i (b , c) (lb , lc) r₂ → Y i (a , b) (la , lb) r₁ → Y i (a , c) (la , lc) (bc i a b c r₂ r₁))
          {i j : I} (e : i ≡ᵉ j) {a b c : A i} {a' b' c' : A j}
          (pac : trᵉ (λ i → A i × A i) e (a , c) ≡ᶠ (a' , c'))
          (pbc : trᵉ (λ i → A i × A i) e (b , c) ≡ᶠ (b' , c'))
          (pab : trᵉ (λ i → A i × A i) e (a , b) ≡ᶠ (a' , b'))
          {la : L i a} {lb : L i b} {lc : L i c} {la' : L j a'} {lb' : L j b'} {lc' : L j c'}
          (lac : trF {S = λ i → A i × A i} (λ i s → L i (fst s) × L i (snd s)) e pac (la , lc) ≡ᶠ (la' , lc'))
          (lbc : trF {S = λ i → A i × A i} (λ i s → L i (fst s) × L i (snd s)) e pbc (lb , lc) ≡ᶠ (lb' , lc'))
          (lab : trF {S = λ i → A i × A i} (λ i s → L i (fst s) × L i (snd s)) e pab (la , lb) ≡ᶠ (la' , lb'))
          {r₂ : Bd i (b , c)} {r₁ : Bd i (a , b)} {R : Bd i (a , c)} {r₂' : Bd j (b' , c')} {r₁' : Bd j (a' , b')}
          {Z : Set} (h : Z → Bd j (a' , c')) {z₁ z₂ : Z}
          (p₂ : trF Bd e pbc r₂ ≡ᶠ r₂') (p₁ : trF Bd e pab r₁ ≡ᶠ r₁') (pR : trF Bd e pac R ≡ᶠ h z₁)
          (q₀ : R ≡ᶠ bc i a b c r₂ r₁) (P : z₁ ≡ᶠ z₂) (q : h z₂ ≡ᶠ bc j a' b' c' r₂' r₁')
          (u : Y i (b , c) (lb , lc) r₂) (w : Y i (a , b) (la , lb) r₁)
        → coeᶠ (apᶠ (λ z → Y j (a' , c') (la' , lc') (h z)) P)
               (trG {S = λ i → A i × A i} {T = λ i s → L i (fst s) × L i (snd s)} {U = Bd} Y e pac lac pR
                    (coeᶠ (apᶠ (Y i (a , c) (la , lc)) (symᶠ q₀)) (cm i a b c la lb lc r₂ r₁ u w)))
          ≡ᶠ coeᶠ (apᶠ (Y j (a' , c') (la' , lc')) (symᶠ q))
                  (cm j a' b' c' la' lb' lc' r₂' r₁'
                      (trG {S = λ i → A i × A i} {T = λ i s → L i (fst s) × L i (snd s)} {U = Bd} Y e pbc lbc p₂ u)
                      (trG {S = λ i → A i × A i} {T = λ i s → L i (fst s) × L i (snd s)} {U = Bd} Y e pab lab p₁ w))
trG-cmp Y bc cm reflᵉ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ h reflᶠ reflᶠ pR reflᶠ reflᶠ q u w = trG-K Y pR q _

-- A path of level-2 boundaries at a triangle.
ΣTab23 : {B : Set} {F : B → Thᵉ (suc (suc zero)) (suc (suc (suc zero))) → Set} {x y : B} (P : x ≡ᶠ y)
         {f : (υ : Thᵉ (suc (suc zero)) (suc (suc (suc zero)))) → F x υ} {g : (υ : Thᵉ (suc (suc zero)) (suc (suc (suc zero)))) → F y υ}
       → coeᶠ (apᶠ (λ z → F z (keep (keep (skip (done))))) P) (f (keep (keep (skip (done))))) ≡ᶠ g (keep (keep (skip (done))))
       → coeᶠ (apᶠ (λ z → F z (keep (skip (keep (done))))) P) (f (keep (skip (keep (done))))) ≡ᶠ g (keep (skip (keep (done))))
       → coeᶠ (apᶠ (λ z → F z (skip (keep (keep (done))))) P) (f (skip (keep (keep (done))))) ≡ᶠ g (skip (keep (keep (done))))
       → _≡ᶠ_ {A = Σ B (λ z → ΠTh (suc (suc zero)) (suc (suc (suc zero))) (F z))} (x , tab {(suc (suc zero))} {(suc (suc (suc zero)))} {F x} f) (y , tab {(suc (suc zero))} {(suc (suc (suc zero)))} {F y} g)
ΣTab23 {F = F} reflᶠ {f} {g} e₁ e₂ e₃ = apsnd (tabc23 {F _} {f} {g} e₁ e₂ e₃)

------------------------------------------------------------------------

module C3B {d : ℕᵉ} (O₃ : DTw (suc (suc (suc zero))) (ε (suc (suc (suc zero))) {d}))
          (H₃ : DTw (suc (suc (suc zero))) (prod (suc (suc (suc zero))) (ext (suc (suc (suc zero))) (ε (suc (suc (suc zero)))) O₃) (ext (suc (suc (suc zero))) (ε (suc (suc (suc zero)))) O₃)))
          (mv' : (v : Thᵉ (suc zero) (suc d))
                 (la lb lc : LvlR.CL (sndᵉ (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃)))) v tt)
               → sndᵉ (fstᵉ (fstᵉ H₃)) v tt (lb , lc) tt → sndᵉ (fstᵉ (fstᵉ H₃)) v tt (la , lb) tt
               → sndᵉ (fstᵉ (fstᵉ H₃)) v tt (la , lc) tt)
          (cmp : C1.LComp1 (fstᵉ O₃) (fstᵉ H₃) mv')
          (cmp2 : C2.LComp2 O₃ H₃ mv' cmp) where

  open C2 O₃ H₃ mv' cmp using (bcompV ; bcomp2)

  ----------------------------------------------------------------------
  -- Level 1 at a 3-face.

  BV4 : (σ : Thᵉ (suc (suc (suc (suc zero)))) (suc d)) (C C' : LvlR.CS' (sndᵉ (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃)))) σ) → Thᵉ (suc zero) (suc (suc (suc (suc zero)))) → Set
  BV4 σ C C' τ = sndᵉ (fstᵉ (fstᵉ H₃)) (σ ⊙ᵉ τ) tt (LvlR.lab (sndᵉ (prod (suc zero) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃))) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃))))) σ (C , C') τ) tt

  bcompV4 : (σ : Thᵉ (suc (suc (suc (suc zero)))) (suc d)) (Ca Cb Cc : LvlR.CS' (sndᵉ (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃)))) σ)
          → DSk (suc zero) (prod (suc zero) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃))) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃)))) (fstᵉ (fstᵉ H₃)) σ (Cb , Cc) → DSk (suc zero) (prod (suc zero) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃))) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃)))) (fstᵉ (fstᵉ H₃)) σ (Ca , Cb) → DSk (suc zero) (prod (suc zero) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃))) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃)))) (fstᵉ (fstᵉ H₃)) σ (Ca , Cc)
  bcompV4 σ Ca Cb Cc (_ , Q₂₃) (_ , Q₁₂) =
    tt , tab {(suc zero)} {(suc (suc (suc (suc zero))))} {BV4 σ Ca Cc}
             (λ τ → mv' (σ ⊙ᵉ τ) (LvlR.lab (sndᵉ (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃)))) σ Ca τ) (LvlR.lab (sndᵉ (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃)))) σ Cb τ) (LvlR.lab (sndᵉ (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃)))) σ Cc τ)
                        (ix {(suc zero)} {(suc (suc (suc (suc zero))))} {BV4 σ Cb Cc} Q₂₃ τ) (ix {(suc zero)} {(suc (suc (suc (suc zero))))} {BV4 σ Ca Cb} Q₁₂ τ))

  DB₁ : (σ : Thᵉ (suc (suc (suc (suc zero)))) (suc d)) (Ca Cb Cc : LvlR.CS' (sndᵉ (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃)))) σ)
        (q₂₃ : DSk (suc zero) (prod (suc zero) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃))) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃)))) (fstᵉ (fstᵉ H₃)) σ (Cb , Cc)) (q₁₂ : DSk (suc zero) (prod (suc zero) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃))) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃)))) (fstᵉ (fstᵉ H₃)) σ (Ca , Cb)) (τ : Thᵉ (suc (suc zero)) (suc (suc (suc (suc zero)))))
      → dres (suc zero) (prod (suc zero) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃))) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃)))) (fstᵉ (fstᵉ H₃)) σ τ (Ca , Cc) (bcompV4 σ Ca Cb Cc q₂₃ q₁₂)
        ≡ᶠ C1.bcomp (fstᵉ O₃) (fstᵉ H₃) mv' (σ ⊙ᵉ τ)
                    (LvlR.res' (sndᵉ (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃)))) σ τ Ca) (LvlR.res' (sndᵉ (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃)))) σ τ Cb) (LvlR.res' (sndᵉ (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃)))) σ τ Cc)
                    (dres (suc zero) (prod (suc zero) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃))) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃)))) (fstᵉ (fstᵉ H₃)) σ τ (Cb , Cc) q₂₃) (dres (suc zero) (prod (suc zero) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃))) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃)))) (fstᵉ (fstᵉ H₃)) σ τ (Ca , Cb) q₁₂)
  DB₁ σ Ca Cb Cc q₂₃ q₁₂ (keep (keep (skip (skip (done))))) = pr3 (trG-mv mv' _ _ _ _ _ _ _ _ _ _) (trG-mv mv' _ _ _ _ _ _ _ _ _ _)
  DB₁ σ Ca Cb Cc q₂₃ q₁₂ (keep (skip (keep (skip (done))))) = pr3 (trG-mv mv' _ _ _ _ _ _ _ _ _ _) (trG-mv mv' _ _ _ _ _ _ _ _ _ _)
  DB₁ σ Ca Cb Cc q₂₃ q₁₂ (keep (skip (skip (keep (done))))) = pr3 (trG-mv mv' _ _ _ _ _ _ _ _ _ _) (trG-mv mv' _ _ _ _ _ _ _ _ _ _)
  DB₁ σ Ca Cb Cc q₂₃ q₁₂ (skip (keep (keep (skip (done))))) = pr3 (trG-mv mv' _ _ _ _ _ _ _ _ _ _) (trG-mv mv' _ _ _ _ _ _ _ _ _ _)
  DB₁ σ Ca Cb Cc q₂₃ q₁₂ (skip (keep (skip (keep (done))))) = pr3 (trG-mv mv' _ _ _ _ _ _ _ _ _ _) (trG-mv mv' _ _ _ _ _ _ _ _ _ _)
  DB₁ σ Ca Cb Cc q₂₃ q₁₂ (skip (skip (keep (keep (done))))) = pr3 (trG-mv mv' _ _ _ _ _ _ _ _ _ _) (trG-mv mv' _ _ _ _ _ _ _ _ _ _)
  DB₁ σ Ca Cb Cc q₂₃ q₁₂ (keep (skip (skip (skip ()))))
  DB₁ σ Ca Cb Cc q₂₃ q₁₂ (skip (keep (skip (skip ()))))
  DB₁ σ Ca Cb Cc q₂₃ q₁₂ (skip (skip (keep (skip ()))))
  DB₁ σ Ca Cb Cc q₂₃ q₁₂ (skip (skip (skip (keep ()))))
  DB₁ σ Ca Cb Cc q₂₃ q₁₂ (skip (skip (skip (skip ()))))

  DBv : (σ : Thᵉ (suc (suc (suc (suc zero)))) (suc d)) (Ca Cb Cc : LvlR.CS' (sndᵉ (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃)))) σ)
        (q₂₃ : DSk (suc zero) (prod (suc zero) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃))) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃)))) (fstᵉ (fstᵉ H₃)) σ (Cb , Cc)) (q₁₂ : DSk (suc zero) (prod (suc zero) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃))) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃)))) (fstᵉ (fstᵉ H₃)) σ (Ca , Cb)) (τ : Thᵉ (suc (suc (suc zero))) (suc (suc (suc (suc zero)))))
      → dres (suc zero) (prod (suc zero) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃))) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃)))) (fstᵉ (fstᵉ H₃)) σ τ (Ca , Cc) (bcompV4 σ Ca Cb Cc q₂₃ q₁₂)
        ≡ᶠ bcompV (σ ⊙ᵉ τ)
                  (LvlR.res' (sndᵉ (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃)))) σ τ Ca) (LvlR.res' (sndᵉ (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃)))) σ τ Cb) (LvlR.res' (sndᵉ (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃)))) σ τ Cc)
                  (dres (suc zero) (prod (suc zero) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃))) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃)))) (fstᵉ (fstᵉ H₃)) σ τ (Cb , Cc) q₂₃) (dres (suc zero) (prod (suc zero) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃))) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃)))) (fstᵉ (fstᵉ H₃)) σ τ (Ca , Cb) q₁₂)
  DBv σ Ca Cb Cc q₂₃ q₁₂ (keep (keep (keep (skip (done))))) = pr3v (trG-mv mv' _ _ _ _ _ _ _ _ _ _) (trG-mv mv' _ _ _ _ _ _ _ _ _ _) (trG-mv mv' _ _ _ _ _ _ _ _ _ _)
  DBv σ Ca Cb Cc q₂₃ q₁₂ (keep (keep (skip (keep (done))))) = pr3v (trG-mv mv' _ _ _ _ _ _ _ _ _ _) (trG-mv mv' _ _ _ _ _ _ _ _ _ _) (trG-mv mv' _ _ _ _ _ _ _ _ _ _)
  DBv σ Ca Cb Cc q₂₃ q₁₂ (keep (skip (keep (keep (done))))) = pr3v (trG-mv mv' _ _ _ _ _ _ _ _ _ _) (trG-mv mv' _ _ _ _ _ _ _ _ _ _) (trG-mv mv' _ _ _ _ _ _ _ _ _ _)
  DBv σ Ca Cb Cc q₂₃ q₁₂ (skip (keep (keep (keep (done))))) = pr3v (trG-mv mv' _ _ _ _ _ _ _ _ _ _) (trG-mv mv' _ _ _ _ _ _ _ _ _ _) (trG-mv mv' _ _ _ _ _ _ _ _ _ _)
  DBv σ Ca Cb Cc q₂₃ q₁₂ (keep (keep (skip (skip ()))))
  DBv σ Ca Cb Cc q₂₃ q₁₂ (keep (skip (keep (skip ()))))
  DBv σ Ca Cb Cc q₂₃ q₁₂ (keep (skip (skip (keep ()))))
  DBv σ Ca Cb Cc q₂₃ q₁₂ (keep (skip (skip (skip ()))))
  DBv σ Ca Cb Cc q₂₃ q₁₂ (skip (keep (keep (skip ()))))
  DBv σ Ca Cb Cc q₂₃ q₁₂ (skip (keep (skip (keep ()))))
  DBv σ Ca Cb Cc q₂₃ q₁₂ (skip (keep (skip (skip ()))))
  DBv σ Ca Cb Cc q₂₃ q₁₂ (skip (skip (keep (keep ()))))
  DBv σ Ca Cb Cc q₂₃ q₁₂ (skip (skip (keep (skip ()))))
  DBv σ Ca Cb Cc q₂₃ q₁₂ (skip (skip (skip (keep ()))))
  DBv σ Ca Cb Cc q₂₃ q₁₂ (skip (skip (skip (skip ()))))

  ----------------------------------------------------------------------
  -- Level 2 at a 3-face.

  BE4 : (σ : Thᵉ (suc (suc (suc (suc zero)))) (suc d)) (Ca Cc : LvlR.CS' (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) σ)
      → DSk (suc zero) (prod (suc zero) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃))) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃)))) (fstᵉ (fstᵉ H₃)) σ (LvlR.dec (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) σ Ca , LvlR.dec (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) σ Cc) → Thᵉ (suc (suc zero)) (suc (suc (suc (suc zero)))) → Set
  BE4 σ Ca Cc q τ =
    sndᵉ (fstᵉ H₃) (σ ⊙ᵉ τ) (res (suc zero) (prod (suc zero) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃))) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃)))) σ τ (LvlR.dec (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) σ Ca , LvlR.dec (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) σ Cc))
         (LvlR.lab (sndᵉ (prod (suc (suc zero)) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃)) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃)))) σ (Ca , Cc) τ)
         (dres (suc zero) (prod (suc zero) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃))) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃)))) (fstᵉ (fstᵉ H₃)) σ τ (LvlR.dec (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) σ Ca , LvlR.dec (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) σ Cc) q)

  bcomp2' : (σ : Thᵉ (suc (suc (suc (suc zero)))) (suc d)) (Ca Cb Cc : LvlR.CS' (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) σ)
          → DSk (suc (suc zero)) (prod (suc (suc zero)) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃)) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) (fstᵉ H₃) σ (Cb , Cc) → DSk (suc (suc zero)) (prod (suc (suc zero)) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃)) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) (fstᵉ H₃) σ (Ca , Cb) → DSk (suc (suc zero)) (prod (suc (suc zero)) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃)) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) (fstᵉ H₃) σ (Ca , Cc)
  bcomp2' σ Ca Cb Cc (q₂₃ , Q₂₃) (q₁₂ , Q₁₂) =
      bcompV4 σ (LvlR.dec (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) σ Ca) (LvlR.dec (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) σ Cb) (LvlR.dec (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) σ Cc) q₂₃ q₁₂
    , tab {(suc (suc zero))} {(suc (suc (suc (suc zero))))} {BE4 σ Ca Cc (bcompV4 σ (LvlR.dec (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) σ Ca) (LvlR.dec (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) σ Cb) (LvlR.dec (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) σ Cc) q₂₃ q₁₂)}
          (λ τ → coeᶠ (apᶠ (sndᵉ (fstᵉ H₃) (σ ⊙ᵉ τ) (res (suc zero) (prod (suc zero) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃))) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃)))) σ τ (LvlR.dec (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) σ Ca , LvlR.dec (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) σ Cc))
                                (LvlR.lab (sndᵉ (prod (suc (suc zero)) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃)) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃)))) σ (Ca , Cc) τ))
                           (symᶠ (DB₁ σ (LvlR.dec (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) σ Ca) (LvlR.dec (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) σ Cb) (LvlR.dec (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) σ Cc) q₂₃ q₁₂ τ)))
                      (cmp (σ ⊙ᵉ τ) _ _ _
                           (LvlR.lab (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) σ Ca τ) (LvlR.lab (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) σ Cb τ) (LvlR.lab (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) σ Cc τ)
                           _ _
                           (ix {(suc (suc zero))} {(suc (suc (suc (suc zero))))} {BE4 σ Cb Cc q₂₃} Q₂₃ τ) (ix {(suc (suc zero))} {(suc (suc (suc (suc zero))))} {BE4 σ Ca Cb q₁₂} Q₁₂ τ)))

  coe-bV : (i : Thᵉ (suc (suc (suc zero))) (suc d)) {a b c a' b' c' : LvlR.CS' (sndᵉ (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃)))) i}
           (pa : a ≡ᶠ a') (pb : b ≡ᶠ b') (pc : c ≡ᶠ c')
           (pac : _≡ᶠ_ {A = LvlR.CS' (sndᵉ (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃)))) i × LvlR.CS' (sndᵉ (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃)))) i} (a , c) (a' , c'))
           (pbc : _≡ᶠ_ {A = LvlR.CS' (sndᵉ (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃)))) i × LvlR.CS' (sndᵉ (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃)))) i} (b , c) (b' , c'))
           (pab : _≡ᶠ_ {A = LvlR.CS' (sndᵉ (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃)))) i × LvlR.CS' (sndᵉ (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃)))) i} (a , b) (a' , b'))
           (x : DSk (suc zero) (prod (suc zero) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃))) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃)))) (fstᵉ (fstᵉ H₃)) i (b , c)) (y : DSk (suc zero) (prod (suc zero) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃))) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃)))) (fstᵉ (fstᵉ H₃)) i (a , b))
         → coeᶠ (apᶠ (DSk (suc zero) (prod (suc zero) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃))) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃)))) (fstᵉ (fstᵉ H₃)) i) pac) (bcompV i a b c x y)
           ≡ᶠ bcompV i a' b' c' (coeᶠ (apᶠ (DSk (suc zero) (prod (suc zero) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃))) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃)))) (fstᵉ (fstᵉ H₃)) i) pbc) x) (coeᶠ (apᶠ (DSk (suc zero) (prod (suc zero) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃))) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃)))) (fstᵉ (fstᵉ H₃)) i) pab) y)
  coe-bV i reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ x y = reflᶠ

  -- The vertex part of DB₂.
  DBV2 : (σ : Thᵉ (suc (suc (suc (suc zero)))) (suc d)) (Ca Cb Cc : LvlR.CS' (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) σ)
         (q₂₃ : DSk (suc zero) (prod (suc zero) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃))) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃)))) (fstᵉ (fstᵉ H₃)) σ (LvlR.dec (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) σ Cb , LvlR.dec (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) σ Cc))
         (q₁₂ : DSk (suc zero) (prod (suc zero) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃))) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃)))) (fstᵉ (fstᵉ H₃)) σ (LvlR.dec (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) σ Ca , LvlR.dec (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) σ Cb)) (τ : Thᵉ (suc (suc (suc zero))) (suc (suc (suc (suc zero)))))
       → dq₁ (suc zero) (prod (suc (suc zero)) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃)) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) (fstᵉ (fstᵉ H₃)) σ τ (Ca , Cc)
             (bcompV4 σ (LvlR.dec (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) σ Ca) (LvlR.dec (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) σ Cb) (LvlR.dec (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) σ Cc) q₂₃ q₁₂)
         ≡ᶠ bcompV (σ ⊙ᵉ τ) (LvlR.dec (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) (σ ⊙ᵉ τ) (LvlR.res' (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) σ τ Ca))
                   (LvlR.dec (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) (σ ⊙ᵉ τ) (LvlR.res' (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) σ τ Cb))
                   (LvlR.dec (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) (σ ⊙ᵉ τ) (LvlR.res' (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) σ τ Cc))
                   (dq₁ (suc zero) (prod (suc (suc zero)) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃)) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) (fstᵉ (fstᵉ H₃)) σ τ (Cb , Cc) q₂₃) (dq₁ (suc zero) (prod (suc (suc zero)) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃)) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) (fstᵉ (fstᵉ H₃)) σ τ (Ca , Cb) q₁₂)
  DBV2 σ Ca Cb Cc q₂₃ q₁₂ τ =
       apᶠ (coeᶠ (apᶠ (DSk (suc zero) (prod (suc zero) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃))) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃)))) (fstᵉ (fstᵉ H₃)) (σ ⊙ᵉ τ)) (symᶠ (LvlR.dec-res (sndᵉ (prod (suc (suc zero)) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃)) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃)))) σ τ (Ca , Cc)))))
           (DBv σ (LvlR.dec (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) σ Ca) (LvlR.dec (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) σ Cb) (LvlR.dec (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) σ Cc) q₂₃ q₁₂ τ)
    ∙ᶠ coe-bV (σ ⊙ᵉ τ) (symᶠ (LvlR.dec-res (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) σ τ Ca)) (symᶠ (LvlR.dec-res (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) σ τ Cb)) (symᶠ (LvlR.dec-res (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) σ τ Cc))
              (symᶠ (LvlR.dec-res (sndᵉ (prod (suc (suc zero)) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃)) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃)))) σ τ (Ca , Cc))) (symᶠ (LvlR.dec-res (sndᵉ (prod (suc (suc zero)) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃)) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃)))) σ τ (Cb , Cc))) (symᶠ (LvlR.dec-res (sndᵉ (prod (suc (suc zero)) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃)) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃)))) σ τ (Ca , Cb)))
              (dres (suc zero) (prod (suc zero) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃))) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃)))) (fstᵉ (fstᵉ H₃)) σ τ (LvlR.dec (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) σ Cb , LvlR.dec (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) σ Cc) q₂₃)
              (dres (suc zero) (prod (suc zero) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃))) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃)))) (fstᵉ (fstᵉ H₃)) σ τ (LvlR.dec (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) σ Ca , LvlR.dec (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) σ Cb) q₁₂)

  DB₂ : (σ : Thᵉ (suc (suc (suc (suc zero)))) (suc d)) (Ca Cb Cc : LvlR.CS' (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) σ)
        (q₂₃ : DSk (suc (suc zero)) (prod (suc (suc zero)) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃)) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) (fstᵉ H₃) σ (Cb , Cc)) (q₁₂ : DSk (suc (suc zero)) (prod (suc (suc zero)) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃)) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) (fstᵉ H₃) σ (Ca , Cb)) (τ : Thᵉ (suc (suc (suc zero))) (suc (suc (suc (suc zero)))))
      → dres (suc (suc zero)) (prod (suc (suc zero)) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃)) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) (fstᵉ H₃) σ τ (Ca , Cc) (bcomp2' σ Ca Cb Cc q₂₃ q₁₂)
        ≡ᶠ bcomp2 (σ ⊙ᵉ τ)
                  (LvlR.res' (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) σ τ Ca) (LvlR.res' (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) σ τ Cb) (LvlR.res' (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) σ τ Cc)
                  (dres (suc (suc zero)) (prod (suc (suc zero)) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃)) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) (fstᵉ H₃) σ τ (Cb , Cc) q₂₃) (dres (suc (suc zero)) (prod (suc (suc zero)) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃)) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) (fstᵉ H₃) σ τ (Ca , Cb) q₁₂)
  DB₂ σ Ca Cb Cc (q₂₃ , Q₂₃) (q₁₂ , Q₁₂) (keep (keep (keep (skip (done))))) =
    ΣTab23 (DBV2 σ Ca Cb Cc q₂₃ q₁₂ (keep (keep (keep (skip (done))))))
      (trG-cmp (sndᵉ (fstᵉ H₃)) (C1.bcomp (fstᵉ O₃) (fstᵉ H₃) mv') cmp _ _ _ _ _ _ _ (dres (suc zero) (prod (suc zero) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃))) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃)))) (fstᵉ (fstᵉ H₃)) (σ ⊙ᵉ (keep (keep (keep (skip (done)))))) (keep (keep (skip (done)))) (LvlR.dec (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) (σ ⊙ᵉ (keep (keep (keep (skip (done)))))) (LvlR.res' (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) σ (keep (keep (keep (skip (done))))) Ca) , LvlR.dec (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) (σ ⊙ᵉ (keep (keep (keep (skip (done)))))) (LvlR.res' (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) σ (keep (keep (keep (skip (done))))) Cc))) _ _ _ _ _ _ _ _)
      (trG-cmp (sndᵉ (fstᵉ H₃)) (C1.bcomp (fstᵉ O₃) (fstᵉ H₃) mv') cmp _ _ _ _ _ _ _ (dres (suc zero) (prod (suc zero) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃))) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃)))) (fstᵉ (fstᵉ H₃)) (σ ⊙ᵉ (keep (keep (keep (skip (done)))))) (keep (skip (keep (done)))) (LvlR.dec (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) (σ ⊙ᵉ (keep (keep (keep (skip (done)))))) (LvlR.res' (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) σ (keep (keep (keep (skip (done))))) Ca) , LvlR.dec (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) (σ ⊙ᵉ (keep (keep (keep (skip (done)))))) (LvlR.res' (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) σ (keep (keep (keep (skip (done))))) Cc))) _ _ _ _ _ _ _ _)
      (trG-cmp (sndᵉ (fstᵉ H₃)) (C1.bcomp (fstᵉ O₃) (fstᵉ H₃) mv') cmp _ _ _ _ _ _ _ (dres (suc zero) (prod (suc zero) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃))) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃)))) (fstᵉ (fstᵉ H₃)) (σ ⊙ᵉ (keep (keep (keep (skip (done)))))) (skip (keep (keep (done)))) (LvlR.dec (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) (σ ⊙ᵉ (keep (keep (keep (skip (done)))))) (LvlR.res' (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) σ (keep (keep (keep (skip (done))))) Ca) , LvlR.dec (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) (σ ⊙ᵉ (keep (keep (keep (skip (done)))))) (LvlR.res' (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) σ (keep (keep (keep (skip (done))))) Cc))) _ _ _ _ _ _ _ _)
  DB₂ σ Ca Cb Cc (q₂₃ , Q₂₃) (q₁₂ , Q₁₂) (keep (keep (skip (keep (done))))) =
    ΣTab23 (DBV2 σ Ca Cb Cc q₂₃ q₁₂ (keep (keep (skip (keep (done))))))
      (trG-cmp (sndᵉ (fstᵉ H₃)) (C1.bcomp (fstᵉ O₃) (fstᵉ H₃) mv') cmp _ _ _ _ _ _ _ (dres (suc zero) (prod (suc zero) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃))) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃)))) (fstᵉ (fstᵉ H₃)) (σ ⊙ᵉ (keep (keep (skip (keep (done)))))) (keep (keep (skip (done)))) (LvlR.dec (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) (σ ⊙ᵉ (keep (keep (skip (keep (done)))))) (LvlR.res' (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) σ (keep (keep (skip (keep (done))))) Ca) , LvlR.dec (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) (σ ⊙ᵉ (keep (keep (skip (keep (done)))))) (LvlR.res' (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) σ (keep (keep (skip (keep (done))))) Cc))) _ _ _ _ _ _ _ _)
      (trG-cmp (sndᵉ (fstᵉ H₃)) (C1.bcomp (fstᵉ O₃) (fstᵉ H₃) mv') cmp _ _ _ _ _ _ _ (dres (suc zero) (prod (suc zero) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃))) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃)))) (fstᵉ (fstᵉ H₃)) (σ ⊙ᵉ (keep (keep (skip (keep (done)))))) (keep (skip (keep (done)))) (LvlR.dec (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) (σ ⊙ᵉ (keep (keep (skip (keep (done)))))) (LvlR.res' (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) σ (keep (keep (skip (keep (done))))) Ca) , LvlR.dec (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) (σ ⊙ᵉ (keep (keep (skip (keep (done)))))) (LvlR.res' (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) σ (keep (keep (skip (keep (done))))) Cc))) _ _ _ _ _ _ _ _)
      (trG-cmp (sndᵉ (fstᵉ H₃)) (C1.bcomp (fstᵉ O₃) (fstᵉ H₃) mv') cmp _ _ _ _ _ _ _ (dres (suc zero) (prod (suc zero) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃))) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃)))) (fstᵉ (fstᵉ H₃)) (σ ⊙ᵉ (keep (keep (skip (keep (done)))))) (skip (keep (keep (done)))) (LvlR.dec (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) (σ ⊙ᵉ (keep (keep (skip (keep (done)))))) (LvlR.res' (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) σ (keep (keep (skip (keep (done))))) Ca) , LvlR.dec (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) (σ ⊙ᵉ (keep (keep (skip (keep (done)))))) (LvlR.res' (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) σ (keep (keep (skip (keep (done))))) Cc))) _ _ _ _ _ _ _ _)
  DB₂ σ Ca Cb Cc (q₂₃ , Q₂₃) (q₁₂ , Q₁₂) (keep (skip (keep (keep (done))))) =
    ΣTab23 (DBV2 σ Ca Cb Cc q₂₃ q₁₂ (keep (skip (keep (keep (done))))))
      (trG-cmp (sndᵉ (fstᵉ H₃)) (C1.bcomp (fstᵉ O₃) (fstᵉ H₃) mv') cmp _ _ _ _ _ _ _ (dres (suc zero) (prod (suc zero) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃))) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃)))) (fstᵉ (fstᵉ H₃)) (σ ⊙ᵉ (keep (skip (keep (keep (done)))))) (keep (keep (skip (done)))) (LvlR.dec (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) (σ ⊙ᵉ (keep (skip (keep (keep (done)))))) (LvlR.res' (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) σ (keep (skip (keep (keep (done))))) Ca) , LvlR.dec (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) (σ ⊙ᵉ (keep (skip (keep (keep (done)))))) (LvlR.res' (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) σ (keep (skip (keep (keep (done))))) Cc))) _ _ _ _ _ _ _ _)
      (trG-cmp (sndᵉ (fstᵉ H₃)) (C1.bcomp (fstᵉ O₃) (fstᵉ H₃) mv') cmp _ _ _ _ _ _ _ (dres (suc zero) (prod (suc zero) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃))) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃)))) (fstᵉ (fstᵉ H₃)) (σ ⊙ᵉ (keep (skip (keep (keep (done)))))) (keep (skip (keep (done)))) (LvlR.dec (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) (σ ⊙ᵉ (keep (skip (keep (keep (done)))))) (LvlR.res' (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) σ (keep (skip (keep (keep (done))))) Ca) , LvlR.dec (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) (σ ⊙ᵉ (keep (skip (keep (keep (done)))))) (LvlR.res' (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) σ (keep (skip (keep (keep (done))))) Cc))) _ _ _ _ _ _ _ _)
      (trG-cmp (sndᵉ (fstᵉ H₃)) (C1.bcomp (fstᵉ O₃) (fstᵉ H₃) mv') cmp _ _ _ _ _ _ _ (dres (suc zero) (prod (suc zero) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃))) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃)))) (fstᵉ (fstᵉ H₃)) (σ ⊙ᵉ (keep (skip (keep (keep (done)))))) (skip (keep (keep (done)))) (LvlR.dec (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) (σ ⊙ᵉ (keep (skip (keep (keep (done)))))) (LvlR.res' (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) σ (keep (skip (keep (keep (done))))) Ca) , LvlR.dec (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) (σ ⊙ᵉ (keep (skip (keep (keep (done)))))) (LvlR.res' (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) σ (keep (skip (keep (keep (done))))) Cc))) _ _ _ _ _ _ _ _)
  DB₂ σ Ca Cb Cc (q₂₃ , Q₂₃) (q₁₂ , Q₁₂) (skip (keep (keep (keep (done))))) =
    ΣTab23 (DBV2 σ Ca Cb Cc q₂₃ q₁₂ (skip (keep (keep (keep (done))))))
      (trG-cmp (sndᵉ (fstᵉ H₃)) (C1.bcomp (fstᵉ O₃) (fstᵉ H₃) mv') cmp _ _ _ _ _ _ _ (dres (suc zero) (prod (suc zero) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃))) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃)))) (fstᵉ (fstᵉ H₃)) (σ ⊙ᵉ (skip (keep (keep (keep (done)))))) (keep (keep (skip (done)))) (LvlR.dec (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) (σ ⊙ᵉ (skip (keep (keep (keep (done)))))) (LvlR.res' (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) σ (skip (keep (keep (keep (done))))) Ca) , LvlR.dec (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) (σ ⊙ᵉ (skip (keep (keep (keep (done)))))) (LvlR.res' (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) σ (skip (keep (keep (keep (done))))) Cc))) _ _ _ _ _ _ _ _)
      (trG-cmp (sndᵉ (fstᵉ H₃)) (C1.bcomp (fstᵉ O₃) (fstᵉ H₃) mv') cmp _ _ _ _ _ _ _ (dres (suc zero) (prod (suc zero) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃))) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃)))) (fstᵉ (fstᵉ H₃)) (σ ⊙ᵉ (skip (keep (keep (keep (done)))))) (keep (skip (keep (done)))) (LvlR.dec (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) (σ ⊙ᵉ (skip (keep (keep (keep (done)))))) (LvlR.res' (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) σ (skip (keep (keep (keep (done))))) Ca) , LvlR.dec (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) (σ ⊙ᵉ (skip (keep (keep (keep (done)))))) (LvlR.res' (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) σ (skip (keep (keep (keep (done))))) Cc))) _ _ _ _ _ _ _ _)
      (trG-cmp (sndᵉ (fstᵉ H₃)) (C1.bcomp (fstᵉ O₃) (fstᵉ H₃) mv') cmp _ _ _ _ _ _ _ (dres (suc zero) (prod (suc zero) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃))) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃)))) (fstᵉ (fstᵉ H₃)) (σ ⊙ᵉ (skip (keep (keep (keep (done)))))) (skip (keep (keep (done)))) (LvlR.dec (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) (σ ⊙ᵉ (skip (keep (keep (keep (done)))))) (LvlR.res' (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) σ (skip (keep (keep (keep (done))))) Ca) , LvlR.dec (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) (σ ⊙ᵉ (skip (keep (keep (keep (done)))))) (LvlR.res' (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) σ (skip (keep (keep (keep (done))))) Cc))) _ _ _ _ _ _ _ _)
  DB₂ σ Ca Cb Cc q₂₃ q₁₂ (keep (keep (skip (skip ()))))
  DB₂ σ Ca Cb Cc q₂₃ q₁₂ (keep (skip (keep (skip ()))))
  DB₂ σ Ca Cb Cc q₂₃ q₁₂ (keep (skip (skip (keep ()))))
  DB₂ σ Ca Cb Cc q₂₃ q₁₂ (keep (skip (skip (skip ()))))
  DB₂ σ Ca Cb Cc q₂₃ q₁₂ (skip (keep (keep (skip ()))))
  DB₂ σ Ca Cb Cc q₂₃ q₁₂ (skip (keep (skip (keep ()))))
  DB₂ σ Ca Cb Cc q₂₃ q₁₂ (skip (keep (skip (skip ()))))
  DB₂ σ Ca Cb Cc q₂₃ q₁₂ (skip (skip (keep (keep ()))))
  DB₂ σ Ca Cb Cc q₂₃ q₁₂ (skip (skip (keep (skip ()))))
  DB₂ σ Ca Cb Cc q₂₃ q₁₂ (skip (skip (skip (keep ()))))
  DB₂ σ Ca Cb Cc q₂₃ q₁₂ (skip (skip (skip (skip ()))))

  ----------------------------------------------------------------------
  -- Level 3 at a 3-face.

  BT4 : (σ : Thᵉ (suc (suc (suc (suc zero)))) (suc d)) (Ca Cc : LvlR.CS' (sndᵉ (ext (suc (suc (suc zero))) (ε (suc (suc (suc zero)))) O₃)) σ)
      → DSk (suc (suc zero)) (prod (suc (suc zero)) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃)) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) (fstᵉ H₃) σ (LvlR.dec (sndᵉ (ext (suc (suc (suc zero))) (ε (suc (suc (suc zero)))) O₃)) σ Ca , LvlR.dec (sndᵉ (ext (suc (suc (suc zero))) (ε (suc (suc (suc zero)))) O₃)) σ Cc) → Thᵉ (suc (suc (suc zero))) (suc (suc (suc (suc zero)))) → Set
  BT4 σ Ca Cc q τ =
    sndᵉ H₃ (σ ⊙ᵉ τ) (res (suc (suc zero)) (prod (suc (suc zero)) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃)) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) σ τ (LvlR.dec (sndᵉ (ext (suc (suc (suc zero))) (ε (suc (suc (suc zero)))) O₃)) σ Ca , LvlR.dec (sndᵉ (ext (suc (suc (suc zero))) (ε (suc (suc (suc zero)))) O₃)) σ Cc))
         (LvlR.lab (sndᵉ (prod (suc (suc (suc zero))) (ext (suc (suc (suc zero))) (ε (suc (suc (suc zero)))) O₃) (ext (suc (suc (suc zero))) (ε (suc (suc (suc zero)))) O₃))) σ (Ca , Cc) τ)
         (dres (suc (suc zero)) (prod (suc (suc zero)) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃)) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) (fstᵉ H₃) σ τ (LvlR.dec (sndᵉ (ext (suc (suc (suc zero))) (ε (suc (suc (suc zero)))) O₃)) σ Ca , LvlR.dec (sndᵉ (ext (suc (suc (suc zero))) (ε (suc (suc (suc zero)))) O₃)) σ Cc) q)

  bcomp3 : (σ : Thᵉ (suc (suc (suc (suc zero)))) (suc d)) (Ca Cb Cc : LvlR.CS' (sndᵉ (ext (suc (suc (suc zero))) (ε (suc (suc (suc zero)))) O₃)) σ)
         → DSk (suc (suc (suc zero))) (prod (suc (suc (suc zero))) (ext (suc (suc (suc zero))) (ε (suc (suc (suc zero)))) O₃) (ext (suc (suc (suc zero))) (ε (suc (suc (suc zero)))) O₃)) H₃ σ (Cb , Cc) → DSk (suc (suc (suc zero))) (prod (suc (suc (suc zero))) (ext (suc (suc (suc zero))) (ε (suc (suc (suc zero)))) O₃) (ext (suc (suc (suc zero))) (ε (suc (suc (suc zero)))) O₃)) H₃ σ (Ca , Cb) → DSk (suc (suc (suc zero))) (prod (suc (suc (suc zero))) (ext (suc (suc (suc zero))) (ε (suc (suc (suc zero)))) O₃) (ext (suc (suc (suc zero))) (ε (suc (suc (suc zero)))) O₃)) H₃ σ (Ca , Cc)
  bcomp3 σ Ca Cb Cc (q₂₃ , Q₂₃) (q₁₂ , Q₁₂) =
      bcomp2' σ (LvlR.dec (sndᵉ (ext (suc (suc (suc zero))) (ε (suc (suc (suc zero)))) O₃)) σ Ca) (LvlR.dec (sndᵉ (ext (suc (suc (suc zero))) (ε (suc (suc (suc zero)))) O₃)) σ Cb) (LvlR.dec (sndᵉ (ext (suc (suc (suc zero))) (ε (suc (suc (suc zero)))) O₃)) σ Cc) q₂₃ q₁₂
    , tab {(suc (suc (suc zero)))} {(suc (suc (suc (suc zero))))} {BT4 σ Ca Cc (bcomp2' σ (LvlR.dec (sndᵉ (ext (suc (suc (suc zero))) (ε (suc (suc (suc zero)))) O₃)) σ Ca) (LvlR.dec (sndᵉ (ext (suc (suc (suc zero))) (ε (suc (suc (suc zero)))) O₃)) σ Cb) (LvlR.dec (sndᵉ (ext (suc (suc (suc zero))) (ε (suc (suc (suc zero)))) O₃)) σ Cc) q₂₃ q₁₂)}
          (λ τ → coeᶠ (apᶠ (sndᵉ H₃ (σ ⊙ᵉ τ) (res (suc (suc zero)) (prod (suc (suc zero)) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃)) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) σ τ (LvlR.dec (sndᵉ (ext (suc (suc (suc zero))) (ε (suc (suc (suc zero)))) O₃)) σ Ca , LvlR.dec (sndᵉ (ext (suc (suc (suc zero))) (ε (suc (suc (suc zero)))) O₃)) σ Cc))
                                (LvlR.lab (sndᵉ (prod (suc (suc (suc zero))) (ext (suc (suc (suc zero))) (ε (suc (suc (suc zero)))) O₃) (ext (suc (suc (suc zero))) (ε (suc (suc (suc zero)))) O₃))) σ (Ca , Cc) τ))
                           (symᶠ (DB₂ σ (LvlR.dec (sndᵉ (ext (suc (suc (suc zero))) (ε (suc (suc (suc zero)))) O₃)) σ Ca) (LvlR.dec (sndᵉ (ext (suc (suc (suc zero))) (ε (suc (suc (suc zero)))) O₃)) σ Cb) (LvlR.dec (sndᵉ (ext (suc (suc (suc zero))) (ε (suc (suc (suc zero)))) O₃)) σ Cc) q₂₃ q₁₂ τ)))
                      (cmp2 (σ ⊙ᵉ τ) _ _ _
                            (LvlR.lab (sndᵉ (ext (suc (suc (suc zero))) (ε (suc (suc (suc zero)))) O₃)) σ Ca τ) (LvlR.lab (sndᵉ (ext (suc (suc (suc zero))) (ε (suc (suc (suc zero)))) O₃)) σ Cb τ) (LvlR.lab (sndᵉ (ext (suc (suc (suc zero))) (ε (suc (suc (suc zero)))) O₃)) σ Cc τ)
                            _ _
                            (ix {(suc (suc (suc zero)))} {(suc (suc (suc (suc zero))))} {BT4 σ Cb Cc q₂₃} Q₂₃ τ) (ix {(suc (suc (suc zero)))} {(suc (suc (suc (suc zero))))} {BT4 σ Ca Cb q₁₂} Q₁₂ τ)))
