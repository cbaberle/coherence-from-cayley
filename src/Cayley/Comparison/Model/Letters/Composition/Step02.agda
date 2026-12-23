{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- The composite of a generic pair of arrows at triangles, from a composition
-- of triangle labels and an equality of boundaries (the transfer).
--
-- Over O₃ : DTw 3 ε, H₃ : DTw 3 (𝕆 × 𝕆), with C1u's inputs mv' (vertex
-- composition) and cmp (C1.LComp1: edge composition with output boundary
-- C1.bcomp):
--
--   bcompV    the vertexwise composite of two level-1 boundaries at a
--             2-face (C1.bcomp one dimension up);
--   DB        dres of bcompV is C1.bcomp of the restrictions (dlab, a
--             trG along ⊙ᵉ-assoc, commutes with mv': trG-mv), by cases
--             on the three edges;
--   bcomp2    the boundary composite at a 2-face: vertices bcompV, edges
--             cmp coerced along DB;
--   LComp2    the input: a composition of H₃'s triangle labels over 𝕆×𝕆
--             triangle data, with output boundary bcomp2;
--   Rout, R23, R12
--             the boundaries at the generic pair (CompM's G) of the
--             composite and of the two inputs, spelled with the original
--             names (φ along CompM's maps of dsk of C1u's section);
--   Tr2Ty     the transfer: Rout ≡ᶠ bcomp2 R23 R12;
--   L2.lab2   CompM's triangle label from LComp2 and the transfer;
--   L2.mc₂    the section at level 3.
--
-- The vertex part of the transfer holds on the nose, so Tr2Ty is three
-- edge equalities.  They are proved through total spaces of label
-- families (tg, tgm, tcu, tc, G2Tot, TK): every coercion is a path in a
-- total space, cmp maps paths of its inputs to a path of its output, and
-- two labels over the same index joined by a path are equal (outer K).
-- Composition.Step03 proves Tr2Ty this way, over variable boundaries.
------------------------------------------------------------------------

module Cayley.Comparison.Model.Letters.Composition.Step02 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; _≡ᵉ_ ; reflᵉ ; _≡ᶠ_ ; reflᶠ ; symᶠ ; apᶠ ; coeᶠ ; Thᵉ ; done ; keep ; skip ; _⊙ᵉ_ ; ix ; tab ; tab-cong)
open import Cayley.Comparison.Model.OuterTransport using (trᵉ ; trF ; trG)
open import Cayley.Comparison.Model.OuterSigma using (_,ᵉ_ ; fstᵉ ; sndᵉ)
open import Cayley.Comparison.Model.Contexts
open import Cayley.Comparison.Model.Terms using (ε ; ext ; DSec ; dsk)
open import Cayley.Comparison.Model.SectionMaps using (prod ; pr)
open import Cayley.Comparison.Model.Interpretation.Composition using (module CompM)
open import Cayley.Comparison.Model.Reindexing using (rx ; φ ; cmS)
open import Cayley.Comparison.Model.Clauses using (module Model)
open import Cayley.Comparison.Model.Letters.Composition.Step01 using (module C1 ; module C1u)

trG-mv : {I : SSet} {A : I → Set} {Y : (i : I) → ⊤ → A i × A i → ⊤ → Set}
         (mv : (i : I) (a b c : A i) → Y i tt (b , c) tt → Y i tt (a , b) tt → Y i tt (a , c) tt)
         {i j : I} (e : i ≡ᵉ j) (p : trᵉ (λ _ → ⊤) e tt ≡ᶠ tt) {a b c : A i} {a' b' c' : A j}
         (pbc : trF {S = λ _ → ⊤} (λ i _ → A i × A i) e p (b , c) ≡ᶠ (b' , c'))
         (pab : trF {S = λ _ → ⊤} (λ i _ → A i × A i) e p (a , b) ≡ᶠ (a' , b'))
         (pac : trF {S = λ _ → ⊤} (λ i _ → A i × A i) e p (a , c) ≡ᶠ (a' , c'))
         (r₁ r₂ r₃ : trF {S = λ _ → ⊤} (λ _ _ → ⊤) e p tt ≡ᶠ tt)
         (u : Y i tt (b , c) tt) (w : Y i tt (a , b) tt)
       → trG {S = λ _ → ⊤} {T = λ i _ → A i × A i} {U = λ _ _ → ⊤} Y e p pac r₃ (mv i a b c u w)
         ≡ᶠ mv j a' b' c' (trG {S = λ _ → ⊤} {T = λ i _ → A i × A i} {U = λ _ _ → ⊤} Y e p pbc r₁ u)
                          (trG {S = λ _ → ⊤} {T = λ i _ → A i × A i} {U = λ _ _ → ⊤} Y e p pab r₂ w)
trG-mv mv reflᵉ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ u w = reflᶠ

pr3 : {P₁ P₂ : Set} {a a' : P₁} {b b' : P₂} → a ≡ᶠ a' → b ≡ᶠ b'
    → _≡ᶠ_ {A = Σ ⊤ (λ _ → P₁ × (P₂ × ⊤))} (tt , (a , (b , tt))) (tt , (a' , (b' , tt)))
pr3 reflᶠ reflᶠ = reflᶠ

tabc23 : {P : Thᵉ (suc (suc zero)) (suc (suc (suc zero))) → Set} {f g : (τ : Thᵉ (suc (suc zero)) (suc (suc (suc zero)))) → P τ}
       → f (keep (keep (skip done))) ≡ᶠ g (keep (keep (skip done))) → f (keep (skip (keep done))) ≡ᶠ g (keep (skip (keep done)))
       → f (skip (keep (keep done))) ≡ᶠ g (skip (keep (keep done)))
       → tab {(suc (suc zero))} {(suc (suc (suc zero)))} {P} f ≡ᶠ tab {(suc (suc zero))} {(suc (suc (suc zero)))} {P} g
tabc23 {P} {f} {g} e₁ e₂ e₃ = tab-cong {(suc (suc zero))} {(suc (suc (suc zero)))} {P} f g h
  where
    h : (τ : Thᵉ (suc (suc zero)) (suc (suc (suc zero)))) → f τ ≡ᶠ g τ
    h (keep (keep (skip done))) = e₁
    h (keep (skip (keep done))) = e₂
    h (skip (keep (keep done))) = e₃
    h (skip (skip (keep ())))
    h (skip (skip (skip ())))

apsnd : {A : Set} {B : A → Set} {a : A} {b b' : B a} → b ≡ᶠ b' → _≡ᶠ_ {A = Σ A B} (a , b) (a , b')
apsnd reflᶠ = reflᶠ

-- Total spaces of label families, at a fixed index.
tg : {I : SSet} {S : I → Set} {T U : (i : I) → S i → Set} {G : (i : I) (s : S i) → T i s → U i s → Set}
     {i : I} {s t : S i} (p : s ≡ᶠ t) {x : T i s} {x' : T i t} (px : trF T reflᵉ p x ≡ᶠ x')
     {u : U i s} {u' : U i t} (pu : trF U reflᵉ p u ≡ᶠ u') (g : G i s x u)
   → _≡ᶠ_ {A = Σ (S i) (λ c → Σ (T i c) (λ y → Σ (U i c) (λ r → G i c y r)))} (s , x , u , g) (t , x' , u' , trG {S = S} {T = T} {U = U} G reflᵉ p px pu g)
tg reflᶠ reflᶠ reflᶠ g = reflᶠ

tgm : {I : SSet} {S : I → Set} {T U : (i : I) → S i → Set}
      {S' : I → Set} {T' U' : (i : I) → S' i → Set} {F : (i : I) (s : S' i) → T' i s → U' i s → Set}
      {fS : (i : I) → S i → S' i} {fT : (i : I) (s : S i) → T i s → T' i (fS i s)} {fU : (i : I) (s : S i) → U i s → U' i (fS i s)}
      {i : I} {s t : S i} (p : s ≡ᶠ t) {x : T i s} {x' : T i t} (px : trF T reflᵉ p x ≡ᶠ x')
      {u : U i s} {u' : U i t} (pu : trF U reflᵉ p u ≡ᶠ u') (g : F i (fS i s) (fT i s x) (fU i s u))
    → _≡ᶠ_ {A = Σ (S' i) (λ c → Σ (T' i c) (λ y → Σ (U' i c) (λ r → F i c y r)))}
           (fS i s , fT i s x , fU i s u , g)
           (fS i t , fT i t x' , fU i t u' , trG {S = S} {T = T} {U = U} (λ i c y r → F i (fS i c) (fT i c y) (fU i c r)) reflᵉ p px pu g)
tgm reflᶠ reflᶠ reflᶠ g = reflᶠ

tcu : {C : Set} {T U : C → Set} {F : (c : C) → T c → U c → Set} {c : C} {x : T c} {V : Set} {fU : V → U c}
      {v v' : V} (P : v ≡ᶠ v') (g : F c x (fU v))
    → _≡ᶠ_ {A = Σ C (λ c → Σ (T c) (λ y → Σ (U c) (λ r → F c y r)))} (c , x , fU v , g) (c , x , fU v' , coeᶠ (apᶠ (λ r → F c x (fU r)) P) g)
tcu reflᶠ g = reflᶠ

tc : {C : Set} {T U : C → Set} {F : (c : C) → T c → U c → Set} {c : C} {x : T c}
     {v v' : U c} (P : v ≡ᶠ v') (g : F c x v)
   → _≡ᶠ_ {A = Σ C (λ c → Σ (T c) (λ y → Σ (U c) (λ r → F c y r)))} (c , x , v , g) (c , x , v' , coeᶠ (apᶠ (F c x) P) g)
tc reflᶠ g = reflᶠ

TK : {C : Set} {T U : C → Set} {F : (c : C) → T c → U c → Set} {c : C} {x : T c} {u : U c} {g g' : F c x u}
   → _≡ᶠ_ {A = Σ C (λ c → Σ (T c) (λ y → Σ (U c) (λ r → F c y r)))} (c , x , u , g) (c , x , u , g') → g ≡ᶠ g'
TK reflᶠ = reflᶠ

module C2 {d : ℕᵉ} (O₃ : DTw (suc (suc (suc zero))) (ε (suc (suc (suc zero))) {d}))
          (H₃ : DTw (suc (suc (suc zero))) (prod (suc (suc (suc zero))) (ext (suc (suc (suc zero))) (ε (suc (suc (suc zero)))) O₃) (ext (suc (suc (suc zero))) (ε (suc (suc (suc zero)))) O₃)))
          (mv' : (v : Thᵉ (suc zero) (suc d))
                 (la lb lc : LvlR.CL (sndᵉ (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃)))) v tt)
               → sndᵉ (fstᵉ (fstᵉ H₃)) v tt (lb , lc) tt → sndᵉ (fstᵉ (fstᵉ H₃)) v tt (la , lb) tt
               → sndᵉ (fstᵉ (fstᵉ H₃)) v tt (la , lc) tt)
          (cmp : C1.LComp1 (fstᵉ O₃) (fstᵉ H₃) mv') where

  -- vertexwise composite at a triangle
  BV : (σ : Thᵉ (suc (suc (suc zero))) (suc d)) (C C' : LvlR.CS' (sndᵉ (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃)))) σ) → Thᵉ (suc zero) (suc (suc (suc zero))) → Set
  BV σ C C' τ = sndᵉ (fstᵉ (fstᵉ H₃)) (σ ⊙ᵉ τ) tt (LvlR.lab (sndᵉ (prod (suc zero) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃))) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃))))) σ (C , C') τ) tt

  bcompV : (σ : Thᵉ (suc (suc (suc zero))) (suc d)) (Ca Cb Cc : LvlR.CS' (sndᵉ (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃)))) σ)
         → DSk (suc zero) (prod (suc zero) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃))) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃)))) (fstᵉ (fstᵉ H₃)) σ (Cb , Cc) → DSk (suc zero) (prod (suc zero) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃))) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃)))) (fstᵉ (fstᵉ H₃)) σ (Ca , Cb)
         → DSk (suc zero) (prod (suc zero) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃))) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃)))) (fstᵉ (fstᵉ H₃)) σ (Ca , Cc)
  bcompV σ Ca Cb Cc (_ , Q₂₃) (_ , Q₁₂) =
    tt , tab {(suc zero)} {(suc (suc (suc zero)))} {BV σ Ca Cc}
             (λ τ → mv' (σ ⊙ᵉ τ) (LvlR.lab (sndᵉ (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃)))) σ Ca τ) (LvlR.lab (sndᵉ (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃)))) σ Cb τ) (LvlR.lab (sndᵉ (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃)))) σ Cc τ)
                        (ix {(suc zero)} {(suc (suc (suc zero)))} {BV σ Cb Cc} Q₂₃ τ) (ix {(suc zero)} {(suc (suc (suc zero)))} {BV σ Ca Cb} Q₁₂ τ))

  -- dres commutes with bcompV
  DB : (σ : Thᵉ (suc (suc (suc zero))) (suc d)) (Ca Cb Cc : LvlR.CS' (sndᵉ (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃)))) σ)
       (q₂₃ : DSk (suc zero) (prod (suc zero) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃))) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃)))) (fstᵉ (fstᵉ H₃)) σ (Cb , Cc)) (q₁₂ : DSk (suc zero) (prod (suc zero) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃))) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃)))) (fstᵉ (fstᵉ H₃)) σ (Ca , Cb))
       (τ : Thᵉ (suc (suc zero)) (suc (suc (suc zero))))
     → dres (suc zero) (prod (suc zero) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃))) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃)))) (fstᵉ (fstᵉ H₃)) σ τ (Ca , Cc) (bcompV σ Ca Cb Cc q₂₃ q₁₂)
       ≡ᶠ C1.bcomp (fstᵉ O₃) (fstᵉ H₃) mv' (σ ⊙ᵉ τ)
                   (LvlR.res' (sndᵉ (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃)))) σ τ Ca) (LvlR.res' (sndᵉ (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃)))) σ τ Cb) (LvlR.res' (sndᵉ (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃)))) σ τ Cc)
                   (dres (suc zero) (prod (suc zero) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃))) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃)))) (fstᵉ (fstᵉ H₃)) σ τ (Cb , Cc) q₂₃) (dres (suc zero) (prod (suc zero) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃))) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃)))) (fstᵉ (fstᵉ H₃)) σ τ (Ca , Cb) q₁₂)
  DB σ Ca Cb Cc q₂₃ q₁₂ (keep (keep (skip done))) = pr3 (trG-mv mv' _ _ _ _ _ _ _ _ _ _) (trG-mv mv' _ _ _ _ _ _ _ _ _ _)
  DB σ Ca Cb Cc q₂₃ q₁₂ (keep (skip (keep done))) = pr3 (trG-mv mv' _ _ _ _ _ _ _ _ _ _) (trG-mv mv' _ _ _ _ _ _ _ _ _ _)
  DB σ Ca Cb Cc q₂₃ q₁₂ (skip (keep (keep done))) = pr3 (trG-mv mv' _ _ _ _ _ _ _ _ _ _) (trG-mv mv' _ _ _ _ _ _ _ _ _ _)
  DB σ Ca Cb Cc q₂₃ q₁₂ (skip (skip (keep ())))
  DB σ Ca Cb Cc q₂₃ q₁₂ (skip (skip (skip ())))

  -- the edge slot of a level-2 boundary over (Ca , Cc)
  BE : (σ : Thᵉ (suc (suc (suc zero))) (suc d)) (Ca Cc : LvlR.CS' (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) σ)
     → DSk (suc zero) (prod (suc zero) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃))) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃)))) (fstᵉ (fstᵉ H₃)) σ (LvlR.dec (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) σ Ca , LvlR.dec (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) σ Cc)
     → Thᵉ (suc (suc zero)) (suc (suc (suc zero))) → Set
  BE σ Ca Cc q τ =
    sndᵉ (fstᵉ H₃) (σ ⊙ᵉ τ) (res (suc zero) (prod (suc zero) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃))) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃)))) σ τ (LvlR.dec (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) σ Ca , LvlR.dec (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) σ Cc))
         (LvlR.lab (sndᵉ (prod (suc (suc zero)) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃)) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃)))) σ (Ca , Cc) τ)
         (dres (suc zero) (prod (suc zero) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃))) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃)))) (fstᵉ (fstᵉ H₃)) σ τ (LvlR.dec (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) σ Ca , LvlR.dec (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) σ Cc) q)

  bcomp2 : (σ : Thᵉ (suc (suc (suc zero))) (suc d)) (Ca Cb Cc : LvlR.CS' (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) σ)
         → DSk (suc (suc zero)) (prod (suc (suc zero)) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃)) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) (fstᵉ H₃) σ (Cb , Cc) → DSk (suc (suc zero)) (prod (suc (suc zero)) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃)) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) (fstᵉ H₃) σ (Ca , Cb)
         → DSk (suc (suc zero)) (prod (suc (suc zero)) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃)) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) (fstᵉ H₃) σ (Ca , Cc)
  bcomp2 σ Ca Cb Cc (q₂₃ , Q₂₃) (q₁₂ , Q₁₂) =
      bcompV σ (LvlR.dec (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) σ Ca) (LvlR.dec (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) σ Cb) (LvlR.dec (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) σ Cc) q₂₃ q₁₂
    , tab {(suc (suc zero))} {(suc (suc (suc zero)))} {BE σ Ca Cc (bcompV σ (LvlR.dec (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) σ Ca) (LvlR.dec (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) σ Cb) (LvlR.dec (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) σ Cc) q₂₃ q₁₂)}
          (λ τ → coeᶠ (apᶠ (sndᵉ (fstᵉ H₃) (σ ⊙ᵉ τ) (res (suc zero) (prod (suc zero) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃))) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃)))) σ τ (LvlR.dec (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) σ Ca , LvlR.dec (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) σ Cc))
                                (LvlR.lab (sndᵉ (prod (suc (suc zero)) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃)) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃)))) σ (Ca , Cc) τ))
                           (symᶠ (DB σ (LvlR.dec (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) σ Ca) (LvlR.dec (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) σ Cb) (LvlR.dec (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) σ Cc) q₂₃ q₁₂ τ)))
                      (cmp (σ ⊙ᵉ τ) _ _ _
                           (LvlR.lab (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) σ Ca τ) (LvlR.lab (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) σ Cb τ) (LvlR.lab (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) σ Cc τ)
                           _ _
                           (ix {(suc (suc zero))} {(suc (suc (suc zero)))} {BE σ Cb Cc q₂₃} Q₂₃ τ) (ix {(suc (suc zero))} {(suc (suc (suc zero)))} {BE σ Ca Cb q₁₂} Q₁₂ τ)))

  LComp2 : SSet
  LComp2 = (σ : Thᵉ (suc (suc (suc zero))) (suc d)) (Ca Cb Cc : LvlR.CS' (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) σ)
           (La : LvlR.CL (sndᵉ (ext (suc (suc (suc zero))) (ε (suc (suc (suc zero)))) O₃)) σ Ca) (Lb : LvlR.CL (sndᵉ (ext (suc (suc (suc zero))) (ε (suc (suc (suc zero)))) O₃)) σ Cb) (Lc : LvlR.CL (sndᵉ (ext (suc (suc (suc zero))) (ε (suc (suc (suc zero)))) O₃)) σ Cc)
           (R₂₃ : DSk (suc (suc zero)) (prod (suc (suc zero)) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃)) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) (fstᵉ H₃) σ (Cb , Cc)) (R₁₂ : DSk (suc (suc zero)) (prod (suc (suc zero)) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃)) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) (fstᵉ H₃) σ (Ca , Cb))
         → sndᵉ H₃ σ (Cb , Cc) (Lb , Lc) R₂₃ → sndᵉ H₃ σ (Ca , Cb) (La , Lb) R₁₂
         → sndᵉ H₃ σ (Ca , Cc) (La , Lc) (bcomp2 σ Ca Cb Cc R₂₃ R₁₂)

  -- cmp on total spaces
  TotY : Thᵉ (suc (suc zero)) (suc d) → Set
  TotY σ' = Σ (CS (suc zero) (prod (suc zero) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃))) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃)))) σ') (λ c → Σ (LvlR.CL (sndᵉ (prod (suc (suc zero)) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃)) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃)))) σ' c)
              (λ y → Σ (DSk (suc zero) (prod (suc zero) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃))) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃)))) (fstᵉ (fstᵉ H₃)) σ' c) (λ r → sndᵉ (fstᵉ H₃) σ' c y r)))

  G2Tot : {σ' : Thᵉ (suc (suc zero)) (suc d)} {Ca Cb Cc Ca' Cb' Cc' : LvlR.CS' (sndᵉ (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃)))) σ'}
          {La : LvlR.CL (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) σ' Ca} {Lb : LvlR.CL (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) σ' Cb} {Lc : LvlR.CL (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) σ' Cc}
          {La' : LvlR.CL (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) σ' Ca'} {Lb' : LvlR.CL (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) σ' Cb'} {Lc' : LvlR.CL (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) σ' Cc'}
          {R₂₃ : DSk (suc zero) (prod (suc zero) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃))) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃)))) (fstᵉ (fstᵉ H₃)) σ' (Cb , Cc)} {R₁₂ : DSk (suc zero) (prod (suc zero) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃))) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃)))) (fstᵉ (fstᵉ H₃)) σ' (Ca , Cb)}
          {R₂₃' : DSk (suc zero) (prod (suc zero) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃))) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃)))) (fstᵉ (fstᵉ H₃)) σ' (Cb' , Cc')} {R₁₂' : DSk (suc zero) (prod (suc zero) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃))) (ext (suc zero) (ε (suc zero)) (fstᵉ (fstᵉ O₃)))) (fstᵉ (fstᵉ H₃)) σ' (Ca' , Cb')}
          {u : sndᵉ (fstᵉ H₃) σ' (Cb , Cc) (Lb , Lc) R₂₃} {w : sndᵉ (fstᵉ H₃) σ' (Ca , Cb) (La , Lb) R₁₂}
          {u' : sndᵉ (fstᵉ H₃) σ' (Cb' , Cc') (Lb' , Lc') R₂₃'} {w' : sndᵉ (fstᵉ H₃) σ' (Ca' , Cb') (La' , Lb') R₁₂'}
        → _≡ᶠ_ {A = TotY σ'} ((Cb , Cc) , (Lb , Lc) , R₂₃ , u) ((Cb' , Cc') , (Lb' , Lc') , R₂₃' , u')
        → _≡ᶠ_ {A = TotY σ'} ((Ca , Cb) , (La , Lb) , R₁₂ , w) ((Ca' , Cb') , (La' , Lb') , R₁₂' , w')
        → _≡ᶠ_ {A = TotY σ'} ((Ca , Cc) , (La , Lc) , C1.bcomp (fstᵉ O₃) (fstᵉ H₃) mv' σ' Ca Cb Cc R₂₃ R₁₂ , cmp σ' Ca Cb Cc La Lb Lc R₂₃ R₁₂ u w)
                             ((Ca' , Cc') , (La' , Lc') , C1.bcomp (fstᵉ O₃) (fstᵉ H₃) mv' σ' Ca' Cb' Cc' R₂₃' R₁₂' , cmp σ' Ca' Cb' Cc' La' Lb' Lc' R₂₃' R₁₂' u' w')
  G2Tot reflᶠ reflᶠ = reflᶠ

  ----------------------------------------------------------------------
  -- The boundaries at the generic pair: of the composite (Rout), and of
  -- the two inputs (R23, R12), spelled with the original names.

  Rout : (σ : Thᵉ (suc (suc (suc zero))) (suc d)) (s : CS (suc (suc zero)) (fstᵉ (CompM.G O₃ H₃)) σ)
       → DSk (suc (suc zero)) (prod (suc (suc zero)) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃)) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) (fstᵉ H₃) σ (cmS (suc (suc zero)) (fstᵉ (pr (suc (suc (suc zero))) (CompM.x₁ O₃ H₃) (CompM.x₃ O₃ H₃))) σ (cmS (suc (suc zero)) (fstᵉ (CompM.w2 O₃ H₃)) σ s))
  Rout σ s = φ (suc (suc zero)) (fstᵉ (pr (suc (suc (suc zero))) (CompM.x₁ O₃ H₃) (CompM.x₃ O₃ H₃))) (fstᵉ H₃) σ (cmS (suc (suc zero)) (fstᵉ (CompM.w2 O₃ H₃)) σ s)
                 (φ (suc (suc zero)) (fstᵉ (CompM.w2 O₃ H₃)) (fstᵉ (rx (suc (suc (suc zero))) (pr (suc (suc (suc zero))) (CompM.x₁ O₃ H₃) (CompM.x₃ O₃ H₃)) H₃)) σ s
                    (dsk (suc (suc zero)) (fstᵉ (CompM.G O₃ H₃)) (fstᵉ (CompM.Hac O₃ H₃)) (C1u.mc₁u O₃ H₃ mv' cmp) σ s))

  R23 : (σ : Thᵉ (suc (suc (suc zero))) (suc d)) (s : CS (suc (suc zero)) (fstᵉ (CompM.G O₃ H₃)) σ)
      → DSk (suc (suc zero)) (prod (suc (suc zero)) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃)) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) (fstᵉ H₃) σ (cmS (suc (suc zero)) (fstᵉ (pr (suc (suc (suc zero))) (CompM.x₂ O₃ H₃) (CompM.x₃ O₃ H₃))) σ (fst (fst s)))
  R23 σ s = φ (suc (suc zero)) (fstᵉ (pr (suc (suc (suc zero))) (CompM.x₂ O₃ H₃) (CompM.x₃ O₃ H₃))) (fstᵉ H₃) σ (fst (fst s)) (snd (fst s))

  R12 : (σ : Thᵉ (suc (suc (suc zero))) (suc d)) (s : CS (suc (suc zero)) (fstᵉ (CompM.G O₃ H₃)) σ)
      → DSk (suc (suc zero)) (prod (suc (suc zero)) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃)) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) (fstᵉ H₃) σ
            (cmS (suc (suc zero)) (fstᵉ (pr (suc (suc (suc zero))) (CompM.x₁ O₃ H₃) (CompM.x₂ O₃ H₃))) σ
                 (cmS (suc (suc zero)) (fstᵉ (Model.wkᴹ O₃ H₃ {CompM.Θ₃ O₃ H₃} {CompM.Hbc O₃ H₃})) σ (fst s)))
  R12 σ s = φ (suc (suc zero)) (fstᵉ (pr (suc (suc (suc zero))) (CompM.x₁ O₃ H₃) (CompM.x₂ O₃ H₃))) (fstᵉ H₃) σ
                (cmS (suc (suc zero)) (fstᵉ (Model.wkᴹ O₃ H₃ {CompM.Θ₃ O₃ H₃} {CompM.Hbc O₃ H₃})) σ (fst s))
                (φ (suc (suc zero)) (fstᵉ (Model.wkᴹ O₃ H₃ {CompM.Θ₃ O₃ H₃} {CompM.Hbc O₃ H₃})) (fstᵉ (rx (suc (suc (suc zero))) (pr (suc (suc (suc zero))) (CompM.x₁ O₃ H₃) (CompM.x₂ O₃ H₃)) H₃))
                   σ (fst s) (snd s))

  -- The transfer: the composite's boundary is the boundary composite of
  -- the inputs' boundaries.
  Tr2Ty : SSet
  Tr2Ty = (σ : Thᵉ (suc (suc (suc zero))) (suc d)) (s : CS (suc (suc zero)) (fstᵉ (CompM.G O₃ H₃)) σ)
        → Rout σ s ≡ᶠ bcomp2 σ (fst (cmS (suc (suc zero)) (fstᵉ (pr (suc (suc (suc zero))) (CompM.x₁ O₃ H₃) (CompM.x₂ O₃ H₃))) σ
                                          (cmS (suc (suc zero)) (fstᵉ (Model.wkᴹ O₃ H₃ {CompM.Θ₃ O₃ H₃} {CompM.Hbc O₃ H₃})) σ (fst s))))
                              (fst (cmS (suc (suc zero)) (fstᵉ (pr (suc (suc (suc zero))) (CompM.x₂ O₃ H₃) (CompM.x₃ O₃ H₃))) σ (fst (fst s))))
                              (snd (cmS (suc (suc zero)) (fstᵉ (pr (suc (suc (suc zero))) (CompM.x₂ O₃ H₃) (CompM.x₃ O₃ H₃))) σ (fst (fst s))))
                              (R23 σ s) (R12 σ s)

  module L2 (cmp2 : LComp2) (E : Tr2Ty) where
    lab2' : (σ : Thᵉ (suc (suc (suc zero))) (suc d)) (Ca Cb Cc : LvlR.CS' (sndᵉ (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) σ)
            (La : LvlR.CL (sndᵉ (ext (suc (suc (suc zero))) (ε (suc (suc (suc zero)))) O₃)) σ Ca) (Lb : LvlR.CL (sndᵉ (ext (suc (suc (suc zero))) (ε (suc (suc (suc zero)))) O₃)) σ Cb) (Lc : LvlR.CL (sndᵉ (ext (suc (suc (suc zero))) (ε (suc (suc (suc zero)))) O₃)) σ Cc)
            (R₂₃ : DSk (suc (suc zero)) (prod (suc (suc zero)) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃)) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) (fstᵉ H₃) σ (Cb , Cc)) (R₁₂ : DSk (suc (suc zero)) (prod (suc (suc zero)) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃)) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) (fstᵉ H₃) σ (Ca , Cb))
            {R : DSk (suc (suc zero)) (prod (suc (suc zero)) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃)) (ext (suc (suc zero)) (ε (suc (suc zero))) (fstᵉ O₃))) (fstᵉ H₃) σ (Ca , Cc)}
          → sndᵉ H₃ σ (Cb , Cc) (Lb , Lc) R₂₃ → sndᵉ H₃ σ (Ca , Cb) (La , Lb) R₁₂
          → R ≡ᶠ bcomp2 σ Ca Cb Cc R₂₃ R₁₂
          → sndᵉ H₃ σ (Ca , Cc) (La , Lc) R
    lab2' σ Ca Cb Cc La Lb Lc R₂₃ R₁₂ {R} u w e =
      coeᶠ (apᶠ (sndᵉ H₃ σ (Ca , Cc) (La , Lc)) (symᶠ e)) (cmp2 σ Ca Cb Cc La Lb Lc R₂₃ R₁₂ u w)

    lab2 : (σ : Thᵉ (suc (suc (suc zero))) (suc d)) (s : CS (suc (suc zero)) (fstᵉ (CompM.G O₃ H₃)) σ) (x : LvlR.CL (sndᵉ (CompM.G O₃ H₃)) σ s)
         → sndᵉ (CompM.Hac O₃ H₃) σ s x (dsk (suc (suc zero)) (fstᵉ (CompM.G O₃ H₃)) (fstᵉ (CompM.Hac O₃ H₃)) (C1u.mc₁u O₃ H₃ mv' cmp) σ s)
    lab2 σ s x = lab2' σ _ _ _ _ _ _ _ _ (snd (fst x)) (snd x)
                       (E σ s)

    mc₂ : DSec (suc (suc (suc zero))) (CompM.G O₃ H₃) (CompM.Hac O₃ H₃)
    mc₂ = C1u.mc₁u O₃ H₃ mv' cmp ,ᵉ lab2
