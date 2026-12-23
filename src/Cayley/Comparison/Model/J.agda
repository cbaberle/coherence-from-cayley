{-# OPTIONS --two-level --without-K --termination-depth=3 --lossy-unification #-}

------------------------------------------------------------------------
-- The J rule in the simplicial model, as an operation on terms, together
-- with its β-law.
--
-- Syntax.Base's Jc C eD d is Jt C d', where d' is d moved along the
-- conversion eD : D ≈ C [reflV a] (Conversions.Step32).  So Jt takes a term
-- d' of C [reflV a] directly:
--
--   Jt k Γ A a C d'   a term of C over Γ ▷ A ▷ IdV A a.  Its label at a
--                     k-face σ over the closure ((s , q) , r) with label
--                     ((γ , y) , p) is read by cases on k (Jlab):
--                       0    Interp's Jstd on the vertex path;
--                       1    NatI's JR on the two vertex paths and the
--                            path over them (no coercion at variable d);
--                       2    NatTri's JT
--                            (Model.JTriangles.T2.L1.At.B.Jlab2): the
--                            boundary edges are JR at the restricted data,
--                            coerced to the triangle's own paths;
--                       ≥ 3  the one-clause body JM.JtF:
--                              JD k … σ s M (base …) q r y p,
--                            the Reedy J over the based-path diagram
--                            (q , r), with motive M q' r' := ∀ y p →
--                            C-label;
--   b₀                d''s label at (σ, s, γ) coerced along cong3 (by
--                     cases: zero judgmentally, suc along φrefl, RE,
--                     and the β-law one level down): the base of every
--                     level's J;
--   Jβ                the β-law on boundaries: reindexing along reflV takes
--                     d''s boundary to Jt's at the reflV closure;
--   Jβlab             the β-law on labels: Jt's label at the reflV point is
--                     a coercion of d''s (Jstd-c, JR-c, T2.L1.Jlab2-β, and
--                     JtF-refl above: J at a point related to the
--                     reflexive one is a coercion of the base).
-- Jt, b₀, Jβ, Jβlab are one outer recursion: Jt (suc k) needs Jβ k (in
-- b₀), and Jβ (suc k) needs Jβlab k.  A later clause of the block sees
-- the earlier ones reduce, so Jt 2's reduct is Model.JTriangles's J₀.  The
-- generic pieces (cong3, Jb-c, Jᶠ-c, eP, Jstd-c, JR-c, JM) are
-- Model.JPieces's, re-exported.
------------------------------------------------------------------------

module Cayley.Comparison.Model.J where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; reflᵉ ; done ; keep ; skip ; _≡ᶠ_ ; reflᶠ ; symᶠ ; apᶠ ; coeᶠ ; Thᵉ ; _⊙ᵉ_ ; ΠTh ; ix ; tab-cong)
open import Cayley.Comparison.Model.OuterTransport using (_∙ᶠ_)
open import Cayley.Comparison.Model.OuterSigma using (_,ᵉ_ ; fstᵉ ; sndᵉ)
open import Cayley.Comparison.Model.OuterPairs using (pairᶠ ; coe-tab)
open import Cayley.Comparison.Model.Contexts
open import Cayley.Comparison.Model.Terms using (ext ; SigL ; CLΣ ; DSec ; dsk ; dres-dsk)
open import Cayley.Comparison.Model.Reindexing using (CoeOf ; cmk ; c-co ; c-∘ ; c-same ; LvlM ; cmS ; rx ; φ ; φ-nat ; module RxStep)
open import Cayley.Comparison.Model.BasedPaths using (c-sec ; P ; Plab)
open import Cayley.Comparison.Model.IdentityTypes using (module SM)
open import Cayley.Comparison.Model.Reflexivity using (RE ; φrefl ; reflV)
open import Cayley.Correctness.Syntax.RelationalModel using (JR)
open import Cayley.Correctness.Syntax.Base using (Jstd)
open import Cayley.Comparison.Model.JPieces using (cong3 ; eP ; Jstd-c ; JR-c ; module JM)
open Cayley.Comparison.Model.JPieces public using (cong3 ; Jb-c ; Jᶠ-c ; eP ; Jstd-c ; JR-c ; module JM)
open import Cayley.Comparison.Model.JTriangles using (module T2)

------------------------------------------------------------------------
-- The term-level J and its β-law.

mutual
  Jt : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw k d) (A : DTw k Γ) (a : DSec k Γ A) (C : DTw k (ext k (ext k Γ A) (P k Γ A a)))
     → DSec k Γ (rx k (reflV k Γ A a) C) → DSec k (ext k (ext k Γ A) (P k Γ A a)) C
  -- The base value: d''s label at (σ , s , γ), coerced.
  b₀ : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw (suc k) d) (A : DTw (suc k) Γ) (a : DSec (suc k) Γ A)
       (C : DTw (suc k) (ext (suc k) (ext (suc k) Γ A) (P (suc k) Γ A a)))
       (d' : DSec (suc k) Γ (rx (suc k) (reflV (suc k) Γ A a) C)) (σ : Thᵉ (suc k) (suc d)) (s : CS k (fstᵉ Γ) σ)
       (γ : LvlR.CL (sndᵉ Γ) σ s)
     → JM.B₀ k Γ A a C (Jt k (fstᵉ Γ) (fstᵉ A) (fstᵉ a) (fstᵉ C) (fstᵉ d')) σ s γ
  -- The top labels of Jt (suc k), reading the closure and label by cases.
  Jlab : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw (suc k) d) (A : DTw (suc k) Γ) (a : DSec (suc k) Γ A)
         (C : DTw (suc k) (ext (suc k) (ext (suc k) Γ A) (P (suc k) Γ A a)))
         (d' : DSec (suc k) Γ (rx (suc k) (reflV (suc k) Γ A a) C)) (σ : Thᵉ (suc k) (suc d))
         (c : CS k (ext k (ext k (fstᵉ Γ) (fstᵉ A)) (P k (fstᵉ Γ) (fstᵉ A) (fstᵉ a))) σ)
         (x : CLΣ k (ext (suc k) Γ A) (P (suc k) Γ A a) σ c)
       → sndᵉ C σ c x (dsk k (ext k (ext k (fstᵉ Γ) (fstᵉ A)) (P k (fstᵉ Γ) (fstᵉ A) (fstᵉ a))) (fstᵉ C)
                           (Jt k (fstᵉ Γ) (fstᵉ A) (fstᵉ a) (fstᵉ C) (fstᵉ d')) σ c)
  -- β on boundaries.
  Jβ : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw k d) (A : DTw k Γ) (a : DSec k Γ A) (C : DTw k (ext k (ext k Γ A) (P k Γ A a)))
       (d' : DSec k Γ (rx k (reflV k Γ A a) C)) {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (s : CS k Γ σ)
     → φ k (reflV k Γ A a) C σ s (dsk k Γ (rx k (reflV k Γ A a) C) d' σ s)
       ≡ᶠ dsk k (ext k (ext k Γ A) (P k Γ A a)) C (Jt k Γ A a C d') σ (cmS k (reflV k Γ A a) σ s)
  -- β on labels.
  Jβlab : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw (suc k) d) (A : DTw (suc k) Γ) (a : DSec (suc k) Γ A)
          (C : DTw (suc k) (ext (suc k) (ext (suc k) Γ A) (P (suc k) Γ A a)))
          (d' : DSec (suc k) Γ (rx (suc k) (reflV (suc k) Γ A a) C)) (σ : Thᵉ (suc k) (suc d)) (s : CS k (fstᵉ Γ) σ)
          (γ : LvlR.CL (sndᵉ Γ) σ s)
        → CoeOf (Jlab k Γ A a C d' σ (cmS k (reflV k (fstᵉ Γ) (fstᵉ A) (fstᵉ a)) σ s)
                      (LvlM.mL (sndᵉ (reflV (suc k) Γ A a)) σ s γ))
                (sndᵉ d' σ s γ)

  Jt zero    Γ A a C d' = record {}
  Jt (suc k) Γ A a C d' = Jt k (fstᵉ Γ) (fstᵉ A) (fstᵉ a) (fstᵉ C) (fstᵉ d') ,ᵉ Jlab k Γ A a C d'

  b₀ zero    Γ A a C d' σ s γ = sndᵉ d' σ s γ
  b₀ (suc k) Γ A a C d' σ s γ =
    coeᶠ (cong3 Pl Z (λ r p z → sndᵉ C σ ((s , dk) , r) ((γ , sndᵉ a σ s γ) , p) z) φr
                (c-same (c-∘ (c-co (apᶠ Pl φr) _) (c-co (symᶠ (RE (suc k) Γ A a σ s γ)) refl))
                        (c-co (symᶠ (eP (suc k) Γ A a σ s γ (sndᵉ a σ s γ))) refl))
                (apᶠ (coeᶠ (apᶠ Z φr)) (Jβ (suc k) Γ₀ A₀ a₀ C₀ (fstᵉ d') σ s)
                 ∙ᶠ apdCoe Z (λ r → dsk (suc k) Γ''₀ C₀ J₀ σ ((s , dk) , r)) φr))
         (sndᵉ d' σ s γ)
    where
      Γ₀ = fstᵉ Γ
      A₀ = fstᵉ A
      a₀ = fstᵉ a
      C₀ = fstᵉ C
      Γ''₀ = ext (suc k) (ext (suc k) Γ₀ A₀) (P (suc k) Γ₀ A₀ a₀)
      J₀ = Jt (suc k) Γ₀ A₀ a₀ C₀ (fstᵉ d')
      dk = dsk (suc k) Γ₀ A₀ a₀ σ s
      Pl : DSk (suc k) (ext (suc k) Γ₀ A₀) (P (suc k) Γ₀ A₀ a₀) σ (s , dk) → Set
      Pl r = Plab (suc k) Γ A a σ (s , dk) (γ , sndᵉ a σ s γ) r
      Z : DSk (suc k) (ext (suc k) Γ₀ A₀) (P (suc k) Γ₀ A₀ a₀) σ (s , dk) → Set
      Z r = DSk (suc k) Γ''₀ C₀ σ ((s , dk) , r)
      φr = φrefl (suc k) Γ₀ A₀ a₀ σ s

  -- Vertices: Interp's Jstd.
  Jlab zero    Γ A a C d' σ c x =
    Jstd (λ z r → sndᵉ C σ tt ((fst (fst x) , z) , r) tt) (b₀ zero Γ A a C d' σ tt (fst (fst x))) (snd x)
  -- Edges: NatI's JR on the two vertex paths and the path over them.
  Jlab (suc zero) Γ A a C d' σ c x =
    JR (λ z₀ z₁ → sndᵉ A σ (fst (fst c)) (fst (fst x)) (tt , (z₀ , (z₁ , tt)))) (sndᵉ a σ (fst (fst c)) (fst (fst x)))
       (λ z r → sndᵉ (fstᵉ C) (σ ⊙ᵉ keep (skip done)) tt ((LvlR.lab (sndᵉ (fstᵉ Γ)) σ (fst (fst c)) (keep (skip done)) , z) , r) tt)
       (λ z r → sndᵉ (fstᵉ C) (σ ⊙ᵉ skip (keep done)) tt ((LvlR.lab (sndᵉ (fstᵉ Γ)) σ (fst (fst c)) (skip (keep done)) , z) , r) tt)
       (λ z₀ z₁ zᵣ r₀ r₁ rᵣ c₀ c₁ → sndᵉ C σ ((fst (fst c) , (tt , (z₀ , (z₁ , tt)))) , (tt , (r₀ , (r₁ , tt))))
                                           ((fst (fst x) , zᵣ) , rᵣ) (tt , (c₀ , (c₁ , tt))))
       (b₀ (suc zero) Γ A a C d' σ (fst (fst c)) (fst (fst x)))
       (fst (snd (snd c))) (fst (snd (snd (snd c)))) (snd x)
  -- Triangles: NatTri's JT (Model.JTriangles).
  Jlab (suc (suc zero)) Γ A a C d' σ c x =
    T2.L1.At.B.Jlab2 Γ A a C (b₀ zero (fstᵉ (fstᵉ Γ)) (fstᵉ (fstᵉ A)) (fstᵉ (fstᵉ a)) (fstᵉ (fstᵉ C)) (fstᵉ (fstᵉ d')))
                     (b₀ (suc zero) (fstᵉ Γ) (fstᵉ A) (fstᵉ a) (fstᵉ C) (fstᵉ d')) σ c x
                     (b₀ (suc (suc zero)) Γ A a C d' σ (fst (fst c)) (fst (fst x)))
  Jlab (suc (suc (suc k))) Γ A a C d' σ c x =
    JM.JtF (suc (suc (suc k))) Γ A a C (Jt (suc (suc (suc k))) (fstᵉ Γ) (fstᵉ A) (fstᵉ a) (fstᵉ C) (fstᵉ d')) σ (fst (fst c)) (fst (fst x))
           (b₀ (suc (suc (suc k))) Γ A a C d' σ (fst (fst c)) (fst (fst x))) (snd (fst c)) (snd c) (snd (fst x)) (snd x)

  Jβlab zero    Γ A a C d' σ s γ =
    c-∘ (Jstd-c (λ z r → sndᵉ C σ tt ((γ , z) , r) tt) (b₀ zero Γ A a C d' σ tt γ) _ (c-co (symᶠ (RE zero Γ A a σ s γ)) refl))
        (cmk reflᶠ reflᶠ)
  Jβlab (suc zero) Γ A a C d' σ s γ =
    c-∘ (JR-c (λ z₀ z₁ → sndᵉ A σ s γ (tt , (z₀ , (z₁ , tt)))) (sndᵉ a σ s γ)
              (λ z r → sndᵉ (fstᵉ C) (σ ⊙ᵉ keep (skip done)) tt ((LvlR.lab (sndᵉ (fstᵉ Γ)) σ s (keep (skip done)) , z) , r) tt)
              (λ z r → sndᵉ (fstᵉ C) (σ ⊙ᵉ skip (keep done)) tt ((LvlR.lab (sndᵉ (fstᵉ Γ)) σ s (skip (keep done)) , z) , r) tt)
              (λ z₀ z₁ zᵣ r₀ r₁ rᵣ c₀ c₁ → sndᵉ C σ ((s , (tt , (z₀ , (z₁ , tt)))) , (tt , (r₀ , (r₁ , tt))))
                                                  ((γ , zᵣ) , rᵣ) (tt , (c₀ , (c₁ , tt))))
              (b₀ (suc zero) Γ A a C d' σ s γ)
              (apᶠ (λ r → fst (snd r)) (φrefl (suc zero) (fstᵉ Γ) (fstᵉ A) (fstᵉ a) σ s))
              (apᶠ (λ r → fst (snd (snd r))) (φrefl (suc zero) (fstᵉ Γ) (fstᵉ A) (fstᵉ a) σ s))
              _ (c-co (symᶠ (RE (suc zero) Γ A a σ s γ)) refl))
        (c-co _ _)
  Jβlab (suc (suc zero)) Γ A a C d' σ s γ =
    c-∘ (T2.L1.Jlab2-β Γ A a C (b₀ zero (fstᵉ (fstᵉ Γ)) (fstᵉ (fstᵉ A)) (fstᵉ (fstᵉ a)) (fstᵉ (fstᵉ C)) (fstᵉ (fstᵉ d')))
                       (b₀ (suc zero) (fstᵉ Γ) (fstᵉ A) (fstᵉ a) (fstᵉ C) (fstᵉ d')) σ s γ
                       (b₀ (suc (suc zero)) Γ A a C d' σ s γ) (φrefl (suc (suc zero)) (fstᵉ Γ) (fstᵉ A) (fstᵉ a) σ s)
                       (c-co (symᶠ (RE (suc (suc zero)) Γ A a σ s γ)) refl))
        (c-co _ _)
  Jβlab (suc (suc (suc k))) Γ A a C d' σ s γ =
    c-∘ (JM.JtF-refl (suc (suc (suc k))) Γ A a C (Jt (suc (suc (suc k))) (fstᵉ Γ) (fstᵉ A) (fstᵉ a) (fstᵉ C) (fstᵉ d')) σ s γ
                     (b₀ (suc (suc (suc k))) Γ A a C d' σ s γ) reflᶠ (φrefl (suc (suc (suc k))) (fstᵉ Γ) (fstᵉ A) (fstᵉ a) σ s) reflᶠ
                     (c-co (symᶠ (RE (suc (suc (suc k))) Γ A a σ s γ)) refl))
        (c-co _ _)

  Jβ zero    Γ A a C d' σ s = reflᶠ
  Jβ (suc k) {d} Γ A a C d' {m} σ s =
    pairᶠ {B = λ r → ΠTh (suc k) (suc m) (F r)} first
          (coe-tab F first (λ τ → R.φL σ s q τ (ix {suc k} {suc m} {R.QF σ s q} Q τ))
           ∙ᶠ tab-cong {suc k} {suc m} {F (dsk k Γ''₀ C₀ J₀ σ (dec'' σ S))} _ _ pt)
    where
      Γ₀ = fstᵉ Γ
      A₀ = fstᵉ A
      a₀ = fstᵉ a
      C₀ = fstᵉ C
      V = reflV (suc k) Γ A a
      V₀ = reflV k Γ₀ A₀ a₀
      Γ' = ext (suc k) Γ A
      P' = P (suc k) Γ A a
      Γ''₀ = ext k (ext k Γ₀ A₀) (P k Γ₀ A₀ a₀)
      J₀ = Jt k Γ₀ A₀ a₀ C₀ (fstᵉ d')
      module R = RxStep k (rx k) (φ k) (φ-nat k) V C
      module MV = LvlM (sndᵉ V)
      dec'' = LvlR.dec (SigL k Γ' P')
      lab'' = LvlR.lab (SigL k Γ' P')
      S = MV.mS σ s
      q = dsk k Γ₀ (rx k V₀ C₀) (fstᵉ d') σ (LvlR.dec (sndᵉ Γ) σ s)
      Q = snd (dsk (suc k) Γ (rx (suc k) V C) d' σ s)
      F : DSk k Γ''₀ C₀ σ (dec'' σ S) → Thᵉ (suc k) (suc m) → Set
      F r τ = sndᵉ C (σ ⊙ᵉ τ) (res k Γ''₀ σ τ (dec'' σ S)) (lab'' σ S τ) (dres k Γ''₀ C₀ σ τ (dec'' σ S) r)
      first : R.φ₁ σ s q ≡ᶠ dsk k Γ''₀ C₀ J₀ σ (dec'' σ S)
      first =
        apᶠ (coeᶠ (apᶠ (DSk k Γ''₀ C₀ σ) (symᶠ (MV.mS-dec σ s)))) (Jβ k Γ₀ A₀ a₀ C₀ (fstᵉ d') σ (LvlR.dec (sndᵉ Γ) σ s))
        ∙ᶠ apdCoe (DSk k Γ''₀ C₀ σ) (dsk k Γ''₀ C₀ J₀ σ) (symᶠ (MV.mS-dec σ s))
      pt : (τ : Thᵉ (suc k) (suc m))
         → coeᶠ (apᶠ (λ r → F r τ) first) (R.φL σ s q τ (ix {suc k} {suc m} {R.QF σ s q} Q τ))
           ≡ᶠ coeᶠ (apᶠ (sndᵉ C (σ ⊙ᵉ τ) (res k Γ''₀ σ τ (dec'' σ S)) (lab'' σ S τ))
                        (symᶠ (dres-dsk k Γ''₀ C₀ J₀ σ τ (dec'' σ S))))
                   (Jlab k Γ A a C d' (σ ⊙ᵉ τ) (res k Γ''₀ σ τ (dec'' σ S)) (lab'' σ S τ))
      pt τ = c-same
        (c-∘ (c-co (apᶠ (λ r → F r τ) first) _)
             (c-∘ (R.φL-c σ s q τ (ix {suc k} {suc m} {R.QF σ s q} Q τ))
                  (SM.smQc k Γ (rx (suc k) V C) d' σ s τ)))
        (c-∘ (c-co (apᶠ (sndᵉ C (σ ⊙ᵉ τ) (res k Γ''₀ σ τ (dec'' σ S)) (lab'' σ S τ))
                        (symᶠ (dres-dsk k Γ''₀ C₀ J₀ σ τ (dec'' σ S)))) _)
             (c-∘ (c-sec {S = λ i → CS k Γ''₀ i} {T = λ i c → CLΣ k Γ' P' i c}
                         (λ i c y → sndᵉ C i c y (dsk k Γ''₀ C₀ J₀ i c)) (Jlab k Γ A a C d') reflᵉ
                         (R.pp σ s τ) (MV.mL-lab σ s τ (R.pp σ s τ)))
                  (Jβlab k Γ A a C d' (σ ⊙ᵉ τ) (res k Γ₀ σ τ (LvlR.dec (sndᵉ Γ) σ s)) (LvlR.lab (sndᵉ Γ) σ s τ))))
