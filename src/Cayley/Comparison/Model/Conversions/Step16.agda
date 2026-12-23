{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- Lemmas on the data of the J rule at a triangle, for comparing it along a
-- morphism of based path spaces.
--
--   capd, capd2    a section at equal (index, point) pairs;
--   dco→coe        DCo-related skeleta over equal closures are coercions;
--   CLcongΣ        a level-1 label of a type over Γ ▷ A ▷ P along a closure
--                  path, a label path (as mL-lab gives it) and coercions
--                  of the rest (C's labels at the edges of a triangle);
--   rV-c, rP-c,    Model.JPieces's restriction data act by coercions;
--   rC-c
--   hyL0, hpL0     JN2N's vertex labels are coercions (as
--                  Conversions.Step14.JNlab0's hyG, hpG);
--   JLF k          Conversions.Step15.JLB's dΦ', dΨ', hyG, hpG one level
--                  down, over the data at level k+3 in projected form
--                  (JN2N's image at the faces of a triangle, for
--                  Conversions.Step18);
--   JLD k          SecRel's top labels at JN2N's image, and the bases,
--                  in JLB's spelling.
------------------------------------------------------------------------

module Cayley.Comparison.Model.Conversions.Step16 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; reflᵉ ; _≡ᶠ_ ; reflᶠ ; symᶠ ; Thᵉ)
open import Cayley.Comparison.Model.OuterTransport using (trᵉ ; trF)
open import Cayley.Comparison.Model.OuterSigma using (fstᵉ ; sndᵉ)
open import Cayley.Comparison.Model.Contexts
open import Cayley.Comparison.Model.Terms using (ext ; DSec ; dsk)
open import Cayley.Comparison.Model.Reindexing using (CoeOf ; cmk ; c-co ; c-∘ ; LvlM ; CMap ; cmS ; rx ; φ)
open import Cayley.Comparison.Model.Substitution using (tx ; tx-dsk ; wkm ; vz ; vz-dsk ; wk-S)
open import Cayley.Comparison.Model.MapComposition using (cm∘)
open import Cayley.Comparison.Model.BasedPaths using (P)
open import Cayley.Comparison.Model.Reflexivity using (reflV)
open import Cayley.Comparison.Model.JPieces using (RD ; rd ; rV ; rP ; rC)
open import Cayley.Comparison.Model.J using (Jt)
open import Cayley.Comparison.Model.Conversions.Step03 using (vzLs)
open import Cayley.Comparison.Model.Conversions.Step04 using (txc ; coeTc)
open import Cayley.Comparison.Model.Conversions.Base using (Cv ; coeT ; coeT-dsk)
open import Cayley.Comparison.Model.Conversions.Relations using (Teq)
open import Cayley.Comparison.Model.Conversions.Step09
open import Cayley.Comparison.Model.Conversions.Step13
open import Cayley.Comparison.Model.Conversions.Step14
open import Cayley.Comparison.Model.Conversions.Step15

------------------------------------------------------------------------
-- Generic coercion lemmas.

capd : {X : Set} {B : X → Set} (f : (x : X) → B x) {x x' : X} → x ≡ᶠ x' → CoeOf (f x) (f x')
capd f reflᶠ = cmk reflᶠ reflᶠ

capd2 : {I : SSet} {S : I → Set} {F : (i : I) → S i → Set} {B : (i : I) (s : S i) → F i s → Set}
        (f : (i : I) (s : S i) (x : F i s) → B i s x) {i : I} {s t : S i} (p : trᵉ S reflᵉ s ≡ᶠ t) {x : F i s} {y : F i t}
      → trF F reflᵉ p x ≡ᶠ y → CoeOf (f i s x) (f i t y)
capd2 f reflᶠ reflᶠ = cmk reflᶠ reflᶠ

dco→coe : (k : ℕᵉ) {d : ℕᵉ} {Γ Δ : CTw k d} {A : DTw k Γ} {B : DTw k Δ} {m : ℕᵉ} {σ : Thᵉ (suc m) (suc d)}
          {s s' : CS k Γ σ} {s'' : CS k Δ σ} (e : s ≡ᶠ s') {u : DSk k Γ A σ s} {v : DSk k Γ A σ s'} {w : DSk k Δ B σ s''}
        → DCo k {Γ = Γ} {Δ} {A} {B} {m} {σ} {s} {s''} u w → DCo k {Γ = Γ} {Δ} {A} {B} {m} {σ} {s'} {s''} v w → CoeOf v u
dco→coe k reflᶠ {u} {v} {w} hu hv = cmk reflᶠ (symᶠ (dco-same k u v w hu hv))

-- A label of a type over Γ ▷ A ▷ P (at level 1), along a closure path, a label path
-- (as LvlM.mL-lab gives it) and coercions of the rest.
CLcongΣ : {d : ℕᵉ} {Γ : CTw (suc (suc zero)) d} {A : DTw (suc (suc zero)) Γ} {Pp : DTw (suc (suc zero)) (ext (suc (suc zero)) Γ A)}
          (C : DTw (suc (suc zero)) (ext (suc (suc zero)) (ext (suc (suc zero)) Γ A) Pp)) {ρ : Thᵉ (suc (suc zero)) (suc d)}
          {t t' : CS (suc zero) (fstᵉ Γ) ρ} (eT : t ≡ᶠ t') {γ : LvlR.CL (sndᵉ Γ) ρ t} {γ' : LvlR.CL (sndᵉ Γ) ρ t'}
        → trF {S = λ i → CS (suc zero) (fstᵉ Γ) i} (λ i c → LvlR.CL (sndᵉ Γ) i c) reflᵉ eT γ ≡ᶠ γ'
        → {Q : DSk (suc zero) (fstᵉ Γ) (fstᵉ A) ρ t} {Q' : DSk (suc zero) (fstᵉ Γ) (fstᵉ A) ρ t'} → CoeOf Q' Q
        → {R : DSk (suc zero) (ext (suc zero) (fstᵉ Γ) (fstᵉ A)) (fstᵉ Pp) ρ (t , Q)} {R' : DSk (suc zero) (ext (suc zero) (fstᵉ Γ) (fstᵉ A)) (fstᵉ Pp) ρ (t' , Q')}
        → CoeOf R' R
        → {y : sndᵉ A ρ t γ Q} {y' : sndᵉ A ρ t' γ' Q'} → CoeOf y' y
        → {p : sndᵉ Pp ρ (t , Q) (γ , y) R} {p' : sndᵉ Pp ρ (t' , Q') (γ' , y') R'} → CoeOf p' p
        → {K : DSk (suc zero) (ext (suc zero) (ext (suc zero) (fstᵉ Γ) (fstᵉ A)) (fstᵉ Pp)) (fstᵉ C) ρ ((t , Q) , R)}
          {K' : DSk (suc zero) (ext (suc zero) (ext (suc zero) (fstᵉ Γ) (fstᵉ A)) (fstᵉ Pp)) (fstᵉ C) ρ ((t' , Q') , R')} → CoeOf K' K
        → sndᵉ C ρ ((t , Q) , R) ((γ , y) , p) K ≡ᶠ sndᵉ C ρ ((t' , Q') , R') ((γ' , y') , p') K'
CLcongΣ C reflᶠ reflᶠ (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ) = reflᶠ

-- The restriction data of Model.JPieces act by coercions.
module _ {I : SSet} (CL : I → ⊤ → Set) (V : (i : I) → ⊤ → CL i tt → ⊤ → Set) (af : (i : I) (γ : CL i tt) → V i tt γ tt)
         (Cf : (i : I) → ⊤ → Σ (Σ (CL i tt) (λ x → V i tt x tt)) (λ x → af i (fst x) ≡ snd x) → ⊤ → Set)
         (Dm : (i : I) (γ : CL i tt) → Cf i tt ((γ , af i γ) , refl) tt) where

  rV-c : {i j : I} {γ : CL i tt} {γ' : CL j tt} (D : RD CL V af Cf Dm i j γ γ') (z : V i tt γ tt)
       → CoeOf (rV CL V af Cf Dm D z) z
  rV-c (rd reflᵉ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ) z = cmk reflᶠ reflᶠ

  rP-c : {i j : I} {γ : CL i tt} {γ' : CL j tt} (D : RD CL V af Cf Dm i j γ γ') (z : V i tt γ tt) (r : af i γ ≡ z)
       → CoeOf (rP CL V af Cf Dm D z r) r
  rP-c (rd reflᵉ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ) z r = cmk reflᶠ reflᶠ

  rC-c : {i j : I} {γ : CL i tt} {γ' : CL j tt} (D : RD CL V af Cf Dm i j γ γ') (z : V i tt γ tt) (r : af i γ ≡ z)
         (c : Cf i tt ((γ , z) , r) tt) → CoeOf (rC CL V af Cf Dm D z r c) c
  rC-c (rd reflᵉ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ) z r c = cmk reflᶠ reflᶠ

------------------------------------------------------------------------
-- JN2N's vertex labels are coercions (Conversions.Step14.JNlab0's hyG, hpG).

module _ {d : ℕᵉ} {Δ Γ : CTw (suc zero) d} (σ : CMap (suc zero) Δ Γ) (A : DTw (suc zero) Γ) (A' : DTw (suc zero) Δ)
         (a' : DSec (suc zero) Δ A')
         (X : Cv (suc zero) (ext (suc zero) (ext (suc zero) Δ A') (P (suc zero) Δ A' a'))
                 (rx (suc zero) (wkm (suc zero) (ext (suc zero) Δ A') (P (suc zero) Δ A' a')) (rx (suc zero) (wkm (suc zero) Δ A') A'))
                 (rx (suc zero) (cm∘ (suc zero) σ (wk2N (suc zero) Δ A' a')) A)) where

  Dp = ext (suc zero) (ext (suc zero) Δ A') (P (suc zero) Δ A' a')

  hyL0 : (ρ : Thᵉ (suc zero) (suc d)) (x' : LvlR.CL (sndᵉ Dp) ρ tt)
       → CoeOf (sndᵉ (coeT (suc zero) {Γ = Dp} {rx (suc zero) (wkm (suc zero) (ext (suc zero) Δ A') (P (suc zero) Δ A' a'))
                                                (rx (suc zero) (wkm (suc zero) Δ A') A')}
                            {rx (suc zero) (cm∘ (suc zero) σ (wk2N (suc zero) Δ A' a')) A} X (vz1N (suc zero) Δ A' a')) ρ tt x')
               (snd (fst x'))
  hyL0 ρ x' =
    c-∘ (coeTc zero {Γ = Dp} {rx (suc zero) (wkm (suc zero) (ext (suc zero) Δ A') (P (suc zero) Δ A' a')) (rx (suc zero) (wkm (suc zero) Δ A') A')}
               {rx (suc zero) (cm∘ (suc zero) σ (wk2N (suc zero) Δ A' a')) A} X (vz1N (suc zero) Δ A' a') ρ tt x')
        (c-∘ (txc zero (wkm (suc zero) (ext (suc zero) Δ A') (P (suc zero) Δ A' a')) (rx (suc zero) (wkm (suc zero) Δ A') A')
                  (vz (suc zero) Δ A') ρ tt x')
             (vzLs zero Δ A' ρ tt (fst x')))

  module _ (a : DSec (suc zero) Γ A)
           (Y : Cv (suc zero) Dp (rx (suc zero) (wkm (suc zero) (ext (suc zero) Δ A') (P (suc zero) Δ A' a')) (P (suc zero) Δ A' a'))
                   (rx (suc zero) (JN1N (suc zero) σ A A' a' X) (P (suc zero) Γ A a))) where
    hpL0 : (ρ : Thᵉ (suc zero) (suc d)) (x' : LvlR.CL (sndᵉ Dp) ρ tt)
         → CoeOf (sndᵉ (coeT (suc zero) {Γ = Dp} {rx (suc zero) (wkm (suc zero) (ext (suc zero) Δ A') (P (suc zero) Δ A' a')) (P (suc zero) Δ A' a')}
                              {rx (suc zero) (JN1N (suc zero) σ A A' a' X) (P (suc zero) Γ A a)} Y
                              (vz (suc zero) (ext (suc zero) Δ A') (P (suc zero) Δ A' a'))) ρ tt x')
                 (snd x')
    hpL0 ρ x' =
      c-∘ (coeTc zero {Γ = Dp} {rx (suc zero) (wkm (suc zero) (ext (suc zero) Δ A') (P (suc zero) Δ A' a')) (P (suc zero) Δ A' a')}
                 {rx (suc zero) (JN1N (suc zero) σ A A' a' X) (P (suc zero) Γ A a)} Y
                 (vz (suc zero) (ext (suc zero) Δ A') (P (suc zero) Δ A' a')) ρ tt x')
          (vzLs zero (ext (suc zero) Δ A') (P (suc zero) Δ A' a') ρ tt x')

------------------------------------------------------------------------
-- Conversions.Step15.JLB's dΦ', dΨ', hyG and hpG one level down, generically
-- in k, over the data at level k+3, with every level-(k+2) ingredient a
-- projection of the level-(k+3) one (Dpp = fstᵉ (DppN …), W2 = fstᵉ (cm∘ …),
-- XA = fstᵉ (rx …), …); the bodies are JLB's (  Instantiating JLB (or its σ…Y
-- part alone) with projected arguments compares lower constructions with
-- projections of upper ones (XTy (k+2) (fstᵉ σ) … against fstᵉ (XTy (k+3) σ
-- …)): more than 80 s at level 2, more than 5 minutes even generically in k.
-- This form checks in seconds.  JL2 uses JLF zero at the faces of a triangle.

module JLF (k : ℕᵉ) {d : ℕᵉ} {Δu Γu : CTw (suc (suc (suc k))) d} (σu : CMap (suc (suc (suc k))) Δu Γu) (Au : DTw (suc (suc (suc k))) Γu)
           (au : DSec (suc (suc (suc k))) Γu Au) (A'u : DTw (suc (suc (suc k))) Δu) (a'u : DSec (suc (suc (suc k))) Δu A'u)
           (Xu : XTy (suc (suc (suc k))) σu Au A'u a'u) (Yu : YTy (suc (suc (suc k))) σu Au au A'u a'u Xu) (σ' : Thᵉ (suc (suc k)) (suc d)) where
  Δ₀ = fstᵉ (fstᵉ Δu)
  Γ₀ = fstᵉ (fstᵉ Γu)
  A₀ = fstᵉ (fstᵉ Au)
  A'₀ = fstᵉ (fstᵉ A'u)
  P₀ = fstᵉ (fstᵉ (P (suc (suc (suc k))) Γu Au au))
  P'₀ = fstᵉ (fstᵉ (P (suc (suc (suc k))) Δu A'u a'u))
  G = fstᵉ (JN2N (suc (suc (suc k))) σu Au au A'u a'u Xu Yu)
  G₀ = fstᵉ G
  Dpp = fstᵉ (DppN (suc (suc (suc k))) Δu A'u a'u)
  Dpp₀ = fstᵉ Dpp
  W2u = cm∘ (suc (suc (suc k))) σu (wk2N (suc (suc (suc k))) Δu A'u a'u)
  W2 = fstᵉ W2u
  JN1u = JN1N (suc (suc (suc k))) σu Au A'u a'u Xu
  JN1 = fstᵉ JN1u
  vz1 = fstᵉ (vz1N (suc (suc (suc k))) Δu A'u a'u)
  wkAuu = wkm (suc (suc (suc k))) Δu A'u
  wkPuu = wkm (suc (suc (suc k))) (ext (suc (suc (suc k))) Δu A'u) (P (suc (suc (suc k))) Δu A'u a'u)
  wkAu = fstᵉ wkAuu
  wkPu = fstᵉ wkPuu
  vzAu = fstᵉ (vz (suc (suc (suc k))) Δu A'u)
  vzPu = fstᵉ (vz (suc (suc (suc k))) (ext (suc (suc (suc k))) Δu A'u) (P (suc (suc (suc k))) Δu A'u a'u))
  wkA = fstᵉ wkAu
  wkP = fstᵉ wkPu
  vzA = fstᵉ vzAu
  vzP = fstᵉ vzPu
  RwA = fstᵉ (rx (suc (suc (suc k))) wkAuu A'u)
  XA = fstᵉ (rx (suc (suc (suc k))) wkPuu (rx (suc (suc (suc k))) wkAuu A'u))
  YA = fstᵉ (rx (suc (suc (suc k))) wkPuu (P (suc (suc (suc k))) Δu A'u a'u))
  RW2A = fstᵉ (rx (suc (suc (suc k))) W2u Au)
  RJP = fstᵉ (rx (suc (suc (suc k))) JN1u (P (suc (suc (suc k))) Γu Au au))
  X = fstᵉ Xu
  Y = fstᵉ Yu
  X₀ = fstᵉ X
  Y₀ = fstᵉ Y
  tX = fstᵉ (coeT (suc (suc (suc k))) {Γ = DppN (suc (suc (suc k))) Δu A'u a'u} {rx (suc (suc (suc k))) wkPuu (rx (suc (suc (suc k))) wkAuu A'u)} {rx (suc (suc (suc k))) W2u Au} Xu (vz1N (suc (suc (suc k))) Δu A'u a'u))
  tY = fstᵉ (coeT (suc (suc (suc k))) {Γ = DppN (suc (suc (suc k))) Δu A'u a'u} {rx (suc (suc (suc k))) wkPuu (P (suc (suc (suc k))) Δu A'u a'u)} {rx (suc (suc (suc k))) JN1u (P (suc (suc (suc k))) Γu Au au)} Yu
                  (vz (suc (suc (suc k))) (ext (suc (suc (suc k))) Δu A'u) (P (suc (suc (suc k))) Δu A'u a'u)))

  -- The image's components are levelwise coercions, at any closure c′.
  dΦF : (c' : CS (suc k) Dpp₀ σ')
      → DCo (suc k) {Γ = Γ₀} {Δ₀} {A₀} {A'₀} {suc k} {σ'} {fst (fst (cmS (suc k) G₀ σ' c'))} {fst (fst c')}
            (snd (fst (cmS (suc k) G₀ σ' c'))) (snd (fst c'))
  dΦF c' =
    dco-∘ (suc k) {Γ = Γ₀} {Dpp₀} {Δ₀} {A₀} {fstᵉ RW2A} {A'₀} {suc k} {σ'} {fst (fst (cmS (suc k) G₀ σ' c'))} {c'} {s'}
          _ u q'
          (dco-φ (suc k) {Δ = Dpp₀} {Γ₀} (fstᵉ W2) A₀ σ' c' u)
          (dco-∘ (suc k) {Γ = Dpp₀} {Dpp₀} {Δ₀} {fstᵉ RW2A} {fstᵉ XA} {A'₀} {suc k} {σ'} {c'} {c'} {s'} u v q'
                 (dco-eq (suc k) {Γ = Dpp₀} {Dpp₀} {fstᵉ RW2A} {fstᵉ XA} {suc k} {σ'} {c'} {c'} v
                         (symᶠ (coeT-dsk (suc k) {Γ = Dpp₀} {fstᵉ XA} {fstᵉ RW2A} X₀ (fstᵉ vz1) σ' c'))
                         (dco-cvS (suc k) {Γ = Dpp₀} {fstᵉ XA} {fstᵉ RW2A} X₀ σ' c' v))
                 (dco-∘ (suc k) {Γ = Dpp₀} {ext (suc k) Δ₀ A'₀} {Δ₀} {fstᵉ XA} {fstᵉ RwA} {A'₀} {suc k} {σ'} {c'}
                                {s' , q'} {s'} v w q'
                        (dco-eqR (suc k) {Γ = Dpp₀} {ext (suc k) Δ₀ A'₀} {fstᵉ XA} {fstᵉ RwA} {suc k} {σ'} {c'} {s' , q'} v
                                 (symᶠ (tx-dsk (suc k) {Δ = Dpp₀} {ext (suc k) Δ₀ A'₀} wkP (fstᵉ RwA) vzA σ' c'))
                                 (dco-inv (suc k) {Γ = ext (suc k) Δ₀ A'₀} {Dpp₀} {fstᵉ RwA} {fstᵉ XA} {suc k} {σ'} {s' , q'} {c'}
                                          (φ (suc k) wkP (fstᵉ RwA) σ' c' v) v (dco-φ (suc k) {Δ = Dpp₀} {ext (suc k) Δ₀ A'₀} wkP (fstᵉ RwA) σ' c' v)))
                        (dco-inv (suc k) {Γ = Δ₀} {ext (suc k) Δ₀ A'₀} {A'₀} {fstᵉ RwA} {suc k} {σ'} {s'} {s' , q'} q' w
                                 (dco-eq (suc k) {Γ = Δ₀} {ext (suc k) Δ₀ A'₀} {A'₀} {fstᵉ RwA} {suc k} {σ'} {s'} {s' , q'} w
                                         (symᶠ (vz-dsk (suc k) Δ₀ A'₀ σ' s' q'))
                                         (dco-∘ (suc k) {Γ = Δ₀} {Δ₀} {ext (suc k) Δ₀ A'₀} {A'₀} {A'₀} {fstᵉ RwA} {suc k} {σ'} {s'} {s'}
                                                {s' , q'} _ (φ (suc k) wkA A'₀ σ' (s' , q') w) w
                                                (dco-coe (suc k) {Γ = Δ₀} {A'₀} (wk-S (suc k) Δ₀ A'₀ σ' s' q') (φ (suc k) wkA A'₀ σ' (s' , q') w))
                                                (dco-φ (suc k) {Δ = ext (suc k) Δ₀ A'₀} {Δ₀} wkA A'₀ σ' (s' , q') w))))))
    where
      s' = fst (fst c')
      q' = snd (fst c')
      u = dsk (suc k) Dpp₀ (fstᵉ RW2A) (fstᵉ tX) σ' c'
      v = dsk (suc k) Dpp₀ (fstᵉ XA) (fstᵉ vz1) σ' c'
      w = dsk (suc k) (ext (suc k) Δ₀ A'₀) (fstᵉ RwA) vzA σ' (s' , q')

  dΨF : (c' : CS (suc k) Dpp₀ σ')
      → DCo (suc k) {Γ = ext (suc k) Γ₀ A₀} {ext (suc k) Δ₀ A'₀} {P₀} {P'₀} {suc k} {σ'} {fst (cmS (suc k) G₀ σ' c')} {fst c'}
            (snd (cmS (suc k) G₀ σ' c')) (snd c')
  dΨF c' =
    dco-∘ (suc k) {Γ = ext (suc k) Γ₀ A₀} {Dpp₀} {ext (suc k) Δ₀ A'₀} {P₀} {fstᵉ RJP} {P'₀}
          {suc k} {σ'} {fst (cmS (suc k) G₀ σ' c')} {c'} {fst c'} _ u (snd c')
          (dco-φ (suc k) {Δ = Dpp₀} {ext (suc k) Γ₀ A₀} (fstᵉ JN1) P₀ σ' c' u)
          (dco-∘ (suc k) {Γ = Dpp₀} {Dpp₀} {ext (suc k) Δ₀ A'₀} {fstᵉ RJP} {fstᵉ YA} {P'₀}
                 {suc k} {σ'} {c'} {c'} {fst c'} u v (snd c')
                 (dco-eq (suc k) {Γ = Dpp₀} {Dpp₀} {fstᵉ RJP} {fstᵉ YA} {suc k} {σ'} {c'} {c'} v
                         (symᶠ (coeT-dsk (suc k) {Γ = Dpp₀} {fstᵉ YA} {fstᵉ RJP} Y₀ vzP σ' c'))
                         (dco-cvS (suc k) {Γ = Dpp₀} {fstᵉ YA} {fstᵉ RJP} Y₀ σ' c' v))
                 (dco-inv (suc k) {Γ = ext (suc k) Δ₀ A'₀} {Dpp₀} {P'₀} {fstᵉ YA} {suc k} {σ'} {fst c'} {c'} (snd c') v
                          (dco-eq (suc k) {Γ = ext (suc k) Δ₀ A'₀} {Dpp₀} {P'₀} {fstᵉ YA} {suc k} {σ'} {fst c'} {c'} v
                                  (symᶠ (vz-dsk (suc k) (ext (suc k) Δ₀ A'₀) P'₀ σ' (fst c') (snd c')))
                                  (dco-∘ (suc k) {Γ = ext (suc k) Δ₀ A'₀} {ext (suc k) Δ₀ A'₀} {Dpp₀} {P'₀} {P'₀} {fstᵉ YA} {suc k} {σ'}
                                         {fst c'} {fst c'} {c'} _ (φ (suc k) wkP P'₀ σ' c' v) v
                                         (dco-coe (suc k) {Γ = ext (suc k) Δ₀ A'₀} {P'₀} (wk-S (suc k) (ext (suc k) Δ₀ A'₀) P'₀ σ' (fst c') (snd c'))
                                                  (φ (suc k) wkP P'₀ σ' c' v))
                                         (dco-φ (suc k) {Δ = Dpp₀} {ext (suc k) Δ₀ A'₀} wkP P'₀ σ' c' v)))))
    where
      u = dsk (suc k) Dpp₀ (fstᵉ RJP) (fstᵉ tY) σ' c'
      v = dsk (suc k) Dpp₀ (fstᵉ YA) vzP σ' c'

  -- The image's labels are coercions.
  hyF : (c' : CS (suc k) Dpp₀ σ') (x' : LvlR.CL (sndᵉ Dpp) σ' c')
      → CoeOf (snd (fst (LvlM.mL (sndᵉ G) σ' c' x'))) (snd (fst x'))
  hyF c' x' =
    c-∘ (coeTc (suc k) {Γ = Dpp} {XA} {RW2A} X vz1 σ' c' x')
        (c-∘ (txc (suc k) wkPu RwA vzAu σ' c' x')
             (vzLs (suc k) (fstᵉ Δu) (fstᵉ A'u) σ' (fst c') (fst x')))
  hpF : (c' : CS (suc k) Dpp₀ σ') (x' : LvlR.CL (sndᵉ Dpp) σ' c')
      → CoeOf (snd (LvlM.mL (sndᵉ G) σ' c' x')) (snd x')
  hpF c' x' =
    c-∘ (coeTc (suc k) {Γ = Dpp} {YA} {RJP} Y vzPu σ' c' x')
        (vzLs (suc k) (fstᵉ (ext (suc (suc (suc k))) Δu A'u)) (fstᵉ (P (suc (suc (suc k))) Δu A'u a'u)) σ' c' x')

------------------------------------------------------------------------
-- SecRel's top labels at JN2N's image and Jt's bases as coercions of d₁'s
-- labels, in JLB's spelling, generically in k (for Conversions.Step18.dT, where
-- the closed-level forms cost 30 s and 5 GB).

module JLD (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw (suc (suc k)) d} (σ : CMap (suc (suc k)) Δ Γ) (A : DTw (suc (suc k)) Γ)
           (a : DSec (suc (suc k)) Γ A) (A' : DTw (suc (suc k)) Δ) (a' : DSec (suc (suc k)) Δ A')
           (eA : Cv (suc (suc k)) Δ A' (rx (suc (suc k)) σ A)) (ea : EaTy (suc (suc k)) σ A a A' a' eA)
           (X : XTy (suc (suc k)) σ A A' a') (Y : YTy (suc (suc k)) σ A a A' a' X)
           (C : DTw (suc (suc k)) (DppN (suc (suc k)) Γ A a)) (C' : DTw (suc (suc k)) (DppN (suc (suc k)) Δ A' a'))
           (eC : Cv (suc (suc k)) (DppN (suc (suc k)) Δ A' a') C' (rx (suc (suc k)) (JN2N (suc (suc k)) σ A a A' a' X Y) C))
           (d₁ : DSec (suc (suc k)) Γ (rx (suc (suc k)) (reflV (suc (suc k)) Γ A a) C))
           (d₁' : DSec (suc (suc k)) Δ (rx (suc (suc k)) (reflV (suc (suc k)) Δ A' a') C'))
           (ih : Teq (suc k) {Γ = fstᵉ (DppN (suc (suc k)) Δ A' a')}
               {fstᵉ (rx (suc (suc k)) (JN2N (suc (suc k)) σ A a A' a' X Y) C)}
               (fstᵉ (coeT (suc (suc k)) {Γ = DppN (suc (suc k)) Δ A' a'} {C'} {rx (suc (suc k)) (JN2N (suc (suc k)) σ A a A' a' X Y) C}
                           eC (Jt (suc (suc k)) Δ A' a' C' d₁')))
               (fstᵉ (tx (suc (suc k)) (JN2N (suc (suc k)) σ A a A' a' X Y) C (Jt (suc (suc k)) Γ A a C d₁))))
           (hd : SecRel (suc (suc k)) σ (rx (suc (suc k)) (reflV (suc (suc k)) Γ A a) C) (rx (suc (suc k)) (reflV (suc (suc k)) Δ A' a') C') d₁ d₁')
           (σ' : Thᵉ (suc (suc k)) (suc d)) (c : CS (suc k) (fstᵉ (DppN (suc (suc k)) Δ A' a')) σ')
           (x : LvlR.CL (sndᵉ (DppN (suc (suc k)) Δ A' a')) σ' c) where
  open JLB k {d} {Δ} {Γ} σ A a A' a' eA ea X Y C C' eC d₁ d₁' ih hd σ' c x

  hdS : CoeOf (sndᵉ d₁ σ' sΓ γ*) (sndᵉ d₁' σ' s₀ γ)
  hdS = sndᵉ hd σ' s₀ γ
  hb : CoeOf b₀Γ (sndᵉ d₁ σ' sΓ γ*)
  hb = c-co _ _
  hb' : CoeOf b₀' (sndᵉ d₁' σ' s₀ γ)
  hb' = c-co _ _
