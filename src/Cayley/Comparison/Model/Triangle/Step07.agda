{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- At the triangle, the label of a composite term is the ternary relation's
-- composition, given the hypothesis of Step01.
--
-- FL₁ and FL₂ are the agreement at an edge and at the triangle
-- (Triangle.Statement).
--
--   bd, dskVR   a term's boundary at a triangle closure (dsk of its
--               lower part), and its values related to the term's
--               semantic labels (FL₁ at the edges: the vertex values are
--               the vertex labels on the nose, the edge values coercions
--               of the edge labels along dres-dsk);
--   hv₁, …, he₁₃
--               the letters of a hom-boundary, moved by φ (the hom type
--               is H₃ reindexed along ⟨b , c⟩), related as the
--               boundary's values are (Sub's mVR at H₃: pcm…, φL-c);
--   ObT.VA, oT≅
--               the object data of a at the triangle (the O-boundary of
--               the mapped closure, and its triangle label) related to
--               a's semantic data: FL₂ of the map into 𝕆 (mCR, s2) split
--               by Split over FL₂ of O (an argument, proved in
--               Triangle.Step14);
--   fl·2        the triangle field: CompLab2's ct, then compTC.
------------------------------------------------------------------------

module Cayley.Comparison.Model.Triangle.Step07 where

open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
open import Agda.Builtin.Unit
open import Cayley.Comparison.DependentSide.Tower using (zero ; _≡ᶠ_ ; reflᶠ ; apᶠ ; coeᶠ ; Thᵉ)
open import Cayley.Comparison.Model.OuterSigma using (fstᵉ)
open import Cayley.Comparison.Model.Contexts using (CTw ; DTw ; CS ; DSk)
open import Cayley.Comparison.Model.Terms using (dsk)
open import Cayley.Comparison.Model.Reindexing using (module RxStep ; rx ; φ ; φ-nat)
open import Cayley.Comparison.Model.SectionMaps using (pr)
open import Cayley.Comparison.Model.Nerve.Base using (module NvIx)
open NvIx
open import Cayley.Comparison.Model.Nerve.Coercions using (TlmTy)
open import Cayley.Comparison.Naturality.Triangles.Generic using (Tri)
open import Cayley.Comparison.Model.Triangle.Generic
open import Cayley.Comparison.Model.Triangle.Model using (v0 ; v1 ; v2 ; σ₂)
open import Cayley.Comparison.Model.Triangle.Statement
open import Cayley.Comparison.Model.Triangle.Step06
open import Cayley.Comparison.Model.Triangle.Step01

module FL2CmpT {Ob₁ Ob₂ Ob₃ : Set} (ι₁ : Ob₁ → Ob₂) (ι₂ : Ob₂ → Ob₃)
          (H₁ : Ob₁ → Ob₁ → Set) (H₂ : Ob₂ → Ob₂ → Set) (H₃ : Ob₃ → Ob₃ → Set)
          (μ₁ : (a b c : Ob₁) → H₁ b c → H₁ a b → H₁ a c) (μ₂ : (a b c : Ob₂) → H₂ b c → H₂ a b → H₂ a c)
          (μ₃ : (a b c : Ob₃) → H₃ b c → H₃ a b → H₃ a c)
          (S₁ : (a b : Ob₁) → H₁ a b → H₂ (ι₁ a) (ι₁ b) → Set)
          (Sm₁ : (a b c : Ob₁) {g' : H₁ b c} {g : H₂ (ι₁ b) (ι₁ c)} {f' : H₁ a b} {f : H₂ (ι₁ a) (ι₁ b)}
               → S₁ b c g' g → S₁ a b f' f → S₁ a c (μ₁ a b c g' f') (μ₂ (ι₁ a) (ι₁ b) (ι₁ c) g f))
          (S₂ : (a b : Ob₂) → H₂ a b → H₃ (ι₂ a) (ι₂ b) → Set)
          (Sm₂ : (a b c : Ob₂) {g' : H₂ b c} {g : H₃ (ι₂ b) (ι₂ c)} {f' : H₂ a b} {f : H₃ (ι₂ a) (ι₂ b)}
               → S₂ b c g' g → S₂ a b f' f → S₂ a c (μ₂ a b c g' f') (μ₃ (ι₂ a) (ι₂ b) (ι₂ c) g f))
          (S₁₃ : (a b : Ob₁) → H₁ a b → H₃ (ι₂ (ι₁ a)) (ι₂ (ι₁ b)) → Set)
          (Sm₁₃ : (a b c : Ob₁) {g' : H₁ b c} {g : H₃ (ι₂ (ι₁ b)) (ι₂ (ι₁ c))} {f' : H₁ a b} {f : H₃ (ι₂ (ι₁ a)) (ι₂ (ι₁ b))}
                → S₁₃ b c g' g → S₁₃ a b f' f → S₁₃ a c (μ₁ a b c g' f') (μ₃ (ι₂ (ι₁ a)) (ι₂ (ι₁ b)) (ι₂ (ι₁ c)) g f))
          (Tl : (a b : Ob₁) → Tri (S₁ a b) (S₂ (ι₁ a) (ι₁ b)) (S₁₃ a b))
          (Tlm : TlmTy ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl) where

  open FL2 ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm
  open FL2S1 ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm using (mCR)
  open FL2Cmp ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm

  ----------------------------------------------------------------------
  -- A term's boundary at a triangle closure.

  bd : {Γ : Cx} {A : TyS Γ} (t : TmS Γ A) (s : C2s Γ) → D2 A s
  bd {Γ} {A} t s = dsk ₑ2 (fstᵉ (cM Γ)) (fstᵉ (tM A)) (fstᵉ (mM t)) σ₂ s

  dskVR : {Γ : Cx} {A : TyS Γ} {t : TmS Γ A} → FLTm t → (s : C2s Γ)
          {γ₁ : c₁ Γ} {γ₂ : c₂ Γ} {γ₃ : c₃ Γ} {γ₁₂ : c₁₂ Γ γ₁ γ₂} {γ₂₃ : c₂₃ Γ γ₂ γ₃} {γ₁₃ : c₁₃ Γ γ₁ γ₃}
        → CR Γ s γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃
        → VR A s (bd t s) (m₁ t γ₁) (m₂ t γ₂) (m₃ t γ₃) (m₁₂ t γ₁ γ₂ γ₁₂) (m₂₃ t γ₂ γ₃ γ₂₃) (m₁₃ t γ₁ γ₃ γ₁₃)
  dskVR {Γ} {A} {t} Ft s {γ₁} {γ₂} {γ₃} {γ₁₂} {γ₂₃} {γ₁₃} R =
    vr (E01.m0₁ (m01 Ft) (vl Γ s v0) γ₁ (r₁ R)) (E01.m0₂ (m01 Ft) (vl Γ s v1) γ₂ (r₂ R)) (E12.m0₂ (m12 Ft) (vl Γ s v2) γ₃ (r₃ R))
       (≅tr (≅sym (coe≅ _ _)) (E01.m1 (m01 Ft) (rs Γ s e01) (el Γ s e01) γ₁₂ (ρ01₁ {Γ} {s} (r₁ R)) (ρ01₂ {Γ} {s} (r₂ R)) (r₁₂ R)))
       (≅tr (≅sym (coe≅ _ _)) (E12.m1 (m12 Ft) (rs Γ s e12) (el Γ s e12) γ₂₃ (ρ12₁ {Γ} {s} (r₂ R)) (ρ12₂ {Γ} {s} (r₃ R)) (r₂₃ R)))
       (≅tr (≅sym (coe≅ _ _)) (E02.m1 (m02 Ft) (rs Γ s e02) (el Γ s e02) γ₁₃ (ρ02₁ {Γ} {s} (r₁ R)) (ρ02₂ {Γ} {s} (r₃ R)) (r₁₃ R)))

  ----------------------------------------------------------------------
  -- The letters of a hom-boundary, moved by φ.

  module _ {G₁ : CTw ₑ1 ₑ2} (A₁ : DTw ₑ1 G₁) {c c' : CS ₑ1 G₁ σ₂} where
    private
      F : CS ₑ1 G₁ σ₂ → Set
      F = DSk ₑ1 G₁ A₁ σ₂
    pcm₀ : (p : c ≡ᶠ c') (X : F c) → fst (snd (coeᶠ (apᶠ F p) X)) ≅ᶠ fst (snd X)
    pcm₀ reflᶠ X = ≅refl
    pcm₁ : (p : c ≡ᶠ c') (X : F c) → fst (snd (snd (coeᶠ (apᶠ F p) X))) ≅ᶠ fst (snd (snd X))
    pcm₁ reflᶠ X = ≅refl
    pcm₂ : (p : c ≡ᶠ c') (X : F c) → fst (snd (snd (snd (coeᶠ (apᶠ F p) X)))) ≅ᶠ fst (snd (snd (snd X)))
    pcm₂ reflᶠ X = ≅refl

  module _ {Γ : Cx} (b c : ObjS Γ) (s : C2s Γ) (q : D2 (homˢ b c) s) where
    private
      cv : (v : Thᵉ ₑ1 ₑ3) (z : _) {B : Set} {w : B} → z ≅ᶠ w
         → RxStep.φL zero (rx zero) (φ zero) (φ-nat zero) (fstᵉ (fstᵉ (pr ₑ3 (oM b) (oM c)))) (fstᵉ (fstᵉ H₃w)) σ₂ (dk Γ s) tt v z ≅ᶠ w
      cv v z r = ≅tr (≅sym (co≅ (RxStep.φL-c zero (rx zero) (φ zero) (φ-nat zero) (fstᵉ (fstᵉ (pr ₑ3 (oM b) (oM c)))) (fstᵉ (fstᵉ H₃w))
                                                σ₂ (dk Γ s) tt v z))) r
      ce : (e : Thᵉ ₑ2 ₑ3) (z : _) {B : Set} {w : B} → z ≅ᶠ w
         → RxStep.φL ₑ1 (rx ₑ1) (φ ₑ1) (φ-nat ₑ1) (fstᵉ (pr ₑ3 (oM b) (oM c))) (fstᵉ H₃w) σ₂ s (fst q) e z ≅ᶠ w
      ce e z r = ≅tr (≅sym (co≅ (RxStep.φL-c ₑ1 (rx ₑ1) (φ ₑ1) (φ-nat ₑ1) (fstᵉ (pr ₑ3 (oM b) (oM c))) (fstᵉ H₃w)
                                             σ₂ s (fst q) e z))) r

    hv₁ : {B : Set} {w : B} → vv0 {A = homˢ b c} q ≅ᶠ w → fst (snd (fst (φ ₑ2 (fstᵉ (pr ₑ3 (oM b) (oM c))) (fstᵉ H₃w) σ₂ s q))) ≅ᶠ w
    hv₁ r = ≅tr (pcm₀ (fstᵉ (fstᵉ H₃w)) _ _) (cv v0 _ r)
    hv₂ : {B : Set} {w : B} → vv1 {A = homˢ b c} q ≅ᶠ w → fst (snd (snd (fst (φ ₑ2 (fstᵉ (pr ₑ3 (oM b) (oM c))) (fstᵉ H₃w) σ₂ s q)))) ≅ᶠ w
    hv₂ r = ≅tr (pcm₁ (fstᵉ (fstᵉ H₃w)) _ _) (cv v1 _ r)
    hv₃ : {B : Set} {w : B} → vv2 {A = homˢ b c} q ≅ᶠ w → fst (snd (snd (snd (fst (φ ₑ2 (fstᵉ (pr ₑ3 (oM b) (oM c))) (fstᵉ H₃w) σ₂ s q))))) ≅ᶠ w
    hv₃ r = ≅tr (pcm₂ (fstᵉ (fstᵉ H₃w)) _ _) (cv v2 _ r)
    he₁₂ : {B : Set} {w : B} → ev01 {A = homˢ b c} q ≅ᶠ w → fst (fst (snd (φ ₑ2 (fstᵉ (pr ₑ3 (oM b) (oM c))) (fstᵉ H₃w) σ₂ s q))) ≅ᶠ w
    he₁₂ r = ce e01 _ r
    he₂₃ : {B : Set} {w : B} → ev12 {A = homˢ b c} q ≅ᶠ w → fst (fst (snd (snd (φ ₑ2 (fstᵉ (pr ₑ3 (oM b) (oM c))) (fstᵉ H₃w) σ₂ s q)))) ≅ᶠ w
    he₂₃ r = ce e12 _ r
    he₁₃ : {B : Set} {w : B} → ev02 {A = homˢ b c} q ≅ᶠ w → fst (snd (fst (snd (φ ₑ2 (fstᵉ (pr ₑ3 (oM b) (oM c))) (fstᵉ H₃w) σ₂ s q)))) ≅ᶠ w
    he₁₃ r = ce e02 _ r

  ----------------------------------------------------------------------
  -- The object data at the triangle, from FL₂ of the map into 𝕆 split
  -- over FL₂ of O.

  module ObT (TO : FLT Oˢ) {Γ : Cx} (a : ObjS Γ) (Fa : FLO a) (s : C2s Γ) (x : C2x Γ s)
             {γ₁ : c₁ Γ} {γ₂ : c₂ Γ} {γ₃ : c₃ Γ} {γ₁₂ : c₁₂ Γ γ₁ γ₂} {γ₂₃ : c₂₃ Γ γ₂ γ₃} {γ₁₃ : c₁₃ Γ γ₁ γ₃}
             (γᵀ : cT Γ γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃) (R : CR Γ s γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃) (rx : x ≅ᶠ γᵀ) where
    private
      module S = Split {εˢ} {Oˢ} flε TO {fst (Sm2s (toSub a) s)} {snd (Sm2s (toSub a) s)} (mCR {σ = toSub a} Fa s R)

    VA : VR Oˢ (fst (Sm2s (toSub a) s)) (snd (Sm2s (toSub a) s)) (o₁ a γ₁) (o₂ a γ₂) (o₃ a γ₃)
            (o₁₂ a γ₁ γ₂ γ₁₂) (o₂₃ a γ₂ γ₃ γ₂₃) (o₁₃ a γ₁ γ₃ γ₁₃)
    VA = S.VA

    oT≅ : snd (Sm2 (toSub a) s x) ≅ᶠ oT a γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃ γᵀ
    oT≅ = ≅snd (c2 flε (fst (Sm2s (toSub a) s)) S.RΓ)
               (λ x' γ' r' → t2 TO (fst (Sm2s (toSub a) s)) x' (snd (Sm2s (toSub a) s)) γ' S.RΓ r' S.VA)
               (s2 Fa s x γᵀ R rx)

  ----------------------------------------------------------------------
  -- The triangle field of the · clause.

  module _ (comp : M.CompTy) (CL : CompLab2 comp) (TO : FLT Oˢ) where

    fl·2 : {Γ : Cx} {a b c : ObjS Γ} {s : TmS Γ (homˢ b c)} {t : TmS Γ (homˢ a b)}
         → FLO a → FLO b → FLO c → FLTm s → FLTm t
         → (s₀ : C2s Γ) (x : C2x Γ s₀)
           {γ₁ : c₁ Γ} {γ₂ : c₂ Γ} {γ₃ : c₃ Γ} {γ₁₂ : c₁₂ Γ γ₁ γ₂} {γ₂₃ : c₂₃ Γ γ₂ γ₃} {γ₁₃ : c₁₃ Γ γ₁ γ₃}
           (γᵀ : cT Γ γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃)
         → CR Γ s₀ γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃ → x ≅ᶠ γᵀ
         → Tm2 (compˢ comp a b c s t) s₀ x ≅ᶠ mT (compˢ comp a b c s t) γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃ γᵀ
    fl·2 {Γ} {a} {b} {c} {s} {t} Fa Fb Fc Fs Ft s₀ x γᵀ R rx =
      ≅tr (ct CL a b c s t s₀ x)
          (compTC (≅≡ (u₁ Oa.VA)) (≅≡ (u₁ Ob.VA)) (≅≡ (u₁ Oc.VA)) (≅≡ (u₂ Oa.VA)) (≅≡ (u₂ Ob.VA)) (≅≡ (u₂ Oc.VA))
                  (≅≡ (u₃ Oa.VA)) (≅≡ (u₃ Ob.VA)) (≅≡ (u₃ Oc.VA))
                  (u₁₂ Oa.VA) (u₂₃ Oa.VA) (u₁₃ Oa.VA) Oa.oT≅
                  (u₁₂ Ob.VA) (u₂₃ Ob.VA) (u₁₃ Ob.VA) Ob.oT≅
                  (u₁₂ Oc.VA) (u₂₃ Oc.VA) (u₁₃ Oc.VA) Oc.oT≅
                  (hv₁ b c s₀ (bd s s₀) (u₁ Vs)) (hv₂ b c s₀ (bd s s₀) (u₂ Vs)) (hv₃ b c s₀ (bd s s₀) (u₃ Vs))
                  (hv₁ a b s₀ (bd t s₀) (u₁ Vt)) (hv₂ a b s₀ (bd t s₀) (u₂ Vt)) (hv₃ a b s₀ (bd t s₀) (u₃ Vt))
                  (he₁₂ b c s₀ (bd s s₀) (u₁₂ Vs)) (he₂₃ b c s₀ (bd s s₀) (u₂₃ Vs)) (he₁₃ b c s₀ (bd s s₀) (u₁₃ Vs))
                  (he₁₂ a b s₀ (bd t s₀) (u₁₂ Vt)) (he₂₃ a b s₀ (bd t s₀) (u₂₃ Vt)) (he₁₃ a b s₀ (bd t s₀) (u₁₃ Vt))
                  (m2 Fs s₀ x γᵀ R rx) (m2 Ft s₀ x γᵀ R rx))
      where
        module Oa = ObT TO a Fa s₀ x γᵀ R rx
        module Ob = ObT TO b Fb s₀ x γᵀ R rx
        module Oc = ObT TO c Fc s₀ x γᵀ R rx
        Vs = dskVR {Γ} {homˢ b c} {s} Fs s₀ R
        Vt = dskVR {Γ} {homˢ a b} {t} Ft s₀ R
