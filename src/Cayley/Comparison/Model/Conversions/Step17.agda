{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- For the J rule at a triangle, along a morphism of based path spaces, the
-- data at the vertices and at the edges are related.
--
-- Conversions.Step18 relates the triangle itself and concludes.
--
-- At level 2 Jt's label is the opaque Model.JTriangles.T2.L1.At.B.Jlab2, a
-- coercion of NatTri's JT (Jlab2-c).  JL2A instantiates At on both sides
-- (TΔ, TΓ) and gives, with the helpers of Conversions.Step16:
--   the vertex and edge points and relations (Hat at the faces along
--   RxStep.pp and mL-lab, HE2, rV-c), the vertex motives (HAt zero along
--   mL-lab and mS-dec), the edge motives (eC at the face and CLcongΣ, under
--   the restriction data, with JN2N's image at the face from JLF zero),
--   and the vertex and edge bases (SecRel at the faces, capd, capd2).
-- On the Γ side At is instantiated at JN2N's image read off an opaque
-- package pk (with ePk : (q* , r* , y* , p*) ≡ᶠ pk): comparing At's
-- projections of the image with JLB's own spelling would normalise its
-- edge components at a closed level (more than 20 GB).  tr4 and capd4
-- carry facts along ePk, with the components bound by the motive.
------------------------------------------------------------------------

module Cayley.Comparison.Model.Conversions.Step17 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; _≡ᶠ_ ; reflᶠ ; symᶠ ; apᶠ ; Thᵉ ; _⊙ᵉ_)
open import Cayley.Comparison.Model.OuterTransport using (_∙ᶠ_)
open import Cayley.Comparison.Model.OuterSigma using (ttᵉ ; _,ᵉ_ ; fstᵉ ; sndᵉ)
open import Cayley.Comparison.Model.Contexts
open import Cayley.Comparison.Model.Terms using (ext ; DSec)
open import Cayley.Comparison.Model.Reindexing using (CoeOf ; cmk ; c-co ; c-∘ ; c-inv ; LvlM ; CMap ; cmS ; rx ; φ ; φ-nat ; module RxStep)
open import Cayley.Comparison.Model.Substitution using (tx)
open import Cayley.Comparison.Model.BasedPaths using (P ; Plab)
open import Cayley.Comparison.Model.Reflexivity using (reflV)
open import Cayley.Comparison.Model.JPieces using (rV)
open import Cayley.Comparison.Model.J using (Jt ; b₀)
open import Cayley.Comparison.Model.JTriangles using (module T2 ; e01 ; e12 ; e02 ; v₀ ; v₁ ; v₂ ; w₀ ; w₁)
open import Cayley.Comparison.Model.Conversions.Base using (Cv ; cvS ; coeT)
open import Cayley.Comparison.Model.Conversions.Relations using (Teq)
open import Cayley.Comparison.Model.Conversions.Step08
open import Cayley.Comparison.Model.Conversions.Step09
open import Cayley.Comparison.Model.Conversions.Step12
open import Cayley.Comparison.Model.Conversions.Step13
open import Cayley.Comparison.Model.Conversions.Step14
open import Cayley.Comparison.Model.Conversions.Step10 using (two)
open import Cayley.Comparison.Model.Conversions.Step11 using (ERel)
open import Cayley.Comparison.Model.Conversions.Step15
open import Cayley.Comparison.Model.Conversions.Step16

------------------------------------------------------------------------
-- Transport and congruence along a path of 4-component Σ-packages,
-- with the components bound by the motive (so that the start of the path
-- is matched syntactically, never by reduction).

tr4 : {A : Set} {B : A → Set} {C : (x : A) → B x → Set} {D : (x : A) (y : B x) → C x y → Set}
      (M : (x : A) (y : B x) (z : C x y) → D x y z → SSet₁) {a : A} {b : B a} {c : C a b} {d : D a b c}
      {w : Σ A (λ x → Σ (B x) (λ y → Σ (C x y) (D x y)))}
    → _≡ᶠ_ {A = Σ A (λ x → Σ (B x) (λ y → Σ (C x y) (D x y)))} (a , (b , (c , d))) w
    → M a b c d → M (fst w) (fst (snd w)) (fst (snd (snd w))) (snd (snd (snd w)))
tr4 M reflᶠ m = m

capd4 : {A : Set} {B : A → Set} {C : (x : A) → B x → Set} {D : (x : A) (y : B x) → C x y → Set}
        {E : (x : A) (y : B x) (z : C x y) → D x y z → Set}
        (f : (x : A) (y : B x) (z : C x y) (w : D x y z) → E x y z w) {a : A} {b : B a} {c : C a b} {d : D a b c}
        {w : Σ A (λ x → Σ (B x) (λ y → Σ (C x y) (D x y)))}
      → _≡ᶠ_ {A = Σ A (λ x → Σ (B x) (λ y → Σ (C x y) (D x y)))} (a , (b , (c , d))) w
      → CoeOf (f a b c d) (f (fst w) (fst (snd w)) (fst (snd (snd w))) (snd (snd (snd w))))
capd4 f reflᶠ = cmk reflᶠ reflᶠ

module JL2A {d : ℕᵉ} {Δ Γ : CTw (suc (suc (suc zero))) d} (σ : CMap (suc (suc (suc zero))) Δ Γ) (A : DTw (suc (suc (suc zero))) Γ)
         (a : DSec (suc (suc (suc zero))) Γ A) (A' : DTw (suc (suc (suc zero))) Δ) (a' : DSec (suc (suc (suc zero))) Δ A')
         (eA : Cv (suc (suc (suc zero))) Δ A' (rx (suc (suc (suc zero))) σ A)) (ea : EaTy (suc (suc (suc zero))) σ A a A' a' eA)
         (X : XTy (suc (suc (suc zero))) σ A A' a') (Y : YTy (suc (suc (suc zero))) σ A a A' a' X)
         (C : DTw (suc (suc (suc zero))) (DppN (suc (suc (suc zero))) Γ A a)) (C' : DTw (suc (suc (suc zero))) (DppN (suc (suc (suc zero))) Δ A' a'))
         (eC : Cv (suc (suc (suc zero))) (DppN (suc (suc (suc zero))) Δ A' a') C' (rx (suc (suc (suc zero))) (JN2N (suc (suc (suc zero))) σ A a A' a' X Y) C))
         (d₁ : DSec (suc (suc (suc zero))) Γ (rx (suc (suc (suc zero))) (reflV (suc (suc (suc zero))) Γ A a) C))
         (d₁' : DSec (suc (suc (suc zero))) Δ (rx (suc (suc (suc zero))) (reflV (suc (suc (suc zero))) Δ A' a') C'))
         (ih : Teq (suc (suc zero)) {Γ = fstᵉ (DppN (suc (suc (suc zero))) Δ A' a')}
             {fstᵉ (rx (suc (suc (suc zero))) (JN2N (suc (suc (suc zero))) σ A a A' a' X Y) C)}
             (fstᵉ (coeT (suc (suc (suc zero))) {Γ = DppN (suc (suc (suc zero))) Δ A' a'} {C'} {rx (suc (suc (suc zero))) (JN2N (suc (suc (suc zero))) σ A a A' a' X Y) C}
                         eC (Jt (suc (suc (suc zero))) Δ A' a' C' d₁')))
             (fstᵉ (tx (suc (suc (suc zero))) (JN2N (suc (suc (suc zero))) σ A a A' a' X Y) C (Jt (suc (suc (suc zero))) Γ A a C d₁))))
         (hd : SecRel (suc (suc (suc zero))) σ (rx (suc (suc (suc zero))) (reflV (suc (suc (suc zero))) Γ A a) C) (rx (suc (suc (suc zero))) (reflV (suc (suc (suc zero))) Δ A' a') C') d₁ d₁')
         (σ' : Thᵉ (suc (suc (suc zero))) (suc d)) (c : CS (suc (suc zero)) (fstᵉ (DppN (suc (suc (suc zero))) Δ A' a')) σ')
         (x : LvlR.CL (sndᵉ (DppN (suc (suc (suc zero))) Δ A' a')) σ' c) where
  open JLB (suc zero) {d} {Δ} {Γ} σ A a A' a' eA ea X Y C C' eC d₁ d₁' ih hd σ' c x

  module Yσ = RxStep (suc zero) (rx (suc zero)) (φ (suc zero)) (φ-nat (suc zero)) σ₀ A₀

  Δ₁ = fstᵉ Δ₀
  Γ₁ = fstᵉ Γ₀
  σ₁ = fstᵉ σ₀
  A₁ = fstᵉ A₀
  a₁ = fstᵉ a₀
  A'₁ = fstᵉ A'₀
  a'₁ = fstᵉ a'₀
  C₁ = fstᵉ C₀
  C'₁ = fstᵉ C'₀
  G₁ = fstᵉ G₀
  Dpp₁ = fstᵉ Dpp₀
  DppΓ = DppN (suc (suc (suc zero))) Γ A a
  DppΓ₀ = fstᵉ DppΓ
  DppΓ₁ = fstᵉ DppΓ₀
  s₁Δ = LvlR.dec (sndᵉ Δ₀) σ' s₀
  s₁Γ = LvlR.dec (sndᵉ Γ₀) σ' sΓ

  b0Δ = b₀ zero Δ₁ A'₁ a'₁ C'₁ (fstᵉ (fstᵉ d₁'))
  b1Δ = b₀ (suc zero) Δ₀ A'₀ a'₀ C'₀ (fstᵉ d₁')
  b0Γ = b₀ zero Γ₁ A₁ a₁ C₁ (fstᵉ (fstᵉ d₁))
  b1Γ = b₀ (suc zero) Γ₀ A₀ a₀ C₀ (fstᵉ d₁)
  module TΔ = T2.L1.At Δ A' a' C' b0Δ b1Δ σ' c x
  -- JN2N's image of the closure (q*, r*) and label (y*, p*) behind one
  -- opaque name pk, with ePk : (q* , r* , y* , p*) ≡ᶠ pk.  At is instantiated
  -- at the closure (sΓ , q , r) and label (γ* , y , p) read off pk: any
  -- comparison of At's projections of the image with JLB's would otherwise
  -- whnf the image's edge components at a closed level (20 GB).  The JLB
  -- facts about the image reach pk by tr4 along ePk (Conversions.Step18).
  PkT : Set
  PkT = Σ (DSk (suc (suc zero)) Γ₀ A₀ σ' sΓ) (λ q₁ → Σ (DSk (suc (suc zero)) (ext (suc (suc zero)) Γ₀ A₀) P₀ σ' (sΓ , q₁))
          (λ r₁ → Σ (sndᵉ A σ' sΓ γ* q₁) (λ y₁ → Plab (suc (suc zero)) Γ A a σ' (sΓ , q₁) (γ* , y₁) r₁)))
  opaque
    pk : PkT
    pk = q* , (r* , (snd (fst (LvlM.mL (sndᵉ G) σ' c x)) , snd (LvlM.mL (sndᵉ G) σ' c x)))
  opaque
    unfolding pk
    ePk : _≡ᶠ_ {A = PkT} (q* , (r* , (snd (fst (LvlM.mL (sndᵉ G) σ' c x)) , snd (LvlM.mL (sndᵉ G) σ' c x)))) pk
    ePk = reflᶠ
  cO : CS (suc (suc zero)) (fstᵉ (DppN (suc (suc (suc zero))) Γ A a)) σ'
  cO = (sΓ , fst pk) , fst (snd pk)
  xO : LvlR.CL (sndᵉ (DppN (suc (suc (suc zero))) Γ A a)) σ' cO
  xO = (γ* , fst (snd (snd pk))) , snd (snd (snd pk))
  module TΓ = T2.L1.At Γ A a C b0Γ b1Γ σ' cO xO
  module BΔ = TΔ.B b₀'
  module BΓ = TΓ.B b₀Γ
  AvΔ = A'₁
  AvΓ = A₁
  CvΔ = C'₁
  CvΓ = C₁

  ------------------------------------------------------------------
  -- Vertices.

  γvΔ γvΓ : (v : Thᵉ (suc zero) (suc (suc (suc zero)))) → _
  γvΔ v = LvlR.lab (sndᵉ Δ₁) σ' s₁Δ v
  γvΓ v = LvlR.lab (sndᵉ Γ₁) σ' s₁Γ v

  -- σ's vertex labels at the faces (mL-lab, then mS-dec).
  eγv : (v : Thᵉ (suc zero) (suc (suc (suc zero)))) → LvlM.mL (sndᵉ σ₁) (σ' ⊙ᵉ v) tt (γvΔ v) ≡ᶠ γvΓ v
  eγv v = LvlM.mL-lab (sndᵉ σ₁) σ' s₁Δ v reflᶠ ∙ᶠ apᶠ (λ t → LvlR.lab (sndᵉ Γ₁) σ' t v) (symᶠ (LvlM.mS-dec (sndᵉ σ₀) σ' s₀))

  hCv : (v : Thᵉ (suc zero) (suc (suc (suc zero))))
        (z' : sndᵉ A'₁ (σ' ⊙ᵉ v) tt (γvΔ v) tt) (p' : sndᵉ a'₁ (σ' ⊙ᵉ v) tt (γvΔ v) ≡ z')
        (z : sndᵉ A₁ (σ' ⊙ᵉ v) tt (γvΓ v) tt) (p : sndᵉ a₁ (σ' ⊙ᵉ v) tt (γvΓ v) ≡ z)
      → CoeOf z z' → CoeOf p p'
      → sndᵉ C'₁ (σ' ⊙ᵉ v) tt ((γvΔ v , z') , p') tt ≡ᶠ sndᵉ C₁ (σ' ⊙ᵉ v) tt ((γvΓ v , z) , p) tt
  hCv v z' p' z p hz hp =
    HAt zero {Δ = Dpp₁} {DppΓ₁} G₁ C₁ C'₁ (fstᵉ (fstᵉ eC)) (σ' ⊙ᵉ v) tt ((γvΔ v , z') , p') {tt} reflᶠ {(γvΓ v , z) , p}
        (pair≡ (pair≡ (eγv v) (c-∘ hz (c-inv (hyL0 {d} {Δ₁} {Γ₁} σ₁ A₁ A'₁ a'₁ (fstᵉ X₀) (σ' ⊙ᵉ v) ((γvΔ v , z') , p')))))
               (c-∘ hp (c-inv (hpL0 {d} {Δ₁} {Γ₁} σ₁ A₁ A'₁ a'₁ (fstᵉ X₀) a₁ (fstᵉ Y₀) (σ' ⊙ᵉ v) ((γvΔ v , z') , p')))))
        tt tt ttᵉ

  dmv : (v : Thᵉ (suc zero) (suc (suc (suc zero)))) → CoeOf (TΔ.Dm (σ' ⊙ᵉ v) (γvΔ v)) (TΓ.Dm (σ' ⊙ᵉ v) (γvΓ v))
  dmv v = c-∘ (c-inv (sndᵉ (fstᵉ (fstᵉ hd)) (σ' ⊙ᵉ v) tt (γvΔ v))) (capd (sndᵉ (fstᵉ (fstᵉ d₁)) (σ' ⊙ᵉ v) tt) (eγv v))

  ------------------------------------------------------------------
  -- Edge e01.

  module F01 = JLF zero {d} {Δ} {Γ} σ A a A' a' X Y (σ' ⊙ᵉ e01)

  rVΔ01₀ = rV TΔ.CLf (sndᵉ AvΔ) TΔ.aff (sndᵉ CvΔ) TΔ.Dm (TΔ.E01.RDat w₀)
  rVΔ01₁ = rV TΔ.CLf (sndᵉ AvΔ) TΔ.aff (sndᵉ CvΔ) TΔ.Dm (TΔ.E01.RDat w₁)
  rVΓ01₀ = rV TΓ.CLf (sndᵉ AvΓ) TΓ.aff (sndᵉ CvΓ) TΓ.Dm (TΓ.E01.RDat w₀)
  rVΓ01₁ = rV TΓ.CLf (sndᵉ AvΓ) TΓ.aff (sndᵉ CvΓ) TΓ.Dm (TΓ.E01.RDat w₁)
  cV01₀ : {z' : TΔ.Vv v₀} {z : TΓ.Vv v₀} → CoeOf z z' → CoeOf (rVΓ01₀ z) (rVΔ01₀ z')
  cV01₀ {z'} {z} h = c-∘ (rV-c TΓ.CLf (sndᵉ AvΓ) TΓ.aff (sndᵉ CvΓ) TΓ.Dm (TΓ.E01.RDat w₀) z)
                        (c-∘ h (c-inv (rV-c TΔ.CLf (sndᵉ AvΔ) TΔ.aff (sndᵉ CvΔ) TΔ.Dm (TΔ.E01.RDat w₀) z')))
  cV01₁ : {z' : TΔ.Vv v₁} {z : TΓ.Vv v₁} → CoeOf z z' → CoeOf (rVΓ01₁ z) (rVΔ01₁ z')
  cV01₁ {z'} {z} h = c-∘ (rV-c TΓ.CLf (sndᵉ AvΓ) TΓ.aff (sndᵉ CvΓ) TΓ.Dm (TΓ.E01.RDat w₁) z)
                        (c-∘ h (c-inv (rV-c TΔ.CLf (sndᵉ AvΔ) TΔ.aff (sndᵉ CvΔ) TΔ.Dm (TΔ.E01.RDat w₁) z')))

  hA01 : (x₁' : TΔ.Vv v₀) (x₂' : TΔ.Vv v₁) (x₁ : TΓ.Vv v₀) (x₂ : TΓ.Vv v₁) → CoeOf x₁ x₁' → CoeOf x₂ x₂'
       → TΔ.E01.Rt x₁' x₂' ≡ᶠ TΓ.E01.Rt x₁ x₂
  hA01 x₁' x₂' x₁ x₂ c₁ c₂ =
    HE2 {Δ = Δ} {Γ} σ A A' eA σ' s₀ {sΓ} reflᶠ e01 (tt , (rVΔ01₀ x₁' , (rVΔ01₁ x₂' , tt))) (tt , (rVΓ01₀ x₁ , (rVΓ01₁ x₂ , tt)))
        (ttᵉ ,ᵉ two (cV01₀ c₁) (cV01₁ c₂))

  ca01 : CoeOf TΓ.E01.at TΔ.E01.at
  ca01 = c-∘ (c-co _ TΓ.E01.aυ)
             (c-∘ (Hat (suc zero) {Δ = Δ₀} {Γ₀} σ₀ A₀ a₀ A'₀ a'₀ (fstᵉ eA) (fstᵉ ea) (σ' ⊙ᵉ e01)
                       (res (suc zero) Δ₁ σ' e01 s₁Δ) (LvlR.lab (sndᵉ Δ₀) σ' s₀ e01)
                       (Yσ.pp σ' s₀ e01) (LvlM.mL-lab (sndᵉ σ₀) σ' s₀ e01 (Yσ.pp σ' s₀ e01)))
                  (c-inv (c-co _ TΔ.E01.aυ)))

  -- C's edge labels at the face (the edge motive before the restriction data).
  hCυ01 : ERel TΔ.E01.Cυ TΓ.E01.Cυ
  hCυ01 z₀' z₁' zᵣ' r₀' r₁' rᵣ' c₀' c₁' z₀ z₁ zᵣ r₀ r₁ rᵣ c₀ c₁ hz₀ hz₁ hzᵣ hr₀ hr₁ hrᵣ hc₀ hc₁ =
    sndᵉ (fstᵉ eC) (σ' ⊙ᵉ e01) cv xv kv
    ∙ᶠ CLcongΣ {Γ = Γ₀} {A₀} {P₀} C₀ (Yσ.pp σ' s₀ e01) (LvlM.mL-lab (sndᵉ σ₀) σ' s₀ e01 (Yσ.pp σ' s₀ e01)) cQ cR
               (c-∘ hzᵣ (c-inv (F01.hyF cv xv))) (c-∘ hrᵣ (c-inv (F01.hpF cv xv))) cK
    where
      cv = (fst (fst TΔ.E01.c') , (tt , (z₀' , (z₁' , tt)))) , (tt , (r₀' , (r₁' , tt)))
      xv = (fst (fst TΔ.E01.x') , zᵣ') , rᵣ'
      kv = tt , (c₀' , (c₁' , tt))
      cQ = dco→coe (suc zero) {Γ = Γ₁} {Δ₁} {A₁} {A'₁} (Yσ.pp σ' s₀ e01) (F01.dΦF cv) (ttᵉ ,ᵉ two hz₀ hz₁)
      cR = dco→coe (suc zero) {Γ = ext (suc zero) Γ₁ A₁} {ext (suc zero) Δ₁ A'₁} {P (suc zero) Γ₁ A₁ a₁} {P (suc zero) Δ₁ A'₁ a'₁}
                   (pair≡ (Yσ.pp σ' s₀ e01) cQ) (F01.dΨF cv) (ttᵉ ,ᵉ two hr₀ hr₁)
      u = cvS (suc zero) {Γ = Dpp₁} {C'₁} {rx (suc zero) G₁ C₁} (fstᵉ (fstᵉ eC)) (σ' ⊙ᵉ e01) cv kv
      cK = dco→coe (suc zero) {Γ = DppΓ₁} {Dpp₁} {C₁} {C'₁} (pair≡ (pair≡ (Yσ.pp σ' s₀ e01) cQ) cR)
                   (dco-∘ (suc zero) {Γ = DppΓ₁} {Dpp₁} {Dpp₁} {C₁} {rx (suc zero) G₁ C₁} {C'₁} {suc zero} {σ' ⊙ᵉ e01}
                          {cmS (suc zero) G₁ (σ' ⊙ᵉ e01) cv} {cv} {cv}
                          (φ (suc zero) G₁ C₁ (σ' ⊙ᵉ e01) cv u) u kv (dco-φ (suc zero) {Δ = Dpp₁} {DppΓ₁} G₁ C₁ (σ' ⊙ᵉ e01) cv u)
                          (dco-cvS (suc zero) {Γ = Dpp₁} {C'₁} {rx (suc zero) G₁ C₁} (fstᵉ (fstᵉ eC)) (σ' ⊙ᵉ e01) cv kv))
                   (ttᵉ ,ᵉ two hc₀ hc₁)

  hE01 : ERel TΔ.E01.Ct TΓ.E01.Ct
  hE01 y₁' y₂' yᵣ' q₁' q₂' qᵣ' c₁' c₂' y₁ y₂ yᵣ q₁ q₂ qᵣ c₁ c₂ hy₁ hy₂ hyᵣ hq₁ hq₂ hqᵣ hc₁ hc₂ =
    hCυ01 _ _ yᵣ' _ _ _ _ _ _ _ yᵣ _ _ _ _ _ (cV01₀ hy₁) (cV01₁ hy₂) hyᵣ
          (c-∘ (rP-c TΓ.CLf (sndᵉ AvΓ) TΓ.aff (sndᵉ CvΓ) TΓ.Dm (TΓ.E01.RDat w₀) y₁ q₁)
               (c-∘ hq₁ (c-inv (rP-c TΔ.CLf (sndᵉ AvΔ) TΔ.aff (sndᵉ CvΔ) TΔ.Dm (TΔ.E01.RDat w₀) y₁' q₁'))))
          (c-∘ (rP-c TΓ.CLf (sndᵉ AvΓ) TΓ.aff (sndᵉ CvΓ) TΓ.Dm (TΓ.E01.RDat w₁) y₂ q₂)
               (c-∘ hq₂ (c-inv (rP-c TΔ.CLf (sndᵉ AvΔ) TΔ.aff (sndᵉ CvΔ) TΔ.Dm (TΔ.E01.RDat w₁) y₂' q₂'))))
          (c-∘ (c-co _ _) (c-∘ hqᵣ (c-inv (c-co _ _))))
          (c-∘ (rC-c TΓ.CLf (sndᵉ AvΓ) TΓ.aff (sndᵉ CvΓ) TΓ.Dm (TΓ.E01.RDat w₀) y₁ q₁ c₁)
               (c-∘ hc₁ (c-inv (rC-c TΔ.CLf (sndᵉ AvΔ) TΔ.aff (sndᵉ CvΔ) TΔ.Dm (TΔ.E01.RDat w₀) y₁' q₁' c₁'))))
          (c-∘ (rC-c TΓ.CLf (sndᵉ AvΓ) TΓ.aff (sndᵉ CvΓ) TΓ.Dm (TΓ.E01.RDat w₁) y₂ q₂ c₂)
               (c-∘ hc₂ (c-inv (rC-c TΔ.CLf (sndᵉ AvΔ) TΔ.aff (sndᵉ CvΔ) TΔ.Dm (TΔ.E01.RDat w₁) y₂' q₂' c₂'))))

  d01 : CoeOf TΔ.d01 TΓ.d01
  d01 = c-∘ TΔ.h01
            (c-∘ (c-co _ _)
                 (c-∘ (c-inv (sndᵉ (fstᵉ hd) (σ' ⊙ᵉ e01) (fst (fst TΔ.E01.c')) (fst (fst TΔ.E01.x'))))
                      (c-∘ (capd2 (λ i s g → sndᵉ (fstᵉ d₁) i s g) (Yσ.pp σ' s₀ e01) (LvlM.mL-lab (sndᵉ σ₀) σ' s₀ e01 (Yσ.pp σ' s₀ e01)))
                           (c-∘ (c-inv (c-co _ _)) (c-inv TΓ.h01)))))

  ------------------------------------------------------------------
  -- Edge e12.

  module F12 = JLF zero {d} {Δ} {Γ} σ A a A' a' X Y (σ' ⊙ᵉ e12)

  rVΔ12₀ = rV TΔ.CLf (sndᵉ AvΔ) TΔ.aff (sndᵉ CvΔ) TΔ.Dm (TΔ.E12.RDat w₀)
  rVΔ12₁ = rV TΔ.CLf (sndᵉ AvΔ) TΔ.aff (sndᵉ CvΔ) TΔ.Dm (TΔ.E12.RDat w₁)
  rVΓ12₀ = rV TΓ.CLf (sndᵉ AvΓ) TΓ.aff (sndᵉ CvΓ) TΓ.Dm (TΓ.E12.RDat w₀)
  rVΓ12₁ = rV TΓ.CLf (sndᵉ AvΓ) TΓ.aff (sndᵉ CvΓ) TΓ.Dm (TΓ.E12.RDat w₁)
  cV12₀ : {z' : TΔ.Vv v₁} {z : TΓ.Vv v₁} → CoeOf z z' → CoeOf (rVΓ12₀ z) (rVΔ12₀ z')
  cV12₀ {z'} {z} h = c-∘ (rV-c TΓ.CLf (sndᵉ AvΓ) TΓ.aff (sndᵉ CvΓ) TΓ.Dm (TΓ.E12.RDat w₀) z)
                        (c-∘ h (c-inv (rV-c TΔ.CLf (sndᵉ AvΔ) TΔ.aff (sndᵉ CvΔ) TΔ.Dm (TΔ.E12.RDat w₀) z')))
  cV12₁ : {z' : TΔ.Vv v₂} {z : TΓ.Vv v₂} → CoeOf z z' → CoeOf (rVΓ12₁ z) (rVΔ12₁ z')
  cV12₁ {z'} {z} h = c-∘ (rV-c TΓ.CLf (sndᵉ AvΓ) TΓ.aff (sndᵉ CvΓ) TΓ.Dm (TΓ.E12.RDat w₁) z)
                        (c-∘ h (c-inv (rV-c TΔ.CLf (sndᵉ AvΔ) TΔ.aff (sndᵉ CvΔ) TΔ.Dm (TΔ.E12.RDat w₁) z')))

  hA12 : (x₁' : TΔ.Vv v₁) (x₂' : TΔ.Vv v₂) (x₁ : TΓ.Vv v₁) (x₂ : TΓ.Vv v₂) → CoeOf x₁ x₁' → CoeOf x₂ x₂'
       → TΔ.E12.Rt x₁' x₂' ≡ᶠ TΓ.E12.Rt x₁ x₂
  hA12 x₁' x₂' x₁ x₂ c₁ c₂ =
    HE2 {Δ = Δ} {Γ} σ A A' eA σ' s₀ {sΓ} reflᶠ e12 (tt , (rVΔ12₀ x₁' , (rVΔ12₁ x₂' , tt))) (tt , (rVΓ12₀ x₁ , (rVΓ12₁ x₂ , tt)))
        (ttᵉ ,ᵉ two (cV12₀ c₁) (cV12₁ c₂))

  ca12 : CoeOf TΓ.E12.at TΔ.E12.at
  ca12 = c-∘ (c-co _ TΓ.E12.aυ)
             (c-∘ (Hat (suc zero) {Δ = Δ₀} {Γ₀} σ₀ A₀ a₀ A'₀ a'₀ (fstᵉ eA) (fstᵉ ea) (σ' ⊙ᵉ e12)
                       (res (suc zero) Δ₁ σ' e12 s₁Δ) (LvlR.lab (sndᵉ Δ₀) σ' s₀ e12)
                       (Yσ.pp σ' s₀ e12) (LvlM.mL-lab (sndᵉ σ₀) σ' s₀ e12 (Yσ.pp σ' s₀ e12)))
                  (c-inv (c-co _ TΔ.E12.aυ)))

  -- C's edge labels at the face (the edge motive before the restriction data).
  hCυ12 : ERel TΔ.E12.Cυ TΓ.E12.Cυ
  hCυ12 z₀' z₁' zᵣ' r₀' r₁' rᵣ' c₀' c₁' z₀ z₁ zᵣ r₀ r₁ rᵣ c₀ c₁ hz₀ hz₁ hzᵣ hr₀ hr₁ hrᵣ hc₀ hc₁ =
    sndᵉ (fstᵉ eC) (σ' ⊙ᵉ e12) cv xv kv
    ∙ᶠ CLcongΣ {Γ = Γ₀} {A₀} {P₀} C₀ (Yσ.pp σ' s₀ e12) (LvlM.mL-lab (sndᵉ σ₀) σ' s₀ e12 (Yσ.pp σ' s₀ e12)) cQ cR
               (c-∘ hzᵣ (c-inv (F12.hyF cv xv))) (c-∘ hrᵣ (c-inv (F12.hpF cv xv))) cK
    where
      cv = (fst (fst TΔ.E12.c') , (tt , (z₀' , (z₁' , tt)))) , (tt , (r₀' , (r₁' , tt)))
      xv = (fst (fst TΔ.E12.x') , zᵣ') , rᵣ'
      kv = tt , (c₀' , (c₁' , tt))
      cQ = dco→coe (suc zero) {Γ = Γ₁} {Δ₁} {A₁} {A'₁} (Yσ.pp σ' s₀ e12) (F12.dΦF cv) (ttᵉ ,ᵉ two hz₀ hz₁)
      cR = dco→coe (suc zero) {Γ = ext (suc zero) Γ₁ A₁} {ext (suc zero) Δ₁ A'₁} {P (suc zero) Γ₁ A₁ a₁} {P (suc zero) Δ₁ A'₁ a'₁}
                   (pair≡ (Yσ.pp σ' s₀ e12) cQ) (F12.dΨF cv) (ttᵉ ,ᵉ two hr₀ hr₁)
      u = cvS (suc zero) {Γ = Dpp₁} {C'₁} {rx (suc zero) G₁ C₁} (fstᵉ (fstᵉ eC)) (σ' ⊙ᵉ e12) cv kv
      cK = dco→coe (suc zero) {Γ = DppΓ₁} {Dpp₁} {C₁} {C'₁} (pair≡ (pair≡ (Yσ.pp σ' s₀ e12) cQ) cR)
                   (dco-∘ (suc zero) {Γ = DppΓ₁} {Dpp₁} {Dpp₁} {C₁} {rx (suc zero) G₁ C₁} {C'₁} {suc zero} {σ' ⊙ᵉ e12}
                          {cmS (suc zero) G₁ (σ' ⊙ᵉ e12) cv} {cv} {cv}
                          (φ (suc zero) G₁ C₁ (σ' ⊙ᵉ e12) cv u) u kv (dco-φ (suc zero) {Δ = Dpp₁} {DppΓ₁} G₁ C₁ (σ' ⊙ᵉ e12) cv u)
                          (dco-cvS (suc zero) {Γ = Dpp₁} {C'₁} {rx (suc zero) G₁ C₁} (fstᵉ (fstᵉ eC)) (σ' ⊙ᵉ e12) cv kv))
                   (ttᵉ ,ᵉ two hc₀ hc₁)

  hE12 : ERel TΔ.E12.Ct TΓ.E12.Ct
  hE12 y₁' y₂' yᵣ' q₁' q₂' qᵣ' c₁' c₂' y₁ y₂ yᵣ q₁ q₂ qᵣ c₁ c₂ hy₁ hy₂ hyᵣ hq₁ hq₂ hqᵣ hc₁ hc₂ =
    hCυ12 _ _ yᵣ' _ _ _ _ _ _ _ yᵣ _ _ _ _ _ (cV12₀ hy₁) (cV12₁ hy₂) hyᵣ
          (c-∘ (rP-c TΓ.CLf (sndᵉ AvΓ) TΓ.aff (sndᵉ CvΓ) TΓ.Dm (TΓ.E12.RDat w₀) y₁ q₁)
               (c-∘ hq₁ (c-inv (rP-c TΔ.CLf (sndᵉ AvΔ) TΔ.aff (sndᵉ CvΔ) TΔ.Dm (TΔ.E12.RDat w₀) y₁' q₁'))))
          (c-∘ (rP-c TΓ.CLf (sndᵉ AvΓ) TΓ.aff (sndᵉ CvΓ) TΓ.Dm (TΓ.E12.RDat w₁) y₂ q₂)
               (c-∘ hq₂ (c-inv (rP-c TΔ.CLf (sndᵉ AvΔ) TΔ.aff (sndᵉ CvΔ) TΔ.Dm (TΔ.E12.RDat w₁) y₂' q₂'))))
          (c-∘ (c-co _ _) (c-∘ hqᵣ (c-inv (c-co _ _))))
          (c-∘ (rC-c TΓ.CLf (sndᵉ AvΓ) TΓ.aff (sndᵉ CvΓ) TΓ.Dm (TΓ.E12.RDat w₀) y₁ q₁ c₁)
               (c-∘ hc₁ (c-inv (rC-c TΔ.CLf (sndᵉ AvΔ) TΔ.aff (sndᵉ CvΔ) TΔ.Dm (TΔ.E12.RDat w₀) y₁' q₁' c₁'))))
          (c-∘ (rC-c TΓ.CLf (sndᵉ AvΓ) TΓ.aff (sndᵉ CvΓ) TΓ.Dm (TΓ.E12.RDat w₁) y₂ q₂ c₂)
               (c-∘ hc₂ (c-inv (rC-c TΔ.CLf (sndᵉ AvΔ) TΔ.aff (sndᵉ CvΔ) TΔ.Dm (TΔ.E12.RDat w₁) y₂' q₂' c₂'))))

  d12 : CoeOf TΔ.d12 TΓ.d12
  d12 = c-∘ TΔ.h12
            (c-∘ (c-co _ _)
                 (c-∘ (c-inv (sndᵉ (fstᵉ hd) (σ' ⊙ᵉ e12) (fst (fst TΔ.E12.c')) (fst (fst TΔ.E12.x'))))
                      (c-∘ (capd2 (λ i s g → sndᵉ (fstᵉ d₁) i s g) (Yσ.pp σ' s₀ e12) (LvlM.mL-lab (sndᵉ σ₀) σ' s₀ e12 (Yσ.pp σ' s₀ e12)))
                           (c-∘ (c-inv (c-co _ _)) (c-inv TΓ.h12)))))

  ------------------------------------------------------------------
  -- Edge e02.

  module F02 = JLF zero {d} {Δ} {Γ} σ A a A' a' X Y (σ' ⊙ᵉ e02)

  rVΔ02₀ = rV TΔ.CLf (sndᵉ AvΔ) TΔ.aff (sndᵉ CvΔ) TΔ.Dm (TΔ.E02.RDat w₀)
  rVΔ02₁ = rV TΔ.CLf (sndᵉ AvΔ) TΔ.aff (sndᵉ CvΔ) TΔ.Dm (TΔ.E02.RDat w₁)
  rVΓ02₀ = rV TΓ.CLf (sndᵉ AvΓ) TΓ.aff (sndᵉ CvΓ) TΓ.Dm (TΓ.E02.RDat w₀)
  rVΓ02₁ = rV TΓ.CLf (sndᵉ AvΓ) TΓ.aff (sndᵉ CvΓ) TΓ.Dm (TΓ.E02.RDat w₁)
  cV02₀ : {z' : TΔ.Vv v₀} {z : TΓ.Vv v₀} → CoeOf z z' → CoeOf (rVΓ02₀ z) (rVΔ02₀ z')
  cV02₀ {z'} {z} h = c-∘ (rV-c TΓ.CLf (sndᵉ AvΓ) TΓ.aff (sndᵉ CvΓ) TΓ.Dm (TΓ.E02.RDat w₀) z)
                        (c-∘ h (c-inv (rV-c TΔ.CLf (sndᵉ AvΔ) TΔ.aff (sndᵉ CvΔ) TΔ.Dm (TΔ.E02.RDat w₀) z')))
  cV02₁ : {z' : TΔ.Vv v₂} {z : TΓ.Vv v₂} → CoeOf z z' → CoeOf (rVΓ02₁ z) (rVΔ02₁ z')
  cV02₁ {z'} {z} h = c-∘ (rV-c TΓ.CLf (sndᵉ AvΓ) TΓ.aff (sndᵉ CvΓ) TΓ.Dm (TΓ.E02.RDat w₁) z)
                        (c-∘ h (c-inv (rV-c TΔ.CLf (sndᵉ AvΔ) TΔ.aff (sndᵉ CvΔ) TΔ.Dm (TΔ.E02.RDat w₁) z')))

  hA02 : (x₁' : TΔ.Vv v₀) (x₂' : TΔ.Vv v₂) (x₁ : TΓ.Vv v₀) (x₂ : TΓ.Vv v₂) → CoeOf x₁ x₁' → CoeOf x₂ x₂'
       → TΔ.E02.Rt x₁' x₂' ≡ᶠ TΓ.E02.Rt x₁ x₂
  hA02 x₁' x₂' x₁ x₂ c₁ c₂ =
    HE2 {Δ = Δ} {Γ} σ A A' eA σ' s₀ {sΓ} reflᶠ e02 (tt , (rVΔ02₀ x₁' , (rVΔ02₁ x₂' , tt))) (tt , (rVΓ02₀ x₁ , (rVΓ02₁ x₂ , tt)))
        (ttᵉ ,ᵉ two (cV02₀ c₁) (cV02₁ c₂))

  ca02 : CoeOf TΓ.E02.at TΔ.E02.at
  ca02 = c-∘ (c-co _ TΓ.E02.aυ)
             (c-∘ (Hat (suc zero) {Δ = Δ₀} {Γ₀} σ₀ A₀ a₀ A'₀ a'₀ (fstᵉ eA) (fstᵉ ea) (σ' ⊙ᵉ e02)
                       (res (suc zero) Δ₁ σ' e02 s₁Δ) (LvlR.lab (sndᵉ Δ₀) σ' s₀ e02)
                       (Yσ.pp σ' s₀ e02) (LvlM.mL-lab (sndᵉ σ₀) σ' s₀ e02 (Yσ.pp σ' s₀ e02)))
                  (c-inv (c-co _ TΔ.E02.aυ)))

  -- C's edge labels at the face (the edge motive before the restriction data).
  hCυ02 : ERel TΔ.E02.Cυ TΓ.E02.Cυ
  hCυ02 z₀' z₁' zᵣ' r₀' r₁' rᵣ' c₀' c₁' z₀ z₁ zᵣ r₀ r₁ rᵣ c₀ c₁ hz₀ hz₁ hzᵣ hr₀ hr₁ hrᵣ hc₀ hc₁ =
    sndᵉ (fstᵉ eC) (σ' ⊙ᵉ e02) cv xv kv
    ∙ᶠ CLcongΣ {Γ = Γ₀} {A₀} {P₀} C₀ (Yσ.pp σ' s₀ e02) (LvlM.mL-lab (sndᵉ σ₀) σ' s₀ e02 (Yσ.pp σ' s₀ e02)) cQ cR
               (c-∘ hzᵣ (c-inv (F02.hyF cv xv))) (c-∘ hrᵣ (c-inv (F02.hpF cv xv))) cK
    where
      cv = (fst (fst TΔ.E02.c') , (tt , (z₀' , (z₁' , tt)))) , (tt , (r₀' , (r₁' , tt)))
      xv = (fst (fst TΔ.E02.x') , zᵣ') , rᵣ'
      kv = tt , (c₀' , (c₁' , tt))
      cQ = dco→coe (suc zero) {Γ = Γ₁} {Δ₁} {A₁} {A'₁} (Yσ.pp σ' s₀ e02) (F02.dΦF cv) (ttᵉ ,ᵉ two hz₀ hz₁)
      cR = dco→coe (suc zero) {Γ = ext (suc zero) Γ₁ A₁} {ext (suc zero) Δ₁ A'₁} {P (suc zero) Γ₁ A₁ a₁} {P (suc zero) Δ₁ A'₁ a'₁}
                   (pair≡ (Yσ.pp σ' s₀ e02) cQ) (F02.dΨF cv) (ttᵉ ,ᵉ two hr₀ hr₁)
      u = cvS (suc zero) {Γ = Dpp₁} {C'₁} {rx (suc zero) G₁ C₁} (fstᵉ (fstᵉ eC)) (σ' ⊙ᵉ e02) cv kv
      cK = dco→coe (suc zero) {Γ = DppΓ₁} {Dpp₁} {C₁} {C'₁} (pair≡ (pair≡ (Yσ.pp σ' s₀ e02) cQ) cR)
                   (dco-∘ (suc zero) {Γ = DppΓ₁} {Dpp₁} {Dpp₁} {C₁} {rx (suc zero) G₁ C₁} {C'₁} {suc zero} {σ' ⊙ᵉ e02}
                          {cmS (suc zero) G₁ (σ' ⊙ᵉ e02) cv} {cv} {cv}
                          (φ (suc zero) G₁ C₁ (σ' ⊙ᵉ e02) cv u) u kv (dco-φ (suc zero) {Δ = Dpp₁} {DppΓ₁} G₁ C₁ (σ' ⊙ᵉ e02) cv u)
                          (dco-cvS (suc zero) {Γ = Dpp₁} {C'₁} {rx (suc zero) G₁ C₁} (fstᵉ (fstᵉ eC)) (σ' ⊙ᵉ e02) cv kv))
                   (ttᵉ ,ᵉ two hc₀ hc₁)

  hE02 : ERel TΔ.E02.Ct TΓ.E02.Ct
  hE02 y₁' y₂' yᵣ' q₁' q₂' qᵣ' c₁' c₂' y₁ y₂ yᵣ q₁ q₂ qᵣ c₁ c₂ hy₁ hy₂ hyᵣ hq₁ hq₂ hqᵣ hc₁ hc₂ =
    hCυ02 _ _ yᵣ' _ _ _ _ _ _ _ yᵣ _ _ _ _ _ (cV02₀ hy₁) (cV02₁ hy₂) hyᵣ
          (c-∘ (rP-c TΓ.CLf (sndᵉ AvΓ) TΓ.aff (sndᵉ CvΓ) TΓ.Dm (TΓ.E02.RDat w₀) y₁ q₁)
               (c-∘ hq₁ (c-inv (rP-c TΔ.CLf (sndᵉ AvΔ) TΔ.aff (sndᵉ CvΔ) TΔ.Dm (TΔ.E02.RDat w₀) y₁' q₁'))))
          (c-∘ (rP-c TΓ.CLf (sndᵉ AvΓ) TΓ.aff (sndᵉ CvΓ) TΓ.Dm (TΓ.E02.RDat w₁) y₂ q₂)
               (c-∘ hq₂ (c-inv (rP-c TΔ.CLf (sndᵉ AvΔ) TΔ.aff (sndᵉ CvΔ) TΔ.Dm (TΔ.E02.RDat w₁) y₂' q₂'))))
          (c-∘ (c-co _ _) (c-∘ hqᵣ (c-inv (c-co _ _))))
          (c-∘ (rC-c TΓ.CLf (sndᵉ AvΓ) TΓ.aff (sndᵉ CvΓ) TΓ.Dm (TΓ.E02.RDat w₀) y₁ q₁ c₁)
               (c-∘ hc₁ (c-inv (rC-c TΔ.CLf (sndᵉ AvΔ) TΔ.aff (sndᵉ CvΔ) TΔ.Dm (TΔ.E02.RDat w₀) y₁' q₁' c₁'))))
          (c-∘ (rC-c TΓ.CLf (sndᵉ AvΓ) TΓ.aff (sndᵉ CvΓ) TΓ.Dm (TΓ.E02.RDat w₁) y₂ q₂ c₂)
               (c-∘ hc₂ (c-inv (rC-c TΔ.CLf (sndᵉ AvΔ) TΔ.aff (sndᵉ CvΔ) TΔ.Dm (TΔ.E02.RDat w₁) y₂' q₂' c₂'))))

  d02 : CoeOf TΔ.d02 TΓ.d02
  d02 = c-∘ TΔ.h02
            (c-∘ (c-co _ _)
                 (c-∘ (c-inv (sndᵉ (fstᵉ hd) (σ' ⊙ᵉ e02) (fst (fst TΔ.E02.c')) (fst (fst TΔ.E02.x'))))
                      (c-∘ (capd2 (λ i s g → sndᵉ (fstᵉ d₁) i s g) (Yσ.pp σ' s₀ e02) (LvlM.mL-lab (sndᵉ σ₀) σ' s₀ e02 (Yσ.pp σ' s₀ e02)))
                           (c-∘ (c-inv (c-co _ _)) (c-inv TΓ.h02)))))
