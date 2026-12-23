{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- The J rule for terms commutes with a morphism of based path spaces, at
-- edges and at faces of dimension ≥ 3.
--
-- The case of edges and the general case share the module JLB:
--
--   JLB k   the pieces that do not depend on the level's label form:
--           JN2N's image componentwise (Φ̃, Ψ̃) and as levelwise
--           coercions (dΦ', dΨ'), its labels as coercions (hyG, hpG),
--           related points of the motive (Py, e₁, e₂), the bases
--           (hd₀, hr₀, b₀′, b₀Γ), and PlTy, the type of PLeq's instance
--           at the top layer in Plab's form;
--   JLT k   levels ≥ 3 (Jt's label is the Reedy J, JM.JtF),
--           generically in k, with the P-labels along a parameter
--           PlE : PlTy (PLeq at the use site, where Plab is PF); the
--           result is stated in JM.JtF's form;
--   JL1     level 1 (Jt's label is NatI's JR): Conversions.Step11.JR-rel,
--           with the vertex motives at the faces by HAt zero along mL-lab
--           (eγ), the edge motive by HAt (CFe, as JLT's CFeq), the lower J's
--           skeleta at the reflexive closures by dco-φ, tx-dsk, teq-dsk,
--           coeT-dsk and dco-cvS (hSK', SKat).
-- Triangles (level 2) are in Conversions.Step16 to Step18, and JNlabS, by
-- cases on the level, is in Conversions.Step18.
------------------------------------------------------------------------

module Cayley.Comparison.Model.Conversions.Step15 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; _≡ᶠ_ ; reflᶠ ; symᶠ ; apᶠ ; coeᶠ ; Thᵉ ; done ; keep ; skip ; _⊙ᵉ_)
open import Cayley.Comparison.Model.OuterTransport using (_∙ᶠ_)
open import Cayley.Comparison.Model.OuterSigma using (ttᵉ ; _,ᵉ_ ; fstᵉ ; sndᵉ)
open import Cayley.Comparison.Model.Contexts
open import Cayley.Comparison.Model.Terms using (ext ; pairCS ; DSec ; dsk)
open import Cayley.Comparison.Model.Pi using (pairCL)
open import Cayley.Comparison.Model.Reindexing using (CoeOf ; c-co ; c-∘ ; c-inv ; c-same ; LvlM ; CMap ; cmS ; rx ; φ)
open import Cayley.Comparison.Model.Substitution using (tx ; tx-dsk ; wkm ; vz ; vz-dsk ; wk-S)
open import Cayley.Comparison.Model.MapComposition using (cm∘)
open import Cayley.Comparison.Model.BasedPaths using (P ; Plab ; reflD)
open import Cayley.Comparison.Model.Reflexivity using (reflV)
open import Cayley.Comparison.Model.J using (Jt ; Jlab ; b₀ ; eP ; module JM)
open import Cayley.Comparison.Model.Conversions.Base using (Cv ; coeT ; coeT-dsk)
open import Cayley.Comparison.Model.Conversions.Relations using (Teq ; teq-dsk)
open import Cayley.Comparison.Model.Conversions.Step03 using (vzLs)
open import Cayley.Comparison.Model.Conversions.Step04 using (txc ; coeTc)
open import Cayley.Comparison.Model.Conversions.Step08
open import Cayley.Comparison.Model.Conversions.Step09
open import Cayley.Comparison.Model.Conversions.Step12
open import Cayley.Comparison.Model.Conversions.Step13
open import Cayley.Comparison.Model.Conversions.Step14
open import Cayley.Comparison.Model.Conversions.Step10 using (two)
open import Cayley.Comparison.Model.Conversions.Step11 using (JR-rel)

------------------------------------------------------------------------
-- The pieces of Jt's labels along the morphism that do not depend on the
-- level's label form (any k): JN2N's image componentwise, its labels as
-- coercions, related points of the motive, the bases.

module JLB (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw (suc (suc k)) d} (σ : CMap (suc (suc k)) Δ Γ) (A : DTw (suc (suc k)) Γ)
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

  Δ₀ = fstᵉ Δ
  Γ₀ = fstᵉ Γ
  σ₀ = fstᵉ σ
  A₀ = fstᵉ A
  a₀ = fstᵉ a
  A'₀ = fstᵉ A'
  a'₀ = fstᵉ a'
  C₀ = fstᵉ C
  C'₀ = fstᵉ C'
  P₀ = P (suc k) Γ₀ A₀ a₀
  P'₀ = P (suc k) Δ₀ A'₀ a'₀
  G = JN2N (suc (suc k)) σ A a A' a' X Y
  G₀ = fstᵉ G
  J₀' = Jt (suc k) Δ₀ A'₀ a'₀ C'₀ (fstᵉ d₁')
  J₀ = Jt (suc k) Γ₀ A₀ a₀ C₀ (fstᵉ d₁)
  module MΔ = JM (suc k) Δ A' a' C' J₀'
  module MΓ = JM (suc k) Γ A a C J₀
  Dpp = DppN (suc (suc k)) Δ A' a'
  Dpp₀ = fstᵉ Dpp
  W2 = cm∘ (suc (suc k)) σ (wk2N (suc (suc k)) Δ A' a')
  JN1 = JN1N (suc (suc k)) σ A A' a' X
  vz1 = vz1N (suc (suc k)) Δ A' a'
  wkAu = wkm (suc (suc k)) Δ A'
  wkPu = wkm (suc (suc k)) (ext (suc (suc k)) Δ A') (P (suc (suc k)) Δ A' a')
  vzAu = vz (suc (suc k)) Δ A'
  vzPu = vz (suc (suc k)) (ext (suc (suc k)) Δ A') (P (suc (suc k)) Δ A' a')
  wkA = fstᵉ wkAu
  wkP = fstᵉ wkPu
  vzA = fstᵉ vzAu
  vzP = fstᵉ vzPu
  XA = rx (suc (suc k)) wkPu (rx (suc (suc k)) wkAu A')
  YA = rx (suc (suc k)) wkPu (P (suc (suc k)) Δ A' a')
  X₀ = fstᵉ X
  Y₀ = fstᵉ Y
  tX = coeT (suc (suc k)) {Γ = Dpp} {XA} {rx (suc (suc k)) W2 A} X vz1
  tY = coeT (suc (suc k)) {Γ = Dpp} {YA} {rx (suc (suc k)) JN1 (P (suc (suc k)) Γ A a)} Y vzPu
  s₀ = fst (fst c)
  q = snd (fst c)
  r = snd c
  γ = fst (fst x)
  y = snd (fst x)
  p = snd x
  c* = cmS (suc k) G₀ σ' c
  x* = LvlM.mL (sndᵉ G) σ' c x
  sΓ = fst (fst c*)
  γ* = fst (fst x*)

  -- The image of a point (s₀ , q′ , r′) under JN2N, componentwise.
  Φ̃ : (q' : DSk (suc k) Δ₀ A'₀ σ' s₀) → DSk (suc k) (ext (suc k) Δ₀ A'₀) P'₀ σ' (s₀ , q') → DSk (suc k) Γ₀ A₀ σ' sΓ
  Φ̃ q' r' = snd (fst (cmS (suc k) G₀ σ' ((s₀ , q') , r')))
  Ψ̃ : (q' : DSk (suc k) Δ₀ A'₀ σ' s₀) (r' : DSk (suc k) (ext (suc k) Δ₀ A'₀) P'₀ σ' (s₀ , q'))
     → DSk (suc k) (ext (suc k) Γ₀ A₀) P₀ σ' (sΓ , Φ̃ q' r')
  Ψ̃ q' r' = snd (cmS (suc k) G₀ σ' ((s₀ , q') , r'))

  -- The image's components are levelwise coercions, at any closure c′.
  dΦ' : (c' : CS (suc k) (fstᵉ (DppN (suc (suc k)) Δ A' a')) σ')
      → DCo (suc k) {Γ = Γ₀} {Δ₀} {A₀} {A'₀} {suc k} {σ'} {fst (fst (cmS (suc k) G₀ σ' c'))} {fst (fst c')}
            (snd (fst (cmS (suc k) G₀ σ' c'))) (snd (fst c'))
  dΦ' c' =
    dco-∘ (suc k) {Γ = Γ₀} {Dpp₀} {Δ₀} {A₀} {fstᵉ (rx (suc (suc k)) W2 A)} {A'₀} {suc k} {σ'} {fst (fst (cmS (suc k) G₀ σ' c'))} {c'} {s'}
          _ u q'
          (dco-φ (suc k) {Δ = Dpp₀} {Γ₀} (fstᵉ W2) A₀ σ' c' u)
          (dco-∘ (suc k) {Γ = Dpp₀} {Dpp₀} {Δ₀} {fstᵉ (rx (suc (suc k)) W2 A)} {fstᵉ XA} {A'₀} {suc k} {σ'} {c'} {c'} {s'} u v q'
                 (dco-eq (suc k) {Γ = Dpp₀} {Dpp₀} {fstᵉ (rx (suc (suc k)) W2 A)} {fstᵉ XA} {suc k} {σ'} {c'} {c'} v
                         (symᶠ (coeT-dsk (suc k) {Γ = Dpp₀} {fstᵉ XA} {fstᵉ (rx (suc (suc k)) W2 A)} X₀ (fstᵉ vz1) σ' c'))
                         (dco-cvS (suc k) {Γ = Dpp₀} {fstᵉ XA} {fstᵉ (rx (suc (suc k)) W2 A)} X₀ σ' c' v))
                 (dco-∘ (suc k) {Γ = Dpp₀} {ext (suc k) Δ₀ A'₀} {Δ₀} {fstᵉ XA} {fstᵉ (rx (suc (suc k)) wkAu A')} {A'₀} {suc k} {σ'} {c'}
                                {s' , q'} {s'} v w q'
                        (dco-eqR (suc k) {Γ = Dpp₀} {ext (suc k) Δ₀ A'₀} {fstᵉ XA} {fstᵉ (rx (suc (suc k)) wkAu A')} {suc k} {σ'} {c'} {s' , q'} v
                                 (symᶠ (tx-dsk (suc k) {Δ = Dpp₀} {ext (suc k) Δ₀ A'₀} wkP (fstᵉ (rx (suc (suc k)) wkAu A')) vzA σ' c'))
                                 (dco-inv (suc k) {Γ = ext (suc k) Δ₀ A'₀} {Dpp₀} {fstᵉ (rx (suc (suc k)) wkAu A')} {fstᵉ XA} {suc k} {σ'} {s' , q'} {c'}
                                          (φ (suc k) wkP (fstᵉ (rx (suc (suc k)) wkAu A')) σ' c' v) v (dco-φ (suc k) {Δ = Dpp₀} {ext (suc k) Δ₀ A'₀} wkP (fstᵉ (rx (suc (suc k)) wkAu A')) σ' c' v)))
                        (dco-inv (suc k) {Γ = Δ₀} {ext (suc k) Δ₀ A'₀} {A'₀} {fstᵉ (rx (suc (suc k)) wkAu A')} {suc k} {σ'} {s'} {s' , q'} q' w
                                 (dco-eq (suc k) {Γ = Δ₀} {ext (suc k) Δ₀ A'₀} {A'₀} {fstᵉ (rx (suc (suc k)) wkAu A')} {suc k} {σ'} {s'} {s' , q'} w
                                         (symᶠ (vz-dsk (suc k) Δ₀ A'₀ σ' s' q'))
                                         (dco-∘ (suc k) {Γ = Δ₀} {Δ₀} {ext (suc k) Δ₀ A'₀} {A'₀} {A'₀} {fstᵉ (rx (suc (suc k)) wkAu A')} {suc k} {σ'} {s'} {s'}
                                                {s' , q'} _ (φ (suc k) wkA A'₀ σ' (s' , q') w) w
                                                (dco-coe (suc k) {Γ = Δ₀} {A'₀} (wk-S (suc k) Δ₀ A'₀ σ' s' q') (φ (suc k) wkA A'₀ σ' (s' , q') w))
                                                (dco-φ (suc k) {Δ = ext (suc k) Δ₀ A'₀} {Δ₀} wkA A'₀ σ' (s' , q') w))))))
    where
      s' = fst (fst c')
      q' = snd (fst c')
      u = dsk (suc k) Dpp₀ (fstᵉ (rx (suc (suc k)) W2 A)) (fstᵉ tX) σ' c'
      v = dsk (suc k) Dpp₀ (fstᵉ XA) (fstᵉ vz1) σ' c'
      w = dsk (suc k) (ext (suc k) Δ₀ A'₀) (fstᵉ (rx (suc (suc k)) wkAu A')) vzA σ' (s' , q')

  dΨ' : (c' : CS (suc k) (fstᵉ (DppN (suc (suc k)) Δ A' a')) σ')
      → DCo (suc k) {Γ = ext (suc k) Γ₀ A₀} {ext (suc k) Δ₀ A'₀} {P₀} {P'₀} {suc k} {σ'} {fst (cmS (suc k) G₀ σ' c')} {fst c'}
            (snd (cmS (suc k) G₀ σ' c')) (snd c')
  dΨ' c' =
    dco-∘ (suc k) {Γ = ext (suc k) Γ₀ A₀} {Dpp₀} {ext (suc k) Δ₀ A'₀} {P₀} {fstᵉ (rx (suc (suc k)) JN1 (P (suc (suc k)) Γ A a))} {P'₀}
          {suc k} {σ'} {fst (cmS (suc k) G₀ σ' c')} {c'} {fst c'} _ u (snd c')
          (dco-φ (suc k) {Δ = Dpp₀} {ext (suc k) Γ₀ A₀} (fstᵉ JN1) P₀ σ' c' u)
          (dco-∘ (suc k) {Γ = Dpp₀} {Dpp₀} {ext (suc k) Δ₀ A'₀} {fstᵉ (rx (suc (suc k)) JN1 (P (suc (suc k)) Γ A a))} {fstᵉ YA} {P'₀}
                 {suc k} {σ'} {c'} {c'} {fst c'} u v (snd c')
                 (dco-eq (suc k) {Γ = Dpp₀} {Dpp₀} {fstᵉ (rx (suc (suc k)) JN1 (P (suc (suc k)) Γ A a))} {fstᵉ YA} {suc k} {σ'} {c'} {c'} v
                         (symᶠ (coeT-dsk (suc k) {Γ = Dpp₀} {fstᵉ YA} {fstᵉ (rx (suc (suc k)) JN1 (P (suc (suc k)) Γ A a))} Y₀ vzP σ' c'))
                         (dco-cvS (suc k) {Γ = Dpp₀} {fstᵉ YA} {fstᵉ (rx (suc (suc k)) JN1 (P (suc (suc k)) Γ A a))} Y₀ σ' c' v))
                 (dco-inv (suc k) {Γ = ext (suc k) Δ₀ A'₀} {Dpp₀} {P'₀} {fstᵉ YA} {suc k} {σ'} {fst c'} {c'} (snd c') v
                          (dco-eq (suc k) {Γ = ext (suc k) Δ₀ A'₀} {Dpp₀} {P'₀} {fstᵉ YA} {suc k} {σ'} {fst c'} {c'} v
                                  (symᶠ (vz-dsk (suc k) (ext (suc k) Δ₀ A'₀) P'₀ σ' (fst c') (snd c')))
                                  (dco-∘ (suc k) {Γ = ext (suc k) Δ₀ A'₀} {ext (suc k) Δ₀ A'₀} {Dpp₀} {P'₀} {P'₀} {fstᵉ YA} {suc k} {σ'}
                                         {fst c'} {fst c'} {c'} _ (φ (suc k) wkP P'₀ σ' c' v) v
                                         (dco-coe (suc k) {Γ = ext (suc k) Δ₀ A'₀} {P'₀} (wk-S (suc k) (ext (suc k) Δ₀ A'₀) P'₀ σ' (fst c') (snd c'))
                                                  (φ (suc k) wkP P'₀ σ' c' v))
                                         (dco-φ (suc k) {Δ = Dpp₀} {ext (suc k) Δ₀ A'₀} wkP P'₀ σ' c' v)))))
    where
      u = dsk (suc k) Dpp₀ (fstᵉ (rx (suc (suc k)) JN1 (P (suc (suc k)) Γ A a))) (fstᵉ tY) σ' c'
      v = dsk (suc k) Dpp₀ (fstᵉ YA) vzP σ' c'

  dΦ : (q' : DSk (suc k) Δ₀ A'₀ σ' s₀) (r' : DSk (suc k) (ext (suc k) Δ₀ A'₀) P'₀ σ' (s₀ , q'))
     → DCo (suc k) {Γ = Γ₀} {Δ₀} {A₀} {A'₀} {suc k} {σ'} {sΓ} {s₀} (Φ̃ q' r') q'
  dΦ q' r' = dΦ' ((s₀ , q') , r')

  dΨ : (q' : DSk (suc k) Δ₀ A'₀ σ' s₀) (r' : DSk (suc k) (ext (suc k) Δ₀ A'₀) P'₀ σ' (s₀ , q'))
     → DCo (suc k) {Γ = ext (suc k) Γ₀ A₀} {ext (suc k) Δ₀ A'₀} {P₀} {P'₀} {suc k} {σ'} {sΓ , Φ̃ q' r'} {s₀ , q'} (Ψ̃ q' r') r'
  dΨ q' r' = dΨ' ((s₀ , q') , r')

  -- The image's labels are coercions.
  hyG : (c' : CS (suc k) (fstᵉ (DppN (suc (suc k)) Δ A' a')) σ') (x' : LvlR.CL (sndᵉ (DppN (suc (suc k)) Δ A' a')) σ' c')
      → CoeOf (snd (fst (LvlM.mL (sndᵉ G) σ' c' x'))) (snd (fst x'))
  hyG c' x' =
    c-∘ (coeTc (suc k) {Γ = DppN (suc (suc k)) Δ A' a'}
               {rx (suc (suc k)) (wkm (suc (suc k)) (ext (suc (suc k)) Δ A') (P (suc (suc k)) Δ A' a'))
                   (rx (suc (suc k)) (wkm (suc (suc k)) Δ A') A')}
               {rx (suc (suc k)) (cm∘ (suc (suc k)) σ (wk2N (suc (suc k)) Δ A' a')) A} X (vz1N (suc (suc k)) Δ A' a') σ' c' x')
        (c-∘ (txc (suc k) (wkm (suc (suc k)) (ext (suc (suc k)) Δ A') (P (suc (suc k)) Δ A' a'))
                  (rx (suc (suc k)) (wkm (suc (suc k)) Δ A') A') (vz (suc (suc k)) Δ A') σ' c' x')
             (vzLs (suc k) Δ A' σ' (fst c') (fst x')))
  hpG : (c' : CS (suc k) (fstᵉ (DppN (suc (suc k)) Δ A' a')) σ') (x' : LvlR.CL (sndᵉ (DppN (suc (suc k)) Δ A' a')) σ' c')
      → CoeOf (snd (LvlM.mL (sndᵉ G) σ' c' x')) (snd x')
  hpG c' x' =
    c-∘ (coeTc (suc k) {Γ = DppN (suc (suc k)) Δ A' a'}
               {rx (suc (suc k)) (wkm (suc (suc k)) (ext (suc (suc k)) Δ A') (P (suc (suc k)) Δ A' a')) (P (suc (suc k)) Δ A' a')}
               {rx (suc (suc k)) (JN1N (suc (suc k)) σ A A' a' X) (P (suc (suc k)) Γ A a)} Y
               (vz (suc (suc k)) (ext (suc (suc k)) Δ A') (P (suc (suc k)) Δ A' a')) σ' c' x')
        (vzLs (suc k) (ext (suc (suc k)) Δ A') (P (suc (suc k)) Δ A' a') σ' c' x')

  -- Related points of the motive.
  Py : (q' : DSk (suc k) Δ₀ A'₀ σ' s₀) (q'* : DSk (suc k) Γ₀ A₀ σ' sΓ)
     → DCo (suc k) {Γ = Γ₀} {Δ₀} {A₀} {A'₀} {suc k} {σ'} {sΓ} {s₀} q'* q' → sndᵉ A' σ' s₀ γ q' ≡ᶠ sndᵉ A σ' sΓ γ* q'*
  Py q' q'* h = HAt (suc k) σ A A' eA σ' s₀ γ {sΓ} reflᶠ {γ*} reflᶠ q' q'* h

  e₁ : (q' : DSk (suc k) Δ₀ A'₀ σ' s₀) (r' : DSk (suc k) (ext (suc k) Δ₀ A'₀) P'₀ σ' (s₀ , q')) (q'* : DSk (suc k) Γ₀ A₀ σ' sΓ)
     → DCo (suc k) {Γ = Γ₀} {Δ₀} {A₀} {A'₀} {suc k} {σ'} {sΓ} {s₀} q'* q' → Φ̃ q' r' ≡ᶠ q'*
  e₁ q' r' q'* h = dco-same (suc k) (Φ̃ q' r') q'* q' (dΦ q' r') h

  e₂ : (q' : DSk (suc k) Δ₀ A'₀ σ' s₀) (r' : DSk (suc k) (ext (suc k) Δ₀ A'₀) P'₀ σ' (s₀ , q'))
       (q'* : DSk (suc k) Γ₀ A₀ σ' sΓ) (r'* : DSk (suc k) (ext (suc k) Γ₀ A₀) P₀ σ' (sΓ , q'*))
       (h₁ : DCo (suc k) {Γ = Γ₀} {Δ₀} {A₀} {A'₀} {suc k} {σ'} {sΓ} {s₀} q'* q')
     → DCo (suc k) {Γ = ext (suc k) Γ₀ A₀} {ext (suc k) Δ₀ A'₀} {P₀} {P'₀} {suc k} {σ'} {sΓ , q'*} {s₀ , q'} r'* r'
     → coeᶠ (apᶠ (DSk (suc k) (ext (suc k) Γ₀ A₀) P₀ σ') (apᶠ (λ z → _,_ {B = DSk (suc k) Γ₀ A₀ σ'} sΓ z) (e₁ q' r' q'* h₁)))
            (Ψ̃ q' r') ≡ᶠ r'*
  e₂ q' r' q'* r'* h₁ h₂ =
    dco-same (suc k) _ r'* r'
             (dco-∘ (suc k) _ (Ψ̃ q' r') r'
                    (dco-coe (suc k) {Γ = ext (suc k) Γ₀ A₀} {P₀} (apᶠ (λ z → _,_ {B = DSk (suc k) Γ₀ A₀ σ'} sΓ z) (e₁ q' r' q'* h₁))
                             (Ψ̃ q' r'))
                    (dΨ q' r'))
             h₂

  -- The bases.
  d₀' = dsk (suc k) Δ₀ A'₀ a'₀ σ' s₀
  r₀' = reflD (suc k) Δ₀ A'₀ a'₀ σ' s₀
  d₀ = dsk (suc k) Γ₀ A₀ a₀ σ' sΓ
  r₀ = reflD (suc k) Γ₀ A₀ a₀ σ' sΓ
  hd₀ : DCo (suc k) {Γ = Γ₀} {Δ₀} {A₀} {A'₀} {suc k} {σ'} {sΓ} {s₀} d₀ d₀'
  hd₀ = dco-base (suc k) σ₀ A₀ a₀ A'₀ a'₀ (fstᵉ eA) (fstᵉ ea) σ' s₀ {sΓ} reflᶠ
  hr₀ : DCo (suc k) {Γ = ext (suc k) Γ₀ A₀} {ext (suc k) Δ₀ A'₀} {P₀} {P'₀} {suc k} {σ'} {sΓ , d₀} {s₀ , d₀'} r₀ r₀'
  hr₀ = dco-reflD (suc k) A₀ a₀ A'₀ a'₀ σ' sΓ s₀ hd₀
  Pyd : sndᵉ A σ' sΓ γ* d₀ ≡ᶠ sndᵉ A' σ' s₀ γ d₀'
  Pyd = symᶠ (Py d₀' d₀ hd₀)
  b₀' = b₀ (suc k) Δ A' a' C' d₁' σ' s₀ γ
  b₀Γ = b₀ (suc k) Γ A a C d₁ σ' sΓ γ*
  -- The comparison, read back at the label.
  q* = snd (fst c*)
  r* = snd c*
  dq : DCo (suc k) {Γ = Γ₀} {Δ₀} {A₀} {A'₀} {suc k} {σ'} {sΓ} {s₀} q* q
  dq = dΦ' c
  dr : DCo (suc k) {Γ = ext (suc k) Γ₀ A₀} {ext (suc k) Δ₀ A'₀} {P₀} {P'₀} {suc k} {σ'} {fst c*} {fst c} r* r
  dr = dΨ' c
  y* = snd (fst x*)
  p* = snd x*

  -- The type of PLeq's instance at the top layer (Conversions.Step13), in
  -- Plab's form.
  PlTy : SSet₁
  PlTy = (q' : DSk (suc k) Δ₀ A'₀ σ' s₀) (r' : DSk (suc k) (ext (suc k) Δ₀ A'₀) P'₀ σ' (s₀ , q')) (y' : sndᵉ A' σ' s₀ γ q')
         (q'* : DSk (suc k) Γ₀ A₀ σ' sΓ) (r'* : DSk (suc k) (ext (suc k) Γ₀ A₀) P₀ σ' (sΓ , q'*)) (y'* : sndᵉ A σ' sΓ γ* q'*)
       → DCo (suc k) {Γ = Γ₀} {Δ₀} {A₀} {A'₀} {suc k} {σ'} {sΓ} {s₀} q'* q'
       → DCo (suc k) {Γ = ext (suc k) Γ₀ A₀} {ext (suc k) Δ₀ A'₀} {P₀} {P'₀} {suc k} {σ'} {sΓ , q'*} {s₀ , q'} r'* r'
       → CoeOf y'* y'
       → Plab (suc k) Δ A' a' σ' (pairCS (suc k) Δ₀ A'₀ σ' s₀ q') (pairCL (suc k) Δ A' σ' s₀ q' γ y') r'
         ≡ᶠ Plab (suc k) Γ A a σ' (pairCS (suc k) Γ₀ A₀ σ' sΓ q'*) (pairCL (suc k) Γ A σ' sΓ q'* γ* y'*) r'*

------------------------------------------------------------------------
-- Labels above level two: Jt's label is the Reedy J (JM.JtF), compared
-- by JDco; the P-labels along PlE (PLeq at the use site).

module JLT (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw (suc (suc k)) d} (σ : CMap (suc (suc k)) Δ Γ) (A : DTw (suc (suc k)) Γ)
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
         (x : LvlR.CL (sndᵉ (DppN (suc (suc k)) Δ A' a')) σ' c)
         (PlE : JLB.PlTy k {d} {Δ} {Γ} σ A a A' a' eA ea X Y C C' eC d₁ d₁' ih hd σ' c x) where
  open JLB k {d} {Δ} {Γ} σ A a A' a' eA ea X Y C C' eC d₁ d₁' ih hd σ' c x

  -- C's labels along eC at JN2N's image, with the boundary lemma.
  CFeq : (q' : DSk (suc k) Δ₀ A'₀ σ' s₀) (r' : DSk (suc k) (ext (suc k) Δ₀ A'₀) P'₀ σ' (s₀ , q'))
         (y' : sndᵉ A' σ' s₀ γ q') (p' : Plab (suc k) Δ A' a' σ' (pairCS (suc k) Δ₀ A'₀ σ' s₀ q') (pairCL (suc k) Δ A' σ' s₀ q' γ y') r')
         (q'* : DSk (suc k) Γ₀ A₀ σ' sΓ) (r'* : DSk (suc k) (ext (suc k) Γ₀ A₀) P₀ σ' (sΓ , q'*))
         (y'' : sndᵉ A σ' sΓ γ* q'*) (p'' : Plab (suc k) Γ A a σ' (pairCS (suc k) Γ₀ A₀ σ' sΓ q'*) (pairCL (suc k) Γ A σ' sΓ q'* γ* y'') r'*)
         (e₁ : Φ̃ q' r' ≡ᶠ q'*)
       → coeᶠ (apᶠ (DSk (suc k) (ext (suc k) Γ₀ A₀) P₀ σ') (apᶠ (λ z → _,_ {B = DSk (suc k) Γ₀ A₀ σ'} sΓ z) e₁)) (Ψ̃ q' r') ≡ᶠ r'*
       → CoeOf y'' y' → CoeOf p'' p'
       → MΔ.CF σ' s₀ γ q' r' y' p' ≡ᶠ MΓ.CF σ' sΓ γ* q'* r'* y'' p''
  CFeq q' r' y' p' .(Φ̃ q' r') .(Ψ̃ q' r') y'' p'' reflᶠ reflᶠ hy' hp' =
    sndᵉ eC σ' c' x' (dsk (suc k) (DppN (suc k) Δ₀ A'₀ a'₀) C'₀ J₀' σ' c')
    ∙ᶠ apᶠ (sndᵉ C σ' c₁ x₁)
           (apᶠ (φ (suc k) {Δ = Dpp₀} {fstᵉ (DppN (suc (suc k)) Γ A a)} G₀ C₀ σ' c')
                  (coeT-dsk (suc k) {Γ = Dpp₀} {C'₀} {fstᵉ (rx (suc (suc k)) G C)} (fstᵉ eC) J₀' σ' c' ∙ᶠ teq-dsk (suc k) ih σ' c')
            ∙ᶠ tx-dsk (suc k) {Δ = Dpp₀} {fstᵉ (DppN (suc (suc k)) Γ A a)} G₀ C₀ J₀ σ' c')
    ∙ᶠ apᶠ (λ z → sndᵉ C σ' c₁ z (dsk (suc k) (DppN (suc k) Γ₀ A₀ a₀) C₀ J₀ σ' c₁))
           (pair≡ (pair≡ reflᶠ (c-∘ hy' (c-inv (hyG c' x')))) (c-∘ hp' (c-inv (hpG c' x'))))
    where
      c' : CS (suc k) (fstᵉ (DppN (suc (suc k)) Δ A' a')) σ'
      c' = (s₀ , q') , r'
      x' : LvlR.CL (sndᵉ (DppN (suc (suc k)) Δ A' a')) σ' c'
      x' = (γ , y') , p'
      c₁ = cmS (suc k) G₀ σ' c'
      x₁ = LvlM.mL (sndᵉ G) σ' c' x'

  hMy : (q' : DSk (suc k) Δ₀ A'₀ σ' s₀) (r' : DSk (suc k) (ext (suc k) Δ₀ A'₀) P'₀ σ' (s₀ , q'))
        (q'* : DSk (suc k) Γ₀ A₀ σ' sΓ) (r'* : DSk (suc k) (ext (suc k) Γ₀ A₀) P₀ σ' (sΓ , q'*))
        (h₁ : DCo (suc k) {Γ = Γ₀} {Δ₀} {A₀} {A'₀} {suc k} {σ'} {sΓ} {s₀} q'* q')
        (h₂ : DCo (suc k) {Γ = ext (suc k) Γ₀ A₀} {ext (suc k) Δ₀ A'₀} {P₀} {P'₀} {suc k} {σ'} {sΓ , q'*} {s₀ , q'} r'* r')
        (y' : sndᵉ A' σ' s₀ γ q')
      → ((p' : Plab (suc k) Δ A' a' σ' (pairCS (suc k) Δ₀ A'₀ σ' s₀ q') (pairCL (suc k) Δ A' σ' s₀ q' γ y') r') → MΔ.CF σ' s₀ γ q' r' y' p')
        ≡ᶠ ((p'' : Plab (suc k) Γ A a σ' (pairCS (suc k) Γ₀ A₀ σ' sΓ q'*) (pairCL (suc k) Γ A σ' sΓ q'* γ* (coeᶠ (Py q' q'* h₁) y')) r'*) → MΓ.CF σ' sΓ γ* q'* r'* (coeᶠ (Py q' q'* h₁) y') p'')
  hMy q' r' q'* r'* h₁ h₂ y' =
    ΠcongL PP (λ p' → CFeq q' r' y' p' q'* r'* (coeᶠ (Py q' q'* h₁) y') (coeᶠ PP p') (e₁ q' r' q'* h₁) (e₂ q' r' q'* r'* h₁ h₂)
                           (c-co (Py q' q'* h₁) y') (c-co PP p'))
    where
      PP = PlE q' r' y' q'* r'* (coeᶠ (Py q' q'* h₁) y') h₁ h₂
                (c-co (Py q' q'* h₁) y')

  hM : (q' : DSk (suc k) Δ₀ A'₀ σ' s₀) (r' : DSk (suc k) (ext (suc k) Δ₀ A'₀) P'₀ σ' (s₀ , q'))
       (q'* : DSk (suc k) Γ₀ A₀ σ' sΓ) (r'* : DSk (suc k) (ext (suc k) Γ₀ A₀) P₀ σ' (sΓ , q'*))
     → DCo (suc k) {Γ = Γ₀} {Δ₀} {A₀} {A'₀} {suc k} {σ'} {sΓ} {s₀} q'* q'
     → DCo (suc k) {Γ = ext (suc k) Γ₀ A₀} {ext (suc k) Δ₀ A'₀} {P₀} {P'₀} {suc k} {σ'} {sΓ , q'*} {s₀ , q'} r'* r'
     → MΔ.M σ' s₀ γ q' r' ≡ᶠ MΓ.M σ' sΓ γ* q'* r'*
  hM q' r' q'* r'* h₁ h₂ = ΠcongL (Py q' q'* h₁) (hMy q' r' q'* r'* h₁ h₂)

  Ppd : (y : sndᵉ A σ' sΓ γ* d₀) → Plab (suc k) Γ A a σ' (pairCS (suc k) Γ₀ A₀ σ' sΓ d₀) (pairCL (suc k) Γ A σ' sΓ d₀ γ* y) r₀ ≡ᶠ Plab (suc k) Δ A' a' σ' (pairCS (suc k) Δ₀ A'₀ σ' s₀ d₀') (pairCL (suc k) Δ A' σ' s₀ d₀' γ (coeᶠ Pyd y)) r₀'
  Ppd y = symᶠ (PlE d₀' r₀' (coeᶠ Pyd y) d₀ r₀ y hd₀ hr₀ (c-inv (c-co Pyd y)))
  hbase : CoeL (MΔ.base σ' s₀ γ b₀') (MΓ.base σ' sΓ γ* b₀Γ)
  hbase =
    cl-λ Pyd (MΓ.base σ' sΓ γ* b₀Γ) (MΔ.base σ' s₀ γ b₀')
         (λ y → cl-λ (Ppd y) (MΓ.base σ' sΓ γ* b₀Γ y) (MΔ.base σ' s₀ γ b₀' (coeᶠ Pyd y))
                     (λ p → cl-of (Jᶠ-rel (Hat (suc k) σ A a A' a' eA ea σ' s₀ γ {sΓ} reflᶠ {γ*} reflᶠ)
                                          (λ y' → Plab (suc k) Δ A' a' σ' (pairCS (suc k) Δ₀ A'₀ σ' s₀ d₀') (pairCL (suc k) Δ A' σ' s₀ d₀' γ y') r₀') (λ y' → Plab (suc k) Γ A a σ' (pairCS (suc k) Γ₀ A₀ σ' sΓ d₀) (pairCL (suc k) Γ A σ' sΓ d₀ γ* y') r₀)
                                          (λ y' → symᶠ (eP (suc k) Δ A' a' σ' s₀ γ y')) (λ y' → symᶠ (eP (suc k) Γ A a σ' sΓ γ* y'))
                                          {C' = MΔ.CF σ' s₀ γ d₀' r₀'} {C = MΓ.CF σ' sΓ γ* d₀ r₀}
                                          (λ y₁ p₁ y₂ p₂ h₁ h₂ → CFeq d₀' r₀' y₁ p₁ d₀ r₀ y₂ p₂ (e₁ d₀' r₀' d₀ hd₀) (e₂ d₀' r₀' d₀ r₀ hd₀ hr₀) h₁ h₂)
                                          {b₀'} {b₀Γ}
                                          (c-∘ (c-co _ _) (c-∘ (c-inv (sndᵉ hd σ' s₀ γ)) (c-inv (c-co _ _))))
                                          (coeᶠ Pyd y) (coeᶠ (Ppd y) p) y p (c-inv (c-co Pyd y)) (c-inv (c-co (Ppd y) p)))))

  jd : CoeL (MΔ.JtF σ' s₀ γ b₀' q r) (MΓ.JtF σ' sΓ γ* b₀Γ q* r*)
  jd = JDco (suc k) σ₀ A₀ a₀ A'₀ a'₀ (fstᵉ eA) (fstᵉ ea) σ' s₀ {sΓ} reflᶠ (MΓ.M σ' sΓ γ*) (MΔ.M σ' s₀ γ) hM hbase
            q r q* r* dq dr
  step₁ : CoeL (MΓ.JtF σ' sΓ γ* b₀Γ q* r* y*) (MΔ.JtF σ' s₀ γ b₀' q r y)
  step₁ = cl-app (Py q q* dq) {F = λ y' → (p' : Plab (suc k) Δ A' a' σ' (pairCS (suc k) Δ₀ A'₀ σ' s₀ q) (pairCL (suc k) Δ A' σ' s₀ q γ y') r) → MΔ.CF σ' s₀ γ q r y' p'}
                 {G = λ y'' → (p'' : Plab (suc k) Γ A a σ' (pairCS (suc k) Γ₀ A₀ σ' sΓ q*) (pairCL (suc k) Γ A σ' sΓ q* γ* y'') r*) → MΓ.CF σ' sΓ γ* q* r* y'' p''}
                 (hMy q r q* r* dq dr) {f = MΔ.JtF σ' s₀ γ b₀' q r} {g = MΓ.JtF σ' sΓ γ* b₀Γ q* r*} (cl-inv jd) y {y*}
                 (c-same {w = y} (c-co (Py q q* dq) y) (hyG c x))
  PP₂ = PlE q r y q* r* y* dq dr (hyG c x)
  step₂ : CoeL (MΓ.JtF σ' sΓ γ* b₀Γ q* r* y* p*) (MΔ.JtF σ' s₀ γ b₀' q r y p)
  step₂ = cl-app PP₂ {F = λ p' → MΔ.CF σ' s₀ γ q r y p'} {G = λ p'' → MΓ.CF σ' sΓ γ* q* r* y* p''}
                 (λ p' → CFeq q r y p' q* r* y* (coeᶠ PP₂ p') (e₁ q r q* dq) (e₂ q r q* r* dq dr) (hyG c x) (c-co PP₂ p'))
                 {f = MΔ.JtF σ' s₀ γ b₀' q r y} {g = MΓ.JtF σ' sΓ γ* b₀Γ q* r* y*} step₁ p {p*} (c-same {w = p} (c-co PP₂ p) (hpG c x))

  -- In JM.JtF's form; Jlab (suc k) reduces to it for k ≥ 2 (JNlabS).
  lab-res : CoeOf (MΔ.JtF σ' s₀ γ b₀' q r y p) (MΓ.JtF σ' sΓ γ* b₀Γ q* r* y* p*)
  lab-res = cl→c (cl-inv step₂)

------------------------------------------------------------------------
-- Labels at level one: NatI's JR (Conversions.Step11.JR-rel).
module JL1 {d : ℕᵉ} {Δ Γ : CTw (suc (suc zero)) d} (σ : CMap (suc (suc zero)) Δ Γ) (A : DTw (suc (suc zero)) Γ)
         (a : DSec (suc (suc zero)) Γ A) (A' : DTw (suc (suc zero)) Δ) (a' : DSec (suc (suc zero)) Δ A')
         (eA : Cv (suc (suc zero)) Δ A' (rx (suc (suc zero)) σ A)) (ea : EaTy (suc (suc zero)) σ A a A' a' eA)
         (X : XTy (suc (suc zero)) σ A A' a') (Y : YTy (suc (suc zero)) σ A a A' a' X)
         (C : DTw (suc (suc zero)) (DppN (suc (suc zero)) Γ A a)) (C' : DTw (suc (suc zero)) (DppN (suc (suc zero)) Δ A' a'))
         (eC : Cv (suc (suc zero)) (DppN (suc (suc zero)) Δ A' a') C' (rx (suc (suc zero)) (JN2N (suc (suc zero)) σ A a A' a' X Y) C))
         (d₁ : DSec (suc (suc zero)) Γ (rx (suc (suc zero)) (reflV (suc (suc zero)) Γ A a) C))
         (d₁' : DSec (suc (suc zero)) Δ (rx (suc (suc zero)) (reflV (suc (suc zero)) Δ A' a') C'))
         (ih : Teq (suc zero) {Γ = fstᵉ (DppN (suc (suc zero)) Δ A' a')}
             {fstᵉ (rx (suc (suc zero)) (JN2N (suc (suc zero)) σ A a A' a' X Y) C)}
             (fstᵉ (coeT (suc (suc zero)) {Γ = DppN (suc (suc zero)) Δ A' a'} {C'} {rx (suc (suc zero)) (JN2N (suc (suc zero)) σ A a A' a' X Y) C}
                         eC (Jt (suc (suc zero)) Δ A' a' C' d₁')))
             (fstᵉ (tx (suc (suc zero)) (JN2N (suc (suc zero)) σ A a A' a' X Y) C (Jt (suc (suc zero)) Γ A a C d₁))))
         (hd : SecRel (suc (suc zero)) σ (rx (suc (suc zero)) (reflV (suc (suc zero)) Γ A a) C) (rx (suc (suc zero)) (reflV (suc (suc zero)) Δ A' a') C') d₁ d₁')
         (σ' : Thᵉ (suc (suc zero)) (suc d)) (c : CS (suc zero) (fstᵉ (DppN (suc (suc zero)) Δ A' a')) σ')
         (x : LvlR.CL (sndᵉ (DppN (suc (suc zero)) Δ A' a')) σ' c) where
  open JLB zero {d} {Δ} {Γ} σ A a A' a' eA ea X Y C C' eC d₁ d₁' ih hd σ' c x

  v₀ v₁ : Thᵉ (suc zero) (suc (suc zero))
  v₀ = keep (skip done)
  v₁ = skip (keep done)
  DppΓ = DppN (suc (suc zero)) Γ A a
  DppΓ₀ = fstᵉ DppΓ

  -- JN2N's vertex labels are coercions (Conversions.Step14.JNlab0's hyG, hpG,
  -- one level down).
  hy0 : (ρ : Thᵉ (suc zero) (suc d)) (x' : LvlR.CL (sndᵉ Dpp₀) ρ tt)
      → CoeOf (snd (fst (LvlM.mL (sndᵉ G₀) ρ tt x'))) (snd (fst x'))
  hy0 ρ x' =
    c-∘ (coeTc zero {Γ = DppN (suc zero) Δ₀ A'₀ a'₀}
               {rx (suc zero) (wkm (suc zero) (ext (suc zero) Δ₀ A'₀) (P (suc zero) Δ₀ A'₀ a'₀)) (rx (suc zero) (wkm (suc zero) Δ₀ A'₀) A'₀)}
               {rx (suc zero) (cm∘ (suc zero) σ₀ (wk2N (suc zero) Δ₀ A'₀ a'₀)) A₀} X₀ (vz1N (suc zero) Δ₀ A'₀ a'₀) ρ tt x')
        (c-∘ (txc zero (wkm (suc zero) (ext (suc zero) Δ₀ A'₀) (P (suc zero) Δ₀ A'₀ a'₀)) (rx (suc zero) (wkm (suc zero) Δ₀ A'₀) A'₀)
                  (vz (suc zero) Δ₀ A'₀) ρ tt x')
             (vzLs zero Δ₀ A'₀ ρ tt (fst x')))
  hp0 : (ρ : Thᵉ (suc zero) (suc d)) (x' : LvlR.CL (sndᵉ Dpp₀) ρ tt)
      → CoeOf (snd (LvlM.mL (sndᵉ G₀) ρ tt x')) (snd x')
  hp0 ρ x' =
    c-∘ (coeTc zero {Γ = DppN (suc zero) Δ₀ A'₀ a'₀}
               {rx (suc zero) (wkm (suc zero) (ext (suc zero) Δ₀ A'₀) (P (suc zero) Δ₀ A'₀ a'₀)) (P (suc zero) Δ₀ A'₀ a'₀)}
               {rx (suc zero) (JN1N (suc zero) σ₀ A₀ A'₀ a'₀ X₀) (P (suc zero) Γ₀ A₀ a₀)} Y₀
               (vz (suc zero) (ext (suc zero) Δ₀ A'₀) (P (suc zero) Δ₀ A'₀ a'₀)) ρ tt x')
        (vzLs zero (ext (suc zero) Δ₀ A'₀) (P (suc zero) Δ₀ A'₀ a'₀) ρ tt x')

  -- The vertex labels at a face of the closure, along JN2N (mL-lab).
  eγ : (v : Thᵉ (suc zero) (suc (suc zero)))
     → fst (fst (LvlM.mL (sndᵉ G₀) (σ' ⊙ᵉ v) tt (LvlR.lab (sndᵉ Dpp₀) σ' c v))) ≡ᶠ LvlR.lab (sndᵉ Γ₀) σ' sΓ v
  eγ v = apᶠ (λ w → fst (fst w)) (LvlM.mL-lab (sndᵉ G₀) σ' c v reflᶠ)

  -- C's vertex labels at the faces (JR's vertex motives), at related
  -- values and paths.
  hC : (v : Thᵉ (suc zero) (suc (suc zero)))
       (z' : sndᵉ A'₀ (σ' ⊙ᵉ v) tt (LvlR.lab (sndᵉ Δ₀) σ' s₀ v) tt) (p' : sndᵉ a'₀ (σ' ⊙ᵉ v) tt (LvlR.lab (sndᵉ Δ₀) σ' s₀ v) ≡ z')
       (z : sndᵉ A₀ (σ' ⊙ᵉ v) tt (LvlR.lab (sndᵉ Γ₀) σ' sΓ v) tt) (p : sndᵉ a₀ (σ' ⊙ᵉ v) tt (LvlR.lab (sndᵉ Γ₀) σ' sΓ v) ≡ z)
     → CoeOf z z' → CoeOf p p'
     → sndᵉ C'₀ (σ' ⊙ᵉ v) tt ((LvlR.lab (sndᵉ Δ₀) σ' s₀ v , z') , p') tt
       ≡ᶠ sndᵉ C₀ (σ' ⊙ᵉ v) tt ((LvlR.lab (sndᵉ Γ₀) σ' sΓ v , z) , p) tt
  hC v z' p' z p hz hp =
    HAt zero {Δ = Dpp₀} {DppΓ₀} G₀ C₀ C'₀ (fstᵉ eC) (σ' ⊙ᵉ v) tt ((LvlR.lab (sndᵉ Δ₀) σ' s₀ v , z') , p') {tt} reflᶠ
        {(LvlR.lab (sndᵉ Γ₀) σ' sΓ v , z) , p}
        (pair≡ (pair≡ (eγ v) (c-∘ hz (c-inv (hy0 (σ' ⊙ᵉ v) ((LvlR.lab (sndᵉ Δ₀) σ' s₀ v , z') , p')))))
               (c-∘ hp (c-inv (hp0 (σ' ⊙ᵉ v) ((LvlR.lab (sndᵉ Δ₀) σ' s₀ v , z') , p')))))
        tt tt ttᵉ

  -- C's labels at JN2N's image (JR's edge motive), with the boundary
  -- lemma, at related skeleta.
  CFe : (q' : DSk (suc zero) Δ₀ A'₀ σ' s₀) (r' : DSk (suc zero) (ext (suc zero) Δ₀ A'₀) P'₀ σ' (s₀ , q'))
        (y' : sndᵉ A' σ' s₀ γ q') (p' : Plab (suc zero) Δ A' a' σ' (s₀ , q') (γ , y') r')
        (k' : DSk (suc zero) Dpp₀ C'₀ σ' ((s₀ , q') , r'))
        (q'* : DSk (suc zero) Γ₀ A₀ σ' sΓ) (r'* : DSk (suc zero) (ext (suc zero) Γ₀ A₀) P₀ σ' (sΓ , q'*))
        (y'' : sndᵉ A σ' sΓ γ* q'*) (p'' : Plab (suc zero) Γ A a σ' (sΓ , q'*) (γ* , y'') r'*)
        (k'' : DSk (suc zero) DppΓ₀ C₀ σ' ((sΓ , q'*) , r'*))
        (e₁ : Φ̃ q' r' ≡ᶠ q'*)
      → coeᶠ (apᶠ (DSk (suc zero) (ext (suc zero) Γ₀ A₀) P₀ σ') (apᶠ (λ z → _,_ {B = DSk (suc zero) Γ₀ A₀ σ'} sΓ z) e₁)) (Ψ̃ q' r') ≡ᶠ r'*
      → CoeOf y'' y' → CoeOf p'' p'
      → DCo (suc zero) {Γ = DppΓ₀} {Dpp₀} {C₀} {C'₀} {suc zero} {σ'} {(sΓ , q'*) , r'*} {(s₀ , q') , r'} k'' k'
      → sndᵉ C' σ' ((s₀ , q') , r') ((γ , y') , p') k' ≡ᶠ sndᵉ C σ' ((sΓ , q'*) , r'*) ((γ* , y'') , p'') k''
  CFe q' r' y' p' k' .(Φ̃ q' r') .(Ψ̃ q' r') y'' p'' k'' reflᶠ reflᶠ hy' hp' hk =
    HAt (suc zero) {Δ = Dpp} {DppΓ} G C C' eC σ' ((s₀ , q') , r') ((γ , y') , p') reflᶠ
        (pair≡ (pair≡ reflᶠ (c-∘ hy' (c-inv (hyG ((s₀ , q') , r') ((γ , y') , p')))))
               (c-∘ hp' (c-inv (hpG ((s₀ , q') , r') ((γ , y') , p')))))
        k' k'' hk

  -- The lower J's skeleta along the morphism are levelwise coercions.
  hSK' : (c' : CS (suc zero) Dpp₀ σ')
       → DCo (suc zero) {Γ = DppΓ₀} {Dpp₀} {C₀} {C'₀} {suc zero} {σ'} {cmS (suc zero) G₀ σ' c'} {c'}
             (dsk (suc zero) DppΓ₀ C₀ J₀ σ' (cmS (suc zero) G₀ σ' c')) (dsk (suc zero) Dpp₀ C'₀ J₀' σ' c')
  hSK' c' =
    dco-∘ (suc zero) {Γ = DppΓ₀} {Dpp₀} {Dpp₀} {C₀} {fstᵉ (rx (suc (suc zero)) G C)} {C'₀} {suc zero} {σ'}
          {cmS (suc zero) G₀ σ' c'} {c'} {c'} (dsk (suc zero) DppΓ₀ C₀ J₀ σ' (cmS (suc zero) G₀ σ' c')) w
          (dsk (suc zero) Dpp₀ C'₀ J₀' σ' c')
          (dco-eq (suc zero) {Γ = DppΓ₀} {Dpp₀} {C₀} {fstᵉ (rx (suc (suc zero)) G C)} {suc zero} {σ'} {cmS (suc zero) G₀ σ' c'} {c'} w
                  (symᶠ (tx-dsk (suc zero) {Δ = Dpp₀} {DppΓ₀} G₀ C₀ J₀ σ' c'))
                  (dco-φ (suc zero) {Δ = Dpp₀} {DppΓ₀} G₀ C₀ σ' c' w))
          (dco-eq (suc zero) {Γ = Dpp₀} {Dpp₀} {fstᵉ (rx (suc (suc zero)) G C)} {C'₀} {suc zero} {σ'} {c'} {c'}
                  (dsk (suc zero) Dpp₀ C'₀ J₀' σ' c')
                  (symᶠ (coeT-dsk (suc zero) {Γ = Dpp₀} {C'₀} {fstᵉ (rx (suc (suc zero)) G C)} (fstᵉ eC) J₀' σ' c'
                         ∙ᶠ teq-dsk (suc zero) ih σ' c'))
                  (dco-cvS (suc zero) {Γ = Dpp₀} {C'₀} {fstᵉ (rx (suc (suc zero)) G C)} (fstᵉ eC) σ' c'
                           (dsk (suc zero) Dpp₀ C'₀ J₀' σ' c')))
    where w = dsk (suc zero) Dpp₀ (fstᵉ (rx (suc (suc zero)) G C)) (tx (suc zero) G₀ C₀ J₀) σ' c'

  SKat : (q' : DSk (suc zero) Δ₀ A'₀ σ' s₀) (r' : DSk (suc zero) (ext (suc zero) Δ₀ A'₀) P'₀ σ' (s₀ , q'))
         (q'* : DSk (suc zero) Γ₀ A₀ σ' sΓ) (r'* : DSk (suc zero) (ext (suc zero) Γ₀ A₀) P₀ σ' (sΓ , q'*))
         (e₁ : Φ̃ q' r' ≡ᶠ q'*)
       → coeᶠ (apᶠ (DSk (suc zero) (ext (suc zero) Γ₀ A₀) P₀ σ') (apᶠ (λ z → _,_ {B = DSk (suc zero) Γ₀ A₀ σ'} sΓ z) e₁)) (Ψ̃ q' r') ≡ᶠ r'*
       → DCo (suc zero) {Γ = DppΓ₀} {Dpp₀} {C₀} {C'₀} {suc zero} {σ'} {(sΓ , q'*) , r'*} {(s₀ , q') , r'}
             (dsk (suc zero) DppΓ₀ C₀ J₀ σ' ((sΓ , q'*) , r'*)) (dsk (suc zero) Dpp₀ C'₀ J₀' σ' ((s₀ , q') , r'))
  SKat q' r' .(Φ̃ q' r') .(Ψ̃ q' r') reflᶠ reflᶠ = hSK' ((s₀ , q') , r')

  hSK = SKat d₀' r₀' d₀ r₀ (e₁ d₀' r₀' d₀ hd₀) (e₂ d₀' r₀' d₀ r₀ hd₀ hr₀)

  lab-res : CoeOf (Jlab (suc zero) Δ A' a' C' d₁' σ' c x) (Jlab (suc zero) Γ A a C d₁ σ' c* x*)
  lab-res =
    JR-rel (sndᵉ hd₀ v₀) (sndᵉ hd₀ v₁)
           (λ x₁' x₂' x₁ x₂ c₁ c₂ → Py (tt , (x₁' , (x₂' , tt))) (tt , (x₁ , (x₂ , tt))) (ttᵉ ,ᵉ two c₁ c₂))
           (Hat (suc zero) {Δ = Δ} {Γ} σ A a A' a' eA ea σ' s₀ γ {sΓ} reflᶠ {γ*} reflᶠ)
           (hC v₀) (hC v₁)
           (λ y₁' y₂' yᵣ' q₁' q₂' qᵣ' c₁' c₂' y₁ y₂ yᵣ q₁ q₂ qᵣ c₁ c₂ hy₁ hy₂ hyᵣ hq₁ hq₂ hqᵣ hc₁ hc₂ →
              CFe (tt , (y₁' , (y₂' , tt))) (tt , (q₁' , (q₂' , tt))) yᵣ' qᵣ' (tt , (c₁' , (c₂' , tt)))
                  (tt , (y₁ , (y₂ , tt))) (tt , (q₁ , (q₂ , tt))) yᵣ qᵣ (tt , (c₁ , (c₂ , tt)))
                  (e₁ (tt , (y₁' , (y₂' , tt))) (tt , (q₁' , (q₂' , tt))) (tt , (y₁ , (y₂ , tt))) (ttᵉ ,ᵉ two hy₁ hy₂))
                  (e₂ (tt , (y₁' , (y₂' , tt))) (tt , (q₁' , (q₂' , tt))) (tt , (y₁ , (y₂ , tt))) (tt , (q₁ , (q₂ , tt)))
                      (ttᵉ ,ᵉ two hy₁ hy₂) (ttᵉ ,ᵉ two hq₁ hq₂))
                  hyᵣ hqᵣ (ttᵉ ,ᵉ two hc₁ hc₂))
           (c-inv (sndᵉ hSK v₀)) (c-inv (sndᵉ hSK v₁))
           (c-∘ (c-co _ _) (c-∘ (c-inv (sndᵉ hd σ' s₀ γ)) (c-inv (c-co _ _))))
           (fst (snd r)) (fst (snd (snd r))) p (fst (snd r*)) (fst (snd (snd r*))) p*
           (sndᵉ dq v₀) (sndᵉ dq v₁) (hyG c x) (sndᵉ dr v₀) (sndᵉ dr v₁) (hpG c x)
