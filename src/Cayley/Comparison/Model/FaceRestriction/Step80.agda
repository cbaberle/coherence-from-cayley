{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- The maps between twice extended contexts, and the conversions, that
-- compare two J-terms along a comparison of their contexts.
--
-- No face is involved.
--
-- The recursion's J clause compares Jt over the face's data Γ′, A′, a′ (a
-- comparison ι : Γ′ → RΓ, eA : A′ ≈ RA [ι]) with Jt over the restricted data
-- RΓ, RA, ra, along the simplicial model's JN (Conversions.Step36.JNt: Jt
-- along JN₂ = ⟨⟨ι ∘ wk², coe X vz⟩ , coe Y vz⟩).  The face's context map of
-- the based path space is FaceRestriction.Step45's step twice,
-- x₂ = j₂ ∘ (x₁ ↑ ∘ χm eI) with x₁ = j₁ ∘ (ι ↑ ∘ χm eA), and
-- FaceRestriction.Step76's map is ιJg = j₂ ∘ (j₁ ↑ ∘ χc e); here j₁, j₂ (the
-- face's ι▷ twice) are any maps.  Every conversion is free.
--
--   XJ       an X for JN (wk², rxCv, compT, ∘assoc);
--   seq1     x₁ ∘ wk ≈s j₁ ∘ JN₁ (upχNF, ,∘, ,C along ∘assoc);
--   YJ       a Y for JN (eI, compT, seq1, e);
--   seq2G    x₂ ≈s ιJg ∘ JN₂, for any X, Y (upχNF and ,C along seq1 on
--            the left; χmc, upχPm on the right; the variables' coercions
--            compared by coe-coe′);
--   idUp     id ↑ ∘ χm e ≈s id (upχNF, ,C along id∘, η);
--   hfG      j₁ ≈s j₁ ∘ (id ↑ ∘ χm e₀);
--   eI0      the IdV conversion along hfG;
--   seq0G    ιJg ≈s FaceRestriction.Step45's step twice at ι := id (χmc,
--            upχC along hfG).
--
-- XJ and YJ are abstract: JN, seq2G and the assembly hold for any X, Y.
------------------------------------------------------------------------

module Cayley.Comparison.Model.FaceRestriction.Step80 where

open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ)
open import Cayley.Comparison.Model.Contexts using (CTw ; DTw)
open import Cayley.Comparison.Model.Terms using (ext ; DSec)
open import Cayley.Comparison.Model.Reindexing using (CMap ; rx)
open import Cayley.Comparison.Model.Substitution using (wkm ; vz ; tx)
open import Cayley.Comparison.Model.MapComposition using (idm ; cm∘ ; upm)
open import Cayley.Comparison.Model.BasedPaths using (P)
open import Cayley.Comparison.Model.Conversions.Base using (Cv ; coeT ; cv-sym ; cv-trans)
open import Cayley.Comparison.Model.Conversions.Relations using (Seq ; Teq ; rxEq ; teq-sym ; teq-trans)
open import Cayley.Comparison.Model.Conversions.Step01 using (compT ; seq-refl ; seq-sym ; seq-trans ; id∘ ; ∘id ; ∘assoc)
open import Cayley.Comparison.Model.Conversions.Step02 using (rxCv)
open import Cayley.Comparison.Model.Conversions.Step03 using (pmC ; pm∘ ; ηs ; ∘C)
open import Cayley.Comparison.Model.Conversions.Step05 using (coe-refl′ ; coe-coe′ ; coeC′ ; coeTx)
open import Cayley.Comparison.Model.Conversions.Step25 using (χm)
open import Cayley.Comparison.Model.Conversions.Step22 using (χc)
open import Cayley.Comparison.Model.Conversions.Step35 using (χmc)
open import Cayley.Comparison.Model.Conversions.Step13 using (wk2N ; vz1N ; JN1N ; JN2N)
open import Cayley.Comparison.Model.Conversions.Step14 using (DppN ; XTy ; YTy)
open import Cayley.Comparison.Model.FaceRestriction.Step48 using (coe3m ; upχNF ; upχPm ; upχC)

------------------------------------------------------------------------
-- X, and the first component of the comparison.

abstract
  XJ : (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw k d} (σ : CMap k Δ Γ) (A : DTw k Γ) (A' : DTw k Δ) (a' : DSec k Δ A')
       (eA : Cv k Δ A' (rx k σ A)) → XTy k σ A A' a'
  XJ k {Δ = Δ} {Γ} σ A A' a' eA =
    cv-trans k (rxCv k W₂ (rxCv k W₁ eA))
      (cv-trans k (rxCv k W₂ (cv-sym k (compT k σ W₁ A)))
        (cv-trans k (cv-sym k (compT k (cm∘ k σ W₁) W₂ A)) (rxEq k (∘assoc k σ W₁ W₂) A)))
    where
      W₁ : CMap k (ext k Δ A') Δ
      W₁ = wkm k Δ A'
      W₂ : CMap k (DppN k Δ A' a') (ext k Δ A')
      W₂ = wkm k (ext k Δ A') (P k Δ A' a')

seq1 : (k : ℕᵉ) {d : ℕᵉ} {Γ' RΓ ΓA : CTw k d} (ι : CMap k Γ' RΓ) (RA : DTw k RΓ) {A' : DTw k Γ'}
       (eA : Cv k Γ' A' (rx k ι RA)) (a' : DSec k Γ' A') (j₁ : CMap k (ext k RΓ RA) ΓA) (X : XTy k ι RA A' a')
     → Seq k (cm∘ k (cm∘ k j₁ (cm∘ k (upm k ι RA) (χm k {Γ = Γ'} {A'} {rx k ι RA} eA))) (wkm k (ext k Γ' A') (P k Γ' A' a')))
             (cm∘ k j₁ (JN1N k ι RA A' a' X))
seq1 k {Γ' = Γ'} {RΓ} {ΓA} ι RA {A'} eA a' j₁ X =
  seq-trans k (∘assoc k j₁ L W₂) (∘C k (seq-refl k j₁) s1')
  where
    W₁ = wkm k Γ' A'
    W₂ = wkm k (ext k Γ' A') (P k Γ' A' a')
    V₁ = vz k Γ' A'
    L = cm∘ k (upm k ι RA) (χm k {Γ = Γ'} {A'} {rx k ι RA} eA)
    E₃ : Cv k (ext k Γ' A') (rx k W₁ A') (rx k (cm∘ k ι W₁) RA)
    E₃ = cv-trans k (rxCv k W₁ eA) (cv-sym k (compT k ι W₁ RA))
    e₂ : Cv k (DppN k Γ' A' a') (rx k W₂ (rx k (cm∘ k ι W₁) RA)) (rx k (cm∘ k (cm∘ k ι W₁) W₂) RA)
    e₂ = cv-sym k (compT k (cm∘ k ι W₁) W₂ RA)
    R : Cv k (DppN k Γ' A' a') (rx k (cm∘ k (cm∘ k ι W₁) W₂) RA) (rx k (cm∘ k ι (wk2N k Γ' A' a')) RA)
    R = rxEq k (∘assoc k ι W₁ W₂) RA
    tm : Teq k (coeT k R (coeT k e₂ (tx k W₂ (rx k (cm∘ k ι W₁) RA) (coeT k E₃ V₁)))) (coeT k X (vz1N k Γ' A' a'))
    tm = teq-trans k (coeC′ k R (coeC′ k e₂ (coeTx k W₂ E₃ V₁ (rxCv k W₂ E₃))))
                     (coe3m k (rxCv k W₂ E₃) e₂ R X (tx k W₂ (rx k W₁ A') V₁))
    s1' : Seq k (cm∘ k L W₂) (JN1N k ι RA A' a' X)
    s1' = seq-trans k (∘C k (upχNF k ι RA eA E₃) (seq-refl k W₂))
            (seq-trans k (pm∘ k (cm∘ k ι W₁) RA (coeT k E₃ V₁) W₂ e₂)
              (pmC k (∘assoc k ι W₁ W₂) RA tm))

------------------------------------------------------------------------
-- Y.

abstract
  YJ : (k : ℕᵉ) {d : ℕᵉ} {Γ' RΓ ΓA : CTw k d} (ι : CMap k Γ' RΓ) (RA : DTw k RΓ) (ra : DSec k RΓ RA) {A' : DTw k Γ'}
       (eA : Cv k Γ' A' (rx k ι RA)) (a' : DSec k Γ' A') (j₁ : CMap k (ext k RΓ RA) ΓA) (RP : DTw k ΓA)
       (eI : Cv k (ext k Γ' A') (P k Γ' A' a') (rx k (cm∘ k j₁ (cm∘ k (upm k ι RA) (χm k {Γ = Γ'} {A'} {rx k ι RA} eA))) RP))
       (e : Cv k (ext k RΓ RA) (P k RΓ RA ra) (rx k j₁ RP))
       (X : XTy k ι RA A' a')
     → YTy k ι RA ra A' a' X
  YJ k {Γ' = Γ'} {RΓ} {ΓA} ι RA ra {A'} eA a' j₁ RP eI e X =
    cv-trans k (rxCv k W₂ eI)
      (cv-trans k (cv-sym k (compT k x₁ W₂ RP))
        (cv-trans k (rxEq k (seq1 k ι RA eA a' j₁ X) RP)
          (cv-trans k (compT k j₁ J1 RP) (rxCv k J1 (cv-sym k e)))))
    where
      x₁ : CMap k (ext k Γ' A') ΓA
      x₁ = cm∘ k j₁ (cm∘ k (upm k ι RA) (χm k {Γ = Γ'} {A'} {rx k ι RA} eA))
      W₂ : CMap k (DppN k Γ' A' a') (ext k Γ' A')
      W₂ = wkm k (ext k Γ' A') (P k Γ' A' a')
      J1 : CMap k (DppN k Γ' A' a') (ext k RΓ RA)
      J1 = JN1N k ι RA A' a' X

------------------------------------------------------------------------
-- The context step twice against ιJg ∘ JN₂.

seq2G : (k : ℕᵉ) {d : ℕᵉ} {Γ' RΓ ΓA ΓAP : CTw k d} (ι : CMap k Γ' RΓ) (RA : DTw k RΓ) (ra : DSec k RΓ RA)
        {A' : DTw k Γ'} (eA : Cv k Γ' A' (rx k ι RA)) (a' : DSec k Γ' A')
        (j₁ : CMap k (ext k RΓ RA) ΓA) (RP : DTw k ΓA) (j₂ : CMap k (ext k ΓA RP) ΓAP)
        (eI : Cv k (ext k Γ' A') (P k Γ' A' a') (rx k (cm∘ k j₁ (cm∘ k (upm k ι RA) (χm k {Γ = Γ'} {A'} {rx k ι RA} eA))) RP))
        (e : Cv k (ext k RΓ RA) (P k RΓ RA ra) (rx k j₁ RP))
        (X : XTy k ι RA A' a') (Y : YTy k ι RA ra A' a' X)
      → Seq k (cm∘ k j₂ (cm∘ k (upm k (cm∘ k j₁ (cm∘ k (upm k ι RA) (χm k {Γ = Γ'} {A'} {rx k ι RA} eA))) RP)
                               (χm k {Γ = ext k Γ' A'} {P k Γ' A' a'}
                                   {rx k (cm∘ k j₁ (cm∘ k (upm k ι RA) (χm k {Γ = Γ'} {A'} {rx k ι RA} eA))) RP} eI)))
              (cm∘ k (cm∘ k j₂ (cm∘ k (upm k j₁ RP) (χc k {Γ = ext k RΓ RA} {P k RΓ RA ra} {rx k j₁ RP} e)))
                     (JN2N k ι RA ra A' a' X Y))
seq2G k {Γ' = Γ'} {RΓ} {ΓA} {ΓAP} ι RA ra {A'} eA a' j₁ RP j₂ eI e X Y =
  seq-trans k (∘C k (seq-refl k j₂) (seq-trans k (upχNF k x₁ RP eI E₁) (pmC k s1 RP tm)))
    (seq-sym k (seq-trans k (∘assoc k j₂ U J2)
                 (∘C k (seq-refl k j₂)
                   (seq-trans k (∘C k (∘C k (seq-refl k (upm k j₁ RP)) (seq-sym k (χmc k e))) (seq-refl k J2))
                                (upχPm k j₁ RP e J1 s E₂)))))
  where
    x₁ = cm∘ k j₁ (cm∘ k (upm k ι RA) (χm k {Γ = Γ'} {A'} {rx k ι RA} eA))
    W₂ = wkm k (ext k Γ' A') (P k Γ' A' a')
    V₂ = vz k (ext k Γ' A') (P k Γ' A' a')
    J1 = JN1N k ι RA A' a' X
    J2 = JN2N k ι RA ra A' a' X Y
    U = cm∘ k (upm k j₁ RP) (χc k {Γ = ext k RΓ RA} {P k RΓ RA ra} {rx k j₁ RP} e)
    s : DSec k (DppN k Γ' A' a') (rx k J1 (P k RΓ RA ra))
    s = coeT k Y V₂
    s1 : Seq k (cm∘ k x₁ W₂) (cm∘ k j₁ J1)
    s1 = seq1 k ι RA eA a' j₁ X
    E₁ : Cv k (DppN k Γ' A' a') (rx k W₂ (P k Γ' A' a')) (rx k (cm∘ k x₁ W₂) RP)
    E₁ = cv-trans k (rxCv k W₂ eI) (cv-sym k (compT k x₁ W₂ RP))
    E₂ : Cv k (DppN k Γ' A' a') (rx k J1 (P k RΓ RA ra)) (rx k (cm∘ k j₁ J1) RP)
    E₂ = cv-trans k (rxCv k J1 e) (cv-sym k (compT k j₁ J1 RP))
    Z : Cv k (DppN k Γ' A' a') (rx k W₂ (P k Γ' A' a')) (rx k (cm∘ k j₁ J1) RP)
    Z = cv-trans k E₁ (rxEq k s1 RP)
    tm : Teq k (coeT k (rxEq k s1 RP) (coeT k E₁ V₂)) (coeT k E₂ s)
    tm = teq-trans k (coe-coe′ k E₁ (rxEq k s1 RP) Z V₂) (teq-sym k (coe-coe′ k Y E₂ Z V₂))

------------------------------------------------------------------------
-- ιJg against the context step twice at the identity.

idUp : (k : ℕᵉ) {d : ℕᵉ} (RΓ : CTw k d) (RA : DTw k RΓ) (e₀ : Cv k RΓ RA (rx k (idm k RΓ) RA))
     → Seq k (cm∘ k (upm k (idm k RΓ) RA) (χm k {Γ = RΓ} {RA} {rx k (idm k RΓ) RA} e₀)) (idm k (ext k RΓ RA))
idUp k RΓ RA e₀ =
  seq-trans k (upχNF k (idm k RΓ) RA e₀ E)
    (seq-trans k (pmC k (id∘ k W) RA tm) (seq-sym k (ηs k RΓ RA)))
  where
    W = wkm k RΓ RA
    V = vz k RΓ RA
    E : Cv k (ext k RΓ RA) (rx k W RA) (rx k (cm∘ k (idm k RΓ) W) RA)
    E = cv-trans k (rxCv k W e₀) (cv-sym k (compT k (idm k RΓ) W RA))
    Z : Cv k (ext k RΓ RA) (rx k W RA) (rx k W RA)
    Z = cv-trans k E (rxEq k (id∘ k W) RA)
    tm : Teq k (coeT k (rxEq k (id∘ k W) RA) (coeT k E V)) V
    tm = teq-trans k (coe-coe′ k E (rxEq k (id∘ k W) RA) Z V) (coe-refl′ k Z V)

hfG : (k : ℕᵉ) {d : ℕᵉ} {RΓ ΓA : CTw k d} (RA : DTw k RΓ) (j₁ : CMap k (ext k RΓ RA) ΓA)
      (e₀ : Cv k RΓ RA (rx k (idm k RΓ) RA))
    → Seq k j₁ (cm∘ k j₁ (cm∘ k (upm k (idm k RΓ) RA) (χm k {Γ = RΓ} {RA} {rx k (idm k RΓ) RA} e₀)))
hfG k {RΓ = RΓ} RA j₁ e₀ = seq-sym k (seq-trans k (∘C k (seq-refl k j₁) (idUp k RΓ RA e₀)) (∘id k j₁))

eI0 : (k : ℕᵉ) {d : ℕᵉ} {RΓ ΓA : CTw k d} (RA : DTw k RΓ) (ra : DSec k RΓ RA) (j₁ : CMap k (ext k RΓ RA) ΓA)
      (RP : DTw k ΓA) (e : Cv k (ext k RΓ RA) (P k RΓ RA ra) (rx k j₁ RP)) (e₀ : Cv k RΓ RA (rx k (idm k RΓ) RA))
    → Cv k (ext k RΓ RA) (P k RΓ RA ra)
           (rx k (cm∘ k j₁ (cm∘ k (upm k (idm k RΓ) RA) (χm k {Γ = RΓ} {RA} {rx k (idm k RΓ) RA} e₀))) RP)
eI0 k RA ra j₁ RP e e₀ = cv-trans k e (rxEq k (hfG k RA j₁ e₀) RP)

seq0G : (k : ℕᵉ) {d : ℕᵉ} {RΓ ΓA ΓAP : CTw k d} (RA : DTw k RΓ) (ra : DSec k RΓ RA)
        (j₁ : CMap k (ext k RΓ RA) ΓA) (RP : DTw k ΓA) (j₂ : CMap k (ext k ΓA RP) ΓAP)
        (e : Cv k (ext k RΓ RA) (P k RΓ RA ra) (rx k j₁ RP)) (e₀ : Cv k RΓ RA (rx k (idm k RΓ) RA))
        (eI₀ : Cv k (ext k RΓ RA) (P k RΓ RA ra)
                  (rx k (cm∘ k j₁ (cm∘ k (upm k (idm k RΓ) RA) (χm k {Γ = RΓ} {RA} {rx k (idm k RΓ) RA} e₀))) RP))
      → Seq k (cm∘ k j₂ (cm∘ k (upm k j₁ RP) (χc k {Γ = ext k RΓ RA} {P k RΓ RA ra} {rx k j₁ RP} e)))
              (cm∘ k j₂ (cm∘ k (upm k (cm∘ k j₁ (cm∘ k (upm k (idm k RΓ) RA) (χm k {Γ = RΓ} {RA} {rx k (idm k RΓ) RA} e₀))) RP)
                               (χm k {Γ = ext k RΓ RA} {P k RΓ RA ra}
                                   {rx k (cm∘ k j₁ (cm∘ k (upm k (idm k RΓ) RA) (χm k {Γ = RΓ} {RA} {rx k (idm k RΓ) RA} e₀))) RP}
                                   eI₀)))
seq0G k {RΓ = RΓ} RA ra j₁ RP j₂ e e₀ eI₀ =
  ∘C k (seq-refl k j₂)
    (seq-trans k (∘C k (seq-refl k (upm k j₁ RP)) (seq-sym k (χmc k e)))
                 (upχC k (hfG k RA j₁ e₀) RP e eI₀))
