{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- The lifting of an isomorphism of contexts to extended contexts is an
-- isomorphism.
--
-- No face is involved.  For f : Δ → Γ, g : Γ → Δ, a type B over Γ, and any
-- conversion e : B ≈ B [f] [g] (cvBack gives one when f ∘ g ≈s id):
--
--   upSec  f ∘ g ≈s id  →  f ↑ ∘ (g ↑ ∘ χc e) ≈s id   (on Γ ▷ B)
--   upRet  g ∘ f ≈s id  →  g ↑ ∘ (χc e ∘ f ↑) ≈s id   (on Δ ▷ B [f])
--
-- so the lifting of an isomorphism is an isomorphism up to ≈s, with
-- inverse g ↑ ∘ χc e.  FaceRestriction.Step25 uses them for the object
-- context's comparison ι𝕆 (f = ιε, g = ιε⁻¹).
--
-- Both as Conversions.Step31.χχ: ↑-def (upDef), ,∘ (pm∘), ,C (pmC) along a
-- relation of skeleton maps, then η (ηs).  The skeleton maps:
--   wkUp   wk ∘ f ↑ ≈s f ∘ wk      (upDef, then wkPm);
--   wkχc   wk ∘ χc e ≈s wk         (χmc, then wkPm at χm's pairing);
-- and the term relation (tmSec, tmRet) by recursion on k, one c-same
-- per label: both sides are coercions of the given label's second
-- component (coeTc, txc, vzLs; snd∘Lc, sndupLc, sndχcLc).
------------------------------------------------------------------------

module Cayley.Comparison.Model.FaceRestriction.Step24 where

open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc)
open import Cayley.Comparison.Model.OuterSigma using (_,ᵉ_ ; fstᵉ ; sndᵉ)
open import Cayley.Comparison.Model.Contexts using (CTw ; DTw)
open import Cayley.Comparison.Model.Terms using (ext)
open import Cayley.Comparison.Model.Reindexing using (CMap ; cmS ; rx ; module LvlM ; c-co ; c-∘ ; c-same)
open import Cayley.Comparison.Model.Substitution using (wkm ; vz ; tx)
open import Cayley.Comparison.Model.MapComposition using (idm ; cm∘ ; upm)
open import Cayley.Comparison.Model.Conversions.Base using (Cv ; cv-sym ; cv-trans ; coeT)
open import Cayley.Comparison.Model.Conversions.Relations using (Seq ; Teq ; rxEq)
open import Cayley.Comparison.Model.Conversions.Step01 using (compT ; idT ; seq-refl ; seq-sym ; seq-trans ; id∘ ; ∘assoc)
open import Cayley.Comparison.Model.Conversions.Step02 using (rxCv ; wkPm)
open import Cayley.Comparison.Model.Conversions.Step03 using (∘C ; pm∘ ; pmC ; ηs ; upDef ; vzLs ; snd∘Lc ; sndupLc)
open import Cayley.Comparison.Model.Conversions.Step04 using (coeTc ; txc)
open import Cayley.Comparison.Model.Conversions.Step22 using (χc ; χcL)
open import Cayley.Comparison.Model.Conversions.Step35 using (χmc ; sndχcLc)

------------------------------------------------------------------------
-- The skeleton-map relations.

wkUp : (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw k d} (f : CMap k Δ Γ) (A : DTw k Γ)
     → Seq k (cm∘ k (wkm k Γ A) (upm k f A)) (cm∘ k f (wkm k Δ (rx k f A)))
wkUp k {Δ = Δ} {Γ} f A =
  seq-trans k (∘C k (seq-refl k (wkm k Γ A)) (upDef k f A e)) (wkPm k (cm∘ k f W) A (coeT k e (vz k Δ R)))
  where
    R = rx k f A
    W = wkm k Δ R
    e = cv-sym k {Γ = ext k Δ R} {rx k (cm∘ k f W) A} {rx k W R} (compT k f W A)

wkχc : (k : ℕᵉ) {d : ℕᵉ} {Γ : CTw k d} {A B : DTw k Γ} (e : Cv k Γ A B)
     → Seq k (cm∘ k (wkm k Γ B) (χc k {Γ = Γ} {A} {B} e)) (wkm k Γ A)
wkχc k {Γ = Γ} {A} {B} e =
  seq-trans k (∘C k (seq-refl k (wkm k Γ B)) (seq-sym k (χmc k {Γ = Γ} {A} {B} e)))
              (wkPm k W B (coeT k {Γ = ext k Γ A} {rx k W A} {rx k W B} (rxCv k W {A} {B} e) (vz k Γ A)))
  where
    W = wkm k Γ A

-- A conversion B ≈ B [f] [g] when f ∘ g ≈s id.
cvBack : (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw k d} (f : CMap k Δ Γ) (g : CMap k Γ Δ) (B : DTw k Γ)
       → Seq k (cm∘ k f g) (idm k Γ) → Cv k Γ B (rx k g (rx k f B))
cvBack k {Γ = Γ} f g B hfg =
  cv-sym k {Γ = Γ} {rx k g (rx k f B)} {B}
    (cv-trans k {Γ = Γ} {rx k g (rx k f B)} {rx k (cm∘ k f g) B} {B}
       (cv-sym k {Γ = Γ} {rx k (cm∘ k f g) B} {rx k g (rx k f B)} (compT k f g B))
       (cv-trans k {Γ = Γ} {rx k (cm∘ k f g) B} {rx k (idm k Γ) B} {B} (rxEq k hfg B) (idT k Γ B)))

------------------------------------------------------------------------
-- f ↑ ∘ (g ↑ ∘ χc e) ≈s id.

module Sec (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw k d} (f : CMap k Δ Γ) (g : CMap k Γ Δ) (B : DTw k Γ)
           (e : Cv k Γ B (rx k g (rx k f B))) (hfg : Seq k (cm∘ k f g) (idm k Γ)) where
  R = rx k f B
  RR = rx k g R
  WΔ = wkm k Δ R
  WΓ = wkm k Γ B
  WΓ' = wkm k Γ RR
  χ = χc k {Γ = Γ} {B} {RR} e
  V = cm∘ k (upm k g R) χ
  fW = cm∘ k f WΔ
  e₁ : Cv k (ext k Δ R) (rx k WΔ R) (rx k fW B)
  e₁ = cv-sym k {Γ = ext k Δ R} {rx k fW B} {rx k WΔ R} (compT k f WΔ B)
  t₁ = coeT k {Γ = ext k Δ R} {rx k WΔ R} {rx k fW B} e₁ (vz k Δ R)
  e₂ : Cv k (ext k Γ B) (rx k V (rx k fW B)) (rx k (cm∘ k fW V) B)
  e₂ = cv-sym k {Γ = ext k Γ B} {rx k (cm∘ k fW V) B} {rx k V (rx k fW B)} (compT k fW V B)
  T₂ = tx k V (rx k fW B) t₁
  t₂ = coeT k {Γ = ext k Γ B} {rx k V (rx k fW B)} {rx k (cm∘ k fW V) B} e₂ T₂

  hA : Seq k (cm∘ k WΔ V) (cm∘ k (cm∘ k WΔ (upm k g R)) χ)
  hA = seq-sym k (∘assoc k WΔ (upm k g R) χ)
  hB : Seq k (cm∘ k (cm∘ k WΔ (upm k g R)) χ) (cm∘ k (cm∘ k g WΓ') χ)
  hB = ∘C k (wkUp k g R) (seq-refl k χ)
  hC : Seq k (cm∘ k (cm∘ k g WΓ') χ) (cm∘ k g (cm∘ k WΓ' χ))
  hC = ∘assoc k g WΓ' χ
  hD : Seq k (cm∘ k g (cm∘ k WΓ' χ)) (cm∘ k g WΓ)
  hD = ∘C k (seq-refl k g) (wkχc k {Γ = Γ} {B} {RR} e)
  hWV : Seq k (cm∘ k WΔ V) (cm∘ k g WΓ)
  hWV = seq-trans k hA (seq-trans k hB (seq-trans k hC hD))

  sA : Seq k (cm∘ k fW V) (cm∘ k f (cm∘ k WΔ V))
  sA = ∘assoc k f WΔ V
  sB : Seq k (cm∘ k f (cm∘ k WΔ V)) (cm∘ k f (cm∘ k g WΓ))
  sB = ∘C k (seq-refl k f) hWV
  sC : Seq k (cm∘ k f (cm∘ k g WΓ)) (cm∘ k (cm∘ k f g) WΓ)
  sC = seq-sym k (∘assoc k f g WΓ)
  sD : Seq k (cm∘ k (cm∘ k f g) WΓ) (cm∘ k (idm k Γ) WΓ)
  sD = ∘C k hfg (seq-refl k WΓ)
  hS : Seq k (cm∘ k fW V) WΓ
  hS = seq-trans k sA (seq-trans k sB (seq-trans k sC (seq-trans k sD (id∘ k WΓ))))

  E : Cv k (ext k Γ B) (rx k (cm∘ k fW V) B) (rx k WΓ B)
  E = rxEq k hS B

tmSec : (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw k d} (f : CMap k Δ Γ) (g : CMap k Γ Δ) (B : DTw k Γ)
        (e : Cv k Γ B (rx k g (rx k f B))) (hfg : Seq k (cm∘ k f g) (idm k Γ))
      → Teq k {Γ = ext k Γ B} {rx k (wkm k Γ B) B}
            (coeT k {Γ = ext k Γ B} {rx k (cm∘ k (Sec.fW k f g B e hfg) (Sec.V k f g B e hfg)) B} {rx k (wkm k Γ B) B}
                  (Sec.E k f g B e hfg) (Sec.t₂ k f g B e hfg))
            (vz k Γ B)
tmSec zero    f g B e hfg = record {}
tmSec (suc k) {Δ = Δ} {Γ} f g B e hfg = tmSec k (fstᵉ f) (fstᵉ g) (fstᵉ B) (fstᵉ e) (fstᵉ hfg) ,ᵉ
  (λ σ s x → c-same
     (c-∘ (c-co _ _)
     (c-∘ (coeTc k {Γ = ext (suc k) Γ B} {rx (suc k) (cm∘ (suc k) S.fW S.V) B} {rx (suc k) S.WΓ B} S.E S.t₂ σ s x)
     (c-∘ (coeTc k {Γ = ext (suc k) Γ B} {rx (suc k) S.V (rx (suc k) S.fW B)} {rx (suc k) (cm∘ (suc k) S.fW S.V) B} S.e₂ S.T₂ σ s x)
     (c-∘ (txc k S.V (rx (suc k) S.fW B) S.t₁ σ s x)
     (c-∘ (coeTc k {Γ = ext (suc k) Δ S.R} {rx (suc k) S.WΔ S.R} {rx (suc k) S.fW B} S.e₁ (vz (suc k) Δ S.R)
                 σ (cmS k (fstᵉ S.V) σ s) (LvlM.mL (sndᵉ S.V) σ s x))
     (c-∘ (vzLs k Δ S.R σ (cmS k (fstᵉ S.V) σ s) (LvlM.mL (sndᵉ S.V) σ s x))
     (c-∘ (snd∘Lc k (upm (suc k) g S.R) S.χ σ s x)
     (c-∘ (sndupLc k g S.R σ (cmS k (fstᵉ S.χ) σ s) (χcL k e σ s x))
          (sndχcLc k {Γ = Γ} {B} {S.RR} e σ s x)))))))))
     (vzLs k Γ B σ s x))
  where
    module S = Sec (suc k) f g B e hfg

upSec : (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw k d} (f : CMap k Δ Γ) (g : CMap k Γ Δ) (B : DTw k Γ)
        (e : Cv k Γ B (rx k g (rx k f B))) (hfg : Seq k (cm∘ k f g) (idm k Γ))
      → Seq k (cm∘ k (upm k f B) (cm∘ k (upm k g (rx k f B)) (χc k {Γ = Γ} {B} {rx k g (rx k f B)} e))) (idm k (ext k Γ B))
upSec k {Δ = Δ} {Γ} f g B e hfg =
  seq-trans k (∘C k (upDef k f B e₁) (seq-refl k V))
    (seq-trans k (pm∘ k fW B t₁ V e₂)
      (seq-trans k (pmC k hS B {t₂} {vz k Γ B} (tmSec k f g B e hfg)) (seq-sym k (ηs k Γ B))))
  where open Sec k f g B e hfg

------------------------------------------------------------------------
-- g ↑ ∘ (χc e ∘ f ↑) ≈s id.

module Ret (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw k d} (f : CMap k Δ Γ) (g : CMap k Γ Δ) (B : DTw k Γ)
           (e : Cv k Γ B (rx k g (rx k f B))) (hgf : Seq k (cm∘ k g f) (idm k Δ)) where
  R = rx k f B
  RR = rx k g R
  WΔ = wkm k Δ R
  WΓ = wkm k Γ B
  WΓ' = wkm k Γ RR
  χ = χc k {Γ = Γ} {B} {RR} e
  U = cm∘ k χ (upm k f B)
  gW = cm∘ k g WΓ'
  e₃ : Cv k (ext k Γ RR) (rx k WΓ' RR) (rx k gW R)
  e₃ = cv-sym k {Γ = ext k Γ RR} {rx k gW R} {rx k WΓ' RR} (compT k g WΓ' R)
  t₃ = coeT k {Γ = ext k Γ RR} {rx k WΓ' RR} {rx k gW R} e₃ (vz k Γ RR)
  e₄ : Cv k (ext k Δ R) (rx k U (rx k gW R)) (rx k (cm∘ k gW U) R)
  e₄ = cv-sym k {Γ = ext k Δ R} {rx k (cm∘ k gW U) R} {rx k U (rx k gW R)} (compT k gW U R)
  T₄ = tx k U (rx k gW R) t₃
  t₄ = coeT k {Γ = ext k Δ R} {rx k U (rx k gW R)} {rx k (cm∘ k gW U) R} e₄ T₄

  kA : Seq k (cm∘ k WΓ' U) (cm∘ k (cm∘ k WΓ' χ) (upm k f B))
  kA = seq-sym k (∘assoc k WΓ' χ (upm k f B))
  kB : Seq k (cm∘ k (cm∘ k WΓ' χ) (upm k f B)) (cm∘ k WΓ (upm k f B))
  kB = ∘C k (wkχc k {Γ = Γ} {B} {RR} e) (seq-refl k (upm k f B))
  hWU : Seq k (cm∘ k WΓ' U) (cm∘ k f WΔ)
  hWU = seq-trans k kA (seq-trans k kB (wkUp k f B))

  sA : Seq k (cm∘ k gW U) (cm∘ k g (cm∘ k WΓ' U))
  sA = ∘assoc k g WΓ' U
  sB : Seq k (cm∘ k g (cm∘ k WΓ' U)) (cm∘ k g (cm∘ k f WΔ))
  sB = ∘C k (seq-refl k g) hWU
  sC : Seq k (cm∘ k g (cm∘ k f WΔ)) (cm∘ k (cm∘ k g f) WΔ)
  sC = seq-sym k (∘assoc k g f WΔ)
  sD : Seq k (cm∘ k (cm∘ k g f) WΔ) (cm∘ k (idm k Δ) WΔ)
  sD = ∘C k hgf (seq-refl k WΔ)
  hS : Seq k (cm∘ k gW U) WΔ
  hS = seq-trans k sA (seq-trans k sB (seq-trans k sC (seq-trans k sD (id∘ k WΔ))))

  E : Cv k (ext k Δ R) (rx k (cm∘ k gW U) R) (rx k WΔ R)
  E = rxEq k hS R

tmRet : (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw k d} (f : CMap k Δ Γ) (g : CMap k Γ Δ) (B : DTw k Γ)
        (e : Cv k Γ B (rx k g (rx k f B))) (hgf : Seq k (cm∘ k g f) (idm k Δ))
      → Teq k {Γ = ext k Δ (rx k f B)} {rx k (wkm k Δ (rx k f B)) (rx k f B)}
            (coeT k {Γ = ext k Δ (rx k f B)} {rx k (cm∘ k (Ret.gW k f g B e hgf) (Ret.U k f g B e hgf)) (rx k f B)}
                  {rx k (wkm k Δ (rx k f B)) (rx k f B)}
                  (Ret.E k f g B e hgf) (Ret.t₄ k f g B e hgf))
            (vz k Δ (rx k f B))
tmRet zero    f g B e hgf = record {}
tmRet (suc k) {Δ = Δ} {Γ} f g B e hgf = tmRet k (fstᵉ f) (fstᵉ g) (fstᵉ B) (fstᵉ e) (fstᵉ hgf) ,ᵉ
  (λ σ s x → c-same
     (c-∘ (c-co _ _)
     (c-∘ (coeTc k {Γ = ext (suc k) Δ S.R} {rx (suc k) (cm∘ (suc k) S.gW S.U) S.R} {rx (suc k) S.WΔ S.R} S.E S.t₄ σ s x)
     (c-∘ (coeTc k {Γ = ext (suc k) Δ S.R} {rx (suc k) S.U (rx (suc k) S.gW S.R)} {rx (suc k) (cm∘ (suc k) S.gW S.U) S.R} S.e₄ S.T₄ σ s x)
     (c-∘ (txc k S.U (rx (suc k) S.gW S.R) S.t₃ σ s x)
     (c-∘ (coeTc k {Γ = ext (suc k) Γ S.RR} {rx (suc k) S.WΓ' S.RR} {rx (suc k) S.gW S.R} S.e₃ (vz (suc k) Γ S.RR)
                 σ (cmS k (fstᵉ S.U) σ s) (LvlM.mL (sndᵉ S.U) σ s x))
     (c-∘ (vzLs k Γ S.RR σ (cmS k (fstᵉ S.U) σ s) (LvlM.mL (sndᵉ S.U) σ s x))
     (c-∘ (snd∘Lc k S.χ (upm (suc k) f B) σ s x)
     (c-∘ (sndχcLc k {Γ = Γ} {B} {S.RR} e σ (cmS k (fstᵉ (upm (suc k) f B)) σ s) (LvlM.mL (sndᵉ (upm (suc k) f B)) σ s x))
          (sndupLc k f B σ s x)))))))))
     (vzLs k Δ S.R σ s x))
  where
    module S = Ret (suc k) f g B e hgf

upRet : (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw k d} (f : CMap k Δ Γ) (g : CMap k Γ Δ) (B : DTw k Γ)
        (e : Cv k Γ B (rx k g (rx k f B))) (hgf : Seq k (cm∘ k g f) (idm k Δ))
      → Seq k (cm∘ k (upm k g (rx k f B)) (cm∘ k (χc k {Γ = Γ} {B} {rx k g (rx k f B)} e) (upm k f B)))
              (idm k (ext k Δ (rx k f B)))
upRet k {Δ = Δ} {Γ} f g B e hgf =
  seq-trans k (∘C k (upDef k g R e₃) (seq-refl k U))
    (seq-trans k (pm∘ k gW R t₃ U e₄)
      (seq-trans k (pmC k hS R {t₄} {vz k Δ R} (tmRet k f g B e hgf)) (seq-sym k (ηs k Δ R))))
  where open Ret k f g B e hgf
