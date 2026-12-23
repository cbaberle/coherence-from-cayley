{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- Based path types at the faces of dimension ≥ 3 commute with a morphism of
-- based path spaces, up to coercions.
--
-- Here are also the substitutions that occur in the rule JN, and the
-- relation between its base cases.
--
--   PLeq           PF over A′, a′ at a closure and label of Δ is PF over
--                  A, a at f's image (along any paths), at DCo-related
--                  points and a coerced label: JDco at PF's motive
--                  (A-label → Set), read back by cl-app and cl-same;
--   wk2N, vz1N, JN1N, JN2N
--                  the maps of JN's conclusion, as Conversions.Interface
--                  names them (wk2ᴹ, vz1ᴹ, JN₁ᴹ, JN₂ᴹ), at every level k;
--   SecRel k f t t′
--                  t′'s labels over Δ are coercions of t's at f's image,
--                  at every level (the relation of JN's base cases);
--   dco-eqR, cl→c  small lemmas.
------------------------------------------------------------------------

module Cayley.Comparison.Model.Conversions.Step13 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; reflᵉ ; _≡ᶠ_ ; reflᶠ ; symᶠ ; apᶠ ; Thᵉ)
open import Cayley.Comparison.Model.OuterTransport using (trF)
open import Cayley.Comparison.Model.OuterSigma using (⊤ᵉ₁ ; Σᵉ ; fstᵉ ; sndᵉ)
open import Cayley.Comparison.Model.Contexts
open import Cayley.Comparison.Model.Terms using (ext ; pairCS ; DSec ; dsk)
open import Cayley.Comparison.Model.Reindexing using (CoeOf ; cmk ; c-co ; c-inv ; c-same ; LvlM ; CMap ; cmS ; rx)
open import Cayley.Comparison.Model.SectionMaps using (pm)
open import Cayley.Comparison.Model.Substitution using (tx ; wkm ; vz)
open import Cayley.Comparison.Model.MapComposition using (cm∘)
open import Cayley.Comparison.Model.BasedPaths using (P ; PF)
open import Cayley.Comparison.Model.Conversions.Base using (Cv ; coeT)
open import Cayley.Comparison.Model.Conversions.Relations using (Teq)
open import Cayley.Comparison.Model.Conversions.Step08
open import Cayley.Comparison.Model.Conversions.Step09
open import Cayley.Comparison.Model.Conversions.Step12

------------------------------------------------------------------------
-- Helpers.

dco-eqR : (k : ℕᵉ) {d : ℕᵉ} {Γ Δ : CTw k d} {A : DTw k Γ} {B : DTw k Δ} {m : ℕᵉ} {σ : Thᵉ (suc m) (suc d)}
          {s : CS k Γ σ} {s' : CS k Δ σ} (u : DSk k Γ A σ s) {v v' : DSk k Δ B σ s'} → v' ≡ᶠ v
        → DCo k {Γ = Γ} {Δ} {A} {B} {m} {σ} {s} {s'} u v → DCo k {Γ = Γ} {Δ} {A} {B} {m} {σ} {s} {s'} u v'
dco-eqR k u reflᶠ h = h

cl→c : {A B : Set} {x : A} {y : B} → CoeL y x → CoeOf y x
cl→c (ckL reflᶠ e) = cmk reflᶠ e

------------------------------------------------------------------------
-- PF along a morphism of based path spaces.

PLeq : (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw (suc k) d} (f : CMap (suc k) Δ Γ) (A : DTw (suc k) Γ) (a : DSec (suc k) Γ A)
       (A' : DTw (suc k) Δ) (a' : DSec (suc k) Δ A') (eA : Cv (suc k) Δ A' (rx (suc k) f A))
       (ea : Teq (suc k) {Γ = Δ} {rx (suc k) f A} (coeT (suc k) {Γ = Δ} {A'} {rx (suc k) f A} eA a') (tx (suc k) f A a))
       (ρ : Thᵉ (suc k) (suc d)) (c : CS k (fstᵉ Δ) ρ) (x : LvlR.CL (sndᵉ Δ) ρ c)
       {cΓ : CS k (fstᵉ Γ) ρ} (pc : cmS k (fstᵉ f) ρ c ≡ᶠ cΓ) {xΓ : LvlR.CL (sndᵉ Γ) ρ cΓ}
       (px : trF {S = λ i → CS k (fstᵉ Γ) i} (λ i c' → LvlR.CL (sndᵉ Γ) i c') reflᵉ pc (LvlM.mL (sndᵉ f) ρ c x) ≡ᶠ xΓ)
       (q : DSk k (fstᵉ Δ) (fstᵉ A') ρ c)
       (r : DSk k (ext k (fstᵉ Δ) (fstᵉ A')) (P k (fstᵉ Δ) (fstᵉ A') (fstᵉ a')) ρ (pairCS k (fstᵉ Δ) (fstᵉ A') ρ c q))
       (y : sndᵉ A' ρ c x q)
       (q* : DSk k (fstᵉ Γ) (fstᵉ A) ρ cΓ)
       (r* : DSk k (ext k (fstᵉ Γ) (fstᵉ A)) (P k (fstᵉ Γ) (fstᵉ A) (fstᵉ a)) ρ (pairCS k (fstᵉ Γ) (fstᵉ A) ρ cΓ q*))
       (y* : sndᵉ A ρ cΓ xΓ q*)
     → DCo k {Γ = fstᵉ Γ} {fstᵉ Δ} {fstᵉ A} {fstᵉ A'} {k} {ρ} {cΓ} {c} q* q
     → DCo k {Γ = ext k (fstᵉ Γ) (fstᵉ A)} {ext k (fstᵉ Δ) (fstᵉ A')} {P k (fstᵉ Γ) (fstᵉ A) (fstᵉ a)}
           {P k (fstᵉ Δ) (fstᵉ A') (fstᵉ a')} {k} {ρ} {pairCS k (fstᵉ Γ) (fstᵉ A) ρ cΓ q*} {pairCS k (fstᵉ Δ) (fstᵉ A') ρ c q} r* r
     → CoeOf y* y
     → PF k Δ A' a' ρ c q x y r ≡ᶠ PF k Γ A a ρ cΓ q* xΓ y* r*
PLeq k {Δ = Δ} {Γ} f A a A' a' eA ea ρ c x {cΓ} pc {xΓ} px q r y q* r* y* dq dr hy =
  cl-same (cl-app Pty {F = λ _ → Set} {G = λ _ → Set} (λ _ → reflᶠ)
                  (JDco k (fstᵉ f) (fstᵉ A) (fstᵉ a) (fstᵉ A') (fstᵉ a') (fstᵉ eA) (fstᵉ ea) ρ c pc Cm Cm' hCm {cb} {cb'} hb
                        q r q* r* dq dr)
                  y* (c-same (c-co Pty y*) (c-inv hy)))
          (cl-refl _)
  where
    Δ₀ = fstᵉ Δ
    Γ₀ = fstᵉ Γ
    A₀ = fstᵉ A
    a₀ = fstᵉ a
    A'₀ = fstᵉ A'
    a'₀ = fstᵉ a'
    Cm' : (q' : DSk k Δ₀ A'₀ ρ c) → DSk k (ext k Δ₀ A'₀) (P k Δ₀ A'₀ a'₀) ρ (pairCS k Δ₀ A'₀ ρ c q') → Set₁
    Cm' q' r'' = sndᵉ A' ρ c x q' → Set
    Cm : (q' : DSk k Γ₀ A₀ ρ cΓ) → DSk k (ext k Γ₀ A₀) (P k Γ₀ A₀ a₀) ρ (pairCS k Γ₀ A₀ ρ cΓ q') → Set₁
    Cm q' r'' = sndᵉ A ρ cΓ xΓ q' → Set
    hCm : (q' : DSk k Δ₀ A'₀ ρ c) (r'' : DSk k (ext k Δ₀ A'₀) (P k Δ₀ A'₀ a'₀) ρ (pairCS k Δ₀ A'₀ ρ c q'))
          (q'* : DSk k Γ₀ A₀ ρ cΓ) (r''* : DSk k (ext k Γ₀ A₀) (P k Γ₀ A₀ a₀) ρ (pairCS k Γ₀ A₀ ρ cΓ q'*))
        → DCo k {Γ = Γ₀} {Δ₀} {A₀} {A'₀} {k} {ρ} {cΓ} {c} q'* q'
        → DCo k {Γ = ext k Γ₀ A₀} {ext k Δ₀ A'₀} {P k Γ₀ A₀ a₀} {P k Δ₀ A'₀ a'₀} {k} {ρ} {pairCS k Γ₀ A₀ ρ cΓ q'*}
              {pairCS k Δ₀ A'₀ ρ c q'} r''* r''
        → Cm' q' r'' ≡ᶠ Cm q'* r''*
    hCm q' r'' q'* r''* h₁ h₂ = apᶠ (λ T → T → Set) (HAt k f A A' eA ρ c x pc px q' q'* h₁)
    cb' : sndᵉ A' ρ c x (dsk k Δ₀ A'₀ a'₀ ρ c) → Set
    cb' y' = sndᵉ a' ρ c x ≡ y'
    cb : sndᵉ A ρ cΓ xΓ (dsk k Γ₀ A₀ a₀ ρ cΓ) → Set
    cb y' = sndᵉ a ρ cΓ xΓ ≡ y'
    Pa : sndᵉ A ρ cΓ xΓ (dsk k Γ₀ A₀ a₀ ρ cΓ) ≡ᶠ sndᵉ A' ρ c x (dsk k Δ₀ A'₀ a'₀ ρ c)
    Pa = symᶠ (HAt k f A A' eA ρ c x pc px (dsk k Δ₀ A'₀ a'₀ ρ c) (dsk k Γ₀ A₀ a₀ ρ cΓ)
                   (dco-base k (fstᵉ f) A₀ a₀ A'₀ a'₀ (fstᵉ eA) (fstᵉ ea) ρ c pc))
    hb : CoeL cb' cb
    hb = cl-λ Pa cb cb' (λ y' → ckL reflᶠ (Id≡ (Hat k f A a A' a' eA ea ρ c x pc px) (c-inv (c-co Pa y'))))
    Pty : sndᵉ A ρ cΓ xΓ q* ≡ᶠ sndᵉ A' ρ c x q
    Pty = symᶠ (HAt k f A A' eA ρ c x pc px q q* dq)

------------------------------------------------------------------------
-- The maps of JN's conclusion: (σ ∘ (wk ∘ wk) , coe X (vz [wk])) , coe Y vz.

wk2N : (k : ℕᵉ) {d : ℕᵉ} (Δ : CTw k d) (A' : DTw k Δ) (a' : DSec k Δ A')
     → CMap k (ext k (ext k Δ A') (P k Δ A' a')) Δ
wk2N k Δ A' a' = cm∘ k (wkm k Δ A') (wkm k (ext k Δ A') (P k Δ A' a'))

vz1N : (k : ℕᵉ) {d : ℕᵉ} (Δ : CTw k d) (A' : DTw k Δ) (a' : DSec k Δ A')
     → DSec k (ext k (ext k Δ A') (P k Δ A' a')) (rx k (wkm k (ext k Δ A') (P k Δ A' a')) (rx k (wkm k Δ A') A'))
vz1N k Δ A' a' = tx k (wkm k (ext k Δ A') (P k Δ A' a')) (rx k (wkm k Δ A') A') (vz k Δ A')

JN1N : (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw k d} (σ : CMap k Δ Γ) (A : DTw k Γ) (A' : DTw k Δ) (a' : DSec k Δ A')
       (X : Cv k (ext k (ext k Δ A') (P k Δ A' a')) (rx k (wkm k (ext k Δ A') (P k Δ A' a')) (rx k (wkm k Δ A') A'))
               (rx k (cm∘ k σ (wk2N k Δ A' a')) A))
     → CMap k (ext k (ext k Δ A') (P k Δ A' a')) (ext k Γ A)
JN1N k {Δ = Δ} σ A A' a' X =
  pm k (cm∘ k σ (wk2N k Δ A' a')) A
       (coeT k {Γ = ext k (ext k Δ A') (P k Δ A' a')} {rx k (wkm k (ext k Δ A') (P k Δ A' a')) (rx k (wkm k Δ A') A')}
               {rx k (cm∘ k σ (wk2N k Δ A' a')) A} X (vz1N k Δ A' a'))

JN2N : (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw k d} (σ : CMap k Δ Γ) (A : DTw k Γ) (a : DSec k Γ A) (A' : DTw k Δ) (a' : DSec k Δ A')
       (X : Cv k (ext k (ext k Δ A') (P k Δ A' a')) (rx k (wkm k (ext k Δ A') (P k Δ A' a')) (rx k (wkm k Δ A') A'))
               (rx k (cm∘ k σ (wk2N k Δ A' a')) A))
       (Y : Cv k (ext k (ext k Δ A') (P k Δ A' a')) (rx k (wkm k (ext k Δ A') (P k Δ A' a')) (P k Δ A' a'))
               (rx k (JN1N k σ A A' a' X) (P k Γ A a)))
     → CMap k (ext k (ext k Δ A') (P k Δ A' a')) (ext k (ext k Γ A) (P k Γ A a))
JN2N k {Δ = Δ} {Γ} σ A a A' a' X Y =
  pm k (JN1N k σ A A' a' X) (P k Γ A a)
       (coeT k {Γ = ext k (ext k Δ A') (P k Δ A' a')} {rx k (wkm k (ext k Δ A') (P k Δ A' a')) (P k Δ A' a')}
               {rx k (JN1N k σ A A' a' X) (P k Γ A a)} Y (vz k (ext k Δ A') (P k Δ A' a')))

------------------------------------------------------------------------
-- Sections related along f, label by label.

SecRel : (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw k d} (f : CMap k Δ Γ) (B : DTw k Γ) (B' : DTw k Δ)
       → DSec k Γ B → DSec k Δ B' → SSet₁
SecRel zero    f B B' t t' = ⊤ᵉ₁
SecRel (suc k) {d} {Δ} {Γ} f B B' t t' =
  Σᵉ (SecRel k (fstᵉ f) (fstᵉ B) (fstᵉ B') (fstᵉ t) (fstᵉ t'))
     (λ _ → (σ : Thᵉ (suc k) (suc d)) (s : CS k (fstᵉ Δ) σ) (x : LvlR.CL (sndᵉ Δ) σ s)
          → CoeOf (sndᵉ t σ (cmS k (fstᵉ f) σ s) (LvlM.mL (sndᵉ f) σ s x)) (sndᵉ t' σ s x))
