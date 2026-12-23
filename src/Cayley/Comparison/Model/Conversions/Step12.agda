{-# OPTIONS --two-level --without-K --termination-depth=3 --lossy-unification #-}

------------------------------------------------------------------------
-- The J rule on diagrams of based paths commutes with a morphism of based
-- path spaces, up to coercions, at every face.
--
-- The morphism is a map f : Δ → Γ with a conversion eA : A′ ≈ A [f] and
-- a′ ≈[ eA ] a [f] (ea).  Points are compared by DCo (Conversions.Step09),
-- not by a map between diagrams, so no conversion of based path types is
-- needed:
--
--   HAt, Hat       A′'s labels at a closure and label of Δ are A's at
--                  f's image (along any paths of closures and labels) at
--                  any DCo-related skeleton (eA's label equality, then
--                  dco-same against φ f ∘ cvS eA); a′'s labels are
--                  coercions of a's there (coeTc, teqL ea, txc);
--   dco-base       the base points are related: dsk a at f's image and
--                  dsk a′ (coeT-dsk, teq-dsk ea, tx-dsk);
--   dco-reflD      related base points give related reflexive diagrams
--                  (each top label a coercion of refl, c-rfl);
--   JDco           JD over A′, a′ at s, with a motive C′ related to C at
--                  DCo-related points and a base c′ related to c, is a
--                  coercion of JD over A, a at f's image, at any
--                  DCo-related points.  As Conversions.Step20.JDrx: the
--                  motive one level down is a Π over the top layer (ΠcongL
--                  along HAt and TGeq), the base is JFY.JΠᶠ (JΠᶠ-rel with
--                  dco-base and dco-reflD), and the result is read back with
--                  cl-app twice;
--   HE2            A′'s edge labels at the faces of a triangle closure
--                  are A's at f's image, at related skeleta (HAt along
--                  RxStep.pp, after matching the closure path);
--   TGeq           the top layer's P-label types at related points agree:
--                  at level zero by Id≡ (Hat); at the hybrid levels 1–2
--                  by Conversions.Step10's PF1s-rel/PF2s-rel (labels by HAt,
--                  HE2 and Hat, data by dco-dres and dco-base); above by
--                  JDco one level down at the motive of PF (any motive
--                  level), at the restricted face.
-- With f = id this is J along a conversion; with eA = refl, J along a
-- substitution.
------------------------------------------------------------------------

module Cayley.Comparison.Model.Conversions.Step12 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; reflᵉ ; _≡ᶠ_ ; reflᶠ ; symᶠ ; apᶠ ; coeᶠ ; Thᵉ ; _⊙ᵉ_ ; ΠTh ; ix ; tab ; ix-tab)
open import Cayley.Comparison.Model.OuterTransport using (trF ; _∙ᶠ_)
open import Cayley.Comparison.Model.OuterSigma using (ttᵉ ; _,ᵉ_ ; fstᵉ ; sndᵉ)
open import Cayley.Comparison.Model.JUpToEquality using (reflΠ)
open import Cayley.Comparison.Model.JOnTuples using (reflΠ-ix)
open import Cayley.Comparison.Model.Contexts
open import Cayley.Comparison.Model.Terms using (ext ; pairCS ; DSec ; dsk ; dres-dsk)
open import Cayley.Comparison.Model.Reindexing using (CoeOf ; cmk ; c-co ; c-∘ ; c-eq ; c-inv ; c-same ; LvlM ; CMap ; cmS ; rx ; φ ; φ-nat ;
                                    module RxStep)
open import Cayley.Comparison.Model.Substitution using (tx ; tx-dsk)
open import Cayley.Comparison.Model.BasedPaths using (FA ; xs ; P ; TG ; reflD ; JD ; E ; module JFY)
open import Cayley.Comparison.Model.Conversions.Base using (Cv ; cvS ; coeT ; coeT-dsk)
open import Cayley.Comparison.Model.Conversions.Relations using (Teq ; teq-dsk)
open import Cayley.Comparison.Model.Conversions.Step04 using (txc ; coeTc)
open import Cayley.Comparison.Model.Conversions.Step05 using (teqL)
open import Cayley.Comparison.Model.Conversions.Step08
open import Cayley.Comparison.Model.Conversions.Step09
open import Cayley.Comparison.Model.Conversions.Step10 using (PF1s-rel ; PF2s-rel)

------------------------------------------------------------------------
-- Labels at f's image.

HAt : (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw (suc k) d} (f : CMap (suc k) Δ Γ) (A : DTw (suc k) Γ) (A' : DTw (suc k) Δ)
      (eA : Cv (suc k) Δ A' (rx (suc k) f A)) (ρ : Thᵉ (suc k) (suc d)) (c : CS k (fstᵉ Δ) ρ) (x : LvlR.CL (sndᵉ Δ) ρ c)
      {cΓ : CS k (fstᵉ Γ) ρ} (pc : cmS k (fstᵉ f) ρ c ≡ᶠ cΓ) {xΓ : LvlR.CL (sndᵉ Γ) ρ cΓ}
      (px : trF {S = λ i → CS k (fstᵉ Γ) i} (λ i c' → LvlR.CL (sndᵉ Γ) i c') reflᵉ pc (LvlM.mL (sndᵉ f) ρ c x) ≡ᶠ xΓ)
      (q : DSk k (fstᵉ Δ) (fstᵉ A') ρ c) (q* : DSk k (fstᵉ Γ) (fstᵉ A) ρ cΓ)
    → DCo k {Γ = fstᵉ Γ} {fstᵉ Δ} {fstᵉ A} {fstᵉ A'} {k} {ρ} {cΓ} {c} q* q
    → sndᵉ A' ρ c x q ≡ᶠ sndᵉ A ρ cΓ xΓ q*
HAt k {Δ = Δ} {Γ} f A A' eA ρ c x reflᶠ reflᶠ q q* h =
  sndᵉ eA ρ c x q
  ∙ᶠ apᶠ (sndᵉ A ρ (cmS k (fstᵉ f) ρ c) (LvlM.mL (sndᵉ f) ρ c x))
         (dco-same k (φ k (fstᵉ f) (fstᵉ A) ρ c u) q* q
                   (dco-∘ k (φ k (fstᵉ f) (fstᵉ A) ρ c u) u q (dco-φ k (fstᵉ f) (fstᵉ A) ρ c u) (dco-cvS k (fstᵉ eA) ρ c q)) h)
  where u = cvS k {Γ = fstᵉ Δ} {fstᵉ A'} {rx k (fstᵉ f) (fstᵉ A)} (fstᵉ eA) ρ c q

Hat : (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw (suc k) d} (f : CMap (suc k) Δ Γ) (A : DTw (suc k) Γ) (a : DSec (suc k) Γ A)
      (A' : DTw (suc k) Δ) (a' : DSec (suc k) Δ A') (eA : Cv (suc k) Δ A' (rx (suc k) f A))
      (ea : Teq (suc k) {Γ = Δ} {rx (suc k) f A} (coeT (suc k) {Γ = Δ} {A'} {rx (suc k) f A} eA a') (tx (suc k) f A a))
      (ρ : Thᵉ (suc k) (suc d)) (c : CS k (fstᵉ Δ) ρ) (x : LvlR.CL (sndᵉ Δ) ρ c)
      {cΓ : CS k (fstᵉ Γ) ρ} (pc : cmS k (fstᵉ f) ρ c ≡ᶠ cΓ) {xΓ : LvlR.CL (sndᵉ Γ) ρ cΓ}
      (px : trF {S = λ i → CS k (fstᵉ Γ) i} (λ i c' → LvlR.CL (sndᵉ Γ) i c') reflᵉ pc (LvlM.mL (sndᵉ f) ρ c x) ≡ᶠ xΓ)
    → CoeOf (sndᵉ a ρ cΓ xΓ) (sndᵉ a' ρ c x)
Hat k {Δ = Δ} f A a A' a' eA ea ρ c x reflᶠ reflᶠ =
  c-∘ (c-inv (txc k f A a ρ c x))
      (c-∘ (teqL k {Γ = Δ} {rx (suc k) f A} {coeT (suc k) {Γ = Δ} {A'} {rx (suc k) f A} eA a'} {tx (suc k) f A a} ea ρ c x)
           (coeTc k {Γ = Δ} {A'} {rx (suc k) f A} eA a' ρ c x))

dco-base : (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw k d} (f : CMap k Δ Γ) (A : DTw k Γ) (a : DSec k Γ A) (A' : DTw k Δ) (a' : DSec k Δ A')
           (eA : Cv k Δ A' (rx k f A)) (ea : Teq k {Γ = Δ} {rx k f A} (coeT k {Γ = Δ} {A'} {rx k f A} eA a') (tx k f A a))
           {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (s : CS k Δ σ) {sΓ : CS k Γ σ} (pth : cmS k f σ s ≡ᶠ sΓ)
         → DCo k {Γ = Γ} {Δ} {A} {A'} {m} {σ} {sΓ} {s} (dsk k Γ A a σ sΓ) (dsk k Δ A' a' σ s)
dco-base k {Δ = Δ} {Γ} f A a A' a' eA ea σ s reflᶠ =
  dco-eq k (dsk k Δ A' a' σ s) (symᶠ (tx-dsk k f A a σ s))
    (dco-∘ k (φ k f A σ s u) u (dsk k Δ A' a' σ s) (dco-φ k f A σ s u)
       (dco-eq k (dsk k Δ A' a' σ s) (symᶠ (teq-dsk k ea σ s) ∙ᶠ symᶠ (coeT-dsk k eA a' σ s))
          (dco-cvS k eA σ s (dsk k Δ A' a' σ s))))
  where u = dsk k Δ (rx k f A) (tx k f A a) σ s

-- A′'s edge labels at the faces of a triangle closure of Δ are A's at
-- f's image, at related skeleta (the PO3's edge relations, for TGeq at
-- level 2), along any path of closures pc.
HE2 : {d : ℕᵉ} {Δ Γ : CTw (suc (suc (suc zero))) d} (f : CMap (suc (suc (suc zero))) Δ Γ) (A : DTw (suc (suc (suc zero))) Γ)
      (A' : DTw (suc (suc (suc zero))) Δ) (eA : Cv (suc (suc (suc zero))) Δ A' (rx (suc (suc (suc zero))) f A))
      (ρ : Thᵉ (suc (suc (suc zero))) (suc d)) (c : CS (suc (suc zero)) (fstᵉ Δ) ρ)
      {cΓ : CS (suc (suc zero)) (fstᵉ Γ) ρ} (pc : cmS (suc (suc zero)) (fstᵉ f) ρ c ≡ᶠ cΓ)
      (υ : Thᵉ (suc (suc zero)) (suc (suc (suc zero))))
      (u : DSk (suc zero) (fstᵉ (fstᵉ Δ)) (fstᵉ (fstᵉ A')) (ρ ⊙ᵉ υ) (res (suc zero) (fstᵉ (fstᵉ Δ)) ρ υ (LvlR.dec (sndᵉ (fstᵉ Δ)) ρ c)))
      (v : DSk (suc zero) (fstᵉ (fstᵉ Γ)) (fstᵉ (fstᵉ A)) (ρ ⊙ᵉ υ) (res (suc zero) (fstᵉ (fstᵉ Γ)) ρ υ (LvlR.dec (sndᵉ (fstᵉ Γ)) ρ cΓ)))
    → DCo (suc zero) {Γ = fstᵉ (fstᵉ Γ)} {fstᵉ (fstᵉ Δ)} {fstᵉ (fstᵉ A)} {fstᵉ (fstᵉ A')} {suc zero} {ρ ⊙ᵉ υ}
          {res (suc zero) (fstᵉ (fstᵉ Γ)) ρ υ (LvlR.dec (sndᵉ (fstᵉ Γ)) ρ cΓ)}
          {res (suc zero) (fstᵉ (fstᵉ Δ)) ρ υ (LvlR.dec (sndᵉ (fstᵉ Δ)) ρ c)} v u
    → sndᵉ (fstᵉ A') (ρ ⊙ᵉ υ) (res (suc zero) (fstᵉ (fstᵉ Δ)) ρ υ (LvlR.dec (sndᵉ (fstᵉ Δ)) ρ c)) (LvlR.lab (sndᵉ (fstᵉ Δ)) ρ c υ) u
      ≡ᶠ sndᵉ (fstᵉ A) (ρ ⊙ᵉ υ) (res (suc zero) (fstᵉ (fstᵉ Γ)) ρ υ (LvlR.dec (sndᵉ (fstᵉ Γ)) ρ cΓ)) (LvlR.lab (sndᵉ (fstᵉ Γ)) ρ cΓ υ) v
HE2 {Δ = Δ} {Γ} f A A' eA ρ c reflᶠ υ u v h =
  HAt (suc zero) {Δ = fstᵉ Δ} {fstᵉ Γ} (fstᵉ f) (fstᵉ A) (fstᵉ A') (fstᵉ eA) (ρ ⊙ᵉ υ)
      (res (suc zero) (fstᵉ (fstᵉ Δ)) ρ υ (LvlR.dec (sndᵉ (fstᵉ Δ)) ρ c)) (LvlR.lab (sndᵉ (fstᵉ Δ)) ρ c υ)
      (Y.pp ρ c υ) (LvlM.mL-lab (sndᵉ (fstᵉ f)) ρ c υ (Y.pp ρ c υ)) u v h
  where module Y = RxStep (suc zero) (rx (suc zero)) (φ (suc zero)) (φ-nat (suc zero)) (fstᵉ f) (fstᵉ A)

-- The reflexive diagram's top labels are coercions of refl.
wR : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw (suc k) d) (A : DTw (suc k) Γ) (a : DSec (suc k) Γ A) {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d))
     (s : CS (suc k) Γ σ) (τ : Thᵉ (suc k) (suc m))
   → CoeOf (ix {suc k} {suc m} {TG k Γ A a σ s (dsk k (fstᵉ Γ) (fstᵉ A) (fstᵉ a) σ (LvlR.dec (sndᵉ Γ) σ s))
                                     (reflD k (fstᵉ Γ) (fstᵉ A) (fstᵉ a) σ (LvlR.dec (sndᵉ Γ) σ s)) (tab (xs k Γ A a σ s))}
               (snd (reflD (suc k) Γ A a σ s)) τ)
           (refl {x = xs k Γ A a σ s τ})
wR k Γ A a {m} σ s τ =
  c-eq (ix-tab {suc k} {suc m} {TG k Γ A a σ s d₀ r₀ (tab (xs k Γ A a σ s))}
               (λ w → coeᶠ (symᶠ (E k Γ A a σ s (tab (xs k Γ A a σ s)) w))
                           (ix {suc k} {suc m} {λ u → xs k Γ A a σ s u ≡ ix {suc k} {suc m} {FA k Γ A σ s d₀} (tab (xs k Γ A a σ s)) u}
                               (reflΠ (xs k Γ A a σ s)) w)) τ)
       (c-∘ (c-co (symᶠ (E k Γ A a σ s (tab (xs k Γ A a σ s)) τ)) _)
            (c-eq (reflΠ-ix (xs k Γ A a σ s) τ) (c-co _ refl)))
  where
    d₀ = dsk k (fstᵉ Γ) (fstᵉ A) (fstᵉ a) σ (LvlR.dec (sndᵉ Γ) σ s)
    r₀ = reflD k (fstᵉ Γ) (fstᵉ A) (fstᵉ a) σ (LvlR.dec (sndᵉ Γ) σ s)

dco-reflD : (k : ℕᵉ) {d : ℕᵉ} {Γ Δ : CTw k d} (A : DTw k Γ) (a : DSec k Γ A) (B : DTw k Δ) (b : DSec k Δ B)
            {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (s : CS k Γ σ) (s' : CS k Δ σ)
          → DCo k {Γ = Γ} {Δ} {A} {B} {m} {σ} {s} {s'} (dsk k Γ A a σ s) (dsk k Δ B b σ s')
          → DCo k {Γ = ext k Γ A} {ext k Δ B} {P k Γ A a} {P k Δ B b} {m} {σ} {pairCS k Γ A σ s (dsk k Γ A a σ s)}
                {pairCS k Δ B σ s' (dsk k Δ B b σ s')} (reflD k Γ A a σ s) (reflD k Δ B b σ s')
dco-reflD zero    A a B b σ s s' h = ttᵉ
dco-reflD (suc k) {Γ = Γ} {Δ} A a B b {m} σ s s' (h ,ᵉ H) =
  dco-reflD k (fstᵉ A) (fstᵉ a) (fstᵉ B) (fstᵉ b) σ (LvlR.dec (sndᵉ Γ) σ s) (LvlR.dec (sndᵉ Δ) σ s') h
  ,ᵉ (λ τ → c-∘ (wR k Γ A a σ s τ) (c-∘ (c-rfl (hx τ)) (c-inv (wR k Δ B b σ s' τ))))
  where
    hx : (τ : Thᵉ (suc k) (suc m)) → CoeOf (xs k Γ A a σ s τ) (xs k Δ B b σ s' τ)
    hx τ = c-eq (symᶠ (ix-tab {suc k} {suc m} {FA k Γ A σ s (dsk k (fstᵉ Γ) (fstᵉ A) (fstᵉ a) σ (LvlR.dec (sndᵉ Γ) σ s))}
                              (xs k Γ A a σ s) τ))
                (c-∘ (H τ) (c-eq (ix-tab {suc k} {suc m} {FA k Δ B σ s' (dsk k (fstᵉ Δ) (fstᵉ B) (fstᵉ b) σ (LvlR.dec (sndᵉ Δ) σ s'))}
                                         (xs k Δ B b σ s') τ)
                                 (cmk reflᶠ reflᶠ)))

------------------------------------------------------------------------
-- J along a morphism of based path spaces, relationally.

mutual
  JDco : (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw k d} (f : CMap k Δ Γ) (A : DTw k Γ) (a : DSec k Γ A) (A' : DTw k Δ) (a' : DSec k Δ A')
         (eA : Cv k Δ A' (rx k f A)) (ea : Teq k {Γ = Δ} {rx k f A} (coeT k {Γ = Δ} {A'} {rx k f A} eA a') (tx k f A a))
         {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (s : CS k Δ σ) {sΓ : CS k Γ σ} (pth : cmS k f σ s ≡ᶠ sΓ) {lv : Level}
         (C : (q : DSk k Γ A σ sΓ) → DSk k (ext k Γ A) (P k Γ A a) σ (pairCS k Γ A σ sΓ q) → Set lv)
         (C' : (q : DSk k Δ A' σ s) → DSk k (ext k Δ A') (P k Δ A' a') σ (pairCS k Δ A' σ s q) → Set lv)
       → ((q : DSk k Δ A' σ s) (r : DSk k (ext k Δ A') (P k Δ A' a') σ (pairCS k Δ A' σ s q))
          (q* : DSk k Γ A σ sΓ) (r* : DSk k (ext k Γ A) (P k Γ A a) σ (pairCS k Γ A σ sΓ q*))
          → DCo k {Γ = Γ} {Δ} {A} {A'} {m} {σ} {sΓ} {s} q* q
          → DCo k {Γ = ext k Γ A} {ext k Δ A'} {P k Γ A a} {P k Δ A' a'} {m} {σ} {pairCS k Γ A σ sΓ q*} {pairCS k Δ A' σ s q} r* r
          → C' q r ≡ᶠ C q* r*)
       → {c : C (dsk k Γ A a σ sΓ) (reflD k Γ A a σ sΓ)} {c' : C' (dsk k Δ A' a' σ s) (reflD k Δ A' a' σ s)}
       → CoeL c' c
       → (q : DSk k Δ A' σ s) (r : DSk k (ext k Δ A') (P k Δ A' a') σ (pairCS k Δ A' σ s q))
         (q* : DSk k Γ A σ sΓ) (r* : DSk k (ext k Γ A) (P k Γ A a) σ (pairCS k Γ A σ sΓ q*))
       → DCo k {Γ = Γ} {Δ} {A} {A'} {m} {σ} {sΓ} {s} q* q
       → DCo k {Γ = ext k Γ A} {ext k Δ A'} {P k Γ A a} {P k Δ A' a'} {m} {σ} {pairCS k Γ A σ sΓ q*} {pairCS k Δ A' σ s q} r* r
       → CoeL (JD k Δ A' a' σ s C' c' q r) (JD k Γ A a σ sΓ C c q* r*)

  TGeq : (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw (suc k) d} (f : CMap (suc k) Δ Γ) (A : DTw (suc k) Γ) (a : DSec (suc k) Γ A)
         (A' : DTw (suc k) Δ) (a' : DSec (suc k) Δ A') (eA : Cv (suc k) Δ A' (rx (suc k) f A))
         (ea : Teq (suc k) {Γ = Δ} {rx (suc k) f A} (coeT (suc k) {Γ = Δ} {A'} {rx (suc k) f A} eA a') (tx (suc k) f A a))
         {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (s : CS (suc k) Δ σ)
         (q : DSk k (fstᵉ Δ) (fstᵉ A') σ (LvlR.dec (sndᵉ Δ) σ s))
         (r : DSk k (ext k (fstᵉ Δ) (fstᵉ A')) (P k (fstᵉ Δ) (fstᵉ A') (fstᵉ a')) σ
                  (pairCS k (fstᵉ Δ) (fstᵉ A') σ (LvlR.dec (sndᵉ Δ) σ s) q))
         (Q : ΠTh (suc k) (suc m) (FA k Δ A' σ s q))
         (q* : DSk k (fstᵉ Γ) (fstᵉ A) σ (LvlR.dec (sndᵉ Γ) σ (LvlM.mS (sndᵉ f) σ s)))
         (r* : DSk k (ext k (fstᵉ Γ) (fstᵉ A)) (P k (fstᵉ Γ) (fstᵉ A) (fstᵉ a)) σ
                   (pairCS k (fstᵉ Γ) (fstᵉ A) σ (LvlR.dec (sndᵉ Γ) σ (LvlM.mS (sndᵉ f) σ s)) q*))
         (Q* : ΠTh (suc k) (suc m) (FA k Γ A σ (LvlM.mS (sndᵉ f) σ s) q*))
       → DCo k {Γ = fstᵉ Γ} {fstᵉ Δ} {fstᵉ A} {fstᵉ A'} {m} {σ} {LvlR.dec (sndᵉ Γ) σ (LvlM.mS (sndᵉ f) σ s)}
             {LvlR.dec (sndᵉ Δ) σ s} q* q
       → DCo k {Γ = ext k (fstᵉ Γ) (fstᵉ A)} {ext k (fstᵉ Δ) (fstᵉ A')} {P k (fstᵉ Γ) (fstᵉ A) (fstᵉ a)}
             {P k (fstᵉ Δ) (fstᵉ A') (fstᵉ a')} {m} {σ}
             {pairCS k (fstᵉ Γ) (fstᵉ A) σ (LvlR.dec (sndᵉ Γ) σ (LvlM.mS (sndᵉ f) σ s)) q*}
             {pairCS k (fstᵉ Δ) (fstᵉ A') σ (LvlR.dec (sndᵉ Δ) σ s) q} r* r
       → ((τ : Thᵉ (suc k) (suc m)) → CoeOf (ix {suc k} {suc m} {FA k Γ A σ (LvlM.mS (sndᵉ f) σ s) q*} Q* τ)
                                             (ix {suc k} {suc m} {FA k Δ A' σ s q} Q τ))
       → (τ : Thᵉ (suc k) (suc m)) → TG k Δ A' a' σ s q r Q τ ≡ᶠ TG k Γ A a σ (LvlM.mS (sndᵉ f) σ s) q* r* Q* τ

  JDco zero    f A a A' a' eA ea σ s pth C C' hC hc q r q* r* dq dr = hc
  JDco (suc k) {d} {Δ} {Γ} f A a A' a' eA ea {m} σ s reflᶠ {lv} C C' hC {c} {c'} hc (q , Q) (r , R) (q* , Q*) (r* , R*)
       (dq ,ᵉ dQ) (dr ,ᵉ dR) =
    cl-inv (cl-app (T2 q r Q q* r* Q* dq dr dQ) {F = λ R' → C' (q , Q) (r , R')} {G = λ R₂ → C (q* , Q*) (r* , R₂)}
                   (λ R' → hC (q , Q) (r , R') (q* , Q*) (r* , coeᶠ (T2 q r Q q* r* Q* dq dr dQ) R') (dq ,ᵉ dQ)
                              (dr ,ᵉ c-ix (suc k) (suc m) (TGeq k f A a A' a' eA ea σ s q r Q q* r* Q* dq dr dQ) R'))
                   step₁ R
                   (tup-same (suc k) (suc m) {TG k Γ A a σ S q* r* Q*} (λ τ → ix {suc k} {suc m} {TG k Δ A' a' σ s q r Q} R τ)
                             (coeᶠ (T2 q r Q q* r* Q* dq dr dQ) R) R* (c-ix (suc k) (suc m) (TGeq k f A a A' a' eA ea σ s q r Q q* r* Q* dq dr dQ) R) dR))
    where
      Δ₀ = fstᵉ Δ
      Γ₀ = fstᵉ Γ
      f₀ = fstᵉ f
      A₀ = fstᵉ A
      a₀ = fstᵉ a
      A'₀ = fstᵉ A'
      a'₀ = fstᵉ a'
      module Mf = LvlM (sndᵉ f)
      module LΔ = LvlR (sndᵉ Δ)
      module LΓ = LvlR (sndᵉ Γ)
      module X = RxStep k (rx k) (φ k) (φ-nat k) f A
      S = Mf.mS σ s
      s₀ = LΔ.dec σ s
      S₀ = LΓ.dec σ S
      Pd : cmS k f₀ σ s₀ ≡ᶠ S₀
      Pd = symᶠ (Mf.mS-dec σ s)
      d₀' = dsk k Δ₀ A'₀ a'₀ σ s₀
      r₀' = reflD k Δ₀ A'₀ a'₀ σ s₀
      d₀ = dsk k Γ₀ A₀ a₀ σ S₀
      r₀ = reflD k Γ₀ A₀ a₀ σ S₀

      -- The top layer's A-label types at related points.
      T1e : (q' : DSk k Δ₀ A'₀ σ s₀) (q'* : DSk k Γ₀ A₀ σ S₀) → DCo k {Γ = Γ₀} {Δ₀} {A₀} {A'₀} {m} {σ} {S₀} {s₀} q'* q'
          → (τ : Thᵉ (suc k) (suc m)) → FA k Δ A' σ s q' τ ≡ᶠ FA k Γ A σ S q'* τ
      T1e q' q'* h τ = HAt k f A A' eA (σ ⊙ᵉ τ) (res k Δ₀ σ τ s₀) (LΔ.lab σ s τ) (X.pp σ s τ) (Mf.mL-lab σ s τ (X.pp σ s τ))
                   (dres k Δ₀ A'₀ σ τ s₀ q') (dres k Γ₀ A₀ σ τ S₀ q'*) (dco-dres k {Γ = Γ₀} {Δ₀} {A₀} {A'₀} σ τ S₀ s₀ q'* q' h)

      T1 : (q' : DSk k Δ₀ A'₀ σ s₀) (q'* : DSk k Γ₀ A₀ σ S₀) → DCo k {Γ = Γ₀} {Δ₀} {A₀} {A'₀} {m} {σ} {S₀} {s₀} q'* q'
         → ΠTh (suc k) (suc m) (FA k Δ A' σ s q') ≡ᶠ ΠTh (suc k) (suc m) (FA k Γ A σ S q'*)
      T1 q' q'* h = ΠTh-≡ (suc k) (suc m) (T1e q' q'* h)

      -- … and the P-label types.
      T2 : (q' : DSk k Δ₀ A'₀ σ s₀) (r' : DSk k (ext k Δ₀ A'₀) (P k Δ₀ A'₀ a'₀) σ (pairCS k Δ₀ A'₀ σ s₀ q'))
           (Q' : ΠTh (suc k) (suc m) (FA k Δ A' σ s q'))
           (q'* : DSk k Γ₀ A₀ σ S₀) (r'* : DSk k (ext k Γ₀ A₀) (P k Γ₀ A₀ a₀) σ (pairCS k Γ₀ A₀ σ S₀ q'*))
           (Q'* : ΠTh (suc k) (suc m) (FA k Γ A σ S q'*))
         → DCo k {Γ = Γ₀} {Δ₀} {A₀} {A'₀} {m} {σ} {S₀} {s₀} q'* q'
         → DCo k {Γ = ext k Γ₀ A₀} {ext k Δ₀ A'₀} {P k Γ₀ A₀ a₀} {P k Δ₀ A'₀ a'₀} {m} {σ} {pairCS k Γ₀ A₀ σ S₀ q'*}
               {pairCS k Δ₀ A'₀ σ s₀ q'} r'* r'
         → ((τ : Thᵉ (suc k) (suc m)) → CoeOf (ix {suc k} {suc m} {FA k Γ A σ S q'*} Q'* τ) (ix {suc k} {suc m} {FA k Δ A' σ s q'} Q' τ))
         → ΠTh (suc k) (suc m) (TG k Δ A' a' σ s q' r' Q') ≡ᶠ ΠTh (suc k) (suc m) (TG k Γ A a σ S q'* r'* Q'*)
      T2 q' r' Q' q'* r'* Q'* h₁ h₂ h₃ = ΠTh-≡ (suc k) (suc m) (TGeq k f A a A' a' eA ea σ s q' r' Q' q'* r'* Q'* h₁ h₂ h₃)

      M' : (q' : DSk k Δ₀ A'₀ σ s₀) → DSk k (ext k Δ₀ A'₀) (P k Δ₀ A'₀ a'₀) σ (pairCS k Δ₀ A'₀ σ s₀ q') → Set lv
      M' q' r' = (Q' : ΠTh (suc k) (suc m) (FA k Δ A' σ s q')) (R' : ΠTh (suc k) (suc m) (TG k Δ A' a' σ s q' r' Q'))
               → C' (q' , Q') (r' , R')
      M : (q' : DSk k Γ₀ A₀ σ S₀) → DSk k (ext k Γ₀ A₀) (P k Γ₀ A₀ a₀) σ (pairCS k Γ₀ A₀ σ S₀ q') → Set lv
      M q' r' = (Q' : ΠTh (suc k) (suc m) (FA k Γ A σ S q')) (R' : ΠTh (suc k) (suc m) (TG k Γ A a σ S q' r' Q'))
              → C (q' , Q') (r' , R')

      L' : M' d₀' r₀'
      L' Q' R' = JFY.JΠᶠ {suc k} {suc m} {FA k Δ A' σ s d₀'} (xs k Δ A' a' σ s) (TG k Δ A' a' σ s d₀' r₀') (E k Δ A' a' σ s)
                         (λ Q'' R'' → C' (d₀' , Q'') (r₀' , R'')) c' Q' R'
      L : M d₀ r₀
      L Q' R' = JFY.JΠᶠ {suc k} {suc m} {FA k Γ A σ S d₀} (xs k Γ A a σ S) (TG k Γ A a σ S d₀ r₀) (E k Γ A a σ S)
                        (λ Q'' R'' → C (d₀ , Q'') (r₀ , R'')) c Q' R'

      hQ : (q' : DSk k Δ₀ A'₀ σ s₀) (r' : DSk k (ext k Δ₀ A'₀) (P k Δ₀ A'₀ a'₀) σ (pairCS k Δ₀ A'₀ σ s₀ q'))
           (q'* : DSk k Γ₀ A₀ σ S₀) (r'* : DSk k (ext k Γ₀ A₀) (P k Γ₀ A₀ a₀) σ (pairCS k Γ₀ A₀ σ S₀ q'*))
           (h₁ : DCo k {Γ = Γ₀} {Δ₀} {A₀} {A'₀} {m} {σ} {S₀} {s₀} q'* q')
           (h₂ : DCo k {Γ = ext k Γ₀ A₀} {ext k Δ₀ A'₀} {P k Γ₀ A₀ a₀} {P k Δ₀ A'₀ a'₀} {m} {σ} {pairCS k Γ₀ A₀ σ S₀ q'*}
                       {pairCS k Δ₀ A'₀ σ s₀ q'} r'* r')
           (Q' : ΠTh (suc k) (suc m) (FA k Δ A' σ s q'))
         → ((R' : ΠTh (suc k) (suc m) (TG k Δ A' a' σ s q' r' Q')) → C' (q' , Q') (r' , R'))
           ≡ᶠ ((R₂ : ΠTh (suc k) (suc m) (TG k Γ A a σ S q'* r'* (coeᶠ (T1 q' q'* h₁) Q'))) → C (q'* , coeᶠ (T1 q' q'* h₁) Q') (r'* , R₂))
      hQ q' r' q'* r'* h₁ h₂ Q' =
        ΠcongL (T2 q' r' Q' q'* r'* (coeᶠ (T1 q' q'* h₁) Q') h₁ h₂ cQ)
               (λ R' → hC (q' , Q') (r' , R') (q'* , coeᶠ (T1 q' q'* h₁) Q')
                          (r'* , coeᶠ (T2 q' r' Q' q'* r'* (coeᶠ (T1 q' q'* h₁) Q') h₁ h₂ cQ) R')
                          (h₁ ,ᵉ cQ)
                          (h₂ ,ᵉ c-ix (suc k) (suc m) (TGeq k f A a A' a' eA ea σ s q' r' Q' q'* r'* (coeᶠ (T1 q' q'* h₁) Q') h₁ h₂ cQ) R'))
        where
          cQ : (τ : Thᵉ (suc k) (suc m)) → CoeOf (ix {suc k} {suc m} {FA k Γ A σ S q'*} (coeᶠ (T1 q' q'* h₁) Q') τ)
                                                  (ix {suc k} {suc m} {FA k Δ A' σ s q'} Q' τ)
          cQ τ = c-ix (suc k) (suc m) (T1e q' q'* h₁) Q' τ

      hM : (q' : DSk k Δ₀ A'₀ σ s₀) (r' : DSk k (ext k Δ₀ A'₀) (P k Δ₀ A'₀ a'₀) σ (pairCS k Δ₀ A'₀ σ s₀ q'))
           (q'* : DSk k Γ₀ A₀ σ S₀) (r'* : DSk k (ext k Γ₀ A₀) (P k Γ₀ A₀ a₀) σ (pairCS k Γ₀ A₀ σ S₀ q'*))
         → DCo k {Γ = Γ₀} {Δ₀} {A₀} {A'₀} {m} {σ} {S₀} {s₀} q'* q'
         → DCo k {Γ = ext k Γ₀ A₀} {ext k Δ₀ A'₀} {P k Γ₀ A₀ a₀} {P k Δ₀ A'₀ a'₀} {m} {σ} {pairCS k Γ₀ A₀ σ S₀ q'*}
               {pairCS k Δ₀ A'₀ σ s₀ q'} r'* r'
         → M' q' r' ≡ᶠ M q'* r'*
      hM q' r' q'* r'* h₁ h₂ = ΠcongL (T1 q' q'* h₁) (hQ q' r' q'* r'* h₁ h₂)

      -- The base.
      hd₀ : DCo k {Γ = Γ₀} {Δ₀} {A₀} {A'₀} {m} {σ} {S₀} {s₀} d₀ d₀'
      hd₀ = dco-base k f₀ A₀ a₀ A'₀ a'₀ (fstᵉ eA) (fstᵉ ea) σ s₀ Pd

      hr₀ : DCo k {Γ = ext k Γ₀ A₀} {ext k Δ₀ A'₀} {P k Γ₀ A₀ a₀} {P k Δ₀ A'₀ a'₀} {m} {σ} {pairCS k Γ₀ A₀ σ S₀ d₀}
                {pairCS k Δ₀ A'₀ σ s₀ d₀'} r₀ r₀'
      hr₀ = dco-reflD k A₀ a₀ A'₀ a'₀ σ S₀ s₀ hd₀

      hxs : (τ : Thᵉ (suc k) (suc m)) → CoeOf (xs k Γ A a σ S τ) (xs k Δ A' a' σ s τ)
      hxs τ = c-∘ (c-co (apᶠ (sndᵉ A (σ ⊙ᵉ τ) (res k Γ₀ σ τ S₀) (LΓ.lab σ S τ)) (symᶠ (dres-dsk k Γ₀ A₀ a₀ σ τ S₀)))
                        (sndᵉ a (σ ⊙ᵉ τ) (res k Γ₀ σ τ S₀) (LΓ.lab σ S τ)))
                  (c-∘ (Hat k f A a A' a' eA ea (σ ⊙ᵉ τ) (res k Δ₀ σ τ s₀) (LΔ.lab σ s τ) (X.pp σ s τ)
                            (Mf.mL-lab σ s τ (X.pp σ s τ)))
                       (c-inv (c-co (apᶠ (sndᵉ A' (σ ⊙ᵉ τ) (res k Δ₀ σ τ s₀) (LΔ.lab σ s τ)) (symᶠ (dres-dsk k Δ₀ A'₀ a'₀ σ τ s₀)))
                                    (sndᵉ a' (σ ⊙ᵉ τ) (res k Δ₀ σ τ s₀) (LΔ.lab σ s τ)))))

      XP : ΠTh (suc k) (suc m) (FA k Γ A σ S d₀) ≡ᶠ ΠTh (suc k) (suc m) (FA k Δ A' σ s d₀')
      XP = ΠTh-≡ (suc k) (suc m) (λ τ → symᶠ (CoeOf.cp (hxs τ)))

      YP : (Q₀ : ΠTh (suc k) (suc m) (FA k Γ A σ S d₀))
         → ΠTh (suc k) (suc m) (TG k Γ A a σ S d₀ r₀ Q₀) ≡ᶠ ΠTh (suc k) (suc m) (TG k Δ A' a' σ s d₀' r₀' (coeᶠ XP Q₀))
      YP Q₀ = ΠTh-≡ (suc k) (suc m)
                (λ τ → E k Γ A a σ S Q₀ τ
                       ∙ᶠ Id≡ (c-inv (hxs τ)) (c-ix (suc k) (suc m) (λ τ' → symᶠ (CoeOf.cp (hxs τ'))) Q₀ τ)
                       ∙ᶠ symᶠ (E k Δ A' a' σ s (coeᶠ XP Q₀) τ))

      hJC : (Y' : ΠTh (suc k) (suc m) (FA k Δ A' σ s d₀')) (Q' : ΠTh (suc k) (suc m) (TG k Δ A' a' σ s d₀' r₀' Y'))
            (Y : ΠTh (suc k) (suc m) (FA k Γ A σ S d₀)) (Q₀ : ΠTh (suc k) (suc m) (TG k Γ A a σ S d₀ r₀ Y))
          → ((τ : Thᵉ (suc k) (suc m)) → CoeOf (ix {suc k} {suc m} {FA k Γ A σ S d₀} Y τ) (ix {suc k} {suc m} {FA k Δ A' σ s d₀'} Y' τ))
          → ((τ : Thᵉ (suc k) (suc m)) → CoeOf (ix {suc k} {suc m} {TG k Γ A a σ S d₀ r₀ Y} Q₀ τ)
                                                (ix {suc k} {suc m} {TG k Δ A' a' σ s d₀' r₀' Y'} Q' τ))
          → C' (d₀' , Y') (r₀' , Q') ≡ᶠ C (d₀ , Y) (r₀ , Q₀)
      hJC Y' Q' Y Q₀ h₁ h₂ = hC (d₀' , Y') (r₀' , Q') (d₀ , Y) (r₀ , Q₀) (hd₀ ,ᵉ h₁) (hr₀ ,ᵉ h₂)

      hL : CoeL L' L
      hL = cl-λ XP L L'
             (λ Q₀ → cl-λ (YP Q₀) (L Q₀) (L' (coeᶠ XP Q₀))
                (λ R₀ → JΠᶠ-rel (suc k) (suc m) hxs (TG k Δ A' a' σ s d₀' r₀') (TG k Γ A a σ S d₀ r₀)
                                (E k Δ A' a' σ s) (E k Γ A a σ S)
                                {C' = λ Q'' R'' → C' (d₀' , Q'') (r₀' , R'')} {C = λ Q'' R'' → C (d₀ , Q'') (r₀ , R'')}
                                hJC hc (coeᶠ XP Q₀) (coeᶠ (YP Q₀) R₀) Q₀ R₀
                                (λ τ → c-inv (c-ix (suc k) (suc m) (λ τ' → symᶠ (CoeOf.cp (hxs τ'))) Q₀ τ))
                                (λ τ → c-inv (c-ix (suc k) (suc m)
                                                    (λ τ' → E k Γ A a σ S Q₀ τ'
                                                            ∙ᶠ Id≡ (c-inv (hxs τ')) (c-ix (suc k) (suc m) (λ τ'' → symᶠ (CoeOf.cp (hxs τ''))) Q₀ τ')
                                                            ∙ᶠ symᶠ (E k Δ A' a' σ s (coeᶠ XP Q₀) τ'))
                                                    R₀ τ))))

      ih : CoeL (JD k Δ₀ A'₀ a'₀ σ s₀ M' L' q r) (JD k Γ₀ A₀ a₀ σ S₀ M L q* r*)
      ih = JDco k f₀ A₀ a₀ A'₀ a'₀ (fstᵉ eA) (fstᵉ ea) σ s₀ Pd M M' hM hL q r q* r* dq dr

      step₁ : CoeL (JD k Γ₀ A₀ a₀ σ S₀ M L q* r* Q*) (JD k Δ₀ A'₀ a'₀ σ s₀ M' L' q r Q)
      step₁ = cl-app (T1 q q* dq) (hQ q r q* r* dq dr) (cl-inv ih) Q
                     (tup-same (suc k) (suc m) {FA k Γ A σ S q*} (λ τ → ix {suc k} {suc m} {FA k Δ A' σ s q} Q τ)
                               (coeᶠ (T1 q q* dq) Q) Q* (c-ix (suc k) (suc m) (T1e q q* dq) Q) dQ)

  TGeq zero    {Δ = Δ} {Γ} f A a A' a' eA ea σ s q r Q q* r* Q* dq dr dQ τ =
    Id≡ (Hat zero f A a A' a' eA ea (σ ⊙ᵉ τ) tt (LvlR.lab (sndᵉ Δ) σ s τ) (X.pp σ s τ) (LvlM.mL-lab (sndᵉ f) σ s τ (X.pp σ s τ)))
        (dQ τ)
    where module X = RxStep zero (rx zero) (φ zero) (φ-nat zero) f A
  TGeq (suc zero) {d} {Δ} {Γ} f A a A' a' eA ea {m} σ s q r Q q* r* Q* dq dr dQ τ =
    PF1s-rel {Γ₁ = Δ} {Γ₂ = Γ} {A₁ = A'} {A₂ = A} {a₁ = a'} {a₂ = a} {σ = ρ} {s₁ = cΔ} {s₂ = cΓ}
             {q₁ = dres (suc zero) Δ₀ A'₀ σ τ s₀ q} {q₂ = dres (suc zero) Γ₀ A₀ σ τ S₀ q*} {γ₁ = xΔ} {γ₂ = xΓ}
             {y₁ = ix {suc (suc zero)} {suc m} {FA (suc zero) Δ A' σ s q} Q τ} {y₂ = ix {suc (suc zero)} {suc m} {FA (suc zero) Γ A σ S q*} Q* τ}
             {r₁ = r'} {r₂ = r'*}
             (HAt (suc zero) {Δ = Δ} {Γ} f A A' eA ρ cΔ xΔ pc px)
             (dco-dres (suc zero) {Γ = Γ₀} {Δ₀} {A₀} {A'₀} σ τ S₀ s₀ q* q dq)
             (dco-dres (suc zero) {Γ = ext (suc zero) Γ₀ A₀} {ext (suc zero) Δ₀ A'₀} {P (suc zero) Γ₀ A₀ a₀} {P (suc zero) Δ₀ A'₀ a'₀}
                       σ τ (S₀ , q*) (s₀ , q) r* r dr)
             (dco-base (suc zero) {Δ = Δ₀} {Γ₀} (fstᵉ f) A₀ a₀ A'₀ a'₀ (fstᵉ eA) (fstᵉ ea) ρ cΔ pc)
             (Hat (suc zero) {Δ = Δ} {Γ} f A a A' a' eA ea ρ cΔ xΔ pc px)
             (dQ τ)
    where
      Δ₀ = fstᵉ Δ
      Γ₀ = fstᵉ Γ
      A₀ = fstᵉ A
      a₀ = fstᵉ a
      A'₀ = fstᵉ A'
      a'₀ = fstᵉ a'
      module Mf = LvlM (sndᵉ f)
      module X = RxStep (suc zero) (rx (suc zero)) (φ (suc zero)) (φ-nat (suc zero)) f A
      S = Mf.mS σ s
      s₀ = LvlR.dec (sndᵉ Δ) σ s
      S₀ = LvlR.dec (sndᵉ Γ) σ S
      ρ = σ ⊙ᵉ τ
      cΔ = res (suc zero) Δ₀ σ τ s₀
      cΓ = res (suc zero) Γ₀ σ τ S₀
      xΔ = LvlR.lab (sndᵉ Δ) σ s τ
      xΓ = LvlR.lab (sndᵉ Γ) σ S τ
      pc = X.pp σ s τ
      px = Mf.mL-lab σ s τ (X.pp σ s τ)
      r' = dres (suc zero) (ext (suc zero) Δ₀ A'₀) (P (suc zero) Δ₀ A'₀ a'₀) σ τ (s₀ , q) r
      r'* = dres (suc zero) (ext (suc zero) Γ₀ A₀) (P (suc zero) Γ₀ A₀ a₀) σ τ (S₀ , q*) r*
  TGeq (suc (suc zero)) {d} {Δ} {Γ} f A a A' a' eA ea {m} σ s q r Q q* r* Q* dq dr dQ τ =
    PF2s-rel {Γ₁ = Δ} {Γ₂ = Γ} {A₁ = A'} {A₂ = A} {a₁ = a'} {a₂ = a} {σ = ρ} {s₁ = cΔ} {s₂ = cΓ}
             {q₁ = dres (suc (suc zero)) Δ₀ A'₀ σ τ s₀ q} {q₂ = dres (suc (suc zero)) Γ₀ A₀ σ τ S₀ q*} {γ₁ = xΔ} {γ₂ = xΓ}
             {y₁ = ix {suc (suc (suc zero))} {suc m} {FA (suc (suc zero)) Δ A' σ s q} Q τ} {y₂ = ix {suc (suc (suc zero))} {suc m} {FA (suc (suc zero)) Γ A σ S q*} Q* τ}
             {r₁ = r'} {r₂ = r'*}
             (HAt (suc (suc zero)) {Δ = Δ} {Γ} f A A' eA ρ cΔ xΔ pc px)
             (HE2 f A A' eA ρ cΔ pc)
             (dco-dres (suc (suc zero)) {Γ = Γ₀} {Δ₀} {A₀} {A'₀} σ τ S₀ s₀ q* q dq)
             (dco-dres (suc (suc zero)) {Γ = ext (suc (suc zero)) Γ₀ A₀} {ext (suc (suc zero)) Δ₀ A'₀} {P (suc (suc zero)) Γ₀ A₀ a₀} {P (suc (suc zero)) Δ₀ A'₀ a'₀}
                       σ τ (S₀ , q*) (s₀ , q) r* r dr)
             (dco-base (suc (suc zero)) {Δ = Δ₀} {Γ₀} (fstᵉ f) A₀ a₀ A'₀ a'₀ (fstᵉ eA) (fstᵉ ea) ρ cΔ pc)
             (Hat (suc (suc zero)) {Δ = Δ} {Γ} f A a A' a' eA ea ρ cΔ xΔ pc px)
             (dQ τ)
    where
      Δ₀ = fstᵉ Δ
      Γ₀ = fstᵉ Γ
      A₀ = fstᵉ A
      a₀ = fstᵉ a
      A'₀ = fstᵉ A'
      a'₀ = fstᵉ a'
      module Mf = LvlM (sndᵉ f)
      module X = RxStep (suc (suc zero)) (rx (suc (suc zero))) (φ (suc (suc zero))) (φ-nat (suc (suc zero))) f A
      S = Mf.mS σ s
      s₀ = LvlR.dec (sndᵉ Δ) σ s
      S₀ = LvlR.dec (sndᵉ Γ) σ S
      ρ = σ ⊙ᵉ τ
      cΔ = res (suc (suc zero)) Δ₀ σ τ s₀
      cΓ = res (suc (suc zero)) Γ₀ σ τ S₀
      xΔ = LvlR.lab (sndᵉ Δ) σ s τ
      xΓ = LvlR.lab (sndᵉ Γ) σ S τ
      pc = X.pp σ s τ
      px = Mf.mL-lab σ s τ (X.pp σ s τ)
      r' = dres (suc (suc zero)) (ext (suc (suc zero)) Δ₀ A'₀) (P (suc (suc zero)) Δ₀ A'₀ a'₀) σ τ (s₀ , q) r
      r'* = dres (suc (suc zero)) (ext (suc (suc zero)) Γ₀ A₀) (P (suc (suc zero)) Γ₀ A₀ a₀) σ τ (S₀ , q*) r*
  TGeq (suc k@(suc (suc k'))) {d} {Δ} {Γ} f A a A' a' eA ea {m} σ s q r Q q* r* Q* dq dr dQ τ =
    cl-same (cl-app Pty {F = λ _ → Set} {G = λ _ → Set} (λ _ → reflᶠ)
                    (JDco (suc k) {Δ = fstᵉ Δ} {fstᵉ Γ} (fstᵉ f) (fstᵉ A) (fstᵉ a) (fstᵉ A') (fstᵉ a') (fstᵉ eA) (fstᵉ ea) ρ cΔ pc Cm Cm' hCm
                          {cb} {cb'} hb (dres (suc k) Δ₀ A'₀ σ τ s₀ q) r' (dres (suc k) Γ₀ A₀ σ τ S₀ q*) r'*
                          (dco-dres (suc k) {Γ = Γ₀} {Δ₀} {A₀} {A'₀} σ τ S₀ s₀ q* q dq)
                          (dco-dres (suc k) {Γ = ext (suc k) Γ₀ A₀} {ext (suc k) Δ₀ A'₀} {P (suc k) Γ₀ A₀ a₀} {P (suc k) Δ₀ A'₀ a'₀}
                                    σ τ (S₀ , q*) (s₀ , q) r* r dr))
                    (ix {suc (suc k)} {suc m} {FA (suc k) Γ A σ S q*} Q* τ)
                    (c-same (c-co Pty _) (c-inv (dQ τ))))
            (cl-refl _)
    where
      Δ₀ = fstᵉ Δ
      Γ₀ = fstᵉ Γ
      A₀ = fstᵉ A
      a₀ = fstᵉ a
      A'₀ = fstᵉ A'
      a'₀ = fstᵉ a'
      module Mf = LvlM (sndᵉ f)
      module X = RxStep (suc k) (rx (suc k)) (φ (suc k)) (φ-nat (suc k)) f A
      S = Mf.mS σ s
      s₀ = LvlR.dec (sndᵉ Δ) σ s
      S₀ = LvlR.dec (sndᵉ Γ) σ S
      ρ = σ ⊙ᵉ τ
      cΔ = res (suc k) Δ₀ σ τ s₀
      cΓ = res (suc k) Γ₀ σ τ S₀
      xΔ = LvlR.lab (sndᵉ Δ) σ s τ
      xΓ = LvlR.lab (sndᵉ Γ) σ S τ
      pc = X.pp σ s τ
      px = Mf.mL-lab σ s τ (X.pp σ s τ)
      r' = dres (suc k) (ext (suc k) Δ₀ A'₀) (P (suc k) Δ₀ A'₀ a'₀) σ τ (s₀ , q) r
      r'* = dres (suc k) (ext (suc k) Γ₀ A₀) (P (suc k) Γ₀ A₀ a₀) σ τ (S₀ , q*) r*
      Cm' : (q' : DSk (suc k) Δ₀ A'₀ ρ cΔ) → DSk (suc k) (ext (suc k) Δ₀ A'₀) (P (suc k) Δ₀ A'₀ a'₀) ρ (cΔ , q') → Set₁
      Cm' q' r'' = sndᵉ A' ρ cΔ xΔ q' → Set
      Cm : (q' : DSk (suc k) Γ₀ A₀ ρ cΓ) → DSk (suc k) (ext (suc k) Γ₀ A₀) (P (suc k) Γ₀ A₀ a₀) ρ (cΓ , q') → Set₁
      Cm q' r'' = sndᵉ A ρ cΓ xΓ q' → Set
      hCm : (q' : DSk (suc k) Δ₀ A'₀ ρ cΔ) (r'' : DSk (suc k) (ext (suc k) Δ₀ A'₀) (P (suc k) Δ₀ A'₀ a'₀) ρ (cΔ , q'))
            (q'* : DSk (suc k) Γ₀ A₀ ρ cΓ) (r''* : DSk (suc k) (ext (suc k) Γ₀ A₀) (P (suc k) Γ₀ A₀ a₀) ρ (cΓ , q'*))
          → DCo (suc k) {Γ = Γ₀} {Δ₀} {A₀} {A'₀} {suc k} {ρ} {cΓ} {cΔ} q'* q'
          → DCo (suc k) {Γ = ext (suc k) Γ₀ A₀} {ext (suc k) Δ₀ A'₀} {P (suc k) Γ₀ A₀ a₀} {P (suc k) Δ₀ A'₀ a'₀} {suc k} {ρ}
                {cΓ , q'*} {cΔ , q'} r''* r''
          → Cm' q' r'' ≡ᶠ Cm q'* r''*
      hCm q' r'' q'* r''* h₁ h₂ = apᶠ (λ T → T → Set) (HAt (suc k) {Δ = Δ} {Γ} f A A' eA ρ cΔ xΔ pc px q' q'* h₁)
      cb' : sndᵉ A' ρ cΔ xΔ (dsk (suc k) Δ₀ A'₀ a'₀ ρ cΔ) → Set
      cb' y' = sndᵉ a' ρ cΔ xΔ ≡ y'
      cb : sndᵉ A ρ cΓ xΓ (dsk (suc k) Γ₀ A₀ a₀ ρ cΓ) → Set
      cb y' = sndᵉ a ρ cΓ xΓ ≡ y'
      Pa : sndᵉ A ρ cΓ xΓ (dsk (suc k) Γ₀ A₀ a₀ ρ cΓ) ≡ᶠ sndᵉ A' ρ cΔ xΔ (dsk (suc k) Δ₀ A'₀ a'₀ ρ cΔ)
      Pa = symᶠ (HAt (suc k) {Δ = Δ} {Γ} f A A' eA ρ cΔ xΔ pc px (dsk (suc k) Δ₀ A'₀ a'₀ ρ cΔ) (dsk (suc k) Γ₀ A₀ a₀ ρ cΓ)
                     (dco-base (suc k) {Δ = fstᵉ Δ} {fstᵉ Γ} (fstᵉ f) A₀ a₀ A'₀ a'₀ (fstᵉ eA) (fstᵉ ea) ρ cΔ pc))
      hb : CoeL cb' cb
      hb = cl-λ Pa cb cb' (λ y → ckL reflᶠ (Id≡ (Hat (suc k) {Δ = Δ} {Γ} f A a A' a' eA ea ρ cΔ xΔ pc px) (c-inv (c-co Pa y))))
      Pty : sndᵉ A ρ cΓ xΓ (dres (suc k) Γ₀ A₀ σ τ S₀ q*) ≡ᶠ sndᵉ A' ρ cΔ xΔ (dres (suc k) Δ₀ A'₀ σ τ s₀ q)
      Pty = symᶠ (HAt (suc k) {Δ = Δ} {Γ} f A A' eA ρ cΔ xΔ pc px (dres (suc k) Δ₀ A'₀ σ τ s₀ q) (dres (suc k) Γ₀ A₀ σ τ S₀ q*)
                      (dco-dres (suc k) {Γ = Γ₀} {Δ₀} {A₀} {A'₀} σ τ S₀ s₀ q* q dq))
