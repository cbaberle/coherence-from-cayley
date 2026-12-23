{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- Substitution into a Π-type is the Π-type of the substituted domain and
-- codomain, the conversion Π[].
--
--   ΠSub g A B     Π[] : Cv ((Π A B) [g]) (Π (A [g]) (B [g ↑])).  Its
--                  label at a face is ΠD-rx (Conversions.Step19) along φ g,
--                  with the codomains related pointwise (ΠSubH: Πcong over
--                  the same domain, trG≡ of B along up-S, upPair, and the
--                  boundary lemma below);
--   ΠSub-φ         the boundary lemma in app∗ form: φ (g ↑) of an
--                  application of the converted Π-boundary is the
--                  application of φ g's (along up-S).  At suc: pairᶠ; the
--                  first component from the lemma below and c-dep3 along
--                  mS-dec; each label by one c-same, both sides read as
--                  coercions of A's application at the restricted face
--                  (left: φL, trG, the conversion's cvL undone by
--                  c-appΠF, appD-rx and c-appΠ'; right: trG and
--                  c-trG-app, the coercion form of Model.Pi.trG-app).
--   upPair         g ↑ on a pair of labels, by cases on the level.
------------------------------------------------------------------------

module Cayley.Comparison.Model.Conversions.Step24 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; _≡ᵉ_ ; reflᵉ ; _≡ᶠ_ ; reflᶠ ; symᶠ ; apᶠ ; coeᶠ ; Thᵉ ; _⊙ᵉ_ ; ΠTh ; ix ; tab ; ix-tab ; tab-cong)
open import Cayley.Comparison.Model.OuterTransport using (trᵉ ; trF ; trG ; trG≡ ; _∙ᶠ_)
open import Cayley.Comparison.Model.OuterSigma using (_,ᵉ_ ; fstᵉ ; sndᵉ ; ttᵉ)
open import Cayley.Comparison.Model.OuterPairs using (pairᶠ ; coe-tab ; tab-ix)
open import Cayley.Comparison.Model.Contexts
open import Cayley.Comparison.Model.Terms using (ext ; CLΣ ; pairCS ; labΣ)
open import Cayley.Comparison.Model.Reindexing using (CoeOf ; cmk ; c-co ; c-∘ ; c-eq ; c-inv ; c-same ; c-trF ; c-trG ; LvlM ; CMap ; cmS ;
                                    rx ; φ ; φ-nat ; module RxStep)
open import Cayley.Comparison.Model.Pi using (ΠT ; ΠF ; app∗ ; app∗-nat ; appD ; pairCL ; rp ; labeq)
open import Cayley.Comparison.Model.MapComposition using (upm ; up-S ; upL)
open import Cayley.Comparison.Model.Conversions.Base using (Cv ; cvS ; cvS-nat ; module CvStep)
open import Cayley.Comparison.Model.Conversions.Step19 using (Πcong ; c-appΠ ; c-ap2 ; ΠD-rx ; appD-rx)

------------------------------------------------------------------------
-- Generic lemmas.

coe-sym-inv : {A B : Set} (p : A ≡ᶠ B) (z : B) → coeᶠ p (coeᶠ (symᶠ p) z) ≡ᶠ z
coe-sym-inv reflᶠ z = reflᶠ

c-dep3 : {C : Set} {U V : C → Set} {W : (c : C) → V c → Set} (h : (c : C) → U c → (v : V c) → W c v)
         {c c' : C} (p : c ≡ᶠ c') (u : U c) (v : V c)
       → CoeOf (h c' (coeᶠ (apᶠ U p) u) (coeᶠ (apᶠ V p) v)) (h c u v)
c-dep3 h reflᶠ u v = cmk reflᶠ reflᶠ

-- Functions with a common domain, related by a coercion, at a point.
c-appΠ' : {D : Set} {C₁ C₂ : D → Set} {G₁ : (a : D) → C₁ a} {G₂ : (a : D) → C₂ a}
          (h : (a : D) → C₂ a ≡ᶠ C₁ a) → CoeOf G₁ G₂ → (a : D) → CoeOf (G₁ a) (G₂ a)
c-appΠ' {D} {C₁} {C₂} {G₁} {G₂} h c a =
  c-eq (apᶠ (λ G → G a) (c-same c (c-co (Πcong reflᶠ {C₂} {C₁} h) G₂))) (c-appΠ reflᶠ {C₂} {C₁} h G₂ a)

-- trG-app in coercion form.
c-trG-app : {I : SSet} {S : I → Set} {T U Q : (i : I) → S i → Set}
            (G : (i : I) (c : S i) → T i c → U i c → Set) (Aa : (i : I) (c : S i) → T i c → Q i c → Set)
            (R : (i : I) (c : S i) (y : T i c) → U i c → (q : Q i c) → Aa i c y q → Set)
            (ap : (i : I) (c : S i) (y : T i c) (u : U i c) → G i c y u → (q : Q i c) (a : Aa i c y q) → R i c y u q a)
            {i j : I} (e : i ≡ᵉ j) {c : S i} {c' : S j} (p : trᵉ S e c ≡ᶠ c')
            {y : T i c} {y' : T j c'} (py : trF T e p y ≡ᶠ y') {u : U i c} {u' : U j c'} (pu : trF U e p u ≡ᶠ u')
            (g : G i c y u) {q : Q i c} {q' : Q j c'} (pq : trF Q e p q ≡ᶠ q') (a : Aa i c y q)
          → CoeOf (ap j c' y' u' (trG G e p py pu g) q' (trG Aa e p py pq a)) (ap i c y u g q a)
c-trG-app G Aa R ap reflᵉ reflᶠ reflᶠ reflᶠ g reflᶠ a = cmk reflᶠ reflᶠ

-- Π's label family (the body of ΠF).
ΠFam : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw (suc k) d) (A : DTw (suc k) Γ) (B : DTw (suc k) (ext (suc k) Γ A))
       (σ : Thᵉ (suc k) (suc d)) (s : CS k (fstᵉ Γ) σ) (x : LvlR.CL (sndᵉ Γ) σ s)
     → DSk k (fstᵉ Γ) (ΠT k (fstᵉ Γ) (fstᵉ A) (fstᵉ B)) σ s → DSk k (fstᵉ Γ) (fstᵉ A) σ s → Set
ΠFam k Γ A B σ s x f q =
  (a : sndᵉ A σ s x q) →
    sndᵉ B σ (pairCS k (fstᵉ Γ) (fstᵉ A) σ s q) (pairCL k Γ A σ s q x a) (app∗ k (fstᵉ Γ) (fstᵉ A) (fstᵉ B) σ s f q)

-- Application of a Π-label moved along a path of Π-boundaries.
c-appΠF : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw (suc k) d) (A : DTw (suc k) Γ) (B : DTw (suc k) (ext (suc k) Γ A))
          (σ : Thᵉ (suc k) (suc d)) (s : CS k (fstᵉ Γ) σ) (x : LvlR.CL (sndᵉ Γ) σ s)
          {b b' : DSk k (fstᵉ Γ) (ΠT k (fstᵉ Γ) (fstᵉ A) (fstᵉ B)) σ s} (p : b ≡ᶠ b') (G : ΠF k Γ A B σ s x b)
          (r : DSk k (fstᵉ Γ) (fstᵉ A) σ s)
        → CoeOf (appD k (fstᵉ Γ) (fstᵉ A) σ s {ΠFam k Γ A B σ s x b'} (coeᶠ (apᶠ (ΠF k Γ A B σ s x) p) G) r)
                (appD k (fstᵉ Γ) (fstᵉ A) σ s {ΠFam k Γ A B σ s x b} G r)
c-appΠF k Γ A B σ s x reflᶠ G r = cmk reflᶠ reflᶠ

-- A label of an application is a coercion of the application of the labels.
app∗L-c : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw (suc k) d) (A : DTw (suc k) Γ) (B : DTw (suc k) (ext (suc k) Γ A)) {m : ℕᵉ}
          (σ : Thᵉ (suc m) (suc d)) (s : CS (suc k) Γ σ) (f : DSk k (fstᵉ Γ) (ΠT k (fstᵉ Γ) (fstᵉ A) (fstᵉ B)) σ (LvlR.dec (sndᵉ Γ) σ s))
          (F : ΠTh (suc k) (suc m) (λ u → ΠF k Γ A B (σ ⊙ᵉ u) (res k (fstᵉ Γ) σ u (LvlR.dec (sndᵉ Γ) σ s)) (LvlR.lab (sndᵉ Γ) σ s u)
                                              (dres k (fstᵉ Γ) (ΠT k (fstᵉ Γ) (fstᵉ A) (fstᵉ B)) σ u (LvlR.dec (sndᵉ Γ) σ s) f)))
          (q : DSk k (fstᵉ Γ) (fstᵉ A) σ (LvlR.dec (sndᵉ Γ) σ s))
          (Q : ΠTh (suc k) (suc m) (λ u → sndᵉ A (σ ⊙ᵉ u) (res k (fstᵉ Γ) σ u (LvlR.dec (sndᵉ Γ) σ s)) (LvlR.lab (sndᵉ Γ) σ s u)
                                              (dres k (fstᵉ Γ) (fstᵉ A) σ u (LvlR.dec (sndᵉ Γ) σ s) q)))
          (τ : Thᵉ (suc k) (suc m))
        → CoeOf (ix {suc k} {suc m} {λ u → sndᵉ B (σ ⊙ᵉ u) (res k (ext k (fstᵉ Γ) (fstᵉ A)) σ u (pairCS k (fstᵉ Γ) (fstᵉ A) σ (LvlR.dec (sndᵉ Γ) σ s) q))
                                                (labΣ k Γ A σ (s , (q , Q)) u)
                                                (dres k (ext k (fstᵉ Γ) (fstᵉ A)) (fstᵉ B) σ u (pairCS k (fstᵉ Γ) (fstᵉ A) σ (LvlR.dec (sndᵉ Γ) σ s) q)
                                                      (app∗ k (fstᵉ Γ) (fstᵉ A) (fstᵉ B) σ (LvlR.dec (sndᵉ Γ) σ s) f q))}
                    (snd (app∗ (suc k) Γ A B σ s (f , F) (q , Q))) τ)
                (appD k (fstᵉ Γ) (fstᵉ A) (σ ⊙ᵉ τ) (res k (fstᵉ Γ) σ τ (LvlR.dec (sndᵉ Γ) σ s))
                      {ΠFam k Γ A B (σ ⊙ᵉ τ) (res k (fstᵉ Γ) σ τ (LvlR.dec (sndᵉ Γ) σ s)) (LvlR.lab (sndᵉ Γ) σ s τ)
                            (dres k (fstᵉ Γ) (ΠT k (fstᵉ Γ) (fstᵉ A) (fstᵉ B)) σ τ (LvlR.dec (sndᵉ Γ) σ s) f)}
                      (ix {suc k} {suc m} {λ u → ΠF k Γ A B (σ ⊙ᵉ u) (res k (fstᵉ Γ) σ u (LvlR.dec (sndᵉ Γ) σ s)) (LvlR.lab (sndᵉ Γ) σ s u)
                                                    (dres k (fstᵉ Γ) (ΠT k (fstᵉ Γ) (fstᵉ A) (fstᵉ B)) σ u (LvlR.dec (sndᵉ Γ) σ s) f)} F τ)
                      (dres k (fstᵉ Γ) (fstᵉ A) σ τ (LvlR.dec (sndᵉ Γ) σ s) q)
                      (ix {suc k} {suc m} {λ u → sndᵉ A (σ ⊙ᵉ u) (res k (fstᵉ Γ) σ u (LvlR.dec (sndᵉ Γ) σ s)) (LvlR.lab (sndᵉ Γ) σ s u)
                                                (dres k (fstᵉ Γ) (fstᵉ A) σ u (LvlR.dec (sndᵉ Γ) σ s) q)} Q τ))
app∗L-c k Γ A B {m} σ s f F q Q τ =
  c-eq (ix-tab {suc k} {suc m} {BL} lab τ)
       (c-trG {S = λ i → CS k (ext k Γ₀ A₀) i} {T = λ i c → CLΣ k Γ A i c} {U = λ i c → DSk k (ext k Γ₀ A₀) B₀ i c} (sndᵉ B) reflᵉ
              (rp k Γ₀ A₀ σ τ s₀ q) (labeq k Γ A σ τ s q Q) (app∗-nat k Γ₀ A₀ B₀ σ τ s₀ f q) (ap₀ τ))
  where
    Γ₀ = fstᵉ Γ
    A₀ = fstᵉ A
    B₀ = fstᵉ B
    s₀ = LvlR.dec (sndᵉ Γ) σ s
    FF = λ u → ΠF k Γ A B (σ ⊙ᵉ u) (res k Γ₀ σ u s₀) (LvlR.lab (sndᵉ Γ) σ s u) (dres k Γ₀ (ΠT k Γ₀ A₀ B₀) σ u s₀ f)
    QF = λ u → sndᵉ A (σ ⊙ᵉ u) (res k Γ₀ σ u s₀) (LvlR.lab (sndᵉ Γ) σ s u) (dres k Γ₀ A₀ σ u s₀ q)
    BL = λ u → sndᵉ B (σ ⊙ᵉ u) (res k (ext k Γ₀ A₀) σ u (pairCS k Γ₀ A₀ σ s₀ q)) (labΣ k Γ A σ (s , (q , Q)) u)
                      (dres k (ext k Γ₀ A₀) B₀ σ u (pairCS k Γ₀ A₀ σ s₀ q) (app∗ k Γ₀ A₀ B₀ σ s₀ f q))
    ap₀ = λ τ' → appD k Γ₀ A₀ (σ ⊙ᵉ τ') (res k Γ₀ σ τ' s₀) (ix {suc k} {suc m} {FF} F τ') (dres k Γ₀ A₀ σ τ' s₀ q) (ix {suc k} {suc m} {QF} Q τ')
    lab = λ τ' → trG {S = λ i → CS k (ext k Γ₀ A₀) i} {T = λ i c → CLΣ k Γ A i c} {U = λ i c → DSk k (ext k Γ₀ A₀) B₀ i c} (sndᵉ B) reflᵉ
                     (rp k Γ₀ A₀ σ τ' s₀ q) (labeq k Γ A σ τ' s q Q) (app∗-nat k Γ₀ A₀ B₀ σ τ' s₀ f q) (ap₀ τ')

-- g ↑ on a pair of labels.
upPair : (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw (suc k) d} (g : CMap (suc k) Δ Γ) (A : DTw (suc k) Γ)
         (σ : Thᵉ (suc k) (suc d)) (s : CS k (fstᵉ Δ) σ) (r : DSk k (fstᵉ Δ) (rx k (fstᵉ g) (fstᵉ A)) σ s)
         (x : LvlR.CL (sndᵉ Δ) σ s) (a : sndᵉ (rx (suc k) g A) σ s x r)
       → trF {S = λ i → CS k (ext k (fstᵉ Γ) (fstᵉ A)) i} (λ i c → CLΣ k Γ A i c) reflᵉ (up-S k (fstᵉ g) (fstᵉ A) σ s r)
             (upL k g A σ (pairCS k (fstᵉ Δ) (rx k (fstᵉ g) (fstᵉ A)) σ s r) (pairCL k Δ (rx (suc k) g A) σ s r x a))
         ≡ᶠ pairCL k Γ A σ (cmS k (fstᵉ g) σ s) (φ k (fstᵉ g) (fstᵉ A) σ s r) (LvlM.mL (sndᵉ g) σ s x) a
upPair zero    g A σ s r x a = reflᶠ
upPair (suc k) g A σ s r x a = reflᶠ

------------------------------------------------------------------------
-- Π[].

mutual
  ΠSub : (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw k d} (g : CMap k Δ Γ) (A : DTw k Γ) (B : DTw k (ext k Γ A))
       → Cv k Δ (rx k g (ΠT k Γ A B)) (ΠT k Δ (rx k g A) (rx k (upm k g A) B))

  TΔ : (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw (suc k) d} (g : CMap (suc k) Δ Γ) (A : DTw (suc k) Γ) (B : DTw (suc k) (ext (suc k) Γ A))
       (σ : Thᵉ (suc k) (suc d)) (s : CS k (fstᵉ Δ) σ) (x : LvlR.CL (sndᵉ Δ) σ s)
       (u : DSk k (fstᵉ Δ) (rx k (fstᵉ g) (ΠT k (fstᵉ Γ) (fstᵉ A) (fstᵉ B))) σ s)
     → DSk k (fstᵉ Δ) (rx k (fstᵉ g) (fstᵉ A)) σ s → Set

  ΠSubH : (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw (suc k) d} (g : CMap (suc k) Δ Γ) (A : DTw (suc k) Γ) (B : DTw (suc k) (ext (suc k) Γ A))
          (σ : Thᵉ (suc k) (suc d)) (s : CS k (fstᵉ Δ) σ) (x : LvlR.CL (sndᵉ Δ) σ s)
          (u : DSk k (fstᵉ Δ) (rx k (fstᵉ g) (ΠT k (fstᵉ Γ) (fstᵉ A) (fstᵉ B))) σ s) (r : DSk k (fstᵉ Δ) (rx k (fstᵉ g) (fstᵉ A)) σ s)
        → TΔ k g A B σ s x u r
          ≡ᶠ ΠFam k Γ A B σ (cmS k (fstᵉ g) σ s) (LvlM.mL (sndᵉ g) σ s x) (φ k (fstᵉ g) (ΠT k (fstᵉ Γ) (fstᵉ A) (fstᵉ B)) σ s u)
                  (φ k (fstᵉ g) (fstᵉ A) σ s r)

  ΠSub-φ : (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw k d} (g : CMap k Δ Γ) (A : DTw k Γ) (B : DTw k (ext k Γ A)) {m : ℕᵉ}
           (σ : Thᵉ (suc m) (suc d)) (s : CS k Δ σ) (u : DSk k Δ (rx k g (ΠT k Γ A B)) σ s) (r : DSk k Δ (rx k g A) σ s)
         → trF {S = λ i → CS k (ext k Γ A) i} (λ i c → DSk k (ext k Γ A) B i c) reflᵉ (up-S k g A σ s r)
               (φ k (upm k g A) B σ (pairCS k Δ (rx k g A) σ s r)
                  (app∗ k Δ (rx k g A) (rx k (upm k g A) B) σ s
                        (cvS k {Γ = Δ} {rx k g (ΠT k Γ A B)} {ΠT k Δ (rx k g A) (rx k (upm k g A) B)} (ΠSub k g A B) σ s u) r))
           ≡ᶠ app∗ k Γ A B σ (cmS k g σ s) (φ k g (ΠT k Γ A B) σ s u) (φ k g A σ s r)

  TΔ k {Δ = Δ} {Γ} g A B σ s x u =
    ΠFam k Δ (rx (suc k) g A) (rx (suc k) (upm (suc k) g A) B) σ s x
         (cvS k {Γ = fstᵉ Δ} {rx k (fstᵉ g) (ΠT k (fstᵉ Γ) (fstᵉ A) (fstᵉ B))}
                {ΠT k (fstᵉ Δ) (rx k (fstᵉ g) (fstᵉ A)) (rx k (upm k (fstᵉ g) (fstᵉ A)) (fstᵉ B))}
                (ΠSub k (fstᵉ g) (fstᵉ A) (fstᵉ B)) σ s u)

  ΠSub zero    g A B = ttᵉ
  ΠSub (suc k) {Δ = Δ} {Γ} g A B = ΠSub k (fstᵉ g) (fstᵉ A) (fstᵉ B) ,ᵉ
    (λ σ s x u → symᶠ (ΠD-rx k (fstᵉ g) (fstᵉ A) σ s {TΔ k g A B σ s x u}
                             {ΠFam k Γ A B σ (cmS k (fstᵉ g) σ s) (LvlM.mL (sndᵉ g) σ s x) (φ k (fstᵉ g) (ΠT k (fstᵉ Γ) (fstᵉ A) (fstᵉ B)) σ s u)}
                             (ΠSubH k g A B σ s x u)))

  ΠSubH k {Δ = Δ} {Γ} g A B σ s x u r =
    Πcong reflᶠ (λ a → trG≡ {S = λ i → CS k (ext k (fstᵉ Γ) (fstᵉ A)) i} {T = λ i c → CLΣ k Γ A i c}
                             {U = λ i c → DSk k (ext k (fstᵉ Γ) (fstᵉ A)) (fstᵉ B) i c}
                             (sndᵉ B) reflᵉ (up-S k (fstᵉ g) (fstᵉ A) σ s r) (upPair k g A σ s r x a)
                             (ΠSub-φ k (fstᵉ g) (fstᵉ A) (fstᵉ B) σ s u r))

  ΠSub-φ zero    g A B σ s u r = reflᶠ
  ΠSub-φ (suc k) {d} {Δ} {Γ} g A B {m} σ s (u , U) (r , R) =
    pairᶠ {B = λ w → ΠTh (suc k) (suc m) (Rup.GΓ σ c w)} first
          (coe-tab (Rup.GΓ σ c) first (λ τ → Rup.φL σ sr w₀ τ (ix {suc k} {suc m} {Rup.QF σ sr w₀} Wt τ))
           ∙ᶠ tab-cong {suc k} {suc m} {PR} _ (λ τ → ix {suc k} {suc m} {PR} YR τ) (λ τ → c-same (Lc τ) (Rc τ))
           ∙ᶠ tab-ix {suc k} {suc m} {PR} YR)
    where
      Δ₀ = fstᵉ Δ
      Γ₀ = fstᵉ Γ
      A₀ = fstᵉ A
      B₀ = fstᵉ B
      g₀ = fstᵉ g
      ΠT₀ = ΠT k Γ₀ A₀ B₀
      A' = rx (suc k) g A
      up = upm (suc k) g A
      B' = rx (suc k) up B
      A'₀ = rx k g₀ A₀
      B'₀ = rx k (upm k g₀ A₀) B₀
      ΠΓ = ΠT (suc k) Γ A B
      ΠΔ = ΠT (suc k) Δ A' B'
      module LΔ = LvlR (sndᵉ Δ)
      module LΓ = LvlR (sndᵉ Γ)
      module Mg = LvlM (sndᵉ g)
      module Mup = LvlM (sndᵉ up)
      module RgΠ = RxStep k (rx k) (φ k) (φ-nat k) g ΠΓ
      module RgA = RxStep k (rx k) (φ k) (φ-nat k) g A
      module Rup = RxStep k (rx k) (φ k) (φ-nat k) up B
      e = ΠSub (suc k) g A B
      e₀ = ΠSub k g₀ A₀ B₀
      module CS = CvStep k (Cv k) (cvS k) (cvS-nat k) {Γ = Δ} (rx (suc k) g ΠΓ) ΠΔ (fstᵉ e) (sndᵉ e)
      s₀ = LΔ.dec σ s
      sr = (s , (r , R))
      c = Mup.mS σ sr
      W' = app∗ (suc k) Δ A' B' σ s (cvS (suc k) {Γ = Δ} {rx (suc k) g ΠΓ} {ΠΔ} e σ s (u , U)) (r , R)
      u' = cvS k {Γ = Δ₀} {rx k g₀ ΠT₀} {ΠT k Δ₀ A'₀ B'₀} e₀ σ s₀ u
      U' = tab {suc k} {suc m} {CS.FB' σ s u'} (λ τ' → CS.cvL σ s u τ' (ix {suc k} {suc m} {CS.FA' σ s u} U τ'))
      fΓ = λ τ' → RgΠ.φL σ s u τ' (ix {suc k} {suc m} {RgΠ.QF σ s u} U τ')
      FΓ = tab {suc k} {suc m} {RgΠ.GΓ σ (Mg.mS σ s) (RgΠ.φ₁ σ s u)} fΓ
      qΓ = λ τ' → RgA.φL σ s r τ' (ix {suc k} {suc m} {RgA.QF σ s r} R τ')
      QΓ = tab {suc k} {suc m} {RgA.GΓ σ (Mg.mS σ s) (RgA.φ₁ σ s r)} qΓ
      PR = Rup.GΓ σ c (app∗ k Γ₀ A₀ B₀ σ (LΓ.dec σ (Mg.mS σ s)) (RgΠ.φ₁ σ s u) (RgA.φ₁ σ s r))
      YR = snd (app∗ (suc k) Γ A B σ (Mg.mS σ s) (RgΠ.φ₁ σ s u , FΓ) (RgA.φ₁ σ s r , QΓ))
      w₀ = fst W'
      Wt = snd W'
      w₁ = φ k (upm k g₀ A₀) B₀ σ (pairCS k Δ₀ A'₀ σ s₀ r) w₀
      first : Rup.φ₁ σ sr w₀ ≡ᶠ app∗ k Γ₀ A₀ B₀ σ (LΓ.dec σ (Mg.mS σ s)) (RgΠ.φ₁ σ s u) (RgA.φ₁ σ s r)
      first = c-same (c-co _ _)
        (c-∘ (c-dep3 {U = λ c' → DSk k Γ₀ ΠT₀ σ c'} {V = λ c' → DSk k Γ₀ A₀ σ c'}
                     {W = λ c' v → DSk k (ext k Γ₀ A₀) B₀ σ (pairCS k Γ₀ A₀ σ c' v)}
                     (λ c' u'' r'' → app∗ k Γ₀ A₀ B₀ σ c' u'' r'') (symᶠ (Mg.mS-dec σ s))
                     (φ k g₀ ΠT₀ σ s₀ u) (φ k g₀ A₀ σ s₀ r))
             (c-eq (symᶠ (ΠSub-φ k g₀ A₀ B₀ σ s₀ u r))
                   (c-trF {S = λ i → CS k (ext k Γ₀ A₀) i} (λ i c₁ → DSk k (ext k Γ₀ A₀) B₀ i c₁) reflᵉ (up-S k g₀ A₀ σ s₀ r) w₁)))
      -- The restricted face.
      s' : (τ : Thᵉ (suc k) (suc m)) → CS k Δ₀ (σ ⊙ᵉ τ)
      s' τ = res k Δ₀ σ τ s₀
      x' : (τ : Thᵉ (suc k) (suc m)) → LΔ.CL (σ ⊙ᵉ τ) (s' τ)
      x' τ = LΔ.lab σ s τ
      u₁ : (τ : Thᵉ (suc k) (suc m)) → DSk k Δ₀ (rx k g₀ ΠT₀) (σ ⊙ᵉ τ) (s' τ)
      u₁ τ = dres k Δ₀ (rx k g₀ ΠT₀) σ τ s₀ u
      r₁ : (τ : Thᵉ (suc k) (suc m)) → DSk k Δ₀ A'₀ (σ ⊙ᵉ τ) (s' τ)
      r₁ τ = dres k Δ₀ A'₀ σ τ s₀ r
      z : (τ : Thᵉ (suc k) (suc m)) → CS.FA' σ s u τ
      z τ = ix {suc k} {suc m} {CS.FA' σ s u} U τ
      a₀ : (τ : Thᵉ (suc k) (suc m)) → RgA.QF σ s r τ
      a₀ τ = ix {suc k} {suc m} {RgA.QF σ s r} R τ
      b' : (τ : Thᵉ (suc k) (suc m)) → DSk k Δ₀ (ΠT k Δ₀ A'₀ B'₀) (σ ⊙ᵉ τ) (s' τ)
      b' τ = dres k Δ₀ (ΠT k Δ₀ A'₀ B'₀) σ τ s₀ (cvS k {Γ = Δ₀} {rx k g₀ ΠT₀} {ΠT k Δ₀ A'₀ B'₀} e₀ σ s₀ u)
      PDR : (τ : Thᵉ (suc k) (suc m)) → _
      PDR τ = ΠD-rx k g₀ A₀ (σ ⊙ᵉ τ) (s' τ) {TΔ k g A B (σ ⊙ᵉ τ) (s' τ) (x' τ) (u₁ τ)}
                    {ΠFam k Γ A B (σ ⊙ᵉ τ) (cmS k g₀ (σ ⊙ᵉ τ) (s' τ)) (Mg.mL (σ ⊙ᵉ τ) (s' τ) (x' τ)) (φ k g₀ ΠT₀ (σ ⊙ᵉ τ) (s' τ) (u₁ τ))}
                    (ΠSubH k g A B (σ ⊙ᵉ τ) (s' τ) (x' τ) (u₁ τ))
      φr₁ : (τ : Thᵉ (suc k) (suc m)) → DSk k Γ₀ A₀ (σ ⊙ᵉ τ) (cmS k g₀ (σ ⊙ᵉ τ) (s' τ))
      φr₁ τ = φ k g₀ A₀ (σ ⊙ᵉ τ) (s' τ) (r₁ τ)
      -- The left side: the converted label applied, as a coercion of A's
      -- application.
      hcod : (τ : Thᵉ (suc k) (suc m)) (a : sndᵉ A' (σ ⊙ᵉ τ) (s' τ) (x' τ) (r₁ τ)) → _
      hcod τ a =
        symᶠ (trG≡ {S = λ i → CS k (ext k Γ₀ A₀) i} {T = λ i c₁ → CLΣ k Γ A i c₁} {U = λ i c₁ → DSk k (ext k Γ₀ A₀) B₀ i c₁}
                   (sndᵉ B) reflᵉ (up-S k g₀ A₀ (σ ⊙ᵉ τ) (s' τ) (r₁ τ)) (upPair k g A (σ ⊙ᵉ τ) (s' τ) (r₁ τ) (x' τ) a)
                   (ΠSub-φ k g₀ A₀ B₀ (σ ⊙ᵉ τ) (s' τ) (u₁ τ) (r₁ τ)))
        ∙ᶠ apᶠ (λ b → sndᵉ B' (σ ⊙ᵉ τ) (pairCS k Δ₀ A'₀ (σ ⊙ᵉ τ) (s' τ) (r₁ τ)) (pairCL k Δ A' (σ ⊙ᵉ τ) (s' τ) (r₁ τ) (x' τ) a)
                          (app∗ k Δ₀ A'₀ B'₀ (σ ⊙ᵉ τ) (s' τ) b (r₁ τ)))
               (cvS-nat k {Γ = Δ₀} {rx k g₀ ΠT₀} {ΠT k Δ₀ A'₀ B'₀} e₀ σ τ s₀ u)
      L6 : (τ : Thᵉ (suc k) (suc m))
         → CoeOf (appD k Δ₀ A'₀ (σ ⊙ᵉ τ) (s' τ) {ΠFam k Δ A' B' (σ ⊙ᵉ τ) (s' τ) (x' τ) (b' τ)} (CS.cvL σ s u τ (z τ)) (r₁ τ))
                 (appD k Γ₀ A₀ (σ ⊙ᵉ τ) (cmS k g₀ (σ ⊙ᵉ τ) (s' τ))
                       {ΠFam k Γ A B (σ ⊙ᵉ τ) (cmS k g₀ (σ ⊙ᵉ τ) (s' τ)) (Mg.mL (σ ⊙ᵉ τ) (s' τ) (x' τ)) (φ k g₀ ΠT₀ (σ ⊙ᵉ τ) (s' τ) (u₁ τ))}
                       (z τ) (φr₁ τ))
      L6 τ =
        c-∘ (c-appΠF k Δ A' B' (σ ⊙ᵉ τ) (s' τ) (x' τ) (cvS-nat k {Γ = Δ₀} {rx k g₀ ΠT₀} {ΠT k Δ₀ A'₀ B'₀} e₀ σ τ s₀ u)
                     (coeᶠ (symᶠ (PDR τ)) (z τ)) (r₁ τ))
            (c-∘ (c-inv (appD-rx k g₀ A₀ (σ ⊙ᵉ τ) (s' τ) (ΠSubH k g A B (σ ⊙ᵉ τ) (s' τ) (x' τ) (u₁ τ))
                                 (coeᶠ (symᶠ (PDR τ)) (z τ)) (r₁ τ)))
                 (c-eq (apᶠ (λ Z → appD k Γ₀ A₀ (σ ⊙ᵉ τ) (cmS k g₀ (σ ⊙ᵉ τ) (s' τ))
                                         {ΠFam k Γ A B (σ ⊙ᵉ τ) (cmS k g₀ (σ ⊙ᵉ τ) (s' τ)) (Mg.mL (σ ⊙ᵉ τ) (s' τ) (x' τ))
                                               (φ k g₀ ΠT₀ (σ ⊙ᵉ τ) (s' τ) (u₁ τ))} Z (φr₁ τ))
                            (coe-sym-inv (PDR τ) (z τ)))
                       (cmk reflᶠ reflᶠ)))
      Lc : (τ : Thᵉ (suc k) (suc m)) → CoeOf _ _
      Lc τ =
        c-∘ (c-co (apᶠ (λ w → Rup.GΓ σ c w τ) first) _)
            (c-∘ (Rup.φL-c σ sr w₀ τ (ix {suc k} {suc m} {Rup.QF σ sr w₀} Wt τ))
                 (c-∘ (app∗L-c k Δ A' B' σ s u' U' r R τ)
                      (c-eq (apᶠ (λ Z → appD k Δ₀ A'₀ (σ ⊙ᵉ τ) (s' τ) {ΠFam k Δ A' B' (σ ⊙ᵉ τ) (s' τ) (x' τ) (b' τ)} Z (r₁ τ) (a₀ τ))
                                 (ix-tab {suc k} {suc m} {CS.FB' σ s u'} (λ τ' → CS.cvL σ s u τ' (ix {suc k} {suc m} {CS.FA' σ s u} U τ')) τ))
                            (c-appΠ' (hcod τ) (L6 τ) (a₀ τ)))))
      -- The right side.
      cΓ : (τ : Thᵉ (suc k) (suc m)) → CS k Γ₀ (σ ⊙ᵉ τ)
      cΓ τ = res k Γ₀ σ τ (LΓ.dec σ (Mg.mS σ s))
      Rc : (τ : Thᵉ (suc k) (suc m)) → CoeOf _ _
      Rc τ =
        c-∘ (app∗L-c k Γ A B σ (Mg.mS σ s) (RgΠ.φ₁ σ s u) FΓ (RgA.φ₁ σ s r) QΓ τ)
            (c-∘ (c-ap2 {X = ΠF k Γ A B (σ ⊙ᵉ τ) (cΓ τ) (LΓ.lab σ (Mg.mS σ s) τ) (dres k Γ₀ ΠT₀ σ τ (LΓ.dec σ (Mg.mS σ s)) (RgΠ.φ₁ σ s u))}
                        {Y = sndᵉ A (σ ⊙ᵉ τ) (cΓ τ) (LΓ.lab σ (Mg.mS σ s) τ) (dres k Γ₀ A₀ σ τ (LΓ.dec σ (Mg.mS σ s)) (RgA.φ₁ σ s r))}
                        (λ Z Z' → appD k Γ₀ A₀ (σ ⊙ᵉ τ) (cΓ τ)
                                       {ΠFam k Γ A B (σ ⊙ᵉ τ) (cΓ τ) (LΓ.lab σ (Mg.mS σ s) τ)
                                             (dres k Γ₀ ΠT₀ σ τ (LΓ.dec σ (Mg.mS σ s)) (RgΠ.φ₁ σ s u))}
                                       Z (dres k Γ₀ A₀ σ τ (LΓ.dec σ (Mg.mS σ s)) (RgA.φ₁ σ s r)) Z')
                        (symᶠ (ix-tab {suc k} {suc m} {RgΠ.GΓ σ (Mg.mS σ s) (RgΠ.φ₁ σ s u)} fΓ τ))
                        (symᶠ (ix-tab {suc k} {suc m} {RgA.GΓ σ (Mg.mS σ s) (RgA.φ₁ σ s r)} qΓ τ)))
                 (c-trG-app {S = λ i → CS k Γ₀ i} {T = λ i c₁ → LΓ.CL i c₁} {U = λ i c₁ → DSk k Γ₀ ΠT₀ i c₁}
                            {Q = λ i c₁ → DSk k Γ₀ A₀ i c₁}
                            (ΠF k Γ A B) (sndᵉ A)
                            (λ i c₁ y u'' q' a → sndᵉ B i (pairCS k Γ₀ A₀ i c₁ q') (pairCL k Γ A i c₁ q' y a) (app∗ k Γ₀ A₀ B₀ i c₁ u'' q'))
                            (λ i c₁ y u'' g' q' a → appD k Γ₀ A₀ i c₁ {ΠFam k Γ A B i c₁ y u''} g' q' a)
                            reflᵉ (RgΠ.pp σ s τ) (Mg.mL-lab σ s τ (RgΠ.pp σ s τ)) (RgΠ.pq σ s u τ) (z τ) (RgA.pq σ s r τ) (a₀ τ)))
